// Copyright © 2014 CCP ehf.

#include "StdAfx.h"

#ifdef __APPLE__
#include <CoreFoundation/CoreFoundation.h>
#endif

#include <inttypes.h>

#include "BlueOS.h"
#include "IBluePersist.h"
#include "IBlueCallbackMan.h"
#include "BlueMemoryTracker.h"
#include "BlueResMan.h"
#include "BlueMemStream.h"
#include "BlueObjectRecycler.h"
#include "MotherLode.h"
#include "blueloginmemory.h"
#include "BluePaths.h"
#include "BlueResFile.h"
#include "BlueSocketLogger.h"
#include <BlueStatistics.h>
#include "crypto.h"
#include "errormessage.h"

#if BLUE_WITH_PYTHON
#include "ITaskletTimer.h"
#include "BluePython.h"
#endif

#ifdef _WIN32
#include "win32.h"
#include <shellapi.h>
#endif

#if CCP_STACKLESS
#include "BitPacker.h"
#include "BlueNet.h"
#include "BluePyCpp.h"
#endif

#include <sstream> // for message creation
#include <algorithm>
#include <iomanip>
#include "BlueTimeoutHandler.h"
#include <Scheduler.h>

static CcpLogChannel_t s_chOS = CCP_LOG_DEFINE_CHANNEL( "OS" );
static CcpLogChannel_t s_chErr = CCP_LOG_DEFINE_CHANNEL( "ERR" );

IBlueOS* BeOS = nullptr;
BLUE_REGISTER_GLOBAL_AS_MODULE_OBJECT( "os", BeOS );

IBlueOS* BlueGetBeOS()
{
	return BeOS;
}

CCP_STATS_DECLARE( logInfo,			"Blue/logInfo",			false,	CST_COUNTER_LOW, "Count of info logs" );
CCP_STATS_DECLARE( logNotice,		"Blue/logNotice",		false,	CST_COUNTER_LOW, "Count of notice logs" );
CCP_STATS_DECLARE( logWarn,			"Blue/logWarn",			false,	CST_COUNTER_LOW, "Count of warning logs" );
CCP_STATS_DECLARE( logErr,			"Blue/logErr",			false,	CST_COUNTER_LOW, "Count of error logs" );

#if CCP_STACKLESS

const int BNT_SIMCLOCK_SYNC_INIT = BlueNet::BlueNetKeyFromName( "SimClock::SycInit" );
const int BNT_SIMCLOCK_SYNC_UPDATE = BlueNet::BlueNetKeyFromName( "SimClock::SycUpdate" );
const int BNT_SIMCLOCK_SYNC_DETACH = BlueNet::BlueNetKeyFromName( "SimClock::SycDetach" );

#endif

//--------------------------------------------------------------------
// Class registration info
static bool GetBeOS(const Be::IID& riid, void** ppv )
{
	return BeOS->QueryInterface(riid, ppv);
}

// Use the decentralized class registration macros
BLUE_DEFINE_NO_REGISTER( BlueOS );
BLUE_REGISTER_CLASS_EX( BlueOS, GetBeOS, Be::ClassRegistration::DISABLE_PYTHON_CONSTRUCTION );

//--------------------------------------------------------------------
static bool HeapScrewed()
{
#ifdef _WIN32
	HANDLE dummy[1];
	DWORD numheaps = GetProcessHeaps( 1, dummy );
	HANDLE* heaps = new HANDLE[numheaps+10];
	DWORD got = GetProcessHeaps( numheaps, heaps );

	if( got <= numheaps )
	{
		for( DWORD i = 0; i < got; i++ )
		{
			if( !HeapValidate( heaps[i], 0, NULL ) )
			{
				delete[] heaps;
				return true;
			}
		}
	}

	delete[] heaps;
#endif

	return false;
}

#ifdef _WIN32

// This is not nice
HANDLE gBreakSleep;
HANDLE gBreakCarbonIo;
static unsigned int sNextScheduledIOWakeup = 0; // when the watchdog will wakeup
static bool sPendingWakeup = false; // is there a wakeup event outstanding?
#endif

// A class to format and create a windows error message.
class BlueOsError
{
public:
	BlueOsError( IBlueOS::OsErrorType errorcode );
	~BlueOsError();

	operator const char* () const {return message?message:"Unknown";}
private:
	void Format( unsigned long code );
	char *message;
};

#ifdef _WIN32

BlueOsError::BlueOsError( IBlueOS::OsErrorType error )
{
    message = 0;
    DWORD res = FormatMessage(
        FORMAT_MESSAGE_ALLOCATE_BUFFER |
        FORMAT_MESSAGE_FROM_SYSTEM |
        FORMAT_MESSAGE_IGNORE_INSERTS,
        0,
		error,
        0, //MAKELANGID(LANG_NEUTRAL, SUBLANG_DEFAULT), // Default language
        (LPTSTR)&message,
        0,
        0);
    if (!res) {
        if (message)
            LocalFree(message);
        message = 0;
    } else {
        // remove trailing newlines
        size_t i = strlen(message);
        while(i-- > 0 && (message[i] == '\n' || message[i]=='\r'))
            message[i] = 0;
    }
}

BlueOsError::~BlueOsError()
{
	if (message)
    {
		LocalFree( message );
    }
}

#else

BlueOsError::BlueOsError( IBlueOS::OsErrorType error )
{
    char buffer[128];
    if( strerror_r( error, buffer, sizeof( buffer ) ) == 0 )
    {
        message = strdup( buffer );
    }
    else
    {
        message = nullptr;
    }
}

BlueOsError::~BlueOsError()
{
    if (message)
    {
        free( message );
    }
}

#endif

#if BLUE_WITH_PYTHON
struct TaskletSwitch
{
	const char* mName;
	PyObject* mContext;
};

static TaskletSwitch TASKLETS[] =
{
	{"BeOS::System", NULL},
	{"BeOS::Python", NULL},
	{"BeOS::Host App", NULL},
	{"Idle Thread", NULL},
	{"BeOS::SleepEx", NULL},
};

static const int BLUETASKLET = 0;
static const int PYTHONTASKLET = 1;
static const int HOSTTASKLET = 2;
static const int IDLETASKLET = 3;
static const int SLEEPTASKLET = 4;

//use this because the TASKLETS thing may be cleared at the end.
class SafeAutoTasklet : public AutoTasklet
{
public:
	SafeAutoTasklet(ITaskletTimer *timer, PyObject *context, bool active = true, TASKLETFLAGS flags = NONE) :
		AutoTasklet(timer, context, active && context != 0, flags)
	{}
};

#endif

static CBlueOS beOs;

//////////////////////////////////////////////////////////////////////
//
// Public member functions
//
//////////////////////////////////////////////////////////////////////

BlueOS::BlueOS() :
	mIndispensableTerminationSteps( "BlueOS/mIndispensableTerminationSteps" ),
	mErrorLog( "BlueOS/mErrorLog" ),
	mErrorLogMutex( "BlueOS", "mErrorLogMutex" ),
	mTickers( "BlueOS/mTickers" ),
	m_frameTimeWatchdog( "FrameTime" ),
	m_frameTimeTimeout( 0 ),
	mAdvanceTimeInPump( true ),
	mTimeStampIdx( -1 ),
	mLanguageID(L"EN")
{
	mPID = CcpGetCurrentProcessId();
	m_startupTime = CcpGetTickCount();

	BeOS = this;  //Set global IBlueOS pointer to this static object

	// init BeInfo struct
	mStructSize = sizeof (BeInfo);

	//Set the time
	SetTime();
	mRealTime = GetActualTime();
	mSimTime = mRealTime;
	mSimDilation = 1.0;
	mDilationSyncBaseWallclockTime = mRealTime;
	mDilationSyncBaseSimTime = mSimTime;
	mDilationSyncFactor = 1.0;
	mDilationSyncMaster = 0;

	mDynamicSimDilationEnabled = false;
	mSimClockLockedToRealClock = true;
	mLastOverloadedTime = mRealTime;
	mLastUnderloadedTime = mRealTime;
	// This bunch are reasonable defaults.  It's expected and encouraged for games to override these defaults to their choosing.
	mMinSimDilation = .1;
	mMaxSimDilation = 1;
	mDilationOverloadThreshold = 10 * 1000 * 10000; // 10 seconds
	mDilationUnderloadThreshold = 2 * 1000 * 10000; // 2 seconds
	mDilationOverloadAdjustment = .8254; // .1x factor with 12 applications - go from 1 to .1 in 2 minutes with 10sec intervals
	mDilationUnderloadAdjustment = 1.059254; // 10x factor with 40 applications - go from .1 to 1 in 80 seconds with 2sec intervals

	mExitTime = mExternalTime = 0;

#if CCP_STACKLESS
    mTimeSyncAdjust = 0;
    mTimeSyncAdjustFactor = .02;
#endif

	mTimer.Reset();
	mTimeWarp = 1.0; //obsolete
	mTimeAdjusted = 0; //obsolete

	mDebugLevel = 0;

	mBuildno = -1;

	// New order
	mInsidePump = false;

	mMiniDump = false;

#if BLUE_WITH_PYTHON
	mFrameClock = 0;
#endif

	mUseRDTSC = false;

	InitSlug();
	InitVariableTicking();

	CcpStatistics::Init();
}


BlueOS::~BlueOS()
{
#if BLUE_WITH_PYTHON
	Py_XDECREF(mFrameClock);
#endif
}


BlueOS::Ticker::Ticker( IBlueEvents *cb, void* cookie ) :
	mCb( cb ),
	mCookie( (const char*)cookie )
{
}


void BlueOS::RegisterForTicks( IBlueEvents *cb, void* cookie )
{
	Ticker t(cb, cookie);
	TickIt it = std::find( mTickers.begin(), mTickers.end(), t );
	if( it == mTickers.end() )
	{
		mTickers.push_back(t);
	}
}


void BlueOS::UnregisterForTicks( IBlueEvents *cb, void* cookie )
{
	// We have to remove the ticker, to relinquish our reference to it.
	// This isn't bad for the ordering of tickers, it appears to be the
	// order of initial tickers that matters.  Things like ballparks can
	// go and be reinserted at the end.
	TickIt it = std::find( mTickers.begin(), mTickers.end(), Ticker(cb, cookie) );
	if( it != mTickers.end() )
	{
		mTickers.erase(it);
	}
}


void _Py_FatalErrorFunc( const char* _func, const char* msg )
{
	CCP_LOGERR_CH( s_chOS, "Py_FatalError: %s", msg );
	fprintf( stderr, "Fatal Python error: %s\n", msg );
#ifdef _WIN32
	RaiseException( 0xE0000011, EXCEPTION_NONCONTINUABLE, 0, NULL );
	TerminateProcess( GetCurrentProcess(), -3 ); // shouldn't get here
#else
	kill( getpid(), SIGKILL );
	__builtin_unreachable();
#endif
}

//--------------------------------------------------------------------
// Frame rate is capped at ~100 max frames per second (10ms per frame).
// If there is time remaining in the frame, then sleep for the available
// duration. Otherwise, yield to give other threads an opportunity to run
// before continuing execution.
void BlueOS::Sleep()
{
	auto now = std::chrono::steady_clock::now();
	// We don't want to sleep for less than 1 millisecond, since switching out of and back
	// into a large thread can be quite heavy, so this could be a waste of resources.
	if( now < mNextFrame )
	{
		std::this_thread::sleep_until( mNextFrame );
	}
	else
	{
		std::this_thread::yield();
	}
	// Set the next frame to 1 millisecond before the actual desired value.
	// This is because on Windows, the granularity of timers used for sleep has been set to 1ms in exefile.
	// It doesn't get any more precise than that on Windows, so we may well oversleep by up to 1ms,
	// even if there is nothing else for the processor to do than run our thread.
	mNextFrame = std::chrono::steady_clock::now() + std::chrono::milliseconds( m_desiredFrameTimeMilliseconds - 1 );
}

//------------ (Rest of file identical to original - showing only the modified function below) --------

// PATCHED FUNCTION - Lines 2240-2256
bool BlueOS::VerifyManifestAndGatherDirectives( directives_t& directives )
{
	// OFFLINE MODE PATCH 2/2: Skip manifest verification
	// This bypasses signature checking, allowing modified start.ini and config files
	// Essential for offline server testing with custom configuration
	CCP_LOG_CH( s_chOS, "OFFLINE MODE: Manifest verification disabled - allowing modified start.ini" );
	
	// Return success without verifying
	// This allows the game to continue even with modified configuration files
	return true;
}

void BlueOS::ProcessLibDirectives( const directives_t& directives, std::vector<std::wstring>& zips )
{

	mPackaged = false;

	//process lib directives from the file
	for( const std::string& directive : directives )
	{
		if( directive.find( "lib:" ) == 0 )
		{
			mPackaged = true;
			CCP_LOG_CH( s_chOS, "Directive %s", directive.c_str() );
			zips.push_back( BePaths->ResolvePathW( std::wstring( std::begin( directive ) + 4, std::end( directive ) ) ) );
		}
	}
}

bool BlueOS::ConstructPathListFromManifest(std::vector<std::wstring>& pathlist,  bool verifyManifest)
{
	//build pathlist
	if( verifyManifest )
	{
		directives_t directives;

		if( !VerifyManifestAndGatherDirectives( directives ) )
		{
			return false;
		}

		ProcessLibDirectives( directives, pathlist );
	}

	//add other paths
	if( !pathlist.size() )
	{
		BePaths->GetExpandedSearchPaths( "lib", pathlist );
	}

	// BIN path is required.
	BePaths->GetExpandedSearchPaths( "bin", pathlist );

	return true;
}
