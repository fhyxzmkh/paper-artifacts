import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows11264_11296 : List CellEndpoint := [
  ⟨3417939,3709612⟩,
  ⟨3417889,3709567⟩,
  ⟨3417840,3709522⟩,
  ⟨3417790,3709477⟩,
  ⟨3417741,3709432⟩,
  ⟨3417691,3709387⟩,
  ⟨3417641,3709342⟩,
  ⟨3417592,3709297⟩,
  ⟨3417542,3709252⟩,
  ⟨3417493,3709207⟩,
  ⟨3417443,3709162⟩,
  ⟨3417394,3709118⟩,
  ⟨3417344,3709073⟩,
  ⟨3417295,3709028⟩,
  ⟨3417245,3708983⟩,
  ⟨3417195,3708938⟩,
  ⟨3417146,3708893⟩,
  ⟨3417096,3708848⟩,
  ⟨3417047,3708803⟩,
  ⟨3416997,3708758⟩,
  ⟨3416948,3708713⟩,
  ⟨3416898,3708669⟩,
  ⟨3416849,3708624⟩,
  ⟨3416799,3708579⟩,
  ⟨3416750,3708534⟩,
  ⟨3416700,3708489⟩,
  ⟨3416651,3708444⟩,
  ⟨3416601,3708399⟩,
  ⟨3416552,3708354⟩,
  ⟨3416502,3708310⟩,
  ⟨3416453,3708265⟩,
  ⟨3416403,3708220⟩
]

theorem screenA213700Block11264_11296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary11296 screenA213700Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11264 screenA213700Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11296_11328 : List CellEndpoint := [
  ⟨3416354,3708175⟩,
  ⟨3416304,3708130⟩,
  ⟨3416255,3708085⟩,
  ⟨3416205,3708040⟩,
  ⟨3416156,3707996⟩,
  ⟨3416106,3707951⟩,
  ⟨3416057,3707906⟩,
  ⟨3416007,3707861⟩,
  ⟨3415958,3707816⟩,
  ⟨3415908,3707772⟩,
  ⟨3415859,3707727⟩,
  ⟨3415810,3707682⟩,
  ⟨3415760,3707637⟩,
  ⟨3415711,3707592⟩,
  ⟨3415661,3707548⟩,
  ⟨3415612,3707503⟩,
  ⟨3415562,3707458⟩,
  ⟨3415513,3707413⟩,
  ⟨3415463,3707368⟩,
  ⟨3415414,3707324⟩,
  ⟨3415365,3707279⟩,
  ⟨3415315,3707234⟩,
  ⟨3415266,3707189⟩,
  ⟨3415216,3707145⟩,
  ⟨3415167,3707100⟩,
  ⟨3415117,3707055⟩,
  ⟨3415068,3707010⟩,
  ⟨3415019,3706965⟩,
  ⟨3414969,3706921⟩,
  ⟨3414920,3706876⟩,
  ⟨3414870,3706831⟩,
  ⟨3414821,3706787⟩
]

theorem screenA213700Block11296_11328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11296 screenA213700Boundary11328 screenA213700Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11296 screenA213700Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11328_11360 : List CellEndpoint := [
  ⟨3414772,3706742⟩,
  ⟨3414722,3706697⟩,
  ⟨3414673,3706652⟩,
  ⟨3414624,3706608⟩,
  ⟨3414574,3706563⟩,
  ⟨3414525,3706518⟩,
  ⟨3414475,3706473⟩,
  ⟨3414426,3706429⟩,
  ⟨3414377,3706384⟩,
  ⟨3414327,3706339⟩,
  ⟨3414278,3706295⟩,
  ⟨3414229,3706250⟩,
  ⟨3414179,3706205⟩,
  ⟨3414130,3706161⟩,
  ⟨3414081,3706116⟩,
  ⟨3414031,3706071⟩,
  ⟨3413982,3706026⟩,
  ⟨3413933,3705982⟩,
  ⟨3413883,3705937⟩,
  ⟨3413834,3705892⟩,
  ⟨3413785,3705848⟩,
  ⟨3413735,3705803⟩,
  ⟨3413686,3705758⟩,
  ⟨3413637,3705714⟩,
  ⟨3413587,3705669⟩,
  ⟨3413538,3705625⟩,
  ⟨3413489,3705580⟩,
  ⟨3413439,3705535⟩,
  ⟨3413390,3705491⟩,
  ⟨3413341,3705446⟩,
  ⟨3413292,3705401⟩,
  ⟨3413242,3705357⟩
]

theorem screenA213700Block11328_11360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11328 screenA213700Boundary11360 screenA213700Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11328 screenA213700Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11360_11392 : List CellEndpoint := [
  ⟨3413193,3705312⟩,
  ⟨3413144,3705267⟩,
  ⟨3413095,3705223⟩,
  ⟨3413045,3705178⟩,
  ⟨3412996,3705134⟩,
  ⟨3412947,3705089⟩,
  ⟨3412898,3705044⟩,
  ⟨3412848,3705000⟩,
  ⟨3412799,3704955⟩,
  ⟨3412750,3704911⟩,
  ⟨3412701,3704866⟩,
  ⟨3412651,3704821⟩,
  ⟨3412602,3704777⟩,
  ⟨3412553,3704732⟩,
  ⟨3412504,3704688⟩,
  ⟨3412454,3704643⟩,
  ⟨3412405,3704599⟩,
  ⟨3412356,3704554⟩,
  ⟨3412307,3704509⟩,
  ⟨3412258,3704465⟩,
  ⟨3412208,3704420⟩,
  ⟨3412159,3704376⟩,
  ⟨3412110,3704331⟩,
  ⟨3412061,3704287⟩,
  ⟨3412012,3704242⟩,
  ⟨3411962,3704198⟩,
  ⟨3411913,3704153⟩,
  ⟨3411864,3704109⟩,
  ⟨3411815,3704064⟩,
  ⟨3411766,3704020⟩,
  ⟨3411717,3703975⟩,
  ⟨3411667,3703930⟩
]

theorem screenA213700Block11360_11392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11360 screenA213700Boundary11392 screenA213700Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11360 screenA213700Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11392_11424 : List CellEndpoint := [
  ⟨3411618,3703886⟩,
  ⟨3411569,3703841⟩,
  ⟨3411520,3703797⟩,
  ⟨3411471,3703752⟩,
  ⟨3411422,3703708⟩,
  ⟨3411372,3703663⟩,
  ⟨3411323,3703619⟩,
  ⟨3411274,3703574⟩,
  ⟨3411225,3703530⟩,
  ⟨3411176,3703485⟩,
  ⟨3411127,3703441⟩,
  ⟨3411078,3703397⟩,
  ⟨3411029,3703352⟩,
  ⟨3410979,3703308⟩,
  ⟨3410930,3703263⟩,
  ⟨3410881,3703219⟩,
  ⟨3410832,3703174⟩,
  ⟨3410783,3703130⟩,
  ⟨3410734,3703085⟩,
  ⟨3410685,3703041⟩,
  ⟨3410636,3702996⟩,
  ⟨3410587,3702952⟩,
  ⟨3410537,3702908⟩,
  ⟨3410488,3702863⟩,
  ⟨3410439,3702819⟩,
  ⟨3410390,3702774⟩,
  ⟨3410341,3702730⟩,
  ⟨3410292,3702685⟩,
  ⟨3410243,3702641⟩,
  ⟨3410194,3702597⟩,
  ⟨3410145,3702552⟩,
  ⟨3410096,3702508⟩
]

theorem screenA213700Block11392_11424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11392 screenA213700Boundary11424 screenA213700Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11392 screenA213700Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11424_11456 : List CellEndpoint := [
  ⟨3410047,3702463⟩,
  ⟨3409998,3702419⟩,
  ⟨3409949,3702375⟩,
  ⟨3409900,3702330⟩,
  ⟨3409851,3702286⟩,
  ⟨3409801,3702241⟩,
  ⟨3409752,3702197⟩,
  ⟨3409703,3702153⟩,
  ⟨3409654,3702108⟩,
  ⟨3409605,3702064⟩,
  ⟨3409556,3702019⟩,
  ⟨3409507,3701975⟩,
  ⟨3409458,3701931⟩,
  ⟨3409409,3701886⟩,
  ⟨3409360,3701842⟩,
  ⟨3409311,3701798⟩,
  ⟨3409262,3701753⟩,
  ⟨3409213,3701709⟩,
  ⟨3409164,3701665⟩,
  ⟨3409115,3701620⟩,
  ⟨3409066,3701576⟩,
  ⟨3409017,3701532⟩,
  ⟨3408968,3701487⟩,
  ⟨3408919,3701443⟩,
  ⟨3408870,3701399⟩,
  ⟨3408821,3701354⟩,
  ⟨3408772,3701310⟩,
  ⟨3408723,3701266⟩,
  ⟨3408674,3701221⟩,
  ⟨3408625,3701177⟩,
  ⟨3408576,3701133⟩,
  ⟨3408527,3701088⟩
]

theorem screenA213700Block11424_11456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11424 screenA213700Boundary11456 screenA213700Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11424 screenA213700Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11456_11488 : List CellEndpoint := [
  ⟨3408478,3701044⟩,
  ⟨3408429,3701000⟩,
  ⟨3408381,3700956⟩,
  ⟨3408332,3700911⟩,
  ⟨3408283,3700867⟩,
  ⟨3408234,3700823⟩,
  ⟨3408185,3700778⟩,
  ⟨3408136,3700734⟩,
  ⟨3408087,3700690⟩,
  ⟨3408038,3700646⟩,
  ⟨3407989,3700601⟩,
  ⟨3407940,3700557⟩,
  ⟨3407891,3700513⟩,
  ⟨3407842,3700469⟩,
  ⟨3407793,3700424⟩,
  ⟨3407744,3700380⟩,
  ⟨3407696,3700336⟩,
  ⟨3407647,3700292⟩,
  ⟨3407598,3700247⟩,
  ⟨3407549,3700203⟩,
  ⟨3407500,3700159⟩,
  ⟨3407451,3700115⟩,
  ⟨3407402,3700071⟩,
  ⟨3407353,3700026⟩,
  ⟨3407304,3699982⟩,
  ⟨3407256,3699938⟩,
  ⟨3407207,3699894⟩,
  ⟨3407158,3699849⟩,
  ⟨3407109,3699805⟩,
  ⟨3407060,3699761⟩,
  ⟨3407011,3699717⟩,
  ⟨3406962,3699673⟩
]

theorem screenA213700Block11456_11488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11456 screenA213700Boundary11488 screenA213700Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11456 screenA213700Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11488_11520 : List CellEndpoint := [
  ⟨3406914,3699629⟩,
  ⟨3406865,3699584⟩,
  ⟨3406816,3699540⟩,
  ⟨3406767,3699496⟩,
  ⟨3406718,3699452⟩,
  ⟨3406669,3699408⟩,
  ⟨3406621,3699363⟩,
  ⟨3406572,3699319⟩,
  ⟨3406523,3699275⟩,
  ⟨3406474,3699231⟩,
  ⟨3406425,3699187⟩,
  ⟨3406377,3699143⟩,
  ⟨3406328,3699099⟩,
  ⟨3406279,3699054⟩,
  ⟨3406230,3699010⟩,
  ⟨3406181,3698966⟩,
  ⟨3406133,3698922⟩,
  ⟨3406084,3698878⟩,
  ⟨3406035,3698834⟩,
  ⟨3405986,3698790⟩,
  ⟨3405937,3698745⟩,
  ⟨3405889,3698701⟩,
  ⟨3405840,3698657⟩,
  ⟨3405791,3698613⟩,
  ⟨3405742,3698569⟩,
  ⟨3405694,3698525⟩,
  ⟨3405645,3698481⟩,
  ⟨3405596,3698437⟩,
  ⟨3405547,3698393⟩,
  ⟨3405499,3698349⟩,
  ⟨3405450,3698304⟩,
  ⟨3405401,3698260⟩
]

theorem screenA213700Block11488_11520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11488 screenA213700Boundary11520 screenA213700Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11488 screenA213700Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11520_11552 : List CellEndpoint := [
  ⟨3405352,3698216⟩,
  ⟨3405304,3698172⟩,
  ⟨3405255,3698128⟩,
  ⟨3405206,3698084⟩,
  ⟨3405157,3698040⟩,
  ⟨3405109,3697996⟩,
  ⟨3405060,3697952⟩,
  ⟨3405011,3697908⟩,
  ⟨3404962,3697864⟩,
  ⟨3404914,3697820⟩,
  ⟨3404865,3697776⟩,
  ⟨3404816,3697732⟩,
  ⟨3404768,3697688⟩,
  ⟨3404719,3697644⟩,
  ⟨3404670,3697600⟩,
  ⟨3404622,3697556⟩,
  ⟨3404573,3697512⟩,
  ⟨3404524,3697467⟩,
  ⟨3404476,3697423⟩,
  ⟨3404427,3697379⟩,
  ⟨3404378,3697335⟩,
  ⟨3404330,3697291⟩,
  ⟨3404281,3697247⟩,
  ⟨3404232,3697203⟩,
  ⟨3404184,3697159⟩,
  ⟨3404135,3697115⟩,
  ⟨3404086,3697071⟩,
  ⟨3404038,3697027⟩,
  ⟨3403989,3696983⟩,
  ⟨3403940,3696939⟩,
  ⟨3403892,3696895⟩,
  ⟨3403843,3696852⟩
]

theorem screenA213700Block11520_11552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11520 screenA213700Boundary11552 screenA213700Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11520 screenA213700Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11552_11584 : List CellEndpoint := [
  ⟨3403794,3696808⟩,
  ⟨3403746,3696764⟩,
  ⟨3403697,3696720⟩,
  ⟨3403649,3696676⟩,
  ⟨3403600,3696632⟩,
  ⟨3403551,3696588⟩,
  ⟨3403503,3696544⟩,
  ⟨3403454,3696500⟩,
  ⟨3403405,3696456⟩,
  ⟨3403357,3696412⟩,
  ⟨3403308,3696368⟩,
  ⟨3403260,3696324⟩,
  ⟨3403211,3696280⟩,
  ⟨3403162,3696236⟩,
  ⟨3403114,3696192⟩,
  ⟨3403065,3696148⟩,
  ⟨3403017,3696104⟩,
  ⟨3402968,3696061⟩,
  ⟨3402920,3696017⟩,
  ⟨3402871,3695973⟩,
  ⟨3402822,3695929⟩,
  ⟨3402774,3695885⟩,
  ⟨3402725,3695841⟩,
  ⟨3402677,3695797⟩,
  ⟨3402628,3695753⟩,
  ⟨3402580,3695709⟩,
  ⟨3402531,3695665⟩,
  ⟨3402482,3695622⟩,
  ⟨3402434,3695578⟩,
  ⟨3402385,3695534⟩,
  ⟨3402337,3695490⟩,
  ⟨3402288,3695446⟩
]

theorem screenA213700Block11552_11584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11552 screenA213700Boundary11584 screenA213700Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11552 screenA213700Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11584_11616 : List CellEndpoint := [
  ⟨3402240,3695402⟩,
  ⟨3402191,3695358⟩,
  ⟨3402143,3695314⟩,
  ⟨3402094,3695271⟩,
  ⟨3402046,3695227⟩,
  ⟨3401997,3695183⟩,
  ⟨3401949,3695139⟩,
  ⟨3401900,3695095⟩,
  ⟨3401852,3695051⟩,
  ⟨3401803,3695008⟩,
  ⟨3401755,3694964⟩,
  ⟨3401706,3694920⟩,
  ⟨3401658,3694876⟩,
  ⟨3401609,3694832⟩,
  ⟨3401561,3694788⟩,
  ⟨3401512,3694745⟩,
  ⟨3401464,3694701⟩,
  ⟨3401415,3694657⟩,
  ⟨3401367,3694613⟩,
  ⟨3401318,3694569⟩,
  ⟨3401270,3694526⟩,
  ⟨3401221,3694482⟩,
  ⟨3401173,3694438⟩,
  ⟨3401124,3694394⟩,
  ⟨3401076,3694350⟩,
  ⟨3401027,3694307⟩,
  ⟨3400979,3694263⟩,
  ⟨3400930,3694219⟩,
  ⟨3400882,3694175⟩,
  ⟨3400834,3694132⟩,
  ⟨3400785,3694088⟩,
  ⟨3400737,3694044⟩
]

theorem screenA213700Block11584_11616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11584 screenA213700Boundary11616 screenA213700Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11584 screenA213700Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11616_11648 : List CellEndpoint := [
  ⟨3400688,3694000⟩,
  ⟨3400640,3693957⟩,
  ⟨3400591,3693913⟩,
  ⟨3400543,3693869⟩,
  ⟨3400495,3693825⟩,
  ⟨3400446,3693782⟩,
  ⟨3400398,3693738⟩,
  ⟨3400349,3693694⟩,
  ⟨3400301,3693650⟩,
  ⟨3400253,3693607⟩,
  ⟨3400204,3693563⟩,
  ⟨3400156,3693519⟩,
  ⟨3400107,3693475⟩,
  ⟨3400059,3693432⟩,
  ⟨3400011,3693388⟩,
  ⟨3399962,3693344⟩,
  ⟨3399914,3693301⟩,
  ⟨3399865,3693257⟩,
  ⟨3399817,3693213⟩,
  ⟨3399769,3693169⟩,
  ⟨3399720,3693126⟩,
  ⟨3399672,3693082⟩,
  ⟨3399624,3693038⟩,
  ⟨3399575,3692995⟩,
  ⟨3399527,3692951⟩,
  ⟨3399479,3692907⟩,
  ⟨3399430,3692864⟩,
  ⟨3399382,3692820⟩,
  ⟨3399334,3692776⟩,
  ⟨3399285,3692733⟩,
  ⟨3399237,3692689⟩,
  ⟨3399189,3692645⟩
]

theorem screenA213700Block11616_11648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11616 screenA213700Boundary11648 screenA213700Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11616 screenA213700Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11648_11680 : List CellEndpoint := [
  ⟨3399140,3692602⟩,
  ⟨3399092,3692558⟩,
  ⟨3399044,3692514⟩,
  ⟨3398995,3692471⟩,
  ⟨3398947,3692427⟩,
  ⟨3398899,3692383⟩,
  ⟨3398850,3692340⟩,
  ⟨3398802,3692296⟩,
  ⟨3398754,3692253⟩,
  ⟨3398705,3692209⟩,
  ⟨3398657,3692165⟩,
  ⟨3398609,3692122⟩,
  ⟨3398561,3692078⟩,
  ⟨3398512,3692035⟩,
  ⟨3398464,3691991⟩,
  ⟨3398416,3691947⟩,
  ⟨3398368,3691904⟩,
  ⟨3398319,3691860⟩,
  ⟨3398271,3691817⟩,
  ⟨3398223,3691773⟩,
  ⟨3398174,3691729⟩,
  ⟨3398126,3691686⟩,
  ⟨3398078,3691642⟩,
  ⟨3398030,3691599⟩,
  ⟨3397981,3691555⟩,
  ⟨3397933,3691511⟩,
  ⟨3397885,3691468⟩,
  ⟨3397837,3691424⟩,
  ⟨3397789,3691381⟩,
  ⟨3397740,3691337⟩,
  ⟨3397692,3691294⟩,
  ⟨3397644,3691250⟩
]

theorem screenA213700Block11648_11680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11648 screenA213700Boundary11680 screenA213700Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11648 screenA213700Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11680_11712 : List CellEndpoint := [
  ⟨3397596,3691207⟩,
  ⟨3397547,3691163⟩,
  ⟨3397499,3691119⟩,
  ⟨3397451,3691076⟩,
  ⟨3397403,3691032⟩,
  ⟨3397355,3690989⟩,
  ⟨3397306,3690945⟩,
  ⟨3397258,3690902⟩,
  ⟨3397210,3690858⟩,
  ⟨3397162,3690815⟩,
  ⟨3397114,3690771⟩,
  ⟨3397065,3690728⟩,
  ⟨3397017,3690684⟩,
  ⟨3396969,3690641⟩,
  ⟨3396921,3690597⟩,
  ⟨3396873,3690554⟩,
  ⟨3396824,3690510⟩,
  ⟨3396776,3690467⟩,
  ⟨3396728,3690423⟩,
  ⟨3396680,3690380⟩,
  ⟨3396632,3690336⟩,
  ⟨3396584,3690293⟩,
  ⟨3396536,3690249⟩,
  ⟨3396487,3690206⟩,
  ⟨3396439,3690162⟩,
  ⟨3396391,3690119⟩,
  ⟨3396343,3690075⟩,
  ⟨3396295,3690032⟩,
  ⟨3396247,3689988⟩,
  ⟨3396199,3689945⟩,
  ⟨3396150,3689902⟩,
  ⟨3396102,3689858⟩
]

theorem screenA213700Block11680_11712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11680 screenA213700Boundary11712 screenA213700Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11680 screenA213700Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11712_11744 : List CellEndpoint := [
  ⟨3396054,3689815⟩,
  ⟨3396006,3689771⟩,
  ⟨3395958,3689728⟩,
  ⟨3395910,3689684⟩,
  ⟨3395862,3689641⟩,
  ⟨3395814,3689598⟩,
  ⟨3395765,3689554⟩,
  ⟨3395717,3689511⟩,
  ⟨3395669,3689467⟩,
  ⟨3395621,3689424⟩,
  ⟨3395573,3689380⟩,
  ⟨3395525,3689337⟩,
  ⟨3395477,3689294⟩,
  ⟨3395429,3689250⟩,
  ⟨3395381,3689207⟩,
  ⟨3395333,3689163⟩,
  ⟨3395285,3689120⟩,
  ⟨3395236,3689077⟩,
  ⟨3395188,3689033⟩,
  ⟨3395140,3688990⟩,
  ⟨3395092,3688946⟩,
  ⟨3395044,3688903⟩,
  ⟨3394996,3688860⟩,
  ⟨3394948,3688816⟩,
  ⟨3394900,3688773⟩,
  ⟨3394852,3688730⟩,
  ⟨3394804,3688686⟩,
  ⟨3394756,3688643⟩,
  ⟨3394708,3688600⟩,
  ⟨3394660,3688556⟩,
  ⟨3394612,3688513⟩,
  ⟨3394564,3688470⟩
]

theorem screenA213700Block11712_11744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11712 screenA213700Boundary11744 screenA213700Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11712 screenA213700Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11744_11776 : List CellEndpoint := [
  ⟨3394516,3688426⟩,
  ⟨3394468,3688383⟩,
  ⟨3394420,3688340⟩,
  ⟨3394372,3688296⟩,
  ⟨3394324,3688253⟩,
  ⟨3394276,3688210⟩,
  ⟨3394228,3688166⟩,
  ⟨3394180,3688123⟩,
  ⟨3394132,3688080⟩,
  ⟨3394084,3688036⟩,
  ⟨3394036,3687993⟩,
  ⟨3393988,3687950⟩,
  ⟨3393940,3687906⟩,
  ⟨3393892,3687863⟩,
  ⟨3393844,3687820⟩,
  ⟨3393796,3687776⟩,
  ⟨3393748,3687733⟩,
  ⟨3393700,3687690⟩,
  ⟨3393652,3687647⟩,
  ⟨3393604,3687603⟩,
  ⟨3393556,3687560⟩,
  ⟨3393508,3687517⟩,
  ⟨3393460,3687474⟩,
  ⟨3393412,3687430⟩,
  ⟨3393364,3687387⟩,
  ⟨3393316,3687344⟩,
  ⟨3393268,3687300⟩,
  ⟨3393220,3687257⟩,
  ⟨3393173,3687214⟩,
  ⟨3393125,3687171⟩,
  ⟨3393077,3687127⟩,
  ⟨3393029,3687084⟩
]

theorem screenA213700Block11744_11776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11744 screenA213700Boundary11776 screenA213700Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11744 screenA213700Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11264_11328 : List CellEndpoint := screenA213700Rows11264_11296++screenA213700Rows11296_11328
theorem screenA213700Block11264_11328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary11328 screenA213700Rows11264_11328 :=
  screenA213700Block11264_11296.append screenA213700Block11296_11328

def screenA213700Rows11328_11392 : List CellEndpoint := screenA213700Rows11328_11360++screenA213700Rows11360_11392
theorem screenA213700Block11328_11392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11328 screenA213700Boundary11392 screenA213700Rows11328_11392 :=
  screenA213700Block11328_11360.append screenA213700Block11360_11392

def screenA213700Rows11264_11392 : List CellEndpoint := screenA213700Rows11264_11328++screenA213700Rows11328_11392
theorem screenA213700Block11264_11392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary11392 screenA213700Rows11264_11392 :=
  screenA213700Block11264_11328.append screenA213700Block11328_11392

def screenA213700Rows11392_11456 : List CellEndpoint := screenA213700Rows11392_11424++screenA213700Rows11424_11456
theorem screenA213700Block11392_11456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11392 screenA213700Boundary11456 screenA213700Rows11392_11456 :=
  screenA213700Block11392_11424.append screenA213700Block11424_11456

def screenA213700Rows11456_11520 : List CellEndpoint := screenA213700Rows11456_11488++screenA213700Rows11488_11520
theorem screenA213700Block11456_11520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11456 screenA213700Boundary11520 screenA213700Rows11456_11520 :=
  screenA213700Block11456_11488.append screenA213700Block11488_11520

def screenA213700Rows11392_11520 : List CellEndpoint := screenA213700Rows11392_11456++screenA213700Rows11456_11520
theorem screenA213700Block11392_11520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11392 screenA213700Boundary11520 screenA213700Rows11392_11520 :=
  screenA213700Block11392_11456.append screenA213700Block11456_11520

def screenA213700Rows11264_11520 : List CellEndpoint := screenA213700Rows11264_11392++screenA213700Rows11392_11520
theorem screenA213700Block11264_11520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary11520 screenA213700Rows11264_11520 :=
  screenA213700Block11264_11392.append screenA213700Block11392_11520

def screenA213700Rows11520_11584 : List CellEndpoint := screenA213700Rows11520_11552++screenA213700Rows11552_11584
theorem screenA213700Block11520_11584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11520 screenA213700Boundary11584 screenA213700Rows11520_11584 :=
  screenA213700Block11520_11552.append screenA213700Block11552_11584

def screenA213700Rows11584_11648 : List CellEndpoint := screenA213700Rows11584_11616++screenA213700Rows11616_11648
theorem screenA213700Block11584_11648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11584 screenA213700Boundary11648 screenA213700Rows11584_11648 :=
  screenA213700Block11584_11616.append screenA213700Block11616_11648

def screenA213700Rows11520_11648 : List CellEndpoint := screenA213700Rows11520_11584++screenA213700Rows11584_11648
theorem screenA213700Block11520_11648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11520 screenA213700Boundary11648 screenA213700Rows11520_11648 :=
  screenA213700Block11520_11584.append screenA213700Block11584_11648

def screenA213700Rows11648_11712 : List CellEndpoint := screenA213700Rows11648_11680++screenA213700Rows11680_11712
theorem screenA213700Block11648_11712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11648 screenA213700Boundary11712 screenA213700Rows11648_11712 :=
  screenA213700Block11648_11680.append screenA213700Block11680_11712

def screenA213700Rows11712_11776 : List CellEndpoint := screenA213700Rows11712_11744++screenA213700Rows11744_11776
theorem screenA213700Block11712_11776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11712 screenA213700Boundary11776 screenA213700Rows11712_11776 :=
  screenA213700Block11712_11744.append screenA213700Block11744_11776

def screenA213700Rows11648_11776 : List CellEndpoint := screenA213700Rows11648_11712++screenA213700Rows11712_11776
theorem screenA213700Block11648_11776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11648 screenA213700Boundary11776 screenA213700Rows11648_11776 :=
  screenA213700Block11648_11712.append screenA213700Block11712_11776

def screenA213700Rows11520_11776 : List CellEndpoint := screenA213700Rows11520_11648++screenA213700Rows11648_11776
theorem screenA213700Block11520_11776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11520 screenA213700Boundary11776 screenA213700Rows11520_11776 :=
  screenA213700Block11520_11648.append screenA213700Block11648_11776

def screenA213700Rows11264_11776 : List CellEndpoint := screenA213700Rows11264_11520++screenA213700Rows11520_11776
theorem screenA213700Block11264_11776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary11776 screenA213700Rows11264_11776 :=
  screenA213700Block11264_11520.append screenA213700Block11520_11776

end V8.RealModel.ScreenGrid
