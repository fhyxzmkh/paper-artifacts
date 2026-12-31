import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows11264_11296 : List CellEndpoint := [
  ⟨3673802,3948215⟩,
  ⟨3673756,3948172⟩,
  ⟨3673710,3948130⟩,
  ⟨3673663,3948087⟩,
  ⟨3673617,3948045⟩,
  ⟨3673570,3948002⟩,
  ⟨3673524,3947960⟩,
  ⟨3673477,3947917⟩,
  ⟨3673431,3947875⟩,
  ⟨3673384,3947832⟩,
  ⟨3673338,3947790⟩,
  ⟨3673291,3947747⟩,
  ⟨3673245,3947705⟩,
  ⟨3673198,3947662⟩,
  ⟨3673152,3947620⟩,
  ⟨3673106,3947577⟩,
  ⟨3673059,3947535⟩,
  ⟨3673013,3947492⟩,
  ⟨3672966,3947450⟩,
  ⟨3672920,3947407⟩,
  ⟨3672874,3947365⟩,
  ⟨3672827,3947323⟩,
  ⟨3672781,3947280⟩,
  ⟨3672734,3947238⟩,
  ⟨3672688,3947195⟩,
  ⟨3672641,3947153⟩,
  ⟨3672595,3947110⟩,
  ⟨3672549,3947068⟩,
  ⟨3672502,3947026⟩,
  ⟨3672456,3946983⟩,
  ⟨3672410,3946941⟩,
  ⟨3672363,3946898⟩
]

theorem screenB531900Block11264_11296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary11296 screenB531900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11264 screenB531900Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11296_11328 : List CellEndpoint := [
  ⟨3672317,3946856⟩,
  ⟨3672270,3946813⟩,
  ⟨3672224,3946771⟩,
  ⟨3672178,3946729⟩,
  ⟨3672131,3946686⟩,
  ⟨3672085,3946644⟩,
  ⟨3672039,3946602⟩,
  ⟨3671992,3946559⟩,
  ⟨3671946,3946517⟩,
  ⟨3671900,3946474⟩,
  ⟨3671853,3946432⟩,
  ⟨3671807,3946390⟩,
  ⟨3671761,3946347⟩,
  ⟨3671714,3946305⟩,
  ⟨3671668,3946263⟩,
  ⟨3671622,3946220⟩,
  ⟨3671575,3946178⟩,
  ⟨3671529,3946135⟩,
  ⟨3671483,3946093⟩,
  ⟨3671436,3946051⟩,
  ⟨3671390,3946008⟩,
  ⟨3671344,3945966⟩,
  ⟨3671297,3945924⟩,
  ⟨3671251,3945881⟩,
  ⟨3671205,3945839⟩,
  ⟨3671158,3945797⟩,
  ⟨3671112,3945754⟩,
  ⟨3671066,3945712⟩,
  ⟨3671020,3945670⟩,
  ⟨3670973,3945627⟩,
  ⟨3670927,3945585⟩,
  ⟨3670881,3945543⟩
]

theorem screenB531900Block11296_11328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11296 screenB531900Boundary11328 screenB531900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11296 screenB531900Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11328_11360 : List CellEndpoint := [
  ⟨3670834,3945501⟩,
  ⟨3670788,3945458⟩,
  ⟨3670742,3945416⟩,
  ⟨3670696,3945374⟩,
  ⟨3670649,3945331⟩,
  ⟨3670603,3945289⟩,
  ⟨3670557,3945247⟩,
  ⟨3670511,3945205⟩,
  ⟨3670464,3945162⟩,
  ⟨3670418,3945120⟩,
  ⟨3670372,3945078⟩,
  ⟨3670326,3945035⟩,
  ⟨3670279,3944993⟩,
  ⟨3670233,3944951⟩,
  ⟨3670187,3944909⟩,
  ⟨3670141,3944866⟩,
  ⟨3670094,3944824⟩,
  ⟨3670048,3944782⟩,
  ⟨3670002,3944740⟩,
  ⟨3669956,3944697⟩,
  ⟨3669910,3944655⟩,
  ⟨3669863,3944613⟩,
  ⟨3669817,3944571⟩,
  ⟨3669771,3944528⟩,
  ⟨3669725,3944486⟩,
  ⟨3669679,3944444⟩,
  ⟨3669632,3944402⟩,
  ⟨3669586,3944360⟩,
  ⟨3669540,3944317⟩,
  ⟨3669494,3944275⟩,
  ⟨3669448,3944233⟩,
  ⟨3669401,3944191⟩
]

theorem screenB531900Block11328_11360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11328 screenB531900Boundary11360 screenB531900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11328 screenB531900Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11360_11392 : List CellEndpoint := [
  ⟨3669355,3944149⟩,
  ⟨3669309,3944106⟩,
  ⟨3669263,3944064⟩,
  ⟨3669217,3944022⟩,
  ⟨3669171,3943980⟩,
  ⟨3669124,3943938⟩,
  ⟨3669078,3943895⟩,
  ⟨3669032,3943853⟩,
  ⟨3668986,3943811⟩,
  ⟨3668940,3943769⟩,
  ⟨3668894,3943727⟩,
  ⟨3668848,3943685⟩,
  ⟨3668801,3943642⟩,
  ⟨3668755,3943600⟩,
  ⟨3668709,3943558⟩,
  ⟨3668663,3943516⟩,
  ⟨3668617,3943474⟩,
  ⟨3668571,3943432⟩,
  ⟨3668525,3943390⟩,
  ⟨3668479,3943347⟩,
  ⟨3668433,3943305⟩,
  ⟨3668386,3943263⟩,
  ⟨3668340,3943221⟩,
  ⟨3668294,3943179⟩,
  ⟨3668248,3943137⟩,
  ⟨3668202,3943095⟩,
  ⟨3668156,3943053⟩,
  ⟨3668110,3943011⟩,
  ⟨3668064,3942968⟩,
  ⟨3668018,3942926⟩,
  ⟨3667972,3942884⟩,
  ⟨3667926,3942842⟩
]

theorem screenB531900Block11360_11392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11360 screenB531900Boundary11392 screenB531900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11360 screenB531900Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11392_11424 : List CellEndpoint := [
  ⟨3667880,3942800⟩,
  ⟨3667833,3942758⟩,
  ⟨3667787,3942716⟩,
  ⟨3667741,3942674⟩,
  ⟨3667695,3942632⟩,
  ⟨3667649,3942590⟩,
  ⟨3667603,3942548⟩,
  ⟨3667557,3942505⟩,
  ⟨3667511,3942463⟩,
  ⟨3667465,3942421⟩,
  ⟨3667419,3942379⟩,
  ⟨3667373,3942337⟩,
  ⟨3667327,3942295⟩,
  ⟨3667281,3942253⟩,
  ⟨3667235,3942211⟩,
  ⟨3667189,3942169⟩,
  ⟨3667143,3942127⟩,
  ⟨3667097,3942085⟩,
  ⟨3667051,3942043⟩,
  ⟨3667005,3942001⟩,
  ⟨3666959,3941959⟩,
  ⟨3666913,3941917⟩,
  ⟨3666867,3941875⟩,
  ⟨3666821,3941833⟩,
  ⟨3666775,3941791⟩,
  ⟨3666729,3941749⟩,
  ⟨3666683,3941707⟩,
  ⟨3666637,3941665⟩,
  ⟨3666591,3941623⟩,
  ⟨3666545,3941581⟩,
  ⟨3666499,3941539⟩,
  ⟨3666453,3941497⟩
]

theorem screenB531900Block11392_11424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11392 screenB531900Boundary11424 screenB531900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11392 screenB531900Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11424_11456 : List CellEndpoint := [
  ⟨3666407,3941455⟩,
  ⟨3666361,3941413⟩,
  ⟨3666315,3941371⟩,
  ⟨3666269,3941329⟩,
  ⟨3666223,3941287⟩,
  ⟨3666177,3941245⟩,
  ⟨3666131,3941203⟩,
  ⟨3666086,3941161⟩,
  ⟨3666040,3941119⟩,
  ⟨3665994,3941077⟩,
  ⟨3665948,3941035⟩,
  ⟨3665902,3940993⟩,
  ⟨3665856,3940951⟩,
  ⟨3665810,3940909⟩,
  ⟨3665764,3940867⟩,
  ⟨3665718,3940825⟩,
  ⟨3665672,3940783⟩,
  ⟨3665626,3940742⟩,
  ⟨3665580,3940700⟩,
  ⟨3665534,3940658⟩,
  ⟨3665489,3940616⟩,
  ⟨3665443,3940574⟩,
  ⟨3665397,3940532⟩,
  ⟨3665351,3940490⟩,
  ⟨3665305,3940448⟩,
  ⟨3665259,3940406⟩,
  ⟨3665213,3940364⟩,
  ⟨3665167,3940322⟩,
  ⟨3665121,3940281⟩,
  ⟨3665076,3940239⟩,
  ⟨3665030,3940197⟩,
  ⟨3664984,3940155⟩
]

theorem screenB531900Block11424_11456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11424 screenB531900Boundary11456 screenB531900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11424 screenB531900Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11456_11488 : List CellEndpoint := [
  ⟨3664938,3940113⟩,
  ⟨3664892,3940071⟩,
  ⟨3664846,3940029⟩,
  ⟨3664800,3939987⟩,
  ⟨3664755,3939945⟩,
  ⟨3664709,3939904⟩,
  ⟨3664663,3939862⟩,
  ⟨3664617,3939820⟩,
  ⟨3664571,3939778⟩,
  ⟨3664525,3939736⟩,
  ⟨3664479,3939694⟩,
  ⟨3664434,3939652⟩,
  ⟨3664388,3939611⟩,
  ⟨3664342,3939569⟩,
  ⟨3664296,3939527⟩,
  ⟨3664250,3939485⟩,
  ⟨3664205,3939443⟩,
  ⟨3664159,3939401⟩,
  ⟨3664113,3939360⟩,
  ⟨3664067,3939318⟩,
  ⟨3664021,3939276⟩,
  ⟨3663976,3939234⟩,
  ⟨3663930,3939192⟩,
  ⟨3663884,3939151⟩,
  ⟨3663838,3939109⟩,
  ⟨3663792,3939067⟩,
  ⟨3663747,3939025⟩,
  ⟨3663701,3938983⟩,
  ⟨3663655,3938942⟩,
  ⟨3663609,3938900⟩,
  ⟨3663563,3938858⟩,
  ⟨3663518,3938816⟩
]

theorem screenB531900Block11456_11488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11456 screenB531900Boundary11488 screenB531900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11456 screenB531900Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11488_11520 : List CellEndpoint := [
  ⟨3663472,3938774⟩,
  ⟨3663426,3938733⟩,
  ⟨3663380,3938691⟩,
  ⟨3663335,3938649⟩,
  ⟨3663289,3938607⟩,
  ⟨3663243,3938566⟩,
  ⟨3663197,3938524⟩,
  ⟨3663152,3938482⟩,
  ⟨3663106,3938440⟩,
  ⟨3663060,3938399⟩,
  ⟨3663015,3938357⟩,
  ⟨3662969,3938315⟩,
  ⟨3662923,3938273⟩,
  ⟨3662877,3938232⟩,
  ⟨3662832,3938190⟩,
  ⟨3662786,3938148⟩,
  ⟨3662740,3938106⟩,
  ⟨3662695,3938065⟩,
  ⟨3662649,3938023⟩,
  ⟨3662603,3937981⟩,
  ⟨3662557,3937940⟩,
  ⟨3662512,3937898⟩,
  ⟨3662466,3937856⟩,
  ⟨3662420,3937814⟩,
  ⟨3662375,3937773⟩,
  ⟨3662329,3937731⟩,
  ⟨3662283,3937689⟩,
  ⟨3662238,3937648⟩,
  ⟨3662192,3937606⟩,
  ⟨3662146,3937564⟩,
  ⟨3662101,3937523⟩,
  ⟨3662055,3937481⟩
]

theorem screenB531900Block11488_11520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11488 screenB531900Boundary11520 screenB531900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11488 screenB531900Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11520_11552 : List CellEndpoint := [
  ⟨3662009,3937439⟩,
  ⟨3661964,3937398⟩,
  ⟨3661918,3937356⟩,
  ⟨3661872,3937314⟩,
  ⟨3661827,3937273⟩,
  ⟨3661781,3937231⟩,
  ⟨3661735,3937189⟩,
  ⟨3661690,3937148⟩,
  ⟨3661644,3937106⟩,
  ⟨3661599,3937064⟩,
  ⟨3661553,3937023⟩,
  ⟨3661507,3936981⟩,
  ⟨3661462,3936939⟩,
  ⟨3661416,3936898⟩,
  ⟨3661371,3936856⟩,
  ⟨3661325,3936815⟩,
  ⟨3661279,3936773⟩,
  ⟨3661234,3936731⟩,
  ⟨3661188,3936690⟩,
  ⟨3661143,3936648⟩,
  ⟨3661097,3936606⟩,
  ⟨3661051,3936565⟩,
  ⟨3661006,3936523⟩,
  ⟨3660960,3936482⟩,
  ⟨3660915,3936440⟩,
  ⟨3660869,3936398⟩,
  ⟨3660823,3936357⟩,
  ⟨3660778,3936315⟩,
  ⟨3660732,3936274⟩,
  ⟨3660687,3936232⟩,
  ⟨3660641,3936191⟩,
  ⟨3660596,3936149⟩
]

theorem screenB531900Block11520_11552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11520 screenB531900Boundary11552 screenB531900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11520 screenB531900Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11552_11584 : List CellEndpoint := [
  ⟨3660550,3936107⟩,
  ⟨3660505,3936066⟩,
  ⟨3660459,3936024⟩,
  ⟨3660413,3935983⟩,
  ⟨3660368,3935941⟩,
  ⟨3660322,3935900⟩,
  ⟨3660277,3935858⟩,
  ⟨3660231,3935816⟩,
  ⟨3660186,3935775⟩,
  ⟨3660140,3935733⟩,
  ⟨3660095,3935692⟩,
  ⟨3660049,3935650⟩,
  ⟨3660004,3935609⟩,
  ⟨3659958,3935567⟩,
  ⟨3659913,3935526⟩,
  ⟨3659867,3935484⟩,
  ⟨3659822,3935443⟩,
  ⟨3659776,3935401⟩,
  ⟨3659731,3935360⟩,
  ⟨3659685,3935318⟩,
  ⟨3659640,3935277⟩,
  ⟨3659594,3935235⟩,
  ⟨3659549,3935194⟩,
  ⟨3659503,3935152⟩,
  ⟨3659458,3935111⟩,
  ⟨3659412,3935069⟩,
  ⟨3659367,3935028⟩,
  ⟨3659321,3934986⟩,
  ⟨3659276,3934945⟩,
  ⟨3659230,3934903⟩,
  ⟨3659185,3934862⟩,
  ⟨3659139,3934820⟩
]

theorem screenB531900Block11552_11584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11552 screenB531900Boundary11584 screenB531900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11552 screenB531900Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11584_11616 : List CellEndpoint := [
  ⟨3659094,3934779⟩,
  ⟨3659048,3934737⟩,
  ⟨3659003,3934696⟩,
  ⟨3658957,3934654⟩,
  ⟨3658912,3934613⟩,
  ⟨3658867,3934571⟩,
  ⟨3658821,3934530⟩,
  ⟨3658776,3934489⟩,
  ⟨3658730,3934447⟩,
  ⟨3658685,3934406⟩,
  ⟨3658639,3934364⟩,
  ⟨3658594,3934323⟩,
  ⟨3658549,3934281⟩,
  ⟨3658503,3934240⟩,
  ⟨3658458,3934198⟩,
  ⟨3658412,3934157⟩,
  ⟨3658367,3934116⟩,
  ⟨3658321,3934074⟩,
  ⟨3658276,3934033⟩,
  ⟨3658231,3933991⟩,
  ⟨3658185,3933950⟩,
  ⟨3658140,3933909⟩,
  ⟨3658094,3933867⟩,
  ⟨3658049,3933826⟩,
  ⟨3658004,3933784⟩,
  ⟨3657958,3933743⟩,
  ⟨3657913,3933702⟩,
  ⟨3657868,3933660⟩,
  ⟨3657822,3933619⟩,
  ⟨3657777,3933577⟩,
  ⟨3657731,3933536⟩,
  ⟨3657686,3933495⟩
]

theorem screenB531900Block11584_11616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11584 screenB531900Boundary11616 screenB531900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11584 screenB531900Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11616_11648 : List CellEndpoint := [
  ⟨3657641,3933453⟩,
  ⟨3657595,3933412⟩,
  ⟨3657550,3933371⟩,
  ⟨3657505,3933329⟩,
  ⟨3657459,3933288⟩,
  ⟨3657414,3933247⟩,
  ⟨3657369,3933205⟩,
  ⟨3657323,3933164⟩,
  ⟨3657278,3933123⟩,
  ⟨3657233,3933081⟩,
  ⟨3657187,3933040⟩,
  ⟨3657142,3932999⟩,
  ⟨3657097,3932957⟩,
  ⟨3657051,3932916⟩,
  ⟨3657006,3932875⟩,
  ⟨3656961,3932833⟩,
  ⟨3656915,3932792⟩,
  ⟨3656870,3932751⟩,
  ⟨3656825,3932709⟩,
  ⟨3656779,3932668⟩,
  ⟨3656734,3932627⟩,
  ⟨3656689,3932585⟩,
  ⟨3656644,3932544⟩,
  ⟨3656598,3932503⟩,
  ⟨3656553,3932461⟩,
  ⟨3656508,3932420⟩,
  ⟨3656462,3932379⟩,
  ⟨3656417,3932338⟩,
  ⟨3656372,3932296⟩,
  ⟨3656327,3932255⟩,
  ⟨3656281,3932214⟩,
  ⟨3656236,3932173⟩
]

theorem screenB531900Block11616_11648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11616 screenB531900Boundary11648 screenB531900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11616 screenB531900Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11648_11680 : List CellEndpoint := [
  ⟨3656191,3932131⟩,
  ⟨3656146,3932090⟩,
  ⟨3656100,3932049⟩,
  ⟨3656055,3932007⟩,
  ⟨3656010,3931966⟩,
  ⟨3655965,3931925⟩,
  ⟨3655919,3931884⟩,
  ⟨3655874,3931842⟩,
  ⟨3655829,3931801⟩,
  ⟨3655784,3931760⟩,
  ⟨3655738,3931719⟩,
  ⟨3655693,3931678⟩,
  ⟨3655648,3931636⟩,
  ⟨3655603,3931595⟩,
  ⟨3655558,3931554⟩,
  ⟨3655512,3931513⟩,
  ⟨3655467,3931471⟩,
  ⟨3655422,3931430⟩,
  ⟨3655377,3931389⟩,
  ⟨3655332,3931348⟩,
  ⟨3655286,3931307⟩,
  ⟨3655241,3931265⟩,
  ⟨3655196,3931224⟩,
  ⟨3655151,3931183⟩,
  ⟨3655106,3931142⟩,
  ⟨3655060,3931101⟩,
  ⟨3655015,3931059⟩,
  ⟨3654970,3931018⟩,
  ⟨3654925,3930977⟩,
  ⟨3654880,3930936⟩,
  ⟨3654835,3930895⟩,
  ⟨3654789,3930854⟩
]

theorem screenB531900Block11648_11680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11648 screenB531900Boundary11680 screenB531900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11648 screenB531900Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11680_11712 : List CellEndpoint := [
  ⟨3654744,3930812⟩,
  ⟨3654699,3930771⟩,
  ⟨3654654,3930730⟩,
  ⟨3654609,3930689⟩,
  ⟨3654564,3930648⟩,
  ⟨3654519,3930607⟩,
  ⟨3654473,3930565⟩,
  ⟨3654428,3930524⟩,
  ⟨3654383,3930483⟩,
  ⟨3654338,3930442⟩,
  ⟨3654293,3930401⟩,
  ⟨3654248,3930360⟩,
  ⟨3654203,3930319⟩,
  ⟨3654158,3930278⟩,
  ⟨3654112,3930236⟩,
  ⟨3654067,3930195⟩,
  ⟨3654022,3930154⟩,
  ⟨3653977,3930113⟩,
  ⟨3653932,3930072⟩,
  ⟨3653887,3930031⟩,
  ⟨3653842,3929990⟩,
  ⟨3653797,3929949⟩,
  ⟨3653752,3929908⟩,
  ⟨3653707,3929866⟩,
  ⟨3653661,3929825⟩,
  ⟨3653616,3929784⟩,
  ⟨3653571,3929743⟩,
  ⟨3653526,3929702⟩,
  ⟨3653481,3929661⟩,
  ⟨3653436,3929620⟩,
  ⟨3653391,3929579⟩,
  ⟨3653346,3929538⟩
]

theorem screenB531900Block11680_11712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11680 screenB531900Boundary11712 screenB531900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11680 screenB531900Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11712_11744 : List CellEndpoint := [
  ⟨3653301,3929497⟩,
  ⟨3653256,3929456⟩,
  ⟨3653211,3929415⟩,
  ⟨3653166,3929374⟩,
  ⟨3653121,3929332⟩,
  ⟨3653076,3929291⟩,
  ⟨3653031,3929250⟩,
  ⟨3652986,3929209⟩,
  ⟨3652940,3929168⟩,
  ⟨3652895,3929127⟩,
  ⟨3652850,3929086⟩,
  ⟨3652805,3929045⟩,
  ⟨3652760,3929004⟩,
  ⟨3652715,3928963⟩,
  ⟨3652670,3928922⟩,
  ⟨3652625,3928881⟩,
  ⟨3652580,3928840⟩,
  ⟨3652535,3928799⟩,
  ⟨3652490,3928758⟩,
  ⟨3652445,3928717⟩,
  ⟨3652400,3928676⟩,
  ⟨3652355,3928635⟩,
  ⟨3652310,3928594⟩,
  ⟨3652265,3928553⟩,
  ⟨3652220,3928512⟩,
  ⟨3652175,3928471⟩,
  ⟨3652130,3928430⟩,
  ⟨3652085,3928389⟩,
  ⟨3652040,3928348⟩,
  ⟨3651995,3928307⟩,
  ⟨3651950,3928266⟩,
  ⟨3651905,3928225⟩
]

theorem screenB531900Block11712_11744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11712 screenB531900Boundary11744 screenB531900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11712 screenB531900Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11744_11776 : List CellEndpoint := [
  ⟨3651860,3928184⟩,
  ⟨3651815,3928143⟩,
  ⟨3651770,3928102⟩,
  ⟨3651725,3928061⟩,
  ⟨3651681,3928020⟩,
  ⟨3651636,3927979⟩,
  ⟨3651591,3927939⟩,
  ⟨3651546,3927898⟩,
  ⟨3651501,3927857⟩,
  ⟨3651456,3927816⟩,
  ⟨3651411,3927775⟩,
  ⟨3651366,3927734⟩,
  ⟨3651321,3927693⟩,
  ⟨3651276,3927652⟩,
  ⟨3651231,3927611⟩,
  ⟨3651186,3927570⟩,
  ⟨3651141,3927529⟩,
  ⟨3651096,3927488⟩,
  ⟨3651051,3927447⟩,
  ⟨3651007,3927406⟩,
  ⟨3650962,3927366⟩,
  ⟨3650917,3927325⟩,
  ⟨3650872,3927284⟩,
  ⟨3650827,3927243⟩,
  ⟨3650782,3927202⟩,
  ⟨3650737,3927161⟩,
  ⟨3650692,3927120⟩,
  ⟨3650647,3927079⟩,
  ⟨3650603,3927038⟩,
  ⟨3650558,3926998⟩,
  ⟨3650513,3926957⟩,
  ⟨3650468,3926916⟩
]

theorem screenB531900Block11744_11776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11744 screenB531900Boundary11776 screenB531900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11744 screenB531900Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11776_11808 : List CellEndpoint := [
  ⟨3650423,3926875⟩,
  ⟨3650378,3926834⟩,
  ⟨3650333,3926793⟩,
  ⟨3650288,3926752⟩,
  ⟨3650244,3926712⟩,
  ⟨3650199,3926671⟩,
  ⟨3650154,3926630⟩,
  ⟨3650109,3926589⟩,
  ⟨3650064,3926548⟩,
  ⟨3650019,3926507⟩,
  ⟨3649974,3926466⟩,
  ⟨3649930,3926426⟩,
  ⟨3649885,3926385⟩,
  ⟨3649840,3926344⟩,
  ⟨3649795,3926303⟩,
  ⟨3649750,3926262⟩,
  ⟨3649706,3926221⟩,
  ⟨3649661,3926181⟩,
  ⟨3649616,3926140⟩,
  ⟨3649571,3926099⟩,
  ⟨3649526,3926058⟩,
  ⟨3649481,3926017⟩,
  ⟨3649437,3925977⟩,
  ⟨3649392,3925936⟩,
  ⟨3649347,3925895⟩,
  ⟨3649302,3925854⟩,
  ⟨3649258,3925813⟩,
  ⟨3649213,3925773⟩,
  ⟨3649168,3925732⟩,
  ⟨3649123,3925691⟩,
  ⟨3649078,3925650⟩,
  ⟨3649034,3925610⟩
]

theorem screenB531900Block11776_11808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11776 screenB531900Boundary11808 screenB531900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11776 screenB531900Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11808_11840 : List CellEndpoint := [
  ⟨3648989,3925569⟩,
  ⟨3648944,3925528⟩,
  ⟨3648899,3925487⟩,
  ⟨3648855,3925447⟩,
  ⟨3648810,3925406⟩,
  ⟨3648765,3925365⟩,
  ⟨3648720,3925324⟩,
  ⟨3648676,3925284⟩,
  ⟨3648631,3925243⟩,
  ⟨3648586,3925202⟩,
  ⟨3648541,3925161⟩,
  ⟨3648497,3925121⟩,
  ⟨3648452,3925080⟩,
  ⟨3648407,3925039⟩,
  ⟨3648362,3924998⟩,
  ⟨3648318,3924958⟩,
  ⟨3648273,3924917⟩,
  ⟨3648228,3924876⟩,
  ⟨3648184,3924835⟩,
  ⟨3648139,3924795⟩,
  ⟨3648094,3924754⟩,
  ⟨3648049,3924713⟩,
  ⟨3648005,3924673⟩,
  ⟨3647960,3924632⟩,
  ⟨3647915,3924591⟩,
  ⟨3647871,3924551⟩,
  ⟨3647826,3924510⟩,
  ⟨3647781,3924469⟩,
  ⟨3647737,3924429⟩,
  ⟨3647692,3924388⟩,
  ⟨3647647,3924347⟩,
  ⟨3647603,3924306⟩
]

theorem screenB531900Block11808_11840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11808 screenB531900Boundary11840 screenB531900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11808 screenB531900Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11840_11872 : List CellEndpoint := [
  ⟨3647558,3924266⟩,
  ⟨3647513,3924225⟩,
  ⟨3647469,3924184⟩,
  ⟨3647424,3924144⟩,
  ⟨3647379,3924103⟩,
  ⟨3647335,3924063⟩,
  ⟨3647290,3924022⟩,
  ⟨3647245,3923981⟩,
  ⟨3647201,3923941⟩,
  ⟨3647156,3923900⟩,
  ⟨3647111,3923859⟩,
  ⟨3647067,3923819⟩,
  ⟨3647022,3923778⟩,
  ⟨3646977,3923737⟩,
  ⟨3646933,3923697⟩,
  ⟨3646888,3923656⟩,
  ⟨3646844,3923615⟩,
  ⟨3646799,3923575⟩,
  ⟨3646754,3923534⟩,
  ⟨3646710,3923494⟩,
  ⟨3646665,3923453⟩,
  ⟨3646620,3923412⟩,
  ⟨3646576,3923372⟩,
  ⟨3646531,3923331⟩,
  ⟨3646487,3923291⟩,
  ⟨3646442,3923250⟩,
  ⟨3646397,3923209⟩,
  ⟨3646353,3923169⟩,
  ⟨3646308,3923128⟩,
  ⟨3646264,3923088⟩,
  ⟨3646219,3923047⟩,
  ⟨3646174,3923007⟩
]

theorem screenB531900Block11840_11872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11840 screenB531900Boundary11872 screenB531900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11840 screenB531900Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11872_11904 : List CellEndpoint := [
  ⟨3646130,3922966⟩,
  ⟨3646085,3922925⟩,
  ⟨3646041,3922885⟩,
  ⟨3645996,3922844⟩,
  ⟨3645952,3922804⟩,
  ⟨3645907,3922763⟩,
  ⟨3645862,3922723⟩,
  ⟨3645818,3922682⟩,
  ⟨3645773,3922641⟩,
  ⟨3645729,3922601⟩,
  ⟨3645684,3922560⟩,
  ⟨3645640,3922520⟩,
  ⟨3645595,3922479⟩,
  ⟨3645551,3922439⟩,
  ⟨3645506,3922398⟩,
  ⟨3645461,3922358⟩,
  ⟨3645417,3922317⟩,
  ⟨3645372,3922277⟩,
  ⟨3645328,3922236⟩,
  ⟨3645283,3922196⟩,
  ⟨3645239,3922155⟩,
  ⟨3645194,3922115⟩,
  ⟨3645150,3922074⟩,
  ⟨3645105,3922034⟩,
  ⟨3645061,3921993⟩,
  ⟨3645016,3921953⟩,
  ⟨3644972,3921912⟩,
  ⟨3644927,3921872⟩,
  ⟨3644883,3921831⟩,
  ⟨3644838,3921791⟩,
  ⟨3644794,3921750⟩,
  ⟨3644749,3921710⟩
]

theorem screenB531900Block11872_11904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11872 screenB531900Boundary11904 screenB531900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11872 screenB531900Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11904_11936 : List CellEndpoint := [
  ⟨3644705,3921669⟩,
  ⟨3644660,3921629⟩,
  ⟨3644616,3921588⟩,
  ⟨3644571,3921548⟩,
  ⟨3644527,3921507⟩,
  ⟨3644482,3921467⟩,
  ⟨3644438,3921426⟩,
  ⟨3644393,3921386⟩,
  ⟨3644349,3921346⟩,
  ⟨3644304,3921305⟩,
  ⟨3644260,3921265⟩,
  ⟨3644216,3921224⟩,
  ⟨3644171,3921184⟩,
  ⟨3644127,3921143⟩,
  ⟨3644082,3921103⟩,
  ⟨3644038,3921062⟩,
  ⟨3643993,3921022⟩,
  ⟨3643949,3920982⟩,
  ⟨3643905,3920941⟩,
  ⟨3643860,3920901⟩,
  ⟨3643816,3920860⟩,
  ⟨3643771,3920820⟩,
  ⟨3643727,3920779⟩,
  ⟨3643682,3920739⟩,
  ⟨3643638,3920699⟩,
  ⟨3643594,3920658⟩,
  ⟨3643549,3920618⟩,
  ⟨3643505,3920577⟩,
  ⟨3643460,3920537⟩,
  ⟨3643416,3920497⟩,
  ⟨3643372,3920456⟩,
  ⟨3643327,3920416⟩
]

theorem screenB531900Block11904_11936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11904 screenB531900Boundary11936 screenB531900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11904 screenB531900Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11936_11968 : List CellEndpoint := [
  ⟨3643283,3920376⟩,
  ⟨3643238,3920335⟩,
  ⟨3643194,3920295⟩,
  ⟨3643150,3920254⟩,
  ⟨3643105,3920214⟩,
  ⟨3643061,3920174⟩,
  ⟨3643017,3920133⟩,
  ⟨3642972,3920093⟩,
  ⟨3642928,3920053⟩,
  ⟨3642883,3920012⟩,
  ⟨3642839,3919972⟩,
  ⟨3642795,3919932⟩,
  ⟨3642750,3919891⟩,
  ⟨3642706,3919851⟩,
  ⟨3642662,3919811⟩,
  ⟨3642617,3919770⟩,
  ⟨3642573,3919730⟩,
  ⟨3642529,3919690⟩,
  ⟨3642484,3919649⟩,
  ⟨3642440,3919609⟩,
  ⟨3642396,3919569⟩,
  ⟨3642351,3919528⟩,
  ⟨3642307,3919488⟩,
  ⟨3642263,3919448⟩,
  ⟨3642218,3919407⟩,
  ⟨3642174,3919367⟩,
  ⟨3642130,3919327⟩,
  ⟨3642085,3919286⟩,
  ⟨3642041,3919246⟩,
  ⟨3641997,3919206⟩,
  ⟨3641953,3919166⟩,
  ⟨3641908,3919125⟩
]

theorem screenB531900Block11936_11968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11936 screenB531900Boundary11968 screenB531900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11936 screenB531900Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11968_12000 : List CellEndpoint := [
  ⟨3641864,3919085⟩,
  ⟨3641820,3919045⟩,
  ⟨3641775,3919004⟩,
  ⟨3641731,3918964⟩,
  ⟨3641687,3918924⟩,
  ⟨3641643,3918884⟩,
  ⟨3641598,3918843⟩,
  ⟨3641554,3918803⟩,
  ⟨3641510,3918763⟩,
  ⟨3641465,3918723⟩,
  ⟨3641421,3918682⟩,
  ⟨3641377,3918642⟩,
  ⟨3641333,3918602⟩,
  ⟨3641288,3918562⟩,
  ⟨3641244,3918521⟩,
  ⟨3641200,3918481⟩,
  ⟨3641156,3918441⟩,
  ⟨3641111,3918401⟩,
  ⟨3641067,3918360⟩,
  ⟨3641023,3918320⟩,
  ⟨3640979,3918280⟩,
  ⟨3640934,3918240⟩,
  ⟨3640890,3918200⟩,
  ⟨3640846,3918159⟩,
  ⟨3640802,3918119⟩,
  ⟨3640758,3918079⟩,
  ⟨3640713,3918039⟩,
  ⟨3640669,3917998⟩,
  ⟨3640625,3917958⟩,
  ⟨3640581,3917918⟩,
  ⟨3640536,3917878⟩,
  ⟨3640492,3917838⟩
]

theorem screenB531900Block11968_12000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11968 screenB531900Boundary12000 screenB531900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11968 screenB531900Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12000_12032 : List CellEndpoint := [
  ⟨3640448,3917797⟩,
  ⟨3640404,3917757⟩,
  ⟨3640360,3917717⟩,
  ⟨3640315,3917677⟩,
  ⟨3640271,3917637⟩,
  ⟨3640227,3917597⟩,
  ⟨3640183,3917556⟩,
  ⟨3640139,3917516⟩,
  ⟨3640095,3917476⟩,
  ⟨3640050,3917436⟩,
  ⟨3640006,3917396⟩,
  ⟨3639962,3917356⟩,
  ⟨3639918,3917315⟩,
  ⟨3639874,3917275⟩,
  ⟨3639829,3917235⟩,
  ⟨3639785,3917195⟩,
  ⟨3639741,3917155⟩,
  ⟨3639697,3917115⟩,
  ⟨3639653,3917075⟩,
  ⟨3639609,3917034⟩,
  ⟨3639565,3916994⟩,
  ⟨3639520,3916954⟩,
  ⟨3639476,3916914⟩,
  ⟨3639432,3916874⟩,
  ⟨3639388,3916834⟩,
  ⟨3639344,3916794⟩,
  ⟨3639300,3916754⟩,
  ⟨3639256,3916714⟩,
  ⟨3639212,3916673⟩,
  ⟨3639167,3916633⟩,
  ⟨3639123,3916593⟩,
  ⟨3639079,3916553⟩
]

theorem screenB531900Block12000_12032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12000 screenB531900Boundary12032 screenB531900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12000 screenB531900Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12032_12064 : List CellEndpoint := [
  ⟨3639035,3916513⟩,
  ⟨3638991,3916473⟩,
  ⟨3638947,3916433⟩,
  ⟨3638903,3916393⟩,
  ⟨3638859,3916353⟩,
  ⟨3638815,3916313⟩,
  ⟨3638770,3916273⟩,
  ⟨3638726,3916232⟩,
  ⟨3638682,3916192⟩,
  ⟨3638638,3916152⟩,
  ⟨3638594,3916112⟩,
  ⟨3638550,3916072⟩,
  ⟨3638506,3916032⟩,
  ⟨3638462,3915992⟩,
  ⟨3638418,3915952⟩,
  ⟨3638374,3915912⟩,
  ⟨3638330,3915872⟩,
  ⟨3638286,3915832⟩,
  ⟨3638242,3915792⟩,
  ⟨3638198,3915752⟩,
  ⟨3638153,3915712⟩,
  ⟨3638109,3915672⟩,
  ⟨3638065,3915632⟩,
  ⟨3638021,3915592⟩,
  ⟨3637977,3915552⟩,
  ⟨3637933,3915512⟩,
  ⟨3637889,3915472⟩,
  ⟨3637845,3915432⟩,
  ⟨3637801,3915392⟩,
  ⟨3637757,3915352⟩,
  ⟨3637713,3915312⟩,
  ⟨3637669,3915272⟩
]

theorem screenB531900Block12032_12064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12032 screenB531900Boundary12064 screenB531900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12032 screenB531900Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12064_12096 : List CellEndpoint := [
  ⟨3637625,3915232⟩,
  ⟨3637581,3915192⟩,
  ⟨3637537,3915152⟩,
  ⟨3637493,3915112⟩,
  ⟨3637449,3915072⟩,
  ⟨3637405,3915032⟩,
  ⟨3637361,3914992⟩,
  ⟨3637317,3914952⟩,
  ⟨3637273,3914912⟩,
  ⟨3637229,3914872⟩,
  ⟨3637185,3914832⟩,
  ⟨3637141,3914792⟩,
  ⟨3637097,3914752⟩,
  ⟨3637053,3914712⟩,
  ⟨3637009,3914672⟩,
  ⟨3636965,3914632⟩,
  ⟨3636921,3914592⟩,
  ⟨3636877,3914552⟩,
  ⟨3636833,3914512⟩,
  ⟨3636789,3914472⟩,
  ⟨3636745,3914432⟩,
  ⟨3636701,3914392⟩,
  ⟨3636657,3914352⟩,
  ⟨3636614,3914312⟩,
  ⟨3636570,3914273⟩,
  ⟨3636526,3914233⟩,
  ⟨3636482,3914193⟩,
  ⟨3636438,3914153⟩,
  ⟨3636394,3914113⟩,
  ⟨3636350,3914073⟩,
  ⟨3636306,3914033⟩,
  ⟨3636262,3913993⟩
]

theorem screenB531900Block12064_12096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12064 screenB531900Boundary12096 screenB531900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12064 screenB531900Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12096_12128 : List CellEndpoint := [
  ⟨3636218,3913953⟩,
  ⟨3636174,3913913⟩,
  ⟨3636130,3913873⟩,
  ⟨3636086,3913834⟩,
  ⟨3636042,3913794⟩,
  ⟨3635999,3913754⟩,
  ⟨3635955,3913714⟩,
  ⟨3635911,3913674⟩,
  ⟨3635867,3913634⟩,
  ⟨3635823,3913594⟩,
  ⟨3635779,3913554⟩,
  ⟨3635735,3913514⟩,
  ⟨3635691,3913475⟩,
  ⟨3635647,3913435⟩,
  ⟨3635603,3913395⟩,
  ⟨3635560,3913355⟩,
  ⟨3635516,3913315⟩,
  ⟨3635472,3913275⟩,
  ⟨3635428,3913235⟩,
  ⟨3635384,3913196⟩,
  ⟨3635340,3913156⟩,
  ⟨3635296,3913116⟩,
  ⟨3635253,3913076⟩,
  ⟨3635209,3913036⟩,
  ⟨3635165,3912996⟩,
  ⟨3635121,3912957⟩,
  ⟨3635077,3912917⟩,
  ⟨3635033,3912877⟩,
  ⟨3634989,3912837⟩,
  ⟨3634946,3912797⟩,
  ⟨3634902,3912757⟩,
  ⟨3634858,3912718⟩
]

theorem screenB531900Block12096_12128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12096 screenB531900Boundary12128 screenB531900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12096 screenB531900Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12128_12160 : List CellEndpoint := [
  ⟨3634814,3912678⟩,
  ⟨3634770,3912638⟩,
  ⟨3634726,3912598⟩,
  ⟨3634683,3912558⟩,
  ⟨3634639,3912519⟩,
  ⟨3634595,3912479⟩,
  ⟨3634551,3912439⟩,
  ⟨3634507,3912399⟩,
  ⟨3634463,3912359⟩,
  ⟨3634420,3912320⟩,
  ⟨3634376,3912280⟩,
  ⟨3634332,3912240⟩,
  ⟨3634288,3912200⟩,
  ⟨3634244,3912161⟩,
  ⟨3634201,3912121⟩,
  ⟨3634157,3912081⟩,
  ⟨3634113,3912041⟩,
  ⟨3634069,3912001⟩,
  ⟨3634025,3911962⟩,
  ⟨3633982,3911922⟩,
  ⟨3633938,3911882⟩,
  ⟨3633894,3911842⟩,
  ⟨3633850,3911803⟩,
  ⟨3633807,3911763⟩,
  ⟨3633763,3911723⟩,
  ⟨3633719,3911683⟩,
  ⟨3633675,3911644⟩,
  ⟨3633632,3911604⟩,
  ⟨3633588,3911564⟩,
  ⟨3633544,3911525⟩,
  ⟨3633500,3911485⟩,
  ⟨3633457,3911445⟩
]

theorem screenB531900Block12128_12160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12128 screenB531900Boundary12160 screenB531900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12128 screenB531900Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12160_12192 : List CellEndpoint := [
  ⟨3633413,3911405⟩,
  ⟨3633369,3911366⟩,
  ⟨3633325,3911326⟩,
  ⟨3633282,3911286⟩,
  ⟨3633238,3911247⟩,
  ⟨3633194,3911207⟩,
  ⟨3633150,3911167⟩,
  ⟨3633107,3911127⟩,
  ⟨3633063,3911088⟩,
  ⟨3633019,3911048⟩,
  ⟨3632976,3911008⟩,
  ⟨3632932,3910969⟩,
  ⟨3632888,3910929⟩,
  ⟨3632845,3910889⟩,
  ⟨3632801,3910850⟩,
  ⟨3632757,3910810⟩,
  ⟨3632713,3910770⟩,
  ⟨3632670,3910731⟩,
  ⟨3632626,3910691⟩,
  ⟨3632582,3910651⟩,
  ⟨3632539,3910612⟩,
  ⟨3632495,3910572⟩,
  ⟨3632451,3910532⟩,
  ⟨3632408,3910493⟩,
  ⟨3632364,3910453⟩,
  ⟨3632320,3910413⟩,
  ⟨3632277,3910374⟩,
  ⟨3632233,3910334⟩,
  ⟨3632189,3910294⟩,
  ⟨3632146,3910255⟩,
  ⟨3632102,3910215⟩,
  ⟨3632058,3910176⟩
]

theorem screenB531900Block12160_12192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12160 screenB531900Boundary12192 screenB531900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12160 screenB531900Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12192_12224 : List CellEndpoint := [
  ⟨3632015,3910136⟩,
  ⟨3631971,3910096⟩,
  ⟨3631927,3910057⟩,
  ⟨3631884,3910017⟩,
  ⟨3631840,3909977⟩,
  ⟨3631797,3909938⟩,
  ⟨3631753,3909898⟩,
  ⟨3631709,3909859⟩,
  ⟨3631666,3909819⟩,
  ⟨3631622,3909779⟩,
  ⟨3631578,3909740⟩,
  ⟨3631535,3909700⟩,
  ⟨3631491,3909661⟩,
  ⟨3631448,3909621⟩,
  ⟨3631404,3909582⟩,
  ⟨3631360,3909542⟩,
  ⟨3631317,3909502⟩,
  ⟨3631273,3909463⟩,
  ⟨3631230,3909423⟩,
  ⟨3631186,3909384⟩,
  ⟨3631142,3909344⟩,
  ⟨3631099,3909305⟩,
  ⟨3631055,3909265⟩,
  ⟨3631012,3909225⟩,
  ⟨3630968,3909186⟩,
  ⟨3630924,3909146⟩,
  ⟨3630881,3909107⟩,
  ⟨3630837,3909067⟩,
  ⟨3630794,3909028⟩,
  ⟨3630750,3908988⟩,
  ⟨3630707,3908949⟩,
  ⟨3630663,3908909⟩
]

theorem screenB531900Block12192_12224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12192 screenB531900Boundary12224 screenB531900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12192 screenB531900Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12224_12256 : List CellEndpoint := [
  ⟨3630619,3908869⟩,
  ⟨3630576,3908830⟩,
  ⟨3630532,3908790⟩,
  ⟨3630489,3908751⟩,
  ⟨3630445,3908711⟩,
  ⟨3630402,3908672⟩,
  ⟨3630358,3908632⟩,
  ⟨3630315,3908593⟩,
  ⟨3630271,3908553⟩,
  ⟨3630227,3908514⟩,
  ⟨3630184,3908474⟩,
  ⟨3630140,3908435⟩,
  ⟨3630097,3908395⟩,
  ⟨3630053,3908356⟩,
  ⟨3630010,3908316⟩,
  ⟨3629966,3908277⟩,
  ⟨3629923,3908237⟩,
  ⟨3629879,3908198⟩,
  ⟨3629836,3908158⟩,
  ⟨3629792,3908119⟩,
  ⟨3629749,3908079⟩,
  ⟨3629705,3908040⟩,
  ⟨3629662,3908000⟩,
  ⟨3629618,3907961⟩,
  ⟨3629575,3907922⟩,
  ⟨3629531,3907882⟩,
  ⟨3629488,3907843⟩,
  ⟨3629444,3907803⟩,
  ⟨3629401,3907764⟩,
  ⟨3629357,3907724⟩,
  ⟨3629314,3907685⟩,
  ⟨3629270,3907645⟩
]

theorem screenB531900Block12224_12256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12224 screenB531900Boundary12256 screenB531900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12224 screenB531900Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12256_12288 : List CellEndpoint := [
  ⟨3629227,3907606⟩,
  ⟨3629183,3907567⟩,
  ⟨3629140,3907527⟩,
  ⟨3629097,3907488⟩,
  ⟨3629053,3907448⟩,
  ⟨3629010,3907409⟩,
  ⟨3628966,3907369⟩,
  ⟨3628923,3907330⟩,
  ⟨3628879,3907291⟩,
  ⟨3628836,3907251⟩,
  ⟨3628792,3907212⟩,
  ⟨3628749,3907172⟩,
  ⟨3628705,3907133⟩,
  ⟨3628662,3907093⟩,
  ⟨3628619,3907054⟩,
  ⟨3628575,3907015⟩,
  ⟨3628532,3906975⟩,
  ⟨3628488,3906936⟩,
  ⟨3628445,3906897⟩,
  ⟨3628401,3906857⟩,
  ⟨3628358,3906818⟩,
  ⟨3628315,3906778⟩,
  ⟨3628271,3906739⟩,
  ⟨3628228,3906700⟩,
  ⟨3628184,3906660⟩,
  ⟨3628141,3906621⟩,
  ⟨3628098,3906581⟩,
  ⟨3628054,3906542⟩,
  ⟨3628011,3906503⟩,
  ⟨3627967,3906463⟩,
  ⟨3627924,3906424⟩,
  ⟨3627881,3906385⟩
]

theorem screenB531900Block12256_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12256 screenB531900Boundary12288 screenB531900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12256 screenB531900Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11264_11328 : List CellEndpoint := screenB531900Rows11264_11296++screenB531900Rows11296_11328
theorem screenB531900Block11264_11328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary11328 screenB531900Rows11264_11328 :=
  screenB531900Block11264_11296.append screenB531900Block11296_11328

def screenB531900Rows11328_11392 : List CellEndpoint := screenB531900Rows11328_11360++screenB531900Rows11360_11392
theorem screenB531900Block11328_11392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11328 screenB531900Boundary11392 screenB531900Rows11328_11392 :=
  screenB531900Block11328_11360.append screenB531900Block11360_11392

def screenB531900Rows11264_11392 : List CellEndpoint := screenB531900Rows11264_11328++screenB531900Rows11328_11392
theorem screenB531900Block11264_11392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary11392 screenB531900Rows11264_11392 :=
  screenB531900Block11264_11328.append screenB531900Block11328_11392

def screenB531900Rows11392_11456 : List CellEndpoint := screenB531900Rows11392_11424++screenB531900Rows11424_11456
theorem screenB531900Block11392_11456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11392 screenB531900Boundary11456 screenB531900Rows11392_11456 :=
  screenB531900Block11392_11424.append screenB531900Block11424_11456

def screenB531900Rows11456_11520 : List CellEndpoint := screenB531900Rows11456_11488++screenB531900Rows11488_11520
theorem screenB531900Block11456_11520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11456 screenB531900Boundary11520 screenB531900Rows11456_11520 :=
  screenB531900Block11456_11488.append screenB531900Block11488_11520

def screenB531900Rows11392_11520 : List CellEndpoint := screenB531900Rows11392_11456++screenB531900Rows11456_11520
theorem screenB531900Block11392_11520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11392 screenB531900Boundary11520 screenB531900Rows11392_11520 :=
  screenB531900Block11392_11456.append screenB531900Block11456_11520

def screenB531900Rows11264_11520 : List CellEndpoint := screenB531900Rows11264_11392++screenB531900Rows11392_11520
theorem screenB531900Block11264_11520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary11520 screenB531900Rows11264_11520 :=
  screenB531900Block11264_11392.append screenB531900Block11392_11520

def screenB531900Rows11520_11584 : List CellEndpoint := screenB531900Rows11520_11552++screenB531900Rows11552_11584
theorem screenB531900Block11520_11584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11520 screenB531900Boundary11584 screenB531900Rows11520_11584 :=
  screenB531900Block11520_11552.append screenB531900Block11552_11584

def screenB531900Rows11584_11648 : List CellEndpoint := screenB531900Rows11584_11616++screenB531900Rows11616_11648
theorem screenB531900Block11584_11648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11584 screenB531900Boundary11648 screenB531900Rows11584_11648 :=
  screenB531900Block11584_11616.append screenB531900Block11616_11648

def screenB531900Rows11520_11648 : List CellEndpoint := screenB531900Rows11520_11584++screenB531900Rows11584_11648
theorem screenB531900Block11520_11648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11520 screenB531900Boundary11648 screenB531900Rows11520_11648 :=
  screenB531900Block11520_11584.append screenB531900Block11584_11648

def screenB531900Rows11648_11712 : List CellEndpoint := screenB531900Rows11648_11680++screenB531900Rows11680_11712
theorem screenB531900Block11648_11712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11648 screenB531900Boundary11712 screenB531900Rows11648_11712 :=
  screenB531900Block11648_11680.append screenB531900Block11680_11712

def screenB531900Rows11712_11776 : List CellEndpoint := screenB531900Rows11712_11744++screenB531900Rows11744_11776
theorem screenB531900Block11712_11776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11712 screenB531900Boundary11776 screenB531900Rows11712_11776 :=
  screenB531900Block11712_11744.append screenB531900Block11744_11776

def screenB531900Rows11648_11776 : List CellEndpoint := screenB531900Rows11648_11712++screenB531900Rows11712_11776
theorem screenB531900Block11648_11776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11648 screenB531900Boundary11776 screenB531900Rows11648_11776 :=
  screenB531900Block11648_11712.append screenB531900Block11712_11776

def screenB531900Rows11520_11776 : List CellEndpoint := screenB531900Rows11520_11648++screenB531900Rows11648_11776
theorem screenB531900Block11520_11776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11520 screenB531900Boundary11776 screenB531900Rows11520_11776 :=
  screenB531900Block11520_11648.append screenB531900Block11648_11776

def screenB531900Rows11264_11776 : List CellEndpoint := screenB531900Rows11264_11520++screenB531900Rows11520_11776
theorem screenB531900Block11264_11776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary11776 screenB531900Rows11264_11776 :=
  screenB531900Block11264_11520.append screenB531900Block11520_11776

def screenB531900Rows11776_11840 : List CellEndpoint := screenB531900Rows11776_11808++screenB531900Rows11808_11840
theorem screenB531900Block11776_11840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11776 screenB531900Boundary11840 screenB531900Rows11776_11840 :=
  screenB531900Block11776_11808.append screenB531900Block11808_11840

def screenB531900Rows11840_11904 : List CellEndpoint := screenB531900Rows11840_11872++screenB531900Rows11872_11904
theorem screenB531900Block11840_11904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11840 screenB531900Boundary11904 screenB531900Rows11840_11904 :=
  screenB531900Block11840_11872.append screenB531900Block11872_11904

def screenB531900Rows11776_11904 : List CellEndpoint := screenB531900Rows11776_11840++screenB531900Rows11840_11904
theorem screenB531900Block11776_11904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11776 screenB531900Boundary11904 screenB531900Rows11776_11904 :=
  screenB531900Block11776_11840.append screenB531900Block11840_11904

def screenB531900Rows11904_11968 : List CellEndpoint := screenB531900Rows11904_11936++screenB531900Rows11936_11968
theorem screenB531900Block11904_11968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11904 screenB531900Boundary11968 screenB531900Rows11904_11968 :=
  screenB531900Block11904_11936.append screenB531900Block11936_11968

def screenB531900Rows11968_12032 : List CellEndpoint := screenB531900Rows11968_12000++screenB531900Rows12000_12032
theorem screenB531900Block11968_12032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11968 screenB531900Boundary12032 screenB531900Rows11968_12032 :=
  screenB531900Block11968_12000.append screenB531900Block12000_12032

def screenB531900Rows11904_12032 : List CellEndpoint := screenB531900Rows11904_11968++screenB531900Rows11968_12032
theorem screenB531900Block11904_12032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11904 screenB531900Boundary12032 screenB531900Rows11904_12032 :=
  screenB531900Block11904_11968.append screenB531900Block11968_12032

def screenB531900Rows11776_12032 : List CellEndpoint := screenB531900Rows11776_11904++screenB531900Rows11904_12032
theorem screenB531900Block11776_12032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11776 screenB531900Boundary12032 screenB531900Rows11776_12032 :=
  screenB531900Block11776_11904.append screenB531900Block11904_12032

def screenB531900Rows12032_12096 : List CellEndpoint := screenB531900Rows12032_12064++screenB531900Rows12064_12096
theorem screenB531900Block12032_12096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12032 screenB531900Boundary12096 screenB531900Rows12032_12096 :=
  screenB531900Block12032_12064.append screenB531900Block12064_12096

def screenB531900Rows12096_12160 : List CellEndpoint := screenB531900Rows12096_12128++screenB531900Rows12128_12160
theorem screenB531900Block12096_12160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12096 screenB531900Boundary12160 screenB531900Rows12096_12160 :=
  screenB531900Block12096_12128.append screenB531900Block12128_12160

def screenB531900Rows12032_12160 : List CellEndpoint := screenB531900Rows12032_12096++screenB531900Rows12096_12160
theorem screenB531900Block12032_12160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12032 screenB531900Boundary12160 screenB531900Rows12032_12160 :=
  screenB531900Block12032_12096.append screenB531900Block12096_12160

def screenB531900Rows12160_12224 : List CellEndpoint := screenB531900Rows12160_12192++screenB531900Rows12192_12224
theorem screenB531900Block12160_12224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12160 screenB531900Boundary12224 screenB531900Rows12160_12224 :=
  screenB531900Block12160_12192.append screenB531900Block12192_12224

def screenB531900Rows12224_12288 : List CellEndpoint := screenB531900Rows12224_12256++screenB531900Rows12256_12288
theorem screenB531900Block12224_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12224 screenB531900Boundary12288 screenB531900Rows12224_12288 :=
  screenB531900Block12224_12256.append screenB531900Block12256_12288

def screenB531900Rows12160_12288 : List CellEndpoint := screenB531900Rows12160_12224++screenB531900Rows12224_12288
theorem screenB531900Block12160_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12160 screenB531900Boundary12288 screenB531900Rows12160_12288 :=
  screenB531900Block12160_12224.append screenB531900Block12224_12288

def screenB531900Rows12032_12288 : List CellEndpoint := screenB531900Rows12032_12160++screenB531900Rows12160_12288
theorem screenB531900Block12032_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12032 screenB531900Boundary12288 screenB531900Rows12032_12288 :=
  screenB531900Block12032_12160.append screenB531900Block12160_12288

def screenB531900Rows11776_12288 : List CellEndpoint := screenB531900Rows11776_12032++screenB531900Rows12032_12288
theorem screenB531900Block11776_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11776 screenB531900Boundary12288 screenB531900Rows11776_12288 :=
  screenB531900Block11776_12032.append screenB531900Block12032_12288

def screenB531900Rows11264_12288 : List CellEndpoint := screenB531900Rows11264_11776++screenB531900Rows11776_12288
theorem screenB531900Block11264_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11264 screenB531900Boundary12288 screenB531900Rows11264_12288 :=
  screenB531900Block11264_11776.append screenB531900Block11776_12288

end V8.RealModel.ScreenGrid
