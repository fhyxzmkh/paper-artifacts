import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows12800_12832 : List CellEndpoint := [
  ⟨3165759,3479371⟩,
  ⟨3165712,3479329⟩,
  ⟨3165664,3479287⟩,
  ⟨3165617,3479245⟩,
  ⟨3165569,3479204⟩,
  ⟨3165522,3479162⟩,
  ⟨3165475,3479120⟩,
  ⟨3165427,3479078⟩,
  ⟨3165380,3479036⟩,
  ⟨3165333,3478994⟩,
  ⟨3165285,3478952⟩,
  ⟨3165238,3478911⟩,
  ⟨3165190,3478869⟩,
  ⟨3165143,3478827⟩,
  ⟨3165096,3478785⟩,
  ⟨3165048,3478743⟩,
  ⟨3165001,3478701⟩,
  ⟨3164954,3478660⟩,
  ⟨3164906,3478618⟩,
  ⟨3164859,3478576⟩,
  ⟨3164812,3478534⟩,
  ⟨3164764,3478492⟩,
  ⟨3164717,3478451⟩,
  ⟨3164670,3478409⟩,
  ⟨3164622,3478367⟩,
  ⟨3164575,3478325⟩,
  ⟨3164528,3478283⟩,
  ⟨3164480,3478242⟩,
  ⟨3164433,3478200⟩,
  ⟨3164386,3478158⟩,
  ⟨3164338,3478116⟩,
  ⟨3164291,3478074⟩
]

theorem screenA118500Block12800_12832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12800 screenA118500Boundary12832 screenA118500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12800 screenA118500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12832_12864 : List CellEndpoint := [
  ⟨3164244,3478033⟩,
  ⟨3164196,3477991⟩,
  ⟨3164149,3477949⟩,
  ⟨3164102,3477907⟩,
  ⟨3164055,3477866⟩,
  ⟨3164007,3477824⟩,
  ⟨3163960,3477782⟩,
  ⟨3163913,3477740⟩,
  ⟨3163865,3477698⟩,
  ⟨3163818,3477657⟩,
  ⟨3163771,3477615⟩,
  ⟨3163724,3477573⟩,
  ⟨3163676,3477531⟩,
  ⟨3163629,3477490⟩,
  ⟨3163582,3477448⟩,
  ⟨3163535,3477406⟩,
  ⟨3163487,3477365⟩,
  ⟨3163440,3477323⟩,
  ⟨3163393,3477281⟩,
  ⟨3163346,3477239⟩,
  ⟨3163298,3477198⟩,
  ⟨3163251,3477156⟩,
  ⟨3163204,3477114⟩,
  ⟨3163157,3477072⟩,
  ⟨3163109,3477031⟩,
  ⟨3163062,3476989⟩,
  ⟨3163015,3476947⟩,
  ⟨3162968,3476906⟩,
  ⟨3162920,3476864⟩,
  ⟨3162873,3476822⟩,
  ⟨3162826,3476781⟩,
  ⟨3162779,3476739⟩
]

theorem screenA118500Block12832_12864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12832 screenA118500Boundary12864 screenA118500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12832 screenA118500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12864_12896 : List CellEndpoint := [
  ⟨3162732,3476697⟩,
  ⟨3162684,3476655⟩,
  ⟨3162637,3476614⟩,
  ⟨3162590,3476572⟩,
  ⟨3162543,3476530⟩,
  ⟨3162495,3476489⟩,
  ⟨3162448,3476447⟩,
  ⟨3162401,3476405⟩,
  ⟨3162354,3476364⟩,
  ⟨3162307,3476322⟩,
  ⟨3162260,3476280⟩,
  ⟨3162212,3476239⟩,
  ⟨3162165,3476197⟩,
  ⟨3162118,3476155⟩,
  ⟨3162071,3476114⟩,
  ⟨3162024,3476072⟩,
  ⟨3161976,3476031⟩,
  ⟨3161929,3475989⟩,
  ⟨3161882,3475947⟩,
  ⟨3161835,3475906⟩,
  ⟨3161788,3475864⟩,
  ⟨3161741,3475822⟩,
  ⟨3161693,3475781⟩,
  ⟨3161646,3475739⟩,
  ⟨3161599,3475697⟩,
  ⟨3161552,3475656⟩,
  ⟨3161505,3475614⟩,
  ⟨3161458,3475573⟩,
  ⟨3161411,3475531⟩,
  ⟨3161363,3475489⟩,
  ⟨3161316,3475448⟩,
  ⟨3161269,3475406⟩
]

theorem screenA118500Block12864_12896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12864 screenA118500Boundary12896 screenA118500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12864 screenA118500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12896_12928 : List CellEndpoint := [
  ⟨3161222,3475365⟩,
  ⟨3161175,3475323⟩,
  ⟨3161128,3475281⟩,
  ⟨3161081,3475240⟩,
  ⟨3161034,3475198⟩,
  ⟨3160986,3475157⟩,
  ⟨3160939,3475115⟩,
  ⟨3160892,3475073⟩,
  ⟨3160845,3475032⟩,
  ⟨3160798,3474990⟩,
  ⟨3160751,3474949⟩,
  ⟨3160704,3474907⟩,
  ⟨3160657,3474866⟩,
  ⟨3160610,3474824⟩,
  ⟨3160563,3474782⟩,
  ⟨3160515,3474741⟩,
  ⟨3160468,3474699⟩,
  ⟨3160421,3474658⟩,
  ⟨3160374,3474616⟩,
  ⟨3160327,3474575⟩,
  ⟨3160280,3474533⟩,
  ⟨3160233,3474492⟩,
  ⟨3160186,3474450⟩,
  ⟨3160139,3474409⟩,
  ⟨3160092,3474367⟩,
  ⟨3160045,3474325⟩,
  ⟨3159998,3474284⟩,
  ⟨3159951,3474242⟩,
  ⟨3159904,3474201⟩,
  ⟨3159856,3474159⟩,
  ⟨3159809,3474118⟩,
  ⟨3159762,3474076⟩
]

theorem screenA118500Block12896_12928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12896 screenA118500Boundary12928 screenA118500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12896 screenA118500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12928_12960 : List CellEndpoint := [
  ⟨3159715,3474035⟩,
  ⟨3159668,3473993⟩,
  ⟨3159621,3473952⟩,
  ⟨3159574,3473910⟩,
  ⟨3159527,3473869⟩,
  ⟨3159480,3473827⟩,
  ⟨3159433,3473786⟩,
  ⟨3159386,3473744⟩,
  ⟨3159339,3473703⟩,
  ⟨3159292,3473661⟩,
  ⟨3159245,3473620⟩,
  ⟨3159198,3473578⟩,
  ⟨3159151,3473537⟩,
  ⟨3159104,3473495⟩,
  ⟨3159057,3473454⟩,
  ⟨3159010,3473413⟩,
  ⟨3158963,3473371⟩,
  ⟨3158916,3473330⟩,
  ⟨3158869,3473288⟩,
  ⟨3158822,3473247⟩,
  ⟨3158775,3473205⟩,
  ⟨3158728,3473164⟩,
  ⟨3158681,3473122⟩,
  ⟨3158634,3473081⟩,
  ⟨3158587,3473039⟩,
  ⟨3158540,3472998⟩,
  ⟨3158493,3472957⟩,
  ⟨3158446,3472915⟩,
  ⟨3158399,3472874⟩,
  ⟨3158352,3472832⟩,
  ⟨3158305,3472791⟩,
  ⟨3158258,3472749⟩
]

theorem screenA118500Block12928_12960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12928 screenA118500Boundary12960 screenA118500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12928 screenA118500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12960_12992 : List CellEndpoint := [
  ⟨3158211,3472708⟩,
  ⟨3158164,3472667⟩,
  ⟨3158117,3472625⟩,
  ⟨3158070,3472584⟩,
  ⟨3158023,3472542⟩,
  ⟨3157976,3472501⟩,
  ⟨3157930,3472459⟩,
  ⟨3157883,3472418⟩,
  ⟨3157836,3472377⟩,
  ⟨3157789,3472335⟩,
  ⟨3157742,3472294⟩,
  ⟨3157695,3472252⟩,
  ⟨3157648,3472211⟩,
  ⟨3157601,3472170⟩,
  ⟨3157554,3472128⟩,
  ⟨3157507,3472087⟩,
  ⟨3157460,3472046⟩,
  ⟨3157413,3472004⟩,
  ⟨3157366,3471963⟩,
  ⟨3157320,3471921⟩,
  ⟨3157273,3471880⟩,
  ⟨3157226,3471839⟩,
  ⟨3157179,3471797⟩,
  ⟨3157132,3471756⟩,
  ⟨3157085,3471715⟩,
  ⟨3157038,3471673⟩,
  ⟨3156991,3471632⟩,
  ⟨3156944,3471591⟩,
  ⟨3156897,3471549⟩,
  ⟨3156851,3471508⟩,
  ⟨3156804,3471467⟩,
  ⟨3156757,3471425⟩
]

theorem screenA118500Block12960_12992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12960 screenA118500Boundary12992 screenA118500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12960 screenA118500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12992_13024 : List CellEndpoint := [
  ⟨3156710,3471384⟩,
  ⟨3156663,3471343⟩,
  ⟨3156616,3471301⟩,
  ⟨3156569,3471260⟩,
  ⟨3156522,3471219⟩,
  ⟨3156476,3471177⟩,
  ⟨3156429,3471136⟩,
  ⟨3156382,3471095⟩,
  ⟨3156335,3471053⟩,
  ⟨3156288,3471012⟩,
  ⟨3156241,3470971⟩,
  ⟨3156194,3470929⟩,
  ⟨3156148,3470888⟩,
  ⟨3156101,3470847⟩,
  ⟨3156054,3470805⟩,
  ⟨3156007,3470764⟩,
  ⟨3155960,3470723⟩,
  ⟨3155913,3470682⟩,
  ⟨3155867,3470640⟩,
  ⟨3155820,3470599⟩,
  ⟨3155773,3470558⟩,
  ⟨3155726,3470516⟩,
  ⟨3155679,3470475⟩,
  ⟨3155632,3470434⟩,
  ⟨3155586,3470393⟩,
  ⟨3155539,3470351⟩,
  ⟨3155492,3470310⟩,
  ⟨3155445,3470269⟩,
  ⟨3155398,3470228⟩,
  ⟨3155352,3470186⟩,
  ⟨3155305,3470145⟩,
  ⟨3155258,3470104⟩
]

theorem screenA118500Block12992_13024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12992 screenA118500Boundary13024 screenA118500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12992 screenA118500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13024_13056 : List CellEndpoint := [
  ⟨3155211,3470063⟩,
  ⟨3155164,3470021⟩,
  ⟨3155118,3469980⟩,
  ⟨3155071,3469939⟩,
  ⟨3155024,3469898⟩,
  ⟨3154977,3469856⟩,
  ⟨3154931,3469815⟩,
  ⟨3154884,3469774⟩,
  ⟨3154837,3469733⟩,
  ⟨3154790,3469692⟩,
  ⟨3154743,3469650⟩,
  ⟨3154697,3469609⟩,
  ⟨3154650,3469568⟩,
  ⟨3154603,3469527⟩,
  ⟨3154556,3469485⟩,
  ⟨3154510,3469444⟩,
  ⟨3154463,3469403⟩,
  ⟨3154416,3469362⟩,
  ⟨3154369,3469321⟩,
  ⟨3154323,3469279⟩,
  ⟨3154276,3469238⟩,
  ⟨3154229,3469197⟩,
  ⟨3154183,3469156⟩,
  ⟨3154136,3469115⟩,
  ⟨3154089,3469074⟩,
  ⟨3154042,3469032⟩,
  ⟨3153996,3468991⟩,
  ⟨3153949,3468950⟩,
  ⟨3153902,3468909⟩,
  ⟨3153856,3468868⟩,
  ⟨3153809,3468827⟩,
  ⟨3153762,3468785⟩
]

theorem screenA118500Block13024_13056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13024 screenA118500Boundary13056 screenA118500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13024 screenA118500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13056_13088 : List CellEndpoint := [
  ⟨3153715,3468744⟩,
  ⟨3153669,3468703⟩,
  ⟨3153622,3468662⟩,
  ⟨3153575,3468621⟩,
  ⟨3153529,3468580⟩,
  ⟨3153482,3468538⟩,
  ⟨3153435,3468497⟩,
  ⟨3153389,3468456⟩,
  ⟨3153342,3468415⟩,
  ⟨3153295,3468374⟩,
  ⟨3153249,3468333⟩,
  ⟨3153202,3468292⟩,
  ⟨3153155,3468250⟩,
  ⟨3153109,3468209⟩,
  ⟨3153062,3468168⟩,
  ⟨3153015,3468127⟩,
  ⟨3152969,3468086⟩,
  ⟨3152922,3468045⟩,
  ⟨3152875,3468004⟩,
  ⟨3152829,3467963⟩,
  ⟨3152782,3467922⟩,
  ⟨3152735,3467880⟩,
  ⟨3152689,3467839⟩,
  ⟨3152642,3467798⟩,
  ⟨3152595,3467757⟩,
  ⟨3152549,3467716⟩,
  ⟨3152502,3467675⟩,
  ⟨3152455,3467634⟩,
  ⟨3152409,3467593⟩,
  ⟨3152362,3467552⟩,
  ⟨3152316,3467511⟩,
  ⟨3152269,3467470⟩
]

theorem screenA118500Block13056_13088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13056 screenA118500Boundary13088 screenA118500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13056 screenA118500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13088_13120 : List CellEndpoint := [
  ⟨3152222,3467429⟩,
  ⟨3152176,3467387⟩,
  ⟨3152129,3467346⟩,
  ⟨3152082,3467305⟩,
  ⟨3152036,3467264⟩,
  ⟨3151989,3467223⟩,
  ⟨3151943,3467182⟩,
  ⟨3151896,3467141⟩,
  ⟨3151849,3467100⟩,
  ⟨3151803,3467059⟩,
  ⟨3151756,3467018⟩,
  ⟨3151710,3466977⟩,
  ⟨3151663,3466936⟩,
  ⟨3151616,3466895⟩,
  ⟨3151570,3466854⟩,
  ⟨3151523,3466813⟩,
  ⟨3151477,3466772⟩,
  ⟨3151430,3466731⟩,
  ⟨3151384,3466690⟩,
  ⟨3151337,3466649⟩,
  ⟨3151290,3466608⟩,
  ⟨3151244,3466567⟩,
  ⟨3151197,3466526⟩,
  ⟨3151151,3466485⟩,
  ⟨3151104,3466444⟩,
  ⟨3151058,3466403⟩,
  ⟨3151011,3466362⟩,
  ⟨3150964,3466321⟩,
  ⟨3150918,3466280⟩,
  ⟨3150871,3466239⟩,
  ⟨3150825,3466198⟩,
  ⟨3150778,3466157⟩
]

theorem screenA118500Block13088_13120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13088 screenA118500Boundary13120 screenA118500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13088 screenA118500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13120_13152 : List CellEndpoint := [
  ⟨3150732,3466116⟩,
  ⟨3150685,3466075⟩,
  ⟨3150639,3466034⟩,
  ⟨3150592,3465993⟩,
  ⟨3150546,3465952⟩,
  ⟨3150499,3465911⟩,
  ⟨3150453,3465870⟩,
  ⟨3150406,3465829⟩,
  ⟨3150359,3465788⟩,
  ⟨3150313,3465747⟩,
  ⟨3150266,3465706⟩,
  ⟨3150220,3465665⟩,
  ⟨3150173,3465624⟩,
  ⟨3150127,3465583⟩,
  ⟨3150080,3465542⟩,
  ⟨3150034,3465501⟩,
  ⟨3149987,3465460⟩,
  ⟨3149941,3465419⟩,
  ⟨3149894,3465378⟩,
  ⟨3149848,3465337⟩,
  ⟨3149801,3465297⟩,
  ⟨3149755,3465256⟩,
  ⟨3149708,3465215⟩,
  ⟨3149662,3465174⟩,
  ⟨3149615,3465133⟩,
  ⟨3149569,3465092⟩,
  ⟨3149523,3465051⟩,
  ⟨3149476,3465010⟩,
  ⟨3149430,3464969⟩,
  ⟨3149383,3464928⟩,
  ⟨3149337,3464887⟩,
  ⟨3149290,3464846⟩
]

theorem screenA118500Block13120_13152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13120 screenA118500Boundary13152 screenA118500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13120 screenA118500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13152_13184 : List CellEndpoint := [
  ⟨3149244,3464806⟩,
  ⟨3149197,3464765⟩,
  ⟨3149151,3464724⟩,
  ⟨3149104,3464683⟩,
  ⟨3149058,3464642⟩,
  ⟨3149012,3464601⟩,
  ⟨3148965,3464560⟩,
  ⟨3148919,3464519⟩,
  ⟨3148872,3464478⟩,
  ⟨3148826,3464438⟩,
  ⟨3148779,3464397⟩,
  ⟨3148733,3464356⟩,
  ⟨3148686,3464315⟩,
  ⟨3148640,3464274⟩,
  ⟨3148594,3464233⟩,
  ⟨3148547,3464192⟩,
  ⟨3148501,3464152⟩,
  ⟨3148454,3464111⟩,
  ⟨3148408,3464070⟩,
  ⟨3148362,3464029⟩,
  ⟨3148315,3463988⟩,
  ⟨3148269,3463947⟩,
  ⟨3148222,3463906⟩,
  ⟨3148176,3463866⟩,
  ⟨3148130,3463825⟩,
  ⟨3148083,3463784⟩,
  ⟨3148037,3463743⟩,
  ⟨3147990,3463702⟩,
  ⟨3147944,3463661⟩,
  ⟨3147898,3463621⟩,
  ⟨3147851,3463580⟩,
  ⟨3147805,3463539⟩
]

theorem screenA118500Block13152_13184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13152 screenA118500Boundary13184 screenA118500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13152 screenA118500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13184_13216 : List CellEndpoint := [
  ⟨3147759,3463498⟩,
  ⟨3147712,3463457⟩,
  ⟨3147666,3463417⟩,
  ⟨3147620,3463376⟩,
  ⟨3147573,3463335⟩,
  ⟨3147527,3463294⟩,
  ⟨3147480,3463253⟩,
  ⟨3147434,3463213⟩,
  ⟨3147388,3463172⟩,
  ⟨3147341,3463131⟩,
  ⟨3147295,3463090⟩,
  ⟨3147249,3463049⟩,
  ⟨3147202,3463009⟩,
  ⟨3147156,3462968⟩,
  ⟨3147110,3462927⟩,
  ⟨3147063,3462886⟩,
  ⟨3147017,3462846⟩,
  ⟨3146971,3462805⟩,
  ⟨3146924,3462764⟩,
  ⟨3146878,3462723⟩,
  ⟨3146832,3462682⟩,
  ⟨3146785,3462642⟩,
  ⟨3146739,3462601⟩,
  ⟨3146693,3462560⟩,
  ⟨3146646,3462519⟩,
  ⟨3146600,3462479⟩,
  ⟨3146554,3462438⟩,
  ⟨3146508,3462397⟩,
  ⟨3146461,3462356⟩,
  ⟨3146415,3462316⟩,
  ⟨3146369,3462275⟩,
  ⟨3146322,3462234⟩
]

theorem screenA118500Block13184_13216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13184 screenA118500Boundary13216 screenA118500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13184 screenA118500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13216_13248 : List CellEndpoint := [
  ⟨3146276,3462194⟩,
  ⟨3146230,3462153⟩,
  ⟨3146183,3462112⟩,
  ⟨3146137,3462071⟩,
  ⟨3146091,3462031⟩,
  ⟨3146045,3461990⟩,
  ⟨3145998,3461949⟩,
  ⟨3145952,3461909⟩,
  ⟨3145906,3461868⟩,
  ⟨3145859,3461827⟩,
  ⟨3145813,3461786⟩,
  ⟨3145767,3461746⟩,
  ⟨3145721,3461705⟩,
  ⟨3145674,3461664⟩,
  ⟨3145628,3461624⟩,
  ⟨3145582,3461583⟩,
  ⟨3145536,3461542⟩,
  ⟨3145489,3461502⟩,
  ⟨3145443,3461461⟩,
  ⟨3145397,3461420⟩,
  ⟨3145351,3461380⟩,
  ⟨3145304,3461339⟩,
  ⟨3145258,3461298⟩,
  ⟨3145212,3461258⟩,
  ⟨3145166,3461217⟩,
  ⟨3145119,3461176⟩,
  ⟨3145073,3461136⟩,
  ⟨3145027,3461095⟩,
  ⟨3144981,3461054⟩,
  ⟨3144935,3461014⟩,
  ⟨3144888,3460973⟩,
  ⟨3144842,3460932⟩
]

theorem screenA118500Block13216_13248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13216 screenA118500Boundary13248 screenA118500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13216 screenA118500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13248_13280 : List CellEndpoint := [
  ⟨3144796,3460892⟩,
  ⟨3144750,3460851⟩,
  ⟨3144704,3460810⟩,
  ⟨3144657,3460770⟩,
  ⟨3144611,3460729⟩,
  ⟨3144565,3460688⟩,
  ⟨3144519,3460648⟩,
  ⟨3144473,3460607⟩,
  ⟨3144426,3460567⟩,
  ⟨3144380,3460526⟩,
  ⟨3144334,3460485⟩,
  ⟨3144288,3460445⟩,
  ⟨3144242,3460404⟩,
  ⟨3144195,3460364⟩,
  ⟨3144149,3460323⟩,
  ⟨3144103,3460282⟩,
  ⟨3144057,3460242⟩,
  ⟨3144011,3460201⟩,
  ⟨3143965,3460160⟩,
  ⟨3143918,3460120⟩,
  ⟨3143872,3460079⟩,
  ⟨3143826,3460039⟩,
  ⟨3143780,3459998⟩,
  ⟨3143734,3459958⟩,
  ⟨3143688,3459917⟩,
  ⟨3143642,3459876⟩,
  ⟨3143595,3459836⟩,
  ⟨3143549,3459795⟩,
  ⟨3143503,3459755⟩,
  ⟨3143457,3459714⟩,
  ⟨3143411,3459674⟩,
  ⟨3143365,3459633⟩
]

theorem screenA118500Block13248_13280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13248 screenA118500Boundary13280 screenA118500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13248 screenA118500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13280_13312 : List CellEndpoint := [
  ⟨3143319,3459592⟩,
  ⟨3143273,3459552⟩,
  ⟨3143226,3459511⟩,
  ⟨3143180,3459471⟩,
  ⟨3143134,3459430⟩,
  ⟨3143088,3459390⟩,
  ⟨3143042,3459349⟩,
  ⟨3142996,3459309⟩,
  ⟨3142950,3459268⟩,
  ⟨3142904,3459228⟩,
  ⟨3142858,3459187⟩,
  ⟨3142811,3459146⟩,
  ⟨3142765,3459106⟩,
  ⟨3142719,3459065⟩,
  ⟨3142673,3459025⟩,
  ⟨3142627,3458984⟩,
  ⟨3142581,3458944⟩,
  ⟨3142535,3458903⟩,
  ⟨3142489,3458863⟩,
  ⟨3142443,3458822⟩,
  ⟨3142397,3458782⟩,
  ⟨3142351,3458741⟩,
  ⟨3142305,3458701⟩,
  ⟨3142259,3458660⟩,
  ⟨3142212,3458620⟩,
  ⟨3142166,3458579⟩,
  ⟨3142120,3458539⟩,
  ⟨3142074,3458498⟩,
  ⟨3142028,3458458⟩,
  ⟨3141982,3458417⟩,
  ⟨3141936,3458377⟩,
  ⟨3141890,3458336⟩
]

theorem screenA118500Block13280_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13280 screenA118500Boundary13312 screenA118500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13280 screenA118500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12800_12864 : List CellEndpoint := screenA118500Rows12800_12832++screenA118500Rows12832_12864
theorem screenA118500Block12800_12864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12800 screenA118500Boundary12864 screenA118500Rows12800_12864 :=
  screenA118500Block12800_12832.append screenA118500Block12832_12864

def screenA118500Rows12864_12928 : List CellEndpoint := screenA118500Rows12864_12896++screenA118500Rows12896_12928
theorem screenA118500Block12864_12928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12864 screenA118500Boundary12928 screenA118500Rows12864_12928 :=
  screenA118500Block12864_12896.append screenA118500Block12896_12928

def screenA118500Rows12800_12928 : List CellEndpoint := screenA118500Rows12800_12864++screenA118500Rows12864_12928
theorem screenA118500Block12800_12928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12800 screenA118500Boundary12928 screenA118500Rows12800_12928 :=
  screenA118500Block12800_12864.append screenA118500Block12864_12928

def screenA118500Rows12928_12992 : List CellEndpoint := screenA118500Rows12928_12960++screenA118500Rows12960_12992
theorem screenA118500Block12928_12992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12928 screenA118500Boundary12992 screenA118500Rows12928_12992 :=
  screenA118500Block12928_12960.append screenA118500Block12960_12992

def screenA118500Rows12992_13056 : List CellEndpoint := screenA118500Rows12992_13024++screenA118500Rows13024_13056
theorem screenA118500Block12992_13056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12992 screenA118500Boundary13056 screenA118500Rows12992_13056 :=
  screenA118500Block12992_13024.append screenA118500Block13024_13056

def screenA118500Rows12928_13056 : List CellEndpoint := screenA118500Rows12928_12992++screenA118500Rows12992_13056
theorem screenA118500Block12928_13056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12928 screenA118500Boundary13056 screenA118500Rows12928_13056 :=
  screenA118500Block12928_12992.append screenA118500Block12992_13056

def screenA118500Rows12800_13056 : List CellEndpoint := screenA118500Rows12800_12928++screenA118500Rows12928_13056
theorem screenA118500Block12800_13056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12800 screenA118500Boundary13056 screenA118500Rows12800_13056 :=
  screenA118500Block12800_12928.append screenA118500Block12928_13056

def screenA118500Rows13056_13120 : List CellEndpoint := screenA118500Rows13056_13088++screenA118500Rows13088_13120
theorem screenA118500Block13056_13120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13056 screenA118500Boundary13120 screenA118500Rows13056_13120 :=
  screenA118500Block13056_13088.append screenA118500Block13088_13120

def screenA118500Rows13120_13184 : List CellEndpoint := screenA118500Rows13120_13152++screenA118500Rows13152_13184
theorem screenA118500Block13120_13184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13120 screenA118500Boundary13184 screenA118500Rows13120_13184 :=
  screenA118500Block13120_13152.append screenA118500Block13152_13184

def screenA118500Rows13056_13184 : List CellEndpoint := screenA118500Rows13056_13120++screenA118500Rows13120_13184
theorem screenA118500Block13056_13184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13056 screenA118500Boundary13184 screenA118500Rows13056_13184 :=
  screenA118500Block13056_13120.append screenA118500Block13120_13184

def screenA118500Rows13184_13248 : List CellEndpoint := screenA118500Rows13184_13216++screenA118500Rows13216_13248
theorem screenA118500Block13184_13248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13184 screenA118500Boundary13248 screenA118500Rows13184_13248 :=
  screenA118500Block13184_13216.append screenA118500Block13216_13248

def screenA118500Rows13248_13312 : List CellEndpoint := screenA118500Rows13248_13280++screenA118500Rows13280_13312
theorem screenA118500Block13248_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13248 screenA118500Boundary13312 screenA118500Rows13248_13312 :=
  screenA118500Block13248_13280.append screenA118500Block13280_13312

def screenA118500Rows13184_13312 : List CellEndpoint := screenA118500Rows13184_13248++screenA118500Rows13248_13312
theorem screenA118500Block13184_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13184 screenA118500Boundary13312 screenA118500Rows13184_13312 :=
  screenA118500Block13184_13248.append screenA118500Block13248_13312

def screenA118500Rows13056_13312 : List CellEndpoint := screenA118500Rows13056_13184++screenA118500Rows13184_13312
theorem screenA118500Block13056_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13056 screenA118500Boundary13312 screenA118500Rows13056_13312 :=
  screenA118500Block13056_13184.append screenA118500Block13184_13312

def screenA118500Rows12800_13312 : List CellEndpoint := screenA118500Rows12800_13056++screenA118500Rows13056_13312
theorem screenA118500Block12800_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12800 screenA118500Boundary13312 screenA118500Rows12800_13312 :=
  screenA118500Block12800_13056.append screenA118500Block13056_13312

end V8.RealModel.ScreenGrid
