import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows12288_12320 : List CellEndpoint := [
  ⟨3653392,3929578⟩,
  ⟨3653349,3929538⟩,
  ⟨3653306,3929499⟩,
  ⟨3653263,3929460⟩,
  ⟨3653220,3929421⟩,
  ⟨3653177,3929382⟩,
  ⟨3653134,3929343⟩,
  ⟨3653091,3929304⟩,
  ⟨3653048,3929265⟩,
  ⟨3653005,3929225⟩,
  ⟨3652962,3929186⟩,
  ⟨3652919,3929147⟩,
  ⟨3652877,3929108⟩,
  ⟨3652834,3929069⟩,
  ⟨3652791,3929030⟩,
  ⟨3652748,3928991⟩,
  ⟨3652705,3928952⟩,
  ⟨3652662,3928913⟩,
  ⟨3652619,3928874⟩,
  ⟨3652576,3928834⟩,
  ⟨3652533,3928795⟩,
  ⟨3652490,3928756⟩,
  ⟨3652447,3928717⟩,
  ⟨3652405,3928678⟩,
  ⟨3652362,3928639⟩,
  ⟨3652319,3928600⟩,
  ⟨3652276,3928561⟩,
  ⟨3652233,3928522⟩,
  ⟨3652190,3928483⟩,
  ⟨3652147,3928444⟩,
  ⟨3652104,3928405⟩,
  ⟨3652062,3928366⟩
]

theorem screenB585100Block12288_12320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary12320 screenB585100Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12288 screenB585100Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12320_12352 : List CellEndpoint := [
  ⟨3652019,3928327⟩,
  ⟨3651976,3928288⟩,
  ⟨3651933,3928248⟩,
  ⟨3651890,3928209⟩,
  ⟨3651847,3928170⟩,
  ⟨3651804,3928131⟩,
  ⟨3651762,3928092⟩,
  ⟨3651719,3928053⟩,
  ⟨3651676,3928014⟩,
  ⟨3651633,3927975⟩,
  ⟨3651590,3927936⟩,
  ⟨3651547,3927897⟩,
  ⟨3651505,3927858⟩,
  ⟨3651462,3927819⟩,
  ⟨3651419,3927780⟩,
  ⟨3651376,3927741⟩,
  ⟨3651333,3927702⟩,
  ⟨3651290,3927663⟩,
  ⟨3651248,3927624⟩,
  ⟨3651205,3927585⟩,
  ⟨3651162,3927546⟩,
  ⟨3651119,3927507⟩,
  ⟨3651076,3927468⟩,
  ⟨3651034,3927429⟩,
  ⟨3650991,3927390⟩,
  ⟨3650948,3927351⟩,
  ⟨3650905,3927312⟩,
  ⟨3650862,3927273⟩,
  ⟨3650820,3927234⟩,
  ⟨3650777,3927195⟩,
  ⟨3650734,3927156⟩,
  ⟨3650691,3927117⟩
]

theorem screenB585100Block12320_12352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12320 screenB585100Boundary12352 screenB585100Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12320 screenB585100Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12352_12384 : List CellEndpoint := [
  ⟨3650649,3927078⟩,
  ⟨3650606,3927039⟩,
  ⟨3650563,3927001⟩,
  ⟨3650520,3926962⟩,
  ⟨3650477,3926923⟩,
  ⟨3650435,3926884⟩,
  ⟨3650392,3926845⟩,
  ⟨3650349,3926806⟩,
  ⟨3650306,3926767⟩,
  ⟨3650264,3926728⟩,
  ⟨3650221,3926689⟩,
  ⟨3650178,3926650⟩,
  ⟨3650135,3926611⟩,
  ⟨3650093,3926572⟩,
  ⟨3650050,3926533⟩,
  ⟨3650007,3926494⟩,
  ⟨3649965,3926455⟩,
  ⟨3649922,3926417⟩,
  ⟨3649879,3926378⟩,
  ⟨3649836,3926339⟩,
  ⟨3649794,3926300⟩,
  ⟨3649751,3926261⟩,
  ⟨3649708,3926222⟩,
  ⟨3649666,3926183⟩,
  ⟨3649623,3926144⟩,
  ⟨3649580,3926105⟩,
  ⟨3649537,3926066⟩,
  ⟨3649495,3926028⟩,
  ⟨3649452,3925989⟩,
  ⟨3649409,3925950⟩,
  ⟨3649367,3925911⟩,
  ⟨3649324,3925872⟩
]

theorem screenB585100Block12352_12384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12352 screenB585100Boundary12384 screenB585100Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12352 screenB585100Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12384_12416 : List CellEndpoint := [
  ⟨3649281,3925833⟩,
  ⟨3649239,3925794⟩,
  ⟨3649196,3925755⟩,
  ⟨3649153,3925717⟩,
  ⟨3649111,3925678⟩,
  ⟨3649068,3925639⟩,
  ⟨3649025,3925600⟩,
  ⟨3648983,3925561⟩,
  ⟨3648940,3925522⟩,
  ⟨3648897,3925483⟩,
  ⟨3648855,3925445⟩,
  ⟨3648812,3925406⟩,
  ⟨3648769,3925367⟩,
  ⟨3648727,3925328⟩,
  ⟨3648684,3925289⟩,
  ⟨3648641,3925250⟩,
  ⟨3648599,3925212⟩,
  ⟨3648556,3925173⟩,
  ⟨3648513,3925134⟩,
  ⟨3648471,3925095⟩,
  ⟨3648428,3925056⟩,
  ⟨3648386,3925018⟩,
  ⟨3648343,3924979⟩,
  ⟨3648300,3924940⟩,
  ⟨3648258,3924901⟩,
  ⟨3648215,3924862⟩,
  ⟨3648173,3924824⟩,
  ⟨3648130,3924785⟩,
  ⟨3648087,3924746⟩,
  ⟨3648045,3924707⟩,
  ⟨3648002,3924668⟩,
  ⟨3647960,3924630⟩
]

theorem screenB585100Block12384_12416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12384 screenB585100Boundary12416 screenB585100Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12384 screenB585100Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12416_12448 : List CellEndpoint := [
  ⟨3647917,3924591⟩,
  ⟨3647874,3924552⟩,
  ⟨3647832,3924513⟩,
  ⟨3647789,3924474⟩,
  ⟨3647747,3924436⟩,
  ⟨3647704,3924397⟩,
  ⟨3647661,3924358⟩,
  ⟨3647619,3924319⟩,
  ⟨3647576,3924281⟩,
  ⟨3647534,3924242⟩,
  ⟨3647491,3924203⟩,
  ⟨3647449,3924164⟩,
  ⟨3647406,3924126⟩,
  ⟨3647363,3924087⟩,
  ⟨3647321,3924048⟩,
  ⟨3647278,3924009⟩,
  ⟨3647236,3923971⟩,
  ⟨3647193,3923932⟩,
  ⟨3647151,3923893⟩,
  ⟨3647108,3923854⟩,
  ⟨3647066,3923816⟩,
  ⟨3647023,3923777⟩,
  ⟨3646981,3923738⟩,
  ⟨3646938,3923700⟩,
  ⟨3646895,3923661⟩,
  ⟨3646853,3923622⟩,
  ⟨3646810,3923583⟩,
  ⟨3646768,3923545⟩,
  ⟨3646725,3923506⟩,
  ⟨3646683,3923467⟩,
  ⟨3646640,3923429⟩,
  ⟨3646598,3923390⟩
]

theorem screenB585100Block12416_12448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12416 screenB585100Boundary12448 screenB585100Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12416 screenB585100Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12448_12480 : List CellEndpoint := [
  ⟨3646555,3923351⟩,
  ⟨3646513,3923313⟩,
  ⟨3646470,3923274⟩,
  ⟨3646428,3923235⟩,
  ⟨3646385,3923197⟩,
  ⟨3646343,3923158⟩,
  ⟨3646300,3923119⟩,
  ⟨3646258,3923081⟩,
  ⟨3646215,3923042⟩,
  ⟨3646173,3923003⟩,
  ⟨3646130,3922965⟩,
  ⟨3646088,3922926⟩,
  ⟨3646045,3922887⟩,
  ⟨3646003,3922849⟩,
  ⟨3645960,3922810⟩,
  ⟨3645918,3922771⟩,
  ⟨3645876,3922733⟩,
  ⟨3645833,3922694⟩,
  ⟨3645791,3922655⟩,
  ⟨3645748,3922617⟩,
  ⟨3645706,3922578⟩,
  ⟨3645663,3922539⟩,
  ⟨3645621,3922501⟩,
  ⟨3645578,3922462⟩,
  ⟨3645536,3922423⟩,
  ⟨3645493,3922385⟩,
  ⟨3645451,3922346⟩,
  ⟨3645409,3922308⟩,
  ⟨3645366,3922269⟩,
  ⟨3645324,3922230⟩,
  ⟨3645281,3922192⟩,
  ⟨3645239,3922153⟩
]

theorem screenB585100Block12448_12480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12448 screenB585100Boundary12480 screenB585100Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12448 screenB585100Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12480_12512 : List CellEndpoint := [
  ⟨3645196,3922115⟩,
  ⟨3645154,3922076⟩,
  ⟨3645111,3922037⟩,
  ⟨3645069,3921999⟩,
  ⟨3645027,3921960⟩,
  ⟨3644984,3921922⟩,
  ⟨3644942,3921883⟩,
  ⟨3644899,3921844⟩,
  ⟨3644857,3921806⟩,
  ⟨3644815,3921767⟩,
  ⟨3644772,3921729⟩,
  ⟨3644730,3921690⟩,
  ⟨3644687,3921652⟩,
  ⟨3644645,3921613⟩,
  ⟨3644603,3921574⟩,
  ⟨3644560,3921536⟩,
  ⟨3644518,3921497⟩,
  ⟨3644475,3921459⟩,
  ⟨3644433,3921420⟩,
  ⟨3644391,3921382⟩,
  ⟨3644348,3921343⟩,
  ⟨3644306,3921305⟩,
  ⟨3644264,3921266⟩,
  ⟨3644221,3921227⟩,
  ⟨3644179,3921189⟩,
  ⟨3644137,3921150⟩,
  ⟨3644094,3921112⟩,
  ⟨3644052,3921073⟩,
  ⟨3644010,3921035⟩,
  ⟨3643967,3920996⟩,
  ⟨3643925,3920958⟩,
  ⟨3643882,3920919⟩
]

theorem screenB585100Block12480_12512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12480 screenB585100Boundary12512 screenB585100Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12480 screenB585100Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12512_12544 : List CellEndpoint := [
  ⟨3643840,3920881⟩,
  ⟨3643798,3920842⟩,
  ⟨3643755,3920804⟩,
  ⟨3643713,3920765⟩,
  ⟨3643671,3920727⟩,
  ⟨3643628,3920688⟩,
  ⟨3643586,3920650⟩,
  ⟨3643544,3920611⟩,
  ⟨3643502,3920573⟩,
  ⟨3643459,3920534⟩,
  ⟨3643417,3920496⟩,
  ⟨3643375,3920457⟩,
  ⟨3643332,3920419⟩,
  ⟨3643290,3920380⟩,
  ⟨3643248,3920342⟩,
  ⟨3643205,3920303⟩,
  ⟨3643163,3920265⟩,
  ⟨3643121,3920226⟩,
  ⟨3643079,3920188⟩,
  ⟨3643036,3920149⟩,
  ⟨3642994,3920111⟩,
  ⟨3642952,3920072⟩,
  ⟨3642909,3920034⟩,
  ⟨3642867,3919996⟩,
  ⟨3642825,3919957⟩,
  ⟨3642783,3919919⟩,
  ⟨3642740,3919880⟩,
  ⟨3642698,3919842⟩,
  ⟨3642656,3919803⟩,
  ⟨3642614,3919765⟩,
  ⟨3642571,3919726⟩,
  ⟨3642529,3919688⟩
]

theorem screenB585100Block12512_12544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12512 screenB585100Boundary12544 screenB585100Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12512 screenB585100Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12544_12576 : List CellEndpoint := [
  ⟨3642487,3919650⟩,
  ⟨3642445,3919611⟩,
  ⟨3642402,3919573⟩,
  ⟨3642360,3919534⟩,
  ⟨3642318,3919496⟩,
  ⟨3642276,3919458⟩,
  ⟨3642233,3919419⟩,
  ⟨3642191,3919381⟩,
  ⟨3642149,3919342⟩,
  ⟨3642107,3919304⟩,
  ⟨3642064,3919265⟩,
  ⟨3642022,3919227⟩,
  ⟨3641980,3919189⟩,
  ⟨3641938,3919150⟩,
  ⟨3641896,3919112⟩,
  ⟨3641853,3919073⟩,
  ⟨3641811,3919035⟩,
  ⟨3641769,3918997⟩,
  ⟨3641727,3918958⟩,
  ⟨3641685,3918920⟩,
  ⟨3641642,3918882⟩,
  ⟨3641600,3918843⟩,
  ⟨3641558,3918805⟩,
  ⟨3641516,3918766⟩,
  ⟨3641474,3918728⟩,
  ⟨3641431,3918690⟩,
  ⟨3641389,3918651⟩,
  ⟨3641347,3918613⟩,
  ⟨3641305,3918575⟩,
  ⟨3641263,3918536⟩,
  ⟨3641221,3918498⟩,
  ⟨3641178,3918460⟩
]

theorem screenB585100Block12544_12576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12544 screenB585100Boundary12576 screenB585100Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12544 screenB585100Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12576_12608 : List CellEndpoint := [
  ⟨3641136,3918421⟩,
  ⟨3641094,3918383⟩,
  ⟨3641052,3918345⟩,
  ⟨3641010,3918306⟩,
  ⟨3640968,3918268⟩,
  ⟨3640925,3918230⟩,
  ⟨3640883,3918191⟩,
  ⟨3640841,3918153⟩,
  ⟨3640799,3918115⟩,
  ⟨3640757,3918076⟩,
  ⟨3640715,3918038⟩,
  ⟨3640673,3918000⟩,
  ⟨3640630,3917961⟩,
  ⟨3640588,3917923⟩,
  ⟨3640546,3917885⟩,
  ⟨3640504,3917847⟩,
  ⟨3640462,3917808⟩,
  ⟨3640420,3917770⟩,
  ⟨3640378,3917732⟩,
  ⟨3640336,3917693⟩,
  ⟨3640293,3917655⟩,
  ⟨3640251,3917617⟩,
  ⟨3640209,3917578⟩,
  ⟨3640167,3917540⟩,
  ⟨3640125,3917502⟩,
  ⟨3640083,3917464⟩,
  ⟨3640041,3917425⟩,
  ⟨3639999,3917387⟩,
  ⟨3639957,3917349⟩,
  ⟨3639915,3917311⟩,
  ⟨3639872,3917272⟩,
  ⟨3639830,3917234⟩
]

theorem screenB585100Block12576_12608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12576 screenB585100Boundary12608 screenB585100Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12576 screenB585100Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12608_12640 : List CellEndpoint := [
  ⟨3639788,3917196⟩,
  ⟨3639746,3917158⟩,
  ⟨3639704,3917119⟩,
  ⟨3639662,3917081⟩,
  ⟨3639620,3917043⟩,
  ⟨3639578,3917005⟩,
  ⟨3639536,3916966⟩,
  ⟨3639494,3916928⟩,
  ⟨3639452,3916890⟩,
  ⟨3639410,3916852⟩,
  ⟨3639368,3916813⟩,
  ⟨3639326,3916775⟩,
  ⟨3639283,3916737⟩,
  ⟨3639241,3916699⟩,
  ⟨3639199,3916661⟩,
  ⟨3639157,3916622⟩,
  ⟨3639115,3916584⟩,
  ⟨3639073,3916546⟩,
  ⟨3639031,3916508⟩,
  ⟨3638989,3916469⟩,
  ⟨3638947,3916431⟩,
  ⟨3638905,3916393⟩,
  ⟨3638863,3916355⟩,
  ⟨3638821,3916317⟩,
  ⟨3638779,3916278⟩,
  ⟨3638737,3916240⟩,
  ⟨3638695,3916202⟩,
  ⟨3638653,3916164⟩,
  ⟨3638611,3916126⟩,
  ⟨3638569,3916088⟩,
  ⟨3638527,3916049⟩,
  ⟨3638485,3916011⟩
]

theorem screenB585100Block12608_12640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12608 screenB585100Boundary12640 screenB585100Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12608 screenB585100Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12640_12672 : List CellEndpoint := [
  ⟨3638443,3915973⟩,
  ⟨3638401,3915935⟩,
  ⟨3638359,3915897⟩,
  ⟨3638317,3915859⟩,
  ⟨3638275,3915820⟩,
  ⟨3638233,3915782⟩,
  ⟨3638191,3915744⟩,
  ⟨3638149,3915706⟩,
  ⟨3638107,3915668⟩,
  ⟨3638065,3915630⟩,
  ⟨3638023,3915592⟩,
  ⟨3637981,3915553⟩,
  ⟨3637939,3915515⟩,
  ⟨3637897,3915477⟩,
  ⟨3637855,3915439⟩,
  ⟨3637813,3915401⟩,
  ⟨3637771,3915363⟩,
  ⟨3637729,3915325⟩,
  ⟨3637688,3915286⟩,
  ⟨3637646,3915248⟩,
  ⟨3637604,3915210⟩,
  ⟨3637562,3915172⟩,
  ⟨3637520,3915134⟩,
  ⟨3637478,3915096⟩,
  ⟨3637436,3915058⟩,
  ⟨3637394,3915020⟩,
  ⟨3637352,3914982⟩,
  ⟨3637310,3914943⟩,
  ⟨3637268,3914905⟩,
  ⟨3637226,3914867⟩,
  ⟨3637184,3914829⟩,
  ⟨3637142,3914791⟩
]

theorem screenB585100Block12640_12672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12640 screenB585100Boundary12672 screenB585100Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12640 screenB585100Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12672_12704 : List CellEndpoint := [
  ⟨3637101,3914753⟩,
  ⟨3637059,3914715⟩,
  ⟨3637017,3914677⟩,
  ⟨3636975,3914639⟩,
  ⟨3636933,3914601⟩,
  ⟨3636891,3914563⟩,
  ⟨3636849,3914525⟩,
  ⟨3636807,3914487⟩,
  ⟨3636765,3914448⟩,
  ⟨3636723,3914410⟩,
  ⟨3636682,3914372⟩,
  ⟨3636640,3914334⟩,
  ⟨3636598,3914296⟩,
  ⟨3636556,3914258⟩,
  ⟨3636514,3914220⟩,
  ⟨3636472,3914182⟩,
  ⟨3636430,3914144⟩,
  ⟨3636388,3914106⟩,
  ⟨3636347,3914068⟩,
  ⟨3636305,3914030⟩,
  ⟨3636263,3913992⟩,
  ⟨3636221,3913954⟩,
  ⟨3636179,3913916⟩,
  ⟨3636137,3913878⟩,
  ⟨3636095,3913840⟩,
  ⟨3636054,3913802⟩,
  ⟨3636012,3913764⟩,
  ⟨3635970,3913726⟩,
  ⟨3635928,3913688⟩,
  ⟨3635886,3913650⟩,
  ⟨3635844,3913612⟩,
  ⟨3635803,3913574⟩
]

theorem screenB585100Block12672_12704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12672 screenB585100Boundary12704 screenB585100Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12672 screenB585100Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12704_12736 : List CellEndpoint := [
  ⟨3635761,3913536⟩,
  ⟨3635719,3913498⟩,
  ⟨3635677,3913460⟩,
  ⟨3635635,3913422⟩,
  ⟨3635593,3913384⟩,
  ⟨3635552,3913346⟩,
  ⟨3635510,3913308⟩,
  ⟨3635468,3913270⟩,
  ⟨3635426,3913232⟩,
  ⟨3635384,3913194⟩,
  ⟨3635343,3913156⟩,
  ⟨3635301,3913118⟩,
  ⟨3635259,3913080⟩,
  ⟨3635217,3913042⟩,
  ⟨3635175,3913004⟩,
  ⟨3635134,3912966⟩,
  ⟨3635092,3912928⟩,
  ⟨3635050,3912890⟩,
  ⟨3635008,3912852⟩,
  ⟨3634966,3912814⟩,
  ⟨3634925,3912776⟩,
  ⟨3634883,3912738⟩,
  ⟨3634841,3912700⟩,
  ⟨3634799,3912663⟩,
  ⟨3634758,3912625⟩,
  ⟨3634716,3912587⟩,
  ⟨3634674,3912549⟩,
  ⟨3634632,3912511⟩,
  ⟨3634590,3912473⟩,
  ⟨3634549,3912435⟩,
  ⟨3634507,3912397⟩,
  ⟨3634465,3912359⟩
]

theorem screenB585100Block12704_12736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12704 screenB585100Boundary12736 screenB585100Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12704 screenB585100Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12736_12768 : List CellEndpoint := [
  ⟨3634423,3912321⟩,
  ⟨3634382,3912283⟩,
  ⟨3634340,3912245⟩,
  ⟨3634298,3912208⟩,
  ⟨3634256,3912170⟩,
  ⟨3634215,3912132⟩,
  ⟨3634173,3912094⟩,
  ⟨3634131,3912056⟩,
  ⟨3634090,3912018⟩,
  ⟨3634048,3911980⟩,
  ⟨3634006,3911942⟩,
  ⟨3633964,3911904⟩,
  ⟨3633923,3911866⟩,
  ⟨3633881,3911829⟩,
  ⟨3633839,3911791⟩,
  ⟨3633798,3911753⟩,
  ⟨3633756,3911715⟩,
  ⟨3633714,3911677⟩,
  ⟨3633672,3911639⟩,
  ⟨3633631,3911601⟩,
  ⟨3633589,3911564⟩,
  ⟨3633547,3911526⟩,
  ⟨3633506,3911488⟩,
  ⟨3633464,3911450⟩,
  ⟨3633422,3911412⟩,
  ⟨3633381,3911374⟩,
  ⟨3633339,3911336⟩,
  ⟨3633297,3911299⟩,
  ⟨3633256,3911261⟩,
  ⟨3633214,3911223⟩,
  ⟨3633172,3911185⟩,
  ⟨3633131,3911147⟩
]

theorem screenB585100Block12736_12768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12736 screenB585100Boundary12768 screenB585100Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12736 screenB585100Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12768_12800 : List CellEndpoint := [
  ⟨3633089,3911109⟩,
  ⟨3633047,3911072⟩,
  ⟨3633006,3911034⟩,
  ⟨3632964,3910996⟩,
  ⟨3632922,3910958⟩,
  ⟨3632881,3910920⟩,
  ⟨3632839,3910882⟩,
  ⟨3632797,3910845⟩,
  ⟨3632756,3910807⟩,
  ⟨3632714,3910769⟩,
  ⟨3632672,3910731⟩,
  ⟨3632631,3910693⟩,
  ⟨3632589,3910656⟩,
  ⟨3632548,3910618⟩,
  ⟨3632506,3910580⟩,
  ⟨3632464,3910542⟩,
  ⟨3632423,3910504⟩,
  ⟨3632381,3910467⟩,
  ⟨3632340,3910429⟩,
  ⟨3632298,3910391⟩,
  ⟨3632256,3910353⟩,
  ⟨3632215,3910316⟩,
  ⟨3632173,3910278⟩,
  ⟨3632131,3910240⟩,
  ⟨3632090,3910202⟩,
  ⟨3632048,3910165⟩,
  ⟨3632007,3910127⟩,
  ⟨3631965,3910089⟩,
  ⟨3631924,3910051⟩,
  ⟨3631882,3910014⟩,
  ⟨3631840,3909976⟩,
  ⟨3631799,3909938⟩
]

theorem screenB585100Block12768_12800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12768 screenB585100Boundary12800 screenB585100Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12768 screenB585100Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12800_12832 : List CellEndpoint := [
  ⟨3631757,3909900⟩,
  ⟨3631716,3909863⟩,
  ⟨3631674,3909825⟩,
  ⟨3631632,3909787⟩,
  ⟨3631591,3909749⟩,
  ⟨3631549,3909712⟩,
  ⟨3631508,3909674⟩,
  ⟨3631466,3909636⟩,
  ⟨3631425,3909598⟩,
  ⟨3631383,3909561⟩,
  ⟨3631341,3909523⟩,
  ⟨3631300,3909485⟩,
  ⟨3631258,3909448⟩,
  ⟨3631217,3909410⟩,
  ⟨3631175,3909372⟩,
  ⟨3631134,3909334⟩,
  ⟨3631092,3909297⟩,
  ⟨3631051,3909259⟩,
  ⟨3631009,3909221⟩,
  ⟨3630968,3909184⟩,
  ⟨3630926,3909146⟩,
  ⟨3630885,3909108⟩,
  ⟨3630843,3909071⟩,
  ⟨3630801,3909033⟩,
  ⟨3630760,3908995⟩,
  ⟨3630718,3908957⟩,
  ⟨3630677,3908920⟩,
  ⟨3630635,3908882⟩,
  ⟨3630594,3908844⟩,
  ⟨3630552,3908807⟩,
  ⟨3630511,3908769⟩,
  ⟨3630469,3908731⟩
]

theorem screenB585100Block12800_12832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12800 screenB585100Boundary12832 screenB585100Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12800 screenB585100Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12832_12864 : List CellEndpoint := [
  ⟨3630428,3908694⟩,
  ⟨3630386,3908656⟩,
  ⟨3630345,3908618⟩,
  ⟨3630303,3908581⟩,
  ⟨3630262,3908543⟩,
  ⟨3630220,3908506⟩,
  ⟨3630179,3908468⟩,
  ⟨3630137,3908430⟩,
  ⟨3630096,3908393⟩,
  ⟨3630054,3908355⟩,
  ⟨3630013,3908317⟩,
  ⟨3629971,3908280⟩,
  ⟨3629930,3908242⟩,
  ⟨3629889,3908204⟩,
  ⟨3629847,3908167⟩,
  ⟨3629806,3908129⟩,
  ⟨3629764,3908092⟩,
  ⟨3629723,3908054⟩,
  ⟨3629681,3908016⟩,
  ⟨3629640,3907979⟩,
  ⟨3629598,3907941⟩,
  ⟨3629557,3907904⟩,
  ⟨3629515,3907866⟩,
  ⟨3629474,3907828⟩,
  ⟨3629433,3907791⟩,
  ⟨3629391,3907753⟩,
  ⟨3629350,3907716⟩,
  ⟨3629308,3907678⟩,
  ⟨3629267,3907640⟩,
  ⟨3629225,3907603⟩,
  ⟨3629184,3907565⟩,
  ⟨3629143,3907528⟩
]

theorem screenB585100Block12832_12864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12832 screenB585100Boundary12864 screenB585100Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12832 screenB585100Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12864_12896 : List CellEndpoint := [
  ⟨3629101,3907490⟩,
  ⟨3629060,3907452⟩,
  ⟨3629018,3907415⟩,
  ⟨3628977,3907377⟩,
  ⟨3628936,3907340⟩,
  ⟨3628894,3907302⟩,
  ⟨3628853,3907265⟩,
  ⟨3628811,3907227⟩,
  ⟨3628770,3907190⟩,
  ⟨3628729,3907152⟩,
  ⟨3628687,3907114⟩,
  ⟨3628646,3907077⟩,
  ⟨3628604,3907039⟩,
  ⟨3628563,3907002⟩,
  ⟨3628522,3906964⟩,
  ⟨3628480,3906927⟩,
  ⟨3628439,3906889⟩,
  ⟨3628397,3906852⟩,
  ⟨3628356,3906814⟩,
  ⟨3628315,3906777⟩,
  ⟨3628273,3906739⟩,
  ⟨3628232,3906701⟩,
  ⟨3628191,3906664⟩,
  ⟨3628149,3906626⟩,
  ⟨3628108,3906589⟩,
  ⟨3628067,3906551⟩,
  ⟨3628025,3906514⟩,
  ⟨3627984,3906476⟩,
  ⟨3627942,3906439⟩,
  ⟨3627901,3906401⟩,
  ⟨3627860,3906364⟩,
  ⟨3627818,3906326⟩
]

theorem screenB585100Block12864_12896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12864 screenB585100Boundary12896 screenB585100Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12864 screenB585100Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12896_12928 : List CellEndpoint := [
  ⟨3627777,3906289⟩,
  ⟨3627736,3906251⟩,
  ⟨3627694,3906214⟩,
  ⟨3627653,3906176⟩,
  ⟨3627612,3906139⟩,
  ⟨3627570,3906101⟩,
  ⟨3627529,3906064⟩,
  ⟨3627488,3906027⟩,
  ⟨3627447,3905989⟩,
  ⟨3627405,3905952⟩,
  ⟨3627364,3905914⟩,
  ⟨3627323,3905877⟩,
  ⟨3627281,3905839⟩,
  ⟨3627240,3905802⟩,
  ⟨3627199,3905764⟩,
  ⟨3627157,3905727⟩,
  ⟨3627116,3905689⟩,
  ⟨3627075,3905652⟩,
  ⟨3627034,3905614⟩,
  ⟨3626992,3905577⟩,
  ⟨3626951,3905540⟩,
  ⟨3626910,3905502⟩,
  ⟨3626868,3905465⟩,
  ⟨3626827,3905427⟩,
  ⟨3626786,3905390⟩,
  ⟨3626745,3905352⟩,
  ⟨3626703,3905315⟩,
  ⟨3626662,3905278⟩,
  ⟨3626621,3905240⟩,
  ⟨3626579,3905203⟩,
  ⟨3626538,3905165⟩,
  ⟨3626497,3905128⟩
]

theorem screenB585100Block12896_12928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12896 screenB585100Boundary12928 screenB585100Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12896 screenB585100Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12928_12960 : List CellEndpoint := [
  ⟨3626456,3905090⟩,
  ⟨3626414,3905053⟩,
  ⟨3626373,3905016⟩,
  ⟨3626332,3904978⟩,
  ⟨3626291,3904941⟩,
  ⟨3626249,3904903⟩,
  ⟨3626208,3904866⟩,
  ⟨3626167,3904829⟩,
  ⟨3626126,3904791⟩,
  ⟨3626085,3904754⟩,
  ⟨3626043,3904716⟩,
  ⟨3626002,3904679⟩,
  ⟨3625961,3904642⟩,
  ⟨3625920,3904604⟩,
  ⟨3625878,3904567⟩,
  ⟨3625837,3904530⟩,
  ⟨3625796,3904492⟩,
  ⟨3625755,3904455⟩,
  ⟨3625714,3904417⟩,
  ⟨3625672,3904380⟩,
  ⟨3625631,3904343⟩,
  ⟨3625590,3904305⟩,
  ⟨3625549,3904268⟩,
  ⟨3625508,3904231⟩,
  ⟨3625466,3904193⟩,
  ⟨3625425,3904156⟩,
  ⟨3625384,3904119⟩,
  ⟨3625343,3904081⟩,
  ⟨3625302,3904044⟩,
  ⟨3625260,3904007⟩,
  ⟨3625219,3903969⟩,
  ⟨3625178,3903932⟩
]

theorem screenB585100Block12928_12960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12928 screenB585100Boundary12960 screenB585100Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12928 screenB585100Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12960_12992 : List CellEndpoint := [
  ⟨3625137,3903895⟩,
  ⟨3625096,3903857⟩,
  ⟨3625055,3903820⟩,
  ⟨3625013,3903783⟩,
  ⟨3624972,3903745⟩,
  ⟨3624931,3903708⟩,
  ⟨3624890,3903671⟩,
  ⟨3624849,3903633⟩,
  ⟨3624808,3903596⟩,
  ⟨3624766,3903559⟩,
  ⟨3624725,3903521⟩,
  ⟨3624684,3903484⟩,
  ⟨3624643,3903447⟩,
  ⟨3624602,3903410⟩,
  ⟨3624561,3903372⟩,
  ⟨3624520,3903335⟩,
  ⟨3624478,3903298⟩,
  ⟨3624437,3903260⟩,
  ⟨3624396,3903223⟩,
  ⟨3624355,3903186⟩,
  ⟨3624314,3903149⟩,
  ⟨3624273,3903111⟩,
  ⟨3624232,3903074⟩,
  ⟨3624191,3903037⟩,
  ⟨3624149,3902999⟩,
  ⟨3624108,3902962⟩,
  ⟨3624067,3902925⟩,
  ⟨3624026,3902888⟩,
  ⟨3623985,3902850⟩,
  ⟨3623944,3902813⟩,
  ⟨3623903,3902776⟩,
  ⟨3623862,3902739⟩
]

theorem screenB585100Block12960_12992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12960 screenB585100Boundary12992 screenB585100Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12960 screenB585100Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12992_13024 : List CellEndpoint := [
  ⟨3623821,3902701⟩,
  ⟨3623780,3902664⟩,
  ⟨3623738,3902627⟩,
  ⟨3623697,3902590⟩,
  ⟨3623656,3902552⟩,
  ⟨3623615,3902515⟩,
  ⟨3623574,3902478⟩,
  ⟨3623533,3902441⟩,
  ⟨3623492,3902403⟩,
  ⟨3623451,3902366⟩,
  ⟨3623410,3902329⟩,
  ⟨3623369,3902292⟩,
  ⟨3623328,3902255⟩,
  ⟨3623287,3902217⟩,
  ⟨3623246,3902180⟩,
  ⟨3623205,3902143⟩,
  ⟨3623163,3902106⟩,
  ⟨3623122,3902069⟩,
  ⟨3623081,3902031⟩,
  ⟨3623040,3901994⟩,
  ⟨3622999,3901957⟩,
  ⟨3622958,3901920⟩,
  ⟨3622917,3901883⟩,
  ⟨3622876,3901845⟩,
  ⟨3622835,3901808⟩,
  ⟨3622794,3901771⟩,
  ⟨3622753,3901734⟩,
  ⟨3622712,3901697⟩,
  ⟨3622671,3901659⟩,
  ⟨3622630,3901622⟩,
  ⟨3622589,3901585⟩,
  ⟨3622548,3901548⟩
]

theorem screenB585100Block12992_13024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12992 screenB585100Boundary13024 screenB585100Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12992 screenB585100Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13024_13056 : List CellEndpoint := [
  ⟨3622507,3901511⟩,
  ⟨3622466,3901474⟩,
  ⟨3622425,3901436⟩,
  ⟨3622384,3901399⟩,
  ⟨3622343,3901362⟩,
  ⟨3622302,3901325⟩,
  ⟨3622261,3901288⟩,
  ⟨3622220,3901251⟩,
  ⟨3622179,3901214⟩,
  ⟨3622138,3901176⟩,
  ⟨3622097,3901139⟩,
  ⟨3622056,3901102⟩,
  ⟨3622015,3901065⟩,
  ⟨3621974,3901028⟩,
  ⟨3621933,3900991⟩,
  ⟨3621892,3900954⟩,
  ⟨3621851,3900916⟩,
  ⟨3621810,3900879⟩,
  ⟨3621769,3900842⟩,
  ⟨3621728,3900805⟩,
  ⟨3621687,3900768⟩,
  ⟨3621646,3900731⟩,
  ⟨3621605,3900694⟩,
  ⟨3621564,3900657⟩,
  ⟨3621523,3900619⟩,
  ⟨3621482,3900582⟩,
  ⟨3621441,3900545⟩,
  ⟨3621400,3900508⟩,
  ⟨3621359,3900471⟩,
  ⟨3621318,3900434⟩,
  ⟨3621278,3900397⟩,
  ⟨3621237,3900360⟩
]

theorem screenB585100Block13024_13056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13024 screenB585100Boundary13056 screenB585100Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13024 screenB585100Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13056_13088 : List CellEndpoint := [
  ⟨3621196,3900323⟩,
  ⟨3621155,3900286⟩,
  ⟨3621114,3900249⟩,
  ⟨3621073,3900211⟩,
  ⟨3621032,3900174⟩,
  ⟨3620991,3900137⟩,
  ⟨3620950,3900100⟩,
  ⟨3620909,3900063⟩,
  ⟨3620868,3900026⟩,
  ⟨3620827,3899989⟩,
  ⟨3620786,3899952⟩,
  ⟨3620745,3899915⟩,
  ⟨3620705,3899878⟩,
  ⟨3620664,3899841⟩,
  ⟨3620623,3899804⟩,
  ⟨3620582,3899767⟩,
  ⟨3620541,3899730⟩,
  ⟨3620500,3899693⟩,
  ⟨3620459,3899656⟩,
  ⟨3620418,3899619⟩,
  ⟨3620377,3899582⟩,
  ⟨3620337,3899545⟩,
  ⟨3620296,3899507⟩,
  ⟨3620255,3899470⟩,
  ⟨3620214,3899433⟩,
  ⟨3620173,3899396⟩,
  ⟨3620132,3899359⟩,
  ⟨3620091,3899322⟩,
  ⟨3620050,3899285⟩,
  ⟨3620010,3899248⟩,
  ⟨3619969,3899211⟩,
  ⟨3619928,3899174⟩
]

theorem screenB585100Block13056_13088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13056 screenB585100Boundary13088 screenB585100Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13056 screenB585100Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13088_13120 : List CellEndpoint := [
  ⟨3619887,3899137⟩,
  ⟨3619846,3899100⟩,
  ⟨3619805,3899063⟩,
  ⟨3619764,3899026⟩,
  ⟨3619724,3898989⟩,
  ⟨3619683,3898952⟩,
  ⟨3619642,3898915⟩,
  ⟨3619601,3898878⟩,
  ⟨3619560,3898841⟩,
  ⟨3619519,3898804⟩,
  ⟨3619479,3898767⟩,
  ⟨3619438,3898730⟩,
  ⟨3619397,3898693⟩,
  ⟨3619356,3898656⟩,
  ⟨3619315,3898619⟩,
  ⟨3619274,3898583⟩,
  ⟨3619234,3898546⟩,
  ⟨3619193,3898509⟩,
  ⟨3619152,3898472⟩,
  ⟨3619111,3898435⟩,
  ⟨3619070,3898398⟩,
  ⟨3619030,3898361⟩,
  ⟨3618989,3898324⟩,
  ⟨3618948,3898287⟩,
  ⟨3618907,3898250⟩,
  ⟨3618866,3898213⟩,
  ⟨3618826,3898176⟩,
  ⟨3618785,3898139⟩,
  ⟨3618744,3898102⟩,
  ⟨3618703,3898065⟩,
  ⟨3618662,3898028⟩,
  ⟨3618622,3897991⟩
]

theorem screenB585100Block13088_13120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13088 screenB585100Boundary13120 screenB585100Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13088 screenB585100Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13120_13152 : List CellEndpoint := [
  ⟨3618581,3897954⟩,
  ⟨3618540,3897918⟩,
  ⟨3618499,3897881⟩,
  ⟨3618459,3897844⟩,
  ⟨3618418,3897807⟩,
  ⟨3618377,3897770⟩,
  ⟨3618336,3897733⟩,
  ⟨3618296,3897696⟩,
  ⟨3618255,3897659⟩,
  ⟨3618214,3897622⟩,
  ⟨3618173,3897585⟩,
  ⟨3618133,3897548⟩,
  ⟨3618092,3897512⟩,
  ⟨3618051,3897475⟩,
  ⟨3618010,3897438⟩,
  ⟨3617970,3897401⟩,
  ⟨3617929,3897364⟩,
  ⟨3617888,3897327⟩,
  ⟨3617847,3897290⟩,
  ⟨3617807,3897253⟩,
  ⟨3617766,3897216⟩,
  ⟨3617725,3897180⟩,
  ⟨3617684,3897143⟩,
  ⟨3617644,3897106⟩,
  ⟨3617603,3897069⟩,
  ⟨3617562,3897032⟩,
  ⟨3617522,3896995⟩,
  ⟨3617481,3896958⟩,
  ⟨3617440,3896922⟩,
  ⟨3617399,3896885⟩,
  ⟨3617359,3896848⟩,
  ⟨3617318,3896811⟩
]

theorem screenB585100Block13120_13152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13120 screenB585100Boundary13152 screenB585100Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13120 screenB585100Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13152_13184 : List CellEndpoint := [
  ⟨3617277,3896774⟩,
  ⟨3617237,3896737⟩,
  ⟨3617196,3896700⟩,
  ⟨3617155,3896664⟩,
  ⟨3617115,3896627⟩,
  ⟨3617074,3896590⟩,
  ⟨3617033,3896553⟩,
  ⟨3616992,3896516⟩,
  ⟨3616952,3896479⟩,
  ⟨3616911,3896443⟩,
  ⟨3616870,3896406⟩,
  ⟨3616830,3896369⟩,
  ⟨3616789,3896332⟩,
  ⟨3616748,3896295⟩,
  ⟨3616708,3896259⟩,
  ⟨3616667,3896222⟩,
  ⟨3616626,3896185⟩,
  ⟨3616586,3896148⟩,
  ⟨3616545,3896111⟩,
  ⟨3616504,3896075⟩,
  ⟨3616464,3896038⟩,
  ⟨3616423,3896001⟩,
  ⟨3616383,3895964⟩,
  ⟨3616342,3895927⟩,
  ⟨3616301,3895891⟩,
  ⟨3616261,3895854⟩,
  ⟨3616220,3895817⟩,
  ⟨3616179,3895780⟩,
  ⟨3616139,3895743⟩,
  ⟨3616098,3895707⟩,
  ⟨3616057,3895670⟩,
  ⟨3616017,3895633⟩
]

theorem screenB585100Block13152_13184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13152 screenB585100Boundary13184 screenB585100Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13152 screenB585100Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13184_13216 : List CellEndpoint := [
  ⟨3615976,3895596⟩,
  ⟨3615936,3895560⟩,
  ⟨3615895,3895523⟩,
  ⟨3615854,3895486⟩,
  ⟨3615814,3895449⟩,
  ⟨3615773,3895413⟩,
  ⟨3615732,3895376⟩,
  ⟨3615692,3895339⟩,
  ⟨3615651,3895302⟩,
  ⟨3615611,3895266⟩,
  ⟨3615570,3895229⟩,
  ⟨3615529,3895192⟩,
  ⟨3615489,3895155⟩,
  ⟨3615448,3895119⟩,
  ⟨3615408,3895082⟩,
  ⟨3615367,3895045⟩,
  ⟨3615326,3895008⟩,
  ⟨3615286,3894972⟩,
  ⟨3615245,3894935⟩,
  ⟨3615205,3894898⟩,
  ⟨3615164,3894862⟩,
  ⟨3615124,3894825⟩,
  ⟨3615083,3894788⟩,
  ⟨3615042,3894751⟩,
  ⟨3615002,3894715⟩,
  ⟨3614961,3894678⟩,
  ⟨3614921,3894641⟩,
  ⟨3614880,3894605⟩,
  ⟨3614840,3894568⟩,
  ⟨3614799,3894531⟩,
  ⟨3614758,3894495⟩,
  ⟨3614718,3894458⟩
]

theorem screenB585100Block13184_13216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13184 screenB585100Boundary13216 screenB585100Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13184 screenB585100Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13216_13248 : List CellEndpoint := [
  ⟨3614677,3894421⟩,
  ⟨3614637,3894384⟩,
  ⟨3614596,3894348⟩,
  ⟨3614556,3894311⟩,
  ⟨3614515,3894274⟩,
  ⟨3614475,3894238⟩,
  ⟨3614434,3894201⟩,
  ⟨3614394,3894164⟩,
  ⟨3614353,3894128⟩,
  ⟨3614313,3894091⟩,
  ⟨3614272,3894054⟩,
  ⟨3614232,3894018⟩,
  ⟨3614191,3893981⟩,
  ⟨3614151,3893944⟩,
  ⟨3614110,3893908⟩,
  ⟨3614070,3893871⟩,
  ⟨3614029,3893835⟩,
  ⟨3613989,3893798⟩,
  ⟨3613948,3893761⟩,
  ⟨3613908,3893725⟩,
  ⟨3613867,3893688⟩,
  ⟨3613827,3893651⟩,
  ⟨3613786,3893615⟩,
  ⟨3613746,3893578⟩,
  ⟨3613705,3893541⟩,
  ⟨3613665,3893505⟩,
  ⟨3613624,3893468⟩,
  ⟨3613584,3893432⟩,
  ⟨3613543,3893395⟩,
  ⟨3613503,3893358⟩,
  ⟨3613462,3893322⟩,
  ⟨3613422,3893285⟩
]

theorem screenB585100Block13216_13248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13216 screenB585100Boundary13248 screenB585100Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13216 screenB585100Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13248_13280 : List CellEndpoint := [
  ⟨3613381,3893248⟩,
  ⟨3613341,3893212⟩,
  ⟨3613300,3893175⟩,
  ⟨3613260,3893139⟩,
  ⟨3613219,3893102⟩,
  ⟨3613179,3893065⟩,
  ⟨3613139,3893029⟩,
  ⟨3613098,3892992⟩,
  ⟨3613058,3892956⟩,
  ⟨3613017,3892919⟩,
  ⟨3612977,3892883⟩,
  ⟨3612936,3892846⟩,
  ⟨3612896,3892809⟩,
  ⟨3612855,3892773⟩,
  ⟨3612815,3892736⟩,
  ⟨3612775,3892700⟩,
  ⟨3612734,3892663⟩,
  ⟨3612694,3892627⟩,
  ⟨3612653,3892590⟩,
  ⟨3612613,3892553⟩,
  ⟨3612573,3892517⟩,
  ⟨3612532,3892480⟩,
  ⟨3612492,3892444⟩,
  ⟨3612451,3892407⟩,
  ⟨3612411,3892371⟩,
  ⟨3612370,3892334⟩,
  ⟨3612330,3892298⟩,
  ⟨3612290,3892261⟩,
  ⟨3612249,3892224⟩,
  ⟨3612209,3892188⟩,
  ⟨3612169,3892151⟩,
  ⟨3612128,3892115⟩
]

theorem screenB585100Block13248_13280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13248 screenB585100Boundary13280 screenB585100Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13248 screenB585100Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13280_13312 : List CellEndpoint := [
  ⟨3612088,3892078⟩,
  ⟨3612047,3892042⟩,
  ⟨3612007,3892005⟩,
  ⟨3611967,3891969⟩,
  ⟨3611926,3891932⟩,
  ⟨3611886,3891896⟩,
  ⟨3611845,3891859⟩,
  ⟨3611805,3891823⟩,
  ⟨3611765,3891786⟩,
  ⟨3611724,3891750⟩,
  ⟨3611684,3891713⟩,
  ⟨3611644,3891677⟩,
  ⟨3611603,3891640⟩,
  ⟨3611563,3891604⟩,
  ⟨3611523,3891567⟩,
  ⟨3611482,3891531⟩,
  ⟨3611442,3891494⟩,
  ⟨3611402,3891458⟩,
  ⟨3611361,3891421⟩,
  ⟨3611321,3891385⟩,
  ⟨3611281,3891348⟩,
  ⟨3611240,3891312⟩,
  ⟨3611200,3891275⟩,
  ⟨3611159,3891239⟩,
  ⟨3611119,3891202⟩,
  ⟨3611079,3891166⟩,
  ⟨3611038,3891129⟩,
  ⟨3610998,3891093⟩,
  ⟨3610958,3891056⟩,
  ⟨3610917,3891020⟩,
  ⟨3610877,3890984⟩,
  ⟨3610837,3890947⟩
]

theorem screenB585100Block13280_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13280 screenB585100Boundary13312 screenB585100Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13280 screenB585100Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12288_12352 : List CellEndpoint := screenB585100Rows12288_12320++screenB585100Rows12320_12352
theorem screenB585100Block12288_12352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary12352 screenB585100Rows12288_12352 :=
  screenB585100Block12288_12320.append screenB585100Block12320_12352

def screenB585100Rows12352_12416 : List CellEndpoint := screenB585100Rows12352_12384++screenB585100Rows12384_12416
theorem screenB585100Block12352_12416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12352 screenB585100Boundary12416 screenB585100Rows12352_12416 :=
  screenB585100Block12352_12384.append screenB585100Block12384_12416

def screenB585100Rows12288_12416 : List CellEndpoint := screenB585100Rows12288_12352++screenB585100Rows12352_12416
theorem screenB585100Block12288_12416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary12416 screenB585100Rows12288_12416 :=
  screenB585100Block12288_12352.append screenB585100Block12352_12416

def screenB585100Rows12416_12480 : List CellEndpoint := screenB585100Rows12416_12448++screenB585100Rows12448_12480
theorem screenB585100Block12416_12480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12416 screenB585100Boundary12480 screenB585100Rows12416_12480 :=
  screenB585100Block12416_12448.append screenB585100Block12448_12480

def screenB585100Rows12480_12544 : List CellEndpoint := screenB585100Rows12480_12512++screenB585100Rows12512_12544
theorem screenB585100Block12480_12544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12480 screenB585100Boundary12544 screenB585100Rows12480_12544 :=
  screenB585100Block12480_12512.append screenB585100Block12512_12544

def screenB585100Rows12416_12544 : List CellEndpoint := screenB585100Rows12416_12480++screenB585100Rows12480_12544
theorem screenB585100Block12416_12544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12416 screenB585100Boundary12544 screenB585100Rows12416_12544 :=
  screenB585100Block12416_12480.append screenB585100Block12480_12544

def screenB585100Rows12288_12544 : List CellEndpoint := screenB585100Rows12288_12416++screenB585100Rows12416_12544
theorem screenB585100Block12288_12544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary12544 screenB585100Rows12288_12544 :=
  screenB585100Block12288_12416.append screenB585100Block12416_12544

def screenB585100Rows12544_12608 : List CellEndpoint := screenB585100Rows12544_12576++screenB585100Rows12576_12608
theorem screenB585100Block12544_12608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12544 screenB585100Boundary12608 screenB585100Rows12544_12608 :=
  screenB585100Block12544_12576.append screenB585100Block12576_12608

def screenB585100Rows12608_12672 : List CellEndpoint := screenB585100Rows12608_12640++screenB585100Rows12640_12672
theorem screenB585100Block12608_12672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12608 screenB585100Boundary12672 screenB585100Rows12608_12672 :=
  screenB585100Block12608_12640.append screenB585100Block12640_12672

def screenB585100Rows12544_12672 : List CellEndpoint := screenB585100Rows12544_12608++screenB585100Rows12608_12672
theorem screenB585100Block12544_12672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12544 screenB585100Boundary12672 screenB585100Rows12544_12672 :=
  screenB585100Block12544_12608.append screenB585100Block12608_12672

def screenB585100Rows12672_12736 : List CellEndpoint := screenB585100Rows12672_12704++screenB585100Rows12704_12736
theorem screenB585100Block12672_12736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12672 screenB585100Boundary12736 screenB585100Rows12672_12736 :=
  screenB585100Block12672_12704.append screenB585100Block12704_12736

def screenB585100Rows12736_12800 : List CellEndpoint := screenB585100Rows12736_12768++screenB585100Rows12768_12800
theorem screenB585100Block12736_12800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12736 screenB585100Boundary12800 screenB585100Rows12736_12800 :=
  screenB585100Block12736_12768.append screenB585100Block12768_12800

def screenB585100Rows12672_12800 : List CellEndpoint := screenB585100Rows12672_12736++screenB585100Rows12736_12800
theorem screenB585100Block12672_12800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12672 screenB585100Boundary12800 screenB585100Rows12672_12800 :=
  screenB585100Block12672_12736.append screenB585100Block12736_12800

def screenB585100Rows12544_12800 : List CellEndpoint := screenB585100Rows12544_12672++screenB585100Rows12672_12800
theorem screenB585100Block12544_12800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12544 screenB585100Boundary12800 screenB585100Rows12544_12800 :=
  screenB585100Block12544_12672.append screenB585100Block12672_12800

def screenB585100Rows12288_12800 : List CellEndpoint := screenB585100Rows12288_12544++screenB585100Rows12544_12800
theorem screenB585100Block12288_12800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary12800 screenB585100Rows12288_12800 :=
  screenB585100Block12288_12544.append screenB585100Block12544_12800

def screenB585100Rows12800_12864 : List CellEndpoint := screenB585100Rows12800_12832++screenB585100Rows12832_12864
theorem screenB585100Block12800_12864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12800 screenB585100Boundary12864 screenB585100Rows12800_12864 :=
  screenB585100Block12800_12832.append screenB585100Block12832_12864

def screenB585100Rows12864_12928 : List CellEndpoint := screenB585100Rows12864_12896++screenB585100Rows12896_12928
theorem screenB585100Block12864_12928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12864 screenB585100Boundary12928 screenB585100Rows12864_12928 :=
  screenB585100Block12864_12896.append screenB585100Block12896_12928

def screenB585100Rows12800_12928 : List CellEndpoint := screenB585100Rows12800_12864++screenB585100Rows12864_12928
theorem screenB585100Block12800_12928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12800 screenB585100Boundary12928 screenB585100Rows12800_12928 :=
  screenB585100Block12800_12864.append screenB585100Block12864_12928

def screenB585100Rows12928_12992 : List CellEndpoint := screenB585100Rows12928_12960++screenB585100Rows12960_12992
theorem screenB585100Block12928_12992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12928 screenB585100Boundary12992 screenB585100Rows12928_12992 :=
  screenB585100Block12928_12960.append screenB585100Block12960_12992

def screenB585100Rows12992_13056 : List CellEndpoint := screenB585100Rows12992_13024++screenB585100Rows13024_13056
theorem screenB585100Block12992_13056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12992 screenB585100Boundary13056 screenB585100Rows12992_13056 :=
  screenB585100Block12992_13024.append screenB585100Block13024_13056

def screenB585100Rows12928_13056 : List CellEndpoint := screenB585100Rows12928_12992++screenB585100Rows12992_13056
theorem screenB585100Block12928_13056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12928 screenB585100Boundary13056 screenB585100Rows12928_13056 :=
  screenB585100Block12928_12992.append screenB585100Block12992_13056

def screenB585100Rows12800_13056 : List CellEndpoint := screenB585100Rows12800_12928++screenB585100Rows12928_13056
theorem screenB585100Block12800_13056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12800 screenB585100Boundary13056 screenB585100Rows12800_13056 :=
  screenB585100Block12800_12928.append screenB585100Block12928_13056

def screenB585100Rows13056_13120 : List CellEndpoint := screenB585100Rows13056_13088++screenB585100Rows13088_13120
theorem screenB585100Block13056_13120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13056 screenB585100Boundary13120 screenB585100Rows13056_13120 :=
  screenB585100Block13056_13088.append screenB585100Block13088_13120

def screenB585100Rows13120_13184 : List CellEndpoint := screenB585100Rows13120_13152++screenB585100Rows13152_13184
theorem screenB585100Block13120_13184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13120 screenB585100Boundary13184 screenB585100Rows13120_13184 :=
  screenB585100Block13120_13152.append screenB585100Block13152_13184

def screenB585100Rows13056_13184 : List CellEndpoint := screenB585100Rows13056_13120++screenB585100Rows13120_13184
theorem screenB585100Block13056_13184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13056 screenB585100Boundary13184 screenB585100Rows13056_13184 :=
  screenB585100Block13056_13120.append screenB585100Block13120_13184

def screenB585100Rows13184_13248 : List CellEndpoint := screenB585100Rows13184_13216++screenB585100Rows13216_13248
theorem screenB585100Block13184_13248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13184 screenB585100Boundary13248 screenB585100Rows13184_13248 :=
  screenB585100Block13184_13216.append screenB585100Block13216_13248

def screenB585100Rows13248_13312 : List CellEndpoint := screenB585100Rows13248_13280++screenB585100Rows13280_13312
theorem screenB585100Block13248_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13248 screenB585100Boundary13312 screenB585100Rows13248_13312 :=
  screenB585100Block13248_13280.append screenB585100Block13280_13312

def screenB585100Rows13184_13312 : List CellEndpoint := screenB585100Rows13184_13248++screenB585100Rows13248_13312
theorem screenB585100Block13184_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13184 screenB585100Boundary13312 screenB585100Rows13184_13312 :=
  screenB585100Block13184_13248.append screenB585100Block13248_13312

def screenB585100Rows13056_13312 : List CellEndpoint := screenB585100Rows13056_13184++screenB585100Rows13184_13312
theorem screenB585100Block13056_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13056 screenB585100Boundary13312 screenB585100Rows13056_13312 :=
  screenB585100Block13056_13184.append screenB585100Block13184_13312

def screenB585100Rows12800_13312 : List CellEndpoint := screenB585100Rows12800_13056++screenB585100Rows13056_13312
theorem screenB585100Block12800_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12800 screenB585100Boundary13312 screenB585100Rows12800_13312 :=
  screenB585100Block12800_13056.append screenB585100Block13056_13312

def screenB585100Rows12288_13312 : List CellEndpoint := screenB585100Rows12288_12800++screenB585100Rows12800_13312
theorem screenB585100Block12288_13312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary13312 screenB585100Rows12288_13312 :=
  screenB585100Block12288_12800.append screenB585100Block12800_13312

end V8.RealModel.ScreenGrid
