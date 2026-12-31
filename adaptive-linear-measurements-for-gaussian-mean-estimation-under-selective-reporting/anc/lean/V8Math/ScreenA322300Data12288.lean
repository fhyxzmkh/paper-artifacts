import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows12288_12320 : List CellEndpoint := [
  ⟨3487698,3775253⟩,
  ⟨3487653,3775212⟩,
  ⟨3487608,3775171⟩,
  ⟨3487563,3775131⟩,
  ⟨3487518,3775090⟩,
  ⟨3487474,3775050⟩,
  ⟨3487429,3775009⟩,
  ⟨3487384,3774969⟩,
  ⟨3487339,3774928⟩,
  ⟨3487294,3774888⟩,
  ⟨3487249,3774847⟩,
  ⟨3487205,3774807⟩,
  ⟨3487160,3774766⟩,
  ⟨3487115,3774725⟩,
  ⟨3487070,3774685⟩,
  ⟨3487025,3774644⟩,
  ⟨3486981,3774604⟩,
  ⟨3486936,3774563⟩,
  ⟨3486891,3774523⟩,
  ⟨3486846,3774482⟩,
  ⟨3486801,3774442⟩,
  ⟨3486757,3774401⟩,
  ⟨3486712,3774361⟩,
  ⟨3486667,3774320⟩,
  ⟨3486622,3774280⟩,
  ⟨3486577,3774239⟩,
  ⟨3486533,3774199⟩,
  ⟨3486488,3774158⟩,
  ⟨3486443,3774118⟩,
  ⟨3486398,3774077⟩,
  ⟨3486353,3774037⟩,
  ⟨3486309,3773996⟩
]

theorem screenA322300Block12288_12320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary12320 screenA322300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12288 screenA322300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12320_12352 : List CellEndpoint := [
  ⟨3486264,3773956⟩,
  ⟨3486219,3773915⟩,
  ⟨3486174,3773875⟩,
  ⟨3486130,3773834⟩,
  ⟨3486085,3773794⟩,
  ⟨3486040,3773754⟩,
  ⟨3485995,3773713⟩,
  ⟨3485951,3773673⟩,
  ⟨3485906,3773632⟩,
  ⟨3485861,3773592⟩,
  ⟨3485816,3773551⟩,
  ⟨3485772,3773511⟩,
  ⟨3485727,3773470⟩,
  ⟨3485682,3773430⟩,
  ⟨3485638,3773389⟩,
  ⟨3485593,3773349⟩,
  ⟨3485548,3773309⟩,
  ⟨3485503,3773268⟩,
  ⟨3485459,3773228⟩,
  ⟨3485414,3773187⟩,
  ⟨3485369,3773147⟩,
  ⟨3485325,3773106⟩,
  ⟨3485280,3773066⟩,
  ⟨3485235,3773026⟩,
  ⟨3485190,3772985⟩,
  ⟨3485146,3772945⟩,
  ⟨3485101,3772904⟩,
  ⟨3485056,3772864⟩,
  ⟨3485012,3772824⟩,
  ⟨3484967,3772783⟩,
  ⟨3484922,3772743⟩,
  ⟨3484878,3772702⟩
]

theorem screenA322300Block12320_12352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12320 screenA322300Boundary12352 screenA322300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12320 screenA322300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12352_12384 : List CellEndpoint := [
  ⟨3484833,3772662⟩,
  ⟨3484788,3772622⟩,
  ⟨3484744,3772581⟩,
  ⟨3484699,3772541⟩,
  ⟨3484654,3772501⟩,
  ⟨3484610,3772460⟩,
  ⟨3484565,3772420⟩,
  ⟨3484520,3772379⟩,
  ⟨3484476,3772339⟩,
  ⟨3484431,3772299⟩,
  ⟨3484386,3772258⟩,
  ⟨3484342,3772218⟩,
  ⟨3484297,3772178⟩,
  ⟨3484252,3772137⟩,
  ⟨3484208,3772097⟩,
  ⟨3484163,3772057⟩,
  ⟨3484119,3772016⟩,
  ⟨3484074,3771976⟩,
  ⟨3484029,3771936⟩,
  ⟨3483985,3771895⟩,
  ⟨3483940,3771855⟩,
  ⟨3483895,3771815⟩,
  ⟨3483851,3771774⟩,
  ⟨3483806,3771734⟩,
  ⟨3483762,3771694⟩,
  ⟨3483717,3771653⟩,
  ⟨3483672,3771613⟩,
  ⟨3483628,3771573⟩,
  ⟨3483583,3771532⟩,
  ⟨3483539,3771492⟩,
  ⟨3483494,3771452⟩,
  ⟨3483449,3771412⟩
]

theorem screenA322300Block12352_12384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12352 screenA322300Boundary12384 screenA322300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12352 screenA322300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12384_12416 : List CellEndpoint := [
  ⟨3483405,3771371⟩,
  ⟨3483360,3771331⟩,
  ⟨3483316,3771291⟩,
  ⟨3483271,3771250⟩,
  ⟨3483227,3771210⟩,
  ⟨3483182,3771170⟩,
  ⟨3483137,3771130⟩,
  ⟨3483093,3771089⟩,
  ⟨3483048,3771049⟩,
  ⟨3483004,3771009⟩,
  ⟨3482959,3770968⟩,
  ⟨3482915,3770928⟩,
  ⟨3482870,3770888⟩,
  ⟨3482826,3770848⟩,
  ⟨3482781,3770807⟩,
  ⟨3482737,3770767⟩,
  ⟨3482692,3770727⟩,
  ⟨3482647,3770687⟩,
  ⟨3482603,3770646⟩,
  ⟨3482558,3770606⟩,
  ⟨3482514,3770566⟩,
  ⟨3482469,3770526⟩,
  ⟨3482425,3770485⟩,
  ⟨3482380,3770445⟩,
  ⟨3482336,3770405⟩,
  ⟨3482291,3770365⟩,
  ⟨3482247,3770325⟩,
  ⟨3482202,3770284⟩,
  ⟨3482158,3770244⟩,
  ⟨3482113,3770204⟩,
  ⟨3482069,3770164⟩,
  ⟨3482024,3770124⟩
]

theorem screenA322300Block12384_12416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12384 screenA322300Boundary12416 screenA322300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12384 screenA322300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12416_12448 : List CellEndpoint := [
  ⟨3481980,3770083⟩,
  ⟨3481935,3770043⟩,
  ⟨3481891,3770003⟩,
  ⟨3481846,3769963⟩,
  ⟨3481802,3769923⟩,
  ⟨3481757,3769882⟩,
  ⟨3481713,3769842⟩,
  ⟨3481668,3769802⟩,
  ⟨3481624,3769762⟩,
  ⟨3481579,3769722⟩,
  ⟨3481535,3769681⟩,
  ⟨3481491,3769641⟩,
  ⟨3481446,3769601⟩,
  ⟨3481402,3769561⟩,
  ⟨3481357,3769521⟩,
  ⟨3481313,3769481⟩,
  ⟨3481268,3769440⟩,
  ⟨3481224,3769400⟩,
  ⟨3481179,3769360⟩,
  ⟨3481135,3769320⟩,
  ⟨3481090,3769280⟩,
  ⟨3481046,3769240⟩,
  ⟨3481002,3769200⟩,
  ⟨3480957,3769159⟩,
  ⟨3480913,3769119⟩,
  ⟨3480868,3769079⟩,
  ⟨3480824,3769039⟩,
  ⟨3480779,3768999⟩,
  ⟨3480735,3768959⟩,
  ⟨3480691,3768919⟩,
  ⟨3480646,3768879⟩,
  ⟨3480602,3768838⟩
]

theorem screenA322300Block12416_12448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12416 screenA322300Boundary12448 screenA322300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12416 screenA322300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12448_12480 : List CellEndpoint := [
  ⟨3480557,3768798⟩,
  ⟨3480513,3768758⟩,
  ⟨3480469,3768718⟩,
  ⟨3480424,3768678⟩,
  ⟨3480380,3768638⟩,
  ⟨3480335,3768598⟩,
  ⟨3480291,3768558⟩,
  ⟨3480247,3768518⟩,
  ⟨3480202,3768478⟩,
  ⟨3480158,3768437⟩,
  ⟨3480113,3768397⟩,
  ⟨3480069,3768357⟩,
  ⟨3480025,3768317⟩,
  ⟨3479980,3768277⟩,
  ⟨3479936,3768237⟩,
  ⟨3479892,3768197⟩,
  ⟨3479847,3768157⟩,
  ⟨3479803,3768117⟩,
  ⟨3479759,3768077⟩,
  ⟨3479714,3768037⟩,
  ⟨3479670,3767997⟩,
  ⟨3479625,3767957⟩,
  ⟨3479581,3767917⟩,
  ⟨3479537,3767877⟩,
  ⟨3479492,3767837⟩,
  ⟨3479448,3767796⟩,
  ⟨3479404,3767756⟩,
  ⟨3479359,3767716⟩,
  ⟨3479315,3767676⟩,
  ⟨3479271,3767636⟩,
  ⟨3479226,3767596⟩,
  ⟨3479182,3767556⟩
]

theorem screenA322300Block12448_12480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12448 screenA322300Boundary12480 screenA322300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12448 screenA322300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12480_12512 : List CellEndpoint := [
  ⟨3479138,3767516⟩,
  ⟨3479094,3767476⟩,
  ⟨3479049,3767436⟩,
  ⟨3479005,3767396⟩,
  ⟨3478961,3767356⟩,
  ⟨3478916,3767316⟩,
  ⟨3478872,3767276⟩,
  ⟨3478828,3767236⟩,
  ⟨3478783,3767196⟩,
  ⟨3478739,3767156⟩,
  ⟨3478695,3767116⟩,
  ⟨3478650,3767076⟩,
  ⟨3478606,3767036⟩,
  ⟨3478562,3766996⟩,
  ⟨3478518,3766956⟩,
  ⟨3478473,3766916⟩,
  ⟨3478429,3766876⟩,
  ⟨3478385,3766836⟩,
  ⟨3478341,3766796⟩,
  ⟨3478296,3766756⟩,
  ⟨3478252,3766716⟩,
  ⟨3478208,3766677⟩,
  ⟨3478164,3766637⟩,
  ⟨3478119,3766597⟩,
  ⟨3478075,3766557⟩,
  ⟨3478031,3766517⟩,
  ⟨3477987,3766477⟩,
  ⟨3477942,3766437⟩,
  ⟨3477898,3766397⟩,
  ⟨3477854,3766357⟩,
  ⟨3477810,3766317⟩,
  ⟨3477765,3766277⟩
]

theorem screenA322300Block12480_12512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12480 screenA322300Boundary12512 screenA322300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12480 screenA322300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12512_12544 : List CellEndpoint := [
  ⟨3477721,3766237⟩,
  ⟨3477677,3766197⟩,
  ⟨3477633,3766157⟩,
  ⟨3477588,3766117⟩,
  ⟨3477544,3766077⟩,
  ⟨3477500,3766038⟩,
  ⟨3477456,3765998⟩,
  ⟨3477412,3765958⟩,
  ⟨3477367,3765918⟩,
  ⟨3477323,3765878⟩,
  ⟨3477279,3765838⟩,
  ⟨3477235,3765798⟩,
  ⟨3477191,3765758⟩,
  ⟨3477146,3765718⟩,
  ⟨3477102,3765678⟩,
  ⟨3477058,3765638⟩,
  ⟨3477014,3765599⟩,
  ⟨3476970,3765559⟩,
  ⟨3476925,3765519⟩,
  ⟨3476881,3765479⟩,
  ⟨3476837,3765439⟩,
  ⟨3476793,3765399⟩,
  ⟨3476749,3765359⟩,
  ⟨3476705,3765319⟩,
  ⟨3476660,3765280⟩,
  ⟨3476616,3765240⟩,
  ⟨3476572,3765200⟩,
  ⟨3476528,3765160⟩,
  ⟨3476484,3765120⟩,
  ⟨3476440,3765080⟩,
  ⟨3476396,3765041⟩,
  ⟨3476351,3765001⟩
]

theorem screenA322300Block12512_12544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12512 screenA322300Boundary12544 screenA322300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12512 screenA322300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12544_12576 : List CellEndpoint := [
  ⟨3476307,3764961⟩,
  ⟨3476263,3764921⟩,
  ⟨3476219,3764881⟩,
  ⟨3476175,3764841⟩,
  ⟨3476131,3764801⟩,
  ⟨3476087,3764762⟩,
  ⟨3476043,3764722⟩,
  ⟨3475998,3764682⟩,
  ⟨3475954,3764642⟩,
  ⟨3475910,3764602⟩,
  ⟨3475866,3764563⟩,
  ⟨3475822,3764523⟩,
  ⟨3475778,3764483⟩,
  ⟨3475734,3764443⟩,
  ⟨3475690,3764403⟩,
  ⟨3475646,3764364⟩,
  ⟨3475601,3764324⟩,
  ⟨3475557,3764284⟩,
  ⟨3475513,3764244⟩,
  ⟨3475469,3764204⟩,
  ⟨3475425,3764165⟩,
  ⟨3475381,3764125⟩,
  ⟨3475337,3764085⟩,
  ⟨3475293,3764045⟩,
  ⟨3475249,3764005⟩,
  ⟨3475205,3763966⟩,
  ⟨3475161,3763926⟩,
  ⟨3475117,3763886⟩,
  ⟨3475072,3763846⟩,
  ⟨3475028,3763807⟩,
  ⟨3474984,3763767⟩,
  ⟨3474940,3763727⟩
]

theorem screenA322300Block12544_12576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12544 screenA322300Boundary12576 screenA322300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12544 screenA322300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12576_12608 : List CellEndpoint := [
  ⟨3474896,3763687⟩,
  ⟨3474852,3763648⟩,
  ⟨3474808,3763608⟩,
  ⟨3474764,3763568⟩,
  ⟨3474720,3763528⟩,
  ⟨3474676,3763489⟩,
  ⟨3474632,3763449⟩,
  ⟨3474588,3763409⟩,
  ⟨3474544,3763369⟩,
  ⟨3474500,3763330⟩,
  ⟨3474456,3763290⟩,
  ⟨3474412,3763250⟩,
  ⟨3474368,3763211⟩,
  ⟨3474324,3763171⟩,
  ⟨3474280,3763131⟩,
  ⟨3474236,3763091⟩,
  ⟨3474192,3763052⟩,
  ⟨3474148,3763012⟩,
  ⟨3474104,3762972⟩,
  ⟨3474060,3762933⟩,
  ⟨3474016,3762893⟩,
  ⟨3473972,3762853⟩,
  ⟨3473928,3762814⟩,
  ⟨3473884,3762774⟩,
  ⟨3473840,3762734⟩,
  ⟨3473796,3762695⟩,
  ⟨3473752,3762655⟩,
  ⟨3473708,3762615⟩,
  ⟨3473664,3762575⟩,
  ⟨3473620,3762536⟩,
  ⟨3473576,3762496⟩,
  ⟨3473532,3762456⟩
]

theorem screenA322300Block12576_12608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12576 screenA322300Boundary12608 screenA322300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12576 screenA322300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12608_12640 : List CellEndpoint := [
  ⟨3473488,3762417⟩,
  ⟨3473444,3762377⟩,
  ⟨3473400,3762338⟩,
  ⟨3473356,3762298⟩,
  ⟨3473312,3762258⟩,
  ⟨3473268,3762219⟩,
  ⟨3473224,3762179⟩,
  ⟨3473180,3762139⟩,
  ⟨3473136,3762100⟩,
  ⟨3473092,3762060⟩,
  ⟨3473048,3762020⟩,
  ⟨3473005,3761981⟩,
  ⟨3472961,3761941⟩,
  ⟨3472917,3761901⟩,
  ⟨3472873,3761862⟩,
  ⟨3472829,3761822⟩,
  ⟨3472785,3761783⟩,
  ⟨3472741,3761743⟩,
  ⟨3472697,3761703⟩,
  ⟨3472653,3761664⟩,
  ⟨3472609,3761624⟩,
  ⟨3472565,3761585⟩,
  ⟨3472521,3761545⟩,
  ⟨3472477,3761505⟩,
  ⟨3472434,3761466⟩,
  ⟨3472390,3761426⟩,
  ⟨3472346,3761387⟩,
  ⟨3472302,3761347⟩,
  ⟨3472258,3761307⟩,
  ⟨3472214,3761268⟩,
  ⟨3472170,3761228⟩,
  ⟨3472126,3761189⟩
]

theorem screenA322300Block12608_12640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12608 screenA322300Boundary12640 screenA322300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12608 screenA322300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12640_12672 : List CellEndpoint := [
  ⟨3472082,3761149⟩,
  ⟨3472039,3761110⟩,
  ⟨3471995,3761070⟩,
  ⟨3471951,3761030⟩,
  ⟨3471907,3760991⟩,
  ⟨3471863,3760951⟩,
  ⟨3471819,3760912⟩,
  ⟨3471775,3760872⟩,
  ⟨3471732,3760833⟩,
  ⟨3471688,3760793⟩,
  ⟨3471644,3760754⟩,
  ⟨3471600,3760714⟩,
  ⟨3471556,3760674⟩,
  ⟨3471512,3760635⟩,
  ⟨3471468,3760595⟩,
  ⟨3471425,3760556⟩,
  ⟨3471381,3760516⟩,
  ⟨3471337,3760477⟩,
  ⟨3471293,3760437⟩,
  ⟨3471249,3760398⟩,
  ⟨3471205,3760358⟩,
  ⟨3471162,3760319⟩,
  ⟨3471118,3760279⟩,
  ⟨3471074,3760240⟩,
  ⟨3471030,3760200⟩,
  ⟨3470986,3760161⟩,
  ⟨3470942,3760121⟩,
  ⟨3470899,3760082⟩,
  ⟨3470855,3760042⟩,
  ⟨3470811,3760003⟩,
  ⟨3470767,3759963⟩,
  ⟨3470723,3759924⟩
]

theorem screenA322300Block12640_12672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12640 screenA322300Boundary12672 screenA322300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12640 screenA322300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12672_12704 : List CellEndpoint := [
  ⟨3470680,3759884⟩,
  ⟨3470636,3759845⟩,
  ⟨3470592,3759805⟩,
  ⟨3470548,3759766⟩,
  ⟨3470505,3759726⟩,
  ⟨3470461,3759687⟩,
  ⟨3470417,3759647⟩,
  ⟨3470373,3759608⟩,
  ⟨3470329,3759568⟩,
  ⟨3470286,3759529⟩,
  ⟨3470242,3759489⟩,
  ⟨3470198,3759450⟩,
  ⟨3470154,3759411⟩,
  ⟨3470111,3759371⟩,
  ⟨3470067,3759332⟩,
  ⟨3470023,3759292⟩,
  ⟨3469979,3759253⟩,
  ⟨3469936,3759213⟩,
  ⟨3469892,3759174⟩,
  ⟨3469848,3759134⟩,
  ⟨3469804,3759095⟩,
  ⟨3469761,3759056⟩,
  ⟨3469717,3759016⟩,
  ⟨3469673,3758977⟩,
  ⟨3469629,3758937⟩,
  ⟨3469586,3758898⟩,
  ⟨3469542,3758859⟩,
  ⟨3469498,3758819⟩,
  ⟨3469455,3758780⟩,
  ⟨3469411,3758740⟩,
  ⟨3469367,3758701⟩,
  ⟨3469323,3758661⟩
]

theorem screenA322300Block12672_12704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12672 screenA322300Boundary12704 screenA322300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12672 screenA322300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12704_12736 : List CellEndpoint := [
  ⟨3469280,3758622⟩,
  ⟨3469236,3758583⟩,
  ⟨3469192,3758543⟩,
  ⟨3469149,3758504⟩,
  ⟨3469105,3758465⟩,
  ⟨3469061,3758425⟩,
  ⟨3469017,3758386⟩,
  ⟨3468974,3758346⟩,
  ⟨3468930,3758307⟩,
  ⟨3468886,3758268⟩,
  ⟨3468843,3758228⟩,
  ⟨3468799,3758189⟩,
  ⟨3468755,3758150⟩,
  ⟨3468712,3758110⟩,
  ⟨3468668,3758071⟩,
  ⟨3468624,3758031⟩,
  ⟨3468581,3757992⟩,
  ⟨3468537,3757953⟩,
  ⟨3468493,3757913⟩,
  ⟨3468450,3757874⟩,
  ⟨3468406,3757835⟩,
  ⟨3468362,3757795⟩,
  ⟨3468319,3757756⟩,
  ⟨3468275,3757717⟩,
  ⟨3468232,3757677⟩,
  ⟨3468188,3757638⟩,
  ⟨3468144,3757599⟩,
  ⟨3468101,3757559⟩,
  ⟨3468057,3757520⟩,
  ⟨3468013,3757481⟩,
  ⟨3467970,3757441⟩,
  ⟨3467926,3757402⟩
]

theorem screenA322300Block12704_12736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12704 screenA322300Boundary12736 screenA322300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12704 screenA322300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12736_12768 : List CellEndpoint := [
  ⟨3467883,3757363⟩,
  ⟨3467839,3757323⟩,
  ⟨3467795,3757284⟩,
  ⟨3467752,3757245⟩,
  ⟨3467708,3757206⟩,
  ⟨3467664,3757166⟩,
  ⟨3467621,3757127⟩,
  ⟨3467577,3757088⟩,
  ⟨3467534,3757048⟩,
  ⟨3467490,3757009⟩,
  ⟨3467446,3756970⟩,
  ⟨3467403,3756931⟩,
  ⟨3467359,3756891⟩,
  ⟨3467316,3756852⟩,
  ⟨3467272,3756813⟩,
  ⟨3467228,3756773⟩,
  ⟨3467185,3756734⟩,
  ⟨3467141,3756695⟩,
  ⟨3467098,3756656⟩,
  ⟨3467054,3756616⟩,
  ⟨3467011,3756577⟩,
  ⟨3466967,3756538⟩,
  ⟨3466923,3756499⟩,
  ⟨3466880,3756459⟩,
  ⟨3466836,3756420⟩,
  ⟨3466793,3756381⟩,
  ⟨3466749,3756342⟩,
  ⟨3466706,3756302⟩,
  ⟨3466662,3756263⟩,
  ⟨3466619,3756224⟩,
  ⟨3466575,3756185⟩,
  ⟨3466531,3756145⟩
]

theorem screenA322300Block12736_12768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12736 screenA322300Boundary12768 screenA322300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12736 screenA322300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12768_12800 : List CellEndpoint := [
  ⟨3466488,3756106⟩,
  ⟨3466444,3756067⟩,
  ⟨3466401,3756028⟩,
  ⟨3466357,3755989⟩,
  ⟨3466314,3755949⟩,
  ⟨3466270,3755910⟩,
  ⟨3466227,3755871⟩,
  ⟨3466183,3755832⟩,
  ⟨3466140,3755793⟩,
  ⟨3466096,3755753⟩,
  ⟨3466053,3755714⟩,
  ⟨3466009,3755675⟩,
  ⟨3465966,3755636⟩,
  ⟨3465922,3755597⟩,
  ⟨3465879,3755557⟩,
  ⟨3465835,3755518⟩,
  ⟨3465792,3755479⟩,
  ⟨3465748,3755440⟩,
  ⟨3465705,3755401⟩,
  ⟨3465661,3755362⟩,
  ⟨3465618,3755322⟩,
  ⟨3465574,3755283⟩,
  ⟨3465531,3755244⟩,
  ⟨3465487,3755205⟩,
  ⟨3465444,3755166⟩,
  ⟨3465400,3755127⟩,
  ⟨3465357,3755087⟩,
  ⟨3465313,3755048⟩,
  ⟨3465270,3755009⟩,
  ⟨3465226,3754970⟩,
  ⟨3465183,3754931⟩,
  ⟨3465139,3754892⟩
]

theorem screenA322300Block12768_12800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12768 screenA322300Boundary12800 screenA322300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12768 screenA322300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12288_12352 : List CellEndpoint := screenA322300Rows12288_12320++screenA322300Rows12320_12352
theorem screenA322300Block12288_12352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary12352 screenA322300Rows12288_12352 :=
  screenA322300Block12288_12320.append screenA322300Block12320_12352

def screenA322300Rows12352_12416 : List CellEndpoint := screenA322300Rows12352_12384++screenA322300Rows12384_12416
theorem screenA322300Block12352_12416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12352 screenA322300Boundary12416 screenA322300Rows12352_12416 :=
  screenA322300Block12352_12384.append screenA322300Block12384_12416

def screenA322300Rows12288_12416 : List CellEndpoint := screenA322300Rows12288_12352++screenA322300Rows12352_12416
theorem screenA322300Block12288_12416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary12416 screenA322300Rows12288_12416 :=
  screenA322300Block12288_12352.append screenA322300Block12352_12416

def screenA322300Rows12416_12480 : List CellEndpoint := screenA322300Rows12416_12448++screenA322300Rows12448_12480
theorem screenA322300Block12416_12480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12416 screenA322300Boundary12480 screenA322300Rows12416_12480 :=
  screenA322300Block12416_12448.append screenA322300Block12448_12480

def screenA322300Rows12480_12544 : List CellEndpoint := screenA322300Rows12480_12512++screenA322300Rows12512_12544
theorem screenA322300Block12480_12544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12480 screenA322300Boundary12544 screenA322300Rows12480_12544 :=
  screenA322300Block12480_12512.append screenA322300Block12512_12544

def screenA322300Rows12416_12544 : List CellEndpoint := screenA322300Rows12416_12480++screenA322300Rows12480_12544
theorem screenA322300Block12416_12544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12416 screenA322300Boundary12544 screenA322300Rows12416_12544 :=
  screenA322300Block12416_12480.append screenA322300Block12480_12544

def screenA322300Rows12288_12544 : List CellEndpoint := screenA322300Rows12288_12416++screenA322300Rows12416_12544
theorem screenA322300Block12288_12544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary12544 screenA322300Rows12288_12544 :=
  screenA322300Block12288_12416.append screenA322300Block12416_12544

def screenA322300Rows12544_12608 : List CellEndpoint := screenA322300Rows12544_12576++screenA322300Rows12576_12608
theorem screenA322300Block12544_12608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12544 screenA322300Boundary12608 screenA322300Rows12544_12608 :=
  screenA322300Block12544_12576.append screenA322300Block12576_12608

def screenA322300Rows12608_12672 : List CellEndpoint := screenA322300Rows12608_12640++screenA322300Rows12640_12672
theorem screenA322300Block12608_12672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12608 screenA322300Boundary12672 screenA322300Rows12608_12672 :=
  screenA322300Block12608_12640.append screenA322300Block12640_12672

def screenA322300Rows12544_12672 : List CellEndpoint := screenA322300Rows12544_12608++screenA322300Rows12608_12672
theorem screenA322300Block12544_12672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12544 screenA322300Boundary12672 screenA322300Rows12544_12672 :=
  screenA322300Block12544_12608.append screenA322300Block12608_12672

def screenA322300Rows12672_12736 : List CellEndpoint := screenA322300Rows12672_12704++screenA322300Rows12704_12736
theorem screenA322300Block12672_12736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12672 screenA322300Boundary12736 screenA322300Rows12672_12736 :=
  screenA322300Block12672_12704.append screenA322300Block12704_12736

def screenA322300Rows12736_12800 : List CellEndpoint := screenA322300Rows12736_12768++screenA322300Rows12768_12800
theorem screenA322300Block12736_12800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12736 screenA322300Boundary12800 screenA322300Rows12736_12800 :=
  screenA322300Block12736_12768.append screenA322300Block12768_12800

def screenA322300Rows12672_12800 : List CellEndpoint := screenA322300Rows12672_12736++screenA322300Rows12736_12800
theorem screenA322300Block12672_12800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12672 screenA322300Boundary12800 screenA322300Rows12672_12800 :=
  screenA322300Block12672_12736.append screenA322300Block12736_12800

def screenA322300Rows12544_12800 : List CellEndpoint := screenA322300Rows12544_12672++screenA322300Rows12672_12800
theorem screenA322300Block12544_12800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12544 screenA322300Boundary12800 screenA322300Rows12544_12800 :=
  screenA322300Block12544_12672.append screenA322300Block12672_12800

def screenA322300Rows12288_12800 : List CellEndpoint := screenA322300Rows12288_12544++screenA322300Rows12544_12800
theorem screenA322300Block12288_12800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary12800 screenA322300Rows12288_12800 :=
  screenA322300Block12288_12544.append screenA322300Block12544_12800

end V8.RealModel.ScreenGrid
