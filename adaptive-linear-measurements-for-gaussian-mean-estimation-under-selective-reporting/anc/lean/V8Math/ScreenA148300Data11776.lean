import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows11776_11808 : List CellEndpoint := [
  ⟨3285735,3589526⟩,
  ⟨3285685,3589481⟩,
  ⟨3285635,3589437⟩,
  ⟨3285586,3589393⟩,
  ⟨3285536,3589348⟩,
  ⟨3285486,3589304⟩,
  ⟨3285437,3589260⟩,
  ⟨3285387,3589216⟩,
  ⟨3285337,3589171⟩,
  ⟨3285288,3589127⟩,
  ⟨3285238,3589083⟩,
  ⟨3285188,3589039⟩,
  ⟨3285139,3588994⟩,
  ⟨3285089,3588950⟩,
  ⟨3285039,3588906⟩,
  ⟨3284990,3588862⟩,
  ⟨3284940,3588818⟩,
  ⟨3284890,3588773⟩,
  ⟨3284841,3588729⟩,
  ⟨3284791,3588685⟩,
  ⟨3284741,3588641⟩,
  ⟨3284692,3588596⟩,
  ⟨3284642,3588552⟩,
  ⟨3284592,3588508⟩,
  ⟨3284543,3588464⟩,
  ⟨3284493,3588420⟩,
  ⟨3284444,3588375⟩,
  ⟨3284394,3588331⟩,
  ⟨3284344,3588287⟩,
  ⟨3284295,3588243⟩,
  ⟨3284245,3588199⟩,
  ⟨3284196,3588155⟩
]

theorem screenA148300Block11776_11808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11776 screenA148300Boundary11808 screenA148300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11776 screenA148300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11808_11840 : List CellEndpoint := [
  ⟨3284146,3588110⟩,
  ⟨3284096,3588066⟩,
  ⟨3284047,3588022⟩,
  ⟨3283997,3587978⟩,
  ⟨3283948,3587934⟩,
  ⟨3283898,3587890⟩,
  ⟨3283848,3587845⟩,
  ⟨3283799,3587801⟩,
  ⟨3283749,3587757⟩,
  ⟨3283700,3587713⟩,
  ⟨3283650,3587669⟩,
  ⟨3283601,3587625⟩,
  ⟨3283551,3587581⟩,
  ⟨3283501,3587536⟩,
  ⟨3283452,3587492⟩,
  ⟨3283402,3587448⟩,
  ⟨3283353,3587404⟩,
  ⟨3283303,3587360⟩,
  ⟨3283254,3587316⟩,
  ⟨3283204,3587272⟩,
  ⟨3283155,3587228⟩,
  ⟨3283105,3587184⟩,
  ⟨3283056,3587139⟩,
  ⟨3283006,3587095⟩,
  ⟨3282957,3587051⟩,
  ⟨3282907,3587007⟩,
  ⟨3282857,3586963⟩,
  ⟨3282808,3586919⟩,
  ⟨3282758,3586875⟩,
  ⟨3282709,3586831⟩,
  ⟨3282659,3586787⟩,
  ⟨3282610,3586743⟩
]

theorem screenA148300Block11808_11840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11808 screenA148300Boundary11840 screenA148300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11808 screenA148300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11840_11872 : List CellEndpoint := [
  ⟨3282560,3586699⟩,
  ⟨3282511,3586655⟩,
  ⟨3282461,3586610⟩,
  ⟨3282412,3586566⟩,
  ⟨3282362,3586522⟩,
  ⟨3282313,3586478⟩,
  ⟨3282264,3586434⟩,
  ⟨3282214,3586390⟩,
  ⟨3282165,3586346⟩,
  ⟨3282115,3586302⟩,
  ⟨3282066,3586258⟩,
  ⟨3282016,3586214⟩,
  ⟨3281967,3586170⟩,
  ⟨3281917,3586126⟩,
  ⟨3281868,3586082⟩,
  ⟨3281818,3586038⟩,
  ⟨3281769,3585994⟩,
  ⟨3281719,3585950⟩,
  ⟨3281670,3585906⟩,
  ⟨3281621,3585862⟩,
  ⟨3281571,3585818⟩,
  ⟨3281522,3585774⟩,
  ⟨3281472,3585730⟩,
  ⟨3281423,3585686⟩,
  ⟨3281373,3585642⟩,
  ⟨3281324,3585598⟩,
  ⟨3281275,3585554⟩,
  ⟨3281225,3585510⟩,
  ⟨3281176,3585466⟩,
  ⟨3281126,3585422⟩,
  ⟨3281077,3585378⟩,
  ⟨3281028,3585334⟩
]

theorem screenA148300Block11840_11872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11840 screenA148300Boundary11872 screenA148300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11840 screenA148300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11872_11904 : List CellEndpoint := [
  ⟨3280978,3585290⟩,
  ⟨3280929,3585246⟩,
  ⟨3280879,3585202⟩,
  ⟨3280830,3585158⟩,
  ⟨3280781,3585114⟩,
  ⟨3280731,3585070⟩,
  ⟨3280682,3585026⟩,
  ⟨3280633,3584982⟩,
  ⟨3280583,3584939⟩,
  ⟨3280534,3584895⟩,
  ⟨3280484,3584851⟩,
  ⟨3280435,3584807⟩,
  ⟨3280386,3584763⟩,
  ⟨3280336,3584719⟩,
  ⟨3280287,3584675⟩,
  ⟨3280238,3584631⟩,
  ⟨3280188,3584587⟩,
  ⟨3280139,3584543⟩,
  ⟨3280090,3584499⟩,
  ⟨3280040,3584455⟩,
  ⟨3279991,3584412⟩,
  ⟨3279942,3584368⟩,
  ⟨3279892,3584324⟩,
  ⟨3279843,3584280⟩,
  ⟨3279794,3584236⟩,
  ⟨3279744,3584192⟩,
  ⟨3279695,3584148⟩,
  ⟨3279646,3584104⟩,
  ⟨3279596,3584060⟩,
  ⟨3279547,3584017⟩,
  ⟨3279498,3583973⟩,
  ⟨3279449,3583929⟩
]

theorem screenA148300Block11872_11904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11872 screenA148300Boundary11904 screenA148300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11872 screenA148300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11904_11936 : List CellEndpoint := [
  ⟨3279399,3583885⟩,
  ⟨3279350,3583841⟩,
  ⟨3279301,3583797⟩,
  ⟨3279251,3583753⟩,
  ⟨3279202,3583710⟩,
  ⟨3279153,3583666⟩,
  ⟨3279104,3583622⟩,
  ⟨3279054,3583578⟩,
  ⟨3279005,3583534⟩,
  ⟨3278956,3583490⟩,
  ⟨3278907,3583447⟩,
  ⟨3278857,3583403⟩,
  ⟨3278808,3583359⟩,
  ⟨3278759,3583315⟩,
  ⟨3278710,3583271⟩,
  ⟨3278660,3583227⟩,
  ⟨3278611,3583184⟩,
  ⟨3278562,3583140⟩,
  ⟨3278513,3583096⟩,
  ⟨3278463,3583052⟩,
  ⟨3278414,3583008⟩,
  ⟨3278365,3582965⟩,
  ⟨3278316,3582921⟩,
  ⟨3278266,3582877⟩,
  ⟨3278217,3582833⟩,
  ⟨3278168,3582789⟩,
  ⟨3278119,3582746⟩,
  ⟨3278070,3582702⟩,
  ⟨3278020,3582658⟩,
  ⟨3277971,3582614⟩,
  ⟨3277922,3582571⟩,
  ⟨3277873,3582527⟩
]

theorem screenA148300Block11904_11936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11904 screenA148300Boundary11936 screenA148300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11904 screenA148300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11936_11968 : List CellEndpoint := [
  ⟨3277824,3582483⟩,
  ⟨3277774,3582439⟩,
  ⟨3277725,3582396⟩,
  ⟨3277676,3582352⟩,
  ⟨3277627,3582308⟩,
  ⟨3277578,3582264⟩,
  ⟨3277528,3582221⟩,
  ⟨3277479,3582177⟩,
  ⟨3277430,3582133⟩,
  ⟨3277381,3582089⟩,
  ⟨3277332,3582046⟩,
  ⟨3277283,3582002⟩,
  ⟨3277233,3581958⟩,
  ⟨3277184,3581914⟩,
  ⟨3277135,3581871⟩,
  ⟨3277086,3581827⟩,
  ⟨3277037,3581783⟩,
  ⟨3276988,3581740⟩,
  ⟨3276938,3581696⟩,
  ⟨3276889,3581652⟩,
  ⟨3276840,3581609⟩,
  ⟨3276791,3581565⟩,
  ⟨3276742,3581521⟩,
  ⟨3276693,3581477⟩,
  ⟨3276644,3581434⟩,
  ⟨3276595,3581390⟩,
  ⟨3276545,3581346⟩,
  ⟨3276496,3581303⟩,
  ⟨3276447,3581259⟩,
  ⟨3276398,3581215⟩,
  ⟨3276349,3581172⟩,
  ⟨3276300,3581128⟩
]

theorem screenA148300Block11936_11968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11936 screenA148300Boundary11968 screenA148300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11936 screenA148300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11968_12000 : List CellEndpoint := [
  ⟨3276251,3581084⟩,
  ⟨3276202,3581041⟩,
  ⟨3276153,3580997⟩,
  ⟨3276104,3580953⟩,
  ⟨3276055,3580910⟩,
  ⟨3276005,3580866⟩,
  ⟨3275956,3580823⟩,
  ⟨3275907,3580779⟩,
  ⟨3275858,3580735⟩,
  ⟨3275809,3580692⟩,
  ⟨3275760,3580648⟩,
  ⟨3275711,3580604⟩,
  ⟨3275662,3580561⟩,
  ⟨3275613,3580517⟩,
  ⟨3275564,3580474⟩,
  ⟨3275515,3580430⟩,
  ⟨3275466,3580386⟩,
  ⟨3275417,3580343⟩,
  ⟨3275368,3580299⟩,
  ⟨3275319,3580256⟩,
  ⟨3275270,3580212⟩,
  ⟨3275221,3580168⟩,
  ⟨3275171,3580125⟩,
  ⟨3275122,3580081⟩,
  ⟨3275073,3580038⟩,
  ⟨3275024,3579994⟩,
  ⟨3274975,3579950⟩,
  ⟨3274926,3579907⟩,
  ⟨3274877,3579863⟩,
  ⟨3274828,3579820⟩,
  ⟨3274779,3579776⟩,
  ⟨3274730,3579733⟩
]

theorem screenA148300Block11968_12000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11968 screenA148300Boundary12000 screenA148300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11968 screenA148300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12000_12032 : List CellEndpoint := [
  ⟨3274681,3579689⟩,
  ⟨3274632,3579646⟩,
  ⟨3274583,3579602⟩,
  ⟨3274534,3579558⟩,
  ⟨3274485,3579515⟩,
  ⟨3274436,3579471⟩,
  ⟨3274387,3579428⟩,
  ⟨3274338,3579384⟩,
  ⟨3274289,3579341⟩,
  ⟨3274241,3579297⟩,
  ⟨3274192,3579254⟩,
  ⟨3274143,3579210⟩,
  ⟨3274094,3579167⟩,
  ⟨3274045,3579123⟩,
  ⟨3273996,3579080⟩,
  ⟨3273947,3579036⟩,
  ⟨3273898,3578993⟩,
  ⟨3273849,3578949⟩,
  ⟨3273800,3578906⟩,
  ⟨3273751,3578862⟩,
  ⟨3273702,3578819⟩,
  ⟨3273653,3578775⟩,
  ⟨3273604,3578732⟩,
  ⟨3273555,3578688⟩,
  ⟨3273506,3578645⟩,
  ⟨3273457,3578601⟩,
  ⟨3273409,3578558⟩,
  ⟨3273360,3578514⟩,
  ⟨3273311,3578471⟩,
  ⟨3273262,3578427⟩,
  ⟨3273213,3578384⟩,
  ⟨3273164,3578340⟩
]

theorem screenA148300Block12000_12032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12000 screenA148300Boundary12032 screenA148300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12000 screenA148300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12032_12064 : List CellEndpoint := [
  ⟨3273115,3578297⟩,
  ⟨3273066,3578253⟩,
  ⟨3273017,3578210⟩,
  ⟨3272968,3578167⟩,
  ⟨3272920,3578123⟩,
  ⟨3272871,3578080⟩,
  ⟨3272822,3578036⟩,
  ⟨3272773,3577993⟩,
  ⟨3272724,3577949⟩,
  ⟨3272675,3577906⟩,
  ⟨3272626,3577863⟩,
  ⟨3272577,3577819⟩,
  ⟨3272529,3577776⟩,
  ⟨3272480,3577732⟩,
  ⟨3272431,3577689⟩,
  ⟨3272382,3577645⟩,
  ⟨3272333,3577602⟩,
  ⟨3272284,3577559⟩,
  ⟨3272235,3577515⟩,
  ⟨3272187,3577472⟩,
  ⟨3272138,3577428⟩,
  ⟨3272089,3577385⟩,
  ⟨3272040,3577342⟩,
  ⟨3271991,3577298⟩,
  ⟨3271942,3577255⟩,
  ⟨3271894,3577212⟩,
  ⟨3271845,3577168⟩,
  ⟨3271796,3577125⟩,
  ⟨3271747,3577081⟩,
  ⟨3271698,3577038⟩,
  ⟨3271650,3576995⟩,
  ⟨3271601,3576951⟩
]

theorem screenA148300Block12032_12064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12032 screenA148300Boundary12064 screenA148300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12032 screenA148300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12064_12096 : List CellEndpoint := [
  ⟨3271552,3576908⟩,
  ⟨3271503,3576865⟩,
  ⟨3271454,3576821⟩,
  ⟨3271406,3576778⟩,
  ⟨3271357,3576735⟩,
  ⟨3271308,3576691⟩,
  ⟨3271259,3576648⟩,
  ⟨3271210,3576605⟩,
  ⟨3271162,3576561⟩,
  ⟨3271113,3576518⟩,
  ⟨3271064,3576475⟩,
  ⟨3271015,3576431⟩,
  ⟨3270966,3576388⟩,
  ⟨3270918,3576345⟩,
  ⟨3270869,3576301⟩,
  ⟨3270820,3576258⟩,
  ⟨3270771,3576215⟩,
  ⟨3270723,3576171⟩,
  ⟨3270674,3576128⟩,
  ⟨3270625,3576085⟩,
  ⟨3270576,3576042⟩,
  ⟨3270528,3575998⟩,
  ⟨3270479,3575955⟩,
  ⟨3270430,3575912⟩,
  ⟨3270381,3575868⟩,
  ⟨3270333,3575825⟩,
  ⟨3270284,3575782⟩,
  ⟨3270235,3575739⟩,
  ⟨3270187,3575695⟩,
  ⟨3270138,3575652⟩,
  ⟨3270089,3575609⟩,
  ⟨3270040,3575566⟩
]

theorem screenA148300Block12064_12096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12064 screenA148300Boundary12096 screenA148300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12064 screenA148300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12096_12128 : List CellEndpoint := [
  ⟨3269992,3575522⟩,
  ⟨3269943,3575479⟩,
  ⟨3269894,3575436⟩,
  ⟨3269846,3575393⟩,
  ⟨3269797,3575349⟩,
  ⟨3269748,3575306⟩,
  ⟨3269700,3575263⟩,
  ⟨3269651,3575220⟩,
  ⟨3269602,3575176⟩,
  ⟨3269554,3575133⟩,
  ⟨3269505,3575090⟩,
  ⟨3269456,3575047⟩,
  ⟨3269408,3575003⟩,
  ⟨3269359,3574960⟩,
  ⟨3269310,3574917⟩,
  ⟨3269262,3574874⟩,
  ⟨3269213,3574831⟩,
  ⟨3269164,3574787⟩,
  ⟨3269116,3574744⟩,
  ⟨3269067,3574701⟩,
  ⟨3269018,3574658⟩,
  ⟨3268970,3574615⟩,
  ⟨3268921,3574571⟩,
  ⟨3268872,3574528⟩,
  ⟨3268824,3574485⟩,
  ⟨3268775,3574442⟩,
  ⟨3268726,3574399⟩,
  ⟨3268678,3574356⟩,
  ⟨3268629,3574312⟩,
  ⟨3268581,3574269⟩,
  ⟨3268532,3574226⟩,
  ⟨3268483,3574183⟩
]

theorem screenA148300Block12096_12128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12096 screenA148300Boundary12128 screenA148300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12096 screenA148300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12128_12160 : List CellEndpoint := [
  ⟨3268435,3574140⟩,
  ⟨3268386,3574097⟩,
  ⟨3268338,3574053⟩,
  ⟨3268289,3574010⟩,
  ⟨3268240,3573967⟩,
  ⟨3268192,3573924⟩,
  ⟨3268143,3573881⟩,
  ⟨3268095,3573838⟩,
  ⟨3268046,3573795⟩,
  ⟨3267997,3573752⟩,
  ⟨3267949,3573708⟩,
  ⟨3267900,3573665⟩,
  ⟨3267852,3573622⟩,
  ⟨3267803,3573579⟩,
  ⟨3267755,3573536⟩,
  ⟨3267706,3573493⟩,
  ⟨3267658,3573450⟩,
  ⟨3267609,3573407⟩,
  ⟨3267560,3573364⟩,
  ⟨3267512,3573320⟩,
  ⟨3267463,3573277⟩,
  ⟨3267415,3573234⟩,
  ⟨3267366,3573191⟩,
  ⟨3267318,3573148⟩,
  ⟨3267269,3573105⟩,
  ⟨3267221,3573062⟩,
  ⟨3267172,3573019⟩,
  ⟨3267124,3572976⟩,
  ⟨3267075,3572933⟩,
  ⟨3267027,3572890⟩,
  ⟨3266978,3572847⟩,
  ⟨3266929,3572804⟩
]

theorem screenA148300Block12128_12160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12128 screenA148300Boundary12160 screenA148300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12128 screenA148300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12160_12192 : List CellEndpoint := [
  ⟨3266881,3572760⟩,
  ⟨3266832,3572717⟩,
  ⟨3266784,3572674⟩,
  ⟨3266735,3572631⟩,
  ⟨3266687,3572588⟩,
  ⟨3266638,3572545⟩,
  ⟨3266590,3572502⟩,
  ⟨3266541,3572459⟩,
  ⟨3266493,3572416⟩,
  ⟨3266445,3572373⟩,
  ⟨3266396,3572330⟩,
  ⟨3266348,3572287⟩,
  ⟨3266299,3572244⟩,
  ⟨3266251,3572201⟩,
  ⟨3266202,3572158⟩,
  ⟨3266154,3572115⟩,
  ⟨3266105,3572072⟩,
  ⟨3266057,3572029⟩,
  ⟨3266008,3571986⟩,
  ⟨3265960,3571943⟩,
  ⟨3265911,3571900⟩,
  ⟨3265863,3571857⟩,
  ⟨3265814,3571814⟩,
  ⟨3265766,3571771⟩,
  ⟨3265718,3571728⟩,
  ⟨3265669,3571685⟩,
  ⟨3265621,3571642⟩,
  ⟨3265572,3571599⟩,
  ⟨3265524,3571556⟩,
  ⟨3265475,3571513⟩,
  ⟨3265427,3571470⟩,
  ⟨3265379,3571427⟩
]

theorem screenA148300Block12160_12192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12160 screenA148300Boundary12192 screenA148300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12160 screenA148300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12192_12224 : List CellEndpoint := [
  ⟨3265330,3571384⟩,
  ⟨3265282,3571341⟩,
  ⟨3265233,3571298⟩,
  ⟨3265185,3571255⟩,
  ⟨3265136,3571212⟩,
  ⟨3265088,3571170⟩,
  ⟨3265040,3571127⟩,
  ⟨3264991,3571084⟩,
  ⟨3264943,3571041⟩,
  ⟨3264894,3570998⟩,
  ⟨3264846,3570955⟩,
  ⟨3264798,3570912⟩,
  ⟨3264749,3570869⟩,
  ⟨3264701,3570826⟩,
  ⟨3264653,3570783⟩,
  ⟨3264604,3570740⟩,
  ⟨3264556,3570697⟩,
  ⟨3264507,3570654⟩,
  ⟨3264459,3570612⟩,
  ⟨3264411,3570569⟩,
  ⟨3264362,3570526⟩,
  ⟨3264314,3570483⟩,
  ⟨3264266,3570440⟩,
  ⟨3264217,3570397⟩,
  ⟨3264169,3570354⟩,
  ⟨3264121,3570311⟩,
  ⟨3264072,3570268⟩,
  ⟨3264024,3570226⟩,
  ⟨3263976,3570183⟩,
  ⟨3263927,3570140⟩,
  ⟨3263879,3570097⟩,
  ⟨3263831,3570054⟩
]

theorem screenA148300Block12192_12224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12192 screenA148300Boundary12224 screenA148300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12192 screenA148300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12224_12256 : List CellEndpoint := [
  ⟨3263782,3570011⟩,
  ⟨3263734,3569968⟩,
  ⟨3263686,3569926⟩,
  ⟨3263637,3569883⟩,
  ⟨3263589,3569840⟩,
  ⟨3263541,3569797⟩,
  ⟨3263492,3569754⟩,
  ⟨3263444,3569711⟩,
  ⟨3263396,3569668⟩,
  ⟨3263347,3569626⟩,
  ⟨3263299,3569583⟩,
  ⟨3263251,3569540⟩,
  ⟨3263203,3569497⟩,
  ⟨3263154,3569454⟩,
  ⟨3263106,3569411⟩,
  ⟨3263058,3569369⟩,
  ⟨3263009,3569326⟩,
  ⟨3262961,3569283⟩,
  ⟨3262913,3569240⟩,
  ⟨3262865,3569197⟩,
  ⟨3262816,3569155⟩,
  ⟨3262768,3569112⟩,
  ⟨3262720,3569069⟩,
  ⟨3262672,3569026⟩,
  ⟨3262623,3568983⟩,
  ⟨3262575,3568941⟩,
  ⟨3262527,3568898⟩,
  ⟨3262479,3568855⟩,
  ⟨3262430,3568812⟩,
  ⟨3262382,3568770⟩,
  ⟨3262334,3568727⟩,
  ⟨3262286,3568684⟩
]

theorem screenA148300Block12224_12256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12224 screenA148300Boundary12256 screenA148300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12224 screenA148300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12256_12288 : List CellEndpoint := [
  ⟨3262238,3568641⟩,
  ⟨3262189,3568599⟩,
  ⟨3262141,3568556⟩,
  ⟨3262093,3568513⟩,
  ⟨3262045,3568470⟩,
  ⟨3261996,3568428⟩,
  ⟨3261948,3568385⟩,
  ⟨3261900,3568342⟩,
  ⟨3261852,3568299⟩,
  ⟨3261804,3568257⟩,
  ⟨3261755,3568214⟩,
  ⟨3261707,3568171⟩,
  ⟨3261659,3568128⟩,
  ⟨3261611,3568086⟩,
  ⟨3261563,3568043⟩,
  ⟨3261514,3568000⟩,
  ⟨3261466,3567957⟩,
  ⟨3261418,3567915⟩,
  ⟨3261370,3567872⟩,
  ⟨3261322,3567829⟩,
  ⟨3261274,3567787⟩,
  ⟨3261225,3567744⟩,
  ⟨3261177,3567701⟩,
  ⟨3261129,3567659⟩,
  ⟨3261081,3567616⟩,
  ⟨3261033,3567573⟩,
  ⟨3260985,3567531⟩,
  ⟨3260937,3567488⟩,
  ⟨3260888,3567445⟩,
  ⟨3260840,3567402⟩,
  ⟨3260792,3567360⟩,
  ⟨3260744,3567317⟩
]

theorem screenA148300Block12256_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12256 screenA148300Boundary12288 screenA148300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12256 screenA148300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11776_11840 : List CellEndpoint := screenA148300Rows11776_11808++screenA148300Rows11808_11840
theorem screenA148300Block11776_11840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11776 screenA148300Boundary11840 screenA148300Rows11776_11840 :=
  screenA148300Block11776_11808.append screenA148300Block11808_11840

def screenA148300Rows11840_11904 : List CellEndpoint := screenA148300Rows11840_11872++screenA148300Rows11872_11904
theorem screenA148300Block11840_11904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11840 screenA148300Boundary11904 screenA148300Rows11840_11904 :=
  screenA148300Block11840_11872.append screenA148300Block11872_11904

def screenA148300Rows11776_11904 : List CellEndpoint := screenA148300Rows11776_11840++screenA148300Rows11840_11904
theorem screenA148300Block11776_11904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11776 screenA148300Boundary11904 screenA148300Rows11776_11904 :=
  screenA148300Block11776_11840.append screenA148300Block11840_11904

def screenA148300Rows11904_11968 : List CellEndpoint := screenA148300Rows11904_11936++screenA148300Rows11936_11968
theorem screenA148300Block11904_11968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11904 screenA148300Boundary11968 screenA148300Rows11904_11968 :=
  screenA148300Block11904_11936.append screenA148300Block11936_11968

def screenA148300Rows11968_12032 : List CellEndpoint := screenA148300Rows11968_12000++screenA148300Rows12000_12032
theorem screenA148300Block11968_12032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11968 screenA148300Boundary12032 screenA148300Rows11968_12032 :=
  screenA148300Block11968_12000.append screenA148300Block12000_12032

def screenA148300Rows11904_12032 : List CellEndpoint := screenA148300Rows11904_11968++screenA148300Rows11968_12032
theorem screenA148300Block11904_12032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11904 screenA148300Boundary12032 screenA148300Rows11904_12032 :=
  screenA148300Block11904_11968.append screenA148300Block11968_12032

def screenA148300Rows11776_12032 : List CellEndpoint := screenA148300Rows11776_11904++screenA148300Rows11904_12032
theorem screenA148300Block11776_12032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11776 screenA148300Boundary12032 screenA148300Rows11776_12032 :=
  screenA148300Block11776_11904.append screenA148300Block11904_12032

def screenA148300Rows12032_12096 : List CellEndpoint := screenA148300Rows12032_12064++screenA148300Rows12064_12096
theorem screenA148300Block12032_12096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12032 screenA148300Boundary12096 screenA148300Rows12032_12096 :=
  screenA148300Block12032_12064.append screenA148300Block12064_12096

def screenA148300Rows12096_12160 : List CellEndpoint := screenA148300Rows12096_12128++screenA148300Rows12128_12160
theorem screenA148300Block12096_12160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12096 screenA148300Boundary12160 screenA148300Rows12096_12160 :=
  screenA148300Block12096_12128.append screenA148300Block12128_12160

def screenA148300Rows12032_12160 : List CellEndpoint := screenA148300Rows12032_12096++screenA148300Rows12096_12160
theorem screenA148300Block12032_12160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12032 screenA148300Boundary12160 screenA148300Rows12032_12160 :=
  screenA148300Block12032_12096.append screenA148300Block12096_12160

def screenA148300Rows12160_12224 : List CellEndpoint := screenA148300Rows12160_12192++screenA148300Rows12192_12224
theorem screenA148300Block12160_12224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12160 screenA148300Boundary12224 screenA148300Rows12160_12224 :=
  screenA148300Block12160_12192.append screenA148300Block12192_12224

def screenA148300Rows12224_12288 : List CellEndpoint := screenA148300Rows12224_12256++screenA148300Rows12256_12288
theorem screenA148300Block12224_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12224 screenA148300Boundary12288 screenA148300Rows12224_12288 :=
  screenA148300Block12224_12256.append screenA148300Block12256_12288

def screenA148300Rows12160_12288 : List CellEndpoint := screenA148300Rows12160_12224++screenA148300Rows12224_12288
theorem screenA148300Block12160_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12160 screenA148300Boundary12288 screenA148300Rows12160_12288 :=
  screenA148300Block12160_12224.append screenA148300Block12224_12288

def screenA148300Rows12032_12288 : List CellEndpoint := screenA148300Rows12032_12160++screenA148300Rows12160_12288
theorem screenA148300Block12032_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12032 screenA148300Boundary12288 screenA148300Rows12032_12288 :=
  screenA148300Block12032_12160.append screenA148300Block12160_12288

def screenA148300Rows11776_12288 : List CellEndpoint := screenA148300Rows11776_12032++screenA148300Rows12032_12288
theorem screenA148300Block11776_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11776 screenA148300Boundary12288 screenA148300Rows11776_12288 :=
  screenA148300Block11776_12032.append screenA148300Block12032_12288

end V8.RealModel.ScreenGrid
