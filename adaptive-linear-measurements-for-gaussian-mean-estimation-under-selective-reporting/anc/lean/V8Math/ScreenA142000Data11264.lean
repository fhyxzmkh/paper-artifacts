import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows11264_11296 : List CellEndpoint := [
  ⟨3297473,3598469⟩,
  ⟨3297421,3598423⟩,
  ⟨3297370,3598377⟩,
  ⟨3297319,3598331⟩,
  ⟨3297267,3598284⟩,
  ⟨3297216,3598238⟩,
  ⟨3297165,3598192⟩,
  ⟨3297113,3598146⟩,
  ⟨3297062,3598100⟩,
  ⟨3297011,3598054⟩,
  ⟨3296960,3598007⟩,
  ⟨3296908,3597961⟩,
  ⟨3296857,3597915⟩,
  ⟨3296806,3597869⟩,
  ⟨3296754,3597823⟩,
  ⟨3296703,3597777⟩,
  ⟨3296652,3597731⟩,
  ⟨3296601,3597684⟩,
  ⟨3296549,3597638⟩,
  ⟨3296498,3597592⟩,
  ⟨3296447,3597546⟩,
  ⟨3296395,3597500⟩,
  ⟨3296344,3597454⟩,
  ⟨3296293,3597408⟩,
  ⟨3296242,3597362⟩,
  ⟨3296190,3597316⟩,
  ⟨3296139,3597269⟩,
  ⟨3296088,3597223⟩,
  ⟨3296037,3597177⟩,
  ⟨3295985,3597131⟩,
  ⟨3295934,3597085⟩,
  ⟨3295883,3597039⟩
]

theorem screenA142000Block11264_11296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary11296 screenA142000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11264 screenA142000Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11296_11328 : List CellEndpoint := [
  ⟨3295832,3596993⟩,
  ⟨3295781,3596947⟩,
  ⟨3295729,3596901⟩,
  ⟨3295678,3596855⟩,
  ⟨3295627,3596809⟩,
  ⟨3295576,3596763⟩,
  ⟨3295524,3596717⟩,
  ⟨3295473,3596671⟩,
  ⟨3295422,3596625⟩,
  ⟨3295371,3596578⟩,
  ⟨3295320,3596532⟩,
  ⟨3295268,3596486⟩,
  ⟨3295217,3596440⟩,
  ⟨3295166,3596394⟩,
  ⟨3295115,3596348⟩,
  ⟨3295064,3596302⟩,
  ⟨3295013,3596256⟩,
  ⟨3294961,3596210⟩,
  ⟨3294910,3596164⟩,
  ⟨3294859,3596118⟩,
  ⟨3294808,3596072⟩,
  ⟨3294757,3596026⟩,
  ⟨3294706,3595980⟩,
  ⟨3294654,3595934⟩,
  ⟨3294603,3595888⟩,
  ⟨3294552,3595842⟩,
  ⟨3294501,3595796⟩,
  ⟨3294450,3595750⟩,
  ⟨3294399,3595704⟩,
  ⟨3294348,3595658⟩,
  ⟨3294296,3595612⟩,
  ⟨3294245,3595566⟩
]

theorem screenA142000Block11296_11328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11296 screenA142000Boundary11328 screenA142000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11296 screenA142000Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11328_11360 : List CellEndpoint := [
  ⟨3294194,3595520⟩,
  ⟨3294143,3595475⟩,
  ⟨3294092,3595429⟩,
  ⟨3294041,3595383⟩,
  ⟨3293990,3595337⟩,
  ⟨3293939,3595291⟩,
  ⟨3293888,3595245⟩,
  ⟨3293837,3595199⟩,
  ⟨3293785,3595153⟩,
  ⟨3293734,3595107⟩,
  ⟨3293683,3595061⟩,
  ⟨3293632,3595015⟩,
  ⟨3293581,3594969⟩,
  ⟨3293530,3594923⟩,
  ⟨3293479,3594877⟩,
  ⟨3293428,3594832⟩,
  ⟨3293377,3594786⟩,
  ⟨3293326,3594740⟩,
  ⟨3293275,3594694⟩,
  ⟨3293224,3594648⟩,
  ⟨3293173,3594602⟩,
  ⟨3293122,3594556⟩,
  ⟨3293071,3594510⟩,
  ⟨3293020,3594464⟩,
  ⟨3292969,3594419⟩,
  ⟨3292918,3594373⟩,
  ⟨3292867,3594327⟩,
  ⟨3292816,3594281⟩,
  ⟨3292765,3594235⟩,
  ⟨3292714,3594189⟩,
  ⟨3292663,3594143⟩,
  ⟨3292611,3594097⟩
]

theorem screenA142000Block11328_11360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11328 screenA142000Boundary11360 screenA142000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11328 screenA142000Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11360_11392 : List CellEndpoint := [
  ⟨3292560,3594052⟩,
  ⟨3292509,3594006⟩,
  ⟨3292459,3593960⟩,
  ⟨3292408,3593914⟩,
  ⟨3292357,3593868⟩,
  ⟨3292306,3593822⟩,
  ⟨3292255,3593777⟩,
  ⟨3292204,3593731⟩,
  ⟨3292153,3593685⟩,
  ⟨3292102,3593639⟩,
  ⟨3292051,3593593⟩,
  ⟨3292000,3593548⟩,
  ⟨3291949,3593502⟩,
  ⟨3291898,3593456⟩,
  ⟨3291847,3593410⟩,
  ⟨3291796,3593364⟩,
  ⟨3291745,3593319⟩,
  ⟨3291694,3593273⟩,
  ⟨3291643,3593227⟩,
  ⟨3291592,3593181⟩,
  ⟨3291541,3593135⟩,
  ⟨3291490,3593090⟩,
  ⟨3291439,3593044⟩,
  ⟨3291388,3592998⟩,
  ⟨3291338,3592952⟩,
  ⟨3291287,3592907⟩,
  ⟨3291236,3592861⟩,
  ⟨3291185,3592815⟩,
  ⟨3291134,3592769⟩,
  ⟨3291083,3592724⟩,
  ⟨3291032,3592678⟩,
  ⟨3290981,3592632⟩
]

theorem screenA142000Block11360_11392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11360 screenA142000Boundary11392 screenA142000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11360 screenA142000Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11392_11424 : List CellEndpoint := [
  ⟨3290930,3592586⟩,
  ⟨3290879,3592541⟩,
  ⟨3290828,3592495⟩,
  ⟨3290778,3592449⟩,
  ⟨3290727,3592403⟩,
  ⟨3290676,3592358⟩,
  ⟨3290625,3592312⟩,
  ⟨3290574,3592266⟩,
  ⟨3290523,3592221⟩,
  ⟨3290472,3592175⟩,
  ⟨3290421,3592129⟩,
  ⟨3290371,3592084⟩,
  ⟨3290320,3592038⟩,
  ⟨3290269,3591992⟩,
  ⟨3290218,3591946⟩,
  ⟨3290167,3591901⟩,
  ⟨3290116,3591855⟩,
  ⟨3290066,3591809⟩,
  ⟨3290015,3591764⟩,
  ⟨3289964,3591718⟩,
  ⟨3289913,3591672⟩,
  ⟨3289862,3591627⟩,
  ⟨3289811,3591581⟩,
  ⟨3289761,3591535⟩,
  ⟨3289710,3591490⟩,
  ⟨3289659,3591444⟩,
  ⟨3289608,3591398⟩,
  ⟨3289557,3591353⟩,
  ⟨3289507,3591307⟩,
  ⟨3289456,3591262⟩,
  ⟨3289405,3591216⟩,
  ⟨3289354,3591170⟩
]

theorem screenA142000Block11392_11424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11392 screenA142000Boundary11424 screenA142000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11392 screenA142000Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11424_11456 : List CellEndpoint := [
  ⟨3289303,3591125⟩,
  ⟨3289253,3591079⟩,
  ⟨3289202,3591033⟩,
  ⟨3289151,3590988⟩,
  ⟨3289100,3590942⟩,
  ⟨3289050,3590897⟩,
  ⟨3288999,3590851⟩,
  ⟨3288948,3590805⟩,
  ⟨3288897,3590760⟩,
  ⟨3288846,3590714⟩,
  ⟨3288796,3590669⟩,
  ⟨3288745,3590623⟩,
  ⟨3288694,3590577⟩,
  ⟨3288643,3590532⟩,
  ⟨3288593,3590486⟩,
  ⟨3288542,3590441⟩,
  ⟨3288491,3590395⟩,
  ⟨3288441,3590350⟩,
  ⟨3288390,3590304⟩,
  ⟨3288339,3590258⟩,
  ⟨3288288,3590213⟩,
  ⟨3288238,3590167⟩,
  ⟨3288187,3590122⟩,
  ⟨3288136,3590076⟩,
  ⟨3288086,3590031⟩,
  ⟨3288035,3589985⟩,
  ⟨3287984,3589940⟩,
  ⟨3287933,3589894⟩,
  ⟨3287883,3589849⟩,
  ⟨3287832,3589803⟩,
  ⟨3287781,3589758⟩,
  ⟨3287731,3589712⟩
]

theorem screenA142000Block11424_11456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11424 screenA142000Boundary11456 screenA142000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11424 screenA142000Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11456_11488 : List CellEndpoint := [
  ⟨3287680,3589667⟩,
  ⟨3287629,3589621⟩,
  ⟨3287579,3589576⟩,
  ⟨3287528,3589530⟩,
  ⟨3287477,3589485⟩,
  ⟨3287427,3589439⟩,
  ⟨3287376,3589394⟩,
  ⟨3287325,3589348⟩,
  ⟨3287275,3589303⟩,
  ⟨3287224,3589257⟩,
  ⟨3287173,3589212⟩,
  ⟨3287123,3589166⟩,
  ⟨3287072,3589121⟩,
  ⟨3287022,3589075⟩,
  ⟨3286971,3589030⟩,
  ⟨3286920,3588984⟩,
  ⟨3286870,3588939⟩,
  ⟨3286819,3588893⟩,
  ⟨3286768,3588848⟩,
  ⟨3286718,3588802⟩,
  ⟨3286667,3588757⟩,
  ⟨3286617,3588712⟩,
  ⟨3286566,3588666⟩,
  ⟨3286515,3588621⟩,
  ⟨3286465,3588575⟩,
  ⟨3286414,3588530⟩,
  ⟨3286364,3588484⟩,
  ⟨3286313,3588439⟩,
  ⟨3286262,3588394⟩,
  ⟨3286212,3588348⟩,
  ⟨3286161,3588303⟩,
  ⟨3286111,3588257⟩
]

theorem screenA142000Block11456_11488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11456 screenA142000Boundary11488 screenA142000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11456 screenA142000Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11488_11520 : List CellEndpoint := [
  ⟨3286060,3588212⟩,
  ⟨3286010,3588167⟩,
  ⟨3285959,3588121⟩,
  ⟨3285908,3588076⟩,
  ⟨3285858,3588030⟩,
  ⟨3285807,3587985⟩,
  ⟨3285757,3587940⟩,
  ⟨3285706,3587894⟩,
  ⟨3285656,3587849⟩,
  ⟨3285605,3587804⟩,
  ⟨3285555,3587758⟩,
  ⟨3285504,3587713⟩,
  ⟨3285454,3587667⟩,
  ⟨3285403,3587622⟩,
  ⟨3285352,3587577⟩,
  ⟨3285302,3587531⟩,
  ⟨3285251,3587486⟩,
  ⟨3285201,3587441⟩,
  ⟨3285150,3587395⟩,
  ⟨3285100,3587350⟩,
  ⟨3285049,3587305⟩,
  ⟨3284999,3587259⟩,
  ⟨3284948,3587214⟩,
  ⟨3284898,3587169⟩,
  ⟨3284847,3587123⟩,
  ⟨3284797,3587078⟩,
  ⟨3284746,3587033⟩,
  ⟨3284696,3586987⟩,
  ⟨3284646,3586942⟩,
  ⟨3284595,3586897⟩,
  ⟨3284545,3586852⟩,
  ⟨3284494,3586806⟩
]

theorem screenA142000Block11488_11520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11488 screenA142000Boundary11520 screenA142000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11488 screenA142000Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11520_11552 : List CellEndpoint := [
  ⟨3284444,3586761⟩,
  ⟨3284393,3586716⟩,
  ⟨3284343,3586670⟩,
  ⟨3284292,3586625⟩,
  ⟨3284242,3586580⟩,
  ⟨3284191,3586535⟩,
  ⟨3284141,3586489⟩,
  ⟨3284090,3586444⟩,
  ⟨3284040,3586399⟩,
  ⟨3283990,3586353⟩,
  ⟨3283939,3586308⟩,
  ⟨3283889,3586263⟩,
  ⟨3283838,3586218⟩,
  ⟨3283788,3586172⟩,
  ⟨3283738,3586127⟩,
  ⟨3283687,3586082⟩,
  ⟨3283637,3586037⟩,
  ⟨3283586,3585992⟩,
  ⟨3283536,3585946⟩,
  ⟨3283485,3585901⟩,
  ⟨3283435,3585856⟩,
  ⟨3283385,3585811⟩,
  ⟨3283334,3585765⟩,
  ⟨3283284,3585720⟩,
  ⟨3283234,3585675⟩,
  ⟨3283183,3585630⟩,
  ⟨3283133,3585585⟩,
  ⟨3283082,3585539⟩,
  ⟨3283032,3585494⟩,
  ⟨3282982,3585449⟩,
  ⟨3282931,3585404⟩,
  ⟨3282881,3585359⟩
]

theorem screenA142000Block11520_11552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11520 screenA142000Boundary11552 screenA142000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11520 screenA142000Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11552_11584 : List CellEndpoint := [
  ⟨3282831,3585313⟩,
  ⟨3282780,3585268⟩,
  ⟨3282730,3585223⟩,
  ⟨3282680,3585178⟩,
  ⟨3282629,3585133⟩,
  ⟨3282579,3585088⟩,
  ⟨3282529,3585042⟩,
  ⟨3282478,3584997⟩,
  ⟨3282428,3584952⟩,
  ⟨3282378,3584907⟩,
  ⟨3282327,3584862⟩,
  ⟨3282277,3584817⟩,
  ⟨3282227,3584771⟩,
  ⟨3282176,3584726⟩,
  ⟨3282126,3584681⟩,
  ⟨3282076,3584636⟩,
  ⟨3282026,3584591⟩,
  ⟨3281975,3584546⟩,
  ⟨3281925,3584501⟩,
  ⟨3281875,3584456⟩,
  ⟨3281824,3584410⟩,
  ⟨3281774,3584365⟩,
  ⟨3281724,3584320⟩,
  ⟨3281673,3584275⟩,
  ⟨3281623,3584230⟩,
  ⟨3281573,3584185⟩,
  ⟨3281523,3584140⟩,
  ⟨3281472,3584095⟩,
  ⟨3281422,3584050⟩,
  ⟨3281372,3584005⟩,
  ⟨3281322,3583960⟩,
  ⟨3281271,3583914⟩
]

theorem screenA142000Block11552_11584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11552 screenA142000Boundary11584 screenA142000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11552 screenA142000Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11584_11616 : List CellEndpoint := [
  ⟨3281221,3583869⟩,
  ⟨3281171,3583824⟩,
  ⟨3281121,3583779⟩,
  ⟨3281070,3583734⟩,
  ⟨3281020,3583689⟩,
  ⟨3280970,3583644⟩,
  ⟨3280920,3583599⟩,
  ⟨3280869,3583554⟩,
  ⟨3280819,3583509⟩,
  ⟨3280769,3583464⟩,
  ⟨3280719,3583419⟩,
  ⟨3280669,3583374⟩,
  ⟨3280618,3583329⟩,
  ⟨3280568,3583284⟩,
  ⟨3280518,3583239⟩,
  ⟨3280468,3583194⟩,
  ⟨3280418,3583149⟩,
  ⟨3280367,3583104⟩,
  ⟨3280317,3583059⟩,
  ⟨3280267,3583014⟩,
  ⟨3280217,3582969⟩,
  ⟨3280167,3582924⟩,
  ⟨3280116,3582879⟩,
  ⟨3280066,3582834⟩,
  ⟨3280016,3582789⟩,
  ⟨3279966,3582744⟩,
  ⟨3279916,3582699⟩,
  ⟨3279866,3582654⟩,
  ⟨3279815,3582609⟩,
  ⟨3279765,3582564⟩,
  ⟨3279715,3582519⟩,
  ⟨3279665,3582474⟩
]

theorem screenA142000Block11584_11616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11584 screenA142000Boundary11616 screenA142000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11584 screenA142000Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11616_11648 : List CellEndpoint := [
  ⟨3279615,3582429⟩,
  ⟨3279565,3582384⟩,
  ⟨3279515,3582339⟩,
  ⟨3279464,3582294⟩,
  ⟨3279414,3582249⟩,
  ⟨3279364,3582204⟩,
  ⟨3279314,3582159⟩,
  ⟨3279264,3582114⟩,
  ⟨3279214,3582069⟩,
  ⟨3279164,3582024⟩,
  ⟨3279114,3581979⟩,
  ⟨3279063,3581934⟩,
  ⟨3279013,3581889⟩,
  ⟨3278963,3581845⟩,
  ⟨3278913,3581800⟩,
  ⟨3278863,3581755⟩,
  ⟨3278813,3581710⟩,
  ⟨3278763,3581665⟩,
  ⟨3278713,3581620⟩,
  ⟨3278663,3581575⟩,
  ⟨3278613,3581530⟩,
  ⟨3278562,3581485⟩,
  ⟨3278512,3581440⟩,
  ⟨3278462,3581396⟩,
  ⟨3278412,3581351⟩,
  ⟨3278362,3581306⟩,
  ⟨3278312,3581261⟩,
  ⟨3278262,3581216⟩,
  ⟨3278212,3581171⟩,
  ⟨3278162,3581126⟩,
  ⟨3278112,3581081⟩,
  ⟨3278062,3581037⟩
]

theorem screenA142000Block11616_11648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11616 screenA142000Boundary11648 screenA142000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11616 screenA142000Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11648_11680 : List CellEndpoint := [
  ⟨3278012,3580992⟩,
  ⟨3277962,3580947⟩,
  ⟨3277912,3580902⟩,
  ⟨3277862,3580857⟩,
  ⟨3277812,3580812⟩,
  ⟨3277762,3580767⟩,
  ⟨3277712,3580723⟩,
  ⟨3277662,3580678⟩,
  ⟨3277612,3580633⟩,
  ⟨3277562,3580588⟩,
  ⟨3277512,3580543⟩,
  ⟨3277462,3580498⟩,
  ⟨3277412,3580454⟩,
  ⟨3277362,3580409⟩,
  ⟨3277312,3580364⟩,
  ⟨3277262,3580319⟩,
  ⟨3277212,3580274⟩,
  ⟨3277162,3580230⟩,
  ⟨3277112,3580185⟩,
  ⟨3277062,3580140⟩,
  ⟨3277012,3580095⟩,
  ⟨3276962,3580050⟩,
  ⟨3276912,3580006⟩,
  ⟨3276862,3579961⟩,
  ⟨3276812,3579916⟩,
  ⟨3276762,3579871⟩,
  ⟨3276712,3579827⟩,
  ⟨3276662,3579782⟩,
  ⟨3276612,3579737⟩,
  ⟨3276562,3579692⟩,
  ⟨3276512,3579647⟩,
  ⟨3276462,3579603⟩
]

theorem screenA142000Block11648_11680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11648 screenA142000Boundary11680 screenA142000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11648 screenA142000Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11680_11712 : List CellEndpoint := [
  ⟨3276412,3579558⟩,
  ⟨3276362,3579513⟩,
  ⟨3276312,3579468⟩,
  ⟨3276263,3579424⟩,
  ⟨3276213,3579379⟩,
  ⟨3276163,3579334⟩,
  ⟨3276113,3579290⟩,
  ⟨3276063,3579245⟩,
  ⟨3276013,3579200⟩,
  ⟨3275963,3579155⟩,
  ⟨3275913,3579111⟩,
  ⟨3275863,3579066⟩,
  ⟨3275813,3579021⟩,
  ⟨3275764,3578977⟩,
  ⟨3275714,3578932⟩,
  ⟨3275664,3578887⟩,
  ⟨3275614,3578842⟩,
  ⟨3275564,3578798⟩,
  ⟨3275514,3578753⟩,
  ⟨3275464,3578708⟩,
  ⟨3275414,3578664⟩,
  ⟨3275364,3578619⟩,
  ⟨3275315,3578574⟩,
  ⟨3275265,3578530⟩,
  ⟨3275215,3578485⟩,
  ⟨3275165,3578440⟩,
  ⟨3275115,3578396⟩,
  ⟨3275065,3578351⟩,
  ⟨3275016,3578306⟩,
  ⟨3274966,3578262⟩,
  ⟨3274916,3578217⟩,
  ⟨3274866,3578172⟩
]

theorem screenA142000Block11680_11712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11680 screenA142000Boundary11712 screenA142000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11680 screenA142000Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11712_11744 : List CellEndpoint := [
  ⟨3274816,3578128⟩,
  ⟨3274766,3578083⟩,
  ⟨3274717,3578038⟩,
  ⟨3274667,3577994⟩,
  ⟨3274617,3577949⟩,
  ⟨3274567,3577905⟩,
  ⟨3274517,3577860⟩,
  ⟨3274467,3577815⟩,
  ⟨3274418,3577771⟩,
  ⟨3274368,3577726⟩,
  ⟨3274318,3577681⟩,
  ⟨3274268,3577637⟩,
  ⟨3274218,3577592⟩,
  ⟨3274169,3577548⟩,
  ⟨3274119,3577503⟩,
  ⟨3274069,3577458⟩,
  ⟨3274019,3577414⟩,
  ⟨3273970,3577369⟩,
  ⟨3273920,3577325⟩,
  ⟨3273870,3577280⟩,
  ⟨3273820,3577236⟩,
  ⟨3273770,3577191⟩,
  ⟨3273721,3577146⟩,
  ⟨3273671,3577102⟩,
  ⟨3273621,3577057⟩,
  ⟨3273571,3577013⟩,
  ⟨3273522,3576968⟩,
  ⟨3273472,3576924⟩,
  ⟨3273422,3576879⟩,
  ⟨3273373,3576834⟩,
  ⟨3273323,3576790⟩,
  ⟨3273273,3576745⟩
]

theorem screenA142000Block11712_11744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11712 screenA142000Boundary11744 screenA142000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11712 screenA142000Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11744_11776 : List CellEndpoint := [
  ⟨3273223,3576701⟩,
  ⟨3273174,3576656⟩,
  ⟨3273124,3576612⟩,
  ⟨3273074,3576567⟩,
  ⟨3273024,3576523⟩,
  ⟨3272975,3576478⟩,
  ⟨3272925,3576434⟩,
  ⟨3272875,3576389⟩,
  ⟨3272826,3576345⟩,
  ⟨3272776,3576300⟩,
  ⟨3272726,3576256⟩,
  ⟨3272676,3576211⟩,
  ⟨3272627,3576167⟩,
  ⟨3272577,3576122⟩,
  ⟨3272527,3576078⟩,
  ⟨3272478,3576033⟩,
  ⟨3272428,3575989⟩,
  ⟨3272378,3575944⟩,
  ⟨3272329,3575900⟩,
  ⟨3272279,3575855⟩,
  ⟨3272229,3575811⟩,
  ⟨3272180,3575766⟩,
  ⟨3272130,3575722⟩,
  ⟨3272080,3575677⟩,
  ⟨3272031,3575633⟩,
  ⟨3271981,3575588⟩,
  ⟨3271931,3575544⟩,
  ⟨3271882,3575500⟩,
  ⟨3271832,3575455⟩,
  ⟨3271783,3575411⟩,
  ⟨3271733,3575366⟩,
  ⟨3271683,3575322⟩
]

theorem screenA142000Block11744_11776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11744 screenA142000Boundary11776 screenA142000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11744 screenA142000Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11264_11328 : List CellEndpoint := screenA142000Rows11264_11296++screenA142000Rows11296_11328
theorem screenA142000Block11264_11328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary11328 screenA142000Rows11264_11328 :=
  screenA142000Block11264_11296.append screenA142000Block11296_11328

def screenA142000Rows11328_11392 : List CellEndpoint := screenA142000Rows11328_11360++screenA142000Rows11360_11392
theorem screenA142000Block11328_11392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11328 screenA142000Boundary11392 screenA142000Rows11328_11392 :=
  screenA142000Block11328_11360.append screenA142000Block11360_11392

def screenA142000Rows11264_11392 : List CellEndpoint := screenA142000Rows11264_11328++screenA142000Rows11328_11392
theorem screenA142000Block11264_11392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary11392 screenA142000Rows11264_11392 :=
  screenA142000Block11264_11328.append screenA142000Block11328_11392

def screenA142000Rows11392_11456 : List CellEndpoint := screenA142000Rows11392_11424++screenA142000Rows11424_11456
theorem screenA142000Block11392_11456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11392 screenA142000Boundary11456 screenA142000Rows11392_11456 :=
  screenA142000Block11392_11424.append screenA142000Block11424_11456

def screenA142000Rows11456_11520 : List CellEndpoint := screenA142000Rows11456_11488++screenA142000Rows11488_11520
theorem screenA142000Block11456_11520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11456 screenA142000Boundary11520 screenA142000Rows11456_11520 :=
  screenA142000Block11456_11488.append screenA142000Block11488_11520

def screenA142000Rows11392_11520 : List CellEndpoint := screenA142000Rows11392_11456++screenA142000Rows11456_11520
theorem screenA142000Block11392_11520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11392 screenA142000Boundary11520 screenA142000Rows11392_11520 :=
  screenA142000Block11392_11456.append screenA142000Block11456_11520

def screenA142000Rows11264_11520 : List CellEndpoint := screenA142000Rows11264_11392++screenA142000Rows11392_11520
theorem screenA142000Block11264_11520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary11520 screenA142000Rows11264_11520 :=
  screenA142000Block11264_11392.append screenA142000Block11392_11520

def screenA142000Rows11520_11584 : List CellEndpoint := screenA142000Rows11520_11552++screenA142000Rows11552_11584
theorem screenA142000Block11520_11584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11520 screenA142000Boundary11584 screenA142000Rows11520_11584 :=
  screenA142000Block11520_11552.append screenA142000Block11552_11584

def screenA142000Rows11584_11648 : List CellEndpoint := screenA142000Rows11584_11616++screenA142000Rows11616_11648
theorem screenA142000Block11584_11648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11584 screenA142000Boundary11648 screenA142000Rows11584_11648 :=
  screenA142000Block11584_11616.append screenA142000Block11616_11648

def screenA142000Rows11520_11648 : List CellEndpoint := screenA142000Rows11520_11584++screenA142000Rows11584_11648
theorem screenA142000Block11520_11648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11520 screenA142000Boundary11648 screenA142000Rows11520_11648 :=
  screenA142000Block11520_11584.append screenA142000Block11584_11648

def screenA142000Rows11648_11712 : List CellEndpoint := screenA142000Rows11648_11680++screenA142000Rows11680_11712
theorem screenA142000Block11648_11712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11648 screenA142000Boundary11712 screenA142000Rows11648_11712 :=
  screenA142000Block11648_11680.append screenA142000Block11680_11712

def screenA142000Rows11712_11776 : List CellEndpoint := screenA142000Rows11712_11744++screenA142000Rows11744_11776
theorem screenA142000Block11712_11776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11712 screenA142000Boundary11776 screenA142000Rows11712_11776 :=
  screenA142000Block11712_11744.append screenA142000Block11744_11776

def screenA142000Rows11648_11776 : List CellEndpoint := screenA142000Rows11648_11712++screenA142000Rows11712_11776
theorem screenA142000Block11648_11776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11648 screenA142000Boundary11776 screenA142000Rows11648_11776 :=
  screenA142000Block11648_11712.append screenA142000Block11712_11776

def screenA142000Rows11520_11776 : List CellEndpoint := screenA142000Rows11520_11648++screenA142000Rows11648_11776
theorem screenA142000Block11520_11776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11520 screenA142000Boundary11776 screenA142000Rows11520_11776 :=
  screenA142000Block11520_11648.append screenA142000Block11648_11776

def screenA142000Rows11264_11776 : List CellEndpoint := screenA142000Rows11264_11520++screenA142000Rows11520_11776
theorem screenA142000Block11264_11776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary11776 screenA142000Rows11264_11776 :=
  screenA142000Block11264_11520.append screenA142000Block11520_11776

end V8.RealModel.ScreenGrid
