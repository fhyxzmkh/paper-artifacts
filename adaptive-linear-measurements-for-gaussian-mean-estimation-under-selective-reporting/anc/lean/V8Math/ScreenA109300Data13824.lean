import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows13824_13856 : List CellEndpoint := [
  ⟨3092775,3415400⟩,
  ⟨3092729,3415360⟩,
  ⟨3092684,3415321⟩,
  ⟨3092639,3415281⟩,
  ⟨3092593,3415242⟩,
  ⟨3092548,3415203⟩,
  ⟨3092503,3415163⟩,
  ⟨3092458,3415124⟩,
  ⟨3092412,3415084⟩,
  ⟨3092367,3415045⟩,
  ⟨3092322,3415006⟩,
  ⟨3092276,3414966⟩,
  ⟨3092231,3414927⟩,
  ⟨3092186,3414888⟩,
  ⟨3092140,3414848⟩,
  ⟨3092095,3414809⟩,
  ⟨3092050,3414769⟩,
  ⟨3092005,3414730⟩,
  ⟨3091959,3414691⟩,
  ⟨3091914,3414651⟩,
  ⟨3091869,3414612⟩,
  ⟨3091824,3414573⟩,
  ⟨3091778,3414533⟩,
  ⟨3091733,3414494⟩,
  ⟨3091688,3414455⟩,
  ⟨3091642,3414415⟩,
  ⟨3091597,3414376⟩,
  ⟨3091552,3414337⟩,
  ⟨3091507,3414297⟩,
  ⟨3091461,3414258⟩,
  ⟨3091416,3414219⟩,
  ⟨3091371,3414179⟩
]

theorem screenA109300Block13824_13856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13824 screenA109300Boundary13856 screenA109300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13824 screenA109300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13856_13888 : List CellEndpoint := [
  ⟨3091326,3414140⟩,
  ⟨3091280,3414101⟩,
  ⟨3091235,3414061⟩,
  ⟨3091190,3414022⟩,
  ⟨3091145,3413983⟩,
  ⟨3091099,3413943⟩,
  ⟨3091054,3413904⟩,
  ⟨3091009,3413865⟩,
  ⟨3090964,3413825⟩,
  ⟨3090919,3413786⟩,
  ⟨3090873,3413747⟩,
  ⟨3090828,3413708⟩,
  ⟨3090783,3413668⟩,
  ⟨3090738,3413629⟩,
  ⟨3090692,3413590⟩,
  ⟨3090647,3413550⟩,
  ⟨3090602,3413511⟩,
  ⟨3090557,3413472⟩,
  ⟨3090512,3413432⟩,
  ⟨3090466,3413393⟩,
  ⟨3090421,3413354⟩,
  ⟨3090376,3413315⟩,
  ⟨3090331,3413275⟩,
  ⟨3090286,3413236⟩,
  ⟨3090240,3413197⟩,
  ⟨3090195,3413158⟩,
  ⟨3090150,3413118⟩,
  ⟨3090105,3413079⟩,
  ⟨3090060,3413040⟩,
  ⟨3090015,3413001⟩,
  ⟨3089969,3412961⟩,
  ⟨3089924,3412922⟩
]

theorem screenA109300Block13856_13888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13856 screenA109300Boundary13888 screenA109300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13856 screenA109300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13888_13920 : List CellEndpoint := [
  ⟨3089879,3412883⟩,
  ⟨3089834,3412844⟩,
  ⟨3089789,3412804⟩,
  ⟨3089744,3412765⟩,
  ⟨3089698,3412726⟩,
  ⟨3089653,3412687⟩,
  ⟨3089608,3412647⟩,
  ⟨3089563,3412608⟩,
  ⟨3089518,3412569⟩,
  ⟨3089473,3412530⟩,
  ⟨3089427,3412490⟩,
  ⟨3089382,3412451⟩,
  ⟨3089337,3412412⟩,
  ⟨3089292,3412373⟩,
  ⟨3089247,3412334⟩,
  ⟨3089202,3412294⟩,
  ⟨3089157,3412255⟩,
  ⟨3089112,3412216⟩,
  ⟨3089066,3412177⟩,
  ⟨3089021,3412138⟩,
  ⟨3088976,3412098⟩,
  ⟨3088931,3412059⟩,
  ⟨3088886,3412020⟩,
  ⟨3088841,3411981⟩,
  ⟨3088796,3411942⟩,
  ⟨3088751,3411902⟩,
  ⟨3088705,3411863⟩,
  ⟨3088660,3411824⟩,
  ⟨3088615,3411785⟩,
  ⟨3088570,3411746⟩,
  ⟨3088525,3411706⟩,
  ⟨3088480,3411667⟩
]

theorem screenA109300Block13888_13920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13888 screenA109300Boundary13920 screenA109300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13888 screenA109300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13920_13952 : List CellEndpoint := [
  ⟨3088435,3411628⟩,
  ⟨3088390,3411589⟩,
  ⟨3088345,3411550⟩,
  ⟨3088300,3411511⟩,
  ⟨3088254,3411471⟩,
  ⟨3088209,3411432⟩,
  ⟨3088164,3411393⟩,
  ⟨3088119,3411354⟩,
  ⟨3088074,3411315⟩,
  ⟨3088029,3411276⟩,
  ⟨3087984,3411237⟩,
  ⟨3087939,3411197⟩,
  ⟨3087894,3411158⟩,
  ⟨3087849,3411119⟩,
  ⟨3087804,3411080⟩,
  ⟨3087759,3411041⟩,
  ⟨3087714,3411002⟩,
  ⟨3087668,3410963⟩,
  ⟨3087623,3410923⟩,
  ⟨3087578,3410884⟩,
  ⟨3087533,3410845⟩,
  ⟨3087488,3410806⟩,
  ⟨3087443,3410767⟩,
  ⟨3087398,3410728⟩,
  ⟨3087353,3410689⟩,
  ⟨3087308,3410650⟩,
  ⟨3087263,3410611⟩,
  ⟨3087218,3410571⟩,
  ⟨3087173,3410532⟩,
  ⟨3087128,3410493⟩,
  ⟨3087083,3410454⟩,
  ⟨3087038,3410415⟩
]

theorem screenA109300Block13920_13952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13920 screenA109300Boundary13952 screenA109300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13920 screenA109300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13952_13984 : List CellEndpoint := [
  ⟨3086993,3410376⟩,
  ⟨3086948,3410337⟩,
  ⟨3086903,3410298⟩,
  ⟨3086858,3410259⟩,
  ⟨3086813,3410220⟩,
  ⟨3086768,3410181⟩,
  ⟨3086723,3410141⟩,
  ⟨3086678,3410102⟩,
  ⟨3086633,3410063⟩,
  ⟨3086588,3410024⟩,
  ⟨3086543,3409985⟩,
  ⟨3086498,3409946⟩,
  ⟨3086453,3409907⟩,
  ⟨3086408,3409868⟩,
  ⟨3086363,3409829⟩,
  ⟨3086318,3409790⟩,
  ⟨3086273,3409751⟩,
  ⟨3086228,3409712⟩,
  ⟨3086183,3409673⟩,
  ⟨3086138,3409634⟩,
  ⟨3086093,3409595⟩,
  ⟨3086048,3409556⟩,
  ⟨3086003,3409517⟩,
  ⟨3085958,3409477⟩,
  ⟨3085913,3409438⟩,
  ⟨3085868,3409399⟩,
  ⟨3085823,3409360⟩,
  ⟨3085778,3409321⟩,
  ⟨3085733,3409282⟩,
  ⟨3085688,3409243⟩,
  ⟨3085643,3409204⟩,
  ⟨3085598,3409165⟩
]

theorem screenA109300Block13952_13984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13952 screenA109300Boundary13984 screenA109300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13952 screenA109300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13984_14016 : List CellEndpoint := [
  ⟨3085553,3409126⟩,
  ⟨3085508,3409087⟩,
  ⟨3085463,3409048⟩,
  ⟨3085418,3409009⟩,
  ⟨3085373,3408970⟩,
  ⟨3085328,3408931⟩,
  ⟨3085284,3408892⟩,
  ⟨3085239,3408853⟩,
  ⟨3085194,3408814⟩,
  ⟨3085149,3408775⟩,
  ⟨3085104,3408736⟩,
  ⟨3085059,3408697⟩,
  ⟨3085014,3408658⟩,
  ⟨3084969,3408619⟩,
  ⟨3084924,3408580⟩,
  ⟨3084879,3408541⟩,
  ⟨3084834,3408502⟩,
  ⟨3084789,3408463⟩,
  ⟨3084744,3408424⟩,
  ⟨3084700,3408385⟩,
  ⟨3084655,3408346⟩,
  ⟨3084610,3408307⟩,
  ⟨3084565,3408269⟩,
  ⟨3084520,3408230⟩,
  ⟨3084475,3408191⟩,
  ⟨3084430,3408152⟩,
  ⟨3084385,3408113⟩,
  ⟨3084340,3408074⟩,
  ⟨3084296,3408035⟩,
  ⟨3084251,3407996⟩,
  ⟨3084206,3407957⟩,
  ⟨3084161,3407918⟩
]

theorem screenA109300Block13984_14016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13984 screenA109300Boundary14016 screenA109300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13984 screenA109300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14016_14048 : List CellEndpoint := [
  ⟨3084116,3407879⟩,
  ⟨3084071,3407840⟩,
  ⟨3084026,3407801⟩,
  ⟨3083981,3407762⟩,
  ⟨3083937,3407723⟩,
  ⟨3083892,3407684⟩,
  ⟨3083847,3407645⟩,
  ⟨3083802,3407606⟩,
  ⟨3083757,3407568⟩,
  ⟨3083712,3407529⟩,
  ⟨3083667,3407490⟩,
  ⟨3083623,3407451⟩,
  ⟨3083578,3407412⟩,
  ⟨3083533,3407373⟩,
  ⟨3083488,3407334⟩,
  ⟨3083443,3407295⟩,
  ⟨3083398,3407256⟩,
  ⟨3083353,3407217⟩,
  ⟨3083309,3407178⟩,
  ⟨3083264,3407140⟩,
  ⟨3083219,3407101⟩,
  ⟨3083174,3407062⟩,
  ⟨3083129,3407023⟩,
  ⟨3083084,3406984⟩,
  ⟨3083040,3406945⟩,
  ⟨3082995,3406906⟩,
  ⟨3082950,3406867⟩,
  ⟨3082905,3406829⟩,
  ⟨3082860,3406790⟩,
  ⟨3082816,3406751⟩,
  ⟨3082771,3406712⟩,
  ⟨3082726,3406673⟩
]

theorem screenA109300Block14016_14048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14016 screenA109300Boundary14048 screenA109300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14016 screenA109300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14048_14080 : List CellEndpoint := [
  ⟨3082681,3406634⟩,
  ⟨3082636,3406595⟩,
  ⟨3082592,3406556⟩,
  ⟨3082547,3406518⟩,
  ⟨3082502,3406479⟩,
  ⟨3082457,3406440⟩,
  ⟨3082412,3406401⟩,
  ⟨3082368,3406362⟩,
  ⟨3082323,3406323⟩,
  ⟨3082278,3406285⟩,
  ⟨3082233,3406246⟩,
  ⟨3082188,3406207⟩,
  ⟨3082144,3406168⟩,
  ⟨3082099,3406129⟩,
  ⟨3082054,3406090⟩,
  ⟨3082009,3406052⟩,
  ⟨3081965,3406013⟩,
  ⟨3081920,3405974⟩,
  ⟨3081875,3405935⟩,
  ⟨3081830,3405896⟩,
  ⟨3081786,3405857⟩,
  ⟨3081741,3405819⟩,
  ⟨3081696,3405780⟩,
  ⟨3081651,3405741⟩,
  ⟨3081607,3405702⟩,
  ⟨3081562,3405663⟩,
  ⟨3081517,3405625⟩,
  ⟨3081472,3405586⟩,
  ⟨3081428,3405547⟩,
  ⟨3081383,3405508⟩,
  ⟨3081338,3405469⟩,
  ⟨3081293,3405431⟩
]

theorem screenA109300Block14048_14080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14048 screenA109300Boundary14080 screenA109300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14048 screenA109300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14080_14112 : List CellEndpoint := [
  ⟨3081249,3405392⟩,
  ⟨3081204,3405353⟩,
  ⟨3081159,3405314⟩,
  ⟨3081114,3405275⟩,
  ⟨3081070,3405237⟩,
  ⟨3081025,3405198⟩,
  ⟨3080980,3405159⟩,
  ⟨3080936,3405120⟩,
  ⟨3080891,3405082⟩,
  ⟨3080846,3405043⟩,
  ⟨3080801,3405004⟩,
  ⟨3080757,3404965⟩,
  ⟨3080712,3404927⟩,
  ⟨3080667,3404888⟩,
  ⟨3080623,3404849⟩,
  ⟨3080578,3404810⟩,
  ⟨3080533,3404772⟩,
  ⟨3080489,3404733⟩,
  ⟨3080444,3404694⟩,
  ⟨3080399,3404655⟩,
  ⟨3080355,3404617⟩,
  ⟨3080310,3404578⟩,
  ⟨3080265,3404539⟩,
  ⟨3080220,3404500⟩,
  ⟨3080176,3404462⟩,
  ⟨3080131,3404423⟩,
  ⟨3080086,3404384⟩,
  ⟨3080042,3404345⟩,
  ⟨3079997,3404307⟩,
  ⟨3079952,3404268⟩,
  ⟨3079908,3404229⟩,
  ⟨3079863,3404191⟩
]

theorem screenA109300Block14080_14112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14080 screenA109300Boundary14112 screenA109300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14080 screenA109300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14112_14144 : List CellEndpoint := [
  ⟨3079818,3404152⟩,
  ⟨3079774,3404113⟩,
  ⟨3079729,3404074⟩,
  ⟨3079684,3404036⟩,
  ⟨3079640,3403997⟩,
  ⟨3079595,3403958⟩,
  ⟨3079550,3403920⟩,
  ⟨3079506,3403881⟩,
  ⟨3079461,3403842⟩,
  ⟨3079417,3403804⟩,
  ⟨3079372,3403765⟩,
  ⟨3079327,3403726⟩,
  ⟨3079283,3403688⟩,
  ⟨3079238,3403649⟩,
  ⟨3079193,3403610⟩,
  ⟨3079149,3403571⟩,
  ⟨3079104,3403533⟩,
  ⟨3079060,3403494⟩,
  ⟨3079015,3403455⟩,
  ⟨3078970,3403417⟩,
  ⟨3078926,3403378⟩,
  ⟨3078881,3403339⟩,
  ⟨3078836,3403301⟩,
  ⟨3078792,3403262⟩,
  ⟨3078747,3403224⟩,
  ⟨3078703,3403185⟩,
  ⟨3078658,3403146⟩,
  ⟨3078613,3403108⟩,
  ⟨3078569,3403069⟩,
  ⟨3078524,3403030⟩,
  ⟨3078480,3402992⟩,
  ⟨3078435,3402953⟩
]

theorem screenA109300Block14112_14144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14112 screenA109300Boundary14144 screenA109300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14112 screenA109300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14144_14176 : List CellEndpoint := [
  ⟨3078391,3402914⟩,
  ⟨3078346,3402876⟩,
  ⟨3078301,3402837⟩,
  ⟨3078257,3402798⟩,
  ⟨3078212,3402760⟩,
  ⟨3078168,3402721⟩,
  ⟨3078123,3402683⟩,
  ⟨3078078,3402644⟩,
  ⟨3078034,3402605⟩,
  ⟨3077989,3402567⟩,
  ⟨3077945,3402528⟩,
  ⟨3077900,3402490⟩,
  ⟨3077856,3402451⟩,
  ⟨3077811,3402412⟩,
  ⟨3077767,3402374⟩,
  ⟨3077722,3402335⟩,
  ⟨3077677,3402296⟩,
  ⟨3077633,3402258⟩,
  ⟨3077588,3402219⟩,
  ⟨3077544,3402181⟩,
  ⟨3077499,3402142⟩,
  ⟨3077455,3402104⟩,
  ⟨3077410,3402065⟩,
  ⟨3077366,3402026⟩,
  ⟨3077321,3401988⟩,
  ⟨3077277,3401949⟩,
  ⟨3077232,3401911⟩,
  ⟨3077187,3401872⟩,
  ⟨3077143,3401833⟩,
  ⟨3077098,3401795⟩,
  ⟨3077054,3401756⟩,
  ⟨3077009,3401718⟩
]

theorem screenA109300Block14144_14176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14144 screenA109300Boundary14176 screenA109300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14144 screenA109300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14176_14208 : List CellEndpoint := [
  ⟨3076965,3401679⟩,
  ⟨3076920,3401641⟩,
  ⟨3076876,3401602⟩,
  ⟨3076831,3401564⟩,
  ⟨3076787,3401525⟩,
  ⟨3076742,3401486⟩,
  ⟨3076698,3401448⟩,
  ⟨3076653,3401409⟩,
  ⟨3076609,3401371⟩,
  ⟨3076564,3401332⟩,
  ⟨3076520,3401294⟩,
  ⟨3076475,3401255⟩,
  ⟨3076431,3401217⟩,
  ⟨3076386,3401178⟩,
  ⟨3076342,3401140⟩,
  ⟨3076297,3401101⟩,
  ⟨3076253,3401063⟩,
  ⟨3076208,3401024⟩,
  ⟨3076164,3400986⟩,
  ⟨3076119,3400947⟩,
  ⟨3076075,3400908⟩,
  ⟨3076031,3400870⟩,
  ⟨3075986,3400831⟩,
  ⟨3075942,3400793⟩,
  ⟨3075897,3400754⟩,
  ⟨3075853,3400716⟩,
  ⟨3075808,3400677⟩,
  ⟨3075764,3400639⟩,
  ⟨3075719,3400600⟩,
  ⟨3075675,3400562⟩,
  ⟨3075630,3400523⟩,
  ⟨3075586,3400485⟩
]

theorem screenA109300Block14176_14208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14176 screenA109300Boundary14208 screenA109300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14176 screenA109300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14208_14240 : List CellEndpoint := [
  ⟨3075541,3400446⟩,
  ⟨3075497,3400408⟩,
  ⟨3075453,3400370⟩,
  ⟨3075408,3400331⟩,
  ⟨3075364,3400293⟩,
  ⟨3075319,3400254⟩,
  ⟨3075275,3400216⟩,
  ⟨3075230,3400177⟩,
  ⟨3075186,3400139⟩,
  ⟨3075142,3400100⟩,
  ⟨3075097,3400062⟩,
  ⟨3075053,3400023⟩,
  ⟨3075008,3399985⟩,
  ⟨3074964,3399946⟩,
  ⟨3074920,3399908⟩,
  ⟨3074875,3399869⟩,
  ⟨3074831,3399831⟩,
  ⟨3074786,3399793⟩,
  ⟨3074742,3399754⟩,
  ⟨3074697,3399716⟩,
  ⟨3074653,3399677⟩,
  ⟨3074609,3399639⟩,
  ⟨3074564,3399600⟩,
  ⟨3074520,3399562⟩,
  ⟨3074476,3399524⟩,
  ⟨3074431,3399485⟩,
  ⟨3074387,3399447⟩,
  ⟨3074342,3399408⟩,
  ⟨3074298,3399370⟩,
  ⟨3074254,3399331⟩,
  ⟨3074209,3399293⟩,
  ⟨3074165,3399255⟩
]

theorem screenA109300Block14208_14240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14208 screenA109300Boundary14240 screenA109300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14208 screenA109300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14240_14272 : List CellEndpoint := [
  ⟨3074121,3399216⟩,
  ⟨3074076,3399178⟩,
  ⟨3074032,3399139⟩,
  ⟨3073987,3399101⟩,
  ⟨3073943,3399063⟩,
  ⟨3073899,3399024⟩,
  ⟨3073854,3398986⟩,
  ⟨3073810,3398947⟩,
  ⟨3073766,3398909⟩,
  ⟨3073721,3398871⟩,
  ⟨3073677,3398832⟩,
  ⟨3073633,3398794⟩,
  ⟨3073588,3398755⟩,
  ⟨3073544,3398717⟩,
  ⟨3073500,3398679⟩,
  ⟨3073455,3398640⟩,
  ⟨3073411,3398602⟩,
  ⟨3073367,3398563⟩,
  ⟨3073322,3398525⟩,
  ⟨3073278,3398487⟩,
  ⟨3073234,3398448⟩,
  ⟨3073189,3398410⟩,
  ⟨3073145,3398372⟩,
  ⟨3073101,3398333⟩,
  ⟨3073056,3398295⟩,
  ⟨3073012,3398257⟩,
  ⟨3072968,3398218⟩,
  ⟨3072923,3398180⟩,
  ⟨3072879,3398142⟩,
  ⟨3072835,3398103⟩,
  ⟨3072790,3398065⟩,
  ⟨3072746,3398027⟩
]

theorem screenA109300Block14240_14272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14240 screenA109300Boundary14272 screenA109300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14240 screenA109300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14272_14304 : List CellEndpoint := [
  ⟨3072702,3397988⟩,
  ⟨3072658,3397950⟩,
  ⟨3072613,3397911⟩,
  ⟨3072569,3397873⟩,
  ⟨3072525,3397835⟩,
  ⟨3072480,3397797⟩,
  ⟨3072436,3397758⟩,
  ⟨3072392,3397720⟩,
  ⟨3072347,3397682⟩,
  ⟨3072303,3397643⟩,
  ⟨3072259,3397605⟩,
  ⟨3072215,3397567⟩,
  ⟨3072170,3397528⟩,
  ⟨3072126,3397490⟩,
  ⟨3072082,3397452⟩,
  ⟨3072038,3397413⟩,
  ⟨3071993,3397375⟩,
  ⟨3071949,3397337⟩,
  ⟨3071905,3397298⟩,
  ⟨3071860,3397260⟩,
  ⟨3071816,3397222⟩,
  ⟨3071772,3397184⟩,
  ⟨3071728,3397145⟩,
  ⟨3071683,3397107⟩,
  ⟨3071639,3397069⟩,
  ⟨3071595,3397030⟩,
  ⟨3071551,3396992⟩,
  ⟨3071506,3396954⟩,
  ⟨3071462,3396916⟩,
  ⟨3071418,3396877⟩,
  ⟨3071374,3396839⟩,
  ⟨3071329,3396801⟩
]

theorem screenA109300Block14272_14304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14272 screenA109300Boundary14304 screenA109300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14272 screenA109300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14304_14336 : List CellEndpoint := [
  ⟨3071285,3396763⟩,
  ⟨3071241,3396724⟩,
  ⟨3071197,3396686⟩,
  ⟨3071153,3396648⟩,
  ⟨3071108,3396610⟩,
  ⟨3071064,3396571⟩,
  ⟨3071020,3396533⟩,
  ⟨3070976,3396495⟩,
  ⟨3070931,3396457⟩,
  ⟨3070887,3396418⟩,
  ⟨3070843,3396380⟩,
  ⟨3070799,3396342⟩,
  ⟨3070755,3396304⟩,
  ⟨3070710,3396265⟩,
  ⟨3070666,3396227⟩,
  ⟨3070622,3396189⟩,
  ⟨3070578,3396151⟩,
  ⟨3070534,3396112⟩,
  ⟨3070489,3396074⟩,
  ⟨3070445,3396036⟩,
  ⟨3070401,3395998⟩,
  ⟨3070357,3395960⟩,
  ⟨3070313,3395921⟩,
  ⟨3070268,3395883⟩,
  ⟨3070224,3395845⟩,
  ⟨3070180,3395807⟩,
  ⟨3070136,3395768⟩,
  ⟨3070092,3395730⟩,
  ⟨3070048,3395692⟩,
  ⟨3070003,3395654⟩,
  ⟨3069959,3395616⟩,
  ⟨3069915,3395577⟩
]

theorem screenA109300Block14304_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14304 screenA109300Boundary14336 screenA109300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14304 screenA109300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13824_13888 : List CellEndpoint := screenA109300Rows13824_13856++screenA109300Rows13856_13888
theorem screenA109300Block13824_13888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13824 screenA109300Boundary13888 screenA109300Rows13824_13888 :=
  screenA109300Block13824_13856.append screenA109300Block13856_13888

def screenA109300Rows13888_13952 : List CellEndpoint := screenA109300Rows13888_13920++screenA109300Rows13920_13952
theorem screenA109300Block13888_13952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13888 screenA109300Boundary13952 screenA109300Rows13888_13952 :=
  screenA109300Block13888_13920.append screenA109300Block13920_13952

def screenA109300Rows13824_13952 : List CellEndpoint := screenA109300Rows13824_13888++screenA109300Rows13888_13952
theorem screenA109300Block13824_13952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13824 screenA109300Boundary13952 screenA109300Rows13824_13952 :=
  screenA109300Block13824_13888.append screenA109300Block13888_13952

def screenA109300Rows13952_14016 : List CellEndpoint := screenA109300Rows13952_13984++screenA109300Rows13984_14016
theorem screenA109300Block13952_14016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13952 screenA109300Boundary14016 screenA109300Rows13952_14016 :=
  screenA109300Block13952_13984.append screenA109300Block13984_14016

def screenA109300Rows14016_14080 : List CellEndpoint := screenA109300Rows14016_14048++screenA109300Rows14048_14080
theorem screenA109300Block14016_14080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14016 screenA109300Boundary14080 screenA109300Rows14016_14080 :=
  screenA109300Block14016_14048.append screenA109300Block14048_14080

def screenA109300Rows13952_14080 : List CellEndpoint := screenA109300Rows13952_14016++screenA109300Rows14016_14080
theorem screenA109300Block13952_14080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13952 screenA109300Boundary14080 screenA109300Rows13952_14080 :=
  screenA109300Block13952_14016.append screenA109300Block14016_14080

def screenA109300Rows13824_14080 : List CellEndpoint := screenA109300Rows13824_13952++screenA109300Rows13952_14080
theorem screenA109300Block13824_14080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13824 screenA109300Boundary14080 screenA109300Rows13824_14080 :=
  screenA109300Block13824_13952.append screenA109300Block13952_14080

def screenA109300Rows14080_14144 : List CellEndpoint := screenA109300Rows14080_14112++screenA109300Rows14112_14144
theorem screenA109300Block14080_14144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14080 screenA109300Boundary14144 screenA109300Rows14080_14144 :=
  screenA109300Block14080_14112.append screenA109300Block14112_14144

def screenA109300Rows14144_14208 : List CellEndpoint := screenA109300Rows14144_14176++screenA109300Rows14176_14208
theorem screenA109300Block14144_14208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14144 screenA109300Boundary14208 screenA109300Rows14144_14208 :=
  screenA109300Block14144_14176.append screenA109300Block14176_14208

def screenA109300Rows14080_14208 : List CellEndpoint := screenA109300Rows14080_14144++screenA109300Rows14144_14208
theorem screenA109300Block14080_14208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14080 screenA109300Boundary14208 screenA109300Rows14080_14208 :=
  screenA109300Block14080_14144.append screenA109300Block14144_14208

def screenA109300Rows14208_14272 : List CellEndpoint := screenA109300Rows14208_14240++screenA109300Rows14240_14272
theorem screenA109300Block14208_14272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14208 screenA109300Boundary14272 screenA109300Rows14208_14272 :=
  screenA109300Block14208_14240.append screenA109300Block14240_14272

def screenA109300Rows14272_14336 : List CellEndpoint := screenA109300Rows14272_14304++screenA109300Rows14304_14336
theorem screenA109300Block14272_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14272 screenA109300Boundary14336 screenA109300Rows14272_14336 :=
  screenA109300Block14272_14304.append screenA109300Block14304_14336

def screenA109300Rows14208_14336 : List CellEndpoint := screenA109300Rows14208_14272++screenA109300Rows14272_14336
theorem screenA109300Block14208_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14208 screenA109300Boundary14336 screenA109300Rows14208_14336 :=
  screenA109300Block14208_14272.append screenA109300Block14272_14336

def screenA109300Rows14080_14336 : List CellEndpoint := screenA109300Rows14080_14208++screenA109300Rows14208_14336
theorem screenA109300Block14080_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14080 screenA109300Boundary14336 screenA109300Rows14080_14336 :=
  screenA109300Block14080_14208.append screenA109300Block14208_14336

def screenA109300Rows13824_14336 : List CellEndpoint := screenA109300Rows13824_14080++screenA109300Rows14080_14336
theorem screenA109300Block13824_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13824 screenA109300Boundary14336 screenA109300Rows13824_14336 :=
  screenA109300Block13824_14080.append screenA109300Block14080_14336

end V8.RealModel.ScreenGrid
