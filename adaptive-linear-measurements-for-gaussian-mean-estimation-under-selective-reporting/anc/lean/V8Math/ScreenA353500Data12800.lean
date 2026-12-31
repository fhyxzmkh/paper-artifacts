import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows12800_12832 : List CellEndpoint := [
  ⟨3490972,3778213⟩,
  ⟨3490929,3778174⟩,
  ⟨3490886,3778136⟩,
  ⟨3490843,3778097⟩,
  ⟨3490800,3778058⟩,
  ⟨3490757,3778019⟩,
  ⟨3490714,3777980⟩,
  ⟨3490671,3777941⟩,
  ⟨3490628,3777902⟩,
  ⟨3490585,3777863⟩,
  ⟨3490542,3777824⟩,
  ⟨3490499,3777785⟩,
  ⟨3490456,3777747⟩,
  ⟨3490413,3777708⟩,
  ⟨3490370,3777669⟩,
  ⟨3490328,3777630⟩,
  ⟨3490285,3777591⟩,
  ⟨3490242,3777552⟩,
  ⟨3490199,3777513⟩,
  ⟨3490156,3777474⟩,
  ⟨3490113,3777435⟩,
  ⟨3490070,3777397⟩,
  ⟨3490027,3777358⟩,
  ⟨3489984,3777319⟩,
  ⟨3489941,3777280⟩,
  ⟨3489898,3777241⟩,
  ⟨3489855,3777202⟩,
  ⟨3489812,3777163⟩,
  ⟨3489769,3777125⟩,
  ⟨3489726,3777086⟩,
  ⟨3489683,3777047⟩,
  ⟨3489640,3777008⟩
]

theorem screenA353500Block12800_12832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12800 screenA353500Boundary12832 screenA353500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12800 screenA353500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12832_12864 : List CellEndpoint := [
  ⟨3489597,3776969⟩,
  ⟨3489555,3776930⟩,
  ⟨3489512,3776892⟩,
  ⟨3489469,3776853⟩,
  ⟨3489426,3776814⟩,
  ⟨3489383,3776775⟩,
  ⟨3489340,3776736⟩,
  ⟨3489297,3776698⟩,
  ⟨3489254,3776659⟩,
  ⟨3489211,3776620⟩,
  ⟨3489168,3776581⟩,
  ⟨3489126,3776542⟩,
  ⟨3489083,3776503⟩,
  ⟨3489040,3776465⟩,
  ⟨3488997,3776426⟩,
  ⟨3488954,3776387⟩,
  ⟨3488911,3776348⟩,
  ⟨3488868,3776309⟩,
  ⟨3488825,3776271⟩,
  ⟨3488782,3776232⟩,
  ⟨3488740,3776193⟩,
  ⟨3488697,3776154⟩,
  ⟨3488654,3776116⟩,
  ⟨3488611,3776077⟩,
  ⟨3488568,3776038⟩,
  ⟨3488525,3775999⟩,
  ⟨3488482,3775960⟩,
  ⟨3488440,3775922⟩,
  ⟨3488397,3775883⟩,
  ⟨3488354,3775844⟩,
  ⟨3488311,3775805⟩,
  ⟨3488268,3775767⟩
]

theorem screenA353500Block12832_12864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12832 screenA353500Boundary12864 screenA353500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12832 screenA353500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12864_12896 : List CellEndpoint := [
  ⟨3488225,3775728⟩,
  ⟨3488183,3775689⟩,
  ⟨3488140,3775650⟩,
  ⟨3488097,3775612⟩,
  ⟨3488054,3775573⟩,
  ⟨3488011,3775534⟩,
  ⟨3487968,3775495⟩,
  ⟨3487926,3775457⟩,
  ⟨3487883,3775418⟩,
  ⟨3487840,3775379⟩,
  ⟨3487797,3775341⟩,
  ⟨3487754,3775302⟩,
  ⟨3487712,3775263⟩,
  ⟨3487669,3775224⟩,
  ⟨3487626,3775186⟩,
  ⟨3487583,3775147⟩,
  ⟨3487540,3775108⟩,
  ⟨3487498,3775070⟩,
  ⟨3487455,3775031⟩,
  ⟨3487412,3774992⟩,
  ⟨3487369,3774953⟩,
  ⟨3487326,3774915⟩,
  ⟨3487284,3774876⟩,
  ⟨3487241,3774837⟩,
  ⟨3487198,3774799⟩,
  ⟨3487155,3774760⟩,
  ⟨3487112,3774721⟩,
  ⟨3487070,3774683⟩,
  ⟨3487027,3774644⟩,
  ⟨3486984,3774605⟩,
  ⟨3486941,3774567⟩,
  ⟨3486899,3774528⟩
]

theorem screenA353500Block12864_12896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12864 screenA353500Boundary12896 screenA353500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12864 screenA353500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12896_12928 : List CellEndpoint := [
  ⟨3486856,3774489⟩,
  ⟨3486813,3774451⟩,
  ⟨3486770,3774412⟩,
  ⟨3486728,3774373⟩,
  ⟨3486685,3774335⟩,
  ⟨3486642,3774296⟩,
  ⟨3486599,3774257⟩,
  ⟨3486557,3774219⟩,
  ⟨3486514,3774180⟩,
  ⟨3486471,3774141⟩,
  ⟨3486428,3774103⟩,
  ⟨3486386,3774064⟩,
  ⟨3486343,3774026⟩,
  ⟨3486300,3773987⟩,
  ⟨3486258,3773948⟩,
  ⟨3486215,3773910⟩,
  ⟨3486172,3773871⟩,
  ⟨3486129,3773832⟩,
  ⟨3486087,3773794⟩,
  ⟨3486044,3773755⟩,
  ⟨3486001,3773717⟩,
  ⟨3485959,3773678⟩,
  ⟨3485916,3773639⟩,
  ⟨3485873,3773601⟩,
  ⟨3485831,3773562⟩,
  ⟨3485788,3773524⟩,
  ⟨3485745,3773485⟩,
  ⟨3485703,3773446⟩,
  ⟨3485660,3773408⟩,
  ⟨3485617,3773369⟩,
  ⟨3485574,3773331⟩,
  ⟨3485532,3773292⟩
]

theorem screenA353500Block12896_12928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12896 screenA353500Boundary12928 screenA353500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12896 screenA353500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12928_12960 : List CellEndpoint := [
  ⟨3485489,3773253⟩,
  ⟨3485446,3773215⟩,
  ⟨3485404,3773176⟩,
  ⟨3485361,3773138⟩,
  ⟨3485318,3773099⟩,
  ⟨3485276,3773061⟩,
  ⟨3485233,3773022⟩,
  ⟨3485190,3772983⟩,
  ⟨3485148,3772945⟩,
  ⟨3485105,3772906⟩,
  ⟨3485063,3772868⟩,
  ⟨3485020,3772829⟩,
  ⟨3484977,3772791⟩,
  ⟨3484935,3772752⟩,
  ⟨3484892,3772714⟩,
  ⟨3484849,3772675⟩,
  ⟨3484807,3772636⟩,
  ⟨3484764,3772598⟩,
  ⟨3484721,3772559⟩,
  ⟨3484679,3772521⟩,
  ⟨3484636,3772482⟩,
  ⟨3484594,3772444⟩,
  ⟨3484551,3772405⟩,
  ⟨3484508,3772367⟩,
  ⟨3484466,3772328⟩,
  ⟨3484423,3772290⟩,
  ⟨3484380,3772251⟩,
  ⟨3484338,3772213⟩,
  ⟨3484295,3772174⟩,
  ⟨3484253,3772136⟩,
  ⟨3484210,3772097⟩,
  ⟨3484167,3772059⟩
]

theorem screenA353500Block12928_12960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12928 screenA353500Boundary12960 screenA353500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12928 screenA353500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12960_12992 : List CellEndpoint := [
  ⟨3484125,3772020⟩,
  ⟨3484082,3771982⟩,
  ⟨3484040,3771943⟩,
  ⟨3483997,3771905⟩,
  ⟨3483955,3771866⟩,
  ⟨3483912,3771828⟩,
  ⟨3483869,3771789⟩,
  ⟨3483827,3771751⟩,
  ⟨3483784,3771712⟩,
  ⟨3483742,3771674⟩,
  ⟨3483699,3771635⟩,
  ⟨3483657,3771597⟩,
  ⟨3483614,3771558⟩,
  ⟨3483571,3771520⟩,
  ⟨3483529,3771482⟩,
  ⟨3483486,3771443⟩,
  ⟨3483444,3771405⟩,
  ⟨3483401,3771366⟩,
  ⟨3483359,3771328⟩,
  ⟨3483316,3771289⟩,
  ⟨3483274,3771251⟩,
  ⟨3483231,3771212⟩,
  ⟨3483189,3771174⟩,
  ⟨3483146,3771135⟩,
  ⟨3483104,3771097⟩,
  ⟨3483061,3771059⟩,
  ⟨3483018,3771020⟩,
  ⟨3482976,3770982⟩,
  ⟨3482933,3770943⟩,
  ⟨3482891,3770905⟩,
  ⟨3482848,3770866⟩,
  ⟨3482806,3770828⟩
]

theorem screenA353500Block12960_12992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12960 screenA353500Boundary12992 screenA353500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12960 screenA353500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12992_13024 : List CellEndpoint := [
  ⟨3482763,3770790⟩,
  ⟨3482721,3770751⟩,
  ⟨3482678,3770713⟩,
  ⟨3482636,3770674⟩,
  ⟨3482593,3770636⟩,
  ⟨3482551,3770598⟩,
  ⟨3482508,3770559⟩,
  ⟨3482466,3770521⟩,
  ⟨3482423,3770482⟩,
  ⟨3482381,3770444⟩,
  ⟨3482339,3770406⟩,
  ⟨3482296,3770367⟩,
  ⟨3482254,3770329⟩,
  ⟨3482211,3770291⟩,
  ⟨3482169,3770252⟩,
  ⟨3482126,3770214⟩,
  ⟨3482084,3770175⟩,
  ⟨3482041,3770137⟩,
  ⟨3481999,3770099⟩,
  ⟨3481956,3770060⟩,
  ⟨3481914,3770022⟩,
  ⟨3481871,3769984⟩,
  ⟨3481829,3769945⟩,
  ⟨3481787,3769907⟩,
  ⟨3481744,3769869⟩,
  ⟨3481702,3769830⟩,
  ⟨3481659,3769792⟩,
  ⟨3481617,3769753⟩,
  ⟨3481574,3769715⟩,
  ⟨3481532,3769677⟩,
  ⟨3481489,3769638⟩,
  ⟨3481447,3769600⟩
]

theorem screenA353500Block12992_13024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12992 screenA353500Boundary13024 screenA353500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12992 screenA353500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13024_13056 : List CellEndpoint := [
  ⟨3481405,3769562⟩,
  ⟨3481362,3769523⟩,
  ⟨3481320,3769485⟩,
  ⟨3481277,3769447⟩,
  ⟨3481235,3769408⟩,
  ⟨3481192,3769370⟩,
  ⟨3481150,3769332⟩,
  ⟨3481108,3769294⟩,
  ⟨3481065,3769255⟩,
  ⟨3481023,3769217⟩,
  ⟨3480980,3769179⟩,
  ⟨3480938,3769140⟩,
  ⟨3480896,3769102⟩,
  ⟨3480853,3769064⟩,
  ⟨3480811,3769025⟩,
  ⟨3480768,3768987⟩,
  ⟨3480726,3768949⟩,
  ⟨3480684,3768911⟩,
  ⟨3480641,3768872⟩,
  ⟨3480599,3768834⟩,
  ⟨3480556,3768796⟩,
  ⟨3480514,3768757⟩,
  ⟨3480472,3768719⟩,
  ⟨3480429,3768681⟩,
  ⟨3480387,3768643⟩,
  ⟨3480345,3768604⟩,
  ⟨3480302,3768566⟩,
  ⟨3480260,3768528⟩,
  ⟨3480218,3768490⟩,
  ⟨3480175,3768451⟩,
  ⟨3480133,3768413⟩,
  ⟨3480090,3768375⟩
]

theorem screenA353500Block13024_13056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13024 screenA353500Boundary13056 screenA353500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13024 screenA353500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13056_13088 : List CellEndpoint := [
  ⟨3480048,3768337⟩,
  ⟨3480006,3768298⟩,
  ⟨3479963,3768260⟩,
  ⟨3479921,3768222⟩,
  ⟨3479879,3768184⟩,
  ⟨3479836,3768145⟩,
  ⟨3479794,3768107⟩,
  ⟨3479752,3768069⟩,
  ⟨3479709,3768031⟩,
  ⟨3479667,3767992⟩,
  ⟨3479625,3767954⟩,
  ⟨3479583,3767916⟩,
  ⟨3479540,3767878⟩,
  ⟨3479498,3767840⟩,
  ⟨3479456,3767801⟩,
  ⟨3479413,3767763⟩,
  ⟨3479371,3767725⟩,
  ⟨3479329,3767687⟩,
  ⟨3479286,3767649⟩,
  ⟨3479244,3767610⟩,
  ⟨3479202,3767572⟩,
  ⟨3479159,3767534⟩,
  ⟨3479117,3767496⟩,
  ⟨3479075,3767458⟩,
  ⟨3479033,3767419⟩,
  ⟨3478990,3767381⟩,
  ⟨3478948,3767343⟩,
  ⟨3478906,3767305⟩,
  ⟨3478863,3767267⟩,
  ⟨3478821,3767229⟩,
  ⟨3478779,3767190⟩,
  ⟨3478737,3767152⟩
]

theorem screenA353500Block13056_13088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13056 screenA353500Boundary13088 screenA353500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13056 screenA353500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13088_13120 : List CellEndpoint := [
  ⟨3478694,3767114⟩,
  ⟨3478652,3767076⟩,
  ⟨3478610,3767038⟩,
  ⟨3478568,3767000⟩,
  ⟨3478525,3766961⟩,
  ⟨3478483,3766923⟩,
  ⟨3478441,3766885⟩,
  ⟨3478399,3766847⟩,
  ⟨3478356,3766809⟩,
  ⟨3478314,3766771⟩,
  ⟨3478272,3766733⟩,
  ⟨3478230,3766694⟩,
  ⟨3478187,3766656⟩,
  ⟨3478145,3766618⟩,
  ⟨3478103,3766580⟩,
  ⟨3478061,3766542⟩,
  ⟨3478018,3766504⟩,
  ⟨3477976,3766466⟩,
  ⟨3477934,3766427⟩,
  ⟨3477892,3766389⟩,
  ⟨3477850,3766351⟩,
  ⟨3477807,3766313⟩,
  ⟨3477765,3766275⟩,
  ⟨3477723,3766237⟩,
  ⟨3477681,3766199⟩,
  ⟨3477639,3766161⟩,
  ⟨3477596,3766123⟩,
  ⟨3477554,3766085⟩,
  ⟨3477512,3766046⟩,
  ⟨3477470,3766008⟩,
  ⟨3477428,3765970⟩,
  ⟨3477385,3765932⟩
]

theorem screenA353500Block13088_13120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13088 screenA353500Boundary13120 screenA353500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13088 screenA353500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13120_13152 : List CellEndpoint := [
  ⟨3477343,3765894⟩,
  ⟨3477301,3765856⟩,
  ⟨3477259,3765818⟩,
  ⟨3477217,3765780⟩,
  ⟨3477174,3765742⟩,
  ⟨3477132,3765704⟩,
  ⟨3477090,3765666⟩,
  ⟨3477048,3765628⟩,
  ⟨3477006,3765590⟩,
  ⟨3476964,3765551⟩,
  ⟨3476921,3765513⟩,
  ⟨3476879,3765475⟩,
  ⟨3476837,3765437⟩,
  ⟨3476795,3765399⟩,
  ⟨3476753,3765361⟩,
  ⟨3476711,3765323⟩,
  ⟨3476669,3765285⟩,
  ⟨3476626,3765247⟩,
  ⟨3476584,3765209⟩,
  ⟨3476542,3765171⟩,
  ⟨3476500,3765133⟩,
  ⟨3476458,3765095⟩,
  ⟨3476416,3765057⟩,
  ⟨3476374,3765019⟩,
  ⟨3476332,3764981⟩,
  ⟨3476289,3764943⟩,
  ⟨3476247,3764905⟩,
  ⟨3476205,3764867⟩,
  ⟨3476163,3764829⟩,
  ⟨3476121,3764791⟩,
  ⟨3476079,3764753⟩,
  ⟨3476037,3764715⟩
]

theorem screenA353500Block13120_13152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13120 screenA353500Boundary13152 screenA353500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13120 screenA353500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13152_13184 : List CellEndpoint := [
  ⟨3475995,3764677⟩,
  ⟨3475953,3764639⟩,
  ⟨3475910,3764601⟩,
  ⟨3475868,3764563⟩,
  ⟨3475826,3764525⟩,
  ⟨3475784,3764487⟩,
  ⟨3475742,3764449⟩,
  ⟨3475700,3764411⟩,
  ⟨3475658,3764373⟩,
  ⟨3475616,3764335⟩,
  ⟨3475574,3764297⟩,
  ⟨3475532,3764259⟩,
  ⟨3475490,3764221⟩,
  ⟨3475447,3764183⟩,
  ⟨3475405,3764145⟩,
  ⟨3475363,3764107⟩,
  ⟨3475321,3764069⟩,
  ⟨3475279,3764031⟩,
  ⟨3475237,3763993⟩,
  ⟨3475195,3763955⟩,
  ⟨3475153,3763917⟩,
  ⟨3475111,3763879⟩,
  ⟨3475069,3763841⟩,
  ⟨3475027,3763803⟩,
  ⟨3474985,3763766⟩,
  ⟨3474943,3763728⟩,
  ⟨3474901,3763690⟩,
  ⟨3474859,3763652⟩,
  ⟨3474817,3763614⟩,
  ⟨3474775,3763576⟩,
  ⟨3474733,3763538⟩,
  ⟨3474691,3763500⟩
]

theorem screenA353500Block13152_13184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13152 screenA353500Boundary13184 screenA353500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13152 screenA353500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13184_13216 : List CellEndpoint := [
  ⟨3474649,3763462⟩,
  ⟨3474607,3763424⟩,
  ⟨3474565,3763386⟩,
  ⟨3474522,3763348⟩,
  ⟨3474480,3763310⟩,
  ⟨3474438,3763273⟩,
  ⟨3474396,3763235⟩,
  ⟨3474354,3763197⟩,
  ⟨3474312,3763159⟩,
  ⟨3474270,3763121⟩,
  ⟨3474228,3763083⟩,
  ⟨3474186,3763045⟩,
  ⟨3474144,3763007⟩,
  ⟨3474102,3762969⟩,
  ⟨3474060,3762931⟩,
  ⟨3474018,3762894⟩,
  ⟨3473976,3762856⟩,
  ⟨3473934,3762818⟩,
  ⟨3473893,3762780⟩,
  ⟨3473851,3762742⟩,
  ⟨3473809,3762704⟩,
  ⟨3473767,3762666⟩,
  ⟨3473725,3762628⟩,
  ⟨3473683,3762591⟩,
  ⟨3473641,3762553⟩,
  ⟨3473599,3762515⟩,
  ⟨3473557,3762477⟩,
  ⟨3473515,3762439⟩,
  ⟨3473473,3762401⟩,
  ⟨3473431,3762364⟩,
  ⟨3473389,3762326⟩,
  ⟨3473347,3762288⟩
]

theorem screenA353500Block13184_13216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13184 screenA353500Boundary13216 screenA353500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13184 screenA353500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13216_13248 : List CellEndpoint := [
  ⟨3473305,3762250⟩,
  ⟨3473263,3762212⟩,
  ⟨3473221,3762174⟩,
  ⟨3473179,3762136⟩,
  ⟨3473137,3762099⟩,
  ⟨3473095,3762061⟩,
  ⟨3473053,3762023⟩,
  ⟨3473011,3761985⟩,
  ⟨3472970,3761947⟩,
  ⟨3472928,3761910⟩,
  ⟨3472886,3761872⟩,
  ⟨3472844,3761834⟩,
  ⟨3472802,3761796⟩,
  ⟨3472760,3761758⟩,
  ⟨3472718,3761720⟩,
  ⟨3472676,3761683⟩,
  ⟨3472634,3761645⟩,
  ⟨3472592,3761607⟩,
  ⟨3472550,3761569⟩,
  ⟨3472508,3761532⟩,
  ⟨3472467,3761494⟩,
  ⟨3472425,3761456⟩,
  ⟨3472383,3761418⟩,
  ⟨3472341,3761380⟩,
  ⟨3472299,3761343⟩,
  ⟨3472257,3761305⟩,
  ⟨3472215,3761267⟩,
  ⟨3472173,3761229⟩,
  ⟨3472131,3761192⟩,
  ⟨3472090,3761154⟩,
  ⟨3472048,3761116⟩,
  ⟨3472006,3761078⟩
]

theorem screenA353500Block13216_13248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13216 screenA353500Boundary13248 screenA353500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13216 screenA353500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13248_13280 : List CellEndpoint := [
  ⟨3471964,3761040⟩,
  ⟨3471922,3761003⟩,
  ⟨3471880,3760965⟩,
  ⟨3471838,3760927⟩,
  ⟨3471797,3760889⟩,
  ⟨3471755,3760852⟩,
  ⟨3471713,3760814⟩,
  ⟨3471671,3760776⟩,
  ⟨3471629,3760738⟩,
  ⟨3471587,3760701⟩,
  ⟨3471545,3760663⟩,
  ⟨3471504,3760625⟩,
  ⟨3471462,3760588⟩,
  ⟨3471420,3760550⟩,
  ⟨3471378,3760512⟩,
  ⟨3471336,3760474⟩,
  ⟨3471294,3760437⟩,
  ⟨3471253,3760399⟩,
  ⟨3471211,3760361⟩,
  ⟨3471169,3760324⟩,
  ⟨3471127,3760286⟩,
  ⟨3471085,3760248⟩,
  ⟨3471044,3760210⟩,
  ⟨3471002,3760173⟩,
  ⟨3470960,3760135⟩,
  ⟨3470918,3760097⟩,
  ⟨3470876,3760060⟩,
  ⟨3470834,3760022⟩,
  ⟨3470793,3759984⟩,
  ⟨3470751,3759947⟩,
  ⟨3470709,3759909⟩,
  ⟨3470667,3759871⟩
]

theorem screenA353500Block13248_13280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13248 screenA353500Boundary13280 screenA353500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13248 screenA353500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13280_13312 : List CellEndpoint := [
  ⟨3470625,3759834⟩,
  ⟨3470584,3759796⟩,
  ⟨3470542,3759758⟩,
  ⟨3470500,3759720⟩,
  ⟨3470458,3759683⟩,
  ⟨3470417,3759645⟩,
  ⟨3470375,3759607⟩,
  ⟨3470333,3759570⟩,
  ⟨3470291,3759532⟩,
  ⟨3470249,3759495⟩,
  ⟨3470208,3759457⟩,
  ⟨3470166,3759419⟩,
  ⟨3470124,3759382⟩,
  ⟨3470082,3759344⟩,
  ⟨3470041,3759306⟩,
  ⟨3469999,3759269⟩,
  ⟨3469957,3759231⟩,
  ⟨3469915,3759193⟩,
  ⟨3469874,3759156⟩,
  ⟨3469832,3759118⟩,
  ⟨3469790,3759080⟩,
  ⟨3469748,3759043⟩,
  ⟨3469707,3759005⟩,
  ⟨3469665,3758968⟩,
  ⟨3469623,3758930⟩,
  ⟨3469581,3758892⟩,
  ⟨3469540,3758855⟩,
  ⟨3469498,3758817⟩,
  ⟨3469456,3758780⟩,
  ⟨3469415,3758742⟩,
  ⟨3469373,3758704⟩,
  ⟨3469331,3758667⟩
]

theorem screenA353500Block13280_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13280 screenA353500Boundary13312 screenA353500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13280 screenA353500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12800_12864 : List CellEndpoint := screenA353500Rows12800_12832++screenA353500Rows12832_12864
theorem screenA353500Block12800_12864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12800 screenA353500Boundary12864 screenA353500Rows12800_12864 :=
  screenA353500Block12800_12832.append screenA353500Block12832_12864

def screenA353500Rows12864_12928 : List CellEndpoint := screenA353500Rows12864_12896++screenA353500Rows12896_12928
theorem screenA353500Block12864_12928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12864 screenA353500Boundary12928 screenA353500Rows12864_12928 :=
  screenA353500Block12864_12896.append screenA353500Block12896_12928

def screenA353500Rows12800_12928 : List CellEndpoint := screenA353500Rows12800_12864++screenA353500Rows12864_12928
theorem screenA353500Block12800_12928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12800 screenA353500Boundary12928 screenA353500Rows12800_12928 :=
  screenA353500Block12800_12864.append screenA353500Block12864_12928

def screenA353500Rows12928_12992 : List CellEndpoint := screenA353500Rows12928_12960++screenA353500Rows12960_12992
theorem screenA353500Block12928_12992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12928 screenA353500Boundary12992 screenA353500Rows12928_12992 :=
  screenA353500Block12928_12960.append screenA353500Block12960_12992

def screenA353500Rows12992_13056 : List CellEndpoint := screenA353500Rows12992_13024++screenA353500Rows13024_13056
theorem screenA353500Block12992_13056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12992 screenA353500Boundary13056 screenA353500Rows12992_13056 :=
  screenA353500Block12992_13024.append screenA353500Block13024_13056

def screenA353500Rows12928_13056 : List CellEndpoint := screenA353500Rows12928_12992++screenA353500Rows12992_13056
theorem screenA353500Block12928_13056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12928 screenA353500Boundary13056 screenA353500Rows12928_13056 :=
  screenA353500Block12928_12992.append screenA353500Block12992_13056

def screenA353500Rows12800_13056 : List CellEndpoint := screenA353500Rows12800_12928++screenA353500Rows12928_13056
theorem screenA353500Block12800_13056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12800 screenA353500Boundary13056 screenA353500Rows12800_13056 :=
  screenA353500Block12800_12928.append screenA353500Block12928_13056

def screenA353500Rows13056_13120 : List CellEndpoint := screenA353500Rows13056_13088++screenA353500Rows13088_13120
theorem screenA353500Block13056_13120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13056 screenA353500Boundary13120 screenA353500Rows13056_13120 :=
  screenA353500Block13056_13088.append screenA353500Block13088_13120

def screenA353500Rows13120_13184 : List CellEndpoint := screenA353500Rows13120_13152++screenA353500Rows13152_13184
theorem screenA353500Block13120_13184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13120 screenA353500Boundary13184 screenA353500Rows13120_13184 :=
  screenA353500Block13120_13152.append screenA353500Block13152_13184

def screenA353500Rows13056_13184 : List CellEndpoint := screenA353500Rows13056_13120++screenA353500Rows13120_13184
theorem screenA353500Block13056_13184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13056 screenA353500Boundary13184 screenA353500Rows13056_13184 :=
  screenA353500Block13056_13120.append screenA353500Block13120_13184

def screenA353500Rows13184_13248 : List CellEndpoint := screenA353500Rows13184_13216++screenA353500Rows13216_13248
theorem screenA353500Block13184_13248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13184 screenA353500Boundary13248 screenA353500Rows13184_13248 :=
  screenA353500Block13184_13216.append screenA353500Block13216_13248

def screenA353500Rows13248_13312 : List CellEndpoint := screenA353500Rows13248_13280++screenA353500Rows13280_13312
theorem screenA353500Block13248_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13248 screenA353500Boundary13312 screenA353500Rows13248_13312 :=
  screenA353500Block13248_13280.append screenA353500Block13280_13312

def screenA353500Rows13184_13312 : List CellEndpoint := screenA353500Rows13184_13248++screenA353500Rows13248_13312
theorem screenA353500Block13184_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13184 screenA353500Boundary13312 screenA353500Rows13184_13312 :=
  screenA353500Block13184_13248.append screenA353500Block13248_13312

def screenA353500Rows13056_13312 : List CellEndpoint := screenA353500Rows13056_13184++screenA353500Rows13184_13312
theorem screenA353500Block13056_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13056 screenA353500Boundary13312 screenA353500Rows13056_13312 :=
  screenA353500Block13056_13184.append screenA353500Block13184_13312

def screenA353500Rows12800_13312 : List CellEndpoint := screenA353500Rows12800_13056++screenA353500Rows13056_13312
theorem screenA353500Block12800_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12800 screenA353500Boundary13312 screenA353500Rows12800_13312 :=
  screenA353500Block12800_13056.append screenA353500Block13056_13312

end V8.RealModel.ScreenGrid
