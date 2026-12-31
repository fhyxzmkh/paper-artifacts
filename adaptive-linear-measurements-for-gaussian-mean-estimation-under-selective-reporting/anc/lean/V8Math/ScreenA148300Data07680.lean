import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows07680_07712 : List CellEndpoint := [
  ⟨3524375,3806577⟩,
  ⟨3524306,3806512⟩,
  ⟨3524236,3806448⟩,
  ⟨3524166,3806383⟩,
  ⟨3524097,3806319⟩,
  ⟨3524027,3806254⟩,
  ⟨3523957,3806190⟩,
  ⟨3523888,3806126⟩,
  ⟨3523818,3806061⟩,
  ⟨3523749,3805997⟩,
  ⟨3523679,3805933⟩,
  ⟨3523609,3805868⟩,
  ⟨3523540,3805804⟩,
  ⟨3523470,3805740⟩,
  ⟨3523401,3805675⟩,
  ⟨3523331,3805611⟩,
  ⟨3523262,3805547⟩,
  ⟨3523192,3805482⟩,
  ⟨3523123,3805418⟩,
  ⟨3523053,3805354⟩,
  ⟨3522983,3805289⟩,
  ⟨3522914,3805225⟩,
  ⟨3522844,3805161⟩,
  ⟨3522775,3805096⟩,
  ⟨3522706,3805032⟩,
  ⟨3522636,3804968⟩,
  ⟨3522567,3804904⟩,
  ⟨3522497,3804839⟩,
  ⟨3522428,3804775⟩,
  ⟨3522358,3804711⟩,
  ⟨3522289,3804647⟩,
  ⟨3522219,3804583⟩
]

theorem screenA148300Block07680_07712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07680 screenA148300Boundary07712 screenA148300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7680 screenA148300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07712_07744 : List CellEndpoint := [
  ⟨3522150,3804518⟩,
  ⟨3522080,3804454⟩,
  ⟨3522011,3804390⟩,
  ⟨3521942,3804326⟩,
  ⟨3521872,3804262⟩,
  ⟨3521803,3804198⟩,
  ⟨3521733,3804133⟩,
  ⟨3521664,3804069⟩,
  ⟨3521595,3804005⟩,
  ⟨3521525,3803941⟩,
  ⟨3521456,3803877⟩,
  ⟨3521387,3803813⟩,
  ⟨3521317,3803749⟩,
  ⟨3521248,3803684⟩,
  ⟨3521179,3803620⟩,
  ⟨3521109,3803556⟩,
  ⟨3521040,3803492⟩,
  ⟨3520971,3803428⟩,
  ⟨3520902,3803364⟩,
  ⟨3520832,3803300⟩,
  ⟨3520763,3803236⟩,
  ⟨3520694,3803172⟩,
  ⟨3520624,3803108⟩,
  ⟨3520555,3803044⟩,
  ⟨3520486,3802980⟩,
  ⟨3520417,3802916⟩,
  ⟨3520347,3802852⟩,
  ⟨3520278,3802788⟩,
  ⟨3520209,3802724⟩,
  ⟨3520140,3802660⟩,
  ⟨3520071,3802596⟩,
  ⟨3520001,3802532⟩
]

theorem screenA148300Block07712_07744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07712 screenA148300Boundary07744 screenA148300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7712 screenA148300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07744_07776 : List CellEndpoint := [
  ⟨3519932,3802468⟩,
  ⟨3519863,3802404⟩,
  ⟨3519794,3802340⟩,
  ⟨3519725,3802276⟩,
  ⟨3519656,3802212⟩,
  ⟨3519586,3802148⟩,
  ⟨3519517,3802084⟩,
  ⟨3519448,3802020⟩,
  ⟨3519379,3801956⟩,
  ⟨3519310,3801892⟩,
  ⟨3519241,3801829⟩,
  ⟨3519172,3801765⟩,
  ⟨3519103,3801701⟩,
  ⟨3519033,3801637⟩,
  ⟨3518964,3801573⟩,
  ⟨3518895,3801509⟩,
  ⟨3518826,3801445⟩,
  ⟨3518757,3801381⟩,
  ⟨3518688,3801318⟩,
  ⟨3518619,3801254⟩,
  ⟨3518550,3801190⟩,
  ⟨3518481,3801126⟩,
  ⟨3518412,3801062⟩,
  ⟨3518343,3800999⟩,
  ⟨3518274,3800935⟩,
  ⟨3518205,3800871⟩,
  ⟨3518136,3800807⟩,
  ⟨3518067,3800743⟩,
  ⟨3517998,3800680⟩,
  ⟨3517929,3800616⟩,
  ⟨3517860,3800552⟩,
  ⟨3517791,3800488⟩
]

theorem screenA148300Block07744_07776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07744 screenA148300Boundary07776 screenA148300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7744 screenA148300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07776_07808 : List CellEndpoint := [
  ⟨3517722,3800425⟩,
  ⟨3517653,3800361⟩,
  ⟨3517584,3800297⟩,
  ⟨3517515,3800234⟩,
  ⟨3517446,3800170⟩,
  ⟨3517377,3800106⟩,
  ⟨3517309,3800042⟩,
  ⟨3517240,3799979⟩,
  ⟨3517171,3799915⟩,
  ⟨3517102,3799851⟩,
  ⟨3517033,3799788⟩,
  ⟨3516964,3799724⟩,
  ⟨3516895,3799660⟩,
  ⟨3516826,3799597⟩,
  ⟨3516758,3799533⟩,
  ⟨3516689,3799470⟩,
  ⟨3516620,3799406⟩,
  ⟨3516551,3799342⟩,
  ⟨3516482,3799279⟩,
  ⟨3516413,3799215⟩,
  ⟨3516345,3799152⟩,
  ⟨3516276,3799088⟩,
  ⟨3516207,3799024⟩,
  ⟨3516138,3798961⟩,
  ⟨3516069,3798897⟩,
  ⟨3516001,3798834⟩,
  ⟨3515932,3798770⟩,
  ⟨3515863,3798707⟩,
  ⟨3515794,3798643⟩,
  ⟨3515726,3798580⟩,
  ⟨3515657,3798516⟩,
  ⟨3515588,3798452⟩
]

theorem screenA148300Block07776_07808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07776 screenA148300Boundary07808 screenA148300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7776 screenA148300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07808_07840 : List CellEndpoint := [
  ⟨3515520,3798389⟩,
  ⟨3515451,3798325⟩,
  ⟨3515382,3798262⟩,
  ⟨3515313,3798199⟩,
  ⟨3515245,3798135⟩,
  ⟨3515176,3798072⟩,
  ⟨3515107,3798008⟩,
  ⟨3515039,3797945⟩,
  ⟨3514970,3797881⟩,
  ⟨3514901,3797818⟩,
  ⟨3514833,3797754⟩,
  ⟨3514764,3797691⟩,
  ⟨3514695,3797627⟩,
  ⟨3514627,3797564⟩,
  ⟨3514558,3797501⟩,
  ⟨3514490,3797437⟩,
  ⟨3514421,3797374⟩,
  ⟨3514352,3797311⟩,
  ⟨3514284,3797247⟩,
  ⟨3514215,3797184⟩,
  ⟨3514147,3797120⟩,
  ⟨3514078,3797057⟩,
  ⟨3514010,3796994⟩,
  ⟨3513941,3796930⟩,
  ⟨3513872,3796867⟩,
  ⟨3513804,3796804⟩,
  ⟨3513735,3796740⟩,
  ⟨3513667,3796677⟩,
  ⟨3513598,3796614⟩,
  ⟨3513530,3796550⟩,
  ⟨3513461,3796487⟩,
  ⟨3513393,3796424⟩
]

theorem screenA148300Block07808_07840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07808 screenA148300Boundary07840 screenA148300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7808 screenA148300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07840_07872 : List CellEndpoint := [
  ⟨3513324,3796361⟩,
  ⟨3513256,3796297⟩,
  ⟨3513187,3796234⟩,
  ⟨3513119,3796171⟩,
  ⟨3513050,3796108⟩,
  ⟨3512982,3796044⟩,
  ⟨3512914,3795981⟩,
  ⟨3512845,3795918⟩,
  ⟨3512777,3795855⟩,
  ⟨3512708,3795791⟩,
  ⟨3512640,3795728⟩,
  ⟨3512571,3795665⟩,
  ⟨3512503,3795602⟩,
  ⟨3512435,3795539⟩,
  ⟨3512366,3795476⟩,
  ⟨3512298,3795412⟩,
  ⟨3512230,3795349⟩,
  ⟨3512161,3795286⟩,
  ⟨3512093,3795223⟩,
  ⟨3512024,3795160⟩,
  ⟨3511956,3795097⟩,
  ⟨3511888,3795034⟩,
  ⟨3511819,3794970⟩,
  ⟨3511751,3794907⟩,
  ⟨3511683,3794844⟩,
  ⟨3511614,3794781⟩,
  ⟨3511546,3794718⟩,
  ⟨3511478,3794655⟩,
  ⟨3511410,3794592⟩,
  ⟨3511341,3794529⟩,
  ⟨3511273,3794466⟩,
  ⟨3511205,3794403⟩
]

theorem screenA148300Block07840_07872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07840 screenA148300Boundary07872 screenA148300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7840 screenA148300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07872_07904 : List CellEndpoint := [
  ⟨3511137,3794340⟩,
  ⟨3511068,3794277⟩,
  ⟨3511000,3794214⟩,
  ⟨3510932,3794150⟩,
  ⟨3510864,3794087⟩,
  ⟨3510795,3794024⟩,
  ⟨3510727,3793961⟩,
  ⟨3510659,3793898⟩,
  ⟨3510591,3793835⟩,
  ⟨3510522,3793772⟩,
  ⟨3510454,3793709⟩,
  ⟨3510386,3793647⟩,
  ⟨3510318,3793584⟩,
  ⟨3510250,3793521⟩,
  ⟨3510182,3793458⟩,
  ⟨3510113,3793395⟩,
  ⟨3510045,3793332⟩,
  ⟨3509977,3793269⟩,
  ⟨3509909,3793206⟩,
  ⟨3509841,3793143⟩,
  ⟨3509773,3793080⟩,
  ⟨3509705,3793017⟩,
  ⟨3509637,3792954⟩,
  ⟨3509568,3792891⟩,
  ⟨3509500,3792829⟩,
  ⟨3509432,3792766⟩,
  ⟨3509364,3792703⟩,
  ⟨3509296,3792640⟩,
  ⟨3509228,3792577⟩,
  ⟨3509160,3792514⟩,
  ⟨3509092,3792451⟩,
  ⟨3509024,3792389⟩
]

theorem screenA148300Block07872_07904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07872 screenA148300Boundary07904 screenA148300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7872 screenA148300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07904_07936 : List CellEndpoint := [
  ⟨3508956,3792326⟩,
  ⟨3508888,3792263⟩,
  ⟨3508820,3792200⟩,
  ⟨3508752,3792137⟩,
  ⟨3508684,3792075⟩,
  ⟨3508616,3792012⟩,
  ⟨3508548,3791949⟩,
  ⟨3508480,3791886⟩,
  ⟨3508412,3791823⟩,
  ⟨3508344,3791761⟩,
  ⟨3508276,3791698⟩,
  ⟨3508208,3791635⟩,
  ⟨3508140,3791572⟩,
  ⟨3508072,3791510⟩,
  ⟨3508004,3791447⟩,
  ⟨3507936,3791384⟩,
  ⟨3507868,3791322⟩,
  ⟨3507801,3791259⟩,
  ⟨3507733,3791196⟩,
  ⟨3507665,3791133⟩,
  ⟨3507597,3791071⟩,
  ⟨3507529,3791008⟩,
  ⟨3507461,3790945⟩,
  ⟨3507393,3790883⟩,
  ⟨3507325,3790820⟩,
  ⟨3507257,3790757⟩,
  ⟨3507190,3790695⟩,
  ⟨3507122,3790632⟩,
  ⟨3507054,3790570⟩,
  ⟨3506986,3790507⟩,
  ⟨3506918,3790444⟩,
  ⟨3506850,3790382⟩
]

theorem screenA148300Block07904_07936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07904 screenA148300Boundary07936 screenA148300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7904 screenA148300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07936_07968 : List CellEndpoint := [
  ⟨3506783,3790319⟩,
  ⟨3506715,3790257⟩,
  ⟨3506647,3790194⟩,
  ⟨3506579,3790131⟩,
  ⟨3506512,3790069⟩,
  ⟨3506444,3790006⟩,
  ⟨3506376,3789944⟩,
  ⟨3506308,3789881⟩,
  ⟨3506240,3789819⟩,
  ⟨3506173,3789756⟩,
  ⟨3506105,3789694⟩,
  ⟨3506037,3789631⟩,
  ⟨3505970,3789569⟩,
  ⟨3505902,3789506⟩,
  ⟨3505834,3789443⟩,
  ⟨3505766,3789381⟩,
  ⟨3505699,3789319⟩,
  ⟨3505631,3789256⟩,
  ⟨3505563,3789194⟩,
  ⟨3505496,3789131⟩,
  ⟨3505428,3789069⟩,
  ⟨3505360,3789006⟩,
  ⟨3505293,3788944⟩,
  ⟨3505225,3788881⟩,
  ⟨3505157,3788819⟩,
  ⟨3505090,3788756⟩,
  ⟨3505022,3788694⟩,
  ⟨3504955,3788632⟩,
  ⟨3504887,3788569⟩,
  ⟨3504819,3788507⟩,
  ⟨3504752,3788444⟩,
  ⟨3504684,3788382⟩
]

theorem screenA148300Block07936_07968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07936 screenA148300Boundary07968 screenA148300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7936 screenA148300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07968_08000 : List CellEndpoint := [
  ⟨3504617,3788320⟩,
  ⟨3504549,3788257⟩,
  ⟨3504481,3788195⟩,
  ⟨3504414,3788133⟩,
  ⟨3504346,3788070⟩,
  ⟨3504279,3788008⟩,
  ⟨3504211,3787946⟩,
  ⟨3504144,3787883⟩,
  ⟨3504076,3787821⟩,
  ⟨3504009,3787759⟩,
  ⟨3503941,3787696⟩,
  ⟨3503874,3787634⟩,
  ⟨3503806,3787572⟩,
  ⟨3503739,3787509⟩,
  ⟨3503671,3787447⟩,
  ⟨3503604,3787385⟩,
  ⟨3503536,3787323⟩,
  ⟨3503469,3787260⟩,
  ⟨3503401,3787198⟩,
  ⟨3503334,3787136⟩,
  ⟨3503266,3787074⟩,
  ⟨3503199,3787011⟩,
  ⟨3503131,3786949⟩,
  ⟨3503064,3786887⟩,
  ⟨3502997,3786825⟩,
  ⟨3502929,3786762⟩,
  ⟨3502862,3786700⟩,
  ⟨3502794,3786638⟩,
  ⟨3502727,3786576⟩,
  ⟨3502660,3786514⟩,
  ⟨3502592,3786452⟩,
  ⟨3502525,3786389⟩
]

theorem screenA148300Block07968_08000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07968 screenA148300Boundary08000 screenA148300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7968 screenA148300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08000_08032 : List CellEndpoint := [
  ⟨3502458,3786327⟩,
  ⟨3502390,3786265⟩,
  ⟨3502323,3786203⟩,
  ⟨3502256,3786141⟩,
  ⟨3502188,3786079⟩,
  ⟨3502121,3786017⟩,
  ⟨3502054,3785954⟩,
  ⟨3501986,3785892⟩,
  ⟨3501919,3785830⟩,
  ⟨3501852,3785768⟩,
  ⟨3501784,3785706⟩,
  ⟨3501717,3785644⟩,
  ⟨3501650,3785582⟩,
  ⟨3501583,3785520⟩,
  ⟨3501515,3785458⟩,
  ⟨3501448,3785396⟩,
  ⟨3501381,3785334⟩,
  ⟨3501314,3785272⟩,
  ⟨3501246,3785210⟩,
  ⟨3501179,3785148⟩,
  ⟨3501112,3785086⟩,
  ⟨3501045,3785024⟩,
  ⟨3500977,3784962⟩,
  ⟨3500910,3784900⟩,
  ⟨3500843,3784838⟩,
  ⟨3500776,3784776⟩,
  ⟨3500709,3784714⟩,
  ⟨3500641,3784652⟩,
  ⟨3500574,3784590⟩,
  ⟨3500507,3784528⟩,
  ⟨3500440,3784466⟩,
  ⟨3500373,3784404⟩
]

theorem screenA148300Block08000_08032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08000 screenA148300Boundary08032 screenA148300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8000 screenA148300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08032_08064 : List CellEndpoint := [
  ⟨3500306,3784342⟩,
  ⟨3500238,3784280⟩,
  ⟨3500171,3784218⟩,
  ⟨3500104,3784156⟩,
  ⟨3500037,3784094⟩,
  ⟨3499970,3784032⟩,
  ⟨3499903,3783970⟩,
  ⟨3499836,3783908⟩,
  ⟨3499769,3783847⟩,
  ⟨3499702,3783785⟩,
  ⟨3499635,3783723⟩,
  ⟨3499568,3783661⟩,
  ⟨3499500,3783599⟩,
  ⟨3499433,3783537⟩,
  ⟨3499366,3783475⟩,
  ⟨3499299,3783414⟩,
  ⟨3499232,3783352⟩,
  ⟨3499165,3783290⟩,
  ⟨3499098,3783228⟩,
  ⟨3499031,3783166⟩,
  ⟨3498964,3783105⟩,
  ⟨3498897,3783043⟩,
  ⟨3498830,3782981⟩,
  ⟨3498763,3782919⟩,
  ⟨3498696,3782857⟩,
  ⟨3498629,3782796⟩,
  ⟨3498562,3782734⟩,
  ⟨3498495,3782672⟩,
  ⟨3498428,3782610⟩,
  ⟨3498362,3782549⟩,
  ⟨3498295,3782487⟩,
  ⟨3498228,3782425⟩
]

theorem screenA148300Block08032_08064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08032 screenA148300Boundary08064 screenA148300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8032 screenA148300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08064_08096 : List CellEndpoint := [
  ⟨3498161,3782363⟩,
  ⟨3498094,3782302⟩,
  ⟨3498027,3782240⟩,
  ⟨3497960,3782178⟩,
  ⟨3497893,3782117⟩,
  ⟨3497826,3782055⟩,
  ⟨3497759,3781993⟩,
  ⟨3497692,3781932⟩,
  ⟨3497626,3781870⟩,
  ⟨3497559,3781808⟩,
  ⟨3497492,3781747⟩,
  ⟨3497425,3781685⟩,
  ⟨3497358,3781623⟩,
  ⟨3497291,3781562⟩,
  ⟨3497224,3781500⟩,
  ⟨3497158,3781438⟩,
  ⟨3497091,3781377⟩,
  ⟨3497024,3781315⟩,
  ⟨3496957,3781254⟩,
  ⟨3496890,3781192⟩,
  ⟨3496824,3781130⟩,
  ⟨3496757,3781069⟩,
  ⟨3496690,3781007⟩,
  ⟨3496623,3780946⟩,
  ⟨3496557,3780884⟩,
  ⟨3496490,3780823⟩,
  ⟨3496423,3780761⟩,
  ⟨3496356,3780700⟩,
  ⟨3496290,3780638⟩,
  ⟨3496223,3780576⟩,
  ⟨3496156,3780515⟩,
  ⟨3496089,3780453⟩
]

theorem screenA148300Block08064_08096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08064 screenA148300Boundary08096 screenA148300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8064 screenA148300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08096_08128 : List CellEndpoint := [
  ⟨3496023,3780392⟩,
  ⟨3495956,3780330⟩,
  ⟨3495889,3780269⟩,
  ⟨3495823,3780207⟩,
  ⟨3495756,3780146⟩,
  ⟨3495689,3780084⟩,
  ⟨3495623,3780023⟩,
  ⟨3495556,3779962⟩,
  ⟨3495489,3779900⟩,
  ⟨3495423,3779839⟩,
  ⟨3495356,3779777⟩,
  ⟨3495289,3779716⟩,
  ⟨3495223,3779654⟩,
  ⟨3495156,3779593⟩,
  ⟨3495090,3779532⟩,
  ⟨3495023,3779470⟩,
  ⟨3494956,3779409⟩,
  ⟨3494890,3779347⟩,
  ⟨3494823,3779286⟩,
  ⟨3494757,3779225⟩,
  ⟨3494690,3779163⟩,
  ⟨3494623,3779102⟩,
  ⟨3494557,3779040⟩,
  ⟨3494490,3778979⟩,
  ⟨3494424,3778918⟩,
  ⟨3494357,3778856⟩,
  ⟨3494291,3778795⟩,
  ⟨3494224,3778734⟩,
  ⟨3494158,3778672⟩,
  ⟨3494091,3778611⟩,
  ⟨3494025,3778550⟩,
  ⟨3493958,3778489⟩
]

theorem screenA148300Block08096_08128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08096 screenA148300Boundary08128 screenA148300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8096 screenA148300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08128_08160 : List CellEndpoint := [
  ⟨3493892,3778427⟩,
  ⟨3493825,3778366⟩,
  ⟨3493759,3778305⟩,
  ⟨3493692,3778243⟩,
  ⟨3493626,3778182⟩,
  ⟨3493559,3778121⟩,
  ⟨3493493,3778060⟩,
  ⟨3493426,3777998⟩,
  ⟨3493360,3777937⟩,
  ⟨3493293,3777876⟩,
  ⟨3493227,3777815⟩,
  ⟨3493161,3777753⟩,
  ⟨3493094,3777692⟩,
  ⟨3493028,3777631⟩,
  ⟨3492961,3777570⟩,
  ⟨3492895,3777509⟩,
  ⟨3492829,3777447⟩,
  ⟨3492762,3777386⟩,
  ⟨3492696,3777325⟩,
  ⟨3492630,3777264⟩,
  ⟨3492563,3777203⟩,
  ⟨3492497,3777142⟩,
  ⟨3492431,3777081⟩,
  ⟨3492364,3777019⟩,
  ⟨3492298,3776958⟩,
  ⟨3492232,3776897⟩,
  ⟨3492165,3776836⟩,
  ⟨3492099,3776775⟩,
  ⟨3492033,3776714⟩,
  ⟨3491966,3776653⟩,
  ⟨3491900,3776592⟩,
  ⟨3491834,3776531⟩
]

theorem screenA148300Block08128_08160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08128 screenA148300Boundary08160 screenA148300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8128 screenA148300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08160_08192 : List CellEndpoint := [
  ⟨3491767,3776469⟩,
  ⟨3491701,3776408⟩,
  ⟨3491635,3776347⟩,
  ⟨3491569,3776286⟩,
  ⟨3491502,3776225⟩,
  ⟨3491436,3776164⟩,
  ⟨3491370,3776103⟩,
  ⟨3491304,3776042⟩,
  ⟨3491237,3775981⟩,
  ⟨3491171,3775920⟩,
  ⟨3491105,3775859⟩,
  ⟨3491039,3775798⟩,
  ⟨3490973,3775737⟩,
  ⟨3490906,3775676⟩,
  ⟨3490840,3775615⟩,
  ⟨3490774,3775554⟩,
  ⟨3490708,3775493⟩,
  ⟨3490642,3775432⟩,
  ⟨3490576,3775371⟩,
  ⟨3490509,3775310⟩,
  ⟨3490443,3775249⟩,
  ⟨3490377,3775188⟩,
  ⟨3490311,3775127⟩,
  ⟨3490245,3775066⟩,
  ⟨3490179,3775005⟩,
  ⟨3490113,3774945⟩,
  ⟨3490046,3774884⟩,
  ⟨3489980,3774823⟩,
  ⟨3489914,3774762⟩,
  ⟨3489848,3774701⟩,
  ⟨3489782,3774640⟩,
  ⟨3489716,3774579⟩
]

theorem screenA148300Block08160_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08160 screenA148300Boundary08192 screenA148300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8160 screenA148300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07680_07744 : List CellEndpoint := screenA148300Rows07680_07712++screenA148300Rows07712_07744
theorem screenA148300Block07680_07744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07680 screenA148300Boundary07744 screenA148300Rows07680_07744 :=
  screenA148300Block07680_07712.append screenA148300Block07712_07744

def screenA148300Rows07744_07808 : List CellEndpoint := screenA148300Rows07744_07776++screenA148300Rows07776_07808
theorem screenA148300Block07744_07808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07744 screenA148300Boundary07808 screenA148300Rows07744_07808 :=
  screenA148300Block07744_07776.append screenA148300Block07776_07808

def screenA148300Rows07680_07808 : List CellEndpoint := screenA148300Rows07680_07744++screenA148300Rows07744_07808
theorem screenA148300Block07680_07808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07680 screenA148300Boundary07808 screenA148300Rows07680_07808 :=
  screenA148300Block07680_07744.append screenA148300Block07744_07808

def screenA148300Rows07808_07872 : List CellEndpoint := screenA148300Rows07808_07840++screenA148300Rows07840_07872
theorem screenA148300Block07808_07872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07808 screenA148300Boundary07872 screenA148300Rows07808_07872 :=
  screenA148300Block07808_07840.append screenA148300Block07840_07872

def screenA148300Rows07872_07936 : List CellEndpoint := screenA148300Rows07872_07904++screenA148300Rows07904_07936
theorem screenA148300Block07872_07936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07872 screenA148300Boundary07936 screenA148300Rows07872_07936 :=
  screenA148300Block07872_07904.append screenA148300Block07904_07936

def screenA148300Rows07808_07936 : List CellEndpoint := screenA148300Rows07808_07872++screenA148300Rows07872_07936
theorem screenA148300Block07808_07936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07808 screenA148300Boundary07936 screenA148300Rows07808_07936 :=
  screenA148300Block07808_07872.append screenA148300Block07872_07936

def screenA148300Rows07680_07936 : List CellEndpoint := screenA148300Rows07680_07808++screenA148300Rows07808_07936
theorem screenA148300Block07680_07936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07680 screenA148300Boundary07936 screenA148300Rows07680_07936 :=
  screenA148300Block07680_07808.append screenA148300Block07808_07936

def screenA148300Rows07936_08000 : List CellEndpoint := screenA148300Rows07936_07968++screenA148300Rows07968_08000
theorem screenA148300Block07936_08000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07936 screenA148300Boundary08000 screenA148300Rows07936_08000 :=
  screenA148300Block07936_07968.append screenA148300Block07968_08000

def screenA148300Rows08000_08064 : List CellEndpoint := screenA148300Rows08000_08032++screenA148300Rows08032_08064
theorem screenA148300Block08000_08064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08000 screenA148300Boundary08064 screenA148300Rows08000_08064 :=
  screenA148300Block08000_08032.append screenA148300Block08032_08064

def screenA148300Rows07936_08064 : List CellEndpoint := screenA148300Rows07936_08000++screenA148300Rows08000_08064
theorem screenA148300Block07936_08064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07936 screenA148300Boundary08064 screenA148300Rows07936_08064 :=
  screenA148300Block07936_08000.append screenA148300Block08000_08064

def screenA148300Rows08064_08128 : List CellEndpoint := screenA148300Rows08064_08096++screenA148300Rows08096_08128
theorem screenA148300Block08064_08128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08064 screenA148300Boundary08128 screenA148300Rows08064_08128 :=
  screenA148300Block08064_08096.append screenA148300Block08096_08128

def screenA148300Rows08128_08192 : List CellEndpoint := screenA148300Rows08128_08160++screenA148300Rows08160_08192
theorem screenA148300Block08128_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08128 screenA148300Boundary08192 screenA148300Rows08128_08192 :=
  screenA148300Block08128_08160.append screenA148300Block08160_08192

def screenA148300Rows08064_08192 : List CellEndpoint := screenA148300Rows08064_08128++screenA148300Rows08128_08192
theorem screenA148300Block08064_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08064 screenA148300Boundary08192 screenA148300Rows08064_08192 :=
  screenA148300Block08064_08128.append screenA148300Block08128_08192

def screenA148300Rows07936_08192 : List CellEndpoint := screenA148300Rows07936_08064++screenA148300Rows08064_08192
theorem screenA148300Block07936_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07936 screenA148300Boundary08192 screenA148300Rows07936_08192 :=
  screenA148300Block07936_08064.append screenA148300Block08064_08192

def screenA148300Rows07680_08192 : List CellEndpoint := screenA148300Rows07680_07936++screenA148300Rows07936_08192
theorem screenA148300Block07680_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07680 screenA148300Boundary08192 screenA148300Rows07680_08192 :=
  screenA148300Block07680_07936.append screenA148300Block07936_08192

end V8.RealModel.ScreenGrid
