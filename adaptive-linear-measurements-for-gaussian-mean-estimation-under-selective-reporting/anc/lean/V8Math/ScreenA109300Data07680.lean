import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows07680_07712 : List CellEndpoint := [
  ⟨3435291,3723385⟩,
  ⟨3435219,3723319⟩,
  ⟨3435148,3723254⟩,
  ⟨3435077,3723188⟩,
  ⟨3435006,3723122⟩,
  ⟨3434935,3723057⟩,
  ⟨3434864,3722991⟩,
  ⟨3434792,3722925⟩,
  ⟨3434721,3722860⟩,
  ⟨3434650,3722794⟩,
  ⟨3434579,3722728⟩,
  ⟨3434508,3722663⟩,
  ⟨3434437,3722597⟩,
  ⟨3434366,3722531⟩,
  ⟨3434295,3722466⟩,
  ⟨3434224,3722400⟩,
  ⟨3434153,3722335⟩,
  ⟨3434081,3722269⟩,
  ⟨3434010,3722203⟩,
  ⟨3433939,3722138⟩,
  ⟨3433868,3722072⟩,
  ⟨3433797,3722007⟩,
  ⟨3433726,3721941⟩,
  ⟨3433655,3721876⟩,
  ⟨3433584,3721810⟩,
  ⟨3433513,3721744⟩,
  ⟨3433442,3721679⟩,
  ⟨3433371,3721613⟩,
  ⟨3433300,3721548⟩,
  ⟨3433229,3721482⟩,
  ⟨3433158,3721417⟩,
  ⟨3433087,3721351⟩
]

theorem screenA109300Block07680_07712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07680 screenA109300Boundary07712 screenA109300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7680 screenA109300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07712_07744 : List CellEndpoint := [
  ⟨3433016,3721286⟩,
  ⟨3432945,3721220⟩,
  ⟨3432875,3721155⟩,
  ⟨3432804,3721089⟩,
  ⟨3432733,3721024⟩,
  ⟨3432662,3720959⟩,
  ⟨3432591,3720893⟩,
  ⟨3432520,3720828⟩,
  ⟨3432449,3720762⟩,
  ⟨3432378,3720697⟩,
  ⟨3432307,3720631⟩,
  ⟨3432237,3720566⟩,
  ⟨3432166,3720501⟩,
  ⟨3432095,3720435⟩,
  ⟨3432024,3720370⟩,
  ⟨3431953,3720305⟩,
  ⟨3431882,3720239⟩,
  ⟨3431812,3720174⟩,
  ⟨3431741,3720108⟩,
  ⟨3431670,3720043⟩,
  ⟨3431599,3719978⟩,
  ⟨3431528,3719912⟩,
  ⟨3431458,3719847⟩,
  ⟨3431387,3719782⟩,
  ⟨3431316,3719717⟩,
  ⟨3431245,3719651⟩,
  ⟨3431174,3719586⟩,
  ⟨3431104,3719521⟩,
  ⟨3431033,3719455⟩,
  ⟨3430962,3719390⟩,
  ⟨3430892,3719325⟩,
  ⟨3430821,3719260⟩
]

theorem screenA109300Block07712_07744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07712 screenA109300Boundary07744 screenA109300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7712 screenA109300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07744_07776 : List CellEndpoint := [
  ⟨3430750,3719194⟩,
  ⟨3430679,3719129⟩,
  ⟨3430609,3719064⟩,
  ⟨3430538,3718999⟩,
  ⟨3430467,3718933⟩,
  ⟨3430397,3718868⟩,
  ⟨3430326,3718803⟩,
  ⟨3430255,3718738⟩,
  ⟨3430185,3718673⟩,
  ⟨3430114,3718608⟩,
  ⟨3430043,3718542⟩,
  ⟨3429973,3718477⟩,
  ⟨3429902,3718412⟩,
  ⟨3429831,3718347⟩,
  ⟨3429761,3718282⟩,
  ⟨3429690,3718217⟩,
  ⟨3429620,3718151⟩,
  ⟨3429549,3718086⟩,
  ⟨3429478,3718021⟩,
  ⟨3429408,3717956⟩,
  ⟨3429337,3717891⟩,
  ⟨3429267,3717826⟩,
  ⟨3429196,3717761⟩,
  ⟨3429126,3717696⟩,
  ⟨3429055,3717631⟩,
  ⟨3428984,3717566⟩,
  ⟨3428914,3717501⟩,
  ⟨3428843,3717436⟩,
  ⟨3428773,3717371⟩,
  ⟨3428702,3717306⟩,
  ⟨3428632,3717241⟩,
  ⟨3428561,3717175⟩
]

theorem screenA109300Block07744_07776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07744 screenA109300Boundary07776 screenA109300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7744 screenA109300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07776_07808 : List CellEndpoint := [
  ⟨3428491,3717110⟩,
  ⟨3428421,3717045⟩,
  ⟨3428350,3716980⟩,
  ⟨3428280,3716916⟩,
  ⟨3428209,3716851⟩,
  ⟨3428139,3716786⟩,
  ⟨3428068,3716721⟩,
  ⟨3427998,3716656⟩,
  ⟨3427927,3716591⟩,
  ⟨3427857,3716526⟩,
  ⟨3427787,3716461⟩,
  ⟨3427716,3716396⟩,
  ⟨3427646,3716331⟩,
  ⟨3427575,3716266⟩,
  ⟨3427505,3716201⟩,
  ⟨3427435,3716136⟩,
  ⟨3427364,3716071⟩,
  ⟨3427294,3716006⟩,
  ⟨3427224,3715942⟩,
  ⟨3427153,3715877⟩,
  ⟨3427083,3715812⟩,
  ⟨3427013,3715747⟩,
  ⟨3426942,3715682⟩,
  ⟨3426872,3715617⟩,
  ⟨3426802,3715552⟩,
  ⟨3426732,3715488⟩,
  ⟨3426661,3715423⟩,
  ⟨3426591,3715358⟩,
  ⟨3426521,3715293⟩,
  ⟨3426450,3715228⟩,
  ⟨3426380,3715164⟩,
  ⟨3426310,3715099⟩
]

theorem screenA109300Block07776_07808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07776 screenA109300Boundary07808 screenA109300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7776 screenA109300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07808_07840 : List CellEndpoint := [
  ⟨3426240,3715034⟩,
  ⟨3426170,3714969⟩,
  ⟨3426099,3714905⟩,
  ⟨3426029,3714840⟩,
  ⟨3425959,3714775⟩,
  ⟨3425889,3714710⟩,
  ⟨3425819,3714646⟩,
  ⟨3425748,3714581⟩,
  ⟨3425678,3714516⟩,
  ⟨3425608,3714451⟩,
  ⟨3425538,3714387⟩,
  ⟨3425468,3714322⟩,
  ⟨3425398,3714257⟩,
  ⟨3425327,3714193⟩,
  ⟨3425257,3714128⟩,
  ⟨3425187,3714063⟩,
  ⟨3425117,3713999⟩,
  ⟨3425047,3713934⟩,
  ⟨3424977,3713869⟩,
  ⟨3424907,3713805⟩,
  ⟨3424837,3713740⟩,
  ⟨3424767,3713676⟩,
  ⟨3424696,3713611⟩,
  ⟨3424626,3713546⟩,
  ⟨3424556,3713482⟩,
  ⟨3424486,3713417⟩,
  ⟨3424416,3713353⟩,
  ⟨3424346,3713288⟩,
  ⟨3424276,3713223⟩,
  ⟨3424206,3713159⟩,
  ⟨3424136,3713094⟩,
  ⟨3424066,3713030⟩
]

theorem screenA109300Block07808_07840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07808 screenA109300Boundary07840 screenA109300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7808 screenA109300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07840_07872 : List CellEndpoint := [
  ⟨3423996,3712965⟩,
  ⟨3423926,3712901⟩,
  ⟨3423856,3712836⟩,
  ⟨3423786,3712772⟩,
  ⟨3423716,3712707⟩,
  ⟨3423646,3712643⟩,
  ⟨3423576,3712578⟩,
  ⟨3423506,3712514⟩,
  ⟨3423436,3712449⟩,
  ⟨3423366,3712385⟩,
  ⟨3423297,3712320⟩,
  ⟨3423227,3712256⟩,
  ⟨3423157,3712191⟩,
  ⟨3423087,3712127⟩,
  ⟨3423017,3712062⟩,
  ⟨3422947,3711998⟩,
  ⟨3422877,3711933⟩,
  ⟨3422807,3711869⟩,
  ⟨3422737,3711805⟩,
  ⟨3422667,3711740⟩,
  ⟨3422598,3711676⟩,
  ⟨3422528,3711611⟩,
  ⟨3422458,3711547⟩,
  ⟨3422388,3711483⟩,
  ⟨3422318,3711418⟩,
  ⟨3422248,3711354⟩,
  ⟨3422179,3711290⟩,
  ⟨3422109,3711225⟩,
  ⟨3422039,3711161⟩,
  ⟨3421969,3711097⟩,
  ⟨3421899,3711032⟩,
  ⟨3421830,3710968⟩
]

theorem screenA109300Block07840_07872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07840 screenA109300Boundary07872 screenA109300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7840 screenA109300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07872_07904 : List CellEndpoint := [
  ⟨3421760,3710904⟩,
  ⟨3421690,3710839⟩,
  ⟨3421620,3710775⟩,
  ⟨3421551,3710711⟩,
  ⟨3421481,3710646⟩,
  ⟨3421411,3710582⟩,
  ⟨3421341,3710518⟩,
  ⟨3421272,3710454⟩,
  ⟨3421202,3710389⟩,
  ⟨3421132,3710325⟩,
  ⟨3421063,3710261⟩,
  ⟨3420993,3710197⟩,
  ⟨3420923,3710132⟩,
  ⟨3420853,3710068⟩,
  ⟨3420784,3710004⟩,
  ⟨3420714,3709940⟩,
  ⟨3420644,3709876⟩,
  ⟨3420575,3709811⟩,
  ⟨3420505,3709747⟩,
  ⟨3420436,3709683⟩,
  ⟨3420366,3709619⟩,
  ⟨3420296,3709555⟩,
  ⟨3420227,3709491⟩,
  ⟨3420157,3709426⟩,
  ⟨3420087,3709362⟩,
  ⟨3420018,3709298⟩,
  ⟨3419948,3709234⟩,
  ⟨3419879,3709170⟩,
  ⟨3419809,3709106⟩,
  ⟨3419740,3709042⟩,
  ⟨3419670,3708978⟩,
  ⟨3419601,3708914⟩
]

theorem screenA109300Block07872_07904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07872 screenA109300Boundary07904 screenA109300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7872 screenA109300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07904_07936 : List CellEndpoint := [
  ⟨3419531,3708849⟩,
  ⟨3419461,3708785⟩,
  ⟨3419392,3708721⟩,
  ⟨3419322,3708657⟩,
  ⟨3419253,3708593⟩,
  ⟨3419183,3708529⟩,
  ⟨3419114,3708465⟩,
  ⟨3419044,3708401⟩,
  ⟨3418975,3708337⟩,
  ⟨3418905,3708273⟩,
  ⟨3418836,3708209⟩,
  ⟨3418767,3708145⟩,
  ⟨3418697,3708081⟩,
  ⟨3418628,3708017⟩,
  ⟨3418558,3707953⟩,
  ⟨3418489,3707889⟩,
  ⟨3418419,3707825⟩,
  ⟨3418350,3707761⟩,
  ⟨3418280,3707697⟩,
  ⟨3418211,3707633⟩,
  ⟨3418142,3707569⟩,
  ⟨3418072,3707505⟩,
  ⟨3418003,3707441⟩,
  ⟨3417934,3707378⟩,
  ⟨3417864,3707314⟩,
  ⟨3417795,3707250⟩,
  ⟨3417725,3707186⟩,
  ⟨3417656,3707122⟩,
  ⟨3417587,3707058⟩,
  ⟨3417517,3706994⟩,
  ⟨3417448,3706930⟩,
  ⟨3417379,3706866⟩
]

theorem screenA109300Block07904_07936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07904 screenA109300Boundary07936 screenA109300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7904 screenA109300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07936_07968 : List CellEndpoint := [
  ⟨3417309,3706803⟩,
  ⟨3417240,3706739⟩,
  ⟨3417171,3706675⟩,
  ⟨3417102,3706611⟩,
  ⟨3417032,3706547⟩,
  ⟨3416963,3706483⟩,
  ⟨3416894,3706420⟩,
  ⟨3416825,3706356⟩,
  ⟨3416755,3706292⟩,
  ⟨3416686,3706228⟩,
  ⟨3416617,3706164⟩,
  ⟨3416548,3706101⟩,
  ⟨3416478,3706037⟩,
  ⟨3416409,3705973⟩,
  ⟨3416340,3705909⟩,
  ⟨3416271,3705846⟩,
  ⟨3416202,3705782⟩,
  ⟨3416132,3705718⟩,
  ⟨3416063,3705654⟩,
  ⟨3415994,3705591⟩,
  ⟨3415925,3705527⟩,
  ⟨3415856,3705463⟩,
  ⟨3415786,3705400⟩,
  ⟨3415717,3705336⟩,
  ⟨3415648,3705272⟩,
  ⟨3415579,3705209⟩,
  ⟨3415510,3705145⟩,
  ⟨3415441,3705081⟩,
  ⟨3415372,3705018⟩,
  ⟨3415303,3704954⟩,
  ⟨3415234,3704890⟩,
  ⟨3415164,3704827⟩
]

theorem screenA109300Block07936_07968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07936 screenA109300Boundary07968 screenA109300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7936 screenA109300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07968_08000 : List CellEndpoint := [
  ⟨3415095,3704763⟩,
  ⟨3415026,3704699⟩,
  ⟨3414957,3704636⟩,
  ⟨3414888,3704572⟩,
  ⟨3414819,3704508⟩,
  ⟨3414750,3704445⟩,
  ⟨3414681,3704381⟩,
  ⟨3414612,3704318⟩,
  ⟨3414543,3704254⟩,
  ⟨3414474,3704191⟩,
  ⟨3414405,3704127⟩,
  ⟨3414336,3704063⟩,
  ⟨3414267,3704000⟩,
  ⟨3414198,3703936⟩,
  ⟨3414129,3703873⟩,
  ⟨3414060,3703809⟩,
  ⟨3413991,3703746⟩,
  ⟨3413922,3703682⟩,
  ⟨3413853,3703619⟩,
  ⟨3413784,3703555⟩,
  ⟨3413715,3703492⟩,
  ⟨3413646,3703428⟩,
  ⟨3413577,3703365⟩,
  ⟨3413508,3703301⟩,
  ⟨3413439,3703238⟩,
  ⟨3413371,3703174⟩,
  ⟨3413302,3703111⟩,
  ⟨3413233,3703048⟩,
  ⟨3413164,3702984⟩,
  ⟨3413095,3702921⟩,
  ⟨3413026,3702857⟩,
  ⟨3412957,3702794⟩
]

theorem screenA109300Block07968_08000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07968 screenA109300Boundary08000 screenA109300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7968 screenA109300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08000_08032 : List CellEndpoint := [
  ⟨3412888,3702730⟩,
  ⟨3412820,3702667⟩,
  ⟨3412751,3702604⟩,
  ⟨3412682,3702540⟩,
  ⟨3412613,3702477⟩,
  ⟨3412544,3702414⟩,
  ⟨3412475,3702350⟩,
  ⟨3412407,3702287⟩,
  ⟨3412338,3702223⟩,
  ⟨3412269,3702160⟩,
  ⟨3412200,3702097⟩,
  ⟨3412131,3702033⟩,
  ⟨3412063,3701970⟩,
  ⟨3411994,3701907⟩,
  ⟨3411925,3701844⟩,
  ⟨3411856,3701780⟩,
  ⟨3411788,3701717⟩,
  ⟨3411719,3701654⟩,
  ⟨3411650,3701590⟩,
  ⟨3411581,3701527⟩,
  ⟨3411513,3701464⟩,
  ⟨3411444,3701401⟩,
  ⟨3411375,3701337⟩,
  ⟨3411307,3701274⟩,
  ⟨3411238,3701211⟩,
  ⟨3411169,3701148⟩,
  ⟨3411101,3701084⟩,
  ⟨3411032,3701021⟩,
  ⟨3410963,3700958⟩,
  ⟨3410895,3700895⟩,
  ⟨3410826,3700832⟩,
  ⟨3410757,3700768⟩
]

theorem screenA109300Block08000_08032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08000 screenA109300Boundary08032 screenA109300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8000 screenA109300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08032_08064 : List CellEndpoint := [
  ⟨3410689,3700705⟩,
  ⟨3410620,3700642⟩,
  ⟨3410551,3700579⟩,
  ⟨3410483,3700516⟩,
  ⟨3410414,3700452⟩,
  ⟨3410346,3700389⟩,
  ⟨3410277,3700326⟩,
  ⟨3410208,3700263⟩,
  ⟨3410140,3700200⟩,
  ⟨3410071,3700137⟩,
  ⟨3410003,3700074⟩,
  ⟨3409934,3700011⟩,
  ⟨3409866,3699947⟩,
  ⟨3409797,3699884⟩,
  ⟨3409728,3699821⟩,
  ⟨3409660,3699758⟩,
  ⟨3409591,3699695⟩,
  ⟨3409523,3699632⟩,
  ⟨3409454,3699569⟩,
  ⟨3409386,3699506⟩,
  ⟨3409317,3699443⟩,
  ⟨3409249,3699380⟩,
  ⟨3409180,3699317⟩,
  ⟨3409112,3699254⟩,
  ⟨3409043,3699191⟩,
  ⟨3408975,3699128⟩,
  ⟨3408907,3699065⟩,
  ⟨3408838,3699002⟩,
  ⟨3408770,3698939⟩,
  ⟨3408701,3698876⟩,
  ⟨3408633,3698813⟩,
  ⟨3408564,3698750⟩
]

theorem screenA109300Block08032_08064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08032 screenA109300Boundary08064 screenA109300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8032 screenA109300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08064_08096 : List CellEndpoint := [
  ⟨3408496,3698687⟩,
  ⟨3408428,3698624⟩,
  ⟨3408359,3698561⟩,
  ⟨3408291,3698498⟩,
  ⟨3408222,3698435⟩,
  ⟨3408154,3698372⟩,
  ⟨3408086,3698309⟩,
  ⟨3408017,3698246⟩,
  ⟨3407949,3698183⟩,
  ⟨3407881,3698121⟩,
  ⟨3407812,3698058⟩,
  ⟨3407744,3697995⟩,
  ⟨3407676,3697932⟩,
  ⟨3407607,3697869⟩,
  ⟨3407539,3697806⟩,
  ⟨3407471,3697743⟩,
  ⟨3407402,3697680⟩,
  ⟨3407334,3697618⟩,
  ⟨3407266,3697555⟩,
  ⟨3407197,3697492⟩,
  ⟨3407129,3697429⟩,
  ⟨3407061,3697366⟩,
  ⟨3406993,3697303⟩,
  ⟨3406924,3697241⟩,
  ⟨3406856,3697178⟩,
  ⟨3406788,3697115⟩,
  ⟨3406720,3697052⟩,
  ⟨3406651,3696989⟩,
  ⟨3406583,3696927⟩,
  ⟨3406515,3696864⟩,
  ⟨3406447,3696801⟩,
  ⟨3406379,3696738⟩
]

theorem screenA109300Block08064_08096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08064 screenA109300Boundary08096 screenA109300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8064 screenA109300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08096_08128 : List CellEndpoint := [
  ⟨3406310,3696676⟩,
  ⟨3406242,3696613⟩,
  ⟨3406174,3696550⟩,
  ⟨3406106,3696487⟩,
  ⟨3406038,3696425⟩,
  ⟨3405969,3696362⟩,
  ⟨3405901,3696299⟩,
  ⟨3405833,3696237⟩,
  ⟨3405765,3696174⟩,
  ⟨3405697,3696111⟩,
  ⟨3405629,3696049⟩,
  ⟨3405561,3695986⟩,
  ⟨3405493,3695923⟩,
  ⟨3405424,3695861⟩,
  ⟨3405356,3695798⟩,
  ⟨3405288,3695735⟩,
  ⟨3405220,3695673⟩,
  ⟨3405152,3695610⟩,
  ⟨3405084,3695547⟩,
  ⟨3405016,3695485⟩,
  ⟨3404948,3695422⟩,
  ⟨3404880,3695360⟩,
  ⟨3404812,3695297⟩,
  ⟨3404744,3695234⟩,
  ⟨3404676,3695172⟩,
  ⟨3404608,3695109⟩,
  ⟨3404540,3695047⟩,
  ⟨3404472,3694984⟩,
  ⟨3404404,3694922⟩,
  ⟨3404336,3694859⟩,
  ⟨3404268,3694796⟩,
  ⟨3404200,3694734⟩
]

theorem screenA109300Block08096_08128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08096 screenA109300Boundary08128 screenA109300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8096 screenA109300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08128_08160 : List CellEndpoint := [
  ⟨3404132,3694671⟩,
  ⟨3404064,3694609⟩,
  ⟨3403996,3694546⟩,
  ⟨3403928,3694484⟩,
  ⟨3403860,3694421⟩,
  ⟨3403792,3694359⟩,
  ⟨3403724,3694296⟩,
  ⟨3403656,3694234⟩,
  ⟨3403588,3694171⟩,
  ⟨3403520,3694109⟩,
  ⟨3403452,3694046⟩,
  ⟨3403384,3693984⟩,
  ⟨3403317,3693922⟩,
  ⟨3403249,3693859⟩,
  ⟨3403181,3693797⟩,
  ⟨3403113,3693734⟩,
  ⟨3403045,3693672⟩,
  ⟨3402977,3693609⟩,
  ⟨3402909,3693547⟩,
  ⟨3402842,3693485⟩,
  ⟨3402774,3693422⟩,
  ⟨3402706,3693360⟩,
  ⟨3402638,3693297⟩,
  ⟨3402570,3693235⟩,
  ⟨3402502,3693173⟩,
  ⟨3402435,3693110⟩,
  ⟨3402367,3693048⟩,
  ⟨3402299,3692986⟩,
  ⟨3402231,3692923⟩,
  ⟨3402163,3692861⟩,
  ⟨3402096,3692799⟩,
  ⟨3402028,3692736⟩
]

theorem screenA109300Block08128_08160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08128 screenA109300Boundary08160 screenA109300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8128 screenA109300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08160_08192 : List CellEndpoint := [
  ⟨3401960,3692674⟩,
  ⟨3401892,3692612⟩,
  ⟨3401825,3692549⟩,
  ⟨3401757,3692487⟩,
  ⟨3401689,3692425⟩,
  ⟨3401622,3692363⟩,
  ⟨3401554,3692300⟩,
  ⟨3401486,3692238⟩,
  ⟨3401418,3692176⟩,
  ⟨3401351,3692113⟩,
  ⟨3401283,3692051⟩,
  ⟨3401215,3691989⟩,
  ⟨3401148,3691927⟩,
  ⟨3401080,3691865⟩,
  ⟨3401012,3691802⟩,
  ⟨3400945,3691740⟩,
  ⟨3400877,3691678⟩,
  ⟨3400809,3691616⟩,
  ⟨3400742,3691553⟩,
  ⟨3400674,3691491⟩,
  ⟨3400606,3691429⟩,
  ⟨3400539,3691367⟩,
  ⟨3400471,3691305⟩,
  ⟨3400404,3691243⟩,
  ⟨3400336,3691180⟩,
  ⟨3400268,3691118⟩,
  ⟨3400201,3691056⟩,
  ⟨3400133,3690994⟩,
  ⟨3400066,3690932⟩,
  ⟨3399998,3690870⟩,
  ⟨3399930,3690808⟩,
  ⟨3399863,3690746⟩
]

theorem screenA109300Block08160_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08160 screenA109300Boundary08192 screenA109300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8160 screenA109300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07680_07744 : List CellEndpoint := screenA109300Rows07680_07712++screenA109300Rows07712_07744
theorem screenA109300Block07680_07744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07680 screenA109300Boundary07744 screenA109300Rows07680_07744 :=
  screenA109300Block07680_07712.append screenA109300Block07712_07744

def screenA109300Rows07744_07808 : List CellEndpoint := screenA109300Rows07744_07776++screenA109300Rows07776_07808
theorem screenA109300Block07744_07808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07744 screenA109300Boundary07808 screenA109300Rows07744_07808 :=
  screenA109300Block07744_07776.append screenA109300Block07776_07808

def screenA109300Rows07680_07808 : List CellEndpoint := screenA109300Rows07680_07744++screenA109300Rows07744_07808
theorem screenA109300Block07680_07808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07680 screenA109300Boundary07808 screenA109300Rows07680_07808 :=
  screenA109300Block07680_07744.append screenA109300Block07744_07808

def screenA109300Rows07808_07872 : List CellEndpoint := screenA109300Rows07808_07840++screenA109300Rows07840_07872
theorem screenA109300Block07808_07872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07808 screenA109300Boundary07872 screenA109300Rows07808_07872 :=
  screenA109300Block07808_07840.append screenA109300Block07840_07872

def screenA109300Rows07872_07936 : List CellEndpoint := screenA109300Rows07872_07904++screenA109300Rows07904_07936
theorem screenA109300Block07872_07936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07872 screenA109300Boundary07936 screenA109300Rows07872_07936 :=
  screenA109300Block07872_07904.append screenA109300Block07904_07936

def screenA109300Rows07808_07936 : List CellEndpoint := screenA109300Rows07808_07872++screenA109300Rows07872_07936
theorem screenA109300Block07808_07936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07808 screenA109300Boundary07936 screenA109300Rows07808_07936 :=
  screenA109300Block07808_07872.append screenA109300Block07872_07936

def screenA109300Rows07680_07936 : List CellEndpoint := screenA109300Rows07680_07808++screenA109300Rows07808_07936
theorem screenA109300Block07680_07936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07680 screenA109300Boundary07936 screenA109300Rows07680_07936 :=
  screenA109300Block07680_07808.append screenA109300Block07808_07936

def screenA109300Rows07936_08000 : List CellEndpoint := screenA109300Rows07936_07968++screenA109300Rows07968_08000
theorem screenA109300Block07936_08000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07936 screenA109300Boundary08000 screenA109300Rows07936_08000 :=
  screenA109300Block07936_07968.append screenA109300Block07968_08000

def screenA109300Rows08000_08064 : List CellEndpoint := screenA109300Rows08000_08032++screenA109300Rows08032_08064
theorem screenA109300Block08000_08064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08000 screenA109300Boundary08064 screenA109300Rows08000_08064 :=
  screenA109300Block08000_08032.append screenA109300Block08032_08064

def screenA109300Rows07936_08064 : List CellEndpoint := screenA109300Rows07936_08000++screenA109300Rows08000_08064
theorem screenA109300Block07936_08064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07936 screenA109300Boundary08064 screenA109300Rows07936_08064 :=
  screenA109300Block07936_08000.append screenA109300Block08000_08064

def screenA109300Rows08064_08128 : List CellEndpoint := screenA109300Rows08064_08096++screenA109300Rows08096_08128
theorem screenA109300Block08064_08128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08064 screenA109300Boundary08128 screenA109300Rows08064_08128 :=
  screenA109300Block08064_08096.append screenA109300Block08096_08128

def screenA109300Rows08128_08192 : List CellEndpoint := screenA109300Rows08128_08160++screenA109300Rows08160_08192
theorem screenA109300Block08128_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08128 screenA109300Boundary08192 screenA109300Rows08128_08192 :=
  screenA109300Block08128_08160.append screenA109300Block08160_08192

def screenA109300Rows08064_08192 : List CellEndpoint := screenA109300Rows08064_08128++screenA109300Rows08128_08192
theorem screenA109300Block08064_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08064 screenA109300Boundary08192 screenA109300Rows08064_08192 :=
  screenA109300Block08064_08128.append screenA109300Block08128_08192

def screenA109300Rows07936_08192 : List CellEndpoint := screenA109300Rows07936_08064++screenA109300Rows08064_08192
theorem screenA109300Block07936_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07936 screenA109300Boundary08192 screenA109300Rows07936_08192 :=
  screenA109300Block07936_08064.append screenA109300Block08064_08192

def screenA109300Rows07680_08192 : List CellEndpoint := screenA109300Rows07680_07936++screenA109300Rows07936_08192
theorem screenA109300Block07680_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07680 screenA109300Boundary08192 screenA109300Rows07680_08192 :=
  screenA109300Block07680_07936.append screenA109300Block07936_08192

end V8.RealModel.ScreenGrid
