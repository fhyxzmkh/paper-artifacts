import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows11264_11296 : List CellEndpoint := [
  ⟨3689521,3962610⟩,
  ⟨3689475,3962568⟩,
  ⟨3689429,3962526⟩,
  ⟨3689383,3962483⟩,
  ⟨3689336,3962441⟩,
  ⟨3689290,3962399⟩,
  ⟨3689244,3962356⟩,
  ⟨3689198,3962314⟩,
  ⟨3689152,3962271⟩,
  ⟨3689106,3962229⟩,
  ⟨3689059,3962187⟩,
  ⟨3689013,3962144⟩,
  ⟨3688967,3962102⟩,
  ⟨3688921,3962060⟩,
  ⟨3688875,3962017⟩,
  ⟨3688829,3961975⟩,
  ⟨3688782,3961933⟩,
  ⟨3688736,3961890⟩,
  ⟨3688690,3961848⟩,
  ⟨3688644,3961806⟩,
  ⟨3688598,3961764⟩,
  ⟨3688552,3961721⟩,
  ⟨3688506,3961679⟩,
  ⟨3688459,3961637⟩,
  ⟨3688413,3961594⟩,
  ⟨3688367,3961552⟩,
  ⟨3688321,3961510⟩,
  ⟨3688275,3961467⟩,
  ⟨3688229,3961425⟩,
  ⟨3688183,3961383⟩,
  ⟨3688137,3961341⟩,
  ⟨3688090,3961298⟩
]

theorem screenB564600Block11264_11296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary11296 screenB564600Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11264 screenB564600Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11296_11328 : List CellEndpoint := [
  ⟨3688044,3961256⟩,
  ⟨3687998,3961214⟩,
  ⟨3687952,3961172⟩,
  ⟨3687906,3961129⟩,
  ⟨3687860,3961087⟩,
  ⟨3687814,3961045⟩,
  ⟨3687768,3961002⟩,
  ⟨3687722,3960960⟩,
  ⟨3687676,3960918⟩,
  ⟨3687630,3960876⟩,
  ⟨3687584,3960834⟩,
  ⟨3687538,3960791⟩,
  ⟨3687491,3960749⟩,
  ⟨3687445,3960707⟩,
  ⟨3687399,3960665⟩,
  ⟨3687353,3960622⟩,
  ⟨3687307,3960580⟩,
  ⟨3687261,3960538⟩,
  ⟨3687215,3960496⟩,
  ⟨3687169,3960454⟩,
  ⟨3687123,3960411⟩,
  ⟨3687077,3960369⟩,
  ⟨3687031,3960327⟩,
  ⟨3686985,3960285⟩,
  ⟨3686939,3960243⟩,
  ⟨3686893,3960200⟩,
  ⟨3686847,3960158⟩,
  ⟨3686801,3960116⟩,
  ⟨3686755,3960074⟩,
  ⟨3686709,3960032⟩,
  ⟨3686663,3959989⟩,
  ⟨3686617,3959947⟩
]

theorem screenB564600Block11296_11328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11296 screenB564600Boundary11328 screenB564600Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11296 screenB564600Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11328_11360 : List CellEndpoint := [
  ⟨3686571,3959905⟩,
  ⟨3686525,3959863⟩,
  ⟨3686479,3959821⟩,
  ⟨3686433,3959779⟩,
  ⟨3686387,3959736⟩,
  ⟨3686341,3959694⟩,
  ⟨3686295,3959652⟩,
  ⟨3686249,3959610⟩,
  ⟨3686203,3959568⟩,
  ⟨3686157,3959526⟩,
  ⟨3686111,3959484⟩,
  ⟨3686065,3959442⟩,
  ⟨3686019,3959399⟩,
  ⟨3685973,3959357⟩,
  ⟨3685927,3959315⟩,
  ⟨3685881,3959273⟩,
  ⟨3685835,3959231⟩,
  ⟨3685789,3959189⟩,
  ⟨3685744,3959147⟩,
  ⟨3685698,3959105⟩,
  ⟨3685652,3959063⟩,
  ⟨3685606,3959020⟩,
  ⟨3685560,3958978⟩,
  ⟨3685514,3958936⟩,
  ⟨3685468,3958894⟩,
  ⟨3685422,3958852⟩,
  ⟨3685376,3958810⟩,
  ⟨3685330,3958768⟩,
  ⟨3685284,3958726⟩,
  ⟨3685238,3958684⟩,
  ⟨3685193,3958642⟩,
  ⟨3685147,3958600⟩
]

theorem screenB564600Block11328_11360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11328 screenB564600Boundary11360 screenB564600Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11328 screenB564600Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11360_11392 : List CellEndpoint := [
  ⟨3685101,3958558⟩,
  ⟨3685055,3958516⟩,
  ⟨3685009,3958473⟩,
  ⟨3684963,3958431⟩,
  ⟨3684917,3958389⟩,
  ⟨3684871,3958347⟩,
  ⟨3684825,3958305⟩,
  ⟨3684780,3958263⟩,
  ⟨3684734,3958221⟩,
  ⟨3684688,3958179⟩,
  ⟨3684642,3958137⟩,
  ⟨3684596,3958095⟩,
  ⟨3684550,3958053⟩,
  ⟨3684504,3958011⟩,
  ⟨3684459,3957969⟩,
  ⟨3684413,3957927⟩,
  ⟨3684367,3957885⟩,
  ⟨3684321,3957843⟩,
  ⟨3684275,3957801⟩,
  ⟨3684229,3957759⟩,
  ⟨3684184,3957717⟩,
  ⟨3684138,3957675⟩,
  ⟨3684092,3957633⟩,
  ⟨3684046,3957591⟩,
  ⟨3684000,3957549⟩,
  ⟨3683954,3957507⟩,
  ⟨3683909,3957465⟩,
  ⟨3683863,3957423⟩,
  ⟨3683817,3957381⟩,
  ⟨3683771,3957339⟩,
  ⟨3683725,3957297⟩,
  ⟨3683680,3957255⟩
]

theorem screenB564600Block11360_11392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11360 screenB564600Boundary11392 screenB564600Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11360 screenB564600Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11392_11424 : List CellEndpoint := [
  ⟨3683634,3957213⟩,
  ⟨3683588,3957172⟩,
  ⟨3683542,3957130⟩,
  ⟨3683497,3957088⟩,
  ⟨3683451,3957046⟩,
  ⟨3683405,3957004⟩,
  ⟨3683359,3956962⟩,
  ⟨3683313,3956920⟩,
  ⟨3683268,3956878⟩,
  ⟨3683222,3956836⟩,
  ⟨3683176,3956794⟩,
  ⟨3683130,3956752⟩,
  ⟨3683085,3956710⟩,
  ⟨3683039,3956668⟩,
  ⟨3682993,3956626⟩,
  ⟨3682947,3956585⟩,
  ⟨3682902,3956543⟩,
  ⟨3682856,3956501⟩,
  ⟨3682810,3956459⟩,
  ⟨3682765,3956417⟩,
  ⟨3682719,3956375⟩,
  ⟨3682673,3956333⟩,
  ⟨3682627,3956291⟩,
  ⟨3682582,3956249⟩,
  ⟨3682536,3956208⟩,
  ⟨3682490,3956166⟩,
  ⟨3682445,3956124⟩,
  ⟨3682399,3956082⟩,
  ⟨3682353,3956040⟩,
  ⟨3682307,3955998⟩,
  ⟨3682262,3955956⟩,
  ⟨3682216,3955915⟩
]

theorem screenB564600Block11392_11424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11392 screenB564600Boundary11424 screenB564600Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11392 screenB564600Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11424_11456 : List CellEndpoint := [
  ⟨3682170,3955873⟩,
  ⟨3682125,3955831⟩,
  ⟨3682079,3955789⟩,
  ⟨3682033,3955747⟩,
  ⟨3681988,3955705⟩,
  ⟨3681942,3955663⟩,
  ⟨3681896,3955622⟩,
  ⟨3681851,3955580⟩,
  ⟨3681805,3955538⟩,
  ⟨3681759,3955496⟩,
  ⟨3681714,3955454⟩,
  ⟨3681668,3955413⟩,
  ⟨3681622,3955371⟩,
  ⟨3681577,3955329⟩,
  ⟨3681531,3955287⟩,
  ⟨3681485,3955245⟩,
  ⟨3681440,3955204⟩,
  ⟨3681394,3955162⟩,
  ⟨3681349,3955120⟩,
  ⟨3681303,3955078⟩,
  ⟨3681257,3955036⟩,
  ⟨3681212,3954995⟩,
  ⟨3681166,3954953⟩,
  ⟨3681120,3954911⟩,
  ⟨3681075,3954869⟩,
  ⟨3681029,3954828⟩,
  ⟨3680984,3954786⟩,
  ⟨3680938,3954744⟩,
  ⟨3680892,3954702⟩,
  ⟨3680847,3954660⟩,
  ⟨3680801,3954619⟩,
  ⟨3680756,3954577⟩
]

theorem screenB564600Block11424_11456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11424 screenB564600Boundary11456 screenB564600Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11424 screenB564600Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11456_11488 : List CellEndpoint := [
  ⟨3680710,3954535⟩,
  ⟨3680664,3954493⟩,
  ⟨3680619,3954452⟩,
  ⟨3680573,3954410⟩,
  ⟨3680528,3954368⟩,
  ⟨3680482,3954327⟩,
  ⟨3680437,3954285⟩,
  ⟨3680391,3954243⟩,
  ⟨3680345,3954201⟩,
  ⟨3680300,3954160⟩,
  ⟨3680254,3954118⟩,
  ⟨3680209,3954076⟩,
  ⟨3680163,3954035⟩,
  ⟨3680118,3953993⟩,
  ⟨3680072,3953951⟩,
  ⟨3680027,3953909⟩,
  ⟨3679981,3953868⟩,
  ⟨3679936,3953826⟩,
  ⟨3679890,3953784⟩,
  ⟨3679844,3953743⟩,
  ⟨3679799,3953701⟩,
  ⟨3679753,3953659⟩,
  ⟨3679708,3953618⟩,
  ⟨3679662,3953576⟩,
  ⟨3679617,3953534⟩,
  ⟨3679571,3953493⟩,
  ⟨3679526,3953451⟩,
  ⟨3679480,3953409⟩,
  ⟨3679435,3953368⟩,
  ⟨3679389,3953326⟩,
  ⟨3679344,3953284⟩,
  ⟨3679298,3953243⟩
]

theorem screenB564600Block11456_11488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11456 screenB564600Boundary11488 screenB564600Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11456 screenB564600Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11488_11520 : List CellEndpoint := [
  ⟨3679253,3953201⟩,
  ⟨3679207,3953159⟩,
  ⟨3679162,3953118⟩,
  ⟨3679117,3953076⟩,
  ⟨3679071,3953035⟩,
  ⟨3679026,3952993⟩,
  ⟨3678980,3952951⟩,
  ⟨3678935,3952910⟩,
  ⟨3678889,3952868⟩,
  ⟨3678844,3952826⟩,
  ⟨3678798,3952785⟩,
  ⟨3678753,3952743⟩,
  ⟨3678707,3952702⟩,
  ⟨3678662,3952660⟩,
  ⟨3678617,3952618⟩,
  ⟨3678571,3952577⟩,
  ⟨3678526,3952535⟩,
  ⟨3678480,3952494⟩,
  ⟨3678435,3952452⟩,
  ⟨3678389,3952411⟩,
  ⟨3678344,3952369⟩,
  ⟨3678299,3952327⟩,
  ⟨3678253,3952286⟩,
  ⟨3678208,3952244⟩,
  ⟨3678162,3952203⟩,
  ⟨3678117,3952161⟩,
  ⟨3678072,3952120⟩,
  ⟨3678026,3952078⟩,
  ⟨3677981,3952036⟩,
  ⟨3677935,3951995⟩,
  ⟨3677890,3951953⟩,
  ⟨3677845,3951912⟩
]

theorem screenB564600Block11488_11520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11488 screenB564600Boundary11520 screenB564600Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11488 screenB564600Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11520_11552 : List CellEndpoint := [
  ⟨3677799,3951870⟩,
  ⟨3677754,3951829⟩,
  ⟨3677708,3951787⟩,
  ⟨3677663,3951746⟩,
  ⟨3677618,3951704⟩,
  ⟨3677572,3951663⟩,
  ⟨3677527,3951621⟩,
  ⟨3677482,3951580⟩,
  ⟨3677436,3951538⟩,
  ⟨3677391,3951497⟩,
  ⟨3677346,3951455⟩,
  ⟨3677300,3951414⟩,
  ⟨3677255,3951372⟩,
  ⟨3677210,3951331⟩,
  ⟨3677164,3951289⟩,
  ⟨3677119,3951248⟩,
  ⟨3677074,3951206⟩,
  ⟨3677028,3951165⟩,
  ⟨3676983,3951123⟩,
  ⟨3676938,3951082⟩,
  ⟨3676892,3951040⟩,
  ⟨3676847,3950999⟩,
  ⟨3676802,3950957⟩,
  ⟨3676756,3950916⟩,
  ⟨3676711,3950874⟩,
  ⟨3676666,3950833⟩,
  ⟨3676620,3950791⟩,
  ⟨3676575,3950750⟩,
  ⟨3676530,3950709⟩,
  ⟨3676485,3950667⟩,
  ⟨3676439,3950626⟩,
  ⟨3676394,3950584⟩
]

theorem screenB564600Block11520_11552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11520 screenB564600Boundary11552 screenB564600Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11520 screenB564600Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11552_11584 : List CellEndpoint := [
  ⟨3676349,3950543⟩,
  ⟨3676303,3950501⟩,
  ⟨3676258,3950460⟩,
  ⟨3676213,3950418⟩,
  ⟨3676168,3950377⟩,
  ⟨3676122,3950336⟩,
  ⟨3676077,3950294⟩,
  ⟨3676032,3950253⟩,
  ⟨3675987,3950211⟩,
  ⟨3675941,3950170⟩,
  ⟨3675896,3950129⟩,
  ⟨3675851,3950087⟩,
  ⟨3675806,3950046⟩,
  ⟨3675760,3950004⟩,
  ⟨3675715,3949963⟩,
  ⟨3675670,3949922⟩,
  ⟨3675625,3949880⟩,
  ⟨3675579,3949839⟩,
  ⟨3675534,3949797⟩,
  ⟨3675489,3949756⟩,
  ⟨3675444,3949715⟩,
  ⟨3675399,3949673⟩,
  ⟨3675353,3949632⟩,
  ⟨3675308,3949591⟩,
  ⟨3675263,3949549⟩,
  ⟨3675218,3949508⟩,
  ⟨3675172,3949467⟩,
  ⟨3675127,3949425⟩,
  ⟨3675082,3949384⟩,
  ⟨3675037,3949343⟩,
  ⟨3674992,3949301⟩,
  ⟨3674947,3949260⟩
]

theorem screenB564600Block11552_11584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11552 screenB564600Boundary11584 screenB564600Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11552 screenB564600Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11584_11616 : List CellEndpoint := [
  ⟨3674901,3949219⟩,
  ⟨3674856,3949177⟩,
  ⟨3674811,3949136⟩,
  ⟨3674766,3949095⟩,
  ⟨3674721,3949053⟩,
  ⟨3674675,3949012⟩,
  ⟨3674630,3948971⟩,
  ⟨3674585,3948929⟩,
  ⟨3674540,3948888⟩,
  ⟨3674495,3948847⟩,
  ⟨3674450,3948805⟩,
  ⟨3674404,3948764⟩,
  ⟨3674359,3948723⟩,
  ⟨3674314,3948681⟩,
  ⟨3674269,3948640⟩,
  ⟨3674224,3948599⟩,
  ⟨3674179,3948558⟩,
  ⟨3674134,3948516⟩,
  ⟨3674089,3948475⟩,
  ⟨3674043,3948434⟩,
  ⟨3673998,3948393⟩,
  ⟨3673953,3948351⟩,
  ⟨3673908,3948310⟩,
  ⟨3673863,3948269⟩,
  ⟨3673818,3948227⟩,
  ⟨3673773,3948186⟩,
  ⟨3673728,3948145⟩,
  ⟨3673683,3948104⟩,
  ⟨3673637,3948062⟩,
  ⟨3673592,3948021⟩,
  ⟨3673547,3947980⟩,
  ⟨3673502,3947939⟩
]

theorem screenB564600Block11584_11616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11584 screenB564600Boundary11616 screenB564600Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11584 screenB564600Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11616_11648 : List CellEndpoint := [
  ⟨3673457,3947898⟩,
  ⟨3673412,3947856⟩,
  ⟨3673367,3947815⟩,
  ⟨3673322,3947774⟩,
  ⟨3673277,3947733⟩,
  ⟨3673232,3947691⟩,
  ⟨3673187,3947650⟩,
  ⟨3673142,3947609⟩,
  ⟨3673097,3947568⟩,
  ⟨3673052,3947527⟩,
  ⟨3673006,3947485⟩,
  ⟨3672961,3947444⟩,
  ⟨3672916,3947403⟩,
  ⟨3672871,3947362⟩,
  ⟨3672826,3947321⟩,
  ⟨3672781,3947279⟩,
  ⟨3672736,3947238⟩,
  ⟨3672691,3947197⟩,
  ⟨3672646,3947156⟩,
  ⟨3672601,3947115⟩,
  ⟨3672556,3947074⟩,
  ⟨3672511,3947032⟩,
  ⟨3672466,3946991⟩,
  ⟨3672421,3946950⟩,
  ⟨3672376,3946909⟩,
  ⟨3672331,3946868⟩,
  ⟨3672286,3946827⟩,
  ⟨3672241,3946785⟩,
  ⟨3672196,3946744⟩,
  ⟨3672151,3946703⟩,
  ⟨3672106,3946662⟩,
  ⟨3672061,3946621⟩
]

theorem screenB564600Block11616_11648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11616 screenB564600Boundary11648 screenB564600Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11616 screenB564600Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11648_11680 : List CellEndpoint := [
  ⟨3672016,3946580⟩,
  ⟨3671971,3946539⟩,
  ⟨3671926,3946498⟩,
  ⟨3671881,3946456⟩,
  ⟨3671836,3946415⟩,
  ⟨3671791,3946374⟩,
  ⟨3671746,3946333⟩,
  ⟨3671701,3946292⟩,
  ⟨3671656,3946251⟩,
  ⟨3671612,3946210⟩,
  ⟨3671567,3946169⟩,
  ⟨3671522,3946128⟩,
  ⟨3671477,3946086⟩,
  ⟨3671432,3946045⟩,
  ⟨3671387,3946004⟩,
  ⟨3671342,3945963⟩,
  ⟨3671297,3945922⟩,
  ⟨3671252,3945881⟩,
  ⟨3671207,3945840⟩,
  ⟨3671162,3945799⟩,
  ⟨3671117,3945758⟩,
  ⟨3671072,3945717⟩,
  ⟨3671027,3945676⟩,
  ⟨3670982,3945635⟩,
  ⟨3670938,3945594⟩,
  ⟨3670893,3945553⟩,
  ⟨3670848,3945511⟩,
  ⟨3670803,3945470⟩,
  ⟨3670758,3945429⟩,
  ⟨3670713,3945388⟩,
  ⟨3670668,3945347⟩,
  ⟨3670623,3945306⟩
]

theorem screenB564600Block11648_11680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11648 screenB564600Boundary11680 screenB564600Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11648 screenB564600Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11680_11712 : List CellEndpoint := [
  ⟨3670578,3945265⟩,
  ⟨3670534,3945224⟩,
  ⟨3670489,3945183⟩,
  ⟨3670444,3945142⟩,
  ⟨3670399,3945101⟩,
  ⟨3670354,3945060⟩,
  ⟨3670309,3945019⟩,
  ⟨3670264,3944978⟩,
  ⟨3670219,3944937⟩,
  ⟨3670175,3944896⟩,
  ⟨3670130,3944855⟩,
  ⟨3670085,3944814⟩,
  ⟨3670040,3944773⟩,
  ⟨3669995,3944732⟩,
  ⟨3669950,3944691⟩,
  ⟨3669905,3944650⟩,
  ⟨3669861,3944609⟩,
  ⟨3669816,3944568⟩,
  ⟨3669771,3944527⟩,
  ⟨3669726,3944486⟩,
  ⟨3669681,3944445⟩,
  ⟨3669636,3944404⟩,
  ⟨3669592,3944363⟩,
  ⟨3669547,3944322⟩,
  ⟨3669502,3944281⟩,
  ⟨3669457,3944240⟩,
  ⟨3669412,3944200⟩,
  ⟨3669368,3944159⟩,
  ⟨3669323,3944118⟩,
  ⟨3669278,3944077⟩,
  ⟨3669233,3944036⟩,
  ⟨3669188,3943995⟩
]

theorem screenB564600Block11680_11712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11680 screenB564600Boundary11712 screenB564600Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11680 screenB564600Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11712_11744 : List CellEndpoint := [
  ⟨3669144,3943954⟩,
  ⟨3669099,3943913⟩,
  ⟨3669054,3943872⟩,
  ⟨3669009,3943831⟩,
  ⟨3668964,3943790⟩,
  ⟨3668920,3943749⟩,
  ⟨3668875,3943708⟩,
  ⟨3668830,3943667⟩,
  ⟨3668785,3943627⟩,
  ⟨3668741,3943586⟩,
  ⟨3668696,3943545⟩,
  ⟨3668651,3943504⟩,
  ⟨3668606,3943463⟩,
  ⟨3668562,3943422⟩,
  ⟨3668517,3943381⟩,
  ⟨3668472,3943340⟩,
  ⟨3668427,3943299⟩,
  ⟨3668383,3943259⟩,
  ⟨3668338,3943218⟩,
  ⟨3668293,3943177⟩,
  ⟨3668249,3943136⟩,
  ⟨3668204,3943095⟩,
  ⟨3668159,3943054⟩,
  ⟨3668114,3943013⟩,
  ⟨3668070,3942973⟩,
  ⟨3668025,3942932⟩,
  ⟨3667980,3942891⟩,
  ⟨3667936,3942850⟩,
  ⟨3667891,3942809⟩,
  ⟨3667846,3942768⟩,
  ⟨3667801,3942727⟩,
  ⟨3667757,3942687⟩
]

theorem screenB564600Block11712_11744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11712 screenB564600Boundary11744 screenB564600Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11712 screenB564600Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11744_11776 : List CellEndpoint := [
  ⟨3667712,3942646⟩,
  ⟨3667667,3942605⟩,
  ⟨3667623,3942564⟩,
  ⟨3667578,3942523⟩,
  ⟨3667533,3942482⟩,
  ⟨3667489,3942442⟩,
  ⟨3667444,3942401⟩,
  ⟨3667399,3942360⟩,
  ⟨3667355,3942319⟩,
  ⟨3667310,3942278⟩,
  ⟨3667265,3942238⟩,
  ⟨3667221,3942197⟩,
  ⟨3667176,3942156⟩,
  ⟨3667131,3942115⟩,
  ⟨3667087,3942074⟩,
  ⟨3667042,3942034⟩,
  ⟨3666997,3941993⟩,
  ⟨3666953,3941952⟩,
  ⟨3666908,3941911⟩,
  ⟨3666864,3941871⟩,
  ⟨3666819,3941830⟩,
  ⟨3666774,3941789⟩,
  ⟨3666730,3941748⟩,
  ⟨3666685,3941708⟩,
  ⟨3666641,3941667⟩,
  ⟨3666596,3941626⟩,
  ⟨3666551,3941585⟩,
  ⟨3666507,3941544⟩,
  ⟨3666462,3941504⟩,
  ⟨3666417,3941463⟩,
  ⟨3666373,3941422⟩,
  ⟨3666328,3941382⟩
]

theorem screenB564600Block11744_11776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11744 screenB564600Boundary11776 screenB564600Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11744 screenB564600Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11776_11808 : List CellEndpoint := [
  ⟨3666284,3941341⟩,
  ⟨3666239,3941300⟩,
  ⟨3666195,3941259⟩,
  ⟨3666150,3941219⟩,
  ⟨3666105,3941178⟩,
  ⟨3666061,3941137⟩,
  ⟨3666016,3941096⟩,
  ⟨3665972,3941056⟩,
  ⟨3665927,3941015⟩,
  ⟨3665883,3940974⟩,
  ⟨3665838,3940934⟩,
  ⟨3665793,3940893⟩,
  ⟨3665749,3940852⟩,
  ⟨3665704,3940812⟩,
  ⟨3665660,3940771⟩,
  ⟨3665615,3940730⟩,
  ⟨3665571,3940689⟩,
  ⟨3665526,3940649⟩,
  ⟨3665482,3940608⟩,
  ⟨3665437,3940567⟩,
  ⟨3665393,3940527⟩,
  ⟨3665348,3940486⟩,
  ⟨3665303,3940445⟩,
  ⟨3665259,3940405⟩,
  ⟨3665214,3940364⟩,
  ⟨3665170,3940323⟩,
  ⟨3665125,3940283⟩,
  ⟨3665081,3940242⟩,
  ⟨3665036,3940202⟩,
  ⟨3664992,3940161⟩,
  ⟨3664947,3940120⟩,
  ⟨3664903,3940080⟩
]

theorem screenB564600Block11776_11808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11776 screenB564600Boundary11808 screenB564600Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11776 screenB564600Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11808_11840 : List CellEndpoint := [
  ⟨3664858,3940039⟩,
  ⟨3664814,3939998⟩,
  ⟨3664769,3939958⟩,
  ⟨3664725,3939917⟩,
  ⟨3664680,3939876⟩,
  ⟨3664636,3939836⟩,
  ⟨3664591,3939795⟩,
  ⟨3664547,3939755⟩,
  ⟨3664502,3939714⟩,
  ⟨3664458,3939673⟩,
  ⟨3664413,3939633⟩,
  ⟨3664369,3939592⟩,
  ⟨3664325,3939552⟩,
  ⟨3664280,3939511⟩,
  ⟨3664236,3939470⟩,
  ⟨3664191,3939430⟩,
  ⟨3664147,3939389⟩,
  ⟨3664102,3939349⟩,
  ⟨3664058,3939308⟩,
  ⟨3664013,3939268⟩,
  ⟨3663969,3939227⟩,
  ⟨3663924,3939186⟩,
  ⟨3663880,3939146⟩,
  ⟨3663836,3939105⟩,
  ⟨3663791,3939065⟩,
  ⟨3663747,3939024⟩,
  ⟨3663702,3938984⟩,
  ⟨3663658,3938943⟩,
  ⟨3663614,3938902⟩,
  ⟨3663569,3938862⟩,
  ⟨3663525,3938821⟩,
  ⟨3663480,3938781⟩
]

theorem screenB564600Block11808_11840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11808 screenB564600Boundary11840 screenB564600Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11808 screenB564600Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11840_11872 : List CellEndpoint := [
  ⟨3663436,3938740⟩,
  ⟨3663391,3938700⟩,
  ⟨3663347,3938659⟩,
  ⟨3663303,3938619⟩,
  ⟨3663258,3938578⟩,
  ⟨3663214,3938538⟩,
  ⟨3663170,3938497⟩,
  ⟨3663125,3938457⟩,
  ⟨3663081,3938416⟩,
  ⟨3663036,3938376⟩,
  ⟨3662992,3938335⟩,
  ⟨3662948,3938295⟩,
  ⟨3662903,3938254⟩,
  ⟨3662859,3938214⟩,
  ⟨3662815,3938173⟩,
  ⟨3662770,3938133⟩,
  ⟨3662726,3938092⟩,
  ⟨3662682,3938052⟩,
  ⟨3662637,3938011⟩,
  ⟨3662593,3937971⟩,
  ⟨3662549,3937930⟩,
  ⟨3662504,3937890⟩,
  ⟨3662460,3937849⟩,
  ⟨3662416,3937809⟩,
  ⟨3662371,3937768⟩,
  ⟨3662327,3937728⟩,
  ⟨3662283,3937687⟩,
  ⟨3662238,3937647⟩,
  ⟨3662194,3937607⟩,
  ⟨3662150,3937566⟩,
  ⟨3662105,3937526⟩,
  ⟨3662061,3937485⟩
]

theorem screenB564600Block11840_11872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11840 screenB564600Boundary11872 screenB564600Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11840 screenB564600Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11872_11904 : List CellEndpoint := [
  ⟨3662017,3937445⟩,
  ⟨3661972,3937404⟩,
  ⟨3661928,3937364⟩,
  ⟨3661884,3937323⟩,
  ⟨3661840,3937283⟩,
  ⟨3661795,3937243⟩,
  ⟨3661751,3937202⟩,
  ⟨3661707,3937162⟩,
  ⟨3661662,3937121⟩,
  ⟨3661618,3937081⟩,
  ⟨3661574,3937041⟩,
  ⟨3661530,3937000⟩,
  ⟨3661485,3936960⟩,
  ⟨3661441,3936919⟩,
  ⟨3661397,3936879⟩,
  ⟨3661353,3936839⟩,
  ⟨3661308,3936798⟩,
  ⟨3661264,3936758⟩,
  ⟨3661220,3936717⟩,
  ⟨3661176,3936677⟩,
  ⟨3661131,3936637⟩,
  ⟨3661087,3936596⟩,
  ⟨3661043,3936556⟩,
  ⟨3660999,3936515⟩,
  ⟨3660954,3936475⟩,
  ⟨3660910,3936435⟩,
  ⟨3660866,3936394⟩,
  ⟨3660822,3936354⟩,
  ⟨3660778,3936314⟩,
  ⟨3660733,3936273⟩,
  ⟨3660689,3936233⟩,
  ⟨3660645,3936193⟩
]

theorem screenB564600Block11872_11904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11872 screenB564600Boundary11904 screenB564600Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11872 screenB564600Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11904_11936 : List CellEndpoint := [
  ⟨3660601,3936152⟩,
  ⟨3660556,3936112⟩,
  ⟨3660512,3936072⟩,
  ⟨3660468,3936031⟩,
  ⟨3660424,3935991⟩,
  ⟨3660380,3935951⟩,
  ⟨3660335,3935910⟩,
  ⟨3660291,3935870⟩,
  ⟨3660247,3935830⟩,
  ⟨3660203,3935789⟩,
  ⟨3660159,3935749⟩,
  ⟨3660115,3935709⟩,
  ⟨3660070,3935668⟩,
  ⟨3660026,3935628⟩,
  ⟨3659982,3935588⟩,
  ⟨3659938,3935548⟩,
  ⟨3659894,3935507⟩,
  ⟨3659850,3935467⟩,
  ⟨3659805,3935427⟩,
  ⟨3659761,3935386⟩,
  ⟨3659717,3935346⟩,
  ⟨3659673,3935306⟩,
  ⟨3659629,3935266⟩,
  ⟨3659585,3935225⟩,
  ⟨3659541,3935185⟩,
  ⟨3659496,3935145⟩,
  ⟨3659452,3935104⟩,
  ⟨3659408,3935064⟩,
  ⟨3659364,3935024⟩,
  ⟨3659320,3934984⟩,
  ⟨3659276,3934943⟩,
  ⟨3659232,3934903⟩
]

theorem screenB564600Block11904_11936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11904 screenB564600Boundary11936 screenB564600Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11904 screenB564600Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11936_11968 : List CellEndpoint := [
  ⟨3659187,3934863⟩,
  ⟨3659143,3934823⟩,
  ⟨3659099,3934782⟩,
  ⟨3659055,3934742⟩,
  ⟨3659011,3934702⟩,
  ⟨3658967,3934662⟩,
  ⟨3658923,3934621⟩,
  ⟨3658879,3934581⟩,
  ⟨3658835,3934541⟩,
  ⟨3658791,3934501⟩,
  ⟨3658746,3934461⟩,
  ⟨3658702,3934420⟩,
  ⟨3658658,3934380⟩,
  ⟨3658614,3934340⟩,
  ⟨3658570,3934300⟩,
  ⟨3658526,3934260⟩,
  ⟨3658482,3934219⟩,
  ⟨3658438,3934179⟩,
  ⟨3658394,3934139⟩,
  ⟨3658350,3934099⟩,
  ⟨3658306,3934059⟩,
  ⟨3658262,3934018⟩,
  ⟨3658218,3933978⟩,
  ⟨3658173,3933938⟩,
  ⟨3658129,3933898⟩,
  ⟨3658085,3933858⟩,
  ⟨3658041,3933818⟩,
  ⟨3657997,3933777⟩,
  ⟨3657953,3933737⟩,
  ⟨3657909,3933697⟩,
  ⟨3657865,3933657⟩,
  ⟨3657821,3933617⟩
]

theorem screenB564600Block11936_11968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11936 screenB564600Boundary11968 screenB564600Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11936 screenB564600Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11968_12000 : List CellEndpoint := [
  ⟨3657777,3933577⟩,
  ⟨3657733,3933536⟩,
  ⟨3657689,3933496⟩,
  ⟨3657645,3933456⟩,
  ⟨3657601,3933416⟩,
  ⟨3657557,3933376⟩,
  ⟨3657513,3933336⟩,
  ⟨3657469,3933296⟩,
  ⟨3657425,3933256⟩,
  ⟨3657381,3933215⟩,
  ⟨3657337,3933175⟩,
  ⟨3657293,3933135⟩,
  ⟨3657249,3933095⟩,
  ⟨3657205,3933055⟩,
  ⟨3657161,3933015⟩,
  ⟨3657117,3932975⟩,
  ⟨3657073,3932935⟩,
  ⟨3657029,3932895⟩,
  ⟨3656985,3932854⟩,
  ⟨3656941,3932814⟩,
  ⟨3656897,3932774⟩,
  ⟨3656853,3932734⟩,
  ⟨3656809,3932694⟩,
  ⟨3656765,3932654⟩,
  ⟨3656721,3932614⟩,
  ⟨3656678,3932574⟩,
  ⟨3656634,3932534⟩,
  ⟨3656590,3932494⟩,
  ⟨3656546,3932454⟩,
  ⟨3656502,3932414⟩,
  ⟨3656458,3932373⟩,
  ⟨3656414,3932333⟩
]

theorem screenB564600Block11968_12000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11968 screenB564600Boundary12000 screenB564600Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11968 screenB564600Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12000_12032 : List CellEndpoint := [
  ⟨3656370,3932293⟩,
  ⟨3656326,3932253⟩,
  ⟨3656282,3932213⟩,
  ⟨3656238,3932173⟩,
  ⟨3656194,3932133⟩,
  ⟨3656150,3932093⟩,
  ⟨3656106,3932053⟩,
  ⟨3656063,3932013⟩,
  ⟨3656019,3931973⟩,
  ⟨3655975,3931933⟩,
  ⟨3655931,3931893⟩,
  ⟨3655887,3931853⟩,
  ⟨3655843,3931813⟩,
  ⟨3655799,3931773⟩,
  ⟨3655755,3931733⟩,
  ⟨3655711,3931693⟩,
  ⟨3655668,3931653⟩,
  ⟨3655624,3931613⟩,
  ⟨3655580,3931573⟩,
  ⟨3655536,3931533⟩,
  ⟨3655492,3931493⟩,
  ⟨3655448,3931453⟩,
  ⟨3655404,3931413⟩,
  ⟨3655360,3931373⟩,
  ⟨3655317,3931333⟩,
  ⟨3655273,3931293⟩,
  ⟨3655229,3931253⟩,
  ⟨3655185,3931213⟩,
  ⟨3655141,3931173⟩,
  ⟨3655097,3931133⟩,
  ⟨3655054,3931093⟩,
  ⟨3655010,3931053⟩
]

theorem screenB564600Block12000_12032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12000 screenB564600Boundary12032 screenB564600Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12000 screenB564600Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12032_12064 : List CellEndpoint := [
  ⟨3654966,3931013⟩,
  ⟨3654922,3930973⟩,
  ⟨3654878,3930933⟩,
  ⟨3654834,3930893⟩,
  ⟨3654791,3930853⟩,
  ⟨3654747,3930813⟩,
  ⟨3654703,3930773⟩,
  ⟨3654659,3930734⟩,
  ⟨3654615,3930694⟩,
  ⟨3654572,3930654⟩,
  ⟨3654528,3930614⟩,
  ⟨3654484,3930574⟩,
  ⟨3654440,3930534⟩,
  ⟨3654396,3930494⟩,
  ⟨3654353,3930454⟩,
  ⟨3654309,3930414⟩,
  ⟨3654265,3930374⟩,
  ⟨3654221,3930334⟩,
  ⟨3654177,3930294⟩,
  ⟨3654134,3930255⟩,
  ⟨3654090,3930215⟩,
  ⟨3654046,3930175⟩,
  ⟨3654002,3930135⟩,
  ⟨3653959,3930095⟩,
  ⟨3653915,3930055⟩,
  ⟨3653871,3930015⟩,
  ⟨3653827,3929975⟩,
  ⟨3653784,3929935⟩,
  ⟨3653740,3929896⟩,
  ⟨3653696,3929856⟩,
  ⟨3653652,3929816⟩,
  ⟨3653609,3929776⟩
]

theorem screenB564600Block12032_12064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12032 screenB564600Boundary12064 screenB564600Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12032 screenB564600Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12064_12096 : List CellEndpoint := [
  ⟨3653565,3929736⟩,
  ⟨3653521,3929696⟩,
  ⟨3653477,3929656⟩,
  ⟨3653434,3929616⟩,
  ⟨3653390,3929577⟩,
  ⟨3653346,3929537⟩,
  ⟨3653302,3929497⟩,
  ⟨3653259,3929457⟩,
  ⟨3653215,3929417⟩,
  ⟨3653171,3929377⟩,
  ⟨3653128,3929338⟩,
  ⟨3653084,3929298⟩,
  ⟨3653040,3929258⟩,
  ⟨3652996,3929218⟩,
  ⟨3652953,3929178⟩,
  ⟨3652909,3929138⟩,
  ⟨3652865,3929099⟩,
  ⟨3652822,3929059⟩,
  ⟨3652778,3929019⟩,
  ⟨3652734,3928979⟩,
  ⟨3652690,3928939⟩,
  ⟨3652647,3928900⟩,
  ⟨3652603,3928860⟩,
  ⟨3652559,3928820⟩,
  ⟨3652516,3928780⟩,
  ⟨3652472,3928740⟩,
  ⟨3652428,3928701⟩,
  ⟨3652385,3928661⟩,
  ⟨3652341,3928621⟩,
  ⟨3652297,3928581⟩,
  ⟨3652254,3928541⟩,
  ⟨3652210,3928502⟩
]

theorem screenB564600Block12064_12096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12064 screenB564600Boundary12096 screenB564600Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12064 screenB564600Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12096_12128 : List CellEndpoint := [
  ⟨3652166,3928462⟩,
  ⟨3652123,3928422⟩,
  ⟨3652079,3928382⟩,
  ⟨3652035,3928343⟩,
  ⟨3651992,3928303⟩,
  ⟨3651948,3928263⟩,
  ⟨3651905,3928223⟩,
  ⟨3651861,3928184⟩,
  ⟨3651817,3928144⟩,
  ⟨3651774,3928104⟩,
  ⟨3651730,3928064⟩,
  ⟨3651686,3928025⟩,
  ⟨3651643,3927985⟩,
  ⟨3651599,3927945⟩,
  ⟨3651556,3927905⟩,
  ⟨3651512,3927866⟩,
  ⟨3651468,3927826⟩,
  ⟨3651425,3927786⟩,
  ⟨3651381,3927746⟩,
  ⟨3651338,3927707⟩,
  ⟨3651294,3927667⟩,
  ⟨3651250,3927627⟩,
  ⟨3651207,3927588⟩,
  ⟨3651163,3927548⟩,
  ⟨3651120,3927508⟩,
  ⟨3651076,3927469⟩,
  ⟨3651032,3927429⟩,
  ⟨3650989,3927389⟩,
  ⟨3650945,3927349⟩,
  ⟨3650902,3927310⟩,
  ⟨3650858,3927270⟩,
  ⟨3650815,3927230⟩
]

theorem screenB564600Block12096_12128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12096 screenB564600Boundary12128 screenB564600Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12096 screenB564600Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12128_12160 : List CellEndpoint := [
  ⟨3650771,3927191⟩,
  ⟨3650727,3927151⟩,
  ⟨3650684,3927111⟩,
  ⟨3650640,3927072⟩,
  ⟨3650597,3927032⟩,
  ⟨3650553,3926992⟩,
  ⟨3650510,3926953⟩,
  ⟨3650466,3926913⟩,
  ⟨3650423,3926873⟩,
  ⟨3650379,3926834⟩,
  ⟨3650336,3926794⟩,
  ⟨3650292,3926754⟩,
  ⟨3650249,3926715⟩,
  ⟨3650205,3926675⟩,
  ⟨3650161,3926636⟩,
  ⟨3650118,3926596⟩,
  ⟨3650074,3926556⟩,
  ⟨3650031,3926517⟩,
  ⟨3649987,3926477⟩,
  ⟨3649944,3926437⟩,
  ⟨3649900,3926398⟩,
  ⟨3649857,3926358⟩,
  ⟨3649813,3926319⟩,
  ⟨3649770,3926279⟩,
  ⟨3649726,3926239⟩,
  ⟨3649683,3926200⟩,
  ⟨3649639,3926160⟩,
  ⟨3649596,3926120⟩,
  ⟨3649552,3926081⟩,
  ⟨3649509,3926041⟩,
  ⟨3649466,3926002⟩,
  ⟨3649422,3925962⟩
]

theorem screenB564600Block12128_12160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12128 screenB564600Boundary12160 screenB564600Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12128 screenB564600Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12160_12192 : List CellEndpoint := [
  ⟨3649379,3925923⟩,
  ⟨3649335,3925883⟩,
  ⟨3649292,3925843⟩,
  ⟨3649248,3925804⟩,
  ⟨3649205,3925764⟩,
  ⟨3649161,3925725⟩,
  ⟨3649118,3925685⟩,
  ⟨3649074,3925646⟩,
  ⟨3649031,3925606⟩,
  ⟨3648988,3925566⟩,
  ⟨3648944,3925527⟩,
  ⟨3648901,3925487⟩,
  ⟨3648857,3925448⟩,
  ⟨3648814,3925408⟩,
  ⟨3648770,3925369⟩,
  ⟨3648727,3925329⟩,
  ⟨3648684,3925290⟩,
  ⟨3648640,3925250⟩,
  ⟨3648597,3925210⟩,
  ⟨3648553,3925171⟩,
  ⟨3648510,3925131⟩,
  ⟨3648466,3925092⟩,
  ⟨3648423,3925052⟩,
  ⟨3648380,3925013⟩,
  ⟨3648336,3924973⟩,
  ⟨3648293,3924934⟩,
  ⟨3648250,3924894⟩,
  ⟨3648206,3924855⟩,
  ⟨3648163,3924815⟩,
  ⟨3648119,3924776⟩,
  ⟨3648076,3924736⟩,
  ⟨3648033,3924697⟩
]

theorem screenB564600Block12160_12192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12160 screenB564600Boundary12192 screenB564600Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12160 screenB564600Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12192_12224 : List CellEndpoint := [
  ⟨3647989,3924657⟩,
  ⟨3647946,3924618⟩,
  ⟨3647902,3924578⟩,
  ⟨3647859,3924539⟩,
  ⟨3647816,3924499⟩,
  ⟨3647772,3924460⟩,
  ⟨3647729,3924420⟩,
  ⟨3647686,3924381⟩,
  ⟨3647642,3924341⟩,
  ⟨3647599,3924302⟩,
  ⟨3647556,3924263⟩,
  ⟨3647512,3924223⟩,
  ⟨3647469,3924184⟩,
  ⟨3647426,3924144⟩,
  ⟨3647382,3924105⟩,
  ⟨3647339,3924065⟩,
  ⟨3647296,3924026⟩,
  ⟨3647252,3923986⟩,
  ⟨3647209,3923947⟩,
  ⟨3647166,3923907⟩,
  ⟨3647122,3923868⟩,
  ⟨3647079,3923829⟩,
  ⟨3647036,3923789⟩,
  ⟨3646992,3923750⟩,
  ⟨3646949,3923710⟩,
  ⟨3646906,3923671⟩,
  ⟨3646862,3923632⟩,
  ⟨3646819,3923592⟩,
  ⟨3646776,3923553⟩,
  ⟨3646733,3923513⟩,
  ⟨3646689,3923474⟩,
  ⟨3646646,3923434⟩
]

theorem screenB564600Block12192_12224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12192 screenB564600Boundary12224 screenB564600Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12192 screenB564600Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12224_12256 : List CellEndpoint := [
  ⟨3646603,3923395⟩,
  ⟨3646559,3923356⟩,
  ⟨3646516,3923316⟩,
  ⟨3646473,3923277⟩,
  ⟨3646430,3923237⟩,
  ⟨3646386,3923198⟩,
  ⟨3646343,3923159⟩,
  ⟨3646300,3923119⟩,
  ⟨3646256,3923080⟩,
  ⟨3646213,3923041⟩,
  ⟨3646170,3923001⟩,
  ⟨3646127,3922962⟩,
  ⟨3646083,3922922⟩,
  ⟨3646040,3922883⟩,
  ⟨3645997,3922844⟩,
  ⟨3645954,3922804⟩,
  ⟨3645910,3922765⟩,
  ⟨3645867,3922726⟩,
  ⟨3645824,3922686⟩,
  ⟨3645781,3922647⟩,
  ⟨3645737,3922608⟩,
  ⟨3645694,3922568⟩,
  ⟨3645651,3922529⟩,
  ⟨3645608,3922490⟩,
  ⟨3645565,3922450⟩,
  ⟨3645521,3922411⟩,
  ⟨3645478,3922372⟩,
  ⟨3645435,3922332⟩,
  ⟨3645392,3922293⟩,
  ⟨3645348,3922254⟩,
  ⟨3645305,3922214⟩,
  ⟨3645262,3922175⟩
]

theorem screenB564600Block12224_12256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12224 screenB564600Boundary12256 screenB564600Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12224 screenB564600Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12256_12288 : List CellEndpoint := [
  ⟨3645219,3922136⟩,
  ⟨3645176,3922096⟩,
  ⟨3645132,3922057⟩,
  ⟨3645089,3922018⟩,
  ⟨3645046,3921979⟩,
  ⟨3645003,3921939⟩,
  ⟨3644960,3921900⟩,
  ⟨3644916,3921861⟩,
  ⟨3644873,3921821⟩,
  ⟨3644830,3921782⟩,
  ⟨3644787,3921743⟩,
  ⟨3644744,3921704⟩,
  ⟨3644701,3921664⟩,
  ⟨3644657,3921625⟩,
  ⟨3644614,3921586⟩,
  ⟨3644571,3921546⟩,
  ⟨3644528,3921507⟩,
  ⟨3644485,3921468⟩,
  ⟨3644442,3921429⟩,
  ⟨3644398,3921389⟩,
  ⟨3644355,3921350⟩,
  ⟨3644312,3921311⟩,
  ⟨3644269,3921272⟩,
  ⟨3644226,3921232⟩,
  ⟨3644183,3921193⟩,
  ⟨3644140,3921154⟩,
  ⟨3644097,3921115⟩,
  ⟨3644053,3921075⟩,
  ⟨3644010,3921036⟩,
  ⟨3643967,3920997⟩,
  ⟨3643924,3920958⟩,
  ⟨3643881,3920919⟩
]

theorem screenB564600Block12256_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12256 screenB564600Boundary12288 screenB564600Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12256 screenB564600Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11264_11328 : List CellEndpoint := screenB564600Rows11264_11296++screenB564600Rows11296_11328
theorem screenB564600Block11264_11328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary11328 screenB564600Rows11264_11328 :=
  screenB564600Block11264_11296.append screenB564600Block11296_11328

def screenB564600Rows11328_11392 : List CellEndpoint := screenB564600Rows11328_11360++screenB564600Rows11360_11392
theorem screenB564600Block11328_11392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11328 screenB564600Boundary11392 screenB564600Rows11328_11392 :=
  screenB564600Block11328_11360.append screenB564600Block11360_11392

def screenB564600Rows11264_11392 : List CellEndpoint := screenB564600Rows11264_11328++screenB564600Rows11328_11392
theorem screenB564600Block11264_11392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary11392 screenB564600Rows11264_11392 :=
  screenB564600Block11264_11328.append screenB564600Block11328_11392

def screenB564600Rows11392_11456 : List CellEndpoint := screenB564600Rows11392_11424++screenB564600Rows11424_11456
theorem screenB564600Block11392_11456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11392 screenB564600Boundary11456 screenB564600Rows11392_11456 :=
  screenB564600Block11392_11424.append screenB564600Block11424_11456

def screenB564600Rows11456_11520 : List CellEndpoint := screenB564600Rows11456_11488++screenB564600Rows11488_11520
theorem screenB564600Block11456_11520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11456 screenB564600Boundary11520 screenB564600Rows11456_11520 :=
  screenB564600Block11456_11488.append screenB564600Block11488_11520

def screenB564600Rows11392_11520 : List CellEndpoint := screenB564600Rows11392_11456++screenB564600Rows11456_11520
theorem screenB564600Block11392_11520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11392 screenB564600Boundary11520 screenB564600Rows11392_11520 :=
  screenB564600Block11392_11456.append screenB564600Block11456_11520

def screenB564600Rows11264_11520 : List CellEndpoint := screenB564600Rows11264_11392++screenB564600Rows11392_11520
theorem screenB564600Block11264_11520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary11520 screenB564600Rows11264_11520 :=
  screenB564600Block11264_11392.append screenB564600Block11392_11520

def screenB564600Rows11520_11584 : List CellEndpoint := screenB564600Rows11520_11552++screenB564600Rows11552_11584
theorem screenB564600Block11520_11584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11520 screenB564600Boundary11584 screenB564600Rows11520_11584 :=
  screenB564600Block11520_11552.append screenB564600Block11552_11584

def screenB564600Rows11584_11648 : List CellEndpoint := screenB564600Rows11584_11616++screenB564600Rows11616_11648
theorem screenB564600Block11584_11648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11584 screenB564600Boundary11648 screenB564600Rows11584_11648 :=
  screenB564600Block11584_11616.append screenB564600Block11616_11648

def screenB564600Rows11520_11648 : List CellEndpoint := screenB564600Rows11520_11584++screenB564600Rows11584_11648
theorem screenB564600Block11520_11648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11520 screenB564600Boundary11648 screenB564600Rows11520_11648 :=
  screenB564600Block11520_11584.append screenB564600Block11584_11648

def screenB564600Rows11648_11712 : List CellEndpoint := screenB564600Rows11648_11680++screenB564600Rows11680_11712
theorem screenB564600Block11648_11712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11648 screenB564600Boundary11712 screenB564600Rows11648_11712 :=
  screenB564600Block11648_11680.append screenB564600Block11680_11712

def screenB564600Rows11712_11776 : List CellEndpoint := screenB564600Rows11712_11744++screenB564600Rows11744_11776
theorem screenB564600Block11712_11776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11712 screenB564600Boundary11776 screenB564600Rows11712_11776 :=
  screenB564600Block11712_11744.append screenB564600Block11744_11776

def screenB564600Rows11648_11776 : List CellEndpoint := screenB564600Rows11648_11712++screenB564600Rows11712_11776
theorem screenB564600Block11648_11776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11648 screenB564600Boundary11776 screenB564600Rows11648_11776 :=
  screenB564600Block11648_11712.append screenB564600Block11712_11776

def screenB564600Rows11520_11776 : List CellEndpoint := screenB564600Rows11520_11648++screenB564600Rows11648_11776
theorem screenB564600Block11520_11776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11520 screenB564600Boundary11776 screenB564600Rows11520_11776 :=
  screenB564600Block11520_11648.append screenB564600Block11648_11776

def screenB564600Rows11264_11776 : List CellEndpoint := screenB564600Rows11264_11520++screenB564600Rows11520_11776
theorem screenB564600Block11264_11776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary11776 screenB564600Rows11264_11776 :=
  screenB564600Block11264_11520.append screenB564600Block11520_11776

def screenB564600Rows11776_11840 : List CellEndpoint := screenB564600Rows11776_11808++screenB564600Rows11808_11840
theorem screenB564600Block11776_11840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11776 screenB564600Boundary11840 screenB564600Rows11776_11840 :=
  screenB564600Block11776_11808.append screenB564600Block11808_11840

def screenB564600Rows11840_11904 : List CellEndpoint := screenB564600Rows11840_11872++screenB564600Rows11872_11904
theorem screenB564600Block11840_11904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11840 screenB564600Boundary11904 screenB564600Rows11840_11904 :=
  screenB564600Block11840_11872.append screenB564600Block11872_11904

def screenB564600Rows11776_11904 : List CellEndpoint := screenB564600Rows11776_11840++screenB564600Rows11840_11904
theorem screenB564600Block11776_11904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11776 screenB564600Boundary11904 screenB564600Rows11776_11904 :=
  screenB564600Block11776_11840.append screenB564600Block11840_11904

def screenB564600Rows11904_11968 : List CellEndpoint := screenB564600Rows11904_11936++screenB564600Rows11936_11968
theorem screenB564600Block11904_11968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11904 screenB564600Boundary11968 screenB564600Rows11904_11968 :=
  screenB564600Block11904_11936.append screenB564600Block11936_11968

def screenB564600Rows11968_12032 : List CellEndpoint := screenB564600Rows11968_12000++screenB564600Rows12000_12032
theorem screenB564600Block11968_12032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11968 screenB564600Boundary12032 screenB564600Rows11968_12032 :=
  screenB564600Block11968_12000.append screenB564600Block12000_12032

def screenB564600Rows11904_12032 : List CellEndpoint := screenB564600Rows11904_11968++screenB564600Rows11968_12032
theorem screenB564600Block11904_12032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11904 screenB564600Boundary12032 screenB564600Rows11904_12032 :=
  screenB564600Block11904_11968.append screenB564600Block11968_12032

def screenB564600Rows11776_12032 : List CellEndpoint := screenB564600Rows11776_11904++screenB564600Rows11904_12032
theorem screenB564600Block11776_12032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11776 screenB564600Boundary12032 screenB564600Rows11776_12032 :=
  screenB564600Block11776_11904.append screenB564600Block11904_12032

def screenB564600Rows12032_12096 : List CellEndpoint := screenB564600Rows12032_12064++screenB564600Rows12064_12096
theorem screenB564600Block12032_12096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12032 screenB564600Boundary12096 screenB564600Rows12032_12096 :=
  screenB564600Block12032_12064.append screenB564600Block12064_12096

def screenB564600Rows12096_12160 : List CellEndpoint := screenB564600Rows12096_12128++screenB564600Rows12128_12160
theorem screenB564600Block12096_12160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12096 screenB564600Boundary12160 screenB564600Rows12096_12160 :=
  screenB564600Block12096_12128.append screenB564600Block12128_12160

def screenB564600Rows12032_12160 : List CellEndpoint := screenB564600Rows12032_12096++screenB564600Rows12096_12160
theorem screenB564600Block12032_12160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12032 screenB564600Boundary12160 screenB564600Rows12032_12160 :=
  screenB564600Block12032_12096.append screenB564600Block12096_12160

def screenB564600Rows12160_12224 : List CellEndpoint := screenB564600Rows12160_12192++screenB564600Rows12192_12224
theorem screenB564600Block12160_12224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12160 screenB564600Boundary12224 screenB564600Rows12160_12224 :=
  screenB564600Block12160_12192.append screenB564600Block12192_12224

def screenB564600Rows12224_12288 : List CellEndpoint := screenB564600Rows12224_12256++screenB564600Rows12256_12288
theorem screenB564600Block12224_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12224 screenB564600Boundary12288 screenB564600Rows12224_12288 :=
  screenB564600Block12224_12256.append screenB564600Block12256_12288

def screenB564600Rows12160_12288 : List CellEndpoint := screenB564600Rows12160_12224++screenB564600Rows12224_12288
theorem screenB564600Block12160_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12160 screenB564600Boundary12288 screenB564600Rows12160_12288 :=
  screenB564600Block12160_12224.append screenB564600Block12224_12288

def screenB564600Rows12032_12288 : List CellEndpoint := screenB564600Rows12032_12160++screenB564600Rows12160_12288
theorem screenB564600Block12032_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12032 screenB564600Boundary12288 screenB564600Rows12032_12288 :=
  screenB564600Block12032_12160.append screenB564600Block12160_12288

def screenB564600Rows11776_12288 : List CellEndpoint := screenB564600Rows11776_12032++screenB564600Rows12032_12288
theorem screenB564600Block11776_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11776 screenB564600Boundary12288 screenB564600Rows11776_12288 :=
  screenB564600Block11776_12032.append screenB564600Block12032_12288

def screenB564600Rows11264_12288 : List CellEndpoint := screenB564600Rows11264_11776++screenB564600Rows11776_12288
theorem screenB564600Block11264_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11264 screenB564600Boundary12288 screenB564600Rows11264_12288 :=
  screenB564600Block11264_11776.append screenB564600Block11776_12288

end V8.RealModel.ScreenGrid
