import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows07168_07200 : List CellEndpoint := [
  ⟨3495103,3778757⟩,
  ⟨3495029,3778688⟩,
  ⟨3494954,3778618⟩,
  ⟨3494879,3778549⟩,
  ⟨3494804,3778479⟩,
  ⟨3494729,3778410⟩,
  ⟨3494654,3778341⟩,
  ⟨3494580,3778271⟩,
  ⟨3494505,3778202⟩,
  ⟨3494430,3778132⟩,
  ⟨3494355,3778063⟩,
  ⟨3494281,3777993⟩,
  ⟨3494206,3777924⟩,
  ⟨3494131,3777855⟩,
  ⟨3494056,3777785⟩,
  ⟨3493982,3777716⟩,
  ⟨3493907,3777647⟩,
  ⟨3493832,3777577⟩,
  ⟨3493757,3777508⟩,
  ⟨3493683,3777439⟩,
  ⟨3493608,3777369⟩,
  ⟨3493533,3777300⟩,
  ⟨3493459,3777231⟩,
  ⟨3493384,3777161⟩,
  ⟨3493309,3777092⟩,
  ⟨3493235,3777023⟩,
  ⟨3493160,3776953⟩,
  ⟨3493085,3776884⟩,
  ⟨3493011,3776815⟩,
  ⟨3492936,3776746⟩,
  ⟨3492862,3776676⟩,
  ⟨3492787,3776607⟩
]

theorem screenA118500Block07168_07200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary07200 screenA118500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7168 screenA118500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07200_07232 : List CellEndpoint := [
  ⟨3492712,3776538⟩,
  ⟨3492638,3776469⟩,
  ⟨3492563,3776400⟩,
  ⟨3492489,3776330⟩,
  ⟨3492414,3776261⟩,
  ⟨3492340,3776192⟩,
  ⟨3492265,3776123⟩,
  ⟨3492191,3776054⟩,
  ⟨3492116,3775985⟩,
  ⟨3492042,3775915⟩,
  ⟨3491967,3775846⟩,
  ⟨3491893,3775777⟩,
  ⟨3491818,3775708⟩,
  ⟨3491744,3775639⟩,
  ⟨3491669,3775570⟩,
  ⟨3491595,3775501⟩,
  ⟨3491520,3775432⟩,
  ⟨3491446,3775363⟩,
  ⟨3491371,3775293⟩,
  ⟨3491297,3775224⟩,
  ⟨3491223,3775155⟩,
  ⟨3491148,3775086⟩,
  ⟨3491074,3775017⟩,
  ⟨3490999,3774948⟩,
  ⟨3490925,3774879⟩,
  ⟨3490851,3774810⟩,
  ⟨3490776,3774741⟩,
  ⟨3490702,3774672⟩,
  ⟨3490628,3774603⟩,
  ⟨3490553,3774534⟩,
  ⟨3490479,3774465⟩,
  ⟨3490405,3774396⟩
]

theorem screenA118500Block07200_07232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07200 screenA118500Boundary07232 screenA118500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7200 screenA118500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07232_07264 : List CellEndpoint := [
  ⟨3490330,3774327⟩,
  ⟨3490256,3774258⟩,
  ⟨3490182,3774189⟩,
  ⟨3490107,3774121⟩,
  ⟨3490033,3774052⟩,
  ⟨3489959,3773983⟩,
  ⟨3489885,3773914⟩,
  ⟨3489810,3773845⟩,
  ⟨3489736,3773776⟩,
  ⟨3489662,3773707⟩,
  ⟨3489588,3773638⟩,
  ⟨3489513,3773569⟩,
  ⟨3489439,3773501⟩,
  ⟨3489365,3773432⟩,
  ⟨3489291,3773363⟩,
  ⟨3489217,3773294⟩,
  ⟨3489142,3773225⟩,
  ⟨3489068,3773156⟩,
  ⟨3488994,3773088⟩,
  ⟨3488920,3773019⟩,
  ⟨3488846,3772950⟩,
  ⟨3488772,3772881⟩,
  ⟨3488698,3772813⟩,
  ⟨3488623,3772744⟩,
  ⟨3488549,3772675⟩,
  ⟨3488475,3772606⟩,
  ⟨3488401,3772538⟩,
  ⟨3488327,3772469⟩,
  ⟨3488253,3772400⟩,
  ⟨3488179,3772331⟩,
  ⟨3488105,3772263⟩,
  ⟨3488031,3772194⟩
]

theorem screenA118500Block07232_07264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07232 screenA118500Boundary07264 screenA118500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7232 screenA118500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07264_07296 : List CellEndpoint := [
  ⟨3487957,3772125⟩,
  ⟨3487883,3772057⟩,
  ⟨3487809,3771988⟩,
  ⟨3487735,3771919⟩,
  ⟨3487661,3771851⟩,
  ⟨3487587,3771782⟩,
  ⟨3487513,3771713⟩,
  ⟨3487439,3771645⟩,
  ⟨3487365,3771576⟩,
  ⟨3487291,3771508⟩,
  ⟨3487217,3771439⟩,
  ⟨3487143,3771370⟩,
  ⟨3487069,3771302⟩,
  ⟨3486995,3771233⟩,
  ⟨3486921,3771165⟩,
  ⟨3486847,3771096⟩,
  ⟨3486773,3771027⟩,
  ⟨3486700,3770959⟩,
  ⟨3486626,3770890⟩,
  ⟨3486552,3770822⟩,
  ⟨3486478,3770753⟩,
  ⟨3486404,3770685⟩,
  ⟨3486330,3770616⟩,
  ⟨3486256,3770548⟩,
  ⟨3486183,3770479⟩,
  ⟨3486109,3770411⟩,
  ⟨3486035,3770342⟩,
  ⟨3485961,3770274⟩,
  ⟨3485887,3770205⟩,
  ⟨3485814,3770137⟩,
  ⟨3485740,3770069⟩,
  ⟨3485666,3770000⟩
]

theorem screenA118500Block07264_07296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07264 screenA118500Boundary07296 screenA118500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7264 screenA118500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07296_07328 : List CellEndpoint := [
  ⟨3485592,3769932⟩,
  ⟨3485519,3769863⟩,
  ⟨3485445,3769795⟩,
  ⟨3485371,3769727⟩,
  ⟨3485297,3769658⟩,
  ⟨3485224,3769590⟩,
  ⟨3485150,3769521⟩,
  ⟨3485076,3769453⟩,
  ⟨3485003,3769385⟩,
  ⟨3484929,3769316⟩,
  ⟨3484855,3769248⟩,
  ⟨3484782,3769180⟩,
  ⟨3484708,3769111⟩,
  ⟨3484634,3769043⟩,
  ⟨3484561,3768975⟩,
  ⟨3484487,3768906⟩,
  ⟨3484413,3768838⟩,
  ⟨3484340,3768770⟩,
  ⟨3484266,3768702⟩,
  ⟨3484192,3768633⟩,
  ⟨3484119,3768565⟩,
  ⟨3484045,3768497⟩,
  ⟨3483972,3768429⟩,
  ⟨3483898,3768360⟩,
  ⟨3483825,3768292⟩,
  ⟨3483751,3768224⟩,
  ⟨3483677,3768156⟩,
  ⟨3483604,3768088⟩,
  ⟨3483530,3768019⟩,
  ⟨3483457,3767951⟩,
  ⟨3483383,3767883⟩,
  ⟨3483310,3767815⟩
]

theorem screenA118500Block07296_07328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07296 screenA118500Boundary07328 screenA118500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7296 screenA118500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07328_07360 : List CellEndpoint := [
  ⟨3483236,3767747⟩,
  ⟨3483163,3767679⟩,
  ⟨3483089,3767610⟩,
  ⟨3483016,3767542⟩,
  ⟨3482942,3767474⟩,
  ⟨3482869,3767406⟩,
  ⟨3482796,3767338⟩,
  ⟨3482722,3767270⟩,
  ⟨3482649,3767202⟩,
  ⟨3482575,3767134⟩,
  ⟨3482502,3767066⟩,
  ⟨3482428,3766998⟩,
  ⟨3482355,3766929⟩,
  ⟨3482282,3766861⟩,
  ⟨3482208,3766793⟩,
  ⟨3482135,3766725⟩,
  ⟨3482062,3766657⟩,
  ⟨3481988,3766589⟩,
  ⟨3481915,3766521⟩,
  ⟨3481842,3766453⟩,
  ⟨3481768,3766385⟩,
  ⟨3481695,3766317⟩,
  ⟨3481622,3766249⟩,
  ⟨3481548,3766181⟩,
  ⟨3481475,3766113⟩,
  ⟨3481402,3766045⟩,
  ⟨3481328,3765978⟩,
  ⟨3481255,3765910⟩,
  ⟨3481182,3765842⟩,
  ⟨3481109,3765774⟩,
  ⟨3481035,3765706⟩,
  ⟨3480962,3765638⟩
]

theorem screenA118500Block07328_07360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07328 screenA118500Boundary07360 screenA118500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7328 screenA118500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07360_07392 : List CellEndpoint := [
  ⟨3480889,3765570⟩,
  ⟨3480816,3765502⟩,
  ⟨3480742,3765434⟩,
  ⟨3480669,3765366⟩,
  ⟨3480596,3765299⟩,
  ⟨3480523,3765231⟩,
  ⟨3480450,3765163⟩,
  ⟨3480377,3765095⟩,
  ⟨3480303,3765027⟩,
  ⟨3480230,3764959⟩,
  ⟨3480157,3764892⟩,
  ⟨3480084,3764824⟩,
  ⟨3480011,3764756⟩,
  ⟨3479938,3764688⟩,
  ⟨3479865,3764620⟩,
  ⟨3479791,3764553⟩,
  ⟨3479718,3764485⟩,
  ⟨3479645,3764417⟩,
  ⟨3479572,3764349⟩,
  ⟨3479499,3764282⟩,
  ⟨3479426,3764214⟩,
  ⟨3479353,3764146⟩,
  ⟨3479280,3764078⟩,
  ⟨3479207,3764011⟩,
  ⟨3479134,3763943⟩,
  ⟨3479061,3763875⟩,
  ⟨3478988,3763808⟩,
  ⟨3478915,3763740⟩,
  ⟨3478842,3763672⟩,
  ⟨3478769,3763605⟩,
  ⟨3478696,3763537⟩,
  ⟨3478623,3763469⟩
]

theorem screenA118500Block07360_07392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07360 screenA118500Boundary07392 screenA118500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7360 screenA118500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07392_07424 : List CellEndpoint := [
  ⟨3478550,3763402⟩,
  ⟨3478477,3763334⟩,
  ⟨3478404,3763266⟩,
  ⟨3478331,3763199⟩,
  ⟨3478258,3763131⟩,
  ⟨3478185,3763064⟩,
  ⟨3478112,3762996⟩,
  ⟨3478040,3762928⟩,
  ⟨3477967,3762861⟩,
  ⟨3477894,3762793⟩,
  ⟨3477821,3762726⟩,
  ⟨3477748,3762658⟩,
  ⟨3477675,3762591⟩,
  ⟨3477602,3762523⟩,
  ⟨3477529,3762456⟩,
  ⟨3477457,3762388⟩,
  ⟨3477384,3762321⟩,
  ⟨3477311,3762253⟩,
  ⟨3477238,3762186⟩,
  ⟨3477165,3762118⟩,
  ⟨3477092,3762051⟩,
  ⟨3477020,3761983⟩,
  ⟨3476947,3761916⟩,
  ⟨3476874,3761848⟩,
  ⟨3476801,3761781⟩,
  ⟨3476729,3761713⟩,
  ⟨3476656,3761646⟩,
  ⟨3476583,3761579⟩,
  ⟨3476510,3761511⟩,
  ⟨3476438,3761444⟩,
  ⟨3476365,3761376⟩,
  ⟨3476292,3761309⟩
]

theorem screenA118500Block07392_07424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07392 screenA118500Boundary07424 screenA118500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7392 screenA118500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07424_07456 : List CellEndpoint := [
  ⟨3476220,3761242⟩,
  ⟨3476147,3761174⟩,
  ⟨3476074,3761107⟩,
  ⟨3476002,3761040⟩,
  ⟨3475929,3760972⟩,
  ⟨3475856,3760905⟩,
  ⟨3475784,3760838⟩,
  ⟨3475711,3760770⟩,
  ⟨3475638,3760703⟩,
  ⟨3475566,3760636⟩,
  ⟨3475493,3760568⟩,
  ⟨3475420,3760501⟩,
  ⟨3475348,3760434⟩,
  ⟨3475275,3760366⟩,
  ⟨3475203,3760299⟩,
  ⟨3475130,3760232⟩,
  ⟨3475057,3760165⟩,
  ⟨3474985,3760097⟩,
  ⟨3474912,3760030⟩,
  ⟨3474840,3759963⟩,
  ⟨3474767,3759896⟩,
  ⟨3474695,3759829⟩,
  ⟨3474622,3759761⟩,
  ⟨3474550,3759694⟩,
  ⟨3474477,3759627⟩,
  ⟨3474405,3759560⟩,
  ⟨3474332,3759493⟩,
  ⟨3474260,3759425⟩,
  ⟨3474187,3759358⟩,
  ⟨3474115,3759291⟩,
  ⟨3474042,3759224⟩,
  ⟨3473970,3759157⟩
]

theorem screenA118500Block07424_07456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07424 screenA118500Boundary07456 screenA118500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7424 screenA118500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07456_07488 : List CellEndpoint := [
  ⟨3473898,3759090⟩,
  ⟨3473825,3759023⟩,
  ⟨3473753,3758956⟩,
  ⟨3473680,3758888⟩,
  ⟨3473608,3758821⟩,
  ⟨3473535,3758754⟩,
  ⟨3473463,3758687⟩,
  ⟨3473391,3758620⟩,
  ⟨3473318,3758553⟩,
  ⟨3473246,3758486⟩,
  ⟨3473174,3758419⟩,
  ⟨3473101,3758352⟩,
  ⟨3473029,3758285⟩,
  ⟨3472957,3758218⟩,
  ⟨3472884,3758151⟩,
  ⟨3472812,3758084⟩,
  ⟨3472740,3758017⟩,
  ⟨3472667,3757950⟩,
  ⟨3472595,3757883⟩,
  ⟨3472523,3757816⟩,
  ⟨3472450,3757749⟩,
  ⟨3472378,3757682⟩,
  ⟨3472306,3757615⟩,
  ⟨3472234,3757548⟩,
  ⟨3472161,3757481⟩,
  ⟨3472089,3757414⟩,
  ⟨3472017,3757347⟩,
  ⟨3471945,3757280⟩,
  ⟨3471872,3757214⟩,
  ⟨3471800,3757147⟩,
  ⟨3471728,3757080⟩,
  ⟨3471656,3757013⟩
]

theorem screenA118500Block07456_07488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07456 screenA118500Boundary07488 screenA118500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7456 screenA118500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07488_07520 : List CellEndpoint := [
  ⟨3471584,3756946⟩,
  ⟨3471511,3756879⟩,
  ⟨3471439,3756812⟩,
  ⟨3471367,3756745⟩,
  ⟨3471295,3756679⟩,
  ⟨3471223,3756612⟩,
  ⟨3471151,3756545⟩,
  ⟨3471079,3756478⟩,
  ⟨3471006,3756411⟩,
  ⟨3470934,3756345⟩,
  ⟨3470862,3756278⟩,
  ⟨3470790,3756211⟩,
  ⟨3470718,3756144⟩,
  ⟨3470646,3756077⟩,
  ⟨3470574,3756011⟩,
  ⟨3470502,3755944⟩,
  ⟨3470430,3755877⟩,
  ⟨3470358,3755810⟩,
  ⟨3470286,3755744⟩,
  ⟨3470214,3755677⟩,
  ⟨3470142,3755610⟩,
  ⟨3470070,3755544⟩,
  ⟨3469998,3755477⟩,
  ⟨3469926,3755410⟩,
  ⟨3469854,3755343⟩,
  ⟨3469782,3755277⟩,
  ⟨3469710,3755210⟩,
  ⟨3469638,3755143⟩,
  ⟨3469566,3755077⟩,
  ⟨3469494,3755010⟩,
  ⟨3469422,3754944⟩,
  ⟨3469350,3754877⟩
]

theorem screenA118500Block07488_07520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07488 screenA118500Boundary07520 screenA118500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7488 screenA118500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07520_07552 : List CellEndpoint := [
  ⟨3469278,3754810⟩,
  ⟨3469206,3754744⟩,
  ⟨3469134,3754677⟩,
  ⟨3469062,3754610⟩,
  ⟨3468990,3754544⟩,
  ⟨3468918,3754477⟩,
  ⟨3468847,3754411⟩,
  ⟨3468775,3754344⟩,
  ⟨3468703,3754278⟩,
  ⟨3468631,3754211⟩,
  ⟨3468559,3754145⟩,
  ⟨3468487,3754078⟩,
  ⟨3468416,3754011⟩,
  ⟨3468344,3753945⟩,
  ⟨3468272,3753878⟩,
  ⟨3468200,3753812⟩,
  ⟨3468128,3753745⟩,
  ⟨3468056,3753679⟩,
  ⟨3467985,3753612⟩,
  ⟨3467913,3753546⟩,
  ⟨3467841,3753480⟩,
  ⟨3467769,3753413⟩,
  ⟨3467698,3753347⟩,
  ⟨3467626,3753280⟩,
  ⟨3467554,3753214⟩,
  ⟨3467482,3753147⟩,
  ⟨3467411,3753081⟩,
  ⟨3467339,3753015⟩,
  ⟨3467267,3752948⟩,
  ⟨3467196,3752882⟩,
  ⟨3467124,3752815⟩,
  ⟨3467052,3752749⟩
]

theorem screenA118500Block07520_07552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07520 screenA118500Boundary07552 screenA118500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7520 screenA118500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07552_07584 : List CellEndpoint := [
  ⟨3466981,3752683⟩,
  ⟨3466909,3752616⟩,
  ⟨3466837,3752550⟩,
  ⟨3466766,3752484⟩,
  ⟨3466694,3752417⟩,
  ⟨3466622,3752351⟩,
  ⟨3466551,3752285⟩,
  ⟨3466479,3752218⟩,
  ⟨3466407,3752152⟩,
  ⟨3466336,3752086⟩,
  ⟨3466264,3752019⟩,
  ⟨3466193,3751953⟩,
  ⟨3466121,3751887⟩,
  ⟨3466050,3751820⟩,
  ⟨3465978,3751754⟩,
  ⟨3465906,3751688⟩,
  ⟨3465835,3751622⟩,
  ⟨3465763,3751555⟩,
  ⟨3465692,3751489⟩,
  ⟨3465620,3751423⟩,
  ⟨3465549,3751357⟩,
  ⟨3465477,3751291⟩,
  ⟨3465406,3751224⟩,
  ⟨3465334,3751158⟩,
  ⟨3465263,3751092⟩,
  ⟨3465191,3751026⟩,
  ⟨3465120,3750960⟩,
  ⟨3465048,3750893⟩,
  ⟨3464977,3750827⟩,
  ⟨3464906,3750761⟩,
  ⟨3464834,3750695⟩,
  ⟨3464763,3750629⟩
]

theorem screenA118500Block07552_07584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07552 screenA118500Boundary07584 screenA118500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7552 screenA118500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07584_07616 : List CellEndpoint := [
  ⟨3464691,3750563⟩,
  ⟨3464620,3750497⟩,
  ⟨3464548,3750431⟩,
  ⟨3464477,3750364⟩,
  ⟨3464406,3750298⟩,
  ⟨3464334,3750232⟩,
  ⟨3464263,3750166⟩,
  ⟨3464191,3750100⟩,
  ⟨3464120,3750034⟩,
  ⟨3464049,3749968⟩,
  ⟨3463977,3749902⟩,
  ⟨3463906,3749836⟩,
  ⟨3463835,3749770⟩,
  ⟨3463763,3749704⟩,
  ⟨3463692,3749638⟩,
  ⟨3463621,3749572⟩,
  ⟨3463549,3749506⟩,
  ⟨3463478,3749440⟩,
  ⟨3463407,3749374⟩,
  ⟨3463336,3749308⟩,
  ⟨3463264,3749242⟩,
  ⟨3463193,3749176⟩,
  ⟨3463122,3749110⟩,
  ⟨3463051,3749044⟩,
  ⟨3462979,3748978⟩,
  ⟨3462908,3748912⟩,
  ⟨3462837,3748846⟩,
  ⟨3462766,3748780⟩,
  ⟨3462694,3748714⟩,
  ⟨3462623,3748649⟩,
  ⟨3462552,3748583⟩,
  ⟨3462481,3748517⟩
]

theorem screenA118500Block07584_07616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07584 screenA118500Boundary07616 screenA118500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7584 screenA118500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07616_07648 : List CellEndpoint := [
  ⟨3462410,3748451⟩,
  ⟨3462339,3748385⟩,
  ⟨3462267,3748319⟩,
  ⟨3462196,3748253⟩,
  ⟨3462125,3748187⟩,
  ⟨3462054,3748122⟩,
  ⟨3461983,3748056⟩,
  ⟨3461912,3747990⟩,
  ⟨3461841,3747924⟩,
  ⟨3461770,3747858⟩,
  ⟨3461698,3747792⟩,
  ⟨3461627,3747727⟩,
  ⟨3461556,3747661⟩,
  ⟨3461485,3747595⟩,
  ⟨3461414,3747529⟩,
  ⟨3461343,3747464⟩,
  ⟨3461272,3747398⟩,
  ⟨3461201,3747332⟩,
  ⟨3461130,3747266⟩,
  ⟨3461059,3747201⟩,
  ⟨3460988,3747135⟩,
  ⟨3460917,3747069⟩,
  ⟨3460846,3747003⟩,
  ⟨3460775,3746938⟩,
  ⟨3460704,3746872⟩,
  ⟨3460633,3746806⟩,
  ⟨3460562,3746741⟩,
  ⟨3460491,3746675⟩,
  ⟨3460420,3746609⟩,
  ⟨3460349,3746544⟩,
  ⟨3460278,3746478⟩,
  ⟨3460207,3746412⟩
]

theorem screenA118500Block07616_07648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07616 screenA118500Boundary07648 screenA118500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7616 screenA118500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07648_07680 : List CellEndpoint := [
  ⟨3460136,3746347⟩,
  ⟨3460065,3746281⟩,
  ⟨3459995,3746215⟩,
  ⟨3459924,3746150⟩,
  ⟨3459853,3746084⟩,
  ⟨3459782,3746019⟩,
  ⟨3459711,3745953⟩,
  ⟨3459640,3745887⟩,
  ⟨3459569,3745822⟩,
  ⟨3459498,3745756⟩,
  ⟨3459428,3745691⟩,
  ⟨3459357,3745625⟩,
  ⟨3459286,3745560⟩,
  ⟨3459215,3745494⟩,
  ⟨3459144,3745429⟩,
  ⟨3459073,3745363⟩,
  ⟨3459003,3745298⟩,
  ⟨3458932,3745232⟩,
  ⟨3458861,3745167⟩,
  ⟨3458790,3745101⟩,
  ⟨3458719,3745036⟩,
  ⟨3458649,3744970⟩,
  ⟨3458578,3744905⟩,
  ⟨3458507,3744839⟩,
  ⟨3458436,3744774⟩,
  ⟨3458366,3744708⟩,
  ⟨3458295,3744643⟩,
  ⟨3458224,3744577⟩,
  ⟨3458154,3744512⟩,
  ⟨3458083,3744447⟩,
  ⟨3458012,3744381⟩,
  ⟨3457941,3744316⟩
]

theorem screenA118500Block07648_07680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07648 screenA118500Boundary07680 screenA118500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7648 screenA118500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07168_07232 : List CellEndpoint := screenA118500Rows07168_07200++screenA118500Rows07200_07232
theorem screenA118500Block07168_07232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary07232 screenA118500Rows07168_07232 :=
  screenA118500Block07168_07200.append screenA118500Block07200_07232

def screenA118500Rows07232_07296 : List CellEndpoint := screenA118500Rows07232_07264++screenA118500Rows07264_07296
theorem screenA118500Block07232_07296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07232 screenA118500Boundary07296 screenA118500Rows07232_07296 :=
  screenA118500Block07232_07264.append screenA118500Block07264_07296

def screenA118500Rows07168_07296 : List CellEndpoint := screenA118500Rows07168_07232++screenA118500Rows07232_07296
theorem screenA118500Block07168_07296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary07296 screenA118500Rows07168_07296 :=
  screenA118500Block07168_07232.append screenA118500Block07232_07296

def screenA118500Rows07296_07360 : List CellEndpoint := screenA118500Rows07296_07328++screenA118500Rows07328_07360
theorem screenA118500Block07296_07360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07296 screenA118500Boundary07360 screenA118500Rows07296_07360 :=
  screenA118500Block07296_07328.append screenA118500Block07328_07360

def screenA118500Rows07360_07424 : List CellEndpoint := screenA118500Rows07360_07392++screenA118500Rows07392_07424
theorem screenA118500Block07360_07424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07360 screenA118500Boundary07424 screenA118500Rows07360_07424 :=
  screenA118500Block07360_07392.append screenA118500Block07392_07424

def screenA118500Rows07296_07424 : List CellEndpoint := screenA118500Rows07296_07360++screenA118500Rows07360_07424
theorem screenA118500Block07296_07424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07296 screenA118500Boundary07424 screenA118500Rows07296_07424 :=
  screenA118500Block07296_07360.append screenA118500Block07360_07424

def screenA118500Rows07168_07424 : List CellEndpoint := screenA118500Rows07168_07296++screenA118500Rows07296_07424
theorem screenA118500Block07168_07424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary07424 screenA118500Rows07168_07424 :=
  screenA118500Block07168_07296.append screenA118500Block07296_07424

def screenA118500Rows07424_07488 : List CellEndpoint := screenA118500Rows07424_07456++screenA118500Rows07456_07488
theorem screenA118500Block07424_07488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07424 screenA118500Boundary07488 screenA118500Rows07424_07488 :=
  screenA118500Block07424_07456.append screenA118500Block07456_07488

def screenA118500Rows07488_07552 : List CellEndpoint := screenA118500Rows07488_07520++screenA118500Rows07520_07552
theorem screenA118500Block07488_07552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07488 screenA118500Boundary07552 screenA118500Rows07488_07552 :=
  screenA118500Block07488_07520.append screenA118500Block07520_07552

def screenA118500Rows07424_07552 : List CellEndpoint := screenA118500Rows07424_07488++screenA118500Rows07488_07552
theorem screenA118500Block07424_07552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07424 screenA118500Boundary07552 screenA118500Rows07424_07552 :=
  screenA118500Block07424_07488.append screenA118500Block07488_07552

def screenA118500Rows07552_07616 : List CellEndpoint := screenA118500Rows07552_07584++screenA118500Rows07584_07616
theorem screenA118500Block07552_07616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07552 screenA118500Boundary07616 screenA118500Rows07552_07616 :=
  screenA118500Block07552_07584.append screenA118500Block07584_07616

def screenA118500Rows07616_07680 : List CellEndpoint := screenA118500Rows07616_07648++screenA118500Rows07648_07680
theorem screenA118500Block07616_07680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07616 screenA118500Boundary07680 screenA118500Rows07616_07680 :=
  screenA118500Block07616_07648.append screenA118500Block07648_07680

def screenA118500Rows07552_07680 : List CellEndpoint := screenA118500Rows07552_07616++screenA118500Rows07616_07680
theorem screenA118500Block07552_07680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07552 screenA118500Boundary07680 screenA118500Rows07552_07680 :=
  screenA118500Block07552_07616.append screenA118500Block07616_07680

def screenA118500Rows07424_07680 : List CellEndpoint := screenA118500Rows07424_07552++screenA118500Rows07552_07680
theorem screenA118500Block07424_07680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07424 screenA118500Boundary07680 screenA118500Rows07424_07680 :=
  screenA118500Block07424_07552.append screenA118500Block07552_07680

def screenA118500Rows07168_07680 : List CellEndpoint := screenA118500Rows07168_07424++screenA118500Rows07424_07680
theorem screenA118500Block07168_07680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary07680 screenA118500Rows07168_07680 :=
  screenA118500Block07168_07424.append screenA118500Block07424_07680

end V8.RealModel.ScreenGrid
