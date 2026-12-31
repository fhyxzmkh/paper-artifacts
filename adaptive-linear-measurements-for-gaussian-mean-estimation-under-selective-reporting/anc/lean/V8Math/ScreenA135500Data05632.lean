import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows05632_05664 : List CellEndpoint := [
  ⟨3660157,3932844⟩,
  ⟨3660066,3932759⟩,
  ⟨3659975,3932674⟩,
  ⟨3659884,3932588⟩,
  ⟨3659793,3932503⟩,
  ⟨3659702,3932418⟩,
  ⟨3659611,3932332⟩,
  ⟨3659520,3932247⟩,
  ⟨3659429,3932162⟩,
  ⟨3659338,3932077⟩,
  ⟨3659247,3931992⟩,
  ⟨3659156,3931906⟩,
  ⟨3659065,3931821⟩,
  ⟨3658974,3931736⟩,
  ⟨3658883,3931651⟩,
  ⟨3658792,3931566⟩,
  ⟨3658701,3931481⟩,
  ⟨3658610,3931395⟩,
  ⟨3658519,3931310⟩,
  ⟨3658429,3931225⟩,
  ⟨3658338,3931140⟩,
  ⟨3658247,3931055⟩,
  ⟨3658156,3930970⟩,
  ⟨3658065,3930885⟩,
  ⟨3657974,3930800⟩,
  ⟨3657884,3930715⟩,
  ⟨3657793,3930630⟩,
  ⟨3657702,3930545⟩,
  ⟨3657611,3930460⟩,
  ⟨3657521,3930375⟩,
  ⟨3657430,3930290⟩,
  ⟨3657339,3930205⟩
]

theorem screenA135500Block05632_05664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05632 screenA135500Boundary05664 screenA135500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5632 screenA135500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05664_05696 : List CellEndpoint := [
  ⟨3657249,3930120⟩,
  ⟨3657158,3930036⟩,
  ⟨3657067,3929951⟩,
  ⟨3656977,3929866⟩,
  ⟨3656886,3929781⟩,
  ⟨3656795,3929696⟩,
  ⟨3656705,3929611⟩,
  ⟨3656614,3929526⟩,
  ⟨3656524,3929442⟩,
  ⟨3656433,3929357⟩,
  ⟨3656342,3929272⟩,
  ⟨3656252,3929187⟩,
  ⟨3656161,3929103⟩,
  ⟨3656071,3929018⟩,
  ⟨3655980,3928933⟩,
  ⟨3655890,3928848⟩,
  ⟨3655799,3928764⟩,
  ⟨3655709,3928679⟩,
  ⟨3655619,3928594⟩,
  ⟨3655528,3928510⟩,
  ⟨3655438,3928425⟩,
  ⟨3655347,3928340⟩,
  ⟨3655257,3928256⟩,
  ⟨3655167,3928171⟩,
  ⟨3655076,3928087⟩,
  ⟨3654986,3928002⟩,
  ⟨3654896,3927918⟩,
  ⟨3654805,3927833⟩,
  ⟨3654715,3927748⟩,
  ⟨3654625,3927664⟩,
  ⟨3654534,3927579⟩,
  ⟨3654444,3927495⟩
]

theorem screenA135500Block05664_05696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05664 screenA135500Boundary05696 screenA135500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5664 screenA135500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05696_05728 : List CellEndpoint := [
  ⟨3654354,3927410⟩,
  ⟨3654264,3927326⟩,
  ⟨3654173,3927241⟩,
  ⟨3654083,3927157⟩,
  ⟨3653993,3927073⟩,
  ⟨3653903,3926988⟩,
  ⟨3653813,3926904⟩,
  ⟨3653723,3926819⟩,
  ⟨3653632,3926735⟩,
  ⟨3653542,3926651⟩,
  ⟨3653452,3926566⟩,
  ⟨3653362,3926482⟩,
  ⟨3653272,3926398⟩,
  ⟨3653182,3926313⟩,
  ⟨3653092,3926229⟩,
  ⟨3653002,3926145⟩,
  ⟨3652912,3926060⟩,
  ⟨3652822,3925976⟩,
  ⟨3652732,3925892⟩,
  ⟨3652642,3925808⟩,
  ⟨3652552,3925724⟩,
  ⟨3652462,3925639⟩,
  ⟨3652372,3925555⟩,
  ⟨3652282,3925471⟩,
  ⟨3652192,3925387⟩,
  ⟨3652102,3925303⟩,
  ⟨3652012,3925218⟩,
  ⟨3651922,3925134⟩,
  ⟨3651833,3925050⟩,
  ⟨3651743,3924966⟩,
  ⟨3651653,3924882⟩,
  ⟨3651563,3924798⟩
]

theorem screenA135500Block05696_05728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05696 screenA135500Boundary05728 screenA135500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5696 screenA135500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05728_05760 : List CellEndpoint := [
  ⟨3651473,3924714⟩,
  ⟨3651383,3924630⟩,
  ⟨3651294,3924546⟩,
  ⟨3651204,3924462⟩,
  ⟨3651114,3924378⟩,
  ⟨3651024,3924294⟩,
  ⟨3650935,3924210⟩,
  ⟨3650845,3924126⟩,
  ⟨3650755,3924042⟩,
  ⟨3650666,3923958⟩,
  ⟨3650576,3923874⟩,
  ⟨3650486,3923790⟩,
  ⟨3650397,3923706⟩,
  ⟨3650307,3923622⟩,
  ⟨3650217,3923538⟩,
  ⟨3650128,3923455⟩,
  ⟨3650038,3923371⟩,
  ⟨3649949,3923287⟩,
  ⟨3649859,3923203⟩,
  ⟨3649769,3923119⟩,
  ⟨3649680,3923035⟩,
  ⟨3649590,3922952⟩,
  ⟨3649501,3922868⟩,
  ⟨3649411,3922784⟩,
  ⟨3649322,3922700⟩,
  ⟨3649232,3922617⟩,
  ⟨3649143,3922533⟩,
  ⟨3649054,3922449⟩,
  ⟨3648964,3922365⟩,
  ⟨3648875,3922282⟩,
  ⟨3648785,3922198⟩,
  ⟨3648696,3922114⟩
]

theorem screenA135500Block05728_05760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05728 screenA135500Boundary05760 screenA135500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5728 screenA135500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05760_05792 : List CellEndpoint := [
  ⟨3648607,3922031⟩,
  ⟨3648517,3921947⟩,
  ⟨3648428,3921863⟩,
  ⟨3648338,3921780⟩,
  ⟨3648249,3921696⟩,
  ⟨3648160,3921613⟩,
  ⟨3648071,3921529⟩,
  ⟨3647981,3921446⟩,
  ⟨3647892,3921362⟩,
  ⟨3647803,3921278⟩,
  ⟨3647713,3921195⟩,
  ⟨3647624,3921111⟩,
  ⟨3647535,3921028⟩,
  ⟨3647446,3920945⟩,
  ⟨3647357,3920861⟩,
  ⟨3647267,3920778⟩,
  ⟨3647178,3920694⟩,
  ⟨3647089,3920611⟩,
  ⟨3647000,3920527⟩,
  ⟨3646911,3920444⟩,
  ⟨3646822,3920361⟩,
  ⟨3646733,3920277⟩,
  ⟨3646644,3920194⟩,
  ⟨3646555,3920110⟩,
  ⟨3646465,3920027⟩,
  ⟨3646376,3919944⟩,
  ⟨3646287,3919860⟩,
  ⟨3646198,3919777⟩,
  ⟨3646109,3919694⟩,
  ⟨3646020,3919611⟩,
  ⟨3645931,3919527⟩,
  ⟨3645842,3919444⟩
]

theorem screenA135500Block05760_05792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05760 screenA135500Boundary05792 screenA135500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5760 screenA135500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05792_05824 : List CellEndpoint := [
  ⟨3645753,3919361⟩,
  ⟨3645665,3919278⟩,
  ⟨3645576,3919194⟩,
  ⟨3645487,3919111⟩,
  ⟨3645398,3919028⟩,
  ⟨3645309,3918945⟩,
  ⟨3645220,3918862⟩,
  ⟨3645131,3918779⟩,
  ⟨3645042,3918695⟩,
  ⟨3644954,3918612⟩,
  ⟨3644865,3918529⟩,
  ⟨3644776,3918446⟩,
  ⟨3644687,3918363⟩,
  ⟨3644598,3918280⟩,
  ⟨3644510,3918197⟩,
  ⟨3644421,3918114⟩,
  ⟨3644332,3918031⟩,
  ⟨3644243,3917948⟩,
  ⟨3644155,3917865⟩,
  ⟨3644066,3917782⟩,
  ⟨3643977,3917699⟩,
  ⟨3643889,3917616⟩,
  ⟨3643800,3917533⟩,
  ⟨3643711,3917450⟩,
  ⟨3643623,3917367⟩,
  ⟨3643534,3917284⟩,
  ⟨3643445,3917201⟩,
  ⟨3643357,3917118⟩,
  ⟨3643268,3917035⟩,
  ⟨3643180,3916953⟩,
  ⟨3643091,3916870⟩,
  ⟨3643003,3916787⟩
]

theorem screenA135500Block05792_05824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05792 screenA135500Boundary05824 screenA135500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5792 screenA135500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05824_05856 : List CellEndpoint := [
  ⟨3642914,3916704⟩,
  ⟨3642826,3916621⟩,
  ⟨3642737,3916538⟩,
  ⟨3642649,3916456⟩,
  ⟨3642560,3916373⟩,
  ⟨3642472,3916290⟩,
  ⟨3642383,3916207⟩,
  ⟨3642295,3916125⟩,
  ⟨3642206,3916042⟩,
  ⟨3642118,3915959⟩,
  ⟨3642030,3915876⟩,
  ⟨3641941,3915794⟩,
  ⟨3641853,3915711⟩,
  ⟨3641764,3915628⟩,
  ⟨3641676,3915546⟩,
  ⟨3641588,3915463⟩,
  ⟨3641499,3915380⟩,
  ⟨3641411,3915298⟩,
  ⟨3641323,3915215⟩,
  ⟨3641235,3915133⟩,
  ⟨3641146,3915050⟩,
  ⟨3641058,3914967⟩,
  ⟨3640970,3914885⟩,
  ⟨3640882,3914802⟩,
  ⟨3640793,3914720⟩,
  ⟨3640705,3914637⟩,
  ⟨3640617,3914555⟩,
  ⟨3640529,3914472⟩,
  ⟨3640441,3914390⟩,
  ⟨3640352,3914307⟩,
  ⟨3640264,3914225⟩,
  ⟨3640176,3914143⟩
]

theorem screenA135500Block05824_05856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05824 screenA135500Boundary05856 screenA135500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5824 screenA135500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05856_05888 : List CellEndpoint := [
  ⟨3640088,3914060⟩,
  ⟨3640000,3913978⟩,
  ⟨3639912,3913895⟩,
  ⟨3639824,3913813⟩,
  ⟨3639736,3913731⟩,
  ⟨3639648,3913648⟩,
  ⟨3639560,3913566⟩,
  ⟨3639472,3913483⟩,
  ⟨3639384,3913401⟩,
  ⟨3639296,3913319⟩,
  ⟨3639208,3913237⟩,
  ⟨3639120,3913154⟩,
  ⟨3639032,3913072⟩,
  ⟨3638944,3912990⟩,
  ⟨3638856,3912907⟩,
  ⟨3638768,3912825⟩,
  ⟨3638680,3912743⟩,
  ⟨3638592,3912661⟩,
  ⟨3638504,3912579⟩,
  ⟨3638416,3912496⟩,
  ⟨3638329,3912414⟩,
  ⟨3638241,3912332⟩,
  ⟨3638153,3912250⟩,
  ⟨3638065,3912168⟩,
  ⟨3637977,3912086⟩,
  ⟨3637889,3912003⟩,
  ⟨3637802,3911921⟩,
  ⟨3637714,3911839⟩,
  ⟨3637626,3911757⟩,
  ⟨3637538,3911675⟩,
  ⟨3637451,3911593⟩,
  ⟨3637363,3911511⟩
]

theorem screenA135500Block05856_05888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05856 screenA135500Boundary05888 screenA135500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5856 screenA135500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05888_05920 : List CellEndpoint := [
  ⟨3637275,3911429⟩,
  ⟨3637188,3911347⟩,
  ⟨3637100,3911265⟩,
  ⟨3637012,3911183⟩,
  ⟨3636925,3911101⟩,
  ⟨3636837,3911019⟩,
  ⟨3636749,3910937⟩,
  ⟨3636662,3910855⟩,
  ⟨3636574,3910773⟩,
  ⟨3636487,3910691⟩,
  ⟨3636399,3910609⟩,
  ⟨3636311,3910528⟩,
  ⟨3636224,3910446⟩,
  ⟨3636136,3910364⟩,
  ⟨3636049,3910282⟩,
  ⟨3635961,3910200⟩,
  ⟨3635874,3910118⟩,
  ⟨3635786,3910036⟩,
  ⟨3635699,3909955⟩,
  ⟨3635612,3909873⟩,
  ⟨3635524,3909791⟩,
  ⟨3635437,3909709⟩,
  ⟨3635349,3909628⟩,
  ⟨3635262,3909546⟩,
  ⟨3635174,3909464⟩,
  ⟨3635087,3909382⟩,
  ⟨3635000,3909301⟩,
  ⟨3634912,3909219⟩,
  ⟨3634825,3909137⟩,
  ⟨3634738,3909056⟩,
  ⟨3634650,3908974⟩,
  ⟨3634563,3908892⟩
]

theorem screenA135500Block05888_05920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05888 screenA135500Boundary05920 screenA135500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5888 screenA135500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05920_05952 : List CellEndpoint := [
  ⟨3634476,3908811⟩,
  ⟨3634389,3908729⟩,
  ⟨3634301,3908647⟩,
  ⟨3634214,3908566⟩,
  ⟨3634127,3908484⟩,
  ⟨3634040,3908403⟩,
  ⟨3633952,3908321⟩,
  ⟨3633865,3908240⟩,
  ⟨3633778,3908158⟩,
  ⟨3633691,3908076⟩,
  ⟨3633604,3907995⟩,
  ⟨3633516,3907913⟩,
  ⟨3633429,3907832⟩,
  ⟨3633342,3907750⟩,
  ⟨3633255,3907669⟩,
  ⟨3633168,3907588⟩,
  ⟨3633081,3907506⟩,
  ⟨3632994,3907425⟩,
  ⟨3632907,3907343⟩,
  ⟨3632820,3907262⟩,
  ⟨3632733,3907181⟩,
  ⟨3632646,3907099⟩,
  ⟨3632559,3907018⟩,
  ⟨3632472,3906936⟩,
  ⟨3632385,3906855⟩,
  ⟨3632298,3906774⟩,
  ⟨3632211,3906692⟩,
  ⟨3632124,3906611⟩,
  ⟨3632037,3906530⟩,
  ⟨3631950,3906449⟩,
  ⟨3631863,3906367⟩,
  ⟨3631776,3906286⟩
]

theorem screenA135500Block05920_05952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05920 screenA135500Boundary05952 screenA135500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5920 screenA135500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05952_05984 : List CellEndpoint := [
  ⟨3631689,3906205⟩,
  ⟨3631602,3906124⟩,
  ⟨3631516,3906042⟩,
  ⟨3631429,3905961⟩,
  ⟨3631342,3905880⟩,
  ⟨3631255,3905799⟩,
  ⟨3631168,3905718⟩,
  ⟨3631081,3905636⟩,
  ⟨3630995,3905555⟩,
  ⟨3630908,3905474⟩,
  ⟨3630821,3905393⟩,
  ⟨3630734,3905312⟩,
  ⟨3630648,3905231⟩,
  ⟨3630561,3905150⟩,
  ⟨3630474,3905069⟩,
  ⟨3630387,3904988⟩,
  ⟨3630301,3904907⟩,
  ⟨3630214,3904825⟩,
  ⟨3630127,3904744⟩,
  ⟨3630041,3904663⟩,
  ⟨3629954,3904582⟩,
  ⟨3629868,3904501⟩,
  ⟨3629781,3904420⟩,
  ⟨3629694,3904340⟩,
  ⟨3629608,3904259⟩,
  ⟨3629521,3904178⟩,
  ⟨3629435,3904097⟩,
  ⟨3629348,3904016⟩,
  ⟨3629261,3903935⟩,
  ⟨3629175,3903854⟩,
  ⟨3629088,3903773⟩,
  ⟨3629002,3903692⟩
]

theorem screenA135500Block05952_05984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05952 screenA135500Boundary05984 screenA135500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5952 screenA135500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05984_06016 : List CellEndpoint := [
  ⟨3628915,3903611⟩,
  ⟨3628829,3903531⟩,
  ⟨3628743,3903450⟩,
  ⟨3628656,3903369⟩,
  ⟨3628570,3903288⟩,
  ⟨3628483,3903207⟩,
  ⟨3628397,3903126⟩,
  ⟨3628310,3903046⟩,
  ⟨3628224,3902965⟩,
  ⟨3628138,3902884⟩,
  ⟨3628051,3902803⟩,
  ⟨3627965,3902723⟩,
  ⟨3627879,3902642⟩,
  ⟨3627792,3902561⟩,
  ⟨3627706,3902481⟩,
  ⟨3627620,3902400⟩,
  ⟨3627533,3902319⟩,
  ⟨3627447,3902239⟩,
  ⟨3627361,3902158⟩,
  ⟨3627275,3902077⟩,
  ⟨3627188,3901997⟩,
  ⟨3627102,3901916⟩,
  ⟨3627016,3901836⟩,
  ⟨3626930,3901755⟩,
  ⟨3626844,3901674⟩,
  ⟨3626757,3901594⟩,
  ⟨3626671,3901513⟩,
  ⟨3626585,3901433⟩,
  ⟨3626499,3901352⟩,
  ⟨3626413,3901272⟩,
  ⟨3626327,3901191⟩,
  ⟨3626241,3901111⟩
]

theorem screenA135500Block05984_06016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05984 screenA135500Boundary06016 screenA135500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5984 screenA135500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06016_06048 : List CellEndpoint := [
  ⟨3626155,3901030⟩,
  ⟨3626068,3900950⟩,
  ⟨3625982,3900869⟩,
  ⟨3625896,3900789⟩,
  ⟨3625810,3900708⟩,
  ⟨3625724,3900628⟩,
  ⟨3625638,3900548⟩,
  ⟨3625552,3900467⟩,
  ⟨3625466,3900387⟩,
  ⟨3625380,3900306⟩,
  ⟨3625294,3900226⟩,
  ⟨3625208,3900146⟩,
  ⟨3625122,3900065⟩,
  ⟨3625037,3899985⟩,
  ⟨3624951,3899905⟩,
  ⟨3624865,3899825⟩,
  ⟨3624779,3899744⟩,
  ⟨3624693,3899664⟩,
  ⟨3624607,3899584⟩,
  ⟨3624521,3899503⟩,
  ⟨3624435,3899423⟩,
  ⟨3624350,3899343⟩,
  ⟨3624264,3899263⟩,
  ⟨3624178,3899183⟩,
  ⟨3624092,3899102⟩,
  ⟨3624006,3899022⟩,
  ⟨3623921,3898942⟩,
  ⟨3623835,3898862⟩,
  ⟨3623749,3898782⟩,
  ⟨3623663,3898702⟩,
  ⟨3623578,3898621⟩,
  ⟨3623492,3898541⟩
]

theorem screenA135500Block06016_06048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06016 screenA135500Boundary06048 screenA135500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6016 screenA135500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06048_06080 : List CellEndpoint := [
  ⟨3623406,3898461⟩,
  ⟨3623320,3898381⟩,
  ⟨3623235,3898301⟩,
  ⟨3623149,3898221⟩,
  ⟨3623064,3898141⟩,
  ⟨3622978,3898061⟩,
  ⟨3622892,3897981⟩,
  ⟨3622807,3897901⟩,
  ⟨3622721,3897821⟩,
  ⟨3622635,3897741⟩,
  ⟨3622550,3897661⟩,
  ⟨3622464,3897581⟩,
  ⟨3622379,3897501⟩,
  ⟨3622293,3897421⟩,
  ⟨3622208,3897341⟩,
  ⟨3622122,3897261⟩,
  ⟨3622037,3897181⟩,
  ⟨3621951,3897101⟩,
  ⟨3621866,3897022⟩,
  ⟨3621780,3896942⟩,
  ⟨3621695,3896862⟩,
  ⟨3621609,3896782⟩,
  ⟨3621524,3896702⟩,
  ⟨3621438,3896622⟩,
  ⟨3621353,3896542⟩,
  ⟨3621268,3896463⟩,
  ⟨3621182,3896383⟩,
  ⟨3621097,3896303⟩,
  ⟨3621012,3896223⟩,
  ⟨3620926,3896144⟩,
  ⟨3620841,3896064⟩,
  ⟨3620756,3895984⟩
]

theorem screenA135500Block06048_06080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06048 screenA135500Boundary06080 screenA135500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6048 screenA135500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06080_06112 : List CellEndpoint := [
  ⟨3620670,3895904⟩,
  ⟨3620585,3895825⟩,
  ⟨3620500,3895745⟩,
  ⟨3620414,3895665⟩,
  ⟨3620329,3895586⟩,
  ⟨3620244,3895506⟩,
  ⟨3620159,3895426⟩,
  ⟨3620073,3895347⟩,
  ⟨3619988,3895267⟩,
  ⟨3619903,3895187⟩,
  ⟨3619818,3895108⟩,
  ⟨3619733,3895028⟩,
  ⟨3619647,3894949⟩,
  ⟨3619562,3894869⟩,
  ⟨3619477,3894789⟩,
  ⟨3619392,3894710⟩,
  ⟨3619307,3894630⟩,
  ⟨3619222,3894551⟩,
  ⟨3619137,3894471⟩,
  ⟨3619052,3894392⟩,
  ⟨3618967,3894312⟩,
  ⟨3618882,3894233⟩,
  ⟨3618796,3894153⟩,
  ⟨3618711,3894074⟩,
  ⟨3618626,3893995⟩,
  ⟨3618541,3893915⟩,
  ⟨3618456,3893836⟩,
  ⟨3618371,3893756⟩,
  ⟨3618286,3893677⟩,
  ⟨3618202,3893597⟩,
  ⟨3618117,3893518⟩,
  ⟨3618032,3893439⟩
]

theorem screenA135500Block06080_06112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06080 screenA135500Boundary06112 screenA135500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6080 screenA135500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06112_06144 : List CellEndpoint := [
  ⟨3617947,3893359⟩,
  ⟨3617862,3893280⟩,
  ⟨3617777,3893201⟩,
  ⟨3617692,3893121⟩,
  ⟨3617607,3893042⟩,
  ⟨3617522,3892963⟩,
  ⟨3617437,3892884⟩,
  ⟨3617353,3892804⟩,
  ⟨3617268,3892725⟩,
  ⟨3617183,3892646⟩,
  ⟨3617098,3892566⟩,
  ⟨3617013,3892487⟩,
  ⟨3616929,3892408⟩,
  ⟨3616844,3892329⟩,
  ⟨3616759,3892250⟩,
  ⟨3616674,3892170⟩,
  ⟨3616590,3892091⟩,
  ⟨3616505,3892012⟩,
  ⟨3616420,3891933⟩,
  ⟨3616335,3891854⟩,
  ⟨3616251,3891775⟩,
  ⟨3616166,3891696⟩,
  ⟨3616081,3891617⟩,
  ⟨3615997,3891537⟩,
  ⟨3615912,3891458⟩,
  ⟨3615827,3891379⟩,
  ⟨3615743,3891300⟩,
  ⟨3615658,3891221⟩,
  ⟨3615574,3891142⟩,
  ⟨3615489,3891063⟩,
  ⟨3615404,3890984⟩,
  ⟨3615320,3890905⟩
]

theorem screenA135500Block06112_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06112 screenA135500Boundary06144 screenA135500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6112 screenA135500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05632_05696 : List CellEndpoint := screenA135500Rows05632_05664++screenA135500Rows05664_05696
theorem screenA135500Block05632_05696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05632 screenA135500Boundary05696 screenA135500Rows05632_05696 :=
  screenA135500Block05632_05664.append screenA135500Block05664_05696

def screenA135500Rows05696_05760 : List CellEndpoint := screenA135500Rows05696_05728++screenA135500Rows05728_05760
theorem screenA135500Block05696_05760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05696 screenA135500Boundary05760 screenA135500Rows05696_05760 :=
  screenA135500Block05696_05728.append screenA135500Block05728_05760

def screenA135500Rows05632_05760 : List CellEndpoint := screenA135500Rows05632_05696++screenA135500Rows05696_05760
theorem screenA135500Block05632_05760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05632 screenA135500Boundary05760 screenA135500Rows05632_05760 :=
  screenA135500Block05632_05696.append screenA135500Block05696_05760

def screenA135500Rows05760_05824 : List CellEndpoint := screenA135500Rows05760_05792++screenA135500Rows05792_05824
theorem screenA135500Block05760_05824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05760 screenA135500Boundary05824 screenA135500Rows05760_05824 :=
  screenA135500Block05760_05792.append screenA135500Block05792_05824

def screenA135500Rows05824_05888 : List CellEndpoint := screenA135500Rows05824_05856++screenA135500Rows05856_05888
theorem screenA135500Block05824_05888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05824 screenA135500Boundary05888 screenA135500Rows05824_05888 :=
  screenA135500Block05824_05856.append screenA135500Block05856_05888

def screenA135500Rows05760_05888 : List CellEndpoint := screenA135500Rows05760_05824++screenA135500Rows05824_05888
theorem screenA135500Block05760_05888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05760 screenA135500Boundary05888 screenA135500Rows05760_05888 :=
  screenA135500Block05760_05824.append screenA135500Block05824_05888

def screenA135500Rows05632_05888 : List CellEndpoint := screenA135500Rows05632_05760++screenA135500Rows05760_05888
theorem screenA135500Block05632_05888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05632 screenA135500Boundary05888 screenA135500Rows05632_05888 :=
  screenA135500Block05632_05760.append screenA135500Block05760_05888

def screenA135500Rows05888_05952 : List CellEndpoint := screenA135500Rows05888_05920++screenA135500Rows05920_05952
theorem screenA135500Block05888_05952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05888 screenA135500Boundary05952 screenA135500Rows05888_05952 :=
  screenA135500Block05888_05920.append screenA135500Block05920_05952

def screenA135500Rows05952_06016 : List CellEndpoint := screenA135500Rows05952_05984++screenA135500Rows05984_06016
theorem screenA135500Block05952_06016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05952 screenA135500Boundary06016 screenA135500Rows05952_06016 :=
  screenA135500Block05952_05984.append screenA135500Block05984_06016

def screenA135500Rows05888_06016 : List CellEndpoint := screenA135500Rows05888_05952++screenA135500Rows05952_06016
theorem screenA135500Block05888_06016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05888 screenA135500Boundary06016 screenA135500Rows05888_06016 :=
  screenA135500Block05888_05952.append screenA135500Block05952_06016

def screenA135500Rows06016_06080 : List CellEndpoint := screenA135500Rows06016_06048++screenA135500Rows06048_06080
theorem screenA135500Block06016_06080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06016 screenA135500Boundary06080 screenA135500Rows06016_06080 :=
  screenA135500Block06016_06048.append screenA135500Block06048_06080

def screenA135500Rows06080_06144 : List CellEndpoint := screenA135500Rows06080_06112++screenA135500Rows06112_06144
theorem screenA135500Block06080_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06080 screenA135500Boundary06144 screenA135500Rows06080_06144 :=
  screenA135500Block06080_06112.append screenA135500Block06112_06144

def screenA135500Rows06016_06144 : List CellEndpoint := screenA135500Rows06016_06080++screenA135500Rows06080_06144
theorem screenA135500Block06016_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06016 screenA135500Boundary06144 screenA135500Rows06016_06144 :=
  screenA135500Block06016_06080.append screenA135500Block06080_06144

def screenA135500Rows05888_06144 : List CellEndpoint := screenA135500Rows05888_06016++screenA135500Rows06016_06144
theorem screenA135500Block05888_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05888 screenA135500Boundary06144 screenA135500Rows05888_06144 :=
  screenA135500Block05888_06016.append screenA135500Block06016_06144

def screenA135500Rows05632_06144 : List CellEndpoint := screenA135500Rows05632_05888++screenA135500Rows05888_06144
theorem screenA135500Block05632_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05632 screenA135500Boundary06144 screenA135500Rows05632_06144 :=
  screenA135500Block05632_05888.append screenA135500Block05888_06144

end V8.RealModel.ScreenGrid
