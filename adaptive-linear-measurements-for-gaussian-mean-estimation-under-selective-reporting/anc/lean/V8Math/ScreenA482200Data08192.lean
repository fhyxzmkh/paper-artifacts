import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows08192_08224 : List CellEndpoint := [
  ⟨3808897,4072802⟩,
  ⟨3808837,4072746⟩,
  ⟨3808776,4072689⟩,
  ⟨3808715,4072632⟩,
  ⟨3808655,4072575⟩,
  ⟨3808594,4072518⟩,
  ⟨3808533,4072461⟩,
  ⟨3808473,4072405⟩,
  ⟨3808412,4072348⟩,
  ⟨3808352,4072291⟩,
  ⟨3808291,4072234⟩,
  ⟨3808230,4072177⟩,
  ⟨3808170,4072121⟩,
  ⟨3808109,4072064⟩,
  ⟨3808049,4072007⟩,
  ⟨3807988,4071950⟩,
  ⟨3807927,4071894⟩,
  ⟨3807867,4071837⟩,
  ⟨3807806,4071780⟩,
  ⟨3807746,4071724⟩,
  ⟨3807685,4071667⟩,
  ⟨3807625,4071610⟩,
  ⟨3807564,4071553⟩,
  ⟨3807503,4071497⟩,
  ⟨3807443,4071440⟩,
  ⟨3807382,4071383⟩,
  ⟨3807322,4071327⟩,
  ⟨3807261,4071270⟩,
  ⟨3807201,4071213⟩,
  ⟨3807140,4071157⟩,
  ⟨3807080,4071100⟩,
  ⟨3807019,4071043⟩
]

theorem screenA482200Block08192_08224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary08224 screenA482200Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8192 screenA482200Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08224_08256 : List CellEndpoint := [
  ⟨3806959,4070987⟩,
  ⟨3806898,4070930⟩,
  ⟨3806838,4070873⟩,
  ⟨3806778,4070817⟩,
  ⟨3806717,4070760⟩,
  ⟨3806657,4070703⟩,
  ⟨3806596,4070647⟩,
  ⟨3806536,4070590⟩,
  ⟨3806475,4070534⟩,
  ⟨3806415,4070477⟩,
  ⟨3806355,4070420⟩,
  ⟨3806294,4070364⟩,
  ⟨3806234,4070307⟩,
  ⟨3806173,4070251⟩,
  ⟨3806113,4070194⟩,
  ⟨3806053,4070138⟩,
  ⟨3805992,4070081⟩,
  ⟨3805932,4070025⟩,
  ⟨3805871,4069968⟩,
  ⟨3805811,4069911⟩,
  ⟨3805751,4069855⟩,
  ⟨3805690,4069798⟩,
  ⟨3805630,4069742⟩,
  ⟨3805570,4069685⟩,
  ⟨3805509,4069629⟩,
  ⟨3805449,4069572⟩,
  ⟨3805389,4069516⟩,
  ⟨3805328,4069459⟩,
  ⟨3805268,4069403⟩,
  ⟨3805208,4069347⟩,
  ⟨3805148,4069290⟩,
  ⟨3805087,4069234⟩
]

theorem screenA482200Block08224_08256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08224 screenA482200Boundary08256 screenA482200Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8224 screenA482200Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08256_08288 : List CellEndpoint := [
  ⟨3805027,4069177⟩,
  ⟨3804967,4069121⟩,
  ⟨3804906,4069064⟩,
  ⟨3804846,4069008⟩,
  ⟨3804786,4068951⟩,
  ⟨3804726,4068895⟩,
  ⟨3804665,4068839⟩,
  ⟨3804605,4068782⟩,
  ⟨3804545,4068726⟩,
  ⟨3804485,4068669⟩,
  ⟨3804425,4068613⟩,
  ⟨3804364,4068557⟩,
  ⟨3804304,4068500⟩,
  ⟨3804244,4068444⟩,
  ⟨3804184,4068388⟩,
  ⟨3804124,4068331⟩,
  ⟨3804063,4068275⟩,
  ⟨3804003,4068218⟩,
  ⟨3803943,4068162⟩,
  ⟨3803883,4068106⟩,
  ⟨3803823,4068049⟩,
  ⟨3803763,4067993⟩,
  ⟨3803702,4067937⟩,
  ⟨3803642,4067880⟩,
  ⟨3803582,4067824⟩,
  ⟨3803522,4067768⟩,
  ⟨3803462,4067712⟩,
  ⟨3803402,4067655⟩,
  ⟨3803342,4067599⟩,
  ⟨3803282,4067543⟩,
  ⟨3803222,4067486⟩,
  ⟨3803162,4067430⟩
]

theorem screenA482200Block08256_08288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08256 screenA482200Boundary08288 screenA482200Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8256 screenA482200Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08288_08320 : List CellEndpoint := [
  ⟨3803101,4067374⟩,
  ⟨3803041,4067318⟩,
  ⟨3802981,4067261⟩,
  ⟨3802921,4067205⟩,
  ⟨3802861,4067149⟩,
  ⟨3802801,4067093⟩,
  ⟨3802741,4067037⟩,
  ⟨3802681,4066980⟩,
  ⟨3802621,4066924⟩,
  ⟨3802561,4066868⟩,
  ⟨3802501,4066812⟩,
  ⟨3802441,4066756⟩,
  ⟨3802381,4066699⟩,
  ⟨3802321,4066643⟩,
  ⟨3802261,4066587⟩,
  ⟨3802201,4066531⟩,
  ⟨3802141,4066475⟩,
  ⟨3802081,4066419⟩,
  ⟨3802021,4066362⟩,
  ⟨3801961,4066306⟩,
  ⟨3801901,4066250⟩,
  ⟨3801841,4066194⟩,
  ⟨3801781,4066138⟩,
  ⟨3801721,4066082⟩,
  ⟨3801662,4066026⟩,
  ⟨3801602,4065970⟩,
  ⟨3801542,4065913⟩,
  ⟨3801482,4065857⟩,
  ⟨3801422,4065801⟩,
  ⟨3801362,4065745⟩,
  ⟨3801302,4065689⟩,
  ⟨3801242,4065633⟩
]

theorem screenA482200Block08288_08320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08288 screenA482200Boundary08320 screenA482200Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8288 screenA482200Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08320_08352 : List CellEndpoint := [
  ⟨3801182,4065577⟩,
  ⟨3801122,4065521⟩,
  ⟨3801063,4065465⟩,
  ⟨3801003,4065409⟩,
  ⟨3800943,4065353⟩,
  ⟨3800883,4065297⟩,
  ⟨3800823,4065241⟩,
  ⟨3800763,4065185⟩,
  ⟨3800703,4065129⟩,
  ⟨3800644,4065073⟩,
  ⟨3800584,4065017⟩,
  ⟨3800524,4064961⟩,
  ⟨3800464,4064905⟩,
  ⟨3800404,4064849⟩,
  ⟨3800344,4064793⟩,
  ⟨3800285,4064737⟩,
  ⟨3800225,4064681⟩,
  ⟨3800165,4064625⟩,
  ⟨3800105,4064569⟩,
  ⟨3800046,4064513⟩,
  ⟨3799986,4064457⟩,
  ⟨3799926,4064401⟩,
  ⟨3799866,4064345⟩,
  ⟨3799807,4064289⟩,
  ⟨3799747,4064233⟩,
  ⟨3799687,4064177⟩,
  ⟨3799627,4064122⟩,
  ⟨3799568,4064066⟩,
  ⟨3799508,4064010⟩,
  ⟨3799448,4063954⟩,
  ⟨3799389,4063898⟩,
  ⟨3799329,4063842⟩
]

theorem screenA482200Block08320_08352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08320 screenA482200Boundary08352 screenA482200Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8320 screenA482200Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08352_08384 : List CellEndpoint := [
  ⟨3799269,4063786⟩,
  ⟨3799209,4063730⟩,
  ⟨3799150,4063675⟩,
  ⟨3799090,4063619⟩,
  ⟨3799030,4063563⟩,
  ⟨3798971,4063507⟩,
  ⟨3798911,4063451⟩,
  ⟨3798851,4063395⟩,
  ⟨3798792,4063340⟩,
  ⟨3798732,4063284⟩,
  ⟨3798673,4063228⟩,
  ⟨3798613,4063172⟩,
  ⟨3798553,4063116⟩,
  ⟨3798494,4063061⟩,
  ⟨3798434,4063005⟩,
  ⟨3798375,4062949⟩,
  ⟨3798315,4062893⟩,
  ⟨3798255,4062837⟩,
  ⟨3798196,4062782⟩,
  ⟨3798136,4062726⟩,
  ⟨3798077,4062670⟩,
  ⟨3798017,4062614⟩,
  ⟨3797958,4062559⟩,
  ⟨3797898,4062503⟩,
  ⟨3797839,4062447⟩,
  ⟨3797779,4062392⟩,
  ⟨3797719,4062336⟩,
  ⟨3797660,4062280⟩,
  ⟨3797600,4062224⟩,
  ⟨3797541,4062169⟩,
  ⟨3797481,4062113⟩,
  ⟨3797422,4062057⟩
]

theorem screenA482200Block08352_08384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08352 screenA482200Boundary08384 screenA482200Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8352 screenA482200Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08384_08416 : List CellEndpoint := [
  ⟨3797362,4062002⟩,
  ⟨3797303,4061946⟩,
  ⟨3797243,4061890⟩,
  ⟨3797184,4061835⟩,
  ⟨3797125,4061779⟩,
  ⟨3797065,4061723⟩,
  ⟨3797006,4061668⟩,
  ⟨3796946,4061612⟩,
  ⟨3796887,4061556⟩,
  ⟨3796827,4061501⟩,
  ⟨3796768,4061445⟩,
  ⟨3796708,4061390⟩,
  ⟨3796649,4061334⟩,
  ⟨3796590,4061278⟩,
  ⟨3796530,4061223⟩,
  ⟨3796471,4061167⟩,
  ⟨3796411,4061112⟩,
  ⟨3796352,4061056⟩,
  ⟨3796293,4061000⟩,
  ⟨3796233,4060945⟩,
  ⟨3796174,4060889⟩,
  ⟨3796115,4060834⟩,
  ⟨3796055,4060778⟩,
  ⟨3795996,4060723⟩,
  ⟨3795936,4060667⟩,
  ⟨3795877,4060612⟩,
  ⟨3795818,4060556⟩,
  ⟨3795758,4060501⟩,
  ⟨3795699,4060445⟩,
  ⟨3795640,4060390⟩,
  ⟨3795581,4060334⟩,
  ⟨3795521,4060279⟩
]

theorem screenA482200Block08384_08416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08384 screenA482200Boundary08416 screenA482200Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8384 screenA482200Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08416_08448 : List CellEndpoint := [
  ⟨3795462,4060223⟩,
  ⟨3795403,4060168⟩,
  ⟨3795343,4060112⟩,
  ⟨3795284,4060057⟩,
  ⟨3795225,4060001⟩,
  ⟨3795166,4059946⟩,
  ⟨3795106,4059890⟩,
  ⟨3795047,4059835⟩,
  ⟨3794988,4059779⟩,
  ⟨3794929,4059724⟩,
  ⟨3794869,4059669⟩,
  ⟨3794810,4059613⟩,
  ⟨3794751,4059558⟩,
  ⟨3794692,4059502⟩,
  ⟨3794632,4059447⟩,
  ⟨3794573,4059392⟩,
  ⟨3794514,4059336⟩,
  ⟨3794455,4059281⟩,
  ⟨3794396,4059225⟩,
  ⟨3794336,4059170⟩,
  ⟨3794277,4059115⟩,
  ⟨3794218,4059059⟩,
  ⟨3794159,4059004⟩,
  ⟨3794100,4058949⟩,
  ⟨3794040,4058893⟩,
  ⟨3793981,4058838⟩,
  ⟨3793922,4058783⟩,
  ⟨3793863,4058727⟩,
  ⟨3793804,4058672⟩,
  ⟨3793745,4058617⟩,
  ⟨3793686,4058561⟩,
  ⟨3793626,4058506⟩
]

theorem screenA482200Block08416_08448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08416 screenA482200Boundary08448 screenA482200Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8416 screenA482200Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08448_08480 : List CellEndpoint := [
  ⟨3793567,4058451⟩,
  ⟨3793508,4058395⟩,
  ⟨3793449,4058340⟩,
  ⟨3793390,4058285⟩,
  ⟨3793331,4058229⟩,
  ⟨3793272,4058174⟩,
  ⟨3793213,4058119⟩,
  ⟨3793154,4058064⟩,
  ⟨3793095,4058008⟩,
  ⟨3793036,4057953⟩,
  ⟨3792977,4057898⟩,
  ⟨3792917,4057843⟩,
  ⟨3792858,4057787⟩,
  ⟨3792799,4057732⟩,
  ⟨3792740,4057677⟩,
  ⟨3792681,4057622⟩,
  ⟨3792622,4057567⟩,
  ⟨3792563,4057511⟩,
  ⟨3792504,4057456⟩,
  ⟨3792445,4057401⟩,
  ⟨3792386,4057346⟩,
  ⟨3792327,4057291⟩,
  ⟨3792268,4057236⟩,
  ⟨3792209,4057180⟩,
  ⟨3792150,4057125⟩,
  ⟨3792091,4057070⟩,
  ⟨3792032,4057015⟩,
  ⟨3791974,4056960⟩,
  ⟨3791915,4056905⟩,
  ⟨3791856,4056850⟩,
  ⟨3791797,4056794⟩,
  ⟨3791738,4056739⟩
]

theorem screenA482200Block08448_08480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08448 screenA482200Boundary08480 screenA482200Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8448 screenA482200Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08480_08512 : List CellEndpoint := [
  ⟨3791679,4056684⟩,
  ⟨3791620,4056629⟩,
  ⟨3791561,4056574⟩,
  ⟨3791502,4056519⟩,
  ⟨3791443,4056464⟩,
  ⟨3791384,4056409⟩,
  ⟨3791325,4056354⟩,
  ⟨3791267,4056299⟩,
  ⟨3791208,4056243⟩,
  ⟨3791149,4056188⟩,
  ⟨3791090,4056133⟩,
  ⟨3791031,4056078⟩,
  ⟨3790972,4056023⟩,
  ⟨3790913,4055968⟩,
  ⟨3790855,4055913⟩,
  ⟨3790796,4055858⟩,
  ⟨3790737,4055803⟩,
  ⟨3790678,4055748⟩,
  ⟨3790619,4055693⟩,
  ⟨3790561,4055638⟩,
  ⟨3790502,4055583⟩,
  ⟨3790443,4055528⟩,
  ⟨3790384,4055473⟩,
  ⟨3790325,4055418⟩,
  ⟨3790267,4055363⟩,
  ⟨3790208,4055308⟩,
  ⟨3790149,4055253⟩,
  ⟨3790090,4055198⟩,
  ⟨3790032,4055143⟩,
  ⟨3789973,4055088⟩,
  ⟨3789914,4055033⟩,
  ⟨3789855,4054979⟩
]

theorem screenA482200Block08480_08512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08480 screenA482200Boundary08512 screenA482200Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8480 screenA482200Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08512_08544 : List CellEndpoint := [
  ⟨3789797,4054924⟩,
  ⟨3789738,4054869⟩,
  ⟨3789679,4054814⟩,
  ⟨3789620,4054759⟩,
  ⟨3789562,4054704⟩,
  ⟨3789503,4054649⟩,
  ⟨3789444,4054594⟩,
  ⟨3789386,4054539⟩,
  ⟨3789327,4054484⟩,
  ⟨3789268,4054430⟩,
  ⟨3789210,4054375⟩,
  ⟨3789151,4054320⟩,
  ⟨3789092,4054265⟩,
  ⟨3789034,4054210⟩,
  ⟨3788975,4054155⟩,
  ⟨3788916,4054100⟩,
  ⟨3788858,4054046⟩,
  ⟨3788799,4053991⟩,
  ⟨3788741,4053936⟩,
  ⟨3788682,4053881⟩,
  ⟨3788623,4053826⟩,
  ⟨3788565,4053772⟩,
  ⟨3788506,4053717⟩,
  ⟨3788448,4053662⟩,
  ⟨3788389,4053607⟩,
  ⟨3788330,4053552⟩,
  ⟨3788272,4053498⟩,
  ⟨3788213,4053443⟩,
  ⟨3788155,4053388⟩,
  ⟨3788096,4053333⟩,
  ⟨3788037,4053279⟩,
  ⟨3787979,4053224⟩
]

theorem screenA482200Block08512_08544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08512 screenA482200Boundary08544 screenA482200Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8512 screenA482200Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08544_08576 : List CellEndpoint := [
  ⟨3787920,4053169⟩,
  ⟨3787862,4053114⟩,
  ⟨3787803,4053060⟩,
  ⟨3787745,4053005⟩,
  ⟨3787686,4052950⟩,
  ⟨3787628,4052895⟩,
  ⟨3787569,4052841⟩,
  ⟨3787511,4052786⟩,
  ⟨3787452,4052731⟩,
  ⟨3787394,4052677⟩,
  ⟨3787335,4052622⟩,
  ⟨3787277,4052567⟩,
  ⟨3787218,4052513⟩,
  ⟨3787160,4052458⟩,
  ⟨3787101,4052403⟩,
  ⟨3787043,4052349⟩,
  ⟨3786984,4052294⟩,
  ⟨3786926,4052239⟩,
  ⟨3786867,4052185⟩,
  ⟨3786809,4052130⟩,
  ⟨3786750,4052075⟩,
  ⟨3786692,4052021⟩,
  ⟨3786634,4051966⟩,
  ⟨3786575,4051912⟩,
  ⟨3786517,4051857⟩,
  ⟨3786458,4051802⟩,
  ⟨3786400,4051748⟩,
  ⟨3786342,4051693⟩,
  ⟨3786283,4051639⟩,
  ⟨3786225,4051584⟩,
  ⟨3786166,4051529⟩,
  ⟨3786108,4051475⟩
]

theorem screenA482200Block08544_08576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08544 screenA482200Boundary08576 screenA482200Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8544 screenA482200Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08576_08608 : List CellEndpoint := [
  ⟨3786050,4051420⟩,
  ⟨3785991,4051366⟩,
  ⟨3785933,4051311⟩,
  ⟨3785875,4051257⟩,
  ⟨3785816,4051202⟩,
  ⟨3785758,4051148⟩,
  ⟨3785700,4051093⟩,
  ⟨3785641,4051039⟩,
  ⟨3785583,4050984⟩,
  ⟨3785525,4050930⟩,
  ⟨3785466,4050875⟩,
  ⟨3785408,4050821⟩,
  ⟨3785350,4050766⟩,
  ⟨3785291,4050712⟩,
  ⟨3785233,4050657⟩,
  ⟨3785175,4050603⟩,
  ⟨3785117,4050548⟩,
  ⟨3785058,4050494⟩,
  ⟨3785000,4050439⟩,
  ⟨3784942,4050385⟩,
  ⟨3784884,4050330⟩,
  ⟨3784825,4050276⟩,
  ⟨3784767,4050221⟩,
  ⟨3784709,4050167⟩,
  ⟨3784651,4050113⟩,
  ⟨3784592,4050058⟩,
  ⟨3784534,4050004⟩,
  ⟨3784476,4049949⟩,
  ⟨3784418,4049895⟩,
  ⟨3784360,4049841⟩,
  ⟨3784301,4049786⟩,
  ⟨3784243,4049732⟩
]

theorem screenA482200Block08576_08608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08576 screenA482200Boundary08608 screenA482200Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8576 screenA482200Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08608_08640 : List CellEndpoint := [
  ⟨3784185,4049677⟩,
  ⟨3784127,4049623⟩,
  ⟨3784069,4049569⟩,
  ⟨3784011,4049514⟩,
  ⟨3783952,4049460⟩,
  ⟨3783894,4049406⟩,
  ⟨3783836,4049351⟩,
  ⟨3783778,4049297⟩,
  ⟨3783720,4049243⟩,
  ⟨3783662,4049188⟩,
  ⟨3783604,4049134⟩,
  ⟨3783545,4049080⟩,
  ⟨3783487,4049025⟩,
  ⟨3783429,4048971⟩,
  ⟨3783371,4048917⟩,
  ⟨3783313,4048862⟩,
  ⟨3783255,4048808⟩,
  ⟨3783197,4048754⟩,
  ⟨3783139,4048700⟩,
  ⟨3783081,4048645⟩,
  ⟨3783023,4048591⟩,
  ⟨3782965,4048537⟩,
  ⟨3782907,4048483⟩,
  ⟨3782849,4048428⟩,
  ⟨3782791,4048374⟩,
  ⟨3782733,4048320⟩,
  ⟨3782675,4048266⟩,
  ⟨3782616,4048211⟩,
  ⟨3782558,4048157⟩,
  ⟨3782500,4048103⟩,
  ⟨3782442,4048049⟩,
  ⟨3782384,4047995⟩
]

theorem screenA482200Block08608_08640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08608 screenA482200Boundary08640 screenA482200Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8608 screenA482200Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08640_08672 : List CellEndpoint := [
  ⟨3782326,4047940⟩,
  ⟨3782269,4047886⟩,
  ⟨3782211,4047832⟩,
  ⟨3782153,4047778⟩,
  ⟨3782095,4047724⟩,
  ⟨3782037,4047669⟩,
  ⟨3781979,4047615⟩,
  ⟨3781921,4047561⟩,
  ⟨3781863,4047507⟩,
  ⟨3781805,4047453⟩,
  ⟨3781747,4047399⟩,
  ⟨3781689,4047345⟩,
  ⟨3781631,4047290⟩,
  ⟨3781573,4047236⟩,
  ⟨3781515,4047182⟩,
  ⟨3781457,4047128⟩,
  ⟨3781399,4047074⟩,
  ⟨3781342,4047020⟩,
  ⟨3781284,4046966⟩,
  ⟨3781226,4046912⟩,
  ⟨3781168,4046858⟩,
  ⟨3781110,4046803⟩,
  ⟨3781052,4046749⟩,
  ⟨3780994,4046695⟩,
  ⟨3780936,4046641⟩,
  ⟨3780878,4046587⟩,
  ⟨3780821,4046533⟩,
  ⟨3780763,4046479⟩,
  ⟨3780705,4046425⟩,
  ⟨3780647,4046371⟩,
  ⟨3780589,4046317⟩,
  ⟨3780531,4046263⟩
]

theorem screenA482200Block08640_08672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08640 screenA482200Boundary08672 screenA482200Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8640 screenA482200Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08672_08704 : List CellEndpoint := [
  ⟨3780474,4046209⟩,
  ⟨3780416,4046155⟩,
  ⟨3780358,4046101⟩,
  ⟨3780300,4046047⟩,
  ⟨3780242,4045993⟩,
  ⟨3780185,4045939⟩,
  ⟨3780127,4045885⟩,
  ⟨3780069,4045831⟩,
  ⟨3780011,4045777⟩,
  ⟨3779953,4045723⟩,
  ⟨3779896,4045669⟩,
  ⟨3779838,4045615⟩,
  ⟨3779780,4045561⟩,
  ⟨3779722,4045507⟩,
  ⟨3779665,4045453⟩,
  ⟨3779607,4045399⟩,
  ⟨3779549,4045345⟩,
  ⟨3779491,4045292⟩,
  ⟨3779434,4045238⟩,
  ⟨3779376,4045184⟩,
  ⟨3779318,4045130⟩,
  ⟨3779261,4045076⟩,
  ⟨3779203,4045022⟩,
  ⟨3779145,4044968⟩,
  ⟨3779088,4044914⟩,
  ⟨3779030,4044860⟩,
  ⟨3778972,4044806⟩,
  ⟨3778915,4044753⟩,
  ⟨3778857,4044699⟩,
  ⟨3778799,4044645⟩,
  ⟨3778742,4044591⟩,
  ⟨3778684,4044537⟩
]

theorem screenA482200Block08672_08704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08672 screenA482200Boundary08704 screenA482200Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8672 screenA482200Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08192_08256 : List CellEndpoint := screenA482200Rows08192_08224++screenA482200Rows08224_08256
theorem screenA482200Block08192_08256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary08256 screenA482200Rows08192_08256 :=
  screenA482200Block08192_08224.append screenA482200Block08224_08256

def screenA482200Rows08256_08320 : List CellEndpoint := screenA482200Rows08256_08288++screenA482200Rows08288_08320
theorem screenA482200Block08256_08320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08256 screenA482200Boundary08320 screenA482200Rows08256_08320 :=
  screenA482200Block08256_08288.append screenA482200Block08288_08320

def screenA482200Rows08192_08320 : List CellEndpoint := screenA482200Rows08192_08256++screenA482200Rows08256_08320
theorem screenA482200Block08192_08320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary08320 screenA482200Rows08192_08320 :=
  screenA482200Block08192_08256.append screenA482200Block08256_08320

def screenA482200Rows08320_08384 : List CellEndpoint := screenA482200Rows08320_08352++screenA482200Rows08352_08384
theorem screenA482200Block08320_08384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08320 screenA482200Boundary08384 screenA482200Rows08320_08384 :=
  screenA482200Block08320_08352.append screenA482200Block08352_08384

def screenA482200Rows08384_08448 : List CellEndpoint := screenA482200Rows08384_08416++screenA482200Rows08416_08448
theorem screenA482200Block08384_08448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08384 screenA482200Boundary08448 screenA482200Rows08384_08448 :=
  screenA482200Block08384_08416.append screenA482200Block08416_08448

def screenA482200Rows08320_08448 : List CellEndpoint := screenA482200Rows08320_08384++screenA482200Rows08384_08448
theorem screenA482200Block08320_08448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08320 screenA482200Boundary08448 screenA482200Rows08320_08448 :=
  screenA482200Block08320_08384.append screenA482200Block08384_08448

def screenA482200Rows08192_08448 : List CellEndpoint := screenA482200Rows08192_08320++screenA482200Rows08320_08448
theorem screenA482200Block08192_08448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary08448 screenA482200Rows08192_08448 :=
  screenA482200Block08192_08320.append screenA482200Block08320_08448

def screenA482200Rows08448_08512 : List CellEndpoint := screenA482200Rows08448_08480++screenA482200Rows08480_08512
theorem screenA482200Block08448_08512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08448 screenA482200Boundary08512 screenA482200Rows08448_08512 :=
  screenA482200Block08448_08480.append screenA482200Block08480_08512

def screenA482200Rows08512_08576 : List CellEndpoint := screenA482200Rows08512_08544++screenA482200Rows08544_08576
theorem screenA482200Block08512_08576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08512 screenA482200Boundary08576 screenA482200Rows08512_08576 :=
  screenA482200Block08512_08544.append screenA482200Block08544_08576

def screenA482200Rows08448_08576 : List CellEndpoint := screenA482200Rows08448_08512++screenA482200Rows08512_08576
theorem screenA482200Block08448_08576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08448 screenA482200Boundary08576 screenA482200Rows08448_08576 :=
  screenA482200Block08448_08512.append screenA482200Block08512_08576

def screenA482200Rows08576_08640 : List CellEndpoint := screenA482200Rows08576_08608++screenA482200Rows08608_08640
theorem screenA482200Block08576_08640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08576 screenA482200Boundary08640 screenA482200Rows08576_08640 :=
  screenA482200Block08576_08608.append screenA482200Block08608_08640

def screenA482200Rows08640_08704 : List CellEndpoint := screenA482200Rows08640_08672++screenA482200Rows08672_08704
theorem screenA482200Block08640_08704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08640 screenA482200Boundary08704 screenA482200Rows08640_08704 :=
  screenA482200Block08640_08672.append screenA482200Block08672_08704

def screenA482200Rows08576_08704 : List CellEndpoint := screenA482200Rows08576_08640++screenA482200Rows08640_08704
theorem screenA482200Block08576_08704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08576 screenA482200Boundary08704 screenA482200Rows08576_08704 :=
  screenA482200Block08576_08640.append screenA482200Block08640_08704

def screenA482200Rows08448_08704 : List CellEndpoint := screenA482200Rows08448_08576++screenA482200Rows08576_08704
theorem screenA482200Block08448_08704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08448 screenA482200Boundary08704 screenA482200Rows08448_08704 :=
  screenA482200Block08448_08576.append screenA482200Block08576_08704

def screenA482200Rows08192_08704 : List CellEndpoint := screenA482200Rows08192_08448++screenA482200Rows08448_08704
theorem screenA482200Block08192_08704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary08704 screenA482200Rows08192_08704 :=
  screenA482200Block08192_08448.append screenA482200Block08448_08704

end V8.RealModel.ScreenGrid
