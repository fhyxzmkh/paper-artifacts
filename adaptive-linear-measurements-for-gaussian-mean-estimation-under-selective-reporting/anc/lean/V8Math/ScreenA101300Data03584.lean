import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows03584_03616 : List CellEndpoint := [
  ⟨3810328,4073896⟩,
  ⟨3810190,4073766⟩,
  ⟨3810052,4073636⟩,
  ⟨3809914,4073507⟩,
  ⟨3809776,4073377⟩,
  ⟨3809638,4073247⟩,
  ⟨3809501,4073117⟩,
  ⟨3809363,4072988⟩,
  ⟨3809225,4072858⟩,
  ⟨3809088,4072728⟩,
  ⟨3808950,4072599⟩,
  ⟨3808812,4072469⟩,
  ⟨3808675,4072340⟩,
  ⟨3808537,4072210⟩,
  ⟨3808400,4072081⟩,
  ⟨3808262,4071951⟩,
  ⟨3808125,4071822⟩,
  ⟨3807988,4071693⟩,
  ⟨3807850,4071563⟩,
  ⟨3807713,4071434⟩,
  ⟨3807576,4071305⟩,
  ⟨3807438,4071176⟩,
  ⟨3807301,4071046⟩,
  ⟨3807164,4070917⟩,
  ⟨3807027,4070788⟩,
  ⟨3806890,4070659⟩,
  ⟨3806753,4070530⟩,
  ⟨3806616,4070401⟩,
  ⟨3806479,4070272⟩,
  ⟨3806342,4070143⟩,
  ⟨3806205,4070014⟩,
  ⟨3806068,4069885⟩
]

theorem screenA101300Block03584_03616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03584 screenA101300Boundary03616 screenA101300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3584 screenA101300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03616_03648 : List CellEndpoint := [
  ⟨3805931,4069756⟩,
  ⟨3805794,4069627⟩,
  ⟨3805657,4069498⟩,
  ⟨3805521,4069370⟩,
  ⟨3805384,4069241⟩,
  ⟨3805247,4069112⟩,
  ⟨3805111,4068984⟩,
  ⟨3804974,4068855⟩,
  ⟨3804837,4068726⟩,
  ⟨3804701,4068598⟩,
  ⟨3804564,4068469⟩,
  ⟨3804428,4068341⟩,
  ⟨3804291,4068212⟩,
  ⟨3804155,4068084⟩,
  ⟨3804018,4067955⟩,
  ⟨3803882,4067827⟩,
  ⟨3803746,4067698⟩,
  ⟨3803609,4067570⟩,
  ⟨3803473,4067442⟩,
  ⟨3803337,4067313⟩,
  ⟨3803201,4067185⟩,
  ⟨3803065,4067057⟩,
  ⟨3802928,4066929⟩,
  ⟨3802792,4066801⟩,
  ⟨3802656,4066673⟩,
  ⟨3802520,4066545⟩,
  ⟨3802384,4066416⟩,
  ⟨3802248,4066288⟩,
  ⟨3802112,4066160⟩,
  ⟨3801976,4066032⟩,
  ⟨3801840,4065905⟩,
  ⟨3801705,4065777⟩
]

theorem screenA101300Block03616_03648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03616 screenA101300Boundary03648 screenA101300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3616 screenA101300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03648_03680 : List CellEndpoint := [
  ⟨3801569,4065649⟩,
  ⟨3801433,4065521⟩,
  ⟨3801297,4065393⟩,
  ⟨3801162,4065265⟩,
  ⟨3801026,4065138⟩,
  ⟨3800890,4065010⟩,
  ⟨3800755,4064882⟩,
  ⟨3800619,4064755⟩,
  ⟨3800484,4064627⟩,
  ⟨3800348,4064499⟩,
  ⟨3800213,4064372⟩,
  ⟨3800077,4064244⟩,
  ⟨3799942,4064117⟩,
  ⟨3799806,4063989⟩,
  ⟨3799671,4063862⟩,
  ⟨3799536,4063735⟩,
  ⟨3799400,4063607⟩,
  ⟨3799265,4063480⟩,
  ⟨3799130,4063353⟩,
  ⟨3798995,4063225⟩,
  ⟨3798860,4063098⟩,
  ⟨3798724,4062971⟩,
  ⟨3798589,4062844⟩,
  ⟨3798454,4062717⟩,
  ⟨3798319,4062589⟩,
  ⟨3798184,4062462⟩,
  ⟨3798049,4062335⟩,
  ⟨3797914,4062208⟩,
  ⟨3797779,4062081⟩,
  ⟨3797645,4061954⟩,
  ⟨3797510,4061827⟩,
  ⟨3797375,4061700⟩
]

theorem screenA101300Block03648_03680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03648 screenA101300Boundary03680 screenA101300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3648 screenA101300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03680_03712 : List CellEndpoint := [
  ⟨3797240,4061574⟩,
  ⟨3797105,4061447⟩,
  ⟨3796971,4061320⟩,
  ⟨3796836,4061193⟩,
  ⟨3796701,4061066⟩,
  ⟨3796567,4060940⟩,
  ⟨3796432,4060813⟩,
  ⟨3796298,4060686⟩,
  ⟨3796163,4060560⟩,
  ⟨3796029,4060433⟩,
  ⟨3795894,4060307⟩,
  ⟨3795760,4060180⟩,
  ⟨3795626,4060054⟩,
  ⟨3795491,4059927⟩,
  ⟨3795357,4059801⟩,
  ⟨3795223,4059674⟩,
  ⟨3795088,4059548⟩,
  ⟨3794954,4059422⟩,
  ⟨3794820,4059295⟩,
  ⟨3794686,4059169⟩,
  ⟨3794552,4059043⟩,
  ⟨3794418,4058917⟩,
  ⟨3794284,4058790⟩,
  ⟨3794149,4058664⟩,
  ⟨3794015,4058538⟩,
  ⟨3793882,4058412⟩,
  ⟨3793748,4058286⟩,
  ⟨3793614,4058160⟩,
  ⟨3793480,4058034⟩,
  ⟨3793346,4057908⟩,
  ⟨3793212,4057782⟩,
  ⟨3793078,4057656⟩
]

theorem screenA101300Block03680_03712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03680 screenA101300Boundary03712 screenA101300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3680 screenA101300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03712_03744 : List CellEndpoint := [
  ⟨3792945,4057530⟩,
  ⟨3792811,4057404⟩,
  ⟨3792677,4057278⟩,
  ⟨3792544,4057153⟩,
  ⟨3792410,4057027⟩,
  ⟨3792276,4056901⟩,
  ⟨3792143,4056775⟩,
  ⟨3792009,4056650⟩,
  ⟨3791876,4056524⟩,
  ⟨3791742,4056398⟩,
  ⟨3791609,4056273⟩,
  ⟨3791476,4056147⟩,
  ⟨3791342,4056022⟩,
  ⟨3791209,4055896⟩,
  ⟨3791076,4055771⟩,
  ⟨3790942,4055645⟩,
  ⟨3790809,4055520⟩,
  ⟨3790676,4055395⟩,
  ⟨3790543,4055269⟩,
  ⟨3790410,4055144⟩,
  ⟨3790277,4055019⟩,
  ⟨3790143,4054893⟩,
  ⟨3790010,4054768⟩,
  ⟨3789877,4054643⟩,
  ⟨3789744,4054518⟩,
  ⟨3789611,4054393⟩,
  ⟨3789479,4054268⟩,
  ⟨3789346,4054143⟩,
  ⟨3789213,4054018⟩,
  ⟨3789080,4053892⟩,
  ⟨3788947,4053768⟩,
  ⟨3788814,4053643⟩
]

theorem screenA101300Block03712_03744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03712 screenA101300Boundary03744 screenA101300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3712 screenA101300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03744_03776 : List CellEndpoint := [
  ⟨3788682,4053518⟩,
  ⟨3788549,4053393⟩,
  ⟨3788416,4053268⟩,
  ⟨3788284,4053143⟩,
  ⟨3788151,4053018⟩,
  ⟨3788018,4052893⟩,
  ⟨3787886,4052769⟩,
  ⟨3787753,4052644⟩,
  ⟨3787621,4052519⟩,
  ⟨3787488,4052395⟩,
  ⟨3787356,4052270⟩,
  ⟨3787224,4052145⟩,
  ⟨3787091,4052021⟩,
  ⟨3786959,4051896⟩,
  ⟨3786827,4051772⟩,
  ⟨3786694,4051647⟩,
  ⟨3786562,4051523⟩,
  ⟨3786430,4051399⟩,
  ⟨3786298,4051274⟩,
  ⟨3786166,4051150⟩,
  ⟨3786034,4051025⟩,
  ⟨3785901,4050901⟩,
  ⟨3785769,4050777⟩,
  ⟨3785637,4050653⟩,
  ⟨3785505,4050528⟩,
  ⟨3785373,4050404⟩,
  ⟨3785242,4050280⟩,
  ⟨3785110,4050156⟩,
  ⟨3784978,4050032⟩,
  ⟨3784846,4049908⟩,
  ⟨3784714,4049784⟩,
  ⟨3784582,4049660⟩
]

theorem screenA101300Block03744_03776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03744 screenA101300Boundary03776 screenA101300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3744 screenA101300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03776_03808 : List CellEndpoint := [
  ⟨3784451,4049536⟩,
  ⟨3784319,4049412⟩,
  ⟨3784187,4049288⟩,
  ⟨3784056,4049164⟩,
  ⟨3783924,4049040⟩,
  ⟨3783792,4048916⟩,
  ⟨3783661,4048793⟩,
  ⟨3783529,4048669⟩,
  ⟨3783398,4048545⟩,
  ⟨3783266,4048421⟩,
  ⟨3783135,4048298⟩,
  ⟨3783004,4048174⟩,
  ⟨3782872,4048050⟩,
  ⟨3782741,4047927⟩,
  ⟨3782609,4047803⟩,
  ⟨3782478,4047680⟩,
  ⟨3782347,4047556⟩,
  ⟨3782216,4047433⟩,
  ⟨3782085,4047309⟩,
  ⟨3781953,4047186⟩,
  ⟨3781822,4047062⟩,
  ⟨3781691,4046939⟩,
  ⟨3781560,4046816⟩,
  ⟨3781429,4046692⟩,
  ⟨3781298,4046569⟩,
  ⟨3781167,4046446⟩,
  ⟨3781036,4046323⟩,
  ⟨3780905,4046200⟩,
  ⟨3780774,4046076⟩,
  ⟨3780643,4045953⟩,
  ⟨3780513,4045830⟩,
  ⟨3780382,4045707⟩
]

theorem screenA101300Block03776_03808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03776 screenA101300Boundary03808 screenA101300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3776 screenA101300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03808_03840 : List CellEndpoint := [
  ⟨3780251,4045584⟩,
  ⟨3780120,4045461⟩,
  ⟨3779990,4045338⟩,
  ⟨3779859,4045215⟩,
  ⟨3779728,4045092⟩,
  ⟨3779598,4044969⟩,
  ⟨3779467,4044846⟩,
  ⟨3779337,4044724⟩,
  ⟨3779206,4044601⟩,
  ⟨3779076,4044478⟩,
  ⟨3778945,4044355⟩,
  ⟨3778815,4044233⟩,
  ⟨3778684,4044110⟩,
  ⟨3778554,4043987⟩,
  ⟨3778424,4043865⟩,
  ⟨3778293,4043742⟩,
  ⟨3778163,4043619⟩,
  ⟨3778033,4043497⟩,
  ⟨3777902,4043374⟩,
  ⟨3777772,4043252⟩,
  ⟨3777642,4043129⟩,
  ⟨3777512,4043007⟩,
  ⟨3777382,4042884⟩,
  ⟨3777252,4042762⟩,
  ⟨3777122,4042640⟩,
  ⟨3776992,4042517⟩,
  ⟨3776862,4042395⟩,
  ⟨3776732,4042273⟩,
  ⟨3776602,4042151⟩,
  ⟨3776472,4042028⟩,
  ⟨3776342,4041906⟩,
  ⟨3776212,4041784⟩
]

theorem screenA101300Block03808_03840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03808 screenA101300Boundary03840 screenA101300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3808 screenA101300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03840_03872 : List CellEndpoint := [
  ⟨3776083,4041662⟩,
  ⟨3775953,4041540⟩,
  ⟨3775823,4041418⟩,
  ⟨3775693,4041296⟩,
  ⟨3775564,4041174⟩,
  ⟨3775434,4041052⟩,
  ⟨3775304,4040930⟩,
  ⟨3775175,4040808⟩,
  ⟨3775045,4040686⟩,
  ⟨3774916,4040564⟩,
  ⟨3774786,4040442⟩,
  ⟨3774657,4040320⟩,
  ⟨3774527,4040199⟩,
  ⟨3774398,4040077⟩,
  ⟨3774268,4039955⟩,
  ⟨3774139,4039834⟩,
  ⟨3774010,4039712⟩,
  ⟨3773880,4039590⟩,
  ⟨3773751,4039469⟩,
  ⟨3773622,4039347⟩,
  ⟨3773493,4039225⟩,
  ⟨3773363,4039104⟩,
  ⟨3773234,4038982⟩,
  ⟨3773105,4038861⟩,
  ⟨3772976,4038740⟩,
  ⟨3772847,4038618⟩,
  ⟨3772718,4038497⟩,
  ⟨3772589,4038375⟩,
  ⟨3772460,4038254⟩,
  ⟨3772331,4038133⟩,
  ⟨3772202,4038011⟩,
  ⟨3772073,4037890⟩
]

theorem screenA101300Block03840_03872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03840 screenA101300Boundary03872 screenA101300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3840 screenA101300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03872_03904 : List CellEndpoint := [
  ⟨3771944,4037769⟩,
  ⟨3771816,4037648⟩,
  ⟨3771687,4037527⟩,
  ⟨3771558,4037405⟩,
  ⟨3771429,4037284⟩,
  ⟨3771301,4037163⟩,
  ⟨3771172,4037042⟩,
  ⟨3771043,4036921⟩,
  ⟨3770915,4036800⟩,
  ⟨3770786,4036679⟩,
  ⟨3770657,4036558⟩,
  ⟨3770529,4036437⟩,
  ⟨3770400,4036317⟩,
  ⟨3770272,4036196⟩,
  ⟨3770143,4036075⟩,
  ⟨3770015,4035954⟩,
  ⟨3769887,4035833⟩,
  ⟨3769758,4035713⟩,
  ⟨3769630,4035592⟩,
  ⟨3769502,4035471⟩,
  ⟨3769373,4035350⟩,
  ⟨3769245,4035230⟩,
  ⟨3769117,4035109⟩,
  ⟨3768989,4034989⟩,
  ⟨3768861,4034868⟩,
  ⟨3768732,4034748⟩,
  ⟨3768604,4034627⟩,
  ⟨3768476,4034507⟩,
  ⟨3768348,4034386⟩,
  ⟨3768220,4034266⟩,
  ⟨3768092,4034145⟩,
  ⟨3767964,4034025⟩
]

theorem screenA101300Block03872_03904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03872 screenA101300Boundary03904 screenA101300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3872 screenA101300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03904_03936 : List CellEndpoint := [
  ⟨3767836,4033905⟩,
  ⟨3767708,4033784⟩,
  ⟨3767581,4033664⟩,
  ⟨3767453,4033544⟩,
  ⟨3767325,4033424⟩,
  ⟨3767197,4033303⟩,
  ⟨3767069,4033183⟩,
  ⟨3766942,4033063⟩,
  ⟨3766814,4032943⟩,
  ⟨3766686,4032823⟩,
  ⟨3766559,4032703⟩,
  ⟨3766431,4032583⟩,
  ⟨3766303,4032463⟩,
  ⟨3766176,4032343⟩,
  ⟨3766048,4032223⟩,
  ⟨3765921,4032103⟩,
  ⟨3765793,4031983⟩,
  ⟨3765666,4031863⟩,
  ⟨3765538,4031743⟩,
  ⟨3765411,4031624⟩,
  ⟨3765284,4031504⟩,
  ⟨3765156,4031384⟩,
  ⟨3765029,4031264⟩,
  ⟨3764902,4031145⟩,
  ⟨3764775,4031025⟩,
  ⟨3764647,4030905⟩,
  ⟨3764520,4030786⟩,
  ⟨3764393,4030666⟩,
  ⟨3764266,4030547⟩,
  ⟨3764139,4030427⟩,
  ⟨3764012,4030308⟩,
  ⟨3763885,4030188⟩
]

theorem screenA101300Block03904_03936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03904 screenA101300Boundary03936 screenA101300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3904 screenA101300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03936_03968 : List CellEndpoint := [
  ⟨3763758,4030069⟩,
  ⟨3763631,4029949⟩,
  ⟨3763504,4029830⟩,
  ⟨3763377,4029710⟩,
  ⟨3763250,4029591⟩,
  ⟨3763123,4029472⟩,
  ⟨3762996,4029352⟩,
  ⟨3762869,4029233⟩,
  ⟨3762743,4029114⟩,
  ⟨3762616,4028995⟩,
  ⟨3762489,4028876⟩,
  ⟨3762362,4028756⟩,
  ⟨3762236,4028637⟩,
  ⟨3762109,4028518⟩,
  ⟨3761982,4028399⟩,
  ⟨3761856,4028280⟩,
  ⟨3761729,4028161⟩,
  ⟨3761603,4028042⟩,
  ⟨3761476,4027923⟩,
  ⟨3761350,4027804⟩,
  ⟨3761223,4027685⟩,
  ⟨3761097,4027566⟩,
  ⟨3760971,4027448⟩,
  ⟨3760844,4027329⟩,
  ⟨3760718,4027210⟩,
  ⟨3760592,4027091⟩,
  ⟨3760465,4026972⟩,
  ⟨3760339,4026854⟩,
  ⟨3760213,4026735⟩,
  ⟨3760087,4026616⟩,
  ⟨3759960,4026498⟩,
  ⟨3759834,4026379⟩
]

theorem screenA101300Block03936_03968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03936 screenA101300Boundary03968 screenA101300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3936 screenA101300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03968_04000 : List CellEndpoint := [
  ⟨3759708,4026260⟩,
  ⟨3759582,4026142⟩,
  ⟨3759456,4026023⟩,
  ⟨3759330,4025905⟩,
  ⟨3759204,4025786⟩,
  ⟨3759078,4025668⟩,
  ⟨3758952,4025549⟩,
  ⟨3758826,4025431⟩,
  ⟨3758700,4025313⟩,
  ⟨3758574,4025194⟩,
  ⟨3758449,4025076⟩,
  ⟨3758323,4024958⟩,
  ⟨3758197,4024839⟩,
  ⟨3758071,4024721⟩,
  ⟨3757946,4024603⟩,
  ⟨3757820,4024485⟩,
  ⟨3757694,4024367⟩,
  ⟨3757569,4024248⟩,
  ⟨3757443,4024130⟩,
  ⟨3757317,4024012⟩,
  ⟨3757192,4023894⟩,
  ⟨3757066,4023776⟩,
  ⟨3756941,4023658⟩,
  ⟨3756815,4023540⟩,
  ⟨3756690,4023422⟩,
  ⟨3756564,4023304⟩,
  ⟨3756439,4023186⟩,
  ⟨3756314,4023068⟩,
  ⟨3756188,4022951⟩,
  ⟨3756063,4022833⟩,
  ⟨3755938,4022715⟩,
  ⟨3755812,4022597⟩
]

theorem screenA101300Block03968_04000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03968 screenA101300Boundary04000 screenA101300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3968 screenA101300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04000_04032 : List CellEndpoint := [
  ⟨3755687,4022480⟩,
  ⟨3755562,4022362⟩,
  ⟨3755437,4022244⟩,
  ⟨3755312,4022126⟩,
  ⟨3755187,4022009⟩,
  ⟨3755062,4021891⟩,
  ⟨3754936,4021774⟩,
  ⟨3754811,4021656⟩,
  ⟨3754686,4021539⟩,
  ⟨3754561,4021421⟩,
  ⟨3754437,4021304⟩,
  ⟨3754312,4021186⟩,
  ⟨3754187,4021069⟩,
  ⟨3754062,4020951⟩,
  ⟨3753937,4020834⟩,
  ⟨3753812,4020717⟩,
  ⟨3753687,4020599⟩,
  ⟨3753563,4020482⟩,
  ⟨3753438,4020365⟩,
  ⟨3753313,4020247⟩,
  ⟨3753189,4020130⟩,
  ⟨3753064,4020013⟩,
  ⟨3752939,4019896⟩,
  ⟨3752815,4019779⟩,
  ⟨3752690,4019662⟩,
  ⟨3752566,4019544⟩,
  ⟨3752441,4019427⟩,
  ⟨3752317,4019310⟩,
  ⟨3752192,4019193⟩,
  ⟨3752068,4019076⟩,
  ⟨3751943,4018959⟩,
  ⟨3751819,4018843⟩
]

theorem screenA101300Block04000_04032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04000 screenA101300Boundary04032 screenA101300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4000 screenA101300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04032_04064 : List CellEndpoint := [
  ⟨3751695,4018726⟩,
  ⟨3751570,4018609⟩,
  ⟨3751446,4018492⟩,
  ⟨3751322,4018375⟩,
  ⟨3751197,4018258⟩,
  ⟨3751073,4018141⟩,
  ⟨3750949,4018025⟩,
  ⟨3750825,4017908⟩,
  ⟨3750701,4017791⟩,
  ⟨3750577,4017675⟩,
  ⟨3750453,4017558⟩,
  ⟨3750328,4017441⟩,
  ⟨3750204,4017325⟩,
  ⟨3750080,4017208⟩,
  ⟨3749956,4017092⟩,
  ⟨3749833,4016975⟩,
  ⟨3749709,4016859⟩,
  ⟨3749585,4016742⟩,
  ⟨3749461,4016626⟩,
  ⟨3749337,4016509⟩,
  ⟨3749213,4016393⟩,
  ⟨3749089,4016277⟩,
  ⟨3748966,4016160⟩,
  ⟨3748842,4016044⟩,
  ⟨3748718,4015928⟩,
  ⟨3748595,4015811⟩,
  ⟨3748471,4015695⟩,
  ⟨3748347,4015579⟩,
  ⟨3748224,4015463⟩,
  ⟨3748100,4015347⟩,
  ⟨3747977,4015230⟩,
  ⟨3747853,4015114⟩
]

theorem screenA101300Block04032_04064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04032 screenA101300Boundary04064 screenA101300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4032 screenA101300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04064_04096 : List CellEndpoint := [
  ⟨3747730,4014998⟩,
  ⟨3747606,4014882⟩,
  ⟨3747483,4014766⟩,
  ⟨3747359,4014650⟩,
  ⟨3747236,4014534⟩,
  ⟨3747112,4014418⟩,
  ⟨3746989,4014302⟩,
  ⟨3746866,4014186⟩,
  ⟨3746743,4014070⟩,
  ⟨3746619,4013955⟩,
  ⟨3746496,4013839⟩,
  ⟨3746373,4013723⟩,
  ⟨3746250,4013607⟩,
  ⟨3746127,4013491⟩,
  ⟨3746003,4013376⟩,
  ⟨3745880,4013260⟩,
  ⟨3745757,4013144⟩,
  ⟨3745634,4013029⟩,
  ⟨3745511,4012913⟩,
  ⟨3745388,4012797⟩,
  ⟨3745265,4012682⟩,
  ⟨3745142,4012566⟩,
  ⟨3745019,4012451⟩,
  ⟨3744897,4012335⟩,
  ⟨3744774,4012220⟩,
  ⟨3744651,4012104⟩,
  ⟨3744528,4011989⟩,
  ⟨3744405,4011874⟩,
  ⟨3744283,4011758⟩,
  ⟨3744160,4011643⟩,
  ⟨3744037,4011528⟩,
  ⟨3743915,4011412⟩
]

theorem screenA101300Block04064_04096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04064 screenA101300Boundary04096 screenA101300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4064 screenA101300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03584_03648 : List CellEndpoint := screenA101300Rows03584_03616++screenA101300Rows03616_03648
theorem screenA101300Block03584_03648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03584 screenA101300Boundary03648 screenA101300Rows03584_03648 :=
  screenA101300Block03584_03616.append screenA101300Block03616_03648

def screenA101300Rows03648_03712 : List CellEndpoint := screenA101300Rows03648_03680++screenA101300Rows03680_03712
theorem screenA101300Block03648_03712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03648 screenA101300Boundary03712 screenA101300Rows03648_03712 :=
  screenA101300Block03648_03680.append screenA101300Block03680_03712

def screenA101300Rows03584_03712 : List CellEndpoint := screenA101300Rows03584_03648++screenA101300Rows03648_03712
theorem screenA101300Block03584_03712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03584 screenA101300Boundary03712 screenA101300Rows03584_03712 :=
  screenA101300Block03584_03648.append screenA101300Block03648_03712

def screenA101300Rows03712_03776 : List CellEndpoint := screenA101300Rows03712_03744++screenA101300Rows03744_03776
theorem screenA101300Block03712_03776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03712 screenA101300Boundary03776 screenA101300Rows03712_03776 :=
  screenA101300Block03712_03744.append screenA101300Block03744_03776

def screenA101300Rows03776_03840 : List CellEndpoint := screenA101300Rows03776_03808++screenA101300Rows03808_03840
theorem screenA101300Block03776_03840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03776 screenA101300Boundary03840 screenA101300Rows03776_03840 :=
  screenA101300Block03776_03808.append screenA101300Block03808_03840

def screenA101300Rows03712_03840 : List CellEndpoint := screenA101300Rows03712_03776++screenA101300Rows03776_03840
theorem screenA101300Block03712_03840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03712 screenA101300Boundary03840 screenA101300Rows03712_03840 :=
  screenA101300Block03712_03776.append screenA101300Block03776_03840

def screenA101300Rows03584_03840 : List CellEndpoint := screenA101300Rows03584_03712++screenA101300Rows03712_03840
theorem screenA101300Block03584_03840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03584 screenA101300Boundary03840 screenA101300Rows03584_03840 :=
  screenA101300Block03584_03712.append screenA101300Block03712_03840

def screenA101300Rows03840_03904 : List CellEndpoint := screenA101300Rows03840_03872++screenA101300Rows03872_03904
theorem screenA101300Block03840_03904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03840 screenA101300Boundary03904 screenA101300Rows03840_03904 :=
  screenA101300Block03840_03872.append screenA101300Block03872_03904

def screenA101300Rows03904_03968 : List CellEndpoint := screenA101300Rows03904_03936++screenA101300Rows03936_03968
theorem screenA101300Block03904_03968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03904 screenA101300Boundary03968 screenA101300Rows03904_03968 :=
  screenA101300Block03904_03936.append screenA101300Block03936_03968

def screenA101300Rows03840_03968 : List CellEndpoint := screenA101300Rows03840_03904++screenA101300Rows03904_03968
theorem screenA101300Block03840_03968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03840 screenA101300Boundary03968 screenA101300Rows03840_03968 :=
  screenA101300Block03840_03904.append screenA101300Block03904_03968

def screenA101300Rows03968_04032 : List CellEndpoint := screenA101300Rows03968_04000++screenA101300Rows04000_04032
theorem screenA101300Block03968_04032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03968 screenA101300Boundary04032 screenA101300Rows03968_04032 :=
  screenA101300Block03968_04000.append screenA101300Block04000_04032

def screenA101300Rows04032_04096 : List CellEndpoint := screenA101300Rows04032_04064++screenA101300Rows04064_04096
theorem screenA101300Block04032_04096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04032 screenA101300Boundary04096 screenA101300Rows04032_04096 :=
  screenA101300Block04032_04064.append screenA101300Block04064_04096

def screenA101300Rows03968_04096 : List CellEndpoint := screenA101300Rows03968_04032++screenA101300Rows04032_04096
theorem screenA101300Block03968_04096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03968 screenA101300Boundary04096 screenA101300Rows03968_04096 :=
  screenA101300Block03968_04032.append screenA101300Block04032_04096

def screenA101300Rows03840_04096 : List CellEndpoint := screenA101300Rows03840_03968++screenA101300Rows03968_04096
theorem screenA101300Block03840_04096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03840 screenA101300Boundary04096 screenA101300Rows03840_04096 :=
  screenA101300Block03840_03968.append screenA101300Block03968_04096

def screenA101300Rows03584_04096 : List CellEndpoint := screenA101300Rows03584_03840++screenA101300Rows03840_04096
theorem screenA101300Block03584_04096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03584 screenA101300Boundary04096 screenA101300Rows03584_04096 :=
  screenA101300Block03584_03840.append screenA101300Block03840_04096

end V8.RealModel.ScreenGrid
