import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows01536_01568 : List CellEndpoint := [
  ⟨4227603,4468887⟩,
  ⟨4227310,4468608⟩,
  ⟨4227017,4468330⟩,
  ⟨4226725,4468052⟩,
  ⟨4226432,4467774⟩,
  ⟨4226140,4467496⟩,
  ⟨4225848,4467219⟩,
  ⟨4225557,4466941⟩,
  ⟨4225265,4466664⟩,
  ⟨4224974,4466387⟩,
  ⟨4224682,4466110⟩,
  ⟨4224391,4465833⟩,
  ⟨4224100,4465556⟩,
  ⟨4223810,4465280⟩,
  ⟨4223519,4465003⟩,
  ⟨4223229,4464727⟩,
  ⟨4222938,4464451⟩,
  ⟨4222648,4464175⟩,
  ⟨4222359,4463900⟩,
  ⟨4222069,4463624⟩,
  ⟨4221779,4463349⟩,
  ⟨4221490,4463073⟩,
  ⟨4221201,4462798⟩,
  ⟨4220912,4462524⟩,
  ⟨4220623,4462249⟩,
  ⟨4220334,4461974⟩,
  ⟨4220045,4461700⟩,
  ⟨4219757,4461426⟩,
  ⟨4219469,4461151⟩,
  ⟨4219181,4460878⟩,
  ⟨4218893,4460604⟩,
  ⟨4218605,4460330⟩
]

theorem screenA109300Block01536_01568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01536 screenA109300Boundary01568 screenA109300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1536 screenA109300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01568_01600 : List CellEndpoint := [
  ⟨4218318,4460057⟩,
  ⟨4218030,4459783⟩,
  ⟨4217743,4459510⟩,
  ⟨4217456,4459237⟩,
  ⟨4217169,4458965⟩,
  ⟨4216882,4458692⟩,
  ⟨4216596,4458419⟩,
  ⟨4216309,4458147⟩,
  ⟨4216023,4457875⟩,
  ⟨4215737,4457603⟩,
  ⟨4215451,4457331⟩,
  ⟨4215165,4457059⟩,
  ⟨4214880,4456788⟩,
  ⟨4214594,4456516⟩,
  ⟨4214309,4456245⟩,
  ⟨4214024,4455974⟩,
  ⟨4213739,4455703⟩,
  ⟨4213454,4455432⟩,
  ⟨4213170,4455162⟩,
  ⟨4212885,4454891⟩,
  ⟨4212601,4454621⟩,
  ⟨4212317,4454351⟩,
  ⟨4212033,4454081⟩,
  ⟨4211749,4453811⟩,
  ⟨4211465,4453541⟩,
  ⟨4211182,4453272⟩,
  ⟨4210899,4453002⟩,
  ⟨4210615,4452733⟩,
  ⟨4210332,4452464⟩,
  ⟨4210050,4452195⟩,
  ⟨4209767,4451926⟩,
  ⟨4209484,4451658⟩
]

theorem screenA109300Block01568_01600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01568 screenA109300Boundary01600 screenA109300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1568 screenA109300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01600_01632 : List CellEndpoint := [
  ⟨4209202,4451389⟩,
  ⟨4208920,4451121⟩,
  ⟨4208638,4450853⟩,
  ⟨4208356,4450585⟩,
  ⟨4208074,4450317⟩,
  ⟨4207793,4450049⟩,
  ⟨4207511,4449782⟩,
  ⟨4207230,4449514⟩,
  ⟨4206949,4449247⟩,
  ⟨4206668,4448980⟩,
  ⟨4206387,4448713⟩,
  ⟨4206107,4448446⟩,
  ⟨4205826,4448180⟩,
  ⟨4205546,4447913⟩,
  ⟨4205266,4447647⟩,
  ⟨4204986,4447381⟩,
  ⟨4204706,4447115⟩,
  ⟨4204426,4446849⟩,
  ⟨4204147,4446583⟩,
  ⟨4203867,4446318⟩,
  ⟨4203588,4446052⟩,
  ⟨4203309,4445787⟩,
  ⟨4203030,4445522⟩,
  ⟨4202751,4445257⟩,
  ⟨4202473,4444992⟩,
  ⟨4202194,4444727⟩,
  ⟨4201916,4444463⟩,
  ⟨4201638,4444198⟩,
  ⟨4201360,4443934⟩,
  ⟨4201082,4443670⟩,
  ⟨4200804,4443406⟩,
  ⟨4200527,4443142⟩
]

theorem screenA109300Block01600_01632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01600 screenA109300Boundary01632 screenA109300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1600 screenA109300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01632_01664 : List CellEndpoint := [
  ⟨4200249,4442879⟩,
  ⟨4199972,4442615⟩,
  ⟨4199695,4442352⟩,
  ⟨4199418,4442088⟩,
  ⟨4199142,4441825⟩,
  ⟨4198865,4441563⟩,
  ⟨4198588,4441300⟩,
  ⟨4198312,4441037⟩,
  ⟨4198036,4440775⟩,
  ⟨4197760,4440512⟩,
  ⟨4197484,4440250⟩,
  ⟨4197209,4439988⟩,
  ⟨4196933,4439726⟩,
  ⟨4196658,4439464⟩,
  ⟨4196382,4439203⟩,
  ⟨4196107,4438941⟩,
  ⟨4195832,4438680⟩,
  ⟨4195558,4438419⟩,
  ⟨4195283,4438158⟩,
  ⟨4195008,4437897⟩,
  ⟨4194734,4437636⟩,
  ⟨4194460,4437376⟩,
  ⟨4194186,4437115⟩,
  ⟨4193912,4436855⟩,
  ⟨4193638,4436595⟩,
  ⟨4193365,4436335⟩,
  ⟨4193091,4436075⟩,
  ⟨4192818,4435815⟩,
  ⟨4192545,4435555⟩,
  ⟨4192272,4435296⟩,
  ⟨4191999,4435037⟩,
  ⟨4191726,4434777⟩
]

theorem screenA109300Block01632_01664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01632 screenA109300Boundary01664 screenA109300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1632 screenA109300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01664_01696 : List CellEndpoint := [
  ⟨4191454,4434518⟩,
  ⟨4191181,4434260⟩,
  ⟨4190909,4434001⟩,
  ⟨4190637,4433742⟩,
  ⟨4190365,4433484⟩,
  ⟨4190093,4433225⟩,
  ⟨4189821,4432967⟩,
  ⟨4189550,4432709⟩,
  ⟨4189279,4432451⟩,
  ⟨4189007,4432194⟩,
  ⟨4188736,4431936⟩,
  ⟨4188465,4431678⟩,
  ⟨4188195,4431421⟩,
  ⟨4187924,4431164⟩,
  ⟨4187653,4430907⟩,
  ⟨4187383,4430650⟩,
  ⟨4187113,4430393⟩,
  ⟨4186843,4430137⟩,
  ⟨4186573,4429880⟩,
  ⟨4186303,4429624⟩,
  ⟨4186033,4429367⟩,
  ⟨4185764,4429111⟩,
  ⟨4185495,4428855⟩,
  ⟨4185225,4428600⟩,
  ⟨4184956,4428344⟩,
  ⟨4184687,4428088⟩,
  ⟨4184419,4427833⟩,
  ⟨4184150,4427578⟩,
  ⟨4183882,4427323⟩,
  ⟨4183613,4427068⟩,
  ⟨4183345,4426813⟩,
  ⟨4183077,4426558⟩
]

theorem screenA109300Block01664_01696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01664 screenA109300Boundary01696 screenA109300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1664 screenA109300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01696_01728 : List CellEndpoint := [
  ⟨4182809,4426304⟩,
  ⟨4182541,4426049⟩,
  ⟨4182274,4425795⟩,
  ⟨4182006,4425541⟩,
  ⟨4181739,4425287⟩,
  ⟨4181472,4425033⟩,
  ⟨4181205,4424779⟩,
  ⟨4180938,4424525⟩,
  ⟨4180671,4424272⟩,
  ⟨4180404,4424019⟩,
  ⟨4180138,4423765⟩,
  ⟨4179871,4423512⟩,
  ⟨4179605,4423259⟩,
  ⟨4179339,4423006⟩,
  ⟨4179073,4422754⟩,
  ⟨4178807,4422501⟩,
  ⟨4178542,4422249⟩,
  ⟨4178276,4421997⟩,
  ⟨4178011,4421744⟩,
  ⟨4177746,4421492⟩,
  ⟨4177480,4421241⟩,
  ⟨4177215,4420989⟩,
  ⟨4176951,4420737⟩,
  ⟨4176686,4420486⟩,
  ⟨4176421,4420234⟩,
  ⟨4176157,4419983⟩,
  ⟨4175893,4419732⟩,
  ⟨4175629,4419481⟩,
  ⟨4175365,4419230⟩,
  ⟨4175101,4418980⟩,
  ⟨4174837,4418729⟩,
  ⟨4174574,4418479⟩
]

theorem screenA109300Block01696_01728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01696 screenA109300Boundary01728 screenA109300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1696 screenA109300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01728_01760 : List CellEndpoint := [
  ⟨4174310,4418229⟩,
  ⟨4174047,4417978⟩,
  ⟨4173784,4417728⟩,
  ⟨4173521,4417479⟩,
  ⟨4173258,4417229⟩,
  ⟨4172995,4416979⟩,
  ⟨4172732,4416730⟩,
  ⟨4172470,4416480⟩,
  ⟨4172207,4416231⟩,
  ⟨4171945,4415982⟩,
  ⟨4171683,4415733⟩,
  ⟨4171421,4415484⟩,
  ⟨4171159,4415236⟩,
  ⟨4170898,4414987⟩,
  ⟨4170636,4414738⟩,
  ⟨4170375,4414490⟩,
  ⟨4170114,4414242⟩,
  ⟨4169852,4413994⟩,
  ⟨4169591,4413746⟩,
  ⟨4169331,4413498⟩,
  ⟨4169070,4413251⟩,
  ⟨4168809,4413003⟩,
  ⟨4168549,4412756⟩,
  ⟨4168289,4412508⟩,
  ⟨4168028,4412261⟩,
  ⟨4167768,4412014⟩,
  ⟨4167508,4411767⟩,
  ⟨4167249,4411521⟩,
  ⟨4166989,4411274⟩,
  ⟨4166729,4411027⟩,
  ⟨4166470,4410781⟩,
  ⟨4166211,4410535⟩
]

theorem screenA109300Block01728_01760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01728 screenA109300Boundary01760 screenA109300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1728 screenA109300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01760_01792 : List CellEndpoint := [
  ⟨4165952,4410289⟩,
  ⟨4165693,4410043⟩,
  ⟨4165434,4409797⟩,
  ⟨4165175,4409551⟩,
  ⟨4164916,4409305⟩,
  ⟨4164658,4409060⟩,
  ⟨4164400,4408814⟩,
  ⟨4164141,4408569⟩,
  ⟨4163883,4408324⟩,
  ⟨4163625,4408079⟩,
  ⟨4163368,4407834⟩,
  ⟨4163110,4407590⟩,
  ⟨4162852,4407345⟩,
  ⟨4162595,4407100⟩,
  ⟨4162338,4406856⟩,
  ⟨4162081,4406612⟩,
  ⟨4161824,4406368⟩,
  ⟨4161567,4406124⟩,
  ⟨4161310,4405880⟩,
  ⟨4161053,4405636⟩,
  ⟨4160797,4405393⟩,
  ⟨4160540,4405149⟩,
  ⟨4160284,4404906⟩,
  ⟨4160028,4404662⟩,
  ⟨4159772,4404419⟩,
  ⟨4159516,4404176⟩,
  ⟨4159261,4403933⟩,
  ⟨4159005,4403691⟩,
  ⟨4158749,4403448⟩,
  ⟨4158494,4403206⟩,
  ⟨4158239,4402963⟩,
  ⟨4157984,4402721⟩
]

theorem screenA109300Block01760_01792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01760 screenA109300Boundary01792 screenA109300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1760 screenA109300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01792_01824 : List CellEndpoint := [
  ⟨4157729,4402479⟩,
  ⟨4157474,4402237⟩,
  ⟨4157219,4401995⟩,
  ⟨4156965,4401753⟩,
  ⟨4156710,4401512⟩,
  ⟨4156456,4401270⟩,
  ⟨4156202,4401029⟩,
  ⟨4155948,4400787⟩,
  ⟨4155694,4400546⟩,
  ⟨4155440,4400305⟩,
  ⟨4155186,4400064⟩,
  ⟨4154933,4399824⟩,
  ⟨4154679,4399583⟩,
  ⟨4154426,4399342⟩,
  ⟨4154173,4399102⟩,
  ⟨4153920,4398862⟩,
  ⟨4153667,4398622⟩,
  ⟨4153414,4398381⟩,
  ⟨4153161,4398142⟩,
  ⟨4152909,4397902⟩,
  ⟨4152656,4397662⟩,
  ⟨4152404,4397422⟩,
  ⟨4152152,4397183⟩,
  ⟨4151900,4396944⟩,
  ⟨4151648,4396704⟩,
  ⟨4151396,4396465⟩,
  ⟨4151145,4396226⟩,
  ⟨4150893,4395988⟩,
  ⟨4150642,4395749⟩,
  ⟨4150390,4395510⟩,
  ⟨4150139,4395272⟩,
  ⟨4149888,4395033⟩
]

theorem screenA109300Block01792_01824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01792 screenA109300Boundary01824 screenA109300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1792 screenA109300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01824_01856 : List CellEndpoint := [
  ⟨4149637,4394795⟩,
  ⟨4149386,4394557⟩,
  ⟨4149136,4394319⟩,
  ⟨4148885,4394081⟩,
  ⟨4148635,4393843⟩,
  ⟨4148384,4393606⟩,
  ⟨4148134,4393368⟩,
  ⟨4147884,4393131⟩,
  ⟨4147634,4392893⟩,
  ⟨4147384,4392656⟩,
  ⟨4147135,4392419⟩,
  ⟨4146885,4392182⟩,
  ⟨4146636,4391945⟩,
  ⟨4146386,4391708⟩,
  ⟨4146137,4391472⟩,
  ⟨4145888,4391235⟩,
  ⟨4145639,4390999⟩,
  ⟨4145390,4390763⟩,
  ⟨4145142,4390527⟩,
  ⟨4144893,4390291⟩,
  ⟨4144644,4390055⟩,
  ⟨4144396,4389819⟩,
  ⟨4144148,4389583⟩,
  ⟨4143900,4389348⟩,
  ⟨4143652,4389112⟩,
  ⟨4143404,4388877⟩,
  ⟨4143156,4388642⟩,
  ⟨4142908,4388407⟩,
  ⟨4142661,4388172⟩,
  ⟨4142414,4387937⟩,
  ⟨4142166,4387702⟩,
  ⟨4141919,4387467⟩
]

theorem screenA109300Block01824_01856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01824 screenA109300Boundary01856 screenA109300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1824 screenA109300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01856_01888 : List CellEndpoint := [
  ⟨4141672,4387233⟩,
  ⟨4141425,4386998⟩,
  ⟨4141178,4386764⟩,
  ⟨4140932,4386530⟩,
  ⟨4140685,4386296⟩,
  ⟨4140439,4386062⟩,
  ⟨4140192,4385828⟩,
  ⟨4139946,4385594⟩,
  ⟨4139700,4385361⟩,
  ⟨4139454,4385127⟩,
  ⟨4139208,4384894⟩,
  ⟨4138963,4384661⟩,
  ⟨4138717,4384428⟩,
  ⟨4138472,4384195⟩,
  ⟨4138226,4383962⟩,
  ⟨4137981,4383729⟩,
  ⟨4137736,4383496⟩,
  ⟨4137491,4383264⟩,
  ⟨4137246,4383031⟩,
  ⟨4137001,4382799⟩,
  ⟨4136756,4382566⟩,
  ⟨4136512,4382334⟩,
  ⟨4136267,4382102⟩,
  ⟨4136023,4381870⟩,
  ⟨4135779,4381639⟩,
  ⟨4135535,4381407⟩,
  ⟨4135291,4381175⟩,
  ⟨4135047,4380944⟩,
  ⟨4134803,4380713⟩,
  ⟨4134560,4380481⟩,
  ⟨4134316,4380250⟩,
  ⟨4134073,4380019⟩
]

theorem screenA109300Block01856_01888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01856 screenA109300Boundary01888 screenA109300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1856 screenA109300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01888_01920 : List CellEndpoint := [
  ⟨4133830,4379788⟩,
  ⟨4133586,4379557⟩,
  ⟨4133343,4379327⟩,
  ⟨4133100,4379096⟩,
  ⟨4132858,4378866⟩,
  ⟨4132615,4378635⟩,
  ⟨4132372,4378405⟩,
  ⟨4132130,4378175⟩,
  ⟨4131888,4377945⟩,
  ⟨4131645,4377715⟩,
  ⟨4131403,4377485⟩,
  ⟨4131161,4377256⟩,
  ⟨4130919,4377026⟩,
  ⟨4130678,4376797⟩,
  ⟨4130436,4376567⟩,
  ⟨4130194,4376338⟩,
  ⟨4129953,4376109⟩,
  ⟨4129712,4375880⟩,
  ⟨4129471,4375651⟩,
  ⟨4129229,4375422⟩,
  ⟨4128988,4375193⟩,
  ⟨4128748,4374965⟩,
  ⟨4128507,4374736⟩,
  ⟨4128266,4374508⟩,
  ⟨4128026,4374280⟩,
  ⟨4127785,4374052⟩,
  ⟨4127545,4373823⟩,
  ⟨4127305,4373596⟩,
  ⟨4127065,4373368⟩,
  ⟨4126825,4373140⟩,
  ⟨4126585,4372912⟩,
  ⟨4126345,4372685⟩
]

theorem screenA109300Block01888_01920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01888 screenA109300Boundary01920 screenA109300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1888 screenA109300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01920_01952 : List CellEndpoint := [
  ⟨4126106,4372457⟩,
  ⟨4125866,4372230⟩,
  ⟨4125627,4372003⟩,
  ⟨4125387,4371776⟩,
  ⟨4125148,4371549⟩,
  ⟨4124909,4371322⟩,
  ⟨4124670,4371095⟩,
  ⟨4124431,4370869⟩,
  ⟨4124193,4370642⟩,
  ⟨4123954,4370416⟩,
  ⟨4123716,4370189⟩,
  ⟨4123477,4369963⟩,
  ⟨4123239,4369737⟩,
  ⟨4123001,4369511⟩,
  ⟨4122763,4369285⟩,
  ⟨4122525,4369059⟩,
  ⟨4122287,4368834⟩,
  ⟨4122049,4368608⟩,
  ⟨4121812,4368383⟩,
  ⟨4121574,4368157⟩,
  ⟨4121337,4367932⟩,
  ⟨4121099,4367707⟩,
  ⟨4120862,4367482⟩,
  ⟨4120625,4367257⟩,
  ⟨4120388,4367032⟩,
  ⟨4120151,4366807⟩,
  ⟨4119915,4366583⟩,
  ⟨4119678,4366358⟩,
  ⟨4119441,4366134⟩,
  ⟨4119205,4365909⟩,
  ⟨4118969,4365685⟩,
  ⟨4118733,4365461⟩
]

theorem screenA109300Block01920_01952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01920 screenA109300Boundary01952 screenA109300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1920 screenA109300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01952_01984 : List CellEndpoint := [
  ⟨4118496,4365237⟩,
  ⟨4118260,4365013⟩,
  ⟨4118025,4364789⟩,
  ⟨4117789,4364565⟩,
  ⟨4117553,4364342⟩,
  ⟨4117318,4364118⟩,
  ⟨4117082,4363895⟩,
  ⟨4116847,4363672⟩,
  ⟨4116612,4363449⟩,
  ⟨4116377,4363225⟩,
  ⟨4116142,4363002⟩,
  ⟨4115907,4362780⟩,
  ⟨4115672,4362557⟩,
  ⟨4115437,4362334⟩,
  ⟨4115203,4362112⟩,
  ⟨4114968,4361889⟩,
  ⟨4114734,4361667⟩,
  ⟨4114500,4361445⟩,
  ⟨4114265,4361222⟩,
  ⟨4114031,4361000⟩,
  ⟨4113797,4360778⟩,
  ⟨4113564,4360557⟩,
  ⟨4113330,4360335⟩,
  ⟨4113096,4360113⟩,
  ⟨4112863,4359892⟩,
  ⟨4112629,4359670⟩,
  ⟨4112396,4359449⟩,
  ⟨4112163,4359228⟩,
  ⟨4111930,4359007⟩,
  ⟨4111697,4358786⟩,
  ⟨4111464,4358565⟩,
  ⟨4111231,4358344⟩
]

theorem screenA109300Block01952_01984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01952 screenA109300Boundary01984 screenA109300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1952 screenA109300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01984_02016 : List CellEndpoint := [
  ⟨4110999,4358123⟩,
  ⟨4110766,4357902⟩,
  ⟨4110533,4357682⟩,
  ⟨4110301,4357461⟩,
  ⟨4110069,4357241⟩,
  ⟨4109837,4357021⟩,
  ⟨4109605,4356801⟩,
  ⟨4109373,4356581⟩,
  ⟨4109141,4356361⟩,
  ⟨4108909,4356141⟩,
  ⟨4108678,4355921⟩,
  ⟨4108446,4355702⟩,
  ⟨4108215,4355482⟩,
  ⟨4107983,4355263⟩,
  ⟨4107752,4355043⟩,
  ⟨4107521,4354824⟩,
  ⟨4107290,4354605⟩,
  ⟨4107059,4354386⟩,
  ⟨4106828,4354167⟩,
  ⟨4106598,4353948⟩,
  ⟨4106367,4353730⟩,
  ⟨4106137,4353511⟩,
  ⟨4105906,4353292⟩,
  ⟨4105676,4353074⟩,
  ⟨4105446,4352856⟩,
  ⟨4105216,4352637⟩,
  ⟨4104986,4352419⟩,
  ⟨4104756,4352201⟩,
  ⟨4104526,4351983⟩,
  ⟨4104297,4351766⟩,
  ⟨4104067,4351548⟩,
  ⟨4103838,4351330⟩
]

theorem screenA109300Block01984_02016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01984 screenA109300Boundary02016 screenA109300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1984 screenA109300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02016_02048 : List CellEndpoint := [
  ⟨4103608,4351113⟩,
  ⟨4103379,4350895⟩,
  ⟨4103150,4350678⟩,
  ⟨4102921,4350461⟩,
  ⟨4102692,4350243⟩,
  ⟨4102463,4350026⟩,
  ⟨4102234,4349809⟩,
  ⟨4102006,4349593⟩,
  ⟨4101777,4349376⟩,
  ⟨4101549,4349159⟩,
  ⟨4101320,4348943⟩,
  ⟨4101092,4348726⟩,
  ⟨4100864,4348510⟩,
  ⟨4100636,4348293⟩,
  ⟨4100408,4348077⟩,
  ⟨4100180,4347861⟩,
  ⟨4099953,4347645⟩,
  ⟨4099725,4347429⟩,
  ⟨4099497,4347214⟩,
  ⟨4099270,4346998⟩,
  ⟨4099043,4346782⟩,
  ⟨4098816,4346567⟩,
  ⟨4098588,4346351⟩,
  ⟨4098361,4346136⟩,
  ⟨4098134,4345921⟩,
  ⟨4097908,4345706⟩,
  ⟨4097681,4345491⟩,
  ⟨4097454,4345276⟩,
  ⟨4097228,4345061⟩,
  ⟨4097001,4344846⟩,
  ⟨4096775,4344631⟩,
  ⟨4096549,4344417⟩
]

theorem screenA109300Block02016_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02016 screenA109300Boundary02048 screenA109300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2016 screenA109300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01536_01600 : List CellEndpoint := screenA109300Rows01536_01568++screenA109300Rows01568_01600
theorem screenA109300Block01536_01600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01536 screenA109300Boundary01600 screenA109300Rows01536_01600 :=
  screenA109300Block01536_01568.append screenA109300Block01568_01600

def screenA109300Rows01600_01664 : List CellEndpoint := screenA109300Rows01600_01632++screenA109300Rows01632_01664
theorem screenA109300Block01600_01664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01600 screenA109300Boundary01664 screenA109300Rows01600_01664 :=
  screenA109300Block01600_01632.append screenA109300Block01632_01664

def screenA109300Rows01536_01664 : List CellEndpoint := screenA109300Rows01536_01600++screenA109300Rows01600_01664
theorem screenA109300Block01536_01664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01536 screenA109300Boundary01664 screenA109300Rows01536_01664 :=
  screenA109300Block01536_01600.append screenA109300Block01600_01664

def screenA109300Rows01664_01728 : List CellEndpoint := screenA109300Rows01664_01696++screenA109300Rows01696_01728
theorem screenA109300Block01664_01728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01664 screenA109300Boundary01728 screenA109300Rows01664_01728 :=
  screenA109300Block01664_01696.append screenA109300Block01696_01728

def screenA109300Rows01728_01792 : List CellEndpoint := screenA109300Rows01728_01760++screenA109300Rows01760_01792
theorem screenA109300Block01728_01792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01728 screenA109300Boundary01792 screenA109300Rows01728_01792 :=
  screenA109300Block01728_01760.append screenA109300Block01760_01792

def screenA109300Rows01664_01792 : List CellEndpoint := screenA109300Rows01664_01728++screenA109300Rows01728_01792
theorem screenA109300Block01664_01792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01664 screenA109300Boundary01792 screenA109300Rows01664_01792 :=
  screenA109300Block01664_01728.append screenA109300Block01728_01792

def screenA109300Rows01536_01792 : List CellEndpoint := screenA109300Rows01536_01664++screenA109300Rows01664_01792
theorem screenA109300Block01536_01792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01536 screenA109300Boundary01792 screenA109300Rows01536_01792 :=
  screenA109300Block01536_01664.append screenA109300Block01664_01792

def screenA109300Rows01792_01856 : List CellEndpoint := screenA109300Rows01792_01824++screenA109300Rows01824_01856
theorem screenA109300Block01792_01856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01792 screenA109300Boundary01856 screenA109300Rows01792_01856 :=
  screenA109300Block01792_01824.append screenA109300Block01824_01856

def screenA109300Rows01856_01920 : List CellEndpoint := screenA109300Rows01856_01888++screenA109300Rows01888_01920
theorem screenA109300Block01856_01920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01856 screenA109300Boundary01920 screenA109300Rows01856_01920 :=
  screenA109300Block01856_01888.append screenA109300Block01888_01920

def screenA109300Rows01792_01920 : List CellEndpoint := screenA109300Rows01792_01856++screenA109300Rows01856_01920
theorem screenA109300Block01792_01920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01792 screenA109300Boundary01920 screenA109300Rows01792_01920 :=
  screenA109300Block01792_01856.append screenA109300Block01856_01920

def screenA109300Rows01920_01984 : List CellEndpoint := screenA109300Rows01920_01952++screenA109300Rows01952_01984
theorem screenA109300Block01920_01984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01920 screenA109300Boundary01984 screenA109300Rows01920_01984 :=
  screenA109300Block01920_01952.append screenA109300Block01952_01984

def screenA109300Rows01984_02048 : List CellEndpoint := screenA109300Rows01984_02016++screenA109300Rows02016_02048
theorem screenA109300Block01984_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01984 screenA109300Boundary02048 screenA109300Rows01984_02048 :=
  screenA109300Block01984_02016.append screenA109300Block02016_02048

def screenA109300Rows01920_02048 : List CellEndpoint := screenA109300Rows01920_01984++screenA109300Rows01984_02048
theorem screenA109300Block01920_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01920 screenA109300Boundary02048 screenA109300Rows01920_02048 :=
  screenA109300Block01920_01984.append screenA109300Block01984_02048

def screenA109300Rows01792_02048 : List CellEndpoint := screenA109300Rows01792_01920++screenA109300Rows01920_02048
theorem screenA109300Block01792_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01792 screenA109300Boundary02048 screenA109300Rows01792_02048 :=
  screenA109300Block01792_01920.append screenA109300Block01920_02048

def screenA109300Rows01536_02048 : List CellEndpoint := screenA109300Rows01536_01792++screenA109300Rows01792_02048
theorem screenA109300Block01536_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01536 screenA109300Boundary02048 screenA109300Rows01536_02048 :=
  screenA109300Block01536_01792.append screenA109300Block01792_02048

end V8.RealModel.ScreenGrid
