import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows02048_02080 : List CellEndpoint := [
  ⟨4115480,4362366⟩,
  ⟨4115255,4362152⟩,
  ⟨4115030,4361939⟩,
  ⟨4114805,4361726⟩,
  ⟨4114580,4361512⟩,
  ⟨4114356,4361299⟩,
  ⟨4114131,4361086⟩,
  ⟨4113907,4360873⟩,
  ⟨4113682,4360660⟩,
  ⟨4113458,4360447⟩,
  ⟨4113234,4360235⟩,
  ⟨4113010,4360022⟩,
  ⟨4112786,4359810⟩,
  ⟨4112562,4359597⟩,
  ⟨4112338,4359385⟩,
  ⟨4112114,4359173⟩,
  ⟨4111891,4358960⟩,
  ⟨4111667,4358748⟩,
  ⟨4111444,4358537⟩,
  ⟨4111220,4358325⟩,
  ⟨4110997,4358113⟩,
  ⟨4110774,4357901⟩,
  ⟨4110551,4357690⟩,
  ⟨4110328,4357478⟩,
  ⟨4110105,4357267⟩,
  ⟨4109883,4357056⟩,
  ⟨4109660,4356844⟩,
  ⟨4109437,4356633⟩,
  ⟨4109215,4356422⟩,
  ⟨4108993,4356211⟩,
  ⟨4108770,4356000⟩,
  ⟨4108548,4355790⟩
]

theorem screenA118500Block02048_02080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary02080 screenA118500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2048 screenA118500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02080_02112 : List CellEndpoint := [
  ⟨4108326,4355579⟩,
  ⟨4108104,4355368⟩,
  ⟨4107882,4355158⟩,
  ⟨4107661,4354948⟩,
  ⟨4107439,4354737⟩,
  ⟨4107217,4354527⟩,
  ⟨4106996,4354317⟩,
  ⟨4106775,4354107⟩,
  ⟨4106553,4353897⟩,
  ⟨4106332,4353687⟩,
  ⟨4106111,4353478⟩,
  ⟨4105890,4353268⟩,
  ⟨4105669,4353058⟩,
  ⟨4105448,4352849⟩,
  ⟨4105227,4352640⟩,
  ⟨4105007,4352430⟩,
  ⟨4104786,4352221⟩,
  ⟨4104566,4352012⟩,
  ⟨4104345,4351803⟩,
  ⟨4104125,4351594⟩,
  ⟨4103905,4351385⟩,
  ⟨4103685,4351177⟩,
  ⟨4103465,4350968⟩,
  ⟨4103245,4350759⟩,
  ⟨4103025,4350551⟩,
  ⟨4102806,4350342⟩,
  ⟨4102586,4350134⟩,
  ⟨4102367,4349926⟩,
  ⟨4102147,4349718⟩,
  ⟨4101928,4349510⟩,
  ⟨4101709,4349302⟩,
  ⟨4101490,4349094⟩
]

theorem screenA118500Block02080_02112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02080 screenA118500Boundary02112 screenA118500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2080 screenA118500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02112_02144 : List CellEndpoint := [
  ⟨4101270,4348886⟩,
  ⟨4101052,4348679⟩,
  ⟨4100833,4348471⟩,
  ⟨4100614,4348264⟩,
  ⟨4100395,4348056⟩,
  ⟨4100177,4347849⟩,
  ⟨4099958,4347642⟩,
  ⟨4099740,4347435⟩,
  ⟨4099522,4347228⟩,
  ⟨4099303,4347021⟩,
  ⟨4099085,4346814⟩,
  ⟨4098867,4346607⟩,
  ⟨4098649,4346400⟩,
  ⟨4098431,4346194⟩,
  ⟨4098214,4345987⟩,
  ⟨4097996,4345781⟩,
  ⟨4097779,4345574⟩,
  ⟨4097561,4345368⟩,
  ⟨4097344,4345162⟩,
  ⟨4097126,4344956⟩,
  ⟨4096909,4344750⟩,
  ⟨4096692,4344544⟩,
  ⟨4096475,4344338⟩,
  ⟨4096258,4344133⟩,
  ⟨4096041,4343927⟩,
  ⟨4095825,4343721⟩,
  ⟨4095608,4343516⟩,
  ⟨4095391,4343311⟩,
  ⟨4095175,4343105⟩,
  ⟨4094959,4342900⟩,
  ⟨4094742,4342695⟩,
  ⟨4094526,4342490⟩
]

theorem screenA118500Block02112_02144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02112 screenA118500Boundary02144 screenA118500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2112 screenA118500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02144_02176 : List CellEndpoint := [
  ⟨4094310,4342285⟩,
  ⟨4094094,4342080⟩,
  ⟨4093878,4341875⟩,
  ⟨4093662,4341671⟩,
  ⟨4093447,4341466⟩,
  ⟨4093231,4341262⟩,
  ⟨4093015,4341057⟩,
  ⟨4092800,4340853⟩,
  ⟨4092584,4340649⟩,
  ⟨4092369,4340445⟩,
  ⟨4092154,4340241⟩,
  ⟨4091939,4340037⟩,
  ⟨4091724,4339833⟩,
  ⟨4091509,4339629⟩,
  ⟨4091294,4339425⟩,
  ⟨4091079,4339221⟩,
  ⟨4090865,4339018⟩,
  ⟨4090650,4338814⟩,
  ⟨4090436,4338611⟩,
  ⟨4090221,4338408⟩,
  ⟨4090007,4338205⟩,
  ⟨4089793,4338001⟩,
  ⟨4089579,4337798⟩,
  ⟨4089365,4337595⟩,
  ⟨4089151,4337393⟩,
  ⟨4088937,4337190⟩,
  ⟨4088723,4336987⟩,
  ⟨4088509,4336784⟩,
  ⟨4088296,4336582⟩,
  ⟨4088082,4336379⟩,
  ⟨4087869,4336177⟩,
  ⟨4087655,4335975⟩
]

theorem screenA118500Block02144_02176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02144 screenA118500Boundary02176 screenA118500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2144 screenA118500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02176_02208 : List CellEndpoint := [
  ⟨4087442,4335773⟩,
  ⟨4087229,4335571⟩,
  ⟨4087016,4335369⟩,
  ⟨4086803,4335167⟩,
  ⟨4086590,4334965⟩,
  ⟨4086377,4334763⟩,
  ⟨4086165,4334561⟩,
  ⟨4085952,4334360⟩,
  ⟨4085739,4334158⟩,
  ⟨4085527,4333957⟩,
  ⟨4085315,4333755⟩,
  ⟨4085102,4333554⟩,
  ⟨4084890,4333353⟩,
  ⟨4084678,4333152⟩,
  ⟨4084466,4332951⟩,
  ⟨4084254,4332750⟩,
  ⟨4084042,4332549⟩,
  ⟨4083830,4332348⟩,
  ⟨4083619,4332147⟩,
  ⟨4083407,4331947⟩,
  ⟨4083196,4331746⟩,
  ⟨4082984,4331546⟩,
  ⟨4082773,4331346⟩,
  ⟨4082562,4331145⟩,
  ⟨4082350,4330945⟩,
  ⟨4082139,4330745⟩,
  ⟨4081928,4330545⟩,
  ⟨4081717,4330345⟩,
  ⟨4081507,4330145⟩,
  ⟨4081296,4329945⟩,
  ⟨4081085,4329746⟩,
  ⟨4080875,4329546⟩
]

theorem screenA118500Block02176_02208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02176 screenA118500Boundary02208 screenA118500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2176 screenA118500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02208_02240 : List CellEndpoint := [
  ⟨4080664,4329347⟩,
  ⟨4080454,4329147⟩,
  ⟨4080244,4328948⟩,
  ⟨4080033,4328748⟩,
  ⟨4079823,4328549⟩,
  ⟨4079613,4328350⟩,
  ⟨4079403,4328151⟩,
  ⟨4079193,4327952⟩,
  ⟨4078984,4327753⟩,
  ⟨4078774,4327554⟩,
  ⟨4078564,4327356⟩,
  ⟨4078355,4327157⟩,
  ⟨4078145,4326958⟩,
  ⟨4077936,4326760⟩,
  ⟨4077727,4326562⟩,
  ⟨4077517,4326363⟩,
  ⟨4077308,4326165⟩,
  ⟨4077099,4325967⟩,
  ⟨4076890,4325769⟩,
  ⟨4076681,4325571⟩,
  ⟨4076473,4325373⟩,
  ⟨4076264,4325175⟩,
  ⟨4076055,4324977⟩,
  ⟨4075847,4324780⟩,
  ⟨4075638,4324582⟩,
  ⟨4075430,4324385⟩,
  ⟨4075222,4324187⟩,
  ⟨4075014,4323990⟩,
  ⟨4074805,4323793⟩,
  ⟨4074597,4323595⟩,
  ⟨4074389,4323398⟩,
  ⟨4074182,4323201⟩
]

theorem screenA118500Block02208_02240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02208 screenA118500Boundary02240 screenA118500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2208 screenA118500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02240_02272 : List CellEndpoint := [
  ⟨4073974,4323004⟩,
  ⟨4073766,4322807⟩,
  ⟨4073559,4322611⟩,
  ⟨4073351,4322414⟩,
  ⟨4073144,4322217⟩,
  ⟨4072936,4322021⟩,
  ⟨4072729,4321824⟩,
  ⟨4072522,4321628⟩,
  ⟨4072315,4321432⟩,
  ⟨4072108,4321235⟩,
  ⟨4071901,4321039⟩,
  ⟨4071694,4320843⟩,
  ⟨4071487,4320647⟩,
  ⟨4071280,4320451⟩,
  ⟨4071074,4320255⟩,
  ⟨4070867,4320060⟩,
  ⟨4070661,4319864⟩,
  ⟨4070454,4319668⟩,
  ⟨4070248,4319473⟩,
  ⟨4070042,4319277⟩,
  ⟨4069836,4319082⟩,
  ⟨4069630,4318887⟩,
  ⟨4069424,4318692⟩,
  ⟨4069218,4318496⟩,
  ⟨4069012,4318301⟩,
  ⟨4068806,4318106⟩,
  ⟨4068601,4317911⟩,
  ⟨4068395,4317717⟩,
  ⟨4068190,4317522⟩,
  ⟨4067984,4317327⟩,
  ⟨4067779,4317133⟩,
  ⟨4067574,4316938⟩
]

theorem screenA118500Block02240_02272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02240 screenA118500Boundary02272 screenA118500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2240 screenA118500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02272_02304 : List CellEndpoint := [
  ⟨4067369,4316744⟩,
  ⟨4067163,4316549⟩,
  ⟨4066958,4316355⟩,
  ⟨4066754,4316161⟩,
  ⟨4066549,4315967⟩,
  ⟨4066344,4315773⟩,
  ⟨4066139,4315579⟩,
  ⟨4065935,4315385⟩,
  ⟨4065730,4315191⟩,
  ⟨4065526,4314997⟩,
  ⟨4065321,4314804⟩,
  ⟨4065117,4314610⟩,
  ⟨4064913,4314417⟩,
  ⟨4064709,4314223⟩,
  ⟨4064505,4314030⟩,
  ⟨4064301,4313837⟩,
  ⟨4064097,4313643⟩,
  ⟨4063893,4313450⟩,
  ⟨4063690,4313257⟩,
  ⟨4063486,4313064⟩,
  ⟨4063282,4312871⟩,
  ⟨4063079,4312679⟩,
  ⟨4062876,4312486⟩,
  ⟨4062672,4312293⟩,
  ⟨4062469,4312101⟩,
  ⟨4062266,4311908⟩,
  ⟨4062063,4311716⟩,
  ⟨4061860,4311523⟩,
  ⟨4061657,4311331⟩,
  ⟨4061454,4311139⟩,
  ⟨4061251,4310947⟩,
  ⟨4061049,4310755⟩
]

theorem screenA118500Block02272_02304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02272 screenA118500Boundary02304 screenA118500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2272 screenA118500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02304_02336 : List CellEndpoint := [
  ⟨4060846,4310563⟩,
  ⟨4060644,4310371⟩,
  ⟨4060441,4310179⟩,
  ⟨4060239,4309987⟩,
  ⟨4060036,4309795⟩,
  ⟨4059834,4309604⟩,
  ⟨4059632,4309412⟩,
  ⟨4059430,4309221⟩,
  ⟨4059228,4309029⟩,
  ⟨4059026,4308838⟩,
  ⟨4058824,4308647⟩,
  ⟨4058623,4308456⟩,
  ⟨4058421,4308265⟩,
  ⟨4058219,4308074⟩,
  ⟨4058018,4307883⟩,
  ⟨4057817,4307692⟩,
  ⟨4057615,4307501⟩,
  ⟨4057414,4307310⟩,
  ⟨4057213,4307120⟩,
  ⟨4057012,4306929⟩,
  ⟨4056811,4306739⟩,
  ⟨4056610,4306548⟩,
  ⟨4056409,4306358⟩,
  ⟨4056208,4306168⟩,
  ⟨4056007,4305978⟩,
  ⟨4055807,4305787⟩,
  ⟨4055606,4305597⟩,
  ⟨4055406,4305407⟩,
  ⟨4055205,4305218⟩,
  ⟨4055005,4305028⟩,
  ⟨4054805,4304838⟩,
  ⟨4054604,4304648⟩
]

theorem screenA118500Block02304_02336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02304 screenA118500Boundary02336 screenA118500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2304 screenA118500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02336_02368 : List CellEndpoint := [
  ⟨4054404,4304459⟩,
  ⟨4054204,4304269⟩,
  ⟨4054004,4304080⟩,
  ⟨4053804,4303890⟩,
  ⟨4053605,4303701⟩,
  ⟨4053405,4303512⟩,
  ⟨4053205,4303323⟩,
  ⟨4053006,4303134⟩,
  ⟨4052806,4302945⟩,
  ⟨4052607,4302756⟩,
  ⟨4052407,4302567⟩,
  ⟨4052208,4302378⟩,
  ⟨4052009,4302189⟩,
  ⟨4051810,4302001⟩,
  ⟨4051611,4301812⟩,
  ⟨4051412,4301624⟩,
  ⟨4051213,4301435⟩,
  ⟨4051014,4301247⟩,
  ⟨4050815,4301059⟩,
  ⟨4050617,4300870⟩,
  ⟨4050418,4300682⟩,
  ⟨4050220,4300494⟩,
  ⟨4050021,4300306⟩,
  ⟨4049823,4300118⟩,
  ⟨4049624,4299930⟩,
  ⟨4049426,4299743⟩,
  ⟨4049228,4299555⟩,
  ⟨4049030,4299367⟩,
  ⟨4048832,4299180⟩,
  ⟨4048634,4298992⟩,
  ⟨4048436,4298805⟩,
  ⟨4048239,4298618⟩
]

theorem screenA118500Block02336_02368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02336 screenA118500Boundary02368 screenA118500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2336 screenA118500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02368_02400 : List CellEndpoint := [
  ⟨4048041,4298430⟩,
  ⟨4047843,4298243⟩,
  ⟨4047646,4298056⟩,
  ⟨4047448,4297869⟩,
  ⟨4047251,4297682⟩,
  ⟨4047054,4297495⟩,
  ⟨4046856,4297308⟩,
  ⟨4046659,4297121⟩,
  ⟨4046462,4296935⟩,
  ⟨4046265,4296748⟩,
  ⟨4046068,4296561⟩,
  ⟨4045871,4296375⟩,
  ⟨4045674,4296189⟩,
  ⟨4045478,4296002⟩,
  ⟨4045281,4295816⟩,
  ⟨4045085,4295630⟩,
  ⟨4044888,4295444⟩,
  ⟨4044692,4295258⟩,
  ⟨4044495,4295072⟩,
  ⟨4044299,4294886⟩,
  ⟨4044103,4294700⟩,
  ⟨4043907,4294514⟩,
  ⟨4043711,4294328⟩,
  ⟨4043515,4294143⟩,
  ⟨4043319,4293957⟩,
  ⟨4043123,4293772⟩,
  ⟨4042927,4293586⟩,
  ⟨4042731,4293401⟩,
  ⟨4042536,4293215⟩,
  ⟨4042340,4293030⟩,
  ⟨4042145,4292845⟩,
  ⟨4041949,4292660⟩
]

theorem screenA118500Block02368_02400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02368 screenA118500Boundary02400 screenA118500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2368 screenA118500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02400_02432 : List CellEndpoint := [
  ⟨4041754,4292475⟩,
  ⟨4041559,4292290⟩,
  ⟨4041364,4292105⟩,
  ⟨4041169,4291920⟩,
  ⟨4040974,4291736⟩,
  ⟨4040779,4291551⟩,
  ⟨4040584,4291366⟩,
  ⟨4040389,4291182⟩,
  ⟨4040194,4290997⟩,
  ⟨4039999,4290813⟩,
  ⟨4039805,4290629⟩,
  ⟨4039610,4290445⟩,
  ⟨4039416,4290260⟩,
  ⟨4039221,4290076⟩,
  ⟨4039027,4289892⟩,
  ⟨4038833,4289708⟩,
  ⟨4038639,4289524⟩,
  ⟨4038445,4289341⟩,
  ⟨4038251,4289157⟩,
  ⟨4038057,4288973⟩,
  ⟨4037863,4288789⟩,
  ⟨4037669,4288606⟩,
  ⟨4037475,4288422⟩,
  ⟨4037282,4288239⟩,
  ⟨4037088,4288056⟩,
  ⟨4036894,4287872⟩,
  ⟨4036701,4287689⟩,
  ⟨4036508,4287506⟩,
  ⟨4036314,4287323⟩,
  ⟨4036121,4287140⟩,
  ⟨4035928,4286957⟩,
  ⟨4035735,4286774⟩
]

theorem screenA118500Block02400_02432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02400 screenA118500Boundary02432 screenA118500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2400 screenA118500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02432_02464 : List CellEndpoint := [
  ⟨4035542,4286591⟩,
  ⟨4035349,4286409⟩,
  ⟨4035156,4286226⟩,
  ⟨4034963,4286043⟩,
  ⟨4034770,4285861⟩,
  ⟨4034578,4285678⟩,
  ⟨4034385,4285496⟩,
  ⟨4034193,4285314⟩,
  ⟨4034000,4285131⟩,
  ⟨4033808,4284949⟩,
  ⟨4033615,4284767⟩,
  ⟨4033423,4284585⟩,
  ⟨4033231,4284403⟩,
  ⟨4033039,4284221⟩,
  ⟨4032847,4284039⟩,
  ⟨4032655,4283857⟩,
  ⟨4032463,4283676⟩,
  ⟨4032271,4283494⟩,
  ⟨4032079,4283312⟩,
  ⟨4031888,4283131⟩,
  ⟨4031696,4282950⟩,
  ⟨4031505,4282768⟩,
  ⟨4031313,4282587⟩,
  ⟨4031122,4282406⟩,
  ⟨4030930,4282224⟩,
  ⟨4030739,4282043⟩,
  ⟨4030548,4281862⟩,
  ⟨4030357,4281681⟩,
  ⟨4030166,4281500⟩,
  ⟨4029975,4281319⟩,
  ⟨4029784,4281139⟩,
  ⟨4029593,4280958⟩
]

theorem screenA118500Block02432_02464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02432 screenA118500Boundary02464 screenA118500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2432 screenA118500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02464_02496 : List CellEndpoint := [
  ⟨4029402,4280777⟩,
  ⟨4029212,4280597⟩,
  ⟨4029021,4280416⟩,
  ⟨4028830,4280236⟩,
  ⟨4028640,4280055⟩,
  ⟨4028449,4279875⟩,
  ⟨4028259,4279695⟩,
  ⟨4028069,4279515⟩,
  ⟨4027879,4279334⟩,
  ⟨4027688,4279154⟩,
  ⟨4027498,4278974⟩,
  ⟨4027308,4278795⟩,
  ⟨4027118,4278615⟩,
  ⟨4026928,4278435⟩,
  ⟨4026739,4278255⟩,
  ⟨4026549,4278075⟩,
  ⟨4026359,4277896⟩,
  ⟨4026170,4277716⟩,
  ⟨4025980,4277537⟩,
  ⟨4025791,4277357⟩,
  ⟨4025601,4277178⟩,
  ⟨4025412,4276999⟩,
  ⟨4025223,4276820⟩,
  ⟨4025033,4276641⟩,
  ⟨4024844,4276461⟩,
  ⟨4024655,4276282⟩,
  ⟨4024466,4276104⟩,
  ⟨4024277,4275925⟩,
  ⟨4024088,4275746⟩,
  ⟨4023900,4275567⟩,
  ⟨4023711,4275388⟩,
  ⟨4023522,4275210⟩
]

theorem screenA118500Block02464_02496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02464 screenA118500Boundary02496 screenA118500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2464 screenA118500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02496_02528 : List CellEndpoint := [
  ⟨4023334,4275031⟩,
  ⟨4023145,4274853⟩,
  ⟨4022957,4274674⟩,
  ⟨4022768,4274496⟩,
  ⟨4022580,4274318⟩,
  ⟨4022392,4274139⟩,
  ⟨4022203,4273961⟩,
  ⟨4022015,4273783⟩,
  ⟨4021827,4273605⟩,
  ⟨4021639,4273427⟩,
  ⟨4021451,4273249⟩,
  ⟨4021264,4273071⟩,
  ⟨4021076,4272894⟩,
  ⟨4020888,4272716⟩,
  ⟨4020700,4272538⟩,
  ⟨4020513,4272361⟩,
  ⟨4020325,4272183⟩,
  ⟨4020138,4272006⟩,
  ⟨4019950,4271828⟩,
  ⟨4019763,4271651⟩,
  ⟨4019576,4271474⟩,
  ⟨4019389,4271296⟩,
  ⟨4019202,4271119⟩,
  ⟨4019015,4270942⟩,
  ⟨4018828,4270765⟩,
  ⟨4018641,4270588⟩,
  ⟨4018454,4270411⟩,
  ⟨4018267,4270235⟩,
  ⟨4018080,4270058⟩,
  ⟨4017894,4269881⟩,
  ⟨4017707,4269704⟩,
  ⟨4017521,4269528⟩
]

theorem screenA118500Block02496_02528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02496 screenA118500Boundary02528 screenA118500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2496 screenA118500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02528_02560 : List CellEndpoint := [
  ⟨4017334,4269351⟩,
  ⟨4017148,4269175⟩,
  ⟨4016961,4268999⟩,
  ⟨4016775,4268822⟩,
  ⟨4016589,4268646⟩,
  ⟨4016403,4268470⟩,
  ⟨4016217,4268294⟩,
  ⟨4016031,4268118⟩,
  ⟨4015845,4267942⟩,
  ⟨4015659,4267766⟩,
  ⟨4015473,4267590⟩,
  ⟨4015287,4267414⟩,
  ⟨4015102,4267238⟩,
  ⟨4014916,4267063⟩,
  ⟨4014731,4266887⟩,
  ⟨4014545,4266711⟩,
  ⟨4014360,4266536⟩,
  ⟨4014174,4266360⟩,
  ⟨4013989,4266185⟩,
  ⟨4013804,4266010⟩,
  ⟨4013619,4265834⟩,
  ⟨4013434,4265659⟩,
  ⟨4013249,4265484⟩,
  ⟨4013064,4265309⟩,
  ⟨4012879,4265134⟩,
  ⟨4012694,4264959⟩,
  ⟨4012509,4264784⟩,
  ⟨4012325,4264609⟩,
  ⟨4012140,4264435⟩,
  ⟨4011955,4264260⟩,
  ⟨4011771,4264085⟩,
  ⟨4011586,4263911⟩
]

theorem screenA118500Block02528_02560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02528 screenA118500Boundary02560 screenA118500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2528 screenA118500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02048_02112 : List CellEndpoint := screenA118500Rows02048_02080++screenA118500Rows02080_02112
theorem screenA118500Block02048_02112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary02112 screenA118500Rows02048_02112 :=
  screenA118500Block02048_02080.append screenA118500Block02080_02112

def screenA118500Rows02112_02176 : List CellEndpoint := screenA118500Rows02112_02144++screenA118500Rows02144_02176
theorem screenA118500Block02112_02176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02112 screenA118500Boundary02176 screenA118500Rows02112_02176 :=
  screenA118500Block02112_02144.append screenA118500Block02144_02176

def screenA118500Rows02048_02176 : List CellEndpoint := screenA118500Rows02048_02112++screenA118500Rows02112_02176
theorem screenA118500Block02048_02176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary02176 screenA118500Rows02048_02176 :=
  screenA118500Block02048_02112.append screenA118500Block02112_02176

def screenA118500Rows02176_02240 : List CellEndpoint := screenA118500Rows02176_02208++screenA118500Rows02208_02240
theorem screenA118500Block02176_02240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02176 screenA118500Boundary02240 screenA118500Rows02176_02240 :=
  screenA118500Block02176_02208.append screenA118500Block02208_02240

def screenA118500Rows02240_02304 : List CellEndpoint := screenA118500Rows02240_02272++screenA118500Rows02272_02304
theorem screenA118500Block02240_02304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02240 screenA118500Boundary02304 screenA118500Rows02240_02304 :=
  screenA118500Block02240_02272.append screenA118500Block02272_02304

def screenA118500Rows02176_02304 : List CellEndpoint := screenA118500Rows02176_02240++screenA118500Rows02240_02304
theorem screenA118500Block02176_02304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02176 screenA118500Boundary02304 screenA118500Rows02176_02304 :=
  screenA118500Block02176_02240.append screenA118500Block02240_02304

def screenA118500Rows02048_02304 : List CellEndpoint := screenA118500Rows02048_02176++screenA118500Rows02176_02304
theorem screenA118500Block02048_02304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary02304 screenA118500Rows02048_02304 :=
  screenA118500Block02048_02176.append screenA118500Block02176_02304

def screenA118500Rows02304_02368 : List CellEndpoint := screenA118500Rows02304_02336++screenA118500Rows02336_02368
theorem screenA118500Block02304_02368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02304 screenA118500Boundary02368 screenA118500Rows02304_02368 :=
  screenA118500Block02304_02336.append screenA118500Block02336_02368

def screenA118500Rows02368_02432 : List CellEndpoint := screenA118500Rows02368_02400++screenA118500Rows02400_02432
theorem screenA118500Block02368_02432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02368 screenA118500Boundary02432 screenA118500Rows02368_02432 :=
  screenA118500Block02368_02400.append screenA118500Block02400_02432

def screenA118500Rows02304_02432 : List CellEndpoint := screenA118500Rows02304_02368++screenA118500Rows02368_02432
theorem screenA118500Block02304_02432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02304 screenA118500Boundary02432 screenA118500Rows02304_02432 :=
  screenA118500Block02304_02368.append screenA118500Block02368_02432

def screenA118500Rows02432_02496 : List CellEndpoint := screenA118500Rows02432_02464++screenA118500Rows02464_02496
theorem screenA118500Block02432_02496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02432 screenA118500Boundary02496 screenA118500Rows02432_02496 :=
  screenA118500Block02432_02464.append screenA118500Block02464_02496

def screenA118500Rows02496_02560 : List CellEndpoint := screenA118500Rows02496_02528++screenA118500Rows02528_02560
theorem screenA118500Block02496_02560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02496 screenA118500Boundary02560 screenA118500Rows02496_02560 :=
  screenA118500Block02496_02528.append screenA118500Block02528_02560

def screenA118500Rows02432_02560 : List CellEndpoint := screenA118500Rows02432_02496++screenA118500Rows02496_02560
theorem screenA118500Block02432_02560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02432 screenA118500Boundary02560 screenA118500Rows02432_02560 :=
  screenA118500Block02432_02496.append screenA118500Block02496_02560

def screenA118500Rows02304_02560 : List CellEndpoint := screenA118500Rows02304_02432++screenA118500Rows02432_02560
theorem screenA118500Block02304_02560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02304 screenA118500Boundary02560 screenA118500Rows02304_02560 :=
  screenA118500Block02304_02432.append screenA118500Block02432_02560

def screenA118500Rows02048_02560 : List CellEndpoint := screenA118500Rows02048_02304++screenA118500Rows02304_02560
theorem screenA118500Block02048_02560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary02560 screenA118500Rows02048_02560 :=
  screenA118500Block02048_02304.append screenA118500Block02304_02560

end V8.RealModel.ScreenGrid
