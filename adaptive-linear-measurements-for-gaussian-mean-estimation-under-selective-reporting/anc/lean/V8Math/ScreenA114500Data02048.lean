import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows02048_02080 : List CellEndpoint := [
  ⟨4107473,4354774⟩,
  ⟨4107248,4354560⟩,
  ⟨4107022,4354346⟩,
  ⟨4106797,4354132⟩,
  ⟨4106572,4353919⟩,
  ⟨4106347,4353705⟩,
  ⟨4106122,4353492⟩,
  ⟨4105897,4353278⟩,
  ⟨4105672,4353065⟩,
  ⟨4105448,4352852⟩,
  ⟨4105223,4352639⟩,
  ⟨4104998,4352426⟩,
  ⟨4104774,4352213⟩,
  ⟨4104550,4352000⟩,
  ⟨4104326,4351788⟩,
  ⟨4104102,4351575⟩,
  ⟨4103878,4351363⟩,
  ⟨4103654,4351150⟩,
  ⟨4103430,4350938⟩,
  ⟨4103206,4350726⟩,
  ⟨4102983,4350514⟩,
  ⟨4102759,4350302⟩,
  ⟨4102536,4350090⟩,
  ⟨4102312,4349878⟩,
  ⟨4102089,4349666⟩,
  ⟨4101866,4349455⟩,
  ⟨4101643,4349243⟩,
  ⟨4101420,4349032⟩,
  ⟨4101197,4348820⟩,
  ⟨4100974,4348609⟩,
  ⟨4100752,4348398⟩,
  ⟨4100529,4348187⟩
]

theorem screenA114500Block02048_02080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary02080 screenA114500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2048 screenA114500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02080_02112 : List CellEndpoint := [
  ⟨4100307,4347976⟩,
  ⟨4100084,4347765⟩,
  ⟨4099862,4347554⟩,
  ⟨4099640,4347343⟩,
  ⟨4099418,4347133⟩,
  ⟨4099196,4346922⟩,
  ⟨4098974,4346712⟩,
  ⟨4098752,4346502⟩,
  ⟨4098531,4346291⟩,
  ⟨4098309,4346081⟩,
  ⟨4098087,4345871⟩,
  ⟨4097866,4345661⟩,
  ⟨4097645,4345451⟩,
  ⟨4097424,4345241⟩,
  ⟨4097202,4345032⟩,
  ⟨4096981,4344822⟩,
  ⟨4096760,4344613⟩,
  ⟨4096540,4344403⟩,
  ⟨4096319,4344194⟩,
  ⟨4096098,4343985⟩,
  ⟨4095878,4343775⟩,
  ⟨4095657,4343566⟩,
  ⟨4095437,4343357⟩,
  ⟨4095217,4343148⟩,
  ⟨4094996,4342940⟩,
  ⟨4094776,4342731⟩,
  ⟨4094556,4342522⟩,
  ⟨4094337,4342314⟩,
  ⟨4094117,4342105⟩,
  ⟨4093897,4341897⟩,
  ⟨4093677,4341689⟩,
  ⟨4093458,4341481⟩
]

theorem screenA114500Block02080_02112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02080 screenA114500Boundary02112 screenA114500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2080 screenA114500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02112_02144 : List CellEndpoint := [
  ⟨4093238,4341272⟩,
  ⟨4093019,4341064⟩,
  ⟨4092800,4340857⟩,
  ⟨4092581,4340649⟩,
  ⟨4092362,4340441⟩,
  ⟨4092143,4340233⟩,
  ⟨4091924,4340026⟩,
  ⟨4091705,4339818⟩,
  ⟨4091486,4339611⟩,
  ⟨4091268,4339404⟩,
  ⟨4091049,4339197⟩,
  ⟨4090831,4338989⟩,
  ⟨4090613,4338782⟩,
  ⟨4090394,4338576⟩,
  ⟨4090176,4338369⟩,
  ⟨4089958,4338162⟩,
  ⟨4089740,4337955⟩,
  ⟨4089522,4337749⟩,
  ⟨4089305,4337542⟩,
  ⟨4089087,4337336⟩,
  ⟨4088869,4337130⟩,
  ⟨4088652,4336923⟩,
  ⟨4088435,4336717⟩,
  ⟨4088217,4336511⟩,
  ⟨4088000,4336305⟩,
  ⟨4087783,4336099⟩,
  ⟨4087566,4335894⟩,
  ⟨4087349,4335688⟩,
  ⟨4087132,4335482⟩,
  ⟨4086915,4335277⟩,
  ⟨4086699,4335071⟩,
  ⟨4086482,4334866⟩
]

theorem screenA114500Block02112_02144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02112 screenA114500Boundary02144 screenA114500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2112 screenA114500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02144_02176 : List CellEndpoint := [
  ⟨4086266,4334661⟩,
  ⟨4086049,4334455⟩,
  ⟨4085833,4334250⟩,
  ⟨4085617,4334045⟩,
  ⟨4085401,4333840⟩,
  ⟨4085185,4333636⟩,
  ⟨4084969,4333431⟩,
  ⟨4084753,4333226⟩,
  ⟨4084537,4333022⟩,
  ⟨4084321,4332817⟩,
  ⟨4084106,4332613⟩,
  ⟨4083890,4332408⟩,
  ⟨4083675,4332204⟩,
  ⟨4083460,4332000⟩,
  ⟨4083244,4331796⟩,
  ⟨4083029,4331592⟩,
  ⟨4082814,4331388⟩,
  ⟨4082599,4331184⟩,
  ⟨4082384,4330981⟩,
  ⟨4082170,4330777⟩,
  ⟨4081955,4330574⟩,
  ⟨4081740,4330370⟩,
  ⟨4081526,4330167⟩,
  ⟨4081311,4329963⟩,
  ⟨4081097,4329760⟩,
  ⟨4080883,4329557⟩,
  ⟨4080669,4329354⟩,
  ⟨4080454,4329151⟩,
  ⟨4080241,4328948⟩,
  ⟨4080027,4328746⟩,
  ⟨4079813,4328543⟩,
  ⟨4079599,4328340⟩
]

theorem screenA114500Block02144_02176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02144 screenA114500Boundary02176 screenA114500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2144 screenA114500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02176_02208 : List CellEndpoint := [
  ⟨4079385,4328138⟩,
  ⟨4079172,4327935⟩,
  ⟨4078958,4327733⟩,
  ⟨4078745,4327531⟩,
  ⟨4078532,4327328⟩,
  ⟨4078319,4327126⟩,
  ⟨4078106,4326924⟩,
  ⟨4077893,4326722⟩,
  ⟨4077680,4326521⟩,
  ⟨4077467,4326319⟩,
  ⟨4077254,4326117⟩,
  ⟨4077041,4325916⟩,
  ⟨4076829,4325714⟩,
  ⟨4076616,4325513⟩,
  ⟨4076404,4325311⟩,
  ⟨4076192,4325110⟩,
  ⟨4075979,4324909⟩,
  ⟨4075767,4324708⟩,
  ⟨4075555,4324507⟩,
  ⟨4075343,4324306⟩,
  ⟨4075131,4324105⟩,
  ⟨4074919,4323904⟩,
  ⟨4074708,4323703⟩,
  ⟨4074496,4323503⟩,
  ⟨4074285,4323302⟩,
  ⟨4074073,4323102⟩,
  ⟨4073862,4322902⟩,
  ⟨4073651,4322701⟩,
  ⟨4073439,4322501⟩,
  ⟨4073228,4322301⟩,
  ⟨4073017,4322101⟩,
  ⟨4072806,4321901⟩
]

theorem screenA114500Block02176_02208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02176 screenA114500Boundary02208 screenA114500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2176 screenA114500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02208_02240 : List CellEndpoint := [
  ⟨4072595,4321701⟩,
  ⟨4072385,4321501⟩,
  ⟨4072174,4321302⟩,
  ⟨4071963,4321102⟩,
  ⟨4071753,4320903⟩,
  ⟨4071542,4320703⟩,
  ⟨4071332,4320504⟩,
  ⟨4071122,4320304⟩,
  ⟨4070912,4320105⟩,
  ⟨4070702,4319906⟩,
  ⟨4070492,4319707⟩,
  ⟨4070282,4319508⟩,
  ⟨4070072,4319309⟩,
  ⟨4069862,4319110⟩,
  ⟨4069652,4318912⟩,
  ⟨4069443,4318713⟩,
  ⟨4069233,4318515⟩,
  ⟨4069024,4318316⟩,
  ⟨4068815,4318118⟩,
  ⟨4068605,4317919⟩,
  ⟨4068396,4317721⟩,
  ⟨4068187,4317523⟩,
  ⟨4067978,4317325⟩,
  ⟨4067769,4317127⟩,
  ⟨4067561,4316929⟩,
  ⟨4067352,4316731⟩,
  ⟨4067143,4316534⟩,
  ⟨4066935,4316336⟩,
  ⟨4066726,4316138⟩,
  ⟨4066518,4315941⟩,
  ⟨4066309,4315743⟩,
  ⟨4066101,4315546⟩
]

theorem screenA114500Block02208_02240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02208 screenA114500Boundary02240 screenA114500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2208 screenA114500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02240_02272 : List CellEndpoint := [
  ⟨4065893,4315349⟩,
  ⟨4065685,4315152⟩,
  ⟨4065477,4314954⟩,
  ⟨4065269,4314757⟩,
  ⟨4065061,4314560⟩,
  ⟨4064854,4314364⟩,
  ⟨4064646,4314167⟩,
  ⟨4064438,4313970⟩,
  ⟨4064231,4313773⟩,
  ⟨4064023,4313577⟩,
  ⟨4063816,4313380⟩,
  ⟨4063609,4313184⟩,
  ⟨4063402,4312988⟩,
  ⟨4063195,4312792⟩,
  ⟨4062988,4312595⟩,
  ⟨4062781,4312399⟩,
  ⟨4062574,4312203⟩,
  ⟨4062367,4312007⟩,
  ⟨4062160,4311812⟩,
  ⟨4061954,4311616⟩,
  ⟨4061747,4311420⟩,
  ⟨4061541,4311224⟩,
  ⟨4061335,4311029⟩,
  ⟨4061128,4310833⟩,
  ⟨4060922,4310638⟩,
  ⟨4060716,4310443⟩,
  ⟨4060510,4310248⟩,
  ⟨4060304,4310052⟩,
  ⟨4060098,4309857⟩,
  ⟨4059893,4309662⟩,
  ⟨4059687,4309468⟩,
  ⟨4059481,4309273⟩
]

theorem screenA114500Block02240_02272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02240 screenA114500Boundary02272 screenA114500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2240 screenA114500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02272_02304 : List CellEndpoint := [
  ⟨4059276,4309078⟩,
  ⟨4059070,4308883⟩,
  ⟨4058865,4308689⟩,
  ⟨4058660,4308494⟩,
  ⟨4058455,4308300⟩,
  ⟨4058249,4308105⟩,
  ⟨4058044,4307911⟩,
  ⟨4057839,4307717⟩,
  ⟨4057635,4307523⟩,
  ⟨4057430,4307329⟩,
  ⟨4057225,4307135⟩,
  ⟨4057020,4306941⟩,
  ⟨4056816,4306747⟩,
  ⟨4056611,4306553⟩,
  ⟨4056407,4306360⟩,
  ⟨4056203,4306166⟩,
  ⟨4055998,4305973⟩,
  ⟨4055794,4305779⟩,
  ⟨4055590,4305586⟩,
  ⟨4055386,4305392⟩,
  ⟨4055182,4305199⟩,
  ⟨4054978,4305006⟩,
  ⟨4054775,4304813⟩,
  ⟨4054571,4304620⟩,
  ⟨4054367,4304427⟩,
  ⟨4054164,4304234⟩,
  ⟨4053960,4304042⟩,
  ⟨4053757,4303849⟩,
  ⟨4053554,4303656⟩,
  ⟨4053351,4303464⟩,
  ⟨4053148,4303271⟩,
  ⟨4052945,4303079⟩
]

theorem screenA114500Block02272_02304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02272 screenA114500Boundary02304 screenA114500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2272 screenA114500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02304_02336 : List CellEndpoint := [
  ⟨4052742,4302887⟩,
  ⟨4052539,4302695⟩,
  ⟨4052336,4302502⟩,
  ⟨4052133,4302310⟩,
  ⟨4051930,4302118⟩,
  ⟨4051728,4301926⟩,
  ⟨4051525,4301735⟩,
  ⟨4051323,4301543⟩,
  ⟨4051121,4301351⟩,
  ⟨4050918,4301160⟩,
  ⟨4050716,4300968⟩,
  ⟨4050514,4300777⟩,
  ⟨4050312,4300585⟩,
  ⟨4050110,4300394⟩,
  ⟨4049908,4300203⟩,
  ⟨4049707,4300011⟩,
  ⟨4049505,4299820⟩,
  ⟨4049303,4299629⟩,
  ⟨4049102,4299438⟩,
  ⟨4048900,4299248⟩,
  ⟨4048699,4299057⟩,
  ⟨4048497,4298866⟩,
  ⟨4048296,4298675⟩,
  ⟨4048095,4298485⟩,
  ⟨4047894,4298294⟩,
  ⟨4047693,4298104⟩,
  ⟨4047492,4297914⟩,
  ⟨4047291,4297723⟩,
  ⟨4047090,4297533⟩,
  ⟨4046890,4297343⟩,
  ⟨4046689,4297153⟩,
  ⟨4046488,4296963⟩
]

theorem screenA114500Block02304_02336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02304 screenA114500Boundary02336 screenA114500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2304 screenA114500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02336_02368 : List CellEndpoint := [
  ⟨4046288,4296773⟩,
  ⟨4046088,4296583⟩,
  ⟨4045887,4296393⟩,
  ⟨4045687,4296204⟩,
  ⟨4045487,4296014⟩,
  ⟨4045287,4295825⟩,
  ⟨4045087,4295635⟩,
  ⟨4044887,4295446⟩,
  ⟨4044687,4295256⟩,
  ⟨4044487,4295067⟩,
  ⟨4044288,4294878⟩,
  ⟨4044088,4294689⟩,
  ⟨4043888,4294500⟩,
  ⟨4043689,4294311⟩,
  ⟨4043489,4294122⟩,
  ⟨4043290,4293933⟩,
  ⟨4043091,4293744⟩,
  ⟨4042892,4293556⟩,
  ⟨4042693,4293367⟩,
  ⟨4042494,4293179⟩,
  ⟨4042295,4292990⟩,
  ⟨4042096,4292802⟩,
  ⟨4041897,4292614⟩,
  ⟨4041698,4292425⟩,
  ⟨4041500,4292237⟩,
  ⟨4041301,4292049⟩,
  ⟨4041103,4291861⟩,
  ⟨4040904,4291673⟩,
  ⟨4040706,4291485⟩,
  ⟨4040508,4291298⟩,
  ⟨4040309,4291110⟩,
  ⟨4040111,4290922⟩
]

theorem screenA114500Block02336_02368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02336 screenA114500Boundary02368 screenA114500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2336 screenA114500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02368_02400 : List CellEndpoint := [
  ⟨4039913,4290735⟩,
  ⟨4039715,4290547⟩,
  ⟨4039517,4290360⟩,
  ⟨4039319,4290172⟩,
  ⟨4039122,4289985⟩,
  ⟨4038924,4289798⟩,
  ⟨4038726,4289611⟩,
  ⟨4038529,4289424⟩,
  ⟨4038331,4289237⟩,
  ⟨4038134,4289050⟩,
  ⟨4037937,4288863⟩,
  ⟨4037740,4288676⟩,
  ⟨4037542,4288489⟩,
  ⟨4037345,4288303⟩,
  ⟨4037148,4288116⟩,
  ⟨4036951,4287929⟩,
  ⟨4036755,4287743⟩,
  ⟨4036558,4287557⟩,
  ⟨4036361,4287370⟩,
  ⟨4036164,4287184⟩,
  ⟨4035968,4286998⟩,
  ⟨4035771,4286812⟩,
  ⟨4035575,4286626⟩,
  ⟨4035379,4286440⟩,
  ⟨4035182,4286254⟩,
  ⟨4034986,4286068⟩,
  ⟨4034790,4285883⟩,
  ⟨4034594,4285697⟩,
  ⟨4034398,4285511⟩,
  ⟨4034202,4285326⟩,
  ⟨4034006,4285140⟩,
  ⟨4033811,4284955⟩
]

theorem screenA114500Block02368_02400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02368 screenA114500Boundary02400 screenA114500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2368 screenA114500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02400_02432 : List CellEndpoint := [
  ⟨4033615,4284770⟩,
  ⟨4033419,4284584⟩,
  ⟨4033224,4284399⟩,
  ⟨4033028,4284214⟩,
  ⟨4032833,4284029⟩,
  ⟨4032638,4283844⟩,
  ⟨4032442,4283659⟩,
  ⟨4032247,4283474⟩,
  ⟨4032052,4283290⟩,
  ⟨4031857,4283105⟩,
  ⟨4031662,4282920⟩,
  ⟨4031467,4282736⟩,
  ⟨4031272,4282551⟩,
  ⟨4031078,4282367⟩,
  ⟨4030883,4282183⟩,
  ⟨4030688,4281998⟩,
  ⟨4030494,4281814⟩,
  ⟨4030299,4281630⟩,
  ⟨4030105,4281446⟩,
  ⟨4029911,4281262⟩,
  ⟨4029716,4281078⟩,
  ⟨4029522,4280894⟩,
  ⟨4029328,4280710⟩,
  ⟨4029134,4280527⟩,
  ⟨4028940,4280343⟩,
  ⟨4028746,4280159⟩,
  ⟨4028553,4279976⟩,
  ⟨4028359,4279792⟩,
  ⟨4028165,4279609⟩,
  ⟨4027972,4279426⟩,
  ⟨4027778,4279243⟩,
  ⟨4027585,4279059⟩
]

theorem screenA114500Block02400_02432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02400 screenA114500Boundary02432 screenA114500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2400 screenA114500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02432_02464 : List CellEndpoint := [
  ⟨4027391,4278876⟩,
  ⟨4027198,4278693⟩,
  ⟨4027005,4278510⟩,
  ⟨4026812,4278327⟩,
  ⟨4026618,4278145⟩,
  ⟨4026425,4277962⟩,
  ⟨4026233,4277779⟩,
  ⟨4026040,4277596⟩,
  ⟨4025847,4277414⟩,
  ⟨4025654,4277231⟩,
  ⟨4025461,4277049⟩,
  ⟨4025269,4276867⟩,
  ⟨4025076,4276684⟩,
  ⟨4024884,4276502⟩,
  ⟨4024691,4276320⟩,
  ⟨4024499,4276138⟩,
  ⟨4024307,4275956⟩,
  ⟨4024115,4275774⟩,
  ⟨4023923,4275592⟩,
  ⟨4023731,4275410⟩,
  ⟨4023539,4275228⟩,
  ⟨4023347,4275047⟩,
  ⟨4023155,4274865⟩,
  ⟨4022963,4274684⟩,
  ⟨4022771,4274502⟩,
  ⟨4022580,4274321⟩,
  ⟨4022388,4274139⟩,
  ⟨4022197,4273958⟩,
  ⟨4022005,4273777⟩,
  ⟨4021814,4273596⟩,
  ⟨4021623,4273415⟩,
  ⟨4021432,4273234⟩
]

theorem screenA114500Block02432_02464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02432 screenA114500Boundary02464 screenA114500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2432 screenA114500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02464_02496 : List CellEndpoint := [
  ⟨4021240,4273053⟩,
  ⟨4021049,4272872⟩,
  ⟨4020858,4272691⟩,
  ⟨4020667,4272510⟩,
  ⟨4020477,4272330⟩,
  ⟨4020286,4272149⟩,
  ⟨4020095,4271968⟩,
  ⟨4019904,4271788⟩,
  ⟨4019714,4271607⟩,
  ⟨4019523,4271427⟩,
  ⟨4019333,4271247⟩,
  ⟨4019143,4271067⟩,
  ⟨4018952,4270886⟩,
  ⟨4018762,4270706⟩,
  ⟨4018572,4270526⟩,
  ⟨4018382,4270346⟩,
  ⟨4018192,4270166⟩,
  ⟨4018002,4269987⟩,
  ⟨4017812,4269807⟩,
  ⟨4017622,4269627⟩,
  ⟨4017432,4269448⟩,
  ⟨4017243,4269268⟩,
  ⟨4017053,4269088⟩,
  ⟨4016864,4268909⟩,
  ⟨4016674,4268730⟩,
  ⟨4016485,4268550⟩,
  ⟨4016295,4268371⟩,
  ⟨4016106,4268192⟩,
  ⟨4015917,4268013⟩,
  ⟨4015728,4267834⟩,
  ⟨4015539,4267655⟩,
  ⟨4015350,4267476⟩
]

theorem screenA114500Block02464_02496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02464 screenA114500Boundary02496 screenA114500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2464 screenA114500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02496_02528 : List CellEndpoint := [
  ⟨4015161,4267297⟩,
  ⟨4014972,4267118⟩,
  ⟨4014783,4266940⟩,
  ⟨4014594,4266761⟩,
  ⟨4014406,4266582⟩,
  ⟨4014217,4266404⟩,
  ⟨4014028,4266225⟩,
  ⟨4013840,4266047⟩,
  ⟨4013652,4265869⟩,
  ⟨4013463,4265690⟩,
  ⟨4013275,4265512⟩,
  ⟨4013087,4265334⟩,
  ⟨4012899,4265156⟩,
  ⟨4012711,4264978⟩,
  ⟨4012523,4264800⟩,
  ⟨4012335,4264622⟩,
  ⟨4012147,4264444⟩,
  ⟨4011959,4264267⟩,
  ⟨4011771,4264089⟩,
  ⟨4011584,4263911⟩,
  ⟨4011396,4263734⟩,
  ⟨4011208,4263556⟩,
  ⟨4011021,4263379⟩,
  ⟨4010834,4263201⟩,
  ⟨4010646,4263024⟩,
  ⟨4010459,4262847⟩,
  ⟨4010272,4262670⟩,
  ⟨4010085,4262493⟩,
  ⟨4009898,4262315⟩,
  ⟨4009711,4262138⟩,
  ⟨4009524,4261962⟩,
  ⟨4009337,4261785⟩
]

theorem screenA114500Block02496_02528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02496 screenA114500Boundary02528 screenA114500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2496 screenA114500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02528_02560 : List CellEndpoint := [
  ⟨4009150,4261608⟩,
  ⟨4008963,4261431⟩,
  ⟨4008777,4261254⟩,
  ⟨4008590,4261078⟩,
  ⟨4008404,4260901⟩,
  ⟨4008217,4260725⟩,
  ⟨4008031,4260548⟩,
  ⟨4007844,4260372⟩,
  ⟨4007658,4260196⟩,
  ⟨4007472,4260020⟩,
  ⟨4007286,4259843⟩,
  ⟨4007100,4259667⟩,
  ⟨4006914,4259491⟩,
  ⟨4006728,4259315⟩,
  ⟨4006542,4259139⟩,
  ⟨4006356,4258963⟩,
  ⟨4006170,4258788⟩,
  ⟨4005985,4258612⟩,
  ⟨4005799,4258436⟩,
  ⟨4005613,4258261⟩,
  ⟨4005428,4258085⟩,
  ⟨4005242,4257910⟩,
  ⟨4005057,4257734⟩,
  ⟨4004872,4257559⟩,
  ⟨4004687,4257384⟩,
  ⟨4004501,4257208⟩,
  ⟨4004316,4257033⟩,
  ⟨4004131,4256858⟩,
  ⟨4003946,4256683⟩,
  ⟨4003761,4256508⟩,
  ⟨4003577,4256333⟩,
  ⟨4003392,4256158⟩
]

theorem screenA114500Block02528_02560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02528 screenA114500Boundary02560 screenA114500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2528 screenA114500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02048_02112 : List CellEndpoint := screenA114500Rows02048_02080++screenA114500Rows02080_02112
theorem screenA114500Block02048_02112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary02112 screenA114500Rows02048_02112 :=
  screenA114500Block02048_02080.append screenA114500Block02080_02112

def screenA114500Rows02112_02176 : List CellEndpoint := screenA114500Rows02112_02144++screenA114500Rows02144_02176
theorem screenA114500Block02112_02176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02112 screenA114500Boundary02176 screenA114500Rows02112_02176 :=
  screenA114500Block02112_02144.append screenA114500Block02144_02176

def screenA114500Rows02048_02176 : List CellEndpoint := screenA114500Rows02048_02112++screenA114500Rows02112_02176
theorem screenA114500Block02048_02176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary02176 screenA114500Rows02048_02176 :=
  screenA114500Block02048_02112.append screenA114500Block02112_02176

def screenA114500Rows02176_02240 : List CellEndpoint := screenA114500Rows02176_02208++screenA114500Rows02208_02240
theorem screenA114500Block02176_02240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02176 screenA114500Boundary02240 screenA114500Rows02176_02240 :=
  screenA114500Block02176_02208.append screenA114500Block02208_02240

def screenA114500Rows02240_02304 : List CellEndpoint := screenA114500Rows02240_02272++screenA114500Rows02272_02304
theorem screenA114500Block02240_02304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02240 screenA114500Boundary02304 screenA114500Rows02240_02304 :=
  screenA114500Block02240_02272.append screenA114500Block02272_02304

def screenA114500Rows02176_02304 : List CellEndpoint := screenA114500Rows02176_02240++screenA114500Rows02240_02304
theorem screenA114500Block02176_02304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02176 screenA114500Boundary02304 screenA114500Rows02176_02304 :=
  screenA114500Block02176_02240.append screenA114500Block02240_02304

def screenA114500Rows02048_02304 : List CellEndpoint := screenA114500Rows02048_02176++screenA114500Rows02176_02304
theorem screenA114500Block02048_02304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary02304 screenA114500Rows02048_02304 :=
  screenA114500Block02048_02176.append screenA114500Block02176_02304

def screenA114500Rows02304_02368 : List CellEndpoint := screenA114500Rows02304_02336++screenA114500Rows02336_02368
theorem screenA114500Block02304_02368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02304 screenA114500Boundary02368 screenA114500Rows02304_02368 :=
  screenA114500Block02304_02336.append screenA114500Block02336_02368

def screenA114500Rows02368_02432 : List CellEndpoint := screenA114500Rows02368_02400++screenA114500Rows02400_02432
theorem screenA114500Block02368_02432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02368 screenA114500Boundary02432 screenA114500Rows02368_02432 :=
  screenA114500Block02368_02400.append screenA114500Block02400_02432

def screenA114500Rows02304_02432 : List CellEndpoint := screenA114500Rows02304_02368++screenA114500Rows02368_02432
theorem screenA114500Block02304_02432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02304 screenA114500Boundary02432 screenA114500Rows02304_02432 :=
  screenA114500Block02304_02368.append screenA114500Block02368_02432

def screenA114500Rows02432_02496 : List CellEndpoint := screenA114500Rows02432_02464++screenA114500Rows02464_02496
theorem screenA114500Block02432_02496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02432 screenA114500Boundary02496 screenA114500Rows02432_02496 :=
  screenA114500Block02432_02464.append screenA114500Block02464_02496

def screenA114500Rows02496_02560 : List CellEndpoint := screenA114500Rows02496_02528++screenA114500Rows02528_02560
theorem screenA114500Block02496_02560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02496 screenA114500Boundary02560 screenA114500Rows02496_02560 :=
  screenA114500Block02496_02528.append screenA114500Block02528_02560

def screenA114500Rows02432_02560 : List CellEndpoint := screenA114500Rows02432_02496++screenA114500Rows02496_02560
theorem screenA114500Block02432_02560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02432 screenA114500Boundary02560 screenA114500Rows02432_02560 :=
  screenA114500Block02432_02496.append screenA114500Block02496_02560

def screenA114500Rows02304_02560 : List CellEndpoint := screenA114500Rows02304_02432++screenA114500Rows02432_02560
theorem screenA114500Block02304_02560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02304 screenA114500Boundary02560 screenA114500Rows02304_02560 :=
  screenA114500Block02304_02432.append screenA114500Block02432_02560

def screenA114500Rows02048_02560 : List CellEndpoint := screenA114500Rows02048_02304++screenA114500Rows02304_02560
theorem screenA114500Block02048_02560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary02560 screenA114500Rows02048_02560 :=
  screenA114500Block02048_02304.append screenA114500Block02304_02560

end V8.RealModel.ScreenGrid
