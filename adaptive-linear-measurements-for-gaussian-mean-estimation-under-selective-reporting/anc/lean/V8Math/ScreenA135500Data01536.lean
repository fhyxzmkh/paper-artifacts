import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows01536_01568 : List CellEndpoint := [
  ⟨4279200,4517955⟩,
  ⟨4278910,4517680⟩,
  ⟨4278621,4517404⟩,
  ⟨4278332,4517129⟩,
  ⟨4278043,4516854⟩,
  ⟨4277754,4516579⟩,
  ⟨4277465,4516304⟩,
  ⟨4277177,4516029⟩,
  ⟨4276888,4515755⟩,
  ⟨4276600,4515480⟩,
  ⟨4276312,4515206⟩,
  ⟨4276024,4514932⟩,
  ⟨4275736,4514658⟩,
  ⟨4275449,4514384⟩,
  ⟨4275162,4514111⟩,
  ⟨4274874,4513837⟩,
  ⟨4274587,4513564⟩,
  ⟨4274300,4513291⟩,
  ⟨4274014,4513018⟩,
  ⟨4273727,4512745⟩,
  ⟨4273441,4512473⟩,
  ⟨4273155,4512200⟩,
  ⟨4272869,4511928⟩,
  ⟨4272583,4511656⟩,
  ⟨4272297,4511384⟩,
  ⟨4272011,4511112⟩,
  ⟨4271726,4510840⟩,
  ⟨4271441,4510569⟩,
  ⟨4271156,4510297⟩,
  ⟨4270871,4510026⟩,
  ⟨4270586,4509755⟩,
  ⟨4270302,4509484⟩
]

theorem screenA135500Block01536_01568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01536 screenA135500Boundary01568 screenA135500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1536 screenA135500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01568_01600 : List CellEndpoint := [
  ⟨4270017,4509214⟩,
  ⟨4269733,4508943⟩,
  ⟨4269449,4508673⟩,
  ⟨4269165,4508402⟩,
  ⟨4268881,4508132⟩,
  ⟨4268598,4507862⟩,
  ⟨4268315,4507593⟩,
  ⟨4268031,4507323⟩,
  ⟨4267748,4507054⟩,
  ⟨4267465,4506784⟩,
  ⟨4267183,4506515⟩,
  ⟨4266900,4506246⟩,
  ⟨4266618,4505977⟩,
  ⟨4266335,4505709⟩,
  ⟨4266053,4505440⟩,
  ⟨4265771,4505172⟩,
  ⟨4265489,4504904⟩,
  ⟨4265208,4504636⟩,
  ⟨4264926,4504368⟩,
  ⟨4264645,4504100⟩,
  ⟨4264364,4503832⟩,
  ⟨4264083,4503565⟩,
  ⟨4263802,4503298⟩,
  ⟨4263521,4503031⟩,
  ⟨4263241,4502764⟩,
  ⟨4262961,4502497⟩,
  ⟨4262680,4502230⟩,
  ⟨4262400,4501964⟩,
  ⟨4262121,4501697⟩,
  ⟨4261841,4501431⟩,
  ⟨4261561,4501165⟩,
  ⟨4261282,4500899⟩
]

theorem screenA135500Block01568_01600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01568 screenA135500Boundary01600 screenA135500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1568 screenA135500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01600_01632 : List CellEndpoint := [
  ⟨4261003,4500633⟩,
  ⟨4260724,4500368⟩,
  ⟨4260445,4500102⟩,
  ⟨4260166,4499837⟩,
  ⟨4259887,4499572⟩,
  ⟨4259609,4499307⟩,
  ⟨4259331,4499042⟩,
  ⟨4259052,4498777⟩,
  ⟨4258774,4498513⟩,
  ⟨4258497,4498248⟩,
  ⟨4258219,4497984⟩,
  ⟨4257941,4497720⟩,
  ⟨4257664,4497456⟩,
  ⟨4257387,4497192⟩,
  ⟨4257110,4496929⟩,
  ⟨4256833,4496665⟩,
  ⟨4256556,4496402⟩,
  ⟨4256280,4496138⟩,
  ⟨4256003,4495875⟩,
  ⟨4255727,4495613⟩,
  ⟨4255451,4495350⟩,
  ⟨4255175,4495087⟩,
  ⟨4254899,4494825⟩,
  ⟨4254623,4494562⟩,
  ⟨4254348,4494300⟩,
  ⟨4254073,4494038⟩,
  ⟨4253797,4493776⟩,
  ⟨4253522,4493515⟩,
  ⟨4253247,4493253⟩,
  ⟨4252973,4492992⟩,
  ⟨4252698,4492730⟩,
  ⟨4252424,4492469⟩
]

theorem screenA135500Block01600_01632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01600 screenA135500Boundary01632 screenA135500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1600 screenA135500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01632_01664 : List CellEndpoint := [
  ⟨4252149,4492208⟩,
  ⟨4251875,4491947⟩,
  ⟨4251601,4491687⟩,
  ⟨4251327,4491426⟩,
  ⟨4251054,4491166⟩,
  ⟨4250780,4490905⟩,
  ⟨4250507,4490645⟩,
  ⟨4250234,4490385⟩,
  ⟨4249961,4490125⟩,
  ⟨4249688,4489866⟩,
  ⟨4249415,4489606⟩,
  ⟨4249142,4489347⟩,
  ⟨4248870,4489088⟩,
  ⟨4248598,4488828⟩,
  ⟨4248325,4488570⟩,
  ⟨4248053,4488311⟩,
  ⟨4247781,4488052⟩,
  ⟨4247510,4487793⟩,
  ⟨4247238,4487535⟩,
  ⟨4246967,4487277⟩,
  ⟨4246695,4487019⟩,
  ⟨4246424,4486761⟩,
  ⟨4246153,4486503⟩,
  ⟨4245883,4486245⟩,
  ⟨4245612,4485988⟩,
  ⟨4245341,4485730⟩,
  ⟨4245071,4485473⟩,
  ⟨4244801,4485216⟩,
  ⟨4244531,4484959⟩,
  ⟨4244261,4484702⟩,
  ⟨4243991,4484446⟩,
  ⟨4243721,4484189⟩
]

theorem screenA135500Block01632_01664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01632 screenA135500Boundary01664 screenA135500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1632 screenA135500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01664_01696 : List CellEndpoint := [
  ⟨4243452,4483933⟩,
  ⟨4243182,4483676⟩,
  ⟨4242913,4483420⟩,
  ⟨4242644,4483164⟩,
  ⟨4242375,4482908⟩,
  ⟨4242106,4482653⟩,
  ⟨4241838,4482397⟩,
  ⟨4241569,4482142⟩,
  ⟨4241301,4481886⟩,
  ⟨4241033,4481631⟩,
  ⟨4240765,4481376⟩,
  ⟨4240497,4481121⟩,
  ⟨4240229,4480867⟩,
  ⟨4239961,4480612⟩,
  ⟨4239694,4480358⟩,
  ⟨4239426,4480103⟩,
  ⟨4239159,4479849⟩,
  ⟨4238892,4479595⟩,
  ⟨4238625,4479341⟩,
  ⟨4238359,4479087⟩,
  ⟨4238092,4478834⟩,
  ⟨4237825,4478580⟩,
  ⟨4237559,4478327⟩,
  ⟨4237293,4478074⟩,
  ⟨4237027,4477821⟩,
  ⟨4236761,4477568⟩,
  ⟨4236495,4477315⟩,
  ⟨4236230,4477062⟩,
  ⟨4235964,4476810⟩,
  ⟨4235699,4476557⟩,
  ⟨4235434,4476305⟩,
  ⟨4235169,4476053⟩
]

theorem screenA135500Block01664_01696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01664 screenA135500Boundary01696 screenA135500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1664 screenA135500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01696_01728 : List CellEndpoint := [
  ⟨4234904,4475801⟩,
  ⟨4234639,4475549⟩,
  ⟨4234374,4475297⟩,
  ⟨4234110,4475046⟩,
  ⟨4233845,4474794⟩,
  ⟨4233581,4474543⟩,
  ⟨4233317,4474292⟩,
  ⟨4233053,4474041⟩,
  ⟨4232789,4473790⟩,
  ⟨4232526,4473539⟩,
  ⟨4232262,4473289⟩,
  ⟨4231999,4473038⟩,
  ⟨4231736,4472788⟩,
  ⟨4231473,4472537⟩,
  ⟨4231210,4472287⟩,
  ⟨4230947,4472037⟩,
  ⟨4230684,4471787⟩,
  ⟨4230422,4471538⟩,
  ⟨4230159,4471288⟩,
  ⟨4229897,4471039⟩,
  ⟨4229635,4470789⟩,
  ⟨4229373,4470540⟩,
  ⟨4229111,4470291⟩,
  ⟨4228849,4470042⟩,
  ⟨4228588,4469794⟩,
  ⟨4228326,4469545⟩,
  ⟨4228065,4469296⟩,
  ⟨4227804,4469048⟩,
  ⟨4227543,4468800⟩,
  ⟨4227282,4468552⟩,
  ⟨4227021,4468304⟩,
  ⟨4226761,4468056⟩
]

theorem screenA135500Block01696_01728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01696 screenA135500Boundary01728 screenA135500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1696 screenA135500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01728_01760 : List CellEndpoint := [
  ⟨4226500,4467808⟩,
  ⟨4226240,4467561⟩,
  ⟨4225980,4467313⟩,
  ⟨4225719,4467066⟩,
  ⟨4225460,4466819⟩,
  ⟨4225200,4466571⟩,
  ⟨4224940,4466324⟩,
  ⟨4224681,4466078⟩,
  ⟨4224421,4465831⟩,
  ⟨4224162,4465584⟩,
  ⟨4223903,4465338⟩,
  ⟨4223644,4465092⟩,
  ⟨4223385,4464846⟩,
  ⟨4223126,4464600⟩,
  ⟨4222868,4464354⟩,
  ⟨4222609,4464108⟩,
  ⟨4222351,4463862⟩,
  ⟨4222093,4463617⟩,
  ⟨4221835,4463371⟩,
  ⟨4221577,4463126⟩,
  ⟨4221319,4462881⟩,
  ⟨4221061,4462636⟩,
  ⟨4220804,4462391⟩,
  ⟨4220546,4462146⟩,
  ⟨4220289,4461902⟩,
  ⟨4220032,4461657⟩,
  ⟨4219775,4461413⟩,
  ⟨4219518,4461168⟩,
  ⟨4219261,4460924⟩,
  ⟨4219005,4460680⟩,
  ⟨4218748,4460436⟩,
  ⟨4218492,4460193⟩
]

theorem screenA135500Block01728_01760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01728 screenA135500Boundary01760 screenA135500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1728 screenA135500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01760_01792 : List CellEndpoint := [
  ⟨4218236,4459949⟩,
  ⟨4217980,4459706⟩,
  ⟨4217724,4459462⟩,
  ⟨4217468,4459219⟩,
  ⟨4217212,4458976⟩,
  ⟨4216957,4458733⟩,
  ⟨4216701,4458490⟩,
  ⟨4216446,4458247⟩,
  ⟨4216191,4458005⟩,
  ⟨4215936,4457762⟩,
  ⟨4215681,4457520⟩,
  ⟨4215426,4457278⟩,
  ⟨4215172,4457036⟩,
  ⟨4214917,4456794⟩,
  ⟨4214663,4456552⟩,
  ⟨4214408,4456310⟩,
  ⟨4214154,4456068⟩,
  ⟨4213900,4455827⟩,
  ⟨4213646,4455586⟩,
  ⟨4213393,4455344⟩,
  ⟨4213139,4455103⟩,
  ⟨4212886,4454862⟩,
  ⟨4212632,4454621⟩,
  ⟨4212379,4454381⟩,
  ⟨4212126,4454140⟩,
  ⟨4211873,4453899⟩,
  ⟨4211620,4453659⟩,
  ⟨4211367,4453419⟩,
  ⟨4211115,4453179⟩,
  ⟨4210862,4452939⟩,
  ⟨4210610,4452699⟩,
  ⟨4210358,4452459⟩
]

theorem screenA135500Block01760_01792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01760 screenA135500Boundary01792 screenA135500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1760 screenA135500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01792_01824 : List CellEndpoint := [
  ⟨4210106,4452219⟩,
  ⟨4209854,4451980⟩,
  ⟨4209602,4451740⟩,
  ⟨4209350,4451501⟩,
  ⟨4209099,4451262⟩,
  ⟨4208847,4451023⟩,
  ⟨4208596,4450784⟩,
  ⟨4208345,4450545⟩,
  ⟨4208094,4450307⟩,
  ⟨4207843,4450068⟩,
  ⟨4207592,4449830⟩,
  ⟨4207341,4449591⟩,
  ⟨4207091,4449353⟩,
  ⟨4206840,4449115⟩,
  ⟨4206590,4448877⟩,
  ⟨4206340,4448639⟩,
  ⟨4206090,4448402⟩,
  ⟨4205840,4448164⟩,
  ⟨4205590,4447927⟩,
  ⟨4205341,4447689⟩,
  ⟨4205091,4447452⟩,
  ⟨4204842,4447215⟩,
  ⟨4204592,4446978⟩,
  ⟨4204343,4446741⟩,
  ⟨4204094,4446504⟩,
  ⟨4203845,4446268⟩,
  ⟨4203596,4446031⟩,
  ⟨4203348,4445795⟩,
  ⟨4203099,4445558⟩,
  ⟨4202851,4445322⟩,
  ⟨4202602,4445086⟩,
  ⟨4202354,4444850⟩
]

theorem screenA135500Block01792_01824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01792 screenA135500Boundary01824 screenA135500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1792 screenA135500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01824_01856 : List CellEndpoint := [
  ⟨4202106,4444614⟩,
  ⟨4201858,4444379⟩,
  ⟨4201610,4444143⟩,
  ⟨4201362,4443908⟩,
  ⟨4201115,4443672⟩,
  ⟨4200867,4443437⟩,
  ⟨4200620,4443202⟩,
  ⟨4200373,4442967⟩,
  ⟨4200126,4442732⟩,
  ⟨4199879,4442497⟩,
  ⟨4199632,4442263⟩,
  ⟨4199385,4442028⟩,
  ⟨4199139,4441794⟩,
  ⟨4198892,4441560⟩,
  ⟨4198646,4441325⟩,
  ⟨4198399,4441091⟩,
  ⟨4198153,4440857⟩,
  ⟨4197907,4440624⟩,
  ⟨4197661,4440390⟩,
  ⟨4197416,4440156⟩,
  ⟨4197170,4439923⟩,
  ⟨4196924,4439690⟩,
  ⟨4196679,4439456⟩,
  ⟨4196434,4439223⟩,
  ⟨4196189,4438990⟩,
  ⟨4195943,4438757⟩,
  ⟨4195699,4438524⟩,
  ⟨4195454,4438292⟩,
  ⟨4195209,4438059⟩,
  ⟨4194964,4437827⟩,
  ⟨4194720,4437594⟩,
  ⟨4194476,4437362⟩
]

theorem screenA135500Block01824_01856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01824 screenA135500Boundary01856 screenA135500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1824 screenA135500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01856_01888 : List CellEndpoint := [
  ⟨4194231,4437130⟩,
  ⟨4193987,4436898⟩,
  ⟨4193743,4436666⟩,
  ⟨4193500,4436435⟩,
  ⟨4193256,4436203⟩,
  ⟨4193012,4435971⟩,
  ⟨4192769,4435740⟩,
  ⟨4192525,4435509⟩,
  ⟨4192282,4435277⟩,
  ⟨4192039,4435046⟩,
  ⟨4191796,4434815⟩,
  ⟨4191553,4434585⟩,
  ⟨4191310,4434354⟩,
  ⟨4191067,4434123⟩,
  ⟨4190825,4433893⟩,
  ⟨4190582,4433662⟩,
  ⟨4190340,4433432⟩,
  ⟨4190098,4433202⟩,
  ⟨4189856,4432972⟩,
  ⟨4189614,4432742⟩,
  ⟨4189372,4432512⟩,
  ⟨4189130,4432282⟩,
  ⟨4188888,4432053⟩,
  ⟨4188647,4431823⟩,
  ⟨4188406,4431594⟩,
  ⟨4188164,4431364⟩,
  ⟨4187923,4431135⟩,
  ⟨4187682,4430906⟩,
  ⟨4187441,4430677⟩,
  ⟨4187200,4430448⟩,
  ⟨4186960,4430220⟩,
  ⟨4186719,4429991⟩
]

theorem screenA135500Block01856_01888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01856 screenA135500Boundary01888 screenA135500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1856 screenA135500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01888_01920 : List CellEndpoint := [
  ⟨4186478,4429762⟩,
  ⟨4186238,4429534⟩,
  ⟨4185998,4429306⟩,
  ⟨4185758,4429078⟩,
  ⟨4185518,4428849⟩,
  ⟨4185278,4428622⟩,
  ⟨4185038,4428394⟩,
  ⟨4184798,4428166⟩,
  ⟨4184559,4427938⟩,
  ⟨4184319,4427711⟩,
  ⟨4184080,4427483⟩,
  ⟨4183841,4427256⟩,
  ⟨4183602,4427029⟩,
  ⟨4183363,4426802⟩,
  ⟨4183124,4426575⟩,
  ⟨4182885,4426348⟩,
  ⟨4182646,4426121⟩,
  ⟨4182408,4425894⟩,
  ⟨4182169,4425668⟩,
  ⟨4181931,4425442⟩,
  ⟨4181693,4425215⟩,
  ⟨4181455,4424989⟩,
  ⟨4181217,4424763⟩,
  ⟨4180979,4424537⟩,
  ⟨4180741,4424311⟩,
  ⟨4180503,4424085⟩,
  ⟨4180266,4423859⟩,
  ⟨4180028,4423634⟩,
  ⟨4179791,4423408⟩,
  ⟨4179554,4423183⟩,
  ⟨4179317,4422958⟩,
  ⟨4179080,4422733⟩
]

theorem screenA135500Block01888_01920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01888 screenA135500Boundary01920 screenA135500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1888 screenA135500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01920_01952 : List CellEndpoint := [
  ⟨4178843,4422508⟩,
  ⟨4178606,4422283⟩,
  ⟨4178370,4422058⟩,
  ⟨4178133,4421833⟩,
  ⟨4177897,4421609⟩,
  ⟨4177660,4421384⟩,
  ⟨4177424,4421160⟩,
  ⟨4177188,4420935⟩,
  ⟨4176952,4420711⟩,
  ⟨4176716,4420487⟩,
  ⟨4176480,4420263⟩,
  ⟨4176245,4420039⟩,
  ⟨4176009,4419815⟩,
  ⟨4175774,4419592⟩,
  ⟨4175538,4419368⟩,
  ⟨4175303,4419145⟩,
  ⟨4175068,4418921⟩,
  ⟨4174833,4418698⟩,
  ⟨4174598,4418475⟩,
  ⟨4174363,4418252⟩,
  ⟨4174129,4418029⟩,
  ⟨4173894,4417806⟩,
  ⟨4173660,4417584⟩,
  ⟨4173425,4417361⟩,
  ⟨4173191,4417138⟩,
  ⟨4172957,4416916⟩,
  ⟨4172723,4416694⟩,
  ⟨4172489,4416471⟩,
  ⟨4172255,4416249⟩,
  ⟨4172022,4416027⟩,
  ⟨4171788,4415805⟩,
  ⟨4171555,4415584⟩
]

theorem screenA135500Block01920_01952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01920 screenA135500Boundary01952 screenA135500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1920 screenA135500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01952_01984 : List CellEndpoint := [
  ⟨4171321,4415362⟩,
  ⟨4171088,4415140⟩,
  ⟨4170855,4414919⟩,
  ⟨4170622,4414698⟩,
  ⟨4170389,4414476⟩,
  ⟨4170156,4414255⟩,
  ⟨4169923,4414034⟩,
  ⟨4169691,4413813⟩,
  ⟨4169458,4413592⟩,
  ⟨4169226,4413372⟩,
  ⟨4168993,4413151⟩,
  ⟨4168761,4412930⟩,
  ⟨4168529,4412710⟩,
  ⟨4168297,4412490⟩,
  ⟨4168065,4412269⟩,
  ⟨4167833,4412049⟩,
  ⟨4167602,4411829⟩,
  ⟨4167370,4411609⟩,
  ⟨4167139,4411389⟩,
  ⟨4166907,4411170⟩,
  ⟨4166676,4410950⟩,
  ⟨4166445,4410730⟩,
  ⟨4166214,4410511⟩,
  ⟨4165983,4410292⟩,
  ⟨4165752,4410072⟩,
  ⟨4165522,4409853⟩,
  ⟨4165291,4409634⟩,
  ⟨4165060,4409415⟩,
  ⟨4164830,4409197⟩,
  ⟨4164600,4408978⟩,
  ⟨4164370,4408759⟩,
  ⟨4164140,4408541⟩
]

theorem screenA135500Block01952_01984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01952 screenA135500Boundary01984 screenA135500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1952 screenA135500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01984_02016 : List CellEndpoint := [
  ⟨4163910,4408322⟩,
  ⟨4163680,4408104⟩,
  ⟨4163450,4407886⟩,
  ⟨4163220,4407668⟩,
  ⟨4162991,4407450⟩,
  ⟨4162761,4407232⟩,
  ⟨4162532,4407014⟩,
  ⟨4162303,4406796⟩,
  ⟨4162073,4406579⟩,
  ⟨4161844,4406361⟩,
  ⟨4161616,4406144⟩,
  ⟨4161387,4405926⟩,
  ⟨4161158,4405709⟩,
  ⟨4160929,4405492⟩,
  ⟨4160701,4405275⟩,
  ⟨4160472,4405058⟩,
  ⟨4160244,4404841⟩,
  ⟨4160016,4404624⟩,
  ⟨4159788,4404408⟩,
  ⟨4159560,4404191⟩,
  ⟨4159332,4403975⟩,
  ⟨4159104,4403758⟩,
  ⟨4158876,4403542⟩,
  ⟨4158649,4403326⟩,
  ⟨4158421,4403110⟩,
  ⟨4158194,4402894⟩,
  ⟨4157966,4402678⟩,
  ⟨4157739,4402462⟩,
  ⟨4157512,4402247⟩,
  ⟨4157285,4402031⟩,
  ⟨4157058,4401816⟩,
  ⟨4156831,4401600⟩
]

theorem screenA135500Block01984_02016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01984 screenA135500Boundary02016 screenA135500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1984 screenA135500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02016_02048 : List CellEndpoint := [
  ⟨4156605,4401385⟩,
  ⟨4156378,4401170⟩,
  ⟨4156152,4400955⟩,
  ⟨4155925,4400740⟩,
  ⟨4155699,4400525⟩,
  ⟨4155473,4400310⟩,
  ⟨4155247,4400096⟩,
  ⟨4155021,4399881⟩,
  ⟨4154795,4399666⟩,
  ⟨4154569,4399452⟩,
  ⟨4154343,4399238⟩,
  ⟨4154118,4399024⟩,
  ⟨4153892,4398809⟩,
  ⟨4153667,4398595⟩,
  ⟨4153442,4398382⟩,
  ⟨4153217,4398168⟩,
  ⟨4152991,4397954⟩,
  ⟨4152766,4397740⟩,
  ⟨4152542,4397527⟩,
  ⟨4152317,4397313⟩,
  ⟨4152092,4397100⟩,
  ⟨4151868,4396887⟩,
  ⟨4151643,4396674⟩,
  ⟨4151419,4396461⟩,
  ⟨4151194,4396248⟩,
  ⟨4150970,4396035⟩,
  ⟨4150746,4395822⟩,
  ⟨4150522,4395609⟩,
  ⟨4150298,4395397⟩,
  ⟨4150074,4395184⟩,
  ⟨4149851,4394972⟩,
  ⟨4149627,4394760⟩
]

theorem screenA135500Block02016_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02016 screenA135500Boundary02048 screenA135500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2016 screenA135500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01536_01600 : List CellEndpoint := screenA135500Rows01536_01568++screenA135500Rows01568_01600
theorem screenA135500Block01536_01600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01536 screenA135500Boundary01600 screenA135500Rows01536_01600 :=
  screenA135500Block01536_01568.append screenA135500Block01568_01600

def screenA135500Rows01600_01664 : List CellEndpoint := screenA135500Rows01600_01632++screenA135500Rows01632_01664
theorem screenA135500Block01600_01664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01600 screenA135500Boundary01664 screenA135500Rows01600_01664 :=
  screenA135500Block01600_01632.append screenA135500Block01632_01664

def screenA135500Rows01536_01664 : List CellEndpoint := screenA135500Rows01536_01600++screenA135500Rows01600_01664
theorem screenA135500Block01536_01664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01536 screenA135500Boundary01664 screenA135500Rows01536_01664 :=
  screenA135500Block01536_01600.append screenA135500Block01600_01664

def screenA135500Rows01664_01728 : List CellEndpoint := screenA135500Rows01664_01696++screenA135500Rows01696_01728
theorem screenA135500Block01664_01728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01664 screenA135500Boundary01728 screenA135500Rows01664_01728 :=
  screenA135500Block01664_01696.append screenA135500Block01696_01728

def screenA135500Rows01728_01792 : List CellEndpoint := screenA135500Rows01728_01760++screenA135500Rows01760_01792
theorem screenA135500Block01728_01792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01728 screenA135500Boundary01792 screenA135500Rows01728_01792 :=
  screenA135500Block01728_01760.append screenA135500Block01760_01792

def screenA135500Rows01664_01792 : List CellEndpoint := screenA135500Rows01664_01728++screenA135500Rows01728_01792
theorem screenA135500Block01664_01792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01664 screenA135500Boundary01792 screenA135500Rows01664_01792 :=
  screenA135500Block01664_01728.append screenA135500Block01728_01792

def screenA135500Rows01536_01792 : List CellEndpoint := screenA135500Rows01536_01664++screenA135500Rows01664_01792
theorem screenA135500Block01536_01792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01536 screenA135500Boundary01792 screenA135500Rows01536_01792 :=
  screenA135500Block01536_01664.append screenA135500Block01664_01792

def screenA135500Rows01792_01856 : List CellEndpoint := screenA135500Rows01792_01824++screenA135500Rows01824_01856
theorem screenA135500Block01792_01856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01792 screenA135500Boundary01856 screenA135500Rows01792_01856 :=
  screenA135500Block01792_01824.append screenA135500Block01824_01856

def screenA135500Rows01856_01920 : List CellEndpoint := screenA135500Rows01856_01888++screenA135500Rows01888_01920
theorem screenA135500Block01856_01920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01856 screenA135500Boundary01920 screenA135500Rows01856_01920 :=
  screenA135500Block01856_01888.append screenA135500Block01888_01920

def screenA135500Rows01792_01920 : List CellEndpoint := screenA135500Rows01792_01856++screenA135500Rows01856_01920
theorem screenA135500Block01792_01920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01792 screenA135500Boundary01920 screenA135500Rows01792_01920 :=
  screenA135500Block01792_01856.append screenA135500Block01856_01920

def screenA135500Rows01920_01984 : List CellEndpoint := screenA135500Rows01920_01952++screenA135500Rows01952_01984
theorem screenA135500Block01920_01984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01920 screenA135500Boundary01984 screenA135500Rows01920_01984 :=
  screenA135500Block01920_01952.append screenA135500Block01952_01984

def screenA135500Rows01984_02048 : List CellEndpoint := screenA135500Rows01984_02016++screenA135500Rows02016_02048
theorem screenA135500Block01984_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01984 screenA135500Boundary02048 screenA135500Rows01984_02048 :=
  screenA135500Block01984_02016.append screenA135500Block02016_02048

def screenA135500Rows01920_02048 : List CellEndpoint := screenA135500Rows01920_01984++screenA135500Rows01984_02048
theorem screenA135500Block01920_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01920 screenA135500Boundary02048 screenA135500Rows01920_02048 :=
  screenA135500Block01920_01984.append screenA135500Block01984_02048

def screenA135500Rows01792_02048 : List CellEndpoint := screenA135500Rows01792_01920++screenA135500Rows01920_02048
theorem screenA135500Block01792_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01792 screenA135500Boundary02048 screenA135500Rows01792_02048 :=
  screenA135500Block01792_01920.append screenA135500Block01920_02048

def screenA135500Rows01536_02048 : List CellEndpoint := screenA135500Rows01536_01792++screenA135500Rows01792_02048
theorem screenA135500Block01536_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01536 screenA135500Boundary02048 screenA135500Rows01536_02048 :=
  screenA135500Block01536_01792.append screenA135500Block01792_02048

end V8.RealModel.ScreenGrid
