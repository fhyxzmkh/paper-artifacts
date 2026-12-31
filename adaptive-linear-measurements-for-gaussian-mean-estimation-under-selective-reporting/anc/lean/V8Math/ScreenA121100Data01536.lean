import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows01536_01568 : List CellEndpoint := [
  ⟨4253730,4493727⟩,
  ⟨4253439,4493450⟩,
  ⟨4253148,4493173⟩,
  ⟨4252857,4492897⟩,
  ⟨4252566,4492620⟩,
  ⟨4252276,4492344⟩,
  ⟨4251985,4492067⟩,
  ⟨4251695,4491791⟩,
  ⟨4251405,4491515⟩,
  ⟨4251115,4491240⟩,
  ⟨4250826,4490964⟩,
  ⟨4250536,4490689⟩,
  ⟨4250247,4490413⟩,
  ⟨4249958,4490138⟩,
  ⟨4249669,4489863⟩,
  ⟨4249380,4489589⟩,
  ⟨4249092,4489314⟩,
  ⟨4248803,4489039⟩,
  ⟨4248515,4488765⟩,
  ⟨4248227,4488491⟩,
  ⟨4247939,4488217⟩,
  ⟨4247651,4487943⟩,
  ⟨4247364,4487670⟩,
  ⟨4247076,4487396⟩,
  ⟨4246789,4487123⟩,
  ⟨4246502,4486850⟩,
  ⟨4246215,4486577⟩,
  ⟨4245928,4486304⟩,
  ⟨4245642,4486031⟩,
  ⟨4245355,4485759⟩,
  ⟨4245069,4485486⟩,
  ⟨4244783,4485214⟩
]

theorem screenA121100Block01536_01568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01536 screenA121100Boundary01568 screenA121100Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1536 screenA121100Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01568_01600 : List CellEndpoint := [
  ⟨4244497,4484942⟩,
  ⟨4244211,4484670⟩,
  ⟨4243925,4484398⟩,
  ⟨4243640,4484127⟩,
  ⟨4243355,4483855⟩,
  ⟨4243070,4483584⟩,
  ⟨4242785,4483313⟩,
  ⟨4242500,4483042⟩,
  ⟨4242215,4482771⟩,
  ⟨4241931,4482501⟩,
  ⟨4241646,4482230⟩,
  ⟨4241362,4481960⟩,
  ⟨4241078,4481690⟩,
  ⟨4240794,4481420⟩,
  ⟨4240511,4481150⟩,
  ⟨4240227,4480880⟩,
  ⟨4239944,4480611⟩,
  ⟨4239661,4480341⟩,
  ⟨4239378,4480072⟩,
  ⟨4239095,4479803⟩,
  ⟨4238812,4479534⟩,
  ⟨4238530,4479265⟩,
  ⟨4238247,4478997⟩,
  ⟨4237965,4478728⟩,
  ⟨4237683,4478460⟩,
  ⟨4237401,4478192⟩,
  ⟨4237120,4477924⟩,
  ⟨4236838,4477656⟩,
  ⟨4236557,4477388⟩,
  ⟨4236275,4477121⟩,
  ⟨4235994,4476853⟩,
  ⟨4235713,4476586⟩
]

theorem screenA121100Block01568_01600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01568 screenA121100Boundary01600 screenA121100Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1568 screenA121100Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01600_01632 : List CellEndpoint := [
  ⟨4235433,4476319⟩,
  ⟨4235152,4476052⟩,
  ⟨4234872,4475785⟩,
  ⟨4234591,4475519⟩,
  ⟨4234311,4475252⟩,
  ⟨4234031,4474986⟩,
  ⟨4233751,4474720⟩,
  ⟨4233472,4474454⟩,
  ⟨4233192,4474188⟩,
  ⟨4232913,4473922⟩,
  ⟨4232634,4473656⟩,
  ⟨4232355,4473391⟩,
  ⟨4232076,4473126⟩,
  ⟨4231797,4472861⟩,
  ⟨4231518,4472596⟩,
  ⟨4231240,4472331⟩,
  ⟨4230962,4472066⟩,
  ⟨4230684,4471802⟩,
  ⟨4230406,4471537⟩,
  ⟨4230128,4471273⟩,
  ⟨4229850,4471009⟩,
  ⟨4229573,4470745⟩,
  ⟨4229295,4470481⟩,
  ⟨4229018,4470218⟩,
  ⟨4228741,4469954⟩,
  ⟨4228464,4469691⟩,
  ⟨4228188,4469428⟩,
  ⟨4227911,4469165⟩,
  ⟨4227635,4468902⟩,
  ⟨4227358,4468639⟩,
  ⟨4227082,4468376⟩,
  ⟨4226806,4468114⟩
]

theorem screenA121100Block01600_01632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01600 screenA121100Boundary01632 screenA121100Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1600 screenA121100Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01632_01664 : List CellEndpoint := [
  ⟨4226531,4467852⟩,
  ⟨4226255,4467590⟩,
  ⟨4225979,4467327⟩,
  ⟨4225704,4467066⟩,
  ⟨4225429,4466804⟩,
  ⟨4225154,4466542⟩,
  ⟨4224879,4466281⟩,
  ⟨4224604,4466020⟩,
  ⟨4224330,4465759⟩,
  ⟨4224055,4465498⟩,
  ⟨4223781,4465237⟩,
  ⟨4223507,4464976⟩,
  ⟨4223233,4464715⟩,
  ⟨4222959,4464455⟩,
  ⟨4222685,4464195⟩,
  ⟨4222412,4463935⟩,
  ⟨4222138,4463675⟩,
  ⟨4221865,4463415⟩,
  ⟨4221592,4463155⟩,
  ⟨4221319,4462896⟩,
  ⟨4221046,4462636⟩,
  ⟨4220774,4462377⟩,
  ⟨4220501,4462118⟩,
  ⟨4220229,4461859⟩,
  ⟨4219957,4461600⟩,
  ⟨4219685,4461341⟩,
  ⟨4219413,4461083⟩,
  ⟨4219141,4460824⟩,
  ⟨4218870,4460566⟩,
  ⟨4218598,4460308⟩,
  ⟨4218327,4460050⟩,
  ⟨4218056,4459792⟩
]

theorem screenA121100Block01632_01664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01632 screenA121100Boundary01664 screenA121100Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1632 screenA121100Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01664_01696 : List CellEndpoint := [
  ⟨4217785,4459535⟩,
  ⟨4217514,4459277⟩,
  ⟨4217243,4459020⟩,
  ⟨4216973,4458762⟩,
  ⟨4216702,4458505⟩,
  ⟨4216432,4458248⟩,
  ⟨4216162,4457991⟩,
  ⟨4215892,4457735⟩,
  ⟨4215622,4457478⟩,
  ⟨4215352,4457222⟩,
  ⟨4215083,4456965⟩,
  ⟨4214813,4456709⟩,
  ⟨4214544,4456453⟩,
  ⟨4214275,4456197⟩,
  ⟨4214006,4455942⟩,
  ⟨4213737,4455686⟩,
  ⟨4213469,4455431⟩,
  ⟨4213200,4455175⟩,
  ⟨4212932,4454920⟩,
  ⟨4212663,4454665⟩,
  ⟨4212395,4454410⟩,
  ⟨4212127,4454155⟩,
  ⟨4211859,4453901⟩,
  ⟨4211592,4453646⟩,
  ⟨4211324,4453392⟩,
  ⟨4211057,4453138⟩,
  ⟨4210790,4452884⟩,
  ⟨4210523,4452630⟩,
  ⟨4210256,4452376⟩,
  ⟨4209989,4452122⟩,
  ⟨4209722,4451869⟩,
  ⟨4209456,4451615⟩
]

theorem screenA121100Block01664_01696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01664 screenA121100Boundary01696 screenA121100Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1664 screenA121100Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01696_01728 : List CellEndpoint := [
  ⟨4209189,4451362⟩,
  ⟨4208923,4451109⟩,
  ⟨4208657,4450856⟩,
  ⟨4208391,4450603⟩,
  ⟨4208125,4450350⟩,
  ⟨4207859,4450098⟩,
  ⟨4207594,4449845⟩,
  ⟨4207329,4449593⟩,
  ⟨4207063,4449341⟩,
  ⟨4206798,4449089⟩,
  ⟨4206533,4448837⟩,
  ⟨4206268,4448585⟩,
  ⟨4206004,4448333⟩,
  ⟨4205739,4448082⟩,
  ⟨4205475,4447831⟩,
  ⟨4205210,4447579⟩,
  ⟨4204946,4447328⟩,
  ⟨4204682,4447077⟩,
  ⟨4204418,4446827⟩,
  ⟨4204155,4446576⟩,
  ⟨4203891,4446325⟩,
  ⟨4203628,4446075⟩,
  ⟨4203364,4445825⟩,
  ⟨4203101,4445574⟩,
  ⟨4202838,4445324⟩,
  ⟨4202575,4445074⟩,
  ⟨4202312,4444825⟩,
  ⟨4202050,4444575⟩,
  ⟨4201787,4444326⟩,
  ⟨4201525,4444076⟩,
  ⟨4201263,4443827⟩,
  ⟨4201001,4443578⟩
]

theorem screenA121100Block01696_01728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01696 screenA121100Boundary01728 screenA121100Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1696 screenA121100Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01728_01760 : List CellEndpoint := [
  ⟨4200739,4443329⟩,
  ⟨4200477,4443080⟩,
  ⟨4200215,4442831⟩,
  ⟨4199954,4442583⟩,
  ⟨4199692,4442334⟩,
  ⟨4199431,4442086⟩,
  ⟨4199170,4441838⟩,
  ⟨4198909,4441590⟩,
  ⟨4198648,4441342⟩,
  ⟨4198388,4441094⟩,
  ⟨4198127,4440846⟩,
  ⟨4197867,4440599⟩,
  ⟨4197606,4440351⟩,
  ⟨4197346,4440104⟩,
  ⟨4197086,4439857⟩,
  ⟨4196826,4439610⟩,
  ⟨4196566,4439363⟩,
  ⟨4196307,4439116⟩,
  ⟨4196047,4438870⟩,
  ⟨4195788,4438623⟩,
  ⟨4195529,4438377⟩,
  ⟨4195270,4438130⟩,
  ⟨4195011,4437884⟩,
  ⟨4194752,4437638⟩,
  ⟨4194493,4437392⟩,
  ⟨4194235,4437147⟩,
  ⟨4193976,4436901⟩,
  ⟨4193718,4436656⟩,
  ⟨4193460,4436410⟩,
  ⟨4193202,4436165⟩,
  ⟨4192944,4435920⟩,
  ⟨4192686,4435675⟩
]

theorem screenA121100Block01728_01760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01728 screenA121100Boundary01760 screenA121100Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1728 screenA121100Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01760_01792 : List CellEndpoint := [
  ⟨4192428,4435430⟩,
  ⟨4192171,4435185⟩,
  ⟨4191913,4434941⟩,
  ⟨4191656,4434696⟩,
  ⟨4191399,4434452⟩,
  ⟨4191142,4434208⟩,
  ⟨4190885,4433964⟩,
  ⟨4190629,4433720⟩,
  ⟨4190372,4433476⟩,
  ⟨4190115,4433232⟩,
  ⟨4189859,4432989⟩,
  ⟨4189603,4432745⟩,
  ⟨4189347,4432502⟩,
  ⟨4189091,4432258⟩,
  ⟨4188835,4432015⟩,
  ⟨4188580,4431772⟩,
  ⟨4188324,4431530⟩,
  ⟨4188069,4431287⟩,
  ⟨4187813,4431044⟩,
  ⟨4187558,4430802⟩,
  ⟨4187303,4430559⟩,
  ⟨4187048,4430317⟩,
  ⟨4186793,4430075⟩,
  ⟨4186539,4429833⟩,
  ⟨4186284,4429591⟩,
  ⟨4186030,4429350⟩,
  ⟨4185776,4429108⟩,
  ⟨4185522,4428867⟩,
  ⟨4185268,4428625⟩,
  ⟨4185014,4428384⟩,
  ⟨4184760,4428143⟩,
  ⟨4184506,4427902⟩
]

theorem screenA121100Block01760_01792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01760 screenA121100Boundary01792 screenA121100Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1760 screenA121100Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01792_01824 : List CellEndpoint := [
  ⟨4184253,4427661⟩,
  ⟨4183999,4427420⟩,
  ⟨4183746,4427180⟩,
  ⟨4183493,4426939⟩,
  ⟨4183240,4426699⟩,
  ⟨4182987,4426459⟩,
  ⟨4182735,4426218⟩,
  ⟨4182482,4425978⟩,
  ⟨4182230,4425739⟩,
  ⟨4181977,4425499⟩,
  ⟨4181725,4425259⟩,
  ⟨4181473,4425020⟩,
  ⟨4181221,4424780⟩,
  ⟨4180969,4424541⟩,
  ⟨4180717,4424302⟩,
  ⟨4180466,4424063⟩,
  ⟨4180214,4423824⟩,
  ⟨4179963,4423585⟩,
  ⟨4179712,4423346⟩,
  ⟨4179461,4423108⟩,
  ⟨4179210,4422869⟩,
  ⟨4178959,4422631⟩,
  ⟨4178708,4422393⟩,
  ⟨4178458,4422155⟩,
  ⟨4178207,4421917⟩,
  ⟨4177957,4421679⟩,
  ⟨4177707,4421441⟩,
  ⟨4177456,4421204⟩,
  ⟨4177206,4420966⟩,
  ⟨4176957,4420729⟩,
  ⟨4176707,4420491⟩,
  ⟨4176457,4420254⟩
]

theorem screenA121100Block01792_01824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01792 screenA121100Boundary01824 screenA121100Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1792 screenA121100Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01824_01856 : List CellEndpoint := [
  ⟨4176208,4420017⟩,
  ⟨4175958,4419780⟩,
  ⟨4175709,4419544⟩,
  ⟨4175460,4419307⟩,
  ⟨4175211,4419070⟩,
  ⟨4174962,4418834⟩,
  ⟨4174714,4418598⟩,
  ⟨4174465,4418362⟩,
  ⟨4174216,4418125⟩,
  ⟨4173968,4417890⟩,
  ⟨4173720,4417654⟩,
  ⟨4173472,4417418⟩,
  ⟨4173224,4417182⟩,
  ⟨4172976,4416947⟩,
  ⟨4172728,4416712⟩,
  ⟨4172480,4416476⟩,
  ⟨4172233,4416241⟩,
  ⟨4171985,4416006⟩,
  ⟨4171738,4415771⟩,
  ⟨4171491,4415536⟩,
  ⟨4171244,4415302⟩,
  ⟨4170997,4415067⟩,
  ⟨4170750,4414833⟩,
  ⟨4170504,4414598⟩,
  ⟨4170257,4414364⟩,
  ⟨4170011,4414130⟩,
  ⟨4169764,4413896⟩,
  ⟨4169518,4413662⟩,
  ⟨4169272,4413429⟩,
  ⟨4169026,4413195⟩,
  ⟨4168780,4412961⟩,
  ⟨4168535,4412728⟩
]

theorem screenA121100Block01824_01856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01824 screenA121100Boundary01856 screenA121100Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1824 screenA121100Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01856_01888 : List CellEndpoint := [
  ⟨4168289,4412495⟩,
  ⟨4168043,4412262⟩,
  ⟨4167798,4412029⟩,
  ⟨4167553,4411796⟩,
  ⟨4167308,4411563⟩,
  ⟨4167063,4411330⟩,
  ⟨4166818,4411097⟩,
  ⟨4166573,4410865⟩,
  ⟨4166328,4410633⟩,
  ⟨4166084,4410400⟩,
  ⟨4165839,4410168⟩,
  ⟨4165595,4409936⟩,
  ⟨4165351,4409704⟩,
  ⟨4165107,4409472⟩,
  ⟨4164863,4409241⟩,
  ⟨4164619,4409009⟩,
  ⟨4164375,4408778⟩,
  ⟨4164132,4408546⟩,
  ⟨4163888,4408315⟩,
  ⟨4163645,4408084⟩,
  ⟨4163402,4407853⟩,
  ⟨4163159,4407622⟩,
  ⟨4162916,4407391⟩,
  ⟨4162673,4407160⟩,
  ⟨4162430,4406930⟩,
  ⟨4162187,4406699⟩,
  ⟨4161945,4406469⟩,
  ⟨4161702,4406239⟩,
  ⟨4161460,4406009⟩,
  ⟨4161218,4405779⟩,
  ⟨4160976,4405549⟩,
  ⟨4160734,4405319⟩
]

theorem screenA121100Block01856_01888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01856 screenA121100Boundary01888 screenA121100Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1856 screenA121100Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01888_01920 : List CellEndpoint := [
  ⟨4160492,4405089⟩,
  ⟨4160250,4404860⟩,
  ⟨4160009,4404630⟩,
  ⟨4159767,4404401⟩,
  ⟨4159526,4404172⟩,
  ⟨4159284,4403943⟩,
  ⟨4159043,4403713⟩,
  ⟨4158802,4403485⟩,
  ⟨4158561,4403256⟩,
  ⟨4158320,4403027⟩,
  ⟨4158080,4402798⟩,
  ⟨4157839,4402570⟩,
  ⟨4157599,4402342⟩,
  ⟨4157358,4402113⟩,
  ⟨4157118,4401885⟩,
  ⟨4156878,4401657⟩,
  ⟨4156638,4401429⟩,
  ⟨4156398,4401201⟩,
  ⟨4156158,4400974⟩,
  ⟨4155919,4400746⟩,
  ⟨4155679,4400519⟩,
  ⟨4155440,4400291⟩,
  ⟨4155200,4400064⟩,
  ⟨4154961,4399837⟩,
  ⟨4154722,4399610⟩,
  ⟨4154483,4399383⟩,
  ⟨4154244,4399156⟩,
  ⟨4154005,4398929⟩,
  ⟨4153767,4398703⟩,
  ⟨4153528,4398476⟩,
  ⟨4153290,4398250⟩,
  ⟨4153051,4398023⟩
]

theorem screenA121100Block01888_01920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01888 screenA121100Boundary01920 screenA121100Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1888 screenA121100Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01920_01952 : List CellEndpoint := [
  ⟨4152813,4397797⟩,
  ⟨4152575,4397571⟩,
  ⟨4152337,4397345⟩,
  ⟨4152099,4397119⟩,
  ⟨4151861,4396893⟩,
  ⟨4151624,4396668⟩,
  ⟨4151386,4396442⟩,
  ⟨4151149,4396217⟩,
  ⟨4150911,4395991⟩,
  ⟨4150674,4395766⟩,
  ⟨4150437,4395541⟩,
  ⟨4150200,4395316⟩,
  ⟨4149963,4395091⟩,
  ⟨4149726,4394866⟩,
  ⟨4149490,4394642⟩,
  ⟨4149253,4394417⟩,
  ⟨4149017,4394192⟩,
  ⟨4148780,4393968⟩,
  ⟨4148544,4393744⟩,
  ⟨4148308,4393520⟩,
  ⟨4148072,4393295⟩,
  ⟨4147836,4393072⟩,
  ⟨4147600,4392848⟩,
  ⟨4147365,4392624⟩,
  ⟨4147129,4392400⟩,
  ⟨4146894,4392177⟩,
  ⟨4146658,4391953⟩,
  ⟨4146423,4391730⟩,
  ⟨4146188,4391507⟩,
  ⟨4145953,4391284⟩,
  ⟨4145718,4391060⟩,
  ⟨4145483,4390838⟩
]

theorem screenA121100Block01920_01952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01920 screenA121100Boundary01952 screenA121100Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1920 screenA121100Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01952_01984 : List CellEndpoint := [
  ⟨4145248,4390615⟩,
  ⟨4145014,4390392⟩,
  ⟨4144779,4390169⟩,
  ⟨4144545,4389947⟩,
  ⟨4144311,4389724⟩,
  ⟨4144076,4389502⟩,
  ⟨4143842,4389280⟩,
  ⟨4143608,4389058⟩,
  ⟨4143375,4388836⟩,
  ⟨4143141,4388614⟩,
  ⟨4142907,4388392⟩,
  ⟨4142674,4388170⟩,
  ⟨4142440,4387949⟩,
  ⟨4142207,4387727⟩,
  ⟨4141974,4387506⟩,
  ⟨4141741,4387285⟩,
  ⟨4141508,4387064⟩,
  ⟨4141275,4386842⟩,
  ⟨4141042,4386622⟩,
  ⟨4140809,4386401⟩,
  ⟨4140577,4386180⟩,
  ⟨4140344,4385959⟩,
  ⟨4140112,4385739⟩,
  ⟨4139880,4385518⟩,
  ⟨4139648,4385298⟩,
  ⟨4139416,4385078⟩,
  ⟨4139184,4384857⟩,
  ⟨4138952,4384637⟩,
  ⟨4138720,4384417⟩,
  ⟨4138489,4384198⟩,
  ⟨4138257,4383978⟩,
  ⟨4138026,4383758⟩
]

theorem screenA121100Block01952_01984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01952 screenA121100Boundary01984 screenA121100Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1952 screenA121100Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01984_02016 : List CellEndpoint := [
  ⟨4137794,4383539⟩,
  ⟨4137563,4383319⟩,
  ⟨4137332,4383100⟩,
  ⟨4137101,4382881⟩,
  ⟨4136870,4382661⟩,
  ⟨4136639,4382442⟩,
  ⟨4136409,4382223⟩,
  ⟨4136178,4382005⟩,
  ⟨4135948,4381786⟩,
  ⟨4135717,4381567⟩,
  ⟨4135487,4381349⟩,
  ⟨4135257,4381130⟩,
  ⟨4135027,4380912⟩,
  ⟨4134797,4380693⟩,
  ⟨4134567,4380475⟩,
  ⟨4134337,4380257⟩,
  ⟨4134108,4380039⟩,
  ⟨4133878,4379821⟩,
  ⟨4133649,4379604⟩,
  ⟨4133420,4379386⟩,
  ⟨4133190,4379168⟩,
  ⟨4132961,4378951⟩,
  ⟨4132732,4378734⟩,
  ⟨4132503,4378516⟩,
  ⟨4132274,4378299⟩,
  ⟨4132046,4378082⟩,
  ⟨4131817,4377865⟩,
  ⟨4131589,4377648⟩,
  ⟨4131360,4377432⟩,
  ⟨4131132,4377215⟩,
  ⟨4130904,4376998⟩,
  ⟨4130676,4376782⟩
]

theorem screenA121100Block01984_02016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01984 screenA121100Boundary02016 screenA121100Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1984 screenA121100Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02016_02048 : List CellEndpoint := [
  ⟨4130448,4376565⟩,
  ⟨4130220,4376349⟩,
  ⟨4129992,4376133⟩,
  ⟨4129764,4375917⟩,
  ⟨4129537,4375701⟩,
  ⟨4129309,4375485⟩,
  ⟨4129082,4375269⟩,
  ⟨4128855,4375053⟩,
  ⟨4128627,4374838⟩,
  ⟨4128400,4374622⟩,
  ⟨4128173,4374407⟩,
  ⟨4127946,4374192⟩,
  ⟨4127720,4373976⟩,
  ⟨4127493,4373761⟩,
  ⟨4127266,4373546⟩,
  ⟨4127040,4373331⟩,
  ⟨4126814,4373116⟩,
  ⟨4126587,4372902⟩,
  ⟨4126361,4372687⟩,
  ⟨4126135,4372473⟩,
  ⟨4125909,4372258⟩,
  ⟨4125683,4372044⟩,
  ⟨4125457,4371829⟩,
  ⟨4125232,4371615⟩,
  ⟨4125006,4371401⟩,
  ⟨4124781,4371187⟩,
  ⟨4124555,4370973⟩,
  ⟨4124330,4370760⟩,
  ⟨4124105,4370546⟩,
  ⟨4123880,4370332⟩,
  ⟨4123655,4370119⟩,
  ⟨4123430,4369905⟩
]

theorem screenA121100Block02016_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02016 screenA121100Boundary02048 screenA121100Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2016 screenA121100Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01536_01600 : List CellEndpoint := screenA121100Rows01536_01568++screenA121100Rows01568_01600
theorem screenA121100Block01536_01600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01536 screenA121100Boundary01600 screenA121100Rows01536_01600 :=
  screenA121100Block01536_01568.append screenA121100Block01568_01600

def screenA121100Rows01600_01664 : List CellEndpoint := screenA121100Rows01600_01632++screenA121100Rows01632_01664
theorem screenA121100Block01600_01664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01600 screenA121100Boundary01664 screenA121100Rows01600_01664 :=
  screenA121100Block01600_01632.append screenA121100Block01632_01664

def screenA121100Rows01536_01664 : List CellEndpoint := screenA121100Rows01536_01600++screenA121100Rows01600_01664
theorem screenA121100Block01536_01664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01536 screenA121100Boundary01664 screenA121100Rows01536_01664 :=
  screenA121100Block01536_01600.append screenA121100Block01600_01664

def screenA121100Rows01664_01728 : List CellEndpoint := screenA121100Rows01664_01696++screenA121100Rows01696_01728
theorem screenA121100Block01664_01728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01664 screenA121100Boundary01728 screenA121100Rows01664_01728 :=
  screenA121100Block01664_01696.append screenA121100Block01696_01728

def screenA121100Rows01728_01792 : List CellEndpoint := screenA121100Rows01728_01760++screenA121100Rows01760_01792
theorem screenA121100Block01728_01792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01728 screenA121100Boundary01792 screenA121100Rows01728_01792 :=
  screenA121100Block01728_01760.append screenA121100Block01760_01792

def screenA121100Rows01664_01792 : List CellEndpoint := screenA121100Rows01664_01728++screenA121100Rows01728_01792
theorem screenA121100Block01664_01792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01664 screenA121100Boundary01792 screenA121100Rows01664_01792 :=
  screenA121100Block01664_01728.append screenA121100Block01728_01792

def screenA121100Rows01536_01792 : List CellEndpoint := screenA121100Rows01536_01664++screenA121100Rows01664_01792
theorem screenA121100Block01536_01792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01536 screenA121100Boundary01792 screenA121100Rows01536_01792 :=
  screenA121100Block01536_01664.append screenA121100Block01664_01792

def screenA121100Rows01792_01856 : List CellEndpoint := screenA121100Rows01792_01824++screenA121100Rows01824_01856
theorem screenA121100Block01792_01856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01792 screenA121100Boundary01856 screenA121100Rows01792_01856 :=
  screenA121100Block01792_01824.append screenA121100Block01824_01856

def screenA121100Rows01856_01920 : List CellEndpoint := screenA121100Rows01856_01888++screenA121100Rows01888_01920
theorem screenA121100Block01856_01920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01856 screenA121100Boundary01920 screenA121100Rows01856_01920 :=
  screenA121100Block01856_01888.append screenA121100Block01888_01920

def screenA121100Rows01792_01920 : List CellEndpoint := screenA121100Rows01792_01856++screenA121100Rows01856_01920
theorem screenA121100Block01792_01920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01792 screenA121100Boundary01920 screenA121100Rows01792_01920 :=
  screenA121100Block01792_01856.append screenA121100Block01856_01920

def screenA121100Rows01920_01984 : List CellEndpoint := screenA121100Rows01920_01952++screenA121100Rows01952_01984
theorem screenA121100Block01920_01984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01920 screenA121100Boundary01984 screenA121100Rows01920_01984 :=
  screenA121100Block01920_01952.append screenA121100Block01952_01984

def screenA121100Rows01984_02048 : List CellEndpoint := screenA121100Rows01984_02016++screenA121100Rows02016_02048
theorem screenA121100Block01984_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01984 screenA121100Boundary02048 screenA121100Rows01984_02048 :=
  screenA121100Block01984_02016.append screenA121100Block02016_02048

def screenA121100Rows01920_02048 : List CellEndpoint := screenA121100Rows01920_01984++screenA121100Rows01984_02048
theorem screenA121100Block01920_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01920 screenA121100Boundary02048 screenA121100Rows01920_02048 :=
  screenA121100Block01920_01984.append screenA121100Block01984_02048

def screenA121100Rows01792_02048 : List CellEndpoint := screenA121100Rows01792_01920++screenA121100Rows01920_02048
theorem screenA121100Block01792_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01792 screenA121100Boundary02048 screenA121100Rows01792_02048 :=
  screenA121100Block01792_01920.append screenA121100Block01920_02048

def screenA121100Rows01536_02048 : List CellEndpoint := screenA121100Rows01536_01792++screenA121100Rows01792_02048
theorem screenA121100Block01536_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01536 screenA121100Boundary02048 screenA121100Rows01536_02048 :=
  screenA121100Block01536_01792.append screenA121100Block01792_02048

end V8.RealModel.ScreenGrid
