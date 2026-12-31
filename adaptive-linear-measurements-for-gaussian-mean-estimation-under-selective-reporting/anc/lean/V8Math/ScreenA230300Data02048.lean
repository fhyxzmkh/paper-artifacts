import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows02048_02080 : List CellEndpoint := [
  ⟨4275141,4514024⟩,
  ⟨4274923,4513817⟩,
  ⟨4274706,4513611⟩,
  ⟨4274489,4513404⟩,
  ⟨4274272,4513197⟩,
  ⟨4274055,4512991⟩,
  ⟨4273838,4512784⟩,
  ⟨4273621,4512578⟩,
  ⟨4273404,4512371⟩,
  ⟨4273187,4512165⟩,
  ⟨4272971,4511959⟩,
  ⟨4272754,4511753⟩,
  ⟨4272538,4511547⟩,
  ⟨4272322,4511341⟩,
  ⟨4272106,4511135⟩,
  ⟨4271890,4510930⟩,
  ⟨4271674,4510724⟩,
  ⟨4271458,4510519⟩,
  ⟨4271242,4510313⟩,
  ⟨4271026,4510108⟩,
  ⟨4270811,4509903⟩,
  ⟨4270595,4509698⟩,
  ⟨4270380,4509493⟩,
  ⟨4270164,4509288⟩,
  ⟨4269949,4509083⟩,
  ⟨4269734,4508878⟩,
  ⟨4269519,4508673⟩,
  ⟨4269304,4508469⟩,
  ⟨4269089,4508264⟩,
  ⟨4268874,4508060⟩,
  ⟨4268660,4507856⟩,
  ⟨4268445,4507651⟩
]

theorem screenA230300Block02048_02080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary02080 screenA230300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2048 screenA230300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02080_02112 : List CellEndpoint := [
  ⟨4268231,4507447⟩,
  ⟨4268016,4507243⟩,
  ⟨4267802,4507039⟩,
  ⟨4267588,4506835⟩,
  ⟨4267374,4506632⟩,
  ⟨4267160,4506428⟩,
  ⟨4266946,4506224⟩,
  ⟨4266732,4506021⟩,
  ⟨4266518,4505818⟩,
  ⟨4266305,4505614⟩,
  ⟨4266091,4505411⟩,
  ⟨4265878,4505208⟩,
  ⟨4265664,4505005⟩,
  ⟨4265451,4504802⟩,
  ⟨4265238,4504599⟩,
  ⟨4265025,4504396⟩,
  ⟨4264812,4504193⟩,
  ⟨4264599,4503991⟩,
  ⟨4264386,4503788⟩,
  ⟨4264173,4503586⟩,
  ⟨4263961,4503383⟩,
  ⟨4263748,4503181⟩,
  ⟨4263536,4502979⟩,
  ⟨4263323,4502777⟩,
  ⟨4263111,4502575⟩,
  ⟨4262899,4502373⟩,
  ⟨4262687,4502171⟩,
  ⟨4262475,4501969⟩,
  ⟨4262263,4501768⟩,
  ⟨4262051,4501566⟩,
  ⟨4261839,4501365⟩,
  ⟨4261628,4501163⟩
]

theorem screenA230300Block02080_02112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02080 screenA230300Boundary02112 screenA230300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2080 screenA230300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02112_02144 : List CellEndpoint := [
  ⟨4261416,4500962⟩,
  ⟨4261205,4500761⟩,
  ⟨4260993,4500560⟩,
  ⟨4260782,4500359⟩,
  ⟨4260571,4500158⟩,
  ⟨4260360,4499957⟩,
  ⟨4260149,4499756⟩,
  ⟨4259938,4499555⟩,
  ⟨4259727,4499355⟩,
  ⟨4259516,4499154⟩,
  ⟨4259306,4498954⟩,
  ⟨4259095,4498753⟩,
  ⟨4258885,4498553⟩,
  ⟨4258674,4498353⟩,
  ⟨4258464,4498153⟩,
  ⟨4258254,4497953⟩,
  ⟨4258044,4497753⟩,
  ⟨4257834,4497553⟩,
  ⟨4257624,4497353⟩,
  ⟨4257414,4497154⟩,
  ⟨4257204,4496954⟩,
  ⟨4256995,4496755⟩,
  ⟨4256785,4496555⟩,
  ⟨4256575,4496356⟩,
  ⟨4256366,4496157⟩,
  ⟨4256157,4495958⟩,
  ⟨4255948,4495759⟩,
  ⟨4255738,4495560⟩,
  ⟨4255529,4495361⟩,
  ⟨4255320,4495162⟩,
  ⟨4255112,4494963⟩,
  ⟨4254903,4494764⟩
]

theorem screenA230300Block02112_02144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02112 screenA230300Boundary02144 screenA230300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2112 screenA230300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02144_02176 : List CellEndpoint := [
  ⟨4254694,4494566⟩,
  ⟨4254486,4494367⟩,
  ⟨4254277,4494169⟩,
  ⟨4254069,4493971⟩,
  ⟨4253860,4493773⟩,
  ⟨4253652,4493574⟩,
  ⟨4253444,4493376⟩,
  ⟨4253236,4493178⟩,
  ⟨4253028,4492981⟩,
  ⟨4252820,4492783⟩,
  ⟨4252612,4492585⟩,
  ⟨4252404,4492387⟩,
  ⟨4252197,4492190⟩,
  ⟨4251989,4491992⟩,
  ⟨4251782,4491795⟩,
  ⟨4251574,4491598⟩,
  ⟨4251367,4491400⟩,
  ⟨4251160,4491203⟩,
  ⟨4250953,4491006⟩,
  ⟨4250746,4490809⟩,
  ⟨4250539,4490612⟩,
  ⟨4250332,4490416⟩,
  ⟨4250125,4490219⟩,
  ⟨4249919,4490022⟩,
  ⟨4249712,4489826⟩,
  ⟨4249505,4489629⟩,
  ⟨4249299,4489433⟩,
  ⟨4249093,4489237⟩,
  ⟨4248886,4489040⟩,
  ⟨4248680,4488844⟩,
  ⟨4248474,4488648⟩,
  ⟨4248268,4488452⟩
]

theorem screenA230300Block02144_02176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02144 screenA230300Boundary02176 screenA230300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2144 screenA230300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02176_02208 : List CellEndpoint := [
  ⟨4248062,4488256⟩,
  ⟨4247856,4488061⟩,
  ⟨4247651,4487865⟩,
  ⟨4247445,4487669⟩,
  ⟨4247240,4487474⟩,
  ⟨4247034,4487278⟩,
  ⟨4246829,4487083⟩,
  ⟨4246623,4486887⟩,
  ⟨4246418,4486692⟩,
  ⟨4246213,4486497⟩,
  ⟨4246008,4486302⟩,
  ⟨4245803,4486107⟩,
  ⟨4245598,4485912⟩,
  ⟨4245393,4485717⟩,
  ⟨4245189,4485523⟩,
  ⟨4244984,4485328⟩,
  ⟨4244779,4485133⟩,
  ⟨4244575,4484939⟩,
  ⟨4244371,4484744⟩,
  ⟨4244166,4484550⟩,
  ⟨4243962,4484356⟩,
  ⟨4243758,4484162⟩,
  ⟨4243554,4483967⟩,
  ⟨4243350,4483773⟩,
  ⟨4243146,4483580⟩,
  ⟨4242942,4483386⟩,
  ⟨4242739,4483192⟩,
  ⟨4242535,4482998⟩,
  ⟨4242331,4482805⟩,
  ⟨4242128,4482611⟩,
  ⟨4241924,4482418⟩,
  ⟨4241721,4482224⟩
]

theorem screenA230300Block02176_02208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02176 screenA230300Boundary02208 screenA230300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2176 screenA230300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02208_02240 : List CellEndpoint := [
  ⟨4241518,4482031⟩,
  ⟨4241315,4481838⟩,
  ⟨4241112,4481645⟩,
  ⟨4240909,4481452⟩,
  ⟨4240706,4481259⟩,
  ⟨4240503,4481066⟩,
  ⟨4240300,4480873⟩,
  ⟨4240098,4480680⟩,
  ⟨4239895,4480487⟩,
  ⟨4239693,4480295⟩,
  ⟨4239490,4480102⟩,
  ⟨4239288,4479910⟩,
  ⟨4239086,4479718⟩,
  ⟨4238884,4479525⟩,
  ⟨4238682,4479333⟩,
  ⟨4238480,4479141⟩,
  ⟨4238278,4478949⟩,
  ⟨4238076,4478757⟩,
  ⟨4237874,4478565⟩,
  ⟨4237673,4478373⟩,
  ⟨4237471,4478182⟩,
  ⟨4237270,4477990⟩,
  ⟨4237068,4477799⟩,
  ⟨4236867,4477607⟩,
  ⟨4236666,4477416⟩,
  ⟨4236465,4477224⟩,
  ⟨4236264,4477033⟩,
  ⟨4236063,4476842⟩,
  ⟨4235862,4476651⟩,
  ⟨4235661,4476460⟩,
  ⟨4235460,4476269⟩,
  ⟨4235259,4476078⟩
]

theorem screenA230300Block02208_02240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02208 screenA230300Boundary02240 screenA230300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2208 screenA230300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02240_02272 : List CellEndpoint := [
  ⟨4235059,4475887⟩,
  ⟨4234858,4475697⟩,
  ⟨4234658,4475506⟩,
  ⟨4234458,4475315⟩,
  ⟨4234257,4475125⟩,
  ⟨4234057,4474935⟩,
  ⟨4233857,4474744⟩,
  ⟨4233657,4474554⟩,
  ⟨4233457,4474364⟩,
  ⟨4233257,4474174⟩,
  ⟨4233057,4473984⟩,
  ⟨4232858,4473794⟩,
  ⟨4232658,4473604⟩,
  ⟨4232459,4473414⟩,
  ⟨4232259,4473225⟩,
  ⟨4232060,4473035⟩,
  ⟨4231860,4472845⟩,
  ⟨4231661,4472656⟩,
  ⟨4231462,4472467⟩,
  ⟨4231263,4472277⟩,
  ⟨4231064,4472088⟩,
  ⟨4230865,4471899⟩,
  ⟨4230666,4471710⟩,
  ⟨4230468,4471521⟩,
  ⟨4230269,4471332⟩,
  ⟨4230070,4471143⟩,
  ⟨4229872,4470954⟩,
  ⟨4229673,4470766⟩,
  ⟨4229475,4470577⟩,
  ⟨4229277,4470388⟩,
  ⟨4229079,4470200⟩,
  ⟨4228880,4470011⟩
]

theorem screenA230300Block02240_02272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02240 screenA230300Boundary02272 screenA230300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2240 screenA230300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02272_02304 : List CellEndpoint := [
  ⟨4228682,4469823⟩,
  ⟨4228484,4469635⟩,
  ⟨4228287,4469447⟩,
  ⟨4228089,4469259⟩,
  ⟨4227891,4469071⟩,
  ⟨4227693,4468883⟩,
  ⟨4227496,4468695⟩,
  ⟨4227298,4468507⟩,
  ⟨4227101,4468319⟩,
  ⟨4226904,4468132⟩,
  ⟨4226706,4467944⟩,
  ⟨4226509,4467757⟩,
  ⟨4226312,4467569⟩,
  ⟨4226115,4467382⟩,
  ⟨4225918,4467195⟩,
  ⟨4225721,4467007⟩,
  ⟨4225525,4466820⟩,
  ⟨4225328,4466633⟩,
  ⟨4225131,4466446⟩,
  ⟨4224935,4466259⟩,
  ⟨4224738,4466073⟩,
  ⟨4224542,4465886⟩,
  ⟨4224345,4465699⟩,
  ⟨4224149,4465513⟩,
  ⟨4223953,4465326⟩,
  ⟨4223757,4465140⟩,
  ⟨4223561,4464953⟩,
  ⟨4223365,4464767⟩,
  ⟨4223169,4464581⟩,
  ⟨4222973,4464394⟩,
  ⟨4222778,4464208⟩,
  ⟨4222582,4464022⟩
]

theorem screenA230300Block02272_02304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02272 screenA230300Boundary02304 screenA230300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2272 screenA230300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02304_02336 : List CellEndpoint := [
  ⟨4222387,4463836⟩,
  ⟨4222191,4463651⟩,
  ⟨4221996,4463465⟩,
  ⟨4221800,4463279⟩,
  ⟨4221605,4463093⟩,
  ⟨4221410,4462908⟩,
  ⟨4221215,4462722⟩,
  ⟨4221020,4462537⟩,
  ⟨4220825,4462352⟩,
  ⟨4220630,4462166⟩,
  ⟨4220435,4461981⟩,
  ⟨4220241,4461796⟩,
  ⟨4220046,4461611⟩,
  ⟨4219851,4461426⟩,
  ⟨4219657,4461241⟩,
  ⟨4219462,4461056⟩,
  ⟨4219268,4460872⟩,
  ⟨4219074,4460687⟩,
  ⟨4218880,4460502⟩,
  ⟨4218686,4460318⟩,
  ⟨4218492,4460133⟩,
  ⟨4218298,4459949⟩,
  ⟨4218104,4459764⟩,
  ⟨4217910,4459580⟩,
  ⟨4217716,4459396⟩,
  ⟨4217523,4459212⟩,
  ⟨4217329,4459028⟩,
  ⟨4217135,4458844⟩,
  ⟨4216942,4458660⟩,
  ⟨4216749,4458476⟩,
  ⟨4216555,4458292⟩,
  ⟨4216362,4458109⟩
]

theorem screenA230300Block02304_02336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02304 screenA230300Boundary02336 screenA230300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2304 screenA230300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02336_02368 : List CellEndpoint := [
  ⟨4216169,4457925⟩,
  ⟨4215976,4457742⟩,
  ⟨4215783,4457558⟩,
  ⟨4215590,4457375⟩,
  ⟨4215397,4457191⟩,
  ⟨4215205,4457008⟩,
  ⟨4215012,4456825⟩,
  ⟨4214819,4456642⟩,
  ⟨4214627,4456459⟩,
  ⟨4214434,4456276⟩,
  ⟨4214242,4456093⟩,
  ⟨4214050,4455910⟩,
  ⟨4213857,4455727⟩,
  ⟨4213665,4455545⟩,
  ⟨4213473,4455362⟩,
  ⟨4213281,4455180⟩,
  ⟨4213089,4454997⟩,
  ⟨4212897,4454815⟩,
  ⟨4212705,4454632⟩,
  ⟨4212514,4454450⟩,
  ⟨4212322,4454268⟩,
  ⟨4212130,4454086⟩,
  ⟨4211939,4453904⟩,
  ⟨4211748,4453722⟩,
  ⟨4211556,4453540⟩,
  ⟨4211365,4453358⟩,
  ⟨4211174,4453176⟩,
  ⟨4210983,4452995⟩,
  ⟨4210792,4452813⟩,
  ⟨4210601,4452631⟩,
  ⟨4210410,4452450⟩,
  ⟨4210219,4452268⟩
]

theorem screenA230300Block02336_02368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02336 screenA230300Boundary02368 screenA230300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2336 screenA230300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02368_02400 : List CellEndpoint := [
  ⟨4210028,4452087⟩,
  ⟨4209837,4451906⟩,
  ⟨4209647,4451725⟩,
  ⟨4209456,4451544⟩,
  ⟨4209266,4451362⟩,
  ⟨4209075,4451181⟩,
  ⟨4208885,4451001⟩,
  ⟨4208695,4450820⟩,
  ⟨4208504,4450639⟩,
  ⟨4208314,4450458⟩,
  ⟨4208124,4450278⟩,
  ⟨4207934,4450097⟩,
  ⟨4207744,4449916⟩,
  ⟨4207555,4449736⟩,
  ⟨4207365,4449556⟩,
  ⟨4207175,4449375⟩,
  ⟨4206985,4449195⟩,
  ⟨4206796,4449015⟩,
  ⟨4206606,4448835⟩,
  ⟨4206417,4448655⟩,
  ⟨4206228,4448475⟩,
  ⟨4206038,4448295⟩,
  ⟨4205849,4448115⟩,
  ⟨4205660,4447935⟩,
  ⟨4205471,4447756⟩,
  ⟨4205282,4447576⟩,
  ⟨4205093,4447397⟩,
  ⟨4204904,4447217⟩,
  ⟨4204716,4447038⟩,
  ⟨4204527,4446858⟩,
  ⟨4204338,4446679⟩,
  ⟨4204150,4446500⟩
]

theorem screenA230300Block02368_02400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02368 screenA230300Boundary02400 screenA230300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2368 screenA230300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02400_02432 : List CellEndpoint := [
  ⟨4203961,4446321⟩,
  ⟨4203773,4446142⟩,
  ⟨4203585,4445963⟩,
  ⟨4203396,4445784⟩,
  ⟨4203208,4445605⟩,
  ⟨4203020,4445426⟩,
  ⟨4202832,4445247⟩,
  ⟨4202644,4445069⟩,
  ⟨4202456,4444890⟩,
  ⟨4202268,4444711⟩,
  ⟨4202080,4444533⟩,
  ⟨4201893,4444355⟩,
  ⟨4201705,4444176⟩,
  ⟨4201518,4443998⟩,
  ⟨4201330,4443820⟩,
  ⟨4201143,4443642⟩,
  ⟨4200955,4443464⟩,
  ⟨4200768,4443286⟩,
  ⟨4200581,4443108⟩,
  ⟨4200394,4442930⟩,
  ⟨4200207,4442752⟩,
  ⟨4200020,4442574⟩,
  ⟨4199833,4442397⟩,
  ⟨4199646,4442219⟩,
  ⟨4199459,4442042⟩,
  ⟨4199272,4441864⟩,
  ⟨4199086,4441687⟩,
  ⟨4198899,4441509⟩,
  ⟨4198713,4441332⟩,
  ⟨4198526,4441155⟩,
  ⟨4198340,4440978⟩,
  ⟨4198153,4440801⟩
]

theorem screenA230300Block02400_02432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02400 screenA230300Boundary02432 screenA230300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2400 screenA230300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02432_02464 : List CellEndpoint := [
  ⟨4197967,4440624⟩,
  ⟨4197781,4440447⟩,
  ⟨4197595,4440270⟩,
  ⟨4197409,4440093⟩,
  ⟨4197223,4439916⟩,
  ⟨4197037,4439740⟩,
  ⟨4196851,4439563⟩,
  ⟨4196665,4439387⟩,
  ⟨4196480,4439210⟩,
  ⟨4196294,4439034⟩,
  ⟨4196109,4438858⟩,
  ⟨4195923,4438681⟩,
  ⟨4195738,4438505⟩,
  ⟨4195552,4438329⟩,
  ⟨4195367,4438153⟩,
  ⟨4195182,4437977⟩,
  ⟨4194997,4437801⟩,
  ⟨4194812,4437625⟩,
  ⟨4194627,4437449⟩,
  ⟨4194442,4437273⟩,
  ⟨4194257,4437098⟩,
  ⟨4194072,4436922⟩,
  ⟨4193887,4436747⟩,
  ⟨4193703,4436571⟩,
  ⟨4193518,4436396⟩,
  ⟨4193333,4436220⟩,
  ⟨4193149,4436045⟩,
  ⟨4192965,4435870⟩,
  ⟨4192780,4435695⟩,
  ⟨4192596,4435520⟩,
  ⟨4192412,4435345⟩,
  ⟨4192228,4435170⟩
]

theorem screenA230300Block02432_02464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02432 screenA230300Boundary02464 screenA230300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2432 screenA230300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02464_02496 : List CellEndpoint := [
  ⟨4192044,4434995⟩,
  ⟨4191860,4434820⟩,
  ⟨4191676,4434645⟩,
  ⟨4191492,4434471⟩,
  ⟨4191308,4434296⟩,
  ⟨4191124,4434121⟩,
  ⟨4190941,4433947⟩,
  ⟨4190757,4433772⟩,
  ⟨4190574,4433598⟩,
  ⟨4190390,4433424⟩,
  ⟨4190207,4433249⟩,
  ⟨4190023,4433075⟩,
  ⟨4189840,4432901⟩,
  ⟨4189657,4432727⟩,
  ⟨4189474,4432553⟩,
  ⟨4189291,4432379⟩,
  ⟨4189108,4432205⟩,
  ⟨4188925,4432031⟩,
  ⟨4188742,4431858⟩,
  ⟨4188559,4431684⟩,
  ⟨4188377,4431510⟩,
  ⟨4188194,4431337⟩,
  ⟨4188011,4431163⟩,
  ⟨4187829,4430990⟩,
  ⟨4187646,4430817⟩,
  ⟨4187464,4430643⟩,
  ⟨4187282,4430470⟩,
  ⟨4187099,4430297⟩,
  ⟨4186917,4430124⟩,
  ⟨4186735,4429951⟩,
  ⟨4186553,4429778⟩,
  ⟨4186371,4429605⟩
]

theorem screenA230300Block02464_02496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02464 screenA230300Boundary02496 screenA230300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2464 screenA230300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02496_02528 : List CellEndpoint := [
  ⟨4186189,4429432⟩,
  ⟨4186007,4429259⟩,
  ⟨4185825,4429087⟩,
  ⟨4185644,4428914⟩,
  ⟨4185462,4428741⟩,
  ⟨4185280,4428569⟩,
  ⟨4185099,4428396⟩,
  ⟨4184917,4428224⟩,
  ⟨4184736,4428051⟩,
  ⟨4184555,4427879⟩,
  ⟨4184373,4427707⟩,
  ⟨4184192,4427535⟩,
  ⟨4184011,4427363⟩,
  ⟨4183830,4427191⟩,
  ⟨4183649,4427019⟩,
  ⟨4183468,4426847⟩,
  ⟨4183287,4426675⟩,
  ⟨4183106,4426503⟩,
  ⟨4182926,4426331⟩,
  ⟨4182745,4426160⟩,
  ⟨4182564,4425988⟩,
  ⟨4182384,4425817⟩,
  ⟨4182203,4425645⟩,
  ⟨4182023,4425474⟩,
  ⟨4181842,4425302⟩,
  ⟨4181662,4425131⟩,
  ⟨4181482,4424960⟩,
  ⟨4181302,4424789⟩,
  ⟨4181122,4424618⟩,
  ⟨4180942,4424447⟩,
  ⟨4180762,4424276⟩,
  ⟨4180582,4424105⟩
]

theorem screenA230300Block02496_02528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02496 screenA230300Boundary02528 screenA230300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2496 screenA230300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02528_02560 : List CellEndpoint := [
  ⟨4180402,4423934⟩,
  ⟨4180222,4423763⟩,
  ⟨4180042,4423592⟩,
  ⟨4179863,4423422⟩,
  ⟨4179683,4423251⟩,
  ⟨4179503,4423080⟩,
  ⟨4179324,4422910⟩,
  ⟨4179145,4422740⟩,
  ⟨4178965,4422569⟩,
  ⟨4178786,4422399⟩,
  ⟨4178607,4422229⟩,
  ⟨4178428,4422058⟩,
  ⟨4178249,4421888⟩,
  ⟨4178070,4421718⟩,
  ⟨4177891,4421548⟩,
  ⟨4177712,4421378⟩,
  ⟨4177533,4421208⟩,
  ⟨4177354,4421039⟩,
  ⟨4177175,4420869⟩,
  ⟨4176997,4420699⟩,
  ⟨4176818,4420530⟩,
  ⟨4176640,4420360⟩,
  ⟨4176461,4420190⟩,
  ⟨4176283,4420021⟩,
  ⟨4176104,4419852⟩,
  ⟨4175926,4419682⟩,
  ⟨4175748,4419513⟩,
  ⟨4175570,4419344⟩,
  ⟨4175392,4419175⟩,
  ⟨4175214,4419006⟩,
  ⟨4175036,4418837⟩,
  ⟨4174858,4418668⟩
]

theorem screenA230300Block02528_02560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02528 screenA230300Boundary02560 screenA230300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2528 screenA230300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02048_02112 : List CellEndpoint := screenA230300Rows02048_02080++screenA230300Rows02080_02112
theorem screenA230300Block02048_02112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary02112 screenA230300Rows02048_02112 :=
  screenA230300Block02048_02080.append screenA230300Block02080_02112

def screenA230300Rows02112_02176 : List CellEndpoint := screenA230300Rows02112_02144++screenA230300Rows02144_02176
theorem screenA230300Block02112_02176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02112 screenA230300Boundary02176 screenA230300Rows02112_02176 :=
  screenA230300Block02112_02144.append screenA230300Block02144_02176

def screenA230300Rows02048_02176 : List CellEndpoint := screenA230300Rows02048_02112++screenA230300Rows02112_02176
theorem screenA230300Block02048_02176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary02176 screenA230300Rows02048_02176 :=
  screenA230300Block02048_02112.append screenA230300Block02112_02176

def screenA230300Rows02176_02240 : List CellEndpoint := screenA230300Rows02176_02208++screenA230300Rows02208_02240
theorem screenA230300Block02176_02240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02176 screenA230300Boundary02240 screenA230300Rows02176_02240 :=
  screenA230300Block02176_02208.append screenA230300Block02208_02240

def screenA230300Rows02240_02304 : List CellEndpoint := screenA230300Rows02240_02272++screenA230300Rows02272_02304
theorem screenA230300Block02240_02304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02240 screenA230300Boundary02304 screenA230300Rows02240_02304 :=
  screenA230300Block02240_02272.append screenA230300Block02272_02304

def screenA230300Rows02176_02304 : List CellEndpoint := screenA230300Rows02176_02240++screenA230300Rows02240_02304
theorem screenA230300Block02176_02304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02176 screenA230300Boundary02304 screenA230300Rows02176_02304 :=
  screenA230300Block02176_02240.append screenA230300Block02240_02304

def screenA230300Rows02048_02304 : List CellEndpoint := screenA230300Rows02048_02176++screenA230300Rows02176_02304
theorem screenA230300Block02048_02304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary02304 screenA230300Rows02048_02304 :=
  screenA230300Block02048_02176.append screenA230300Block02176_02304

def screenA230300Rows02304_02368 : List CellEndpoint := screenA230300Rows02304_02336++screenA230300Rows02336_02368
theorem screenA230300Block02304_02368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02304 screenA230300Boundary02368 screenA230300Rows02304_02368 :=
  screenA230300Block02304_02336.append screenA230300Block02336_02368

def screenA230300Rows02368_02432 : List CellEndpoint := screenA230300Rows02368_02400++screenA230300Rows02400_02432
theorem screenA230300Block02368_02432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02368 screenA230300Boundary02432 screenA230300Rows02368_02432 :=
  screenA230300Block02368_02400.append screenA230300Block02400_02432

def screenA230300Rows02304_02432 : List CellEndpoint := screenA230300Rows02304_02368++screenA230300Rows02368_02432
theorem screenA230300Block02304_02432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02304 screenA230300Boundary02432 screenA230300Rows02304_02432 :=
  screenA230300Block02304_02368.append screenA230300Block02368_02432

def screenA230300Rows02432_02496 : List CellEndpoint := screenA230300Rows02432_02464++screenA230300Rows02464_02496
theorem screenA230300Block02432_02496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02432 screenA230300Boundary02496 screenA230300Rows02432_02496 :=
  screenA230300Block02432_02464.append screenA230300Block02464_02496

def screenA230300Rows02496_02560 : List CellEndpoint := screenA230300Rows02496_02528++screenA230300Rows02528_02560
theorem screenA230300Block02496_02560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02496 screenA230300Boundary02560 screenA230300Rows02496_02560 :=
  screenA230300Block02496_02528.append screenA230300Block02528_02560

def screenA230300Rows02432_02560 : List CellEndpoint := screenA230300Rows02432_02496++screenA230300Rows02496_02560
theorem screenA230300Block02432_02560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02432 screenA230300Boundary02560 screenA230300Rows02432_02560 :=
  screenA230300Block02432_02496.append screenA230300Block02496_02560

def screenA230300Rows02304_02560 : List CellEndpoint := screenA230300Rows02304_02432++screenA230300Rows02432_02560
theorem screenA230300Block02304_02560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02304 screenA230300Boundary02560 screenA230300Rows02304_02560 :=
  screenA230300Block02304_02432.append screenA230300Block02432_02560

def screenA230300Rows02048_02560 : List CellEndpoint := screenA230300Rows02048_02304++screenA230300Rows02304_02560
theorem screenA230300Block02048_02560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary02560 screenA230300Rows02048_02560 :=
  screenA230300Block02048_02304.append screenA230300Block02304_02560

end V8.RealModel.ScreenGrid
