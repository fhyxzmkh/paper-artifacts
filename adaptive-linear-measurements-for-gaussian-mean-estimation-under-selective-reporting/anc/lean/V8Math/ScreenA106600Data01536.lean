import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows01536_01568 : List CellEndpoint := [
  ⟨4221972,4463535⟩,
  ⟨4221679,4463257⟩,
  ⟨4221386,4462978⟩,
  ⟨4221093,4462700⟩,
  ⟨4220801,4462421⟩,
  ⟨4220508,4462143⟩,
  ⟨4220216,4461865⟩,
  ⟨4219924,4461587⟩,
  ⟨4219632,4461310⟩,
  ⟨4219340,4461032⟩,
  ⟨4219048,4460755⟩,
  ⟨4218757,4460478⟩,
  ⟨4218466,4460201⟩,
  ⟨4218175,4459924⟩,
  ⟨4217884,4459648⟩,
  ⟨4217593,4459371⟩,
  ⟨4217302,4459095⟩,
  ⟨4217012,4458819⟩,
  ⟨4216722,4458543⟩,
  ⟨4216432,4458267⟩,
  ⟨4216142,4457991⟩,
  ⟨4215852,4457716⟩,
  ⟨4215562,4457440⟩,
  ⟨4215273,4457165⟩,
  ⟨4214984,4456890⟩,
  ⟨4214695,4456615⟩,
  ⟨4214406,4456340⟩,
  ⟨4214117,4456066⟩,
  ⟨4213828,4455791⟩,
  ⟨4213540,4455517⟩,
  ⟨4213252,4455243⟩,
  ⟨4212964,4454969⟩
]

theorem screenA106600Block01536_01568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01536 screenA106600Boundary01568 screenA106600Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1536 screenA106600Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01568_01600 : List CellEndpoint := [
  ⟨4212676,4454696⟩,
  ⟨4212388,4454422⟩,
  ⟨4212101,4454149⟩,
  ⟨4211813,4453875⟩,
  ⟨4211526,4453602⟩,
  ⟨4211239,4453329⟩,
  ⟨4210952,4453056⟩,
  ⟨4210665,4452784⟩,
  ⟨4210379,4452511⟩,
  ⟨4210092,4452239⟩,
  ⟨4209806,4451967⟩,
  ⟨4209520,4451695⟩,
  ⟨4209234,4451423⟩,
  ⟨4208948,4451151⟩,
  ⟨4208662,4450880⟩,
  ⟨4208377,4450608⟩,
  ⟨4208092,4450337⟩,
  ⟨4207807,4450066⟩,
  ⟨4207522,4449795⟩,
  ⟨4207237,4449524⟩,
  ⟨4206952,4449254⟩,
  ⟨4206668,4448983⟩,
  ⟨4206383,4448713⟩,
  ⟨4206099,4448443⟩,
  ⟨4205815,4448173⟩,
  ⟨4205531,4447903⟩,
  ⟨4205248,4447633⟩,
  ⟨4204964,4447364⟩,
  ⟨4204681,4447094⟩,
  ⟨4204398,4446825⟩,
  ⟨4204115,4446556⟩,
  ⟨4203832,4446287⟩
]

theorem screenA106600Block01568_01600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01568 screenA106600Boundary01600 screenA106600Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1568 screenA106600Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01600_01632 : List CellEndpoint := [
  ⟨4203549,4446019⟩,
  ⟨4203267,4445750⟩,
  ⟨4202984,4445482⟩,
  ⟨4202702,4445213⟩,
  ⟨4202420,4444945⟩,
  ⟨4202138,4444677⟩,
  ⟨4201856,4444409⟩,
  ⟨4201575,4444142⟩,
  ⟨4201293,4443874⟩,
  ⟨4201012,4443607⟩,
  ⟨4200731,4443339⟩,
  ⟨4200450,4443072⟩,
  ⟨4200169,4442805⟩,
  ⟨4199888,4442539⟩,
  ⟨4199608,4442272⟩,
  ⟨4199328,4442006⟩,
  ⟨4199047,4441739⟩,
  ⟨4198767,4441473⟩,
  ⟨4198487,4441207⟩,
  ⟨4198208,4440941⟩,
  ⟨4197928,4440675⟩,
  ⟨4197649,4440410⟩,
  ⟨4197370,4440144⟩,
  ⟨4197090,4439879⟩,
  ⟨4196812,4439614⟩,
  ⟨4196533,4439349⟩,
  ⟨4196254,4439084⟩,
  ⟨4195976,4438819⟩,
  ⟨4195697,4438555⟩,
  ⟨4195419,4438291⟩,
  ⟨4195141,4438026⟩,
  ⟨4194863,4437762⟩
]

theorem screenA106600Block01600_01632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01600 screenA106600Boundary01632 screenA106600Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1600 screenA106600Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01632_01664 : List CellEndpoint := [
  ⟨4194586,4437498⟩,
  ⟨4194308,4437234⟩,
  ⟨4194031,4436971⟩,
  ⟨4193753,4436707⟩,
  ⟨4193476,4436444⟩,
  ⟨4193199,4436181⟩,
  ⟨4192923,4435918⟩,
  ⟨4192646,4435655⟩,
  ⟨4192369,4435392⟩,
  ⟨4192093,4435129⟩,
  ⟨4191817,4434867⟩,
  ⟨4191541,4434605⟩,
  ⟨4191265,4434342⟩,
  ⟨4190989,4434080⟩,
  ⟨4190714,4433818⟩,
  ⟨4190438,4433557⟩,
  ⟨4190163,4433295⟩,
  ⟨4189888,4433034⟩,
  ⟨4189613,4432772⟩,
  ⟨4189338,4432511⟩,
  ⟨4189063,4432250⟩,
  ⟨4188789,4431989⟩,
  ⟨4188515,4431728⟩,
  ⟨4188240,4431468⟩,
  ⟨4187966,4431207⟩,
  ⟨4187692,4430947⟩,
  ⟨4187419,4430687⟩,
  ⟨4187145,4430427⟩,
  ⟨4186871,4430167⟩,
  ⟨4186598,4429907⟩,
  ⟨4186325,4429648⟩,
  ⟨4186052,4429388⟩
]

theorem screenA106600Block01632_01664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01632 screenA106600Boundary01664 screenA106600Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1632 screenA106600Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01664_01696 : List CellEndpoint := [
  ⟨4185779,4429129⟩,
  ⟨4185506,4428870⟩,
  ⟨4185234,4428611⟩,
  ⟨4184961,4428352⟩,
  ⟨4184689,4428093⟩,
  ⟨4184417,4427834⟩,
  ⟨4184145,4427576⟩,
  ⟨4183873,4427318⟩,
  ⟨4183601,4427059⟩,
  ⟨4183330,4426801⟩,
  ⟨4183058,4426543⟩,
  ⟨4182787,4426286⟩,
  ⟨4182516,4426028⟩,
  ⟨4182245,4425771⟩,
  ⟨4181974,4425513⟩,
  ⟨4181703,4425256⟩,
  ⟨4181433,4424999⟩,
  ⟨4181162,4424742⟩,
  ⟨4180892,4424485⟩,
  ⟨4180622,4424229⟩,
  ⟨4180352,4423972⟩,
  ⟨4180082,4423716⟩,
  ⟨4179813,4423460⟩,
  ⟨4179543,4423203⟩,
  ⟨4179274,4422947⟩,
  ⟨4179004,4422692⟩,
  ⟨4178735,4422436⟩,
  ⟨4178466,4422180⟩,
  ⟨4178197,4421925⟩,
  ⟨4177929,4421670⟩,
  ⟨4177660,4421415⟩,
  ⟨4177392,4421160⟩
]

theorem screenA106600Block01664_01696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01664 screenA106600Boundary01696 screenA106600Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1664 screenA106600Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01696_01728 : List CellEndpoint := [
  ⟨4177124,4420905⟩,
  ⟨4176856,4420650⟩,
  ⟨4176588,4420395⟩,
  ⟨4176320,4420141⟩,
  ⟨4176052,4419887⟩,
  ⟨4175785,4419633⟩,
  ⟨4175517,4419379⟩,
  ⟨4175250,4419125⟩,
  ⟨4174983,4418871⟩,
  ⟨4174716,4418617⟩,
  ⟨4174449,4418364⟩,
  ⟨4174182,4418110⟩,
  ⟨4173916,4417857⟩,
  ⟨4173649,4417604⟩,
  ⟨4173383,4417351⟩,
  ⟨4173117,4417098⟩,
  ⟨4172851,4416846⟩,
  ⟨4172585,4416593⟩,
  ⟨4172319,4416341⟩,
  ⟨4172054,4416088⟩,
  ⟨4171788,4415836⟩,
  ⟨4171523,4415584⟩,
  ⟨4171258,4415332⟩,
  ⟨4170993,4415081⟩,
  ⟨4170728,4414829⟩,
  ⟨4170463,4414577⟩,
  ⟨4170199,4414326⟩,
  ⟨4169934,4414075⟩,
  ⟨4169670,4413824⟩,
  ⟨4169406,4413573⟩,
  ⟨4169142,4413322⟩,
  ⟨4168878,4413071⟩
]

theorem screenA106600Block01696_01728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01696 screenA106600Boundary01728 screenA106600Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1696 screenA106600Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01728_01760 : List CellEndpoint := [
  ⟨4168614,4412821⟩,
  ⟨4168351,4412570⟩,
  ⟨4168087,4412320⟩,
  ⟨4167824,4412070⟩,
  ⟨4167560,4411820⟩,
  ⟨4167297,4411570⟩,
  ⟨4167034,4411320⟩,
  ⟨4166772,4411071⟩,
  ⟨4166509,4410821⟩,
  ⟨4166246,4410572⟩,
  ⟨4165984,4410322⟩,
  ⟨4165722,4410073⟩,
  ⟨4165460,4409824⟩,
  ⟨4165198,4409575⟩,
  ⟨4164936,4409327⟩,
  ⟨4164674,4409078⟩,
  ⟨4164412,4408830⟩,
  ⟨4164151,4408581⟩,
  ⟨4163890,4408333⟩,
  ⟨4163628,4408085⟩,
  ⟨4163367,4407837⟩,
  ⟨4163107,4407589⟩,
  ⟨4162846,4407342⟩,
  ⟨4162585,4407094⟩,
  ⟨4162325,4406847⟩,
  ⟨4162064,4406599⟩,
  ⟨4161804,4406352⟩,
  ⟨4161544,4406105⟩,
  ⟨4161284,4405858⟩,
  ⟨4161024,4405611⟩,
  ⟨4160764,4405365⟩,
  ⟨4160505,4405118⟩
]

theorem screenA106600Block01728_01760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01728 screenA106600Boundary01760 screenA106600Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1728 screenA106600Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01760_01792 : List CellEndpoint := [
  ⟨4160245,4404872⟩,
  ⟨4159986,4404626⟩,
  ⟨4159727,4404379⟩,
  ⟨4159468,4404133⟩,
  ⟨4159209,4403887⟩,
  ⟨4158950,4403642⟩,
  ⟨4158691,4403396⟩,
  ⟨4158433,4403151⟩,
  ⟨4158174,4402905⟩,
  ⟨4157916,4402660⟩,
  ⟨4157658,4402415⟩,
  ⟨4157400,4402170⟩,
  ⟨4157142,4401925⟩,
  ⟨4156885,4401680⟩,
  ⟨4156627,4401435⟩,
  ⟨4156369,4401191⟩,
  ⟨4156112,4400947⟩,
  ⟨4155855,4400702⟩,
  ⟨4155598,4400458⟩,
  ⟨4155341,4400214⟩,
  ⟨4155084,4399970⟩,
  ⟨4154827,4399727⟩,
  ⟨4154571,4399483⟩,
  ⟨4154314,4399239⟩,
  ⟨4154058,4398996⟩,
  ⟨4153802,4398753⟩,
  ⟨4153546,4398510⟩,
  ⟨4153290,4398267⟩,
  ⟨4153034,4398024⟩,
  ⟨4152778,4397781⟩,
  ⟨4152523,4397538⟩,
  ⟨4152268,4397296⟩
]

theorem screenA106600Block01760_01792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01760 screenA106600Boundary01792 screenA106600Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1760 screenA106600Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01792_01824 : List CellEndpoint := [
  ⟨4152012,4397053⟩,
  ⟨4151757,4396811⟩,
  ⟨4151502,4396569⟩,
  ⟨4151247,4396327⟩,
  ⟨4150992,4396085⟩,
  ⟨4150738,4395843⟩,
  ⟨4150483,4395602⟩,
  ⟨4150229,4395360⟩,
  ⟨4149975,4395119⟩,
  ⟨4149721,4394877⟩,
  ⟨4149467,4394636⟩,
  ⟨4149213,4394395⟩,
  ⟨4148959,4394154⟩,
  ⟨4148705,4393913⟩,
  ⟨4148452,4393673⟩,
  ⟨4148198,4393432⟩,
  ⟨4147945,4393192⟩,
  ⟨4147692,4392951⟩,
  ⟨4147439,4392711⟩,
  ⟨4147186,4392471⟩,
  ⟨4146934,4392231⟩,
  ⟨4146681,4391991⟩,
  ⟨4146428,4391751⟩,
  ⟨4146176,4391512⟩,
  ⟨4145924,4391272⟩,
  ⟨4145672,4391033⟩,
  ⟨4145420,4390794⟩,
  ⟨4145168,4390555⟩,
  ⟨4144916,4390316⟩,
  ⟨4144665,4390077⟩,
  ⟨4144413,4389838⟩,
  ⟨4144162,4389599⟩
]

theorem screenA106600Block01792_01824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01792 screenA106600Boundary01824 screenA106600Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1792 screenA106600Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01824_01856 : List CellEndpoint := [
  ⟨4143910,4389361⟩,
  ⟨4143659,4389122⟩,
  ⟨4143408,4388884⟩,
  ⟨4143157,4388646⟩,
  ⟨4142907,4388408⟩,
  ⟨4142656,4388170⟩,
  ⟨4142406,4387932⟩,
  ⟨4142155,4387694⟩,
  ⟨4141905,4387457⟩,
  ⟨4141655,4387219⟩,
  ⟨4141405,4386982⟩,
  ⟨4141155,4386745⟩,
  ⟨4140905,4386508⟩,
  ⟨4140656,4386271⟩,
  ⟨4140406,4386034⟩,
  ⟨4140157,4385797⟩,
  ⟨4139907,4385560⟩,
  ⟨4139658,4385324⟩,
  ⟨4139409,4385087⟩,
  ⟨4139160,4384851⟩,
  ⟨4138911,4384615⟩,
  ⟨4138663,4384379⟩,
  ⟨4138414,4384143⟩,
  ⟨4138166,4383907⟩,
  ⟨4137917,4383671⟩,
  ⟨4137669,4383436⟩,
  ⟨4137421,4383200⟩,
  ⟨4137173,4382965⟩,
  ⟨4136925,4382730⟩,
  ⟨4136678,4382495⟩,
  ⟨4136430,4382260⟩,
  ⟨4136183,4382025⟩
]

theorem screenA106600Block01824_01856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01824 screenA106600Boundary01856 screenA106600Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1824 screenA106600Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01856_01888 : List CellEndpoint := [
  ⟨4135935,4381790⟩,
  ⟨4135688,4381555⟩,
  ⟨4135441,4381321⟩,
  ⟨4135194,4381086⟩,
  ⟨4134947,4380852⟩,
  ⟨4134700,4380618⟩,
  ⟨4134454,4380384⟩,
  ⟨4134207,4380150⟩,
  ⟨4133961,4379916⟩,
  ⟨4133715,4379682⟩,
  ⟨4133469,4379448⟩,
  ⟨4133222,4379215⟩,
  ⟨4132977,4378981⟩,
  ⟨4132731,4378748⟩,
  ⟨4132485,4378515⟩,
  ⟨4132240,4378282⟩,
  ⟨4131994,4378049⟩,
  ⟨4131749,4377816⟩,
  ⟨4131504,4377583⟩,
  ⟨4131258,4377351⟩,
  ⟨4131014,4377118⟩,
  ⟨4130769,4376886⟩,
  ⟨4130524,4376654⟩,
  ⟨4130279,4376421⟩,
  ⟨4130035,4376189⟩,
  ⟨4129790,4375957⟩,
  ⟨4129546,4375726⟩,
  ⟨4129302,4375494⟩,
  ⟨4129058,4375262⟩,
  ⟨4128814,4375031⟩,
  ⟨4128570,4374799⟩,
  ⟨4128327,4374568⟩
]

theorem screenA106600Block01856_01888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01856 screenA106600Boundary01888 screenA106600Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1856 screenA106600Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01888_01920 : List CellEndpoint := [
  ⟨4128083,4374337⟩,
  ⟨4127840,4374106⟩,
  ⟨4127596,4373875⟩,
  ⟨4127353,4373644⟩,
  ⟨4127110,4373413⟩,
  ⟨4126867,4373183⟩,
  ⟨4126624,4372952⟩,
  ⟨4126381,4372722⟩,
  ⟨4126139,4372492⟩,
  ⟨4125896,4372261⟩,
  ⟨4125654,4372031⟩,
  ⟨4125411,4371801⟩,
  ⟨4125169,4371572⟩,
  ⟨4124927,4371342⟩,
  ⟨4124685,4371112⟩,
  ⟨4124443,4370883⟩,
  ⟨4124202,4370653⟩,
  ⟨4123960,4370424⟩,
  ⟨4123718,4370195⟩,
  ⟨4123477,4369966⟩,
  ⟨4123236,4369737⟩,
  ⟨4122995,4369508⟩,
  ⟨4122754,4369279⟩,
  ⟨4122513,4369051⟩,
  ⟨4122272,4368822⟩,
  ⟨4122031,4368594⟩,
  ⟨4121790,4368365⟩,
  ⟨4121550,4368137⟩,
  ⟨4121310,4367909⟩,
  ⟨4121069,4367681⟩,
  ⟨4120829,4367453⟩,
  ⟨4120589,4367225⟩
]

theorem screenA106600Block01888_01920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01888 screenA106600Boundary01920 screenA106600Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1888 screenA106600Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01920_01952 : List CellEndpoint := [
  ⟨4120349,4366998⟩,
  ⟨4120109,4366770⟩,
  ⟨4119870,4366543⟩,
  ⟨4119630,4366315⟩,
  ⟨4119391,4366088⟩,
  ⟨4119151,4365861⟩,
  ⟨4118912,4365634⟩,
  ⟨4118673,4365407⟩,
  ⟨4118434,4365180⟩,
  ⟨4118195,4364954⟩,
  ⟨4117956,4364727⟩,
  ⟨4117717,4364501⟩,
  ⟨4117479,4364274⟩,
  ⟨4117240,4364048⟩,
  ⟨4117002,4363822⟩,
  ⟨4116764,4363596⟩,
  ⟨4116526,4363370⟩,
  ⟨4116288,4363144⟩,
  ⟨4116050,4362918⟩,
  ⟨4115812,4362693⟩,
  ⟨4115574,4362467⟩,
  ⟨4115337,4362242⟩,
  ⟨4115099,4362016⟩,
  ⟨4114862,4361791⟩,
  ⟨4114625,4361566⟩,
  ⟨4114387,4361341⟩,
  ⟨4114150,4361116⟩,
  ⟨4113913,4360891⟩,
  ⟨4113677,4360667⟩,
  ⟨4113440,4360442⟩,
  ⟨4113203,4360218⟩,
  ⟨4112967,4359993⟩
]

theorem screenA106600Block01920_01952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01920 screenA106600Boundary01952 screenA106600Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1920 screenA106600Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01952_01984 : List CellEndpoint := [
  ⟨4112730,4359769⟩,
  ⟨4112494,4359545⟩,
  ⟨4112258,4359321⟩,
  ⟨4112022,4359097⟩,
  ⟨4111786,4358873⟩,
  ⟨4111550,4358649⟩,
  ⟨4111314,4358425⟩,
  ⟨4111079,4358202⟩,
  ⟨4110843,4357978⟩,
  ⟨4110608,4357755⟩,
  ⟨4110373,4357532⟩,
  ⟨4110137,4357309⟩,
  ⟨4109902,4357086⟩,
  ⟨4109667,4356863⟩,
  ⟨4109432,4356640⟩,
  ⟨4109198,4356417⟩,
  ⟨4108963,4356195⟩,
  ⟨4108728,4355972⟩,
  ⟨4108494,4355750⟩,
  ⟨4108260,4355528⟩,
  ⟨4108025,4355305⟩,
  ⟨4107791,4355083⟩,
  ⟨4107557,4354861⟩,
  ⟨4107323,4354639⟩,
  ⟨4107090,4354418⟩,
  ⟨4106856,4354196⟩,
  ⟨4106622,4353974⟩,
  ⟨4106389,4353753⟩,
  ⟨4106155,4353531⟩,
  ⟨4105922,4353310⟩,
  ⟨4105689,4353089⟩,
  ⟨4105456,4352868⟩
]

theorem screenA106600Block01952_01984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01952 screenA106600Boundary01984 screenA106600Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1952 screenA106600Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01984_02016 : List CellEndpoint := [
  ⟨4105223,4352647⟩,
  ⟨4104990,4352426⟩,
  ⟨4104757,4352205⟩,
  ⟨4104525,4351985⟩,
  ⟨4104292,4351764⟩,
  ⟨4104060,4351543⟩,
  ⟨4103827,4351323⟩,
  ⟨4103595,4351103⟩,
  ⟨4103363,4350883⟩,
  ⟨4103131,4350663⟩,
  ⟨4102899,4350443⟩,
  ⟨4102667,4350223⟩,
  ⟨4102436,4350003⟩,
  ⟨4102204,4349783⟩,
  ⟨4101972,4349564⟩,
  ⟨4101741,4349344⟩,
  ⟨4101510,4349125⟩,
  ⟨4101279,4348906⟩,
  ⟨4101048,4348686⟩,
  ⟨4100817,4348467⟩,
  ⟨4100586,4348248⟩,
  ⟨4100355,4348029⟩,
  ⟨4100124,4347811⟩,
  ⟨4099894,4347592⟩,
  ⟨4099663,4347373⟩,
  ⟨4099433,4347155⟩,
  ⟨4099203,4346937⟩,
  ⟨4098972,4346718⟩,
  ⟨4098742,4346500⟩,
  ⟨4098513,4346282⟩,
  ⟨4098283,4346064⟩,
  ⟨4098053,4345846⟩
]

theorem screenA106600Block01984_02016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01984 screenA106600Boundary02016 screenA106600Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1984 screenA106600Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02016_02048 : List CellEndpoint := [
  ⟨4097823,4345628⟩,
  ⟨4097594,4345411⟩,
  ⟨4097364,4345193⟩,
  ⟨4097135,4344976⟩,
  ⟨4096906,4344758⟩,
  ⟨4096677,4344541⟩,
  ⟨4096448,4344324⟩,
  ⟨4096219,4344107⟩,
  ⟨4095990,4343890⟩,
  ⟨4095761,4343673⟩,
  ⟨4095533,4343456⟩,
  ⟨4095304,4343239⟩,
  ⟨4095076,4343022⟩,
  ⟨4094847,4342806⟩,
  ⟨4094619,4342589⟩,
  ⟨4094391,4342373⟩,
  ⟨4094163,4342157⟩,
  ⟨4093935,4341941⟩,
  ⟨4093707,4341725⟩,
  ⟨4093479,4341509⟩,
  ⟨4093252,4341293⟩,
  ⟨4093024,4341077⟩,
  ⟨4092797,4340862⟩,
  ⟨4092570,4340646⟩,
  ⟨4092342,4340431⟩,
  ⟨4092115,4340215⟩,
  ⟨4091888,4340000⟩,
  ⟨4091661,4339785⟩,
  ⟨4091435,4339570⟩,
  ⟨4091208,4339355⟩,
  ⟨4090981,4339140⟩,
  ⟨4090755,4338925⟩
]

theorem screenA106600Block02016_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02016 screenA106600Boundary02048 screenA106600Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2016 screenA106600Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01536_01600 : List CellEndpoint := screenA106600Rows01536_01568++screenA106600Rows01568_01600
theorem screenA106600Block01536_01600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01536 screenA106600Boundary01600 screenA106600Rows01536_01600 :=
  screenA106600Block01536_01568.append screenA106600Block01568_01600

def screenA106600Rows01600_01664 : List CellEndpoint := screenA106600Rows01600_01632++screenA106600Rows01632_01664
theorem screenA106600Block01600_01664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01600 screenA106600Boundary01664 screenA106600Rows01600_01664 :=
  screenA106600Block01600_01632.append screenA106600Block01632_01664

def screenA106600Rows01536_01664 : List CellEndpoint := screenA106600Rows01536_01600++screenA106600Rows01600_01664
theorem screenA106600Block01536_01664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01536 screenA106600Boundary01664 screenA106600Rows01536_01664 :=
  screenA106600Block01536_01600.append screenA106600Block01600_01664

def screenA106600Rows01664_01728 : List CellEndpoint := screenA106600Rows01664_01696++screenA106600Rows01696_01728
theorem screenA106600Block01664_01728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01664 screenA106600Boundary01728 screenA106600Rows01664_01728 :=
  screenA106600Block01664_01696.append screenA106600Block01696_01728

def screenA106600Rows01728_01792 : List CellEndpoint := screenA106600Rows01728_01760++screenA106600Rows01760_01792
theorem screenA106600Block01728_01792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01728 screenA106600Boundary01792 screenA106600Rows01728_01792 :=
  screenA106600Block01728_01760.append screenA106600Block01760_01792

def screenA106600Rows01664_01792 : List CellEndpoint := screenA106600Rows01664_01728++screenA106600Rows01728_01792
theorem screenA106600Block01664_01792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01664 screenA106600Boundary01792 screenA106600Rows01664_01792 :=
  screenA106600Block01664_01728.append screenA106600Block01728_01792

def screenA106600Rows01536_01792 : List CellEndpoint := screenA106600Rows01536_01664++screenA106600Rows01664_01792
theorem screenA106600Block01536_01792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01536 screenA106600Boundary01792 screenA106600Rows01536_01792 :=
  screenA106600Block01536_01664.append screenA106600Block01664_01792

def screenA106600Rows01792_01856 : List CellEndpoint := screenA106600Rows01792_01824++screenA106600Rows01824_01856
theorem screenA106600Block01792_01856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01792 screenA106600Boundary01856 screenA106600Rows01792_01856 :=
  screenA106600Block01792_01824.append screenA106600Block01824_01856

def screenA106600Rows01856_01920 : List CellEndpoint := screenA106600Rows01856_01888++screenA106600Rows01888_01920
theorem screenA106600Block01856_01920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01856 screenA106600Boundary01920 screenA106600Rows01856_01920 :=
  screenA106600Block01856_01888.append screenA106600Block01888_01920

def screenA106600Rows01792_01920 : List CellEndpoint := screenA106600Rows01792_01856++screenA106600Rows01856_01920
theorem screenA106600Block01792_01920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01792 screenA106600Boundary01920 screenA106600Rows01792_01920 :=
  screenA106600Block01792_01856.append screenA106600Block01856_01920

def screenA106600Rows01920_01984 : List CellEndpoint := screenA106600Rows01920_01952++screenA106600Rows01952_01984
theorem screenA106600Block01920_01984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01920 screenA106600Boundary01984 screenA106600Rows01920_01984 :=
  screenA106600Block01920_01952.append screenA106600Block01952_01984

def screenA106600Rows01984_02048 : List CellEndpoint := screenA106600Rows01984_02016++screenA106600Rows02016_02048
theorem screenA106600Block01984_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01984 screenA106600Boundary02048 screenA106600Rows01984_02048 :=
  screenA106600Block01984_02016.append screenA106600Block02016_02048

def screenA106600Rows01920_02048 : List CellEndpoint := screenA106600Rows01920_01984++screenA106600Rows01984_02048
theorem screenA106600Block01920_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01920 screenA106600Boundary02048 screenA106600Rows01920_02048 :=
  screenA106600Block01920_01984.append screenA106600Block01984_02048

def screenA106600Rows01792_02048 : List CellEndpoint := screenA106600Rows01792_01920++screenA106600Rows01920_02048
theorem screenA106600Block01792_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01792 screenA106600Boundary02048 screenA106600Rows01792_02048 :=
  screenA106600Block01792_01920.append screenA106600Block01920_02048

def screenA106600Rows01536_02048 : List CellEndpoint := screenA106600Rows01536_01792++screenA106600Rows01792_02048
theorem screenA106600Block01536_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01536 screenA106600Boundary02048 screenA106600Rows01536_02048 :=
  screenA106600Block01536_01792.append screenA106600Block01792_02048

end V8.RealModel.ScreenGrid
