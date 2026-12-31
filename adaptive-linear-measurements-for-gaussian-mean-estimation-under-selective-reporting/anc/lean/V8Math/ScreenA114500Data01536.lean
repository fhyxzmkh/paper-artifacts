import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows01536_01568 : List CellEndpoint := [
  ⟨4238439,4479188⟩,
  ⟨4238147,4478910⟩,
  ⟨4237855,4478632⟩,
  ⟨4237563,4478355⟩,
  ⟨4237271,4478077⟩,
  ⟨4236980,4477800⟩,
  ⟨4236689,4477523⟩,
  ⟨4236398,4477246⟩,
  ⟨4236107,4476969⟩,
  ⟨4235816,4476693⟩,
  ⟨4235525,4476416⟩,
  ⟨4235235,4476140⟩,
  ⟨4234945,4475864⟩,
  ⟨4234655,4475588⟩,
  ⟨4234365,4475312⟩,
  ⟨4234075,4475037⟩,
  ⟨4233786,4474761⟩,
  ⟨4233496,4474486⟩,
  ⟨4233207,4474211⟩,
  ⟨4232918,4473936⟩,
  ⟨4232629,4473661⟩,
  ⟨4232340,4473387⟩,
  ⟨4232052,4473112⟩,
  ⟨4231763,4472838⟩,
  ⟨4231475,4472564⟩,
  ⟨4231187,4472290⟩,
  ⟨4230899,4472016⟩,
  ⟨4230612,4471742⟩,
  ⟨4230324,4471469⟩,
  ⟨4230037,4471196⟩,
  ⟨4229749,4470922⟩,
  ⟨4229462,4470649⟩
]

theorem screenA114500Block01536_01568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01536 screenA114500Boundary01568 screenA114500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1536 screenA114500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01568_01600 : List CellEndpoint := [
  ⟨4229176,4470376⟩,
  ⟨4228889,4470104⟩,
  ⟨4228602,4469831⟩,
  ⟨4228316,4469559⟩,
  ⟨4228030,4469287⟩,
  ⟨4227744,4469014⟩,
  ⟨4227458,4468743⟩,
  ⟨4227172,4468471⟩,
  ⟨4226886,4468199⟩,
  ⟨4226601,4467928⟩,
  ⟨4226316,4467656⟩,
  ⟨4226031,4467385⟩,
  ⟨4225746,4467114⟩,
  ⟨4225461,4466844⟩,
  ⟨4225176,4466573⟩,
  ⟨4224892,4466302⟩,
  ⟨4224608,4466032⟩,
  ⟨4224324,4465762⟩,
  ⟨4224040,4465492⟩,
  ⟨4223756,4465222⟩,
  ⟨4223472,4464952⟩,
  ⟨4223189,4464683⟩,
  ⟨4222906,4464413⟩,
  ⟨4222622,4464144⟩,
  ⟨4222339,4463875⟩,
  ⟨4222057,4463606⟩,
  ⟨4221774,4463337⟩,
  ⟨4221491,4463068⟩,
  ⟨4221209,4462800⟩,
  ⟨4220927,4462532⟩,
  ⟨4220645,4462263⟩,
  ⟨4220363,4461995⟩
]

theorem screenA114500Block01568_01600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01568 screenA114500Boundary01600 screenA114500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1568 screenA114500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01600_01632 : List CellEndpoint := [
  ⟨4220081,4461727⟩,
  ⟨4219800,4461460⟩,
  ⟨4219518,4461192⟩,
  ⟨4219237,4460925⟩,
  ⟨4218956,4460657⟩,
  ⟨4218675,4460390⟩,
  ⟨4218394,4460123⟩,
  ⟨4218114,4459857⟩,
  ⟨4217833,4459590⟩,
  ⟨4217553,4459323⟩,
  ⟨4217273,4459057⟩,
  ⟨4216993,4458791⟩,
  ⟨4216713,4458525⟩,
  ⟨4216434,4458259⟩,
  ⟨4216154,4457993⟩,
  ⟨4215875,4457727⟩,
  ⟨4215596,4457462⟩,
  ⟨4215317,4457197⟩,
  ⟨4215038,4456931⟩,
  ⟨4214759,4456666⟩,
  ⟨4214480,4456402⟩,
  ⟨4214202,4456137⟩,
  ⟨4213924,4455872⟩,
  ⟨4213646,4455608⟩,
  ⟨4213368,4455344⟩,
  ⟨4213090,4455079⟩,
  ⟨4212812,4454816⟩,
  ⟨4212535,4454552⟩,
  ⟨4212258,4454288⟩,
  ⟨4211980,4454024⟩,
  ⟨4211703,4453761⟩,
  ⟨4211427,4453498⟩
]

theorem screenA114500Block01600_01632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01600 screenA114500Boundary01632 screenA114500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1600 screenA114500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01632_01664 : List CellEndpoint := [
  ⟨4211150,4453235⟩,
  ⟨4210873,4452972⟩,
  ⟨4210597,4452709⟩,
  ⟨4210321,4452446⟩,
  ⟨4210044,4452184⟩,
  ⟨4209769,4451922⟩,
  ⟨4209493,4451659⟩,
  ⟨4209217,4451397⟩,
  ⟨4208942,4451135⟩,
  ⟨4208666,4450874⟩,
  ⟨4208391,4450612⟩,
  ⟨4208116,4450350⟩,
  ⟨4207841,4450089⟩,
  ⟨4207566,4449828⟩,
  ⟨4207292,4449567⟩,
  ⟨4207017,4449306⟩,
  ⟨4206743,4449045⟩,
  ⟨4206469,4448785⟩,
  ⟨4206195,4448524⟩,
  ⟨4205921,4448264⟩,
  ⟨4205647,4448004⟩,
  ⟨4205374,4447744⟩,
  ⟨4205101,4447484⟩,
  ⟨4204827,4447224⟩,
  ⟨4204554,4446964⟩,
  ⟨4204281,4446705⟩,
  ⟨4204008,4446446⟩,
  ⟨4203736,4446186⟩,
  ⟨4203463,4445927⟩,
  ⟨4203191,4445668⟩,
  ⟨4202919,4445410⟩,
  ⟨4202647,4445151⟩
]

theorem screenA114500Block01632_01664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01632 screenA114500Boundary01664 screenA114500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1632 screenA114500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01664_01696 : List CellEndpoint := [
  ⟨4202375,4444893⟩,
  ⟨4202103,4444634⟩,
  ⟨4201831,4444376⟩,
  ⟨4201560,4444118⟩,
  ⟨4201289,4443860⟩,
  ⟨4201017,4443602⟩,
  ⟨4200746,4443345⟩,
  ⟨4200476,4443087⟩,
  ⟨4200205,4442830⟩,
  ⟨4199934,4442573⟩,
  ⟨4199664,4442316⟩,
  ⟨4199394,4442059⟩,
  ⟨4199123,4441802⟩,
  ⟨4198853,4441545⟩,
  ⟨4198583,4441289⟩,
  ⟨4198314,4441032⟩,
  ⟨4198044,4440776⟩,
  ⟨4197775,4440520⟩,
  ⟨4197505,4440264⟩,
  ⟨4197236,4440008⟩,
  ⟨4196967,4439753⟩,
  ⟨4196699,4439497⟩,
  ⟨4196430,4439242⟩,
  ⟨4196161,4438986⟩,
  ⟨4195893,4438731⟩,
  ⟨4195625,4438476⟩,
  ⟨4195356,4438221⟩,
  ⟨4195088,4437967⟩,
  ⟨4194821,4437712⟩,
  ⟨4194553,4437458⟩,
  ⟨4194285,4437203⟩,
  ⟨4194018,4436949⟩
]

theorem screenA114500Block01664_01696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01664 screenA114500Boundary01696 screenA114500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1664 screenA114500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01696_01728 : List CellEndpoint := [
  ⟨4193751,4436695⟩,
  ⟨4193483,4436441⟩,
  ⟨4193216,4436188⟩,
  ⟨4192950,4435934⟩,
  ⟨4192683,4435681⟩,
  ⟨4192416,4435427⟩,
  ⟨4192150,4435174⟩,
  ⟨4191884,4434921⟩,
  ⟨4191618,4434668⟩,
  ⟨4191351,4434415⟩,
  ⟨4191086,4434163⟩,
  ⟨4190820,4433910⟩,
  ⟨4190554,4433658⟩,
  ⟨4190289,4433405⟩,
  ⟨4190024,4433153⟩,
  ⟨4189758,4432901⟩,
  ⟨4189493,4432649⟩,
  ⟨4189229,4432398⟩,
  ⟨4188964,4432146⟩,
  ⟨4188699,4431895⟩,
  ⟨4188435,4431643⟩,
  ⟨4188170,4431392⟩,
  ⟨4187906,4431141⟩,
  ⟨4187642,4430890⟩,
  ⟨4187378,4430639⟩,
  ⟨4187114,4430389⟩,
  ⟨4186851,4430138⟩,
  ⟨4186587,4429888⟩,
  ⟨4186324,4429637⟩,
  ⟨4186061,4429387⟩,
  ⟨4185798,4429137⟩,
  ⟨4185535,4428887⟩
]

theorem screenA114500Block01696_01728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01696 screenA114500Boundary01728 screenA114500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1696 screenA114500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01728_01760 : List CellEndpoint := [
  ⟨4185272,4428638⟩,
  ⟨4185009,4428388⟩,
  ⟨4184747,4428139⟩,
  ⟨4184484,4427889⟩,
  ⟨4184222,4427640⟩,
  ⟨4183960,4427391⟩,
  ⟨4183698,4427142⟩,
  ⟨4183436,4426893⟩,
  ⟨4183174,4426645⟩,
  ⟨4182913,4426396⟩,
  ⟨4182651,4426148⟩,
  ⟨4182390,4425899⟩,
  ⟨4182129,4425651⟩,
  ⟨4181868,4425403⟩,
  ⟨4181607,4425155⟩,
  ⟨4181346,4424907⟩,
  ⟨4181085,4424660⟩,
  ⟨4180825,4424412⟩,
  ⟨4180565,4424165⟩,
  ⟨4180304,4423918⟩,
  ⟨4180044,4423670⟩,
  ⟨4179784,4423423⟩,
  ⟨4179524,4423177⟩,
  ⟨4179265,4422930⟩,
  ⟨4179005,4422683⟩,
  ⟨4178746,4422437⟩,
  ⟨4178486,4422190⟩,
  ⟨4178227,4421944⟩,
  ⟨4177968,4421698⟩,
  ⟨4177709,4421452⟩,
  ⟨4177450,4421206⟩,
  ⟨4177192,4420960⟩
]

theorem screenA114500Block01728_01760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01728 screenA114500Boundary01760 screenA114500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1728 screenA114500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01760_01792 : List CellEndpoint := [
  ⟨4176933,4420715⟩,
  ⟨4176675,4420469⟩,
  ⟨4176417,4420224⟩,
  ⟨4176159,4419979⟩,
  ⟨4175901,4419734⟩,
  ⟨4175643,4419489⟩,
  ⟨4175385,4419244⟩,
  ⟨4175128,4418999⟩,
  ⟨4174870,4418755⟩,
  ⟨4174613,4418510⟩,
  ⟨4174356,4418266⟩,
  ⟨4174099,4418022⟩,
  ⟨4173842,4417778⟩,
  ⟨4173585,4417534⟩,
  ⟨4173328,4417290⟩,
  ⟨4173072,4417046⟩,
  ⟨4172815,4416802⟩,
  ⟨4172559,4416559⟩,
  ⟨4172303,4416316⟩,
  ⟨4172047,4416072⟩,
  ⟨4171791,4415829⟩,
  ⟨4171535,4415586⟩,
  ⟨4171279,4415344⟩,
  ⟨4171024,4415101⟩,
  ⟨4170769,4414858⟩,
  ⟨4170513,4414616⟩,
  ⟨4170258,4414374⟩,
  ⟨4170003,4414131⟩,
  ⟨4169748,4413889⟩,
  ⟨4169494,4413647⟩,
  ⟨4169239,4413405⟩,
  ⟨4168985,4413164⟩
]

theorem screenA114500Block01760_01792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01760 screenA114500Boundary01792 screenA114500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1760 screenA114500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01792_01824 : List CellEndpoint := [
  ⟨4168730,4412922⟩,
  ⟨4168476,4412681⟩,
  ⟨4168222,4412439⟩,
  ⟨4167968,4412198⟩,
  ⟨4167714,4411957⟩,
  ⟨4167460,4411716⟩,
  ⟨4167207,4411475⟩,
  ⟨4166953,4411234⟩,
  ⟨4166700,4410994⟩,
  ⟨4166447,4410753⟩,
  ⟨4166194,4410513⟩,
  ⟨4165941,4410273⟩,
  ⟨4165688,4410032⟩,
  ⟨4165435,4409792⟩,
  ⟨4165183,4409552⟩,
  ⟨4164930,4409313⟩,
  ⟨4164678,4409073⟩,
  ⟨4164426,4408834⟩,
  ⟨4164174,4408594⟩,
  ⟨4163922,4408355⟩,
  ⟨4163670,4408116⟩,
  ⟨4163418,4407877⟩,
  ⟨4163167,4407638⟩,
  ⟨4162915,4407399⟩,
  ⟨4162664,4407160⟩,
  ⟨4162413,4406922⟩,
  ⟨4162162,4406683⟩,
  ⟨4161911,4406445⟩,
  ⟨4161660,4406207⟩,
  ⟨4161409,4405968⟩,
  ⟨4161159,4405731⟩,
  ⟨4160908,4405493⟩
]

theorem screenA114500Block01792_01824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01792 screenA114500Boundary01824 screenA114500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1792 screenA114500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01824_01856 : List CellEndpoint := [
  ⟨4160658,4405255⟩,
  ⟨4160408,4405017⟩,
  ⟨4160158,4404780⟩,
  ⟨4159908,4404542⟩,
  ⟨4159658,4404305⟩,
  ⟨4159408,4404068⟩,
  ⟨4159159,4403831⟩,
  ⟨4158909,4403594⟩,
  ⟨4158660,4403357⟩,
  ⟨4158411,4403121⟩,
  ⟨4158162,4402884⟩,
  ⟨4157913,4402648⟩,
  ⟨4157664,4402411⟩,
  ⟨4157415,4402175⟩,
  ⟨4157166,4401939⟩,
  ⟨4156918,4401703⟩,
  ⟨4156670,4401467⟩,
  ⟨4156421,4401231⟩,
  ⟨4156173,4400996⟩,
  ⟨4155925,4400760⟩,
  ⟨4155677,4400525⟩,
  ⟨4155430,4400290⟩,
  ⟨4155182,4400054⟩,
  ⟨4154934,4399819⟩,
  ⟨4154687,4399584⟩,
  ⟨4154440,4399350⟩,
  ⟨4154193,4399115⟩,
  ⟨4153946,4398880⟩,
  ⟨4153699,4398646⟩,
  ⟨4153452,4398412⟩,
  ⟨4153205,4398177⟩,
  ⟨4152959,4397943⟩
]

theorem screenA114500Block01824_01856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01824 screenA114500Boundary01856 screenA114500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1824 screenA114500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01856_01888 : List CellEndpoint := [
  ⟨4152712,4397709⟩,
  ⟨4152466,4397475⟩,
  ⟨4152220,4397242⟩,
  ⟨4151974,4397008⟩,
  ⟨4151728,4396774⟩,
  ⟨4151482,4396541⟩,
  ⟨4151236,4396308⟩,
  ⟨4150990,4396074⟩,
  ⟨4150745,4395841⟩,
  ⟨4150500,4395608⟩,
  ⟨4150254,4395375⟩,
  ⟨4150009,4395143⟩,
  ⟨4149764,4394910⟩,
  ⟨4149519,4394677⟩,
  ⟨4149275,4394445⟩,
  ⟨4149030,4394213⟩,
  ⟨4148785,4393981⟩,
  ⟨4148541,4393749⟩,
  ⟨4148297,4393517⟩,
  ⟨4148052,4393285⟩,
  ⟨4147808,4393053⟩,
  ⟨4147564,4392821⟩,
  ⟨4147321,4392590⟩,
  ⟨4147077,4392358⟩,
  ⟨4146833,4392127⟩,
  ⟨4146590,4391896⟩,
  ⟨4146346,4391665⟩,
  ⟨4146103,4391434⟩,
  ⟨4145860,4391203⟩,
  ⟨4145617,4390972⟩,
  ⟨4145374,4390742⟩,
  ⟨4145131,4390511⟩
]

theorem screenA114500Block01856_01888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01856 screenA114500Boundary01888 screenA114500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1856 screenA114500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01888_01920 : List CellEndpoint := [
  ⟨4144889,4390281⟩,
  ⟨4144646,4390051⟩,
  ⟨4144404,4389820⟩,
  ⟨4144161,4389590⟩,
  ⟨4143919,4389360⟩,
  ⟨4143677,4389131⟩,
  ⟨4143435,4388901⟩,
  ⟨4143193,4388671⟩,
  ⟨4142951,4388442⟩,
  ⟨4142710,4388212⟩,
  ⟨4142468,4387983⟩,
  ⟨4142227,4387754⟩,
  ⟨4141985,4387525⟩,
  ⟨4141744,4387296⟩,
  ⟨4141503,4387067⟩,
  ⟨4141262,4386838⟩,
  ⟨4141021,4386610⟩,
  ⟨4140781,4386381⟩,
  ⟨4140540,4386153⟩,
  ⟨4140300,4385924⟩,
  ⟨4140059,4385696⟩,
  ⟨4139819,4385468⟩,
  ⟨4139579,4385240⟩,
  ⟨4139339,4385012⟩,
  ⟨4139099,4384784⟩,
  ⟨4138859,4384557⟩,
  ⟨4138619,4384329⟩,
  ⟨4138380,4384102⟩,
  ⟨4138140,4383874⟩,
  ⟨4137901,4383647⟩,
  ⟨4137662,4383420⟩,
  ⟨4137422,4383193⟩
]

theorem screenA114500Block01888_01920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01888 screenA114500Boundary01920 screenA114500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1888 screenA114500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01920_01952 : List CellEndpoint := [
  ⟨4137183,4382966⟩,
  ⟨4136944,4382739⟩,
  ⟨4136706,4382513⟩,
  ⟨4136467,4382286⟩,
  ⟨4136228,4382060⟩,
  ⟨4135990,4381833⟩,
  ⟨4135752,4381607⟩,
  ⟨4135513,4381381⟩,
  ⟨4135275,4381155⟩,
  ⟨4135037,4380929⟩,
  ⟨4134799,4380703⟩,
  ⟨4134561,4380477⟩,
  ⟨4134324,4380252⟩,
  ⟨4134086,4380026⟩,
  ⟨4133849,4379801⟩,
  ⟨4133611,4379575⟩,
  ⟨4133374,4379350⟩,
  ⟨4133137,4379125⟩,
  ⟨4132900,4378900⟩,
  ⟨4132663,4378675⟩,
  ⟨4132426,4378451⟩,
  ⟨4132189,4378226⟩,
  ⟨4131953,4378001⟩,
  ⟨4131716,4377777⟩,
  ⟨4131480,4377553⟩,
  ⟨4131244,4377328⟩,
  ⟨4131007,4377104⟩,
  ⟨4130771,4376880⟩,
  ⟨4130535,4376656⟩,
  ⟨4130300,4376432⟩,
  ⟨4130064,4376209⟩,
  ⟨4129828,4375985⟩
]

theorem screenA114500Block01920_01952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01920 screenA114500Boundary01952 screenA114500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1920 screenA114500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01952_01984 : List CellEndpoint := [
  ⟨4129593,4375761⟩,
  ⟨4129357,4375538⟩,
  ⟨4129122,4375315⟩,
  ⟨4128887,4375092⟩,
  ⟨4128652,4374868⟩,
  ⟨4128417,4374645⟩,
  ⟨4128182,4374423⟩,
  ⟨4127947,4374200⟩,
  ⟨4127713,4373977⟩,
  ⟨4127478,4373754⟩,
  ⟨4127244,4373532⟩,
  ⟨4127009,4373310⟩,
  ⟨4126775,4373087⟩,
  ⟨4126541,4372865⟩,
  ⟨4126307,4372643⟩,
  ⟨4126073,4372421⟩,
  ⟨4125839,4372199⟩,
  ⟨4125606,4371977⟩,
  ⟨4125372,4371756⟩,
  ⟨4125139,4371534⟩,
  ⟨4124905,4371313⟩,
  ⟨4124672,4371091⟩,
  ⟨4124439,4370870⟩,
  ⟨4124206,4370649⟩,
  ⟨4123973,4370428⟩,
  ⟨4123740,4370207⟩,
  ⟨4123507,4369986⟩,
  ⟨4123275,4369765⟩,
  ⟨4123042,4369545⟩,
  ⟨4122810,4369324⟩,
  ⟨4122577,4369104⟩,
  ⟨4122345,4368884⟩
]

theorem screenA114500Block01952_01984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01952 screenA114500Boundary01984 screenA114500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1952 screenA114500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01984_02016 : List CellEndpoint := [
  ⟨4122113,4368663⟩,
  ⟨4121881,4368443⟩,
  ⟨4121649,4368223⟩,
  ⟨4121417,4368003⟩,
  ⟨4121186,4367783⟩,
  ⟨4120954,4367564⟩,
  ⟨4120723,4367344⟩,
  ⟨4120491,4367124⟩,
  ⟨4120260,4366905⟩,
  ⟨4120029,4366686⟩,
  ⟨4119798,4366466⟩,
  ⟨4119567,4366247⟩,
  ⟨4119336,4366028⟩,
  ⟨4119105,4365809⟩,
  ⟨4118875,4365590⟩,
  ⟨4118644,4365372⟩,
  ⟨4118414,4365153⟩,
  ⟨4118183,4364935⟩,
  ⟨4117953,4364716⟩,
  ⟨4117723,4364498⟩,
  ⟨4117493,4364280⟩,
  ⟨4117263,4364061⟩,
  ⟨4117033,4363843⟩,
  ⟨4116804,4363625⟩,
  ⟨4116574,4363408⟩,
  ⟨4116345,4363190⟩,
  ⟨4116115,4362972⟩,
  ⟨4115886,4362755⟩,
  ⟨4115657,4362537⟩,
  ⟨4115428,4362320⟩,
  ⟨4115199,4362103⟩,
  ⟨4114970,4361885⟩
]

theorem screenA114500Block01984_02016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01984 screenA114500Boundary02016 screenA114500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1984 screenA114500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02016_02048 : List CellEndpoint := [
  ⟨4114741,4361668⟩,
  ⟨4114512,4361451⟩,
  ⟨4114284,4361235⟩,
  ⟨4114055,4361018⟩,
  ⟨4113827,4360801⟩,
  ⟨4113599,4360585⟩,
  ⟨4113370,4360368⟩,
  ⟨4113142,4360152⟩,
  ⟨4112914,4359935⟩,
  ⟨4112687,4359719⟩,
  ⟨4112459,4359503⟩,
  ⟨4112231,4359287⟩,
  ⟨4112004,4359071⟩,
  ⟨4111776,4358855⟩,
  ⟨4111549,4358640⟩,
  ⟨4111321,4358424⟩,
  ⟨4111094,4358209⟩,
  ⟨4110867,4357993⟩,
  ⟨4110640,4357778⟩,
  ⟨4110413,4357563⟩,
  ⟨4110187,4357348⟩,
  ⟨4109960,4357133⟩,
  ⟨4109733,4356918⟩,
  ⟨4109507,4356703⟩,
  ⟨4109281,4356488⟩,
  ⟨4109054,4356273⟩,
  ⟨4108828,4356059⟩,
  ⟨4108602,4355844⟩,
  ⟨4108376,4355630⟩,
  ⟨4108150,4355416⟩,
  ⟨4107924,4355202⟩,
  ⟨4107699,4354988⟩
]

theorem screenA114500Block02016_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02016 screenA114500Boundary02048 screenA114500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2016 screenA114500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01536_01600 : List CellEndpoint := screenA114500Rows01536_01568++screenA114500Rows01568_01600
theorem screenA114500Block01536_01600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01536 screenA114500Boundary01600 screenA114500Rows01536_01600 :=
  screenA114500Block01536_01568.append screenA114500Block01568_01600

def screenA114500Rows01600_01664 : List CellEndpoint := screenA114500Rows01600_01632++screenA114500Rows01632_01664
theorem screenA114500Block01600_01664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01600 screenA114500Boundary01664 screenA114500Rows01600_01664 :=
  screenA114500Block01600_01632.append screenA114500Block01632_01664

def screenA114500Rows01536_01664 : List CellEndpoint := screenA114500Rows01536_01600++screenA114500Rows01600_01664
theorem screenA114500Block01536_01664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01536 screenA114500Boundary01664 screenA114500Rows01536_01664 :=
  screenA114500Block01536_01600.append screenA114500Block01600_01664

def screenA114500Rows01664_01728 : List CellEndpoint := screenA114500Rows01664_01696++screenA114500Rows01696_01728
theorem screenA114500Block01664_01728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01664 screenA114500Boundary01728 screenA114500Rows01664_01728 :=
  screenA114500Block01664_01696.append screenA114500Block01696_01728

def screenA114500Rows01728_01792 : List CellEndpoint := screenA114500Rows01728_01760++screenA114500Rows01760_01792
theorem screenA114500Block01728_01792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01728 screenA114500Boundary01792 screenA114500Rows01728_01792 :=
  screenA114500Block01728_01760.append screenA114500Block01760_01792

def screenA114500Rows01664_01792 : List CellEndpoint := screenA114500Rows01664_01728++screenA114500Rows01728_01792
theorem screenA114500Block01664_01792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01664 screenA114500Boundary01792 screenA114500Rows01664_01792 :=
  screenA114500Block01664_01728.append screenA114500Block01728_01792

def screenA114500Rows01536_01792 : List CellEndpoint := screenA114500Rows01536_01664++screenA114500Rows01664_01792
theorem screenA114500Block01536_01792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01536 screenA114500Boundary01792 screenA114500Rows01536_01792 :=
  screenA114500Block01536_01664.append screenA114500Block01664_01792

def screenA114500Rows01792_01856 : List CellEndpoint := screenA114500Rows01792_01824++screenA114500Rows01824_01856
theorem screenA114500Block01792_01856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01792 screenA114500Boundary01856 screenA114500Rows01792_01856 :=
  screenA114500Block01792_01824.append screenA114500Block01824_01856

def screenA114500Rows01856_01920 : List CellEndpoint := screenA114500Rows01856_01888++screenA114500Rows01888_01920
theorem screenA114500Block01856_01920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01856 screenA114500Boundary01920 screenA114500Rows01856_01920 :=
  screenA114500Block01856_01888.append screenA114500Block01888_01920

def screenA114500Rows01792_01920 : List CellEndpoint := screenA114500Rows01792_01856++screenA114500Rows01856_01920
theorem screenA114500Block01792_01920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01792 screenA114500Boundary01920 screenA114500Rows01792_01920 :=
  screenA114500Block01792_01856.append screenA114500Block01856_01920

def screenA114500Rows01920_01984 : List CellEndpoint := screenA114500Rows01920_01952++screenA114500Rows01952_01984
theorem screenA114500Block01920_01984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01920 screenA114500Boundary01984 screenA114500Rows01920_01984 :=
  screenA114500Block01920_01952.append screenA114500Block01952_01984

def screenA114500Rows01984_02048 : List CellEndpoint := screenA114500Rows01984_02016++screenA114500Rows02016_02048
theorem screenA114500Block01984_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01984 screenA114500Boundary02048 screenA114500Rows01984_02048 :=
  screenA114500Block01984_02016.append screenA114500Block02016_02048

def screenA114500Rows01920_02048 : List CellEndpoint := screenA114500Rows01920_01984++screenA114500Rows01984_02048
theorem screenA114500Block01920_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01920 screenA114500Boundary02048 screenA114500Rows01920_02048 :=
  screenA114500Block01920_01984.append screenA114500Block01984_02048

def screenA114500Rows01792_02048 : List CellEndpoint := screenA114500Rows01792_01920++screenA114500Rows01920_02048
theorem screenA114500Block01792_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01792 screenA114500Boundary02048 screenA114500Rows01792_02048 :=
  screenA114500Block01792_01920.append screenA114500Block01920_02048

def screenA114500Rows01536_02048 : List CellEndpoint := screenA114500Rows01536_01792++screenA114500Rows01792_02048
theorem screenA114500Block01536_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01536 screenA114500Boundary02048 screenA114500Rows01536_02048 :=
  screenA114500Block01536_01792.append screenA114500Block01792_02048

end V8.RealModel.ScreenGrid
