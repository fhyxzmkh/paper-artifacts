import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows01536_01568 : List CellEndpoint := [
  ⟨4260983,4500626⟩,
  ⟨4260693,4500349⟩,
  ⟨4260402,4500073⟩,
  ⟨4260112,4499796⟩,
  ⟨4259822,4499520⟩,
  ⟨4259532,4499244⟩,
  ⟨4259242,4498968⟩,
  ⟨4258952,4498693⟩,
  ⟨4258663,4498417⟩,
  ⟨4258373,4498142⟩,
  ⟨4258084,4497867⟩,
  ⟨4257795,4497592⟩,
  ⟨4257506,4497317⟩,
  ⟨4257218,4497042⟩,
  ⟨4256929,4496768⟩,
  ⟨4256641,4496493⟩,
  ⟨4256353,4496219⟩,
  ⟨4256065,4495945⟩,
  ⟨4255777,4495671⟩,
  ⟨4255489,4495397⟩,
  ⟨4255202,4495124⟩,
  ⟨4254914,4494850⟩,
  ⟨4254627,4494577⟩,
  ⟨4254340,4494304⟩,
  ⟨4254053,4494031⟩,
  ⟨4253767,4493758⟩,
  ⟨4253480,4493486⟩,
  ⟨4253194,4493213⟩,
  ⟨4252908,4492941⟩,
  ⟨4252622,4492669⟩,
  ⟨4252336,4492397⟩,
  ⟨4252050,4492125⟩
]

theorem screenA125000Block01536_01568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01536 screenA125000Boundary01568 screenA125000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1536 screenA125000Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01568_01600 : List CellEndpoint := [
  ⟨4251765,4491853⟩,
  ⟨4251480,4491582⟩,
  ⟨4251194,4491310⟩,
  ⟨4250909,4491039⟩,
  ⟨4250625,4490768⟩,
  ⟨4250340,4490497⟩,
  ⟨4250055,4490226⟩,
  ⟨4249771,4489956⟩,
  ⟨4249487,4489685⟩,
  ⟨4249203,4489415⟩,
  ⟨4248919,4489145⟩,
  ⟨4248635,4488875⟩,
  ⟨4248352,4488605⟩,
  ⟨4248068,4488336⟩,
  ⟨4247785,4488066⟩,
  ⟨4247502,4487797⟩,
  ⟨4247219,4487528⟩,
  ⟨4246937,4487259⟩,
  ⟨4246654,4486990⟩,
  ⟨4246372,4486721⟩,
  ⟨4246089,4486453⟩,
  ⟨4245807,4486184⟩,
  ⟨4245525,4485916⟩,
  ⟨4245244,4485648⟩,
  ⟨4244962,4485380⟩,
  ⟨4244680,4485112⟩,
  ⟨4244399,4484845⟩,
  ⟨4244118,4484577⟩,
  ⟨4243837,4484310⟩,
  ⟨4243556,4484043⟩,
  ⟨4243276,4483776⟩,
  ⟨4242995,4483509⟩
]

theorem screenA125000Block01568_01600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01568 screenA125000Boundary01600 screenA125000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1568 screenA125000Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01600_01632 : List CellEndpoint := [
  ⟨4242715,4483242⟩,
  ⟨4242435,4482976⟩,
  ⟨4242155,4482709⟩,
  ⟨4241875,4482443⟩,
  ⟨4241595,4482177⟩,
  ⟨4241316,4481911⟩,
  ⟨4241036,4481645⟩,
  ⟨4240757,4481380⟩,
  ⟨4240478,4481114⟩,
  ⟨4240199,4480849⟩,
  ⟨4239920,4480584⟩,
  ⟨4239642,4480319⟩,
  ⟨4239363,4480054⟩,
  ⟨4239085,4479789⟩,
  ⟨4238807,4479524⟩,
  ⟨4238529,4479260⟩,
  ⟨4238251,4478996⟩,
  ⟨4237973,4478731⟩,
  ⟨4237696,4478467⟩,
  ⟨4237418,4478204⟩,
  ⟨4237141,4477940⟩,
  ⟨4236864,4477676⟩,
  ⟨4236587,4477413⟩,
  ⟨4236311,4477150⟩,
  ⟨4236034,4476887⟩,
  ⟨4235757,4476624⟩,
  ⟨4235481,4476361⟩,
  ⟨4235205,4476098⟩,
  ⟨4234929,4475836⟩,
  ⟨4234653,4475573⟩,
  ⟨4234378,4475311⟩,
  ⟨4234102,4475049⟩
]

theorem screenA125000Block01600_01632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01600 screenA125000Boundary01632 screenA125000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1600 screenA125000Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01632_01664 : List CellEndpoint := [
  ⟨4233827,4474787⟩,
  ⟨4233552,4474525⟩,
  ⟨4233276,4474264⟩,
  ⟨4233002,4474002⟩,
  ⟨4232727,4473741⟩,
  ⟨4232452,4473480⟩,
  ⟨4232178,4473219⟩,
  ⟨4231903,4472958⟩,
  ⟨4231629,4472697⟩,
  ⟨4231355,4472436⟩,
  ⟨4231082,4472176⟩,
  ⟨4230808,4471916⟩,
  ⟨4230534,4471655⟩,
  ⟨4230261,4471395⟩,
  ⟨4229988,4471135⟩,
  ⟨4229715,4470876⟩,
  ⟨4229442,4470616⟩,
  ⟨4229169,4470357⟩,
  ⟨4228896,4470097⟩,
  ⟨4228624,4469838⟩,
  ⟨4228351,4469579⟩,
  ⟨4228079,4469320⟩,
  ⟨4227807,4469061⟩,
  ⟨4227535,4468803⟩,
  ⟨4227263,4468544⟩,
  ⟨4226992,4468286⟩,
  ⟨4226720,4468028⟩,
  ⟨4226449,4467770⟩,
  ⟨4226178,4467512⟩,
  ⟨4225907,4467254⟩,
  ⟨4225636,4466997⟩,
  ⟨4225365,4466739⟩
]

theorem screenA125000Block01632_01664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01632 screenA125000Boundary01664 screenA125000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1632 screenA125000Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01664_01696 : List CellEndpoint := [
  ⟨4225095,4466482⟩,
  ⟨4224824,4466225⟩,
  ⟨4224554,4465968⟩,
  ⟨4224284,4465711⟩,
  ⟨4224014,4465454⟩,
  ⟨4223744,4465197⟩,
  ⟨4223474,4464941⟩,
  ⟨4223205,4464684⟩,
  ⟨4222935,4464428⟩,
  ⟨4222666,4464172⟩,
  ⟨4222397,4463916⟩,
  ⟨4222128,4463661⟩,
  ⟨4221859,4463405⟩,
  ⟨4221590,4463149⟩,
  ⟨4221322,4462894⟩,
  ⟨4221054,4462639⟩,
  ⟨4220785,4462384⟩,
  ⟨4220517,4462129⟩,
  ⟨4220249,4461874⟩,
  ⟨4219981,4461619⟩,
  ⟨4219714,4461365⟩,
  ⟨4219446,4461110⟩,
  ⟨4219179,4460856⟩,
  ⟨4218912,4460602⟩,
  ⟨4218644,4460348⟩,
  ⟨4218377,4460094⟩,
  ⟨4218111,4459840⟩,
  ⟨4217844,4459587⟩,
  ⟨4217577,4459333⟩,
  ⟨4217311,4459080⟩,
  ⟨4217045,4458827⟩,
  ⟨4216779,4458574⟩
]

theorem screenA125000Block01664_01696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01664 screenA125000Boundary01696 screenA125000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1664 screenA125000Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01696_01728 : List CellEndpoint := [
  ⟨4216513,4458321⟩,
  ⟨4216247,4458068⟩,
  ⟨4215981,4457816⟩,
  ⟨4215716,4457563⟩,
  ⟨4215450,4457311⟩,
  ⟨4215185,4457059⟩,
  ⟨4214920,4456806⟩,
  ⟨4214655,4456555⟩,
  ⟨4214390,4456303⟩,
  ⟨4214125,4456051⟩,
  ⟨4213861,4455799⟩,
  ⟨4213596,4455548⟩,
  ⟨4213332,4455297⟩,
  ⟨4213068,4455046⟩,
  ⟨4212804,4454795⟩,
  ⟨4212540,4454544⟩,
  ⟨4212276,4454293⟩,
  ⟨4212013,4454042⟩,
  ⟨4211749,4453792⟩,
  ⟨4211486,4453542⟩,
  ⟨4211223,4453291⟩,
  ⟨4210960,4453041⟩,
  ⟨4210697,4452791⟩,
  ⟨4210434,4452542⟩,
  ⟨4210172,4452292⟩,
  ⟨4209909,4452042⟩,
  ⟨4209647,4451793⟩,
  ⟨4209385,4451544⟩,
  ⟨4209123,4451295⟩,
  ⟨4208861,4451046⟩,
  ⟨4208599,4450797⟩,
  ⟨4208337,4450548⟩
]

theorem screenA125000Block01696_01728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01696 screenA125000Boundary01728 screenA125000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1696 screenA125000Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01728_01760 : List CellEndpoint := [
  ⟨4208076,4450299⟩,
  ⟨4207814,4450051⟩,
  ⟨4207553,4449802⟩,
  ⟨4207292,4449554⟩,
  ⟨4207031,4449306⟩,
  ⟨4206770,4449058⟩,
  ⟨4206509,4448810⟩,
  ⟨4206249,4448563⟩,
  ⟨4205988,4448315⟩,
  ⟨4205728,4448068⟩,
  ⟨4205468,4447820⟩,
  ⟨4205208,4447573⟩,
  ⟨4204948,4447326⟩,
  ⟨4204688,4447079⟩,
  ⟨4204429,4446832⟩,
  ⟨4204169,4446586⟩,
  ⟨4203910,4446339⟩,
  ⟨4203651,4446093⟩,
  ⟨4203392,4445846⟩,
  ⟨4203133,4445600⟩,
  ⟨4202874,4445354⟩,
  ⟨4202615,4445108⟩,
  ⟨4202357,4444863⟩,
  ⟨4202098,4444617⟩,
  ⟨4201840,4444371⟩,
  ⟨4201582,4444126⟩,
  ⟨4201324,4443881⟩,
  ⟨4201066,4443636⟩,
  ⟨4200808,4443391⟩,
  ⟨4200550,4443146⟩,
  ⟨4200293,4442901⟩,
  ⟨4200036,4442656⟩
]

theorem screenA125000Block01728_01760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01728 screenA125000Boundary01760 screenA125000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1728 screenA125000Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01760_01792 : List CellEndpoint := [
  ⟨4199778,4442412⟩,
  ⟨4199521,4442168⟩,
  ⟨4199264,4441923⟩,
  ⟨4199008,4441679⟩,
  ⟨4198751,4441435⟩,
  ⟨4198494,4441191⟩,
  ⟨4198238,4440948⟩,
  ⟨4197982,4440704⟩,
  ⟨4197725,4440461⟩,
  ⟨4197469,4440217⟩,
  ⟨4197213,4439974⟩,
  ⟨4196958,4439731⟩,
  ⟨4196702,4439488⟩,
  ⟨4196446,4439245⟩,
  ⟨4196191,4439002⟩,
  ⟨4195936,4438760⟩,
  ⟨4195681,4438517⟩,
  ⟨4195426,4438275⟩,
  ⟨4195171,4438033⟩,
  ⟨4194916,4437790⟩,
  ⟨4194661,4437548⟩,
  ⟨4194407,4437307⟩,
  ⟨4194153,4437065⟩,
  ⟨4193898,4436823⟩,
  ⟨4193644,4436582⟩,
  ⟨4193390,4436340⟩,
  ⟨4193136,4436099⟩,
  ⟨4192883,4435858⟩,
  ⟨4192629,4435617⟩,
  ⟨4192376,4435376⟩,
  ⟨4192122,4435135⟩,
  ⟨4191869,4434895⟩
]

theorem screenA125000Block01760_01792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01760 screenA125000Boundary01792 screenA125000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1760 screenA125000Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01792_01824 : List CellEndpoint := [
  ⟨4191616,4434654⟩,
  ⟨4191363,4434414⟩,
  ⟨4191110,4434173⟩,
  ⟨4190858,4433933⟩,
  ⟨4190605,4433693⟩,
  ⟨4190352,4433453⟩,
  ⟨4190100,4433214⟩,
  ⟨4189848,4432974⟩,
  ⟨4189596,4432734⟩,
  ⟨4189344,4432495⟩,
  ⟨4189092,4432256⟩,
  ⟨4188840,4432017⟩,
  ⟨4188589,4431777⟩,
  ⟨4188337,4431539⟩,
  ⟨4188086,4431300⟩,
  ⟨4187835,4431061⟩,
  ⟨4187584,4430822⟩,
  ⟨4187333,4430584⟩,
  ⟨4187082,4430346⟩,
  ⟨4186831,4430107⟩,
  ⟨4186581,4429869⟩,
  ⟨4186330,4429631⟩,
  ⟨4186080,4429394⟩,
  ⟨4185830,4429156⟩,
  ⟨4185580,4428918⟩,
  ⟨4185330,4428681⟩,
  ⟨4185080,4428443⟩,
  ⟨4184830,4428206⟩,
  ⟨4184581,4427969⟩,
  ⟨4184331,4427732⟩,
  ⟨4184082,4427495⟩,
  ⟨4183833,4427258⟩
]

theorem screenA125000Block01792_01824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01792 screenA125000Boundary01824 screenA125000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1792 screenA125000Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01824_01856 : List CellEndpoint := [
  ⟨4183584,4427022⟩,
  ⟨4183335,4426785⟩,
  ⟨4183086,4426549⟩,
  ⟨4182837,4426312⟩,
  ⟨4182589,4426076⟩,
  ⟨4182340,4425840⟩,
  ⟨4182092,4425604⟩,
  ⟨4181844,4425368⟩,
  ⟨4181596,4425132⟩,
  ⟨4181348,4424897⟩,
  ⟨4181100,4424661⟩,
  ⟨4180852,4424426⟩,
  ⟨4180605,4424191⟩,
  ⟨4180357,4423956⟩,
  ⟨4180110,4423721⟩,
  ⟨4179862,4423486⟩,
  ⟨4179615,4423251⟩,
  ⟨4179368,4423016⟩,
  ⟨4179121,4422782⟩,
  ⟨4178875,4422547⟩,
  ⟨4178628,4422313⟩,
  ⟨4178381,4422079⟩,
  ⟨4178135,4421844⟩,
  ⟨4177889,4421611⟩,
  ⟨4177643,4421377⟩,
  ⟨4177397,4421143⟩,
  ⟨4177151,4420909⟩,
  ⟨4176905,4420676⟩,
  ⟨4176659,4420442⟩,
  ⟨4176414,4420209⟩,
  ⟨4176168,4419976⟩,
  ⟨4175923,4419743⟩
]

theorem screenA125000Block01824_01856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01824 screenA125000Boundary01856 screenA125000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1824 screenA125000Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01856_01888 : List CellEndpoint := [
  ⟨4175678,4419510⟩,
  ⟨4175433,4419277⟩,
  ⟨4175188,4419044⟩,
  ⟨4174943,4418812⟩,
  ⟨4174698,4418579⟩,
  ⟨4174453,4418347⟩,
  ⟨4174209,4418115⟩,
  ⟨4173965,4417882⟩,
  ⟨4173720,4417650⟩,
  ⟨4173476,4417418⟩,
  ⟨4173232,4417187⟩,
  ⟨4172988,4416955⟩,
  ⟨4172744,4416723⟩,
  ⟨4172501,4416492⟩,
  ⟨4172257,4416261⟩,
  ⟨4172014,4416029⟩,
  ⟨4171770,4415798⟩,
  ⟨4171527,4415567⟩,
  ⟨4171284,4415336⟩,
  ⟨4171041,4415105⟩,
  ⟨4170798,4414875⟩,
  ⟨4170556,4414644⟩,
  ⟨4170313,4414414⟩,
  ⟨4170071,4414183⟩,
  ⟨4169828,4413953⟩,
  ⟨4169586,4413723⟩,
  ⟨4169344,4413493⟩,
  ⟨4169102,4413263⟩,
  ⟨4168860,4413033⟩,
  ⟨4168618,4412804⟩,
  ⟨4168376,4412574⟩,
  ⟨4168135,4412345⟩
]

theorem screenA125000Block01856_01888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01856 screenA125000Boundary01888 screenA125000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1856 screenA125000Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01888_01920 : List CellEndpoint := [
  ⟨4167893,4412115⟩,
  ⟨4167652,4411886⟩,
  ⟨4167411,4411657⟩,
  ⟨4167170,4411428⟩,
  ⟨4166929,4411199⟩,
  ⟨4166688,4410970⟩,
  ⟨4166447,4410741⟩,
  ⟨4166206,4410513⟩,
  ⟨4165966,4410284⟩,
  ⟨4165725,4410056⟩,
  ⟨4165485,4409828⟩,
  ⟨4165245,4409600⟩,
  ⟨4165005,4409372⟩,
  ⟨4164765,4409144⟩,
  ⟨4164525,4408916⟩,
  ⟨4164285,4408688⟩,
  ⟨4164046,4408461⟩,
  ⟨4163806,4408233⟩,
  ⟨4163567,4408006⟩,
  ⟨4163327,4407778⟩,
  ⟨4163088,4407551⟩,
  ⟨4162849,4407324⟩,
  ⟨4162610,4407097⟩,
  ⟨4162371,4406870⟩,
  ⟨4162133,4406644⟩,
  ⟨4161894,4406417⟩,
  ⟨4161655,4406191⟩,
  ⟨4161417,4405964⟩,
  ⟨4161179,4405738⟩,
  ⟨4160941,4405512⟩,
  ⟨4160703,4405286⟩,
  ⟨4160465,4405060⟩
]

theorem screenA125000Block01888_01920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01888 screenA125000Boundary01920 screenA125000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1888 screenA125000Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01920_01952 : List CellEndpoint := [
  ⟨4160227,4404834⟩,
  ⟨4159989,4404608⟩,
  ⟨4159751,4404382⟩,
  ⟨4159514,4404157⟩,
  ⟨4159277,4403931⟩,
  ⟨4159039,4403706⟩,
  ⟨4158802,4403481⟩,
  ⟨4158565,4403256⟩,
  ⟨4158328,4403031⟩,
  ⟨4158091,4402806⟩,
  ⟨4157855,4402581⟩,
  ⟨4157618,4402356⟩,
  ⟨4157381,4402132⟩,
  ⟨4157145,4401907⟩,
  ⟨4156909,4401683⟩,
  ⟨4156673,4401458⟩,
  ⟨4156437,4401234⟩,
  ⟨4156201,4401010⟩,
  ⟨4155965,4400786⟩,
  ⟨4155729,4400562⟩,
  ⟨4155493,4400339⟩,
  ⟨4155258,4400115⟩,
  ⟨4155022,4399891⟩,
  ⟨4154787,4399668⟩,
  ⟨4154552,4399445⟩,
  ⟨4154317,4399221⟩,
  ⟨4154082,4398998⟩,
  ⟨4153847,4398775⟩,
  ⟨4153612,4398552⟩,
  ⟨4153378,4398330⟩,
  ⟨4153143,4398107⟩,
  ⟨4152909,4397884⟩
]

theorem screenA125000Block01920_01952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01920 screenA125000Boundary01952 screenA125000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1920 screenA125000Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01952_01984 : List CellEndpoint := [
  ⟨4152674,4397662⟩,
  ⟨4152440,4397439⟩,
  ⟨4152206,4397217⟩,
  ⟨4151972,4396995⟩,
  ⟨4151738,4396773⟩,
  ⟨4151504,4396551⟩,
  ⟨4151271,4396329⟩,
  ⟨4151037,4396107⟩,
  ⟨4150804,4395886⟩,
  ⟨4150570,4395664⟩,
  ⟨4150337,4395443⟩,
  ⟨4150104,4395221⟩,
  ⟨4149871,4395000⟩,
  ⟨4149638,4394779⟩,
  ⟨4149405,4394558⟩,
  ⟨4149172,4394337⟩,
  ⟨4148940,4394116⟩,
  ⟨4148707,4393895⟩,
  ⟨4148475,4393674⟩,
  ⟨4148243,4393454⟩,
  ⟨4148010,4393233⟩,
  ⟨4147778,4393013⟩,
  ⟨4147546,4392793⟩,
  ⟨4147315,4392573⟩,
  ⟨4147083,4392353⟩,
  ⟨4146851,4392133⟩,
  ⟨4146620,4391913⟩,
  ⟨4146388,4391693⟩,
  ⟨4146157,4391474⟩,
  ⟨4145926,4391254⟩,
  ⟨4145694,4391035⟩,
  ⟨4145463,4390815⟩
]

theorem screenA125000Block01952_01984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01952 screenA125000Boundary01984 screenA125000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1952 screenA125000Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01984_02016 : List CellEndpoint := [
  ⟨4145232,4390596⟩,
  ⟨4145002,4390377⟩,
  ⟨4144771,4390158⟩,
  ⟨4144540,4389939⟩,
  ⟨4144310,4389720⟩,
  ⟨4144079,4389501⟩,
  ⟨4143849,4389283⟩,
  ⟨4143619,4389064⟩,
  ⟨4143389,4388846⟩,
  ⟨4143159,4388628⟩,
  ⟨4142929,4388409⟩,
  ⟨4142699,4388191⟩,
  ⟨4142470,4387973⟩,
  ⟨4142240,4387755⟩,
  ⟨4142011,4387537⟩,
  ⟨4141781,4387320⟩,
  ⟨4141552,4387102⟩,
  ⟨4141323,4386884⟩,
  ⟨4141094,4386667⟩,
  ⟨4140865,4386450⟩,
  ⟨4140636,4386232⟩,
  ⟨4140407,4386015⟩,
  ⟨4140179,4385798⟩,
  ⟨4139950,4385581⟩,
  ⟨4139722,4385364⟩,
  ⟨4139493,4385148⟩,
  ⟨4139265,4384931⟩,
  ⟨4139037,4384714⟩,
  ⟨4138809,4384498⟩,
  ⟨4138581,4384282⟩,
  ⟨4138353,4384065⟩,
  ⟨4138125,4383849⟩
]

theorem screenA125000Block01984_02016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01984 screenA125000Boundary02016 screenA125000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1984 screenA125000Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02016_02048 : List CellEndpoint := [
  ⟨4137898,4383633⟩,
  ⟨4137670,4383417⟩,
  ⟨4137443,4383201⟩,
  ⟨4137216,4382986⟩,
  ⟨4136988,4382770⟩,
  ⟨4136761,4382554⟩,
  ⟨4136534,4382339⟩,
  ⟨4136307,4382123⟩,
  ⟨4136080,4381908⟩,
  ⟨4135854,4381693⟩,
  ⟨4135627,4381478⟩,
  ⟨4135401,4381263⟩,
  ⟨4135174,4381048⟩,
  ⟨4134948,4380833⟩,
  ⟨4134722,4380618⟩,
  ⟨4134496,4380404⟩,
  ⟨4134270,4380189⟩,
  ⟨4134044,4379975⟩,
  ⟨4133818,4379761⟩,
  ⟨4133592,4379546⟩,
  ⟨4133367,4379332⟩,
  ⟨4133141,4379118⟩,
  ⟨4132916,4378904⟩,
  ⟨4132690,4378690⟩,
  ⟨4132465,4378477⟩,
  ⟨4132240,4378263⟩,
  ⟨4132015,4378049⟩,
  ⟨4131790,4377836⟩,
  ⟨4131565,4377623⟩,
  ⟨4131341,4377409⟩,
  ⟨4131116,4377196⟩,
  ⟨4130891,4376983⟩
]

theorem screenA125000Block02016_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02016 screenA125000Boundary02048 screenA125000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2016 screenA125000Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01536_01600 : List CellEndpoint := screenA125000Rows01536_01568++screenA125000Rows01568_01600
theorem screenA125000Block01536_01600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01536 screenA125000Boundary01600 screenA125000Rows01536_01600 :=
  screenA125000Block01536_01568.append screenA125000Block01568_01600

def screenA125000Rows01600_01664 : List CellEndpoint := screenA125000Rows01600_01632++screenA125000Rows01632_01664
theorem screenA125000Block01600_01664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01600 screenA125000Boundary01664 screenA125000Rows01600_01664 :=
  screenA125000Block01600_01632.append screenA125000Block01632_01664

def screenA125000Rows01536_01664 : List CellEndpoint := screenA125000Rows01536_01600++screenA125000Rows01600_01664
theorem screenA125000Block01536_01664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01536 screenA125000Boundary01664 screenA125000Rows01536_01664 :=
  screenA125000Block01536_01600.append screenA125000Block01600_01664

def screenA125000Rows01664_01728 : List CellEndpoint := screenA125000Rows01664_01696++screenA125000Rows01696_01728
theorem screenA125000Block01664_01728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01664 screenA125000Boundary01728 screenA125000Rows01664_01728 :=
  screenA125000Block01664_01696.append screenA125000Block01696_01728

def screenA125000Rows01728_01792 : List CellEndpoint := screenA125000Rows01728_01760++screenA125000Rows01760_01792
theorem screenA125000Block01728_01792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01728 screenA125000Boundary01792 screenA125000Rows01728_01792 :=
  screenA125000Block01728_01760.append screenA125000Block01760_01792

def screenA125000Rows01664_01792 : List CellEndpoint := screenA125000Rows01664_01728++screenA125000Rows01728_01792
theorem screenA125000Block01664_01792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01664 screenA125000Boundary01792 screenA125000Rows01664_01792 :=
  screenA125000Block01664_01728.append screenA125000Block01728_01792

def screenA125000Rows01536_01792 : List CellEndpoint := screenA125000Rows01536_01664++screenA125000Rows01664_01792
theorem screenA125000Block01536_01792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01536 screenA125000Boundary01792 screenA125000Rows01536_01792 :=
  screenA125000Block01536_01664.append screenA125000Block01664_01792

def screenA125000Rows01792_01856 : List CellEndpoint := screenA125000Rows01792_01824++screenA125000Rows01824_01856
theorem screenA125000Block01792_01856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01792 screenA125000Boundary01856 screenA125000Rows01792_01856 :=
  screenA125000Block01792_01824.append screenA125000Block01824_01856

def screenA125000Rows01856_01920 : List CellEndpoint := screenA125000Rows01856_01888++screenA125000Rows01888_01920
theorem screenA125000Block01856_01920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01856 screenA125000Boundary01920 screenA125000Rows01856_01920 :=
  screenA125000Block01856_01888.append screenA125000Block01888_01920

def screenA125000Rows01792_01920 : List CellEndpoint := screenA125000Rows01792_01856++screenA125000Rows01856_01920
theorem screenA125000Block01792_01920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01792 screenA125000Boundary01920 screenA125000Rows01792_01920 :=
  screenA125000Block01792_01856.append screenA125000Block01856_01920

def screenA125000Rows01920_01984 : List CellEndpoint := screenA125000Rows01920_01952++screenA125000Rows01952_01984
theorem screenA125000Block01920_01984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01920 screenA125000Boundary01984 screenA125000Rows01920_01984 :=
  screenA125000Block01920_01952.append screenA125000Block01952_01984

def screenA125000Rows01984_02048 : List CellEndpoint := screenA125000Rows01984_02016++screenA125000Rows02016_02048
theorem screenA125000Block01984_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01984 screenA125000Boundary02048 screenA125000Rows01984_02048 :=
  screenA125000Block01984_02016.append screenA125000Block02016_02048

def screenA125000Rows01920_02048 : List CellEndpoint := screenA125000Rows01920_01984++screenA125000Rows01984_02048
theorem screenA125000Block01920_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01920 screenA125000Boundary02048 screenA125000Rows01920_02048 :=
  screenA125000Block01920_01984.append screenA125000Block01984_02048

def screenA125000Rows01792_02048 : List CellEndpoint := screenA125000Rows01792_01920++screenA125000Rows01920_02048
theorem screenA125000Block01792_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01792 screenA125000Boundary02048 screenA125000Rows01792_02048 :=
  screenA125000Block01792_01920.append screenA125000Block01920_02048

def screenA125000Rows01536_02048 : List CellEndpoint := screenA125000Rows01536_01792++screenA125000Rows01792_02048
theorem screenA125000Block01536_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01536 screenA125000Boundary02048 screenA125000Rows01536_02048 :=
  screenA125000Block01536_01792.append screenA125000Block01792_02048

end V8.RealModel.ScreenGrid
