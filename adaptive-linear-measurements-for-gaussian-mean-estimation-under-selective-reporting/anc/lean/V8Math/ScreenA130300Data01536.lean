import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows01536_01568 : List CellEndpoint := [
  ⟨4270286,4509475⟩,
  ⟨4269996,4509199⟩,
  ⟨4269706,4508923⟩,
  ⟨4269417,4508647⟩,
  ⟨4269127,4508372⟩,
  ⟨4268838,4508096⟩,
  ⟨4268548,4507821⟩,
  ⟨4268259,4507546⟩,
  ⟨4267970,4507271⟩,
  ⟨4267682,4506996⟩,
  ⟨4267393,4506721⟩,
  ⟨4267105,4506446⟩,
  ⟨4266816,4506172⟩,
  ⟨4266528,4505898⟩,
  ⟨4266240,4505624⟩,
  ⟨4265953,4505350⟩,
  ⟨4265665,4505076⟩,
  ⟨4265378,4504803⟩,
  ⟨4265090,4504529⟩,
  ⟨4264803,4504256⟩,
  ⟨4264516,4503983⟩,
  ⟨4264230,4503710⟩,
  ⟨4263943,4503437⟩,
  ⟨4263657,4503165⟩,
  ⟨4263370,4502892⟩,
  ⟨4263084,4502620⟩,
  ⟨4262798,4502348⟩,
  ⟨4262513,4502076⟩,
  ⟨4262227,4501804⟩,
  ⟨4261942,4501532⟩,
  ⟨4261656,4501261⟩,
  ⟨4261371,4500989⟩
]

theorem screenA130300Block01536_01568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01536 screenA130300Boundary01568 screenA130300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1536 screenA130300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01568_01600 : List CellEndpoint := [
  ⟨4261086,4500718⟩,
  ⟨4260802,4500447⟩,
  ⟨4260517,4500176⟩,
  ⟨4260233,4499906⟩,
  ⟨4259948,4499635⟩,
  ⟨4259664,4499365⟩,
  ⟨4259380,4499095⟩,
  ⟨4259096,4498824⟩,
  ⟨4258813,4498555⟩,
  ⟨4258529,4498285⟩,
  ⟨4258246,4498015⟩,
  ⟨4257963,4497746⟩,
  ⟨4257680,4497476⟩,
  ⟨4257397,4497207⟩,
  ⟨4257115,4496938⟩,
  ⟨4256832,4496669⟩,
  ⟨4256550,4496401⟩,
  ⟨4256268,4496132⟩,
  ⟨4255986,4495864⟩,
  ⟨4255704,4495596⟩,
  ⟨4255422,4495328⟩,
  ⟨4255141,4495060⟩,
  ⟨4254859,4494792⟩,
  ⟨4254578,4494524⟩,
  ⟨4254297,4494257⟩,
  ⟨4254016,4493990⟩,
  ⟨4253735,4493723⟩,
  ⟨4253455,4493456⟩,
  ⟨4253174,4493189⟩,
  ⟨4252894,4492922⟩,
  ⟨4252614,4492656⟩,
  ⟨4252334,4492389⟩
]

theorem screenA130300Block01568_01600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01568 screenA130300Boundary01600 screenA130300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1568 screenA130300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01600_01632 : List CellEndpoint := [
  ⟨4252054,4492123⟩,
  ⟨4251775,4491857⟩,
  ⟨4251495,4491591⟩,
  ⟨4251216,4491325⟩,
  ⟨4250937,4491060⟩,
  ⟨4250658,4490794⟩,
  ⟨4250379,4490529⟩,
  ⟨4250100,4490264⟩,
  ⟨4249822,4489999⟩,
  ⟨4249544,4489734⟩,
  ⟨4249265,4489469⟩,
  ⟨4248987,4489205⟩,
  ⟨4248709,4488940⟩,
  ⟨4248432,4488676⟩,
  ⟨4248154,4488412⟩,
  ⟨4247877,4488148⟩,
  ⟨4247599,4487884⟩,
  ⟨4247322,4487620⟩,
  ⟨4247045,4487357⟩,
  ⟨4246769,4487093⟩,
  ⟨4246492,4486830⟩,
  ⟨4246215,4486567⟩,
  ⟨4245939,4486304⟩,
  ⟨4245663,4486042⟩,
  ⟨4245387,4485779⟩,
  ⟨4245111,4485516⟩,
  ⟨4244835,4485254⟩,
  ⟨4244560,4484992⟩,
  ⟨4244284,4484730⟩,
  ⟨4244009,4484468⟩,
  ⟨4243734,4484206⟩,
  ⟨4243459,4483945⟩
]

theorem screenA130300Block01600_01632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01600 screenA130300Boundary01632 screenA130300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1600 screenA130300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01632_01664 : List CellEndpoint := [
  ⟨4243184,4483683⟩,
  ⟨4242909,4483422⟩,
  ⟨4242635,4483161⟩,
  ⟨4242361,4482900⟩,
  ⟨4242086,4482639⟩,
  ⟨4241812,4482378⟩,
  ⟨4241538,4482118⟩,
  ⟨4241265,4481857⟩,
  ⟨4240991,4481597⟩,
  ⟨4240718,4481337⟩,
  ⟨4240444,4481077⟩,
  ⟨4240171,4480817⟩,
  ⟨4239898,4480557⟩,
  ⟨4239625,4480298⟩,
  ⟨4239353,4480038⟩,
  ⟨4239080,4479779⟩,
  ⟨4238808,4479520⟩,
  ⟨4238536,4479261⟩,
  ⟨4238263,4479002⟩,
  ⟨4237991,4478743⟩,
  ⟨4237720,4478485⟩,
  ⟨4237448,4478226⟩,
  ⟨4237176,4477968⟩,
  ⟨4236905,4477710⟩,
  ⟨4236634,4477452⟩,
  ⟨4236363,4477194⟩,
  ⟨4236092,4476936⟩,
  ⟨4235821,4476679⟩,
  ⟨4235551,4476421⟩,
  ⟨4235280,4476164⟩,
  ⟨4235010,4475907⟩,
  ⟨4234740,4475650⟩
]

theorem screenA130300Block01632_01664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01632 screenA130300Boundary01664 screenA130300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1632 screenA130300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01664_01696 : List CellEndpoint := [
  ⟨4234470,4475393⟩,
  ⟨4234200,4475136⟩,
  ⟨4233930,4474880⟩,
  ⟨4233660,4474623⟩,
  ⟨4233391,4474367⟩,
  ⟨4233122,4474111⟩,
  ⟨4232852,4473855⟩,
  ⟨4232583,4473599⟩,
  ⟨4232315,4473343⟩,
  ⟨4232046,4473088⟩,
  ⟨4231777,4472832⟩,
  ⟨4231509,4472577⟩,
  ⟨4231241,4472322⟩,
  ⟨4230972,4472067⟩,
  ⟨4230704,4471812⟩,
  ⟨4230437,4471557⟩,
  ⟨4230169,4471302⟩,
  ⟨4229901,4471048⟩,
  ⟨4229634,4470794⟩,
  ⟨4229367,4470539⟩,
  ⟨4229100,4470285⟩,
  ⟨4228833,4470031⟩,
  ⟨4228566,4469778⟩,
  ⟨4228299,4469524⟩,
  ⟨4228032,4469270⟩,
  ⟨4227766,4469017⟩,
  ⟨4227500,4468764⟩,
  ⟨4227234,4468511⟩,
  ⟨4226968,4468258⟩,
  ⟨4226702,4468005⟩,
  ⟨4226436,4467752⟩,
  ⟨4226170,4467500⟩
]

theorem screenA130300Block01664_01696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01664 screenA130300Boundary01696 screenA130300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1664 screenA130300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01696_01728 : List CellEndpoint := [
  ⟨4225905,4467247⟩,
  ⟨4225640,4466995⟩,
  ⟨4225375,4466743⟩,
  ⟨4225110,4466491⟩,
  ⟨4224845,4466239⟩,
  ⟨4224580,4465987⟩,
  ⟨4224315,4465735⟩,
  ⟨4224051,4465484⟩,
  ⟨4223787,4465233⟩,
  ⟨4223523,4464981⟩,
  ⟨4223259,4464730⟩,
  ⟨4222995,4464479⟩,
  ⟨4222731,4464229⟩,
  ⟨4222467,4463978⟩,
  ⟨4222204,4463727⟩,
  ⟨4221941,4463477⟩,
  ⟨4221677,4463227⟩,
  ⟨4221414,4462977⟩,
  ⟨4221151,4462727⟩,
  ⟨4220889,4462477⟩,
  ⟨4220626,4462227⟩,
  ⟨4220363,4461977⟩,
  ⟨4220101,4461728⟩,
  ⟨4219839,4461478⟩,
  ⟨4219577,4461229⟩,
  ⟨4219315,4460980⟩,
  ⟨4219053,4460731⟩,
  ⟨4218791,4460482⟩,
  ⟨4218530,4460234⟩,
  ⟨4218268,4459985⟩,
  ⟨4218007,4459737⟩,
  ⟨4217746,4459488⟩
]

theorem screenA130300Block01696_01728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01696 screenA130300Boundary01728 screenA130300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1696 screenA130300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01728_01760 : List CellEndpoint := [
  ⟨4217485,4459240⟩,
  ⟨4217224,4458992⟩,
  ⟨4216964,4458744⟩,
  ⟨4216703,4458497⟩,
  ⟨4216443,4458249⟩,
  ⟨4216182,4458001⟩,
  ⟨4215922,4457754⟩,
  ⟨4215662,4457507⟩,
  ⟨4215402,4457260⟩,
  ⟨4215142,4457013⟩,
  ⟨4214883,4456766⟩,
  ⟨4214623,4456519⟩,
  ⟨4214364,4456273⟩,
  ⟨4214105,4456026⟩,
  ⟨4213846,4455780⟩,
  ⟨4213587,4455534⟩,
  ⟨4213328,4455287⟩,
  ⟨4213069,4455041⟩,
  ⟨4212811,4454796⟩,
  ⟨4212552,4454550⟩,
  ⟨4212294,4454304⟩,
  ⟨4212036,4454059⟩,
  ⟨4211778,4453814⟩,
  ⟨4211520,4453568⟩,
  ⟨4211262,4453323⟩,
  ⟨4211004,4453078⟩,
  ⟨4210747,4452834⟩,
  ⟨4210489,4452589⟩,
  ⟨4210232,4452344⟩,
  ⟨4209975,4452100⟩,
  ⟨4209718,4451856⟩,
  ⟨4209461,4451612⟩
]

theorem screenA130300Block01728_01760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01728 screenA130300Boundary01760 screenA130300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1728 screenA130300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01760_01792 : List CellEndpoint := [
  ⟨4209205,4451367⟩,
  ⟨4208948,4451124⟩,
  ⟨4208692,4450880⟩,
  ⟨4208435,4450636⟩,
  ⟨4208179,4450393⟩,
  ⟨4207923,4450149⟩,
  ⟨4207667,4449906⟩,
  ⟨4207411,4449663⟩,
  ⟨4207156,4449420⟩,
  ⟨4206900,4449177⟩,
  ⟨4206645,4448934⟩,
  ⟨4206390,4448691⟩,
  ⟨4206134,4448449⟩,
  ⟨4205879,4448206⟩,
  ⟨4205625,4447964⟩,
  ⟨4205370,4447722⟩,
  ⟨4205115,4447480⟩,
  ⟨4204861,4447238⟩,
  ⟨4204606,4446996⟩,
  ⟨4204352,4446754⟩,
  ⟨4204098,4446513⟩,
  ⟨4203844,4446272⟩,
  ⟨4203590,4446030⟩,
  ⟨4203337,4445789⟩,
  ⟨4203083,4445548⟩,
  ⟨4202830,4445307⟩,
  ⟨4202576,4445066⟩,
  ⟨4202323,4444826⟩,
  ⟨4202070,4444585⟩,
  ⟨4201817,4444345⟩,
  ⟨4201564,4444104⟩,
  ⟨4201311,4443864⟩
]

theorem screenA130300Block01760_01792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01760 screenA130300Boundary01792 screenA130300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1760 screenA130300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01792_01824 : List CellEndpoint := [
  ⟨4201059,4443624⟩,
  ⟨4200806,4443384⟩,
  ⟨4200554,4443144⟩,
  ⟨4200302,4442905⟩,
  ⟨4200050,4442665⟩,
  ⟨4199798,4442425⟩,
  ⟨4199546,4442186⟩,
  ⟨4199295,4441947⟩,
  ⟨4199043,4441708⟩,
  ⟨4198792,4441469⟩,
  ⟨4198540,4441230⟩,
  ⟨4198289,4440991⟩,
  ⟨4198038,4440753⟩,
  ⟨4197787,4440514⟩,
  ⟨4197536,4440276⟩,
  ⟨4197286,4440038⟩,
  ⟨4197035,4439799⟩,
  ⟨4196785,4439561⟩,
  ⟨4196534,4439324⟩,
  ⟨4196284,4439086⟩,
  ⟨4196034,4438848⟩,
  ⟨4195784,4438611⟩,
  ⟨4195534,4438373⟩,
  ⟨4195285,4438136⟩,
  ⟨4195035,4437899⟩,
  ⟨4194786,4437662⟩,
  ⟨4194536,4437425⟩,
  ⟨4194287,4437188⟩,
  ⟨4194038,4436951⟩,
  ⟨4193789,4436715⟩,
  ⟨4193540,4436478⟩,
  ⟨4193292,4436242⟩
]

theorem screenA130300Block01792_01824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01792 screenA130300Boundary01824 screenA130300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1792 screenA130300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01824_01856 : List CellEndpoint := [
  ⟨4193043,4436006⟩,
  ⟨4192795,4435769⟩,
  ⟨4192546,4435533⟩,
  ⟨4192298,4435298⟩,
  ⟨4192050,4435062⟩,
  ⟨4191802,4434826⟩,
  ⟨4191554,4434591⟩,
  ⟨4191307,4434355⟩,
  ⟨4191059,4434120⟩,
  ⟨4190812,4433885⟩,
  ⟨4190564,4433650⟩,
  ⟨4190317,4433415⟩,
  ⟨4190070,4433180⟩,
  ⟨4189823,4432945⟩,
  ⟨4189576,4432711⟩,
  ⟨4189329,4432476⟩,
  ⟨4189083,4432242⟩,
  ⟨4188836,4432008⟩,
  ⟨4188590,4431774⟩,
  ⟨4188344,4431539⟩,
  ⟨4188098,4431306⟩,
  ⟨4187852,4431072⟩,
  ⟨4187606,4430838⟩,
  ⟨4187360,4430605⟩,
  ⟨4187114,4430371⟩,
  ⟨4186869,4430138⟩,
  ⟨4186623,4429905⟩,
  ⟨4186378,4429672⟩,
  ⟨4186133,4429439⟩,
  ⟨4185888,4429206⟩,
  ⟨4185643,4428973⟩,
  ⟨4185398,4428740⟩
]

theorem screenA130300Block01824_01856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01824 screenA130300Boundary01856 screenA130300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1824 screenA130300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01856_01888 : List CellEndpoint := [
  ⟨4185153,4428508⟩,
  ⟨4184909,4428275⟩,
  ⟨4184664,4428043⟩,
  ⟨4184420,4427811⟩,
  ⟨4184176,4427579⟩,
  ⟨4183932,4427347⟩,
  ⟨4183688,4427115⟩,
  ⟨4183444,4426883⟩,
  ⟨4183200,4426652⟩,
  ⟨4182956,4426420⟩,
  ⟨4182713,4426189⟩,
  ⟨4182469,4425958⟩,
  ⟨4182226,4425727⟩,
  ⟨4181983,4425496⟩,
  ⟨4181740,4425265⟩,
  ⟨4181497,4425034⟩,
  ⟨4181254,4424803⟩,
  ⟨4181011,4424572⟩,
  ⟨4180769,4424342⟩,
  ⟨4180526,4424112⟩,
  ⟨4180284,4423881⟩,
  ⟨4180042,4423651⟩,
  ⟨4179800,4423421⟩,
  ⟨4179558,4423191⟩,
  ⟨4179316,4422961⟩,
  ⟨4179074,4422732⟩,
  ⟨4178832,4422502⟩,
  ⟨4178591,4422273⟩,
  ⟨4178349,4422043⟩,
  ⟨4178108,4421814⟩,
  ⟨4177867,4421585⟩,
  ⟨4177626,4421356⟩
]

theorem screenA130300Block01856_01888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01856 screenA130300Boundary01888 screenA130300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1856 screenA130300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01888_01920 : List CellEndpoint := [
  ⟨4177385,4421127⟩,
  ⟨4177144,4420898⟩,
  ⟨4176903,4420669⟩,
  ⟨4176663,4420441⟩,
  ⟨4176422,4420212⟩,
  ⟨4176182,4419984⟩,
  ⟨4175942,4419756⟩,
  ⟨4175701,4419528⟩,
  ⟨4175461,4419300⟩,
  ⟨4175221,4419072⟩,
  ⟨4174982,4418844⟩,
  ⟨4174742,4418616⟩,
  ⟨4174502,4418389⟩,
  ⟨4174263,4418161⟩,
  ⟨4174024,4417934⟩,
  ⟨4173784,4417706⟩,
  ⟨4173545,4417479⟩,
  ⟨4173306,4417252⟩,
  ⟨4173067,4417025⟩,
  ⟨4172828,4416798⟩,
  ⟨4172590,4416572⟩,
  ⟨4172351,4416345⟩,
  ⟨4172113,4416118⟩,
  ⟨4171874,4415892⟩,
  ⟨4171636,4415666⟩,
  ⟨4171398,4415440⟩,
  ⟨4171160,4415213⟩,
  ⟨4170922,4414987⟩,
  ⟨4170684,4414762⟩,
  ⟨4170447,4414536⟩,
  ⟨4170209,4414310⟩,
  ⟨4169972,4414085⟩
]

theorem screenA130300Block01888_01920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01888 screenA130300Boundary01920 screenA130300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1888 screenA130300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01920_01952 : List CellEndpoint := [
  ⟨4169734,4413859⟩,
  ⟨4169497,4413634⟩,
  ⟨4169260,4413409⟩,
  ⟨4169023,4413183⟩,
  ⟨4168786,4412958⟩,
  ⟨4168549,4412734⟩,
  ⟨4168313,4412509⟩,
  ⟨4168076,4412284⟩,
  ⟨4167840,4412059⟩,
  ⟨4167603,4411835⟩,
  ⟨4167367,4411611⟩,
  ⟨4167131,4411386⟩,
  ⟨4166895,4411162⟩,
  ⟨4166659,4410938⟩,
  ⟨4166423,4410714⟩,
  ⟨4166187,4410490⟩,
  ⟨4165952,4410266⟩,
  ⟨4165716,4410043⟩,
  ⟨4165481,4409819⟩,
  ⟨4165246,4409596⟩,
  ⟨4165011,4409373⟩,
  ⟨4164776,4409149⟩,
  ⟨4164541,4408926⟩,
  ⟨4164306,4408703⟩,
  ⟨4164071,4408480⟩,
  ⟨4163837,4408257⟩,
  ⟨4163602,4408035⟩,
  ⟨4163368,4407812⟩,
  ⟨4163134,4407590⟩,
  ⟨4162899,4407367⟩,
  ⟨4162665,4407145⟩,
  ⟨4162431,4406923⟩
]

theorem screenA130300Block01920_01952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01920 screenA130300Boundary01952 screenA130300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1920 screenA130300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01952_01984 : List CellEndpoint := [
  ⟨4162198,4406701⟩,
  ⟨4161964,4406479⟩,
  ⟨4161730,4406257⟩,
  ⟨4161497,4406035⟩,
  ⟨4161263,4405813⟩,
  ⟨4161030,4405592⟩,
  ⟨4160797,4405370⟩,
  ⟨4160564,4405149⟩,
  ⟨4160331,4404928⟩,
  ⟨4160098,4404707⟩,
  ⟨4159865,4404486⟩,
  ⟨4159632,4404265⟩,
  ⟨4159400,4404044⟩,
  ⟨4159167,4403823⟩,
  ⟨4158935,4403602⟩,
  ⟨4158703,4403382⟩,
  ⟨4158471,4403161⟩,
  ⟨4158239,4402941⟩,
  ⟨4158007,4402721⟩,
  ⟨4157775,4402501⟩,
  ⟨4157543,4402281⟩,
  ⟨4157312,4402061⟩,
  ⟨4157080,4401841⟩,
  ⟨4156849,4401621⟩,
  ⟨4156618,4401402⟩,
  ⟨4156386,4401182⟩,
  ⟨4156155,4400963⟩,
  ⟨4155924,4400743⟩,
  ⟨4155694,4400524⟩,
  ⟨4155463,4400305⟩,
  ⟨4155232,4400086⟩,
  ⟨4155002,4399867⟩
]

theorem screenA130300Block01952_01984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01952 screenA130300Boundary01984 screenA130300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1952 screenA130300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01984_02016 : List CellEndpoint := [
  ⟨4154771,4399648⟩,
  ⟨4154541,4399430⟩,
  ⟨4154311,4399211⟩,
  ⟨4154081,4398992⟩,
  ⟨4153850,4398774⟩,
  ⟨4153621,4398556⟩,
  ⟨4153391,4398337⟩,
  ⟨4153161,4398119⟩,
  ⟨4152931,4397901⟩,
  ⟨4152702,4397683⟩,
  ⟨4152473,4397466⟩,
  ⟨4152243,4397248⟩,
  ⟨4152014,4397030⟩,
  ⟨4151785,4396813⟩,
  ⟨4151556,4396595⟩,
  ⟨4151327,4396378⟩,
  ⟨4151098,4396161⟩,
  ⟨4150870,4395944⟩,
  ⟨4150641,4395727⟩,
  ⟨4150413,4395510⟩,
  ⟨4150184,4395293⟩,
  ⟨4149956,4395076⟩,
  ⟨4149728,4394860⟩,
  ⟨4149500,4394643⟩,
  ⟨4149272,4394427⟩,
  ⟨4149044,4394210⟩,
  ⟨4148816,4393994⟩,
  ⟨4148589,4393778⟩,
  ⟨4148361,4393562⟩,
  ⟨4148134,4393346⟩,
  ⟨4147906,4393130⟩,
  ⟨4147679,4392914⟩
]

theorem screenA130300Block01984_02016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01984 screenA130300Boundary02016 screenA130300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1984 screenA130300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02016_02048 : List CellEndpoint := [
  ⟨4147452,4392699⟩,
  ⟨4147225,4392483⟩,
  ⟨4146998,4392268⟩,
  ⟨4146771,4392052⟩,
  ⟨4146544,4391837⟩,
  ⟨4146318,4391622⟩,
  ⟨4146091,4391407⟩,
  ⟨4145865,4391192⟩,
  ⟨4145638,4390977⟩,
  ⟨4145412,4390762⟩,
  ⟨4145186,4390547⟩,
  ⟨4144960,4390333⟩,
  ⟨4144734,4390118⟩,
  ⟨4144508,4389904⟩,
  ⟨4144282,4389690⟩,
  ⟨4144057,4389475⟩,
  ⟨4143831,4389261⟩,
  ⟨4143606,4389047⟩,
  ⟨4143380,4388833⟩,
  ⟨4143155,4388619⟩,
  ⟨4142930,4388406⟩,
  ⟨4142705,4388192⟩,
  ⟨4142480,4387979⟩,
  ⟨4142255,4387765⟩,
  ⟨4142031,4387552⟩,
  ⟨4141806,4387339⟩,
  ⟨4141581,4387125⟩,
  ⟨4141357,4386912⟩,
  ⟨4141133,4386699⟩,
  ⟨4140908,4386486⟩,
  ⟨4140684,4386274⟩,
  ⟨4140460,4386061⟩
]

theorem screenA130300Block02016_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02016 screenA130300Boundary02048 screenA130300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2016 screenA130300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01536_01600 : List CellEndpoint := screenA130300Rows01536_01568++screenA130300Rows01568_01600
theorem screenA130300Block01536_01600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01536 screenA130300Boundary01600 screenA130300Rows01536_01600 :=
  screenA130300Block01536_01568.append screenA130300Block01568_01600

def screenA130300Rows01600_01664 : List CellEndpoint := screenA130300Rows01600_01632++screenA130300Rows01632_01664
theorem screenA130300Block01600_01664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01600 screenA130300Boundary01664 screenA130300Rows01600_01664 :=
  screenA130300Block01600_01632.append screenA130300Block01632_01664

def screenA130300Rows01536_01664 : List CellEndpoint := screenA130300Rows01536_01600++screenA130300Rows01600_01664
theorem screenA130300Block01536_01664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01536 screenA130300Boundary01664 screenA130300Rows01536_01664 :=
  screenA130300Block01536_01600.append screenA130300Block01600_01664

def screenA130300Rows01664_01728 : List CellEndpoint := screenA130300Rows01664_01696++screenA130300Rows01696_01728
theorem screenA130300Block01664_01728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01664 screenA130300Boundary01728 screenA130300Rows01664_01728 :=
  screenA130300Block01664_01696.append screenA130300Block01696_01728

def screenA130300Rows01728_01792 : List CellEndpoint := screenA130300Rows01728_01760++screenA130300Rows01760_01792
theorem screenA130300Block01728_01792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01728 screenA130300Boundary01792 screenA130300Rows01728_01792 :=
  screenA130300Block01728_01760.append screenA130300Block01760_01792

def screenA130300Rows01664_01792 : List CellEndpoint := screenA130300Rows01664_01728++screenA130300Rows01728_01792
theorem screenA130300Block01664_01792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01664 screenA130300Boundary01792 screenA130300Rows01664_01792 :=
  screenA130300Block01664_01728.append screenA130300Block01728_01792

def screenA130300Rows01536_01792 : List CellEndpoint := screenA130300Rows01536_01664++screenA130300Rows01664_01792
theorem screenA130300Block01536_01792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01536 screenA130300Boundary01792 screenA130300Rows01536_01792 :=
  screenA130300Block01536_01664.append screenA130300Block01664_01792

def screenA130300Rows01792_01856 : List CellEndpoint := screenA130300Rows01792_01824++screenA130300Rows01824_01856
theorem screenA130300Block01792_01856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01792 screenA130300Boundary01856 screenA130300Rows01792_01856 :=
  screenA130300Block01792_01824.append screenA130300Block01824_01856

def screenA130300Rows01856_01920 : List CellEndpoint := screenA130300Rows01856_01888++screenA130300Rows01888_01920
theorem screenA130300Block01856_01920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01856 screenA130300Boundary01920 screenA130300Rows01856_01920 :=
  screenA130300Block01856_01888.append screenA130300Block01888_01920

def screenA130300Rows01792_01920 : List CellEndpoint := screenA130300Rows01792_01856++screenA130300Rows01856_01920
theorem screenA130300Block01792_01920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01792 screenA130300Boundary01920 screenA130300Rows01792_01920 :=
  screenA130300Block01792_01856.append screenA130300Block01856_01920

def screenA130300Rows01920_01984 : List CellEndpoint := screenA130300Rows01920_01952++screenA130300Rows01952_01984
theorem screenA130300Block01920_01984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01920 screenA130300Boundary01984 screenA130300Rows01920_01984 :=
  screenA130300Block01920_01952.append screenA130300Block01952_01984

def screenA130300Rows01984_02048 : List CellEndpoint := screenA130300Rows01984_02016++screenA130300Rows02016_02048
theorem screenA130300Block01984_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01984 screenA130300Boundary02048 screenA130300Rows01984_02048 :=
  screenA130300Block01984_02016.append screenA130300Block02016_02048

def screenA130300Rows01920_02048 : List CellEndpoint := screenA130300Rows01920_01984++screenA130300Rows01984_02048
theorem screenA130300Block01920_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01920 screenA130300Boundary02048 screenA130300Rows01920_02048 :=
  screenA130300Block01920_01984.append screenA130300Block01984_02048

def screenA130300Rows01792_02048 : List CellEndpoint := screenA130300Rows01792_01920++screenA130300Rows01920_02048
theorem screenA130300Block01792_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01792 screenA130300Boundary02048 screenA130300Rows01792_02048 :=
  screenA130300Block01792_01920.append screenA130300Block01920_02048

def screenA130300Rows01536_02048 : List CellEndpoint := screenA130300Rows01536_01792++screenA130300Rows01792_02048
theorem screenA130300Block01536_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01536 screenA130300Boundary02048 screenA130300Rows01536_02048 :=
  screenA130300Block01536_01792.append screenA130300Block01792_02048

end V8.RealModel.ScreenGrid
