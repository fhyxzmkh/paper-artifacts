import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows03072_03104 : List CellEndpoint := [
  ⟨4269291,4508390⟩,
  ⟨4269146,4508252⟩,
  ⟨4269000,4508114⟩,
  ⟨4268855,4507976⟩,
  ⟨4268710,4507838⟩,
  ⟨4268565,4507700⟩,
  ⟨4268420,4507562⟩,
  ⟨4268276,4507424⟩,
  ⟨4268131,4507286⟩,
  ⟨4267986,4507148⟩,
  ⟨4267841,4507010⟩,
  ⟨4267696,4506873⟩,
  ⟨4267552,4506735⟩,
  ⟨4267407,4506597⟩,
  ⟨4267262,4506460⟩,
  ⟨4267118,4506322⟩,
  ⟨4266973,4506185⟩,
  ⟨4266829,4506047⟩,
  ⟨4266684,4505910⟩,
  ⟨4266540,4505772⟩,
  ⟨4266396,4505635⟩,
  ⟨4266251,4505498⟩,
  ⟨4266107,4505360⟩,
  ⟨4265963,4505223⟩,
  ⟨4265819,4505086⟩,
  ⟨4265675,4504949⟩,
  ⟨4265530,4504812⟩,
  ⟨4265386,4504675⟩,
  ⟨4265242,4504538⟩,
  ⟨4265098,4504401⟩,
  ⟨4264954,4504264⟩,
  ⟨4264811,4504127⟩
]

theorem screenA482200Block03072_03104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary03104 screenA482200Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3072 screenA482200Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03104_03136 : List CellEndpoint := [
  ⟨4264667,4503990⟩,
  ⟨4264523,4503853⟩,
  ⟨4264379,4503716⟩,
  ⟨4264235,4503579⟩,
  ⟨4264092,4503443⟩,
  ⟨4263948,4503306⟩,
  ⟨4263805,4503169⟩,
  ⟨4263661,4503033⟩,
  ⟨4263517,4502896⟩,
  ⟨4263374,4502760⟩,
  ⟨4263231,4502623⟩,
  ⟨4263087,4502487⟩,
  ⟨4262944,4502350⟩,
  ⟨4262801,4502214⟩,
  ⟨4262657,4502078⟩,
  ⟨4262514,4501942⟩,
  ⟨4262371,4501805⟩,
  ⟨4262228,4501669⟩,
  ⟨4262085,4501533⟩,
  ⟨4261942,4501397⟩,
  ⟨4261799,4501261⟩,
  ⟨4261656,4501125⟩,
  ⟨4261513,4500989⟩,
  ⟨4261370,4500853⟩,
  ⟨4261227,4500717⟩,
  ⟨4261084,4500581⟩,
  ⟨4260941,4500445⟩,
  ⟨4260799,4500309⟩,
  ⟨4260656,4500174⟩,
  ⟨4260513,4500038⟩,
  ⟨4260371,4499902⟩,
  ⟨4260228,4499767⟩
]

theorem screenA482200Block03104_03136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03104 screenA482200Boundary03136 screenA482200Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3104 screenA482200Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03136_03168 : List CellEndpoint := [
  ⟨4260086,4499631⟩,
  ⟨4259943,4499495⟩,
  ⟨4259801,4499360⟩,
  ⟨4259658,4499224⟩,
  ⟨4259516,4499089⟩,
  ⟨4259374,4498954⟩,
  ⟨4259231,4498818⟩,
  ⟨4259089,4498683⟩,
  ⟨4258947,4498548⟩,
  ⟨4258805,4498412⟩,
  ⟨4258663,4498277⟩,
  ⟨4258521,4498142⟩,
  ⟨4258379,4498007⟩,
  ⟨4258237,4497872⟩,
  ⟨4258095,4497737⟩,
  ⟨4257953,4497602⟩,
  ⟨4257811,4497467⟩,
  ⟨4257669,4497332⟩,
  ⟨4257527,4497197⟩,
  ⟨4257386,4497062⟩,
  ⟨4257244,4496927⟩,
  ⟨4257102,4496793⟩,
  ⟨4256961,4496658⟩,
  ⟨4256819,4496523⟩,
  ⟨4256678,4496388⟩,
  ⟨4256536,4496254⟩,
  ⟨4256395,4496119⟩,
  ⟨4256253,4495985⟩,
  ⟨4256112,4495850⟩,
  ⟨4255970,4495716⟩,
  ⟨4255829,4495581⟩,
  ⟨4255688,4495447⟩
]

theorem screenA482200Block03136_03168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03136 screenA482200Boundary03168 screenA482200Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3136 screenA482200Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03168_03200 : List CellEndpoint := [
  ⟨4255547,4495313⟩,
  ⟨4255405,4495178⟩,
  ⟨4255264,4495044⟩,
  ⟨4255123,4494910⟩,
  ⟨4254982,4494776⟩,
  ⟨4254841,4494641⟩,
  ⟨4254700,4494507⟩,
  ⟨4254559,4494373⟩,
  ⟨4254418,4494239⟩,
  ⟨4254278,4494105⟩,
  ⟨4254137,4493971⟩,
  ⟨4253996,4493837⟩,
  ⟨4253855,4493703⟩,
  ⟨4253715,4493570⟩,
  ⟨4253574,4493436⟩,
  ⟨4253433,4493302⟩,
  ⟨4253293,4493168⟩,
  ⟨4253152,4493035⟩,
  ⟨4253012,4492901⟩,
  ⟨4252871,4492767⟩,
  ⟨4252731,4492634⟩,
  ⟨4252590,4492500⟩,
  ⟨4252450,4492367⟩,
  ⟨4252310,4492233⟩,
  ⟨4252169,4492100⟩,
  ⟨4252029,4491966⟩,
  ⟨4251889,4491833⟩,
  ⟨4251749,4491700⟩,
  ⟨4251609,4491566⟩,
  ⟨4251469,4491433⟩,
  ⟨4251329,4491300⟩,
  ⟨4251189,4491167⟩
]

theorem screenA482200Block03168_03200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03168 screenA482200Boundary03200 screenA482200Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3168 screenA482200Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03200_03232 : List CellEndpoint := [
  ⟨4251049,4491034⟩,
  ⟨4250909,4490901⟩,
  ⟨4250769,4490768⟩,
  ⟨4250629,4490635⟩,
  ⟨4250490,4490502⟩,
  ⟨4250350,4490369⟩,
  ⟨4250210,4490236⟩,
  ⟨4250070,4490103⟩,
  ⟨4249931,4489970⟩,
  ⟨4249791,4489837⟩,
  ⟨4249652,4489705⟩,
  ⟨4249512,4489572⟩,
  ⟨4249373,4489439⟩,
  ⟨4249233,4489307⟩,
  ⟨4249094,4489174⟩,
  ⟨4248955,4489042⟩,
  ⟨4248815,4488909⟩,
  ⟨4248676,4488777⟩,
  ⟨4248537,4488644⟩,
  ⟨4248398,4488512⟩,
  ⟨4248258,4488379⟩,
  ⟨4248119,4488247⟩,
  ⟨4247980,4488115⟩,
  ⟨4247841,4487982⟩,
  ⟨4247702,4487850⟩,
  ⟨4247563,4487718⟩,
  ⟨4247424,4487586⟩,
  ⟨4247285,4487454⟩,
  ⟨4247147,4487322⟩,
  ⟨4247008,4487190⟩,
  ⟨4246869,4487058⟩,
  ⟨4246730,4486926⟩
]

theorem screenA482200Block03200_03232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03200 screenA482200Boundary03232 screenA482200Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3200 screenA482200Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03232_03264 : List CellEndpoint := [
  ⟨4246592,4486794⟩,
  ⟨4246453,4486662⟩,
  ⟨4246314,4486530⟩,
  ⟨4246176,4486398⟩,
  ⟨4246037,4486267⟩,
  ⟨4245899,4486135⟩,
  ⟨4245760,4486003⟩,
  ⟨4245622,4485872⟩,
  ⟨4245483,4485740⟩,
  ⟨4245345,4485608⟩,
  ⟨4245207,4485477⟩,
  ⟨4245069,4485345⟩,
  ⟨4244930,4485214⟩,
  ⟨4244792,4485082⟩,
  ⟨4244654,4484951⟩,
  ⟨4244516,4484820⟩,
  ⟨4244378,4484688⟩,
  ⟨4244240,4484557⟩,
  ⟨4244102,4484426⟩,
  ⟨4243964,4484295⟩,
  ⟨4243826,4484163⟩,
  ⟨4243688,4484032⟩,
  ⟨4243550,4483901⟩,
  ⟨4243412,4483770⟩,
  ⟨4243275,4483639⟩,
  ⟨4243137,4483508⟩,
  ⟨4242999,4483377⟩,
  ⟨4242862,4483246⟩,
  ⟨4242724,4483115⟩,
  ⟨4242586,4482984⟩,
  ⟨4242449,4482854⟩,
  ⟨4242311,4482723⟩
]

theorem screenA482200Block03232_03264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03232 screenA482200Boundary03264 screenA482200Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3232 screenA482200Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03264_03296 : List CellEndpoint := [
  ⟨4242174,4482592⟩,
  ⟨4242037,4482461⟩,
  ⟨4241899,4482331⟩,
  ⟨4241762,4482200⟩,
  ⟨4241625,4482070⟩,
  ⟨4241487,4481939⟩,
  ⟨4241350,4481808⟩,
  ⟨4241213,4481678⟩,
  ⟨4241076,4481548⟩,
  ⟨4240939,4481417⟩,
  ⟨4240801,4481287⟩,
  ⟨4240664,4481156⟩,
  ⟨4240527,4481026⟩,
  ⟨4240390,4480896⟩,
  ⟨4240254,4480766⟩,
  ⟨4240117,4480635⟩,
  ⟨4239980,4480505⟩,
  ⟨4239843,4480375⟩,
  ⟨4239706,4480245⟩,
  ⟨4239569,4480115⟩,
  ⟨4239433,4479985⟩,
  ⟨4239296,4479855⟩,
  ⟨4239160,4479725⟩,
  ⟨4239023,4479595⟩,
  ⟨4238886,4479465⟩,
  ⟨4238750,4479336⟩,
  ⟨4238613,4479206⟩,
  ⟨4238477,4479076⟩,
  ⟨4238341,4478946⟩,
  ⟨4238204,4478817⟩,
  ⟨4238068,4478687⟩,
  ⟨4237932,4478557⟩
]

theorem screenA482200Block03264_03296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03264 screenA482200Boundary03296 screenA482200Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3264 screenA482200Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03296_03328 : List CellEndpoint := [
  ⟨4237795,4478428⟩,
  ⟨4237659,4478298⟩,
  ⟨4237523,4478169⟩,
  ⟨4237387,4478039⟩,
  ⟨4237251,4477910⟩,
  ⟨4237115,4477780⟩,
  ⟨4236979,4477651⟩,
  ⟨4236843,4477522⟩,
  ⟨4236707,4477392⟩,
  ⟨4236571,4477263⟩,
  ⟨4236435,4477134⟩,
  ⟨4236299,4477005⟩,
  ⟨4236163,4476876⟩,
  ⟨4236027,4476747⟩,
  ⟨4235892,4476617⟩,
  ⟨4235756,4476488⟩,
  ⟨4235620,4476359⟩,
  ⟨4235485,4476230⟩,
  ⟨4235349,4476102⟩,
  ⟨4235214,4475973⟩,
  ⟨4235078,4475844⟩,
  ⟨4234943,4475715⟩,
  ⟨4234807,4475586⟩,
  ⟨4234672,4475457⟩,
  ⟨4234536,4475329⟩,
  ⟨4234401,4475200⟩,
  ⟨4234266,4475071⟩,
  ⟨4234131,4474943⟩,
  ⟨4233995,4474814⟩,
  ⟨4233860,4474686⟩,
  ⟨4233725,4474557⟩,
  ⟨4233590,4474429⟩
]

theorem screenA482200Block03296_03328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03296 screenA482200Boundary03328 screenA482200Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3296 screenA482200Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03328_03360 : List CellEndpoint := [
  ⟨4233455,4474300⟩,
  ⟨4233320,4474172⟩,
  ⟨4233185,4474043⟩,
  ⟨4233050,4473915⟩,
  ⟨4232915,4473787⟩,
  ⟨4232780,4473659⟩,
  ⟨4232645,4473530⟩,
  ⟨4232510,4473402⟩,
  ⟨4232376,4473274⟩,
  ⟨4232241,4473146⟩,
  ⟨4232106,4473018⟩,
  ⟨4231972,4472890⟩,
  ⟨4231837,4472762⟩,
  ⟨4231702,4472634⟩,
  ⟨4231568,4472506⟩,
  ⟨4231433,4472378⟩,
  ⟨4231299,4472250⟩,
  ⟨4231164,4472122⟩,
  ⟨4231030,4471994⟩,
  ⟨4230896,4471867⟩,
  ⟨4230761,4471739⟩,
  ⟨4230627,4471611⟩,
  ⟨4230493,4471483⟩,
  ⟨4230358,4471356⟩,
  ⟨4230224,4471228⟩,
  ⟨4230090,4471101⟩,
  ⟨4229956,4470973⟩,
  ⟨4229822,4470846⟩,
  ⟨4229688,4470718⟩,
  ⟨4229554,4470591⟩,
  ⟨4229420,4470463⟩,
  ⟨4229286,4470336⟩
]

theorem screenA482200Block03328_03360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03328 screenA482200Boundary03360 screenA482200Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3328 screenA482200Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03360_03392 : List CellEndpoint := [
  ⟨4229152,4470209⟩,
  ⟨4229018,4470081⟩,
  ⟨4228884,4469954⟩,
  ⟨4228750,4469827⟩,
  ⟨4228617,4469700⟩,
  ⟨4228483,4469573⟩,
  ⟨4228349,4469445⟩,
  ⟨4228216,4469318⟩,
  ⟨4228082,4469191⟩,
  ⟨4227948,4469064⟩,
  ⟨4227815,4468937⟩,
  ⟨4227681,4468810⟩,
  ⟨4227548,4468683⟩,
  ⟨4227414,4468557⟩,
  ⟨4227281,4468430⟩,
  ⟨4227148,4468303⟩,
  ⟨4227014,4468176⟩,
  ⟨4226881,4468049⟩,
  ⟨4226748,4467923⟩,
  ⟨4226615,4467796⟩,
  ⟨4226481,4467669⟩,
  ⟨4226348,4467543⟩,
  ⟨4226215,4467416⟩,
  ⟨4226082,4467290⟩,
  ⟨4225949,4467163⟩,
  ⟨4225816,4467037⟩,
  ⟨4225683,4466910⟩,
  ⟨4225550,4466784⟩,
  ⟨4225417,4466658⟩,
  ⟨4225284,4466531⟩,
  ⟨4225151,4466405⟩,
  ⟨4225019,4466279⟩
]

theorem screenA482200Block03360_03392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03360 screenA482200Boundary03392 screenA482200Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3360 screenA482200Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03392_03424 : List CellEndpoint := [
  ⟨4224886,4466152⟩,
  ⟨4224753,4466026⟩,
  ⟨4224620,4465900⟩,
  ⟨4224488,4465774⟩,
  ⟨4224355,4465648⟩,
  ⟨4224223,4465522⟩,
  ⟨4224090,4465396⟩,
  ⟨4223958,4465270⟩,
  ⟨4223825,4465144⟩,
  ⟨4223693,4465018⟩,
  ⟨4223560,4464892⟩,
  ⟨4223428,4464766⟩,
  ⟨4223296,4464640⟩,
  ⟨4223163,4464515⟩,
  ⟨4223031,4464389⟩,
  ⟨4222899,4464263⟩,
  ⟨4222766,4464137⟩,
  ⟨4222634,4464012⟩,
  ⟨4222502,4463886⟩,
  ⟨4222370,4463761⟩,
  ⟨4222238,4463635⟩,
  ⟨4222106,4463510⟩,
  ⟨4221974,4463384⟩,
  ⟨4221842,4463259⟩,
  ⟨4221710,4463133⟩,
  ⟨4221578,4463008⟩,
  ⟨4221446,4462882⟩,
  ⟨4221315,4462757⟩,
  ⟨4221183,4462632⟩,
  ⟨4221051,4462507⟩,
  ⟨4220919,4462381⟩,
  ⟨4220788,4462256⟩
]

theorem screenA482200Block03392_03424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03392 screenA482200Boundary03424 screenA482200Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3392 screenA482200Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03424_03456 : List CellEndpoint := [
  ⟨4220656,4462131⟩,
  ⟨4220524,4462006⟩,
  ⟨4220393,4461881⟩,
  ⟨4220261,4461756⟩,
  ⟨4220130,4461631⟩,
  ⟨4219998,4461506⟩,
  ⟨4219867,4461381⟩,
  ⟨4219735,4461256⟩,
  ⟨4219604,4461131⟩,
  ⟨4219473,4461006⟩,
  ⟨4219342,4460881⟩,
  ⟨4219210,4460757⟩,
  ⟨4219079,4460632⟩,
  ⟨4218948,4460507⟩,
  ⟨4218817,4460382⟩,
  ⟨4218686,4460258⟩,
  ⟨4218554,4460133⟩,
  ⟨4218423,4460009⟩,
  ⟨4218292,4459884⟩,
  ⟨4218161,4459760⟩,
  ⟨4218030,4459635⟩,
  ⟨4217900,4459511⟩,
  ⟨4217769,4459386⟩,
  ⟨4217638,4459262⟩,
  ⟨4217507,4459137⟩,
  ⟨4217376,4459013⟩,
  ⟨4217245,4458889⟩,
  ⟨4217115,4458765⟩,
  ⟨4216984,4458640⟩,
  ⟨4216853,4458516⟩,
  ⟨4216723,4458392⟩,
  ⟨4216592,4458268⟩
]

theorem screenA482200Block03424_03456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03424 screenA482200Boundary03456 screenA482200Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3424 screenA482200Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03456_03488 : List CellEndpoint := [
  ⟨4216462,4458144⟩,
  ⟨4216331,4458020⟩,
  ⟨4216201,4457896⟩,
  ⟨4216070,4457772⟩,
  ⟨4215940,4457648⟩,
  ⟨4215809,4457524⟩,
  ⟨4215679,4457400⟩,
  ⟨4215549,4457276⟩,
  ⟨4215419,4457152⟩,
  ⟨4215288,4457028⟩,
  ⟨4215158,4456905⟩,
  ⟨4215028,4456781⟩,
  ⟨4214898,4456657⟩,
  ⟨4214768,4456534⟩,
  ⟨4214638,4456410⟩,
  ⟨4214508,4456286⟩,
  ⟨4214378,4456163⟩,
  ⟨4214248,4456039⟩,
  ⟨4214118,4455916⟩,
  ⟨4213988,4455792⟩,
  ⟨4213858,4455669⟩,
  ⟨4213728,4455545⟩,
  ⟨4213598,4455422⟩,
  ⟨4213469,4455299⟩,
  ⟨4213339,4455175⟩,
  ⟨4213209,4455052⟩,
  ⟨4213079,4454929⟩,
  ⟨4212950,4454806⟩,
  ⟨4212820,4454682⟩,
  ⟨4212691,4454559⟩,
  ⟨4212561,4454436⟩,
  ⟨4212432,4454313⟩
]

theorem screenA482200Block03456_03488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03456 screenA482200Boundary03488 screenA482200Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3456 screenA482200Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03488_03520 : List CellEndpoint := [
  ⟨4212302,4454190⟩,
  ⟨4212173,4454067⟩,
  ⟨4212043,4453944⟩,
  ⟨4211914,4453821⟩,
  ⟨4211785,4453698⟩,
  ⟨4211655,4453575⟩,
  ⟨4211526,4453452⟩,
  ⟨4211397,4453329⟩,
  ⟨4211268,4453207⟩,
  ⟨4211139,4453084⟩,
  ⟨4211009,4452961⟩,
  ⟨4210880,4452838⟩,
  ⟨4210751,4452716⟩,
  ⟨4210622,4452593⟩,
  ⟨4210493,4452471⟩,
  ⟨4210364,4452348⟩,
  ⟨4210235,4452225⟩,
  ⟨4210106,4452103⟩,
  ⟨4209978,4451980⟩,
  ⟨4209849,4451858⟩,
  ⟨4209720,4451736⟩,
  ⟨4209591,4451613⟩,
  ⟨4209462,4451491⟩,
  ⟨4209334,4451369⟩,
  ⟨4209205,4451246⟩,
  ⟨4209076,4451124⟩,
  ⟨4208948,4451002⟩,
  ⟨4208819,4450880⟩,
  ⟨4208691,4450757⟩,
  ⟨4208562,4450635⟩,
  ⟨4208434,4450513⟩,
  ⟨4208305,4450391⟩
]

theorem screenA482200Block03488_03520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03488 screenA482200Boundary03520 screenA482200Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3488 screenA482200Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03520_03552 : List CellEndpoint := [
  ⟨4208177,4450269⟩,
  ⟨4208049,4450147⟩,
  ⟨4207920,4450025⟩,
  ⟨4207792,4449903⟩,
  ⟨4207664,4449781⟩,
  ⟨4207536,4449659⟩,
  ⟨4207407,4449538⟩,
  ⟨4207279,4449416⟩,
  ⟨4207151,4449294⟩,
  ⟨4207023,4449172⟩,
  ⟨4206895,4449051⟩,
  ⟨4206767,4448929⟩,
  ⟨4206639,4448807⟩,
  ⟨4206511,4448686⟩,
  ⟨4206383,4448564⟩,
  ⟨4206255,4448442⟩,
  ⟨4206127,4448321⟩,
  ⟨4205999,4448199⟩,
  ⟨4205871,4448078⟩,
  ⟨4205744,4447956⟩,
  ⟨4205616,4447835⟩,
  ⟨4205488,4447714⟩,
  ⟨4205361,4447592⟩,
  ⟨4205233,4447471⟩,
  ⟨4205105,4447350⟩,
  ⟨4204978,4447228⟩,
  ⟨4204850,4447107⟩,
  ⟨4204723,4446986⟩,
  ⟨4204595,4446865⟩,
  ⟨4204468,4446744⟩,
  ⟨4204340,4446623⟩,
  ⟨4204213,4446502⟩
]

theorem screenA482200Block03520_03552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03520 screenA482200Boundary03552 screenA482200Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3520 screenA482200Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03552_03584 : List CellEndpoint := [
  ⟨4204086,4446381⟩,
  ⟨4203958,4446260⟩,
  ⟨4203831,4446139⟩,
  ⟨4203704,4446018⟩,
  ⟨4203576,4445897⟩,
  ⟨4203449,4445776⟩,
  ⟨4203322,4445655⟩,
  ⟨4203195,4445534⟩,
  ⟨4203068,4445413⟩,
  ⟨4202941,4445293⟩,
  ⟨4202814,4445172⟩,
  ⟨4202687,4445051⟩,
  ⟨4202560,4444931⟩,
  ⟨4202433,4444810⟩,
  ⟨4202306,4444689⟩,
  ⟨4202179,4444569⟩,
  ⟨4202052,4444448⟩,
  ⟨4201925,4444328⟩,
  ⟨4201799,4444207⟩,
  ⟨4201672,4444087⟩,
  ⟨4201545,4443966⟩,
  ⟨4201419,4443846⟩,
  ⟨4201292,4443726⟩,
  ⟨4201165,4443605⟩,
  ⟨4201039,4443485⟩,
  ⟨4200912,4443365⟩,
  ⟨4200786,4443245⟩,
  ⟨4200659,4443124⟩,
  ⟨4200533,4443004⟩,
  ⟨4200406,4442884⟩,
  ⟨4200280,4442764⟩,
  ⟨4200153,4442644⟩
]

theorem screenA482200Block03552_03584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03552 screenA482200Boundary03584 screenA482200Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3552 screenA482200Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03072_03136 : List CellEndpoint := screenA482200Rows03072_03104++screenA482200Rows03104_03136
theorem screenA482200Block03072_03136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary03136 screenA482200Rows03072_03136 :=
  screenA482200Block03072_03104.append screenA482200Block03104_03136

def screenA482200Rows03136_03200 : List CellEndpoint := screenA482200Rows03136_03168++screenA482200Rows03168_03200
theorem screenA482200Block03136_03200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03136 screenA482200Boundary03200 screenA482200Rows03136_03200 :=
  screenA482200Block03136_03168.append screenA482200Block03168_03200

def screenA482200Rows03072_03200 : List CellEndpoint := screenA482200Rows03072_03136++screenA482200Rows03136_03200
theorem screenA482200Block03072_03200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary03200 screenA482200Rows03072_03200 :=
  screenA482200Block03072_03136.append screenA482200Block03136_03200

def screenA482200Rows03200_03264 : List CellEndpoint := screenA482200Rows03200_03232++screenA482200Rows03232_03264
theorem screenA482200Block03200_03264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03200 screenA482200Boundary03264 screenA482200Rows03200_03264 :=
  screenA482200Block03200_03232.append screenA482200Block03232_03264

def screenA482200Rows03264_03328 : List CellEndpoint := screenA482200Rows03264_03296++screenA482200Rows03296_03328
theorem screenA482200Block03264_03328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03264 screenA482200Boundary03328 screenA482200Rows03264_03328 :=
  screenA482200Block03264_03296.append screenA482200Block03296_03328

def screenA482200Rows03200_03328 : List CellEndpoint := screenA482200Rows03200_03264++screenA482200Rows03264_03328
theorem screenA482200Block03200_03328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03200 screenA482200Boundary03328 screenA482200Rows03200_03328 :=
  screenA482200Block03200_03264.append screenA482200Block03264_03328

def screenA482200Rows03072_03328 : List CellEndpoint := screenA482200Rows03072_03200++screenA482200Rows03200_03328
theorem screenA482200Block03072_03328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary03328 screenA482200Rows03072_03328 :=
  screenA482200Block03072_03200.append screenA482200Block03200_03328

def screenA482200Rows03328_03392 : List CellEndpoint := screenA482200Rows03328_03360++screenA482200Rows03360_03392
theorem screenA482200Block03328_03392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03328 screenA482200Boundary03392 screenA482200Rows03328_03392 :=
  screenA482200Block03328_03360.append screenA482200Block03360_03392

def screenA482200Rows03392_03456 : List CellEndpoint := screenA482200Rows03392_03424++screenA482200Rows03424_03456
theorem screenA482200Block03392_03456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03392 screenA482200Boundary03456 screenA482200Rows03392_03456 :=
  screenA482200Block03392_03424.append screenA482200Block03424_03456

def screenA482200Rows03328_03456 : List CellEndpoint := screenA482200Rows03328_03392++screenA482200Rows03392_03456
theorem screenA482200Block03328_03456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03328 screenA482200Boundary03456 screenA482200Rows03328_03456 :=
  screenA482200Block03328_03392.append screenA482200Block03392_03456

def screenA482200Rows03456_03520 : List CellEndpoint := screenA482200Rows03456_03488++screenA482200Rows03488_03520
theorem screenA482200Block03456_03520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03456 screenA482200Boundary03520 screenA482200Rows03456_03520 :=
  screenA482200Block03456_03488.append screenA482200Block03488_03520

def screenA482200Rows03520_03584 : List CellEndpoint := screenA482200Rows03520_03552++screenA482200Rows03552_03584
theorem screenA482200Block03520_03584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03520 screenA482200Boundary03584 screenA482200Rows03520_03584 :=
  screenA482200Block03520_03552.append screenA482200Block03552_03584

def screenA482200Rows03456_03584 : List CellEndpoint := screenA482200Rows03456_03520++screenA482200Rows03520_03584
theorem screenA482200Block03456_03584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03456 screenA482200Boundary03584 screenA482200Rows03456_03584 :=
  screenA482200Block03456_03520.append screenA482200Block03520_03584

def screenA482200Rows03328_03584 : List CellEndpoint := screenA482200Rows03328_03456++screenA482200Rows03456_03584
theorem screenA482200Block03328_03584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03328 screenA482200Boundary03584 screenA482200Rows03328_03584 :=
  screenA482200Block03328_03456.append screenA482200Block03456_03584

def screenA482200Rows03072_03584 : List CellEndpoint := screenA482200Rows03072_03328++screenA482200Rows03328_03584
theorem screenA482200Block03072_03584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary03584 screenA482200Rows03072_03584 :=
  screenA482200Block03072_03328.append screenA482200Block03328_03584

end V8.RealModel.ScreenGrid
