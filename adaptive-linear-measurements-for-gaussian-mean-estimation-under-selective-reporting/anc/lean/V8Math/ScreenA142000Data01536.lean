import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows01536_01568 : List CellEndpoint := [
  ⟨4289840,4528081⟩,
  ⟨4289552,4527805⟩,
  ⟨4289263,4527531⟩,
  ⟨4288974,4527256⟩,
  ⟨4288686,4526981⟩,
  ⟨4288398,4526707⟩,
  ⟨4288110,4526432⟩,
  ⟨4287822,4526158⟩,
  ⟨4287534,4525884⟩,
  ⟨4287246,4525610⟩,
  ⟨4286959,4525337⟩,
  ⟨4286672,4525063⟩,
  ⟨4286385,4524790⟩,
  ⟨4286098,4524517⟩,
  ⟨4285811,4524244⟩,
  ⟨4285525,4523971⟩,
  ⟨4285238,4523698⟩,
  ⟨4284952,4523426⟩,
  ⟨4284666,4523153⟩,
  ⟨4284380,4522881⟩,
  ⟨4284094,4522609⟩,
  ⟨4283809,4522337⟩,
  ⟨4283523,4522065⟩,
  ⟨4283238,4521794⟩,
  ⟨4282953,4521522⟩,
  ⟨4282668,4521251⟩,
  ⟨4282384,4520980⟩,
  ⟨4282099,4520709⟩,
  ⟨4281815,4520438⟩,
  ⟨4281530,4520168⟩,
  ⟨4281246,4519897⟩,
  ⟨4280962,4519627⟩
]

theorem screenA142000Block01536_01568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01536 screenA142000Boundary01568 screenA142000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1536 screenA142000Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01568_01600 : List CellEndpoint := [
  ⟨4280679,4519357⟩,
  ⟨4280395,4519087⟩,
  ⟨4280112,4518817⟩,
  ⟨4279828,4518547⟩,
  ⟨4279545,4518278⟩,
  ⟨4279262,4518008⟩,
  ⟨4278980,4517739⟩,
  ⟨4278697,4517470⟩,
  ⟨4278415,4517201⟩,
  ⟨4278132,4516933⟩,
  ⟨4277850,4516664⟩,
  ⟨4277568,4516396⟩,
  ⟨4277287,4516127⟩,
  ⟨4277005,4515859⟩,
  ⟨4276723,4515591⟩,
  ⟨4276442,4515323⟩,
  ⟨4276161,4515056⟩,
  ⟨4275880,4514788⟩,
  ⟨4275599,4514521⟩,
  ⟨4275319,4514254⟩,
  ⟨4275038,4513987⟩,
  ⟨4274758,4513720⟩,
  ⟨4274478,4513453⟩,
  ⟨4274198,4513186⟩,
  ⟨4273918,4512920⟩,
  ⟨4273638,4512654⟩,
  ⟨4273358,4512388⟩,
  ⟨4273079,4512122⟩,
  ⟨4272800,4511856⟩,
  ⟨4272521,4511590⟩,
  ⟨4272242,4511325⟩,
  ⟨4271963,4511059⟩
]

theorem screenA142000Block01568_01600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01568 screenA142000Boundary01600 screenA142000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1568 screenA142000Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01600_01632 : List CellEndpoint := [
  ⟨4271684,4510794⟩,
  ⟨4271406,4510529⟩,
  ⟨4271128,4510264⟩,
  ⟨4270850,4509999⟩,
  ⟨4270572,4509735⟩,
  ⟨4270294,4509470⟩,
  ⟨4270016,4509206⟩,
  ⟨4269739,4508942⟩,
  ⟨4269461,4508678⟩,
  ⟨4269184,4508414⟩,
  ⟨4268907,4508150⟩,
  ⟨4268630,4507887⟩,
  ⟨4268354,4507623⟩,
  ⟨4268077,4507360⟩,
  ⟨4267801,4507097⟩,
  ⟨4267524,4506834⟩,
  ⟨4267248,4506571⟩,
  ⟨4266972,4506309⟩,
  ⟨4266696,4506046⟩,
  ⟨4266421,4505784⟩,
  ⟨4266145,4505522⟩,
  ⟨4265870,4505260⟩,
  ⟨4265595,4504998⟩,
  ⟨4265320,4504736⟩,
  ⟨4265045,4504474⟩,
  ⟨4264770,4504213⟩,
  ⟨4264496,4503951⟩,
  ⟨4264221,4503690⟩,
  ⟨4263947,4503429⟩,
  ⟨4263673,4503168⟩,
  ⟨4263399,4502908⟩,
  ⟨4263125,4502647⟩
]

theorem screenA142000Block01600_01632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01600 screenA142000Boundary01632 screenA142000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1600 screenA142000Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01632_01664 : List CellEndpoint := [
  ⟨4262851,4502387⟩,
  ⟨4262578,4502126⟩,
  ⟨4262305,4501866⟩,
  ⟨4262031,4501606⟩,
  ⟨4261758,4501346⟩,
  ⟨4261486,4501087⟩,
  ⟨4261213,4500827⟩,
  ⟨4260940,4500567⟩,
  ⟨4260668,4500308⟩,
  ⟨4260395,4500049⟩,
  ⟨4260123,4499790⟩,
  ⟨4259851,4499531⟩,
  ⟨4259579,4499272⟩,
  ⟨4259308,4499014⟩,
  ⟨4259036,4498756⟩,
  ⟨4258765,4498497⟩,
  ⟨4258494,4498239⟩,
  ⟨4258222,4497981⟩,
  ⟨4257952,4497723⟩,
  ⟨4257681,4497466⟩,
  ⟨4257410,4497208⟩,
  ⟨4257140,4496951⟩,
  ⟨4256869,4496693⟩,
  ⟨4256599,4496436⟩,
  ⟨4256329,4496179⟩,
  ⟨4256059,4495922⟩,
  ⟨4255789,4495666⟩,
  ⟨4255520,4495409⟩,
  ⟨4255250,4495153⟩,
  ⟨4254981,4494896⟩,
  ⟨4254712,4494640⟩,
  ⟨4254443,4494384⟩
]

theorem screenA142000Block01632_01664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01632 screenA142000Boundary01664 screenA142000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1632 screenA142000Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01664_01696 : List CellEndpoint := [
  ⟨4254174,4494128⟩,
  ⟨4253905,4493872⟩,
  ⟨4253636,4493617⟩,
  ⟨4253368,4493361⟩,
  ⟨4253100,4493106⟩,
  ⟨4252831,4492851⟩,
  ⟨4252563,4492596⟩,
  ⟨4252296,4492341⟩,
  ⟨4252028,4492086⟩,
  ⟨4251760,4491832⟩,
  ⟨4251493,4491577⟩,
  ⟨4251225,4491323⟩,
  ⟨4250958,4491069⟩,
  ⟨4250691,4490815⟩,
  ⟨4250424,4490561⟩,
  ⟨4250158,4490307⟩,
  ⟨4249891,4490053⟩,
  ⟨4249625,4489800⟩,
  ⟨4249358,4489546⟩,
  ⟨4249092,4489293⟩,
  ⟨4248826,4489040⟩,
  ⟨4248560,4488787⟩,
  ⟨4248295,4488534⟩,
  ⟨4248029,4488282⟩,
  ⟨4247764,4488029⟩,
  ⟨4247498,4487777⟩,
  ⟨4247233,4487524⟩,
  ⟨4246968,4487272⟩,
  ⟨4246703,4487020⟩,
  ⟨4246439,4486768⟩,
  ⟨4246174,4486517⟩,
  ⟨4245910,4486265⟩
]

theorem screenA142000Block01664_01696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01664 screenA142000Boundary01696 screenA142000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1664 screenA142000Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01696_01728 : List CellEndpoint := [
  ⟨4245645,4486014⟩,
  ⟨4245381,4485762⟩,
  ⟨4245117,4485511⟩,
  ⟨4244853,4485260⟩,
  ⟨4244590,4485009⟩,
  ⟨4244326,4484758⟩,
  ⟨4244063,4484508⟩,
  ⟨4243799,4484257⟩,
  ⟨4243536,4484007⟩,
  ⟨4243273,4483757⟩,
  ⟨4243010,4483506⟩,
  ⟨4242747,4483256⟩,
  ⟨4242485,4483007⟩,
  ⟨4242222,4482757⟩,
  ⟨4241960,4482507⟩,
  ⟨4241698,4482258⟩,
  ⟨4241436,4482009⟩,
  ⟨4241174,4481759⟩,
  ⟨4240912,4481510⟩,
  ⟨4240650,4481261⟩,
  ⟨4240389,4481013⟩,
  ⟨4240127,4480764⟩,
  ⟨4239866,4480515⟩,
  ⟨4239605,4480267⟩,
  ⟨4239344,4480019⟩,
  ⟨4239083,4479771⟩,
  ⟨4238822,4479523⟩,
  ⟨4238562,4479275⟩,
  ⟨4238301,4479027⟩,
  ⟨4238041,4478779⟩,
  ⟨4237781,4478532⟩,
  ⟨4237521,4478285⟩
]

theorem screenA142000Block01696_01728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01696 screenA142000Boundary01728 screenA142000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1696 screenA142000Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01728_01760 : List CellEndpoint := [
  ⟨4237261,4478037⟩,
  ⟨4237001,4477790⟩,
  ⟨4236742,4477543⟩,
  ⟨4236482,4477297⟩,
  ⟨4236223,4477050⟩,
  ⟨4235964,4476803⟩,
  ⟨4235705,4476557⟩,
  ⟨4235446,4476311⟩,
  ⟨4235187,4476065⟩,
  ⟨4234928,4475818⟩,
  ⟨4234670,4475573⟩,
  ⟨4234411,4475327⟩,
  ⟨4234153,4475081⟩,
  ⟨4233895,4474836⟩,
  ⟨4233637,4474590⟩,
  ⟨4233379,4474345⟩,
  ⟨4233122,4474100⟩,
  ⟨4232864,4473855⟩,
  ⟨4232606,4473610⟩,
  ⟨4232349,4473365⟩,
  ⟨4232092,4473121⟩,
  ⟨4231835,4472876⟩,
  ⟨4231578,4472632⟩,
  ⟨4231321,4472387⟩,
  ⟨4231065,4472143⟩,
  ⟨4230808,4471899⟩,
  ⟨4230552,4471656⟩,
  ⟨4230295,4471412⟩,
  ⟨4230039,4471168⟩,
  ⟨4229783,4470925⟩,
  ⟨4229527,4470681⟩,
  ⟨4229272,4470438⟩
]

theorem screenA142000Block01728_01760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01728 screenA142000Boundary01760 screenA142000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1728 screenA142000Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01760_01792 : List CellEndpoint := [
  ⟨4229016,4470195⟩,
  ⟨4228761,4469952⟩,
  ⟨4228505,4469709⟩,
  ⟨4228250,4469466⟩,
  ⟨4227995,4469224⟩,
  ⟨4227740,4468981⟩,
  ⟨4227485,4468739⟩,
  ⟨4227230,4468497⟩,
  ⟨4226976,4468255⟩,
  ⟨4226721,4468013⟩,
  ⟨4226467,4467771⟩,
  ⟨4226213,4467529⟩,
  ⟨4225959,4467288⟩,
  ⟨4225705,4467046⟩,
  ⟨4225451,4466805⟩,
  ⟨4225198,4466564⟩,
  ⟨4224944,4466322⟩,
  ⟨4224691,4466081⟩,
  ⟨4224437,4465841⟩,
  ⟨4224184,4465600⟩,
  ⟨4223931,4465359⟩,
  ⟨4223678,4465119⟩,
  ⟨4223426,4464878⟩,
  ⟨4223173,4464638⟩,
  ⟨4222920,4464398⟩,
  ⟨4222668,4464158⟩,
  ⟨4222416,4463918⟩,
  ⟨4222164,4463678⟩,
  ⟨4221912,4463439⟩,
  ⟨4221660,4463199⟩,
  ⟨4221408,4462960⟩,
  ⟨4221157,4462721⟩
]

theorem screenA142000Block01760_01792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01760 screenA142000Boundary01792 screenA142000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1760 screenA142000Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01792_01824 : List CellEndpoint := [
  ⟨4220905,4462482⟩,
  ⟨4220654,4462243⟩,
  ⟨4220402,4462004⟩,
  ⟨4220151,4461765⟩,
  ⟨4219900,4461526⟩,
  ⟨4219650,4461288⟩,
  ⟨4219399,4461049⟩,
  ⟨4219148,4460811⟩,
  ⟨4218898,4460573⟩,
  ⟨4218647,4460335⟩,
  ⟨4218397,4460097⟩,
  ⟨4218147,4459859⟩,
  ⟨4217897,4459621⟩,
  ⟨4217647,4459384⟩,
  ⟨4217398,4459146⟩,
  ⟨4217148,4458909⟩,
  ⟨4216898,4458672⟩,
  ⟨4216649,4458435⟩,
  ⟨4216400,4458198⟩,
  ⟨4216151,4457961⟩,
  ⟨4215902,4457724⟩,
  ⟨4215653,4457488⟩,
  ⟨4215404,4457251⟩,
  ⟨4215156,4457015⟩,
  ⟨4214907,4456778⟩,
  ⟨4214659,4456542⟩,
  ⟨4214411,4456306⟩,
  ⟨4214162,4456070⟩,
  ⟨4213914,4455835⟩,
  ⟨4213667,4455599⟩,
  ⟨4213419,4455363⟩,
  ⟨4213171,4455128⟩
]

theorem screenA142000Block01792_01824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01792 screenA142000Boundary01824 screenA142000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1792 screenA142000Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01824_01856 : List CellEndpoint := [
  ⟨4212924,4454893⟩,
  ⟨4212676,4454658⟩,
  ⟨4212429,4454422⟩,
  ⟨4212182,4454188⟩,
  ⟨4211935,4453953⟩,
  ⟨4211688,4453718⟩,
  ⟨4211441,4453483⟩,
  ⟨4211195,4453249⟩,
  ⟨4210948,4453014⟩,
  ⟨4210702,4452780⟩,
  ⟨4210455,4452546⟩,
  ⟨4210209,4452312⟩,
  ⟨4209963,4452078⟩,
  ⟨4209717,4451844⟩,
  ⟨4209472,4451611⟩,
  ⟨4209226,4451377⟩,
  ⟨4208980,4451144⟩,
  ⟨4208735,4450910⟩,
  ⟨4208490,4450677⟩,
  ⟨4208244,4450444⟩,
  ⟨4207999,4450211⟩,
  ⟨4207754,4449978⟩,
  ⟨4207510,4449745⟩,
  ⟨4207265,4449513⟩,
  ⟨4207020,4449280⟩,
  ⟨4206776,4449048⟩,
  ⟨4206531,4448816⟩,
  ⟨4206287,4448583⟩,
  ⟨4206043,4448351⟩,
  ⟨4205799,4448119⟩,
  ⟨4205555,4447888⟩,
  ⟨4205311,4447656⟩
]

theorem screenA142000Block01824_01856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01824 screenA142000Boundary01856 screenA142000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1824 screenA142000Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01856_01888 : List CellEndpoint := [
  ⟨4205068,4447424⟩,
  ⟨4204824,4447193⟩,
  ⟨4204581,4446961⟩,
  ⟨4204338,4446730⟩,
  ⟨4204094,4446499⟩,
  ⟨4203851,4446268⟩,
  ⟨4203608,4446037⟩,
  ⟨4203366,4445806⟩,
  ⟨4203123,4445576⟩,
  ⟨4202880,4445345⟩,
  ⟨4202638,4445114⟩,
  ⟨4202395,4444884⟩,
  ⟨4202153,4444654⟩,
  ⟨4201911,4444424⟩,
  ⟨4201669,4444194⟩,
  ⟨4201427,4443964⟩,
  ⟨4201185,4443734⟩,
  ⟨4200944,4443504⟩,
  ⟨4200702,4443275⟩,
  ⟨4200461,4443045⟩,
  ⟨4200220,4442816⟩,
  ⟨4199978,4442587⟩,
  ⟨4199737,4442357⟩,
  ⟨4199496,4442128⟩,
  ⟨4199255,4441900⟩,
  ⟨4199015,4441671⟩,
  ⟨4198774,4441442⟩,
  ⟨4198534,4441213⟩,
  ⟨4198293,4440985⟩,
  ⟨4198053,4440757⟩,
  ⟨4197813,4440528⟩,
  ⟨4197573,4440300⟩
]

theorem screenA142000Block01856_01888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01856 screenA142000Boundary01888 screenA142000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1856 screenA142000Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01888_01920 : List CellEndpoint := [
  ⟨4197333,4440072⟩,
  ⟨4197093,4439844⟩,
  ⟨4196853,4439617⟩,
  ⟨4196614,4439389⟩,
  ⟨4196374,4439161⟩,
  ⟨4196135,4438934⟩,
  ⟨4195896,4438706⟩,
  ⟨4195657,4438479⟩,
  ⟨4195418,4438252⟩,
  ⟨4195179,4438025⟩,
  ⟨4194940,4437798⟩,
  ⟨4194701,4437571⟩,
  ⟨4194463,4437344⟩,
  ⟨4194224,4437118⟩,
  ⟨4193986,4436891⟩,
  ⟨4193748,4436665⟩,
  ⟨4193510,4436439⟩,
  ⟨4193272,4436213⟩,
  ⟨4193034,4435986⟩,
  ⟨4192796,4435761⟩,
  ⟨4192558,4435535⟩,
  ⟨4192321,4435309⟩,
  ⟨4192083,4435083⟩,
  ⟨4191846,4434858⟩,
  ⟨4191609,4434632⟩,
  ⟨4191372,4434407⟩,
  ⟨4191135,4434182⟩,
  ⟨4190898,4433957⟩,
  ⟨4190661,4433732⟩,
  ⟨4190425,4433507⟩,
  ⟨4190188,4433282⟩,
  ⟨4189952,4433057⟩
]

theorem screenA142000Block01888_01920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01888 screenA142000Boundary01920 screenA142000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1888 screenA142000Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01920_01952 : List CellEndpoint := [
  ⟨4189715,4432833⟩,
  ⟨4189479,4432608⟩,
  ⟨4189243,4432384⟩,
  ⟨4189007,4432160⟩,
  ⟨4188771,4431936⟩,
  ⟨4188535,4431712⟩,
  ⟨4188300,4431488⟩,
  ⟨4188064,4431264⟩,
  ⟨4187829,4431040⟩,
  ⟨4187594,4430817⟩,
  ⟨4187358,4430593⟩,
  ⟨4187123,4430370⟩,
  ⟨4186888,4430146⟩,
  ⟨4186653,4429923⟩,
  ⟨4186419,4429700⟩,
  ⟨4186184,4429477⟩,
  ⟨4185949,4429254⟩,
  ⟨4185715,4429032⟩,
  ⟨4185481,4428809⟩,
  ⟨4185246,4428586⟩,
  ⟨4185012,4428364⟩,
  ⟨4184778,4428142⟩,
  ⟨4184544,4427919⟩,
  ⟨4184311,4427697⟩,
  ⟨4184077,4427475⟩,
  ⟨4183843,4427253⟩,
  ⟨4183610,4427031⟩,
  ⟨4183377,4426810⟩,
  ⟨4183143,4426588⟩,
  ⟨4182910,4426367⟩,
  ⟨4182677,4426145⟩,
  ⟨4182444,4425924⟩
]

theorem screenA142000Block01920_01952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01920 screenA142000Boundary01952 screenA142000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1920 screenA142000Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01952_01984 : List CellEndpoint := [
  ⟨4182211,4425703⟩,
  ⟨4181979,4425482⟩,
  ⟨4181746,4425261⟩,
  ⟨4181514,4425040⟩,
  ⟨4181281,4424819⟩,
  ⟨4181049,4424598⟩,
  ⟨4180817,4424378⟩,
  ⟨4180585,4424157⟩,
  ⟨4180353,4423937⟩,
  ⟨4180121,4423716⟩,
  ⟨4179889,4423496⟩,
  ⟨4179657,4423276⟩,
  ⟨4179426,4423056⟩,
  ⟨4179194,4422836⟩,
  ⟨4178963,4422617⟩,
  ⟨4178732,4422397⟩,
  ⟨4178501,4422177⟩,
  ⟨4178270,4421958⟩,
  ⟨4178039,4421738⟩,
  ⟨4177808,4421519⟩,
  ⟨4177577,4421300⟩,
  ⟨4177347,4421081⟩,
  ⟨4177116,4420862⟩,
  ⟨4176886,4420643⟩,
  ⟨4176656,4420424⟩,
  ⟨4176426,4420206⟩,
  ⟨4176196,4419987⟩,
  ⟨4175966,4419769⟩,
  ⟨4175736,4419550⟩,
  ⟨4175506,4419332⟩,
  ⟨4175276,4419114⟩,
  ⟨4175047,4418896⟩
]

theorem screenA142000Block01952_01984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01952 screenA142000Boundary01984 screenA142000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1952 screenA142000Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01984_02016 : List CellEndpoint := [
  ⟨4174817,4418678⟩,
  ⟨4174588,4418460⟩,
  ⟨4174359,4418242⟩,
  ⟨4174130,4418025⟩,
  ⟨4173901,4417807⟩,
  ⟨4173672,4417590⟩,
  ⟨4173443,4417372⟩,
  ⟨4173214,4417155⟩,
  ⟨4172986,4416938⟩,
  ⟨4172757,4416721⟩,
  ⟨4172529,4416504⟩,
  ⟨4172300,4416287⟩,
  ⟨4172072,4416070⟩,
  ⟨4171844,4415854⟩,
  ⟨4171616,4415637⟩,
  ⟨4171388,4415421⟩,
  ⟨4171161,4415204⟩,
  ⟨4170933,4414988⟩,
  ⟨4170705,4414772⟩,
  ⟨4170478,4414556⟩,
  ⟨4170250,4414340⟩,
  ⟨4170023,4414124⟩,
  ⟨4169796,4413908⟩,
  ⟨4169569,4413692⟩,
  ⟨4169342,4413477⟩,
  ⟨4169115,4413261⟩,
  ⟨4168888,4413046⟩,
  ⟨4168662,4412831⟩,
  ⟨4168435,4412616⟩,
  ⟨4168209,4412400⟩,
  ⟨4167982,4412185⟩,
  ⟨4167756,4411971⟩
]

theorem screenA142000Block01984_02016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01984 screenA142000Boundary02016 screenA142000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1984 screenA142000Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02016_02048 : List CellEndpoint := [
  ⟨4167530,4411756⟩,
  ⟨4167304,4411541⟩,
  ⟨4167078,4411326⟩,
  ⟨4166852,4411112⟩,
  ⟨4166626,4410898⟩,
  ⟨4166401,4410683⟩,
  ⟨4166175,4410469⟩,
  ⟨4165950,4410255⟩,
  ⟨4165724,4410041⟩,
  ⟨4165499,4409827⟩,
  ⟨4165274,4409613⟩,
  ⟨4165049,4409399⟩,
  ⟨4164824,4409186⟩,
  ⟨4164599,4408972⟩,
  ⟨4164374,4408759⟩,
  ⟨4164150,4408545⟩,
  ⟨4163925,4408332⟩,
  ⟨4163701,4408119⟩,
  ⟨4163476,4407906⟩,
  ⟨4163252,4407693⟩,
  ⟨4163028,4407480⟩,
  ⟨4162804,4407267⟩,
  ⟨4162580,4407054⟩,
  ⟨4162356,4406842⟩,
  ⟨4162132,4406629⟩,
  ⟨4161909,4406417⟩,
  ⟨4161685,4406205⟩,
  ⟨4161462,4405992⟩,
  ⟨4161238,4405780⟩,
  ⟨4161015,4405568⟩,
  ⟨4160792,4405356⟩,
  ⟨4160569,4405145⟩
]

theorem screenA142000Block02016_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02016 screenA142000Boundary02048 screenA142000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2016 screenA142000Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01536_01600 : List CellEndpoint := screenA142000Rows01536_01568++screenA142000Rows01568_01600
theorem screenA142000Block01536_01600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01536 screenA142000Boundary01600 screenA142000Rows01536_01600 :=
  screenA142000Block01536_01568.append screenA142000Block01568_01600

def screenA142000Rows01600_01664 : List CellEndpoint := screenA142000Rows01600_01632++screenA142000Rows01632_01664
theorem screenA142000Block01600_01664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01600 screenA142000Boundary01664 screenA142000Rows01600_01664 :=
  screenA142000Block01600_01632.append screenA142000Block01632_01664

def screenA142000Rows01536_01664 : List CellEndpoint := screenA142000Rows01536_01600++screenA142000Rows01600_01664
theorem screenA142000Block01536_01664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01536 screenA142000Boundary01664 screenA142000Rows01536_01664 :=
  screenA142000Block01536_01600.append screenA142000Block01600_01664

def screenA142000Rows01664_01728 : List CellEndpoint := screenA142000Rows01664_01696++screenA142000Rows01696_01728
theorem screenA142000Block01664_01728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01664 screenA142000Boundary01728 screenA142000Rows01664_01728 :=
  screenA142000Block01664_01696.append screenA142000Block01696_01728

def screenA142000Rows01728_01792 : List CellEndpoint := screenA142000Rows01728_01760++screenA142000Rows01760_01792
theorem screenA142000Block01728_01792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01728 screenA142000Boundary01792 screenA142000Rows01728_01792 :=
  screenA142000Block01728_01760.append screenA142000Block01760_01792

def screenA142000Rows01664_01792 : List CellEndpoint := screenA142000Rows01664_01728++screenA142000Rows01728_01792
theorem screenA142000Block01664_01792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01664 screenA142000Boundary01792 screenA142000Rows01664_01792 :=
  screenA142000Block01664_01728.append screenA142000Block01728_01792

def screenA142000Rows01536_01792 : List CellEndpoint := screenA142000Rows01536_01664++screenA142000Rows01664_01792
theorem screenA142000Block01536_01792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01536 screenA142000Boundary01792 screenA142000Rows01536_01792 :=
  screenA142000Block01536_01664.append screenA142000Block01664_01792

def screenA142000Rows01792_01856 : List CellEndpoint := screenA142000Rows01792_01824++screenA142000Rows01824_01856
theorem screenA142000Block01792_01856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01792 screenA142000Boundary01856 screenA142000Rows01792_01856 :=
  screenA142000Block01792_01824.append screenA142000Block01824_01856

def screenA142000Rows01856_01920 : List CellEndpoint := screenA142000Rows01856_01888++screenA142000Rows01888_01920
theorem screenA142000Block01856_01920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01856 screenA142000Boundary01920 screenA142000Rows01856_01920 :=
  screenA142000Block01856_01888.append screenA142000Block01888_01920

def screenA142000Rows01792_01920 : List CellEndpoint := screenA142000Rows01792_01856++screenA142000Rows01856_01920
theorem screenA142000Block01792_01920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01792 screenA142000Boundary01920 screenA142000Rows01792_01920 :=
  screenA142000Block01792_01856.append screenA142000Block01856_01920

def screenA142000Rows01920_01984 : List CellEndpoint := screenA142000Rows01920_01952++screenA142000Rows01952_01984
theorem screenA142000Block01920_01984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01920 screenA142000Boundary01984 screenA142000Rows01920_01984 :=
  screenA142000Block01920_01952.append screenA142000Block01952_01984

def screenA142000Rows01984_02048 : List CellEndpoint := screenA142000Rows01984_02016++screenA142000Rows02016_02048
theorem screenA142000Block01984_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01984 screenA142000Boundary02048 screenA142000Rows01984_02048 :=
  screenA142000Block01984_02016.append screenA142000Block02016_02048

def screenA142000Rows01920_02048 : List CellEndpoint := screenA142000Rows01920_01984++screenA142000Rows01984_02048
theorem screenA142000Block01920_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01920 screenA142000Boundary02048 screenA142000Rows01920_02048 :=
  screenA142000Block01920_01984.append screenA142000Block01984_02048

def screenA142000Rows01792_02048 : List CellEndpoint := screenA142000Rows01792_01920++screenA142000Rows01920_02048
theorem screenA142000Block01792_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01792 screenA142000Boundary02048 screenA142000Rows01792_02048 :=
  screenA142000Block01792_01920.append screenA142000Block01920_02048

def screenA142000Rows01536_02048 : List CellEndpoint := screenA142000Rows01536_01792++screenA142000Rows01792_02048
theorem screenA142000Block01536_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01536 screenA142000Boundary02048 screenA142000Rows01536_02048 :=
  screenA142000Block01536_01792.append screenA142000Block01792_02048

end V8.RealModel.ScreenGrid
