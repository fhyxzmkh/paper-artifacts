import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows01536_01568 : List CellEndpoint := [
  ⟨4498832,4727359⟩,
  ⟨4498556,4727095⟩,
  ⟨4498279,4726831⟩,
  ⟨4498003,4726567⟩,
  ⟨4497727,4726303⟩,
  ⟨4497451,4726039⟩,
  ⟨4497175,4725775⟩,
  ⟨4496900,4725512⟩,
  ⟨4496624,4725249⟩,
  ⟨4496349,4724985⟩,
  ⟨4496074,4724722⟩,
  ⟨4495799,4724460⟩,
  ⟨4495524,4724197⟩,
  ⟨4495249,4723934⟩,
  ⟨4494975,4723672⟩,
  ⟨4494701,4723410⟩,
  ⟨4494426,4723148⟩,
  ⟨4494152,4722886⟩,
  ⟨4493879,4722624⟩,
  ⟨4493605,4722363⟩,
  ⟨4493331,4722101⟩,
  ⟨4493058,4721840⟩,
  ⟨4492785,4721579⟩,
  ⟨4492512,4721318⟩,
  ⟨4492239,4721057⟩,
  ⟨4491966,4720796⟩,
  ⟨4491694,4720536⟩,
  ⟨4491421,4720276⟩,
  ⟨4491149,4720015⟩,
  ⟨4490877,4719755⟩,
  ⟨4490605,4719495⟩,
  ⟨4490333,4719236⟩
]

theorem screenA353500Block01536_01568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01536 screenA353500Boundary01568 screenA353500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1536 screenA353500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01568_01600 : List CellEndpoint := [
  ⟨4490062,4718976⟩,
  ⟨4489790,4718717⟩,
  ⟨4489519,4718457⟩,
  ⟨4489248,4718198⟩,
  ⟨4488977,4717939⟩,
  ⟨4488706,4717680⟩,
  ⟨4488436,4717422⟩,
  ⟨4488165,4717163⟩,
  ⟨4487895,4716905⟩,
  ⟨4487625,4716647⟩,
  ⟨4487355,4716389⟩,
  ⟨4487085,4716131⟩,
  ⟨4486815,4715873⟩,
  ⟨4486545,4715615⟩,
  ⟨4486276,4715358⟩,
  ⟨4486007,4715100⟩,
  ⟨4485738,4714843⟩,
  ⟨4485469,4714586⟩,
  ⟨4485200,4714329⟩,
  ⟨4484931,4714073⟩,
  ⟨4484663,4713816⟩,
  ⟨4484395,4713560⟩,
  ⟨4484126,4713303⟩,
  ⟨4483858,4713047⟩,
  ⟨4483591,4712791⟩,
  ⟨4483323,4712535⟩,
  ⟨4483055,4712280⟩,
  ⟨4482788,4712024⟩,
  ⟨4482521,4711769⟩,
  ⟨4482254,4711514⟩,
  ⟨4481987,4711259⟩,
  ⟨4481720,4711004⟩
]

theorem screenA353500Block01568_01600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01568 screenA353500Boundary01600 screenA353500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1568 screenA353500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01600_01632 : List CellEndpoint := [
  ⟨4481453,4710749⟩,
  ⟨4481187,4710494⟩,
  ⟨4480920,4710240⟩,
  ⟨4480654,4709985⟩,
  ⟨4480388,4709731⟩,
  ⟨4480122,4709477⟩,
  ⟨4479857,4709223⟩,
  ⟨4479591,4708969⟩,
  ⟨4479326,4708716⟩,
  ⟨4479060,4708462⟩,
  ⟨4478795,4708209⟩,
  ⟨4478530,4707956⟩,
  ⟨4478265,4707703⟩,
  ⟨4478001,4707450⟩,
  ⟨4477736,4707197⟩,
  ⟨4477472,4706944⟩,
  ⟨4477208,4706692⟩,
  ⟨4476944,4706439⟩,
  ⟨4476680,4706187⟩,
  ⟨4476416,4705935⟩,
  ⟨4476152,4705683⟩,
  ⟨4475889,4705432⟩,
  ⟨4475625,4705180⟩,
  ⟨4475362,4704928⟩,
  ⟨4475099,4704677⟩,
  ⟨4474836,4704426⟩,
  ⟨4474574,4704175⟩,
  ⟨4474311,4703924⟩,
  ⟨4474049,4703673⟩,
  ⟨4473786,4703423⟩,
  ⟨4473524,4703172⟩,
  ⟨4473262,4702922⟩
]

theorem screenA353500Block01600_01632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01600 screenA353500Boundary01632 screenA353500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1600 screenA353500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01632_01664 : List CellEndpoint := [
  ⟨4473000,4702672⟩,
  ⟨4472738,4702421⟩,
  ⟨4472477,4702172⟩,
  ⟨4472215,4701922⟩,
  ⟨4471954,4701672⟩,
  ⟨4471693,4701423⟩,
  ⟨4471432,4701173⟩,
  ⟨4471171,4700924⟩,
  ⟨4470911,4700675⟩,
  ⟨4470650,4700426⟩,
  ⟨4470390,4700177⟩,
  ⟨4470129,4699929⟩,
  ⟨4469869,4699680⟩,
  ⟨4469609,4699432⟩,
  ⟨4469349,4699183⟩,
  ⟨4469090,4698935⟩,
  ⟨4468830,4698687⟩,
  ⟨4468571,4698440⟩,
  ⟨4468312,4698192⟩,
  ⟨4468052,4697944⟩,
  ⟨4467793,4697697⟩,
  ⟨4467535,4697450⟩,
  ⟨4467276,4697202⟩,
  ⟨4467017,4696955⟩,
  ⟨4466759,4696709⟩,
  ⟨4466501,4696462⟩,
  ⟨4466243,4696215⟩,
  ⟨4465985,4695969⟩,
  ⟨4465727,4695722⟩,
  ⟨4465469,4695476⟩,
  ⟨4465212,4695230⟩,
  ⟨4464954,4694984⟩
]

theorem screenA353500Block01632_01664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01632 screenA353500Boundary01664 screenA353500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1632 screenA353500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01664_01696 : List CellEndpoint := [
  ⟨4464697,4694739⟩,
  ⟨4464440,4694493⟩,
  ⟨4464183,4694247⟩,
  ⟨4463926,4694002⟩,
  ⟨4463669,4693757⟩,
  ⟨4463413,4693512⟩,
  ⟨4463156,4693267⟩,
  ⟨4462900,4693022⟩,
  ⟨4462644,4692777⟩,
  ⟨4462388,4692533⟩,
  ⟨4462132,4692288⟩,
  ⟨4461876,4692044⟩,
  ⟨4461621,4691800⟩,
  ⟨4461365,4691556⟩,
  ⟨4461110,4691312⟩,
  ⟨4460855,4691068⟩,
  ⟨4460600,4690825⟩,
  ⟨4460345,4690581⟩,
  ⟨4460090,4690338⟩,
  ⟨4459835,4690095⟩,
  ⟨4459581,4689851⟩,
  ⟨4459327,4689609⟩,
  ⟨4459072,4689366⟩,
  ⟨4458818,4689123⟩,
  ⟨4458564,4688880⟩,
  ⟨4458311,4688638⟩,
  ⟨4458057,4688396⟩,
  ⟨4457803,4688154⟩,
  ⟨4457550,4687912⟩,
  ⟨4457297,4687670⟩,
  ⟨4457044,4687428⟩,
  ⟨4456791,4687186⟩
]

theorem screenA353500Block01664_01696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01664 screenA353500Boundary01696 screenA353500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1664 screenA353500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01696_01728 : List CellEndpoint := [
  ⟨4456538,4686945⟩,
  ⟨4456285,4686703⟩,
  ⟨4456033,4686462⟩,
  ⟨4455780,4686221⟩,
  ⟨4455528,4685980⟩,
  ⟨4455276,4685739⟩,
  ⟨4455024,4685498⟩,
  ⟨4454772,4685258⟩,
  ⟨4454520,4685017⟩,
  ⟨4454269,4684777⟩,
  ⟨4454017,4684537⟩,
  ⟨4453766,4684297⟩,
  ⟨4453514,4684057⟩,
  ⟨4453263,4683817⟩,
  ⟨4453012,4683577⟩,
  ⟨4452762,4683338⟩,
  ⟨4452511,4683098⟩,
  ⟨4452260,4682859⟩,
  ⟨4452010,4682620⟩,
  ⟨4451760,4682381⟩,
  ⟨4451510,4682142⟩,
  ⟨4451260,4681903⟩,
  ⟨4451010,4681664⟩,
  ⟨4450760,4681426⟩,
  ⟨4450510,4681188⟩,
  ⟨4450261,4680949⟩,
  ⟨4450011,4680711⟩,
  ⟨4449762,4680473⟩,
  ⟨4449513,4680235⟩,
  ⟨4449264,4679997⟩,
  ⟨4449015,4679760⟩,
  ⟨4448767,4679522⟩
]

theorem screenA353500Block01696_01728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01696 screenA353500Boundary01728 screenA353500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1696 screenA353500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01728_01760 : List CellEndpoint := [
  ⟨4448518,4679285⟩,
  ⟨4448270,4679048⟩,
  ⟨4448021,4678810⟩,
  ⟨4447773,4678573⟩,
  ⟨4447525,4678337⟩,
  ⟨4447277,4678100⟩,
  ⟨4447029,4677863⟩,
  ⟨4446782,4677627⟩,
  ⟨4446534,4677390⟩,
  ⟨4446287,4677154⟩,
  ⟨4446040,4676918⟩,
  ⟨4445792,4676682⟩,
  ⟨4445545,4676446⟩,
  ⟨4445299,4676210⟩,
  ⟨4445052,4675975⟩,
  ⟨4444805,4675739⟩,
  ⟨4444559,4675504⟩,
  ⟨4444312,4675268⟩,
  ⟨4444066,4675033⟩,
  ⟨4443820,4674798⟩,
  ⟨4443574,4674563⟩,
  ⟨4443328,4674329⟩,
  ⟨4443082,4674094⟩,
  ⟨4442837,4673859⟩,
  ⟨4442591,4673625⟩,
  ⟨4442346,4673391⟩,
  ⟨4442101,4673157⟩,
  ⟨4441856,4672923⟩,
  ⟨4441611,4672689⟩,
  ⟨4441366,4672455⟩,
  ⟨4441121,4672221⟩,
  ⟨4440877,4671988⟩
]

theorem screenA353500Block01728_01760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01728 screenA353500Boundary01760 screenA353500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1728 screenA353500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01760_01792 : List CellEndpoint := [
  ⟨4440632,4671754⟩,
  ⟨4440388,4671521⟩,
  ⟨4440144,4671288⟩,
  ⟨4439900,4671055⟩,
  ⟨4439656,4670822⟩,
  ⟨4439412,4670589⟩,
  ⟨4439168,4670356⟩,
  ⟨4438925,4670124⟩,
  ⟨4438681,4669891⟩,
  ⟨4438438,4669659⟩,
  ⟨4438195,4669427⟩,
  ⟨4437952,4669195⟩,
  ⟨4437709,4668963⟩,
  ⟨4437466,4668731⟩,
  ⟨4437223,4668499⟩,
  ⟨4436981,4668268⟩,
  ⟨4436738,4668036⟩,
  ⟨4436496,4667805⟩,
  ⟨4436254,4667573⟩,
  ⟨4436012,4667342⟩,
  ⟨4435770,4667111⟩,
  ⟨4435528,4666880⟩,
  ⟨4435286,4666650⟩,
  ⟨4435045,4666419⟩,
  ⟨4434803,4666188⟩,
  ⟨4434562,4665958⟩,
  ⟨4434321,4665728⟩,
  ⟨4434080,4665498⟩,
  ⟨4433839,4665268⟩,
  ⟨4433598,4665038⟩,
  ⟨4433357,4664808⟩,
  ⟨4433116,4664578⟩
]

theorem screenA353500Block01760_01792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01760 screenA353500Boundary01792 screenA353500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1760 screenA353500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01792_01824 : List CellEndpoint := [
  ⟨4432876,4664348⟩,
  ⟨4432636,4664119⟩,
  ⟨4432395,4663890⟩,
  ⟨4432155,4663660⟩,
  ⟨4431915,4663431⟩,
  ⟨4431675,4663202⟩,
  ⟨4431436,4662973⟩,
  ⟨4431196,4662745⟩,
  ⟨4430957,4662516⟩,
  ⟨4430717,4662287⟩,
  ⟨4430478,4662059⟩,
  ⟨4430239,4661831⟩,
  ⟨4430000,4661603⟩,
  ⟨4429761,4661375⟩,
  ⟨4429522,4661147⟩,
  ⟨4429284,4660919⟩,
  ⟨4429045,4660691⟩,
  ⟨4428807,4660463⟩,
  ⟨4428568,4660236⟩,
  ⟨4428330,4660009⟩,
  ⟨4428092,4659781⟩,
  ⟨4427854,4659554⟩,
  ⟨4427616,4659327⟩,
  ⟨4427379,4659100⟩,
  ⟨4427141,4658873⟩,
  ⟨4426904,4658647⟩,
  ⟨4426666,4658420⟩,
  ⟨4426429,4658194⟩,
  ⟨4426192,4657967⟩,
  ⟨4425955,4657741⟩,
  ⟨4425718,4657515⟩,
  ⟨4425481,4657289⟩
]

theorem screenA353500Block01792_01824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01792 screenA353500Boundary01824 screenA353500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1792 screenA353500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01824_01856 : List CellEndpoint := [
  ⟨4425245,4657063⟩,
  ⟨4425008,4656837⟩,
  ⟨4424772,4656612⟩,
  ⟨4424536,4656386⟩,
  ⟨4424299,4656161⟩,
  ⟨4424063,4655935⟩,
  ⟨4423828,4655710⟩,
  ⟨4423592,4655485⟩,
  ⟨4423356,4655260⟩,
  ⟨4423120,4655035⟩,
  ⟨4422885,4654811⟩,
  ⟨4422650,4654586⟩,
  ⟨4422414,4654361⟩,
  ⟨4422179,4654137⟩,
  ⟨4421944,4653913⟩,
  ⟨4421710,4653688⟩,
  ⟨4421475,4653464⟩,
  ⟨4421240,4653240⟩,
  ⟨4421006,4653017⟩,
  ⟨4420771,4652793⟩,
  ⟨4420537,4652569⟩,
  ⟨4420303,4652346⟩,
  ⟨4420069,4652122⟩,
  ⟨4419835,4651899⟩,
  ⟨4419601,4651676⟩,
  ⟨4419367,4651453⟩,
  ⟨4419134,4651230⟩,
  ⟨4418900,4651007⟩,
  ⟨4418667,4650784⟩,
  ⟨4418434,4650561⟩,
  ⟨4418200,4650339⟩,
  ⟨4417967,4650117⟩
]

theorem screenA353500Block01824_01856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01824 screenA353500Boundary01856 screenA353500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1824 screenA353500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01856_01888 : List CellEndpoint := [
  ⟨4417734,4649894⟩,
  ⟨4417502,4649672⟩,
  ⟨4417269,4649450⟩,
  ⟨4417036,4649228⟩,
  ⟨4416804,4649006⟩,
  ⟨4416572,4648784⟩,
  ⟨4416339,4648563⟩,
  ⟨4416107,4648341⟩,
  ⟨4415875,4648120⟩,
  ⟨4415643,4647898⟩,
  ⟨4415412,4647677⟩,
  ⟨4415180,4647456⟩,
  ⟨4414948,4647235⟩,
  ⟨4414717,4647014⟩,
  ⟨4414486,4646793⟩,
  ⟨4414254,4646573⟩,
  ⟨4414023,4646352⟩,
  ⟨4413792,4646132⟩,
  ⟨4413562,4645911⟩,
  ⟨4413331,4645691⟩,
  ⟨4413100,4645471⟩,
  ⟨4412870,4645251⟩,
  ⟨4412639,4645031⟩,
  ⟨4412409,4644811⟩,
  ⟨4412179,4644592⟩,
  ⟨4411949,4644372⟩,
  ⟨4411719,4644153⟩,
  ⟨4411489,4643933⟩,
  ⟨4411259,4643714⟩,
  ⟨4411029,4643495⟩,
  ⟨4410800,4643276⟩,
  ⟨4410570,4643057⟩
]

theorem screenA353500Block01856_01888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01856 screenA353500Boundary01888 screenA353500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1856 screenA353500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01888_01920 : List CellEndpoint := [
  ⟨4410341,4642838⟩,
  ⟨4410112,4642619⟩,
  ⟨4409883,4642401⟩,
  ⟨4409654,4642182⟩,
  ⟨4409425,4641964⟩,
  ⟨4409196,4641745⟩,
  ⟨4408967,4641527⟩,
  ⟨4408739,4641309⟩,
  ⟨4408510,4641091⟩,
  ⟨4408282,4640873⟩,
  ⟨4408054,4640655⟩,
  ⟨4407826,4640438⟩,
  ⟨4407598,4640220⟩,
  ⟨4407370,4640003⟩,
  ⟨4407142,4639785⟩,
  ⟨4406914,4639568⟩,
  ⟨4406687,4639351⟩,
  ⟨4406459,4639134⟩,
  ⟨4406232,4638917⟩,
  ⟨4406005,4638700⟩,
  ⟨4405778,4638483⟩,
  ⟨4405551,4638267⟩,
  ⟨4405324,4638050⟩,
  ⟨4405097,4637834⟩,
  ⟨4404870,4637617⟩,
  ⟨4404644,4637401⟩,
  ⟨4404417,4637185⟩,
  ⟨4404191,4636969⟩,
  ⟨4403965,4636753⟩,
  ⟨4403739,4636537⟩,
  ⟨4403512,4636322⟩,
  ⟨4403287,4636106⟩
]

theorem screenA353500Block01888_01920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01888 screenA353500Boundary01920 screenA353500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1888 screenA353500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01920_01952 : List CellEndpoint := [
  ⟨4403061,4635891⟩,
  ⟨4402835,4635675⟩,
  ⟨4402609,4635460⟩,
  ⟨4402384,4635245⟩,
  ⟨4402158,4635030⟩,
  ⟨4401933,4634815⟩,
  ⟨4401708,4634600⟩,
  ⟨4401483,4634385⟩,
  ⟨4401258,4634170⟩,
  ⟨4401033,4633956⟩,
  ⟨4400808,4633741⟩,
  ⟨4400584,4633527⟩,
  ⟨4400359,4633313⟩,
  ⟨4400135,4633098⟩,
  ⟨4399910,4632884⟩,
  ⟨4399686,4632670⟩,
  ⟨4399462,4632457⟩,
  ⟨4399238,4632243⟩,
  ⟨4399014,4632029⟩,
  ⟨4398790,4631816⟩,
  ⟨4398566,4631602⟩,
  ⟨4398343,4631389⟩,
  ⟨4398119,4631176⟩,
  ⟨4397896,4630962⟩,
  ⟨4397672,4630749⟩,
  ⟨4397449,4630536⟩,
  ⟨4397226,4630324⟩,
  ⟨4397003,4630111⟩,
  ⟨4396780,4629898⟩,
  ⟨4396558,4629686⟩,
  ⟨4396335,4629473⟩,
  ⟨4396112,4629261⟩
]

theorem screenA353500Block01920_01952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01920 screenA353500Boundary01952 screenA353500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1920 screenA353500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01952_01984 : List CellEndpoint := [
  ⟨4395890,4629049⟩,
  ⟨4395667,4628836⟩,
  ⟨4395445,4628624⟩,
  ⟨4395223,4628412⟩,
  ⟨4395001,4628201⟩,
  ⟨4394779,4627989⟩,
  ⟨4394557,4627777⟩,
  ⟨4394335,4627566⟩,
  ⟨4394114,4627354⟩,
  ⟨4393892,4627143⟩,
  ⟨4393671,4626932⟩,
  ⟨4393450,4626720⟩,
  ⟨4393228,4626509⟩,
  ⟨4393007,4626298⟩,
  ⟨4392786,4626088⟩,
  ⟨4392565,4625877⟩,
  ⟨4392344,4625666⟩,
  ⟨4392124,4625456⟩,
  ⟨4391903,4625245⟩,
  ⟨4391683,4625035⟩,
  ⟨4391462,4624824⟩,
  ⟨4391242,4624614⟩,
  ⟨4391022,4624404⟩,
  ⟨4390802,4624194⟩,
  ⟨4390582,4623984⟩,
  ⟨4390362,4623775⟩,
  ⟨4390142,4623565⟩,
  ⟨4389922,4623355⟩,
  ⟨4389702,4623146⟩,
  ⟨4389483,4622936⟩,
  ⟨4389264,4622727⟩,
  ⟨4389044,4622518⟩
]

theorem screenA353500Block01952_01984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01952 screenA353500Boundary01984 screenA353500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1952 screenA353500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01984_02016 : List CellEndpoint := [
  ⟨4388825,4622309⟩,
  ⟨4388606,4622100⟩,
  ⟨4388387,4621891⟩,
  ⟨4388168,4621682⟩,
  ⟨4387949,4621473⟩,
  ⟨4387731,4621265⟩,
  ⟨4387512,4621056⟩,
  ⟨4387293,4620848⟩,
  ⟨4387075,4620639⟩,
  ⟨4386857,4620431⟩,
  ⟨4386639,4620223⟩,
  ⟨4386420,4620015⟩,
  ⟨4386202,4619807⟩,
  ⟨4385985,4619599⟩,
  ⟨4385767,4619391⟩,
  ⟨4385549,4619184⟩,
  ⟨4385331,4618976⟩,
  ⟨4385114,4618769⟩,
  ⟨4384897,4618561⟩,
  ⟨4384679,4618354⟩,
  ⟨4384462,4618147⟩,
  ⟨4384245,4617940⟩,
  ⟨4384028,4617733⟩,
  ⟨4383811,4617526⟩,
  ⟨4383594,4617319⟩,
  ⟨4383377,4617112⟩,
  ⟨4383161,4616906⟩,
  ⟨4382944,4616699⟩,
  ⟨4382728,4616493⟩,
  ⟨4382512,4616286⟩,
  ⟨4382295,4616080⟩,
  ⟨4382079,4615874⟩
]

theorem screenA353500Block01984_02016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01984 screenA353500Boundary02016 screenA353500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1984 screenA353500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02016_02048 : List CellEndpoint := [
  ⟨4381863,4615668⟩,
  ⟨4381647,4615462⟩,
  ⟨4381431,4615256⟩,
  ⟨4381216,4615050⟩,
  ⟨4381000,4614845⟩,
  ⟨4380784,4614639⟩,
  ⟨4380569,4614434⟩,
  ⟨4380354,4614228⟩,
  ⟨4380138,4614023⟩,
  ⟨4379923,4613818⟩,
  ⟨4379708,4613613⟩,
  ⟨4379493,4613408⟩,
  ⟨4379278,4613203⟩,
  ⟨4379063,4612998⟩,
  ⟨4378849,4612793⟩,
  ⟨4378634,4612588⟩,
  ⟨4378420,4612384⟩,
  ⟨4378205,4612179⟩,
  ⟨4377991,4611975⟩,
  ⟨4377777,4611771⟩,
  ⟨4377563,4611566⟩,
  ⟨4377349,4611362⟩,
  ⟨4377135,4611158⟩,
  ⟨4376921,4610954⟩,
  ⟨4376707,4610751⟩,
  ⟨4376494,4610547⟩,
  ⟨4376280,4610343⟩,
  ⟨4376067,4610140⟩,
  ⟨4375853,4609936⟩,
  ⟨4375640,4609733⟩,
  ⟨4375427,4609529⟩,
  ⟨4375214,4609326⟩
]

theorem screenA353500Block02016_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02016 screenA353500Boundary02048 screenA353500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2016 screenA353500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01536_01600 : List CellEndpoint := screenA353500Rows01536_01568++screenA353500Rows01568_01600
theorem screenA353500Block01536_01600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01536 screenA353500Boundary01600 screenA353500Rows01536_01600 :=
  screenA353500Block01536_01568.append screenA353500Block01568_01600

def screenA353500Rows01600_01664 : List CellEndpoint := screenA353500Rows01600_01632++screenA353500Rows01632_01664
theorem screenA353500Block01600_01664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01600 screenA353500Boundary01664 screenA353500Rows01600_01664 :=
  screenA353500Block01600_01632.append screenA353500Block01632_01664

def screenA353500Rows01536_01664 : List CellEndpoint := screenA353500Rows01536_01600++screenA353500Rows01600_01664
theorem screenA353500Block01536_01664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01536 screenA353500Boundary01664 screenA353500Rows01536_01664 :=
  screenA353500Block01536_01600.append screenA353500Block01600_01664

def screenA353500Rows01664_01728 : List CellEndpoint := screenA353500Rows01664_01696++screenA353500Rows01696_01728
theorem screenA353500Block01664_01728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01664 screenA353500Boundary01728 screenA353500Rows01664_01728 :=
  screenA353500Block01664_01696.append screenA353500Block01696_01728

def screenA353500Rows01728_01792 : List CellEndpoint := screenA353500Rows01728_01760++screenA353500Rows01760_01792
theorem screenA353500Block01728_01792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01728 screenA353500Boundary01792 screenA353500Rows01728_01792 :=
  screenA353500Block01728_01760.append screenA353500Block01760_01792

def screenA353500Rows01664_01792 : List CellEndpoint := screenA353500Rows01664_01728++screenA353500Rows01728_01792
theorem screenA353500Block01664_01792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01664 screenA353500Boundary01792 screenA353500Rows01664_01792 :=
  screenA353500Block01664_01728.append screenA353500Block01728_01792

def screenA353500Rows01536_01792 : List CellEndpoint := screenA353500Rows01536_01664++screenA353500Rows01664_01792
theorem screenA353500Block01536_01792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01536 screenA353500Boundary01792 screenA353500Rows01536_01792 :=
  screenA353500Block01536_01664.append screenA353500Block01664_01792

def screenA353500Rows01792_01856 : List CellEndpoint := screenA353500Rows01792_01824++screenA353500Rows01824_01856
theorem screenA353500Block01792_01856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01792 screenA353500Boundary01856 screenA353500Rows01792_01856 :=
  screenA353500Block01792_01824.append screenA353500Block01824_01856

def screenA353500Rows01856_01920 : List CellEndpoint := screenA353500Rows01856_01888++screenA353500Rows01888_01920
theorem screenA353500Block01856_01920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01856 screenA353500Boundary01920 screenA353500Rows01856_01920 :=
  screenA353500Block01856_01888.append screenA353500Block01888_01920

def screenA353500Rows01792_01920 : List CellEndpoint := screenA353500Rows01792_01856++screenA353500Rows01856_01920
theorem screenA353500Block01792_01920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01792 screenA353500Boundary01920 screenA353500Rows01792_01920 :=
  screenA353500Block01792_01856.append screenA353500Block01856_01920

def screenA353500Rows01920_01984 : List CellEndpoint := screenA353500Rows01920_01952++screenA353500Rows01952_01984
theorem screenA353500Block01920_01984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01920 screenA353500Boundary01984 screenA353500Rows01920_01984 :=
  screenA353500Block01920_01952.append screenA353500Block01952_01984

def screenA353500Rows01984_02048 : List CellEndpoint := screenA353500Rows01984_02016++screenA353500Rows02016_02048
theorem screenA353500Block01984_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01984 screenA353500Boundary02048 screenA353500Rows01984_02048 :=
  screenA353500Block01984_02016.append screenA353500Block02016_02048

def screenA353500Rows01920_02048 : List CellEndpoint := screenA353500Rows01920_01984++screenA353500Rows01984_02048
theorem screenA353500Block01920_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01920 screenA353500Boundary02048 screenA353500Rows01920_02048 :=
  screenA353500Block01920_01984.append screenA353500Block01984_02048

def screenA353500Rows01792_02048 : List CellEndpoint := screenA353500Rows01792_01920++screenA353500Rows01920_02048
theorem screenA353500Block01792_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01792 screenA353500Boundary02048 screenA353500Rows01792_02048 :=
  screenA353500Block01792_01920.append screenA353500Block01920_02048

def screenA353500Rows01536_02048 : List CellEndpoint := screenA353500Rows01536_01792++screenA353500Rows01792_02048
theorem screenA353500Block01536_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01536 screenA353500Boundary02048 screenA353500Rows01536_02048 :=
  screenA353500Block01536_01792.append screenA353500Block01792_02048

end V8.RealModel.ScreenGrid
