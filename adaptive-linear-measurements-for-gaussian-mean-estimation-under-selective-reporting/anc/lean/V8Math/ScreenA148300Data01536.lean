import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows01536_01568 : List CellEndpoint := [
  ⟨4301942,4539599⟩,
  ⟨4301654,4539324⟩,
  ⟨4301366,4539050⟩,
  ⟨4301078,4538776⟩,
  ⟨4300790,4538502⟩,
  ⟨4300503,4538228⟩,
  ⟨4300216,4537954⟩,
  ⟨4299928,4537681⟩,
  ⟨4299641,4537407⟩,
  ⟨4299355,4537134⟩,
  ⟨4299068,4536861⟩,
  ⟨4298781,4536588⟩,
  ⟨4298495,4536316⟩,
  ⟨4298209,4536043⟩,
  ⟨4297923,4535771⟩,
  ⟨4297637,4535498⟩,
  ⟨4297352,4535226⟩,
  ⟨4297066,4534954⟩,
  ⟨4296781,4534683⟩,
  ⟨4296496,4534411⟩,
  ⟨4296211,4534140⟩,
  ⟨4295926,4533869⟩,
  ⟨4295641,4533597⟩,
  ⟨4295357,4533326⟩,
  ⟨4295072,4533056⟩,
  ⟨4294788,4532785⟩,
  ⟨4294504,4532515⟩,
  ⟨4294220,4532244⟩,
  ⟨4293937,4531974⟩,
  ⟨4293653,4531704⟩,
  ⟨4293370,4531434⟩,
  ⟨4293087,4531165⟩
]

theorem screenA148300Block01536_01568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01536 screenA148300Boundary01568 screenA148300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1536 screenA148300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01568_01600 : List CellEndpoint := [
  ⟨4292804,4530895⟩,
  ⟨4292521,4530626⟩,
  ⟨4292238,4530357⟩,
  ⟨4291956,4530088⟩,
  ⟨4291673,4529819⟩,
  ⟨4291391,4529550⟩,
  ⟨4291109,4529281⟩,
  ⟨4290827,4529013⟩,
  ⟨4290546,4528745⟩,
  ⟨4290264,4528477⟩,
  ⟨4289983,4528209⟩,
  ⟨4289702,4527941⟩,
  ⟨4289420,4527673⟩,
  ⟨4289140,4527406⟩,
  ⟨4288859,4527138⟩,
  ⟨4288578,4526871⟩,
  ⟨4288298,4526604⟩,
  ⟨4288018,4526337⟩,
  ⟨4287737,4526071⟩,
  ⟨4287458,4525804⟩,
  ⟨4287178,4525538⟩,
  ⟨4286898,4525271⟩,
  ⟨4286619,4525005⟩,
  ⟨4286339,4524739⟩,
  ⟨4286060,4524474⟩,
  ⟨4285781,4524208⟩,
  ⟨4285502,4523942⟩,
  ⟨4285224,4523677⟩,
  ⟨4284945,4523412⟩,
  ⟨4284667,4523147⟩,
  ⟨4284389,4522882⟩,
  ⟨4284111,4522617⟩
]

theorem screenA148300Block01568_01600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01568 screenA148300Boundary01600 screenA148300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1568 screenA148300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01600_01632 : List CellEndpoint := [
  ⟨4283833,4522353⟩,
  ⟨4283555,4522088⟩,
  ⟨4283278,4521824⟩,
  ⟨4283000,4521560⟩,
  ⟨4282723,4521296⟩,
  ⟨4282446,4521032⟩,
  ⟨4282169,4520768⟩,
  ⟨4281892,4520505⟩,
  ⟨4281615,4520241⟩,
  ⟨4281339,4519978⟩,
  ⟨4281063,4519715⟩,
  ⟨4280787,4519452⟩,
  ⟨4280511,4519189⟩,
  ⟨4280235,4518927⟩,
  ⟨4279959,4518664⟩,
  ⟨4279683,4518402⟩,
  ⟨4279408,4518140⟩,
  ⟨4279133,4517878⟩,
  ⟨4278858,4517616⟩,
  ⟨4278583,4517354⟩,
  ⟨4278308,4517093⟩,
  ⟨4278033,4516831⟩,
  ⟨4277759,4516570⟩,
  ⟨4277485,4516309⟩,
  ⟨4277211,4516048⟩,
  ⟨4276937,4515787⟩,
  ⟨4276663,4515526⟩,
  ⟨4276389,4515265⟩,
  ⟨4276115,4515005⟩,
  ⟨4275842,4514745⟩,
  ⟨4275569,4514485⟩,
  ⟨4275296,4514225⟩
]

theorem screenA148300Block01600_01632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01600 screenA148300Boundary01632 screenA148300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1600 screenA148300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01632_01664 : List CellEndpoint := [
  ⟨4275023,4513965⟩,
  ⟨4274750,4513705⟩,
  ⟨4274477,4513446⟩,
  ⟨4274205,4513186⟩,
  ⟨4273932,4512927⟩,
  ⟨4273660,4512668⟩,
  ⟨4273388,4512409⟩,
  ⟨4273116,4512150⟩,
  ⟨4272845,4511891⟩,
  ⟨4272573,4511633⟩,
  ⟨4272302,4511374⟩,
  ⟨4272030,4511116⟩,
  ⟨4271759,4510858⟩,
  ⟨4271488,4510600⟩,
  ⟨4271217,4510342⟩,
  ⟨4270947,4510085⟩,
  ⟨4270676,4509827⟩,
  ⟨4270406,4509570⟩,
  ⟨4270135,4509313⟩,
  ⟨4269865,4509055⟩,
  ⟨4269595,4508798⟩,
  ⟨4269326,4508542⟩,
  ⟨4269056,4508285⟩,
  ⟨4268786,4508028⟩,
  ⟨4268517,4507772⟩,
  ⟨4268248,4507516⟩,
  ⟨4267979,4507260⟩,
  ⟨4267710,4507004⟩,
  ⟨4267441,4506748⟩,
  ⟨4267173,4506492⟩,
  ⟨4266904,4506237⟩,
  ⟨4266636,4505981⟩
]

theorem screenA148300Block01632_01664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01632 screenA148300Boundary01664 screenA148300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1632 screenA148300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01664_01696 : List CellEndpoint := [
  ⟨4266368,4505726⟩,
  ⟨4266099,4505471⟩,
  ⟨4265832,4505216⟩,
  ⟨4265564,4504961⟩,
  ⟨4265296,4504706⟩,
  ⟨4265029,4504452⟩,
  ⟨4264761,4504197⟩,
  ⟨4264494,4503943⟩,
  ⟨4264227,4503689⟩,
  ⟨4263960,4503435⟩,
  ⟨4263694,4503181⟩,
  ⟨4263427,4502927⟩,
  ⟨4263161,4502674⟩,
  ⟨4262894,4502420⟩,
  ⟨4262628,4502167⟩,
  ⟨4262362,4501914⟩,
  ⟨4262096,4501661⟩,
  ⟨4261830,4501408⟩,
  ⟨4261565,4501155⟩,
  ⟨4261299,4500902⟩,
  ⟨4261034,4500650⟩,
  ⟨4260769,4500398⟩,
  ⟨4260504,4500145⟩,
  ⟨4260239,4499893⟩,
  ⟨4259974,4499641⟩,
  ⟨4259710,4499389⟩,
  ⟨4259445,4499138⟩,
  ⟨4259181,4498886⟩,
  ⟨4258917,4498635⟩,
  ⟨4258653,4498384⟩,
  ⟨4258389,4498132⟩,
  ⟨4258125,4497881⟩
]

theorem screenA148300Block01664_01696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01664 screenA148300Boundary01696 screenA148300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1664 screenA148300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01696_01728 : List CellEndpoint := [
  ⟨4257861,4497631⟩,
  ⟨4257598,4497380⟩,
  ⟨4257335,4497129⟩,
  ⟨4257071,4496879⟩,
  ⟨4256808,4496629⟩,
  ⟨4256546,4496378⟩,
  ⟨4256283,4496128⟩,
  ⟨4256020,4495878⟩,
  ⟨4255758,4495629⟩,
  ⟨4255495,4495379⟩,
  ⟨4255233,4495129⟩,
  ⟨4254971,4494880⟩,
  ⟨4254709,4494631⟩,
  ⟨4254447,4494382⟩,
  ⟨4254186,4494133⟩,
  ⟨4253924,4493884⟩,
  ⟨4253663,4493635⟩,
  ⟨4253401,4493386⟩,
  ⟨4253140,4493138⟩,
  ⟨4252879,4492890⟩,
  ⟨4252619,4492642⟩,
  ⟨4252358,4492393⟩,
  ⟨4252097,4492146⟩,
  ⟨4251837,4491898⟩,
  ⟨4251577,4491650⟩,
  ⟨4251316,4491403⟩,
  ⟨4251056,4491155⟩,
  ⟨4250797,4490908⟩,
  ⟨4250537,4490661⟩,
  ⟨4250277,4490414⟩,
  ⟨4250018,4490167⟩,
  ⟨4249758,4489920⟩
]

theorem screenA148300Block01696_01728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01696 screenA148300Boundary01728 screenA148300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1696 screenA148300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01728_01760 : List CellEndpoint := [
  ⟨4249499,4489673⟩,
  ⟨4249240,4489427⟩,
  ⟨4248981,4489181⟩,
  ⟨4248722,4488934⟩,
  ⟨4248464,4488688⟩,
  ⟨4248205,4488442⟩,
  ⟨4247947,4488197⟩,
  ⟨4247689,4487951⟩,
  ⟨4247431,4487705⟩,
  ⟨4247173,4487460⟩,
  ⟨4246915,4487214⟩,
  ⟨4246657,4486969⟩,
  ⟨4246399,4486724⟩,
  ⟨4246142,4486479⟩,
  ⟨4245885,4486234⟩,
  ⟨4245627,4485990⟩,
  ⟨4245370,4485745⟩,
  ⟨4245114,4485501⟩,
  ⟨4244857,4485257⟩,
  ⟨4244600,4485012⟩,
  ⟨4244344,4484768⟩,
  ⟨4244087,4484524⟩,
  ⟨4243831,4484281⟩,
  ⟨4243575,4484037⟩,
  ⟨4243319,4483793⟩,
  ⟨4243063,4483550⟩,
  ⟨4242807,4483307⟩,
  ⟨4242552,4483064⟩,
  ⟨4242296,4482821⟩,
  ⟨4242041,4482578⟩,
  ⟨4241786,4482335⟩,
  ⟨4241531,4482092⟩
]

theorem screenA148300Block01728_01760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01728 screenA148300Boundary01760 screenA148300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1728 screenA148300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01760_01792 : List CellEndpoint := [
  ⟨4241276,4481850⟩,
  ⟨4241021,4481607⟩,
  ⟨4240766,4481365⟩,
  ⟨4240512,4481123⟩,
  ⟨4240257,4480881⟩,
  ⟨4240003,4480639⟩,
  ⟨4239749,4480397⟩,
  ⟨4239495,4480156⟩,
  ⟨4239241,4479914⟩,
  ⟨4238987,4479673⟩,
  ⟨4238734,4479431⟩,
  ⟨4238480,4479190⟩,
  ⟨4238227,4478949⟩,
  ⟨4237973,4478708⟩,
  ⟨4237720,4478468⟩,
  ⟨4237467,4478227⟩,
  ⟨4237215,4477986⟩,
  ⟨4236962,4477746⟩,
  ⟨4236709,4477506⟩,
  ⟨4236457,4477266⟩,
  ⟨4236204,4477026⟩,
  ⟨4235952,4476786⟩,
  ⟨4235700,4476546⟩,
  ⟨4235448,4476306⟩,
  ⟨4235196,4476067⟩,
  ⟨4234945,4475827⟩,
  ⟨4234693,4475588⟩,
  ⟨4234442,4475349⟩,
  ⟨4234190,4475110⟩,
  ⟨4233939,4474871⟩,
  ⟨4233688,4474632⟩,
  ⟨4233437,4474393⟩
]

theorem screenA148300Block01760_01792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01760 screenA148300Boundary01792 screenA148300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1760 screenA148300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01792_01824 : List CellEndpoint := [
  ⟨4233186,4474155⟩,
  ⟨4232935,4473916⟩,
  ⟨4232685,4473678⟩,
  ⟨4232434,4473440⟩,
  ⟨4232184,4473202⟩,
  ⟨4231934,4472964⟩,
  ⟨4231684,4472726⟩,
  ⟨4231434,4472488⟩,
  ⟨4231184,4472251⟩,
  ⟨4230934,4472013⟩,
  ⟨4230685,4471776⟩,
  ⟨4230435,4471539⟩,
  ⟨4230186,4471301⟩,
  ⟨4229937,4471064⟩,
  ⟨4229688,4470828⟩,
  ⟨4229439,4470591⟩,
  ⟨4229190,4470354⟩,
  ⟨4228942,4470118⟩,
  ⟨4228693,4469881⟩,
  ⟨4228444,4469645⟩,
  ⟨4228196,4469409⟩,
  ⟨4227948,4469173⟩,
  ⟨4227700,4468937⟩,
  ⟨4227452,4468701⟩,
  ⟨4227204,4468465⟩,
  ⟨4226956,4468230⟩,
  ⟨4226709,4467994⟩,
  ⟨4226461,4467759⟩,
  ⟨4226214,4467524⟩,
  ⟨4225967,4467289⟩,
  ⟨4225720,4467054⟩,
  ⟨4225473,4466819⟩
]

theorem screenA148300Block01792_01824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01792 screenA148300Boundary01824 screenA148300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1792 screenA148300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01824_01856 : List CellEndpoint := [
  ⟨4225226,4466584⟩,
  ⟨4224979,4466349⟩,
  ⟨4224733,4466115⟩,
  ⟨4224486,4465881⟩,
  ⟨4224240,4465646⟩,
  ⟨4223994,4465412⟩,
  ⟨4223748,4465178⟩,
  ⟨4223502,4464944⟩,
  ⟨4223256,4464710⟩,
  ⟨4223010,4464477⟩,
  ⟨4222764,4464243⟩,
  ⟨4222519,4464010⟩,
  ⟨4222273,4463776⟩,
  ⟨4222028,4463543⟩,
  ⟨4221783,4463310⟩,
  ⟨4221538,4463077⟩,
  ⟨4221293,4462844⟩,
  ⟨4221048,4462611⟩,
  ⟨4220804,4462379⟩,
  ⟨4220559,4462146⟩,
  ⟨4220315,4461914⟩,
  ⟨4220070,4461681⟩,
  ⟨4219826,4461449⟩,
  ⟨4219582,4461217⟩,
  ⟨4219338,4460985⟩,
  ⟨4219094,4460753⟩,
  ⟨4218851,4460522⟩,
  ⟨4218607,4460290⟩,
  ⟨4218364,4460059⟩,
  ⟨4218120,4459827⟩,
  ⟨4217877,4459596⟩,
  ⟨4217634,4459365⟩
]

theorem screenA148300Block01824_01856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01824 screenA148300Boundary01856 screenA148300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1824 screenA148300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01856_01888 : List CellEndpoint := [
  ⟨4217391,4459134⟩,
  ⟨4217148,4458903⟩,
  ⟨4216905,4458672⟩,
  ⟨4216663,4458441⟩,
  ⟨4216420,4458211⟩,
  ⟨4216178,4457980⟩,
  ⟨4215935,4457750⟩,
  ⟨4215693,4457519⟩,
  ⟨4215451,4457289⟩,
  ⟨4215209,4457059⟩,
  ⟨4214967,4456829⟩,
  ⟨4214726,4456600⟩,
  ⟨4214484,4456370⟩,
  ⟨4214243,4456140⟩,
  ⟨4214001,4455911⟩,
  ⟨4213760,4455681⟩,
  ⟨4213519,4455452⟩,
  ⟨4213278,4455223⟩,
  ⟨4213037,4454994⟩,
  ⟨4212796,4454765⟩,
  ⟨4212556,4454536⟩,
  ⟨4212315,4454308⟩,
  ⟨4212075,4454079⟩,
  ⟨4211834,4453851⟩,
  ⟨4211594,4453622⟩,
  ⟨4211354,4453394⟩,
  ⟨4211114,4453166⟩,
  ⟨4210874,4452938⟩,
  ⟨4210634,4452710⟩,
  ⟨4210395,4452482⟩,
  ⟨4210155,4452254⟩,
  ⟨4209916,4452027⟩
]

theorem screenA148300Block01856_01888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01856 screenA148300Boundary01888 screenA148300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1856 screenA148300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01888_01920 : List CellEndpoint := [
  ⟨4209677,4451799⟩,
  ⟨4209437,4451572⟩,
  ⟨4209198,4451345⟩,
  ⟨4208959,4451118⟩,
  ⟨4208721,4450891⟩,
  ⟨4208482,4450664⟩,
  ⟨4208243,4450437⟩,
  ⟨4208005,4450210⟩,
  ⟨4207767,4449984⟩,
  ⟨4207528,4449757⟩,
  ⟨4207290,4449531⟩,
  ⟨4207052,4449304⟩,
  ⟨4206814,4449078⟩,
  ⟨4206576,4448852⟩,
  ⟨4206339,4448626⟩,
  ⟨4206101,4448400⟩,
  ⟨4205864,4448175⟩,
  ⟨4205626,4447949⟩,
  ⟨4205389,4447724⟩,
  ⟨4205152,4447498⟩,
  ⟨4204915,4447273⟩,
  ⟨4204678,4447048⟩,
  ⟨4204441,4446823⟩,
  ⟨4204205,4446598⟩,
  ⟨4203968,4446373⟩,
  ⟨4203732,4446148⟩,
  ⟨4203495,4445923⟩,
  ⟨4203259,4445699⟩,
  ⟨4203023,4445474⟩,
  ⟨4202787,4445250⟩,
  ⟨4202551,4445026⟩,
  ⟨4202315,4444802⟩
]

theorem screenA148300Block01888_01920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01888 screenA148300Boundary01920 screenA148300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1888 screenA148300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01920_01952 : List CellEndpoint := [
  ⟨4202079,4444578⟩,
  ⟨4201844,4444354⟩,
  ⟨4201608,4444130⟩,
  ⟨4201373,4443906⟩,
  ⟨4201138,4443683⟩,
  ⟨4200903,4443459⟩,
  ⟨4200668,4443236⟩,
  ⟨4200433,4443012⟩,
  ⟨4200198,4442789⟩,
  ⟨4199963,4442566⟩,
  ⟨4199729,4442343⟩,
  ⟨4199494,4442120⟩,
  ⟨4199260,4441898⟩,
  ⟨4199026,4441675⟩,
  ⟨4198792,4441452⟩,
  ⟨4198557,4441230⟩,
  ⟨4198324,4441008⟩,
  ⟨4198090,4440785⟩,
  ⟨4197856,4440563⟩,
  ⟨4197622,4440341⟩,
  ⟨4197389,4440119⟩,
  ⟨4197156,4439898⟩,
  ⟨4196922,4439676⟩,
  ⟨4196689,4439454⟩,
  ⟨4196456,4439233⟩,
  ⟨4196223,4439011⟩,
  ⟨4195990,4438790⟩,
  ⟨4195758,4438569⟩,
  ⟨4195525,4438348⟩,
  ⟨4195292,4438127⟩,
  ⟨4195060,4437906⟩,
  ⟨4194828,4437685⟩
]

theorem screenA148300Block01920_01952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01920 screenA148300Boundary01952 screenA148300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1920 screenA148300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01952_01984 : List CellEndpoint := [
  ⟨4194596,4437465⟩,
  ⟨4194363,4437244⟩,
  ⟨4194132,4437024⟩,
  ⟨4193900,4436803⟩,
  ⟨4193668,4436583⟩,
  ⟨4193436,4436363⟩,
  ⟨4193205,4436143⟩,
  ⟨4192973,4435923⟩,
  ⟨4192742,4435703⟩,
  ⟨4192511,4435483⟩,
  ⟨4192280,4435264⟩,
  ⟨4192049,4435044⟩,
  ⟨4191818,4434825⟩,
  ⟨4191587,4434605⟩,
  ⟨4191356,4434386⟩,
  ⟨4191125,4434167⟩,
  ⟨4190895,4433948⟩,
  ⟨4190665,4433729⟩,
  ⟨4190434,4433510⟩,
  ⟨4190204,4433291⟩,
  ⟨4189974,4433073⟩,
  ⟨4189744,4432854⟩,
  ⟨4189514,4432636⟩,
  ⟨4189285,4432417⟩,
  ⟨4189055,4432199⟩,
  ⟨4188825,4431981⟩,
  ⟨4188596,4431763⟩,
  ⟨4188367,4431545⟩,
  ⟨4188137,4431327⟩,
  ⟨4187908,4431110⟩,
  ⟨4187679,4430892⟩,
  ⟨4187450,4430674⟩
]

theorem screenA148300Block01952_01984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01952 screenA148300Boundary01984 screenA148300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1952 screenA148300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01984_02016 : List CellEndpoint := [
  ⟨4187221,4430457⟩,
  ⟨4186993,4430240⟩,
  ⟨4186764,4430023⟩,
  ⟨4186536,4429805⟩,
  ⟨4186307,4429588⟩,
  ⟨4186079,4429371⟩,
  ⟨4185851,4429155⟩,
  ⟨4185623,4428938⟩,
  ⟨4185395,4428721⟩,
  ⟨4185167,4428505⟩,
  ⟨4184939,4428288⟩,
  ⟨4184711,4428072⟩,
  ⟨4184484,4427856⟩,
  ⟨4184256,4427640⟩,
  ⟨4184029,4427424⟩,
  ⟨4183802,4427208⟩,
  ⟨4183574,4426992⟩,
  ⟨4183347,4426776⟩,
  ⟨4183120,4426560⟩,
  ⟨4182894,4426345⟩,
  ⟨4182667,4426129⟩,
  ⟨4182440,4425914⟩,
  ⟨4182214,4425699⟩,
  ⟨4181987,4425484⟩,
  ⟨4181761,4425269⟩,
  ⟨4181535,4425054⟩,
  ⟨4181308,4424839⟩,
  ⟨4181082,4424624⟩,
  ⟨4180856,4424409⟩,
  ⟨4180631,4424195⟩,
  ⟨4180405,4423980⟩,
  ⟨4180179,4423766⟩
]

theorem screenA148300Block01984_02016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01984 screenA148300Boundary02016 screenA148300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1984 screenA148300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02016_02048 : List CellEndpoint := [
  ⟨4179954,4423552⟩,
  ⟨4179728,4423338⟩,
  ⟨4179503,4423123⟩,
  ⟨4179278,4422909⟩,
  ⟨4179053,4422696⟩,
  ⟨4178828,4422482⟩,
  ⟨4178603,4422268⟩,
  ⟨4178378,4422055⟩,
  ⟨4178153,4421841⟩,
  ⟨4177928,4421628⟩,
  ⟨4177704,4421414⟩,
  ⟨4177479,4421201⟩,
  ⟨4177255,4420988⟩,
  ⟨4177031,4420775⟩,
  ⟨4176807,4420562⟩,
  ⟨4176583,4420349⟩,
  ⟨4176359,4420136⟩,
  ⟨4176135,4419924⟩,
  ⟨4175911,4419711⟩,
  ⟨4175688,4419499⟩,
  ⟨4175464,4419286⟩,
  ⟨4175241,4419074⟩,
  ⟨4175017,4418862⟩,
  ⟨4174794,4418650⟩,
  ⟨4174571,4418438⟩,
  ⟨4174348,4418226⟩,
  ⟨4174125,4418014⟩,
  ⟨4173902,4417803⟩,
  ⟨4173679,4417591⟩,
  ⟨4173457,4417379⟩,
  ⟨4173234,4417168⟩,
  ⟨4173012,4416957⟩
]

theorem screenA148300Block02016_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02016 screenA148300Boundary02048 screenA148300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2016 screenA148300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01536_01600 : List CellEndpoint := screenA148300Rows01536_01568++screenA148300Rows01568_01600
theorem screenA148300Block01536_01600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01536 screenA148300Boundary01600 screenA148300Rows01536_01600 :=
  screenA148300Block01536_01568.append screenA148300Block01568_01600

def screenA148300Rows01600_01664 : List CellEndpoint := screenA148300Rows01600_01632++screenA148300Rows01632_01664
theorem screenA148300Block01600_01664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01600 screenA148300Boundary01664 screenA148300Rows01600_01664 :=
  screenA148300Block01600_01632.append screenA148300Block01632_01664

def screenA148300Rows01536_01664 : List CellEndpoint := screenA148300Rows01536_01600++screenA148300Rows01600_01664
theorem screenA148300Block01536_01664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01536 screenA148300Boundary01664 screenA148300Rows01536_01664 :=
  screenA148300Block01536_01600.append screenA148300Block01600_01664

def screenA148300Rows01664_01728 : List CellEndpoint := screenA148300Rows01664_01696++screenA148300Rows01696_01728
theorem screenA148300Block01664_01728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01664 screenA148300Boundary01728 screenA148300Rows01664_01728 :=
  screenA148300Block01664_01696.append screenA148300Block01696_01728

def screenA148300Rows01728_01792 : List CellEndpoint := screenA148300Rows01728_01760++screenA148300Rows01760_01792
theorem screenA148300Block01728_01792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01728 screenA148300Boundary01792 screenA148300Rows01728_01792 :=
  screenA148300Block01728_01760.append screenA148300Block01760_01792

def screenA148300Rows01664_01792 : List CellEndpoint := screenA148300Rows01664_01728++screenA148300Rows01728_01792
theorem screenA148300Block01664_01792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01664 screenA148300Boundary01792 screenA148300Rows01664_01792 :=
  screenA148300Block01664_01728.append screenA148300Block01728_01792

def screenA148300Rows01536_01792 : List CellEndpoint := screenA148300Rows01536_01664++screenA148300Rows01664_01792
theorem screenA148300Block01536_01792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01536 screenA148300Boundary01792 screenA148300Rows01536_01792 :=
  screenA148300Block01536_01664.append screenA148300Block01664_01792

def screenA148300Rows01792_01856 : List CellEndpoint := screenA148300Rows01792_01824++screenA148300Rows01824_01856
theorem screenA148300Block01792_01856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01792 screenA148300Boundary01856 screenA148300Rows01792_01856 :=
  screenA148300Block01792_01824.append screenA148300Block01824_01856

def screenA148300Rows01856_01920 : List CellEndpoint := screenA148300Rows01856_01888++screenA148300Rows01888_01920
theorem screenA148300Block01856_01920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01856 screenA148300Boundary01920 screenA148300Rows01856_01920 :=
  screenA148300Block01856_01888.append screenA148300Block01888_01920

def screenA148300Rows01792_01920 : List CellEndpoint := screenA148300Rows01792_01856++screenA148300Rows01856_01920
theorem screenA148300Block01792_01920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01792 screenA148300Boundary01920 screenA148300Rows01792_01920 :=
  screenA148300Block01792_01856.append screenA148300Block01856_01920

def screenA148300Rows01920_01984 : List CellEndpoint := screenA148300Rows01920_01952++screenA148300Rows01952_01984
theorem screenA148300Block01920_01984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01920 screenA148300Boundary01984 screenA148300Rows01920_01984 :=
  screenA148300Block01920_01952.append screenA148300Block01952_01984

def screenA148300Rows01984_02048 : List CellEndpoint := screenA148300Rows01984_02016++screenA148300Rows02016_02048
theorem screenA148300Block01984_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01984 screenA148300Boundary02048 screenA148300Rows01984_02048 :=
  screenA148300Block01984_02016.append screenA148300Block02016_02048

def screenA148300Rows01920_02048 : List CellEndpoint := screenA148300Rows01920_01984++screenA148300Rows01984_02048
theorem screenA148300Block01920_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01920 screenA148300Boundary02048 screenA148300Rows01920_02048 :=
  screenA148300Block01920_01984.append screenA148300Block01984_02048

def screenA148300Rows01792_02048 : List CellEndpoint := screenA148300Rows01792_01920++screenA148300Rows01920_02048
theorem screenA148300Block01792_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01792 screenA148300Boundary02048 screenA148300Rows01792_02048 :=
  screenA148300Block01792_01920.append screenA148300Block01920_02048

def screenA148300Rows01536_02048 : List CellEndpoint := screenA148300Rows01536_01792++screenA148300Rows01792_02048
theorem screenA148300Block01536_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01536 screenA148300Boundary02048 screenA148300Rows01536_02048 :=
  screenA148300Block01536_01792.append screenA148300Block01792_02048

end V8.RealModel.ScreenGrid
