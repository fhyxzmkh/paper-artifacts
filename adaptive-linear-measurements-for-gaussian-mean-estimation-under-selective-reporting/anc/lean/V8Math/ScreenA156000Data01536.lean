import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows01536_01568 : List CellEndpoint := [
  ⟨4313389,4550496⟩,
  ⟨4313101,4550222⟩,
  ⟨4312814,4549948⟩,
  ⟨4312527,4549675⟩,
  ⟨4312240,4549401⟩,
  ⟨4311953,4549128⟩,
  ⟨4311666,4548855⟩,
  ⟨4311380,4548582⟩,
  ⟨4311094,4548309⟩,
  ⟨4310808,4548037⟩,
  ⟨4310522,4547764⟩,
  ⟨4310236,4547492⟩,
  ⟨4309950,4547220⟩,
  ⟨4309665,4546948⟩,
  ⟨4309379,4546676⟩,
  ⟨4309094,4546405⟩,
  ⟨4308809,4546133⟩,
  ⟨4308525,4545862⟩,
  ⟨4308240,4545591⟩,
  ⟨4307956,4545320⟩,
  ⟨4307671,4545049⟩,
  ⟨4307387,4544778⟩,
  ⟨4307103,4544508⟩,
  ⟨4306819,4544237⟩,
  ⟨4306536,4543967⟩,
  ⟨4306252,4543697⟩,
  ⟨4305969,4543427⟩,
  ⟨4305686,4543158⟩,
  ⟨4305403,4542888⟩,
  ⟨4305120,4542619⟩,
  ⟨4304837,4542350⟩,
  ⟨4304555,4542080⟩
]

theorem screenA156000Block01536_01568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01536 screenA156000Boundary01568 screenA156000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1536 screenA156000Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01568_01600 : List CellEndpoint := [
  ⟨4304273,4541812⟩,
  ⟨4303991,4541543⟩,
  ⟨4303709,4541274⟩,
  ⟨4303427,4541006⟩,
  ⟨4303145,4540737⟩,
  ⟨4302864,4540469⟩,
  ⟨4302582,4540201⟩,
  ⟨4302301,4539934⟩,
  ⟨4302020,4539666⟩,
  ⟨4301739,4539398⟩,
  ⟨4301458,4539131⟩,
  ⟨4301178,4538864⟩,
  ⟨4300898,4538597⟩,
  ⟨4300617,4538330⟩,
  ⟨4300337,4538063⟩,
  ⟨4300057,4537797⟩,
  ⟨4299778,4537530⟩,
  ⟨4299498,4537264⟩,
  ⟨4299219,4536998⟩,
  ⟨4298939,4536732⟩,
  ⟨4298660,4536466⟩,
  ⟨4298381,4536200⟩,
  ⟨4298103,4535935⟩,
  ⟨4297824,4535669⟩,
  ⟨4297546,4535404⟩,
  ⟨4297267,4535139⟩,
  ⟨4296989,4534874⟩,
  ⟨4296711,4534609⟩,
  ⟨4296433,4534345⟩,
  ⟨4296156,4534080⟩,
  ⟨4295878,4533816⟩,
  ⟨4295601,4533552⟩
]

theorem screenA156000Block01568_01600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01568 screenA156000Boundary01600 screenA156000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1568 screenA156000Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01600_01632 : List CellEndpoint := [
  ⟨4295324,4533288⟩,
  ⟨4295047,4533024⟩,
  ⟨4294770,4532760⟩,
  ⟨4294493,4532497⟩,
  ⟨4294216,4532234⟩,
  ⟨4293940,4531970⟩,
  ⟨4293664,4531707⟩,
  ⟨4293388,4531444⟩,
  ⟨4293112,4531181⟩,
  ⟨4292836,4530919⟩,
  ⟨4292560,4530656⟩,
  ⟨4292285,4530394⟩,
  ⟨4292009,4530132⟩,
  ⟨4291734,4529870⟩,
  ⟨4291459,4529608⟩,
  ⟨4291184,4529346⟩,
  ⟨4290910,4529084⟩,
  ⟨4290635,4528823⟩,
  ⟨4290361,4528562⟩,
  ⟨4290086,4528301⟩,
  ⟨4289812,4528040⟩,
  ⟨4289538,4527779⟩,
  ⟨4289265,4527518⟩,
  ⟨4288991,4527257⟩,
  ⟨4288717,4526997⟩,
  ⟨4288444,4526737⟩,
  ⟨4288171,4526477⟩,
  ⟨4287898,4526217⟩,
  ⟨4287625,4525957⟩,
  ⟨4287352,4525697⟩,
  ⟨4287080,4525437⟩,
  ⟨4286807,4525178⟩
]

theorem screenA156000Block01600_01632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01600 screenA156000Boundary01632 screenA156000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1600 screenA156000Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01632_01664 : List CellEndpoint := [
  ⟨4286535,4524919⟩,
  ⟨4286263,4524660⟩,
  ⟨4285991,4524401⟩,
  ⟨4285719,4524142⟩,
  ⟨4285447,4523883⟩,
  ⟨4285176,4523625⟩,
  ⟨4284905,4523366⟩,
  ⟨4284633,4523108⟩,
  ⟨4284362,4522850⟩,
  ⟨4284091,4522592⟩,
  ⟨4283821,4522334⟩,
  ⟨4283550,4522077⟩,
  ⟨4283279,4521819⟩,
  ⟨4283009,4521562⟩,
  ⟨4282739,4521304⟩,
  ⟨4282469,4521047⟩,
  ⟨4282199,4520790⟩,
  ⟨4281929,4520534⟩,
  ⟨4281660,4520277⟩,
  ⟨4281390,4520020⟩,
  ⟨4281121,4519764⟩,
  ⟨4280852,4519508⟩,
  ⟨4280583,4519252⟩,
  ⟨4280314,4518996⟩,
  ⟨4280045,4518740⟩,
  ⟨4279777,4518484⟩,
  ⟨4279508,4518229⟩,
  ⟨4279240,4517973⟩,
  ⟨4278972,4517718⟩,
  ⟨4278704,4517463⟩,
  ⟨4278436,4517208⟩,
  ⟨4278169,4516953⟩
]

theorem screenA156000Block01632_01664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01632 screenA156000Boundary01664 screenA156000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1632 screenA156000Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01664_01696 : List CellEndpoint := [
  ⟨4277901,4516698⟩,
  ⟨4277634,4516444⟩,
  ⟨4277366,4516189⟩,
  ⟨4277099,4515935⟩,
  ⟨4276832,4515681⟩,
  ⟨4276566,4515427⟩,
  ⟨4276299,4515173⟩,
  ⟨4276032,4514919⟩,
  ⟨4275766,4514666⟩,
  ⟨4275500,4514412⟩,
  ⟨4275234,4514159⟩,
  ⟨4274968,4513906⟩,
  ⟨4274702,4513653⟩,
  ⟨4274436,4513400⟩,
  ⟨4274171,4513147⟩,
  ⟨4273905,4512895⟩,
  ⟨4273640,4512642⟩,
  ⟨4273375,4512390⟩,
  ⟨4273110,4512138⟩,
  ⟨4272845,4511886⟩,
  ⟨4272581,4511634⟩,
  ⟨4272316,4511382⟩,
  ⟨4272052,4511130⟩,
  ⟨4271788,4510879⟩,
  ⟨4271524,4510627⟩,
  ⟨4271260,4510376⟩,
  ⟨4270996,4510125⟩,
  ⟨4270732,4509874⟩,
  ⟨4270469,4509623⟩,
  ⟨4270205,4509372⟩,
  ⟨4269942,4509122⟩,
  ⟨4269679,4508871⟩
]

theorem screenA156000Block01664_01696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01664 screenA156000Boundary01696 screenA156000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1664 screenA156000Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01696_01728 : List CellEndpoint := [
  ⟨4269416,4508621⟩,
  ⟨4269153,4508371⟩,
  ⟨4268890,4508121⟩,
  ⟨4268628,4507871⟩,
  ⟨4268366,4507621⟩,
  ⟨4268103,4507372⟩,
  ⟨4267841,4507122⟩,
  ⟨4267579,4506873⟩,
  ⟨4267317,4506624⟩,
  ⟨4267056,4506374⟩,
  ⟨4266794,4506125⟩,
  ⟨4266533,4505877⟩,
  ⟨4266271,4505628⟩,
  ⟨4266010,4505379⟩,
  ⟨4265749,4505131⟩,
  ⟨4265488,4504883⟩,
  ⟨4265228,4504635⟩,
  ⟨4264967,4504386⟩,
  ⟨4264707,4504139⟩,
  ⟨4264446,4503891⟩,
  ⟨4264186,4503643⟩,
  ⟨4263926,4503396⟩,
  ⟨4263666,4503148⟩,
  ⟨4263406,4502901⟩,
  ⟨4263147,4502654⟩,
  ⟨4262887,4502407⟩,
  ⟨4262628,4502160⟩,
  ⟨4262369,4501913⟩,
  ⟨4262109,4501667⟩,
  ⟨4261850,4501420⟩,
  ⟨4261592,4501174⟩,
  ⟨4261333,4500928⟩
]

theorem screenA156000Block01696_01728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01696 screenA156000Boundary01728 screenA156000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1696 screenA156000Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01728_01760 : List CellEndpoint := [
  ⟨4261074,4500682⟩,
  ⟨4260816,4500436⟩,
  ⟨4260558,4500190⟩,
  ⟨4260300,4499944⟩,
  ⟨4260042,4499699⟩,
  ⟨4259784,4499453⟩,
  ⟨4259526,4499208⟩,
  ⟨4259268,4498963⟩,
  ⟨4259011,4498718⟩,
  ⟨4258754,4498473⟩,
  ⟨4258496,4498228⟩,
  ⟨4258239,4497984⟩,
  ⟨4257982,4497739⟩,
  ⟨4257725,4497495⟩,
  ⟨4257469,4497251⟩,
  ⟨4257212,4497006⟩,
  ⟨4256956,4496762⟩,
  ⟨4256700,4496519⟩,
  ⟨4256443,4496275⟩,
  ⟨4256187,4496031⟩,
  ⟨4255932,4495788⟩,
  ⟨4255676,4495544⟩,
  ⟨4255420,4495301⟩,
  ⟨4255165,4495058⟩,
  ⟨4254909,4494815⟩,
  ⟨4254654,4494572⟩,
  ⟨4254399,4494329⟩,
  ⟨4254144,4494087⟩,
  ⟨4253889,4493844⟩,
  ⟨4253635,4493602⟩,
  ⟨4253380,4493360⟩,
  ⟨4253126,4493118⟩
]

theorem screenA156000Block01728_01760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01728 screenA156000Boundary01760 screenA156000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1728 screenA156000Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01760_01792 : List CellEndpoint := [
  ⟨4252871,4492876⟩,
  ⟨4252617,4492634⟩,
  ⟨4252363,4492392⟩,
  ⟨4252109,4492151⟩,
  ⟨4251855,4491909⟩,
  ⟨4251602,4491668⟩,
  ⟨4251348,4491427⟩,
  ⟨4251095,4491185⟩,
  ⟨4250842,4490944⟩,
  ⟨4250588,4490704⟩,
  ⟨4250335,4490463⟩,
  ⟨4250083,4490222⟩,
  ⟨4249830,4489982⟩,
  ⟨4249577,4489741⟩,
  ⟨4249325,4489501⟩,
  ⟨4249072,4489261⟩,
  ⟨4248820,4489021⟩,
  ⟨4248568,4488781⟩,
  ⟨4248316,4488542⟩,
  ⟨4248064,4488302⟩,
  ⟨4247813,4488062⟩,
  ⟨4247561,4487823⟩,
  ⟨4247310,4487584⟩,
  ⟨4247058,4487345⟩,
  ⟨4246807,4487106⟩,
  ⟨4246556,4486867⟩,
  ⟨4246305,4486628⟩,
  ⟨4246054,4486389⟩,
  ⟨4245803,4486151⟩,
  ⟨4245553,4485913⟩,
  ⟨4245302,4485674⟩,
  ⟨4245052,4485436⟩
]

theorem screenA156000Block01760_01792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01760 screenA156000Boundary01792 screenA156000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1760 screenA156000Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01792_01824 : List CellEndpoint := [
  ⟨4244802,4485198⟩,
  ⟨4244552,4484960⟩,
  ⟨4244302,4484722⟩,
  ⟨4244052,4484485⟩,
  ⟨4243802,4484247⟩,
  ⟨4243553,4484010⟩,
  ⟨4243303,4483772⟩,
  ⟨4243054,4483535⟩,
  ⟨4242805,4483298⟩,
  ⟨4242556,4483061⟩,
  ⟨4242307,4482825⟩,
  ⟨4242058,4482588⟩,
  ⟨4241809,4482351⟩,
  ⟨4241561,4482115⟩,
  ⟨4241312,4481878⟩,
  ⟨4241064,4481642⟩,
  ⟨4240816,4481406⟩,
  ⟨4240568,4481170⟩,
  ⟨4240320,4480934⟩,
  ⟨4240072,4480699⟩,
  ⟨4239824,4480463⟩,
  ⟨4239577,4480227⟩,
  ⟨4239329,4479992⟩,
  ⟨4239082,4479757⟩,
  ⟨4238835,4479522⟩,
  ⟨4238588,4479287⟩,
  ⟨4238341,4479052⟩,
  ⟨4238094,4478817⟩,
  ⟨4237847,4478582⟩,
  ⟨4237601,4478348⟩,
  ⟨4237354,4478113⟩,
  ⟨4237108,4477879⟩
]

theorem screenA156000Block01792_01824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01792 screenA156000Boundary01824 screenA156000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1792 screenA156000Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01824_01856 : List CellEndpoint := [
  ⟨4236862,4477645⟩,
  ⟨4236615,4477411⟩,
  ⟨4236370,4477177⟩,
  ⟨4236124,4476943⟩,
  ⟨4235878,4476709⟩,
  ⟨4235632,4476475⟩,
  ⟨4235387,4476242⟩,
  ⟨4235141,4476008⟩,
  ⟨4234896,4475775⟩,
  ⟨4234651,4475542⟩,
  ⟨4234406,4475309⟩,
  ⟨4234161,4475076⟩,
  ⟨4233916,4474843⟩,
  ⟨4233672,4474610⟩,
  ⟨4233427,4474378⟩,
  ⟨4233183,4474145⟩,
  ⟨4232938,4473913⟩,
  ⟨4232694,4473681⟩,
  ⟨4232450,4473449⟩,
  ⟨4232206,4473217⟩,
  ⟨4231963,4472985⟩,
  ⟨4231719,4472753⟩,
  ⟨4231475,4472521⟩,
  ⟨4231232,4472290⟩,
  ⟨4230988,4472058⟩,
  ⟨4230745,4471827⟩,
  ⟨4230502,4471596⟩,
  ⟨4230259,4471365⟩,
  ⟨4230016,4471134⟩,
  ⟨4229774,4470903⟩,
  ⟨4229531,4470672⟩,
  ⟨4229288,4470442⟩
]

theorem screenA156000Block01824_01856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01824 screenA156000Boundary01856 screenA156000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1824 screenA156000Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01856_01888 : List CellEndpoint := [
  ⟨4229046,4470211⟩,
  ⟨4228804,4469981⟩,
  ⟨4228562,4469750⟩,
  ⟨4228320,4469520⟩,
  ⟨4228078,4469290⟩,
  ⟨4227836,4469060⟩,
  ⟨4227594,4468830⟩,
  ⟨4227353,4468601⟩,
  ⟨4227111,4468371⟩,
  ⟨4226870,4468141⟩,
  ⟨4226629,4467912⟩,
  ⟨4226388,4467683⟩,
  ⟨4226147,4467454⟩,
  ⟨4225906,4467225⟩,
  ⟨4225665,4466996⟩,
  ⟨4225424,4466767⟩,
  ⟨4225184,4466538⟩,
  ⟨4224943,4466309⟩,
  ⟨4224703,4466081⟩,
  ⟨4224463,4465853⟩,
  ⟨4224223,4465624⟩,
  ⟨4223983,4465396⟩,
  ⟨4223743,4465168⟩,
  ⟨4223503,4464940⟩,
  ⟨4223264,4464712⟩,
  ⟨4223024,4464485⟩,
  ⟨4222785,4464257⟩,
  ⟨4222546,4464029⟩,
  ⟨4222307,4463802⟩,
  ⟨4222068,4463575⟩,
  ⟨4221829,4463348⟩,
  ⟨4221590,4463120⟩
]

theorem screenA156000Block01856_01888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01856 screenA156000Boundary01888 screenA156000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1856 screenA156000Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01888_01920 : List CellEndpoint := [
  ⟨4221351,4462894⟩,
  ⟨4221113,4462667⟩,
  ⟨4220874,4462440⟩,
  ⟨4220636,4462213⟩,
  ⟨4220398,4461987⟩,
  ⟨4220160,4461760⟩,
  ⟨4219922,4461534⟩,
  ⟨4219684,4461308⟩,
  ⟨4219446,4461082⟩,
  ⟨4219208,4460856⟩,
  ⟨4218971,4460630⟩,
  ⟨4218733,4460404⟩,
  ⟨4218496,4460179⟩,
  ⟨4218259,4459953⟩,
  ⟨4218022,4459728⟩,
  ⟨4217785,4459502⟩,
  ⟨4217548,4459277⟩,
  ⟨4217311,4459052⟩,
  ⟨4217074,4458827⟩,
  ⟨4216838,4458602⟩,
  ⟨4216602,4458377⟩,
  ⟨4216365,4458153⟩,
  ⟨4216129,4457928⟩,
  ⟨4215893,4457704⟩,
  ⟨4215657,4457479⟩,
  ⟨4215421,4457255⟩,
  ⟨4215185,4457031⟩,
  ⟨4214950,4456807⟩,
  ⟨4214714,4456583⟩,
  ⟨4214479,4456359⟩,
  ⟨4214244,4456135⟩,
  ⟨4214008,4455912⟩
]

theorem screenA156000Block01888_01920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01888 screenA156000Boundary01920 screenA156000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1888 screenA156000Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01920_01952 : List CellEndpoint := [
  ⟨4213773,4455688⟩,
  ⟨4213538,4455465⟩,
  ⟨4213303,4455242⟩,
  ⟨4213069,4455018⟩,
  ⟨4212834,4454795⟩,
  ⟨4212599,4454572⟩,
  ⟨4212365,4454349⟩,
  ⟨4212131,4454127⟩,
  ⟨4211897,4453904⟩,
  ⟨4211662,4453681⟩,
  ⟨4211428,4453459⟩,
  ⟨4211195,4453237⟩,
  ⟨4210961,4453014⟩,
  ⟨4210727,4452792⟩,
  ⟨4210494,4452570⟩,
  ⟨4210260,4452348⟩,
  ⟨4210027,4452127⟩,
  ⟨4209794,4451905⟩,
  ⟨4209561,4451683⟩,
  ⟨4209328,4451462⟩,
  ⟨4209095,4451240⟩,
  ⟨4208862,4451019⟩,
  ⟨4208629,4450798⟩,
  ⟨4208397,4450577⟩,
  ⟨4208164,4450356⟩,
  ⟨4207932,4450135⟩,
  ⟨4207700,4449914⟩,
  ⟨4207467,4449693⟩,
  ⟨4207235,4449473⟩,
  ⟨4207003,4449252⟩,
  ⟨4206772,4449032⟩,
  ⟨4206540,4448812⟩
]

theorem screenA156000Block01920_01952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01920 screenA156000Boundary01952 screenA156000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1920 screenA156000Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01952_01984 : List CellEndpoint := [
  ⟨4206308,4448592⟩,
  ⟨4206077,4448371⟩,
  ⟨4205845,4448152⟩,
  ⟨4205614,4447932⟩,
  ⟨4205383,4447712⟩,
  ⟨4205152,4447492⟩,
  ⟨4204921,4447273⟩,
  ⟨4204690,4447053⟩,
  ⟨4204459,4446834⟩,
  ⟨4204229,4446615⟩,
  ⟨4203998,4446396⟩,
  ⟨4203768,4446177⟩,
  ⟨4203537,4445958⟩,
  ⟨4203307,4445739⟩,
  ⟨4203077,4445520⟩,
  ⟨4202847,4445301⟩,
  ⟨4202617,4445083⟩,
  ⟨4202387,4444864⟩,
  ⟨4202158,4444646⟩,
  ⟨4201928,4444428⟩,
  ⟨4201699,4444210⟩,
  ⟨4201469,4443992⟩,
  ⟨4201240,4443774⟩,
  ⟨4201011,4443556⟩,
  ⟨4200782,4443338⟩,
  ⟨4200553,4443121⟩,
  ⟨4200324,4442903⟩,
  ⟨4200095,4442686⟩,
  ⟨4199866,4442468⟩,
  ⟨4199638,4442251⟩,
  ⟨4199409,4442034⟩,
  ⟨4199181,4441817⟩
]

theorem screenA156000Block01952_01984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01952 screenA156000Boundary01984 screenA156000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1952 screenA156000Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01984_02016 : List CellEndpoint := [
  ⟨4198953,4441600⟩,
  ⟨4198725,4441383⟩,
  ⟨4198497,4441167⟩,
  ⟨4198269,4440950⟩,
  ⟨4198041,4440733⟩,
  ⟨4197813,4440517⟩,
  ⟨4197586,4440301⟩,
  ⟨4197358,4440084⟩,
  ⟨4197131,4439868⟩,
  ⟨4196903,4439652⟩,
  ⟨4196676,4439436⟩,
  ⟨4196449,4439221⟩,
  ⟨4196222,4439005⟩,
  ⟨4195995,4438789⟩,
  ⟨4195768,4438574⟩,
  ⟨4195542,4438358⟩,
  ⟨4195315,4438143⟩,
  ⟨4195089,4437928⟩,
  ⟨4194862,4437712⟩,
  ⟨4194636,4437497⟩,
  ⟨4194410,4437282⟩,
  ⟨4194184,4437068⟩,
  ⟨4193958,4436853⟩,
  ⟨4193732,4436638⟩,
  ⟨4193506,4436424⟩,
  ⟨4193281,4436209⟩,
  ⟨4193055,4435995⟩,
  ⟨4192829,4435781⟩,
  ⟨4192604,4435566⟩,
  ⟨4192379,4435352⟩,
  ⟨4192154,4435138⟩,
  ⟨4191929,4434924⟩
]

theorem screenA156000Block01984_02016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01984 screenA156000Boundary02016 screenA156000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1984 screenA156000Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02016_02048 : List CellEndpoint := [
  ⟨4191704,4434711⟩,
  ⟨4191479,4434497⟩,
  ⟨4191254,4434283⟩,
  ⟨4191029,4434070⟩,
  ⟨4190805,4433857⟩,
  ⟨4190580,4433643⟩,
  ⟨4190356,4433430⟩,
  ⟨4190132,4433217⟩,
  ⟨4189908,4433004⟩,
  ⟨4189683,4432791⟩,
  ⟨4189460,4432578⟩,
  ⟨4189236,4432365⟩,
  ⟨4189012,4432153⟩,
  ⟨4188788,4431940⟩,
  ⟨4188565,4431728⟩,
  ⟨4188341,4431516⟩,
  ⟨4188118,4431303⟩,
  ⟨4187895,4431091⟩,
  ⟨4187671,4430879⟩,
  ⟨4187448,4430667⟩,
  ⟨4187225,4430455⟩,
  ⟨4187002,4430243⟩,
  ⟨4186780,4430032⟩,
  ⟨4186557,4429820⟩,
  ⟨4186334,4429609⟩,
  ⟨4186112,4429397⟩,
  ⟨4185890,4429186⟩,
  ⟨4185667,4428975⟩,
  ⟨4185445,4428764⟩,
  ⟨4185223,4428553⟩,
  ⟨4185001,4428342⟩,
  ⟨4184779,4428131⟩
]

theorem screenA156000Block02016_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02016 screenA156000Boundary02048 screenA156000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2016 screenA156000Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01536_01600 : List CellEndpoint := screenA156000Rows01536_01568++screenA156000Rows01568_01600
theorem screenA156000Block01536_01600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01536 screenA156000Boundary01600 screenA156000Rows01536_01600 :=
  screenA156000Block01536_01568.append screenA156000Block01568_01600

def screenA156000Rows01600_01664 : List CellEndpoint := screenA156000Rows01600_01632++screenA156000Rows01632_01664
theorem screenA156000Block01600_01664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01600 screenA156000Boundary01664 screenA156000Rows01600_01664 :=
  screenA156000Block01600_01632.append screenA156000Block01632_01664

def screenA156000Rows01536_01664 : List CellEndpoint := screenA156000Rows01536_01600++screenA156000Rows01600_01664
theorem screenA156000Block01536_01664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01536 screenA156000Boundary01664 screenA156000Rows01536_01664 :=
  screenA156000Block01536_01600.append screenA156000Block01600_01664

def screenA156000Rows01664_01728 : List CellEndpoint := screenA156000Rows01664_01696++screenA156000Rows01696_01728
theorem screenA156000Block01664_01728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01664 screenA156000Boundary01728 screenA156000Rows01664_01728 :=
  screenA156000Block01664_01696.append screenA156000Block01696_01728

def screenA156000Rows01728_01792 : List CellEndpoint := screenA156000Rows01728_01760++screenA156000Rows01760_01792
theorem screenA156000Block01728_01792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01728 screenA156000Boundary01792 screenA156000Rows01728_01792 :=
  screenA156000Block01728_01760.append screenA156000Block01760_01792

def screenA156000Rows01664_01792 : List CellEndpoint := screenA156000Rows01664_01728++screenA156000Rows01728_01792
theorem screenA156000Block01664_01792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01664 screenA156000Boundary01792 screenA156000Rows01664_01792 :=
  screenA156000Block01664_01728.append screenA156000Block01728_01792

def screenA156000Rows01536_01792 : List CellEndpoint := screenA156000Rows01536_01664++screenA156000Rows01664_01792
theorem screenA156000Block01536_01792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01536 screenA156000Boundary01792 screenA156000Rows01536_01792 :=
  screenA156000Block01536_01664.append screenA156000Block01664_01792

def screenA156000Rows01792_01856 : List CellEndpoint := screenA156000Rows01792_01824++screenA156000Rows01824_01856
theorem screenA156000Block01792_01856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01792 screenA156000Boundary01856 screenA156000Rows01792_01856 :=
  screenA156000Block01792_01824.append screenA156000Block01824_01856

def screenA156000Rows01856_01920 : List CellEndpoint := screenA156000Rows01856_01888++screenA156000Rows01888_01920
theorem screenA156000Block01856_01920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01856 screenA156000Boundary01920 screenA156000Rows01856_01920 :=
  screenA156000Block01856_01888.append screenA156000Block01888_01920

def screenA156000Rows01792_01920 : List CellEndpoint := screenA156000Rows01792_01856++screenA156000Rows01856_01920
theorem screenA156000Block01792_01920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01792 screenA156000Boundary01920 screenA156000Rows01792_01920 :=
  screenA156000Block01792_01856.append screenA156000Block01856_01920

def screenA156000Rows01920_01984 : List CellEndpoint := screenA156000Rows01920_01952++screenA156000Rows01952_01984
theorem screenA156000Block01920_01984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01920 screenA156000Boundary01984 screenA156000Rows01920_01984 :=
  screenA156000Block01920_01952.append screenA156000Block01952_01984

def screenA156000Rows01984_02048 : List CellEndpoint := screenA156000Rows01984_02016++screenA156000Rows02016_02048
theorem screenA156000Block01984_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01984 screenA156000Boundary02048 screenA156000Rows01984_02048 :=
  screenA156000Block01984_02016.append screenA156000Block02016_02048

def screenA156000Rows01920_02048 : List CellEndpoint := screenA156000Rows01920_01984++screenA156000Rows01984_02048
theorem screenA156000Block01920_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01920 screenA156000Boundary02048 screenA156000Rows01920_02048 :=
  screenA156000Block01920_01984.append screenA156000Block01984_02048

def screenA156000Rows01792_02048 : List CellEndpoint := screenA156000Rows01792_01920++screenA156000Rows01920_02048
theorem screenA156000Block01792_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01792 screenA156000Boundary02048 screenA156000Rows01792_02048 :=
  screenA156000Block01792_01920.append screenA156000Block01920_02048

def screenA156000Rows01536_02048 : List CellEndpoint := screenA156000Rows01536_01792++screenA156000Rows01792_02048
theorem screenA156000Block01536_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01536 screenA156000Boundary02048 screenA156000Rows01536_02048 :=
  screenA156000Block01536_01792.append screenA156000Block01792_02048

end V8.RealModel.ScreenGrid
