import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows02560_02592 : List CellEndpoint := [
  ⟨4299295,4536969⟩,
  ⟨4299122,4536804⟩,
  ⟨4298949,4536640⟩,
  ⟨4298776,4536475⟩,
  ⟨4298603,4536310⟩,
  ⟨4298430,4536146⟩,
  ⟨4298257,4535981⟩,
  ⟨4298085,4535817⟩,
  ⟨4297912,4535652⟩,
  ⟨4297740,4535488⟩,
  ⟨4297567,4535324⟩,
  ⟨4297395,4535160⟩,
  ⟨4297222,4534995⟩,
  ⟨4297050,4534831⟩,
  ⟨4296878,4534667⟩,
  ⟨4296705,4534503⟩,
  ⟨4296533,4534339⟩,
  ⟨4296361,4534176⟩,
  ⟨4296189,4534012⟩,
  ⟨4296017,4533848⟩,
  ⟨4295845,4533684⟩,
  ⟨4295673,4533521⟩,
  ⟨4295502,4533357⟩,
  ⟨4295330,4533194⟩,
  ⟨4295158,4533030⟩,
  ⟨4294987,4532867⟩,
  ⟨4294815,4532703⟩,
  ⟨4294644,4532540⟩,
  ⟨4294472,4532377⟩,
  ⟨4294301,4532214⟩,
  ⟨4294129,4532051⟩,
  ⟨4293958,4531888⟩
]

theorem screenA387000Block02560_02592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02560 screenA387000Boundary02592 screenA387000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2560 screenA387000Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02592_02624 : List CellEndpoint := [
  ⟨4293787,4531725⟩,
  ⟨4293616,4531562⟩,
  ⟨4293445,4531399⟩,
  ⟨4293274,4531236⟩,
  ⟨4293103,4531073⟩,
  ⟨4292932,4530910⟩,
  ⟨4292761,4530748⟩,
  ⟨4292590,4530585⟩,
  ⟨4292420,4530423⟩,
  ⟨4292249,4530260⟩,
  ⟨4292078,4530098⟩,
  ⟨4291908,4529935⟩,
  ⟨4291737,4529773⟩,
  ⟨4291567,4529611⟩,
  ⟨4291397,4529449⟩,
  ⟨4291226,4529287⟩,
  ⟨4291056,4529124⟩,
  ⟨4290886,4528962⟩,
  ⟨4290716,4528801⟩,
  ⟨4290546,4528639⟩,
  ⟨4290376,4528477⟩,
  ⟨4290206,4528315⟩,
  ⟨4290036,4528153⟩,
  ⟨4289866,4527992⟩,
  ⟨4289696,4527830⟩,
  ⟨4289527,4527668⟩,
  ⟨4289357,4527507⟩,
  ⟨4289187,4527345⟩,
  ⟨4289018,4527184⟩,
  ⟨4288848,4527023⟩,
  ⟨4288679,4526861⟩,
  ⟨4288510,4526700⟩
]

theorem screenA387000Block02592_02624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02592 screenA387000Boundary02624 screenA387000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2592 screenA387000Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02624_02656 : List CellEndpoint := [
  ⟨4288340,4526539⟩,
  ⟨4288171,4526378⟩,
  ⟨4288002,4526217⟩,
  ⟨4287833,4526056⟩,
  ⟨4287664,4525895⟩,
  ⟨4287495,4525734⟩,
  ⟨4287326,4525573⟩,
  ⟨4287157,4525412⟩,
  ⟨4286988,4525252⟩,
  ⟨4286819,4525091⟩,
  ⟨4286651,4524930⟩,
  ⟨4286482,4524770⟩,
  ⟨4286313,4524609⟩,
  ⟨4286145,4524449⟩,
  ⟨4285976,4524288⟩,
  ⟨4285808,4524128⟩,
  ⟨4285640,4523968⟩,
  ⟨4285471,4523808⟩,
  ⟨4285303,4523647⟩,
  ⟨4285135,4523487⟩,
  ⟨4284967,4523327⟩,
  ⟨4284799,4523167⟩,
  ⟨4284631,4523007⟩,
  ⟨4284463,4522847⟩,
  ⟨4284295,4522687⟩,
  ⟨4284127,4522528⟩,
  ⟨4283959,4522368⟩,
  ⟨4283791,4522208⟩,
  ⟨4283624,4522049⟩,
  ⟨4283456,4521889⟩,
  ⟨4283288,4521730⟩,
  ⟨4283121,4521570⟩
]

theorem screenA387000Block02624_02656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02624 screenA387000Boundary02656 screenA387000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2624 screenA387000Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02656_02688 : List CellEndpoint := [
  ⟨4282953,4521411⟩,
  ⟨4282786,4521251⟩,
  ⟨4282619,4521092⟩,
  ⟨4282451,4520933⟩,
  ⟨4282284,4520774⟩,
  ⟨4282117,4520615⟩,
  ⟨4281950,4520456⟩,
  ⟨4281783,4520297⟩,
  ⟨4281616,4520138⟩,
  ⟨4281449,4519979⟩,
  ⟨4281282,4519820⟩,
  ⟨4281115,4519661⟩,
  ⟨4280949,4519502⟩,
  ⟨4280782,4519344⟩,
  ⟨4280615,4519185⟩,
  ⟨4280449,4519026⟩,
  ⟨4280282,4518868⟩,
  ⟨4280116,4518709⟩,
  ⟨4279949,4518551⟩,
  ⟨4279783,4518393⟩,
  ⟨4279616,4518234⟩,
  ⟨4279450,4518076⟩,
  ⟨4279284,4517918⟩,
  ⟨4279118,4517760⟩,
  ⟨4278952,4517602⟩,
  ⟨4278786,4517444⟩,
  ⟨4278620,4517286⟩,
  ⟨4278454,4517128⟩,
  ⟨4278288,4516970⟩,
  ⟨4278122,4516812⟩,
  ⟨4277956,4516654⟩,
  ⟨4277791,4516496⟩
]

theorem screenA387000Block02656_02688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02656 screenA387000Boundary02688 screenA387000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2656 screenA387000Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02688_02720 : List CellEndpoint := [
  ⟨4277625,4516339⟩,
  ⟨4277459,4516181⟩,
  ⟨4277294,4516024⟩,
  ⟨4277128,4515866⟩,
  ⟨4276963,4515709⟩,
  ⟨4276798,4515551⟩,
  ⟨4276632,4515394⟩,
  ⟨4276467,4515237⟩,
  ⟨4276302,4515079⟩,
  ⟨4276137,4514922⟩,
  ⟨4275972,4514765⟩,
  ⟨4275807,4514608⟩,
  ⟨4275642,4514451⟩,
  ⟨4275477,4514294⟩,
  ⟨4275312,4514137⟩,
  ⟨4275147,4513980⟩,
  ⟨4274982,4513823⟩,
  ⟨4274818,4513667⟩,
  ⟨4274653,4513510⟩,
  ⟨4274488,4513353⟩,
  ⟨4274324,4513197⟩,
  ⟨4274159,4513040⟩,
  ⟨4273995,4512884⟩,
  ⟨4273830,4512727⟩,
  ⟨4273666,4512571⟩,
  ⟨4273502,4512414⟩,
  ⟨4273338,4512258⟩,
  ⟨4273174,4512102⟩,
  ⟨4273009,4511946⟩,
  ⟨4272845,4511790⟩,
  ⟨4272681,4511634⟩,
  ⟨4272517,4511478⟩
]

theorem screenA387000Block02688_02720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02688 screenA387000Boundary02720 screenA387000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2688 screenA387000Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02720_02752 : List CellEndpoint := [
  ⟨4272354,4511322⟩,
  ⟨4272190,4511166⟩,
  ⟨4272026,4511010⟩,
  ⟨4271862,4510854⟩,
  ⟨4271699,4510698⟩,
  ⟨4271535,4510543⟩,
  ⟨4271371,4510387⟩,
  ⟨4271208,4510231⟩,
  ⟨4271045,4510076⟩,
  ⟨4270881,4509920⟩,
  ⟨4270718,4509765⟩,
  ⟨4270555,4509609⟩,
  ⟨4270391,4509454⟩,
  ⟨4270228,4509299⟩,
  ⟨4270065,4509144⟩,
  ⟨4269902,4508988⟩,
  ⟨4269739,4508833⟩,
  ⟨4269576,4508678⟩,
  ⟨4269413,4508523⟩,
  ⟨4269250,4508368⟩,
  ⟨4269087,4508213⟩,
  ⟨4268925,4508058⟩,
  ⟨4268762,4507904⟩,
  ⟨4268599,4507749⟩,
  ⟨4268437,4507594⟩,
  ⟨4268274,4507439⟩,
  ⟨4268112,4507285⟩,
  ⟨4267949,4507130⟩,
  ⟨4267787,4506976⟩,
  ⟨4267625,4506821⟩,
  ⟨4267462,4506667⟩,
  ⟨4267300,4506512⟩
]

theorem screenA387000Block02720_02752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02720 screenA387000Boundary02752 screenA387000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2720 screenA387000Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02752_02784 : List CellEndpoint := [
  ⟨4267138,4506358⟩,
  ⟨4266976,4506204⟩,
  ⟨4266814,4506050⟩,
  ⟨4266652,4505895⟩,
  ⟨4266490,4505741⟩,
  ⟨4266328,4505587⟩,
  ⟨4266166,4505433⟩,
  ⟨4266004,4505279⟩,
  ⟨4265843,4505125⟩,
  ⟨4265681,4504972⟩,
  ⟨4265519,4504818⟩,
  ⟨4265358,4504664⟩,
  ⟨4265196,4504510⟩,
  ⟨4265035,4504357⟩,
  ⟨4264873,4504203⟩,
  ⟨4264712,4504050⟩,
  ⟨4264551,4503896⟩,
  ⟨4264389,4503743⟩,
  ⟨4264228,4503589⟩,
  ⟨4264067,4503436⟩,
  ⟨4263906,4503283⟩,
  ⟨4263745,4503129⟩,
  ⟨4263584,4502976⟩,
  ⟨4263423,4502823⟩,
  ⟨4263262,4502670⟩,
  ⟨4263101,4502517⟩,
  ⟨4262941,4502364⟩,
  ⟨4262780,4502211⟩,
  ⟨4262619,4502058⟩,
  ⟨4262459,4501905⟩,
  ⟨4262298,4501752⟩,
  ⟨4262137,4501600⟩
]

theorem screenA387000Block02752_02784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02752 screenA387000Boundary02784 screenA387000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2752 screenA387000Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02784_02816 : List CellEndpoint := [
  ⟨4261977,4501447⟩,
  ⟨4261817,4501294⟩,
  ⟨4261656,4501142⟩,
  ⟨4261496,4500989⟩,
  ⟨4261336,4500837⟩,
  ⟨4261175,4500684⟩,
  ⟨4261015,4500532⟩,
  ⟨4260855,4500380⟩,
  ⟨4260695,4500227⟩,
  ⟨4260535,4500075⟩,
  ⟨4260375,4499923⟩,
  ⟨4260215,4499771⟩,
  ⟨4260055,4499619⟩,
  ⟨4259896,4499467⟩,
  ⟨4259736,4499315⟩,
  ⟨4259576,4499163⟩,
  ⟨4259417,4499011⟩,
  ⟨4259257,4498859⟩,
  ⟨4259097,4498707⟩,
  ⟨4258938,4498555⟩,
  ⟨4258778,4498404⟩,
  ⟨4258619,4498252⟩,
  ⟨4258460,4498101⟩,
  ⟨4258300,4497949⟩,
  ⟨4258141,4497797⟩,
  ⟨4257982,4497646⟩,
  ⟨4257823,4497495⟩,
  ⟨4257664,4497343⟩,
  ⟨4257505,4497192⟩,
  ⟨4257346,4497041⟩,
  ⟨4257187,4496890⟩,
  ⟨4257028,4496738⟩
]

theorem screenA387000Block02784_02816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02784 screenA387000Boundary02816 screenA387000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2784 screenA387000Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02816_02848 : List CellEndpoint := [
  ⟨4256869,4496587⟩,
  ⟨4256710,4496436⟩,
  ⟨4256552,4496285⟩,
  ⟨4256393,4496134⟩,
  ⟨4256234,4495983⟩,
  ⟨4256076,4495832⟩,
  ⟨4255917,4495682⟩,
  ⟨4255759,4495531⟩,
  ⟨4255601,4495380⟩,
  ⟨4255442,4495230⟩,
  ⟨4255284,4495079⟩,
  ⟨4255126,4494928⟩,
  ⟨4254967,4494778⟩,
  ⟨4254809,4494627⟩,
  ⟨4254651,4494477⟩,
  ⟨4254493,4494327⟩,
  ⟨4254335,4494176⟩,
  ⟨4254177,4494026⟩,
  ⟨4254019,4493876⟩,
  ⟨4253861,4493726⟩,
  ⟨4253704,4493575⟩,
  ⟨4253546,4493425⟩,
  ⟨4253388,4493275⟩,
  ⟨4253230,4493125⟩,
  ⟨4253073,4492975⟩,
  ⟨4252915,4492826⟩,
  ⟨4252758,4492676⟩,
  ⟨4252600,4492526⟩,
  ⟨4252443,4492376⟩,
  ⟨4252286,4492226⟩,
  ⟨4252128,4492077⟩,
  ⟨4251971,4491927⟩
]

theorem screenA387000Block02816_02848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02816 screenA387000Boundary02848 screenA387000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2816 screenA387000Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02848_02880 : List CellEndpoint := [
  ⟨4251814,4491778⟩,
  ⟨4251657,4491628⟩,
  ⟨4251500,4491479⟩,
  ⟨4251342,4491329⟩,
  ⟨4251185,4491180⟩,
  ⟨4251028,4491031⟩,
  ⟨4250872,4490881⟩,
  ⟨4250715,4490732⟩,
  ⟨4250558,4490583⟩,
  ⟨4250401,4490434⟩,
  ⟨4250244,4490285⟩,
  ⟨4250088,4490136⟩,
  ⟨4249931,4489987⟩,
  ⟨4249775,4489838⟩,
  ⟨4249618,4489689⟩,
  ⟨4249462,4489540⟩,
  ⟨4249305,4489391⟩,
  ⟨4249149,4489243⟩,
  ⟨4248993,4489094⟩,
  ⟨4248836,4488945⟩,
  ⟨4248680,4488797⟩,
  ⟨4248524,4488648⟩,
  ⟨4248368,4488500⟩,
  ⟨4248212,4488351⟩,
  ⟨4248056,4488203⟩,
  ⟨4247900,4488054⟩,
  ⟨4247744,4487906⟩,
  ⟨4247588,4487758⟩,
  ⟨4247432,4487610⟩,
  ⟨4247276,4487461⟩,
  ⟨4247121,4487313⟩,
  ⟨4246965,4487165⟩
]

theorem screenA387000Block02848_02880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02848 screenA387000Boundary02880 screenA387000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2848 screenA387000Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02880_02912 : List CellEndpoint := [
  ⟨4246809,4487017⟩,
  ⟨4246654,4486869⟩,
  ⟨4246498,4486721⟩,
  ⟨4246343,4486573⟩,
  ⟨4246187,4486425⟩,
  ⟨4246032,4486278⟩,
  ⟨4245877,4486130⟩,
  ⟨4245721,4485982⟩,
  ⟨4245566,4485835⟩,
  ⟨4245411,4485687⟩,
  ⟨4245256,4485539⟩,
  ⟨4245101,4485392⟩,
  ⟨4244946,4485244⟩,
  ⟨4244791,4485097⟩,
  ⟨4244636,4484950⟩,
  ⟨4244481,4484802⟩,
  ⟨4244326,4484655⟩,
  ⟨4244171,4484508⟩,
  ⟨4244016,4484360⟩,
  ⟨4243862,4484213⟩,
  ⟨4243707,4484066⟩,
  ⟨4243552,4483919⟩,
  ⟨4243398,4483772⟩,
  ⟨4243243,4483625⟩,
  ⟨4243089,4483478⟩,
  ⟨4242934,4483331⟩,
  ⟨4242780,4483185⟩,
  ⟨4242626,4483038⟩,
  ⟨4242472,4482891⟩,
  ⟨4242317,4482744⟩,
  ⟨4242163,4482598⟩,
  ⟨4242009,4482451⟩
]

theorem screenA387000Block02880_02912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02880 screenA387000Boundary02912 screenA387000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2880 screenA387000Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02912_02944 : List CellEndpoint := [
  ⟨4241855,4482305⟩,
  ⟨4241701,4482158⟩,
  ⟨4241547,4482012⟩,
  ⟨4241393,4481865⟩,
  ⟨4241239,4481719⟩,
  ⟨4241085,4481573⟩,
  ⟨4240931,4481426⟩,
  ⟨4240778,4481280⟩,
  ⟨4240624,4481134⟩,
  ⟨4240470,4480988⟩,
  ⟨4240317,4480842⟩,
  ⟨4240163,4480696⟩,
  ⟨4240010,4480550⟩,
  ⟨4239856,4480404⟩,
  ⟨4239703,4480258⟩,
  ⟨4239549,4480112⟩,
  ⟨4239396,4479966⟩,
  ⟨4239243,4479820⟩,
  ⟨4239090,4479675⟩,
  ⟨4238936,4479529⟩,
  ⟨4238783,4479383⟩,
  ⟨4238630,4479238⟩,
  ⟨4238477,4479092⟩,
  ⟨4238324,4478947⟩,
  ⟨4238171,4478801⟩,
  ⟨4238018,4478656⟩,
  ⟨4237866,4478510⟩,
  ⟨4237713,4478365⟩,
  ⟨4237560,4478220⟩,
  ⟨4237407,4478075⟩,
  ⟨4237255,4477929⟩,
  ⟨4237102,4477784⟩
]

theorem screenA387000Block02912_02944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02912 screenA387000Boundary02944 screenA387000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2912 screenA387000Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02944_02976 : List CellEndpoint := [
  ⟨4236949,4477639⟩,
  ⟨4236797,4477494⟩,
  ⟨4236644,4477349⟩,
  ⟨4236492,4477204⟩,
  ⟨4236340,4477059⟩,
  ⟨4236187,4476914⟩,
  ⟨4236035,4476769⟩,
  ⟨4235883,4476625⟩,
  ⟨4235731,4476480⟩,
  ⟨4235578,4476335⟩,
  ⟨4235426,4476191⟩,
  ⟨4235274,4476046⟩,
  ⟨4235122,4475901⟩,
  ⟨4234970,4475757⟩,
  ⟨4234818,4475612⟩,
  ⟨4234667,4475468⟩,
  ⟨4234515,4475324⟩,
  ⟨4234363,4475179⟩,
  ⟨4234211,4475035⟩,
  ⟨4234060,4474891⟩,
  ⟨4233908,4474747⟩,
  ⟨4233756,4474602⟩,
  ⟨4233605,4474458⟩,
  ⟨4233453,4474314⟩,
  ⟨4233302,4474170⟩,
  ⟨4233150,4474026⟩,
  ⟨4232999,4473882⟩,
  ⟨4232848,4473738⟩,
  ⟨4232696,4473595⟩,
  ⟨4232545,4473451⟩,
  ⟨4232394,4473307⟩,
  ⟨4232243,4473163⟩
]

theorem screenA387000Block02944_02976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02944 screenA387000Boundary02976 screenA387000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2944 screenA387000Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02976_03008 : List CellEndpoint := [
  ⟨4232092,4473020⟩,
  ⟨4231941,4472876⟩,
  ⟨4231790,4472732⟩,
  ⟨4231639,4472589⟩,
  ⟨4231488,4472445⟩,
  ⟨4231337,4472302⟩,
  ⟨4231186,4472159⟩,
  ⟨4231036,4472015⟩,
  ⟨4230885,4471872⟩,
  ⟨4230734,4471729⟩,
  ⟨4230584,4471585⟩,
  ⟨4230433,4471442⟩,
  ⟨4230282,4471299⟩,
  ⟨4230132,4471156⟩,
  ⟨4229981,4471013⟩,
  ⟨4229831,4470870⟩,
  ⟨4229681,4470727⟩,
  ⟨4229530,4470584⟩,
  ⟨4229380,4470441⟩,
  ⟨4229230,4470298⟩,
  ⟨4229080,4470155⟩,
  ⟨4228930,4470013⟩,
  ⟨4228780,4469870⟩,
  ⟨4228629,4469727⟩,
  ⟨4228480,4469585⟩,
  ⟨4228330,4469442⟩,
  ⟨4228180,4469300⟩,
  ⟨4228030,4469157⟩,
  ⟨4227880,4469015⟩,
  ⟨4227730,4468872⟩,
  ⟨4227580,4468730⟩,
  ⟨4227431,4468588⟩
]

theorem screenA387000Block02976_03008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02976 screenA387000Boundary03008 screenA387000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2976 screenA387000Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03008_03040 : List CellEndpoint := [
  ⟨4227281,4468445⟩,
  ⟨4227132,4468303⟩,
  ⟨4226982,4468161⟩,
  ⟨4226833,4468019⟩,
  ⟨4226683,4467877⟩,
  ⟨4226534,4467735⟩,
  ⟨4226384,4467593⟩,
  ⟨4226235,4467451⟩,
  ⟨4226086,4467309⟩,
  ⟨4225937,4467167⟩,
  ⟨4225787,4467025⟩,
  ⟨4225638,4466883⟩,
  ⟨4225489,4466741⟩,
  ⟨4225340,4466600⟩,
  ⟨4225191,4466458⟩,
  ⟨4225042,4466316⟩,
  ⟨4224893,4466175⟩,
  ⟨4224744,4466033⟩,
  ⟨4224595,4465892⟩,
  ⟨4224447,4465750⟩,
  ⟨4224298,4465609⟩,
  ⟨4224149,4465467⟩,
  ⟨4224001,4465326⟩,
  ⟨4223852,4465185⟩,
  ⟨4223703,4465044⟩,
  ⟨4223555,4464902⟩,
  ⟨4223406,4464761⟩,
  ⟨4223258,4464620⟩,
  ⟨4223110,4464479⟩,
  ⟨4222961,4464338⟩,
  ⟨4222813,4464197⟩,
  ⟨4222665,4464056⟩
]

theorem screenA387000Block03008_03040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03008 screenA387000Boundary03040 screenA387000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3008 screenA387000Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03040_03072 : List CellEndpoint := [
  ⟨4222517,4463915⟩,
  ⟨4222368,4463774⟩,
  ⟨4222220,4463633⟩,
  ⟨4222072,4463493⟩,
  ⟨4221924,4463352⟩,
  ⟨4221776,4463211⟩,
  ⟨4221628,4463071⟩,
  ⟨4221480,4462930⟩,
  ⟨4221332,4462789⟩,
  ⟨4221185,4462649⟩,
  ⟨4221037,4462508⟩,
  ⟨4220889,4462368⟩,
  ⟨4220741,4462227⟩,
  ⟨4220594,4462087⟩,
  ⟨4220446,4461947⟩,
  ⟨4220299,4461807⟩,
  ⟨4220151,4461666⟩,
  ⟨4220004,4461526⟩,
  ⟨4219856,4461386⟩,
  ⟨4219709,4461246⟩,
  ⟨4219562,4461106⟩,
  ⟨4219414,4460966⟩,
  ⟨4219267,4460826⟩,
  ⟨4219120,4460686⟩,
  ⟨4218973,4460546⟩,
  ⟨4218826,4460406⟩,
  ⟨4218678,4460266⟩,
  ⟨4218531,4460126⟩,
  ⟨4218384,4459987⟩,
  ⟨4218237,4459847⟩,
  ⟨4218091,4459707⟩,
  ⟨4217944,4459568⟩
]

theorem screenA387000Block03040_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03040 screenA387000Boundary03072 screenA387000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3040 screenA387000Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02560_02624 : List CellEndpoint := screenA387000Rows02560_02592++screenA387000Rows02592_02624
theorem screenA387000Block02560_02624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02560 screenA387000Boundary02624 screenA387000Rows02560_02624 :=
  screenA387000Block02560_02592.append screenA387000Block02592_02624

def screenA387000Rows02624_02688 : List CellEndpoint := screenA387000Rows02624_02656++screenA387000Rows02656_02688
theorem screenA387000Block02624_02688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02624 screenA387000Boundary02688 screenA387000Rows02624_02688 :=
  screenA387000Block02624_02656.append screenA387000Block02656_02688

def screenA387000Rows02560_02688 : List CellEndpoint := screenA387000Rows02560_02624++screenA387000Rows02624_02688
theorem screenA387000Block02560_02688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02560 screenA387000Boundary02688 screenA387000Rows02560_02688 :=
  screenA387000Block02560_02624.append screenA387000Block02624_02688

def screenA387000Rows02688_02752 : List CellEndpoint := screenA387000Rows02688_02720++screenA387000Rows02720_02752
theorem screenA387000Block02688_02752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02688 screenA387000Boundary02752 screenA387000Rows02688_02752 :=
  screenA387000Block02688_02720.append screenA387000Block02720_02752

def screenA387000Rows02752_02816 : List CellEndpoint := screenA387000Rows02752_02784++screenA387000Rows02784_02816
theorem screenA387000Block02752_02816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02752 screenA387000Boundary02816 screenA387000Rows02752_02816 :=
  screenA387000Block02752_02784.append screenA387000Block02784_02816

def screenA387000Rows02688_02816 : List CellEndpoint := screenA387000Rows02688_02752++screenA387000Rows02752_02816
theorem screenA387000Block02688_02816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02688 screenA387000Boundary02816 screenA387000Rows02688_02816 :=
  screenA387000Block02688_02752.append screenA387000Block02752_02816

def screenA387000Rows02560_02816 : List CellEndpoint := screenA387000Rows02560_02688++screenA387000Rows02688_02816
theorem screenA387000Block02560_02816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02560 screenA387000Boundary02816 screenA387000Rows02560_02816 :=
  screenA387000Block02560_02688.append screenA387000Block02688_02816

def screenA387000Rows02816_02880 : List CellEndpoint := screenA387000Rows02816_02848++screenA387000Rows02848_02880
theorem screenA387000Block02816_02880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02816 screenA387000Boundary02880 screenA387000Rows02816_02880 :=
  screenA387000Block02816_02848.append screenA387000Block02848_02880

def screenA387000Rows02880_02944 : List CellEndpoint := screenA387000Rows02880_02912++screenA387000Rows02912_02944
theorem screenA387000Block02880_02944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02880 screenA387000Boundary02944 screenA387000Rows02880_02944 :=
  screenA387000Block02880_02912.append screenA387000Block02912_02944

def screenA387000Rows02816_02944 : List CellEndpoint := screenA387000Rows02816_02880++screenA387000Rows02880_02944
theorem screenA387000Block02816_02944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02816 screenA387000Boundary02944 screenA387000Rows02816_02944 :=
  screenA387000Block02816_02880.append screenA387000Block02880_02944

def screenA387000Rows02944_03008 : List CellEndpoint := screenA387000Rows02944_02976++screenA387000Rows02976_03008
theorem screenA387000Block02944_03008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02944 screenA387000Boundary03008 screenA387000Rows02944_03008 :=
  screenA387000Block02944_02976.append screenA387000Block02976_03008

def screenA387000Rows03008_03072 : List CellEndpoint := screenA387000Rows03008_03040++screenA387000Rows03040_03072
theorem screenA387000Block03008_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03008 screenA387000Boundary03072 screenA387000Rows03008_03072 :=
  screenA387000Block03008_03040.append screenA387000Block03040_03072

def screenA387000Rows02944_03072 : List CellEndpoint := screenA387000Rows02944_03008++screenA387000Rows03008_03072
theorem screenA387000Block02944_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02944 screenA387000Boundary03072 screenA387000Rows02944_03072 :=
  screenA387000Block02944_03008.append screenA387000Block03008_03072

def screenA387000Rows02816_03072 : List CellEndpoint := screenA387000Rows02816_02944++screenA387000Rows02944_03072
theorem screenA387000Block02816_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02816 screenA387000Boundary03072 screenA387000Rows02816_03072 :=
  screenA387000Block02816_02944.append screenA387000Block02944_03072

def screenA387000Rows02560_03072 : List CellEndpoint := screenA387000Rows02560_02816++screenA387000Rows02816_03072
theorem screenA387000Block02560_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02560 screenA387000Boundary03072 screenA387000Rows02560_03072 :=
  screenA387000Block02560_02816.append screenA387000Block02816_03072

end V8.RealModel.ScreenGrid
