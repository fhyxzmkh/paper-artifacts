import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows03072_03104 : List CellEndpoint := [
  ⟨4296122,4533922⟩,
  ⟨4295978,4533784⟩,
  ⟨4295833,4533647⟩,
  ⟨4295689,4533509⟩,
  ⟨4295545,4533372⟩,
  ⟨4295401,4533235⟩,
  ⟨4295257,4533098⟩,
  ⟨4295113,4532960⟩,
  ⟨4294969,4532823⟩,
  ⟨4294825,4532686⟩,
  ⟨4294681,4532549⟩,
  ⟨4294537,4532412⟩,
  ⟨4294393,4532275⟩,
  ⟨4294249,4532138⟩,
  ⟨4294105,4532001⟩,
  ⟨4293961,4531865⟩,
  ⟨4293818,4531728⟩,
  ⟨4293674,4531591⟩,
  ⟨4293531,4531454⟩,
  ⟨4293387,4531318⟩,
  ⟨4293243,4531181⟩,
  ⟨4293100,4531044⟩,
  ⟨4292957,4530908⟩,
  ⟨4292813,4530771⟩,
  ⟨4292670,4530635⟩,
  ⟨4292526,4530498⟩,
  ⟨4292383,4530362⟩,
  ⟨4292240,4530225⟩,
  ⟨4292097,4530089⟩,
  ⟨4291954,4529953⟩,
  ⟨4291810,4529817⟩,
  ⟨4291667,4529680⟩
]

theorem screenA537900Block03072_03104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary03104 screenA537900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3072 screenA537900Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03104_03136 : List CellEndpoint := [
  ⟨4291524,4529544⟩,
  ⟨4291381,4529408⟩,
  ⟨4291238,4529272⟩,
  ⟨4291096,4529136⟩,
  ⟨4290953,4529000⟩,
  ⟨4290810,4528864⟩,
  ⟨4290667,4528728⟩,
  ⟨4290524,4528592⟩,
  ⟨4290382,4528456⟩,
  ⟨4290239,4528321⟩,
  ⟨4290096,4528185⟩,
  ⟨4289954,4528049⟩,
  ⟨4289811,4527913⟩,
  ⟨4289669,4527778⟩,
  ⟨4289526,4527642⟩,
  ⟨4289384,4527507⟩,
  ⟨4289242,4527371⟩,
  ⟨4289099,4527236⟩,
  ⟨4288957,4527100⟩,
  ⟨4288815,4526965⟩,
  ⟨4288673,4526829⟩,
  ⟨4288530,4526694⟩,
  ⟨4288388,4526559⟩,
  ⟨4288246,4526424⟩,
  ⟨4288104,4526288⟩,
  ⟨4287962,4526153⟩,
  ⟨4287820,4526018⟩,
  ⟨4287678,4525883⟩,
  ⟨4287537,4525748⟩,
  ⟨4287395,4525613⟩,
  ⟨4287253,4525478⟩,
  ⟨4287111,4525343⟩
]

theorem screenA537900Block03104_03136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03104 screenA537900Boundary03136 screenA537900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3104 screenA537900Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03136_03168 : List CellEndpoint := [
  ⟨4286969,4525208⟩,
  ⟨4286828,4525073⟩,
  ⟨4286686,4524938⟩,
  ⟨4286545,4524804⟩,
  ⟨4286403,4524669⟩,
  ⟨4286262,4524534⟩,
  ⟨4286120,4524400⟩,
  ⟨4285979,4524265⟩,
  ⟨4285837,4524130⟩,
  ⟨4285696,4523996⟩,
  ⟨4285555,4523861⟩,
  ⟨4285413,4523727⟩,
  ⟨4285272,4523592⟩,
  ⟨4285131,4523458⟩,
  ⟨4284990,4523324⟩,
  ⟨4284849,4523189⟩,
  ⟨4284708,4523055⟩,
  ⟨4284567,4522921⟩,
  ⟨4284426,4522787⟩,
  ⟨4284285,4522653⟩,
  ⟨4284144,4522518⟩,
  ⟨4284003,4522384⟩,
  ⟨4283862,4522250⟩,
  ⟨4283722,4522116⟩,
  ⟨4283581,4521982⟩,
  ⟨4283440,4521848⟩,
  ⟨4283300,4521715⟩,
  ⟨4283159,4521581⟩,
  ⟨4283018,4521447⟩,
  ⟨4282878,4521313⟩,
  ⟨4282737,4521179⟩,
  ⟨4282597,4521046⟩
]

theorem screenA537900Block03136_03168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03136 screenA537900Boundary03168 screenA537900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3136 screenA537900Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03168_03200 : List CellEndpoint := [
  ⟨4282456,4520912⟩,
  ⟨4282316,4520778⟩,
  ⟨4282176,4520645⟩,
  ⟨4282035,4520511⟩,
  ⟨4281895,4520378⟩,
  ⟨4281755,4520244⟩,
  ⟨4281615,4520111⟩,
  ⟨4281475,4519978⟩,
  ⟨4281335,4519844⟩,
  ⟨4281195,4519711⟩,
  ⟨4281055,4519578⟩,
  ⟨4280915,4519445⟩,
  ⟨4280775,4519311⟩,
  ⟨4280635,4519178⟩,
  ⟨4280495,4519045⟩,
  ⟨4280355,4518912⟩,
  ⟨4280215,4518779⟩,
  ⟨4280076,4518646⟩,
  ⟨4279936,4518513⟩,
  ⟨4279796,4518380⟩,
  ⟨4279657,4518247⟩,
  ⟨4279517,4518114⟩,
  ⟨4279378,4517982⟩,
  ⟨4279238,4517849⟩,
  ⟨4279099,4517716⟩,
  ⟨4278959,4517583⟩,
  ⟨4278820,4517451⟩,
  ⟨4278681,4517318⟩,
  ⟨4278541,4517186⟩,
  ⟨4278402,4517053⟩,
  ⟨4278263,4516921⟩,
  ⟨4278124,4516788⟩
]

theorem screenA537900Block03168_03200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03168 screenA537900Boundary03200 screenA537900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3168 screenA537900Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03200_03232 : List CellEndpoint := [
  ⟨4277985,4516656⟩,
  ⟨4277845,4516523⟩,
  ⟨4277706,4516391⟩,
  ⟨4277567,4516259⟩,
  ⟨4277428,4516126⟩,
  ⟨4277289,4515994⟩,
  ⟨4277151,4515862⟩,
  ⟨4277012,4515730⟩,
  ⟨4276873,4515598⟩,
  ⟨4276734,4515466⟩,
  ⟨4276595,4515333⟩,
  ⟨4276457,4515201⟩,
  ⟨4276318,4515069⟩,
  ⟨4276179,4514938⟩,
  ⟨4276041,4514806⟩,
  ⟨4275902,4514674⟩,
  ⟨4275764,4514542⟩,
  ⟨4275625,4514410⟩,
  ⟨4275487,4514278⟩,
  ⟨4275348,4514147⟩,
  ⟨4275210,4514015⟩,
  ⟨4275072,4513883⟩,
  ⟨4274933,4513752⟩,
  ⟨4274795,4513620⟩,
  ⟨4274657,4513489⟩,
  ⟨4274519,4513357⟩,
  ⟨4274381,4513226⟩,
  ⟨4274243,4513094⟩,
  ⟨4274105,4512963⟩,
  ⟨4273967,4512832⟩,
  ⟨4273829,4512700⟩,
  ⟨4273691,4512569⟩
]

theorem screenA537900Block03200_03232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03200 screenA537900Boundary03232 screenA537900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3200 screenA537900Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03232_03264 : List CellEndpoint := [
  ⟨4273553,4512438⟩,
  ⟨4273415,4512307⟩,
  ⟨4273277,4512176⟩,
  ⟨4273139,4512044⟩,
  ⟨4273002,4511913⟩,
  ⟨4272864,4511782⟩,
  ⟨4272726,4511651⟩,
  ⟨4272589,4511520⟩,
  ⟨4272451,4511389⟩,
  ⟨4272314,4511258⟩,
  ⟨4272176,4511128⟩,
  ⟨4272039,4510997⟩,
  ⟨4271901,4510866⟩,
  ⟨4271764,4510735⟩,
  ⟨4271626,4510605⟩,
  ⟨4271489,4510474⟩,
  ⟨4271352,4510343⟩,
  ⟨4271215,4510213⟩,
  ⟨4271077,4510082⟩,
  ⟨4270940,4509952⟩,
  ⟨4270803,4509821⟩,
  ⟨4270666,4509691⟩,
  ⟨4270529,4509560⟩,
  ⟨4270392,4509430⟩,
  ⟨4270255,4509300⟩,
  ⟨4270118,4509169⟩,
  ⟨4269981,4509039⟩,
  ⟨4269844,4508909⟩,
  ⟨4269708,4508779⟩,
  ⟨4269571,4508648⟩,
  ⟨4269434,4508518⟩,
  ⟨4269297,4508388⟩
]

theorem screenA537900Block03232_03264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03232 screenA537900Boundary03264 screenA537900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3232 screenA537900Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03264_03296 : List CellEndpoint := [
  ⟨4269161,4508258⟩,
  ⟨4269024,4508128⟩,
  ⟨4268887,4507998⟩,
  ⟨4268751,4507868⟩,
  ⟨4268614,4507738⟩,
  ⟨4268478,4507608⟩,
  ⟨4268341,4507479⟩,
  ⟨4268205,4507349⟩,
  ⟨4268069,4507219⟩,
  ⟨4267932,4507089⟩,
  ⟨4267796,4506960⟩,
  ⟨4267660,4506830⟩,
  ⟨4267524,4506700⟩,
  ⟨4267387,4506571⟩,
  ⟨4267251,4506441⟩,
  ⟨4267115,4506312⟩,
  ⟨4266979,4506182⟩,
  ⟨4266843,4506053⟩,
  ⟨4266707,4505923⟩,
  ⟨4266571,4505794⟩,
  ⟨4266435,4505665⟩,
  ⟨4266299,4505535⟩,
  ⟨4266164,4505406⟩,
  ⟨4266028,4505277⟩,
  ⟨4265892,4505148⟩,
  ⟨4265756,4505019⟩,
  ⟨4265621,4504889⟩,
  ⟨4265485,4504760⟩,
  ⟨4265349,4504631⟩,
  ⟨4265214,4504502⟩,
  ⟨4265078,4504373⟩,
  ⟨4264943,4504244⟩
]

theorem screenA537900Block03264_03296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03264 screenA537900Boundary03296 screenA537900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3264 screenA537900Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03296_03328 : List CellEndpoint := [
  ⟨4264807,4504116⟩,
  ⟨4264672,4503987⟩,
  ⟨4264536,4503858⟩,
  ⟨4264401,4503729⟩,
  ⟨4264266,4503600⟩,
  ⟨4264131,4503472⟩,
  ⟨4263995,4503343⟩,
  ⟨4263860,4503214⟩,
  ⟨4263725,4503086⟩,
  ⟨4263590,4502957⟩,
  ⟨4263455,4502829⟩,
  ⟨4263320,4502700⟩,
  ⟨4263185,4502572⟩,
  ⟨4263050,4502443⟩,
  ⟨4262915,4502315⟩,
  ⟨4262780,4502186⟩,
  ⟨4262645,4502058⟩,
  ⟨4262510,4501930⟩,
  ⟨4262375,4501802⟩,
  ⟨4262240,4501673⟩,
  ⟨4262106,4501545⟩,
  ⟨4261971,4501417⟩,
  ⟨4261836,4501289⟩,
  ⟨4261702,4501161⟩,
  ⟨4261567,4501033⟩,
  ⟨4261433,4500905⟩,
  ⟨4261298,4500777⟩,
  ⟨4261164,4500649⟩,
  ⟨4261029,4500521⟩,
  ⟨4260895,4500393⟩,
  ⟨4260761,4500265⟩,
  ⟨4260626,4500137⟩
]

theorem screenA537900Block03296_03328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03296 screenA537900Boundary03328 screenA537900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3296 screenA537900Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03328_03360 : List CellEndpoint := [
  ⟨4260492,4500010⟩,
  ⟨4260358,4499882⟩,
  ⟨4260223,4499754⟩,
  ⟨4260089,4499627⟩,
  ⟨4259955,4499499⟩,
  ⟨4259821,4499371⟩,
  ⟨4259687,4499244⟩,
  ⟨4259553,4499116⟩,
  ⟨4259419,4498989⟩,
  ⟨4259285,4498861⟩,
  ⟨4259151,4498734⟩,
  ⟨4259017,4498607⟩,
  ⟨4258883,4498479⟩,
  ⟨4258750,4498352⟩,
  ⟨4258616,4498225⟩,
  ⟨4258482,4498097⟩,
  ⟨4258348,4497970⟩,
  ⟨4258215,4497843⟩,
  ⟨4258081,4497716⟩,
  ⟨4257947,4497589⟩,
  ⟨4257814,4497462⟩,
  ⟨4257680,4497335⟩,
  ⟨4257547,4497208⟩,
  ⟨4257413,4497081⟩,
  ⟨4257280,4496954⟩,
  ⟨4257147,4496827⟩,
  ⟨4257013,4496700⟩,
  ⟨4256880,4496573⟩,
  ⟨4256747,4496446⟩,
  ⟨4256613,4496320⟩,
  ⟨4256480,4496193⟩,
  ⟨4256347,4496066⟩
]

theorem screenA537900Block03328_03360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03328 screenA537900Boundary03360 screenA537900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3328 screenA537900Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03360_03392 : List CellEndpoint := [
  ⟨4256214,4495940⟩,
  ⟨4256081,4495813⟩,
  ⟨4255948,4495686⟩,
  ⟨4255815,4495560⟩,
  ⟨4255682,4495433⟩,
  ⟨4255549,4495307⟩,
  ⟨4255416,4495180⟩,
  ⟨4255283,4495054⟩,
  ⟨4255150,4494928⟩,
  ⟨4255017,4494801⟩,
  ⟨4254885,4494675⟩,
  ⟨4254752,4494549⟩,
  ⟨4254619,4494422⟩,
  ⟨4254487,4494296⟩,
  ⟨4254354,4494170⟩,
  ⟨4254221,4494044⟩,
  ⟨4254089,4493918⟩,
  ⟨4253956,4493792⟩,
  ⟨4253824,4493666⟩,
  ⟨4253691,4493540⟩,
  ⟨4253559,4493414⟩,
  ⟨4253426,4493288⟩,
  ⟨4253294,4493162⟩,
  ⟨4253162,4493036⟩,
  ⟨4253030,4492910⟩,
  ⟨4252897,4492784⟩,
  ⟨4252765,4492659⟩,
  ⟨4252633,4492533⟩,
  ⟨4252501,4492407⟩,
  ⟨4252369,4492282⟩,
  ⟨4252237,4492156⟩,
  ⟨4252105,4492030⟩
]

theorem screenA537900Block03360_03392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03360 screenA537900Boundary03392 screenA537900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3360 screenA537900Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03392_03424 : List CellEndpoint := [
  ⟨4251973,4491905⟩,
  ⟨4251841,4491779⟩,
  ⟨4251709,4491654⟩,
  ⟨4251577,4491528⟩,
  ⟨4251445,4491403⟩,
  ⟨4251313,4491277⟩,
  ⟨4251181,4491152⟩,
  ⟨4251050,4491027⟩,
  ⟨4250918,4490901⟩,
  ⟨4250786,4490776⟩,
  ⟨4250655,4490651⟩,
  ⟨4250523,4490526⟩,
  ⟨4250391,4490401⟩,
  ⟨4250260,4490276⟩,
  ⟨4250128,4490150⟩,
  ⟨4249997,4490025⟩,
  ⟨4249866,4489900⟩,
  ⟨4249734,4489775⟩,
  ⟨4249603,4489650⟩,
  ⟨4249471,4489525⟩,
  ⟨4249340,4489401⟩,
  ⟨4249209,4489276⟩,
  ⟨4249078,4489151⟩,
  ⟨4248946,4489026⟩,
  ⟨4248815,4488901⟩,
  ⟨4248684,4488777⟩,
  ⟨4248553,4488652⟩,
  ⟨4248422,4488527⟩,
  ⟨4248291,4488403⟩,
  ⟨4248160,4488278⟩,
  ⟨4248029,4488154⟩,
  ⟨4247898,4488029⟩
]

theorem screenA537900Block03392_03424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03392 screenA537900Boundary03424 screenA537900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3392 screenA537900Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03424_03456 : List CellEndpoint := [
  ⟨4247767,4487905⟩,
  ⟨4247636,4487780⟩,
  ⟨4247506,4487656⟩,
  ⟨4247375,4487531⟩,
  ⟨4247244,4487407⟩,
  ⟨4247113,4487283⟩,
  ⟨4246983,4487158⟩,
  ⟨4246852,4487034⟩,
  ⟨4246722,4486910⟩,
  ⟨4246591,4486786⟩,
  ⟨4246460,4486661⟩,
  ⟨4246330,4486537⟩,
  ⟨4246199,4486413⟩,
  ⟨4246069,4486289⟩,
  ⟨4245939,4486165⟩,
  ⟨4245808,4486041⟩,
  ⟨4245678,4485917⟩,
  ⟨4245548,4485793⟩,
  ⟨4245417,4485669⟩,
  ⟨4245287,4485546⟩,
  ⟨4245157,4485422⟩,
  ⟨4245027,4485298⟩,
  ⟨4244897,4485174⟩,
  ⟨4244767,4485050⟩,
  ⟨4244637,4484927⟩,
  ⟨4244507,4484803⟩,
  ⟨4244377,4484679⟩,
  ⟨4244247,4484556⟩,
  ⟨4244117,4484432⟩,
  ⟨4243987,4484309⟩,
  ⟨4243857,4484185⟩,
  ⟨4243727,4484062⟩
]

theorem screenA537900Block03424_03456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03424 screenA537900Boundary03456 screenA537900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3424 screenA537900Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03456_03488 : List CellEndpoint := [
  ⟨4243597,4483938⟩,
  ⟨4243468,4483815⟩,
  ⟨4243338,4483692⟩,
  ⟨4243208,4483568⟩,
  ⟨4243079,4483445⟩,
  ⟨4242949,4483322⟩,
  ⟨4242819,4483198⟩,
  ⟨4242690,4483075⟩,
  ⟨4242560,4482952⟩,
  ⟨4242431,4482829⟩,
  ⟨4242301,4482706⟩,
  ⟨4242172,4482583⟩,
  ⟨4242043,4482460⟩,
  ⟨4241913,4482337⟩,
  ⟨4241784,4482214⟩,
  ⟨4241655,4482091⟩,
  ⟨4241525,4481968⟩,
  ⟨4241396,4481845⟩,
  ⟨4241267,4481722⟩,
  ⟨4241138,4481599⟩,
  ⟨4241009,4481476⟩,
  ⟨4240880,4481354⟩,
  ⟨4240751,4481231⟩,
  ⟨4240622,4481108⟩,
  ⟨4240493,4480986⟩,
  ⟨4240364,4480863⟩,
  ⟨4240235,4480740⟩,
  ⟨4240106,4480618⟩,
  ⟨4239977,4480495⟩,
  ⟨4239848,4480373⟩,
  ⟨4239720,4480250⟩,
  ⟨4239591,4480128⟩
]

theorem screenA537900Block03456_03488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03456 screenA537900Boundary03488 screenA537900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3456 screenA537900Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03488_03520 : List CellEndpoint := [
  ⟨4239462,4480005⟩,
  ⟨4239333,4479883⟩,
  ⟨4239205,4479761⟩,
  ⟨4239076,4479638⟩,
  ⟨4238948,4479516⟩,
  ⟨4238819,4479394⟩,
  ⟨4238691,4479272⟩,
  ⟨4238562,4479150⟩,
  ⟨4238434,4479027⟩,
  ⟨4238305,4478905⟩,
  ⟨4238177,4478783⟩,
  ⟨4238049,4478661⟩,
  ⟨4237920,4478539⟩,
  ⟨4237792,4478417⟩,
  ⟨4237664,4478295⟩,
  ⟨4237536,4478173⟩,
  ⟨4237407,4478051⟩,
  ⟨4237279,4477929⟩,
  ⟨4237151,4477808⟩,
  ⟨4237023,4477686⟩,
  ⟨4236895,4477564⟩,
  ⟨4236767,4477442⟩,
  ⟨4236639,4477321⟩,
  ⟨4236511,4477199⟩,
  ⟨4236383,4477077⟩,
  ⟨4236255,4476956⟩,
  ⟨4236127,4476834⟩,
  ⟨4236000,4476713⟩,
  ⟨4235872,4476591⟩,
  ⟨4235744,4476470⟩,
  ⟨4235616,4476348⟩,
  ⟨4235489,4476227⟩
]

theorem screenA537900Block03488_03520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03488 screenA537900Boundary03520 screenA537900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3488 screenA537900Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03520_03552 : List CellEndpoint := [
  ⟨4235361,4476105⟩,
  ⟨4235233,4475984⟩,
  ⟨4235106,4475863⟩,
  ⟨4234978,4475741⟩,
  ⟨4234851,4475620⟩,
  ⟨4234723,4475499⟩,
  ⟨4234596,4475378⟩,
  ⟨4234468,4475257⟩,
  ⟨4234341,4475135⟩,
  ⟨4234214,4475014⟩,
  ⟨4234086,4474893⟩,
  ⟨4233959,4474772⟩,
  ⟨4233832,4474651⟩,
  ⟨4233705,4474530⟩,
  ⟨4233577,4474409⟩,
  ⟨4233450,4474288⟩,
  ⟨4233323,4474167⟩,
  ⟨4233196,4474047⟩,
  ⟨4233069,4473926⟩,
  ⟨4232942,4473805⟩,
  ⟨4232815,4473684⟩,
  ⟨4232688,4473563⟩,
  ⟨4232561,4473443⟩,
  ⟨4232434,4473322⟩,
  ⟨4232307,4473201⟩,
  ⟨4232180,4473081⟩,
  ⟨4232054,4472960⟩,
  ⟨4231927,4472840⟩,
  ⟨4231800,4472719⟩,
  ⟨4231673,4472599⟩,
  ⟨4231547,4472478⟩,
  ⟨4231420,4472358⟩
]

theorem screenA537900Block03520_03552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03520 screenA537900Boundary03552 screenA537900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3520 screenA537900Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03552_03584 : List CellEndpoint := [
  ⟨4231293,4472237⟩,
  ⟨4231167,4472117⟩,
  ⟨4231040,4471997⟩,
  ⟨4230914,4471877⟩,
  ⟨4230787,4471756⟩,
  ⟨4230661,4471636⟩,
  ⟨4230534,4471516⟩,
  ⟨4230408,4471396⟩,
  ⟨4230282,4471275⟩,
  ⟨4230155,4471155⟩,
  ⟨4230029,4471035⟩,
  ⟨4229903,4470915⟩,
  ⟨4229777,4470795⟩,
  ⟨4229650,4470675⟩,
  ⟨4229524,4470555⟩,
  ⟨4229398,4470435⟩,
  ⟨4229272,4470315⟩,
  ⟨4229146,4470196⟩,
  ⟨4229020,4470076⟩,
  ⟨4228894,4469956⟩,
  ⟨4228768,4469836⟩,
  ⟨4228642,4469716⟩,
  ⟨4228516,4469597⟩,
  ⟨4228390,4469477⟩,
  ⟨4228264,4469357⟩,
  ⟨4228139,4469238⟩,
  ⟨4228013,4469118⟩,
  ⟨4227887,4468999⟩,
  ⟨4227761,4468879⟩,
  ⟨4227636,4468760⟩,
  ⟨4227510,4468640⟩,
  ⟨4227384,4468521⟩
]

theorem screenA537900Block03552_03584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03552 screenA537900Boundary03584 screenA537900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3552 screenA537900Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03072_03136 : List CellEndpoint := screenA537900Rows03072_03104++screenA537900Rows03104_03136
theorem screenA537900Block03072_03136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary03136 screenA537900Rows03072_03136 :=
  screenA537900Block03072_03104.append screenA537900Block03104_03136

def screenA537900Rows03136_03200 : List CellEndpoint := screenA537900Rows03136_03168++screenA537900Rows03168_03200
theorem screenA537900Block03136_03200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03136 screenA537900Boundary03200 screenA537900Rows03136_03200 :=
  screenA537900Block03136_03168.append screenA537900Block03168_03200

def screenA537900Rows03072_03200 : List CellEndpoint := screenA537900Rows03072_03136++screenA537900Rows03136_03200
theorem screenA537900Block03072_03200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary03200 screenA537900Rows03072_03200 :=
  screenA537900Block03072_03136.append screenA537900Block03136_03200

def screenA537900Rows03200_03264 : List CellEndpoint := screenA537900Rows03200_03232++screenA537900Rows03232_03264
theorem screenA537900Block03200_03264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03200 screenA537900Boundary03264 screenA537900Rows03200_03264 :=
  screenA537900Block03200_03232.append screenA537900Block03232_03264

def screenA537900Rows03264_03328 : List CellEndpoint := screenA537900Rows03264_03296++screenA537900Rows03296_03328
theorem screenA537900Block03264_03328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03264 screenA537900Boundary03328 screenA537900Rows03264_03328 :=
  screenA537900Block03264_03296.append screenA537900Block03296_03328

def screenA537900Rows03200_03328 : List CellEndpoint := screenA537900Rows03200_03264++screenA537900Rows03264_03328
theorem screenA537900Block03200_03328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03200 screenA537900Boundary03328 screenA537900Rows03200_03328 :=
  screenA537900Block03200_03264.append screenA537900Block03264_03328

def screenA537900Rows03072_03328 : List CellEndpoint := screenA537900Rows03072_03200++screenA537900Rows03200_03328
theorem screenA537900Block03072_03328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary03328 screenA537900Rows03072_03328 :=
  screenA537900Block03072_03200.append screenA537900Block03200_03328

def screenA537900Rows03328_03392 : List CellEndpoint := screenA537900Rows03328_03360++screenA537900Rows03360_03392
theorem screenA537900Block03328_03392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03328 screenA537900Boundary03392 screenA537900Rows03328_03392 :=
  screenA537900Block03328_03360.append screenA537900Block03360_03392

def screenA537900Rows03392_03456 : List CellEndpoint := screenA537900Rows03392_03424++screenA537900Rows03424_03456
theorem screenA537900Block03392_03456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03392 screenA537900Boundary03456 screenA537900Rows03392_03456 :=
  screenA537900Block03392_03424.append screenA537900Block03424_03456

def screenA537900Rows03328_03456 : List CellEndpoint := screenA537900Rows03328_03392++screenA537900Rows03392_03456
theorem screenA537900Block03328_03456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03328 screenA537900Boundary03456 screenA537900Rows03328_03456 :=
  screenA537900Block03328_03392.append screenA537900Block03392_03456

def screenA537900Rows03456_03520 : List CellEndpoint := screenA537900Rows03456_03488++screenA537900Rows03488_03520
theorem screenA537900Block03456_03520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03456 screenA537900Boundary03520 screenA537900Rows03456_03520 :=
  screenA537900Block03456_03488.append screenA537900Block03488_03520

def screenA537900Rows03520_03584 : List CellEndpoint := screenA537900Rows03520_03552++screenA537900Rows03552_03584
theorem screenA537900Block03520_03584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03520 screenA537900Boundary03584 screenA537900Rows03520_03584 :=
  screenA537900Block03520_03552.append screenA537900Block03552_03584

def screenA537900Rows03456_03584 : List CellEndpoint := screenA537900Rows03456_03520++screenA537900Rows03520_03584
theorem screenA537900Block03456_03584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03456 screenA537900Boundary03584 screenA537900Rows03456_03584 :=
  screenA537900Block03456_03520.append screenA537900Block03520_03584

def screenA537900Rows03328_03584 : List CellEndpoint := screenA537900Rows03328_03456++screenA537900Rows03456_03584
theorem screenA537900Block03328_03584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03328 screenA537900Boundary03584 screenA537900Rows03328_03584 :=
  screenA537900Block03328_03456.append screenA537900Block03456_03584

def screenA537900Rows03072_03584 : List CellEndpoint := screenA537900Rows03072_03328++screenA537900Rows03328_03584
theorem screenA537900Block03072_03584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary03584 screenA537900Rows03072_03584 :=
  screenA537900Block03072_03328.append screenA537900Block03328_03584

end V8.RealModel.ScreenGrid
