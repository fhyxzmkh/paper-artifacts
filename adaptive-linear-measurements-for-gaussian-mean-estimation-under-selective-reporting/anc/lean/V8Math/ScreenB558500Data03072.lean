import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows03072_03104 : List CellEndpoint := [
  ⟨4304522,4541918⟩,
  ⟨4304378,4541781⟩,
  ⟨4304234,4541643⟩,
  ⟨4304090,4541506⟩,
  ⟨4303946,4541369⟩,
  ⟨4303803,4541232⟩,
  ⟨4303659,4541095⟩,
  ⟨4303515,4540958⟩,
  ⟨4303371,4540821⟩,
  ⟨4303227,4540685⟩,
  ⟨4303084,4540548⟩,
  ⟨4302940,4540411⟩,
  ⟨4302796,4540274⟩,
  ⟨4302653,4540137⟩,
  ⟨4302509,4540001⟩,
  ⟨4302366,4539864⟩,
  ⟨4302222,4539728⟩,
  ⟨4302079,4539591⟩,
  ⟨4301936,4539455⟩,
  ⟨4301792,4539318⟩,
  ⟨4301649,4539182⟩,
  ⟨4301506,4539045⟩,
  ⟨4301363,4538909⟩,
  ⟨4301219,4538773⟩,
  ⟨4301076,4538636⟩,
  ⟨4300933,4538500⟩,
  ⟨4300790,4538364⟩,
  ⟨4300647,4538228⟩,
  ⟨4300504,4538092⟩,
  ⟨4300362,4537956⟩,
  ⟨4300219,4537820⟩,
  ⟨4300076,4537684⟩
]

theorem screenB558500Block03072_03104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary03104 screenB558500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3072 screenB558500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03104_03136 : List CellEndpoint := [
  ⟨4299933,4537548⟩,
  ⟨4299790,4537412⟩,
  ⟨4299648,4537276⟩,
  ⟨4299505,4537140⟩,
  ⟨4299362,4537004⟩,
  ⟨4299220,4536869⟩,
  ⟨4299077,4536733⟩,
  ⟨4298935,4536597⟩,
  ⟨4298792,4536462⟩,
  ⟨4298650,4536326⟩,
  ⟨4298508,4536190⟩,
  ⟨4298365,4536055⟩,
  ⟨4298223,4535919⟩,
  ⟨4298081,4535784⟩,
  ⟨4297939,4535649⟩,
  ⟨4297797,4535513⟩,
  ⟨4297654,4535378⟩,
  ⟨4297512,4535243⟩,
  ⟨4297370,4535108⟩,
  ⟨4297228,4534972⟩,
  ⟨4297086,4534837⟩,
  ⟨4296945,4534702⟩,
  ⟨4296803,4534567⟩,
  ⟨4296661,4534432⟩,
  ⟨4296519,4534297⟩,
  ⟨4296377,4534162⟩,
  ⟨4296236,4534027⟩,
  ⟨4296094,4533892⟩,
  ⟨4295952,4533757⟩,
  ⟨4295811,4533623⟩,
  ⟨4295669,4533488⟩,
  ⟨4295528,4533353⟩
]

theorem screenB558500Block03104_03136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03104 screenB558500Boundary03136 screenB558500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3104 screenB558500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03136_03168 : List CellEndpoint := [
  ⟨4295386,4533218⟩,
  ⟨4295245,4533084⟩,
  ⟨4295104,4532949⟩,
  ⟨4294962,4532815⟩,
  ⟨4294821,4532680⟩,
  ⟨4294680,4532546⟩,
  ⟨4294538,4532411⟩,
  ⟨4294397,4532277⟩,
  ⟨4294256,4532143⟩,
  ⟨4294115,4532008⟩,
  ⟨4293974,4531874⟩,
  ⟨4293833,4531740⟩,
  ⟨4293692,4531605⟩,
  ⟨4293551,4531471⟩,
  ⟨4293410,4531337⟩,
  ⟨4293269,4531203⟩,
  ⟨4293129,4531069⟩,
  ⟨4292988,4530935⟩,
  ⟨4292847,4530801⟩,
  ⟨4292707,4530667⟩,
  ⟨4292566,4530533⟩,
  ⟨4292425,4530399⟩,
  ⟨4292285,4530266⟩,
  ⟨4292144,4530132⟩,
  ⟨4292004,4529998⟩,
  ⟨4291863,4529864⟩,
  ⟨4291723,4529731⟩,
  ⟨4291583,4529597⟩,
  ⟨4291442,4529463⟩,
  ⟨4291302,4529330⟩,
  ⟨4291162,4529196⟩,
  ⟨4291022,4529063⟩
]

theorem screenB558500Block03136_03168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03136 screenB558500Boundary03168 screenB558500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3136 screenB558500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03168_03200 : List CellEndpoint := [
  ⟨4290881,4528930⟩,
  ⟨4290741,4528796⟩,
  ⟨4290601,4528663⟩,
  ⟨4290461,4528529⟩,
  ⟨4290321,4528396⟩,
  ⟨4290181,4528263⟩,
  ⟨4290041,4528130⟩,
  ⟨4289901,4527997⟩,
  ⟨4289762,4527863⟩,
  ⟨4289622,4527730⟩,
  ⟨4289482,4527597⟩,
  ⟨4289342,4527464⟩,
  ⟨4289203,4527331⟩,
  ⟨4289063,4527198⟩,
  ⟨4288923,4527066⟩,
  ⟨4288784,4526933⟩,
  ⟨4288644,4526800⟩,
  ⟨4288505,4526667⟩,
  ⟨4288365,4526534⟩,
  ⟨4288226,4526402⟩,
  ⟨4288087,4526269⟩,
  ⟨4287947,4526136⟩,
  ⟨4287808,4526004⟩,
  ⟨4287669,4525871⟩,
  ⟨4287530,4525739⟩,
  ⟨4287390,4525606⟩,
  ⟨4287251,4525474⟩,
  ⟨4287112,4525341⟩,
  ⟨4286973,4525209⟩,
  ⟨4286834,4525077⟩,
  ⟨4286695,4524944⟩,
  ⟨4286556,4524812⟩
]

theorem screenB558500Block03168_03200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03168 screenB558500Boundary03200 screenB558500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3168 screenB558500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03200_03232 : List CellEndpoint := [
  ⟨4286417,4524680⟩,
  ⟨4286279,4524548⟩,
  ⟨4286140,4524416⟩,
  ⟨4286001,4524284⟩,
  ⟨4285862,4524152⟩,
  ⟨4285724,4524020⟩,
  ⟨4285585,4523888⟩,
  ⟨4285446,4523756⟩,
  ⟨4285308,4523624⟩,
  ⟨4285169,4523492⟩,
  ⟨4285031,4523360⟩,
  ⟨4284892,4523228⟩,
  ⟨4284754,4523096⟩,
  ⟨4284616,4522965⟩,
  ⟨4284477,4522833⟩,
  ⟨4284339,4522701⟩,
  ⟨4284201,4522570⟩,
  ⟨4284062,4522438⟩,
  ⟨4283924,4522307⟩,
  ⟨4283786,4522175⟩,
  ⟨4283648,4522044⟩,
  ⟨4283510,4521912⟩,
  ⟨4283372,4521781⟩,
  ⟨4283234,4521650⟩,
  ⟨4283096,4521518⟩,
  ⟨4282958,4521387⟩,
  ⟨4282820,4521256⟩,
  ⟨4282682,4521125⟩,
  ⟨4282545,4520993⟩,
  ⟨4282407,4520862⟩,
  ⟨4282269,4520731⟩,
  ⟨4282131,4520600⟩
]

theorem screenB558500Block03200_03232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03200 screenB558500Boundary03232 screenB558500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3200 screenB558500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03232_03264 : List CellEndpoint := [
  ⟨4281994,4520469⟩,
  ⟨4281856,4520338⟩,
  ⟨4281719,4520207⟩,
  ⟨4281581,4520076⟩,
  ⟨4281444,4519945⟩,
  ⟨4281306,4519815⟩,
  ⟨4281169,4519684⟩,
  ⟨4281031,4519553⟩,
  ⟨4280894,4519422⟩,
  ⟨4280757,4519292⟩,
  ⟨4280619,4519161⟩,
  ⟨4280482,4519030⟩,
  ⟨4280345,4518900⟩,
  ⟨4280208,4518769⟩,
  ⟨4280071,4518639⟩,
  ⟨4279934,4518508⟩,
  ⟨4279797,4518378⟩,
  ⟨4279660,4518248⟩,
  ⟨4279523,4518117⟩,
  ⟨4279386,4517987⟩,
  ⟨4279249,4517857⟩,
  ⟨4279112,4517726⟩,
  ⟨4278975,4517596⟩,
  ⟨4278839,4517466⟩,
  ⟨4278702,4517336⟩,
  ⟨4278565,4517206⟩,
  ⟨4278429,4517076⟩,
  ⟨4278292,4516946⟩,
  ⟨4278155,4516816⟩,
  ⟨4278019,4516686⟩,
  ⟨4277882,4516556⟩,
  ⟨4277746,4516426⟩
]

theorem screenB558500Block03232_03264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03232 screenB558500Boundary03264 screenB558500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3232 screenB558500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03264_03296 : List CellEndpoint := [
  ⟨4277609,4516296⟩,
  ⟨4277473,4516166⟩,
  ⟨4277337,4516037⟩,
  ⟨4277200,4515907⟩,
  ⟨4277064,4515777⟩,
  ⟨4276928,4515648⟩,
  ⟨4276792,4515518⟩,
  ⟨4276656,4515388⟩,
  ⟨4276519,4515259⟩,
  ⟨4276383,4515129⟩,
  ⟨4276247,4515000⟩,
  ⟨4276111,4514870⟩,
  ⟨4275975,4514741⟩,
  ⟨4275839,4514612⟩,
  ⟨4275704,4514482⟩,
  ⟨4275568,4514353⟩,
  ⟨4275432,4514224⟩,
  ⟨4275296,4514094⟩,
  ⟨4275160,4513965⟩,
  ⟨4275025,4513836⟩,
  ⟨4274889,4513707⟩,
  ⟨4274753,4513578⟩,
  ⟨4274618,4513449⟩,
  ⟨4274482,4513320⟩,
  ⟨4274347,4513191⟩,
  ⟨4274211,4513062⟩,
  ⟨4274076,4512933⟩,
  ⟨4273940,4512804⟩,
  ⟨4273805,4512675⟩,
  ⟨4273670,4512547⟩,
  ⟨4273534,4512418⟩,
  ⟨4273399,4512289⟩
]

theorem screenB558500Block03264_03296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03264 screenB558500Boundary03296 screenB558500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3264 screenB558500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03296_03328 : List CellEndpoint := [
  ⟨4273264,4512160⟩,
  ⟨4273129,4512032⟩,
  ⟨4272994,4511903⟩,
  ⟨4272858,4511775⟩,
  ⟨4272723,4511646⟩,
  ⟨4272588,4511518⟩,
  ⟨4272453,4511389⟩,
  ⟨4272318,4511261⟩,
  ⟨4272184,4511132⟩,
  ⟨4272049,4511004⟩,
  ⟨4271914,4510876⟩,
  ⟨4271779,4510747⟩,
  ⟨4271644,4510619⟩,
  ⟨4271509,4510491⟩,
  ⟨4271375,4510363⟩,
  ⟨4271240,4510234⟩,
  ⟨4271105,4510106⟩,
  ⟨4270971,4509978⟩,
  ⟨4270836,4509850⟩,
  ⟨4270702,4509722⟩,
  ⟨4270567,4509594⟩,
  ⟨4270433,4509466⟩,
  ⟨4270298,4509338⟩,
  ⟨4270164,4509211⟩,
  ⟨4270030,4509083⟩,
  ⟨4269895,4508955⟩,
  ⟨4269761,4508827⟩,
  ⟨4269627,4508699⟩,
  ⟨4269493,4508572⟩,
  ⟨4269359,4508444⟩,
  ⟨4269225,4508316⟩,
  ⟨4269090,4508189⟩
]

theorem screenB558500Block03296_03328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03296 screenB558500Boundary03328 screenB558500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3296 screenB558500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03328_03360 : List CellEndpoint := [
  ⟨4268956,4508061⟩,
  ⟨4268822,4507934⟩,
  ⟨4268688,4507806⟩,
  ⟨4268554,4507679⟩,
  ⟨4268421,4507551⟩,
  ⟨4268287,4507424⟩,
  ⟨4268153,4507297⟩,
  ⟨4268019,4507169⟩,
  ⟨4267885,4507042⟩,
  ⟨4267752,4506915⟩,
  ⟨4267618,4506788⟩,
  ⟨4267484,4506660⟩,
  ⟨4267351,4506533⟩,
  ⟨4267217,4506406⟩,
  ⟨4267084,4506279⟩,
  ⟨4266950,4506152⟩,
  ⟨4266817,4506025⟩,
  ⟨4266683,4505898⟩,
  ⟨4266550,4505771⟩,
  ⟨4266416,4505644⟩,
  ⟨4266283,4505517⟩,
  ⟨4266150,4505391⟩,
  ⟨4266017,4505264⟩,
  ⟨4265883,4505137⟩,
  ⟨4265750,4505010⟩,
  ⟨4265617,4504884⟩,
  ⟨4265484,4504757⟩,
  ⟨4265351,4504630⟩,
  ⟨4265218,4504504⟩,
  ⟨4265085,4504377⟩,
  ⟨4264952,4504251⟩,
  ⟨4264819,4504124⟩
]

theorem screenB558500Block03328_03360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03328 screenB558500Boundary03360 screenB558500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3328 screenB558500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03360_03392 : List CellEndpoint := [
  ⟨4264686,4503998⟩,
  ⟨4264553,4503871⟩,
  ⟨4264420,4503745⟩,
  ⟨4264288,4503619⟩,
  ⟨4264155,4503492⟩,
  ⟨4264022,4503366⟩,
  ⟨4263890,4503240⟩,
  ⟨4263757,4503114⟩,
  ⟨4263624,4502988⟩,
  ⟨4263492,4502861⟩,
  ⟨4263359,4502735⟩,
  ⟨4263227,4502609⟩,
  ⟨4263094,4502483⟩,
  ⟨4262962,4502357⟩,
  ⟨4262829,4502231⟩,
  ⟨4262697,4502105⟩,
  ⟨4262565,4501979⟩,
  ⟨4262433,4501854⟩,
  ⟨4262300,4501728⟩,
  ⟨4262168,4501602⟩,
  ⟨4262036,4501476⟩,
  ⟨4261904,4501350⟩,
  ⟨4261772,4501225⟩,
  ⟨4261640,4501099⟩,
  ⟨4261508,4500973⟩,
  ⟨4261376,4500848⟩,
  ⟨4261244,4500722⟩,
  ⟨4261112,4500597⟩,
  ⟨4260980,4500471⟩,
  ⟨4260848,4500346⟩,
  ⟨4260716,4500220⟩,
  ⟨4260584,4500095⟩
]

theorem screenB558500Block03360_03392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03360 screenB558500Boundary03392 screenB558500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3360 screenB558500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03392_03424 : List CellEndpoint := [
  ⟨4260453,4499970⟩,
  ⟨4260321,4499844⟩,
  ⟨4260189,4499719⟩,
  ⟨4260057,4499594⟩,
  ⟨4259926,4499469⟩,
  ⟨4259794,4499343⟩,
  ⟨4259663,4499218⟩,
  ⟨4259531,4499093⟩,
  ⟨4259400,4498968⟩,
  ⟨4259268,4498843⟩,
  ⟨4259137,4498718⟩,
  ⟨4259006,4498593⟩,
  ⟨4258874,4498468⟩,
  ⟨4258743,4498343⟩,
  ⟨4258612,4498218⟩,
  ⟨4258480,4498093⟩,
  ⟨4258349,4497969⟩,
  ⟨4258218,4497844⟩,
  ⟨4258087,4497719⟩,
  ⟨4257956,4497594⟩,
  ⟨4257825,4497470⟩,
  ⟨4257694,4497345⟩,
  ⟨4257563,4497220⟩,
  ⟨4257432,4497096⟩,
  ⟨4257301,4496971⟩,
  ⟨4257170,4496847⟩,
  ⟨4257039,4496722⟩,
  ⟨4256908,4496598⟩,
  ⟨4256778,4496473⟩,
  ⟨4256647,4496349⟩,
  ⟨4256516,4496225⟩,
  ⟨4256385,4496100⟩
]

theorem screenB558500Block03392_03424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03392 screenB558500Boundary03424 screenB558500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3392 screenB558500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03424_03456 : List CellEndpoint := [
  ⟨4256255,4495976⟩,
  ⟨4256124,4495852⟩,
  ⟨4255994,4495728⟩,
  ⟨4255863,4495603⟩,
  ⟨4255733,4495479⟩,
  ⟨4255602,4495355⟩,
  ⟨4255472,4495231⟩,
  ⟨4255341,4495107⟩,
  ⟨4255211,4494983⟩,
  ⟨4255081,4494859⟩,
  ⟨4254950,4494735⟩,
  ⟨4254820,4494611⟩,
  ⟨4254690,4494487⟩,
  ⟨4254560,4494363⟩,
  ⟨4254429,4494240⟩,
  ⟨4254299,4494116⟩,
  ⟨4254169,4493992⟩,
  ⟨4254039,4493868⟩,
  ⟨4253909,4493745⟩,
  ⟨4253779,4493621⟩,
  ⟨4253649,4493497⟩,
  ⟨4253519,4493374⟩,
  ⟨4253389,4493250⟩,
  ⟨4253260,4493127⟩,
  ⟨4253130,4493003⟩,
  ⟨4253000,4492880⟩,
  ⟨4252870,4492756⟩,
  ⟨4252741,4492633⟩,
  ⟨4252611,4492510⟩,
  ⟨4252481,4492386⟩,
  ⟨4252352,4492263⟩,
  ⟨4252222,4492140⟩
]

theorem screenB558500Block03424_03456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03424 screenB558500Boundary03456 screenB558500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3424 screenB558500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03456_03488 : List CellEndpoint := [
  ⟨4252092,4492016⟩,
  ⟨4251963,4491893⟩,
  ⟨4251833,4491770⟩,
  ⟨4251704,4491647⟩,
  ⟨4251575,4491524⟩,
  ⟨4251445,4491401⟩,
  ⟨4251316,4491278⟩,
  ⟨4251187,4491155⟩,
  ⟨4251057,4491032⟩,
  ⟨4250928,4490909⟩,
  ⟨4250799,4490786⟩,
  ⟨4250670,4490663⟩,
  ⟨4250541,4490540⟩,
  ⟨4250411,4490417⟩,
  ⟨4250282,4490295⟩,
  ⟨4250153,4490172⟩,
  ⟨4250024,4490049⟩,
  ⟨4249895,4489926⟩,
  ⟨4249766,4489804⟩,
  ⟨4249638,4489681⟩,
  ⟨4249509,4489559⟩,
  ⟨4249380,4489436⟩,
  ⟨4249251,4489313⟩,
  ⟨4249122,4489191⟩,
  ⟨4248993,4489069⟩,
  ⟨4248865,4488946⟩,
  ⟨4248736,4488824⟩,
  ⟨4248607,4488701⟩,
  ⟨4248479,4488579⟩,
  ⟨4248350,4488457⟩,
  ⟨4248222,4488334⟩,
  ⟨4248093,4488212⟩
]

theorem screenB558500Block03456_03488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03456 screenB558500Boundary03488 screenB558500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3456 screenB558500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03488_03520 : List CellEndpoint := [
  ⟨4247965,4488090⟩,
  ⟨4247836,4487968⟩,
  ⟨4247708,4487846⟩,
  ⟨4247580,4487724⟩,
  ⟨4247451,4487602⟩,
  ⟨4247323,4487480⟩,
  ⟨4247195,4487358⟩,
  ⟨4247066,4487236⟩,
  ⟨4246938,4487114⟩,
  ⟨4246810,4486992⟩,
  ⟨4246682,4486870⟩,
  ⟨4246554,4486748⟩,
  ⟨4246426,4486626⟩,
  ⟨4246298,4486504⟩,
  ⟨4246170,4486383⟩,
  ⟨4246042,4486261⟩,
  ⟨4245914,4486139⟩,
  ⟨4245786,4486018⟩,
  ⟨4245658,4485896⟩,
  ⟨4245530,4485774⟩,
  ⟨4245402,4485653⟩,
  ⟨4245275,4485531⟩,
  ⟨4245147,4485410⟩,
  ⟨4245019,4485288⟩,
  ⟨4244891,4485167⟩,
  ⟨4244764,4485045⟩,
  ⟨4244636,4484924⟩,
  ⟨4244509,4484803⟩,
  ⟨4244381,4484681⟩,
  ⟨4244254,4484560⟩,
  ⟨4244126,4484439⟩,
  ⟨4243999,4484318⟩
]

theorem screenB558500Block03488_03520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03488 screenB558500Boundary03520 screenB558500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3488 screenB558500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03520_03552 : List CellEndpoint := [
  ⟨4243871,4484196⟩,
  ⟨4243744,4484075⟩,
  ⟨4243616,4483954⟩,
  ⟨4243489,4483833⟩,
  ⟨4243362,4483712⟩,
  ⟨4243235,4483591⟩,
  ⟨4243107,4483470⟩,
  ⟨4242980,4483349⟩,
  ⟨4242853,4483228⟩,
  ⟨4242726,4483107⟩,
  ⟨4242599,4482986⟩,
  ⟨4242472,4482865⟩,
  ⟨4242345,4482745⟩,
  ⟨4242218,4482624⟩,
  ⟨4242091,4482503⟩,
  ⟨4241964,4482382⟩,
  ⟨4241837,4482262⟩,
  ⟨4241710,4482141⟩,
  ⟨4241583,4482020⟩,
  ⟨4241456,4481900⟩,
  ⟨4241330,4481779⟩,
  ⟨4241203,4481659⟩,
  ⟨4241076,4481538⟩,
  ⟨4240950,4481418⟩,
  ⟨4240823,4481297⟩,
  ⟨4240696,4481177⟩,
  ⟨4240570,4481057⟩,
  ⟨4240443,4480936⟩,
  ⟨4240317,4480816⟩,
  ⟨4240190,4480696⟩,
  ⟨4240064,4480575⟩,
  ⟨4239937,4480455⟩
]

theorem screenB558500Block03520_03552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03520 screenB558500Boundary03552 screenB558500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3520 screenB558500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03552_03584 : List CellEndpoint := [
  ⟨4239811,4480335⟩,
  ⟨4239685,4480215⟩,
  ⟨4239558,4480095⟩,
  ⟨4239432,4479975⟩,
  ⟨4239306,4479855⟩,
  ⟨4239180,4479735⟩,
  ⟨4239053,4479614⟩,
  ⟨4238927,4479495⟩,
  ⟨4238801,4479375⟩,
  ⟨4238675,4479255⟩,
  ⟨4238549,4479135⟩,
  ⟨4238423,4479015⟩,
  ⟨4238297,4478895⟩,
  ⟨4238171,4478775⟩,
  ⟨4238045,4478656⟩,
  ⟨4237919,4478536⟩,
  ⟨4237793,4478416⟩,
  ⟨4237668,4478296⟩,
  ⟨4237542,4478177⟩,
  ⟨4237416,4478057⟩,
  ⟨4237290,4477938⟩,
  ⟨4237165,4477818⟩,
  ⟨4237039,4477699⟩,
  ⟨4236913,4477579⟩,
  ⟨4236788,4477460⟩,
  ⟨4236662,4477340⟩,
  ⟨4236536,4477221⟩,
  ⟨4236411,4477101⟩,
  ⟨4236285,4476982⟩,
  ⟨4236160,4476863⟩,
  ⟨4236035,4476744⟩,
  ⟨4235909,4476624⟩
]

theorem screenB558500Block03552_03584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03552 screenB558500Boundary03584 screenB558500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3552 screenB558500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03584_03616 : List CellEndpoint := [
  ⟨4235784,4476505⟩,
  ⟨4235659,4476386⟩,
  ⟨4235533,4476267⟩,
  ⟨4235408,4476148⟩,
  ⟨4235283,4476029⟩,
  ⟨4235158,4475910⟩,
  ⟨4235032,4475791⟩,
  ⟨4234907,4475672⟩,
  ⟨4234782,4475553⟩,
  ⟨4234657,4475434⟩,
  ⟨4234532,4475315⟩,
  ⟨4234407,4475196⟩,
  ⟨4234282,4475077⟩,
  ⟨4234157,4474958⟩,
  ⟨4234032,4474839⟩,
  ⟨4233907,4474721⟩,
  ⟨4233782,4474602⟩,
  ⟨4233658,4474483⟩,
  ⟨4233533,4474365⟩,
  ⟨4233408,4474246⟩,
  ⟨4233283,4474127⟩,
  ⟨4233159,4474009⟩,
  ⟨4233034,4473890⟩,
  ⟨4232909,4473772⟩,
  ⟨4232785,4473653⟩,
  ⟨4232660,4473535⟩,
  ⟨4232536,4473416⟩,
  ⟨4232411,4473298⟩,
  ⟨4232287,4473180⟩,
  ⟨4232162,4473061⟩,
  ⟨4232038,4472943⟩,
  ⟨4231913,4472825⟩
]

theorem screenB558500Block03584_03616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03584 screenB558500Boundary03616 screenB558500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3584 screenB558500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03616_03648 : List CellEndpoint := [
  ⟨4231789,4472706⟩,
  ⟨4231665,4472588⟩,
  ⟨4231540,4472470⟩,
  ⟨4231416,4472352⟩,
  ⟨4231292,4472234⟩,
  ⟨4231168,4472116⟩,
  ⟨4231043,4471998⟩,
  ⟨4230919,4471879⟩,
  ⟨4230795,4471761⟩,
  ⟨4230671,4471644⟩,
  ⟨4230547,4471526⟩,
  ⟨4230423,4471408⟩,
  ⟨4230299,4471290⟩,
  ⟨4230175,4471172⟩,
  ⟨4230051,4471054⟩,
  ⟨4229927,4470936⟩,
  ⟨4229804,4470818⟩,
  ⟨4229680,4470701⟩,
  ⟨4229556,4470583⟩,
  ⟨4229432,4470465⟩,
  ⟨4229308,4470348⟩,
  ⟨4229185,4470230⟩,
  ⟨4229061,4470112⟩,
  ⟨4228937,4469995⟩,
  ⟨4228814,4469877⟩,
  ⟨4228690,4469760⟩,
  ⟨4228567,4469642⟩,
  ⟨4228443,4469525⟩,
  ⟨4228320,4469408⟩,
  ⟨4228196,4469290⟩,
  ⟨4228073,4469173⟩,
  ⟨4227949,4469055⟩
]

theorem screenB558500Block03616_03648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03616 screenB558500Boundary03648 screenB558500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3616 screenB558500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03648_03680 : List CellEndpoint := [
  ⟨4227826,4468938⟩,
  ⟨4227703,4468821⟩,
  ⟨4227579,4468704⟩,
  ⟨4227456,4468586⟩,
  ⟨4227333,4468469⟩,
  ⟨4227210,4468352⟩,
  ⟨4227086,4468235⟩,
  ⟨4226963,4468118⟩,
  ⟨4226840,4468001⟩,
  ⟨4226717,4467884⟩,
  ⟨4226594,4467767⟩,
  ⟨4226471,4467650⟩,
  ⟨4226348,4467533⟩,
  ⟨4226225,4467416⟩,
  ⟨4226102,4467299⟩,
  ⟨4225979,4467182⟩,
  ⟨4225856,4467065⟩,
  ⟨4225733,4466949⟩,
  ⟨4225610,4466832⟩,
  ⟨4225488,4466715⟩,
  ⟨4225365,4466598⟩,
  ⟨4225242,4466482⟩,
  ⟨4225119,4466365⟩,
  ⟨4224997,4466248⟩,
  ⟨4224874,4466132⟩,
  ⟨4224752,4466015⟩,
  ⟨4224629,4465899⟩,
  ⟨4224506,4465782⟩,
  ⟨4224384,4465666⟩,
  ⟨4224261,4465549⟩,
  ⟨4224139,4465433⟩,
  ⟨4224016,4465316⟩
]

theorem screenB558500Block03648_03680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03648 screenB558500Boundary03680 screenB558500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3648 screenB558500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03680_03712 : List CellEndpoint := [
  ⟨4223894,4465200⟩,
  ⟨4223772,4465084⟩,
  ⟨4223649,4464967⟩,
  ⟨4223527,4464851⟩,
  ⟨4223405,4464735⟩,
  ⟨4223283,4464619⟩,
  ⟨4223160,4464502⟩,
  ⟨4223038,4464386⟩,
  ⟨4222916,4464270⟩,
  ⟨4222794,4464154⟩,
  ⟨4222672,4464038⟩,
  ⟨4222550,4463922⟩,
  ⟨4222428,4463806⟩,
  ⟨4222306,4463690⟩,
  ⟨4222184,4463574⟩,
  ⟨4222062,4463458⟩,
  ⟨4221940,4463342⟩,
  ⟨4221818,4463226⟩,
  ⟨4221696,4463110⟩,
  ⟨4221574,4462994⟩,
  ⟨4221452,4462879⟩,
  ⟨4221331,4462763⟩,
  ⟨4221209,4462647⟩,
  ⟨4221087,4462531⟩,
  ⟨4220965,4462416⟩,
  ⟨4220844,4462300⟩,
  ⟨4220722,4462184⟩,
  ⟨4220601,4462069⟩,
  ⟨4220479,4461953⟩,
  ⟨4220357,4461838⟩,
  ⟨4220236,4461722⟩,
  ⟨4220114,4461607⟩
]

theorem screenB558500Block03680_03712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03680 screenB558500Boundary03712 screenB558500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3680 screenB558500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03712_03744 : List CellEndpoint := [
  ⟨4219993,4461491⟩,
  ⟨4219872,4461376⟩,
  ⟨4219750,4461260⟩,
  ⟨4219629,4461145⟩,
  ⟨4219508,4461030⟩,
  ⟨4219386,4460914⟩,
  ⟨4219265,4460799⟩,
  ⟨4219144,4460684⟩,
  ⟨4219022,4460569⟩,
  ⟨4218901,4460453⟩,
  ⟨4218780,4460338⟩,
  ⟨4218659,4460223⟩,
  ⟨4218538,4460108⟩,
  ⟨4218417,4459993⟩,
  ⟨4218296,4459878⟩,
  ⟨4218175,4459763⟩,
  ⟨4218054,4459648⟩,
  ⟨4217933,4459533⟩,
  ⟨4217812,4459418⟩,
  ⟨4217691,4459303⟩,
  ⟨4217570,4459188⟩,
  ⟨4217449,4459073⟩,
  ⟨4217329,4458958⟩,
  ⟨4217208,4458844⟩,
  ⟨4217087,4458729⟩,
  ⟨4216966,4458614⟩,
  ⟨4216846,4458499⟩,
  ⟨4216725,4458385⟩,
  ⟨4216604,4458270⟩,
  ⟨4216484,4458155⟩,
  ⟨4216363,4458041⟩,
  ⟨4216243,4457926⟩
]

theorem screenB558500Block03712_03744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03712 screenB558500Boundary03744 screenB558500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3712 screenB558500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03744_03776 : List CellEndpoint := [
  ⟨4216122,4457812⟩,
  ⟨4216002,4457697⟩,
  ⟨4215881,4457583⟩,
  ⟨4215761,4457468⟩,
  ⟨4215640,4457354⟩,
  ⟨4215520,4457239⟩,
  ⟨4215400,4457125⟩,
  ⟨4215279,4457011⟩,
  ⟨4215159,4456896⟩,
  ⟨4215039,4456782⟩,
  ⟨4214919,4456668⟩,
  ⟨4214798,4456553⟩,
  ⟨4214678,4456439⟩,
  ⟨4214558,4456325⟩,
  ⟨4214438,4456211⟩,
  ⟨4214318,4456097⟩,
  ⟨4214198,4455983⟩,
  ⟨4214078,4455869⟩,
  ⟨4213958,4455754⟩,
  ⟨4213838,4455640⟩,
  ⟨4213718,4455526⟩,
  ⟨4213598,4455412⟩,
  ⟨4213478,4455299⟩,
  ⟨4213358,4455185⟩,
  ⟨4213239,4455071⟩,
  ⟨4213119,4454957⟩,
  ⟨4212999,4454843⟩,
  ⟨4212879,4454729⟩,
  ⟨4212760,4454615⟩,
  ⟨4212640,4454502⟩,
  ⟨4212520,4454388⟩,
  ⟨4212401,4454274⟩
]

theorem screenB558500Block03744_03776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03744 screenB558500Boundary03776 screenB558500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3744 screenB558500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03776_03808 : List CellEndpoint := [
  ⟨4212281,4454161⟩,
  ⟨4212161,4454047⟩,
  ⟨4212042,4453933⟩,
  ⟨4211922,4453820⟩,
  ⟨4211803,4453706⟩,
  ⟨4211684,4453593⟩,
  ⟨4211564,4453479⟩,
  ⟨4211445,4453366⟩,
  ⟨4211325,4453252⟩,
  ⟨4211206,4453139⟩,
  ⟨4211087,4453025⟩,
  ⟨4210967,4452912⟩,
  ⟨4210848,4452799⟩,
  ⟨4210729,4452685⟩,
  ⟨4210610,4452572⟩,
  ⟨4210491,4452459⟩,
  ⟨4210371,4452346⟩,
  ⟨4210252,4452232⟩,
  ⟨4210133,4452119⟩,
  ⟨4210014,4452006⟩,
  ⟨4209895,4451893⟩,
  ⟨4209776,4451780⟩,
  ⟨4209657,4451667⟩,
  ⟨4209538,4451554⟩,
  ⟨4209419,4451441⟩,
  ⟨4209301,4451328⟩,
  ⟨4209182,4451215⟩,
  ⟨4209063,4451102⟩,
  ⟨4208944,4450989⟩,
  ⟨4208825,4450876⟩,
  ⟨4208707,4450763⟩,
  ⟨4208588,4450650⟩
]

theorem screenB558500Block03776_03808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03776 screenB558500Boundary03808 screenB558500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3776 screenB558500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03808_03840 : List CellEndpoint := [
  ⟨4208469,4450538⟩,
  ⟨4208351,4450425⟩,
  ⟨4208232,4450312⟩,
  ⟨4208113,4450199⟩,
  ⟨4207995,4450087⟩,
  ⟨4207876,4449974⟩,
  ⟨4207758,4449861⟩,
  ⟨4207639,4449749⟩,
  ⟨4207521,4449636⟩,
  ⟨4207402,4449524⟩,
  ⟨4207284,4449411⟩,
  ⟨4207166,4449299⟩,
  ⟨4207047,4449186⟩,
  ⟨4206929,4449074⟩,
  ⟨4206811,4448961⟩,
  ⟨4206692,4448849⟩,
  ⟨4206574,4448737⟩,
  ⟨4206456,4448624⟩,
  ⟨4206338,4448512⟩,
  ⟨4206220,4448400⟩,
  ⟨4206101,4448287⟩,
  ⟨4205983,4448175⟩,
  ⟨4205865,4448063⟩,
  ⟨4205747,4447951⟩,
  ⟨4205629,4447839⟩,
  ⟨4205511,4447726⟩,
  ⟨4205393,4447614⟩,
  ⟨4205275,4447502⟩,
  ⟨4205157,4447390⟩,
  ⟨4205040,4447278⟩,
  ⟨4204922,4447166⟩,
  ⟨4204804,4447054⟩
]

theorem screenB558500Block03808_03840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03808 screenB558500Boundary03840 screenB558500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3808 screenB558500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03840_03872 : List CellEndpoint := [
  ⟨4204686,4446942⟩,
  ⟨4204568,4446830⟩,
  ⟨4204451,4446718⟩,
  ⟨4204333,4446607⟩,
  ⟨4204215,4446495⟩,
  ⟨4204098,4446383⟩,
  ⟨4203980,4446271⟩,
  ⟨4203862,4446159⟩,
  ⟨4203745,4446048⟩,
  ⟨4203627,4445936⟩,
  ⟨4203510,4445824⟩,
  ⟨4203392,4445713⟩,
  ⟨4203275,4445601⟩,
  ⟨4203157,4445489⟩,
  ⟨4203040,4445378⟩,
  ⟨4202923,4445266⟩,
  ⟨4202805,4445155⟩,
  ⟨4202688,4445043⟩,
  ⟨4202571,4444932⟩,
  ⟨4202453,4444820⟩,
  ⟨4202336,4444709⟩,
  ⟨4202219,4444598⟩,
  ⟨4202102,4444486⟩,
  ⟨4201985,4444375⟩,
  ⟨4201867,4444264⟩,
  ⟨4201750,4444152⟩,
  ⟨4201633,4444041⟩,
  ⟨4201516,4443930⟩,
  ⟨4201399,4443819⟩,
  ⟨4201282,4443708⟩,
  ⟨4201165,4443596⟩,
  ⟨4201048,4443485⟩
]

theorem screenB558500Block03840_03872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03840 screenB558500Boundary03872 screenB558500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3840 screenB558500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03872_03904 : List CellEndpoint := [
  ⟨4200931,4443374⟩,
  ⟨4200814,4443263⟩,
  ⟨4200698,4443152⟩,
  ⟨4200581,4443041⟩,
  ⟨4200464,4442930⟩,
  ⟨4200347,4442819⟩,
  ⟨4200230,4442708⟩,
  ⟨4200114,4442597⟩,
  ⟨4199997,4442486⟩,
  ⟨4199880,4442375⟩,
  ⟨4199764,4442265⟩,
  ⟨4199647,4442154⟩,
  ⟨4199531,4442043⟩,
  ⟨4199414,4441932⟩,
  ⟨4199297,4441822⟩,
  ⟨4199181,4441711⟩,
  ⟨4199064,4441600⟩,
  ⟨4198948,4441490⟩,
  ⟨4198832,4441379⟩,
  ⟨4198715,4441268⟩,
  ⟨4198599,4441158⟩,
  ⟨4198482,4441047⟩,
  ⟨4198366,4440937⟩,
  ⟨4198250,4440826⟩,
  ⟨4198134,4440716⟩,
  ⟨4198017,4440605⟩,
  ⟨4197901,4440495⟩,
  ⟨4197785,4440384⟩,
  ⟨4197669,4440274⟩,
  ⟨4197553,4440164⟩,
  ⟨4197437,4440053⟩,
  ⟨4197321,4439943⟩
]

theorem screenB558500Block03872_03904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03872 screenB558500Boundary03904 screenB558500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3872 screenB558500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03904_03936 : List CellEndpoint := [
  ⟨4197204,4439833⟩,
  ⟨4197088,4439723⟩,
  ⟨4196972,4439612⟩,
  ⟨4196856,4439502⟩,
  ⟨4196741,4439392⟩,
  ⟨4196625,4439282⟩,
  ⟨4196509,4439172⟩,
  ⟨4196393,4439062⟩,
  ⟨4196277,4438952⟩,
  ⟨4196161,4438842⟩,
  ⟨4196045,4438732⟩,
  ⟨4195930,4438622⟩,
  ⟨4195814,4438512⟩,
  ⟨4195698,4438402⟩,
  ⟨4195583,4438292⟩,
  ⟨4195467,4438182⟩,
  ⟨4195351,4438072⟩,
  ⟨4195236,4437962⟩,
  ⟨4195120,4437852⟩,
  ⟨4195005,4437743⟩,
  ⟨4194889,4437633⟩,
  ⟨4194774,4437523⟩,
  ⟨4194658,4437413⟩,
  ⟨4194543,4437304⟩,
  ⟨4194427,4437194⟩,
  ⟨4194312,4437084⟩,
  ⟨4194197,4436975⟩,
  ⟨4194081,4436865⟩,
  ⟨4193966,4436756⟩,
  ⟨4193851,4436646⟩,
  ⟨4193735,4436537⟩,
  ⟨4193620,4436427⟩
]

theorem screenB558500Block03904_03936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03904 screenB558500Boundary03936 screenB558500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3904 screenB558500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03936_03968 : List CellEndpoint := [
  ⟨4193505,4436318⟩,
  ⟨4193390,4436208⟩,
  ⟨4193275,4436099⟩,
  ⟨4193160,4435990⟩,
  ⟨4193045,4435880⟩,
  ⟨4192929,4435771⟩,
  ⟨4192814,4435662⟩,
  ⟨4192699,4435552⟩,
  ⟨4192584,4435443⟩,
  ⟨4192469,4435334⟩,
  ⟨4192355,4435225⟩,
  ⟨4192240,4435116⟩,
  ⟨4192125,4435006⟩,
  ⟨4192010,4434897⟩,
  ⟨4191895,4434788⟩,
  ⟨4191780,4434679⟩,
  ⟨4191665,4434570⟩,
  ⟨4191551,4434461⟩,
  ⟨4191436,4434352⟩,
  ⟨4191321,4434243⟩,
  ⟨4191207,4434134⟩,
  ⟨4191092,4434025⟩,
  ⟨4190977,4433916⟩,
  ⟨4190863,4433807⟩,
  ⟨4190748,4433699⟩,
  ⟨4190634,4433590⟩,
  ⟨4190519,4433481⟩,
  ⟨4190405,4433372⟩,
  ⟨4190290,4433263⟩,
  ⟨4190176,4433155⟩,
  ⟨4190061,4433046⟩,
  ⟨4189947,4432937⟩
]

theorem screenB558500Block03936_03968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03936 screenB558500Boundary03968 screenB558500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3936 screenB558500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03968_04000 : List CellEndpoint := [
  ⟨4189833,4432829⟩,
  ⟨4189718,4432720⟩,
  ⟨4189604,4432611⟩,
  ⟨4189490,4432503⟩,
  ⟨4189375,4432394⟩,
  ⟨4189261,4432286⟩,
  ⟨4189147,4432177⟩,
  ⟨4189033,4432069⟩,
  ⟨4188919,4431960⟩,
  ⟨4188805,4431852⟩,
  ⟨4188690,4431744⟩,
  ⟨4188576,4431635⟩,
  ⟨4188462,4431527⟩,
  ⟨4188348,4431419⟩,
  ⟨4188234,4431310⟩,
  ⟨4188120,4431202⟩,
  ⟨4188006,4431094⟩,
  ⟨4187892,4430986⟩,
  ⟨4187779,4430877⟩,
  ⟨4187665,4430769⟩,
  ⟨4187551,4430661⟩,
  ⟨4187437,4430553⟩,
  ⟨4187323,4430445⟩,
  ⟨4187209,4430337⟩,
  ⟨4187096,4430229⟩,
  ⟨4186982,4430121⟩,
  ⟨4186868,4430013⟩,
  ⟨4186755,4429905⟩,
  ⟨4186641,4429797⟩,
  ⟨4186527,4429689⟩,
  ⟨4186414,4429581⟩,
  ⟨4186300,4429473⟩
]

theorem screenB558500Block03968_04000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03968 screenB558500Boundary04000 screenB558500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3968 screenB558500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04000_04032 : List CellEndpoint := [
  ⟨4186187,4429365⟩,
  ⟨4186073,4429257⟩,
  ⟨4185960,4429150⟩,
  ⟨4185846,4429042⟩,
  ⟨4185733,4428934⟩,
  ⟨4185619,4428826⟩,
  ⟨4185506,4428719⟩,
  ⟨4185393,4428611⟩,
  ⟨4185279,4428503⟩,
  ⟨4185166,4428396⟩,
  ⟨4185053,4428288⟩,
  ⟨4184940,4428180⟩,
  ⟨4184826,4428073⟩,
  ⟨4184713,4427965⟩,
  ⟨4184600,4427858⟩,
  ⟨4184487,4427750⟩,
  ⟨4184374,4427643⟩,
  ⟨4184261,4427535⟩,
  ⟨4184148,4427428⟩,
  ⟨4184034,4427321⟩,
  ⟨4183921,4427213⟩,
  ⟨4183808,4427106⟩,
  ⟨4183695,4426999⟩,
  ⟨4183583,4426891⟩,
  ⟨4183470,4426784⟩,
  ⟨4183357,4426677⟩,
  ⟨4183244,4426570⟩,
  ⟨4183131,4426462⟩,
  ⟨4183018,4426355⟩,
  ⟨4182905,4426248⟩,
  ⟨4182793,4426141⟩,
  ⟨4182680,4426034⟩
]

theorem screenB558500Block04000_04032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04000 screenB558500Boundary04032 screenB558500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4000 screenB558500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04032_04064 : List CellEndpoint := [
  ⟨4182567,4425927⟩,
  ⟨4182454,4425820⟩,
  ⟨4182342,4425713⟩,
  ⟨4182229,4425606⟩,
  ⟨4182116,4425499⟩,
  ⟨4182004,4425392⟩,
  ⟨4181891,4425285⟩,
  ⟨4181779,4425178⟩,
  ⟨4181666,4425071⟩,
  ⟨4181554,4424964⟩,
  ⟨4181441,4424857⟩,
  ⟨4181329,4424751⟩,
  ⟨4181216,4424644⟩,
  ⟨4181104,4424537⟩,
  ⟨4180992,4424430⟩,
  ⟨4180879,4424324⟩,
  ⟨4180767,4424217⟩,
  ⟨4180655,4424110⟩,
  ⟨4180542,4424004⟩,
  ⟨4180430,4423897⟩,
  ⟨4180318,4423790⟩,
  ⟨4180206,4423684⟩,
  ⟨4180094,4423577⟩,
  ⟨4179981,4423471⟩,
  ⟨4179869,4423364⟩,
  ⟨4179757,4423258⟩,
  ⟨4179645,4423151⟩,
  ⟨4179533,4423045⟩,
  ⟨4179421,4422938⟩,
  ⟨4179309,4422832⟩,
  ⟨4179197,4422726⟩,
  ⟨4179085,4422619⟩
]

theorem screenB558500Block04032_04064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04032 screenB558500Boundary04064 screenB558500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4032 screenB558500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04064_04096 : List CellEndpoint := [
  ⟨4178973,4422513⟩,
  ⟨4178861,4422407⟩,
  ⟨4178749,4422301⟩,
  ⟨4178638,4422194⟩,
  ⟨4178526,4422088⟩,
  ⟨4178414,4421982⟩,
  ⟨4178302,4421876⟩,
  ⟨4178190,4421770⟩,
  ⟨4178079,4421664⟩,
  ⟨4177967,4421557⟩,
  ⟨4177855,4421451⟩,
  ⟨4177744,4421345⟩,
  ⟨4177632,4421239⟩,
  ⟨4177521,4421133⟩,
  ⟨4177409,4421027⟩,
  ⟨4177297,4420921⟩,
  ⟨4177186,4420815⟩,
  ⟨4177074,4420710⟩,
  ⟨4176963,4420604⟩,
  ⟨4176851,4420498⟩,
  ⟨4176740,4420392⟩,
  ⟨4176629,4420286⟩,
  ⟨4176517,4420180⟩,
  ⟨4176406,4420075⟩,
  ⟨4176295,4419969⟩,
  ⟨4176183,4419863⟩,
  ⟨4176072,4419758⟩,
  ⟨4175961,4419652⟩,
  ⟨4175849,4419546⟩,
  ⟨4175738,4419441⟩,
  ⟨4175627,4419335⟩,
  ⟨4175516,4419229⟩
]

theorem screenB558500Block04064_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04064 screenB558500Boundary04096 screenB558500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4064 screenB558500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03072_03136 : List CellEndpoint := screenB558500Rows03072_03104++screenB558500Rows03104_03136
theorem screenB558500Block03072_03136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary03136 screenB558500Rows03072_03136 :=
  screenB558500Block03072_03104.append screenB558500Block03104_03136

def screenB558500Rows03136_03200 : List CellEndpoint := screenB558500Rows03136_03168++screenB558500Rows03168_03200
theorem screenB558500Block03136_03200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03136 screenB558500Boundary03200 screenB558500Rows03136_03200 :=
  screenB558500Block03136_03168.append screenB558500Block03168_03200

def screenB558500Rows03072_03200 : List CellEndpoint := screenB558500Rows03072_03136++screenB558500Rows03136_03200
theorem screenB558500Block03072_03200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary03200 screenB558500Rows03072_03200 :=
  screenB558500Block03072_03136.append screenB558500Block03136_03200

def screenB558500Rows03200_03264 : List CellEndpoint := screenB558500Rows03200_03232++screenB558500Rows03232_03264
theorem screenB558500Block03200_03264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03200 screenB558500Boundary03264 screenB558500Rows03200_03264 :=
  screenB558500Block03200_03232.append screenB558500Block03232_03264

def screenB558500Rows03264_03328 : List CellEndpoint := screenB558500Rows03264_03296++screenB558500Rows03296_03328
theorem screenB558500Block03264_03328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03264 screenB558500Boundary03328 screenB558500Rows03264_03328 :=
  screenB558500Block03264_03296.append screenB558500Block03296_03328

def screenB558500Rows03200_03328 : List CellEndpoint := screenB558500Rows03200_03264++screenB558500Rows03264_03328
theorem screenB558500Block03200_03328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03200 screenB558500Boundary03328 screenB558500Rows03200_03328 :=
  screenB558500Block03200_03264.append screenB558500Block03264_03328

def screenB558500Rows03072_03328 : List CellEndpoint := screenB558500Rows03072_03200++screenB558500Rows03200_03328
theorem screenB558500Block03072_03328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary03328 screenB558500Rows03072_03328 :=
  screenB558500Block03072_03200.append screenB558500Block03200_03328

def screenB558500Rows03328_03392 : List CellEndpoint := screenB558500Rows03328_03360++screenB558500Rows03360_03392
theorem screenB558500Block03328_03392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03328 screenB558500Boundary03392 screenB558500Rows03328_03392 :=
  screenB558500Block03328_03360.append screenB558500Block03360_03392

def screenB558500Rows03392_03456 : List CellEndpoint := screenB558500Rows03392_03424++screenB558500Rows03424_03456
theorem screenB558500Block03392_03456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03392 screenB558500Boundary03456 screenB558500Rows03392_03456 :=
  screenB558500Block03392_03424.append screenB558500Block03424_03456

def screenB558500Rows03328_03456 : List CellEndpoint := screenB558500Rows03328_03392++screenB558500Rows03392_03456
theorem screenB558500Block03328_03456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03328 screenB558500Boundary03456 screenB558500Rows03328_03456 :=
  screenB558500Block03328_03392.append screenB558500Block03392_03456

def screenB558500Rows03456_03520 : List CellEndpoint := screenB558500Rows03456_03488++screenB558500Rows03488_03520
theorem screenB558500Block03456_03520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03456 screenB558500Boundary03520 screenB558500Rows03456_03520 :=
  screenB558500Block03456_03488.append screenB558500Block03488_03520

def screenB558500Rows03520_03584 : List CellEndpoint := screenB558500Rows03520_03552++screenB558500Rows03552_03584
theorem screenB558500Block03520_03584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03520 screenB558500Boundary03584 screenB558500Rows03520_03584 :=
  screenB558500Block03520_03552.append screenB558500Block03552_03584

def screenB558500Rows03456_03584 : List CellEndpoint := screenB558500Rows03456_03520++screenB558500Rows03520_03584
theorem screenB558500Block03456_03584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03456 screenB558500Boundary03584 screenB558500Rows03456_03584 :=
  screenB558500Block03456_03520.append screenB558500Block03520_03584

def screenB558500Rows03328_03584 : List CellEndpoint := screenB558500Rows03328_03456++screenB558500Rows03456_03584
theorem screenB558500Block03328_03584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03328 screenB558500Boundary03584 screenB558500Rows03328_03584 :=
  screenB558500Block03328_03456.append screenB558500Block03456_03584

def screenB558500Rows03072_03584 : List CellEndpoint := screenB558500Rows03072_03328++screenB558500Rows03328_03584
theorem screenB558500Block03072_03584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary03584 screenB558500Rows03072_03584 :=
  screenB558500Block03072_03328.append screenB558500Block03328_03584

def screenB558500Rows03584_03648 : List CellEndpoint := screenB558500Rows03584_03616++screenB558500Rows03616_03648
theorem screenB558500Block03584_03648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03584 screenB558500Boundary03648 screenB558500Rows03584_03648 :=
  screenB558500Block03584_03616.append screenB558500Block03616_03648

def screenB558500Rows03648_03712 : List CellEndpoint := screenB558500Rows03648_03680++screenB558500Rows03680_03712
theorem screenB558500Block03648_03712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03648 screenB558500Boundary03712 screenB558500Rows03648_03712 :=
  screenB558500Block03648_03680.append screenB558500Block03680_03712

def screenB558500Rows03584_03712 : List CellEndpoint := screenB558500Rows03584_03648++screenB558500Rows03648_03712
theorem screenB558500Block03584_03712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03584 screenB558500Boundary03712 screenB558500Rows03584_03712 :=
  screenB558500Block03584_03648.append screenB558500Block03648_03712

def screenB558500Rows03712_03776 : List CellEndpoint := screenB558500Rows03712_03744++screenB558500Rows03744_03776
theorem screenB558500Block03712_03776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03712 screenB558500Boundary03776 screenB558500Rows03712_03776 :=
  screenB558500Block03712_03744.append screenB558500Block03744_03776

def screenB558500Rows03776_03840 : List CellEndpoint := screenB558500Rows03776_03808++screenB558500Rows03808_03840
theorem screenB558500Block03776_03840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03776 screenB558500Boundary03840 screenB558500Rows03776_03840 :=
  screenB558500Block03776_03808.append screenB558500Block03808_03840

def screenB558500Rows03712_03840 : List CellEndpoint := screenB558500Rows03712_03776++screenB558500Rows03776_03840
theorem screenB558500Block03712_03840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03712 screenB558500Boundary03840 screenB558500Rows03712_03840 :=
  screenB558500Block03712_03776.append screenB558500Block03776_03840

def screenB558500Rows03584_03840 : List CellEndpoint := screenB558500Rows03584_03712++screenB558500Rows03712_03840
theorem screenB558500Block03584_03840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03584 screenB558500Boundary03840 screenB558500Rows03584_03840 :=
  screenB558500Block03584_03712.append screenB558500Block03712_03840

def screenB558500Rows03840_03904 : List CellEndpoint := screenB558500Rows03840_03872++screenB558500Rows03872_03904
theorem screenB558500Block03840_03904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03840 screenB558500Boundary03904 screenB558500Rows03840_03904 :=
  screenB558500Block03840_03872.append screenB558500Block03872_03904

def screenB558500Rows03904_03968 : List CellEndpoint := screenB558500Rows03904_03936++screenB558500Rows03936_03968
theorem screenB558500Block03904_03968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03904 screenB558500Boundary03968 screenB558500Rows03904_03968 :=
  screenB558500Block03904_03936.append screenB558500Block03936_03968

def screenB558500Rows03840_03968 : List CellEndpoint := screenB558500Rows03840_03904++screenB558500Rows03904_03968
theorem screenB558500Block03840_03968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03840 screenB558500Boundary03968 screenB558500Rows03840_03968 :=
  screenB558500Block03840_03904.append screenB558500Block03904_03968

def screenB558500Rows03968_04032 : List CellEndpoint := screenB558500Rows03968_04000++screenB558500Rows04000_04032
theorem screenB558500Block03968_04032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03968 screenB558500Boundary04032 screenB558500Rows03968_04032 :=
  screenB558500Block03968_04000.append screenB558500Block04000_04032

def screenB558500Rows04032_04096 : List CellEndpoint := screenB558500Rows04032_04064++screenB558500Rows04064_04096
theorem screenB558500Block04032_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04032 screenB558500Boundary04096 screenB558500Rows04032_04096 :=
  screenB558500Block04032_04064.append screenB558500Block04064_04096

def screenB558500Rows03968_04096 : List CellEndpoint := screenB558500Rows03968_04032++screenB558500Rows04032_04096
theorem screenB558500Block03968_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03968 screenB558500Boundary04096 screenB558500Rows03968_04096 :=
  screenB558500Block03968_04032.append screenB558500Block04032_04096

def screenB558500Rows03840_04096 : List CellEndpoint := screenB558500Rows03840_03968++screenB558500Rows03968_04096
theorem screenB558500Block03840_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03840 screenB558500Boundary04096 screenB558500Rows03840_04096 :=
  screenB558500Block03840_03968.append screenB558500Block03968_04096

def screenB558500Rows03584_04096 : List CellEndpoint := screenB558500Rows03584_03840++screenB558500Rows03840_04096
theorem screenB558500Block03584_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03584 screenB558500Boundary04096 screenB558500Rows03584_04096 :=
  screenB558500Block03584_03840.append screenB558500Block03840_04096

def screenB558500Rows03072_04096 : List CellEndpoint := screenB558500Rows03072_03584++screenB558500Rows03584_04096
theorem screenB558500Block03072_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03072 screenB558500Boundary04096 screenB558500Rows03072_04096 :=
  screenB558500Block03072_03584.append screenB558500Block03584_04096

end V8.RealModel.ScreenGrid
