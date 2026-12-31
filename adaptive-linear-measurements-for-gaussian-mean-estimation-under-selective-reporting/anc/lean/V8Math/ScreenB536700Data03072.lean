import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows03072_03104 : List CellEndpoint := [
  ⟨4295617,4533441⟩,
  ⟨4295473,4533304⟩,
  ⟨4295329,4533166⟩,
  ⟨4295184,4533029⟩,
  ⟨4295040,4532892⟩,
  ⟨4294896,4532754⟩,
  ⟨4294752,4532617⟩,
  ⟨4294608,4532480⟩,
  ⟨4294464,4532343⟩,
  ⟨4294320,4532206⟩,
  ⟨4294176,4532069⟩,
  ⟨4294032,4531932⟩,
  ⟨4293888,4531795⟩,
  ⟨4293744,4531658⟩,
  ⟨4293600,4531521⟩,
  ⟨4293457,4531384⟩,
  ⟨4293313,4531247⟩,
  ⟨4293169,4531110⟩,
  ⟨4293026,4530974⟩,
  ⟨4292882,4530837⟩,
  ⟨4292738,4530700⟩,
  ⟨4292595,4530564⟩,
  ⟨4292451,4530427⟩,
  ⟨4292308,4530291⟩,
  ⟨4292165,4530154⟩,
  ⟨4292021,4530018⟩,
  ⟨4291878,4529881⟩,
  ⟨4291735,4529745⟩,
  ⟨4291592,4529608⟩,
  ⟨4291448,4529472⟩,
  ⟨4291305,4529336⟩,
  ⟨4291162,4529200⟩
]

theorem screenB536700Block03072_03104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary03104 screenB536700Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3072 screenB536700Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03104_03136 : List CellEndpoint := [
  ⟨4291019,4529063⟩,
  ⟨4290876,4528927⟩,
  ⟨4290733,4528791⟩,
  ⟨4290590,4528655⟩,
  ⟨4290447,4528519⟩,
  ⟨4290305,4528383⟩,
  ⟨4290162,4528247⟩,
  ⟨4290019,4528111⟩,
  ⟨4289876,4527975⟩,
  ⟨4289734,4527840⟩,
  ⟨4289591,4527704⟩,
  ⟨4289449,4527568⟩,
  ⟨4289306,4527432⟩,
  ⟨4289163,4527297⟩,
  ⟨4289021,4527161⟩,
  ⟨4288879,4527026⟩,
  ⟨4288736,4526890⟩,
  ⟨4288594,4526755⟩,
  ⟨4288452,4526619⟩,
  ⟨4288309,4526484⟩,
  ⟨4288167,4526348⟩,
  ⟨4288025,4526213⟩,
  ⟨4287883,4526078⟩,
  ⟨4287741,4525942⟩,
  ⟨4287599,4525807⟩,
  ⟨4287457,4525672⟩,
  ⟨4287315,4525537⟩,
  ⟨4287173,4525402⟩,
  ⟨4287031,4525267⟩,
  ⟨4286889,4525132⟩,
  ⟨4286747,4524997⟩,
  ⟨4286606,4524862⟩
]

theorem screenB536700Block03104_03136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03104 screenB536700Boundary03136 screenB536700Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3104 screenB536700Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03136_03168 : List CellEndpoint := [
  ⟨4286464,4524727⟩,
  ⟨4286322,4524592⟩,
  ⟨4286181,4524457⟩,
  ⟨4286039,4524322⟩,
  ⟨4285897,4524188⟩,
  ⟨4285756,4524053⟩,
  ⟨4285614,4523918⟩,
  ⟨4285473,4523784⟩,
  ⟨4285332,4523649⟩,
  ⟨4285190,4523514⟩,
  ⟨4285049,4523380⟩,
  ⟨4284908,4523245⟩,
  ⟨4284766,4523111⟩,
  ⟨4284625,4522977⟩,
  ⟨4284484,4522842⟩,
  ⟨4284343,4522708⟩,
  ⟨4284202,4522574⟩,
  ⟨4284061,4522439⟩,
  ⟨4283920,4522305⟩,
  ⟨4283779,4522171⟩,
  ⟨4283638,4522037⟩,
  ⟨4283497,4521903⟩,
  ⟨4283356,4521769⟩,
  ⟨4283216,4521635⟩,
  ⟨4283075,4521501⟩,
  ⟨4282934,4521367⟩,
  ⟨4282793,4521233⟩,
  ⟨4282653,4521099⟩,
  ⟨4282512,4520965⟩,
  ⟨4282372,4520832⟩,
  ⟨4282231,4520698⟩,
  ⟨4282091,4520564⟩
]

theorem screenB536700Block03136_03168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03136 screenB536700Boundary03168 screenB536700Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3136 screenB536700Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03168_03200 : List CellEndpoint := [
  ⟨4281950,4520430⟩,
  ⟨4281810,4520297⟩,
  ⟨4281670,4520163⟩,
  ⟨4281529,4520030⟩,
  ⟨4281389,4519896⟩,
  ⟨4281249,4519763⟩,
  ⟨4281109,4519629⟩,
  ⟨4280968,4519496⟩,
  ⟨4280828,4519363⟩,
  ⟨4280688,4519229⟩,
  ⟨4280548,4519096⟩,
  ⟨4280408,4518963⟩,
  ⟨4280268,4518830⟩,
  ⟨4280128,4518696⟩,
  ⟨4279989,4518563⟩,
  ⟨4279849,4518430⟩,
  ⟨4279709,4518297⟩,
  ⟨4279569,4518164⟩,
  ⟨4279430,4518031⟩,
  ⟨4279290,4517898⟩,
  ⟨4279150,4517765⟩,
  ⟨4279011,4517632⟩,
  ⟨4278871,4517500⟩,
  ⟨4278732,4517367⟩,
  ⟨4278592,4517234⟩,
  ⟨4278453,4517101⟩,
  ⟨4278313,4516969⟩,
  ⟨4278174,4516836⟩,
  ⟨4278035,4516704⟩,
  ⟨4277895,4516571⟩,
  ⟨4277756,4516438⟩,
  ⟨4277617,4516306⟩
]

theorem screenB536700Block03168_03200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03168 screenB536700Boundary03200 screenB536700Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3168 screenB536700Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03200_03232 : List CellEndpoint := [
  ⟨4277478,4516174⟩,
  ⟨4277339,4516041⟩,
  ⟨4277200,4515909⟩,
  ⟨4277061,4515776⟩,
  ⟨4276922,4515644⟩,
  ⟨4276783,4515512⟩,
  ⟨4276644,4515380⟩,
  ⟨4276505,4515248⟩,
  ⟨4276366,4515115⟩,
  ⟨4276227,4514983⟩,
  ⟨4276089,4514851⟩,
  ⟨4275950,4514719⟩,
  ⟨4275811,4514587⟩,
  ⟨4275673,4514455⟩,
  ⟨4275534,4514323⟩,
  ⟨4275395,4514192⟩,
  ⟨4275257,4514060⟩,
  ⟨4275118,4513928⟩,
  ⟨4274980,4513796⟩,
  ⟨4274841,4513664⟩,
  ⟨4274703,4513533⟩,
  ⟨4274565,4513401⟩,
  ⟨4274426,4513269⟩,
  ⟨4274288,4513138⟩,
  ⟨4274150,4513006⟩,
  ⟨4274012,4512875⟩,
  ⟨4273874,4512743⟩,
  ⟨4273736,4512612⟩,
  ⟨4273598,4512481⟩,
  ⟨4273460,4512349⟩,
  ⟨4273322,4512218⟩,
  ⟨4273184,4512087⟩
]

theorem screenB536700Block03200_03232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03200 screenB536700Boundary03232 screenB536700Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3200 screenB536700Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03232_03264 : List CellEndpoint := [
  ⟨4273046,4511955⟩,
  ⟨4272908,4511824⟩,
  ⟨4272770,4511693⟩,
  ⟨4272632,4511562⟩,
  ⟨4272494,4511431⟩,
  ⟨4272357,4511300⟩,
  ⟨4272219,4511169⟩,
  ⟨4272081,4511038⟩,
  ⟨4271944,4510907⟩,
  ⟨4271806,4510776⟩,
  ⟨4271669,4510645⟩,
  ⟨4271531,4510514⟩,
  ⟨4271394,4510383⟩,
  ⟨4271256,4510253⟩,
  ⟨4271119,4510122⟩,
  ⟨4270982,4509991⟩,
  ⟨4270845,4509861⟩,
  ⟨4270707,4509730⟩,
  ⟨4270570,4509599⟩,
  ⟨4270433,4509469⟩,
  ⟨4270296,4509338⟩,
  ⟨4270159,4509208⟩,
  ⟨4270022,4509077⟩,
  ⟨4269885,4508947⟩,
  ⟨4269748,4508817⟩,
  ⟨4269611,4508686⟩,
  ⟨4269474,4508556⟩,
  ⟨4269337,4508426⟩,
  ⟨4269200,4508296⟩,
  ⟨4269063,4508166⟩,
  ⟨4268926,4508035⟩,
  ⟨4268790,4507905⟩
]

theorem screenB536700Block03232_03264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03232 screenB536700Boundary03264 screenB536700Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3232 screenB536700Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03264_03296 : List CellEndpoint := [
  ⟨4268653,4507775⟩,
  ⟨4268516,4507645⟩,
  ⟨4268380,4507515⟩,
  ⟨4268243,4507385⟩,
  ⟨4268107,4507255⟩,
  ⟨4267970,4507125⟩,
  ⟨4267834,4506996⟩,
  ⟨4267697,4506866⟩,
  ⟨4267561,4506736⟩,
  ⟨4267425,4506606⟩,
  ⟨4267288,4506477⟩,
  ⟨4267152,4506347⟩,
  ⟨4267016,4506217⟩,
  ⟨4266880,4506088⟩,
  ⟨4266744,4505958⟩,
  ⟨4266607,4505829⟩,
  ⟨4266471,4505699⟩,
  ⟨4266335,4505570⟩,
  ⟨4266199,4505440⟩,
  ⟨4266063,4505311⟩,
  ⟨4265927,4505182⟩,
  ⟨4265792,4505052⟩,
  ⟨4265656,4504923⟩,
  ⟨4265520,4504794⟩,
  ⟨4265384,4504665⟩,
  ⟨4265248,4504535⟩,
  ⟨4265113,4504406⟩,
  ⟨4264977,4504277⟩,
  ⟨4264841,4504148⟩,
  ⟨4264706,4504019⟩,
  ⟨4264570,4503890⟩,
  ⟨4264435,4503761⟩
]

theorem screenB536700Block03264_03296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03264 screenB536700Boundary03296 screenB536700Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3264 screenB536700Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03296_03328 : List CellEndpoint := [
  ⟨4264299,4503632⟩,
  ⟨4264164,4503503⟩,
  ⟨4264028,4503375⟩,
  ⟨4263893,4503246⟩,
  ⟨4263758,4503117⟩,
  ⟨4263622,4502988⟩,
  ⟨4263487,4502860⟩,
  ⟨4263352,4502731⟩,
  ⟨4263217,4502602⟩,
  ⟨4263082,4502474⟩,
  ⟨4262946,4502345⟩,
  ⟨4262811,4502217⟩,
  ⟨4262676,4502088⟩,
  ⟨4262541,4501960⟩,
  ⟨4262406,4501831⟩,
  ⟨4262271,4501703⟩,
  ⟨4262137,4501575⟩,
  ⟨4262002,4501446⟩,
  ⟨4261867,4501318⟩,
  ⟨4261732,4501190⟩,
  ⟨4261597,4501062⟩,
  ⟨4261463,4500933⟩,
  ⟨4261328,4500805⟩,
  ⟨4261193,4500677⟩,
  ⟨4261059,4500549⟩,
  ⟨4260924,4500421⟩,
  ⟨4260790,4500293⟩,
  ⟨4260655,4500165⟩,
  ⟨4260521,4500037⟩,
  ⟨4260386,4499909⟩,
  ⟨4260252,4499782⟩,
  ⟨4260118,4499654⟩
]

theorem screenB536700Block03296_03328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03296 screenB536700Boundary03328 screenB536700Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3296 screenB536700Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03328_03360 : List CellEndpoint := [
  ⟨4259983,4499526⟩,
  ⟨4259849,4499398⟩,
  ⟨4259715,4499270⟩,
  ⟨4259581,4499143⟩,
  ⟨4259447,4499015⟩,
  ⟨4259312,4498888⟩,
  ⟨4259178,4498760⟩,
  ⟨4259044,4498632⟩,
  ⟨4258910,4498505⟩,
  ⟨4258776,4498378⟩,
  ⟨4258642,4498250⟩,
  ⟨4258509,4498123⟩,
  ⟨4258375,4497995⟩,
  ⟨4258241,4497868⟩,
  ⟨4258107,4497741⟩,
  ⟨4257973,4497613⟩,
  ⟨4257840,4497486⟩,
  ⟨4257706,4497359⟩,
  ⟨4257572,4497232⟩,
  ⟨4257439,4497105⟩,
  ⟨4257305,4496978⟩,
  ⟨4257171,4496851⟩,
  ⟨4257038,4496724⟩,
  ⟨4256905,4496597⟩,
  ⟨4256771,4496470⟩,
  ⟨4256638,4496343⟩,
  ⟨4256504,4496216⟩,
  ⟨4256371,4496089⟩,
  ⟨4256238,4495962⟩,
  ⟨4256104,4495836⟩,
  ⟨4255971,4495709⟩,
  ⟨4255838,4495582⟩
]

theorem screenB536700Block03328_03360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03328 screenB536700Boundary03360 screenB536700Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3328 screenB536700Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03360_03392 : List CellEndpoint := [
  ⟨4255705,4495455⟩,
  ⟨4255572,4495329⟩,
  ⟨4255439,4495202⟩,
  ⟨4255306,4495076⟩,
  ⟨4255173,4494949⟩,
  ⟨4255040,4494823⟩,
  ⟨4254907,4494696⟩,
  ⟨4254774,4494570⟩,
  ⟨4254641,4494443⟩,
  ⟨4254508,4494317⟩,
  ⟨4254375,4494191⟩,
  ⟨4254243,4494064⟩,
  ⟨4254110,4493938⟩,
  ⟨4253977,4493812⟩,
  ⟨4253845,4493686⟩,
  ⟨4253712,4493560⟩,
  ⟨4253580,4493434⟩,
  ⟨4253447,4493307⟩,
  ⟨4253314,4493181⟩,
  ⟨4253182,4493055⟩,
  ⟨4253050,4492929⟩,
  ⟨4252917,4492803⟩,
  ⟨4252785,4492678⟩,
  ⟨4252652,4492552⟩,
  ⟨4252520,4492426⟩,
  ⟨4252388,4492300⟩,
  ⟨4252256,4492174⟩,
  ⟨4252124,4492048⟩,
  ⟨4251991,4491923⟩,
  ⟨4251859,4491797⟩,
  ⟨4251727,4491671⟩,
  ⟨4251595,4491546⟩
]

theorem screenB536700Block03360_03392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03360 screenB536700Boundary03392 screenB536700Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3360 screenB536700Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03392_03424 : List CellEndpoint := [
  ⟨4251463,4491420⟩,
  ⟨4251331,4491295⟩,
  ⟨4251199,4491169⟩,
  ⟨4251067,4491044⟩,
  ⟨4250935,4490918⟩,
  ⟨4250804,4490793⟩,
  ⟨4250672,4490668⟩,
  ⟨4250540,4490542⟩,
  ⟨4250408,4490417⟩,
  ⟨4250277,4490292⟩,
  ⟨4250145,4490166⟩,
  ⟨4250013,4490041⟩,
  ⟨4249882,4489916⟩,
  ⟨4249750,4489791⟩,
  ⟨4249619,4489666⟩,
  ⟨4249487,4489541⟩,
  ⟨4249356,4489416⟩,
  ⟨4249224,4489291⟩,
  ⟨4249093,4489166⟩,
  ⟨4248962,4489041⟩,
  ⟨4248830,4488916⟩,
  ⟨4248699,4488791⟩,
  ⟨4248568,4488666⟩,
  ⟨4248437,4488541⟩,
  ⟨4248305,4488417⟩,
  ⟨4248174,4488292⟩,
  ⟨4248043,4488167⟩,
  ⟨4247912,4488042⟩,
  ⟨4247781,4487918⟩,
  ⟨4247650,4487793⟩,
  ⟨4247519,4487669⟩,
  ⟨4247388,4487544⟩
]

theorem screenB536700Block03392_03424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03392 screenB536700Boundary03424 screenB536700Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3392 screenB536700Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03424_03456 : List CellEndpoint := [
  ⟨4247257,4487420⟩,
  ⟨4247127,4487295⟩,
  ⟨4246996,4487171⟩,
  ⟨4246865,4487046⟩,
  ⟨4246734,4486922⟩,
  ⟨4246603,4486798⟩,
  ⟨4246473,4486673⟩,
  ⟨4246342,4486549⟩,
  ⟨4246211,4486425⟩,
  ⟨4246081,4486301⟩,
  ⟨4245950,4486176⟩,
  ⟨4245820,4486052⟩,
  ⟨4245689,4485928⟩,
  ⟨4245559,4485804⟩,
  ⟨4245429,4485680⟩,
  ⟨4245298,4485556⟩,
  ⟨4245168,4485432⟩,
  ⟨4245037,4485308⟩,
  ⟨4244907,4485184⟩,
  ⟨4244777,4485060⟩,
  ⟨4244647,4484937⟩,
  ⟨4244517,4484813⟩,
  ⟨4244386,4484689⟩,
  ⟨4244256,4484565⟩,
  ⟨4244126,4484442⟩,
  ⟨4243996,4484318⟩,
  ⟨4243866,4484194⟩,
  ⟨4243736,4484071⟩,
  ⟨4243606,4483947⟩,
  ⟨4243476,4483823⟩,
  ⟨4243347,4483700⟩,
  ⟨4243217,4483576⟩
]

theorem screenB536700Block03424_03456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03424 screenB536700Boundary03456 screenB536700Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3424 screenB536700Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03456_03488 : List CellEndpoint := [
  ⟨4243087,4483453⟩,
  ⟨4242957,4483330⟩,
  ⟨4242827,4483206⟩,
  ⟨4242698,4483083⟩,
  ⟨4242568,4482960⟩,
  ⟨4242439,4482836⟩,
  ⟨4242309,4482713⟩,
  ⟨4242179,4482590⟩,
  ⟨4242050,4482467⟩,
  ⟨4241920,4482343⟩,
  ⟨4241791,4482220⟩,
  ⟨4241661,4482097⟩,
  ⟨4241532,4481974⟩,
  ⟨4241403,4481851⟩,
  ⟨4241273,4481728⟩,
  ⟨4241144,4481605⟩,
  ⟨4241015,4481482⟩,
  ⟨4240886,4481359⟩,
  ⟨4240756,4481236⟩,
  ⟨4240627,4481114⟩,
  ⟨4240498,4480991⟩,
  ⟨4240369,4480868⟩,
  ⟨4240240,4480745⟩,
  ⟨4240111,4480623⟩,
  ⟨4239982,4480500⟩,
  ⟨4239853,4480377⟩,
  ⟨4239724,4480255⟩,
  ⟨4239595,4480132⟩,
  ⟨4239466,4480010⟩,
  ⟨4239338,4479887⟩,
  ⟨4239209,4479765⟩,
  ⟨4239080,4479642⟩
]

theorem screenB536700Block03456_03488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03456 screenB536700Boundary03488 screenB536700Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3456 screenB536700Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03488_03520 : List CellEndpoint := [
  ⟨4238951,4479520⟩,
  ⟨4238823,4479397⟩,
  ⟨4238694,4479275⟩,
  ⟨4238565,4479153⟩,
  ⟨4238437,4479030⟩,
  ⟨4238308,4478908⟩,
  ⟨4238180,4478786⟩,
  ⟨4238051,4478664⟩,
  ⟨4237923,4478542⟩,
  ⟨4237794,4478419⟩,
  ⟨4237666,4478297⟩,
  ⟨4237538,4478175⟩,
  ⟨4237409,4478053⟩,
  ⟨4237281,4477931⟩,
  ⟨4237153,4477809⟩,
  ⟨4237024,4477687⟩,
  ⟨4236896,4477565⟩,
  ⟨4236768,4477444⟩,
  ⟨4236640,4477322⟩,
  ⟨4236512,4477200⟩,
  ⟨4236384,4477078⟩,
  ⟨4236256,4476956⟩,
  ⟨4236128,4476835⟩,
  ⟨4236000,4476713⟩,
  ⟨4235872,4476591⟩,
  ⟨4235744,4476470⟩,
  ⟨4235616,4476348⟩,
  ⟨4235488,4476227⟩,
  ⟨4235361,4476105⟩,
  ⟨4235233,4475984⟩,
  ⟨4235105,4475862⟩,
  ⟨4234977,4475741⟩
]

theorem screenB536700Block03488_03520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03488 screenB536700Boundary03520 screenB536700Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3488 screenB536700Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03520_03552 : List CellEndpoint := [
  ⟨4234850,4475619⟩,
  ⟨4234722,4475498⟩,
  ⟨4234595,4475377⟩,
  ⟨4234467,4475255⟩,
  ⟨4234339,4475134⟩,
  ⟨4234212,4475013⟩,
  ⟨4234084,4474892⟩,
  ⟨4233957,4474770⟩,
  ⟨4233830,4474649⟩,
  ⟨4233702,4474528⟩,
  ⟨4233575,4474407⟩,
  ⟨4233448,4474286⟩,
  ⟨4233320,4474165⟩,
  ⟨4233193,4474044⟩,
  ⟨4233066,4473923⟩,
  ⟨4232939,4473802⟩,
  ⟨4232812,4473681⟩,
  ⟨4232684,4473560⟩,
  ⟨4232557,4473439⟩,
  ⟨4232430,4473319⟩,
  ⟨4232303,4473198⟩,
  ⟨4232176,4473077⟩,
  ⟨4232049,4472956⟩,
  ⟨4231923,4472836⟩,
  ⟨4231796,4472715⟩,
  ⟨4231669,4472594⟩,
  ⟨4231542,4472474⟩,
  ⟨4231415,4472353⟩,
  ⟨4231288,4472233⟩,
  ⟨4231162,4472112⟩,
  ⟨4231035,4471992⟩,
  ⟨4230908,4471871⟩
]

theorem screenB536700Block03520_03552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03520 screenB536700Boundary03552 screenB536700Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3520 screenB536700Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03552_03584 : List CellEndpoint := [
  ⟨4230782,4471751⟩,
  ⟨4230655,4471631⟩,
  ⟨4230529,4471510⟩,
  ⟨4230402,4471390⟩,
  ⟨4230276,4471270⟩,
  ⟨4230149,4471149⟩,
  ⟨4230023,4471029⟩,
  ⟨4229896,4470909⟩,
  ⟨4229770,4470789⟩,
  ⟨4229644,4470669⟩,
  ⟨4229517,4470549⟩,
  ⟨4229391,4470429⟩,
  ⟨4229265,4470309⟩,
  ⟨4229139,4470189⟩,
  ⟨4229012,4470069⟩,
  ⟨4228886,4469949⟩,
  ⟨4228760,4469829⟩,
  ⟨4228634,4469709⟩,
  ⟨4228508,4469589⟩,
  ⟨4228382,4469469⟩,
  ⟨4228256,4469349⟩,
  ⟨4228130,4469230⟩,
  ⟨4228004,4469110⟩,
  ⟨4227878,4468990⟩,
  ⟨4227752,4468871⟩,
  ⟨4227627,4468751⟩,
  ⟨4227501,4468631⟩,
  ⟨4227375,4468512⟩,
  ⟨4227249,4468392⟩,
  ⟨4227124,4468273⟩,
  ⟨4226998,4468153⟩,
  ⟨4226872,4468034⟩
]

theorem screenB536700Block03552_03584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03552 screenB536700Boundary03584 screenB536700Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3552 screenB536700Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03584_03616 : List CellEndpoint := [
  ⟨4226747,4467914⟩,
  ⟨4226621,4467795⟩,
  ⟨4226496,4467676⟩,
  ⟨4226370,4467556⟩,
  ⟨4226245,4467437⟩,
  ⟨4226119,4467318⟩,
  ⟨4225994,4467199⟩,
  ⟨4225868,4467079⟩,
  ⟨4225743,4466960⟩,
  ⟨4225618,4466841⟩,
  ⟨4225492,4466722⟩,
  ⟨4225367,4466603⟩,
  ⟨4225242,4466484⟩,
  ⟨4225117,4466365⟩,
  ⟨4224992,4466246⟩,
  ⟨4224866,4466127⟩,
  ⟨4224741,4466008⟩,
  ⟨4224616,4465889⟩,
  ⟨4224491,4465770⟩,
  ⟨4224366,4465651⟩,
  ⟨4224241,4465532⟩,
  ⟨4224116,4465414⟩,
  ⟨4223991,4465295⟩,
  ⟨4223867,4465176⟩,
  ⟨4223742,4465057⟩,
  ⟨4223617,4464939⟩,
  ⟨4223492,4464820⟩,
  ⟨4223367,4464702⟩,
  ⟨4223243,4464583⟩,
  ⟨4223118,4464464⟩,
  ⟨4222993,4464346⟩,
  ⟨4222869,4464227⟩
]

theorem screenB536700Block03584_03616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03584 screenB536700Boundary03616 screenB536700Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3584 screenB536700Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03616_03648 : List CellEndpoint := [
  ⟨4222744,4464109⟩,
  ⟨4222619,4463991⟩,
  ⟨4222495,4463872⟩,
  ⟨4222370,4463754⟩,
  ⟨4222246,4463635⟩,
  ⟨4222122,4463517⟩,
  ⟨4221997,4463399⟩,
  ⟨4221873,4463281⟩,
  ⟨4221748,4463162⟩,
  ⟨4221624,4463044⟩,
  ⟨4221500,4462926⟩,
  ⟨4221375,4462808⟩,
  ⟨4221251,4462690⟩,
  ⟨4221127,4462572⟩,
  ⟨4221003,4462454⟩,
  ⟨4220879,4462336⟩,
  ⟨4220755,4462218⟩,
  ⟨4220631,4462100⟩,
  ⟨4220507,4461982⟩,
  ⟨4220383,4461864⟩,
  ⟨4220259,4461746⟩,
  ⟨4220135,4461628⟩,
  ⟨4220011,4461510⟩,
  ⟨4219887,4461393⟩,
  ⟨4219763,4461275⟩,
  ⟨4219639,4461157⟩,
  ⟨4219515,4461040⟩,
  ⟨4219392,4460922⟩,
  ⟨4219268,4460804⟩,
  ⟨4219144,4460687⟩,
  ⟨4219020,4460569⟩,
  ⟨4218897,4460452⟩
]

theorem screenB536700Block03616_03648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03616 screenB536700Boundary03648 screenB536700Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3616 screenB536700Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03648_03680 : List CellEndpoint := [
  ⟨4218773,4460334⟩,
  ⟨4218650,4460217⟩,
  ⟨4218526,4460099⟩,
  ⟨4218403,4459982⟩,
  ⟨4218279,4459864⟩,
  ⟨4218156,4459747⟩,
  ⟨4218032,4459630⟩,
  ⟨4217909,4459512⟩,
  ⟨4217785,4459395⟩,
  ⟨4217662,4459278⟩,
  ⟨4217539,4459161⟩,
  ⟨4217415,4459043⟩,
  ⟨4217292,4458926⟩,
  ⟨4217169,4458809⟩,
  ⟨4217046,4458692⟩,
  ⟨4216923,4458575⟩,
  ⟨4216800,4458458⟩,
  ⟨4216676,4458341⟩,
  ⟨4216553,4458224⟩,
  ⟨4216430,4458107⟩,
  ⟨4216307,4457990⟩,
  ⟨4216184,4457873⟩,
  ⟨4216061,4457756⟩,
  ⟨4215939,4457639⟩,
  ⟨4215816,4457523⟩,
  ⟨4215693,4457406⟩,
  ⟨4215570,4457289⟩,
  ⟨4215447,4457172⟩,
  ⟨4215324,4457056⟩,
  ⟨4215202,4456939⟩,
  ⟨4215079,4456822⟩,
  ⟨4214956,4456706⟩
]

theorem screenB536700Block03648_03680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03648 screenB536700Boundary03680 screenB536700Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3648 screenB536700Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03680_03712 : List CellEndpoint := [
  ⟨4214834,4456589⟩,
  ⟨4214711,4456473⟩,
  ⟨4214589,4456356⟩,
  ⟨4214466,4456240⟩,
  ⟨4214343,4456123⟩,
  ⟨4214221,4456007⟩,
  ⟨4214098,4455890⟩,
  ⟨4213976,4455774⟩,
  ⟨4213854,4455658⟩,
  ⟨4213731,4455541⟩,
  ⟨4213609,4455425⟩,
  ⟨4213487,4455309⟩,
  ⟨4213364,4455193⟩,
  ⟨4213242,4455076⟩,
  ⟨4213120,4454960⟩,
  ⟨4212998,4454844⟩,
  ⟨4212876,4454728⟩,
  ⟨4212753,4454612⟩,
  ⟨4212631,4454496⟩,
  ⟨4212509,4454380⟩,
  ⟨4212387,4454264⟩,
  ⟨4212265,4454148⟩,
  ⟨4212143,4454032⟩,
  ⟨4212021,4453916⟩,
  ⟨4211899,4453800⟩,
  ⟨4211777,4453684⟩,
  ⟨4211656,4453568⟩,
  ⟨4211534,4453453⟩,
  ⟨4211412,4453337⟩,
  ⟨4211290,4453221⟩,
  ⟨4211168,4453105⟩,
  ⟨4211047,4452990⟩
]

theorem screenB536700Block03680_03712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03680 screenB536700Boundary03712 screenB536700Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3680 screenB536700Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03712_03744 : List CellEndpoint := [
  ⟨4210925,4452874⟩,
  ⟨4210803,4452758⟩,
  ⟨4210682,4452643⟩,
  ⟨4210560,4452527⟩,
  ⟨4210439,4452412⟩,
  ⟨4210317,4452296⟩,
  ⟨4210195,4452181⟩,
  ⟨4210074,4452065⟩,
  ⟨4209953,4451950⟩,
  ⟨4209831,4451834⟩,
  ⟨4209710,4451719⟩,
  ⟨4209588,4451604⟩,
  ⟨4209467,4451488⟩,
  ⟨4209346,4451373⟩,
  ⟨4209224,4451258⟩,
  ⟨4209103,4451143⟩,
  ⟨4208982,4451027⟩,
  ⟨4208861,4450912⟩,
  ⟨4208740,4450797⟩,
  ⟨4208619,4450682⟩,
  ⟨4208497,4450567⟩,
  ⟨4208376,4450452⟩,
  ⟨4208255,4450337⟩,
  ⟨4208134,4450222⟩,
  ⟨4208013,4450107⟩,
  ⟨4207892,4449992⟩,
  ⟨4207771,4449877⟩,
  ⟨4207651,4449762⟩,
  ⟨4207530,4449647⟩,
  ⟨4207409,4449532⟩,
  ⟨4207288,4449417⟩,
  ⟨4207167,4449303⟩
]

theorem screenB536700Block03712_03744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03712 screenB536700Boundary03744 screenB536700Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3712 screenB536700Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03744_03776 : List CellEndpoint := [
  ⟨4207047,4449188⟩,
  ⟨4206926,4449073⟩,
  ⟨4206805,4448958⟩,
  ⟨4206684,4448844⟩,
  ⟨4206564,4448729⟩,
  ⟨4206443,4448614⟩,
  ⟨4206323,4448500⟩,
  ⟨4206202,4448385⟩,
  ⟨4206082,4448271⟩,
  ⟨4205961,4448156⟩,
  ⟨4205841,4448042⟩,
  ⟨4205720,4447927⟩,
  ⟨4205600,4447813⟩,
  ⟨4205479,4447699⟩,
  ⟨4205359,4447584⟩,
  ⟨4205239,4447470⟩,
  ⟨4205118,4447355⟩,
  ⟨4204998,4447241⟩,
  ⟨4204878,4447127⟩,
  ⟨4204758,4447013⟩,
  ⟨4204638,4446899⟩,
  ⟨4204518,4446784⟩,
  ⟨4204397,4446670⟩,
  ⟨4204277,4446556⟩,
  ⟨4204157,4446442⟩,
  ⟨4204037,4446328⟩,
  ⟨4203917,4446214⟩,
  ⟨4203797,4446100⟩,
  ⟨4203677,4445986⟩,
  ⟨4203557,4445872⟩,
  ⟨4203438,4445758⟩,
  ⟨4203318,4445644⟩
]

theorem screenB536700Block03744_03776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03744 screenB536700Boundary03776 screenB536700Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3744 screenB536700Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03776_03808 : List CellEndpoint := [
  ⟨4203198,4445530⟩,
  ⟨4203078,4445416⟩,
  ⟨4202958,4445303⟩,
  ⟨4202839,4445189⟩,
  ⟨4202719,4445075⟩,
  ⟨4202599,4444961⟩,
  ⟨4202480,4444848⟩,
  ⟨4202360,4444734⟩,
  ⟨4202240,4444620⟩,
  ⟨4202121,4444507⟩,
  ⟨4202001,4444393⟩,
  ⟨4201882,4444279⟩,
  ⟨4201762,4444166⟩,
  ⟨4201643,4444052⟩,
  ⟨4201523,4443939⟩,
  ⟨4201404,4443825⟩,
  ⟨4201285,4443712⟩,
  ⟨4201165,4443599⟩,
  ⟨4201046,4443485⟩,
  ⟨4200927,4443372⟩,
  ⟨4200807,4443259⟩,
  ⟨4200688,4443145⟩,
  ⟨4200569,4443032⟩,
  ⟨4200450,4442919⟩,
  ⟨4200331,4442806⟩,
  ⟨4200212,4442692⟩,
  ⟨4200092,4442579⟩,
  ⟨4199973,4442466⟩,
  ⟨4199854,4442353⟩,
  ⟨4199735,4442240⟩,
  ⟨4199616,4442127⟩,
  ⟨4199497,4442014⟩
]

theorem screenB536700Block03776_03808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03776 screenB536700Boundary03808 screenB536700Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3776 screenB536700Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03808_03840 : List CellEndpoint := [
  ⟨4199378,4441901⟩,
  ⟨4199260,4441788⟩,
  ⟨4199141,4441675⟩,
  ⟨4199022,4441562⟩,
  ⟨4198903,4441449⟩,
  ⟨4198784,4441336⟩,
  ⟨4198666,4441223⟩,
  ⟨4198547,4441111⟩,
  ⟨4198428,4440998⟩,
  ⟨4198310,4440885⟩,
  ⟨4198191,4440772⟩,
  ⟨4198072,4440660⟩,
  ⟨4197954,4440547⟩,
  ⟨4197835,4440434⟩,
  ⟨4197717,4440322⟩,
  ⟨4197598,4440209⟩,
  ⟨4197480,4440097⟩,
  ⟨4197361,4439984⟩,
  ⟨4197243,4439871⟩,
  ⟨4197124,4439759⟩,
  ⟨4197006,4439647⟩,
  ⟨4196888,4439534⟩,
  ⟨4196769,4439422⟩,
  ⟨4196651,4439309⟩,
  ⟨4196533,4439197⟩,
  ⟨4196415,4439085⟩,
  ⟨4196297,4438972⟩,
  ⟨4196178,4438860⟩,
  ⟨4196060,4438748⟩,
  ⟨4195942,4438636⟩,
  ⟨4195824,4438523⟩,
  ⟨4195706,4438411⟩
]

theorem screenB536700Block03808_03840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03808 screenB536700Boundary03840 screenB536700Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3808 screenB536700Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03840_03872 : List CellEndpoint := [
  ⟨4195588,4438299⟩,
  ⟨4195470,4438187⟩,
  ⟨4195352,4438075⟩,
  ⟨4195234,4437963⟩,
  ⟨4195116,4437851⟩,
  ⟨4194998,4437739⟩,
  ⟨4194880,4437627⟩,
  ⟨4194763,4437515⟩,
  ⟨4194645,4437403⟩,
  ⟨4194527,4437291⟩,
  ⟨4194409,4437179⟩,
  ⟨4194292,4437067⟩,
  ⟨4194174,4436955⟩,
  ⟨4194056,4436844⟩,
  ⟨4193939,4436732⟩,
  ⟨4193821,4436620⟩,
  ⟨4193703,4436508⟩,
  ⟨4193586,4436397⟩,
  ⟨4193468,4436285⟩,
  ⟨4193351,4436173⟩,
  ⟨4193233,4436062⟩,
  ⟨4193116,4435950⟩,
  ⟨4192998,4435839⟩,
  ⟨4192881,4435727⟩,
  ⟨4192764,4435616⟩,
  ⟨4192646,4435504⟩,
  ⟨4192529,4435393⟩,
  ⟨4192412,4435281⟩,
  ⟨4192295,4435170⟩,
  ⟨4192177,4435059⟩,
  ⟨4192060,4434947⟩,
  ⟨4191943,4434836⟩
]

theorem screenB536700Block03840_03872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03840 screenB536700Boundary03872 screenB536700Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3840 screenB536700Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03872_03904 : List CellEndpoint := [
  ⟨4191826,4434725⟩,
  ⟨4191709,4434613⟩,
  ⟨4191592,4434502⟩,
  ⟨4191475,4434391⟩,
  ⟨4191357,4434280⟩,
  ⟨4191240,4434168⟩,
  ⟨4191123,4434057⟩,
  ⟨4191007,4433946⟩,
  ⟨4190890,4433835⟩,
  ⟨4190773,4433724⟩,
  ⟨4190656,4433613⟩,
  ⟨4190539,4433502⟩,
  ⟨4190422,4433391⟩,
  ⟨4190305,4433280⟩,
  ⟨4190189,4433169⟩,
  ⟨4190072,4433058⟩,
  ⟨4189955,4432947⟩,
  ⟨4189839,4432837⟩,
  ⟨4189722,4432726⟩,
  ⟨4189605,4432615⟩,
  ⟨4189489,4432504⟩,
  ⟨4189372,4432393⟩,
  ⟨4189256,4432283⟩,
  ⟨4189139,4432172⟩,
  ⟨4189022,4432061⟩,
  ⟨4188906,4431951⟩,
  ⟨4188790,4431840⟩,
  ⟨4188673,4431729⟩,
  ⟨4188557,4431619⟩,
  ⟨4188440,4431508⟩,
  ⟨4188324,4431398⟩,
  ⟨4188208,4431287⟩
]

theorem screenB536700Block03872_03904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03872 screenB536700Boundary03904 screenB536700Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3872 screenB536700Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03904_03936 : List CellEndpoint := [
  ⟨4188092,4431177⟩,
  ⟨4187975,4431066⟩,
  ⟨4187859,4430956⟩,
  ⟨4187743,4430846⟩,
  ⟨4187627,4430735⟩,
  ⟨4187511,4430625⟩,
  ⟨4187394,4430515⟩,
  ⟨4187278,4430404⟩,
  ⟨4187162,4430294⟩,
  ⟨4187046,4430184⟩,
  ⟨4186930,4430074⟩,
  ⟨4186814,4429963⟩,
  ⟨4186698,4429853⟩,
  ⟨4186582,4429743⟩,
  ⟨4186466,4429633⟩,
  ⟨4186351,4429523⟩,
  ⟨4186235,4429413⟩,
  ⟨4186119,4429303⟩,
  ⟨4186003,4429193⟩,
  ⟨4185887,4429083⟩,
  ⟨4185772,4428973⟩,
  ⟨4185656,4428863⟩,
  ⟨4185540,4428753⟩,
  ⟨4185425,4428643⟩,
  ⟨4185309,4428533⟩,
  ⟨4185193,4428424⟩,
  ⟨4185078,4428314⟩,
  ⟨4184962,4428204⟩,
  ⟨4184847,4428094⟩,
  ⟨4184731,4427985⟩,
  ⟨4184616,4427875⟩,
  ⟨4184500,4427765⟩
]

theorem screenB536700Block03904_03936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03904 screenB536700Boundary03936 screenB536700Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3904 screenB536700Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03936_03968 : List CellEndpoint := [
  ⟨4184385,4427656⟩,
  ⟨4184269,4427546⟩,
  ⟨4184154,4427436⟩,
  ⟨4184039,4427327⟩,
  ⟨4183923,4427217⟩,
  ⟨4183808,4427108⟩,
  ⟨4183693,4426998⟩,
  ⟨4183578,4426889⟩,
  ⟨4183462,4426779⟩,
  ⟨4183347,4426670⟩,
  ⟨4183232,4426560⟩,
  ⟨4183117,4426451⟩,
  ⟨4183002,4426342⟩,
  ⟨4182887,4426232⟩,
  ⟨4182772,4426123⟩,
  ⟨4182657,4426014⟩,
  ⟨4182542,4425905⟩,
  ⟨4182427,4425795⟩,
  ⟨4182312,4425686⟩,
  ⟨4182197,4425577⟩,
  ⟨4182082,4425468⟩,
  ⟨4181967,4425359⟩,
  ⟨4181852,4425250⟩,
  ⟨4181737,4425141⟩,
  ⟨4181622,4425032⟩,
  ⟨4181508,4424923⟩,
  ⟨4181393,4424814⟩,
  ⟨4181278,4424705⟩,
  ⟨4181164,4424596⟩,
  ⟨4181049,4424487⟩,
  ⟨4180934,4424378⟩,
  ⟨4180820,4424269⟩
]

theorem screenB536700Block03936_03968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03936 screenB536700Boundary03968 screenB536700Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3936 screenB536700Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03968_04000 : List CellEndpoint := [
  ⟨4180705,4424160⟩,
  ⟨4180590,4424051⟩,
  ⟨4180476,4423943⟩,
  ⟨4180361,4423834⟩,
  ⟨4180247,4423725⟩,
  ⟨4180132,4423616⟩,
  ⟨4180018,4423508⟩,
  ⟨4179904,4423399⟩,
  ⟨4179789,4423290⟩,
  ⟨4179675,4423182⟩,
  ⟨4179561,4423073⟩,
  ⟨4179446,4422965⟩,
  ⟨4179332,4422856⟩,
  ⟨4179218,4422748⟩,
  ⟨4179104,4422639⟩,
  ⟨4178989,4422531⟩,
  ⟨4178875,4422422⟩,
  ⟨4178761,4422314⟩,
  ⟨4178647,4422205⟩,
  ⟨4178533,4422097⟩,
  ⟨4178419,4421989⟩,
  ⟨4178305,4421880⟩,
  ⟨4178191,4421772⟩,
  ⟨4178077,4421664⟩,
  ⟨4177963,4421555⟩,
  ⟨4177849,4421447⟩,
  ⟨4177735,4421339⟩,
  ⟨4177621,4421231⟩,
  ⟨4177507,4421123⟩,
  ⟨4177393,4421015⟩,
  ⟨4177279,4420907⟩,
  ⟨4177166,4420798⟩
]

theorem screenB536700Block03968_04000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03968 screenB536700Boundary04000 screenB536700Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3968 screenB536700Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04000_04032 : List CellEndpoint := [
  ⟨4177052,4420690⟩,
  ⟨4176938,4420582⟩,
  ⟨4176824,4420474⟩,
  ⟨4176711,4420366⟩,
  ⟨4176597,4420258⟩,
  ⟨4176484,4420151⟩,
  ⟨4176370,4420043⟩,
  ⟨4176256,4419935⟩,
  ⟨4176143,4419827⟩,
  ⟨4176029,4419719⟩,
  ⟨4175916,4419611⟩,
  ⟨4175802,4419504⟩,
  ⟨4175689,4419396⟩,
  ⟨4175575,4419288⟩,
  ⟨4175462,4419180⟩,
  ⟨4175349,4419073⟩,
  ⟨4175235,4418965⟩,
  ⟨4175122,4418857⟩,
  ⟨4175009,4418750⟩,
  ⟨4174895,4418642⟩,
  ⟨4174782,4418535⟩,
  ⟨4174669,4418427⟩,
  ⟨4174556,4418320⟩,
  ⟨4174443,4418212⟩,
  ⟨4174329,4418105⟩,
  ⟨4174216,4417997⟩,
  ⟨4174103,4417890⟩,
  ⟨4173990,4417782⟩,
  ⟨4173877,4417675⟩,
  ⟨4173764,4417568⟩,
  ⟨4173651,4417460⟩,
  ⟨4173538,4417353⟩
]

theorem screenB536700Block04000_04032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04000 screenB536700Boundary04032 screenB536700Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4000 screenB536700Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04032_04064 : List CellEndpoint := [
  ⟨4173425,4417246⟩,
  ⟨4173312,4417139⟩,
  ⟨4173199,4417031⟩,
  ⟨4173086,4416924⟩,
  ⟨4172974,4416817⟩,
  ⟨4172861,4416710⟩,
  ⟨4172748,4416603⟩,
  ⟨4172635,4416496⟩,
  ⟨4172522,4416389⟩,
  ⟨4172410,4416282⟩,
  ⟨4172297,4416174⟩,
  ⟨4172184,4416067⟩,
  ⟨4172072,4415961⟩,
  ⟨4171959,4415854⟩,
  ⟨4171846,4415747⟩,
  ⟨4171734,4415640⟩,
  ⟨4171621,4415533⟩,
  ⟨4171509,4415426⟩,
  ⟨4171396,4415319⟩,
  ⟨4171284,4415212⟩,
  ⟨4171171,4415106⟩,
  ⟨4171059,4414999⟩,
  ⟨4170947,4414892⟩,
  ⟨4170834,4414785⟩,
  ⟨4170722,4414679⟩,
  ⟨4170610,4414572⟩,
  ⟨4170497,4414465⟩,
  ⟨4170385,4414359⟩,
  ⟨4170273,4414252⟩,
  ⟨4170161,4414146⟩,
  ⟨4170048,4414039⟩,
  ⟨4169936,4413933⟩
]

theorem screenB536700Block04032_04064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04032 screenB536700Boundary04064 screenB536700Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4032 screenB536700Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04064_04096 : List CellEndpoint := [
  ⟨4169824,4413826⟩,
  ⟨4169712,4413720⟩,
  ⟨4169600,4413613⟩,
  ⟨4169488,4413507⟩,
  ⟨4169376,4413400⟩,
  ⟨4169264,4413294⟩,
  ⟨4169152,4413188⟩,
  ⟨4169040,4413081⟩,
  ⟨4168928,4412975⟩,
  ⟨4168816,4412869⟩,
  ⟨4168704,4412762⟩,
  ⟨4168592,4412656⟩,
  ⟨4168480,4412550⟩,
  ⟨4168368,4412444⟩,
  ⟨4168257,4412338⟩,
  ⟨4168145,4412231⟩,
  ⟨4168033,4412125⟩,
  ⟨4167921,4412019⟩,
  ⟨4167810,4411913⟩,
  ⟨4167698,4411807⟩,
  ⟨4167586,4411701⟩,
  ⟨4167475,4411595⟩,
  ⟨4167363,4411489⟩,
  ⟨4167252,4411383⟩,
  ⟨4167140,4411277⟩,
  ⟨4167028,4411171⟩,
  ⟨4166917,4411065⟩,
  ⟨4166805,4410960⟩,
  ⟨4166694,4410854⟩,
  ⟨4166583,4410748⟩,
  ⟨4166471,4410642⟩,
  ⟨4166360,4410536⟩
]

theorem screenB536700Block04064_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04064 screenB536700Boundary04096 screenB536700Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4064 screenB536700Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03072_03136 : List CellEndpoint := screenB536700Rows03072_03104++screenB536700Rows03104_03136
theorem screenB536700Block03072_03136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary03136 screenB536700Rows03072_03136 :=
  screenB536700Block03072_03104.append screenB536700Block03104_03136

def screenB536700Rows03136_03200 : List CellEndpoint := screenB536700Rows03136_03168++screenB536700Rows03168_03200
theorem screenB536700Block03136_03200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03136 screenB536700Boundary03200 screenB536700Rows03136_03200 :=
  screenB536700Block03136_03168.append screenB536700Block03168_03200

def screenB536700Rows03072_03200 : List CellEndpoint := screenB536700Rows03072_03136++screenB536700Rows03136_03200
theorem screenB536700Block03072_03200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary03200 screenB536700Rows03072_03200 :=
  screenB536700Block03072_03136.append screenB536700Block03136_03200

def screenB536700Rows03200_03264 : List CellEndpoint := screenB536700Rows03200_03232++screenB536700Rows03232_03264
theorem screenB536700Block03200_03264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03200 screenB536700Boundary03264 screenB536700Rows03200_03264 :=
  screenB536700Block03200_03232.append screenB536700Block03232_03264

def screenB536700Rows03264_03328 : List CellEndpoint := screenB536700Rows03264_03296++screenB536700Rows03296_03328
theorem screenB536700Block03264_03328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03264 screenB536700Boundary03328 screenB536700Rows03264_03328 :=
  screenB536700Block03264_03296.append screenB536700Block03296_03328

def screenB536700Rows03200_03328 : List CellEndpoint := screenB536700Rows03200_03264++screenB536700Rows03264_03328
theorem screenB536700Block03200_03328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03200 screenB536700Boundary03328 screenB536700Rows03200_03328 :=
  screenB536700Block03200_03264.append screenB536700Block03264_03328

def screenB536700Rows03072_03328 : List CellEndpoint := screenB536700Rows03072_03200++screenB536700Rows03200_03328
theorem screenB536700Block03072_03328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary03328 screenB536700Rows03072_03328 :=
  screenB536700Block03072_03200.append screenB536700Block03200_03328

def screenB536700Rows03328_03392 : List CellEndpoint := screenB536700Rows03328_03360++screenB536700Rows03360_03392
theorem screenB536700Block03328_03392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03328 screenB536700Boundary03392 screenB536700Rows03328_03392 :=
  screenB536700Block03328_03360.append screenB536700Block03360_03392

def screenB536700Rows03392_03456 : List CellEndpoint := screenB536700Rows03392_03424++screenB536700Rows03424_03456
theorem screenB536700Block03392_03456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03392 screenB536700Boundary03456 screenB536700Rows03392_03456 :=
  screenB536700Block03392_03424.append screenB536700Block03424_03456

def screenB536700Rows03328_03456 : List CellEndpoint := screenB536700Rows03328_03392++screenB536700Rows03392_03456
theorem screenB536700Block03328_03456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03328 screenB536700Boundary03456 screenB536700Rows03328_03456 :=
  screenB536700Block03328_03392.append screenB536700Block03392_03456

def screenB536700Rows03456_03520 : List CellEndpoint := screenB536700Rows03456_03488++screenB536700Rows03488_03520
theorem screenB536700Block03456_03520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03456 screenB536700Boundary03520 screenB536700Rows03456_03520 :=
  screenB536700Block03456_03488.append screenB536700Block03488_03520

def screenB536700Rows03520_03584 : List CellEndpoint := screenB536700Rows03520_03552++screenB536700Rows03552_03584
theorem screenB536700Block03520_03584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03520 screenB536700Boundary03584 screenB536700Rows03520_03584 :=
  screenB536700Block03520_03552.append screenB536700Block03552_03584

def screenB536700Rows03456_03584 : List CellEndpoint := screenB536700Rows03456_03520++screenB536700Rows03520_03584
theorem screenB536700Block03456_03584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03456 screenB536700Boundary03584 screenB536700Rows03456_03584 :=
  screenB536700Block03456_03520.append screenB536700Block03520_03584

def screenB536700Rows03328_03584 : List CellEndpoint := screenB536700Rows03328_03456++screenB536700Rows03456_03584
theorem screenB536700Block03328_03584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03328 screenB536700Boundary03584 screenB536700Rows03328_03584 :=
  screenB536700Block03328_03456.append screenB536700Block03456_03584

def screenB536700Rows03072_03584 : List CellEndpoint := screenB536700Rows03072_03328++screenB536700Rows03328_03584
theorem screenB536700Block03072_03584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary03584 screenB536700Rows03072_03584 :=
  screenB536700Block03072_03328.append screenB536700Block03328_03584

def screenB536700Rows03584_03648 : List CellEndpoint := screenB536700Rows03584_03616++screenB536700Rows03616_03648
theorem screenB536700Block03584_03648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03584 screenB536700Boundary03648 screenB536700Rows03584_03648 :=
  screenB536700Block03584_03616.append screenB536700Block03616_03648

def screenB536700Rows03648_03712 : List CellEndpoint := screenB536700Rows03648_03680++screenB536700Rows03680_03712
theorem screenB536700Block03648_03712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03648 screenB536700Boundary03712 screenB536700Rows03648_03712 :=
  screenB536700Block03648_03680.append screenB536700Block03680_03712

def screenB536700Rows03584_03712 : List CellEndpoint := screenB536700Rows03584_03648++screenB536700Rows03648_03712
theorem screenB536700Block03584_03712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03584 screenB536700Boundary03712 screenB536700Rows03584_03712 :=
  screenB536700Block03584_03648.append screenB536700Block03648_03712

def screenB536700Rows03712_03776 : List CellEndpoint := screenB536700Rows03712_03744++screenB536700Rows03744_03776
theorem screenB536700Block03712_03776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03712 screenB536700Boundary03776 screenB536700Rows03712_03776 :=
  screenB536700Block03712_03744.append screenB536700Block03744_03776

def screenB536700Rows03776_03840 : List CellEndpoint := screenB536700Rows03776_03808++screenB536700Rows03808_03840
theorem screenB536700Block03776_03840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03776 screenB536700Boundary03840 screenB536700Rows03776_03840 :=
  screenB536700Block03776_03808.append screenB536700Block03808_03840

def screenB536700Rows03712_03840 : List CellEndpoint := screenB536700Rows03712_03776++screenB536700Rows03776_03840
theorem screenB536700Block03712_03840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03712 screenB536700Boundary03840 screenB536700Rows03712_03840 :=
  screenB536700Block03712_03776.append screenB536700Block03776_03840

def screenB536700Rows03584_03840 : List CellEndpoint := screenB536700Rows03584_03712++screenB536700Rows03712_03840
theorem screenB536700Block03584_03840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03584 screenB536700Boundary03840 screenB536700Rows03584_03840 :=
  screenB536700Block03584_03712.append screenB536700Block03712_03840

def screenB536700Rows03840_03904 : List CellEndpoint := screenB536700Rows03840_03872++screenB536700Rows03872_03904
theorem screenB536700Block03840_03904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03840 screenB536700Boundary03904 screenB536700Rows03840_03904 :=
  screenB536700Block03840_03872.append screenB536700Block03872_03904

def screenB536700Rows03904_03968 : List CellEndpoint := screenB536700Rows03904_03936++screenB536700Rows03936_03968
theorem screenB536700Block03904_03968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03904 screenB536700Boundary03968 screenB536700Rows03904_03968 :=
  screenB536700Block03904_03936.append screenB536700Block03936_03968

def screenB536700Rows03840_03968 : List CellEndpoint := screenB536700Rows03840_03904++screenB536700Rows03904_03968
theorem screenB536700Block03840_03968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03840 screenB536700Boundary03968 screenB536700Rows03840_03968 :=
  screenB536700Block03840_03904.append screenB536700Block03904_03968

def screenB536700Rows03968_04032 : List CellEndpoint := screenB536700Rows03968_04000++screenB536700Rows04000_04032
theorem screenB536700Block03968_04032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03968 screenB536700Boundary04032 screenB536700Rows03968_04032 :=
  screenB536700Block03968_04000.append screenB536700Block04000_04032

def screenB536700Rows04032_04096 : List CellEndpoint := screenB536700Rows04032_04064++screenB536700Rows04064_04096
theorem screenB536700Block04032_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04032 screenB536700Boundary04096 screenB536700Rows04032_04096 :=
  screenB536700Block04032_04064.append screenB536700Block04064_04096

def screenB536700Rows03968_04096 : List CellEndpoint := screenB536700Rows03968_04032++screenB536700Rows04032_04096
theorem screenB536700Block03968_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03968 screenB536700Boundary04096 screenB536700Rows03968_04096 :=
  screenB536700Block03968_04032.append screenB536700Block04032_04096

def screenB536700Rows03840_04096 : List CellEndpoint := screenB536700Rows03840_03968++screenB536700Rows03968_04096
theorem screenB536700Block03840_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03840 screenB536700Boundary04096 screenB536700Rows03840_04096 :=
  screenB536700Block03840_03968.append screenB536700Block03968_04096

def screenB536700Rows03584_04096 : List CellEndpoint := screenB536700Rows03584_03840++screenB536700Rows03840_04096
theorem screenB536700Block03584_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03584 screenB536700Boundary04096 screenB536700Rows03584_04096 :=
  screenB536700Block03584_03840.append screenB536700Block03840_04096

def screenB536700Rows03072_04096 : List CellEndpoint := screenB536700Rows03072_03584++screenB536700Rows03584_04096
theorem screenB536700Block03072_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03072 screenB536700Boundary04096 screenB536700Rows03072_04096 :=
  screenB536700Block03072_03584.append screenB536700Block03584_04096

end V8.RealModel.ScreenGrid
