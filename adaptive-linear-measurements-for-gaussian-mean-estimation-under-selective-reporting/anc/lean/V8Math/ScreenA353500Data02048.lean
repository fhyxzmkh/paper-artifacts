import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows02048_02080 : List CellEndpoint := [
  ⟨4375001,4609123⟩,
  ⟨4374788,4608920⟩,
  ⟨4374575,4608717⟩,
  ⟨4374363,4608514⟩,
  ⟨4374150,4608312⟩,
  ⟨4373937,4608109⟩,
  ⟨4373725,4607906⟩,
  ⟨4373513,4607704⟩,
  ⟨4373301,4607502⟩,
  ⟨4373088,4607299⟩,
  ⟨4372876,4607097⟩,
  ⟨4372664,4606895⟩,
  ⟨4372453,4606693⟩,
  ⟨4372241,4606491⟩,
  ⟨4372029,4606289⟩,
  ⟨4371818,4606087⟩,
  ⟨4371606,4605886⟩,
  ⟨4371395,4605684⟩,
  ⟨4371184,4605483⟩,
  ⟨4370972,4605281⟩,
  ⟨4370761,4605080⟩,
  ⟨4370550,4604879⟩,
  ⟨4370339,4604678⟩,
  ⟨4370128,4604477⟩,
  ⟨4369918,4604276⟩,
  ⟨4369707,4604075⟩,
  ⟨4369497,4603874⟩,
  ⟨4369286,4603673⟩,
  ⟨4369076,4603473⟩,
  ⟨4368866,4603272⟩,
  ⟨4368655,4603072⟩,
  ⟨4368445,4602872⟩
]

theorem screenA353500Block02048_02080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary02080 screenA353500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2048 screenA353500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02080_02112 : List CellEndpoint := [
  ⟨4368235,4602671⟩,
  ⟨4368025,4602471⟩,
  ⟨4367816,4602271⟩,
  ⟨4367606,4602071⟩,
  ⟨4367396,4601871⟩,
  ⟨4367187,4601672⟩,
  ⟨4366977,4601472⟩,
  ⟨4366768,4601272⟩,
  ⟨4366559,4601073⟩,
  ⟨4366349,4600873⟩,
  ⟨4366140,4600674⟩,
  ⟨4365931,4600475⟩,
  ⟨4365723,4600275⟩,
  ⟨4365514,4600076⟩,
  ⟨4365305,4599877⟩,
  ⟨4365096,4599678⟩,
  ⟨4364888,4599480⟩,
  ⟨4364679,4599281⟩,
  ⟨4364471,4599082⟩,
  ⟨4364263,4598884⟩,
  ⟨4364055,4598685⟩,
  ⟨4363847,4598487⟩,
  ⟨4363639,4598288⟩,
  ⟨4363431,4598090⟩,
  ⟨4363223,4597892⟩,
  ⟨4363015,4597694⟩,
  ⟨4362807,4597496⟩,
  ⟨4362600,4597298⟩,
  ⟨4362392,4597100⟩,
  ⟨4362185,4596903⟩,
  ⟨4361978,4596705⟩,
  ⟨4361771,4596507⟩
]

theorem screenA353500Block02080_02112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02080 screenA353500Boundary02112 screenA353500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2080 screenA353500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02112_02144 : List CellEndpoint := [
  ⟨4361564,4596310⟩,
  ⟨4361357,4596113⟩,
  ⟨4361150,4595915⟩,
  ⟨4360943,4595718⟩,
  ⟨4360736,4595521⟩,
  ⟨4360529,4595324⟩,
  ⟨4360323,4595127⟩,
  ⟨4360116,4594930⟩,
  ⟨4359910,4594733⟩,
  ⟨4359704,4594537⟩,
  ⟨4359497,4594340⟩,
  ⟨4359291,4594144⟩,
  ⟨4359085,4593947⟩,
  ⟨4358879,4593751⟩,
  ⟨4358674,4593555⟩,
  ⟨4358468,4593358⟩,
  ⟨4358262,4593162⟩,
  ⟨4358056,4592966⟩,
  ⟨4357851,4592770⟩,
  ⟨4357646,4592575⟩,
  ⟨4357440,4592379⟩,
  ⟨4357235,4592183⟩,
  ⟨4357030,4591987⟩,
  ⟨4356825,4591792⟩,
  ⟨4356620,4591597⟩,
  ⟨4356415,4591401⟩,
  ⟨4356210,4591206⟩,
  ⟨4356005,4591011⟩,
  ⟨4355801,4590816⟩,
  ⟨4355596,4590621⟩,
  ⟨4355392,4590426⟩,
  ⟨4355187,4590231⟩
]

theorem screenA353500Block02112_02144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02112 screenA353500Boundary02144 screenA353500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2112 screenA353500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02144_02176 : List CellEndpoint := [
  ⟨4354983,4590036⟩,
  ⟨4354779,4589842⟩,
  ⟨4354575,4589647⟩,
  ⟨4354371,4589452⟩,
  ⟨4354167,4589258⟩,
  ⟨4353963,4589064⟩,
  ⟨4353759,4588869⟩,
  ⟨4353555,4588675⟩,
  ⟨4353352,4588481⟩,
  ⟨4353148,4588287⟩,
  ⟨4352945,4588093⟩,
  ⟨4352742,4587899⟩,
  ⟨4352538,4587706⟩,
  ⟨4352335,4587512⟩,
  ⟨4352132,4587318⟩,
  ⟨4351929,4587125⟩,
  ⟨4351726,4586931⟩,
  ⟨4351523,4586738⟩,
  ⟨4351320,4586545⟩,
  ⟨4351118,4586352⟩,
  ⟨4350915,4586159⟩,
  ⟨4350713,4585966⟩,
  ⟨4350510,4585773⟩,
  ⟨4350308,4585580⟩,
  ⟨4350106,4585387⟩,
  ⟨4349904,4585194⟩,
  ⟨4349702,4585002⟩,
  ⟨4349500,4584809⟩,
  ⟨4349298,4584617⟩,
  ⟨4349096,4584424⟩,
  ⟨4348894,4584232⟩,
  ⟨4348693,4584040⟩
]

theorem screenA353500Block02144_02176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02144 screenA353500Boundary02176 screenA353500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2144 screenA353500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02176_02208 : List CellEndpoint := [
  ⟨4348491,4583848⟩,
  ⟨4348289,4583656⟩,
  ⟨4348088,4583464⟩,
  ⟨4347887,4583272⟩,
  ⟨4347686,4583080⟩,
  ⟨4347484,4582888⟩,
  ⟨4347283,4582697⟩,
  ⟨4347082,4582505⟩,
  ⟨4346881,4582314⟩,
  ⟨4346681,4582122⟩,
  ⟨4346480,4581931⟩,
  ⟨4346279,4581740⟩,
  ⟨4346079,4581549⟩,
  ⟨4345878,4581357⟩,
  ⟨4345678,4581166⟩,
  ⟨4345478,4580976⟩,
  ⟨4345277,4580785⟩,
  ⟨4345077,4580594⟩,
  ⟨4344877,4580403⟩,
  ⟨4344677,4580213⟩,
  ⟨4344477,4580022⟩,
  ⟨4344277,4579832⟩,
  ⟨4344078,4579641⟩,
  ⟨4343878,4579451⟩,
  ⟨4343679,4579261⟩,
  ⟨4343479,4579071⟩,
  ⟨4343280,4578881⟩,
  ⟨4343080,4578691⟩,
  ⟨4342881,4578501⟩,
  ⟨4342682,4578311⟩,
  ⟨4342483,4578121⟩,
  ⟨4342284,4577932⟩
]

theorem screenA353500Block02176_02208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02176 screenA353500Boundary02208 screenA353500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2176 screenA353500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02208_02240 : List CellEndpoint := [
  ⟨4342085,4577742⟩,
  ⟨4341886,4577553⟩,
  ⟨4341687,4577363⟩,
  ⟨4341489,4577174⟩,
  ⟨4341290,4576985⟩,
  ⟨4341092,4576795⟩,
  ⟨4340893,4576606⟩,
  ⟨4340695,4576417⟩,
  ⟨4340497,4576228⟩,
  ⟨4340298,4576039⟩,
  ⟨4340100,4575851⟩,
  ⟨4339902,4575662⟩,
  ⟨4339704,4575473⟩,
  ⟨4339507,4575285⟩,
  ⟨4339309,4575096⟩,
  ⟨4339111,4574908⟩,
  ⟨4338914,4574720⟩,
  ⟨4338716,4574531⟩,
  ⟨4338519,4574343⟩,
  ⟨4338321,4574155⟩,
  ⟨4338124,4573967⟩,
  ⟨4337927,4573779⟩,
  ⟨4337730,4573591⟩,
  ⟨4337532,4573403⟩,
  ⟨4337336,4573216⟩,
  ⟨4337139,4573028⟩,
  ⟨4336942,4572841⟩,
  ⟨4336745,4572653⟩,
  ⟨4336548,4572466⟩,
  ⟨4336352,4572278⟩,
  ⟨4336155,4572091⟩,
  ⟨4335959,4571904⟩
]

theorem screenA353500Block02208_02240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02208 screenA353500Boundary02240 screenA353500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2208 screenA353500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02240_02272 : List CellEndpoint := [
  ⟨4335763,4571717⟩,
  ⟨4335566,4571530⟩,
  ⟨4335370,4571343⟩,
  ⟨4335174,4571156⟩,
  ⟨4334978,4570969⟩,
  ⟨4334782,4570783⟩,
  ⟨4334586,4570596⟩,
  ⟨4334391,4570409⟩,
  ⟨4334195,4570223⟩,
  ⟨4333999,4570036⟩,
  ⟨4333804,4569850⟩,
  ⟨4333608,4569664⟩,
  ⟨4333413,4569478⟩,
  ⟨4333218,4569292⟩,
  ⟨4333022,4569106⟩,
  ⟨4332827,4568920⟩,
  ⟨4332632,4568734⟩,
  ⟨4332437,4568548⟩,
  ⟨4332242,4568362⟩,
  ⟨4332047,4568177⟩,
  ⟨4331853,4567991⟩,
  ⟨4331658,4567805⟩,
  ⟨4331463,4567620⟩,
  ⟨4331269,4567435⟩,
  ⟨4331074,4567249⟩,
  ⟨4330880,4567064⟩,
  ⟨4330686,4566879⟩,
  ⟨4330492,4566694⟩,
  ⟨4330297,4566509⟩,
  ⟨4330103,4566324⟩,
  ⟨4329909,4566139⟩,
  ⟨4329716,4565955⟩
]

theorem screenA353500Block02240_02272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02240 screenA353500Boundary02272 screenA353500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2240 screenA353500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02272_02304 : List CellEndpoint := [
  ⟨4329522,4565770⟩,
  ⟨4329328,4565585⟩,
  ⟨4329134,4565401⟩,
  ⟨4328941,4565216⟩,
  ⟨4328747,4565032⟩,
  ⟨4328554,4564848⟩,
  ⟨4328360,4564663⟩,
  ⟨4328167,4564479⟩,
  ⟨4327974,4564295⟩,
  ⟨4327781,4564111⟩,
  ⟨4327588,4563927⟩,
  ⟨4327395,4563743⟩,
  ⟨4327202,4563560⟩,
  ⟨4327009,4563376⟩,
  ⟨4326816,4563192⟩,
  ⟨4326624,4563009⟩,
  ⟨4326431,4562825⟩,
  ⟨4326239,4562642⟩,
  ⟨4326046,4562458⟩,
  ⟨4325854,4562275⟩,
  ⟨4325661,4562092⟩,
  ⟨4325469,4561909⟩,
  ⟨4325277,4561726⟩,
  ⟨4325085,4561543⟩,
  ⟨4324893,4561360⟩,
  ⟨4324701,4561177⟩,
  ⟨4324509,4560994⟩,
  ⟨4324318,4560812⟩,
  ⟨4324126,4560629⟩,
  ⟨4323934,4560446⟩,
  ⟨4323743,4560264⟩,
  ⟨4323551,4560082⟩
]

theorem screenA353500Block02272_02304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02272 screenA353500Boundary02304 screenA353500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2272 screenA353500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02304_02336 : List CellEndpoint := [
  ⟨4323360,4559899⟩,
  ⟨4323169,4559717⟩,
  ⟨4322977,4559535⟩,
  ⟨4322786,4559353⟩,
  ⟨4322595,4559171⟩,
  ⟨4322404,4558989⟩,
  ⟨4322213,4558807⟩,
  ⟨4322022,4558625⟩,
  ⟨4321832,4558443⟩,
  ⟨4321641,4558262⟩,
  ⟨4321450,4558080⟩,
  ⟨4321260,4557898⟩,
  ⟨4321069,4557717⟩,
  ⟨4320879,4557536⟩,
  ⟨4320689,4557354⟩,
  ⟨4320498,4557173⟩,
  ⟨4320308,4556992⟩,
  ⟨4320118,4556811⟩,
  ⟨4319928,4556630⟩,
  ⟨4319738,4556449⟩,
  ⟨4319548,4556268⟩,
  ⟨4319358,4556087⟩,
  ⟨4319169,4555906⟩,
  ⟨4318979,4555726⟩,
  ⟨4318789,4555545⟩,
  ⟨4318600,4555364⟩,
  ⟨4318410,4555184⟩,
  ⟨4318221,4555004⟩,
  ⟨4318032,4554823⟩,
  ⟨4317843,4554643⟩,
  ⟨4317653,4554463⟩,
  ⟨4317464,4554283⟩
]

theorem screenA353500Block02304_02336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02304 screenA353500Boundary02336 screenA353500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2304 screenA353500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02336_02368 : List CellEndpoint := [
  ⟨4317275,4554103⟩,
  ⟨4317086,4553923⟩,
  ⟨4316898,4553743⟩,
  ⟨4316709,4553563⟩,
  ⟨4316520,4553383⟩,
  ⟨4316331,4553203⟩,
  ⟨4316143,4553024⟩,
  ⟨4315954,4552844⟩,
  ⟨4315766,4552665⟩,
  ⟨4315578,4552485⟩,
  ⟨4315389,4552306⟩,
  ⟨4315201,4552127⟩,
  ⟨4315013,4551948⟩,
  ⟨4314825,4551768⟩,
  ⟨4314637,4551589⟩,
  ⟨4314449,4551410⟩,
  ⟨4314261,4551232⟩,
  ⟨4314073,4551053⟩,
  ⟨4313886,4550874⟩,
  ⟨4313698,4550695⟩,
  ⟨4313511,4550517⟩,
  ⟨4313323,4550338⟩,
  ⟨4313136,4550159⟩,
  ⟨4312948,4549981⟩,
  ⟨4312761,4549803⟩,
  ⟨4312574,4549624⟩,
  ⟨4312387,4549446⟩,
  ⟨4312200,4549268⟩,
  ⟨4312013,4549090⟩,
  ⟨4311826,4548912⟩,
  ⟨4311639,4548734⟩,
  ⟨4311452,4548556⟩
]

theorem screenA353500Block02336_02368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02336 screenA353500Boundary02368 screenA353500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2336 screenA353500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02368_02400 : List CellEndpoint := [
  ⟨4311266,4548378⟩,
  ⟨4311079,4548201⟩,
  ⟨4310893,4548023⟩,
  ⟨4310706,4547845⟩,
  ⟨4310520,4547668⟩,
  ⟨4310333,4547490⟩,
  ⟨4310147,4547313⟩,
  ⟨4309961,4547135⟩,
  ⟨4309775,4546958⟩,
  ⟨4309589,4546781⟩,
  ⟨4309403,4546604⟩,
  ⟨4309217,4546427⟩,
  ⟨4309031,4546250⟩,
  ⟨4308845,4546073⟩,
  ⟨4308660,4545896⟩,
  ⟨4308474,4545719⟩,
  ⟨4308288,4545543⟩,
  ⟨4308103,4545366⟩,
  ⟨4307918,4545189⟩,
  ⟨4307732,4545013⟩,
  ⟨4307547,4544836⟩,
  ⟨4307362,4544660⟩,
  ⟨4307177,4544484⟩,
  ⟨4306992,4544307⟩,
  ⟨4306807,4544131⟩,
  ⟨4306622,4543955⟩,
  ⟨4306437,4543779⟩,
  ⟨4306252,4543603⟩,
  ⟨4306067,4543427⟩,
  ⟨4305883,4543251⟩,
  ⟨4305698,4543076⟩,
  ⟨4305514,4542900⟩
]

theorem screenA353500Block02368_02400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02368 screenA353500Boundary02400 screenA353500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2368 screenA353500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02400_02432 : List CellEndpoint := [
  ⟨4305329,4542724⟩,
  ⟨4305145,4542549⟩,
  ⟨4304961,4542373⟩,
  ⟨4304776,4542198⟩,
  ⟨4304592,4542022⟩,
  ⟨4304408,4541847⟩,
  ⟨4304224,4541672⟩,
  ⟨4304040,4541497⟩,
  ⟨4303856,4541321⟩,
  ⟨4303673,4541146⟩,
  ⟨4303489,4540971⟩,
  ⟨4303305,4540797⟩,
  ⟨4303122,4540622⟩,
  ⟨4302938,4540447⟩,
  ⟨4302755,4540272⟩,
  ⟨4302571,4540098⟩,
  ⟨4302388,4539923⟩,
  ⟨4302205,4539748⟩,
  ⟨4302021,4539574⟩,
  ⟨4301838,4539400⟩,
  ⟨4301655,4539225⟩,
  ⟨4301472,4539051⟩,
  ⟨4301289,4538877⟩,
  ⟨4301107,4538703⟩,
  ⟨4300924,4538529⟩,
  ⟨4300741,4538355⟩,
  ⟨4300558,4538181⟩,
  ⟨4300376,4538007⟩,
  ⟨4300193,4537833⟩,
  ⟨4300011,4537659⟩,
  ⟨4299829,4537486⟩,
  ⟨4299646,4537312⟩
]

theorem screenA353500Block02400_02432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02400 screenA353500Boundary02432 screenA353500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2400 screenA353500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02432_02464 : List CellEndpoint := [
  ⟨4299464,4537139⟩,
  ⟨4299282,4536965⟩,
  ⟨4299100,4536792⟩,
  ⟨4298918,4536619⟩,
  ⟨4298736,4536445⟩,
  ⟨4298554,4536272⟩,
  ⟨4298372,4536099⟩,
  ⟨4298190,4535926⟩,
  ⟨4298009,4535753⟩,
  ⟨4297827,4535580⟩,
  ⟨4297645,4535407⟩,
  ⟨4297464,4535234⟩,
  ⟨4297283,4535061⟩,
  ⟨4297101,4534889⟩,
  ⟨4296920,4534716⟩,
  ⟨4296739,4534544⟩,
  ⟨4296558,4534371⟩,
  ⟨4296376,4534199⟩,
  ⟨4296195,4534026⟩,
  ⟨4296015,4533854⟩,
  ⟨4295834,4533682⟩,
  ⟨4295653,4533510⟩,
  ⟨4295472,4533338⟩,
  ⟨4295291,4533165⟩,
  ⟨4295111,4532994⟩,
  ⟨4294930,4532822⟩,
  ⟨4294750,4532650⟩,
  ⟨4294569,4532478⟩,
  ⟨4294389,4532306⟩,
  ⟨4294209,4532135⟩,
  ⟨4294028,4531963⟩,
  ⟨4293848,4531791⟩
]

theorem screenA353500Block02432_02464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02432 screenA353500Boundary02464 screenA353500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2432 screenA353500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02464_02496 : List CellEndpoint := [
  ⟨4293668,4531620⟩,
  ⟨4293488,4531449⟩,
  ⟨4293308,4531277⟩,
  ⟨4293128,4531106⟩,
  ⟨4292949,4530935⟩,
  ⟨4292769,4530764⟩,
  ⟨4292589,4530593⟩,
  ⟨4292410,4530422⟩,
  ⟨4292230,4530251⟩,
  ⟨4292050,4530080⟩,
  ⟨4291871,4529909⟩,
  ⟨4291692,4529738⟩,
  ⟨4291512,4529567⟩,
  ⟨4291333,4529397⟩,
  ⟨4291154,4529226⟩,
  ⟨4290975,4529056⟩,
  ⟨4290796,4528885⟩,
  ⟨4290617,4528715⟩,
  ⟨4290438,4528544⟩,
  ⟨4290259,4528374⟩,
  ⟨4290080,4528204⟩,
  ⟨4289902,4528034⟩,
  ⟨4289723,4527864⟩,
  ⟨4289545,4527694⟩,
  ⟨4289366,4527524⟩,
  ⟨4289188,4527354⟩,
  ⟨4289009,4527184⟩,
  ⟨4288831,4527014⟩,
  ⟨4288653,4526845⟩,
  ⟨4288474,4526675⟩,
  ⟨4288296,4526505⟩,
  ⟨4288118,4526336⟩
]

theorem screenA353500Block02464_02496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02464 screenA353500Boundary02496 screenA353500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2464 screenA353500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02496_02528 : List CellEndpoint := [
  ⟨4287940,4526166⟩,
  ⟨4287762,4525997⟩,
  ⟨4287584,4525828⟩,
  ⟨4287407,4525658⟩,
  ⟨4287229,4525489⟩,
  ⟨4287051,4525320⟩,
  ⟨4286874,4525151⟩,
  ⟨4286696,4524982⟩,
  ⟨4286519,4524813⟩,
  ⟨4286341,4524644⟩,
  ⟨4286164,4524475⟩,
  ⟨4285987,4524307⟩,
  ⟨4285809,4524138⟩,
  ⟨4285632,4523969⟩,
  ⟨4285455,4523801⟩,
  ⟨4285278,4523632⟩,
  ⟨4285101,4523464⟩,
  ⟨4284924,4523295⟩,
  ⟨4284747,4523127⟩,
  ⟨4284571,4522959⟩,
  ⟨4284394,4522790⟩,
  ⟨4284217,4522622⟩,
  ⟨4284041,4522454⟩,
  ⟨4283864,4522286⟩,
  ⟨4283688,4522118⟩,
  ⟨4283511,4521950⟩,
  ⟨4283335,4521782⟩,
  ⟨4283159,4521614⟩,
  ⟨4282983,4521447⟩,
  ⟨4282806,4521279⟩,
  ⟨4282630,4521111⟩,
  ⟨4282454,4520944⟩
]

theorem screenA353500Block02496_02528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02496 screenA353500Boundary02528 screenA353500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2496 screenA353500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02528_02560 : List CellEndpoint := [
  ⟨4282278,4520776⟩,
  ⟨4282102,4520609⟩,
  ⟨4281927,4520442⟩,
  ⟨4281751,4520274⟩,
  ⟨4281575,4520107⟩,
  ⟨4281400,4519940⟩,
  ⟨4281224,4519773⟩,
  ⟨4281048,4519606⟩,
  ⟨4280873,4519439⟩,
  ⟨4280698,4519272⟩,
  ⟨4280522,4519105⟩,
  ⟨4280347,4518938⟩,
  ⟨4280172,4518771⟩,
  ⟨4279997,4518604⟩,
  ⟨4279822,4518438⟩,
  ⟨4279647,4518271⟩,
  ⟨4279472,4518105⟩,
  ⟨4279297,4517938⟩,
  ⟨4279122,4517772⟩,
  ⟨4278947,4517605⟩,
  ⟨4278772,4517439⟩,
  ⟨4278598,4517273⟩,
  ⟨4278423,4517107⟩,
  ⟨4278249,4516941⟩,
  ⟨4278074,4516775⟩,
  ⟨4277900,4516609⟩,
  ⟨4277726,4516443⟩,
  ⟨4277551,4516277⟩,
  ⟨4277377,4516111⟩,
  ⟨4277203,4515945⟩,
  ⟨4277029,4515780⟩,
  ⟨4276855,4515614⟩
]

theorem screenA353500Block02528_02560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02528 screenA353500Boundary02560 screenA353500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2528 screenA353500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02048_02112 : List CellEndpoint := screenA353500Rows02048_02080++screenA353500Rows02080_02112
theorem screenA353500Block02048_02112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary02112 screenA353500Rows02048_02112 :=
  screenA353500Block02048_02080.append screenA353500Block02080_02112

def screenA353500Rows02112_02176 : List CellEndpoint := screenA353500Rows02112_02144++screenA353500Rows02144_02176
theorem screenA353500Block02112_02176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02112 screenA353500Boundary02176 screenA353500Rows02112_02176 :=
  screenA353500Block02112_02144.append screenA353500Block02144_02176

def screenA353500Rows02048_02176 : List CellEndpoint := screenA353500Rows02048_02112++screenA353500Rows02112_02176
theorem screenA353500Block02048_02176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary02176 screenA353500Rows02048_02176 :=
  screenA353500Block02048_02112.append screenA353500Block02112_02176

def screenA353500Rows02176_02240 : List CellEndpoint := screenA353500Rows02176_02208++screenA353500Rows02208_02240
theorem screenA353500Block02176_02240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02176 screenA353500Boundary02240 screenA353500Rows02176_02240 :=
  screenA353500Block02176_02208.append screenA353500Block02208_02240

def screenA353500Rows02240_02304 : List CellEndpoint := screenA353500Rows02240_02272++screenA353500Rows02272_02304
theorem screenA353500Block02240_02304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02240 screenA353500Boundary02304 screenA353500Rows02240_02304 :=
  screenA353500Block02240_02272.append screenA353500Block02272_02304

def screenA353500Rows02176_02304 : List CellEndpoint := screenA353500Rows02176_02240++screenA353500Rows02240_02304
theorem screenA353500Block02176_02304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02176 screenA353500Boundary02304 screenA353500Rows02176_02304 :=
  screenA353500Block02176_02240.append screenA353500Block02240_02304

def screenA353500Rows02048_02304 : List CellEndpoint := screenA353500Rows02048_02176++screenA353500Rows02176_02304
theorem screenA353500Block02048_02304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary02304 screenA353500Rows02048_02304 :=
  screenA353500Block02048_02176.append screenA353500Block02176_02304

def screenA353500Rows02304_02368 : List CellEndpoint := screenA353500Rows02304_02336++screenA353500Rows02336_02368
theorem screenA353500Block02304_02368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02304 screenA353500Boundary02368 screenA353500Rows02304_02368 :=
  screenA353500Block02304_02336.append screenA353500Block02336_02368

def screenA353500Rows02368_02432 : List CellEndpoint := screenA353500Rows02368_02400++screenA353500Rows02400_02432
theorem screenA353500Block02368_02432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02368 screenA353500Boundary02432 screenA353500Rows02368_02432 :=
  screenA353500Block02368_02400.append screenA353500Block02400_02432

def screenA353500Rows02304_02432 : List CellEndpoint := screenA353500Rows02304_02368++screenA353500Rows02368_02432
theorem screenA353500Block02304_02432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02304 screenA353500Boundary02432 screenA353500Rows02304_02432 :=
  screenA353500Block02304_02368.append screenA353500Block02368_02432

def screenA353500Rows02432_02496 : List CellEndpoint := screenA353500Rows02432_02464++screenA353500Rows02464_02496
theorem screenA353500Block02432_02496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02432 screenA353500Boundary02496 screenA353500Rows02432_02496 :=
  screenA353500Block02432_02464.append screenA353500Block02464_02496

def screenA353500Rows02496_02560 : List CellEndpoint := screenA353500Rows02496_02528++screenA353500Rows02528_02560
theorem screenA353500Block02496_02560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02496 screenA353500Boundary02560 screenA353500Rows02496_02560 :=
  screenA353500Block02496_02528.append screenA353500Block02528_02560

def screenA353500Rows02432_02560 : List CellEndpoint := screenA353500Rows02432_02496++screenA353500Rows02496_02560
theorem screenA353500Block02432_02560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02432 screenA353500Boundary02560 screenA353500Rows02432_02560 :=
  screenA353500Block02432_02496.append screenA353500Block02496_02560

def screenA353500Rows02304_02560 : List CellEndpoint := screenA353500Rows02304_02432++screenA353500Rows02432_02560
theorem screenA353500Block02304_02560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02304 screenA353500Boundary02560 screenA353500Rows02304_02560 :=
  screenA353500Block02304_02432.append screenA353500Block02432_02560

def screenA353500Rows02048_02560 : List CellEndpoint := screenA353500Rows02048_02304++screenA353500Rows02304_02560
theorem screenA353500Block02048_02560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary02560 screenA353500Rows02048_02560 :=
  screenA353500Block02048_02304.append screenA353500Block02304_02560

end V8.RealModel.ScreenGrid
