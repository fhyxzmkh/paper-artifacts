import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows02560_02592 : List CellEndpoint := [
  ⟨4109574,4356723⟩,
  ⟨4109394,4356552⟩,
  ⟨4109214,4356381⟩,
  ⟨4109034,4356210⟩,
  ⟨4108853,4356039⟩,
  ⟨4108673,4355869⟩,
  ⟨4108493,4355698⟩,
  ⟨4108313,4355527⟩,
  ⟨4108134,4355356⟩,
  ⟨4107954,4355186⟩,
  ⟨4107774,4355015⟩,
  ⟨4107594,4354845⟩,
  ⟨4107415,4354675⟩,
  ⟨4107235,4354504⟩,
  ⟨4107056,4354334⟩,
  ⟨4106876,4354164⟩,
  ⟨4106697,4353994⟩,
  ⟨4106517,4353824⟩,
  ⟨4106338,4353654⟩,
  ⟨4106159,4353484⟩,
  ⟨4105980,4353314⟩,
  ⟨4105801,4353144⟩,
  ⟨4105622,4352974⟩,
  ⟨4105443,4352804⟩,
  ⟨4105264,4352635⟩,
  ⟨4105085,4352465⟩,
  ⟨4104906,4352296⟩,
  ⟨4104728,4352126⟩,
  ⟨4104549,4351957⟩,
  ⟨4104371,4351787⟩,
  ⟨4104192,4351618⟩,
  ⟨4104014,4351449⟩
]

theorem screenA175400Block02560_02592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02560 screenA175400Boundary02592 screenA175400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2560 screenA175400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02592_02624 : List CellEndpoint := [
  ⟨4103835,4351280⟩,
  ⟨4103657,4351110⟩,
  ⟨4103479,4350941⟩,
  ⟨4103300,4350772⟩,
  ⟨4103122,4350603⟩,
  ⟨4102944,4350435⟩,
  ⟨4102766,4350266⟩,
  ⟨4102588,4350097⟩,
  ⟨4102410,4349928⟩,
  ⟨4102233,4349760⟩,
  ⟨4102055,4349591⟩,
  ⟨4101877,4349422⟩,
  ⟨4101699,4349254⟩,
  ⟨4101522,4349086⟩,
  ⟨4101344,4348917⟩,
  ⟨4101167,4348749⟩,
  ⟨4100990,4348581⟩,
  ⟨4100812,4348412⟩,
  ⟨4100635,4348244⟩,
  ⟨4100458,4348076⟩,
  ⟨4100281,4347908⟩,
  ⟨4100103,4347740⟩,
  ⟨4099926,4347572⟩,
  ⟨4099749,4347405⟩,
  ⟨4099573,4347237⟩,
  ⟨4099396,4347069⟩,
  ⟨4099219,4346901⟩,
  ⟨4099042,4346734⟩,
  ⟨4098865,4346566⟩,
  ⟨4098689,4346399⟩,
  ⟨4098512,4346231⟩,
  ⟨4098336,4346064⟩
]

theorem screenA175400Block02592_02624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02592 screenA175400Boundary02624 screenA175400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2592 screenA175400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02624_02656 : List CellEndpoint := [
  ⟨4098159,4345897⟩,
  ⟨4097983,4345729⟩,
  ⟨4097807,4345562⟩,
  ⟨4097631,4345395⟩,
  ⟨4097454,4345228⟩,
  ⟨4097278,4345061⟩,
  ⟨4097102,4344894⟩,
  ⟨4096926,4344727⟩,
  ⟨4096750,4344560⟩,
  ⟨4096574,4344394⟩,
  ⟨4096398,4344227⟩,
  ⟨4096223,4344060⟩,
  ⟨4096047,4343894⟩,
  ⟨4095871,4343727⟩,
  ⟨4095696,4343560⟩,
  ⟨4095520,4343394⟩,
  ⟨4095345,4343228⟩,
  ⟨4095169,4343061⟩,
  ⟨4094994,4342895⟩,
  ⟨4094819,4342729⟩,
  ⟨4094643,4342563⟩,
  ⟨4094468,4342397⟩,
  ⟨4094293,4342230⟩,
  ⟨4094118,4342064⟩,
  ⟨4093943,4341899⟩,
  ⟨4093768,4341733⟩,
  ⟨4093593,4341567⟩,
  ⟨4093419,4341401⟩,
  ⟨4093244,4341235⟩,
  ⟨4093069,4341070⟩,
  ⟨4092894,4340904⟩,
  ⟨4092720,4340739⟩
]

theorem screenA175400Block02624_02656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02624 screenA175400Boundary02656 screenA175400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2624 screenA175400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02656_02688 : List CellEndpoint := [
  ⟨4092545,4340573⟩,
  ⟨4092371,4340408⟩,
  ⟨4092196,4340242⟩,
  ⟨4092022,4340077⟩,
  ⟨4091848,4339912⟩,
  ⟨4091674,4339747⟩,
  ⟨4091499,4339581⟩,
  ⟨4091325,4339416⟩,
  ⟨4091151,4339251⟩,
  ⟨4090977,4339086⟩,
  ⟨4090803,4338921⟩,
  ⟨4090630,4338757⟩,
  ⟨4090456,4338592⟩,
  ⟨4090282,4338427⟩,
  ⟨4090108,4338262⟩,
  ⟨4089935,4338098⟩,
  ⟨4089761,4337933⟩,
  ⟨4089588,4337769⟩,
  ⟨4089414,4337604⟩,
  ⟨4089241,4337440⟩,
  ⟨4089067,4337275⟩,
  ⟨4088894,4337111⟩,
  ⟨4088721,4336947⟩,
  ⟨4088548,4336783⟩,
  ⟨4088374,4336618⟩,
  ⟨4088201,4336454⟩,
  ⟨4088028,4336290⟩,
  ⟨4087855,4336126⟩,
  ⟨4087683,4335963⟩,
  ⟨4087510,4335799⟩,
  ⟨4087337,4335635⟩,
  ⟨4087164,4335471⟩
]

theorem screenA175400Block02656_02688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02656 screenA175400Boundary02688 screenA175400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2656 screenA175400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02688_02720 : List CellEndpoint := [
  ⟨4086992,4335307⟩,
  ⟨4086819,4335144⟩,
  ⟨4086646,4334980⟩,
  ⟨4086474,4334817⟩,
  ⟨4086302,4334653⟩,
  ⟨4086129,4334490⟩,
  ⟨4085957,4334326⟩,
  ⟨4085785,4334163⟩,
  ⟨4085612,4334000⟩,
  ⟨4085440,4333837⟩,
  ⟨4085268,4333674⟩,
  ⟨4085096,4333510⟩,
  ⟨4084924,4333347⟩,
  ⟨4084752,4333184⟩,
  ⟨4084580,4333022⟩,
  ⟨4084409,4332859⟩,
  ⟨4084237,4332696⟩,
  ⟨4084065,4332533⟩,
  ⟨4083894,4332370⟩,
  ⟨4083722,4332208⟩,
  ⟨4083551,4332045⟩,
  ⟨4083379,4331883⟩,
  ⟨4083208,4331720⟩,
  ⟨4083036,4331558⟩,
  ⟨4082865,4331395⟩,
  ⟨4082694,4331233⟩,
  ⟨4082523,4331071⟩,
  ⟨4082352,4330909⟩,
  ⟨4082181,4330746⟩,
  ⟨4082010,4330584⟩,
  ⟨4081839,4330422⟩,
  ⟨4081668,4330260⟩
]

theorem screenA175400Block02688_02720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02688 screenA175400Boundary02720 screenA175400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2688 screenA175400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02720_02752 : List CellEndpoint := [
  ⟨4081497,4330098⟩,
  ⟨4081326,4329936⟩,
  ⟨4081155,4329775⟩,
  ⟨4080985,4329613⟩,
  ⟨4080814,4329451⟩,
  ⟨4080644,4329289⟩,
  ⟨4080473,4329128⟩,
  ⟨4080303,4328966⟩,
  ⟨4080132,4328805⟩,
  ⟨4079962,4328643⟩,
  ⟨4079792,4328482⟩,
  ⟨4079621,4328320⟩,
  ⟨4079451,4328159⟩,
  ⟨4079281,4327998⟩,
  ⟨4079111,4327837⟩,
  ⟨4078941,4327676⟩,
  ⟨4078771,4327514⟩,
  ⟨4078601,4327353⟩,
  ⟨4078432,4327192⟩,
  ⟨4078262,4327032⟩,
  ⟨4078092,4326871⟩,
  ⟨4077922,4326710⟩,
  ⟨4077753,4326549⟩,
  ⟨4077583,4326388⟩,
  ⟨4077414,4326228⟩,
  ⟨4077244,4326067⟩,
  ⟨4077075,4325907⟩,
  ⟨4076906,4325746⟩,
  ⟨4076736,4325586⟩,
  ⟨4076567,4325425⟩,
  ⟨4076398,4325265⟩,
  ⟨4076229,4325105⟩
]

theorem screenA175400Block02720_02752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02720 screenA175400Boundary02752 screenA175400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2720 screenA175400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02752_02784 : List CellEndpoint := [
  ⟨4076060,4324944⟩,
  ⟨4075891,4324784⟩,
  ⟨4075722,4324624⟩,
  ⟨4075553,4324464⟩,
  ⟨4075384,4324304⟩,
  ⟨4075215,4324144⟩,
  ⟨4075047,4323984⟩,
  ⟨4074878,4323824⟩,
  ⟨4074709,4323664⟩,
  ⟨4074541,4323505⟩,
  ⟨4074372,4323345⟩,
  ⟨4074204,4323185⟩,
  ⟨4074035,4323026⟩,
  ⟨4073867,4322866⟩,
  ⟨4073699,4322707⟩,
  ⟨4073531,4322547⟩,
  ⟨4073362,4322388⟩,
  ⟨4073194,4322228⟩,
  ⟨4073026,4322069⟩,
  ⟨4072858,4321910⟩,
  ⟨4072690,4321751⟩,
  ⟨4072522,4321592⟩,
  ⟨4072355,4321433⟩,
  ⟨4072187,4321274⟩,
  ⟨4072019,4321115⟩,
  ⟨4071851,4320956⟩,
  ⟨4071684,4320797⟩,
  ⟨4071516,4320638⟩,
  ⟨4071349,4320479⟩,
  ⟨4071181,4320320⟩,
  ⟨4071014,4320162⟩,
  ⟨4070846,4320003⟩
]

theorem screenA175400Block02752_02784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02752 screenA175400Boundary02784 screenA175400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2752 screenA175400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02784_02816 : List CellEndpoint := [
  ⟨4070679,4319845⟩,
  ⟨4070512,4319686⟩,
  ⟨4070345,4319528⟩,
  ⟨4070177,4319369⟩,
  ⟨4070010,4319211⟩,
  ⟨4069843,4319053⟩,
  ⟨4069676,4318894⟩,
  ⟨4069509,4318736⟩,
  ⟨4069343,4318578⟩,
  ⟨4069176,4318420⟩,
  ⟨4069009,4318262⟩,
  ⟨4068842,4318104⟩,
  ⟨4068676,4317946⟩,
  ⟨4068509,4317788⟩,
  ⟨4068342,4317630⟩,
  ⟨4068176,4317472⟩,
  ⟨4068009,4317315⟩,
  ⟨4067843,4317157⟩,
  ⟨4067677,4316999⟩,
  ⟨4067510,4316842⟩,
  ⟨4067344,4316684⟩,
  ⟨4067178,4316527⟩,
  ⟨4067012,4316369⟩,
  ⟨4066846,4316212⟩,
  ⟨4066680,4316054⟩,
  ⟨4066514,4315897⟩,
  ⟨4066348,4315740⟩,
  ⟨4066182,4315583⟩,
  ⟨4066016,4315426⟩,
  ⟨4065850,4315269⟩,
  ⟨4065685,4315112⟩,
  ⟨4065519,4314955⟩
]

theorem screenA175400Block02784_02816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02784 screenA175400Boundary02816 screenA175400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2784 screenA175400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02816_02848 : List CellEndpoint := [
  ⟨4065353,4314798⟩,
  ⟨4065188,4314641⟩,
  ⟨4065022,4314484⟩,
  ⟨4064857,4314327⟩,
  ⟨4064692,4314170⟩,
  ⟨4064526,4314014⟩,
  ⟨4064361,4313857⟩,
  ⟨4064196,4313701⟩,
  ⟨4064031,4313544⟩,
  ⟨4063865,4313388⟩,
  ⟨4063700,4313231⟩,
  ⟨4063535,4313075⟩,
  ⟨4063370,4312918⟩,
  ⟨4063205,4312762⟩,
  ⟨4063041,4312606⟩,
  ⟨4062876,4312450⟩,
  ⟨4062711,4312294⟩,
  ⟨4062546,4312138⟩,
  ⟨4062382,4311982⟩,
  ⟨4062217,4311826⟩,
  ⟨4062052,4311670⟩,
  ⟨4061888,4311514⟩,
  ⟨4061723,4311358⟩,
  ⟨4061559,4311202⟩,
  ⟨4061395,4311046⟩,
  ⟨4061230,4310891⟩,
  ⟨4061066,4310735⟩,
  ⟨4060902,4310580⟩,
  ⟨4060738,4310424⟩,
  ⟨4060574,4310269⟩,
  ⟨4060410,4310113⟩,
  ⟨4060246,4309958⟩
]

theorem screenA175400Block02816_02848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02816 screenA175400Boundary02848 screenA175400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2816 screenA175400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02848_02880 : List CellEndpoint := [
  ⟨4060082,4309802⟩,
  ⟨4059918,4309647⟩,
  ⟨4059754,4309492⟩,
  ⟨4059590,4309337⟩,
  ⟨4059427,4309182⟩,
  ⟨4059263,4309027⟩,
  ⟨4059099,4308872⟩,
  ⟨4058936,4308717⟩,
  ⟨4058772,4308562⟩,
  ⟨4058609,4308407⟩,
  ⟨4058445,4308252⟩,
  ⟨4058282,4308097⟩,
  ⟨4058119,4307942⟩,
  ⟨4057955,4307788⟩,
  ⟨4057792,4307633⟩,
  ⟨4057629,4307478⟩,
  ⟨4057466,4307324⟩,
  ⟨4057303,4307169⟩,
  ⟨4057140,4307015⟩,
  ⟨4056977,4306861⟩,
  ⟨4056814,4306706⟩,
  ⟨4056651,4306552⟩,
  ⟨4056488,4306398⟩,
  ⟨4056325,4306243⟩,
  ⟨4056163,4306089⟩,
  ⟨4056000,4305935⟩,
  ⟨4055838,4305781⟩,
  ⟨4055675,4305627⟩,
  ⟨4055512,4305473⟩,
  ⟨4055350,4305319⟩,
  ⟨4055188,4305165⟩,
  ⟨4055025,4305012⟩
]

theorem screenA175400Block02848_02880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02848 screenA175400Boundary02880 screenA175400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2848 screenA175400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02880_02912 : List CellEndpoint := [
  ⟨4054863,4304858⟩,
  ⟨4054701,4304704⟩,
  ⟨4054538,4304550⟩,
  ⟨4054376,4304397⟩,
  ⟨4054214,4304243⟩,
  ⟨4054052,4304090⟩,
  ⟨4053890,4303936⟩,
  ⟨4053728,4303783⟩,
  ⟨4053566,4303629⟩,
  ⟨4053404,4303476⟩,
  ⟨4053243,4303323⟩,
  ⟨4053081,4303170⟩,
  ⟨4052919,4303016⟩,
  ⟨4052758,4302863⟩,
  ⟨4052596,4302710⟩,
  ⟨4052434,4302557⟩,
  ⟨4052273,4302404⟩,
  ⟨4052111,4302251⟩,
  ⟨4051950,4302098⟩,
  ⟨4051789,4301945⟩,
  ⟨4051627,4301793⟩,
  ⟨4051466,4301640⟩,
  ⟨4051305,4301487⟩,
  ⟨4051144,4301335⟩,
  ⟨4050983,4301182⟩,
  ⟨4050822,4301029⟩,
  ⟨4050661,4300877⟩,
  ⟨4050500,4300724⟩,
  ⟨4050339,4300572⟩,
  ⟨4050178,4300420⟩,
  ⟨4050017,4300267⟩,
  ⟨4049856,4300115⟩
]

theorem screenA175400Block02880_02912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02880 screenA175400Boundary02912 screenA175400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2880 screenA175400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02912_02944 : List CellEndpoint := [
  ⟨4049696,4299963⟩,
  ⟨4049535,4299811⟩,
  ⟨4049374,4299658⟩,
  ⟨4049214,4299506⟩,
  ⟨4049053,4299354⟩,
  ⟨4048893,4299202⟩,
  ⟨4048733,4299050⟩,
  ⟨4048572,4298898⟩,
  ⟨4048412,4298747⟩,
  ⟨4048252,4298595⟩,
  ⟨4048091,4298443⟩,
  ⟨4047931,4298291⟩,
  ⟨4047771,4298140⟩,
  ⟨4047611,4297988⟩,
  ⟨4047451,4297836⟩,
  ⟨4047291,4297685⟩,
  ⟨4047131,4297533⟩,
  ⟨4046971,4297382⟩,
  ⟨4046811,4297231⟩,
  ⟨4046652,4297079⟩,
  ⟨4046492,4296928⟩,
  ⟨4046332,4296777⟩,
  ⟨4046173,4296626⟩,
  ⟨4046013,4296474⟩,
  ⟨4045854,4296323⟩,
  ⟨4045694,4296172⟩,
  ⟨4045535,4296021⟩,
  ⟨4045375,4295870⟩,
  ⟨4045216,4295719⟩,
  ⟨4045057,4295569⟩,
  ⟨4044897,4295418⟩,
  ⟨4044738,4295267⟩
]

theorem screenA175400Block02912_02944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02912 screenA175400Boundary02944 screenA175400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2912 screenA175400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02944_02976 : List CellEndpoint := [
  ⟨4044579,4295116⟩,
  ⟨4044420,4294965⟩,
  ⟨4044261,4294815⟩,
  ⟨4044102,4294664⟩,
  ⟨4043943,4294514⟩,
  ⟨4043784,4294363⟩,
  ⟨4043625,4294213⟩,
  ⟨4043466,4294062⟩,
  ⟨4043308,4293912⟩,
  ⟨4043149,4293762⟩,
  ⟨4042990,4293611⟩,
  ⟨4042832,4293461⟩,
  ⟨4042673,4293311⟩,
  ⟨4042515,4293161⟩,
  ⟨4042356,4293011⟩,
  ⟨4042198,4292861⟩,
  ⟨4042039,4292711⟩,
  ⟨4041881,4292561⟩,
  ⟨4041723,4292411⟩,
  ⟨4041565,4292261⟩,
  ⟨4041406,4292111⟩,
  ⟨4041248,4291961⟩,
  ⟨4041090,4291812⟩,
  ⟨4040932,4291662⟩,
  ⟨4040774,4291512⟩,
  ⟨4040616,4291363⟩,
  ⟨4040458,4291213⟩,
  ⟨4040301,4291064⟩,
  ⟨4040143,4290914⟩,
  ⟨4039985,4290765⟩,
  ⟨4039827,4290616⟩,
  ⟨4039670,4290466⟩
]

theorem screenA175400Block02944_02976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02944 screenA175400Boundary02976 screenA175400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2944 screenA175400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02976_03008 : List CellEndpoint := [
  ⟨4039512,4290317⟩,
  ⟨4039354,4290168⟩,
  ⟨4039197,4290019⟩,
  ⟨4039039,4289870⟩,
  ⟨4038882,4289720⟩,
  ⟨4038725,4289571⟩,
  ⟨4038567,4289422⟩,
  ⟨4038410,4289273⟩,
  ⟨4038253,4289125⟩,
  ⟨4038096,4288976⟩,
  ⟨4037939,4288827⟩,
  ⟨4037781,4288678⟩,
  ⟨4037624,4288529⟩,
  ⟨4037467,4288381⟩,
  ⟨4037310,4288232⟩,
  ⟨4037154,4288084⟩,
  ⟨4036997,4287935⟩,
  ⟨4036840,4287787⟩,
  ⟨4036683,4287638⟩,
  ⟨4036526,4287490⟩,
  ⟨4036370,4287341⟩,
  ⟨4036213,4287193⟩,
  ⟨4036057,4287045⟩,
  ⟨4035900,4286896⟩,
  ⟨4035744,4286748⟩,
  ⟨4035587,4286600⟩,
  ⟨4035431,4286452⟩,
  ⟨4035274,4286304⟩,
  ⟨4035118,4286156⟩,
  ⟨4034962,4286008⟩,
  ⟨4034806,4285860⟩,
  ⟨4034650,4285712⟩
]

theorem screenA175400Block02976_03008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02976 screenA175400Boundary03008 screenA175400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2976 screenA175400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03008_03040 : List CellEndpoint := [
  ⟨4034493,4285564⟩,
  ⟨4034337,4285417⟩,
  ⟨4034181,4285269⟩,
  ⟨4034025,4285121⟩,
  ⟨4033869,4284974⟩,
  ⟨4033714,4284826⟩,
  ⟨4033558,4284678⟩,
  ⟨4033402,4284531⟩,
  ⟨4033246,4284383⟩,
  ⟨4033091,4284236⟩,
  ⟨4032935,4284089⟩,
  ⟨4032779,4283941⟩,
  ⟨4032624,4283794⟩,
  ⟨4032468,4283647⟩,
  ⟨4032313,4283500⟩,
  ⟨4032157,4283352⟩,
  ⟨4032002,4283205⟩,
  ⟨4031847,4283058⟩,
  ⟨4031691,4282911⟩,
  ⟨4031536,4282764⟩,
  ⟨4031381,4282617⟩,
  ⟨4031226,4282470⟩,
  ⟨4031071,4282324⟩,
  ⟨4030916,4282177⟩,
  ⟨4030761,4282030⟩,
  ⟨4030606,4281883⟩,
  ⟨4030451,4281737⟩,
  ⟨4030296,4281590⟩,
  ⟨4030141,4281443⟩,
  ⟨4029986,4281297⟩,
  ⟨4029832,4281150⟩,
  ⟨4029677,4281004⟩
]

theorem screenA175400Block03008_03040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03008 screenA175400Boundary03040 screenA175400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3008 screenA175400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03040_03072 : List CellEndpoint := [
  ⟨4029522,4280857⟩,
  ⟨4029368,4280711⟩,
  ⟨4029213,4280565⟩,
  ⟨4029059,4280418⟩,
  ⟨4028904,4280272⟩,
  ⟨4028750,4280126⟩,
  ⟨4028595,4279980⟩,
  ⟨4028441,4279834⟩,
  ⟨4028287,4279688⟩,
  ⟨4028133,4279542⟩,
  ⟨4027978,4279396⟩,
  ⟨4027824,4279250⟩,
  ⟨4027670,4279104⟩,
  ⟨4027516,4278958⟩,
  ⟨4027362,4278812⟩,
  ⟨4027208,4278666⟩,
  ⟨4027054,4278521⟩,
  ⟨4026900,4278375⟩,
  ⟨4026747,4278229⟩,
  ⟨4026593,4278084⟩,
  ⟨4026439,4277938⟩,
  ⟨4026285,4277793⟩,
  ⟨4026132,4277647⟩,
  ⟨4025978,4277502⟩,
  ⟨4025825,4277356⟩,
  ⟨4025671,4277211⟩,
  ⟨4025518,4277066⟩,
  ⟨4025364,4276921⟩,
  ⟨4025211,4276775⟩,
  ⟨4025058,4276630⟩,
  ⟨4024904,4276485⟩,
  ⟨4024751,4276340⟩
]

theorem screenA175400Block03040_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03040 screenA175400Boundary03072 screenA175400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3040 screenA175400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02560_02624 : List CellEndpoint := screenA175400Rows02560_02592++screenA175400Rows02592_02624
theorem screenA175400Block02560_02624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02560 screenA175400Boundary02624 screenA175400Rows02560_02624 :=
  screenA175400Block02560_02592.append screenA175400Block02592_02624

def screenA175400Rows02624_02688 : List CellEndpoint := screenA175400Rows02624_02656++screenA175400Rows02656_02688
theorem screenA175400Block02624_02688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02624 screenA175400Boundary02688 screenA175400Rows02624_02688 :=
  screenA175400Block02624_02656.append screenA175400Block02656_02688

def screenA175400Rows02560_02688 : List CellEndpoint := screenA175400Rows02560_02624++screenA175400Rows02624_02688
theorem screenA175400Block02560_02688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02560 screenA175400Boundary02688 screenA175400Rows02560_02688 :=
  screenA175400Block02560_02624.append screenA175400Block02624_02688

def screenA175400Rows02688_02752 : List CellEndpoint := screenA175400Rows02688_02720++screenA175400Rows02720_02752
theorem screenA175400Block02688_02752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02688 screenA175400Boundary02752 screenA175400Rows02688_02752 :=
  screenA175400Block02688_02720.append screenA175400Block02720_02752

def screenA175400Rows02752_02816 : List CellEndpoint := screenA175400Rows02752_02784++screenA175400Rows02784_02816
theorem screenA175400Block02752_02816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02752 screenA175400Boundary02816 screenA175400Rows02752_02816 :=
  screenA175400Block02752_02784.append screenA175400Block02784_02816

def screenA175400Rows02688_02816 : List CellEndpoint := screenA175400Rows02688_02752++screenA175400Rows02752_02816
theorem screenA175400Block02688_02816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02688 screenA175400Boundary02816 screenA175400Rows02688_02816 :=
  screenA175400Block02688_02752.append screenA175400Block02752_02816

def screenA175400Rows02560_02816 : List CellEndpoint := screenA175400Rows02560_02688++screenA175400Rows02688_02816
theorem screenA175400Block02560_02816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02560 screenA175400Boundary02816 screenA175400Rows02560_02816 :=
  screenA175400Block02560_02688.append screenA175400Block02688_02816

def screenA175400Rows02816_02880 : List CellEndpoint := screenA175400Rows02816_02848++screenA175400Rows02848_02880
theorem screenA175400Block02816_02880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02816 screenA175400Boundary02880 screenA175400Rows02816_02880 :=
  screenA175400Block02816_02848.append screenA175400Block02848_02880

def screenA175400Rows02880_02944 : List CellEndpoint := screenA175400Rows02880_02912++screenA175400Rows02912_02944
theorem screenA175400Block02880_02944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02880 screenA175400Boundary02944 screenA175400Rows02880_02944 :=
  screenA175400Block02880_02912.append screenA175400Block02912_02944

def screenA175400Rows02816_02944 : List CellEndpoint := screenA175400Rows02816_02880++screenA175400Rows02880_02944
theorem screenA175400Block02816_02944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02816 screenA175400Boundary02944 screenA175400Rows02816_02944 :=
  screenA175400Block02816_02880.append screenA175400Block02880_02944

def screenA175400Rows02944_03008 : List CellEndpoint := screenA175400Rows02944_02976++screenA175400Rows02976_03008
theorem screenA175400Block02944_03008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02944 screenA175400Boundary03008 screenA175400Rows02944_03008 :=
  screenA175400Block02944_02976.append screenA175400Block02976_03008

def screenA175400Rows03008_03072 : List CellEndpoint := screenA175400Rows03008_03040++screenA175400Rows03040_03072
theorem screenA175400Block03008_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03008 screenA175400Boundary03072 screenA175400Rows03008_03072 :=
  screenA175400Block03008_03040.append screenA175400Block03040_03072

def screenA175400Rows02944_03072 : List CellEndpoint := screenA175400Rows02944_03008++screenA175400Rows03008_03072
theorem screenA175400Block02944_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02944 screenA175400Boundary03072 screenA175400Rows02944_03072 :=
  screenA175400Block02944_03008.append screenA175400Block03008_03072

def screenA175400Rows02816_03072 : List CellEndpoint := screenA175400Rows02816_02944++screenA175400Rows02944_03072
theorem screenA175400Block02816_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02816 screenA175400Boundary03072 screenA175400Rows02816_03072 :=
  screenA175400Block02816_02944.append screenA175400Block02944_03072

def screenA175400Rows02560_03072 : List CellEndpoint := screenA175400Rows02560_02816++screenA175400Rows02816_03072
theorem screenA175400Block02560_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02560 screenA175400Boundary03072 screenA175400Rows02560_03072 :=
  screenA175400Block02560_02816.append screenA175400Block02816_03072

end V8.RealModel.ScreenGrid
