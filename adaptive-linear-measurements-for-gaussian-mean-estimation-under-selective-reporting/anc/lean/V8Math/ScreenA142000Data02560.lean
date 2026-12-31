import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows02560_02592 : List CellEndpoint := [
  ⟨4057310,4307194⟩,
  ⟨4057127,4307021⟩,
  ⟨4056945,4306848⟩,
  ⟨4056763,4306676⟩,
  ⟨4056580,4306503⟩,
  ⟨4056398,4306330⟩,
  ⟨4056216,4306158⟩,
  ⟨4056034,4305985⟩,
  ⟨4055852,4305813⟩,
  ⟨4055670,4305641⟩,
  ⟨4055488,4305468⟩,
  ⟨4055307,4305296⟩,
  ⟨4055125,4305124⟩,
  ⟨4054943,4304952⟩,
  ⟨4054762,4304780⟩,
  ⟨4054580,4304608⟩,
  ⟨4054399,4304436⟩,
  ⟨4054217,4304264⟩,
  ⟨4054036,4304092⟩,
  ⟨4053855,4303920⟩,
  ⟨4053673,4303749⟩,
  ⟨4053492,4303577⟩,
  ⟨4053311,4303406⟩,
  ⟨4053130,4303234⟩,
  ⟨4052949,4303063⟩,
  ⟨4052768,4302891⟩,
  ⟨4052587,4302720⟩,
  ⟨4052407,4302549⟩,
  ⟨4052226,4302377⟩,
  ⟨4052045,4302206⟩,
  ⟨4051865,4302035⟩,
  ⟨4051684,4301864⟩
]

theorem screenA142000Block02560_02592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02560 screenA142000Boundary02592 screenA142000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2560 screenA142000Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02592_02624 : List CellEndpoint := [
  ⟨4051504,4301693⟩,
  ⟨4051323,4301522⟩,
  ⟨4051143,4301351⟩,
  ⟨4050963,4301181⟩,
  ⟨4050782,4301010⟩,
  ⟨4050602,4300839⟩,
  ⟨4050422,4300669⟩,
  ⟨4050242,4300498⟩,
  ⟨4050062,4300328⟩,
  ⟨4049882,4300157⟩,
  ⟨4049702,4299987⟩,
  ⟨4049523,4299817⟩,
  ⟨4049343,4299646⟩,
  ⟨4049163,4299476⟩,
  ⟨4048984,4299306⟩,
  ⟨4048804,4299136⟩,
  ⟨4048625,4298966⟩,
  ⟨4048445,4298796⟩,
  ⟨4048266,4298626⟩,
  ⟨4048087,4298456⟩,
  ⟨4047907,4298286⟩,
  ⟨4047728,4298117⟩,
  ⟨4047549,4297947⟩,
  ⟨4047370,4297777⟩,
  ⟨4047191,4297608⟩,
  ⟨4047012,4297438⟩,
  ⟨4046833,4297269⟩,
  ⟨4046654,4297100⟩,
  ⟨4046476,4296930⟩,
  ⟨4046297,4296761⟩,
  ⟨4046118,4296592⟩,
  ⟨4045940,4296423⟩
]

theorem screenA142000Block02592_02624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02592 screenA142000Boundary02624 screenA142000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2592 screenA142000Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02624_02656 : List CellEndpoint := [
  ⟨4045761,4296254⟩,
  ⟨4045583,4296085⟩,
  ⟨4045405,4295916⟩,
  ⟨4045226,4295747⟩,
  ⟨4045048,4295578⟩,
  ⟨4044870,4295409⟩,
  ⟨4044692,4295240⟩,
  ⟨4044514,4295072⟩,
  ⟨4044336,4294903⟩,
  ⟨4044158,4294735⟩,
  ⟨4043980,4294566⟩,
  ⟨4043802,4294398⟩,
  ⟨4043624,4294229⟩,
  ⟨4043446,4294061⟩,
  ⟨4043269,4293893⟩,
  ⟨4043091,4293724⟩,
  ⟨4042914,4293556⟩,
  ⟨4042736,4293388⟩,
  ⟨4042559,4293220⟩,
  ⟨4042381,4293052⟩,
  ⟨4042204,4292884⟩,
  ⟨4042027,4292716⟩,
  ⟨4041850,4292549⟩,
  ⟨4041673,4292381⟩,
  ⟨4041496,4292213⟩,
  ⟨4041319,4292046⟩,
  ⟨4041142,4291878⟩,
  ⟨4040965,4291710⟩,
  ⟨4040788,4291543⟩,
  ⟨4040611,4291376⟩,
  ⟨4040435,4291208⟩,
  ⟨4040258,4291041⟩
]

theorem screenA142000Block02624_02656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02624 screenA142000Boundary02656 screenA142000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2624 screenA142000Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02656_02688 : List CellEndpoint := [
  ⟨4040081,4290874⟩,
  ⟨4039905,4290707⟩,
  ⟨4039728,4290539⟩,
  ⟨4039552,4290372⟩,
  ⟨4039376,4290205⟩,
  ⟨4039199,4290038⟩,
  ⟨4039023,4289872⟩,
  ⟨4038847,4289705⟩,
  ⟨4038671,4289538⟩,
  ⟨4038495,4289371⟩,
  ⟨4038319,4289205⟩,
  ⟨4038143,4289038⟩,
  ⟨4037967,4288871⟩,
  ⟨4037791,4288705⟩,
  ⟨4037616,4288538⟩,
  ⟨4037440,4288372⟩,
  ⟨4037264,4288206⟩,
  ⟨4037089,4288040⟩,
  ⟨4036913,4287873⟩,
  ⟨4036738,4287707⟩,
  ⟨4036562,4287541⟩,
  ⟨4036387,4287375⟩,
  ⟨4036212,4287209⟩,
  ⟨4036037,4287043⟩,
  ⟨4035861,4286877⟩,
  ⟨4035686,4286711⟩,
  ⟨4035511,4286546⟩,
  ⟨4035336,4286380⟩,
  ⟨4035161,4286214⟩,
  ⟨4034987,4286049⟩,
  ⟨4034812,4285883⟩,
  ⟨4034637,4285718⟩
]

theorem screenA142000Block02656_02688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02656 screenA142000Boundary02688 screenA142000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2656 screenA142000Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02688_02720 : List CellEndpoint := [
  ⟨4034462,4285552⟩,
  ⟨4034288,4285387⟩,
  ⟨4034113,4285222⟩,
  ⟨4033939,4285056⟩,
  ⟨4033764,4284891⟩,
  ⟨4033590,4284726⟩,
  ⟨4033415,4284561⟩,
  ⟨4033241,4284396⟩,
  ⟨4033067,4284231⟩,
  ⟨4032893,4284066⟩,
  ⟨4032719,4283901⟩,
  ⟨4032545,4283736⟩,
  ⟨4032371,4283571⟩,
  ⟨4032197,4283407⟩,
  ⟨4032023,4283242⟩,
  ⟨4031849,4283078⟩,
  ⟨4031675,4282913⟩,
  ⟨4031502,4282748⟩,
  ⟨4031328,4282584⟩,
  ⟨4031154,4282420⟩,
  ⟨4030981,4282255⟩,
  ⟨4030807,4282091⟩,
  ⟨4030634,4281927⟩,
  ⟨4030461,4281763⟩,
  ⟨4030287,4281599⟩,
  ⟨4030114,4281435⟩,
  ⟨4029941,4281271⟩,
  ⟨4029768,4281107⟩,
  ⟨4029595,4280943⟩,
  ⟨4029422,4280779⟩,
  ⟨4029249,4280615⟩,
  ⟨4029076,4280451⟩
]

theorem screenA142000Block02688_02720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02688 screenA142000Boundary02720 screenA142000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2688 screenA142000Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02720_02752 : List CellEndpoint := [
  ⟨4028903,4280288⟩,
  ⟨4028730,4280124⟩,
  ⟨4028557,4279961⟩,
  ⟨4028385,4279797⟩,
  ⟨4028212,4279634⟩,
  ⟨4028039,4279470⟩,
  ⟨4027867,4279307⟩,
  ⟨4027695,4279144⟩,
  ⟨4027522,4278980⟩,
  ⟨4027350,4278817⟩,
  ⟨4027177,4278654⟩,
  ⟨4027005,4278491⟩,
  ⟨4026833,4278328⟩,
  ⟨4026661,4278165⟩,
  ⟨4026489,4278002⟩,
  ⟨4026317,4277839⟩,
  ⟨4026145,4277677⟩,
  ⟨4025973,4277514⟩,
  ⟨4025801,4277351⟩,
  ⟨4025630,4277189⟩,
  ⟨4025458,4277026⟩,
  ⟨4025286,4276863⟩,
  ⟨4025115,4276701⟩,
  ⟨4024943,4276539⟩,
  ⟨4024771,4276376⟩,
  ⟨4024600,4276214⟩,
  ⟨4024429,4276052⟩,
  ⟨4024257,4275889⟩,
  ⟨4024086,4275727⟩,
  ⟨4023915,4275565⟩,
  ⟨4023744,4275403⟩,
  ⟨4023573,4275241⟩
]

theorem screenA142000Block02720_02752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02720 screenA142000Boundary02752 screenA142000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2720 screenA142000Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02752_02784 : List CellEndpoint := [
  ⟨4023402,4275079⟩,
  ⟨4023231,4274917⟩,
  ⟨4023060,4274755⟩,
  ⟨4022889,4274594⟩,
  ⟨4022718,4274432⟩,
  ⟨4022547,4274270⟩,
  ⟨4022376,4274109⟩,
  ⟨4022206,4273947⟩,
  ⟨4022035,4273786⟩,
  ⟨4021865,4273624⟩,
  ⟨4021694,4273463⟩,
  ⟨4021524,4273301⟩,
  ⟨4021353,4273140⟩,
  ⟨4021183,4272979⟩,
  ⟨4021013,4272818⟩,
  ⟨4020842,4272656⟩,
  ⟨4020672,4272495⟩,
  ⟨4020502,4272334⟩,
  ⟨4020332,4272173⟩,
  ⟨4020162,4272012⟩,
  ⟨4019992,4271851⟩,
  ⟨4019822,4271691⟩,
  ⟨4019652,4271530⟩,
  ⟨4019483,4271369⟩,
  ⟨4019313,4271208⟩,
  ⟨4019143,4271048⟩,
  ⟨4018974,4270887⟩,
  ⟨4018804,4270727⟩,
  ⟨4018635,4270566⟩,
  ⟨4018465,4270406⟩,
  ⟨4018296,4270246⟩,
  ⟨4018126,4270085⟩
]

theorem screenA142000Block02752_02784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02752 screenA142000Boundary02784 screenA142000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2752 screenA142000Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02784_02816 : List CellEndpoint := [
  ⟨4017957,4269925⟩,
  ⟨4017788,4269765⟩,
  ⟨4017619,4269605⟩,
  ⟨4017450,4269445⟩,
  ⟨4017280,4269284⟩,
  ⟨4017111,4269124⟩,
  ⟨4016942,4268965⟩,
  ⟨4016774,4268805⟩,
  ⟨4016605,4268645⟩,
  ⟨4016436,4268485⟩,
  ⟨4016267,4268325⟩,
  ⟨4016098,4268166⟩,
  ⟨4015930,4268006⟩,
  ⟨4015761,4267846⟩,
  ⟨4015593,4267687⟩,
  ⟨4015424,4267527⟩,
  ⟨4015256,4267368⟩,
  ⟨4015087,4267209⟩,
  ⟨4014919,4267049⟩,
  ⟨4014751,4266890⟩,
  ⟨4014583,4266731⟩,
  ⟨4014414,4266572⟩,
  ⟨4014246,4266412⟩,
  ⟨4014078,4266253⟩,
  ⟨4013910,4266094⟩,
  ⟨4013742,4265935⟩,
  ⟨4013574,4265777⟩,
  ⟨4013407,4265618⟩,
  ⟨4013239,4265459⟩,
  ⟨4013071,4265300⟩,
  ⟨4012903,4265141⟩,
  ⟨4012736,4264983⟩
]

theorem screenA142000Block02784_02816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02784 screenA142000Boundary02816 screenA142000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2784 screenA142000Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02816_02848 : List CellEndpoint := [
  ⟨4012568,4264824⟩,
  ⟨4012401,4264666⟩,
  ⟨4012233,4264507⟩,
  ⟨4012066,4264349⟩,
  ⟨4011899,4264190⟩,
  ⟨4011731,4264032⟩,
  ⟨4011564,4263874⟩,
  ⟨4011397,4263715⟩,
  ⟨4011230,4263557⟩,
  ⟨4011063,4263399⟩,
  ⟨4010895,4263241⟩,
  ⟨4010728,4263083⟩,
  ⟨4010562,4262925⟩,
  ⟨4010395,4262767⟩,
  ⟨4010228,4262609⟩,
  ⟨4010061,4262451⟩,
  ⟨4009894,4262293⟩,
  ⟨4009728,4262136⟩,
  ⟨4009561,4261978⟩,
  ⟨4009394,4261820⟩,
  ⟨4009228,4261663⟩,
  ⟨4009062,4261505⟩,
  ⟨4008895,4261348⟩,
  ⟨4008729,4261190⟩,
  ⟨4008562,4261033⟩,
  ⟨4008396,4260875⟩,
  ⟨4008230,4260718⟩,
  ⟨4008064,4260561⟩,
  ⟨4007898,4260404⟩,
  ⟨4007732,4260247⟩,
  ⟨4007566,4260090⟩,
  ⟨4007400,4259932⟩
]

theorem screenA142000Block02816_02848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02816 screenA142000Boundary02848 screenA142000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2816 screenA142000Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02848_02880 : List CellEndpoint := [
  ⟨4007234,4259775⟩,
  ⟨4007068,4259619⟩,
  ⟨4006902,4259462⟩,
  ⟨4006737,4259305⟩,
  ⟨4006571,4259148⟩,
  ⟨4006405,4258991⟩,
  ⟨4006240,4258835⟩,
  ⟨4006074,4258678⟩,
  ⟨4005909,4258521⟩,
  ⟨4005743,4258365⟩,
  ⟨4005578,4258208⟩,
  ⟨4005413,4258052⟩,
  ⟨4005247,4257895⟩,
  ⟨4005082,4257739⟩,
  ⟨4004917,4257583⟩,
  ⟨4004752,4257427⟩,
  ⟨4004587,4257270⟩,
  ⟨4004422,4257114⟩,
  ⟨4004257,4256958⟩,
  ⟨4004092,4256802⟩,
  ⟨4003927,4256646⟩,
  ⟨4003762,4256490⟩,
  ⟨4003597,4256334⟩,
  ⟨4003433,4256178⟩,
  ⟨4003268,4256023⟩,
  ⟨4003104,4255867⟩,
  ⟨4002939,4255711⟩,
  ⟨4002774,4255555⟩,
  ⟨4002610,4255400⟩,
  ⟨4002446,4255244⟩,
  ⟨4002281,4255089⟩,
  ⟨4002117,4254933⟩
]

theorem screenA142000Block02848_02880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02848 screenA142000Boundary02880 screenA142000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2848 screenA142000Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02880_02912 : List CellEndpoint := [
  ⟨4001953,4254778⟩,
  ⟨4001789,4254622⟩,
  ⟨4001624,4254467⟩,
  ⟨4001460,4254312⟩,
  ⟨4001296,4254157⟩,
  ⟨4001132,4254002⟩,
  ⟨4000968,4253846⟩,
  ⟨4000805,4253691⟩,
  ⟨4000641,4253536⟩,
  ⟨4000477,4253381⟩,
  ⟨4000313,4253226⟩,
  ⟨4000149,4253071⟩,
  ⟨3999986,4252917⟩,
  ⟨3999822,4252762⟩,
  ⟨3999659,4252607⟩,
  ⟨3999495,4252452⟩,
  ⟨3999332,4252298⟩,
  ⟨3999168,4252143⟩,
  ⟨3999005,4251989⟩,
  ⟨3998842,4251834⟩,
  ⟨3998679,4251680⟩,
  ⟨3998515,4251525⟩,
  ⟨3998352,4251371⟩,
  ⟨3998189,4251217⟩,
  ⟨3998026,4251062⟩,
  ⟨3997863,4250908⟩,
  ⟨3997700,4250754⟩,
  ⟨3997537,4250600⟩,
  ⟨3997375,4250446⟩,
  ⟨3997212,4250292⟩,
  ⟨3997049,4250138⟩,
  ⟨3996886,4249984⟩
]

theorem screenA142000Block02880_02912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02880 screenA142000Boundary02912 screenA142000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2880 screenA142000Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02912_02944 : List CellEndpoint := [
  ⟨3996724,4249830⟩,
  ⟨3996561,4249676⟩,
  ⟨3996399,4249523⟩,
  ⟨3996236,4249369⟩,
  ⟨3996074,4249215⟩,
  ⟨3995911,4249062⟩,
  ⟨3995749,4248908⟩,
  ⟨3995587,4248754⟩,
  ⟨3995425,4248601⟩,
  ⟨3995262,4248447⟩,
  ⟨3995100,4248294⟩,
  ⟨3994938,4248141⟩,
  ⟨3994776,4247987⟩,
  ⟨3994614,4247834⟩,
  ⟨3994452,4247681⟩,
  ⟨3994290,4247528⟩,
  ⟨3994129,4247375⟩,
  ⟨3993967,4247222⟩,
  ⟨3993805,4247069⟩,
  ⟨3993643,4246916⟩,
  ⟨3993482,4246763⟩,
  ⟨3993320,4246610⟩,
  ⟨3993159,4246457⟩,
  ⟨3992997,4246304⟩,
  ⟨3992836,4246152⟩,
  ⟨3992674,4245999⟩,
  ⟨3992513,4245846⟩,
  ⟨3992352,4245694⟩,
  ⟨3992190,4245541⟩,
  ⟨3992029,4245389⟩,
  ⟨3991868,4245236⟩,
  ⟨3991707,4245084⟩
]

theorem screenA142000Block02912_02944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02912 screenA142000Boundary02944 screenA142000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2912 screenA142000Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02944_02976 : List CellEndpoint := [
  ⟨3991546,4244931⟩,
  ⟨3991385,4244779⟩,
  ⟨3991224,4244627⟩,
  ⟨3991063,4244475⟩,
  ⟨3990902,4244322⟩,
  ⟨3990741,4244170⟩,
  ⟨3990581,4244018⟩,
  ⟨3990420,4243866⟩,
  ⟨3990259,4243714⟩,
  ⟨3990099,4243562⟩,
  ⟨3989938,4243410⟩,
  ⟨3989778,4243259⟩,
  ⟨3989617,4243107⟩,
  ⟨3989457,4242955⟩,
  ⟨3989296,4242803⟩,
  ⟨3989136,4242652⟩,
  ⟨3988976,4242500⟩,
  ⟨3988816,4242348⟩,
  ⟨3988655,4242197⟩,
  ⟨3988495,4242045⟩,
  ⟨3988335,4241894⟩,
  ⟨3988175,4241743⟩,
  ⟨3988015,4241591⟩,
  ⟨3987855,4241440⟩,
  ⟨3987695,4241289⟩,
  ⟨3987535,4241138⟩,
  ⟨3987376,4240986⟩,
  ⟨3987216,4240835⟩,
  ⟨3987056,4240684⟩,
  ⟨3986897,4240533⟩,
  ⟨3986737,4240382⟩,
  ⟨3986577,4240231⟩
]

theorem screenA142000Block02944_02976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02944 screenA142000Boundary02976 screenA142000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2944 screenA142000Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02976_03008 : List CellEndpoint := [
  ⟨3986418,4240081⟩,
  ⟨3986258,4239930⟩,
  ⟨3986099,4239779⟩,
  ⟨3985940,4239628⟩,
  ⟨3985780,4239477⟩,
  ⟨3985621,4239327⟩,
  ⟨3985462,4239176⟩,
  ⟨3985303,4239026⟩,
  ⟨3985144,4238875⟩,
  ⟨3984985,4238725⟩,
  ⟨3984826,4238574⟩,
  ⟨3984667,4238424⟩,
  ⟨3984508,4238274⟩,
  ⟨3984349,4238123⟩,
  ⟨3984190,4237973⟩,
  ⟨3984031,4237823⟩,
  ⟨3983872,4237673⟩,
  ⟨3983714,4237523⟩,
  ⟨3983555,4237373⟩,
  ⟨3983396,4237223⟩,
  ⟨3983238,4237073⟩,
  ⟨3983079,4236923⟩,
  ⟨3982921,4236773⟩,
  ⟨3982763,4236623⟩,
  ⟨3982604,4236473⟩,
  ⟨3982446,4236323⟩,
  ⟨3982288,4236174⟩,
  ⟨3982129,4236024⟩,
  ⟨3981971,4235874⟩,
  ⟨3981813,4235725⟩,
  ⟨3981655,4235575⟩,
  ⟨3981497,4235426⟩
]

theorem screenA142000Block02976_03008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02976 screenA142000Boundary03008 screenA142000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2976 screenA142000Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03008_03040 : List CellEndpoint := [
  ⟨3981339,4235277⟩,
  ⟨3981181,4235127⟩,
  ⟨3981023,4234978⟩,
  ⟨3980865,4234829⟩,
  ⟨3980707,4234679⟩,
  ⟨3980550,4234530⟩,
  ⟨3980392,4234381⟩,
  ⟨3980234,4234232⟩,
  ⟨3980077,4234083⟩,
  ⟨3979919,4233934⟩,
  ⟨3979762,4233785⟩,
  ⟨3979604,4233636⟩,
  ⟨3979447,4233487⟩,
  ⟨3979289,4233338⟩,
  ⟨3979132,4233189⟩,
  ⟨3978975,4233041⟩,
  ⟨3978818,4232892⟩,
  ⟨3978660,4232743⟩,
  ⟨3978503,4232595⟩,
  ⟨3978346,4232446⟩,
  ⟨3978189,4232297⟩,
  ⟨3978032,4232149⟩,
  ⟨3977875,4232000⟩,
  ⟨3977718,4231852⟩,
  ⟨3977561,4231704⟩,
  ⟨3977404,4231555⟩,
  ⟨3977248,4231407⟩,
  ⟨3977091,4231259⟩,
  ⟨3976934,4231111⟩,
  ⟨3976778,4230963⟩,
  ⟨3976621,4230815⟩,
  ⟨3976464,4230666⟩
]

theorem screenA142000Block03008_03040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03008 screenA142000Boundary03040 screenA142000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3008 screenA142000Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03040_03072 : List CellEndpoint := [
  ⟨3976308,4230518⟩,
  ⟨3976152,4230371⟩,
  ⟨3975995,4230223⟩,
  ⟨3975839,4230075⟩,
  ⟨3975682,4229927⟩,
  ⟨3975526,4229779⟩,
  ⟨3975370,4229631⟩,
  ⟨3975214,4229484⟩,
  ⟨3975058,4229336⟩,
  ⟨3974901,4229188⟩,
  ⟨3974745,4229041⟩,
  ⟨3974589,4228893⟩,
  ⟨3974433,4228746⟩,
  ⟨3974278,4228598⟩,
  ⟨3974122,4228451⟩,
  ⟨3973966,4228304⟩,
  ⟨3973810,4228156⟩,
  ⟨3973654,4228009⟩,
  ⟨3973499,4227862⟩,
  ⟨3973343,4227715⟩,
  ⟨3973188,4227568⟩,
  ⟨3973032,4227421⟩,
  ⟨3972876,4227274⟩,
  ⟨3972721,4227127⟩,
  ⟨3972566,4226980⟩,
  ⟨3972410,4226833⟩,
  ⟨3972255,4226686⟩,
  ⟨3972100,4226539⟩,
  ⟨3971944,4226392⟩,
  ⟨3971789,4226245⟩,
  ⟨3971634,4226099⟩,
  ⟨3971479,4225952⟩
]

theorem screenA142000Block03040_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03040 screenA142000Boundary03072 screenA142000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3040 screenA142000Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02560_02624 : List CellEndpoint := screenA142000Rows02560_02592++screenA142000Rows02592_02624
theorem screenA142000Block02560_02624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02560 screenA142000Boundary02624 screenA142000Rows02560_02624 :=
  screenA142000Block02560_02592.append screenA142000Block02592_02624

def screenA142000Rows02624_02688 : List CellEndpoint := screenA142000Rows02624_02656++screenA142000Rows02656_02688
theorem screenA142000Block02624_02688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02624 screenA142000Boundary02688 screenA142000Rows02624_02688 :=
  screenA142000Block02624_02656.append screenA142000Block02656_02688

def screenA142000Rows02560_02688 : List CellEndpoint := screenA142000Rows02560_02624++screenA142000Rows02624_02688
theorem screenA142000Block02560_02688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02560 screenA142000Boundary02688 screenA142000Rows02560_02688 :=
  screenA142000Block02560_02624.append screenA142000Block02624_02688

def screenA142000Rows02688_02752 : List CellEndpoint := screenA142000Rows02688_02720++screenA142000Rows02720_02752
theorem screenA142000Block02688_02752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02688 screenA142000Boundary02752 screenA142000Rows02688_02752 :=
  screenA142000Block02688_02720.append screenA142000Block02720_02752

def screenA142000Rows02752_02816 : List CellEndpoint := screenA142000Rows02752_02784++screenA142000Rows02784_02816
theorem screenA142000Block02752_02816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02752 screenA142000Boundary02816 screenA142000Rows02752_02816 :=
  screenA142000Block02752_02784.append screenA142000Block02784_02816

def screenA142000Rows02688_02816 : List CellEndpoint := screenA142000Rows02688_02752++screenA142000Rows02752_02816
theorem screenA142000Block02688_02816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02688 screenA142000Boundary02816 screenA142000Rows02688_02816 :=
  screenA142000Block02688_02752.append screenA142000Block02752_02816

def screenA142000Rows02560_02816 : List CellEndpoint := screenA142000Rows02560_02688++screenA142000Rows02688_02816
theorem screenA142000Block02560_02816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02560 screenA142000Boundary02816 screenA142000Rows02560_02816 :=
  screenA142000Block02560_02688.append screenA142000Block02688_02816

def screenA142000Rows02816_02880 : List CellEndpoint := screenA142000Rows02816_02848++screenA142000Rows02848_02880
theorem screenA142000Block02816_02880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02816 screenA142000Boundary02880 screenA142000Rows02816_02880 :=
  screenA142000Block02816_02848.append screenA142000Block02848_02880

def screenA142000Rows02880_02944 : List CellEndpoint := screenA142000Rows02880_02912++screenA142000Rows02912_02944
theorem screenA142000Block02880_02944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02880 screenA142000Boundary02944 screenA142000Rows02880_02944 :=
  screenA142000Block02880_02912.append screenA142000Block02912_02944

def screenA142000Rows02816_02944 : List CellEndpoint := screenA142000Rows02816_02880++screenA142000Rows02880_02944
theorem screenA142000Block02816_02944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02816 screenA142000Boundary02944 screenA142000Rows02816_02944 :=
  screenA142000Block02816_02880.append screenA142000Block02880_02944

def screenA142000Rows02944_03008 : List CellEndpoint := screenA142000Rows02944_02976++screenA142000Rows02976_03008
theorem screenA142000Block02944_03008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02944 screenA142000Boundary03008 screenA142000Rows02944_03008 :=
  screenA142000Block02944_02976.append screenA142000Block02976_03008

def screenA142000Rows03008_03072 : List CellEndpoint := screenA142000Rows03008_03040++screenA142000Rows03040_03072
theorem screenA142000Block03008_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03008 screenA142000Boundary03072 screenA142000Rows03008_03072 :=
  screenA142000Block03008_03040.append screenA142000Block03040_03072

def screenA142000Rows02944_03072 : List CellEndpoint := screenA142000Rows02944_03008++screenA142000Rows03008_03072
theorem screenA142000Block02944_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02944 screenA142000Boundary03072 screenA142000Rows02944_03072 :=
  screenA142000Block02944_03008.append screenA142000Block03008_03072

def screenA142000Rows02816_03072 : List CellEndpoint := screenA142000Rows02816_02944++screenA142000Rows02944_03072
theorem screenA142000Block02816_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02816 screenA142000Boundary03072 screenA142000Rows02816_03072 :=
  screenA142000Block02816_02944.append screenA142000Block02944_03072

def screenA142000Rows02560_03072 : List CellEndpoint := screenA142000Rows02560_02816++screenA142000Rows02816_03072
theorem screenA142000Block02560_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02560 screenA142000Boundary03072 screenA142000Rows02560_03072 :=
  screenA142000Block02560_02816.append screenA142000Block02816_03072

end V8.RealModel.ScreenGrid
