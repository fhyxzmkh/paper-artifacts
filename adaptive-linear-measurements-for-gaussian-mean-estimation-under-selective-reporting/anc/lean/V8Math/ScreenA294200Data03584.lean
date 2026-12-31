import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows03584_03616 : List CellEndpoint := [
  ⟨4078875,4327575⟩,
  ⟨4078746,4327452⟩,
  ⟨4078616,4327329⟩,
  ⟨4078486,4327206⟩,
  ⟨4078357,4327083⟩,
  ⟨4078227,4326961⟩,
  ⟨4078098,4326838⟩,
  ⟨4077968,4326715⟩,
  ⟨4077839,4326592⟩,
  ⟨4077709,4326470⟩,
  ⟨4077580,4326347⟩,
  ⟨4077450,4326224⟩,
  ⟨4077321,4326102⟩,
  ⟨4077192,4325979⟩,
  ⟨4077063,4325857⟩,
  ⟨4076933,4325734⟩,
  ⟨4076804,4325612⟩,
  ⟨4076675,4325489⟩,
  ⟨4076546,4325367⟩,
  ⟨4076417,4325245⟩,
  ⟨4076288,4325122⟩,
  ⟨4076158,4325000⟩,
  ⟨4076029,4324878⟩,
  ⟨4075900,4324755⟩,
  ⟨4075772,4324633⟩,
  ⟨4075643,4324511⟩,
  ⟨4075514,4324389⟩,
  ⟨4075385,4324267⟩,
  ⟨4075256,4324145⟩,
  ⟨4075127,4324022⟩,
  ⟨4074998,4323900⟩,
  ⟨4074870,4323778⟩
]

theorem screenA294200Block03584_03616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03584 screenA294200Boundary03616 screenA294200Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3584 screenA294200Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03616_03648 : List CellEndpoint := [
  ⟨4074741,4323656⟩,
  ⟨4074612,4323535⟩,
  ⟨4074484,4323413⟩,
  ⟨4074355,4323291⟩,
  ⟨4074227,4323169⟩,
  ⟨4074098,4323047⟩,
  ⟨4073969,4322925⟩,
  ⟨4073841,4322803⟩,
  ⟨4073713,4322682⟩,
  ⟨4073584,4322560⟩,
  ⟨4073456,4322438⟩,
  ⟨4073327,4322317⟩,
  ⟨4073199,4322195⟩,
  ⟨4073071,4322074⟩,
  ⟨4072943,4321952⟩,
  ⟨4072814,4321830⟩,
  ⟨4072686,4321709⟩,
  ⟨4072558,4321588⟩,
  ⟨4072430,4321466⟩,
  ⟨4072302,4321345⟩,
  ⟨4072174,4321223⟩,
  ⟨4072046,4321102⟩,
  ⟨4071918,4320981⟩,
  ⟨4071790,4320859⟩,
  ⟨4071662,4320738⟩,
  ⟨4071534,4320617⟩,
  ⟨4071406,4320496⟩,
  ⟨4071278,4320375⟩,
  ⟨4071150,4320253⟩,
  ⟨4071023,4320132⟩,
  ⟨4070895,4320011⟩,
  ⟨4070767,4319890⟩
]

theorem screenA294200Block03616_03648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03616 screenA294200Boundary03648 screenA294200Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3616 screenA294200Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03648_03680 : List CellEndpoint := [
  ⟨4070639,4319769⟩,
  ⟨4070512,4319648⟩,
  ⟨4070384,4319527⟩,
  ⟨4070256,4319406⟩,
  ⟨4070129,4319286⟩,
  ⟨4070001,4319165⟩,
  ⟨4069874,4319044⟩,
  ⟨4069746,4318923⟩,
  ⟨4069619,4318802⟩,
  ⟨4069492,4318682⟩,
  ⟨4069364,4318561⟩,
  ⟨4069237,4318440⟩,
  ⟨4069110,4318320⟩,
  ⟨4068982,4318199⟩,
  ⟨4068855,4318078⟩,
  ⟨4068728,4317958⟩,
  ⟨4068601,4317837⟩,
  ⟨4068473,4317717⟩,
  ⟨4068346,4317596⟩,
  ⟨4068219,4317476⟩,
  ⟨4068092,4317355⟩,
  ⟨4067965,4317235⟩,
  ⟨4067838,4317115⟩,
  ⟨4067711,4316994⟩,
  ⟨4067584,4316874⟩,
  ⟨4067457,4316754⟩,
  ⟨4067330,4316634⟩,
  ⟨4067204,4316513⟩,
  ⟨4067077,4316393⟩,
  ⟨4066950,4316273⟩,
  ⟨4066823,4316153⟩,
  ⟨4066696,4316033⟩
]

theorem screenA294200Block03648_03680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03648 screenA294200Boundary03680 screenA294200Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3648 screenA294200Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03680_03712 : List CellEndpoint := [
  ⟨4066570,4315913⟩,
  ⟨4066443,4315793⟩,
  ⟨4066316,4315673⟩,
  ⟨4066190,4315553⟩,
  ⟨4066063,4315433⟩,
  ⟨4065937,4315313⟩,
  ⟨4065810,4315193⟩,
  ⟨4065684,4315073⟩,
  ⟨4065557,4314954⟩,
  ⟨4065431,4314834⟩,
  ⟨4065305,4314714⟩,
  ⟨4065178,4314594⟩,
  ⟨4065052,4314475⟩,
  ⟨4064926,4314355⟩,
  ⟨4064799,4314235⟩,
  ⟨4064673,4314116⟩,
  ⟨4064547,4313996⟩,
  ⟨4064421,4313877⟩,
  ⟨4064295,4313757⟩,
  ⟨4064168,4313638⟩,
  ⟨4064042,4313518⟩,
  ⟨4063916,4313399⟩,
  ⟨4063790,4313279⟩,
  ⟨4063664,4313160⟩,
  ⟨4063538,4313041⟩,
  ⟨4063412,4312921⟩,
  ⟨4063287,4312802⟩,
  ⟨4063161,4312683⟩,
  ⟨4063035,4312563⟩,
  ⟨4062909,4312444⟩,
  ⟨4062783,4312325⟩,
  ⟨4062658,4312206⟩
]

theorem screenA294200Block03680_03712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03680 screenA294200Boundary03712 screenA294200Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3680 screenA294200Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03712_03744 : List CellEndpoint := [
  ⟨4062532,4312087⟩,
  ⟨4062406,4311968⟩,
  ⟨4062280,4311849⟩,
  ⟨4062155,4311730⟩,
  ⟨4062029,4311611⟩,
  ⟨4061904,4311492⟩,
  ⟨4061778,4311373⟩,
  ⟨4061653,4311254⟩,
  ⟨4061527,4311135⟩,
  ⟨4061402,4311016⟩,
  ⟨4061276,4310897⟩,
  ⟨4061151,4310778⟩,
  ⟨4061026,4310660⟩,
  ⟨4060900,4310541⟩,
  ⟨4060775,4310422⟩,
  ⟨4060650,4310304⟩,
  ⟨4060524,4310185⟩,
  ⟨4060399,4310066⟩,
  ⟨4060274,4309948⟩,
  ⟨4060149,4309829⟩,
  ⟨4060024,4309711⟩,
  ⟨4059899,4309592⟩,
  ⟨4059774,4309474⟩,
  ⟨4059649,4309355⟩,
  ⟨4059524,4309237⟩,
  ⟨4059399,4309118⟩,
  ⟨4059274,4309000⟩,
  ⟨4059149,4308882⟩,
  ⟨4059024,4308763⟩,
  ⟨4058899,4308645⟩,
  ⟨4058774,4308527⟩,
  ⟨4058650,4308409⟩
]

theorem screenA294200Block03712_03744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03712 screenA294200Boundary03744 screenA294200Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3712 screenA294200Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03744_03776 : List CellEndpoint := [
  ⟨4058525,4308290⟩,
  ⟨4058400,4308172⟩,
  ⟨4058275,4308054⟩,
  ⟨4058151,4307936⟩,
  ⟨4058026,4307818⟩,
  ⟨4057902,4307700⟩,
  ⟨4057777,4307582⟩,
  ⟨4057652,4307464⟩,
  ⟨4057528,4307346⟩,
  ⟨4057403,4307228⟩,
  ⟨4057279,4307110⟩,
  ⟨4057155,4306992⟩,
  ⟨4057030,4306874⟩,
  ⟨4056906,4306757⟩,
  ⟨4056782,4306639⟩,
  ⟨4056657,4306521⟩,
  ⟨4056533,4306403⟩,
  ⟨4056409,4306286⟩,
  ⟨4056284,4306168⟩,
  ⟨4056160,4306050⟩,
  ⟨4056036,4305933⟩,
  ⟨4055912,4305815⟩,
  ⟨4055788,4305698⟩,
  ⟨4055664,4305580⟩,
  ⟨4055540,4305462⟩,
  ⟨4055416,4305345⟩,
  ⟨4055292,4305228⟩,
  ⟨4055168,4305110⟩,
  ⟨4055044,4304993⟩,
  ⟨4054920,4304875⟩,
  ⟨4054796,4304758⟩,
  ⟨4054672,4304641⟩
]

theorem screenA294200Block03744_03776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03744 screenA294200Boundary03776 screenA294200Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3744 screenA294200Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03776_03808 : List CellEndpoint := [
  ⟨4054549,4304523⟩,
  ⟨4054425,4304406⟩,
  ⟨4054301,4304289⟩,
  ⟨4054177,4304172⟩,
  ⟨4054054,4304055⟩,
  ⟨4053930,4303937⟩,
  ⟨4053806,4303820⟩,
  ⟨4053683,4303703⟩,
  ⟨4053559,4303586⟩,
  ⟨4053436,4303469⟩,
  ⟨4053312,4303352⟩,
  ⟨4053189,4303235⟩,
  ⟨4053065,4303118⟩,
  ⟨4052942,4303001⟩,
  ⟨4052818,4302884⟩,
  ⟨4052695,4302768⟩,
  ⟨4052572,4302651⟩,
  ⟨4052448,4302534⟩,
  ⟨4052325,4302417⟩,
  ⟨4052202,4302300⟩,
  ⟨4052079,4302184⟩,
  ⟨4051955,4302067⟩,
  ⟨4051832,4301950⟩,
  ⟨4051709,4301834⟩,
  ⟨4051586,4301717⟩,
  ⟨4051463,4301601⟩,
  ⟨4051340,4301484⟩,
  ⟨4051217,4301367⟩,
  ⟨4051094,4301251⟩,
  ⟨4050971,4301134⟩,
  ⟨4050848,4301018⟩,
  ⟨4050725,4300902⟩
]

theorem screenA294200Block03776_03808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03776 screenA294200Boundary03808 screenA294200Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3776 screenA294200Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03808_03840 : List CellEndpoint := [
  ⟨4050602,4300785⟩,
  ⟨4050479,4300669⟩,
  ⟨4050357,4300553⟩,
  ⟨4050234,4300436⟩,
  ⟨4050111,4300320⟩,
  ⟨4049988,4300204⟩,
  ⟨4049866,4300087⟩,
  ⟨4049743,4299971⟩,
  ⟨4049620,4299855⟩,
  ⟨4049498,4299739⟩,
  ⟨4049375,4299623⟩,
  ⟨4049253,4299507⟩,
  ⟨4049130,4299391⟩,
  ⟨4049008,4299275⟩,
  ⟨4048885,4299159⟩,
  ⟨4048763,4299043⟩,
  ⟨4048640,4298927⟩,
  ⟨4048518,4298811⟩,
  ⟨4048395,4298695⟩,
  ⟨4048273,4298579⟩,
  ⟨4048151,4298463⟩,
  ⟨4048029,4298347⟩,
  ⟨4047906,4298232⟩,
  ⟨4047784,4298116⟩,
  ⟨4047662,4298000⟩,
  ⟨4047540,4297884⟩,
  ⟨4047418,4297769⟩,
  ⟨4047296,4297653⟩,
  ⟨4047173,4297538⟩,
  ⟨4047051,4297422⟩,
  ⟨4046929,4297306⟩,
  ⟨4046807,4297191⟩
]

theorem screenA294200Block03808_03840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03808 screenA294200Boundary03840 screenA294200Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3808 screenA294200Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03840_03872 : List CellEndpoint := [
  ⟨4046685,4297075⟩,
  ⟨4046564,4296960⟩,
  ⟨4046442,4296844⟩,
  ⟨4046320,4296729⟩,
  ⟨4046198,4296614⟩,
  ⟨4046076,4296498⟩,
  ⟨4045954,4296383⟩,
  ⟨4045833,4296268⟩,
  ⟨4045711,4296152⟩,
  ⟨4045589,4296037⟩,
  ⟨4045468,4295922⟩,
  ⟨4045346,4295807⟩,
  ⟨4045224,4295691⟩,
  ⟨4045103,4295576⟩,
  ⟨4044981,4295461⟩,
  ⟨4044860,4295346⟩,
  ⟨4044738,4295231⟩,
  ⟨4044617,4295116⟩,
  ⟨4044495,4295001⟩,
  ⟨4044374,4294886⟩,
  ⟨4044252,4294771⟩,
  ⟨4044131,4294656⟩,
  ⟨4044010,4294541⟩,
  ⟨4043888,4294426⟩,
  ⟨4043767,4294311⟩,
  ⟨4043646,4294196⟩,
  ⟨4043525,4294082⟩,
  ⟨4043403,4293967⟩,
  ⟨4043282,4293852⟩,
  ⟨4043161,4293737⟩,
  ⟨4043040,4293623⟩,
  ⟨4042919,4293508⟩
]

theorem screenA294200Block03840_03872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03840 screenA294200Boundary03872 screenA294200Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3840 screenA294200Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03872_03904 : List CellEndpoint := [
  ⟨4042798,4293393⟩,
  ⟨4042677,4293279⟩,
  ⟨4042556,4293164⟩,
  ⟨4042435,4293050⟩,
  ⟨4042314,4292935⟩,
  ⟨4042193,4292821⟩,
  ⟨4042072,4292706⟩,
  ⟨4041951,4292592⟩,
  ⟨4041830,4292477⟩,
  ⟨4041710,4292363⟩,
  ⟨4041589,4292248⟩,
  ⟨4041468,4292134⟩,
  ⟨4041347,4292020⟩,
  ⟨4041227,4291905⟩,
  ⟨4041106,4291791⟩,
  ⟨4040985,4291677⟩,
  ⟨4040865,4291563⟩,
  ⟨4040744,4291449⟩,
  ⟨4040624,4291334⟩,
  ⟨4040503,4291220⟩,
  ⟨4040383,4291106⟩,
  ⟨4040262,4290992⟩,
  ⟨4040142,4290878⟩,
  ⟨4040021,4290764⟩,
  ⟨4039901,4290650⟩,
  ⟨4039781,4290536⟩,
  ⟨4039660,4290422⟩,
  ⟨4039540,4290308⟩,
  ⟨4039420,4290194⟩,
  ⟨4039299,4290080⟩,
  ⟨4039179,4289966⟩,
  ⟨4039059,4289853⟩
]

theorem screenA294200Block03872_03904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03872 screenA294200Boundary03904 screenA294200Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3872 screenA294200Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03904_03936 : List CellEndpoint := [
  ⟨4038939,4289739⟩,
  ⟨4038819,4289625⟩,
  ⟨4038699,4289511⟩,
  ⟨4038579,4289398⟩,
  ⟨4038459,4289284⟩,
  ⟨4038338,4289170⟩,
  ⟨4038218,4289057⟩,
  ⟨4038099,4288943⟩,
  ⟨4037979,4288829⟩,
  ⟨4037859,4288716⟩,
  ⟨4037739,4288602⟩,
  ⟨4037619,4288489⟩,
  ⟨4037499,4288375⟩,
  ⟨4037379,4288262⟩,
  ⟨4037259,4288149⟩,
  ⟨4037140,4288035⟩,
  ⟨4037020,4287922⟩,
  ⟨4036900,4287808⟩,
  ⟨4036781,4287695⟩,
  ⟨4036661,4287582⟩,
  ⟨4036541,4287469⟩,
  ⟨4036422,4287355⟩,
  ⟨4036302,4287242⟩,
  ⟨4036183,4287129⟩,
  ⟨4036063,4287016⟩,
  ⟨4035944,4286903⟩,
  ⟨4035824,4286789⟩,
  ⟨4035705,4286676⟩,
  ⟨4035585,4286563⟩,
  ⟨4035466,4286450⟩,
  ⟨4035347,4286337⟩,
  ⟨4035227,4286224⟩
]

theorem screenA294200Block03904_03936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03904 screenA294200Boundary03936 screenA294200Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3904 screenA294200Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03936_03968 : List CellEndpoint := [
  ⟨4035108,4286111⟩,
  ⟨4034989,4285998⟩,
  ⟨4034870,4285886⟩,
  ⟨4034750,4285773⟩,
  ⟨4034631,4285660⟩,
  ⟨4034512,4285547⟩,
  ⟨4034393,4285434⟩,
  ⟨4034274,4285321⟩,
  ⟨4034155,4285209⟩,
  ⟨4034036,4285096⟩,
  ⟨4033917,4284983⟩,
  ⟨4033798,4284871⟩,
  ⟨4033679,4284758⟩,
  ⟨4033560,4284645⟩,
  ⟨4033441,4284533⟩,
  ⟨4033322,4284420⟩,
  ⟨4033203,4284308⟩,
  ⟨4033084,4284195⟩,
  ⟨4032966,4284083⟩,
  ⟨4032847,4283970⟩,
  ⟨4032728,4283858⟩,
  ⟨4032609,4283745⟩,
  ⟨4032491,4283633⟩,
  ⟨4032372,4283521⟩,
  ⟨4032253,4283408⟩,
  ⟨4032135,4283296⟩,
  ⟨4032016,4283184⟩,
  ⟨4031897,4283071⟩,
  ⟨4031779,4282959⟩,
  ⟨4031660,4282847⟩,
  ⟨4031542,4282735⟩,
  ⟨4031423,4282623⟩
]

theorem screenA294200Block03936_03968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03936 screenA294200Boundary03968 screenA294200Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3936 screenA294200Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03968_04000 : List CellEndpoint := [
  ⟨4031305,4282510⟩,
  ⟨4031187,4282398⟩,
  ⟨4031068,4282286⟩,
  ⟨4030950,4282174⟩,
  ⟨4030832,4282062⟩,
  ⟨4030713,4281950⟩,
  ⟨4030595,4281838⟩,
  ⟨4030477,4281726⟩,
  ⟨4030359,4281614⟩,
  ⟨4030240,4281502⟩,
  ⟨4030122,4281391⟩,
  ⟨4030004,4281279⟩,
  ⟨4029886,4281167⟩,
  ⟨4029768,4281055⟩,
  ⟨4029650,4280943⟩,
  ⟨4029532,4280832⟩,
  ⟨4029414,4280720⟩,
  ⟨4029296,4280608⟩,
  ⟨4029178,4280496⟩,
  ⟨4029060,4280385⟩,
  ⟨4028942,4280273⟩,
  ⟨4028824,4280162⟩,
  ⟨4028706,4280050⟩,
  ⟨4028589,4279939⟩,
  ⟨4028471,4279827⟩,
  ⟨4028353,4279716⟩,
  ⟨4028235,4279604⟩,
  ⟨4028118,4279493⟩,
  ⟨4028000,4279381⟩,
  ⟨4027882,4279270⟩,
  ⟨4027765,4279158⟩,
  ⟨4027647,4279047⟩
]

theorem screenA294200Block03968_04000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03968 screenA294200Boundary04000 screenA294200Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3968 screenA294200Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04000_04032 : List CellEndpoint := [
  ⟨4027529,4278936⟩,
  ⟨4027412,4278824⟩,
  ⟨4027294,4278713⟩,
  ⟨4027177,4278602⟩,
  ⟨4027059,4278491⟩,
  ⟨4026942,4278380⟩,
  ⟨4026824,4278268⟩,
  ⟨4026707,4278157⟩,
  ⟨4026590,4278046⟩,
  ⟨4026472,4277935⟩,
  ⟨4026355,4277824⟩,
  ⟨4026238,4277713⟩,
  ⟨4026120,4277602⟩,
  ⟨4026003,4277491⟩,
  ⟨4025886,4277380⟩,
  ⟨4025769,4277269⟩,
  ⟨4025652,4277158⟩,
  ⟨4025534,4277047⟩,
  ⟨4025417,4276936⟩,
  ⟨4025300,4276826⟩,
  ⟨4025183,4276715⟩,
  ⟨4025066,4276604⟩,
  ⟨4024949,4276493⟩,
  ⟨4024832,4276382⟩,
  ⟨4024715,4276272⟩,
  ⟨4024598,4276161⟩,
  ⟨4024481,4276050⟩,
  ⟨4024365,4275940⟩,
  ⟨4024248,4275829⟩,
  ⟨4024131,4275718⟩,
  ⟨4024014,4275608⟩,
  ⟨4023897,4275497⟩
]

theorem screenA294200Block04000_04032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04000 screenA294200Boundary04032 screenA294200Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4000 screenA294200Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04032_04064 : List CellEndpoint := [
  ⟨4023781,4275387⟩,
  ⟨4023664,4275276⟩,
  ⟨4023547,4275166⟩,
  ⟨4023430,4275055⟩,
  ⟨4023314,4274945⟩,
  ⟨4023197,4274835⟩,
  ⟨4023081,4274724⟩,
  ⟨4022964,4274614⟩,
  ⟨4022848,4274504⟩,
  ⟨4022731,4274393⟩,
  ⟨4022615,4274283⟩,
  ⟨4022498,4274173⟩,
  ⟨4022382,4274063⟩,
  ⟨4022265,4273952⟩,
  ⟨4022149,4273842⟩,
  ⟨4022032,4273732⟩,
  ⟨4021916,4273622⟩,
  ⟨4021800,4273512⟩,
  ⟨4021684,4273402⟩,
  ⟨4021567,4273292⟩,
  ⟨4021451,4273182⟩,
  ⟨4021335,4273072⟩,
  ⟨4021219,4272962⟩,
  ⟨4021103,4272852⟩,
  ⟨4020986,4272742⟩,
  ⟨4020870,4272632⟩,
  ⟨4020754,4272522⟩,
  ⟨4020638,4272412⟩,
  ⟨4020522,4272302⟩,
  ⟨4020406,4272193⟩,
  ⟨4020290,4272083⟩,
  ⟨4020174,4271973⟩
]

theorem screenA294200Block04032_04064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04032 screenA294200Boundary04064 screenA294200Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4032 screenA294200Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04064_04096 : List CellEndpoint := [
  ⟨4020058,4271863⟩,
  ⟨4019942,4271754⟩,
  ⟨4019827,4271644⟩,
  ⟨4019711,4271534⟩,
  ⟨4019595,4271425⟩,
  ⟨4019479,4271315⟩,
  ⟨4019363,4271205⟩,
  ⟨4019248,4271096⟩,
  ⟨4019132,4270986⟩,
  ⟨4019016,4270877⟩,
  ⟨4018900,4270767⟩,
  ⟨4018785,4270658⟩,
  ⟨4018669,4270548⟩,
  ⟨4018554,4270439⟩,
  ⟨4018438,4270330⟩,
  ⟨4018322,4270220⟩,
  ⟨4018207,4270111⟩,
  ⟨4018091,4270002⟩,
  ⟨4017976,4269892⟩,
  ⟨4017861,4269783⟩,
  ⟨4017745,4269674⟩,
  ⟨4017630,4269565⟩,
  ⟨4017514,4269455⟩,
  ⟨4017399,4269346⟩,
  ⟨4017284,4269237⟩,
  ⟨4017168,4269128⟩,
  ⟨4017053,4269019⟩,
  ⟨4016938,4268910⟩,
  ⟨4016823,4268801⟩,
  ⟨4016708,4268692⟩,
  ⟨4016592,4268583⟩,
  ⟨4016477,4268474⟩
]

theorem screenA294200Block04064_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04064 screenA294200Boundary04096 screenA294200Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4064 screenA294200Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03584_03648 : List CellEndpoint := screenA294200Rows03584_03616++screenA294200Rows03616_03648
theorem screenA294200Block03584_03648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03584 screenA294200Boundary03648 screenA294200Rows03584_03648 :=
  screenA294200Block03584_03616.append screenA294200Block03616_03648

def screenA294200Rows03648_03712 : List CellEndpoint := screenA294200Rows03648_03680++screenA294200Rows03680_03712
theorem screenA294200Block03648_03712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03648 screenA294200Boundary03712 screenA294200Rows03648_03712 :=
  screenA294200Block03648_03680.append screenA294200Block03680_03712

def screenA294200Rows03584_03712 : List CellEndpoint := screenA294200Rows03584_03648++screenA294200Rows03648_03712
theorem screenA294200Block03584_03712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03584 screenA294200Boundary03712 screenA294200Rows03584_03712 :=
  screenA294200Block03584_03648.append screenA294200Block03648_03712

def screenA294200Rows03712_03776 : List CellEndpoint := screenA294200Rows03712_03744++screenA294200Rows03744_03776
theorem screenA294200Block03712_03776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03712 screenA294200Boundary03776 screenA294200Rows03712_03776 :=
  screenA294200Block03712_03744.append screenA294200Block03744_03776

def screenA294200Rows03776_03840 : List CellEndpoint := screenA294200Rows03776_03808++screenA294200Rows03808_03840
theorem screenA294200Block03776_03840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03776 screenA294200Boundary03840 screenA294200Rows03776_03840 :=
  screenA294200Block03776_03808.append screenA294200Block03808_03840

def screenA294200Rows03712_03840 : List CellEndpoint := screenA294200Rows03712_03776++screenA294200Rows03776_03840
theorem screenA294200Block03712_03840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03712 screenA294200Boundary03840 screenA294200Rows03712_03840 :=
  screenA294200Block03712_03776.append screenA294200Block03776_03840

def screenA294200Rows03584_03840 : List CellEndpoint := screenA294200Rows03584_03712++screenA294200Rows03712_03840
theorem screenA294200Block03584_03840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03584 screenA294200Boundary03840 screenA294200Rows03584_03840 :=
  screenA294200Block03584_03712.append screenA294200Block03712_03840

def screenA294200Rows03840_03904 : List CellEndpoint := screenA294200Rows03840_03872++screenA294200Rows03872_03904
theorem screenA294200Block03840_03904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03840 screenA294200Boundary03904 screenA294200Rows03840_03904 :=
  screenA294200Block03840_03872.append screenA294200Block03872_03904

def screenA294200Rows03904_03968 : List CellEndpoint := screenA294200Rows03904_03936++screenA294200Rows03936_03968
theorem screenA294200Block03904_03968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03904 screenA294200Boundary03968 screenA294200Rows03904_03968 :=
  screenA294200Block03904_03936.append screenA294200Block03936_03968

def screenA294200Rows03840_03968 : List CellEndpoint := screenA294200Rows03840_03904++screenA294200Rows03904_03968
theorem screenA294200Block03840_03968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03840 screenA294200Boundary03968 screenA294200Rows03840_03968 :=
  screenA294200Block03840_03904.append screenA294200Block03904_03968

def screenA294200Rows03968_04032 : List CellEndpoint := screenA294200Rows03968_04000++screenA294200Rows04000_04032
theorem screenA294200Block03968_04032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03968 screenA294200Boundary04032 screenA294200Rows03968_04032 :=
  screenA294200Block03968_04000.append screenA294200Block04000_04032

def screenA294200Rows04032_04096 : List CellEndpoint := screenA294200Rows04032_04064++screenA294200Rows04064_04096
theorem screenA294200Block04032_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04032 screenA294200Boundary04096 screenA294200Rows04032_04096 :=
  screenA294200Block04032_04064.append screenA294200Block04064_04096

def screenA294200Rows03968_04096 : List CellEndpoint := screenA294200Rows03968_04032++screenA294200Rows04032_04096
theorem screenA294200Block03968_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03968 screenA294200Boundary04096 screenA294200Rows03968_04096 :=
  screenA294200Block03968_04032.append screenA294200Block04032_04096

def screenA294200Rows03840_04096 : List CellEndpoint := screenA294200Rows03840_03968++screenA294200Rows03968_04096
theorem screenA294200Block03840_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03840 screenA294200Boundary04096 screenA294200Rows03840_04096 :=
  screenA294200Block03840_03968.append screenA294200Block03968_04096

def screenA294200Rows03584_04096 : List CellEndpoint := screenA294200Rows03584_03840++screenA294200Rows03840_04096
theorem screenA294200Block03584_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03584 screenA294200Boundary04096 screenA294200Rows03584_04096 :=
  screenA294200Block03584_03840.append screenA294200Block03840_04096

end V8.RealModel.ScreenGrid
