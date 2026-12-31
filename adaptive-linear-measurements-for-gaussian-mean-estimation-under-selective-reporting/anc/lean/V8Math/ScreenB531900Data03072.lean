import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows03072_03104 : List CellEndpoint := [
  ⟨4293586,4531508⟩,
  ⟨4293442,4531371⟩,
  ⟨4293298,4531233⟩,
  ⟨4293153,4531096⟩,
  ⟨4293009,4530959⟩,
  ⟨4292865,4530821⟩,
  ⟨4292721,4530684⟩,
  ⟨4292577,4530547⟩,
  ⟨4292432,4530409⟩,
  ⟨4292288,4530272⟩,
  ⟨4292144,4530135⟩,
  ⟨4292000,4529998⟩,
  ⟨4291856,4529861⟩,
  ⟨4291712,4529724⟩,
  ⟨4291569,4529587⟩,
  ⟨4291425,4529450⟩,
  ⟨4291281,4529313⟩,
  ⟨4291137,4529177⟩,
  ⟨4290994,4529040⟩,
  ⟨4290850,4528903⟩,
  ⟨4290706,4528766⟩,
  ⟨4290563,4528630⟩,
  ⟨4290419,4528493⟩,
  ⟨4290276,4528356⟩,
  ⟨4290132,4528220⟩,
  ⟨4289989,4528083⟩,
  ⟨4289846,4527947⟩,
  ⟨4289702,4527810⟩,
  ⟨4289559,4527674⟩,
  ⟨4289416,4527538⟩,
  ⟨4289273,4527401⟩,
  ⟨4289129,4527265⟩
]

theorem screenB531900Block03072_03104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary03104 screenB531900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3072 screenB531900Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03104_03136 : List CellEndpoint := [
  ⟨4288986,4527129⟩,
  ⟨4288843,4526993⟩,
  ⟨4288700,4526856⟩,
  ⟨4288557,4526720⟩,
  ⟨4288414,4526584⟩,
  ⟨4288272,4526448⟩,
  ⟨4288129,4526312⟩,
  ⟨4287986,4526176⟩,
  ⟨4287843,4526040⟩,
  ⟨4287700,4525905⟩,
  ⟨4287558,4525769⟩,
  ⟨4287415,4525633⟩,
  ⟨4287272,4525497⟩,
  ⟨4287130,4525361⟩,
  ⟨4286987,4525226⟩,
  ⟨4286845,4525090⟩,
  ⟨4286702,4524955⟩,
  ⟨4286560,4524819⟩,
  ⟨4286418,4524684⟩,
  ⟨4286275,4524548⟩,
  ⟨4286133,4524413⟩,
  ⟨4285991,4524277⟩,
  ⟨4285849,4524142⟩,
  ⟨4285707,4524007⟩,
  ⟨4285564,4523871⟩,
  ⟨4285422,4523736⟩,
  ⟨4285280,4523601⟩,
  ⟨4285138,4523466⟩,
  ⟨4284996,4523331⟩,
  ⟨4284854,4523195⟩,
  ⟨4284713,4523060⟩,
  ⟨4284571,4522925⟩
]

theorem screenB531900Block03104_03136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03104 screenB531900Boundary03136 screenB531900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3104 screenB531900Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03136_03168 : List CellEndpoint := [
  ⟨4284429,4522790⟩,
  ⟨4284287,4522656⟩,
  ⟨4284146,4522521⟩,
  ⟨4284004,4522386⟩,
  ⟨4283862,4522251⟩,
  ⟨4283721,4522116⟩,
  ⟨4283579,4521982⟩,
  ⟨4283438,4521847⟩,
  ⟨4283296,4521712⟩,
  ⟨4283155,4521578⟩,
  ⟨4283013,4521443⟩,
  ⟨4282872,4521309⟩,
  ⟨4282731,4521174⟩,
  ⟨4282590,4521040⟩,
  ⟨4282448,4520905⟩,
  ⟨4282307,4520771⟩,
  ⟨4282166,4520636⟩,
  ⟨4282025,4520502⟩,
  ⟨4281884,4520368⟩,
  ⟨4281743,4520234⟩,
  ⟨4281602,4520100⟩,
  ⟨4281461,4519965⟩,
  ⟨4281320,4519831⟩,
  ⟨4281179,4519697⟩,
  ⟨4281039,4519563⟩,
  ⟨4280898,4519429⟩,
  ⟨4280757,4519295⟩,
  ⟨4280616,4519161⟩,
  ⟨4280476,4519028⟩,
  ⟨4280335,4518894⟩,
  ⟨4280195,4518760⟩,
  ⟨4280054,4518626⟩
]

theorem screenB531900Block03136_03168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03136 screenB531900Boundary03168 screenB531900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3136 screenB531900Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03168_03200 : List CellEndpoint := [
  ⟨4279914,4518492⟩,
  ⟨4279773,4518359⟩,
  ⟨4279633,4518225⟩,
  ⟨4279492,4518092⟩,
  ⟨4279352,4517958⟩,
  ⟨4279212,4517824⟩,
  ⟨4279072,4517691⟩,
  ⟨4278931,4517558⟩,
  ⟨4278791,4517424⟩,
  ⟨4278651,4517291⟩,
  ⟨4278511,4517157⟩,
  ⟨4278371,4517024⟩,
  ⟨4278231,4516891⟩,
  ⟨4278091,4516758⟩,
  ⟨4277951,4516624⟩,
  ⟨4277811,4516491⟩,
  ⟨4277671,4516358⟩,
  ⟨4277531,4516225⟩,
  ⟨4277392,4516092⟩,
  ⟨4277252,4515959⟩,
  ⟨4277112,4515826⟩,
  ⟨4276973,4515693⟩,
  ⟨4276833,4515560⟩,
  ⟨4276693,4515428⟩,
  ⟨4276554,4515295⟩,
  ⟨4276414,4515162⟩,
  ⟨4276275,4515029⟩,
  ⟨4276136,4514897⟩,
  ⟨4275996,4514764⟩,
  ⟨4275857,4514631⟩,
  ⟨4275718,4514499⟩,
  ⟨4275578,4514366⟩
]

theorem screenB531900Block03168_03200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03168 screenB531900Boundary03200 screenB531900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3168 screenB531900Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03200_03232 : List CellEndpoint := [
  ⟨4275439,4514234⟩,
  ⟨4275300,4514101⟩,
  ⟨4275161,4513969⟩,
  ⟨4275022,4513837⟩,
  ⟨4274883,4513704⟩,
  ⟨4274744,4513572⟩,
  ⟨4274605,4513440⟩,
  ⟨4274466,4513307⟩,
  ⟨4274327,4513175⟩,
  ⟨4274188,4513043⟩,
  ⟨4274049,4512911⟩,
  ⟨4273910,4512779⟩,
  ⟨4273772,4512647⟩,
  ⟨4273633,4512515⟩,
  ⟨4273494,4512383⟩,
  ⟨4273356,4512251⟩,
  ⟨4273217,4512119⟩,
  ⟨4273079,4511987⟩,
  ⟨4272940,4511855⟩,
  ⟨4272802,4511724⟩,
  ⟨4272663,4511592⟩,
  ⟨4272525,4511460⟩,
  ⟨4272386,4511329⟩,
  ⟨4272248,4511197⟩,
  ⟨4272110,4511065⟩,
  ⟨4271972,4510934⟩,
  ⟨4271833,4510802⟩,
  ⟨4271695,4510671⟩,
  ⟨4271557,4510539⟩,
  ⟨4271419,4510408⟩,
  ⟨4271281,4510277⟩,
  ⟨4271143,4510145⟩
]

theorem screenB531900Block03200_03232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03200 screenB531900Boundary03232 screenB531900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3200 screenB531900Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03232_03264 : List CellEndpoint := [
  ⟨4271005,4510014⟩,
  ⟨4270867,4509883⟩,
  ⟨4270729,4509752⟩,
  ⟨4270591,4509620⟩,
  ⟨4270454,4509489⟩,
  ⟨4270316,4509358⟩,
  ⟨4270178,4509227⟩,
  ⟨4270040,4509096⟩,
  ⟨4269903,4508965⟩,
  ⟨4269765,4508834⟩,
  ⟨4269628,4508703⟩,
  ⟨4269490,4508572⟩,
  ⟨4269353,4508441⟩,
  ⟨4269215,4508311⟩,
  ⟨4269078,4508180⟩,
  ⟨4268940,4508049⟩,
  ⟨4268803,4507918⟩,
  ⟨4268666,4507788⟩,
  ⟨4268528,4507657⟩,
  ⟨4268391,4507527⟩,
  ⟨4268254,4507396⟩,
  ⟨4268117,4507265⟩,
  ⟨4267980,4507135⟩,
  ⟨4267843,4507005⟩,
  ⟨4267706,4506874⟩,
  ⟨4267569,4506744⟩,
  ⟨4267432,4506613⟩,
  ⟨4267295,4506483⟩,
  ⟨4267158,4506353⟩,
  ⟨4267021,4506223⟩,
  ⟨4266884,4506092⟩,
  ⟨4266747,4505962⟩
]

theorem screenB531900Block03232_03264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03232 screenB531900Boundary03264 screenB531900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3232 screenB531900Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03264_03296 : List CellEndpoint := [
  ⟨4266611,4505832⟩,
  ⟨4266474,4505702⟩,
  ⟨4266337,4505572⟩,
  ⟨4266201,4505442⟩,
  ⟨4266064,4505312⟩,
  ⟨4265927,4505182⟩,
  ⟨4265791,4505052⟩,
  ⟨4265654,4504922⟩,
  ⟨4265518,4504793⟩,
  ⟨4265382,4504663⟩,
  ⟨4265245,4504533⟩,
  ⟨4265109,4504403⟩,
  ⟨4264973,4504274⟩,
  ⟨4264836,4504144⟩,
  ⟨4264700,4504014⟩,
  ⟨4264564,4503885⟩,
  ⟨4264428,4503755⟩,
  ⟨4264292,4503626⟩,
  ⟨4264156,4503496⟩,
  ⟨4264020,4503367⟩,
  ⟨4263884,4503237⟩,
  ⟨4263748,4503108⟩,
  ⟨4263612,4502979⟩,
  ⟨4263476,4502850⟩,
  ⟨4263340,4502720⟩,
  ⟨4263204,4502591⟩,
  ⟨4263069,4502462⟩,
  ⟨4262933,4502333⟩,
  ⟨4262797,4502204⟩,
  ⟨4262661,4502075⟩,
  ⟨4262526,4501946⟩,
  ⟨4262390,4501817⟩
]

theorem screenB531900Block03264_03296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03264 screenB531900Boundary03296 screenB531900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3264 screenB531900Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03296_03328 : List CellEndpoint := [
  ⟨4262255,4501688⟩,
  ⟨4262119,4501559⟩,
  ⟨4261984,4501430⟩,
  ⟨4261848,4501301⟩,
  ⟨4261713,4501172⟩,
  ⟨4261578,4501043⟩,
  ⟨4261442,4500915⟩,
  ⟨4261307,4500786⟩,
  ⟨4261172,4500657⟩,
  ⟨4261037,4500529⟩,
  ⟨4260901,4500400⟩,
  ⟨4260766,4500271⟩,
  ⟨4260631,4500143⟩,
  ⟨4260496,4500014⟩,
  ⟨4260361,4499886⟩,
  ⟨4260226,4499757⟩,
  ⟨4260091,4499629⟩,
  ⟨4259956,4499501⟩,
  ⟨4259821,4499372⟩,
  ⟨4259687,4499244⟩,
  ⟨4259552,4499116⟩,
  ⟨4259417,4498988⟩,
  ⟨4259282,4498859⟩,
  ⟨4259148,4498731⟩,
  ⟨4259013,4498603⟩,
  ⟨4258878,4498475⟩,
  ⟨4258744,4498347⟩,
  ⟨4258609,4498219⟩,
  ⟨4258475,4498091⟩,
  ⟨4258340,4497963⟩,
  ⟨4258206,4497835⟩,
  ⟨4258071,4497707⟩
]

theorem screenB531900Block03296_03328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03296 screenB531900Boundary03328 screenB531900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3296 screenB531900Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03328_03360 : List CellEndpoint := [
  ⟨4257937,4497580⟩,
  ⟨4257803,4497452⟩,
  ⟨4257668,4497324⟩,
  ⟨4257534,4497196⟩,
  ⟨4257400,4497069⟩,
  ⟨4257266,4496941⟩,
  ⟨4257132,4496813⟩,
  ⟨4256998,4496686⟩,
  ⟨4256864,4496558⟩,
  ⟨4256729,4496431⟩,
  ⟨4256595,4496303⟩,
  ⟨4256462,4496176⟩,
  ⟨4256328,4496048⟩,
  ⟨4256194,4495921⟩,
  ⟨4256060,4495794⟩,
  ⟨4255926,4495666⟩,
  ⟨4255792,4495539⟩,
  ⟨4255659,4495412⟩,
  ⟨4255525,4495285⟩,
  ⟨4255391,4495158⟩,
  ⟨4255258,4495030⟩,
  ⟨4255124,4494903⟩,
  ⟨4254990,4494776⟩,
  ⟨4254857,4494649⟩,
  ⟨4254723,4494522⟩,
  ⟨4254590,4494395⟩,
  ⟨4254456,4494268⟩,
  ⟨4254323,4494141⟩,
  ⟨4254190,4494015⟩,
  ⟨4254056,4493888⟩,
  ⟨4253923,4493761⟩,
  ⟨4253790,4493634⟩
]

theorem screenB531900Block03328_03360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03328 screenB531900Boundary03360 screenB531900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3328 screenB531900Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03360_03392 : List CellEndpoint := [
  ⟨4253657,4493508⟩,
  ⟨4253524,4493381⟩,
  ⟨4253390,4493254⟩,
  ⟨4253257,4493128⟩,
  ⟨4253124,4493001⟩,
  ⟨4252991,4492874⟩,
  ⟨4252858,4492748⟩,
  ⟨4252725,4492621⟩,
  ⟨4252592,4492495⟩,
  ⟨4252460,4492369⟩,
  ⟨4252327,4492242⟩,
  ⟨4252194,4492116⟩,
  ⟨4252061,4491990⟩,
  ⟨4251928,4491863⟩,
  ⟨4251796,4491737⟩,
  ⟨4251663,4491611⟩,
  ⟨4251530,4491485⟩,
  ⟨4251398,4491359⟩,
  ⟨4251265,4491233⟩,
  ⟨4251133,4491106⟩,
  ⟨4251000,4490980⟩,
  ⟨4250868,4490854⟩,
  ⟨4250735,4490728⟩,
  ⟨4250603,4490603⟩,
  ⟨4250471,4490477⟩,
  ⟨4250338,4490351⟩,
  ⟨4250206,4490225⟩,
  ⟨4250074,4490099⟩,
  ⟨4249942,4489973⟩,
  ⟨4249809,4489848⟩,
  ⟨4249677,4489722⟩,
  ⟨4249545,4489596⟩
]

theorem screenB531900Block03360_03392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03360 screenB531900Boundary03392 screenB531900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3360 screenB531900Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03392_03424 : List CellEndpoint := [
  ⟨4249413,4489471⟩,
  ⟨4249281,4489345⟩,
  ⟨4249149,4489220⟩,
  ⟨4249017,4489094⟩,
  ⟨4248885,4488969⟩,
  ⟨4248753,4488843⟩,
  ⟨4248621,4488718⟩,
  ⟨4248490,4488592⟩,
  ⟨4248358,4488467⟩,
  ⟨4248226,4488342⟩,
  ⟨4248094,4488216⟩,
  ⟨4247963,4488091⟩,
  ⟨4247831,4487966⟩,
  ⟨4247699,4487841⟩,
  ⟨4247568,4487716⟩,
  ⟨4247436,4487590⟩,
  ⟨4247305,4487465⟩,
  ⟨4247173,4487340⟩,
  ⟨4247042,4487215⟩,
  ⟨4246910,4487090⟩,
  ⟨4246779,4486965⟩,
  ⟨4246648,4486840⟩,
  ⟨4246517,4486716⟩,
  ⟨4246385,4486591⟩,
  ⟨4246254,4486466⟩,
  ⟨4246123,4486341⟩,
  ⟨4245992,4486216⟩,
  ⟨4245861,4486092⟩,
  ⟨4245729,4485967⟩,
  ⟨4245598,4485842⟩,
  ⟨4245467,4485718⟩,
  ⟨4245336,4485593⟩
]

theorem screenB531900Block03392_03424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03392 screenB531900Boundary03424 screenB531900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3392 screenB531900Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03424_03456 : List CellEndpoint := [
  ⟨4245205,4485469⟩,
  ⟨4245075,4485344⟩,
  ⟨4244944,4485220⟩,
  ⟨4244813,4485095⟩,
  ⟨4244682,4484971⟩,
  ⟨4244551,4484846⟩,
  ⟨4244420,4484722⟩,
  ⟨4244290,4484598⟩,
  ⟨4244159,4484473⟩,
  ⟨4244028,4484349⟩,
  ⟨4243898,4484225⟩,
  ⟨4243767,4484101⟩,
  ⟨4243637,4483976⟩,
  ⟨4243506,4483852⟩,
  ⟨4243376,4483728⟩,
  ⟨4243245,4483604⟩,
  ⟨4243115,4483480⟩,
  ⟨4242985,4483356⟩,
  ⟨4242854,4483232⟩,
  ⟨4242724,4483108⟩,
  ⟨4242594,4482984⟩,
  ⟨4242463,4482861⟩,
  ⟨4242333,4482737⟩,
  ⟨4242203,4482613⟩,
  ⟨4242073,4482489⟩,
  ⟨4241943,4482365⟩,
  ⟨4241813,4482242⟩,
  ⟨4241683,4482118⟩,
  ⟨4241553,4481994⟩,
  ⟨4241423,4481871⟩,
  ⟨4241293,4481747⟩,
  ⟨4241163,4481624⟩
]

theorem screenB531900Block03424_03456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03424 screenB531900Boundary03456 screenB531900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3424 screenB531900Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03456_03488 : List CellEndpoint := [
  ⟨4241033,4481500⟩,
  ⟨4240903,4481377⟩,
  ⟨4240774,4481253⟩,
  ⟨4240644,4481130⟩,
  ⟨4240514,4481007⟩,
  ⟨4240384,4480883⟩,
  ⟨4240255,4480760⟩,
  ⟨4240125,4480637⟩,
  ⟨4239996,4480513⟩,
  ⟨4239866,4480390⟩,
  ⟨4239737,4480267⟩,
  ⟨4239607,4480144⟩,
  ⟨4239478,4480021⟩,
  ⟨4239348,4479898⟩,
  ⟨4239219,4479775⟩,
  ⟨4239089,4479652⟩,
  ⟨4238960,4479529⟩,
  ⟨4238831,4479406⟩,
  ⟨4238702,4479283⟩,
  ⟨4238572,4479160⟩,
  ⟨4238443,4479037⟩,
  ⟨4238314,4478914⟩,
  ⟨4238185,4478792⟩,
  ⟨4238056,4478669⟩,
  ⟨4237927,4478546⟩,
  ⟨4237798,4478423⟩,
  ⟨4237669,4478301⟩,
  ⟨4237540,4478178⟩,
  ⟨4237411,4478056⟩,
  ⟨4237282,4477933⟩,
  ⟨4237153,4477810⟩,
  ⟨4237024,4477688⟩
]

theorem screenB531900Block03456_03488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03456 screenB531900Boundary03488 screenB531900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3456 screenB531900Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03488_03520 : List CellEndpoint := [
  ⟨4236896,4477565⟩,
  ⟨4236767,4477443⟩,
  ⟨4236638,4477321⟩,
  ⟨4236510,4477198⟩,
  ⟨4236381,4477076⟩,
  ⟨4236252,4476954⟩,
  ⟨4236124,4476831⟩,
  ⟨4235995,4476709⟩,
  ⟨4235867,4476587⟩,
  ⟨4235738,4476465⟩,
  ⟨4235610,4476343⟩,
  ⟨4235481,4476220⟩,
  ⟨4235353,4476098⟩,
  ⟨4235225,4475976⟩,
  ⟨4235096,4475854⟩,
  ⟨4234968,4475732⟩,
  ⟨4234840,4475610⟩,
  ⟨4234712,4475488⟩,
  ⟨4234583,4475367⟩,
  ⟨4234455,4475245⟩,
  ⟨4234327,4475123⟩,
  ⟨4234199,4475001⟩,
  ⟨4234071,4474879⟩,
  ⟨4233943,4474758⟩,
  ⟨4233815,4474636⟩,
  ⟨4233687,4474514⟩,
  ⟨4233559,4474393⟩,
  ⟨4233431,4474271⟩,
  ⟨4233303,4474149⟩,
  ⟨4233176,4474028⟩,
  ⟨4233048,4473906⟩,
  ⟨4232920,4473785⟩
]

theorem screenB531900Block03488_03520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03488 screenB531900Boundary03520 screenB531900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3488 screenB531900Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03520_03552 : List CellEndpoint := [
  ⟨4232792,4473663⟩,
  ⟨4232665,4473542⟩,
  ⟨4232537,4473421⟩,
  ⟨4232409,4473299⟩,
  ⟨4232282,4473178⟩,
  ⟨4232154,4473057⟩,
  ⟨4232027,4472935⟩,
  ⟨4231899,4472814⟩,
  ⟨4231772,4472693⟩,
  ⟨4231644,4472572⟩,
  ⟨4231517,4472451⟩,
  ⟨4231390,4472330⟩,
  ⟨4231262,4472208⟩,
  ⟨4231135,4472087⟩,
  ⟨4231008,4471966⟩,
  ⟨4230880,4471845⟩,
  ⟨4230753,4471725⟩,
  ⟨4230626,4471604⟩,
  ⟨4230499,4471483⟩,
  ⟨4230372,4471362⟩,
  ⟨4230245,4471241⟩,
  ⟨4230118,4471120⟩,
  ⟨4229991,4470999⟩,
  ⟨4229864,4470879⟩,
  ⟨4229737,4470758⟩,
  ⟨4229610,4470637⟩,
  ⟨4229483,4470517⟩,
  ⟨4229356,4470396⟩,
  ⟨4229229,4470276⟩,
  ⟨4229103,4470155⟩,
  ⟨4228976,4470035⟩,
  ⟨4228849,4469914⟩
]

theorem screenB531900Block03520_03552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03520 screenB531900Boundary03552 screenB531900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3520 screenB531900Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03552_03584 : List CellEndpoint := [
  ⟨4228723,4469794⟩,
  ⟨4228596,4469673⟩,
  ⟨4228469,4469553⟩,
  ⟨4228343,4469432⟩,
  ⟨4228216,4469312⟩,
  ⟨4228090,4469192⟩,
  ⟨4227963,4469072⟩,
  ⟨4227837,4468951⟩,
  ⟨4227710,4468831⟩,
  ⟨4227584,4468711⟩,
  ⟨4227458,4468591⟩,
  ⟨4227331,4468471⟩,
  ⟨4227205,4468351⟩,
  ⟨4227079,4468231⟩,
  ⟨4226952,4468111⟩,
  ⟨4226826,4467991⟩,
  ⟨4226700,4467871⟩,
  ⟨4226574,4467751⟩,
  ⟨4226448,4467631⟩,
  ⟨4226322,4467511⟩,
  ⟨4226196,4467391⟩,
  ⟨4226070,4467271⟩,
  ⟨4225944,4467152⟩,
  ⟨4225818,4467032⟩,
  ⟨4225692,4466912⟩,
  ⟨4225566,4466792⟩,
  ⟨4225440,4466673⟩,
  ⟨4225314,4466553⟩,
  ⟨4225189,4466434⟩,
  ⟨4225063,4466314⟩,
  ⟨4224937,4466194⟩,
  ⟨4224811,4466075⟩
]

theorem screenB531900Block03552_03584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03552 screenB531900Boundary03584 screenB531900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3552 screenB531900Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03584_03616 : List CellEndpoint := [
  ⟨4224686,4465955⟩,
  ⟨4224560,4465836⟩,
  ⟨4224434,4465717⟩,
  ⟨4224309,4465597⟩,
  ⟨4224183,4465478⟩,
  ⟨4224058,4465359⟩,
  ⟨4223932,4465239⟩,
  ⟨4223807,4465120⟩,
  ⟨4223682,4465001⟩,
  ⟨4223556,4464882⟩,
  ⟨4223431,4464762⟩,
  ⟨4223306,4464643⟩,
  ⟨4223180,4464524⟩,
  ⟨4223055,4464405⟩,
  ⟨4222930,4464286⟩,
  ⟨4222805,4464167⟩,
  ⟨4222679,4464048⟩,
  ⟨4222554,4463929⟩,
  ⟨4222429,4463810⟩,
  ⟨4222304,4463691⟩,
  ⟨4222179,4463572⟩,
  ⟨4222054,4463454⟩,
  ⟨4221929,4463335⟩,
  ⟨4221804,4463216⟩,
  ⟨4221679,4463097⟩,
  ⟨4221554,4462979⟩,
  ⟨4221430,4462860⟩,
  ⟨4221305,4462741⟩,
  ⟨4221180,4462623⟩,
  ⟨4221055,4462504⟩,
  ⟨4220931,4462385⟩,
  ⟨4220806,4462267⟩
]

theorem screenB531900Block03584_03616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03584 screenB531900Boundary03616 screenB531900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3584 screenB531900Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03616_03648 : List CellEndpoint := [
  ⟨4220681,4462148⟩,
  ⟨4220557,4462030⟩,
  ⟨4220432,4461912⟩,
  ⟨4220307,4461793⟩,
  ⟨4220183,4461675⟩,
  ⟨4220058,4461556⟩,
  ⟨4219934,4461438⟩,
  ⟨4219810,4461320⟩,
  ⟨4219685,4461202⟩,
  ⟨4219561,4461083⟩,
  ⟨4219436,4460965⟩,
  ⟨4219312,4460847⟩,
  ⟨4219188,4460729⟩,
  ⟨4219064,4460611⟩,
  ⟨4218939,4460493⟩,
  ⟨4218815,4460374⟩,
  ⟨4218691,4460256⟩,
  ⟨4218567,4460138⟩,
  ⟨4218443,4460020⟩,
  ⟨4218319,4459903⟩,
  ⟨4218195,4459785⟩,
  ⟨4218071,4459667⟩,
  ⟨4217947,4459549⟩,
  ⟨4217823,4459431⟩,
  ⟨4217699,4459313⟩,
  ⟨4217575,4459196⟩,
  ⟨4217451,4459078⟩,
  ⟨4217327,4458960⟩,
  ⟨4217204,4458842⟩,
  ⟨4217080,4458725⟩,
  ⟨4216956,4458607⟩,
  ⟨4216832,4458490⟩
]

theorem screenB531900Block03616_03648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03616 screenB531900Boundary03648 screenB531900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3616 screenB531900Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03648_03680 : List CellEndpoint := [
  ⟨4216709,4458372⟩,
  ⟨4216585,4458255⟩,
  ⟨4216461,4458137⟩,
  ⟨4216338,4458020⟩,
  ⟨4216214,4457902⟩,
  ⟨4216091,4457785⟩,
  ⟨4215967,4457667⟩,
  ⟨4215844,4457550⟩,
  ⟨4215720,4457433⟩,
  ⟨4215597,4457315⟩,
  ⟨4215474,4457198⟩,
  ⟨4215350,4457081⟩,
  ⟨4215227,4456964⟩,
  ⟨4215104,4456846⟩,
  ⟨4214981,4456729⟩,
  ⟨4214857,4456612⟩,
  ⟨4214734,4456495⟩,
  ⟨4214611,4456378⟩,
  ⟨4214488,4456261⟩,
  ⟨4214365,4456144⟩,
  ⟨4214242,4456027⟩,
  ⟨4214119,4455910⟩,
  ⟨4213996,4455793⟩,
  ⟨4213873,4455676⟩,
  ⟨4213750,4455559⟩,
  ⟨4213627,4455443⟩,
  ⟨4213504,4455326⟩,
  ⟨4213381,4455209⟩,
  ⟨4213258,4455092⟩,
  ⟨4213136,4454976⟩,
  ⟨4213013,4454859⟩,
  ⟨4212890,4454742⟩
]

theorem screenB531900Block03648_03680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03648 screenB531900Boundary03680 screenB531900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3648 screenB531900Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03680_03712 : List CellEndpoint := [
  ⟨4212767,4454626⟩,
  ⟨4212645,4454509⟩,
  ⟨4212522,4454393⟩,
  ⟨4212399,4454276⟩,
  ⟨4212277,4454160⟩,
  ⟨4212154,4454043⟩,
  ⟨4212032,4453927⟩,
  ⟨4211909,4453810⟩,
  ⟨4211787,4453694⟩,
  ⟨4211664,4453577⟩,
  ⟨4211542,4453461⟩,
  ⟨4211420,4453345⟩,
  ⟨4211297,4453228⟩,
  ⟨4211175,4453112⟩,
  ⟨4211053,4452996⟩,
  ⟨4210931,4452880⟩,
  ⟨4210808,4452764⟩,
  ⟨4210686,4452648⟩,
  ⟨4210564,4452531⟩,
  ⟨4210442,4452415⟩,
  ⟨4210320,4452299⟩,
  ⟨4210198,4452183⟩,
  ⟨4210076,4452067⟩,
  ⟨4209954,4451951⟩,
  ⟨4209832,4451835⟩,
  ⟨4209710,4451719⟩,
  ⟨4209588,4451604⟩,
  ⟨4209466,4451488⟩,
  ⟨4209344,4451372⟩,
  ⟨4209222,4451256⟩,
  ⟨4209100,4451140⟩,
  ⟨4208979,4451025⟩
]

theorem screenB531900Block03680_03712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03680 screenB531900Boundary03712 screenB531900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3680 screenB531900Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03712_03744 : List CellEndpoint := [
  ⟨4208857,4450909⟩,
  ⟨4208735,4450793⟩,
  ⟨4208614,4450678⟩,
  ⟨4208492,4450562⟩,
  ⟨4208370,4450446⟩,
  ⟨4208249,4450331⟩,
  ⟨4208127,4450215⟩,
  ⟨4208006,4450100⟩,
  ⟨4207884,4449984⟩,
  ⟨4207763,4449869⟩,
  ⟨4207641,4449753⟩,
  ⟨4207520,4449638⟩,
  ⟨4207398,4449523⟩,
  ⟨4207277,4449407⟩,
  ⟨4207156,4449292⟩,
  ⟨4207034,4449177⟩,
  ⟨4206913,4449062⟩,
  ⟨4206792,4448946⟩,
  ⟨4206671,4448831⟩,
  ⟨4206549,4448716⟩,
  ⟨4206428,4448601⟩,
  ⟨4206307,4448486⟩,
  ⟨4206186,4448371⟩,
  ⟨4206065,4448256⟩,
  ⟨4205944,4448140⟩,
  ⟨4205823,4448025⟩,
  ⟨4205702,4447911⟩,
  ⟨4205581,4447796⟩,
  ⟨4205460,4447681⟩,
  ⟨4205339,4447566⟩,
  ⟨4205218,4447451⟩,
  ⟨4205098,4447336⟩
]

theorem screenB531900Block03712_03744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03712 screenB531900Boundary03744 screenB531900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3712 screenB531900Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03744_03776 : List CellEndpoint := [
  ⟨4204977,4447221⟩,
  ⟨4204856,4447107⟩,
  ⟨4204735,4446992⟩,
  ⟨4204614,4446877⟩,
  ⟨4204494,4446762⟩,
  ⟨4204373,4446648⟩,
  ⟨4204253,4446533⟩,
  ⟨4204132,4446418⟩,
  ⟨4204011,4446304⟩,
  ⟨4203891,4446189⟩,
  ⟨4203770,4446075⟩,
  ⟨4203650,4445960⟩,
  ⟨4203529,4445846⟩,
  ⟨4203409,4445731⟩,
  ⟨4203289,4445617⟩,
  ⟨4203168,4445503⟩,
  ⟨4203048,4445388⟩,
  ⟨4202928,4445274⟩,
  ⟨4202807,4445160⟩,
  ⟨4202687,4445045⟩,
  ⟨4202567,4444931⟩,
  ⟨4202447,4444817⟩,
  ⟨4202326,4444703⟩,
  ⟨4202206,4444588⟩,
  ⟨4202086,4444474⟩,
  ⟨4201966,4444360⟩,
  ⟨4201846,4444246⟩,
  ⟨4201726,4444132⟩,
  ⟨4201606,4444018⟩,
  ⟨4201486,4443904⟩,
  ⟨4201366,4443790⟩,
  ⟨4201246,4443676⟩
]

theorem screenB531900Block03744_03776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03744 screenB531900Boundary03776 screenB531900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3744 screenB531900Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03776_03808 : List CellEndpoint := [
  ⟨4201126,4443562⟩,
  ⟨4201006,4443448⟩,
  ⟨4200887,4443334⟩,
  ⟨4200767,4443221⟩,
  ⟨4200647,4443107⟩,
  ⟨4200527,4442993⟩,
  ⟨4200408,4442879⟩,
  ⟨4200288,4442766⟩,
  ⟨4200168,4442652⟩,
  ⟨4200049,4442538⟩,
  ⟨4199929,4442425⟩,
  ⟨4199810,4442311⟩,
  ⟨4199690,4442197⟩,
  ⟨4199571,4442084⟩,
  ⟨4199451,4441970⟩,
  ⟨4199332,4441857⟩,
  ⟨4199212,4441743⟩,
  ⟨4199093,4441630⟩,
  ⟨4198973,4441516⟩,
  ⟨4198854,4441403⟩,
  ⟨4198735,4441290⟩,
  ⟨4198615,4441176⟩,
  ⟨4198496,4441063⟩,
  ⟨4198377,4440950⟩,
  ⟨4198258,4440836⟩,
  ⟨4198139,4440723⟩,
  ⟨4198019,4440610⟩,
  ⟨4197900,4440497⟩,
  ⟨4197781,4440384⟩,
  ⟨4197662,4440271⟩,
  ⟨4197543,4440157⟩,
  ⟨4197424,4440044⟩
]

theorem screenB531900Block03776_03808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03776 screenB531900Boundary03808 screenB531900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3776 screenB531900Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03808_03840 : List CellEndpoint := [
  ⟨4197305,4439931⟩,
  ⟨4197186,4439818⟩,
  ⟨4197067,4439705⟩,
  ⟨4196949,4439592⟩,
  ⟨4196830,4439479⟩,
  ⟨4196711,4439367⟩,
  ⟨4196592,4439254⟩,
  ⟨4196473,4439141⟩,
  ⟨4196354,4439028⟩,
  ⟨4196236,4438915⟩,
  ⟨4196117,4438802⟩,
  ⟨4195998,4438690⟩,
  ⟨4195880,4438577⟩,
  ⟨4195761,4438464⟩,
  ⟨4195643,4438352⟩,
  ⟨4195524,4438239⟩,
  ⟨4195406,4438126⟩,
  ⟨4195287,4438014⟩,
  ⟨4195169,4437901⟩,
  ⟨4195050,4437789⟩,
  ⟨4194932,4437676⟩,
  ⟨4194813,4437564⟩,
  ⟨4194695,4437451⟩,
  ⟨4194577,4437339⟩,
  ⟨4194458,4437226⟩,
  ⟨4194340,4437114⟩,
  ⟨4194222,4437002⟩,
  ⟨4194104,4436889⟩,
  ⟨4193985,4436777⟩,
  ⟨4193867,4436665⟩,
  ⟨4193749,4436552⟩,
  ⟨4193631,4436440⟩
]

theorem screenB531900Block03808_03840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03808 screenB531900Boundary03840 screenB531900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3808 screenB531900Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03840_03872 : List CellEndpoint := [
  ⟨4193513,4436328⟩,
  ⟨4193395,4436216⟩,
  ⟨4193277,4436104⟩,
  ⟨4193159,4435992⟩,
  ⟨4193041,4435880⟩,
  ⟨4192923,4435768⟩,
  ⟨4192805,4435656⟩,
  ⟨4192687,4435544⟩,
  ⟨4192569,4435432⟩,
  ⟨4192452,4435320⟩,
  ⟨4192334,4435208⟩,
  ⟨4192216,4435096⟩,
  ⟨4192098,4434984⟩,
  ⟨4191981,4434872⟩,
  ⟨4191863,4434760⟩,
  ⟨4191745,4434648⟩,
  ⟨4191628,4434537⟩,
  ⟨4191510,4434425⟩,
  ⟨4191392,4434313⟩,
  ⟨4191275,4434202⟩,
  ⟨4191157,4434090⟩,
  ⟨4191040,4433978⟩,
  ⟨4190922,4433867⟩,
  ⟨4190805,4433755⟩,
  ⟨4190687,4433644⟩,
  ⟨4190570,4433532⟩,
  ⟨4190453,4433421⟩,
  ⟨4190335,4433309⟩,
  ⟨4190218,4433198⟩,
  ⟨4190101,4433086⟩,
  ⟨4189984,4432975⟩,
  ⟨4189866,4432863⟩
]

theorem screenB531900Block03840_03872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03840 screenB531900Boundary03872 screenB531900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3840 screenB531900Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03872_03904 : List CellEndpoint := [
  ⟨4189749,4432752⟩,
  ⟨4189632,4432641⟩,
  ⟨4189515,4432530⟩,
  ⟨4189398,4432418⟩,
  ⟨4189281,4432307⟩,
  ⟨4189164,4432196⟩,
  ⟨4189047,4432085⟩,
  ⟨4188930,4431973⟩,
  ⟨4188813,4431862⟩,
  ⟨4188696,4431751⟩,
  ⟨4188579,4431640⟩,
  ⟨4188462,4431529⟩,
  ⟨4188345,4431418⟩,
  ⟨4188228,4431307⟩,
  ⟨4188111,4431196⟩,
  ⟨4187994,4431085⟩,
  ⟨4187878,4430974⟩,
  ⟨4187761,4430863⟩,
  ⟨4187644,4430752⟩,
  ⟨4187528,4430642⟩,
  ⟨4187411,4430531⟩,
  ⟨4187294,4430420⟩,
  ⟨4187178,4430309⟩,
  ⟨4187061,4430198⟩,
  ⟨4186945,4430088⟩,
  ⟨4186828,4429977⟩,
  ⟨4186712,4429866⟩,
  ⟨4186595,4429756⟩,
  ⟨4186479,4429645⟩,
  ⟨4186362,4429535⟩,
  ⟨4186246,4429424⟩,
  ⟨4186130,4429313⟩
]

theorem screenB531900Block03872_03904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03872 screenB531900Boundary03904 screenB531900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3872 screenB531900Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03904_03936 : List CellEndpoint := [
  ⟨4186013,4429203⟩,
  ⟨4185897,4429092⟩,
  ⟨4185781,4428982⟩,
  ⟨4185664,4428872⟩,
  ⟨4185548,4428761⟩,
  ⟨4185432,4428651⟩,
  ⟨4185316,4428540⟩,
  ⟨4185200,4428430⟩,
  ⟨4185084,4428320⟩,
  ⟨4184967,4428210⟩,
  ⟨4184851,4428099⟩,
  ⟨4184735,4427989⟩,
  ⟨4184619,4427879⟩,
  ⟨4184503,4427769⟩,
  ⟨4184387,4427659⟩,
  ⟨4184271,4427548⟩,
  ⟨4184156,4427438⟩,
  ⟨4184040,4427328⟩,
  ⟨4183924,4427218⟩,
  ⟨4183808,4427108⟩,
  ⟨4183692,4426998⟩,
  ⟨4183576,4426888⟩,
  ⟨4183461,4426778⟩,
  ⟨4183345,4426668⟩,
  ⟨4183229,4426558⟩,
  ⟨4183114,4426449⟩,
  ⟨4182998,4426339⟩,
  ⟨4182882,4426229⟩,
  ⟨4182767,4426119⟩,
  ⟨4182651,4426009⟩,
  ⟨4182536,4425900⟩,
  ⟨4182420,4425790⟩
]

theorem screenB531900Block03904_03936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03904 screenB531900Boundary03936 screenB531900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3904 screenB531900Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03936_03968 : List CellEndpoint := [
  ⟨4182305,4425680⟩,
  ⟨4182189,4425571⟩,
  ⟨4182074,4425461⟩,
  ⟨4181958,4425351⟩,
  ⟨4181843,4425242⟩,
  ⟨4181728,4425132⟩,
  ⟨4181612,4425023⟩,
  ⟨4181497,4424913⟩,
  ⟨4181382,4424804⟩,
  ⟨4181267,4424694⟩,
  ⟨4181151,4424585⟩,
  ⟨4181036,4424475⟩,
  ⟨4180921,4424366⟩,
  ⟨4180806,4424257⟩,
  ⟨4180691,4424147⟩,
  ⟨4180576,4424038⟩,
  ⟨4180461,4423929⟩,
  ⟨4180346,4423819⟩,
  ⟨4180231,4423710⟩,
  ⟨4180116,4423601⟩,
  ⟨4180001,4423492⟩,
  ⟨4179886,4423383⟩,
  ⟨4179771,4423273⟩,
  ⟨4179656,4423164⟩,
  ⟨4179541,4423055⟩,
  ⟨4179426,4422946⟩,
  ⟨4179312,4422837⟩,
  ⟨4179197,4422728⟩,
  ⟨4179082,4422619⟩,
  ⟨4178967,4422510⟩,
  ⟨4178853,4422401⟩,
  ⟨4178738,4422292⟩
]

theorem screenB531900Block03936_03968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03936 screenB531900Boundary03968 screenB531900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3936 screenB531900Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03968_04000 : List CellEndpoint := [
  ⟨4178623,4422183⟩,
  ⟨4178509,4422075⟩,
  ⟨4178394,4421966⟩,
  ⟨4178280,4421857⟩,
  ⟨4178165,4421748⟩,
  ⟨4178051,4421639⟩,
  ⟨4177936,4421531⟩,
  ⟨4177822,4421422⟩,
  ⟨4177707,4421313⟩,
  ⟨4177593,4421205⟩,
  ⟨4177478,4421096⟩,
  ⟨4177364,4420987⟩,
  ⟨4177250,4420879⟩,
  ⟨4177135,4420770⟩,
  ⟨4177021,4420662⟩,
  ⟨4176907,4420553⟩,
  ⟨4176793,4420445⟩,
  ⟨4176678,4420336⟩,
  ⟨4176564,4420228⟩,
  ⟨4176450,4420119⟩,
  ⟨4176336,4420011⟩,
  ⟨4176222,4419903⟩,
  ⟨4176108,4419794⟩,
  ⟨4175994,4419686⟩,
  ⟨4175880,4419578⟩,
  ⟨4175766,4419469⟩,
  ⟨4175652,4419361⟩,
  ⟨4175538,4419253⟩,
  ⟨4175424,4419145⟩,
  ⟨4175310,4419037⟩,
  ⟨4175196,4418928⟩,
  ⟨4175082,4418820⟩
]

theorem screenB531900Block03968_04000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03968 screenB531900Boundary04000 screenB531900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3968 screenB531900Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04000_04032 : List CellEndpoint := [
  ⟨4174969,4418712⟩,
  ⟨4174855,4418604⟩,
  ⟨4174741,4418496⟩,
  ⟨4174627,4418388⟩,
  ⟨4174514,4418280⟩,
  ⟨4174400,4418172⟩,
  ⟨4174286,4418064⟩,
  ⟨4174173,4417956⟩,
  ⟨4174059,4417848⟩,
  ⟨4173945,4417741⟩,
  ⟨4173832,4417633⟩,
  ⟨4173718,4417525⟩,
  ⟨4173605,4417417⟩,
  ⟨4173491,4417309⟩,
  ⟨4173378,4417202⟩,
  ⟨4173264,4417094⟩,
  ⟨4173151,4416986⟩,
  ⟨4173038,4416878⟩,
  ⟨4172924,4416771⟩,
  ⟨4172811,4416663⟩,
  ⟨4172698,4416556⟩,
  ⟨4172584,4416448⟩,
  ⟨4172471,4416340⟩,
  ⟨4172358,4416233⟩,
  ⟨4172245,4416125⟩,
  ⟨4172132,4416018⟩,
  ⟨4172018,4415910⟩,
  ⟨4171905,4415803⟩,
  ⟨4171792,4415696⟩,
  ⟨4171679,4415588⟩,
  ⟨4171566,4415481⟩,
  ⟨4171453,4415374⟩
]

theorem screenB531900Block04000_04032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04000 screenB531900Boundary04032 screenB531900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4000 screenB531900Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04032_04064 : List CellEndpoint := [
  ⟨4171340,4415266⟩,
  ⟨4171227,4415159⟩,
  ⟨4171114,4415052⟩,
  ⟨4171001,4414944⟩,
  ⟨4170888,4414837⟩,
  ⟨4170775,4414730⟩,
  ⟨4170663,4414623⟩,
  ⟨4170550,4414516⟩,
  ⟨4170437,4414409⟩,
  ⟨4170324,4414302⟩,
  ⟨4170211,4414194⟩,
  ⟨4170099,4414087⟩,
  ⟨4169986,4413980⟩,
  ⟨4169873,4413873⟩,
  ⟨4169761,4413766⟩,
  ⟨4169648,4413659⟩,
  ⟨4169536,4413553⟩,
  ⟨4169423,4413446⟩,
  ⟨4169310,4413339⟩,
  ⟨4169198,4413232⟩,
  ⟨4169085,4413125⟩,
  ⟨4168973,4413018⟩,
  ⟨4168860,4412912⟩,
  ⟨4168748,4412805⟩,
  ⟨4168636,4412698⟩,
  ⟨4168523,4412591⟩,
  ⟨4168411,4412485⟩,
  ⟨4168299,4412378⟩,
  ⟨4168186,4412271⟩,
  ⟨4168074,4412165⟩,
  ⟨4167962,4412058⟩,
  ⟨4167850,4411952⟩
]

theorem screenB531900Block04032_04064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04032 screenB531900Boundary04064 screenB531900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4032 screenB531900Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04064_04096 : List CellEndpoint := [
  ⟨4167737,4411845⟩,
  ⟨4167625,4411739⟩,
  ⟨4167513,4411632⟩,
  ⟨4167401,4411526⟩,
  ⟨4167289,4411419⟩,
  ⟨4167177,4411313⟩,
  ⟨4167065,4411206⟩,
  ⟨4166953,4411100⟩,
  ⟨4166841,4410994⟩,
  ⟨4166729,4410887⟩,
  ⟨4166617,4410781⟩,
  ⟨4166505,4410675⟩,
  ⟨4166393,4410568⟩,
  ⟨4166281,4410462⟩,
  ⟨4166169,4410356⟩,
  ⟨4166057,4410250⟩,
  ⟨4165946,4410144⟩,
  ⟨4165834,4410037⟩,
  ⟨4165722,4409931⟩,
  ⟨4165610,4409825⟩,
  ⟨4165499,4409719⟩,
  ⟨4165387,4409613⟩,
  ⟨4165275,4409507⟩,
  ⟨4165164,4409401⟩,
  ⟨4165052,4409295⟩,
  ⟨4164941,4409189⟩,
  ⟨4164829,4409083⟩,
  ⟨4164717,4408977⟩,
  ⟨4164606,4408872⟩,
  ⟨4164494,4408766⟩,
  ⟨4164383,4408660⟩,
  ⟨4164272,4408554⟩
]

theorem screenB531900Block04064_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04064 screenB531900Boundary04096 screenB531900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4064 screenB531900Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03072_03136 : List CellEndpoint := screenB531900Rows03072_03104++screenB531900Rows03104_03136
theorem screenB531900Block03072_03136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary03136 screenB531900Rows03072_03136 :=
  screenB531900Block03072_03104.append screenB531900Block03104_03136

def screenB531900Rows03136_03200 : List CellEndpoint := screenB531900Rows03136_03168++screenB531900Rows03168_03200
theorem screenB531900Block03136_03200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03136 screenB531900Boundary03200 screenB531900Rows03136_03200 :=
  screenB531900Block03136_03168.append screenB531900Block03168_03200

def screenB531900Rows03072_03200 : List CellEndpoint := screenB531900Rows03072_03136++screenB531900Rows03136_03200
theorem screenB531900Block03072_03200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary03200 screenB531900Rows03072_03200 :=
  screenB531900Block03072_03136.append screenB531900Block03136_03200

def screenB531900Rows03200_03264 : List CellEndpoint := screenB531900Rows03200_03232++screenB531900Rows03232_03264
theorem screenB531900Block03200_03264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03200 screenB531900Boundary03264 screenB531900Rows03200_03264 :=
  screenB531900Block03200_03232.append screenB531900Block03232_03264

def screenB531900Rows03264_03328 : List CellEndpoint := screenB531900Rows03264_03296++screenB531900Rows03296_03328
theorem screenB531900Block03264_03328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03264 screenB531900Boundary03328 screenB531900Rows03264_03328 :=
  screenB531900Block03264_03296.append screenB531900Block03296_03328

def screenB531900Rows03200_03328 : List CellEndpoint := screenB531900Rows03200_03264++screenB531900Rows03264_03328
theorem screenB531900Block03200_03328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03200 screenB531900Boundary03328 screenB531900Rows03200_03328 :=
  screenB531900Block03200_03264.append screenB531900Block03264_03328

def screenB531900Rows03072_03328 : List CellEndpoint := screenB531900Rows03072_03200++screenB531900Rows03200_03328
theorem screenB531900Block03072_03328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary03328 screenB531900Rows03072_03328 :=
  screenB531900Block03072_03200.append screenB531900Block03200_03328

def screenB531900Rows03328_03392 : List CellEndpoint := screenB531900Rows03328_03360++screenB531900Rows03360_03392
theorem screenB531900Block03328_03392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03328 screenB531900Boundary03392 screenB531900Rows03328_03392 :=
  screenB531900Block03328_03360.append screenB531900Block03360_03392

def screenB531900Rows03392_03456 : List CellEndpoint := screenB531900Rows03392_03424++screenB531900Rows03424_03456
theorem screenB531900Block03392_03456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03392 screenB531900Boundary03456 screenB531900Rows03392_03456 :=
  screenB531900Block03392_03424.append screenB531900Block03424_03456

def screenB531900Rows03328_03456 : List CellEndpoint := screenB531900Rows03328_03392++screenB531900Rows03392_03456
theorem screenB531900Block03328_03456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03328 screenB531900Boundary03456 screenB531900Rows03328_03456 :=
  screenB531900Block03328_03392.append screenB531900Block03392_03456

def screenB531900Rows03456_03520 : List CellEndpoint := screenB531900Rows03456_03488++screenB531900Rows03488_03520
theorem screenB531900Block03456_03520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03456 screenB531900Boundary03520 screenB531900Rows03456_03520 :=
  screenB531900Block03456_03488.append screenB531900Block03488_03520

def screenB531900Rows03520_03584 : List CellEndpoint := screenB531900Rows03520_03552++screenB531900Rows03552_03584
theorem screenB531900Block03520_03584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03520 screenB531900Boundary03584 screenB531900Rows03520_03584 :=
  screenB531900Block03520_03552.append screenB531900Block03552_03584

def screenB531900Rows03456_03584 : List CellEndpoint := screenB531900Rows03456_03520++screenB531900Rows03520_03584
theorem screenB531900Block03456_03584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03456 screenB531900Boundary03584 screenB531900Rows03456_03584 :=
  screenB531900Block03456_03520.append screenB531900Block03520_03584

def screenB531900Rows03328_03584 : List CellEndpoint := screenB531900Rows03328_03456++screenB531900Rows03456_03584
theorem screenB531900Block03328_03584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03328 screenB531900Boundary03584 screenB531900Rows03328_03584 :=
  screenB531900Block03328_03456.append screenB531900Block03456_03584

def screenB531900Rows03072_03584 : List CellEndpoint := screenB531900Rows03072_03328++screenB531900Rows03328_03584
theorem screenB531900Block03072_03584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary03584 screenB531900Rows03072_03584 :=
  screenB531900Block03072_03328.append screenB531900Block03328_03584

def screenB531900Rows03584_03648 : List CellEndpoint := screenB531900Rows03584_03616++screenB531900Rows03616_03648
theorem screenB531900Block03584_03648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03584 screenB531900Boundary03648 screenB531900Rows03584_03648 :=
  screenB531900Block03584_03616.append screenB531900Block03616_03648

def screenB531900Rows03648_03712 : List CellEndpoint := screenB531900Rows03648_03680++screenB531900Rows03680_03712
theorem screenB531900Block03648_03712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03648 screenB531900Boundary03712 screenB531900Rows03648_03712 :=
  screenB531900Block03648_03680.append screenB531900Block03680_03712

def screenB531900Rows03584_03712 : List CellEndpoint := screenB531900Rows03584_03648++screenB531900Rows03648_03712
theorem screenB531900Block03584_03712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03584 screenB531900Boundary03712 screenB531900Rows03584_03712 :=
  screenB531900Block03584_03648.append screenB531900Block03648_03712

def screenB531900Rows03712_03776 : List CellEndpoint := screenB531900Rows03712_03744++screenB531900Rows03744_03776
theorem screenB531900Block03712_03776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03712 screenB531900Boundary03776 screenB531900Rows03712_03776 :=
  screenB531900Block03712_03744.append screenB531900Block03744_03776

def screenB531900Rows03776_03840 : List CellEndpoint := screenB531900Rows03776_03808++screenB531900Rows03808_03840
theorem screenB531900Block03776_03840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03776 screenB531900Boundary03840 screenB531900Rows03776_03840 :=
  screenB531900Block03776_03808.append screenB531900Block03808_03840

def screenB531900Rows03712_03840 : List CellEndpoint := screenB531900Rows03712_03776++screenB531900Rows03776_03840
theorem screenB531900Block03712_03840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03712 screenB531900Boundary03840 screenB531900Rows03712_03840 :=
  screenB531900Block03712_03776.append screenB531900Block03776_03840

def screenB531900Rows03584_03840 : List CellEndpoint := screenB531900Rows03584_03712++screenB531900Rows03712_03840
theorem screenB531900Block03584_03840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03584 screenB531900Boundary03840 screenB531900Rows03584_03840 :=
  screenB531900Block03584_03712.append screenB531900Block03712_03840

def screenB531900Rows03840_03904 : List CellEndpoint := screenB531900Rows03840_03872++screenB531900Rows03872_03904
theorem screenB531900Block03840_03904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03840 screenB531900Boundary03904 screenB531900Rows03840_03904 :=
  screenB531900Block03840_03872.append screenB531900Block03872_03904

def screenB531900Rows03904_03968 : List CellEndpoint := screenB531900Rows03904_03936++screenB531900Rows03936_03968
theorem screenB531900Block03904_03968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03904 screenB531900Boundary03968 screenB531900Rows03904_03968 :=
  screenB531900Block03904_03936.append screenB531900Block03936_03968

def screenB531900Rows03840_03968 : List CellEndpoint := screenB531900Rows03840_03904++screenB531900Rows03904_03968
theorem screenB531900Block03840_03968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03840 screenB531900Boundary03968 screenB531900Rows03840_03968 :=
  screenB531900Block03840_03904.append screenB531900Block03904_03968

def screenB531900Rows03968_04032 : List CellEndpoint := screenB531900Rows03968_04000++screenB531900Rows04000_04032
theorem screenB531900Block03968_04032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03968 screenB531900Boundary04032 screenB531900Rows03968_04032 :=
  screenB531900Block03968_04000.append screenB531900Block04000_04032

def screenB531900Rows04032_04096 : List CellEndpoint := screenB531900Rows04032_04064++screenB531900Rows04064_04096
theorem screenB531900Block04032_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04032 screenB531900Boundary04096 screenB531900Rows04032_04096 :=
  screenB531900Block04032_04064.append screenB531900Block04064_04096

def screenB531900Rows03968_04096 : List CellEndpoint := screenB531900Rows03968_04032++screenB531900Rows04032_04096
theorem screenB531900Block03968_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03968 screenB531900Boundary04096 screenB531900Rows03968_04096 :=
  screenB531900Block03968_04032.append screenB531900Block04032_04096

def screenB531900Rows03840_04096 : List CellEndpoint := screenB531900Rows03840_03968++screenB531900Rows03968_04096
theorem screenB531900Block03840_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03840 screenB531900Boundary04096 screenB531900Rows03840_04096 :=
  screenB531900Block03840_03968.append screenB531900Block03968_04096

def screenB531900Rows03584_04096 : List CellEndpoint := screenB531900Rows03584_03840++screenB531900Rows03840_04096
theorem screenB531900Block03584_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03584 screenB531900Boundary04096 screenB531900Rows03584_04096 :=
  screenB531900Block03584_03840.append screenB531900Block03840_04096

def screenB531900Rows03072_04096 : List CellEndpoint := screenB531900Rows03072_03584++screenB531900Rows03584_04096
theorem screenB531900Block03072_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03072 screenB531900Boundary04096 screenB531900Rows03072_04096 :=
  screenB531900Block03072_03584.append screenB531900Block03584_04096

end V8.RealModel.ScreenGrid
