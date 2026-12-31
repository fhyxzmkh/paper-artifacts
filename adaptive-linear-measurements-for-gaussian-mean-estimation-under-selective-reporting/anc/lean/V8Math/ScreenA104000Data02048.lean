import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows02048_02080 : List CellEndpoint := [
  ⟨4084578,4333071⟩,
  ⟨4084351,4332856⟩,
  ⟨4084124,4332641⟩,
  ⟨4083898,4332426⟩,
  ⟨4083672,4332212⟩,
  ⟨4083446,4331997⟩,
  ⟨4083219,4331783⟩,
  ⟨4082993,4331568⟩,
  ⟨4082767,4331354⟩,
  ⟨4082542,4331140⟩,
  ⟨4082316,4330926⟩,
  ⟨4082090,4330712⟩,
  ⟨4081865,4330498⟩,
  ⟨4081639,4330285⟩,
  ⟨4081414,4330071⟩,
  ⟨4081189,4329858⟩,
  ⟨4080964,4329644⟩,
  ⟨4080739,4329431⟩,
  ⟨4080514,4329217⟩,
  ⟨4080289,4329004⟩,
  ⟨4080064,4328791⟩,
  ⟨4079839,4328578⟩,
  ⟨4079615,4328365⟩,
  ⟨4079390,4328153⟩,
  ⟨4079166,4327940⟩,
  ⟨4078942,4327727⟩,
  ⟨4078718,4327515⟩,
  ⟨4078494,4327302⟩,
  ⟨4078270,4327090⟩,
  ⟨4078046,4326878⟩,
  ⟨4077822,4326666⟩,
  ⟨4077598,4326454⟩
]

theorem screenA104000Block02048_02080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary02080 screenA104000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2048 screenA104000Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02080_02112 : List CellEndpoint := [
  ⟨4077375,4326242⟩,
  ⟨4077151,4326030⟩,
  ⟨4076928,4325818⟩,
  ⟨4076704,4325606⟩,
  ⟨4076481,4325395⟩,
  ⟨4076258,4325183⟩,
  ⟨4076035,4324972⟩,
  ⟨4075812,4324761⟩,
  ⟨4075589,4324549⟩,
  ⟨4075367,4324338⟩,
  ⟨4075144,4324127⟩,
  ⟨4074922,4323916⟩,
  ⟨4074699,4323705⟩,
  ⟨4074477,4323495⟩,
  ⟨4074255,4323284⟩,
  ⟨4074032,4323073⟩,
  ⟨4073810,4322863⟩,
  ⟨4073588,4322653⟩,
  ⟨4073366,4322442⟩,
  ⟨4073145,4322232⟩,
  ⟨4072923,4322022⟩,
  ⟨4072701,4321812⟩,
  ⟨4072480,4321602⟩,
  ⟨4072259,4321392⟩,
  ⟨4072037,4321182⟩,
  ⟨4071816,4320973⟩,
  ⟨4071595,4320763⟩,
  ⟨4071374,4320554⟩,
  ⟨4071153,4320344⟩,
  ⟨4070932,4320135⟩,
  ⟨4070711,4319926⟩,
  ⟨4070491,4319716⟩
]

theorem screenA104000Block02080_02112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02080 screenA104000Boundary02112 screenA104000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2080 screenA104000Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02112_02144 : List CellEndpoint := [
  ⟨4070270,4319507⟩,
  ⟨4070050,4319298⟩,
  ⟨4069830,4319090⟩,
  ⟨4069609,4318881⟩,
  ⟨4069389,4318672⟩,
  ⟨4069169,4318464⟩,
  ⟨4068949,4318255⟩,
  ⟨4068729,4318047⟩,
  ⟨4068509,4317838⟩,
  ⟨4068290,4317630⟩,
  ⟨4068070,4317422⟩,
  ⟨4067850,4317214⟩,
  ⟨4067631,4317006⟩,
  ⟨4067412,4316798⟩,
  ⟨4067192,4316590⟩,
  ⟨4066973,4316383⟩,
  ⟨4066754,4316175⟩,
  ⟨4066535,4315967⟩,
  ⟨4066316,4315760⟩,
  ⟨4066098,4315553⟩,
  ⟨4065879,4315345⟩,
  ⟨4065660,4315138⟩,
  ⟨4065442,4314931⟩,
  ⟨4065223,4314724⟩,
  ⟨4065005,4314517⟩,
  ⟨4064787,4314310⟩,
  ⟨4064569,4314104⟩,
  ⟨4064351,4313897⟩,
  ⟨4064133,4313690⟩,
  ⟨4063915,4313484⟩,
  ⟨4063697,4313278⟩,
  ⟨4063479,4313071⟩
]

theorem screenA104000Block02112_02144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02112 screenA104000Boundary02144 screenA104000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2112 screenA104000Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02144_02176 : List CellEndpoint := [
  ⟨4063262,4312865⟩,
  ⟨4063044,4312659⟩,
  ⟨4062827,4312453⟩,
  ⟨4062610,4312247⟩,
  ⟨4062392,4312041⟩,
  ⟨4062175,4311835⟩,
  ⟨4061958,4311630⟩,
  ⟨4061741,4311424⟩,
  ⟨4061524,4311219⟩,
  ⟨4061308,4311013⟩,
  ⟨4061091,4310808⟩,
  ⟨4060874,4310603⟩,
  ⟨4060658,4310397⟩,
  ⟨4060441,4310192⟩,
  ⟨4060225,4309987⟩,
  ⟨4060009,4309782⟩,
  ⟨4059793,4309578⟩,
  ⟨4059577,4309373⟩,
  ⟨4059361,4309168⟩,
  ⟨4059145,4308964⟩,
  ⟨4058929,4308759⟩,
  ⟨4058713,4308555⟩,
  ⟨4058498,4308350⟩,
  ⟨4058282,4308146⟩,
  ⟨4058067,4307942⟩,
  ⟨4057851,4307738⟩,
  ⟨4057636,4307534⟩,
  ⟨4057421,4307330⟩,
  ⟨4057206,4307126⟩,
  ⟨4056991,4306923⟩,
  ⟨4056776,4306719⟩,
  ⟨4056561,4306515⟩
]

theorem screenA104000Block02144_02176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02144 screenA104000Boundary02176 screenA104000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2144 screenA104000Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02176_02208 : List CellEndpoint := [
  ⟨4056346,4306312⟩,
  ⟨4056132,4306109⟩,
  ⟨4055917,4305905⟩,
  ⟨4055703,4305702⟩,
  ⟨4055488,4305499⟩,
  ⟨4055274,4305296⟩,
  ⟨4055060,4305093⟩,
  ⟨4054846,4304890⟩,
  ⟨4054632,4304687⟩,
  ⟨4054418,4304485⟩,
  ⟨4054204,4304282⟩,
  ⟨4053990,4304080⟩,
  ⟨4053776,4303877⟩,
  ⟨4053563,4303675⟩,
  ⟨4053349,4303472⟩,
  ⟨4053136,4303270⟩,
  ⟨4052923,4303068⟩,
  ⟨4052709,4302866⟩,
  ⟨4052496,4302664⟩,
  ⟨4052283,4302462⟩,
  ⟨4052070,4302261⟩,
  ⟨4051857,4302059⟩,
  ⟨4051645,4301857⟩,
  ⟨4051432,4301656⟩,
  ⟨4051219,4301454⟩,
  ⟨4051007,4301253⟩,
  ⟨4050794,4301052⟩,
  ⟨4050582,4300850⟩,
  ⟨4050370,4300649⟩,
  ⟨4050157,4300448⟩,
  ⟨4049945,4300247⟩,
  ⟨4049733,4300046⟩
]

theorem screenA104000Block02176_02208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02176 screenA104000Boundary02208 screenA104000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2176 screenA104000Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02208_02240 : List CellEndpoint := [
  ⟨4049521,4299846⟩,
  ⟨4049309,4299645⟩,
  ⟨4049098,4299444⟩,
  ⟨4048886,4299244⟩,
  ⟨4048674,4299043⟩,
  ⟨4048463,4298843⟩,
  ⟨4048252,4298643⟩,
  ⟨4048040,4298442⟩,
  ⟨4047829,4298242⟩,
  ⟨4047618,4298042⟩,
  ⟨4047407,4297842⟩,
  ⟨4047196,4297642⟩,
  ⟨4046985,4297443⟩,
  ⟨4046774,4297243⟩,
  ⟨4046563,4297043⟩,
  ⟨4046353,4296844⟩,
  ⟨4046142,4296644⟩,
  ⟨4045931,4296445⟩,
  ⟨4045721,4296246⟩,
  ⟨4045511,4296046⟩,
  ⟨4045301,4295847⟩,
  ⟨4045090,4295648⟩,
  ⟨4044880,4295449⟩,
  ⟨4044670,4295250⟩,
  ⟨4044460,4295051⟩,
  ⟨4044251,4294853⟩,
  ⟨4044041,4294654⟩,
  ⟨4043831,4294455⟩,
  ⟨4043622,4294257⟩,
  ⟨4043412,4294058⟩,
  ⟨4043203,4293860⟩,
  ⟨4042994,4293662⟩
]

theorem screenA104000Block02208_02240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02208 screenA104000Boundary02240 screenA104000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2208 screenA104000Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02240_02272 : List CellEndpoint := [
  ⟨4042784,4293464⟩,
  ⟨4042575,4293266⟩,
  ⟨4042366,4293068⟩,
  ⟨4042157,4292870⟩,
  ⟨4041948,4292672⟩,
  ⟨4041739,4292474⟩,
  ⟨4041531,4292276⟩,
  ⟨4041322,4292079⟩,
  ⟨4041114,4291881⟩,
  ⟨4040905,4291684⟩,
  ⟨4040697,4291486⟩,
  ⟨4040488,4291289⟩,
  ⟨4040280,4291092⟩,
  ⟨4040072,4290895⟩,
  ⟨4039864,4290697⟩,
  ⟨4039656,4290500⟩,
  ⟨4039448,4290304⟩,
  ⟨4039240,4290107⟩,
  ⟨4039032,4289910⟩,
  ⟨4038825,4289713⟩,
  ⟨4038617,4289517⟩,
  ⟨4038410,4289320⟩,
  ⟨4038202,4289124⟩,
  ⟨4037995,4288927⟩,
  ⟨4037788,4288731⟩,
  ⟨4037581,4288535⟩,
  ⟨4037374,4288339⟩,
  ⟨4037167,4288143⟩,
  ⟨4036960,4287947⟩,
  ⟨4036753,4287751⟩,
  ⟨4036546,4287555⟩,
  ⟨4036339,4287359⟩
]

theorem screenA104000Block02240_02272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02240 screenA104000Boundary02272 screenA104000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2240 screenA104000Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02272_02304 : List CellEndpoint := [
  ⟨4036133,4287164⟩,
  ⟨4035926,4286968⟩,
  ⟨4035720,4286773⟩,
  ⟨4035514,4286577⟩,
  ⟨4035307,4286382⟩,
  ⟨4035101,4286187⟩,
  ⟨4034895,4285991⟩,
  ⟨4034689,4285796⟩,
  ⟨4034483,4285601⟩,
  ⟨4034277,4285406⟩,
  ⟨4034071,4285211⟩,
  ⟨4033866,4285017⟩,
  ⟨4033660,4284822⟩,
  ⟨4033455,4284627⟩,
  ⟨4033249,4284433⟩,
  ⟨4033044,4284238⟩,
  ⟨4032838,4284044⟩,
  ⟨4032633,4283849⟩,
  ⟨4032428,4283655⟩,
  ⟨4032223,4283461⟩,
  ⟨4032018,4283267⟩,
  ⟨4031813,4283073⟩,
  ⟨4031608,4282879⟩,
  ⟨4031404,4282685⟩,
  ⟨4031199,4282491⟩,
  ⟨4030994,4282298⟩,
  ⟨4030790,4282104⟩,
  ⟨4030586,4281910⟩,
  ⟨4030381,4281717⟩,
  ⟨4030177,4281523⟩,
  ⟨4029973,4281330⟩,
  ⟨4029769,4281137⟩
]

theorem screenA104000Block02272_02304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02272 screenA104000Boundary02304 screenA104000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2272 screenA104000Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02304_02336 : List CellEndpoint := [
  ⟨4029565,4280944⟩,
  ⟨4029361,4280750⟩,
  ⟨4029157,4280557⟩,
  ⟨4028953,4280364⟩,
  ⟨4028749,4280172⟩,
  ⟨4028546,4279979⟩,
  ⟨4028342,4279786⟩,
  ⟨4028139,4279593⟩,
  ⟨4027935,4279401⟩,
  ⟨4027732,4279208⟩,
  ⟨4027529,4279016⟩,
  ⟨4027326,4278823⟩,
  ⟨4027123,4278631⟩,
  ⟨4026920,4278439⟩,
  ⟨4026717,4278247⟩,
  ⟨4026514,4278055⟩,
  ⟨4026311,4277863⟩,
  ⟨4026108,4277671⟩,
  ⟨4025906,4277479⟩,
  ⟨4025703,4277287⟩,
  ⟨4025501,4277096⟩,
  ⟨4025298,4276904⟩,
  ⟨4025096,4276712⟩,
  ⟨4024894,4276521⟩,
  ⟨4024692,4276330⟩,
  ⟨4024490,4276138⟩,
  ⟨4024288,4275947⟩,
  ⟨4024086,4275756⟩,
  ⟨4023884,4275565⟩,
  ⟨4023682,4275374⟩,
  ⟨4023481,4275183⟩,
  ⟨4023279,4274992⟩
]

theorem screenA104000Block02304_02336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02304 screenA104000Boundary02336 screenA104000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2304 screenA104000Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02336_02368 : List CellEndpoint := [
  ⟨4023078,4274801⟩,
  ⟨4022876,4274610⟩,
  ⟨4022675,4274420⟩,
  ⟨4022473,4274229⟩,
  ⟨4022272,4274039⟩,
  ⟨4022071,4273848⟩,
  ⟨4021870,4273658⟩,
  ⟨4021669,4273468⟩,
  ⟨4021468,4273277⟩,
  ⟨4021267,4273087⟩,
  ⟨4021067,4272897⟩,
  ⟨4020866,4272707⟩,
  ⟨4020665,4272517⟩,
  ⟨4020465,4272328⟩,
  ⟨4020264,4272138⟩,
  ⟨4020064,4271948⟩,
  ⟨4019864,4271758⟩,
  ⟨4019664,4271569⟩,
  ⟨4019463,4271379⟩,
  ⟨4019263,4271190⟩,
  ⟨4019063,4271001⟩,
  ⟨4018863,4270811⟩,
  ⟨4018664,4270622⟩,
  ⟨4018464,4270433⟩,
  ⟨4018264,4270244⟩,
  ⟨4018065,4270055⟩,
  ⟨4017865,4269866⟩,
  ⟨4017666,4269677⟩,
  ⟨4017466,4269489⟩,
  ⟨4017267,4269300⟩,
  ⟨4017068,4269111⟩,
  ⟨4016868,4268923⟩
]

theorem screenA104000Block02336_02368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02336 screenA104000Boundary02368 screenA104000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2336 screenA104000Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02368_02400 : List CellEndpoint := [
  ⟨4016669,4268734⟩,
  ⟨4016470,4268546⟩,
  ⟨4016271,4268358⟩,
  ⟨4016073,4268169⟩,
  ⟨4015874,4267981⟩,
  ⟨4015675,4267793⟩,
  ⟨4015476,4267605⟩,
  ⟨4015278,4267417⟩,
  ⟨4015079,4267229⟩,
  ⟨4014881,4267041⟩,
  ⟨4014683,4266854⟩,
  ⟨4014484,4266666⟩,
  ⟨4014286,4266478⟩,
  ⟨4014088,4266291⟩,
  ⟨4013890,4266103⟩,
  ⟨4013692,4265916⟩,
  ⟨4013494,4265729⟩,
  ⟨4013296,4265542⟩,
  ⟨4013099,4265354⟩,
  ⟨4012901,4265167⟩,
  ⟨4012703,4264980⟩,
  ⟨4012506,4264793⟩,
  ⟨4012309,4264606⟩,
  ⟨4012111,4264420⟩,
  ⟨4011914,4264233⟩,
  ⟨4011717,4264046⟩,
  ⟨4011519,4263860⟩,
  ⟨4011322,4263673⟩,
  ⟨4011125,4263487⟩,
  ⟨4010928,4263300⟩,
  ⟨4010732,4263114⟩,
  ⟨4010535,4262928⟩
]

theorem screenA104000Block02368_02400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02368 screenA104000Boundary02400 screenA104000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2368 screenA104000Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02400_02432 : List CellEndpoint := [
  ⟨4010338,4262741⟩,
  ⟨4010142,4262555⟩,
  ⟨4009945,4262369⟩,
  ⟨4009748,4262183⟩,
  ⟨4009552,4261997⟩,
  ⟨4009356,4261811⟩,
  ⟨4009159,4261626⟩,
  ⟨4008963,4261440⟩,
  ⟨4008767,4261254⟩,
  ⟨4008571,4261069⟩,
  ⟨4008375,4260883⟩,
  ⟨4008179,4260698⟩,
  ⟨4007983,4260513⟩,
  ⟨4007788,4260327⟩,
  ⟨4007592,4260142⟩,
  ⟨4007396,4259957⟩,
  ⟨4007201,4259772⟩,
  ⟨4007005,4259587⟩,
  ⟨4006810,4259402⟩,
  ⟨4006615,4259217⟩,
  ⟨4006419,4259032⟩,
  ⟨4006224,4258848⟩,
  ⟨4006029,4258663⟩,
  ⟨4005834,4258478⟩,
  ⟨4005639,4258294⟩,
  ⟨4005444,4258109⟩,
  ⟨4005249,4257925⟩,
  ⟨4005055,4257741⟩,
  ⟨4004860,4257556⟩,
  ⟨4004665,4257372⟩,
  ⟨4004471,4257188⟩,
  ⟨4004276,4257004⟩
]

theorem screenA104000Block02400_02432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02400 screenA104000Boundary02432 screenA104000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2400 screenA104000Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02432_02464 : List CellEndpoint := [
  ⟨4004082,4256820⟩,
  ⟨4003888,4256636⟩,
  ⟨4003693,4256452⟩,
  ⟨4003499,4256269⟩,
  ⟨4003305,4256085⟩,
  ⟨4003111,4255901⟩,
  ⟨4002917,4255718⟩,
  ⟨4002723,4255534⟩,
  ⟨4002529,4255351⟩,
  ⟨4002336,4255168⟩,
  ⟨4002142,4254984⟩,
  ⟨4001948,4254801⟩,
  ⟨4001755,4254618⟩,
  ⟨4001561,4254435⟩,
  ⟨4001368,4254252⟩,
  ⟨4001175,4254069⟩,
  ⟨4000981,4253886⟩,
  ⟨4000788,4253703⟩,
  ⟨4000595,4253520⟩,
  ⟨4000402,4253338⟩,
  ⟨4000209,4253155⟩,
  ⟨4000016,4252973⟩,
  ⟨3999823,4252790⟩,
  ⟨3999630,4252608⟩,
  ⟨3999438,4252425⟩,
  ⟨3999245,4252243⟩,
  ⟨3999053,4252061⟩,
  ⟨3998860,4251879⟩,
  ⟨3998668,4251697⟩,
  ⟨3998475,4251515⟩,
  ⟨3998283,4251333⟩,
  ⟨3998091,4251151⟩
]

theorem screenA104000Block02432_02464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02432 screenA104000Boundary02464 screenA104000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2432 screenA104000Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02464_02496 : List CellEndpoint := [
  ⟨3997899,4250969⟩,
  ⟨3997707,4250787⟩,
  ⟨3997515,4250606⟩,
  ⟨3997323,4250424⟩,
  ⟨3997131,4250242⟩,
  ⟨3996939,4250061⟩,
  ⟨3996747,4249880⟩,
  ⟨3996556,4249698⟩,
  ⟨3996364,4249517⟩,
  ⟨3996173,4249336⟩,
  ⟨3995981,4249155⟩,
  ⟨3995790,4248974⟩,
  ⟨3995598,4248793⟩,
  ⟨3995407,4248612⟩,
  ⟨3995216,4248431⟩,
  ⟨3995025,4248250⟩,
  ⟨3994834,4248069⟩,
  ⟨3994643,4247888⟩,
  ⟨3994452,4247708⟩,
  ⟨3994261,4247527⟩,
  ⟨3994070,4247347⟩,
  ⟨3993880,4247166⟩,
  ⟨3993689,4246986⟩,
  ⟨3993499,4246806⟩,
  ⟨3993308,4246626⟩,
  ⟨3993118,4246445⟩,
  ⟨3992927,4246265⟩,
  ⟨3992737,4246085⟩,
  ⟨3992547,4245905⟩,
  ⟨3992357,4245725⟩,
  ⟨3992167,4245546⟩,
  ⟨3991977,4245366⟩
]

theorem screenA104000Block02464_02496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02464 screenA104000Boundary02496 screenA104000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2464 screenA104000Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02496_02528 : List CellEndpoint := [
  ⟨3991787,4245186⟩,
  ⟨3991597,4245007⟩,
  ⟨3991407,4244827⟩,
  ⟨3991217,4244647⟩,
  ⟨3991028,4244468⟩,
  ⟨3990838,4244289⟩,
  ⟨3990649,4244109⟩,
  ⟨3990459,4243930⟩,
  ⟨3990270,4243751⟩,
  ⟨3990080,4243572⟩,
  ⟨3989891,4243393⟩,
  ⟨3989702,4243214⟩,
  ⟨3989513,4243035⟩,
  ⟨3989324,4242856⟩,
  ⟨3989135,4242677⟩,
  ⟨3988946,4242498⟩,
  ⟨3988757,4242320⟩,
  ⟨3988568,4242141⟩,
  ⟨3988379,4241963⟩,
  ⟨3988191,4241784⟩,
  ⟨3988002,4241606⟩,
  ⟨3987814,4241427⟩,
  ⟨3987625,4241249⟩,
  ⟨3987437,4241071⟩,
  ⟨3987249,4240893⟩,
  ⟨3987060,4240715⟩,
  ⟨3986872,4240537⟩,
  ⟨3986684,4240359⟩,
  ⟨3986496,4240181⟩,
  ⟨3986308,4240003⟩,
  ⟨3986120,4239825⟩,
  ⟨3985932,4239648⟩
]

theorem screenA104000Block02496_02528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02496 screenA104000Boundary02528 screenA104000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2496 screenA104000Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02528_02560 : List CellEndpoint := [
  ⟨3985744,4239470⟩,
  ⟨3985557,4239292⟩,
  ⟨3985369,4239115⟩,
  ⟨3985181,4238937⟩,
  ⟨3984994,4238760⟩,
  ⟨3984806,4238583⟩,
  ⟨3984619,4238405⟩,
  ⟨3984432,4238228⟩,
  ⟨3984244,4238051⟩,
  ⟨3984057,4237874⟩,
  ⟨3983870,4237697⟩,
  ⟨3983683,4237520⟩,
  ⟨3983496,4237343⟩,
  ⟨3983309,4237166⟩,
  ⟨3983122,4236990⟩,
  ⟨3982935,4236813⟩,
  ⟨3982749,4236636⟩,
  ⟨3982562,4236460⟩,
  ⟨3982375,4236283⟩,
  ⟨3982189,4236107⟩,
  ⟨3982002,4235930⟩,
  ⟨3981816,4235754⟩,
  ⟨3981630,4235578⟩,
  ⟨3981443,4235402⟩,
  ⟨3981257,4235225⟩,
  ⟨3981071,4235049⟩,
  ⟨3980885,4234873⟩,
  ⟨3980699,4234697⟩,
  ⟨3980513,4234522⟩,
  ⟨3980327,4234346⟩,
  ⟨3980141,4234170⟩,
  ⟨3979956,4233994⟩
]

theorem screenA104000Block02528_02560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02528 screenA104000Boundary02560 screenA104000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2528 screenA104000Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02048_02112 : List CellEndpoint := screenA104000Rows02048_02080++screenA104000Rows02080_02112
theorem screenA104000Block02048_02112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary02112 screenA104000Rows02048_02112 :=
  screenA104000Block02048_02080.append screenA104000Block02080_02112

def screenA104000Rows02112_02176 : List CellEndpoint := screenA104000Rows02112_02144++screenA104000Rows02144_02176
theorem screenA104000Block02112_02176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02112 screenA104000Boundary02176 screenA104000Rows02112_02176 :=
  screenA104000Block02112_02144.append screenA104000Block02144_02176

def screenA104000Rows02048_02176 : List CellEndpoint := screenA104000Rows02048_02112++screenA104000Rows02112_02176
theorem screenA104000Block02048_02176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary02176 screenA104000Rows02048_02176 :=
  screenA104000Block02048_02112.append screenA104000Block02112_02176

def screenA104000Rows02176_02240 : List CellEndpoint := screenA104000Rows02176_02208++screenA104000Rows02208_02240
theorem screenA104000Block02176_02240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02176 screenA104000Boundary02240 screenA104000Rows02176_02240 :=
  screenA104000Block02176_02208.append screenA104000Block02208_02240

def screenA104000Rows02240_02304 : List CellEndpoint := screenA104000Rows02240_02272++screenA104000Rows02272_02304
theorem screenA104000Block02240_02304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02240 screenA104000Boundary02304 screenA104000Rows02240_02304 :=
  screenA104000Block02240_02272.append screenA104000Block02272_02304

def screenA104000Rows02176_02304 : List CellEndpoint := screenA104000Rows02176_02240++screenA104000Rows02240_02304
theorem screenA104000Block02176_02304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02176 screenA104000Boundary02304 screenA104000Rows02176_02304 :=
  screenA104000Block02176_02240.append screenA104000Block02240_02304

def screenA104000Rows02048_02304 : List CellEndpoint := screenA104000Rows02048_02176++screenA104000Rows02176_02304
theorem screenA104000Block02048_02304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary02304 screenA104000Rows02048_02304 :=
  screenA104000Block02048_02176.append screenA104000Block02176_02304

def screenA104000Rows02304_02368 : List CellEndpoint := screenA104000Rows02304_02336++screenA104000Rows02336_02368
theorem screenA104000Block02304_02368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02304 screenA104000Boundary02368 screenA104000Rows02304_02368 :=
  screenA104000Block02304_02336.append screenA104000Block02336_02368

def screenA104000Rows02368_02432 : List CellEndpoint := screenA104000Rows02368_02400++screenA104000Rows02400_02432
theorem screenA104000Block02368_02432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02368 screenA104000Boundary02432 screenA104000Rows02368_02432 :=
  screenA104000Block02368_02400.append screenA104000Block02400_02432

def screenA104000Rows02304_02432 : List CellEndpoint := screenA104000Rows02304_02368++screenA104000Rows02368_02432
theorem screenA104000Block02304_02432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02304 screenA104000Boundary02432 screenA104000Rows02304_02432 :=
  screenA104000Block02304_02368.append screenA104000Block02368_02432

def screenA104000Rows02432_02496 : List CellEndpoint := screenA104000Rows02432_02464++screenA104000Rows02464_02496
theorem screenA104000Block02432_02496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02432 screenA104000Boundary02496 screenA104000Rows02432_02496 :=
  screenA104000Block02432_02464.append screenA104000Block02464_02496

def screenA104000Rows02496_02560 : List CellEndpoint := screenA104000Rows02496_02528++screenA104000Rows02528_02560
theorem screenA104000Block02496_02560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02496 screenA104000Boundary02560 screenA104000Rows02496_02560 :=
  screenA104000Block02496_02528.append screenA104000Block02528_02560

def screenA104000Rows02432_02560 : List CellEndpoint := screenA104000Rows02432_02496++screenA104000Rows02496_02560
theorem screenA104000Block02432_02560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02432 screenA104000Boundary02560 screenA104000Rows02432_02560 :=
  screenA104000Block02432_02496.append screenA104000Block02496_02560

def screenA104000Rows02304_02560 : List CellEndpoint := screenA104000Rows02304_02432++screenA104000Rows02432_02560
theorem screenA104000Block02304_02560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02304 screenA104000Boundary02560 screenA104000Rows02304_02560 :=
  screenA104000Block02304_02432.append screenA104000Block02432_02560

def screenA104000Rows02048_02560 : List CellEndpoint := screenA104000Rows02048_02304++screenA104000Rows02304_02560
theorem screenA104000Block02048_02560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary02560 screenA104000Rows02048_02560 :=
  screenA104000Block02048_02304.append screenA104000Block02304_02560

end V8.RealModel.ScreenGrid
