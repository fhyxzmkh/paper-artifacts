import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows04608_04640 : List CellEndpoint := [
  ⟨4059614,4309302⟩,
  ⟨4059513,4309207⟩,
  ⟨4059412,4309111⟩,
  ⟨4059311,4309015⟩,
  ⟨4059209,4308919⟩,
  ⟨4059108,4308823⟩,
  ⟨4059007,4308727⟩,
  ⟨4058906,4308631⟩,
  ⟨4058804,4308535⟩,
  ⟨4058703,4308439⟩,
  ⟨4058602,4308343⟩,
  ⟨4058501,4308248⟩,
  ⟨4058400,4308152⟩,
  ⟨4058299,4308056⟩,
  ⟨4058198,4307960⟩,
  ⟨4058097,4307865⟩,
  ⟨4057996,4307769⟩,
  ⟨4057895,4307673⟩,
  ⟨4057794,4307578⟩,
  ⟨4057693,4307482⟩,
  ⟨4057592,4307386⟩,
  ⟨4057491,4307291⟩,
  ⟨4057390,4307195⟩,
  ⟨4057289,4307100⟩,
  ⟨4057188,4307004⟩,
  ⟨4057087,4306908⟩,
  ⟨4056986,4306813⟩,
  ⟨4056886,4306717⟩,
  ⟨4056785,4306622⟩,
  ⟨4056684,4306526⟩,
  ⟨4056583,4306431⟩,
  ⟨4056482,4306336⟩
]

theorem screenA433200Block04608_04640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04608 screenA433200Boundary04640 screenA433200Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4608 screenA433200Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04640_04672 : List CellEndpoint := [
  ⟨4056382,4306240⟩,
  ⟨4056281,4306145⟩,
  ⟨4056180,4306049⟩,
  ⟨4056080,4305954⟩,
  ⟨4055979,4305859⟩,
  ⟨4055878,4305763⟩,
  ⟨4055778,4305668⟩,
  ⟨4055677,4305573⟩,
  ⟨4055577,4305478⟩,
  ⟨4055476,4305382⟩,
  ⟨4055376,4305287⟩,
  ⟨4055275,4305192⟩,
  ⟨4055175,4305097⟩,
  ⟨4055074,4305002⟩,
  ⟨4054974,4304906⟩,
  ⟨4054873,4304811⟩,
  ⟨4054773,4304716⟩,
  ⟨4054673,4304621⟩,
  ⟨4054572,4304526⟩,
  ⟨4054472,4304431⟩,
  ⟨4054371,4304336⟩,
  ⟨4054271,4304241⟩,
  ⟨4054171,4304146⟩,
  ⟨4054071,4304051⟩,
  ⟨4053970,4303956⟩,
  ⟨4053870,4303861⟩,
  ⟨4053770,4303766⟩,
  ⟨4053670,4303671⟩,
  ⟨4053569,4303576⟩,
  ⟨4053469,4303482⟩,
  ⟨4053369,4303387⟩,
  ⟨4053269,4303292⟩
]

theorem screenA433200Block04640_04672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04640 screenA433200Boundary04672 screenA433200Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4640 screenA433200Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04672_04704 : List CellEndpoint := [
  ⟨4053169,4303197⟩,
  ⟨4053069,4303102⟩,
  ⟨4052969,4303007⟩,
  ⟨4052869,4302913⟩,
  ⟨4052769,4302818⟩,
  ⟨4052669,4302723⟩,
  ⟨4052569,4302629⟩,
  ⟨4052469,4302534⟩,
  ⟨4052369,4302439⟩,
  ⟨4052269,4302345⟩,
  ⟨4052169,4302250⟩,
  ⟨4052069,4302155⟩,
  ⟨4051969,4302061⟩,
  ⟨4051869,4301966⟩,
  ⟨4051770,4301872⟩,
  ⟨4051670,4301777⟩,
  ⟨4051570,4301683⟩,
  ⟨4051470,4301588⟩,
  ⟨4051370,4301494⟩,
  ⟨4051271,4301399⟩,
  ⟨4051171,4301305⟩,
  ⟨4051071,4301210⟩,
  ⟨4050972,4301116⟩,
  ⟨4050872,4301021⟩,
  ⟨4050772,4300927⟩,
  ⟨4050673,4300833⟩,
  ⟨4050573,4300738⟩,
  ⟨4050473,4300644⟩,
  ⟨4050374,4300550⟩,
  ⟨4050274,4300455⟩,
  ⟨4050175,4300361⟩,
  ⟨4050075,4300267⟩
]

theorem screenA433200Block04672_04704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04672 screenA433200Boundary04704 screenA433200Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4672 screenA433200Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04704_04736 : List CellEndpoint := [
  ⟨4049976,4300173⟩,
  ⟨4049876,4300078⟩,
  ⟨4049777,4299984⟩,
  ⟨4049677,4299890⟩,
  ⟨4049578,4299796⟩,
  ⟨4049479,4299702⟩,
  ⟨4049379,4299608⟩,
  ⟨4049280,4299514⟩,
  ⟨4049181,4299419⟩,
  ⟨4049081,4299325⟩,
  ⟨4048982,4299231⟩,
  ⟨4048883,4299137⟩,
  ⟨4048783,4299043⟩,
  ⟨4048684,4298949⟩,
  ⟨4048585,4298855⟩,
  ⟨4048486,4298761⟩,
  ⟨4048387,4298667⟩,
  ⟨4048287,4298574⟩,
  ⟨4048188,4298480⟩,
  ⟨4048089,4298386⟩,
  ⟨4047990,4298292⟩,
  ⟨4047891,4298198⟩,
  ⟨4047792,4298104⟩,
  ⟨4047693,4298010⟩,
  ⟨4047594,4297917⟩,
  ⟨4047495,4297823⟩,
  ⟨4047396,4297729⟩,
  ⟨4047297,4297635⟩,
  ⟨4047198,4297542⟩,
  ⟨4047099,4297448⟩,
  ⟨4047000,4297354⟩,
  ⟨4046901,4297261⟩
]

theorem screenA433200Block04704_04736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04704 screenA433200Boundary04736 screenA433200Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4704 screenA433200Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04736_04768 : List CellEndpoint := [
  ⟨4046802,4297167⟩,
  ⟨4046703,4297073⟩,
  ⟨4046604,4296980⟩,
  ⟨4046505,4296886⟩,
  ⟨4046407,4296792⟩,
  ⟨4046308,4296699⟩,
  ⟨4046209,4296605⟩,
  ⟨4046110,4296512⟩,
  ⟨4046012,4296418⟩,
  ⟨4045913,4296325⟩,
  ⟨4045814,4296231⟩,
  ⟨4045715,4296138⟩,
  ⟨4045617,4296044⟩,
  ⟨4045518,4295951⟩,
  ⟨4045420,4295858⟩,
  ⟨4045321,4295764⟩,
  ⟨4045222,4295671⟩,
  ⟨4045124,4295578⟩,
  ⟨4045025,4295484⟩,
  ⟨4044927,4295391⟩,
  ⟨4044828,4295298⟩,
  ⟨4044730,4295204⟩,
  ⟨4044631,4295111⟩,
  ⟨4044533,4295018⟩,
  ⟨4044434,4294925⟩,
  ⟨4044336,4294831⟩,
  ⟨4044237,4294738⟩,
  ⟨4044139,4294645⟩,
  ⟨4044041,4294552⟩,
  ⟨4043942,4294459⟩,
  ⟨4043844,4294366⟩,
  ⟨4043746,4294273⟩
]

theorem screenA433200Block04736_04768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04736 screenA433200Boundary04768 screenA433200Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4736 screenA433200Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04768_04800 : List CellEndpoint := [
  ⟨4043647,4294179⟩,
  ⟨4043549,4294086⟩,
  ⟨4043451,4293993⟩,
  ⟨4043353,4293900⟩,
  ⟨4043254,4293807⟩,
  ⟨4043156,4293714⟩,
  ⟨4043058,4293621⟩,
  ⟨4042960,4293528⟩,
  ⟨4042862,4293435⟩,
  ⟨4042764,4293342⟩,
  ⟨4042665,4293250⟩,
  ⟨4042567,4293157⟩,
  ⟨4042469,4293064⟩,
  ⟨4042371,4292971⟩,
  ⟨4042273,4292878⟩,
  ⟨4042175,4292785⟩,
  ⟨4042077,4292693⟩,
  ⟨4041979,4292600⟩,
  ⟨4041881,4292507⟩,
  ⟨4041783,4292414⟩,
  ⟨4041685,4292321⟩,
  ⟨4041587,4292229⟩,
  ⟨4041490,4292136⟩,
  ⟨4041392,4292043⟩,
  ⟨4041294,4291951⟩,
  ⟨4041196,4291858⟩,
  ⟨4041098,4291765⟩,
  ⟨4041000,4291673⟩,
  ⟨4040903,4291580⟩,
  ⟨4040805,4291488⟩,
  ⟨4040707,4291395⟩,
  ⟨4040609,4291303⟩
]

theorem screenA433200Block04768_04800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04768 screenA433200Boundary04800 screenA433200Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4768 screenA433200Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04800_04832 : List CellEndpoint := [
  ⟨4040512,4291210⟩,
  ⟨4040414,4291118⟩,
  ⟨4040316,4291025⟩,
  ⟨4040219,4290933⟩,
  ⟨4040121,4290840⟩,
  ⟨4040023,4290748⟩,
  ⟨4039926,4290655⟩,
  ⟨4039828,4290563⟩,
  ⟨4039731,4290471⟩,
  ⟨4039633,4290378⟩,
  ⟨4039536,4290286⟩,
  ⟨4039438,4290194⟩,
  ⟨4039340,4290101⟩,
  ⟨4039243,4290009⟩,
  ⟨4039146,4289917⟩,
  ⟨4039048,4289824⟩,
  ⟨4038951,4289732⟩,
  ⟨4038853,4289640⟩,
  ⟨4038756,4289548⟩,
  ⟨4038659,4289456⟩,
  ⟨4038561,4289363⟩,
  ⟨4038464,4289271⟩,
  ⟨4038367,4289179⟩,
  ⟨4038269,4289087⟩,
  ⟨4038172,4288995⟩,
  ⟨4038075,4288903⟩,
  ⟨4037977,4288811⟩,
  ⟨4037880,4288719⟩,
  ⟨4037783,4288627⟩,
  ⟨4037686,4288535⟩,
  ⟨4037589,4288443⟩,
  ⟨4037492,4288351⟩
]

theorem screenA433200Block04800_04832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04800 screenA433200Boundary04832 screenA433200Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4800 screenA433200Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04832_04864 : List CellEndpoint := [
  ⟨4037394,4288259⟩,
  ⟨4037297,4288167⟩,
  ⟨4037200,4288075⟩,
  ⟨4037103,4287983⟩,
  ⟨4037006,4287891⟩,
  ⟨4036909,4287799⟩,
  ⟨4036812,4287707⟩,
  ⟨4036715,4287615⟩,
  ⟨4036618,4287524⟩,
  ⟨4036521,4287432⟩,
  ⟨4036424,4287340⟩,
  ⟨4036327,4287248⟩,
  ⟨4036230,4287156⟩,
  ⟨4036133,4287065⟩,
  ⟨4036036,4286973⟩,
  ⟨4035940,4286881⟩,
  ⟨4035843,4286790⟩,
  ⟨4035746,4286698⟩,
  ⟨4035649,4286606⟩,
  ⟨4035552,4286515⟩,
  ⟨4035456,4286423⟩,
  ⟨4035359,4286331⟩,
  ⟨4035262,4286240⟩,
  ⟨4035165,4286148⟩,
  ⟨4035069,4286057⟩,
  ⟨4034972,4285965⟩,
  ⟨4034875,4285874⟩,
  ⟨4034779,4285782⟩,
  ⟨4034682,4285691⟩,
  ⟨4034585,4285599⟩,
  ⟨4034489,4285508⟩,
  ⟨4034392,4285416⟩
]

theorem screenA433200Block04832_04864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04832 screenA433200Boundary04864 screenA433200Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4832 screenA433200Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04864_04896 : List CellEndpoint := [
  ⟨4034296,4285325⟩,
  ⟨4034199,4285233⟩,
  ⟨4034103,4285142⟩,
  ⟨4034006,4285051⟩,
  ⟨4033910,4284959⟩,
  ⟨4033813,4284868⟩,
  ⟨4033717,4284777⟩,
  ⟨4033620,4284685⟩,
  ⟨4033524,4284594⟩,
  ⟨4033427,4284503⟩,
  ⟨4033331,4284412⟩,
  ⟨4033235,4284320⟩,
  ⟨4033138,4284229⟩,
  ⟨4033042,4284138⟩,
  ⟨4032946,4284047⟩,
  ⟨4032849,4283956⟩,
  ⟨4032753,4283864⟩,
  ⟨4032657,4283773⟩,
  ⟨4032561,4283682⟩,
  ⟨4032464,4283591⟩,
  ⟨4032368,4283500⟩,
  ⟨4032272,4283409⟩,
  ⟨4032176,4283318⟩,
  ⟨4032080,4283227⟩,
  ⟨4031984,4283136⟩,
  ⟨4031887,4283045⟩,
  ⟨4031791,4282954⟩,
  ⟨4031695,4282863⟩,
  ⟨4031599,4282772⟩,
  ⟨4031503,4282681⟩,
  ⟨4031407,4282590⟩,
  ⟨4031311,4282499⟩
]

theorem screenA433200Block04864_04896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04864 screenA433200Boundary04896 screenA433200Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4864 screenA433200Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04896_04928 : List CellEndpoint := [
  ⟨4031215,4282408⟩,
  ⟨4031119,4282318⟩,
  ⟨4031023,4282227⟩,
  ⟨4030927,4282136⟩,
  ⟨4030831,4282045⟩,
  ⟨4030735,4281954⟩,
  ⟨4030639,4281863⟩,
  ⟨4030544,4281773⟩,
  ⟨4030448,4281682⟩,
  ⟨4030352,4281591⟩,
  ⟨4030256,4281501⟩,
  ⟨4030160,4281410⟩,
  ⟨4030064,4281319⟩,
  ⟨4029969,4281229⟩,
  ⟨4029873,4281138⟩,
  ⟨4029777,4281047⟩,
  ⟨4029682,4280957⟩,
  ⟨4029586,4280866⟩,
  ⟨4029490,4280775⟩,
  ⟨4029394,4280685⟩,
  ⟨4029299,4280594⟩,
  ⟨4029203,4280504⟩,
  ⟨4029108,4280413⟩,
  ⟨4029012,4280323⟩,
  ⟨4028916,4280232⟩,
  ⟨4028821,4280142⟩,
  ⟨4028725,4280051⟩,
  ⟨4028630,4279961⟩,
  ⟨4028534,4279871⟩,
  ⟨4028439,4279780⟩,
  ⟨4028343,4279690⟩,
  ⟨4028248,4279600⟩
]

theorem screenA433200Block04896_04928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04896 screenA433200Boundary04928 screenA433200Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4896 screenA433200Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04928_04960 : List CellEndpoint := [
  ⟨4028152,4279509⟩,
  ⟨4028057,4279419⟩,
  ⟨4027962,4279329⟩,
  ⟨4027866,4279238⟩,
  ⟨4027771,4279148⟩,
  ⟨4027675,4279058⟩,
  ⟨4027580,4278967⟩,
  ⟨4027485,4278877⟩,
  ⟨4027390,4278787⟩,
  ⟨4027294,4278697⟩,
  ⟨4027199,4278607⟩,
  ⟨4027104,4278517⟩,
  ⟨4027008,4278426⟩,
  ⟨4026913,4278336⟩,
  ⟨4026818,4278246⟩,
  ⟨4026723,4278156⟩,
  ⟨4026628,4278066⟩,
  ⟨4026533,4277976⟩,
  ⟨4026437,4277886⟩,
  ⟨4026342,4277796⟩,
  ⟨4026247,4277706⟩,
  ⟨4026152,4277616⟩,
  ⟨4026057,4277526⟩,
  ⟨4025962,4277436⟩,
  ⟨4025867,4277346⟩,
  ⟨4025772,4277256⟩,
  ⟨4025677,4277166⟩,
  ⟨4025582,4277076⟩,
  ⟨4025487,4276986⟩,
  ⟨4025392,4276896⟩,
  ⟨4025297,4276807⟩,
  ⟨4025202,4276717⟩
]

theorem screenA433200Block04928_04960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04928 screenA433200Boundary04960 screenA433200Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4928 screenA433200Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04960_04992 : List CellEndpoint := [
  ⟨4025107,4276627⟩,
  ⟨4025013,4276537⟩,
  ⟨4024918,4276447⟩,
  ⟨4024823,4276358⟩,
  ⟨4024728,4276268⟩,
  ⟨4024633,4276178⟩,
  ⟨4024538,4276088⟩,
  ⟨4024444,4275999⟩,
  ⟨4024349,4275909⟩,
  ⟨4024254,4275819⟩,
  ⟨4024159,4275730⟩,
  ⟨4024065,4275640⟩,
  ⟨4023970,4275550⟩,
  ⟨4023875,4275461⟩,
  ⟨4023781,4275371⟩,
  ⟨4023686,4275282⟩,
  ⟨4023592,4275192⟩,
  ⟨4023497,4275103⟩,
  ⟨4023402,4275013⟩,
  ⟨4023308,4274924⟩,
  ⟨4023213,4274834⟩,
  ⟨4023119,4274745⟩,
  ⟨4023024,4274655⟩,
  ⟨4022930,4274566⟩,
  ⟨4022835,4274476⟩,
  ⟨4022741,4274387⟩,
  ⟨4022646,4274298⟩,
  ⟨4022552,4274208⟩,
  ⟨4022457,4274119⟩,
  ⟨4022363,4274029⟩,
  ⟨4022269,4273940⟩,
  ⟨4022174,4273851⟩
]

theorem screenA433200Block04960_04992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04960 screenA433200Boundary04992 screenA433200Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4960 screenA433200Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04992_05024 : List CellEndpoint := [
  ⟨4022080,4273762⟩,
  ⟨4021986,4273672⟩,
  ⟨4021891,4273583⟩,
  ⟨4021797,4273494⟩,
  ⟨4021703,4273405⟩,
  ⟨4021609,4273315⟩,
  ⟨4021514,4273226⟩,
  ⟨4021420,4273137⟩,
  ⟨4021326,4273048⟩,
  ⟨4021232,4272959⟩,
  ⟨4021137,4272870⟩,
  ⟨4021043,4272780⟩,
  ⟨4020949,4272691⟩,
  ⟨4020855,4272602⟩,
  ⟨4020761,4272513⟩,
  ⟨4020667,4272424⟩,
  ⟨4020573,4272335⟩,
  ⟨4020479,4272246⟩,
  ⟨4020385,4272157⟩,
  ⟨4020291,4272068⟩,
  ⟨4020197,4271979⟩,
  ⟨4020103,4271890⟩,
  ⟨4020009,4271801⟩,
  ⟨4019915,4271712⟩,
  ⟨4019821,4271623⟩,
  ⟨4019727,4271534⟩,
  ⟨4019633,4271446⟩,
  ⟨4019539,4271357⟩,
  ⟨4019445,4271268⟩,
  ⟨4019351,4271179⟩,
  ⟨4019257,4271090⟩,
  ⟨4019164,4271001⟩
]

theorem screenA433200Block04992_05024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04992 screenA433200Boundary05024 screenA433200Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4992 screenA433200Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05024_05056 : List CellEndpoint := [
  ⟨4019070,4270913⟩,
  ⟨4018976,4270824⟩,
  ⟨4018882,4270735⟩,
  ⟨4018788,4270646⟩,
  ⟨4018695,4270558⟩,
  ⟨4018601,4270469⟩,
  ⟨4018507,4270380⟩,
  ⟨4018414,4270292⟩,
  ⟨4018320,4270203⟩,
  ⟨4018226,4270114⟩,
  ⟨4018133,4270026⟩,
  ⟨4018039,4269937⟩,
  ⟨4017945,4269849⟩,
  ⟨4017852,4269760⟩,
  ⟨4017758,4269671⟩,
  ⟨4017665,4269583⟩,
  ⟨4017571,4269494⟩,
  ⟨4017478,4269406⟩,
  ⟨4017384,4269317⟩,
  ⟨4017291,4269229⟩,
  ⟨4017197,4269140⟩,
  ⟨4017104,4269052⟩,
  ⟨4017010,4268964⟩,
  ⟨4016917,4268875⟩,
  ⟨4016823,4268787⟩,
  ⟨4016730,4268698⟩,
  ⟨4016637,4268610⟩,
  ⟨4016543,4268522⟩,
  ⟨4016450,4268433⟩,
  ⟨4016357,4268345⟩,
  ⟨4016263,4268257⟩,
  ⟨4016170,4268168⟩
]

theorem screenA433200Block05024_05056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05024 screenA433200Boundary05056 screenA433200Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5024 screenA433200Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05056_05088 : List CellEndpoint := [
  ⟨4016077,4268080⟩,
  ⟨4015983,4267992⟩,
  ⟨4015890,4267904⟩,
  ⟨4015797,4267815⟩,
  ⟨4015704,4267727⟩,
  ⟨4015610,4267639⟩,
  ⟨4015517,4267551⟩,
  ⟨4015424,4267463⟩,
  ⟨4015331,4267375⟩,
  ⟨4015238,4267286⟩,
  ⟨4015145,4267198⟩,
  ⟨4015052,4267110⟩,
  ⟨4014959,4267022⟩,
  ⟨4014865,4266934⟩,
  ⟨4014772,4266846⟩,
  ⟨4014679,4266758⟩,
  ⟨4014586,4266670⟩,
  ⟨4014493,4266582⟩,
  ⟨4014400,4266494⟩,
  ⟨4014307,4266406⟩,
  ⟨4014214,4266318⟩,
  ⟨4014122,4266230⟩,
  ⟨4014029,4266142⟩,
  ⟨4013936,4266054⟩,
  ⟨4013843,4265966⟩,
  ⟨4013750,4265879⟩,
  ⟨4013657,4265791⟩,
  ⟨4013564,4265703⟩,
  ⟨4013471,4265615⟩,
  ⟨4013379,4265527⟩,
  ⟨4013286,4265439⟩,
  ⟨4013193,4265352⟩
]

theorem screenA433200Block05056_05088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05056 screenA433200Boundary05088 screenA433200Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5056 screenA433200Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05088_05120 : List CellEndpoint := [
  ⟨4013100,4265264⟩,
  ⟨4013008,4265176⟩,
  ⟨4012915,4265088⟩,
  ⟨4012822,4265001⟩,
  ⟨4012729,4264913⟩,
  ⟨4012637,4264825⟩,
  ⟨4012544,4264738⟩,
  ⟨4012452,4264650⟩,
  ⟨4012359,4264562⟩,
  ⟨4012266,4264475⟩,
  ⟨4012174,4264387⟩,
  ⟨4012081,4264299⟩,
  ⟨4011989,4264212⟩,
  ⟨4011896,4264124⟩,
  ⟨4011803,4264037⟩,
  ⟨4011711,4263949⟩,
  ⟨4011618,4263862⟩,
  ⟨4011526,4263774⟩,
  ⟨4011434,4263687⟩,
  ⟨4011341,4263599⟩,
  ⟨4011249,4263512⟩,
  ⟨4011156,4263424⟩,
  ⟨4011064,4263337⟩,
  ⟨4010971,4263250⟩,
  ⟨4010879,4263162⟩,
  ⟨4010787,4263075⟩,
  ⟨4010694,4262987⟩,
  ⟨4010602,4262900⟩,
  ⟨4010510,4262813⟩,
  ⟨4010417,4262725⟩,
  ⟨4010325,4262638⟩,
  ⟨4010233,4262551⟩
]

theorem screenA433200Block05088_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05088 screenA433200Boundary05120 screenA433200Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5088 screenA433200Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04608_04672 : List CellEndpoint := screenA433200Rows04608_04640++screenA433200Rows04640_04672
theorem screenA433200Block04608_04672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04608 screenA433200Boundary04672 screenA433200Rows04608_04672 :=
  screenA433200Block04608_04640.append screenA433200Block04640_04672

def screenA433200Rows04672_04736 : List CellEndpoint := screenA433200Rows04672_04704++screenA433200Rows04704_04736
theorem screenA433200Block04672_04736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04672 screenA433200Boundary04736 screenA433200Rows04672_04736 :=
  screenA433200Block04672_04704.append screenA433200Block04704_04736

def screenA433200Rows04608_04736 : List CellEndpoint := screenA433200Rows04608_04672++screenA433200Rows04672_04736
theorem screenA433200Block04608_04736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04608 screenA433200Boundary04736 screenA433200Rows04608_04736 :=
  screenA433200Block04608_04672.append screenA433200Block04672_04736

def screenA433200Rows04736_04800 : List CellEndpoint := screenA433200Rows04736_04768++screenA433200Rows04768_04800
theorem screenA433200Block04736_04800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04736 screenA433200Boundary04800 screenA433200Rows04736_04800 :=
  screenA433200Block04736_04768.append screenA433200Block04768_04800

def screenA433200Rows04800_04864 : List CellEndpoint := screenA433200Rows04800_04832++screenA433200Rows04832_04864
theorem screenA433200Block04800_04864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04800 screenA433200Boundary04864 screenA433200Rows04800_04864 :=
  screenA433200Block04800_04832.append screenA433200Block04832_04864

def screenA433200Rows04736_04864 : List CellEndpoint := screenA433200Rows04736_04800++screenA433200Rows04800_04864
theorem screenA433200Block04736_04864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04736 screenA433200Boundary04864 screenA433200Rows04736_04864 :=
  screenA433200Block04736_04800.append screenA433200Block04800_04864

def screenA433200Rows04608_04864 : List CellEndpoint := screenA433200Rows04608_04736++screenA433200Rows04736_04864
theorem screenA433200Block04608_04864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04608 screenA433200Boundary04864 screenA433200Rows04608_04864 :=
  screenA433200Block04608_04736.append screenA433200Block04736_04864

def screenA433200Rows04864_04928 : List CellEndpoint := screenA433200Rows04864_04896++screenA433200Rows04896_04928
theorem screenA433200Block04864_04928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04864 screenA433200Boundary04928 screenA433200Rows04864_04928 :=
  screenA433200Block04864_04896.append screenA433200Block04896_04928

def screenA433200Rows04928_04992 : List CellEndpoint := screenA433200Rows04928_04960++screenA433200Rows04960_04992
theorem screenA433200Block04928_04992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04928 screenA433200Boundary04992 screenA433200Rows04928_04992 :=
  screenA433200Block04928_04960.append screenA433200Block04960_04992

def screenA433200Rows04864_04992 : List CellEndpoint := screenA433200Rows04864_04928++screenA433200Rows04928_04992
theorem screenA433200Block04864_04992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04864 screenA433200Boundary04992 screenA433200Rows04864_04992 :=
  screenA433200Block04864_04928.append screenA433200Block04928_04992

def screenA433200Rows04992_05056 : List CellEndpoint := screenA433200Rows04992_05024++screenA433200Rows05024_05056
theorem screenA433200Block04992_05056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04992 screenA433200Boundary05056 screenA433200Rows04992_05056 :=
  screenA433200Block04992_05024.append screenA433200Block05024_05056

def screenA433200Rows05056_05120 : List CellEndpoint := screenA433200Rows05056_05088++screenA433200Rows05088_05120
theorem screenA433200Block05056_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05056 screenA433200Boundary05120 screenA433200Rows05056_05120 :=
  screenA433200Block05056_05088.append screenA433200Block05088_05120

def screenA433200Rows04992_05120 : List CellEndpoint := screenA433200Rows04992_05056++screenA433200Rows05056_05120
theorem screenA433200Block04992_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04992 screenA433200Boundary05120 screenA433200Rows04992_05120 :=
  screenA433200Block04992_05056.append screenA433200Block05056_05120

def screenA433200Rows04864_05120 : List CellEndpoint := screenA433200Rows04864_04992++screenA433200Rows04992_05120
theorem screenA433200Block04864_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04864 screenA433200Boundary05120 screenA433200Rows04864_05120 :=
  screenA433200Block04864_04992.append screenA433200Block04992_05120

def screenA433200Rows04608_05120 : List CellEndpoint := screenA433200Rows04608_04864++screenA433200Rows04864_05120
theorem screenA433200Block04608_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04608 screenA433200Boundary05120 screenA433200Rows04608_05120 :=
  screenA433200Block04608_04864.append screenA433200Block04864_05120

end V8.RealModel.ScreenGrid
