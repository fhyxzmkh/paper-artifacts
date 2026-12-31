import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows06144_06176 : List CellEndpoint := [
  ⟨3923166,4180283⟩,
  ⟨3923088,4180209⟩,
  ⟨3923009,4180135⟩,
  ⟨3922931,4180061⟩,
  ⟨3922852,4179987⟩,
  ⟨3922774,4179913⟩,
  ⟨3922695,4179839⟩,
  ⟨3922617,4179765⟩,
  ⟨3922539,4179691⟩,
  ⟨3922460,4179617⟩,
  ⟨3922382,4179543⟩,
  ⟨3922304,4179469⟩,
  ⟨3922225,4179395⟩,
  ⟨3922147,4179321⟩,
  ⟨3922069,4179247⟩,
  ⟨3921990,4179173⟩,
  ⟨3921912,4179100⟩,
  ⟨3921834,4179026⟩,
  ⟨3921756,4178952⟩,
  ⟨3921677,4178878⟩,
  ⟨3921599,4178804⟩,
  ⟨3921521,4178730⟩,
  ⟨3921443,4178657⟩,
  ⟨3921364,4178583⟩,
  ⟨3921286,4178509⟩,
  ⟨3921208,4178435⟩,
  ⟨3921130,4178362⟩,
  ⟨3921052,4178288⟩,
  ⟨3920974,4178214⟩,
  ⟨3920895,4178140⟩,
  ⟨3920817,4178067⟩,
  ⟨3920739,4177993⟩
]

theorem screenA433200Block06144_06176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary06176 screenA433200Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6144 screenA433200Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06176_06208 : List CellEndpoint := [
  ⟨3920661,4177919⟩,
  ⟨3920583,4177846⟩,
  ⟨3920505,4177772⟩,
  ⟨3920427,4177698⟩,
  ⟨3920349,4177625⟩,
  ⟨3920271,4177551⟩,
  ⟨3920193,4177478⟩,
  ⟨3920115,4177404⟩,
  ⟨3920037,4177330⟩,
  ⟨3919959,4177257⟩,
  ⟨3919881,4177183⟩,
  ⟨3919803,4177110⟩,
  ⟨3919725,4177036⟩,
  ⟨3919647,4176963⟩,
  ⟨3919569,4176889⟩,
  ⟨3919491,4176816⟩,
  ⟨3919413,4176742⟩,
  ⟨3919335,4176669⟩,
  ⟨3919257,4176595⟩,
  ⟨3919179,4176522⟩,
  ⟨3919101,4176448⟩,
  ⟨3919024,4176375⟩,
  ⟨3918946,4176301⟩,
  ⟨3918868,4176228⟩,
  ⟨3918790,4176154⟩,
  ⟨3918712,4176081⟩,
  ⟨3918634,4176008⟩,
  ⟨3918557,4175934⟩,
  ⟨3918479,4175861⟩,
  ⟨3918401,4175787⟩,
  ⟨3918323,4175714⟩,
  ⟨3918245,4175641⟩
]

theorem screenA433200Block06176_06208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06176 screenA433200Boundary06208 screenA433200Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6176 screenA433200Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06208_06240 : List CellEndpoint := [
  ⟨3918168,4175567⟩,
  ⟨3918090,4175494⟩,
  ⟨3918012,4175421⟩,
  ⟨3917935,4175347⟩,
  ⟨3917857,4175274⟩,
  ⟨3917779,4175201⟩,
  ⟨3917701,4175128⟩,
  ⟨3917624,4175054⟩,
  ⟨3917546,4174981⟩,
  ⟨3917468,4174908⟩,
  ⟨3917391,4174835⟩,
  ⟨3917313,4174761⟩,
  ⟨3917236,4174688⟩,
  ⟨3917158,4174615⟩,
  ⟨3917080,4174542⟩,
  ⟨3917003,4174469⟩,
  ⟨3916925,4174395⟩,
  ⟨3916848,4174322⟩,
  ⟨3916770,4174249⟩,
  ⟨3916693,4174176⟩,
  ⟨3916615,4174103⟩,
  ⟨3916538,4174030⟩,
  ⟨3916460,4173957⟩,
  ⟨3916383,4173884⟩,
  ⟨3916305,4173810⟩,
  ⟨3916228,4173737⟩,
  ⟨3916150,4173664⟩,
  ⟨3916073,4173591⟩,
  ⟨3915995,4173518⟩,
  ⟨3915918,4173445⟩,
  ⟨3915840,4173372⟩,
  ⟨3915763,4173299⟩
]

theorem screenA433200Block06208_06240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06208 screenA433200Boundary06240 screenA433200Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6208 screenA433200Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06240_06272 : List CellEndpoint := [
  ⟨3915686,4173226⟩,
  ⟨3915608,4173153⟩,
  ⟨3915531,4173080⟩,
  ⟨3915453,4173007⟩,
  ⟨3915376,4172934⟩,
  ⟨3915299,4172861⟩,
  ⟨3915221,4172788⟩,
  ⟨3915144,4172715⟩,
  ⟨3915067,4172643⟩,
  ⟨3914989,4172570⟩,
  ⟨3914912,4172497⟩,
  ⟨3914835,4172424⟩,
  ⟨3914758,4172351⟩,
  ⟨3914680,4172278⟩,
  ⟨3914603,4172205⟩,
  ⟨3914526,4172132⟩,
  ⟨3914449,4172060⟩,
  ⟨3914371,4171987⟩,
  ⟨3914294,4171914⟩,
  ⟨3914217,4171841⟩,
  ⟨3914140,4171768⟩,
  ⟨3914063,4171696⟩,
  ⟨3913985,4171623⟩,
  ⟨3913908,4171550⟩,
  ⟨3913831,4171477⟩,
  ⟨3913754,4171405⟩,
  ⟨3913677,4171332⟩,
  ⟨3913600,4171259⟩,
  ⟨3913523,4171186⟩,
  ⟨3913446,4171114⟩,
  ⟨3913369,4171041⟩,
  ⟨3913292,4170968⟩
]

theorem screenA433200Block06240_06272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06240 screenA433200Boundary06272 screenA433200Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6240 screenA433200Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06272_06304 : List CellEndpoint := [
  ⟨3913214,4170896⟩,
  ⟨3913137,4170823⟩,
  ⟨3913060,4170750⟩,
  ⟨3912983,4170678⟩,
  ⟨3912906,4170605⟩,
  ⟨3912829,4170533⟩,
  ⟨3912752,4170460⟩,
  ⟨3912675,4170387⟩,
  ⟨3912598,4170315⟩,
  ⟨3912522,4170242⟩,
  ⟨3912445,4170170⟩,
  ⟨3912368,4170097⟩,
  ⟨3912291,4170025⟩,
  ⟨3912214,4169952⟩,
  ⟨3912137,4169880⟩,
  ⟨3912060,4169807⟩,
  ⟨3911983,4169735⟩,
  ⟨3911906,4169662⟩,
  ⟨3911829,4169590⟩,
  ⟨3911753,4169517⟩,
  ⟨3911676,4169445⟩,
  ⟨3911599,4169372⟩,
  ⟨3911522,4169300⟩,
  ⟨3911445,4169227⟩,
  ⟨3911369,4169155⟩,
  ⟨3911292,4169083⟩,
  ⟨3911215,4169010⟩,
  ⟨3911138,4168938⟩,
  ⟨3911061,4168865⟩,
  ⟨3910985,4168793⟩,
  ⟨3910908,4168721⟩,
  ⟨3910831,4168648⟩
]

theorem screenA433200Block06272_06304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06272 screenA433200Boundary06304 screenA433200Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6272 screenA433200Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06304_06336 : List CellEndpoint := [
  ⟨3910755,4168576⟩,
  ⟨3910678,4168504⟩,
  ⟨3910601,4168431⟩,
  ⟨3910525,4168359⟩,
  ⟨3910448,4168287⟩,
  ⟨3910371,4168215⟩,
  ⟨3910295,4168142⟩,
  ⟨3910218,4168070⟩,
  ⟨3910141,4167998⟩,
  ⟨3910065,4167926⟩,
  ⟨3909988,4167853⟩,
  ⟨3909912,4167781⟩,
  ⟨3909835,4167709⟩,
  ⟨3909758,4167637⟩,
  ⟨3909682,4167564⟩,
  ⟨3909605,4167492⟩,
  ⟨3909529,4167420⟩,
  ⟨3909452,4167348⟩,
  ⟨3909376,4167276⟩,
  ⟨3909299,4167204⟩,
  ⟨3909223,4167132⟩,
  ⟨3909146,4167059⟩,
  ⟨3909070,4166987⟩,
  ⟨3908993,4166915⟩,
  ⟨3908917,4166843⟩,
  ⟨3908840,4166771⟩,
  ⟨3908764,4166699⟩,
  ⟨3908688,4166627⟩,
  ⟨3908611,4166555⟩,
  ⟨3908535,4166483⟩,
  ⟨3908458,4166411⟩,
  ⟨3908382,4166339⟩
]

theorem screenA433200Block06304_06336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06304 screenA433200Boundary06336 screenA433200Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6304 screenA433200Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06336_06368 : List CellEndpoint := [
  ⟨3908306,4166267⟩,
  ⟨3908229,4166195⟩,
  ⟨3908153,4166123⟩,
  ⟨3908077,4166051⟩,
  ⟨3908000,4165979⟩,
  ⟨3907924,4165907⟩,
  ⟨3907848,4165835⟩,
  ⟨3907771,4165763⟩,
  ⟨3907695,4165691⟩,
  ⟨3907619,4165619⟩,
  ⟨3907543,4165547⟩,
  ⟨3907466,4165476⟩,
  ⟨3907390,4165404⟩,
  ⟨3907314,4165332⟩,
  ⟨3907238,4165260⟩,
  ⟨3907161,4165188⟩,
  ⟨3907085,4165116⟩,
  ⟨3907009,4165044⟩,
  ⟨3906933,4164973⟩,
  ⟨3906857,4164901⟩,
  ⟨3906780,4164829⟩,
  ⟨3906704,4164757⟩,
  ⟨3906628,4164685⟩,
  ⟨3906552,4164614⟩,
  ⟨3906476,4164542⟩,
  ⟨3906400,4164470⟩,
  ⟨3906324,4164398⟩,
  ⟨3906248,4164327⟩,
  ⟨3906172,4164255⟩,
  ⟨3906096,4164183⟩,
  ⟨3906019,4164112⟩,
  ⟨3905943,4164040⟩
]

theorem screenA433200Block06336_06368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06336 screenA433200Boundary06368 screenA433200Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6336 screenA433200Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06368_06400 : List CellEndpoint := [
  ⟨3905867,4163968⟩,
  ⟨3905791,4163897⟩,
  ⟨3905715,4163825⟩,
  ⟨3905639,4163753⟩,
  ⟨3905563,4163682⟩,
  ⟨3905487,4163610⟩,
  ⟨3905411,4163538⟩,
  ⟨3905336,4163467⟩,
  ⟨3905260,4163395⟩,
  ⟨3905184,4163324⟩,
  ⟨3905108,4163252⟩,
  ⟨3905032,4163180⟩,
  ⟨3904956,4163109⟩,
  ⟨3904880,4163037⟩,
  ⟨3904804,4162966⟩,
  ⟨3904728,4162894⟩,
  ⟨3904652,4162823⟩,
  ⟨3904577,4162751⟩,
  ⟨3904501,4162680⟩,
  ⟨3904425,4162608⟩,
  ⟨3904349,4162537⟩,
  ⟨3904273,4162465⟩,
  ⟨3904197,4162394⟩,
  ⟨3904122,4162323⟩,
  ⟨3904046,4162251⟩,
  ⟨3903970,4162180⟩,
  ⟨3903894,4162108⟩,
  ⟨3903819,4162037⟩,
  ⟨3903743,4161965⟩,
  ⟨3903667,4161894⟩,
  ⟨3903591,4161823⟩,
  ⟨3903516,4161751⟩
]

theorem screenA433200Block06368_06400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06368 screenA433200Boundary06400 screenA433200Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6368 screenA433200Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06400_06432 : List CellEndpoint := [
  ⟨3903440,4161680⟩,
  ⟨3903364,4161609⟩,
  ⟨3903289,4161537⟩,
  ⟨3903213,4161466⟩,
  ⟨3903137,4161395⟩,
  ⟨3903062,4161323⟩,
  ⟨3902986,4161252⟩,
  ⟨3902910,4161181⟩,
  ⟨3902835,4161110⟩,
  ⟨3902759,4161038⟩,
  ⟨3902684,4160967⟩,
  ⟨3902608,4160896⟩,
  ⟨3902533,4160825⟩,
  ⟨3902457,4160753⟩,
  ⟨3902381,4160682⟩,
  ⟨3902306,4160611⟩,
  ⟨3902230,4160540⟩,
  ⟨3902155,4160469⟩,
  ⟨3902079,4160397⟩,
  ⟨3902004,4160326⟩,
  ⟨3901928,4160255⟩,
  ⟨3901853,4160184⟩,
  ⟨3901777,4160113⟩,
  ⟨3901702,4160042⟩,
  ⟨3901627,4159971⟩,
  ⟨3901551,4159899⟩,
  ⟨3901476,4159828⟩,
  ⟨3901400,4159757⟩,
  ⟨3901325,4159686⟩,
  ⟨3901249,4159615⟩,
  ⟨3901174,4159544⟩,
  ⟨3901099,4159473⟩
]

theorem screenA433200Block06400_06432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06400 screenA433200Boundary06432 screenA433200Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6400 screenA433200Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06432_06464 : List CellEndpoint := [
  ⟨3901023,4159402⟩,
  ⟨3900948,4159331⟩,
  ⟨3900873,4159260⟩,
  ⟨3900797,4159189⟩,
  ⟨3900722,4159118⟩,
  ⟨3900647,4159047⟩,
  ⟨3900571,4158976⟩,
  ⟨3900496,4158905⟩,
  ⟨3900421,4158834⟩,
  ⟨3900346,4158763⟩,
  ⟨3900270,4158692⟩,
  ⟨3900195,4158621⟩,
  ⟨3900120,4158550⟩,
  ⟨3900045,4158479⟩,
  ⟨3899969,4158409⟩,
  ⟨3899894,4158338⟩,
  ⟨3899819,4158267⟩,
  ⟨3899744,4158196⟩,
  ⟨3899669,4158125⟩,
  ⟨3899593,4158054⟩,
  ⟨3899518,4157983⟩,
  ⟨3899443,4157913⟩,
  ⟨3899368,4157842⟩,
  ⟨3899293,4157771⟩,
  ⟨3899218,4157700⟩,
  ⟨3899143,4157629⟩,
  ⟨3899067,4157559⟩,
  ⟨3898992,4157488⟩,
  ⟨3898917,4157417⟩,
  ⟨3898842,4157346⟩,
  ⟨3898767,4157276⟩,
  ⟨3898692,4157205⟩
]

theorem screenA433200Block06432_06464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06432 screenA433200Boundary06464 screenA433200Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6432 screenA433200Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06464_06496 : List CellEndpoint := [
  ⟨3898617,4157134⟩,
  ⟨3898542,4157063⟩,
  ⟨3898467,4156993⟩,
  ⟨3898392,4156922⟩,
  ⟨3898317,4156851⟩,
  ⟨3898242,4156781⟩,
  ⟨3898167,4156710⟩,
  ⟨3898092,4156639⟩,
  ⟨3898017,4156569⟩,
  ⟨3897942,4156498⟩,
  ⟨3897867,4156428⟩,
  ⟨3897792,4156357⟩,
  ⟨3897717,4156286⟩,
  ⟨3897642,4156216⟩,
  ⟨3897568,4156145⟩,
  ⟨3897493,4156075⟩,
  ⟨3897418,4156004⟩,
  ⟨3897343,4155933⟩,
  ⟨3897268,4155863⟩,
  ⟨3897193,4155792⟩,
  ⟨3897118,4155722⟩,
  ⟨3897044,4155651⟩,
  ⟨3896969,4155581⟩,
  ⟨3896894,4155510⟩,
  ⟨3896819,4155440⟩,
  ⟨3896744,4155369⟩,
  ⟨3896670,4155299⟩,
  ⟨3896595,4155229⟩,
  ⟨3896520,4155158⟩,
  ⟨3896445,4155088⟩,
  ⟨3896371,4155017⟩,
  ⟨3896296,4154947⟩
]

theorem screenA433200Block06464_06496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06464 screenA433200Boundary06496 screenA433200Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6464 screenA433200Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06496_06528 : List CellEndpoint := [
  ⟨3896221,4154876⟩,
  ⟨3896146,4154806⟩,
  ⟨3896072,4154736⟩,
  ⟨3895997,4154665⟩,
  ⟨3895922,4154595⟩,
  ⟨3895848,4154525⟩,
  ⟨3895773,4154454⟩,
  ⟨3895698,4154384⟩,
  ⟨3895624,4154314⟩,
  ⟨3895549,4154243⟩,
  ⟨3895475,4154173⟩,
  ⟨3895400,4154103⟩,
  ⟨3895325,4154032⟩,
  ⟨3895251,4153962⟩,
  ⟨3895176,4153892⟩,
  ⟨3895102,4153822⟩,
  ⟨3895027,4153751⟩,
  ⟨3894953,4153681⟩,
  ⟨3894878,4153611⟩,
  ⟨3894804,4153541⟩,
  ⟨3894729,4153470⟩,
  ⟨3894655,4153400⟩,
  ⟨3894580,4153330⟩,
  ⟨3894506,4153260⟩,
  ⟨3894431,4153190⟩,
  ⟨3894357,4153120⟩,
  ⟨3894282,4153049⟩,
  ⟨3894208,4152979⟩,
  ⟨3894133,4152909⟩,
  ⟨3894059,4152839⟩,
  ⟨3893985,4152769⟩,
  ⟨3893910,4152699⟩
]

theorem screenA433200Block06496_06528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06496 screenA433200Boundary06528 screenA433200Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6496 screenA433200Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06528_06560 : List CellEndpoint := [
  ⟨3893836,4152629⟩,
  ⟨3893761,4152559⟩,
  ⟨3893687,4152489⟩,
  ⟨3893613,4152418⟩,
  ⟨3893538,4152348⟩,
  ⟨3893464,4152278⟩,
  ⟨3893390,4152208⟩,
  ⟨3893315,4152138⟩,
  ⟨3893241,4152068⟩,
  ⟨3893167,4151998⟩,
  ⟨3893092,4151928⟩,
  ⟨3893018,4151858⟩,
  ⟨3892944,4151788⟩,
  ⟨3892870,4151718⟩,
  ⟨3892795,4151648⟩,
  ⟨3892721,4151578⟩,
  ⟨3892647,4151509⟩,
  ⟨3892573,4151439⟩,
  ⟨3892498,4151369⟩,
  ⟨3892424,4151299⟩,
  ⟨3892350,4151229⟩,
  ⟨3892276,4151159⟩,
  ⟨3892202,4151089⟩,
  ⟨3892128,4151019⟩,
  ⟨3892053,4150949⟩,
  ⟨3891979,4150879⟩,
  ⟨3891905,4150810⟩,
  ⟨3891831,4150740⟩,
  ⟨3891757,4150670⟩,
  ⟨3891683,4150600⟩,
  ⟨3891609,4150530⟩,
  ⟨3891535,4150461⟩
]

theorem screenA433200Block06528_06560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06528 screenA433200Boundary06560 screenA433200Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6528 screenA433200Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06560_06592 : List CellEndpoint := [
  ⟨3891460,4150391⟩,
  ⟨3891386,4150321⟩,
  ⟨3891312,4150251⟩,
  ⟨3891238,4150182⟩,
  ⟨3891164,4150112⟩,
  ⟨3891090,4150042⟩,
  ⟨3891016,4149972⟩,
  ⟨3890942,4149903⟩,
  ⟨3890868,4149833⟩,
  ⟨3890794,4149763⟩,
  ⟨3890720,4149693⟩,
  ⟨3890646,4149624⟩,
  ⟨3890572,4149554⟩,
  ⟨3890498,4149484⟩,
  ⟨3890424,4149415⟩,
  ⟨3890350,4149345⟩,
  ⟨3890277,4149276⟩,
  ⟨3890203,4149206⟩,
  ⟨3890129,4149136⟩,
  ⟨3890055,4149067⟩,
  ⟨3889981,4148997⟩,
  ⟨3889907,4148928⟩,
  ⟨3889833,4148858⟩,
  ⟨3889759,4148788⟩,
  ⟨3889686,4148719⟩,
  ⟨3889612,4148649⟩,
  ⟨3889538,4148580⟩,
  ⟨3889464,4148510⟩,
  ⟨3889390,4148441⟩,
  ⟨3889317,4148371⟩,
  ⟨3889243,4148302⟩,
  ⟨3889169,4148232⟩
]

theorem screenA433200Block06560_06592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06560 screenA433200Boundary06592 screenA433200Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6560 screenA433200Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06592_06624 : List CellEndpoint := [
  ⟨3889095,4148163⟩,
  ⟨3889021,4148093⟩,
  ⟨3888948,4148024⟩,
  ⟨3888874,4147954⟩,
  ⟨3888800,4147885⟩,
  ⟨3888727,4147816⟩,
  ⟨3888653,4147746⟩,
  ⟨3888579,4147677⟩,
  ⟨3888506,4147607⟩,
  ⟨3888432,4147538⟩,
  ⟨3888358,4147468⟩,
  ⟨3888285,4147399⟩,
  ⟨3888211,4147330⟩,
  ⟨3888137,4147260⟩,
  ⟨3888064,4147191⟩,
  ⟨3887990,4147122⟩,
  ⟨3887916,4147052⟩,
  ⟨3887843,4146983⟩,
  ⟨3887769,4146914⟩,
  ⟨3887696,4146844⟩,
  ⟨3887622,4146775⟩,
  ⟨3887549,4146706⟩,
  ⟨3887475,4146637⟩,
  ⟨3887401,4146567⟩,
  ⟨3887328,4146498⟩,
  ⟨3887254,4146429⟩,
  ⟨3887181,4146360⟩,
  ⟨3887107,4146290⟩,
  ⟨3887034,4146221⟩,
  ⟨3886961,4146152⟩,
  ⟨3886887,4146083⟩,
  ⟨3886814,4146014⟩
]

theorem screenA433200Block06592_06624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06592 screenA433200Boundary06624 screenA433200Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6592 screenA433200Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06624_06656 : List CellEndpoint := [
  ⟨3886740,4145944⟩,
  ⟨3886667,4145875⟩,
  ⟨3886593,4145806⟩,
  ⟨3886520,4145737⟩,
  ⟨3886446,4145668⟩,
  ⟨3886373,4145599⟩,
  ⟨3886300,4145530⟩,
  ⟨3886226,4145460⟩,
  ⟨3886153,4145391⟩,
  ⟨3886080,4145322⟩,
  ⟨3886006,4145253⟩,
  ⟨3885933,4145184⟩,
  ⟨3885860,4145115⟩,
  ⟨3885786,4145046⟩,
  ⟨3885713,4144977⟩,
  ⟨3885640,4144908⟩,
  ⟨3885566,4144839⟩,
  ⟨3885493,4144770⟩,
  ⟨3885420,4144701⟩,
  ⟨3885347,4144632⟩,
  ⟨3885273,4144563⟩,
  ⟨3885200,4144494⟩,
  ⟨3885127,4144425⟩,
  ⟨3885054,4144356⟩,
  ⟨3884980,4144287⟩,
  ⟨3884907,4144218⟩,
  ⟨3884834,4144149⟩,
  ⟨3884761,4144080⟩,
  ⟨3884688,4144011⟩,
  ⟨3884614,4143942⟩,
  ⟨3884541,4143873⟩,
  ⟨3884468,4143805⟩
]

theorem screenA433200Block06624_06656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06624 screenA433200Boundary06656 screenA433200Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6624 screenA433200Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06144_06208 : List CellEndpoint := screenA433200Rows06144_06176++screenA433200Rows06176_06208
theorem screenA433200Block06144_06208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary06208 screenA433200Rows06144_06208 :=
  screenA433200Block06144_06176.append screenA433200Block06176_06208

def screenA433200Rows06208_06272 : List CellEndpoint := screenA433200Rows06208_06240++screenA433200Rows06240_06272
theorem screenA433200Block06208_06272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06208 screenA433200Boundary06272 screenA433200Rows06208_06272 :=
  screenA433200Block06208_06240.append screenA433200Block06240_06272

def screenA433200Rows06144_06272 : List CellEndpoint := screenA433200Rows06144_06208++screenA433200Rows06208_06272
theorem screenA433200Block06144_06272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary06272 screenA433200Rows06144_06272 :=
  screenA433200Block06144_06208.append screenA433200Block06208_06272

def screenA433200Rows06272_06336 : List CellEndpoint := screenA433200Rows06272_06304++screenA433200Rows06304_06336
theorem screenA433200Block06272_06336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06272 screenA433200Boundary06336 screenA433200Rows06272_06336 :=
  screenA433200Block06272_06304.append screenA433200Block06304_06336

def screenA433200Rows06336_06400 : List CellEndpoint := screenA433200Rows06336_06368++screenA433200Rows06368_06400
theorem screenA433200Block06336_06400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06336 screenA433200Boundary06400 screenA433200Rows06336_06400 :=
  screenA433200Block06336_06368.append screenA433200Block06368_06400

def screenA433200Rows06272_06400 : List CellEndpoint := screenA433200Rows06272_06336++screenA433200Rows06336_06400
theorem screenA433200Block06272_06400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06272 screenA433200Boundary06400 screenA433200Rows06272_06400 :=
  screenA433200Block06272_06336.append screenA433200Block06336_06400

def screenA433200Rows06144_06400 : List CellEndpoint := screenA433200Rows06144_06272++screenA433200Rows06272_06400
theorem screenA433200Block06144_06400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary06400 screenA433200Rows06144_06400 :=
  screenA433200Block06144_06272.append screenA433200Block06272_06400

def screenA433200Rows06400_06464 : List CellEndpoint := screenA433200Rows06400_06432++screenA433200Rows06432_06464
theorem screenA433200Block06400_06464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06400 screenA433200Boundary06464 screenA433200Rows06400_06464 :=
  screenA433200Block06400_06432.append screenA433200Block06432_06464

def screenA433200Rows06464_06528 : List CellEndpoint := screenA433200Rows06464_06496++screenA433200Rows06496_06528
theorem screenA433200Block06464_06528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06464 screenA433200Boundary06528 screenA433200Rows06464_06528 :=
  screenA433200Block06464_06496.append screenA433200Block06496_06528

def screenA433200Rows06400_06528 : List CellEndpoint := screenA433200Rows06400_06464++screenA433200Rows06464_06528
theorem screenA433200Block06400_06528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06400 screenA433200Boundary06528 screenA433200Rows06400_06528 :=
  screenA433200Block06400_06464.append screenA433200Block06464_06528

def screenA433200Rows06528_06592 : List CellEndpoint := screenA433200Rows06528_06560++screenA433200Rows06560_06592
theorem screenA433200Block06528_06592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06528 screenA433200Boundary06592 screenA433200Rows06528_06592 :=
  screenA433200Block06528_06560.append screenA433200Block06560_06592

def screenA433200Rows06592_06656 : List CellEndpoint := screenA433200Rows06592_06624++screenA433200Rows06624_06656
theorem screenA433200Block06592_06656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06592 screenA433200Boundary06656 screenA433200Rows06592_06656 :=
  screenA433200Block06592_06624.append screenA433200Block06624_06656

def screenA433200Rows06528_06656 : List CellEndpoint := screenA433200Rows06528_06592++screenA433200Rows06592_06656
theorem screenA433200Block06528_06656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06528 screenA433200Boundary06656 screenA433200Rows06528_06656 :=
  screenA433200Block06528_06592.append screenA433200Block06592_06656

def screenA433200Rows06400_06656 : List CellEndpoint := screenA433200Rows06400_06528++screenA433200Rows06528_06656
theorem screenA433200Block06400_06656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06400 screenA433200Boundary06656 screenA433200Rows06400_06656 :=
  screenA433200Block06400_06528.append screenA433200Block06528_06656

def screenA433200Rows06144_06656 : List CellEndpoint := screenA433200Rows06144_06400++screenA433200Rows06400_06656
theorem screenA433200Block06144_06656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary06656 screenA433200Rows06144_06656 :=
  screenA433200Block06144_06400.append screenA433200Block06400_06656

end V8.RealModel.ScreenGrid
