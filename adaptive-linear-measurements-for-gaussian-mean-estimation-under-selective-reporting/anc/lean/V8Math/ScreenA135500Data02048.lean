import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows02048_02080 : List CellEndpoint := [
  ⟨4149404,4394547⟩,
  ⟨4149180,4394335⟩,
  ⟨4148957,4394123⟩,
  ⟨4148734,4393911⟩,
  ⟨4148511,4393700⟩,
  ⟨4148288,4393488⟩,
  ⟨4148065,4393276⟩,
  ⟨4147842,4393065⟩,
  ⟨4147619,4392853⟩,
  ⟨4147397,4392642⟩,
  ⟨4147174,4392431⟩,
  ⟨4146952,4392219⟩,
  ⟨4146729,4392008⟩,
  ⟨4146507,4391797⟩,
  ⟨4146285,4391586⟩,
  ⟨4146063,4391376⟩,
  ⟨4145841,4391165⟩,
  ⟨4145619,4390954⟩,
  ⟨4145397,4390744⟩,
  ⟨4145176,4390533⟩,
  ⟨4144954,4390323⟩,
  ⟨4144733,4390113⟩,
  ⟨4144511,4389903⟩,
  ⟨4144290,4389693⟩,
  ⟨4144069,4389483⟩,
  ⟨4143848,4389273⟩,
  ⟨4143627,4389063⟩,
  ⟨4143406,4388853⟩,
  ⟨4143185,4388644⟩,
  ⟨4142964,4388434⟩,
  ⟨4142744,4388225⟩,
  ⟨4142523,4388015⟩
]

theorem screenA135500Block02048_02080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary02080 screenA135500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2048 screenA135500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02080_02112 : List CellEndpoint := [
  ⟨4142303,4387806⟩,
  ⟨4142083,4387597⟩,
  ⟨4141862,4387388⟩,
  ⟨4141642,4387179⟩,
  ⟨4141422,4386970⟩,
  ⟨4141202,4386761⟩,
  ⟨4140982,4386553⟩,
  ⟨4140763,4386344⟩,
  ⟨4140543,4386136⟩,
  ⟨4140324,4385927⟩,
  ⟨4140104,4385719⟩,
  ⟨4139885,4385511⟩,
  ⟨4139665,4385302⟩,
  ⟨4139446,4385094⟩,
  ⟨4139227,4384886⟩,
  ⟨4139008,4384679⟩,
  ⟨4138789,4384471⟩,
  ⟨4138571,4384263⟩,
  ⟨4138352,4384056⟩,
  ⟨4138133,4383848⟩,
  ⟨4137915,4383641⟩,
  ⟨4137696,4383433⟩,
  ⟨4137478,4383226⟩,
  ⟨4137260,4383019⟩,
  ⟨4137042,4382812⟩,
  ⟨4136824,4382605⟩,
  ⟨4136606,4382398⟩,
  ⟨4136388,4382191⟩,
  ⟨4136170,4381984⟩,
  ⟨4135952,4381778⟩,
  ⟨4135735,4381571⟩,
  ⟨4135517,4381365⟩
]

theorem screenA135500Block02080_02112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02080 screenA135500Boundary02112 screenA135500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2080 screenA135500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02112_02144 : List CellEndpoint := [
  ⟨4135300,4381159⟩,
  ⟨4135082,4380952⟩,
  ⟨4134865,4380746⟩,
  ⟨4134648,4380540⟩,
  ⟨4134431,4380334⟩,
  ⟨4134214,4380128⟩,
  ⟨4133997,4379922⟩,
  ⟨4133781,4379717⟩,
  ⟨4133564,4379511⟩,
  ⟨4133347,4379305⟩,
  ⟨4133131,4379100⟩,
  ⟨4132914,4378895⟩,
  ⟨4132698,4378689⟩,
  ⟨4132482,4378484⟩,
  ⟨4132266,4378279⟩,
  ⟨4132050,4378074⟩,
  ⟨4131834,4377869⟩,
  ⟨4131618,4377664⟩,
  ⟨4131402,4377459⟩,
  ⟨4131187,4377255⟩,
  ⟨4130971,4377050⟩,
  ⟨4130756,4376846⟩,
  ⟨4130540,4376641⟩,
  ⟨4130325,4376437⟩,
  ⟨4130110,4376233⟩,
  ⟨4129895,4376029⟩,
  ⟨4129680,4375824⟩,
  ⟨4129465,4375620⟩,
  ⟨4129250,4375417⟩,
  ⟨4129035,4375213⟩,
  ⟨4128820,4375009⟩,
  ⟨4128606,4374805⟩
]

theorem screenA135500Block02112_02144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02112 screenA135500Boundary02144 screenA135500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2112 screenA135500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02144_02176 : List CellEndpoint := [
  ⟨4128391,4374602⟩,
  ⟨4128177,4374398⟩,
  ⟨4127963,4374195⟩,
  ⟨4127748,4373992⟩,
  ⟨4127534,4373789⟩,
  ⟨4127320,4373585⟩,
  ⟨4127106,4373382⟩,
  ⟨4126893,4373179⟩,
  ⟨4126679,4372977⟩,
  ⟨4126465,4372774⟩,
  ⟨4126251,4372571⟩,
  ⟨4126038,4372369⟩,
  ⟨4125825,4372166⟩,
  ⟨4125611,4371964⟩,
  ⟨4125398,4371761⟩,
  ⟨4125185,4371559⟩,
  ⟨4124972,4371357⟩,
  ⟨4124759,4371155⟩,
  ⟨4124546,4370953⟩,
  ⟨4124333,4370751⟩,
  ⟨4124121,4370549⟩,
  ⟨4123908,4370347⟩,
  ⟨4123695,4370146⟩,
  ⟨4123483,4369944⟩,
  ⟨4123271,4369742⟩,
  ⟨4123058,4369541⟩,
  ⟨4122846,4369340⟩,
  ⟨4122634,4369138⟩,
  ⟨4122422,4368937⟩,
  ⟨4122210,4368736⟩,
  ⟨4121998,4368535⟩,
  ⟨4121787,4368334⟩
]

theorem screenA135500Block02144_02176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02144 screenA135500Boundary02176 screenA135500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2144 screenA135500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02176_02208 : List CellEndpoint := [
  ⟨4121575,4368134⟩,
  ⟨4121363,4367933⟩,
  ⟨4121152,4367732⟩,
  ⟨4120941,4367532⟩,
  ⟨4120729,4367331⟩,
  ⟨4120518,4367131⟩,
  ⟨4120307,4366930⟩,
  ⟨4120096,4366730⟩,
  ⟨4119885,4366530⟩,
  ⟨4119674,4366330⟩,
  ⟨4119463,4366130⟩,
  ⟨4119253,4365930⟩,
  ⟨4119042,4365730⟩,
  ⟨4118832,4365530⟩,
  ⟨4118621,4365331⟩,
  ⟨4118411,4365131⟩,
  ⟨4118200,4364932⟩,
  ⟨4117990,4364732⟩,
  ⟨4117780,4364533⟩,
  ⟨4117570,4364334⟩,
  ⟨4117360,4364135⟩,
  ⟨4117150,4363935⟩,
  ⟨4116941,4363736⟩,
  ⟨4116731,4363538⟩,
  ⟨4116522,4363339⟩,
  ⟨4116312,4363140⟩,
  ⟨4116103,4362941⟩,
  ⟨4115893,4362743⟩,
  ⟨4115684,4362544⟩,
  ⟨4115475,4362346⟩,
  ⟨4115266,4362147⟩,
  ⟨4115057,4361949⟩
]

theorem screenA135500Block02176_02208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02176 screenA135500Boundary02208 screenA135500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2176 screenA135500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02208_02240 : List CellEndpoint := [
  ⟨4114848,4361751⟩,
  ⟨4114639,4361553⟩,
  ⟨4114431,4361355⟩,
  ⟨4114222,4361157⟩,
  ⟨4114013,4360959⟩,
  ⟨4113805,4360761⟩,
  ⟨4113596,4360564⟩,
  ⟨4113388,4360366⟩,
  ⟨4113180,4360169⟩,
  ⟨4112972,4359971⟩,
  ⟨4112764,4359774⟩,
  ⟨4112556,4359576⟩,
  ⟨4112348,4359379⟩,
  ⟨4112140,4359182⟩,
  ⟨4111932,4358985⟩,
  ⟨4111725,4358788⟩,
  ⟨4111517,4358591⟩,
  ⟨4111310,4358394⟩,
  ⟨4111103,4358198⟩,
  ⟨4110895,4358001⟩,
  ⟨4110688,4357805⟩,
  ⟨4110481,4357608⟩,
  ⟨4110274,4357412⟩,
  ⟨4110067,4357215⟩,
  ⟨4109860,4357019⟩,
  ⟨4109653,4356823⟩,
  ⟨4109447,4356627⟩,
  ⟨4109240,4356431⟩,
  ⟨4109033,4356235⟩,
  ⟨4108827,4356039⟩,
  ⟨4108621,4355843⟩,
  ⟨4108414,4355648⟩
]

theorem screenA135500Block02208_02240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02208 screenA135500Boundary02240 screenA135500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2208 screenA135500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02240_02272 : List CellEndpoint := [
  ⟨4108208,4355452⟩,
  ⟨4108002,4355256⟩,
  ⟨4107796,4355061⟩,
  ⟨4107590,4354866⟩,
  ⟨4107384,4354670⟩,
  ⟨4107178,4354475⟩,
  ⟨4106973,4354280⟩,
  ⟨4106767,4354085⟩,
  ⟨4106561,4353890⟩,
  ⟨4106356,4353695⟩,
  ⟨4106151,4353500⟩,
  ⟨4105945,4353306⟩,
  ⟨4105740,4353111⟩,
  ⟨4105535,4352916⟩,
  ⟨4105330,4352722⟩,
  ⟨4105125,4352527⟩,
  ⟨4104920,4352333⟩,
  ⟨4104715,4352139⟩,
  ⟨4104510,4351945⟩,
  ⟨4104306,4351750⟩,
  ⟨4104101,4351556⟩,
  ⟨4103897,4351363⟩,
  ⟨4103692,4351169⟩,
  ⟨4103488,4350975⟩,
  ⟨4103284,4350781⟩,
  ⟨4103080,4350587⟩,
  ⟨4102876,4350394⟩,
  ⟨4102672,4350200⟩,
  ⟨4102468,4350007⟩,
  ⟨4102264,4349814⟩,
  ⟨4102060,4349620⟩,
  ⟨4101856,4349427⟩
]

theorem screenA135500Block02240_02272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02240 screenA135500Boundary02272 screenA135500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2240 screenA135500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02272_02304 : List CellEndpoint := [
  ⟨4101653,4349234⟩,
  ⟨4101449,4349041⟩,
  ⟨4101246,4348848⟩,
  ⟨4101042,4348655⟩,
  ⟨4100839,4348463⟩,
  ⟨4100636,4348270⟩,
  ⟨4100433,4348077⟩,
  ⟨4100230,4347885⟩,
  ⟨4100027,4347692⟩,
  ⟨4099824,4347500⟩,
  ⟨4099621,4347307⟩,
  ⟨4099418,4347115⟩,
  ⟨4099216,4346923⟩,
  ⟨4099013,4346731⟩,
  ⟨4098811,4346539⟩,
  ⟨4098608,4346347⟩,
  ⟨4098406,4346155⟩,
  ⟨4098204,4345963⟩,
  ⟨4098002,4345771⟩,
  ⟨4097800,4345580⟩,
  ⟨4097598,4345388⟩,
  ⟨4097396,4345197⟩,
  ⟨4097194,4345005⟩,
  ⟨4096992,4344814⟩,
  ⟨4096790,4344623⟩,
  ⟨4096589,4344432⟩,
  ⟨4096387,4344240⟩,
  ⟨4096186,4344049⟩,
  ⟨4095984,4343858⟩,
  ⟨4095783,4343667⟩,
  ⟨4095582,4343477⟩,
  ⟨4095381,4343286⟩
]

theorem screenA135500Block02272_02304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02272 screenA135500Boundary02304 screenA135500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2272 screenA135500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02304_02336 : List CellEndpoint := [
  ⟨4095180,4343095⟩,
  ⟨4094979,4342905⟩,
  ⟨4094778,4342714⟩,
  ⟨4094577,4342524⟩,
  ⟨4094376,4342333⟩,
  ⟨4094176,4342143⟩,
  ⟨4093975,4341953⟩,
  ⟨4093774,4341763⟩,
  ⟨4093574,4341573⟩,
  ⟨4093374,4341383⟩,
  ⟨4093173,4341193⟩,
  ⟨4092973,4341003⟩,
  ⟨4092773,4340813⟩,
  ⟨4092573,4340623⟩,
  ⟨4092373,4340434⟩,
  ⟨4092173,4340244⟩,
  ⟨4091973,4340055⟩,
  ⟨4091774,4339865⟩,
  ⟨4091574,4339676⟩,
  ⟨4091374,4339487⟩,
  ⟨4091175,4339298⟩,
  ⟨4090975,4339109⟩,
  ⟨4090776,4338920⟩,
  ⟨4090577,4338731⟩,
  ⟨4090378,4338542⟩,
  ⟨4090179,4338353⟩,
  ⟨4089980,4338164⟩,
  ⟨4089781,4337976⟩,
  ⟨4089582,4337787⟩,
  ⟨4089383,4337598⟩,
  ⟨4089184,4337410⟩,
  ⟨4088985,4337222⟩
]

theorem screenA135500Block02304_02336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02304 screenA135500Boundary02336 screenA135500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2304 screenA135500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02336_02368 : List CellEndpoint := [
  ⟨4088787,4337033⟩,
  ⟨4088588,4336845⟩,
  ⟨4088390,4336657⟩,
  ⟨4088192,4336469⟩,
  ⟨4087993,4336281⟩,
  ⟨4087795,4336093⟩,
  ⟨4087597,4335905⟩,
  ⟨4087399,4335717⟩,
  ⟨4087201,4335530⟩,
  ⟨4087003,4335342⟩,
  ⟨4086805,4335154⟩,
  ⟨4086607,4334967⟩,
  ⟨4086410,4334779⟩,
  ⟨4086212,4334592⟩,
  ⟨4086015,4334405⟩,
  ⟨4085817,4334218⟩,
  ⟨4085620,4334031⟩,
  ⟨4085423,4333843⟩,
  ⟨4085225,4333656⟩,
  ⟨4085028,4333470⟩,
  ⟨4084831,4333283⟩,
  ⟨4084634,4333096⟩,
  ⟨4084437,4332909⟩,
  ⟨4084240,4332723⟩,
  ⟨4084044,4332536⟩,
  ⟨4083847,4332350⟩,
  ⟨4083650,4332163⟩,
  ⟨4083454,4331977⟩,
  ⟨4083257,4331791⟩,
  ⟨4083061,4331604⟩,
  ⟨4082864,4331418⟩,
  ⟨4082668,4331232⟩
]

theorem screenA135500Block02336_02368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02336 screenA135500Boundary02368 screenA135500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2336 screenA135500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02368_02400 : List CellEndpoint := [
  ⟨4082472,4331046⟩,
  ⟨4082276,4330860⟩,
  ⟨4082080,4330674⟩,
  ⟨4081884,4330489⟩,
  ⟨4081688,4330303⟩,
  ⟨4081492,4330117⟩,
  ⟨4081297,4329932⟩,
  ⟨4081101,4329746⟩,
  ⟨4080905,4329561⟩,
  ⟨4080710,4329376⟩,
  ⟨4080514,4329190⟩,
  ⟨4080319,4329005⟩,
  ⟨4080124,4328820⟩,
  ⟨4079928,4328635⟩,
  ⟨4079733,4328450⟩,
  ⟨4079538,4328265⟩,
  ⟨4079343,4328080⟩,
  ⟨4079148,4327895⟩,
  ⟨4078954,4327711⟩,
  ⟨4078759,4327526⟩,
  ⟨4078564,4327341⟩,
  ⟨4078369,4327157⟩,
  ⟨4078175,4326973⟩,
  ⟨4077980,4326788⟩,
  ⟨4077786,4326604⟩,
  ⟨4077592,4326420⟩,
  ⟨4077397,4326235⟩,
  ⟨4077203,4326051⟩,
  ⟨4077009,4325867⟩,
  ⟨4076815,4325683⟩,
  ⟨4076621,4325500⟩,
  ⟨4076427,4325316⟩
]

theorem screenA135500Block02368_02400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02368 screenA135500Boundary02400 screenA135500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2368 screenA135500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02400_02432 : List CellEndpoint := [
  ⟨4076233,4325132⟩,
  ⟨4076040,4324948⟩,
  ⟨4075846,4324765⟩,
  ⟨4075652,4324581⟩,
  ⟨4075459,4324398⟩,
  ⟨4075265,4324214⟩,
  ⟨4075072,4324031⟩,
  ⟨4074879,4323848⟩,
  ⟨4074685,4323665⟩,
  ⟨4074492,4323482⟩,
  ⟨4074299,4323299⟩,
  ⟨4074106,4323116⟩,
  ⟨4073913,4322933⟩,
  ⟨4073720,4322750⟩,
  ⟨4073527,4322567⟩,
  ⟨4073334,4322384⟩,
  ⟨4073142,4322202⟩,
  ⟨4072949,4322019⟩,
  ⟨4072757,4321837⟩,
  ⟨4072564,4321654⟩,
  ⟨4072372,4321472⟩,
  ⟨4072179,4321290⟩,
  ⟨4071987,4321107⟩,
  ⟨4071795,4320925⟩,
  ⟨4071603,4320743⟩,
  ⟨4071411,4320561⟩,
  ⟨4071219,4320379⟩,
  ⟨4071027,4320197⟩,
  ⟨4070835,4320016⟩,
  ⟨4070643,4319834⟩,
  ⟨4070452,4319652⟩,
  ⟨4070260,4319471⟩
]

theorem screenA135500Block02400_02432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02400 screenA135500Boundary02432 screenA135500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2400 screenA135500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02432_02464 : List CellEndpoint := [
  ⟨4070069,4319289⟩,
  ⟨4069877,4319108⟩,
  ⟨4069686,4318926⟩,
  ⟨4069494,4318745⟩,
  ⟨4069303,4318564⟩,
  ⟨4069112,4318382⟩,
  ⟨4068921,4318201⟩,
  ⟨4068730,4318020⟩,
  ⟨4068539,4317839⟩,
  ⟨4068348,4317658⟩,
  ⟨4068157,4317477⟩,
  ⟨4067966,4317297⟩,
  ⟨4067776,4317116⟩,
  ⟨4067585,4316935⟩,
  ⟨4067394,4316755⟩,
  ⟨4067204,4316574⟩,
  ⟨4067014,4316394⟩,
  ⟨4066823,4316213⟩,
  ⟨4066633,4316033⟩,
  ⟨4066443,4315853⟩,
  ⟨4066253,4315672⟩,
  ⟨4066062,4315492⟩,
  ⟨4065872,4315312⟩,
  ⟨4065683,4315132⟩,
  ⟨4065493,4314952⟩,
  ⟨4065303,4314772⟩,
  ⟨4065113,4314593⟩,
  ⟨4064924,4314413⟩,
  ⟨4064734,4314233⟩,
  ⟨4064544,4314054⟩,
  ⟨4064355,4313874⟩,
  ⟨4064166,4313695⟩
]

theorem screenA135500Block02432_02464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02432 screenA135500Boundary02464 screenA135500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2432 screenA135500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02464_02496 : List CellEndpoint := [
  ⟨4063976,4313515⟩,
  ⟨4063787,4313336⟩,
  ⟨4063598,4313157⟩,
  ⟨4063409,4312977⟩,
  ⟨4063220,4312798⟩,
  ⟨4063031,4312619⟩,
  ⟨4062842,4312440⟩,
  ⟨4062653,4312261⟩,
  ⟨4062464,4312082⟩,
  ⟨4062276,4311904⟩,
  ⟨4062087,4311725⟩,
  ⟨4061898,4311546⟩,
  ⟨4061710,4311368⟩,
  ⟨4061521,4311189⟩,
  ⟨4061333,4311011⟩,
  ⟨4061145,4310832⟩,
  ⟨4060957,4310654⟩,
  ⟨4060768,4310475⟩,
  ⟨4060580,4310297⟩,
  ⟨4060392,4310119⟩,
  ⟨4060204,4309941⟩,
  ⟨4060017,4309763⟩,
  ⟨4059829,4309585⟩,
  ⟨4059641,4309407⟩,
  ⟨4059453,4309229⟩,
  ⟨4059266,4309052⟩,
  ⟨4059078,4308874⟩,
  ⟨4058891,4308696⟩,
  ⟨4058703,4308519⟩,
  ⟨4058516,4308341⟩,
  ⟨4058329,4308164⟩,
  ⟨4058141,4307986⟩
]

theorem screenA135500Block02464_02496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02464 screenA135500Boundary02496 screenA135500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2464 screenA135500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02496_02528 : List CellEndpoint := [
  ⟨4057954,4307809⟩,
  ⟨4057767,4307632⟩,
  ⟨4057580,4307455⟩,
  ⟨4057393,4307277⟩,
  ⟨4057206,4307100⟩,
  ⟨4057020,4306923⟩,
  ⟨4056833,4306746⟩,
  ⟨4056646,4306570⟩,
  ⟨4056460,4306393⟩,
  ⟨4056273,4306216⟩,
  ⟨4056087,4306039⟩,
  ⟨4055900,4305863⟩,
  ⟨4055714,4305686⟩,
  ⟨4055528,4305510⟩,
  ⟨4055341,4305333⟩,
  ⟨4055155,4305157⟩,
  ⟨4054969,4304981⟩,
  ⟨4054783,4304804⟩,
  ⟨4054597,4304628⟩,
  ⟨4054411,4304452⟩,
  ⟨4054226,4304276⟩,
  ⟨4054040,4304100⟩,
  ⟨4053854,4303924⟩,
  ⟨4053669,4303748⟩,
  ⟨4053483,4303573⟩,
  ⟨4053298,4303397⟩,
  ⟨4053112,4303221⟩,
  ⟨4052927,4303046⟩,
  ⟨4052742,4302870⟩,
  ⟨4052556,4302695⟩,
  ⟨4052371,4302519⟩,
  ⟨4052186,4302344⟩
]

theorem screenA135500Block02496_02528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02496 screenA135500Boundary02528 screenA135500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2496 screenA135500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02528_02560 : List CellEndpoint := [
  ⟨4052001,4302169⟩,
  ⟨4051816,4301993⟩,
  ⟨4051631,4301818⟩,
  ⟨4051446,4301643⟩,
  ⟨4051262,4301468⟩,
  ⟨4051077,4301293⟩,
  ⟨4050892,4301118⟩,
  ⟨4050708,4300944⟩,
  ⟨4050523,4300769⟩,
  ⟨4050339,4300594⟩,
  ⟨4050155,4300419⟩,
  ⟨4049970,4300245⟩,
  ⟨4049786,4300070⟩,
  ⟨4049602,4299896⟩,
  ⟨4049418,4299721⟩,
  ⟨4049234,4299547⟩,
  ⟨4049050,4299373⟩,
  ⟨4048866,4299199⟩,
  ⟨4048682,4299024⟩,
  ⟨4048498,4298850⟩,
  ⟨4048315,4298676⟩,
  ⟨4048131,4298502⟩,
  ⟨4047947,4298328⟩,
  ⟨4047764,4298155⟩,
  ⟨4047580,4297981⟩,
  ⟨4047397,4297807⟩,
  ⟨4047214,4297633⟩,
  ⟨4047030,4297460⟩,
  ⟨4046847,4297286⟩,
  ⟨4046664,4297113⟩,
  ⟨4046481,4296939⟩,
  ⟨4046298,4296766⟩
]

theorem screenA135500Block02528_02560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02528 screenA135500Boundary02560 screenA135500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2528 screenA135500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02048_02112 : List CellEndpoint := screenA135500Rows02048_02080++screenA135500Rows02080_02112
theorem screenA135500Block02048_02112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary02112 screenA135500Rows02048_02112 :=
  screenA135500Block02048_02080.append screenA135500Block02080_02112

def screenA135500Rows02112_02176 : List CellEndpoint := screenA135500Rows02112_02144++screenA135500Rows02144_02176
theorem screenA135500Block02112_02176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02112 screenA135500Boundary02176 screenA135500Rows02112_02176 :=
  screenA135500Block02112_02144.append screenA135500Block02144_02176

def screenA135500Rows02048_02176 : List CellEndpoint := screenA135500Rows02048_02112++screenA135500Rows02112_02176
theorem screenA135500Block02048_02176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary02176 screenA135500Rows02048_02176 :=
  screenA135500Block02048_02112.append screenA135500Block02112_02176

def screenA135500Rows02176_02240 : List CellEndpoint := screenA135500Rows02176_02208++screenA135500Rows02208_02240
theorem screenA135500Block02176_02240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02176 screenA135500Boundary02240 screenA135500Rows02176_02240 :=
  screenA135500Block02176_02208.append screenA135500Block02208_02240

def screenA135500Rows02240_02304 : List CellEndpoint := screenA135500Rows02240_02272++screenA135500Rows02272_02304
theorem screenA135500Block02240_02304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02240 screenA135500Boundary02304 screenA135500Rows02240_02304 :=
  screenA135500Block02240_02272.append screenA135500Block02272_02304

def screenA135500Rows02176_02304 : List CellEndpoint := screenA135500Rows02176_02240++screenA135500Rows02240_02304
theorem screenA135500Block02176_02304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02176 screenA135500Boundary02304 screenA135500Rows02176_02304 :=
  screenA135500Block02176_02240.append screenA135500Block02240_02304

def screenA135500Rows02048_02304 : List CellEndpoint := screenA135500Rows02048_02176++screenA135500Rows02176_02304
theorem screenA135500Block02048_02304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary02304 screenA135500Rows02048_02304 :=
  screenA135500Block02048_02176.append screenA135500Block02176_02304

def screenA135500Rows02304_02368 : List CellEndpoint := screenA135500Rows02304_02336++screenA135500Rows02336_02368
theorem screenA135500Block02304_02368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02304 screenA135500Boundary02368 screenA135500Rows02304_02368 :=
  screenA135500Block02304_02336.append screenA135500Block02336_02368

def screenA135500Rows02368_02432 : List CellEndpoint := screenA135500Rows02368_02400++screenA135500Rows02400_02432
theorem screenA135500Block02368_02432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02368 screenA135500Boundary02432 screenA135500Rows02368_02432 :=
  screenA135500Block02368_02400.append screenA135500Block02400_02432

def screenA135500Rows02304_02432 : List CellEndpoint := screenA135500Rows02304_02368++screenA135500Rows02368_02432
theorem screenA135500Block02304_02432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02304 screenA135500Boundary02432 screenA135500Rows02304_02432 :=
  screenA135500Block02304_02368.append screenA135500Block02368_02432

def screenA135500Rows02432_02496 : List CellEndpoint := screenA135500Rows02432_02464++screenA135500Rows02464_02496
theorem screenA135500Block02432_02496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02432 screenA135500Boundary02496 screenA135500Rows02432_02496 :=
  screenA135500Block02432_02464.append screenA135500Block02464_02496

def screenA135500Rows02496_02560 : List CellEndpoint := screenA135500Rows02496_02528++screenA135500Rows02528_02560
theorem screenA135500Block02496_02560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02496 screenA135500Boundary02560 screenA135500Rows02496_02560 :=
  screenA135500Block02496_02528.append screenA135500Block02528_02560

def screenA135500Rows02432_02560 : List CellEndpoint := screenA135500Rows02432_02496++screenA135500Rows02496_02560
theorem screenA135500Block02432_02560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02432 screenA135500Boundary02560 screenA135500Rows02432_02560 :=
  screenA135500Block02432_02496.append screenA135500Block02496_02560

def screenA135500Rows02304_02560 : List CellEndpoint := screenA135500Rows02304_02432++screenA135500Rows02432_02560
theorem screenA135500Block02304_02560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02304 screenA135500Boundary02560 screenA135500Rows02304_02560 :=
  screenA135500Block02304_02432.append screenA135500Block02432_02560

def screenA135500Rows02048_02560 : List CellEndpoint := screenA135500Rows02048_02304++screenA135500Rows02304_02560
theorem screenA135500Block02048_02560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary02560 screenA135500Rows02048_02560 :=
  screenA135500Block02048_02304.append screenA135500Block02304_02560

end V8.RealModel.ScreenGrid
