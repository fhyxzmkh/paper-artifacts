import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows03328_03360 : List CellEndpoint := [
  ⟨4092156,4340170⟩,
  ⟨4092017,4340038⟩,
  ⟨4091877,4339906⟩,
  ⟨4091738,4339774⟩,
  ⟨4091599,4339642⟩,
  ⟨4091460,4339511⟩,
  ⟨4091321,4339379⟩,
  ⟨4091182,4339247⟩,
  ⟨4091043,4339115⟩,
  ⟨4090904,4338983⟩,
  ⟨4090765,4338852⟩,
  ⟨4090626,4338720⟩,
  ⟨4090487,4338588⟩,
  ⟨4090348,4338457⟩,
  ⟨4090210,4338325⟩,
  ⟨4090071,4338194⟩,
  ⟨4089932,4338062⟩,
  ⟨4089793,4337931⟩,
  ⟨4089655,4337799⟩,
  ⟨4089516,4337668⟩,
  ⟨4089378,4337536⟩,
  ⟨4089239,4337405⟩,
  ⟨4089101,4337274⟩,
  ⟨4088962,4337143⟩,
  ⟨4088824,4337011⟩,
  ⟨4088686,4336880⟩,
  ⟨4088547,4336749⟩,
  ⟨4088409,4336618⟩,
  ⟨4088271,4336487⟩,
  ⟨4088132,4336356⟩,
  ⟨4087994,4336225⟩,
  ⟨4087856,4336094⟩
]

theorem screenA268900Block03328_03360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03328 screenA268900Boundary03360 screenA268900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3328 screenA268900Rows03328_03360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03360_03392 : List CellEndpoint := [
  ⟨4087718,4335963⟩,
  ⟨4087580,4335832⟩,
  ⟨4087442,4335701⟩,
  ⟨4087304,4335570⟩,
  ⟨4087166,4335440⟩,
  ⟨4087028,4335309⟩,
  ⟨4086890,4335178⟩,
  ⟨4086752,4335047⟩,
  ⟨4086614,4334917⟩,
  ⟨4086477,4334786⟩,
  ⟨4086339,4334656⟩,
  ⟨4086201,4334525⟩,
  ⟨4086064,4334395⟩,
  ⟨4085926,4334264⟩,
  ⟨4085788,4334134⟩,
  ⟨4085651,4334003⟩,
  ⟨4085513,4333873⟩,
  ⟨4085376,4333743⟩,
  ⟨4085238,4333612⟩,
  ⟨4085101,4333482⟩,
  ⟨4084964,4333352⟩,
  ⟨4084826,4333222⟩,
  ⟨4084689,4333091⟩,
  ⟨4084552,4332961⟩,
  ⟨4084414,4332831⟩,
  ⟨4084277,4332701⟩,
  ⟨4084140,4332571⟩,
  ⟨4084003,4332441⟩,
  ⟨4083866,4332311⟩,
  ⟨4083729,4332181⟩,
  ⟨4083592,4332051⟩,
  ⟨4083455,4331922⟩
]

theorem screenA268900Block03360_03392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03360 screenA268900Boundary03392 screenA268900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3360 screenA268900Rows03360_03392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03392_03424 : List CellEndpoint := [
  ⟨4083318,4331792⟩,
  ⟨4083181,4331662⟩,
  ⟨4083044,4331532⟩,
  ⟨4082907,4331403⟩,
  ⟨4082771,4331273⟩,
  ⟨4082634,4331143⟩,
  ⟨4082497,4331014⟩,
  ⟨4082360,4330884⟩,
  ⟨4082224,4330755⟩,
  ⟨4082087,4330625⟩,
  ⟨4081951,4330496⟩,
  ⟨4081814,4330366⟩,
  ⟨4081678,4330237⟩,
  ⟨4081541,4330107⟩,
  ⟨4081405,4329978⟩,
  ⟨4081268,4329849⟩,
  ⟨4081132,4329720⟩,
  ⟨4080996,4329590⟩,
  ⟨4080859,4329461⟩,
  ⟨4080723,4329332⟩,
  ⟨4080587,4329203⟩,
  ⟨4080451,4329074⟩,
  ⟨4080314,4328945⟩,
  ⟨4080178,4328816⟩,
  ⟨4080042,4328687⟩,
  ⟨4079906,4328558⟩,
  ⟨4079770,4328429⟩,
  ⟨4079634,4328300⟩,
  ⟨4079498,4328171⟩,
  ⟨4079362,4328042⟩,
  ⟨4079227,4327914⟩,
  ⟨4079091,4327785⟩
]

theorem screenA268900Block03392_03424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03392 screenA268900Boundary03424 screenA268900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3392 screenA268900Rows03392_03424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03424_03456 : List CellEndpoint := [
  ⟨4078955,4327656⟩,
  ⟨4078819,4327527⟩,
  ⟨4078683,4327399⟩,
  ⟨4078548,4327270⟩,
  ⟨4078412,4327142⟩,
  ⟨4078277,4327013⟩,
  ⟨4078141,4326885⟩,
  ⟨4078005,4326756⟩,
  ⟨4077870,4326628⟩,
  ⟨4077734,4326499⟩,
  ⟨4077599,4326371⟩,
  ⟨4077464,4326243⟩,
  ⟨4077328,4326114⟩,
  ⟨4077193,4325986⟩,
  ⟨4077058,4325858⟩,
  ⟨4076922,4325730⟩,
  ⟨4076787,4325601⟩,
  ⟨4076652,4325473⟩,
  ⟨4076517,4325345⟩,
  ⟨4076382,4325217⟩,
  ⟨4076247,4325089⟩,
  ⟨4076112,4324961⟩,
  ⟨4075977,4324833⟩,
  ⟨4075842,4324705⟩,
  ⟨4075707,4324577⟩,
  ⟨4075572,4324449⟩,
  ⟨4075437,4324322⟩,
  ⟨4075302,4324194⟩,
  ⟨4075167,4324066⟩,
  ⟨4075032,4323938⟩,
  ⟨4074898,4323811⟩,
  ⟨4074763,4323683⟩
]

theorem screenA268900Block03424_03456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03424 screenA268900Boundary03456 screenA268900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3424 screenA268900Rows03424_03456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03456_03488 : List CellEndpoint := [
  ⟨4074628,4323555⟩,
  ⟨4074494,4323428⟩,
  ⟨4074359,4323300⟩,
  ⟨4074225,4323173⟩,
  ⟨4074090,4323045⟩,
  ⟨4073956,4322918⟩,
  ⟨4073821,4322790⟩,
  ⟨4073687,4322663⟩,
  ⟨4073552,4322536⟩,
  ⟨4073418,4322408⟩,
  ⟨4073284,4322281⟩,
  ⟨4073149,4322154⟩,
  ⟨4073015,4322026⟩,
  ⟨4072881,4321899⟩,
  ⟨4072747,4321772⟩,
  ⟨4072613,4321645⟩,
  ⟨4072478,4321518⟩,
  ⟨4072344,4321391⟩,
  ⟨4072210,4321264⟩,
  ⟨4072076,4321137⟩,
  ⟨4071942,4321010⟩,
  ⟨4071808,4320883⟩,
  ⟨4071675,4320756⟩,
  ⟨4071541,4320629⟩,
  ⟨4071407,4320502⟩,
  ⟨4071273,4320376⟩,
  ⟨4071139,4320249⟩,
  ⟨4071006,4320122⟩,
  ⟨4070872,4319995⟩,
  ⟨4070738,4319869⟩,
  ⟨4070605,4319742⟩,
  ⟨4070471,4319615⟩
]

theorem screenA268900Block03456_03488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03456 screenA268900Boundary03488 screenA268900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3456 screenA268900Rows03456_03488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03488_03520 : List CellEndpoint := [
  ⟨4070337,4319489⟩,
  ⟨4070204,4319362⟩,
  ⟨4070070,4319236⟩,
  ⟨4069937,4319109⟩,
  ⟨4069804,4318983⟩,
  ⟨4069670,4318857⟩,
  ⟨4069537,4318730⟩,
  ⟨4069404,4318604⟩,
  ⟨4069270,4318478⟩,
  ⟨4069137,4318351⟩,
  ⟨4069004,4318225⟩,
  ⟨4068871,4318099⟩,
  ⟨4068738,4317973⟩,
  ⟨4068604,4317847⟩,
  ⟨4068471,4317720⟩,
  ⟨4068338,4317594⟩,
  ⟨4068205,4317468⟩,
  ⟨4068072,4317342⟩,
  ⟨4067939,4317216⟩,
  ⟨4067806,4317090⟩,
  ⟨4067674,4316964⟩,
  ⟨4067541,4316839⟩,
  ⟨4067408,4316713⟩,
  ⟨4067275,4316587⟩,
  ⟨4067142,4316461⟩,
  ⟨4067010,4316335⟩,
  ⟨4066877,4316210⟩,
  ⟨4066744,4316084⟩,
  ⟨4066612,4315958⟩,
  ⟨4066479,4315833⟩,
  ⟨4066347,4315707⟩,
  ⟨4066214,4315582⟩
]

theorem screenA268900Block03488_03520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03488 screenA268900Boundary03520 screenA268900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3488 screenA268900Rows03488_03520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03520_03552 : List CellEndpoint := [
  ⟨4066082,4315456⟩,
  ⟨4065949,4315331⟩,
  ⟨4065817,4315205⟩,
  ⟨4065685,4315080⟩,
  ⟨4065552,4314954⟩,
  ⟨4065420,4314829⟩,
  ⟨4065288,4314704⟩,
  ⟨4065155,4314578⟩,
  ⟨4065023,4314453⟩,
  ⟨4064891,4314328⟩,
  ⟨4064759,4314203⟩,
  ⟨4064627,4314077⟩,
  ⟨4064495,4313952⟩,
  ⟨4064363,4313827⟩,
  ⟨4064231,4313702⟩,
  ⟨4064099,4313577⟩,
  ⟨4063967,4313452⟩,
  ⟨4063835,4313327⟩,
  ⟨4063703,4313202⟩,
  ⟨4063571,4313077⟩,
  ⟨4063440,4312952⟩,
  ⟨4063308,4312828⟩,
  ⟨4063176,4312703⟩,
  ⟨4063044,4312578⟩,
  ⟨4062913,4312453⟩,
  ⟨4062781,4312329⟩,
  ⟨4062649,4312204⟩,
  ⟨4062518,4312079⟩,
  ⟨4062386,4311955⟩,
  ⟨4062255,4311830⟩,
  ⟨4062123,4311705⟩,
  ⟨4061992,4311581⟩
]

theorem screenA268900Block03520_03552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03520 screenA268900Boundary03552 screenA268900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3520 screenA268900Rows03520_03552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03552_03584 : List CellEndpoint := [
  ⟨4061861,4311456⟩,
  ⟨4061729,4311332⟩,
  ⟨4061598,4311207⟩,
  ⟨4061467,4311083⟩,
  ⟨4061335,4310959⟩,
  ⟨4061204,4310834⟩,
  ⟨4061073,4310710⟩,
  ⟨4060942,4310586⟩,
  ⟨4060811,4310462⟩,
  ⟨4060680,4310337⟩,
  ⟨4060548,4310213⟩,
  ⟨4060417,4310089⟩,
  ⟨4060286,4309965⟩,
  ⟨4060155,4309841⟩,
  ⟨4060025,4309717⟩,
  ⟨4059894,4309593⟩,
  ⟨4059763,4309469⟩,
  ⟨4059632,4309345⟩,
  ⟨4059501,4309221⟩,
  ⟨4059370,4309097⟩,
  ⟨4059240,4308973⟩,
  ⟨4059109,4308849⟩,
  ⟨4058978,4308725⟩,
  ⟨4058848,4308602⟩,
  ⟨4058717,4308478⟩,
  ⟨4058586,4308354⟩,
  ⟨4058456,4308231⟩,
  ⟨4058325,4308107⟩,
  ⟨4058195,4307983⟩,
  ⟨4058064,4307860⟩,
  ⟨4057934,4307736⟩,
  ⟨4057804,4307613⟩
]

theorem screenA268900Block03552_03584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03552 screenA268900Boundary03584 screenA268900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3552 screenA268900Rows03552_03584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03328_03392 : List CellEndpoint := screenA268900Rows03328_03360++screenA268900Rows03360_03392
theorem screenA268900Block03328_03392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03328 screenA268900Boundary03392 screenA268900Rows03328_03392 :=
  screenA268900Block03328_03360.append screenA268900Block03360_03392

def screenA268900Rows03392_03456 : List CellEndpoint := screenA268900Rows03392_03424++screenA268900Rows03424_03456
theorem screenA268900Block03392_03456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03392 screenA268900Boundary03456 screenA268900Rows03392_03456 :=
  screenA268900Block03392_03424.append screenA268900Block03424_03456

def screenA268900Rows03328_03456 : List CellEndpoint := screenA268900Rows03328_03392++screenA268900Rows03392_03456
theorem screenA268900Block03328_03456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03328 screenA268900Boundary03456 screenA268900Rows03328_03456 :=
  screenA268900Block03328_03392.append screenA268900Block03392_03456

def screenA268900Rows03456_03520 : List CellEndpoint := screenA268900Rows03456_03488++screenA268900Rows03488_03520
theorem screenA268900Block03456_03520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03456 screenA268900Boundary03520 screenA268900Rows03456_03520 :=
  screenA268900Block03456_03488.append screenA268900Block03488_03520

def screenA268900Rows03520_03584 : List CellEndpoint := screenA268900Rows03520_03552++screenA268900Rows03552_03584
theorem screenA268900Block03520_03584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03520 screenA268900Boundary03584 screenA268900Rows03520_03584 :=
  screenA268900Block03520_03552.append screenA268900Block03552_03584

def screenA268900Rows03456_03584 : List CellEndpoint := screenA268900Rows03456_03520++screenA268900Rows03520_03584
theorem screenA268900Block03456_03584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03456 screenA268900Boundary03584 screenA268900Rows03456_03584 :=
  screenA268900Block03456_03520.append screenA268900Block03520_03584

def screenA268900Rows03328_03584 : List CellEndpoint := screenA268900Rows03328_03456++screenA268900Rows03456_03584
theorem screenA268900Block03328_03584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03328 screenA268900Boundary03584 screenA268900Rows03328_03584 :=
  screenA268900Block03328_03456.append screenA268900Block03456_03584

end V8.RealModel.ScreenGrid
