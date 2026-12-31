import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows02048_02080 : List CellEndpoint := [
  ⟨4090528,4338710⟩,
  ⟨4090302,4338496⟩,
  ⟨4090076,4338281⟩,
  ⟨4089850,4338067⟩,
  ⟨4089624,4337852⟩,
  ⟨4089398,4337638⟩,
  ⟨4089172,4337424⟩,
  ⟨4088946,4337210⟩,
  ⟨4088721,4336996⟩,
  ⟨4088495,4336782⟩,
  ⟨4088270,4336568⟩,
  ⟨4088044,4336355⟩,
  ⟨4087819,4336141⟩,
  ⟨4087594,4335928⟩,
  ⟨4087369,4335714⟩,
  ⟨4087144,4335501⟩,
  ⟨4086919,4335288⟩,
  ⟨4086694,4335075⟩,
  ⟨4086470,4334862⟩,
  ⟨4086245,4334649⟩,
  ⟨4086021,4334436⟩,
  ⟨4085796,4334223⟩,
  ⟨4085572,4334011⟩,
  ⟨4085348,4333798⟩,
  ⟨4085124,4333586⟩,
  ⟨4084900,4333373⟩,
  ⟨4084676,4333161⟩,
  ⟨4084452,4332949⟩,
  ⟨4084229,4332737⟩,
  ⟨4084005,4332525⟩,
  ⟨4083782,4332313⟩,
  ⟨4083558,4332101⟩
]

theorem screenA106600Block02048_02080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary02080 screenA106600Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2048 screenA106600Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02080_02112 : List CellEndpoint := [
  ⟨4083335,4331890⟩,
  ⟨4083112,4331678⟩,
  ⟨4082889,4331466⟩,
  ⟨4082666,4331255⟩,
  ⟨4082443,4331044⟩,
  ⟨4082220,4330832⟩,
  ⟨4081997,4330621⟩,
  ⟨4081775,4330410⟩,
  ⟨4081552,4330199⟩,
  ⟨4081330,4329988⟩,
  ⟨4081107,4329778⟩,
  ⟨4080885,4329567⟩,
  ⟨4080663,4329356⟩,
  ⟨4080441,4329146⟩,
  ⟨4080219,4328935⟩,
  ⟨4079997,4328725⟩,
  ⟨4079775,4328515⟩,
  ⟨4079554,4328305⟩,
  ⟨4079332,4328095⟩,
  ⟨4079111,4327885⟩,
  ⟨4078889,4327675⟩,
  ⟨4078668,4327465⟩,
  ⟨4078447,4327255⟩,
  ⟨4078226,4327046⟩,
  ⟨4078005,4326836⟩,
  ⟨4077784,4326627⟩,
  ⟨4077563,4326417⟩,
  ⟨4077342,4326208⟩,
  ⟨4077122,4325999⟩,
  ⟨4076901,4325790⟩,
  ⟨4076681,4325581⟩,
  ⟨4076460,4325372⟩
]

theorem screenA106600Block02080_02112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02080 screenA106600Boundary02112 screenA106600Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2080 screenA106600Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02112_02144 : List CellEndpoint := [
  ⟨4076240,4325163⟩,
  ⟨4076020,4324955⟩,
  ⟨4075800,4324746⟩,
  ⟨4075580,4324537⟩,
  ⟨4075360,4324329⟩,
  ⟨4075140,4324121⟩,
  ⟨4074920,4323912⟩,
  ⟨4074701,4323704⟩,
  ⟨4074481,4323496⟩,
  ⟨4074262,4323288⟩,
  ⟨4074043,4323080⟩,
  ⟨4073823,4322873⟩,
  ⟨4073604,4322665⟩,
  ⟨4073385,4322457⟩,
  ⟨4073166,4322250⟩,
  ⟨4072947,4322042⟩,
  ⟨4072729,4321835⟩,
  ⟨4072510,4321628⟩,
  ⟨4072291,4321420⟩,
  ⟨4072073,4321213⟩,
  ⟨4071854,4321006⟩,
  ⟨4071636,4320799⟩,
  ⟨4071418,4320592⟩,
  ⟨4071200,4320386⟩,
  ⟨4070982,4320179⟩,
  ⟨4070764,4319972⟩,
  ⟨4070546,4319766⟩,
  ⟨4070328,4319560⟩,
  ⟨4070110,4319353⟩,
  ⟨4069893,4319147⟩,
  ⟨4069675,4318941⟩,
  ⟨4069458,4318735⟩
]

theorem screenA106600Block02112_02144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02112 screenA106600Boundary02144 screenA106600Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2112 screenA106600Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02144_02176 : List CellEndpoint := [
  ⟨4069241,4318529⟩,
  ⟨4069023,4318323⟩,
  ⟨4068806,4318117⟩,
  ⟨4068589,4317912⟩,
  ⟨4068372,4317706⟩,
  ⟨4068156,4317500⟩,
  ⟨4067939,4317295⟩,
  ⟨4067722,4317090⟩,
  ⟨4067506,4316884⟩,
  ⟨4067289,4316679⟩,
  ⟨4067073,4316474⟩,
  ⟨4066856,4316269⟩,
  ⟨4066640,4316064⟩,
  ⟨4066424,4315859⟩,
  ⟨4066208,4315655⟩,
  ⟨4065992,4315450⟩,
  ⟨4065776,4315245⟩,
  ⟨4065560,4315041⟩,
  ⟨4065345,4314836⟩,
  ⟨4065129,4314632⟩,
  ⟨4064914,4314428⟩,
  ⟨4064698,4314224⟩,
  ⟨4064483,4314020⟩,
  ⟨4064268,4313816⟩,
  ⟨4064052,4313612⟩,
  ⟨4063837,4313408⟩,
  ⟨4063622,4313204⟩,
  ⟨4063408,4313001⟩,
  ⟨4063193,4312797⟩,
  ⟨4062978,4312594⟩,
  ⟨4062763,4312390⟩,
  ⟨4062549,4312187⟩
]

theorem screenA106600Block02144_02176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02144 screenA106600Boundary02176 screenA106600Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2144 screenA106600Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02176_02208 : List CellEndpoint := [
  ⟨4062334,4311984⟩,
  ⟨4062120,4311781⟩,
  ⟨4061906,4311578⟩,
  ⟨4061692,4311375⟩,
  ⟨4061478,4311172⟩,
  ⟨4061264,4310969⟩,
  ⟨4061050,4310766⟩,
  ⟨4060836,4310564⟩,
  ⟨4060622,4310361⟩,
  ⟨4060408,4310159⟩,
  ⟨4060195,4309956⟩,
  ⟨4059981,4309754⟩,
  ⟨4059768,4309552⟩,
  ⟨4059555,4309350⟩,
  ⟨4059342,4309148⟩,
  ⟨4059128,4308946⟩,
  ⟨4058915,4308744⟩,
  ⟨4058702,4308542⟩,
  ⟨4058490,4308340⟩,
  ⟨4058277,4308139⟩,
  ⟨4058064,4307937⟩,
  ⟨4057852,4307736⟩,
  ⟨4057639,4307534⟩,
  ⟨4057427,4307333⟩,
  ⟨4057214,4307132⟩,
  ⟨4057002,4306931⟩,
  ⟨4056790,4306730⟩,
  ⟨4056578,4306529⟩,
  ⟨4056366,4306328⟩,
  ⟨4056154,4306127⟩,
  ⟨4055942,4305926⟩,
  ⟨4055730,4305726⟩
]

theorem screenA106600Block02176_02208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02176 screenA106600Boundary02208 screenA106600Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2176 screenA106600Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02208_02240 : List CellEndpoint := [
  ⟨4055519,4305525⟩,
  ⟨4055307,4305325⟩,
  ⟨4055096,4305124⟩,
  ⟨4054884,4304924⟩,
  ⟨4054673,4304724⟩,
  ⟨4054462,4304524⟩,
  ⟨4054250,4304324⟩,
  ⟨4054039,4304124⟩,
  ⟨4053828,4303924⟩,
  ⟨4053618,4303724⟩,
  ⟨4053407,4303524⟩,
  ⟨4053196,4303325⟩,
  ⟨4052985,4303125⟩,
  ⟨4052775,4302926⟩,
  ⟨4052564,4302726⟩,
  ⟨4052354,4302527⟩,
  ⟨4052144,4302328⟩,
  ⟨4051934,4302128⟩,
  ⟨4051723,4301929⟩,
  ⟨4051513,4301730⟩,
  ⟨4051303,4301531⟩,
  ⟨4051094,4301333⟩,
  ⟨4050884,4301134⟩,
  ⟨4050674,4300935⟩,
  ⟨4050464,4300737⟩,
  ⟨4050255,4300538⟩,
  ⟨4050046,4300340⟩,
  ⟨4049836,4300141⟩,
  ⟨4049627,4299943⟩,
  ⟨4049418,4299745⟩,
  ⟨4049209,4299547⟩,
  ⟨4049000,4299349⟩
]

theorem screenA106600Block02208_02240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02208 screenA106600Boundary02240 screenA106600Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2208 screenA106600Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02240_02272 : List CellEndpoint := [
  ⟨4048791,4299151⟩,
  ⟨4048582,4298953⟩,
  ⟨4048373,4298755⟩,
  ⟨4048164,4298557⟩,
  ⟨4047956,4298360⟩,
  ⟨4047747,4298162⟩,
  ⟨4047539,4297965⟩,
  ⟨4047330,4297767⟩,
  ⟨4047122,4297570⟩,
  ⟨4046914,4297373⟩,
  ⟨4046706,4297176⟩,
  ⟨4046498,4296979⟩,
  ⟨4046290,4296782⟩,
  ⟨4046082,4296585⟩,
  ⟨4045874,4296388⟩,
  ⟨4045666,4296191⟩,
  ⟨4045459,4295995⟩,
  ⟨4045251,4295798⟩,
  ⟨4045044,4295601⟩,
  ⟨4044836,4295405⟩,
  ⟨4044629,4295209⟩,
  ⟨4044422,4295012⟩,
  ⟨4044215,4294816⟩,
  ⟨4044008,4294620⟩,
  ⟨4043801,4294424⟩,
  ⟨4043594,4294228⟩,
  ⟨4043387,4294032⟩,
  ⟨4043180,4293836⟩,
  ⟨4042974,4293641⟩,
  ⟨4042767,4293445⟩,
  ⟨4042561,4293249⟩,
  ⟨4042354,4293054⟩
]

theorem screenA106600Block02240_02272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02240 screenA106600Boundary02272 screenA106600Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2240 screenA106600Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02272_02304 : List CellEndpoint := [
  ⟨4042148,4292858⟩,
  ⟨4041942,4292663⟩,
  ⟨4041736,4292468⟩,
  ⟨4041530,4292273⟩,
  ⟨4041324,4292078⟩,
  ⟨4041118,4291883⟩,
  ⟨4040912,4291688⟩,
  ⟨4040706,4291493⟩,
  ⟨4040501,4291298⟩,
  ⟨4040295,4291103⟩,
  ⟨4040089,4290909⟩,
  ⟨4039884,4290714⟩,
  ⟨4039679,4290520⟩,
  ⟨4039473,4290325⟩,
  ⟨4039268,4290131⟩,
  ⟨4039063,4289937⟩,
  ⟨4038858,4289742⟩,
  ⟨4038653,4289548⟩,
  ⟨4038448,4289354⟩,
  ⟨4038244,4289160⟩,
  ⟨4038039,4288966⟩,
  ⟨4037834,4288773⟩,
  ⟨4037630,4288579⟩,
  ⟨4037425,4288385⟩,
  ⟨4037221,4288192⟩,
  ⟨4037017,4287998⟩,
  ⟨4036812,4287805⟩,
  ⟨4036608,4287611⟩,
  ⟨4036404,4287418⟩,
  ⟨4036200,4287225⟩,
  ⟨4035996,4287032⟩,
  ⟨4035792,4286839⟩
]

theorem screenA106600Block02272_02304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02272 screenA106600Boundary02304 screenA106600Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2272 screenA106600Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02304_02336 : List CellEndpoint := [
  ⟨4035589,4286646⟩,
  ⟨4035385,4286453⟩,
  ⟨4035181,4286260⟩,
  ⟨4034978,4286067⟩,
  ⟨4034775,4285875⟩,
  ⟨4034571,4285682⟩,
  ⟨4034368,4285490⟩,
  ⟨4034165,4285297⟩,
  ⟨4033962,4285105⟩,
  ⟨4033759,4284913⟩,
  ⟨4033556,4284720⟩,
  ⟨4033353,4284528⟩,
  ⟨4033150,4284336⟩,
  ⟨4032947,4284144⟩,
  ⟨4032745,4283952⟩,
  ⟨4032542,4283761⟩,
  ⟨4032340,4283569⟩,
  ⟨4032137,4283377⟩,
  ⟨4031935,4283186⟩,
  ⟨4031733,4282994⟩,
  ⟨4031530,4282803⟩,
  ⟨4031328,4282611⟩,
  ⟨4031126,4282420⟩,
  ⟨4030924,4282229⟩,
  ⟨4030723,4282038⟩,
  ⟨4030521,4281846⟩,
  ⟨4030319,4281655⟩,
  ⟨4030117,4281464⟩,
  ⟨4029916,4281274⟩,
  ⟨4029714,4281083⟩,
  ⟨4029513,4280892⟩,
  ⟨4029312,4280701⟩
]

theorem screenA106600Block02304_02336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02304 screenA106600Boundary02336 screenA106600Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2304 screenA106600Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02336_02368 : List CellEndpoint := [
  ⟨4029110,4280511⟩,
  ⟨4028909,4280320⟩,
  ⟨4028708,4280130⟩,
  ⟨4028507,4279940⟩,
  ⟨4028306,4279749⟩,
  ⟨4028105,4279559⟩,
  ⟨4027905,4279369⟩,
  ⟨4027704,4279179⟩,
  ⟨4027503,4278989⟩,
  ⟨4027303,4278799⟩,
  ⟨4027102,4278609⟩,
  ⟨4026902,4278420⟩,
  ⟨4026701,4278230⟩,
  ⟨4026501,4278040⟩,
  ⟨4026301,4277851⟩,
  ⟨4026101,4277661⟩,
  ⟨4025901,4277472⟩,
  ⟨4025701,4277283⟩,
  ⟨4025501,4277093⟩,
  ⟨4025301,4276904⟩,
  ⟨4025102,4276715⟩,
  ⟨4024902,4276526⟩,
  ⟨4024702,4276337⟩,
  ⟨4024503,4276148⟩,
  ⟨4024303,4275959⟩,
  ⟨4024104,4275771⟩,
  ⟨4023905,4275582⟩,
  ⟨4023706,4275393⟩,
  ⟨4023507,4275205⟩,
  ⟨4023308,4275016⟩,
  ⟨4023109,4274828⟩,
  ⟨4022910,4274640⟩
]

theorem screenA106600Block02336_02368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02336 screenA106600Boundary02368 screenA106600Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2336 screenA106600Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02368_02400 : List CellEndpoint := [
  ⟨4022711,4274452⟩,
  ⟨4022512,4274263⟩,
  ⟨4022314,4274075⟩,
  ⟨4022115,4273887⟩,
  ⟨4021916,4273699⟩,
  ⟨4021718,4273512⟩,
  ⟨4021520,4273324⟩,
  ⟨4021321,4273136⟩,
  ⟨4021123,4272948⟩,
  ⟨4020925,4272761⟩,
  ⟨4020727,4272573⟩,
  ⟨4020529,4272386⟩,
  ⟨4020331,4272198⟩,
  ⟨4020133,4272011⟩,
  ⟨4019935,4271824⟩,
  ⟨4019738,4271637⟩,
  ⟨4019540,4271450⟩,
  ⟨4019343,4271263⟩,
  ⟨4019145,4271076⟩,
  ⟨4018948,4270889⟩,
  ⟨4018750,4270702⟩,
  ⟨4018553,4270515⟩,
  ⟨4018356,4270329⟩,
  ⟨4018159,4270142⟩,
  ⟨4017962,4269955⟩,
  ⟨4017765,4269769⟩,
  ⟨4017568,4269583⟩,
  ⟨4017371,4269396⟩,
  ⟨4017174,4269210⟩,
  ⟨4016978,4269024⟩,
  ⟨4016781,4268838⟩,
  ⟨4016585,4268652⟩
]

theorem screenA106600Block02368_02400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02368 screenA106600Boundary02400 screenA106600Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2368 screenA106600Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02400_02432 : List CellEndpoint := [
  ⟨4016388,4268466⟩,
  ⟨4016192,4268280⟩,
  ⟨4015996,4268094⟩,
  ⟨4015799,4267908⟩,
  ⟨4015603,4267723⟩,
  ⟨4015407,4267537⟩,
  ⟨4015211,4267352⟩,
  ⟨4015015,4267166⟩,
  ⟨4014819,4266981⟩,
  ⟨4014624,4266795⟩,
  ⟨4014428,4266610⟩,
  ⟨4014232,4266425⟩,
  ⟨4014037,4266240⟩,
  ⟨4013841,4266055⟩,
  ⟨4013646,4265870⟩,
  ⟨4013450,4265685⟩,
  ⟨4013255,4265500⟩,
  ⟨4013060,4265315⟩,
  ⟨4012865,4265131⟩,
  ⟨4012670,4264946⟩,
  ⟨4012475,4264761⟩,
  ⟨4012280,4264577⟩,
  ⟨4012085,4264392⟩,
  ⟨4011890,4264208⟩,
  ⟨4011696,4264024⟩,
  ⟨4011501,4263840⟩,
  ⟨4011306,4263655⟩,
  ⟨4011112,4263471⟩,
  ⟨4010917,4263287⟩,
  ⟨4010723,4263103⟩,
  ⟨4010529,4262919⟩,
  ⟨4010335,4262736⟩
]

theorem screenA106600Block02400_02432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02400 screenA106600Boundary02432 screenA106600Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2400 screenA106600Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02432_02464 : List CellEndpoint := [
  ⟨4010141,4262552⟩,
  ⟨4009946,4262368⟩,
  ⟨4009752,4262185⟩,
  ⟨4009559,4262001⟩,
  ⟨4009365,4261818⟩,
  ⟨4009171,4261634⟩,
  ⟨4008977,4261451⟩,
  ⟨4008784,4261268⟩,
  ⟨4008590,4261084⟩,
  ⟨4008397,4260901⟩,
  ⟨4008203,4260718⟩,
  ⟨4008010,4260535⟩,
  ⟨4007817,4260352⟩,
  ⟨4007623,4260169⟩,
  ⟨4007430,4259987⟩,
  ⟨4007237,4259804⟩,
  ⟨4007044,4259621⟩,
  ⟨4006851,4259439⟩,
  ⟨4006658,4259256⟩,
  ⟨4006466,4259074⟩,
  ⟨4006273,4258891⟩,
  ⟨4006080,4258709⟩,
  ⟨4005888,4258527⟩,
  ⟨4005695,4258345⟩,
  ⟨4005503,4258162⟩,
  ⟨4005310,4257980⟩,
  ⟨4005118,4257798⟩,
  ⟨4004926,4257617⟩,
  ⟨4004734,4257435⟩,
  ⟨4004542,4257253⟩,
  ⟨4004350,4257071⟩,
  ⟨4004158,4256890⟩
]

theorem screenA106600Block02432_02464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02432 screenA106600Boundary02464 screenA106600Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2432 screenA106600Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02464_02496 : List CellEndpoint := [
  ⟨4003966,4256708⟩,
  ⟨4003774,4256526⟩,
  ⟨4003582,4256345⟩,
  ⟨4003391,4256164⟩,
  ⟨4003199,4255982⟩,
  ⟨4003007,4255801⟩,
  ⟨4002816,4255620⟩,
  ⟨4002625,4255439⟩,
  ⟨4002433,4255258⟩,
  ⟨4002242,4255077⟩,
  ⟨4002051,4254896⟩,
  ⟨4001860,4254715⟩,
  ⟨4001669,4254534⟩,
  ⟨4001478,4254353⟩,
  ⟨4001287,4254173⟩,
  ⟨4001096,4253992⟩,
  ⟨4000905,4253812⟩,
  ⟨4000715,4253631⟩,
  ⟨4000524,4253451⟩,
  ⟨4000333,4253270⟩,
  ⟨4000143,4253090⟩,
  ⟨3999952,4252910⟩,
  ⟨3999762,4252730⟩,
  ⟨3999572,4252550⟩,
  ⟨3999382,4252370⟩,
  ⟨3999191,4252190⟩,
  ⟨3999001,4252010⟩,
  ⟨3998811,4251830⟩,
  ⟨3998621,4251650⟩,
  ⟨3998431,4251471⟩,
  ⟨3998242,4251291⟩,
  ⟨3998052,4251112⟩
]

theorem screenA106600Block02464_02496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02464 screenA106600Boundary02496 screenA106600Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2464 screenA106600Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02496_02528 : List CellEndpoint := [
  ⟨3997862,4250932⟩,
  ⟨3997673,4250753⟩,
  ⟨3997483,4250573⟩,
  ⟨3997294,4250394⟩,
  ⟨3997104,4250215⟩,
  ⟨3996915,4250036⟩,
  ⟨3996726,4249857⟩,
  ⟨3996536,4249678⟩,
  ⟨3996347,4249499⟩,
  ⟨3996158,4249320⟩,
  ⟨3995969,4249141⟩,
  ⟨3995780,4248962⟩,
  ⟨3995591,4248784⟩,
  ⟨3995403,4248605⟩,
  ⟨3995214,4248426⟩,
  ⟨3995025,4248248⟩,
  ⟨3994837,4248069⟩,
  ⟨3994648,4247891⟩,
  ⟨3994460,4247713⟩,
  ⟨3994271,4247534⟩,
  ⟨3994083,4247356⟩,
  ⟨3993895,4247178⟩,
  ⟨3993706,4247000⟩,
  ⟨3993518,4246822⟩,
  ⟨3993330,4246644⟩,
  ⟨3993142,4246466⟩,
  ⟨3992954,4246288⟩,
  ⟨3992766,4246111⟩,
  ⟨3992579,4245933⟩,
  ⟨3992391,4245755⟩,
  ⟨3992203,4245578⟩,
  ⟨3992016,4245400⟩
]

theorem screenA106600Block02496_02528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02496 screenA106600Boundary02528 screenA106600Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2496 screenA106600Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02528_02560 : List CellEndpoint := [
  ⟨3991828,4245223⟩,
  ⟨3991641,4245046⟩,
  ⟨3991453,4244868⟩,
  ⟨3991266,4244691⟩,
  ⟨3991079,4244514⟩,
  ⟨3990891,4244337⟩,
  ⟨3990704,4244160⟩,
  ⟨3990517,4243983⟩,
  ⟨3990330,4243806⟩,
  ⟨3990143,4243629⟩,
  ⟨3989956,4243452⟩,
  ⟨3989770,4243276⟩,
  ⟨3989583,4243099⟩,
  ⟨3989396,4242922⟩,
  ⟨3989210,4242746⟩,
  ⟨3989023,4242569⟩,
  ⟨3988837,4242393⟩,
  ⟨3988650,4242216⟩,
  ⟨3988464,4242040⟩,
  ⟨3988278,4241864⟩,
  ⟨3988091,4241688⟩,
  ⟨3987905,4241512⟩,
  ⟨3987719,4241336⟩,
  ⟨3987533,4241160⟩,
  ⟨3987347,4240984⟩,
  ⟨3987161,4240808⟩,
  ⟨3986975,4240632⟩,
  ⟨3986790,4240456⟩,
  ⟨3986604,4240281⟩,
  ⟨3986418,4240105⟩,
  ⟨3986233,4239930⟩,
  ⟨3986047,4239754⟩
]

theorem screenA106600Block02528_02560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02528 screenA106600Boundary02560 screenA106600Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2528 screenA106600Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02048_02112 : List CellEndpoint := screenA106600Rows02048_02080++screenA106600Rows02080_02112
theorem screenA106600Block02048_02112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary02112 screenA106600Rows02048_02112 :=
  screenA106600Block02048_02080.append screenA106600Block02080_02112

def screenA106600Rows02112_02176 : List CellEndpoint := screenA106600Rows02112_02144++screenA106600Rows02144_02176
theorem screenA106600Block02112_02176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02112 screenA106600Boundary02176 screenA106600Rows02112_02176 :=
  screenA106600Block02112_02144.append screenA106600Block02144_02176

def screenA106600Rows02048_02176 : List CellEndpoint := screenA106600Rows02048_02112++screenA106600Rows02112_02176
theorem screenA106600Block02048_02176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary02176 screenA106600Rows02048_02176 :=
  screenA106600Block02048_02112.append screenA106600Block02112_02176

def screenA106600Rows02176_02240 : List CellEndpoint := screenA106600Rows02176_02208++screenA106600Rows02208_02240
theorem screenA106600Block02176_02240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02176 screenA106600Boundary02240 screenA106600Rows02176_02240 :=
  screenA106600Block02176_02208.append screenA106600Block02208_02240

def screenA106600Rows02240_02304 : List CellEndpoint := screenA106600Rows02240_02272++screenA106600Rows02272_02304
theorem screenA106600Block02240_02304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02240 screenA106600Boundary02304 screenA106600Rows02240_02304 :=
  screenA106600Block02240_02272.append screenA106600Block02272_02304

def screenA106600Rows02176_02304 : List CellEndpoint := screenA106600Rows02176_02240++screenA106600Rows02240_02304
theorem screenA106600Block02176_02304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02176 screenA106600Boundary02304 screenA106600Rows02176_02304 :=
  screenA106600Block02176_02240.append screenA106600Block02240_02304

def screenA106600Rows02048_02304 : List CellEndpoint := screenA106600Rows02048_02176++screenA106600Rows02176_02304
theorem screenA106600Block02048_02304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary02304 screenA106600Rows02048_02304 :=
  screenA106600Block02048_02176.append screenA106600Block02176_02304

def screenA106600Rows02304_02368 : List CellEndpoint := screenA106600Rows02304_02336++screenA106600Rows02336_02368
theorem screenA106600Block02304_02368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02304 screenA106600Boundary02368 screenA106600Rows02304_02368 :=
  screenA106600Block02304_02336.append screenA106600Block02336_02368

def screenA106600Rows02368_02432 : List CellEndpoint := screenA106600Rows02368_02400++screenA106600Rows02400_02432
theorem screenA106600Block02368_02432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02368 screenA106600Boundary02432 screenA106600Rows02368_02432 :=
  screenA106600Block02368_02400.append screenA106600Block02400_02432

def screenA106600Rows02304_02432 : List CellEndpoint := screenA106600Rows02304_02368++screenA106600Rows02368_02432
theorem screenA106600Block02304_02432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02304 screenA106600Boundary02432 screenA106600Rows02304_02432 :=
  screenA106600Block02304_02368.append screenA106600Block02368_02432

def screenA106600Rows02432_02496 : List CellEndpoint := screenA106600Rows02432_02464++screenA106600Rows02464_02496
theorem screenA106600Block02432_02496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02432 screenA106600Boundary02496 screenA106600Rows02432_02496 :=
  screenA106600Block02432_02464.append screenA106600Block02464_02496

def screenA106600Rows02496_02560 : List CellEndpoint := screenA106600Rows02496_02528++screenA106600Rows02528_02560
theorem screenA106600Block02496_02560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02496 screenA106600Boundary02560 screenA106600Rows02496_02560 :=
  screenA106600Block02496_02528.append screenA106600Block02528_02560

def screenA106600Rows02432_02560 : List CellEndpoint := screenA106600Rows02432_02496++screenA106600Rows02496_02560
theorem screenA106600Block02432_02560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02432 screenA106600Boundary02560 screenA106600Rows02432_02560 :=
  screenA106600Block02432_02496.append screenA106600Block02496_02560

def screenA106600Rows02304_02560 : List CellEndpoint := screenA106600Rows02304_02432++screenA106600Rows02432_02560
theorem screenA106600Block02304_02560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02304 screenA106600Boundary02560 screenA106600Rows02304_02560 :=
  screenA106600Block02304_02432.append screenA106600Block02432_02560

def screenA106600Rows02048_02560 : List CellEndpoint := screenA106600Rows02048_02304++screenA106600Rows02304_02560
theorem screenA106600Block02048_02560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary02560 screenA106600Rows02048_02560 :=
  screenA106600Block02048_02304.append screenA106600Block02304_02560

end V8.RealModel.ScreenGrid
