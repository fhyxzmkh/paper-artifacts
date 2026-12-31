import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows03072_03104 : List CellEndpoint := [
  ⟨4073309,4322321⟩,
  ⟨4073157,4322178⟩,
  ⟨4073006,4322034⟩,
  ⟨4072855,4321891⟩,
  ⟨4072703,4321747⟩,
  ⟨4072552,4321604⟩,
  ⟨4072401,4321460⟩,
  ⟨4072249,4321317⟩,
  ⟨4072098,4321174⟩,
  ⟨4071947,4321031⟩,
  ⟨4071796,4320887⟩,
  ⟨4071645,4320744⟩,
  ⟨4071494,4320601⟩,
  ⟨4071343,4320458⟩,
  ⟨4071192,4320315⟩,
  ⟨4071041,4320172⟩,
  ⟨4070890,4320029⟩,
  ⟨4070740,4319886⟩,
  ⟨4070589,4319743⟩,
  ⟨4070438,4319600⟩,
  ⟨4070287,4319458⟩,
  ⟨4070137,4319315⟩,
  ⟨4069986,4319172⟩,
  ⟨4069836,4319030⟩,
  ⟨4069685,4318887⟩,
  ⟨4069535,4318744⟩,
  ⟨4069384,4318602⟩,
  ⟨4069234,4318459⟩,
  ⟨4069084,4318317⟩,
  ⟨4068934,4318175⟩,
  ⟨4068783,4318032⟩,
  ⟨4068633,4317890⟩
]

theorem screenA213700Block03072_03104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary03104 screenA213700Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3072 screenA213700Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03104_03136 : List CellEndpoint := [
  ⟨4068483,4317748⟩,
  ⟨4068333,4317605⟩,
  ⟨4068183,4317463⟩,
  ⟨4068033,4317321⟩,
  ⟨4067883,4317179⟩,
  ⟨4067733,4317037⟩,
  ⟨4067583,4316895⟩,
  ⟨4067433,4316753⟩,
  ⟨4067283,4316611⟩,
  ⟨4067134,4316469⟩,
  ⟨4066984,4316327⟩,
  ⟨4066834,4316185⟩,
  ⟨4066685,4316044⟩,
  ⟨4066535,4315902⟩,
  ⟨4066386,4315760⟩,
  ⟨4066236,4315618⟩,
  ⟨4066087,4315477⟩,
  ⟨4065937,4315335⟩,
  ⟨4065788,4315194⟩,
  ⟨4065639,4315052⟩,
  ⟨4065489,4314911⟩,
  ⟨4065340,4314769⟩,
  ⟨4065191,4314628⟩,
  ⟨4065042,4314487⟩,
  ⟨4064893,4314345⟩,
  ⟨4064744,4314204⟩,
  ⟨4064595,4314063⟩,
  ⟨4064446,4313922⟩,
  ⟨4064297,4313781⟩,
  ⟨4064148,4313640⟩,
  ⟨4063999,4313499⟩,
  ⟨4063850,4313358⟩
]

theorem screenA213700Block03104_03136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03104 screenA213700Boundary03136 screenA213700Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3104 screenA213700Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03136_03168 : List CellEndpoint := [
  ⟨4063701,4313217⟩,
  ⟨4063553,4313076⟩,
  ⟨4063404,4312935⟩,
  ⟨4063255,4312794⟩,
  ⟨4063107,4312653⟩,
  ⟨4062958,4312512⟩,
  ⟨4062810,4312372⟩,
  ⟨4062661,4312231⟩,
  ⟨4062513,4312090⟩,
  ⟨4062364,4311950⟩,
  ⟨4062216,4311809⟩,
  ⟨4062068,4311669⟩,
  ⟨4061920,4311528⟩,
  ⟨4061771,4311388⟩,
  ⟨4061623,4311247⟩,
  ⟨4061475,4311107⟩,
  ⟨4061327,4310967⟩,
  ⟨4061179,4310826⟩,
  ⟨4061031,4310686⟩,
  ⟨4060883,4310546⟩,
  ⟨4060735,4310406⟩,
  ⟨4060587,4310266⟩,
  ⟨4060439,4310126⟩,
  ⟨4060292,4309986⟩,
  ⟨4060144,4309846⟩,
  ⟨4059996,4309706⟩,
  ⟨4059848,4309566⟩,
  ⟨4059701,4309426⟩,
  ⟨4059553,4309286⟩,
  ⟨4059406,4309146⟩,
  ⟨4059258,4309007⟩,
  ⟨4059111,4308867⟩
]

theorem screenA213700Block03136_03168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03136 screenA213700Boundary03168 screenA213700Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3136 screenA213700Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03168_03200 : List CellEndpoint := [
  ⟨4058963,4308727⟩,
  ⟨4058816,4308588⟩,
  ⟨4058669,4308448⟩,
  ⟨4058521,4308308⟩,
  ⟨4058374,4308169⟩,
  ⟨4058227,4308029⟩,
  ⟨4058080,4307890⟩,
  ⟨4057933,4307751⟩,
  ⟨4057786,4307611⟩,
  ⟨4057638,4307472⟩,
  ⟨4057491,4307333⟩,
  ⟨4057345,4307194⟩,
  ⟨4057198,4307054⟩,
  ⟨4057051,4306915⟩,
  ⟨4056904,4306776⟩,
  ⟨4056757,4306637⟩,
  ⟨4056610,4306498⟩,
  ⟨4056464,4306359⟩,
  ⟨4056317,4306220⟩,
  ⟨4056170,4306081⟩,
  ⟨4056024,4305942⟩,
  ⟨4055877,4305803⟩,
  ⟨4055731,4305665⟩,
  ⟨4055584,4305526⟩,
  ⟨4055438,4305387⟩,
  ⟨4055291,4305248⟩,
  ⟨4055145,4305110⟩,
  ⟨4054999,4304971⟩,
  ⟨4054853,4304833⟩,
  ⟨4054706,4304694⟩,
  ⟨4054560,4304556⟩,
  ⟨4054414,4304417⟩
]

theorem screenA213700Block03168_03200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03168 screenA213700Boundary03200 screenA213700Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3168 screenA213700Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03200_03232 : List CellEndpoint := [
  ⟨4054268,4304279⟩,
  ⟨4054122,4304140⟩,
  ⟨4053976,4304002⟩,
  ⟨4053830,4303864⟩,
  ⟨4053684,4303726⟩,
  ⟨4053538,4303587⟩,
  ⟨4053392,4303449⟩,
  ⟨4053246,4303311⟩,
  ⟨4053101,4303173⟩,
  ⟨4052955,4303035⟩,
  ⟨4052809,4302897⟩,
  ⟨4052664,4302759⟩,
  ⟨4052518,4302621⟩,
  ⟨4052372,4302483⟩,
  ⟨4052227,4302345⟩,
  ⟨4052081,4302207⟩,
  ⟨4051936,4302070⟩,
  ⟨4051791,4301932⟩,
  ⟨4051645,4301794⟩,
  ⟨4051500,4301657⟩,
  ⟨4051355,4301519⟩,
  ⟨4051209,4301381⟩,
  ⟨4051064,4301244⟩,
  ⟨4050919,4301106⟩,
  ⟨4050774,4300969⟩,
  ⟨4050629,4300831⟩,
  ⟨4050484,4300694⟩,
  ⟨4050339,4300557⟩,
  ⟨4050194,4300419⟩,
  ⟨4050049,4300282⟩,
  ⟨4049904,4300145⟩,
  ⟨4049759,4300008⟩
]

theorem screenA213700Block03200_03232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03200 screenA213700Boundary03232 screenA213700Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3200 screenA213700Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03232_03264 : List CellEndpoint := [
  ⟨4049614,4299870⟩,
  ⟨4049470,4299733⟩,
  ⟨4049325,4299596⟩,
  ⟨4049180,4299459⟩,
  ⟨4049036,4299322⟩,
  ⟨4048891,4299185⟩,
  ⟨4048746,4299048⟩,
  ⟨4048602,4298911⟩,
  ⟨4048457,4298775⟩,
  ⟨4048313,4298638⟩,
  ⟨4048169,4298501⟩,
  ⟨4048024,4298364⟩,
  ⟨4047880,4298228⟩,
  ⟨4047736,4298091⟩,
  ⟨4047591,4297954⟩,
  ⟨4047447,4297818⟩,
  ⟨4047303,4297681⟩,
  ⟨4047159,4297545⟩,
  ⟨4047015,4297408⟩,
  ⟨4046871,4297272⟩,
  ⟨4046727,4297135⟩,
  ⟨4046583,4296999⟩,
  ⟨4046439,4296863⟩,
  ⟨4046295,4296726⟩,
  ⟨4046151,4296590⟩,
  ⟨4046007,4296454⟩,
  ⟨4045864,4296318⟩,
  ⟨4045720,4296182⟩,
  ⟨4045576,4296046⟩,
  ⟨4045433,4295909⟩,
  ⟨4045289,4295773⟩,
  ⟨4045145,4295637⟩
]

theorem screenA213700Block03232_03264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03232 screenA213700Boundary03264 screenA213700Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3232 screenA213700Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03264_03296 : List CellEndpoint := [
  ⟨4045002,4295502⟩,
  ⟨4044858,4295366⟩,
  ⟨4044715,4295230⟩,
  ⟨4044572,4295094⟩,
  ⟨4044428,4294958⟩,
  ⟨4044285,4294822⟩,
  ⟨4044142,4294687⟩,
  ⟨4043998,4294551⟩,
  ⟨4043855,4294415⟩,
  ⟨4043712,4294280⟩,
  ⟨4043569,4294144⟩,
  ⟨4043426,4294009⟩,
  ⟨4043283,4293873⟩,
  ⟨4043140,4293738⟩,
  ⟨4042997,4293602⟩,
  ⟨4042854,4293467⟩,
  ⟨4042711,4293332⟩,
  ⟨4042568,4293196⟩,
  ⟨4042425,4293061⟩,
  ⟨4042282,4292926⟩,
  ⟨4042140,4292791⟩,
  ⟨4041997,4292655⟩,
  ⟨4041854,4292520⟩,
  ⟨4041712,4292385⟩,
  ⟨4041569,4292250⟩,
  ⟨4041426,4292115⟩,
  ⟨4041284,4291980⟩,
  ⟨4041141,4291845⟩,
  ⟨4040999,4291710⟩,
  ⟨4040857,4291576⟩,
  ⟨4040714,4291441⟩,
  ⟨4040572,4291306⟩
]

theorem screenA213700Block03264_03296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03264 screenA213700Boundary03296 screenA213700Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3264 screenA213700Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03296_03328 : List CellEndpoint := [
  ⟨4040430,4291171⟩,
  ⟨4040287,4291037⟩,
  ⟨4040145,4290902⟩,
  ⟨4040003,4290767⟩,
  ⟨4039861,4290633⟩,
  ⟨4039719,4290498⟩,
  ⟨4039577,4290364⟩,
  ⟨4039435,4290229⟩,
  ⟨4039293,4290095⟩,
  ⟨4039151,4289960⟩,
  ⟨4039009,4289826⟩,
  ⟨4038867,4289691⟩,
  ⟨4038725,4289557⟩,
  ⟨4038584,4289423⟩,
  ⟨4038442,4289289⟩,
  ⟨4038300,4289154⟩,
  ⟨4038158,4289020⟩,
  ⟨4038017,4288886⟩,
  ⟨4037875,4288752⟩,
  ⟨4037734,4288618⟩,
  ⟨4037592,4288484⟩,
  ⟨4037451,4288350⟩,
  ⟨4037309,4288216⟩,
  ⟨4037168,4288082⟩,
  ⟨4037027,4287948⟩,
  ⟨4036885,4287815⟩,
  ⟨4036744,4287681⟩,
  ⟨4036603,4287547⟩,
  ⟨4036461,4287413⟩,
  ⟨4036320,4287280⟩,
  ⟨4036179,4287146⟩,
  ⟨4036038,4287012⟩
]

theorem screenA213700Block03296_03328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03296 screenA213700Boundary03328 screenA213700Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3296 screenA213700Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03328_03360 : List CellEndpoint := [
  ⟨4035897,4286879⟩,
  ⟨4035756,4286745⟩,
  ⟨4035615,4286612⟩,
  ⟨4035474,4286478⟩,
  ⟨4035333,4286345⟩,
  ⟨4035192,4286211⟩,
  ⟨4035051,4286078⟩,
  ⟨4034911,4285945⟩,
  ⟨4034770,4285812⟩,
  ⟨4034629,4285678⟩,
  ⟨4034489,4285545⟩,
  ⟨4034348,4285412⟩,
  ⟨4034207,4285279⟩,
  ⟨4034067,4285146⟩,
  ⟨4033926,4285013⟩,
  ⟨4033786,4284880⟩,
  ⟨4033645,4284747⟩,
  ⟨4033505,4284614⟩,
  ⟨4033365,4284481⟩,
  ⟨4033224,4284348⟩,
  ⟨4033084,4284215⟩,
  ⟨4032944,4284082⟩,
  ⟨4032803,4283949⟩,
  ⟨4032663,4283817⟩,
  ⟨4032523,4283684⟩,
  ⟨4032383,4283551⟩,
  ⟨4032243,4283419⟩,
  ⟨4032103,4283286⟩,
  ⟨4031963,4283153⟩,
  ⟨4031823,4283021⟩,
  ⟨4031683,4282888⟩,
  ⟨4031543,4282756⟩
]

theorem screenA213700Block03328_03360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03328 screenA213700Boundary03360 screenA213700Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3328 screenA213700Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03360_03392 : List CellEndpoint := [
  ⟨4031403,4282624⟩,
  ⟨4031263,4282491⟩,
  ⟨4031124,4282359⟩,
  ⟨4030984,4282227⟩,
  ⟨4030844,4282094⟩,
  ⟨4030704,4281962⟩,
  ⟨4030565,4281830⟩,
  ⟨4030425,4281698⟩,
  ⟨4030286,4281566⟩,
  ⟨4030146,4281433⟩,
  ⟨4030007,4281301⟩,
  ⟨4029867,4281169⟩,
  ⟨4029728,4281037⟩,
  ⟨4029588,4280905⟩,
  ⟨4029449,4280773⟩,
  ⟨4029310,4280642⟩,
  ⟨4029171,4280510⟩,
  ⟨4029031,4280378⟩,
  ⟨4028892,4280246⟩,
  ⟨4028753,4280114⟩,
  ⟨4028614,4279983⟩,
  ⟨4028475,4279851⟩,
  ⟨4028336,4279719⟩,
  ⟨4028197,4279588⟩,
  ⟨4028058,4279456⟩,
  ⟨4027919,4279325⟩,
  ⟨4027780,4279193⟩,
  ⟨4027641,4279062⟩,
  ⟨4027502,4278930⟩,
  ⟨4027364,4278799⟩,
  ⟨4027225,4278668⟩,
  ⟨4027086,4278536⟩
]

theorem screenA213700Block03360_03392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03360 screenA213700Boundary03392 screenA213700Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3360 screenA213700Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03392_03424 : List CellEndpoint := [
  ⟨4026947,4278405⟩,
  ⟨4026809,4278274⟩,
  ⟨4026670,4278142⟩,
  ⟨4026532,4278011⟩,
  ⟨4026393,4277880⟩,
  ⟨4026255,4277749⟩,
  ⟨4026116,4277618⟩,
  ⟨4025978,4277487⟩,
  ⟨4025839,4277356⟩,
  ⟨4025701,4277225⟩,
  ⟨4025563,4277094⟩,
  ⟨4025424,4276963⟩,
  ⟨4025286,4276832⟩,
  ⟨4025148,4276701⟩,
  ⟨4025010,4276571⟩,
  ⟨4024872,4276440⟩,
  ⟨4024734,4276309⟩,
  ⟨4024596,4276178⟩,
  ⟨4024458,4276048⟩,
  ⟨4024320,4275917⟩,
  ⟨4024182,4275786⟩,
  ⟨4024044,4275656⟩,
  ⟨4023906,4275525⟩,
  ⟨4023768,4275395⟩,
  ⟨4023630,4275264⟩,
  ⟨4023492,4275134⟩,
  ⟨4023355,4275004⟩,
  ⟨4023217,4274873⟩,
  ⟨4023079,4274743⟩,
  ⟨4022942,4274613⟩,
  ⟨4022804,4274482⟩,
  ⟨4022667,4274352⟩
]

theorem screenA213700Block03392_03424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03392 screenA213700Boundary03424 screenA213700Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3392 screenA213700Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03424_03456 : List CellEndpoint := [
  ⟨4022529,4274222⟩,
  ⟨4022392,4274092⟩,
  ⟨4022254,4273962⟩,
  ⟨4022117,4273832⟩,
  ⟨4021979,4273702⟩,
  ⟨4021842,4273572⟩,
  ⟨4021705,4273442⟩,
  ⟨4021568,4273312⟩,
  ⟨4021430,4273182⟩,
  ⟨4021293,4273052⟩,
  ⟨4021156,4272922⟩,
  ⟨4021019,4272792⟩,
  ⟨4020882,4272663⟩,
  ⟨4020745,4272533⟩,
  ⟨4020608,4272403⟩,
  ⟨4020471,4272274⟩,
  ⟨4020334,4272144⟩,
  ⟨4020197,4272014⟩,
  ⟨4020060,4271885⟩,
  ⟨4019923,4271755⟩,
  ⟨4019786,4271626⟩,
  ⟨4019650,4271496⟩,
  ⟨4019513,4271367⟩,
  ⟨4019376,4271237⟩,
  ⟨4019240,4271108⟩,
  ⟨4019103,4270979⟩,
  ⟨4018966,4270850⟩,
  ⟨4018830,4270720⟩,
  ⟨4018693,4270591⟩,
  ⟨4018557,4270462⟩,
  ⟨4018420,4270333⟩,
  ⟨4018284,4270204⟩
]

theorem screenA213700Block03424_03456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03424 screenA213700Boundary03456 screenA213700Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3424 screenA213700Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03456_03488 : List CellEndpoint := [
  ⟨4018148,4270074⟩,
  ⟨4018011,4269945⟩,
  ⟨4017875,4269816⟩,
  ⟨4017739,4269687⟩,
  ⟨4017602,4269558⟩,
  ⟨4017466,4269430⟩,
  ⟨4017330,4269301⟩,
  ⟨4017194,4269172⟩,
  ⟨4017058,4269043⟩,
  ⟨4016922,4268914⟩,
  ⟨4016786,4268786⟩,
  ⟨4016650,4268657⟩,
  ⟨4016514,4268528⟩,
  ⟨4016378,4268399⟩,
  ⟨4016242,4268271⟩,
  ⟨4016106,4268142⟩,
  ⟨4015970,4268014⟩,
  ⟨4015835,4267885⟩,
  ⟨4015699,4267757⟩,
  ⟨4015563,4267628⟩,
  ⟨4015428,4267500⟩,
  ⟨4015292,4267371⟩,
  ⟨4015156,4267243⟩,
  ⟨4015021,4267115⟩,
  ⟨4014885,4266987⟩,
  ⟨4014750,4266858⟩,
  ⟨4014614,4266730⟩,
  ⟨4014479,4266602⟩,
  ⟨4014343,4266474⟩,
  ⟨4014208,4266346⟩,
  ⟨4014073,4266218⟩,
  ⟨4013937,4266090⟩
]

theorem screenA213700Block03456_03488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03456 screenA213700Boundary03488 screenA213700Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3456 screenA213700Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03488_03520 : List CellEndpoint := [
  ⟨4013802,4265962⟩,
  ⟨4013667,4265834⟩,
  ⟨4013532,4265706⟩,
  ⟨4013397,4265578⟩,
  ⟨4013261,4265450⟩,
  ⟨4013126,4265322⟩,
  ⟨4012991,4265194⟩,
  ⟨4012856,4265066⟩,
  ⟨4012721,4264939⟩,
  ⟨4012586,4264811⟩,
  ⟨4012452,4264683⟩,
  ⟨4012317,4264556⟩,
  ⟨4012182,4264428⟩,
  ⟨4012047,4264300⟩,
  ⟨4011912,4264173⟩,
  ⟨4011777,4264045⟩,
  ⟨4011643,4263918⟩,
  ⟨4011508,4263790⟩,
  ⟨4011373,4263663⟩,
  ⟨4011239,4263536⟩,
  ⟨4011104,4263408⟩,
  ⟨4010970,4263281⟩,
  ⟨4010835,4263154⟩,
  ⟨4010701,4263026⟩,
  ⟨4010566,4262899⟩,
  ⟨4010432,4262772⟩,
  ⟨4010298,4262645⟩,
  ⟨4010163,4262518⟩,
  ⟨4010029,4262391⟩,
  ⟨4009895,4262263⟩,
  ⟨4009761,4262136⟩,
  ⟨4009626,4262009⟩
]

theorem screenA213700Block03488_03520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03488 screenA213700Boundary03520 screenA213700Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3488 screenA213700Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03520_03552 : List CellEndpoint := [
  ⟨4009492,4261883⟩,
  ⟨4009358,4261756⟩,
  ⟨4009224,4261629⟩,
  ⟨4009090,4261502⟩,
  ⟨4008956,4261375⟩,
  ⟨4008822,4261248⟩,
  ⟨4008688,4261121⟩,
  ⟨4008554,4260995⟩,
  ⟨4008420,4260868⟩,
  ⟨4008286,4260741⟩,
  ⟨4008153,4260615⟩,
  ⟨4008019,4260488⟩,
  ⟨4007885,4260362⟩,
  ⟨4007751,4260235⟩,
  ⟨4007618,4260108⟩,
  ⟨4007484,4259982⟩,
  ⟨4007350,4259856⟩,
  ⟨4007217,4259729⟩,
  ⟨4007083,4259603⟩,
  ⟨4006950,4259476⟩,
  ⟨4006816,4259350⟩,
  ⟨4006683,4259224⟩,
  ⟨4006549,4259098⟩,
  ⟨4006416,4258971⟩,
  ⟨4006283,4258845⟩,
  ⟨4006149,4258719⟩,
  ⟨4006016,4258593⟩,
  ⟨4005883,4258467⟩,
  ⟨4005750,4258341⟩,
  ⟨4005616,4258215⟩,
  ⟨4005483,4258089⟩,
  ⟨4005350,4257963⟩
]

theorem screenA213700Block03520_03552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03520 screenA213700Boundary03552 screenA213700Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3520 screenA213700Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03552_03584 : List CellEndpoint := [
  ⟨4005217,4257837⟩,
  ⟨4005084,4257711⟩,
  ⟨4004951,4257585⟩,
  ⟨4004818,4257459⟩,
  ⟨4004685,4257334⟩,
  ⟨4004552,4257208⟩,
  ⟨4004419,4257082⟩,
  ⟨4004287,4256956⟩,
  ⟨4004154,4256831⟩,
  ⟨4004021,4256705⟩,
  ⟨4003888,4256579⟩,
  ⟨4003755,4256454⟩,
  ⟨4003623,4256328⟩,
  ⟨4003490,4256203⟩,
  ⟨4003358,4256077⟩,
  ⟨4003225,4255952⟩,
  ⟨4003092,4255826⟩,
  ⟨4002960,4255701⟩,
  ⟨4002827,4255576⟩,
  ⟨4002695,4255450⟩,
  ⟨4002563,4255325⟩,
  ⟨4002430,4255200⟩,
  ⟨4002298,4255075⟩,
  ⟨4002166,4254949⟩,
  ⟨4002033,4254824⟩,
  ⟨4001901,4254699⟩,
  ⟨4001769,4254574⟩,
  ⟨4001637,4254449⟩,
  ⟨4001504,4254324⟩,
  ⟨4001372,4254199⟩,
  ⟨4001240,4254074⟩,
  ⟨4001108,4253949⟩
]

theorem screenA213700Block03552_03584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03552 screenA213700Boundary03584 screenA213700Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3552 screenA213700Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03072_03136 : List CellEndpoint := screenA213700Rows03072_03104++screenA213700Rows03104_03136
theorem screenA213700Block03072_03136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary03136 screenA213700Rows03072_03136 :=
  screenA213700Block03072_03104.append screenA213700Block03104_03136

def screenA213700Rows03136_03200 : List CellEndpoint := screenA213700Rows03136_03168++screenA213700Rows03168_03200
theorem screenA213700Block03136_03200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03136 screenA213700Boundary03200 screenA213700Rows03136_03200 :=
  screenA213700Block03136_03168.append screenA213700Block03168_03200

def screenA213700Rows03072_03200 : List CellEndpoint := screenA213700Rows03072_03136++screenA213700Rows03136_03200
theorem screenA213700Block03072_03200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary03200 screenA213700Rows03072_03200 :=
  screenA213700Block03072_03136.append screenA213700Block03136_03200

def screenA213700Rows03200_03264 : List CellEndpoint := screenA213700Rows03200_03232++screenA213700Rows03232_03264
theorem screenA213700Block03200_03264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03200 screenA213700Boundary03264 screenA213700Rows03200_03264 :=
  screenA213700Block03200_03232.append screenA213700Block03232_03264

def screenA213700Rows03264_03328 : List CellEndpoint := screenA213700Rows03264_03296++screenA213700Rows03296_03328
theorem screenA213700Block03264_03328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03264 screenA213700Boundary03328 screenA213700Rows03264_03328 :=
  screenA213700Block03264_03296.append screenA213700Block03296_03328

def screenA213700Rows03200_03328 : List CellEndpoint := screenA213700Rows03200_03264++screenA213700Rows03264_03328
theorem screenA213700Block03200_03328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03200 screenA213700Boundary03328 screenA213700Rows03200_03328 :=
  screenA213700Block03200_03264.append screenA213700Block03264_03328

def screenA213700Rows03072_03328 : List CellEndpoint := screenA213700Rows03072_03200++screenA213700Rows03200_03328
theorem screenA213700Block03072_03328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary03328 screenA213700Rows03072_03328 :=
  screenA213700Block03072_03200.append screenA213700Block03200_03328

def screenA213700Rows03328_03392 : List CellEndpoint := screenA213700Rows03328_03360++screenA213700Rows03360_03392
theorem screenA213700Block03328_03392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03328 screenA213700Boundary03392 screenA213700Rows03328_03392 :=
  screenA213700Block03328_03360.append screenA213700Block03360_03392

def screenA213700Rows03392_03456 : List CellEndpoint := screenA213700Rows03392_03424++screenA213700Rows03424_03456
theorem screenA213700Block03392_03456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03392 screenA213700Boundary03456 screenA213700Rows03392_03456 :=
  screenA213700Block03392_03424.append screenA213700Block03424_03456

def screenA213700Rows03328_03456 : List CellEndpoint := screenA213700Rows03328_03392++screenA213700Rows03392_03456
theorem screenA213700Block03328_03456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03328 screenA213700Boundary03456 screenA213700Rows03328_03456 :=
  screenA213700Block03328_03392.append screenA213700Block03392_03456

def screenA213700Rows03456_03520 : List CellEndpoint := screenA213700Rows03456_03488++screenA213700Rows03488_03520
theorem screenA213700Block03456_03520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03456 screenA213700Boundary03520 screenA213700Rows03456_03520 :=
  screenA213700Block03456_03488.append screenA213700Block03488_03520

def screenA213700Rows03520_03584 : List CellEndpoint := screenA213700Rows03520_03552++screenA213700Rows03552_03584
theorem screenA213700Block03520_03584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03520 screenA213700Boundary03584 screenA213700Rows03520_03584 :=
  screenA213700Block03520_03552.append screenA213700Block03552_03584

def screenA213700Rows03456_03584 : List CellEndpoint := screenA213700Rows03456_03520++screenA213700Rows03520_03584
theorem screenA213700Block03456_03584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03456 screenA213700Boundary03584 screenA213700Rows03456_03584 :=
  screenA213700Block03456_03520.append screenA213700Block03520_03584

def screenA213700Rows03328_03584 : List CellEndpoint := screenA213700Rows03328_03456++screenA213700Rows03456_03584
theorem screenA213700Block03328_03584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03328 screenA213700Boundary03584 screenA213700Rows03328_03584 :=
  screenA213700Block03328_03456.append screenA213700Block03456_03584

def screenA213700Rows03072_03584 : List CellEndpoint := screenA213700Rows03072_03328++screenA213700Rows03328_03584
theorem screenA213700Block03072_03584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary03584 screenA213700Rows03072_03584 :=
  screenA213700Block03072_03328.append screenA213700Block03328_03584

end V8.RealModel.ScreenGrid
