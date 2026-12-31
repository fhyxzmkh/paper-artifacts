import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows03072_03104 : List CellEndpoint := [
  ⟨3924511,4181578⟩,
  ⟨3924354,4181430⟩,
  ⟨3924197,4181282⟩,
  ⟨3924041,4181134⟩,
  ⟨3923884,4180986⟩,
  ⟨3923728,4180839⟩,
  ⟨3923571,4180691⟩,
  ⟨3923415,4180543⟩,
  ⟨3923259,4180395⟩,
  ⟨3923102,4180248⟩,
  ⟨3922946,4180100⟩,
  ⟨3922790,4179953⟩,
  ⟨3922634,4179805⟩,
  ⟨3922477,4179658⟩,
  ⟨3922321,4179510⟩,
  ⟨3922165,4179363⟩,
  ⟨3922009,4179216⟩,
  ⟨3921853,4179068⟩,
  ⟨3921698,4178921⟩,
  ⟨3921542,4178774⟩,
  ⟨3921386,4178627⟩,
  ⟨3921230,4178480⟩,
  ⟨3921074,4178333⟩,
  ⟨3920919,4178185⟩,
  ⟨3920763,4178038⟩,
  ⟨3920607,4177892⟩,
  ⟨3920452,4177745⟩,
  ⟨3920296,4177598⟩,
  ⟨3920141,4177451⟩,
  ⟨3919986,4177304⟩,
  ⟨3919830,4177157⟩,
  ⟨3919675,4177011⟩
]

theorem screenA118500Block03072_03104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary03104 screenA118500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3072 screenA118500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03104_03136 : List CellEndpoint := [
  ⟨3919520,4176864⟩,
  ⟨3919364,4176718⟩,
  ⟨3919209,4176571⟩,
  ⟨3919054,4176424⟩,
  ⟨3918899,4176278⟩,
  ⟨3918744,4176132⟩,
  ⟨3918589,4175985⟩,
  ⟨3918434,4175839⟩,
  ⟨3918279,4175693⟩,
  ⟨3918124,4175546⟩,
  ⟨3917969,4175400⟩,
  ⟨3917815,4175254⟩,
  ⟨3917660,4175108⟩,
  ⟨3917505,4174962⟩,
  ⟨3917350,4174816⟩,
  ⟨3917196,4174670⟩,
  ⟨3917041,4174524⟩,
  ⟨3916887,4174378⟩,
  ⟨3916732,4174232⟩,
  ⟨3916578,4174086⟩,
  ⟨3916423,4173940⟩,
  ⟨3916269,4173794⟩,
  ⟨3916115,4173649⟩,
  ⟨3915961,4173503⟩,
  ⟨3915806,4173357⟩,
  ⟨3915652,4173212⟩,
  ⟨3915498,4173066⟩,
  ⟨3915344,4172921⟩,
  ⟨3915190,4172775⟩,
  ⟨3915036,4172630⟩,
  ⟨3914882,4172485⟩,
  ⟨3914728,4172339⟩
]

theorem screenA118500Block03104_03136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03104 screenA118500Boundary03136 screenA118500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3104 screenA118500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03136_03168 : List CellEndpoint := [
  ⟨3914574,4172194⟩,
  ⟨3914420,4172049⟩,
  ⟨3914267,4171903⟩,
  ⟨3914113,4171758⟩,
  ⟨3913959,4171613⟩,
  ⟨3913805,4171468⟩,
  ⟨3913652,4171323⟩,
  ⟨3913498,4171178⟩,
  ⟨3913345,4171033⟩,
  ⟨3913191,4170888⟩,
  ⟨3913038,4170743⟩,
  ⟨3912884,4170598⟩,
  ⟨3912731,4170454⟩,
  ⟨3912578,4170309⟩,
  ⟨3912425,4170164⟩,
  ⟨3912271,4170019⟩,
  ⟨3912118,4169875⟩,
  ⟨3911965,4169730⟩,
  ⟨3911812,4169586⟩,
  ⟨3911659,4169441⟩,
  ⟨3911506,4169297⟩,
  ⟨3911353,4169152⟩,
  ⟨3911200,4169008⟩,
  ⟨3911047,4168864⟩,
  ⟨3910894,4168719⟩,
  ⟨3910742,4168575⟩,
  ⟨3910589,4168431⟩,
  ⟨3910436,4168287⟩,
  ⟨3910284,4168142⟩,
  ⟨3910131,4167998⟩,
  ⟨3909978,4167854⟩,
  ⟨3909826,4167710⟩
]

theorem screenA118500Block03136_03168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03136 screenA118500Boundary03168 screenA118500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3136 screenA118500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03168_03200 : List CellEndpoint := [
  ⟨3909673,4167566⟩,
  ⟨3909521,4167422⟩,
  ⟨3909368,4167279⟩,
  ⟨3909216,4167135⟩,
  ⟨3909064,4166991⟩,
  ⟨3908912,4166847⟩,
  ⟨3908759,4166703⟩,
  ⟨3908607,4166560⟩,
  ⟨3908455,4166416⟩,
  ⟨3908303,4166272⟩,
  ⟨3908151,4166129⟩,
  ⟨3907999,4165985⟩,
  ⟨3907847,4165842⟩,
  ⟨3907695,4165698⟩,
  ⟨3907543,4165555⟩,
  ⟨3907391,4165412⟩,
  ⟨3907239,4165268⟩,
  ⟨3907088,4165125⟩,
  ⟨3906936,4164982⟩,
  ⟨3906784,4164839⟩,
  ⟨3906633,4164695⟩,
  ⟨3906481,4164552⟩,
  ⟨3906329,4164409⟩,
  ⟨3906178,4164266⟩,
  ⟨3906026,4164123⟩,
  ⟨3905875,4163980⟩,
  ⟨3905724,4163837⟩,
  ⟨3905572,4163694⟩,
  ⟨3905421,4163552⟩,
  ⟨3905270,4163409⟩,
  ⟨3905119,4163266⟩,
  ⟨3904967,4163123⟩
]

theorem screenA118500Block03168_03200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03168 screenA118500Boundary03200 screenA118500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3168 screenA118500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03200_03232 : List CellEndpoint := [
  ⟨3904816,4162981⟩,
  ⟨3904665,4162838⟩,
  ⟨3904514,4162695⟩,
  ⟨3904363,4162553⟩,
  ⟨3904212,4162410⟩,
  ⟨3904061,4162268⟩,
  ⟨3903910,4162126⟩,
  ⟨3903760,4161983⟩,
  ⟨3903609,4161841⟩,
  ⟨3903458,4161698⟩,
  ⟨3903307,4161556⟩,
  ⟨3903157,4161414⟩,
  ⟨3903006,4161272⟩,
  ⟨3902855,4161130⟩,
  ⟨3902705,4160987⟩,
  ⟨3902554,4160845⟩,
  ⟨3902404,4160703⟩,
  ⟨3902254,4160561⟩,
  ⟨3902103,4160419⟩,
  ⟨3901953,4160277⟩,
  ⟨3901803,4160136⟩,
  ⟨3901652,4159994⟩,
  ⟨3901502,4159852⟩,
  ⟨3901352,4159710⟩,
  ⟨3901202,4159569⟩,
  ⟨3901052,4159427⟩,
  ⟨3900902,4159285⟩,
  ⟨3900752,4159144⟩,
  ⟨3900602,4159002⟩,
  ⟨3900452,4158861⟩,
  ⟨3900302,4158719⟩,
  ⟨3900152,4158578⟩
]

theorem screenA118500Block03200_03232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03200 screenA118500Boundary03232 screenA118500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3200 screenA118500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03232_03264 : List CellEndpoint := [
  ⟨3900002,4158436⟩,
  ⟨3899852,4158295⟩,
  ⟨3899703,4158153⟩,
  ⟨3899553,4158012⟩,
  ⟨3899403,4157871⟩,
  ⟨3899254,4157730⟩,
  ⟨3899104,4157589⟩,
  ⟨3898955,4157447⟩,
  ⟨3898805,4157306⟩,
  ⟨3898656,4157165⟩,
  ⟨3898506,4157024⟩,
  ⟨3898357,4156883⟩,
  ⟨3898208,4156742⟩,
  ⟨3898059,4156602⟩,
  ⟨3897909,4156461⟩,
  ⟨3897760,4156320⟩,
  ⟨3897611,4156179⟩,
  ⟨3897462,4156038⟩,
  ⟨3897313,4155898⟩,
  ⟨3897164,4155757⟩,
  ⟨3897015,4155616⟩,
  ⟨3896866,4155476⟩,
  ⟨3896717,4155335⟩,
  ⟨3896568,4155195⟩,
  ⟨3896419,4155054⟩,
  ⟨3896271,4154914⟩,
  ⟨3896122,4154773⟩,
  ⟨3895973,4154633⟩,
  ⟨3895824,4154493⟩,
  ⟨3895676,4154353⟩,
  ⟨3895527,4154212⟩,
  ⟨3895379,4154072⟩
]

theorem screenA118500Block03232_03264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03232 screenA118500Boundary03264 screenA118500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3232 screenA118500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03264_03296 : List CellEndpoint := [
  ⟨3895230,4153932⟩,
  ⟨3895082,4153792⟩,
  ⟨3894933,4153652⟩,
  ⟨3894785,4153512⟩,
  ⟨3894637,4153372⟩,
  ⟨3894488,4153232⟩,
  ⟨3894340,4153092⟩,
  ⟨3894192,4152952⟩,
  ⟨3894044,4152812⟩,
  ⟨3893896,4152672⟩,
  ⟨3893748,4152533⟩,
  ⟨3893599,4152393⟩,
  ⟨3893451,4152253⟩,
  ⟨3893304,4152113⟩,
  ⟨3893156,4151974⟩,
  ⟨3893008,4151834⟩,
  ⟨3892860,4151695⟩,
  ⟨3892712,4151555⟩,
  ⟨3892564,4151416⟩,
  ⟨3892417,4151276⟩,
  ⟨3892269,4151137⟩,
  ⟨3892121,4150998⟩,
  ⟨3891974,4150858⟩,
  ⟨3891826,4150719⟩,
  ⟨3891678,4150580⟩,
  ⟨3891531,4150441⟩,
  ⟨3891384,4150301⟩,
  ⟨3891236,4150162⟩,
  ⟨3891089,4150023⟩,
  ⟨3890941,4149884⟩,
  ⟨3890794,4149745⟩,
  ⟨3890647,4149606⟩
]

theorem screenA118500Block03264_03296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03264 screenA118500Boundary03296 screenA118500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3264 screenA118500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03296_03328 : List CellEndpoint := [
  ⟨3890500,4149467⟩,
  ⟨3890353,4149328⟩,
  ⟨3890205,4149190⟩,
  ⟨3890058,4149051⟩,
  ⟨3889911,4148912⟩,
  ⟨3889764,4148773⟩,
  ⟨3889617,4148635⟩,
  ⟨3889470,4148496⟩,
  ⟨3889323,4148357⟩,
  ⟨3889177,4148219⟩,
  ⟨3889030,4148080⟩,
  ⟨3888883,4147942⟩,
  ⟨3888736,4147803⟩,
  ⟨3888590,4147665⟩,
  ⟨3888443,4147526⟩,
  ⟨3888296,4147388⟩,
  ⟨3888150,4147250⟩,
  ⟨3888003,4147111⟩,
  ⟨3887857,4146973⟩,
  ⟨3887710,4146835⟩,
  ⟨3887564,4146697⟩,
  ⟨3887417,4146559⟩,
  ⟨3887271,4146420⟩,
  ⟨3887125,4146282⟩,
  ⟨3886978,4146144⟩,
  ⟨3886832,4146006⟩,
  ⟨3886686,4145868⟩,
  ⟨3886540,4145731⟩,
  ⟨3886394,4145593⟩,
  ⟨3886248,4145455⟩,
  ⟨3886102,4145317⟩,
  ⟨3885956,4145179⟩
]

theorem screenA118500Block03296_03328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03296 screenA118500Boundary03328 screenA118500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3296 screenA118500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03328_03360 : List CellEndpoint := [
  ⟨3885810,4145042⟩,
  ⟨3885664,4144904⟩,
  ⟨3885518,4144766⟩,
  ⟨3885372,4144629⟩,
  ⟨3885226,4144491⟩,
  ⟨3885080,4144353⟩,
  ⟨3884935,4144216⟩,
  ⟨3884789,4144079⟩,
  ⟨3884643,4143941⟩,
  ⟨3884498,4143804⟩,
  ⟨3884352,4143666⟩,
  ⟨3884207,4143529⟩,
  ⟨3884061,4143392⟩,
  ⟨3883916,4143254⟩,
  ⟨3883770,4143117⟩,
  ⟨3883625,4142980⟩,
  ⟨3883480,4142843⟩,
  ⟨3883334,4142706⟩,
  ⟨3883189,4142569⟩,
  ⟨3883044,4142432⟩,
  ⟨3882899,4142295⟩,
  ⟨3882754,4142158⟩,
  ⟨3882608,4142021⟩,
  ⟨3882463,4141884⟩,
  ⟨3882318,4141747⟩,
  ⟨3882173,4141610⟩,
  ⟨3882028,4141474⟩,
  ⟨3881883,4141337⟩,
  ⟨3881739,4141200⟩,
  ⟨3881594,4141064⟩,
  ⟨3881449,4140927⟩,
  ⟨3881304,4140790⟩
]

theorem screenA118500Block03328_03360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03328 screenA118500Boundary03360 screenA118500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3328 screenA118500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03360_03392 : List CellEndpoint := [
  ⟨3881160,4140654⟩,
  ⟨3881015,4140517⟩,
  ⟨3880870,4140381⟩,
  ⟨3880726,4140244⟩,
  ⟨3880581,4140108⟩,
  ⟨3880436,4139972⟩,
  ⟨3880292,4139835⟩,
  ⟨3880148,4139699⟩,
  ⟨3880003,4139563⟩,
  ⟨3879859,4139427⟩,
  ⟨3879714,4139290⟩,
  ⟨3879570,4139154⟩,
  ⟨3879426,4139018⟩,
  ⟨3879282,4138882⟩,
  ⟨3879137,4138746⟩,
  ⟨3878993,4138610⟩,
  ⟨3878849,4138474⟩,
  ⟨3878705,4138338⟩,
  ⟨3878561,4138202⟩,
  ⟨3878417,4138066⟩,
  ⟨3878273,4137931⟩,
  ⟨3878129,4137795⟩,
  ⟨3877985,4137659⟩,
  ⟨3877841,4137523⟩,
  ⟨3877698,4137388⟩,
  ⟨3877554,4137252⟩,
  ⟨3877410,4137116⟩,
  ⟨3877266,4136981⟩,
  ⟨3877123,4136845⟩,
  ⟨3876979,4136710⟩,
  ⟨3876836,4136574⟩,
  ⟨3876692,4136439⟩
]

theorem screenA118500Block03360_03392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03360 screenA118500Boundary03392 screenA118500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3360 screenA118500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03392_03424 : List CellEndpoint := [
  ⟨3876548,4136304⟩,
  ⟨3876405,4136168⟩,
  ⟨3876262,4136033⟩,
  ⟨3876118,4135898⟩,
  ⟨3875975,4135762⟩,
  ⟨3875831,4135627⟩,
  ⟨3875688,4135492⟩,
  ⟨3875545,4135357⟩,
  ⟨3875402,4135222⟩,
  ⟨3875259,4135087⟩,
  ⟨3875115,4134952⟩,
  ⟨3874972,4134817⟩,
  ⟨3874829,4134682⟩,
  ⟨3874686,4134547⟩,
  ⟨3874543,4134412⟩,
  ⟨3874400,4134277⟩,
  ⟨3874257,4134142⟩,
  ⟨3874115,4134008⟩,
  ⟨3873972,4133873⟩,
  ⟨3873829,4133738⟩,
  ⟨3873686,4133603⟩,
  ⟨3873543,4133469⟩,
  ⟨3873401,4133334⟩,
  ⟨3873258,4133200⟩,
  ⟨3873115,4133065⟩,
  ⟨3872973,4132931⟩,
  ⟨3872830,4132796⟩,
  ⟨3872688,4132662⟩,
  ⟨3872545,4132527⟩,
  ⟨3872403,4132393⟩,
  ⟨3872260,4132259⟩,
  ⟨3872118,4132124⟩
]

theorem screenA118500Block03392_03424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03392 screenA118500Boundary03424 screenA118500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3392 screenA118500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03424_03456 : List CellEndpoint := [
  ⟨3871976,4131990⟩,
  ⟨3871834,4131856⟩,
  ⟨3871691,4131722⟩,
  ⟨3871549,4131588⟩,
  ⟨3871407,4131453⟩,
  ⟨3871265,4131319⟩,
  ⟨3871123,4131185⟩,
  ⟨3870981,4131051⟩,
  ⟨3870839,4130917⟩,
  ⟨3870697,4130783⟩,
  ⟨3870555,4130650⟩,
  ⟨3870413,4130516⟩,
  ⟨3870271,4130382⟩,
  ⟨3870129,4130248⟩,
  ⟨3869987,4130114⟩,
  ⟨3869845,4129981⟩,
  ⟨3869704,4129847⟩,
  ⟨3869562,4129713⟩,
  ⟨3869420,4129580⟩,
  ⟨3869279,4129446⟩,
  ⟨3869137,4129313⟩,
  ⟨3868996,4129179⟩,
  ⟨3868854,4129046⟩,
  ⟨3868713,4128912⟩,
  ⟨3868571,4128779⟩,
  ⟨3868430,4128645⟩,
  ⟨3868288,4128512⟩,
  ⟨3868147,4128379⟩,
  ⟨3868006,4128245⟩,
  ⟨3867864,4128112⟩,
  ⟨3867723,4127979⟩,
  ⟨3867582,4127846⟩
]

theorem screenA118500Block03424_03456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03424 screenA118500Boundary03456 screenA118500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3424 screenA118500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03456_03488 : List CellEndpoint := [
  ⟨3867441,4127713⟩,
  ⟨3867300,4127580⟩,
  ⟨3867159,4127447⟩,
  ⟨3867018,4127314⟩,
  ⟨3866877,4127181⟩,
  ⟨3866736,4127048⟩,
  ⟨3866595,4126915⟩,
  ⟨3866454,4126782⟩,
  ⟨3866313,4126649⟩,
  ⟨3866172,4126516⟩,
  ⟨3866031,4126383⟩,
  ⟨3865891,4126251⟩,
  ⟨3865750,4126118⟩,
  ⟨3865609,4125985⟩,
  ⟨3865469,4125853⟩,
  ⟨3865328,4125720⟩,
  ⟨3865187,4125587⟩,
  ⟨3865047,4125455⟩,
  ⟨3864906,4125322⟩,
  ⟨3864766,4125190⟩,
  ⟨3864625,4125057⟩,
  ⟨3864485,4124925⟩,
  ⟨3864345,4124793⟩,
  ⟨3864204,4124660⟩,
  ⟨3864064,4124528⟩,
  ⟨3863924,4124396⟩,
  ⟨3863784,4124263⟩,
  ⟨3863643,4124131⟩,
  ⟨3863503,4123999⟩,
  ⟨3863363,4123867⟩,
  ⟨3863223,4123735⟩,
  ⟨3863083,4123603⟩
]

theorem screenA118500Block03456_03488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03456 screenA118500Boundary03488 screenA118500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3456 screenA118500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03488_03520 : List CellEndpoint := [
  ⟨3862943,4123471⟩,
  ⟨3862803,4123339⟩,
  ⟨3862663,4123207⟩,
  ⟨3862523,4123075⟩,
  ⟨3862383,4122943⟩,
  ⟨3862244,4122811⟩,
  ⟨3862104,4122679⟩,
  ⟨3861964,4122547⟩,
  ⟨3861824,4122416⟩,
  ⟨3861685,4122284⟩,
  ⟨3861545,4122152⟩,
  ⟨3861405,4122021⟩,
  ⟨3861266,4121889⟩,
  ⟨3861126,4121757⟩,
  ⟨3860987,4121626⟩,
  ⟨3860847,4121494⟩,
  ⟨3860708,4121363⟩,
  ⟨3860568,4121231⟩,
  ⟨3860429,4121100⟩,
  ⟨3860290,4120969⟩,
  ⟨3860150,4120837⟩,
  ⟨3860011,4120706⟩,
  ⟨3859872,4120575⟩,
  ⟨3859733,4120443⟩,
  ⟨3859594,4120312⟩,
  ⟨3859454,4120181⟩,
  ⟨3859315,4120050⟩,
  ⟨3859176,4119919⟩,
  ⟨3859037,4119788⟩,
  ⟨3858898,4119657⟩,
  ⟨3858759,4119526⟩,
  ⟨3858621,4119395⟩
]

theorem screenA118500Block03488_03520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03488 screenA118500Boundary03520 screenA118500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3488 screenA118500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03520_03552 : List CellEndpoint := [
  ⟨3858482,4119264⟩,
  ⟨3858343,4119133⟩,
  ⟨3858204,4119002⟩,
  ⟨3858065,4118871⟩,
  ⟨3857926,4118740⟩,
  ⟨3857788,4118609⟩,
  ⟨3857649,4118479⟩,
  ⟨3857510,4118348⟩,
  ⟨3857372,4118217⟩,
  ⟨3857233,4118087⟩,
  ⟨3857095,4117956⟩,
  ⟨3856956,4117825⟩,
  ⟨3856818,4117695⟩,
  ⟨3856679,4117564⟩,
  ⟨3856541,4117434⟩,
  ⟨3856403,4117303⟩,
  ⟨3856264,4117173⟩,
  ⟨3856126,4117043⟩,
  ⟨3855988,4116912⟩,
  ⟨3855850,4116782⟩,
  ⟨3855711,4116652⟩,
  ⟨3855573,4116521⟩,
  ⟨3855435,4116391⟩,
  ⟨3855297,4116261⟩,
  ⟨3855159,4116131⟩,
  ⟨3855021,4116001⟩,
  ⟨3854883,4115871⟩,
  ⟨3854745,4115741⟩,
  ⟨3854607,4115610⟩,
  ⟨3854469,4115480⟩,
  ⟨3854332,4115351⟩,
  ⟨3854194,4115221⟩
]

theorem screenA118500Block03520_03552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03520 screenA118500Boundary03552 screenA118500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3520 screenA118500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03552_03584 : List CellEndpoint := [
  ⟨3854056,4115091⟩,
  ⟨3853918,4114961⟩,
  ⟨3853781,4114831⟩,
  ⟨3853643,4114701⟩,
  ⟨3853505,4114571⟩,
  ⟨3853368,4114442⟩,
  ⟨3853230,4114312⟩,
  ⟨3853093,4114182⟩,
  ⟨3852955,4114053⟩,
  ⟨3852818,4113923⟩,
  ⟨3852680,4113794⟩,
  ⟨3852543,4113664⟩,
  ⟨3852405,4113535⟩,
  ⟨3852268,4113405⟩,
  ⟨3852131,4113276⟩,
  ⟨3851994,4113146⟩,
  ⟨3851856,4113017⟩,
  ⟨3851719,4112888⟩,
  ⟨3851582,4112758⟩,
  ⟨3851445,4112629⟩,
  ⟨3851308,4112500⟩,
  ⟨3851171,4112371⟩,
  ⟨3851034,4112241⟩,
  ⟨3850897,4112112⟩,
  ⟨3850760,4111983⟩,
  ⟨3850623,4111854⟩,
  ⟨3850486,4111725⟩,
  ⟨3850349,4111596⟩,
  ⟨3850212,4111467⟩,
  ⟨3850076,4111338⟩,
  ⟨3849939,4111209⟩,
  ⟨3849802,4111080⟩
]

theorem screenA118500Block03552_03584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03552 screenA118500Boundary03584 screenA118500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3552 screenA118500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03072_03136 : List CellEndpoint := screenA118500Rows03072_03104++screenA118500Rows03104_03136
theorem screenA118500Block03072_03136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary03136 screenA118500Rows03072_03136 :=
  screenA118500Block03072_03104.append screenA118500Block03104_03136

def screenA118500Rows03136_03200 : List CellEndpoint := screenA118500Rows03136_03168++screenA118500Rows03168_03200
theorem screenA118500Block03136_03200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03136 screenA118500Boundary03200 screenA118500Rows03136_03200 :=
  screenA118500Block03136_03168.append screenA118500Block03168_03200

def screenA118500Rows03072_03200 : List CellEndpoint := screenA118500Rows03072_03136++screenA118500Rows03136_03200
theorem screenA118500Block03072_03200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary03200 screenA118500Rows03072_03200 :=
  screenA118500Block03072_03136.append screenA118500Block03136_03200

def screenA118500Rows03200_03264 : List CellEndpoint := screenA118500Rows03200_03232++screenA118500Rows03232_03264
theorem screenA118500Block03200_03264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03200 screenA118500Boundary03264 screenA118500Rows03200_03264 :=
  screenA118500Block03200_03232.append screenA118500Block03232_03264

def screenA118500Rows03264_03328 : List CellEndpoint := screenA118500Rows03264_03296++screenA118500Rows03296_03328
theorem screenA118500Block03264_03328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03264 screenA118500Boundary03328 screenA118500Rows03264_03328 :=
  screenA118500Block03264_03296.append screenA118500Block03296_03328

def screenA118500Rows03200_03328 : List CellEndpoint := screenA118500Rows03200_03264++screenA118500Rows03264_03328
theorem screenA118500Block03200_03328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03200 screenA118500Boundary03328 screenA118500Rows03200_03328 :=
  screenA118500Block03200_03264.append screenA118500Block03264_03328

def screenA118500Rows03072_03328 : List CellEndpoint := screenA118500Rows03072_03200++screenA118500Rows03200_03328
theorem screenA118500Block03072_03328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary03328 screenA118500Rows03072_03328 :=
  screenA118500Block03072_03200.append screenA118500Block03200_03328

def screenA118500Rows03328_03392 : List CellEndpoint := screenA118500Rows03328_03360++screenA118500Rows03360_03392
theorem screenA118500Block03328_03392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03328 screenA118500Boundary03392 screenA118500Rows03328_03392 :=
  screenA118500Block03328_03360.append screenA118500Block03360_03392

def screenA118500Rows03392_03456 : List CellEndpoint := screenA118500Rows03392_03424++screenA118500Rows03424_03456
theorem screenA118500Block03392_03456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03392 screenA118500Boundary03456 screenA118500Rows03392_03456 :=
  screenA118500Block03392_03424.append screenA118500Block03424_03456

def screenA118500Rows03328_03456 : List CellEndpoint := screenA118500Rows03328_03392++screenA118500Rows03392_03456
theorem screenA118500Block03328_03456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03328 screenA118500Boundary03456 screenA118500Rows03328_03456 :=
  screenA118500Block03328_03392.append screenA118500Block03392_03456

def screenA118500Rows03456_03520 : List CellEndpoint := screenA118500Rows03456_03488++screenA118500Rows03488_03520
theorem screenA118500Block03456_03520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03456 screenA118500Boundary03520 screenA118500Rows03456_03520 :=
  screenA118500Block03456_03488.append screenA118500Block03488_03520

def screenA118500Rows03520_03584 : List CellEndpoint := screenA118500Rows03520_03552++screenA118500Rows03552_03584
theorem screenA118500Block03520_03584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03520 screenA118500Boundary03584 screenA118500Rows03520_03584 :=
  screenA118500Block03520_03552.append screenA118500Block03552_03584

def screenA118500Rows03456_03584 : List CellEndpoint := screenA118500Rows03456_03520++screenA118500Rows03520_03584
theorem screenA118500Block03456_03584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03456 screenA118500Boundary03584 screenA118500Rows03456_03584 :=
  screenA118500Block03456_03520.append screenA118500Block03520_03584

def screenA118500Rows03328_03584 : List CellEndpoint := screenA118500Rows03328_03456++screenA118500Rows03456_03584
theorem screenA118500Block03328_03584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03328 screenA118500Boundary03584 screenA118500Rows03328_03584 :=
  screenA118500Block03328_03456.append screenA118500Block03456_03584

def screenA118500Rows03072_03584 : List CellEndpoint := screenA118500Rows03072_03328++screenA118500Rows03328_03584
theorem screenA118500Block03072_03584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary03584 screenA118500Rows03072_03584 :=
  screenA118500Block03072_03328.append screenA118500Block03328_03584

end V8.RealModel.ScreenGrid
