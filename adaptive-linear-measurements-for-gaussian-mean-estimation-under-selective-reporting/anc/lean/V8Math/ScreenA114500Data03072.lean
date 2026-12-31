import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows03072_03104 : List CellEndpoint := [
  ⟨3916152,4173686⟩,
  ⟨3915995,4173538⟩,
  ⟨3915838,4173390⟩,
  ⟨3915681,4173242⟩,
  ⟨3915524,4173094⟩,
  ⟨3915368,4172946⟩,
  ⟨3915211,4172798⟩,
  ⟨3915054,4172650⟩,
  ⟨3914897,4172502⟩,
  ⟨3914741,4172354⟩,
  ⟨3914584,4172206⟩,
  ⟨3914428,4172058⟩,
  ⟨3914271,4171910⟩,
  ⟨3914115,4171763⟩,
  ⟨3913958,4171615⟩,
  ⟨3913802,4171467⟩,
  ⟨3913646,4171320⟩,
  ⟨3913490,4171172⟩,
  ⟨3913333,4171025⟩,
  ⟨3913177,4170877⟩,
  ⟨3913021,4170730⟩,
  ⟨3912865,4170583⟩,
  ⟨3912709,4170435⟩,
  ⟨3912553,4170288⟩,
  ⟨3912397,4170141⟩,
  ⟨3912241,4169994⟩,
  ⟨3912085,4169846⟩,
  ⟨3911930,4169699⟩,
  ⟨3911774,4169552⟩,
  ⟨3911618,4169405⟩,
  ⟨3911463,4169258⟩,
  ⟨3911307,4169111⟩
]

theorem screenA114500Block03072_03104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary03104 screenA114500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3072 screenA114500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03104_03136 : List CellEndpoint := [
  ⟨3911151,4168964⟩,
  ⟨3910996,4168818⟩,
  ⟨3910840,4168671⟩,
  ⟨3910685,4168524⟩,
  ⟨3910529,4168377⟩,
  ⟨3910374,4168231⟩,
  ⟨3910219,4168084⟩,
  ⟨3910064,4167937⟩,
  ⟨3909908,4167791⟩,
  ⟨3909753,4167644⟩,
  ⟨3909598,4167498⟩,
  ⟨3909443,4167351⟩,
  ⟨3909288,4167205⟩,
  ⟨3909133,4167059⟩,
  ⟨3908978,4166912⟩,
  ⟨3908823,4166766⟩,
  ⟨3908668,4166620⟩,
  ⟨3908513,4166474⟩,
  ⟨3908359,4166328⟩,
  ⟨3908204,4166181⟩,
  ⟨3908049,4166035⟩,
  ⟨3907895,4165889⟩,
  ⟨3907740,4165743⟩,
  ⟨3907585,4165597⟩,
  ⟨3907431,4165452⟩,
  ⟨3907276,4165306⟩,
  ⟨3907122,4165160⟩,
  ⟨3906968,4165014⟩,
  ⟨3906813,4164869⟩,
  ⟨3906659,4164723⟩,
  ⟨3906505,4164577⟩,
  ⟨3906350,4164432⟩
]

theorem screenA114500Block03104_03136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03104 screenA114500Boundary03136 screenA114500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3104 screenA114500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03136_03168 : List CellEndpoint := [
  ⟨3906196,4164286⟩,
  ⟨3906042,4164141⟩,
  ⟨3905888,4163995⟩,
  ⟨3905734,4163850⟩,
  ⟨3905580,4163704⟩,
  ⟨3905426,4163559⟩,
  ⟨3905272,4163414⟩,
  ⟨3905118,4163268⟩,
  ⟨3904965,4163123⟩,
  ⟨3904811,4162978⟩,
  ⟨3904657,4162833⟩,
  ⟨3904503,4162688⟩,
  ⟨3904350,4162543⟩,
  ⟨3904196,4162398⟩,
  ⟨3904043,4162253⟩,
  ⟨3903889,4162108⟩,
  ⟨3903736,4161963⟩,
  ⟨3903582,4161818⟩,
  ⟨3903429,4161673⟩,
  ⟨3903275,4161529⟩,
  ⟨3903122,4161384⟩,
  ⟨3902969,4161239⟩,
  ⟨3902816,4161095⟩,
  ⟨3902663,4160950⟩,
  ⟨3902509,4160805⟩,
  ⟨3902356,4160661⟩,
  ⟨3902203,4160516⟩,
  ⟨3902050,4160372⟩,
  ⟨3901897,4160228⟩,
  ⟨3901744,4160083⟩,
  ⟨3901592,4159939⟩,
  ⟨3901439,4159795⟩
]

theorem screenA114500Block03136_03168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03136 screenA114500Boundary03168 screenA114500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3136 screenA114500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03168_03200 : List CellEndpoint := [
  ⟨3901286,4159651⟩,
  ⟨3901133,4159506⟩,
  ⟨3900981,4159362⟩,
  ⟨3900828,4159218⟩,
  ⟨3900675,4159074⟩,
  ⟨3900523,4158930⟩,
  ⟨3900370,4158786⟩,
  ⟨3900218,4158642⟩,
  ⟨3900065,4158498⟩,
  ⟨3899913,4158354⟩,
  ⟨3899761,4158211⟩,
  ⟨3899608,4158067⟩,
  ⟨3899456,4157923⟩,
  ⟨3899304,4157779⟩,
  ⟨3899152,4157636⟩,
  ⟨3898999,4157492⟩,
  ⟨3898847,4157349⟩,
  ⟨3898695,4157205⟩,
  ⟨3898543,4157062⟩,
  ⟨3898391,4156918⟩,
  ⟨3898239,4156775⟩,
  ⟨3898088,4156631⟩,
  ⟨3897936,4156488⟩,
  ⟨3897784,4156345⟩,
  ⟨3897632,4156201⟩,
  ⟨3897480,4156058⟩,
  ⟨3897329,4155915⟩,
  ⟨3897177,4155772⟩,
  ⟨3897026,4155629⟩,
  ⟨3896874,4155486⟩,
  ⟨3896722,4155343⟩,
  ⟨3896571,4155200⟩
]

theorem screenA114500Block03168_03200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03168 screenA114500Boundary03200 screenA114500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3168 screenA114500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03200_03232 : List CellEndpoint := [
  ⟨3896420,4155057⟩,
  ⟨3896268,4154914⟩,
  ⟨3896117,4154771⟩,
  ⟨3895966,4154628⟩,
  ⟨3895814,4154486⟩,
  ⟨3895663,4154343⟩,
  ⟨3895512,4154200⟩,
  ⟨3895361,4154058⟩,
  ⟨3895210,4153915⟩,
  ⟨3895059,4153772⟩,
  ⟨3894908,4153630⟩,
  ⟨3894757,4153487⟩,
  ⟨3894606,4153345⟩,
  ⟨3894455,4153203⟩,
  ⟨3894304,4153060⟩,
  ⟨3894153,4152918⟩,
  ⟨3894003,4152776⟩,
  ⟨3893852,4152633⟩,
  ⟨3893701,4152491⟩,
  ⟨3893551,4152349⟩,
  ⟨3893400,4152207⟩,
  ⟨3893249,4152065⟩,
  ⟨3893099,4151923⟩,
  ⟨3892948,4151781⟩,
  ⟨3892798,4151639⟩,
  ⟨3892648,4151497⟩,
  ⟨3892497,4151355⟩,
  ⟨3892347,4151213⟩,
  ⟨3892197,4151071⟩,
  ⟨3892047,4150930⟩,
  ⟨3891896,4150788⟩,
  ⟨3891746,4150646⟩
]

theorem screenA114500Block03200_03232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03200 screenA114500Boundary03232 screenA114500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3200 screenA114500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03232_03264 : List CellEndpoint := [
  ⟨3891596,4150505⟩,
  ⟨3891446,4150363⟩,
  ⟨3891296,4150221⟩,
  ⟨3891146,4150080⟩,
  ⟨3890996,4149938⟩,
  ⟨3890846,4149797⟩,
  ⟨3890696,4149656⟩,
  ⟨3890547,4149514⟩,
  ⟨3890397,4149373⟩,
  ⟨3890247,4149232⟩,
  ⟨3890098,4149090⟩,
  ⟨3889948,4148949⟩,
  ⟨3889798,4148808⟩,
  ⟨3889649,4148667⟩,
  ⟨3889499,4148526⟩,
  ⟨3889350,4148385⟩,
  ⟨3889200,4148244⟩,
  ⟨3889051,4148103⟩,
  ⟨3888902,4147962⟩,
  ⟨3888752,4147821⟩,
  ⟨3888603,4147680⟩,
  ⟨3888454,4147539⟩,
  ⟨3888305,4147398⟩,
  ⟨3888155,4147258⟩,
  ⟨3888006,4147117⟩,
  ⟨3887857,4146976⟩,
  ⟨3887708,4146836⟩,
  ⟨3887559,4146695⟩,
  ⟨3887410,4146554⟩,
  ⟨3887261,4146414⟩,
  ⟨3887113,4146273⟩,
  ⟨3886964,4146133⟩
]

theorem screenA114500Block03232_03264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03232 screenA114500Boundary03264 screenA114500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3232 screenA114500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03264_03296 : List CellEndpoint := [
  ⟨3886815,4145993⟩,
  ⟨3886666,4145852⟩,
  ⟨3886517,4145712⟩,
  ⟨3886369,4145572⟩,
  ⟨3886220,4145431⟩,
  ⟨3886072,4145291⟩,
  ⟨3885923,4145151⟩,
  ⟨3885775,4145011⟩,
  ⟨3885626,4144871⟩,
  ⟨3885478,4144731⟩,
  ⟨3885329,4144591⟩,
  ⟨3885181,4144451⟩,
  ⟨3885033,4144311⟩,
  ⟨3884884,4144171⟩,
  ⟨3884736,4144031⟩,
  ⟨3884588,4143891⟩,
  ⟨3884440,4143751⟩,
  ⟨3884292,4143612⟩,
  ⟨3884144,4143472⟩,
  ⟨3883996,4143332⟩,
  ⟨3883848,4143193⟩,
  ⟨3883700,4143053⟩,
  ⟨3883552,4142914⟩,
  ⟨3883404,4142774⟩,
  ⟨3883256,4142635⟩,
  ⟨3883108,4142495⟩,
  ⟨3882961,4142356⟩,
  ⟨3882813,4142216⟩,
  ⟨3882665,4142077⟩,
  ⟨3882518,4141938⟩,
  ⟨3882370,4141799⟩,
  ⟨3882223,4141659⟩
]

theorem screenA114500Block03264_03296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03264 screenA114500Boundary03296 screenA114500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3264 screenA114500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03296_03328 : List CellEndpoint := [
  ⟨3882075,4141520⟩,
  ⟨3881928,4141381⟩,
  ⟨3881780,4141242⟩,
  ⟨3881633,4141103⟩,
  ⟨3881485,4140964⟩,
  ⟨3881338,4140825⟩,
  ⟨3881191,4140686⟩,
  ⟨3881044,4140547⟩,
  ⟨3880897,4140408⟩,
  ⟨3880749,4140269⟩,
  ⟨3880602,4140131⟩,
  ⟨3880455,4139992⟩,
  ⟨3880308,4139853⟩,
  ⟨3880161,4139714⟩,
  ⟨3880014,4139576⟩,
  ⟨3879867,4139437⟩,
  ⟨3879720,4139299⟩,
  ⟨3879574,4139160⟩,
  ⟨3879427,4139022⟩,
  ⟨3879280,4138883⟩,
  ⟨3879133,4138745⟩,
  ⟨3878987,4138606⟩,
  ⟨3878840,4138468⟩,
  ⟨3878694,4138330⟩,
  ⟨3878547,4138191⟩,
  ⟨3878400,4138053⟩,
  ⟨3878254,4137915⟩,
  ⟨3878108,4137777⟩,
  ⟨3877961,4137639⟩,
  ⟨3877815,4137501⟩,
  ⟨3877668,4137363⟩,
  ⟨3877522,4137225⟩
]

theorem screenA114500Block03296_03328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03296 screenA114500Boundary03328 screenA114500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3296 screenA114500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03328_03360 : List CellEndpoint := [
  ⟨3877376,4137087⟩,
  ⟨3877230,4136949⟩,
  ⟨3877084,4136811⟩,
  ⟨3876937,4136673⟩,
  ⟨3876791,4136535⟩,
  ⟨3876645,4136397⟩,
  ⟨3876499,4136260⟩,
  ⟨3876353,4136122⟩,
  ⟨3876207,4135984⟩,
  ⟨3876062,4135847⟩,
  ⟨3875916,4135709⟩,
  ⟨3875770,4135571⟩,
  ⟨3875624,4135434⟩,
  ⟨3875478,4135296⟩,
  ⟨3875333,4135159⟩,
  ⟨3875187,4135022⟩,
  ⟨3875041,4134884⟩,
  ⟨3874896,4134747⟩,
  ⟨3874750,4134610⟩,
  ⟨3874605,4134472⟩,
  ⟨3874459,4134335⟩,
  ⟨3874314,4134198⟩,
  ⟨3874168,4134061⟩,
  ⟨3874023,4133924⟩,
  ⟨3873878,4133787⟩,
  ⟨3873732,4133650⟩,
  ⟨3873587,4133513⟩,
  ⟨3873442,4133376⟩,
  ⟨3873297,4133239⟩,
  ⟨3873152,4133102⟩,
  ⟨3873007,4132965⟩,
  ⟨3872862,4132828⟩
]

theorem screenA114500Block03328_03360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03328 screenA114500Boundary03360 screenA114500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3328 screenA114500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03360_03392 : List CellEndpoint := [
  ⟨3872717,4132691⟩,
  ⟨3872572,4132555⟩,
  ⟨3872427,4132418⟩,
  ⟨3872282,4132281⟩,
  ⟨3872137,4132145⟩,
  ⟨3871992,4132008⟩,
  ⟨3871847,4131871⟩,
  ⟨3871703,4131735⟩,
  ⟨3871558,4131598⟩,
  ⟨3871413,4131462⟩,
  ⟨3871269,4131325⟩,
  ⟨3871124,4131189⟩,
  ⟨3870980,4131053⟩,
  ⟨3870835,4130916⟩,
  ⟨3870691,4130780⟩,
  ⟨3870546,4130644⟩,
  ⟨3870402,4130508⟩,
  ⟨3870257,4130372⟩,
  ⟨3870113,4130235⟩,
  ⟨3869969,4130099⟩,
  ⟨3869825,4129963⟩,
  ⟨3869680,4129827⟩,
  ⟨3869536,4129691⟩,
  ⟨3869392,4129555⟩,
  ⟨3869248,4129419⟩,
  ⟨3869104,4129284⟩,
  ⟨3868960,4129148⟩,
  ⟨3868816,4129012⟩,
  ⟨3868672,4128876⟩,
  ⟨3868528,4128740⟩,
  ⟨3868384,4128605⟩,
  ⟨3868240,4128469⟩
]

theorem screenA114500Block03360_03392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03360 screenA114500Boundary03392 screenA114500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3360 screenA114500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03392_03424 : List CellEndpoint := [
  ⟨3868097,4128333⟩,
  ⟨3867953,4128198⟩,
  ⟨3867809,4128062⟩,
  ⟨3867665,4127927⟩,
  ⟨3867522,4127791⟩,
  ⟨3867378,4127656⟩,
  ⟨3867235,4127520⟩,
  ⟨3867091,4127385⟩,
  ⟨3866948,4127250⟩,
  ⟨3866804,4127114⟩,
  ⟨3866661,4126979⟩,
  ⟨3866517,4126844⟩,
  ⟨3866374,4126709⟩,
  ⟨3866231,4126574⟩,
  ⟨3866087,4126438⟩,
  ⟨3865944,4126303⟩,
  ⟨3865801,4126168⟩,
  ⟨3865658,4126033⟩,
  ⟨3865515,4125898⟩,
  ⟨3865372,4125763⟩,
  ⟨3865229,4125628⟩,
  ⟨3865086,4125494⟩,
  ⟨3864943,4125359⟩,
  ⟨3864800,4125224⟩,
  ⟨3864657,4125089⟩,
  ⟨3864514,4124954⟩,
  ⟨3864371,4124820⟩,
  ⟨3864228,4124685⟩,
  ⟨3864086,4124550⟩,
  ⟨3863943,4124416⟩,
  ⟨3863800,4124281⟩,
  ⟨3863658,4124147⟩
]

theorem screenA114500Block03392_03424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03392 screenA114500Boundary03424 screenA114500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3392 screenA114500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03424_03456 : List CellEndpoint := [
  ⟨3863515,4124012⟩,
  ⟨3863372,4123878⟩,
  ⟨3863230,4123743⟩,
  ⟨3863087,4123609⟩,
  ⟨3862945,4123475⟩,
  ⟨3862802,4123340⟩,
  ⟨3862660,4123206⟩,
  ⟨3862518,4123072⟩,
  ⟨3862375,4122938⟩,
  ⟨3862233,4122804⟩,
  ⟨3862091,4122669⟩,
  ⟨3861949,4122535⟩,
  ⟨3861807,4122401⟩,
  ⟨3861664,4122267⟩,
  ⟨3861522,4122133⟩,
  ⟨3861380,4121999⟩,
  ⟨3861238,4121865⟩,
  ⟨3861096,4121732⟩,
  ⟨3860954,4121598⟩,
  ⟨3860812,4121464⟩,
  ⟨3860671,4121330⟩,
  ⟨3860529,4121196⟩,
  ⟨3860387,4121063⟩,
  ⟨3860245,4120929⟩,
  ⟨3860104,4120795⟩,
  ⟨3859962,4120662⟩,
  ⟨3859820,4120528⟩,
  ⟨3859679,4120395⟩,
  ⟨3859537,4120261⟩,
  ⟨3859395,4120128⟩,
  ⟨3859254,4119994⟩,
  ⟨3859112,4119861⟩
]

theorem screenA114500Block03424_03456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03424 screenA114500Boundary03456 screenA114500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3424 screenA114500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03456_03488 : List CellEndpoint := [
  ⟨3858971,4119727⟩,
  ⟨3858830,4119594⟩,
  ⟨3858688,4119461⟩,
  ⟨3858547,4119328⟩,
  ⟨3858406,4119194⟩,
  ⟨3858264,4119061⟩,
  ⟨3858123,4118928⟩,
  ⟨3857982,4118795⟩,
  ⟨3857841,4118662⟩,
  ⟨3857700,4118529⟩,
  ⟨3857559,4118396⟩,
  ⟨3857418,4118263⟩,
  ⟨3857277,4118130⟩,
  ⟨3857136,4117997⟩,
  ⟨3856995,4117864⟩,
  ⟨3856854,4117731⟩,
  ⟨3856713,4117598⟩,
  ⟨3856572,4117466⟩,
  ⟨3856431,4117333⟩,
  ⟨3856291,4117200⟩,
  ⟨3856150,4117067⟩,
  ⟨3856009,4116935⟩,
  ⟨3855869,4116802⟩,
  ⟨3855728,4116670⟩,
  ⟨3855588,4116537⟩,
  ⟨3855447,4116405⟩,
  ⟨3855307,4116272⟩,
  ⟨3855166,4116140⟩,
  ⟨3855026,4116007⟩,
  ⟨3854885,4115875⟩,
  ⟨3854745,4115743⟩,
  ⟨3854605,4115610⟩
]

theorem screenA114500Block03456_03488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03456 screenA114500Boundary03488 screenA114500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3456 screenA114500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03488_03520 : List CellEndpoint := [
  ⟨3854464,4115478⟩,
  ⟨3854324,4115346⟩,
  ⟨3854184,4115214⟩,
  ⟨3854044,4115081⟩,
  ⟨3853904,4114949⟩,
  ⟨3853763,4114817⟩,
  ⟨3853623,4114685⟩,
  ⟨3853483,4114553⟩,
  ⟨3853343,4114421⟩,
  ⟨3853203,4114289⟩,
  ⟨3853063,4114157⟩,
  ⟨3852924,4114025⟩,
  ⟨3852784,4113893⟩,
  ⟨3852644,4113762⟩,
  ⟨3852504,4113630⟩,
  ⟨3852364,4113498⟩,
  ⟨3852225,4113366⟩,
  ⟨3852085,4113235⟩,
  ⟨3851945,4113103⟩,
  ⟨3851806,4112971⟩,
  ⟨3851666,4112840⟩,
  ⟨3851527,4112708⟩,
  ⟨3851387,4112577⟩,
  ⟨3851248,4112445⟩,
  ⟨3851108,4112314⟩,
  ⟨3850969,4112182⟩,
  ⟨3850829,4112051⟩,
  ⟨3850690,4111920⟩,
  ⟨3850551,4111788⟩,
  ⟨3850412,4111657⟩,
  ⟨3850272,4111526⟩,
  ⟨3850133,4111395⟩
]

theorem screenA114500Block03488_03520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03488 screenA114500Boundary03520 screenA114500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3488 screenA114500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03520_03552 : List CellEndpoint := [
  ⟨3849994,4111263⟩,
  ⟨3849855,4111132⟩,
  ⟨3849716,4111001⟩,
  ⟨3849577,4110870⟩,
  ⟨3849438,4110739⟩,
  ⟨3849299,4110608⟩,
  ⟨3849160,4110477⟩,
  ⟨3849021,4110346⟩,
  ⟨3848882,4110215⟩,
  ⟨3848743,4110084⟩,
  ⟨3848604,4109953⟩,
  ⟨3848466,4109823⟩,
  ⟨3848327,4109692⟩,
  ⟨3848188,4109561⟩,
  ⟨3848050,4109430⟩,
  ⟨3847911,4109300⟩,
  ⟨3847772,4109169⟩,
  ⟨3847634,4109038⟩,
  ⟨3847495,4108908⟩,
  ⟨3847357,4108777⟩,
  ⟨3847218,4108647⟩,
  ⟨3847080,4108516⟩,
  ⟨3846942,4108386⟩,
  ⟨3846803,4108255⟩,
  ⟨3846665,4108125⟩,
  ⟨3846527,4107995⟩,
  ⟨3846388,4107864⟩,
  ⟨3846250,4107734⟩,
  ⟨3846112,4107604⟩,
  ⟨3845974,4107474⟩,
  ⟨3845836,4107343⟩,
  ⟨3845698,4107213⟩
]

theorem screenA114500Block03520_03552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03520 screenA114500Boundary03552 screenA114500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3520 screenA114500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03552_03584 : List CellEndpoint := [
  ⟨3845560,4107083⟩,
  ⟨3845422,4106953⟩,
  ⟨3845284,4106823⟩,
  ⟨3845146,4106693⟩,
  ⟨3845008,4106563⟩,
  ⟨3844870,4106433⟩,
  ⟨3844732,4106303⟩,
  ⟨3844594,4106173⟩,
  ⟨3844457,4106043⟩,
  ⟨3844319,4105914⟩,
  ⟨3844181,4105784⟩,
  ⟨3844043,4105654⟩,
  ⟨3843906,4105524⟩,
  ⟨3843768,4105395⟩,
  ⟨3843631,4105265⟩,
  ⟨3843493,4105135⟩,
  ⟨3843356,4105006⟩,
  ⟨3843218,4104876⟩,
  ⟨3843081,4104747⟩,
  ⟨3842943,4104617⟩,
  ⟨3842806,4104488⟩,
  ⟨3842669,4104358⟩,
  ⟨3842531,4104229⟩,
  ⟨3842394,4104099⟩,
  ⟨3842257,4103970⟩,
  ⟨3842120,4103841⟩,
  ⟨3841983,4103712⟩,
  ⟨3841845,4103582⟩,
  ⟨3841708,4103453⟩,
  ⟨3841571,4103324⟩,
  ⟨3841434,4103195⟩,
  ⟨3841297,4103066⟩
]

theorem screenA114500Block03552_03584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03552 screenA114500Boundary03584 screenA114500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3552 screenA114500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03072_03136 : List CellEndpoint := screenA114500Rows03072_03104++screenA114500Rows03104_03136
theorem screenA114500Block03072_03136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary03136 screenA114500Rows03072_03136 :=
  screenA114500Block03072_03104.append screenA114500Block03104_03136

def screenA114500Rows03136_03200 : List CellEndpoint := screenA114500Rows03136_03168++screenA114500Rows03168_03200
theorem screenA114500Block03136_03200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03136 screenA114500Boundary03200 screenA114500Rows03136_03200 :=
  screenA114500Block03136_03168.append screenA114500Block03168_03200

def screenA114500Rows03072_03200 : List CellEndpoint := screenA114500Rows03072_03136++screenA114500Rows03136_03200
theorem screenA114500Block03072_03200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary03200 screenA114500Rows03072_03200 :=
  screenA114500Block03072_03136.append screenA114500Block03136_03200

def screenA114500Rows03200_03264 : List CellEndpoint := screenA114500Rows03200_03232++screenA114500Rows03232_03264
theorem screenA114500Block03200_03264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03200 screenA114500Boundary03264 screenA114500Rows03200_03264 :=
  screenA114500Block03200_03232.append screenA114500Block03232_03264

def screenA114500Rows03264_03328 : List CellEndpoint := screenA114500Rows03264_03296++screenA114500Rows03296_03328
theorem screenA114500Block03264_03328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03264 screenA114500Boundary03328 screenA114500Rows03264_03328 :=
  screenA114500Block03264_03296.append screenA114500Block03296_03328

def screenA114500Rows03200_03328 : List CellEndpoint := screenA114500Rows03200_03264++screenA114500Rows03264_03328
theorem screenA114500Block03200_03328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03200 screenA114500Boundary03328 screenA114500Rows03200_03328 :=
  screenA114500Block03200_03264.append screenA114500Block03264_03328

def screenA114500Rows03072_03328 : List CellEndpoint := screenA114500Rows03072_03200++screenA114500Rows03200_03328
theorem screenA114500Block03072_03328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary03328 screenA114500Rows03072_03328 :=
  screenA114500Block03072_03200.append screenA114500Block03200_03328

def screenA114500Rows03328_03392 : List CellEndpoint := screenA114500Rows03328_03360++screenA114500Rows03360_03392
theorem screenA114500Block03328_03392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03328 screenA114500Boundary03392 screenA114500Rows03328_03392 :=
  screenA114500Block03328_03360.append screenA114500Block03360_03392

def screenA114500Rows03392_03456 : List CellEndpoint := screenA114500Rows03392_03424++screenA114500Rows03424_03456
theorem screenA114500Block03392_03456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03392 screenA114500Boundary03456 screenA114500Rows03392_03456 :=
  screenA114500Block03392_03424.append screenA114500Block03424_03456

def screenA114500Rows03328_03456 : List CellEndpoint := screenA114500Rows03328_03392++screenA114500Rows03392_03456
theorem screenA114500Block03328_03456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03328 screenA114500Boundary03456 screenA114500Rows03328_03456 :=
  screenA114500Block03328_03392.append screenA114500Block03392_03456

def screenA114500Rows03456_03520 : List CellEndpoint := screenA114500Rows03456_03488++screenA114500Rows03488_03520
theorem screenA114500Block03456_03520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03456 screenA114500Boundary03520 screenA114500Rows03456_03520 :=
  screenA114500Block03456_03488.append screenA114500Block03488_03520

def screenA114500Rows03520_03584 : List CellEndpoint := screenA114500Rows03520_03552++screenA114500Rows03552_03584
theorem screenA114500Block03520_03584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03520 screenA114500Boundary03584 screenA114500Rows03520_03584 :=
  screenA114500Block03520_03552.append screenA114500Block03552_03584

def screenA114500Rows03456_03584 : List CellEndpoint := screenA114500Rows03456_03520++screenA114500Rows03520_03584
theorem screenA114500Block03456_03584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03456 screenA114500Boundary03584 screenA114500Rows03456_03584 :=
  screenA114500Block03456_03520.append screenA114500Block03520_03584

def screenA114500Rows03328_03584 : List CellEndpoint := screenA114500Rows03328_03456++screenA114500Rows03456_03584
theorem screenA114500Block03328_03584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03328 screenA114500Boundary03584 screenA114500Rows03328_03584 :=
  screenA114500Block03328_03456.append screenA114500Block03456_03584

def screenA114500Rows03072_03584 : List CellEndpoint := screenA114500Rows03072_03328++screenA114500Rows03328_03584
theorem screenA114500Block03072_03584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary03584 screenA114500Rows03072_03584 :=
  screenA114500Block03072_03328.append screenA114500Block03328_03584

end V8.RealModel.ScreenGrid
