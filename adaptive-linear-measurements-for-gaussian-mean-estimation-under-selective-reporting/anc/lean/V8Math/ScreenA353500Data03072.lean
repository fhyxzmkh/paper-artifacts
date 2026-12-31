import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows03072_03104 : List CellEndpoint := [
  ⟨4194783,4437562⟩,
  ⟨4194635,4437422⟩,
  ⟨4194488,4437282⟩,
  ⟨4194341,4437142⟩,
  ⟨4194193,4437002⟩,
  ⟨4194046,4436862⟩,
  ⟨4193899,4436722⟩,
  ⟨4193751,4436582⟩,
  ⟨4193604,4436442⟩,
  ⟨4193457,4436302⟩,
  ⟨4193310,4436162⟩,
  ⟨4193163,4436023⟩,
  ⟨4193016,4435883⟩,
  ⟨4192869,4435743⟩,
  ⟨4192722,4435604⟩,
  ⟨4192575,4435464⟩,
  ⟨4192428,4435325⟩,
  ⟨4192281,4435185⟩,
  ⟨4192134,4435046⟩,
  ⟨4191988,4434906⟩,
  ⟨4191841,4434767⟩,
  ⟨4191694,4434628⟩,
  ⟨4191548,4434488⟩,
  ⟨4191401,4434349⟩,
  ⟨4191255,4434210⟩,
  ⟨4191108,4434071⟩,
  ⟨4190962,4433931⟩,
  ⟨4190815,4433792⟩,
  ⟨4190669,4433653⟩,
  ⟨4190523,4433514⟩,
  ⟨4190376,4433375⟩,
  ⟨4190230,4433236⟩
]

theorem screenA353500Block03072_03104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary03104 screenA353500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3072 screenA353500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03104_03136 : List CellEndpoint := [
  ⟨4190084,4433098⟩,
  ⟨4189938,4432959⟩,
  ⟨4189792,4432820⟩,
  ⟨4189646,4432681⟩,
  ⟨4189500,4432542⟩,
  ⟨4189354,4432404⟩,
  ⟨4189208,4432265⟩,
  ⟨4189062,4432127⟩,
  ⟨4188916,4431988⟩,
  ⟨4188770,4431849⟩,
  ⟨4188625,4431711⟩,
  ⟨4188479,4431573⟩,
  ⟨4188333,4431434⟩,
  ⟨4188188,4431296⟩,
  ⟨4188042,4431157⟩,
  ⟨4187897,4431019⟩,
  ⟨4187751,4430881⟩,
  ⟨4187606,4430743⟩,
  ⟨4187460,4430605⟩,
  ⟨4187315,4430466⟩,
  ⟨4187169,4430328⟩,
  ⟨4187024,4430190⟩,
  ⟨4186879,4430052⟩,
  ⟨4186734,4429914⟩,
  ⟨4186589,4429777⟩,
  ⟨4186443,4429639⟩,
  ⟨4186298,4429501⟩,
  ⟨4186153,4429363⟩,
  ⟨4186008,4429225⟩,
  ⟨4185863,4429088⟩,
  ⟨4185718,4428950⟩,
  ⟨4185574,4428812⟩
]

theorem screenA353500Block03104_03136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03104 screenA353500Boundary03136 screenA353500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3104 screenA353500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03136_03168 : List CellEndpoint := [
  ⟨4185429,4428675⟩,
  ⟨4185284,4428537⟩,
  ⟨4185139,4428400⟩,
  ⟨4184994,4428262⟩,
  ⟨4184850,4428125⟩,
  ⟨4184705,4427987⟩,
  ⟨4184561,4427850⟩,
  ⟨4184416,4427713⟩,
  ⟨4184272,4427575⟩,
  ⟨4184127,4427438⟩,
  ⟨4183983,4427301⟩,
  ⟨4183838,4427164⟩,
  ⟨4183694,4427027⟩,
  ⟨4183550,4426890⟩,
  ⟨4183405,4426753⟩,
  ⟨4183261,4426616⟩,
  ⟨4183117,4426479⟩,
  ⟨4182973,4426342⟩,
  ⟨4182829,4426205⟩,
  ⟨4182685,4426068⟩,
  ⟨4182541,4425931⟩,
  ⟨4182397,4425794⟩,
  ⟨4182253,4425658⟩,
  ⟨4182109,4425521⟩,
  ⟨4181965,4425384⟩,
  ⟨4181821,4425248⟩,
  ⟨4181678,4425111⟩,
  ⟨4181534,4424975⟩,
  ⟨4181390,4424838⟩,
  ⟨4181247,4424702⟩,
  ⟨4181103,4424565⟩,
  ⟨4180959,4424429⟩
]

theorem screenA353500Block03136_03168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03136 screenA353500Boundary03168 screenA353500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3136 screenA353500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03168_03200 : List CellEndpoint := [
  ⟨4180816,4424293⟩,
  ⟨4180673,4424156⟩,
  ⟨4180529,4424020⟩,
  ⟨4180386,4423884⟩,
  ⟨4180242,4423748⟩,
  ⟨4180099,4423612⟩,
  ⟨4179956,4423476⟩,
  ⟨4179813,4423340⟩,
  ⟨4179669,4423203⟩,
  ⟨4179526,4423068⟩,
  ⟨4179383,4422932⟩,
  ⟨4179240,4422796⟩,
  ⟨4179097,4422660⟩,
  ⟨4178954,4422524⟩,
  ⟨4178811,4422388⟩,
  ⟨4178668,4422252⟩,
  ⟨4178525,4422117⟩,
  ⟨4178382,4421981⟩,
  ⟨4178240,4421846⟩,
  ⟨4178097,4421710⟩,
  ⟨4177954,4421574⟩,
  ⟨4177812,4421439⟩,
  ⟨4177669,4421303⟩,
  ⟨4177526,4421168⟩,
  ⟨4177384,4421033⟩,
  ⟨4177241,4420897⟩,
  ⟨4177099,4420762⟩,
  ⟨4176956,4420627⟩,
  ⟨4176814,4420491⟩,
  ⟨4176672,4420356⟩,
  ⟨4176529,4420221⟩,
  ⟨4176387,4420086⟩
]

theorem screenA353500Block03168_03200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03168 screenA353500Boundary03200 screenA353500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3168 screenA353500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03200_03232 : List CellEndpoint := [
  ⟨4176245,4419951⟩,
  ⟨4176103,4419816⟩,
  ⟨4175961,4419681⟩,
  ⟨4175819,4419546⟩,
  ⟨4175677,4419411⟩,
  ⟨4175535,4419276⟩,
  ⟨4175393,4419141⟩,
  ⟨4175251,4419006⟩,
  ⟨4175109,4418872⟩,
  ⟨4174967,4418737⟩,
  ⟨4174825,4418602⟩,
  ⟨4174683,4418467⟩,
  ⟨4174541,4418333⟩,
  ⟨4174400,4418198⟩,
  ⟨4174258,4418064⟩,
  ⟨4174117,4417929⟩,
  ⟨4173975,4417795⟩,
  ⟨4173833,4417660⟩,
  ⟨4173692,4417526⟩,
  ⟨4173550,4417392⟩,
  ⟨4173409,4417257⟩,
  ⟨4173268,4417123⟩,
  ⟨4173126,4416989⟩,
  ⟨4172985,4416854⟩,
  ⟨4172844,4416720⟩,
  ⟨4172702,4416586⟩,
  ⟨4172561,4416452⟩,
  ⟨4172420,4416318⟩,
  ⟨4172279,4416184⟩,
  ⟨4172138,4416050⟩,
  ⟨4171997,4415916⟩,
  ⟨4171856,4415782⟩
]

theorem screenA353500Block03200_03232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03200 screenA353500Boundary03232 screenA353500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3200 screenA353500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03232_03264 : List CellEndpoint := [
  ⟨4171715,4415648⟩,
  ⟨4171574,4415514⟩,
  ⟨4171433,4415381⟩,
  ⟨4171292,4415247⟩,
  ⟨4171152,4415113⟩,
  ⟨4171011,4414980⟩,
  ⟨4170870,4414846⟩,
  ⟨4170729,4414712⟩,
  ⟨4170589,4414579⟩,
  ⟨4170448,4414445⟩,
  ⟨4170308,4414312⟩,
  ⟨4170167,4414178⟩,
  ⟨4170027,4414045⟩,
  ⟨4169886,4413911⟩,
  ⟨4169746,4413778⟩,
  ⟨4169605,4413645⟩,
  ⟨4169465,4413512⟩,
  ⟨4169325,4413378⟩,
  ⟨4169185,4413245⟩,
  ⟨4169044,4413112⟩,
  ⟨4168904,4412979⟩,
  ⟨4168764,4412846⟩,
  ⟨4168624,4412713⟩,
  ⟨4168484,4412580⟩,
  ⟨4168344,4412447⟩,
  ⟨4168204,4412314⟩,
  ⟨4168064,4412181⟩,
  ⟨4167924,4412048⟩,
  ⟨4167784,4411915⟩,
  ⟨4167644,4411783⟩,
  ⟨4167505,4411650⟩,
  ⟨4167365,4411517⟩
]

theorem screenA353500Block03232_03264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03232 screenA353500Boundary03264 screenA353500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3232 screenA353500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03264_03296 : List CellEndpoint := [
  ⟨4167225,4411384⟩,
  ⟨4167086,4411252⟩,
  ⟨4166946,4411119⟩,
  ⟨4166806,4410987⟩,
  ⟨4166667,4410854⟩,
  ⟨4166527,4410722⟩,
  ⟨4166388,4410589⟩,
  ⟨4166248,4410457⟩,
  ⟨4166109,4410324⟩,
  ⟨4165970,4410192⟩,
  ⟨4165830,4410060⟩,
  ⟨4165691,4409927⟩,
  ⟨4165552,4409795⟩,
  ⟨4165413,4409663⟩,
  ⟨4165273,4409531⟩,
  ⟨4165134,4409399⟩,
  ⟨4164995,4409267⟩,
  ⟨4164856,4409135⟩,
  ⟨4164717,4409003⟩,
  ⟨4164578,4408871⟩,
  ⟨4164439,4408739⟩,
  ⟨4164300,4408607⟩,
  ⟨4164161,4408475⟩,
  ⟨4164023,4408343⟩,
  ⟨4163884,4408211⟩,
  ⟨4163745,4408080⟩,
  ⟨4163606,4407948⟩,
  ⟨4163468,4407816⟩,
  ⟨4163329,4407685⟩,
  ⟨4163190,4407553⟩,
  ⟨4163052,4407421⟩,
  ⟨4162913,4407290⟩
]

theorem screenA353500Block03264_03296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03264 screenA353500Boundary03296 screenA353500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3264 screenA353500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03296_03328 : List CellEndpoint := [
  ⟨4162775,4407158⟩,
  ⟨4162636,4407027⟩,
  ⟨4162498,4406895⟩,
  ⟨4162360,4406764⟩,
  ⟨4162221,4406633⟩,
  ⟨4162083,4406501⟩,
  ⟨4161945,4406370⟩,
  ⟨4161807,4406239⟩,
  ⟨4161668,4406108⟩,
  ⟨4161530,4405977⟩,
  ⟨4161392,4405845⟩,
  ⟨4161254,4405714⟩,
  ⟨4161116,4405583⟩,
  ⟨4160978,4405452⟩,
  ⟨4160840,4405321⟩,
  ⟨4160702,4405190⟩,
  ⟨4160564,4405059⟩,
  ⟨4160426,4404928⟩,
  ⟨4160289,4404798⟩,
  ⟨4160151,4404667⟩,
  ⟨4160013,4404536⟩,
  ⟨4159875,4404405⟩,
  ⟨4159738,4404275⟩,
  ⟨4159600,4404144⟩,
  ⟨4159463,4404013⟩,
  ⟨4159325,4403883⟩,
  ⟨4159188,4403752⟩,
  ⟨4159050,4403622⟩,
  ⟨4158913,4403491⟩,
  ⟨4158775,4403361⟩,
  ⟨4158638,4403230⟩,
  ⟨4158501,4403100⟩
]

theorem screenA353500Block03296_03328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03296 screenA353500Boundary03328 screenA353500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3296 screenA353500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03328_03360 : List CellEndpoint := [
  ⟨4158363,4402969⟩,
  ⟨4158226,4402839⟩,
  ⟨4158089,4402709⟩,
  ⟨4157952,4402579⟩,
  ⟨4157815,4402448⟩,
  ⟨4157677,4402318⟩,
  ⟨4157540,4402188⟩,
  ⟨4157403,4402058⟩,
  ⟨4157266,4401928⟩,
  ⟨4157129,4401798⟩,
  ⟨4156992,4401668⟩,
  ⟨4156856,4401538⟩,
  ⟨4156719,4401408⟩,
  ⟨4156582,4401278⟩,
  ⟨4156445,4401148⟩,
  ⟨4156308,4401019⟩,
  ⟨4156172,4400889⟩,
  ⟨4156035,4400759⟩,
  ⟨4155899,4400629⟩,
  ⟨4155762,4400500⟩,
  ⟨4155625,4400370⟩,
  ⟨4155489,4400240⟩,
  ⟨4155352,4400111⟩,
  ⟨4155216,4399981⟩,
  ⟨4155080,4399852⟩,
  ⟨4154943,4399722⟩,
  ⟨4154807,4399593⟩,
  ⟨4154671,4399464⟩,
  ⟨4154534,4399334⟩,
  ⟨4154398,4399205⟩,
  ⟨4154262,4399076⟩,
  ⟨4154126,4398946⟩
]

theorem screenA353500Block03328_03360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03328 screenA353500Boundary03360 screenA353500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3328 screenA353500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03360_03392 : List CellEndpoint := [
  ⟨4153990,4398817⟩,
  ⟨4153854,4398688⟩,
  ⟨4153718,4398559⟩,
  ⟨4153582,4398430⟩,
  ⟨4153446,4398301⟩,
  ⟨4153310,4398172⟩,
  ⟨4153174,4398043⟩,
  ⟨4153038,4397914⟩,
  ⟨4152902,4397785⟩,
  ⟨4152766,4397656⟩,
  ⟨4152631,4397527⟩,
  ⟨4152495,4397398⟩,
  ⟨4152359,4397269⟩,
  ⟨4152224,4397140⟩,
  ⟨4152088,4397012⟩,
  ⟨4151952,4396883⟩,
  ⟨4151817,4396754⟩,
  ⟨4151681,4396626⟩,
  ⟨4151546,4396497⟩,
  ⟨4151411,4396369⟩,
  ⟨4151275,4396240⟩,
  ⟨4151140,4396112⟩,
  ⟨4151005,4395983⟩,
  ⟨4150869,4395855⟩,
  ⟨4150734,4395726⟩,
  ⟨4150599,4395598⟩,
  ⟨4150464,4395470⟩,
  ⟨4150329,4395341⟩,
  ⟨4150193,4395213⟩,
  ⟨4150058,4395085⟩,
  ⟨4149923,4394957⟩,
  ⟨4149788,4394829⟩
]

theorem screenA353500Block03360_03392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03360 screenA353500Boundary03392 screenA353500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3360 screenA353500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03392_03424 : List CellEndpoint := [
  ⟨4149653,4394701⟩,
  ⟨4149518,4394572⟩,
  ⟨4149384,4394444⟩,
  ⟨4149249,4394316⟩,
  ⟨4149114,4394188⟩,
  ⟨4148979,4394060⟩,
  ⟨4148844,4393933⟩,
  ⟨4148710,4393805⟩,
  ⟨4148575,4393677⟩,
  ⟨4148440,4393549⟩,
  ⟨4148306,4393421⟩,
  ⟨4148171,4393294⟩,
  ⟨4148037,4393166⟩,
  ⟨4147902,4393038⟩,
  ⟨4147768,4392911⟩,
  ⟨4147633,4392783⟩,
  ⟨4147499,4392655⟩,
  ⟨4147365,4392528⟩,
  ⟨4147230,4392400⟩,
  ⟨4147096,4392273⟩,
  ⟨4146962,4392146⟩,
  ⟨4146828,4392018⟩,
  ⟨4146693,4391891⟩,
  ⟨4146559,4391763⟩,
  ⟨4146425,4391636⟩,
  ⟨4146291,4391509⟩,
  ⟨4146157,4391382⟩,
  ⟨4146023,4391255⟩,
  ⟨4145889,4391127⟩,
  ⟨4145755,4391000⟩,
  ⟨4145621,4390873⟩,
  ⟨4145488,4390746⟩
]

theorem screenA353500Block03392_03424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03392 screenA353500Boundary03424 screenA353500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3392 screenA353500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03424_03456 : List CellEndpoint := [
  ⟨4145354,4390619⟩,
  ⟨4145220,4390492⟩,
  ⟨4145086,4390365⟩,
  ⟨4144953,4390238⟩,
  ⟨4144819,4390111⟩,
  ⟨4144685,4389985⟩,
  ⟨4144552,4389858⟩,
  ⟨4144418,4389731⟩,
  ⟨4144284,4389604⟩,
  ⟨4144151,4389477⟩,
  ⟨4144018,4389351⟩,
  ⟨4143884,4389224⟩,
  ⟨4143751,4389098⟩,
  ⟨4143617,4388971⟩,
  ⟨4143484,4388844⟩,
  ⟨4143351,4388718⟩,
  ⟨4143217,4388591⟩,
  ⟨4143084,4388465⟩,
  ⟨4142951,4388339⟩,
  ⟨4142818,4388212⟩,
  ⟨4142685,4388086⟩,
  ⟨4142552,4387959⟩,
  ⟨4142419,4387833⟩,
  ⟨4142286,4387707⟩,
  ⟨4142153,4387581⟩,
  ⟨4142020,4387455⟩,
  ⟨4141887,4387328⟩,
  ⟨4141754,4387202⟩,
  ⟨4141621,4387076⟩,
  ⟨4141488,4386950⟩,
  ⟨4141356,4386824⟩,
  ⟨4141223,4386698⟩
]

theorem screenA353500Block03424_03456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03424 screenA353500Boundary03456 screenA353500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3424 screenA353500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03456_03488 : List CellEndpoint := [
  ⟨4141090,4386572⟩,
  ⟨4140957,4386446⟩,
  ⟨4140825,4386320⟩,
  ⟨4140692,4386195⟩,
  ⟨4140560,4386069⟩,
  ⟨4140427,4385943⟩,
  ⟨4140295,4385817⟩,
  ⟨4140162,4385692⟩,
  ⟨4140030,4385566⟩,
  ⟨4139897,4385440⟩,
  ⟨4139765,4385315⟩,
  ⟨4139633,4385189⟩,
  ⟨4139500,4385063⟩,
  ⟨4139368,4384938⟩,
  ⟨4139236,4384812⟩,
  ⟨4139104,4384687⟩,
  ⟨4138972,4384562⟩,
  ⟨4138839,4384436⟩,
  ⟨4138707,4384311⟩,
  ⟨4138575,4384185⟩,
  ⟨4138443,4384060⟩,
  ⟨4138311,4383935⟩,
  ⟨4138179,4383810⟩,
  ⟨4138047,4383685⟩,
  ⟨4137916,4383559⟩,
  ⟨4137784,4383434⟩,
  ⟨4137652,4383309⟩,
  ⟨4137520,4383184⟩,
  ⟨4137388,4383059⟩,
  ⟨4137257,4382934⟩,
  ⟨4137125,4382809⟩,
  ⟨4136993,4382684⟩
]

theorem screenA353500Block03456_03488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03456 screenA353500Boundary03488 screenA353500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3456 screenA353500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03488_03520 : List CellEndpoint := [
  ⟨4136862,4382559⟩,
  ⟨4136730,4382434⟩,
  ⟨4136599,4382310⟩,
  ⟨4136467,4382185⟩,
  ⟨4136336,4382060⟩,
  ⟨4136204,4381935⟩,
  ⟨4136073,4381811⟩,
  ⟨4135942,4381686⟩,
  ⟨4135810,4381561⟩,
  ⟨4135679,4381437⟩,
  ⟨4135548,4381312⟩,
  ⟨4135416,4381188⟩,
  ⟨4135285,4381063⟩,
  ⟨4135154,4380939⟩,
  ⟨4135023,4380814⟩,
  ⟨4134892,4380690⟩,
  ⟨4134761,4380565⟩,
  ⟨4134630,4380441⟩,
  ⟨4134499,4380317⟩,
  ⟨4134368,4380192⟩,
  ⟨4134237,4380068⟩,
  ⟨4134106,4379944⟩,
  ⟨4133975,4379820⟩,
  ⟨4133844,4379696⟩,
  ⟨4133713,4379571⟩,
  ⟨4133583,4379447⟩,
  ⟨4133452,4379323⟩,
  ⟨4133321,4379199⟩,
  ⟨4133191,4379075⟩,
  ⟨4133060,4378951⟩,
  ⟨4132929,4378827⟩,
  ⟨4132799,4378704⟩
]

theorem screenA353500Block03488_03520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03488 screenA353500Boundary03520 screenA353500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3488 screenA353500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03520_03552 : List CellEndpoint := [
  ⟨4132668,4378580⟩,
  ⟨4132538,4378456⟩,
  ⟨4132407,4378332⟩,
  ⟨4132277,4378208⟩,
  ⟨4132146,4378085⟩,
  ⟨4132016,4377961⟩,
  ⟨4131886,4377837⟩,
  ⟨4131755,4377714⟩,
  ⟨4131625,4377590⟩,
  ⟨4131495,4377466⟩,
  ⟨4131365,4377343⟩,
  ⟨4131235,4377219⟩,
  ⟨4131104,4377096⟩,
  ⟨4130974,4376972⟩,
  ⟨4130844,4376849⟩,
  ⟨4130714,4376726⟩,
  ⟨4130584,4376602⟩,
  ⟨4130454,4376479⟩,
  ⟨4130324,4376356⟩,
  ⟨4130194,4376232⟩,
  ⟨4130065,4376109⟩,
  ⟨4129935,4375986⟩,
  ⟨4129805,4375863⟩,
  ⟨4129675,4375740⟩,
  ⟨4129545,4375616⟩,
  ⟨4129416,4375493⟩,
  ⟨4129286,4375370⟩,
  ⟨4129156,4375247⟩,
  ⟨4129027,4375124⟩,
  ⟨4128897,4375001⟩,
  ⟨4128768,4374879⟩,
  ⟨4128638,4374756⟩
]

theorem screenA353500Block03520_03552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03520 screenA353500Boundary03552 screenA353500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3520 screenA353500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03552_03584 : List CellEndpoint := [
  ⟨4128509,4374633⟩,
  ⟨4128379,4374510⟩,
  ⟨4128250,4374387⟩,
  ⟨4128121,4374264⟩,
  ⟨4127991,4374142⟩,
  ⟨4127862,4374019⟩,
  ⟨4127733,4373896⟩,
  ⟨4127603,4373774⟩,
  ⟨4127474,4373651⟩,
  ⟨4127345,4373529⟩,
  ⟨4127216,4373406⟩,
  ⟨4127087,4373284⟩,
  ⟨4126958,4373161⟩,
  ⟨4126829,4373039⟩,
  ⟨4126700,4372916⟩,
  ⟨4126571,4372794⟩,
  ⟨4126442,4372671⟩,
  ⟨4126313,4372549⟩,
  ⟨4126184,4372427⟩,
  ⟨4126055,4372305⟩,
  ⟨4125926,4372182⟩,
  ⟨4125797,4372060⟩,
  ⟨4125669,4371938⟩,
  ⟨4125540,4371816⟩,
  ⟨4125411,4371694⟩,
  ⟨4125283,4371572⟩,
  ⟨4125154,4371450⟩,
  ⟨4125025,4371328⟩,
  ⟨4124897,4371206⟩,
  ⟨4124768,4371084⟩,
  ⟨4124640,4370962⟩,
  ⟨4124511,4370840⟩
]

theorem screenA353500Block03552_03584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03552 screenA353500Boundary03584 screenA353500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3552 screenA353500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03072_03136 : List CellEndpoint := screenA353500Rows03072_03104++screenA353500Rows03104_03136
theorem screenA353500Block03072_03136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary03136 screenA353500Rows03072_03136 :=
  screenA353500Block03072_03104.append screenA353500Block03104_03136

def screenA353500Rows03136_03200 : List CellEndpoint := screenA353500Rows03136_03168++screenA353500Rows03168_03200
theorem screenA353500Block03136_03200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03136 screenA353500Boundary03200 screenA353500Rows03136_03200 :=
  screenA353500Block03136_03168.append screenA353500Block03168_03200

def screenA353500Rows03072_03200 : List CellEndpoint := screenA353500Rows03072_03136++screenA353500Rows03136_03200
theorem screenA353500Block03072_03200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary03200 screenA353500Rows03072_03200 :=
  screenA353500Block03072_03136.append screenA353500Block03136_03200

def screenA353500Rows03200_03264 : List CellEndpoint := screenA353500Rows03200_03232++screenA353500Rows03232_03264
theorem screenA353500Block03200_03264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03200 screenA353500Boundary03264 screenA353500Rows03200_03264 :=
  screenA353500Block03200_03232.append screenA353500Block03232_03264

def screenA353500Rows03264_03328 : List CellEndpoint := screenA353500Rows03264_03296++screenA353500Rows03296_03328
theorem screenA353500Block03264_03328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03264 screenA353500Boundary03328 screenA353500Rows03264_03328 :=
  screenA353500Block03264_03296.append screenA353500Block03296_03328

def screenA353500Rows03200_03328 : List CellEndpoint := screenA353500Rows03200_03264++screenA353500Rows03264_03328
theorem screenA353500Block03200_03328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03200 screenA353500Boundary03328 screenA353500Rows03200_03328 :=
  screenA353500Block03200_03264.append screenA353500Block03264_03328

def screenA353500Rows03072_03328 : List CellEndpoint := screenA353500Rows03072_03200++screenA353500Rows03200_03328
theorem screenA353500Block03072_03328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary03328 screenA353500Rows03072_03328 :=
  screenA353500Block03072_03200.append screenA353500Block03200_03328

def screenA353500Rows03328_03392 : List CellEndpoint := screenA353500Rows03328_03360++screenA353500Rows03360_03392
theorem screenA353500Block03328_03392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03328 screenA353500Boundary03392 screenA353500Rows03328_03392 :=
  screenA353500Block03328_03360.append screenA353500Block03360_03392

def screenA353500Rows03392_03456 : List CellEndpoint := screenA353500Rows03392_03424++screenA353500Rows03424_03456
theorem screenA353500Block03392_03456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03392 screenA353500Boundary03456 screenA353500Rows03392_03456 :=
  screenA353500Block03392_03424.append screenA353500Block03424_03456

def screenA353500Rows03328_03456 : List CellEndpoint := screenA353500Rows03328_03392++screenA353500Rows03392_03456
theorem screenA353500Block03328_03456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03328 screenA353500Boundary03456 screenA353500Rows03328_03456 :=
  screenA353500Block03328_03392.append screenA353500Block03392_03456

def screenA353500Rows03456_03520 : List CellEndpoint := screenA353500Rows03456_03488++screenA353500Rows03488_03520
theorem screenA353500Block03456_03520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03456 screenA353500Boundary03520 screenA353500Rows03456_03520 :=
  screenA353500Block03456_03488.append screenA353500Block03488_03520

def screenA353500Rows03520_03584 : List CellEndpoint := screenA353500Rows03520_03552++screenA353500Rows03552_03584
theorem screenA353500Block03520_03584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03520 screenA353500Boundary03584 screenA353500Rows03520_03584 :=
  screenA353500Block03520_03552.append screenA353500Block03552_03584

def screenA353500Rows03456_03584 : List CellEndpoint := screenA353500Rows03456_03520++screenA353500Rows03520_03584
theorem screenA353500Block03456_03584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03456 screenA353500Boundary03584 screenA353500Rows03456_03584 :=
  screenA353500Block03456_03520.append screenA353500Block03520_03584

def screenA353500Rows03328_03584 : List CellEndpoint := screenA353500Rows03328_03456++screenA353500Rows03456_03584
theorem screenA353500Block03328_03584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03328 screenA353500Boundary03584 screenA353500Rows03328_03584 :=
  screenA353500Block03328_03456.append screenA353500Block03456_03584

def screenA353500Rows03072_03584 : List CellEndpoint := screenA353500Rows03072_03328++screenA353500Rows03328_03584
theorem screenA353500Block03072_03584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary03584 screenA353500Rows03072_03584 :=
  screenA353500Block03072_03328.append screenA353500Block03328_03584

end V8.RealModel.ScreenGrid
