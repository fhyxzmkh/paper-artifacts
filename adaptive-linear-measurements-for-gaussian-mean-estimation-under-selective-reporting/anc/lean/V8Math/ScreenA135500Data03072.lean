import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows03072_03104 : List CellEndpoint := [
  ⟨3959910,4215018⟩,
  ⟨3959755,4214871⟩,
  ⟨3959599,4214724⟩,
  ⟨3959444,4214577⟩,
  ⟨3959289,4214430⟩,
  ⟨3959133,4214284⟩,
  ⟨3958978,4214137⟩,
  ⟨3958823,4213990⟩,
  ⟨3958668,4213844⟩,
  ⟨3958513,4213697⟩,
  ⟨3958358,4213551⟩,
  ⟨3958203,4213404⟩,
  ⟨3958048,4213258⟩,
  ⟨3957893,4213111⟩,
  ⟨3957738,4212965⟩,
  ⟨3957584,4212819⟩,
  ⟨3957429,4212672⟩,
  ⟨3957274,4212526⟩,
  ⟨3957120,4212380⟩,
  ⟨3956965,4212234⟩,
  ⟨3956810,4212088⟩,
  ⟨3956656,4211942⟩,
  ⟨3956501,4211796⟩,
  ⟨3956347,4211650⟩,
  ⟨3956193,4211504⟩,
  ⟨3956038,4211358⟩,
  ⟨3955884,4211212⟩,
  ⟨3955730,4211066⟩,
  ⟨3955576,4210921⟩,
  ⟨3955421,4210775⟩,
  ⟨3955267,4210629⟩,
  ⟨3955113,4210484⟩
]

theorem screenA135500Block03072_03104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary03104 screenA135500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3072 screenA135500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03104_03136 : List CellEndpoint := [
  ⟨3954959,4210338⟩,
  ⟨3954805,4210192⟩,
  ⟨3954651,4210047⟩,
  ⟨3954497,4209901⟩,
  ⟨3954344,4209756⟩,
  ⟨3954190,4209611⟩,
  ⟨3954036,4209465⟩,
  ⟨3953882,4209320⟩,
  ⟨3953729,4209175⟩,
  ⟨3953575,4209030⟩,
  ⟨3953421,4208884⟩,
  ⟨3953268,4208739⟩,
  ⟨3953114,4208594⟩,
  ⟨3952961,4208449⟩,
  ⟨3952807,4208304⟩,
  ⟨3952654,4208159⟩,
  ⟨3952501,4208014⟩,
  ⟨3952348,4207869⟩,
  ⟨3952194,4207725⟩,
  ⟨3952041,4207580⟩,
  ⟨3951888,4207435⟩,
  ⟨3951735,4207290⟩,
  ⟨3951582,4207146⟩,
  ⟨3951429,4207001⟩,
  ⟨3951276,4206857⟩,
  ⟨3951123,4206712⟩,
  ⟨3950970,4206568⟩,
  ⟨3950817,4206423⟩,
  ⟨3950664,4206279⟩,
  ⟨3950512,4206134⟩,
  ⟨3950359,4205990⟩,
  ⟨3950206,4205846⟩
]

theorem screenA135500Block03104_03136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03104 screenA135500Boundary03136 screenA135500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3104 screenA135500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03136_03168 : List CellEndpoint := [
  ⟨3950054,4205701⟩,
  ⟨3949901,4205557⟩,
  ⟨3949749,4205413⟩,
  ⟨3949596,4205269⟩,
  ⟨3949444,4205125⟩,
  ⟨3949291,4204981⟩,
  ⟨3949139,4204837⟩,
  ⟨3948986,4204693⟩,
  ⟨3948834,4204549⟩,
  ⟨3948682,4204405⟩,
  ⟨3948530,4204261⟩,
  ⟨3948378,4204118⟩,
  ⟨3948226,4203974⟩,
  ⟨3948073,4203830⟩,
  ⟨3947921,4203686⟩,
  ⟨3947769,4203543⟩,
  ⟨3947618,4203399⟩,
  ⟨3947466,4203256⟩,
  ⟨3947314,4203112⟩,
  ⟨3947162,4202969⟩,
  ⟨3947010,4202825⟩,
  ⟨3946859,4202682⟩,
  ⟨3946707,4202539⟩,
  ⟨3946555,4202395⟩,
  ⟨3946404,4202252⟩,
  ⟨3946252,4202109⟩,
  ⟨3946101,4201966⟩,
  ⟨3945949,4201823⟩,
  ⟨3945798,4201679⟩,
  ⟨3945646,4201536⟩,
  ⟨3945495,4201393⟩,
  ⟨3945344,4201250⟩
]

theorem screenA135500Block03136_03168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03136 screenA135500Boundary03168 screenA135500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3136 screenA135500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03168_03200 : List CellEndpoint := [
  ⟨3945192,4201108⟩,
  ⟨3945041,4200965⟩,
  ⟨3944890,4200822⟩,
  ⟨3944739,4200679⟩,
  ⟨3944588,4200536⟩,
  ⟨3944437,4200394⟩,
  ⟨3944286,4200251⟩,
  ⟨3944135,4200108⟩,
  ⟨3943984,4199966⟩,
  ⟨3943833,4199823⟩,
  ⟨3943682,4199680⟩,
  ⟨3943532,4199538⟩,
  ⟨3943381,4199396⟩,
  ⟨3943230,4199253⟩,
  ⟨3943079,4199111⟩,
  ⟨3942929,4198968⟩,
  ⟨3942778,4198826⟩,
  ⟨3942628,4198684⟩,
  ⟨3942477,4198542⟩,
  ⟨3942327,4198400⟩,
  ⟨3942176,4198258⟩,
  ⟨3942026,4198115⟩,
  ⟨3941876,4197973⟩,
  ⟨3941725,4197831⟩,
  ⟨3941575,4197689⟩,
  ⟨3941425,4197548⟩,
  ⟨3941275,4197406⟩,
  ⟨3941125,4197264⟩,
  ⟨3940975,4197122⟩,
  ⟨3940825,4196980⟩,
  ⟨3940675,4196839⟩,
  ⟨3940525,4196697⟩
]

theorem screenA135500Block03168_03200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03168 screenA135500Boundary03200 screenA135500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3168 screenA135500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03200_03232 : List CellEndpoint := [
  ⟨3940375,4196555⟩,
  ⟨3940225,4196414⟩,
  ⟨3940075,4196272⟩,
  ⟨3939925,4196131⟩,
  ⟨3939776,4195989⟩,
  ⟨3939626,4195848⟩,
  ⟨3939476,4195706⟩,
  ⟨3939327,4195565⟩,
  ⟨3939177,4195424⟩,
  ⟨3939028,4195282⟩,
  ⟨3938878,4195141⟩,
  ⟨3938729,4195000⟩,
  ⟨3938579,4194859⟩,
  ⟨3938430,4194718⟩,
  ⟨3938281,4194576⟩,
  ⟨3938131,4194435⟩,
  ⟨3937982,4194294⟩,
  ⟨3937833,4194153⟩,
  ⟨3937684,4194013⟩,
  ⟨3937535,4193872⟩,
  ⟨3937385,4193731⟩,
  ⟨3937236,4193590⟩,
  ⟨3937087,4193449⟩,
  ⟨3936938,4193309⟩,
  ⟨3936790,4193168⟩,
  ⟨3936641,4193027⟩,
  ⟨3936492,4192887⟩,
  ⟨3936343,4192746⟩,
  ⟨3936194,4192606⟩,
  ⟨3936046,4192465⟩,
  ⟨3935897,4192325⟩,
  ⟨3935748,4192184⟩
]

theorem screenA135500Block03200_03232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03200 screenA135500Boundary03232 screenA135500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3200 screenA135500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03232_03264 : List CellEndpoint := [
  ⟨3935600,4192044⟩,
  ⟨3935451,4191903⟩,
  ⟨3935303,4191763⟩,
  ⟨3935154,4191623⟩,
  ⟨3935006,4191483⟩,
  ⟨3934858,4191343⟩,
  ⟨3934709,4191202⟩,
  ⟨3934561,4191062⟩,
  ⟨3934413,4190922⟩,
  ⟨3934264,4190782⟩,
  ⟨3934116,4190642⟩,
  ⟨3933968,4190502⟩,
  ⟨3933820,4190362⟩,
  ⟨3933672,4190223⟩,
  ⟨3933524,4190083⟩,
  ⟨3933376,4189943⟩,
  ⟨3933228,4189803⟩,
  ⟨3933080,4189663⟩,
  ⟨3932932,4189524⟩,
  ⟨3932785,4189384⟩,
  ⟨3932637,4189245⟩,
  ⟨3932489,4189105⟩,
  ⟨3932341,4188965⟩,
  ⟨3932194,4188826⟩,
  ⟨3932046,4188687⟩,
  ⟨3931899,4188547⟩,
  ⟨3931751,4188408⟩,
  ⟨3931604,4188268⟩,
  ⟨3931456,4188129⟩,
  ⟨3931309,4187990⟩,
  ⟨3931161,4187851⟩,
  ⟨3931014,4187712⟩
]

theorem screenA135500Block03232_03264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03232 screenA135500Boundary03264 screenA135500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3232 screenA135500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03264_03296 : List CellEndpoint := [
  ⟨3930867,4187572⟩,
  ⟨3930719,4187433⟩,
  ⟨3930572,4187294⟩,
  ⟨3930425,4187155⟩,
  ⟨3930278,4187016⟩,
  ⟨3930131,4186877⟩,
  ⟨3929984,4186738⟩,
  ⟨3929837,4186600⟩,
  ⟨3929690,4186461⟩,
  ⟨3929543,4186322⟩,
  ⟨3929396,4186183⟩,
  ⟨3929249,4186045⟩,
  ⟨3929102,4185906⟩,
  ⟨3928956,4185767⟩,
  ⟨3928809,4185629⟩,
  ⟨3928662,4185490⟩,
  ⟨3928516,4185352⟩,
  ⟨3928369,4185213⟩,
  ⟨3928222,4185075⟩,
  ⟨3928076,4184936⟩,
  ⟨3927929,4184798⟩,
  ⟨3927783,4184660⟩,
  ⟨3927637,4184521⟩,
  ⟨3927490,4184383⟩,
  ⟨3927344,4184245⟩,
  ⟨3927198,4184107⟩,
  ⟨3927051,4183968⟩,
  ⟨3926905,4183830⟩,
  ⟨3926759,4183692⟩,
  ⟨3926613,4183554⟩,
  ⟨3926467,4183416⟩,
  ⟨3926321,4183278⟩
]

theorem screenA135500Block03264_03296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03264 screenA135500Boundary03296 screenA135500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3264 screenA135500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03296_03328 : List CellEndpoint := [
  ⟨3926175,4183140⟩,
  ⟨3926029,4183003⟩,
  ⟨3925883,4182865⟩,
  ⟨3925737,4182727⟩,
  ⟨3925591,4182589⟩,
  ⟨3925445,4182451⟩,
  ⟨3925299,4182314⟩,
  ⟨3925154,4182176⟩,
  ⟨3925008,4182039⟩,
  ⟨3924862,4181901⟩,
  ⟨3924717,4181763⟩,
  ⟨3924571,4181626⟩,
  ⟨3924426,4181488⟩,
  ⟨3924280,4181351⟩,
  ⟨3924135,4181214⟩,
  ⟨3923989,4181076⟩,
  ⟨3923844,4180939⟩,
  ⟨3923698,4180802⟩,
  ⟨3923553,4180664⟩,
  ⟨3923408,4180527⟩,
  ⟨3923263,4180390⟩,
  ⟨3923117,4180253⟩,
  ⟨3922972,4180116⟩,
  ⟨3922827,4179979⟩,
  ⟨3922682,4179842⟩,
  ⟨3922537,4179705⟩,
  ⟨3922392,4179568⟩,
  ⟨3922247,4179431⟩,
  ⟨3922102,4179294⟩,
  ⟨3921957,4179157⟩,
  ⟨3921813,4179021⟩,
  ⟨3921668,4178884⟩
]

theorem screenA135500Block03296_03328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03296 screenA135500Boundary03328 screenA135500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3296 screenA135500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03328_03360 : List CellEndpoint := [
  ⟨3921523,4178747⟩,
  ⟨3921378,4178610⟩,
  ⟨3921234,4178474⟩,
  ⟨3921089,4178337⟩,
  ⟨3920944,4178201⟩,
  ⟨3920800,4178064⟩,
  ⟨3920655,4177928⟩,
  ⟨3920511,4177791⟩,
  ⟨3920366,4177655⟩,
  ⟨3920222,4177518⟩,
  ⟨3920077,4177382⟩,
  ⟨3919933,4177246⟩,
  ⟨3919789,4177109⟩,
  ⟨3919645,4176973⟩,
  ⟨3919500,4176837⟩,
  ⟨3919356,4176701⟩,
  ⟨3919212,4176565⟩,
  ⟨3919068,4176429⟩,
  ⟨3918924,4176292⟩,
  ⟨3918780,4176156⟩,
  ⟨3918636,4176020⟩,
  ⟨3918492,4175885⟩,
  ⟨3918348,4175749⟩,
  ⟨3918204,4175613⟩,
  ⟨3918060,4175477⟩,
  ⟨3917916,4175341⟩,
  ⟨3917773,4175205⟩,
  ⟨3917629,4175070⟩,
  ⟨3917485,4174934⟩,
  ⟨3917342,4174798⟩,
  ⟨3917198,4174663⟩,
  ⟨3917054,4174527⟩
]

theorem screenA135500Block03328_03360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03328 screenA135500Boundary03360 screenA135500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3328 screenA135500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03360_03392 : List CellEndpoint := [
  ⟨3916911,4174392⟩,
  ⟨3916767,4174256⟩,
  ⟨3916624,4174121⟩,
  ⟨3916481,4173985⟩,
  ⟨3916337,4173850⟩,
  ⟨3916194,4173714⟩,
  ⟨3916050,4173579⟩,
  ⟨3915907,4173444⟩,
  ⟨3915764,4173309⟩,
  ⟨3915621,4173173⟩,
  ⟨3915478,4173038⟩,
  ⟨3915334,4172903⟩,
  ⟨3915191,4172768⟩,
  ⟨3915048,4172633⟩,
  ⟨3914905,4172498⟩,
  ⟨3914762,4172363⟩,
  ⟨3914619,4172228⟩,
  ⟨3914477,4172093⟩,
  ⟨3914334,4171958⟩,
  ⟨3914191,4171823⟩,
  ⟨3914048,4171688⟩,
  ⟨3913905,4171554⟩,
  ⟨3913763,4171419⟩,
  ⟨3913620,4171284⟩,
  ⟨3913477,4171149⟩,
  ⟨3913335,4171015⟩,
  ⟨3913192,4170880⟩,
  ⟨3913050,4170746⟩,
  ⟨3912907,4170611⟩,
  ⟨3912765,4170477⟩,
  ⟨3912622,4170342⟩,
  ⟨3912480,4170208⟩
]

theorem screenA135500Block03360_03392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03360 screenA135500Boundary03392 screenA135500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3360 screenA135500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03392_03424 : List CellEndpoint := [
  ⟨3912338,4170073⟩,
  ⟨3912195,4169939⟩,
  ⟨3912053,4169805⟩,
  ⟨3911911,4169670⟩,
  ⟨3911769,4169536⟩,
  ⟨3911627,4169402⟩,
  ⟨3911484,4169268⟩,
  ⟨3911342,4169134⟩,
  ⟨3911200,4168999⟩,
  ⟨3911058,4168865⟩,
  ⟨3910916,4168731⟩,
  ⟨3910774,4168597⟩,
  ⟨3910633,4168463⟩,
  ⟨3910491,4168329⟩,
  ⟨3910349,4168196⟩,
  ⟨3910207,4168062⟩,
  ⟨3910065,4167928⟩,
  ⟨3909924,4167794⟩,
  ⟨3909782,4167660⟩,
  ⟨3909640,4167527⟩,
  ⟨3909499,4167393⟩,
  ⟨3909357,4167259⟩,
  ⟨3909216,4167126⟩,
  ⟨3909074,4166992⟩,
  ⟨3908933,4166859⟩,
  ⟨3908791,4166725⟩,
  ⟨3908650,4166592⟩,
  ⟨3908509,4166458⟩,
  ⟨3908367,4166325⟩,
  ⟨3908226,4166191⟩,
  ⟨3908085,4166058⟩,
  ⟨3907944,4165925⟩
]

theorem screenA135500Block03392_03424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03392 screenA135500Boundary03424 screenA135500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3392 screenA135500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03424_03456 : List CellEndpoint := [
  ⟨3907803,4165792⟩,
  ⟨3907661,4165658⟩,
  ⟨3907520,4165525⟩,
  ⟨3907379,4165392⟩,
  ⟨3907238,4165259⟩,
  ⟨3907097,4165126⟩,
  ⟨3906956,4164993⟩,
  ⟨3906816,4164860⟩,
  ⟨3906675,4164727⟩,
  ⟨3906534,4164594⟩,
  ⟨3906393,4164461⟩,
  ⟨3906252,4164328⟩,
  ⟨3906112,4164195⟩,
  ⟨3905971,4164062⟩,
  ⟨3905830,4163930⟩,
  ⟨3905690,4163797⟩,
  ⟨3905549,4163664⟩,
  ⟨3905409,4163532⟩,
  ⟨3905268,4163399⟩,
  ⟨3905128,4163266⟩,
  ⟨3904987,4163134⟩,
  ⟨3904847,4163001⟩,
  ⟨3904707,4162869⟩,
  ⟨3904566,4162736⟩,
  ⟨3904426,4162604⟩,
  ⟨3904286,4162471⟩,
  ⟨3904146,4162339⟩,
  ⟨3904005,4162207⟩,
  ⟨3903865,4162074⟩,
  ⟨3903725,4161942⟩,
  ⟨3903585,4161810⟩,
  ⟨3903445,4161678⟩
]

theorem screenA135500Block03424_03456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03424 screenA135500Boundary03456 screenA135500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3424 screenA135500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03456_03488 : List CellEndpoint := [
  ⟨3903305,4161546⟩,
  ⟨3903165,4161414⟩,
  ⟨3903025,4161282⟩,
  ⟨3902885,4161149⟩,
  ⟨3902745,4161017⟩,
  ⟨3902606,4160885⟩,
  ⟨3902466,4160754⟩,
  ⟨3902326,4160622⟩,
  ⟨3902186,4160490⟩,
  ⟨3902047,4160358⟩,
  ⟨3901907,4160226⟩,
  ⟨3901768,4160094⟩,
  ⟨3901628,4159963⟩,
  ⟨3901488,4159831⟩,
  ⟨3901349,4159699⟩,
  ⟨3901210,4159568⟩,
  ⟨3901070,4159436⟩,
  ⟨3900931,4159304⟩,
  ⟨3900791,4159173⟩,
  ⟨3900652,4159041⟩,
  ⟨3900513,4158910⟩,
  ⟨3900374,4158779⟩,
  ⟨3900234,4158647⟩,
  ⟨3900095,4158516⟩,
  ⟨3899956,4158384⟩,
  ⟨3899817,4158253⟩,
  ⟨3899678,4158122⟩,
  ⟨3899539,4157991⟩,
  ⟨3899400,4157860⟩,
  ⟨3899261,4157728⟩,
  ⟨3899122,4157597⟩,
  ⟨3898983,4157466⟩
]

theorem screenA135500Block03456_03488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03456 screenA135500Boundary03488 screenA135500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3456 screenA135500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03488_03520 : List CellEndpoint := [
  ⟨3898844,4157335⟩,
  ⟨3898705,4157204⟩,
  ⟨3898567,4157073⟩,
  ⟨3898428,4156942⟩,
  ⟨3898289,4156811⟩,
  ⟨3898151,4156680⟩,
  ⟨3898012,4156549⟩,
  ⟨3897873,4156419⟩,
  ⟨3897735,4156288⟩,
  ⟨3897596,4156157⟩,
  ⟨3897458,4156026⟩,
  ⟨3897319,4155896⟩,
  ⟨3897181,4155765⟩,
  ⟨3897042,4155634⟩,
  ⟨3896904,4155504⟩,
  ⟨3896766,4155373⟩,
  ⟨3896628,4155243⟩,
  ⟨3896489,4155112⟩,
  ⟨3896351,4154982⟩,
  ⟨3896213,4154851⟩,
  ⟨3896075,4154721⟩,
  ⟨3895937,4154591⟩,
  ⟨3895799,4154460⟩,
  ⟨3895661,4154330⟩,
  ⟨3895523,4154200⟩,
  ⟨3895385,4154070⟩,
  ⟨3895247,4153940⟩,
  ⟨3895109,4153809⟩,
  ⟨3894971,4153679⟩,
  ⟨3894833,4153549⟩,
  ⟨3894695,4153419⟩,
  ⟨3894557,4153289⟩
]

theorem screenA135500Block03488_03520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03488 screenA135500Boundary03520 screenA135500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3488 screenA135500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03520_03552 : List CellEndpoint := [
  ⟨3894420,4153159⟩,
  ⟨3894282,4153029⟩,
  ⟨3894144,4152899⟩,
  ⟨3894007,4152769⟩,
  ⟨3893869,4152640⟩,
  ⟨3893732,4152510⟩,
  ⟨3893594,4152380⟩,
  ⟨3893457,4152250⟩,
  ⟨3893319,4152120⟩,
  ⟨3893182,4151991⟩,
  ⟨3893044,4151861⟩,
  ⟨3892907,4151732⟩,
  ⟨3892770,4151602⟩,
  ⟨3892632,4151472⟩,
  ⟨3892495,4151343⟩,
  ⟨3892358,4151213⟩,
  ⟨3892221,4151084⟩,
  ⟨3892084,4150955⟩,
  ⟨3891947,4150825⟩,
  ⟨3891810,4150696⟩,
  ⟨3891672,4150566⟩,
  ⟨3891535,4150437⟩,
  ⟨3891399,4150308⟩,
  ⟨3891262,4150179⟩,
  ⟨3891125,4150049⟩,
  ⟨3890988,4149920⟩,
  ⟨3890851,4149791⟩,
  ⟨3890714,4149662⟩,
  ⟨3890577,4149533⟩,
  ⟨3890441,4149404⟩,
  ⟨3890304,4149275⟩,
  ⟨3890167,4149146⟩
]

theorem screenA135500Block03520_03552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03520 screenA135500Boundary03552 screenA135500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3520 screenA135500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03552_03584 : List CellEndpoint := [
  ⟨3890031,4149017⟩,
  ⟨3889894,4148888⟩,
  ⟨3889758,4148759⟩,
  ⟨3889621,4148631⟩,
  ⟨3889485,4148502⟩,
  ⟨3889348,4148373⟩,
  ⟨3889212,4148244⟩,
  ⟨3889075,4148116⟩,
  ⟨3888939,4147987⟩,
  ⟨3888803,4147858⟩,
  ⟨3888666,4147730⟩,
  ⟨3888530,4147601⟩,
  ⟨3888394,4147473⟩,
  ⟨3888258,4147344⟩,
  ⟨3888122,4147216⟩,
  ⟨3887985,4147087⟩,
  ⟨3887849,4146959⟩,
  ⟨3887713,4146830⟩,
  ⟨3887577,4146702⟩,
  ⟨3887441,4146574⟩,
  ⟨3887305,4146445⟩,
  ⟨3887169,4146317⟩,
  ⟨3887034,4146189⟩,
  ⟨3886898,4146061⟩,
  ⟨3886762,4145933⟩,
  ⟨3886626,4145805⟩,
  ⟨3886490,4145676⟩,
  ⟨3886355,4145548⟩,
  ⟨3886219,4145420⟩,
  ⟨3886083,4145292⟩,
  ⟨3885948,4145164⟩,
  ⟨3885812,4145037⟩
]

theorem screenA135500Block03552_03584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03552 screenA135500Boundary03584 screenA135500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3552 screenA135500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03072_03136 : List CellEndpoint := screenA135500Rows03072_03104++screenA135500Rows03104_03136
theorem screenA135500Block03072_03136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary03136 screenA135500Rows03072_03136 :=
  screenA135500Block03072_03104.append screenA135500Block03104_03136

def screenA135500Rows03136_03200 : List CellEndpoint := screenA135500Rows03136_03168++screenA135500Rows03168_03200
theorem screenA135500Block03136_03200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03136 screenA135500Boundary03200 screenA135500Rows03136_03200 :=
  screenA135500Block03136_03168.append screenA135500Block03168_03200

def screenA135500Rows03072_03200 : List CellEndpoint := screenA135500Rows03072_03136++screenA135500Rows03136_03200
theorem screenA135500Block03072_03200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary03200 screenA135500Rows03072_03200 :=
  screenA135500Block03072_03136.append screenA135500Block03136_03200

def screenA135500Rows03200_03264 : List CellEndpoint := screenA135500Rows03200_03232++screenA135500Rows03232_03264
theorem screenA135500Block03200_03264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03200 screenA135500Boundary03264 screenA135500Rows03200_03264 :=
  screenA135500Block03200_03232.append screenA135500Block03232_03264

def screenA135500Rows03264_03328 : List CellEndpoint := screenA135500Rows03264_03296++screenA135500Rows03296_03328
theorem screenA135500Block03264_03328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03264 screenA135500Boundary03328 screenA135500Rows03264_03328 :=
  screenA135500Block03264_03296.append screenA135500Block03296_03328

def screenA135500Rows03200_03328 : List CellEndpoint := screenA135500Rows03200_03264++screenA135500Rows03264_03328
theorem screenA135500Block03200_03328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03200 screenA135500Boundary03328 screenA135500Rows03200_03328 :=
  screenA135500Block03200_03264.append screenA135500Block03264_03328

def screenA135500Rows03072_03328 : List CellEndpoint := screenA135500Rows03072_03200++screenA135500Rows03200_03328
theorem screenA135500Block03072_03328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary03328 screenA135500Rows03072_03328 :=
  screenA135500Block03072_03200.append screenA135500Block03200_03328

def screenA135500Rows03328_03392 : List CellEndpoint := screenA135500Rows03328_03360++screenA135500Rows03360_03392
theorem screenA135500Block03328_03392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03328 screenA135500Boundary03392 screenA135500Rows03328_03392 :=
  screenA135500Block03328_03360.append screenA135500Block03360_03392

def screenA135500Rows03392_03456 : List CellEndpoint := screenA135500Rows03392_03424++screenA135500Rows03424_03456
theorem screenA135500Block03392_03456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03392 screenA135500Boundary03456 screenA135500Rows03392_03456 :=
  screenA135500Block03392_03424.append screenA135500Block03424_03456

def screenA135500Rows03328_03456 : List CellEndpoint := screenA135500Rows03328_03392++screenA135500Rows03392_03456
theorem screenA135500Block03328_03456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03328 screenA135500Boundary03456 screenA135500Rows03328_03456 :=
  screenA135500Block03328_03392.append screenA135500Block03392_03456

def screenA135500Rows03456_03520 : List CellEndpoint := screenA135500Rows03456_03488++screenA135500Rows03488_03520
theorem screenA135500Block03456_03520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03456 screenA135500Boundary03520 screenA135500Rows03456_03520 :=
  screenA135500Block03456_03488.append screenA135500Block03488_03520

def screenA135500Rows03520_03584 : List CellEndpoint := screenA135500Rows03520_03552++screenA135500Rows03552_03584
theorem screenA135500Block03520_03584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03520 screenA135500Boundary03584 screenA135500Rows03520_03584 :=
  screenA135500Block03520_03552.append screenA135500Block03552_03584

def screenA135500Rows03456_03584 : List CellEndpoint := screenA135500Rows03456_03520++screenA135500Rows03520_03584
theorem screenA135500Block03456_03584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03456 screenA135500Boundary03584 screenA135500Rows03456_03584 :=
  screenA135500Block03456_03520.append screenA135500Block03520_03584

def screenA135500Rows03328_03584 : List CellEndpoint := screenA135500Rows03328_03456++screenA135500Rows03456_03584
theorem screenA135500Block03328_03584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03328 screenA135500Boundary03584 screenA135500Rows03328_03584 :=
  screenA135500Block03328_03456.append screenA135500Block03456_03584

def screenA135500Rows03072_03584 : List CellEndpoint := screenA135500Rows03072_03328++screenA135500Rows03328_03584
theorem screenA135500Block03072_03584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary03584 screenA135500Rows03072_03584 :=
  screenA135500Block03072_03328.append screenA135500Block03328_03584

end V8.RealModel.ScreenGrid
