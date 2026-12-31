import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows01536_01568 : List CellEndpoint := [
  ⟨4213240,4455237⟩,
  ⟨4212946,4454958⟩,
  ⟨4212653,4454679⟩,
  ⟨4212359,4454400⟩,
  ⟨4212066,4454121⟩,
  ⟨4211773,4453842⟩,
  ⟨4211480,4453564⟩,
  ⟨4211187,4453286⟩,
  ⟨4210895,4453008⟩,
  ⟨4210603,4452730⟩,
  ⟨4210311,4452452⟩,
  ⟨4210019,4452174⟩,
  ⟨4209727,4451897⟩,
  ⟨4209435,4451620⟩,
  ⟨4209144,4451342⟩,
  ⟨4208852,4451066⟩,
  ⟨4208561,4450789⟩,
  ⟨4208270,4450512⟩,
  ⟨4207979,4450236⟩,
  ⟨4207689,4449959⟩,
  ⟨4207398,4449683⟩,
  ⟨4207108,4449407⟩,
  ⟨4206818,4449131⟩,
  ⟨4206528,4448856⟩,
  ⟨4206238,4448580⟩,
  ⟨4205949,4448305⟩,
  ⟨4205659,4448030⟩,
  ⟨4205370,4447755⟩,
  ⟨4205081,4447480⟩,
  ⟨4204792,4447205⟩,
  ⟨4204503,4446931⟩,
  ⟨4204214,4446656⟩
]

theorem screenA102700Block01536_01568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01536 screenA102700Boundary01568 screenA102700Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1536 screenA102700Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01568_01600 : List CellEndpoint := [
  ⟨4203926,4446382⟩,
  ⟨4203638,4446108⟩,
  ⟨4203350,4445834⟩,
  ⟨4203062,4445560⟩,
  ⟨4202774,4445287⟩,
  ⟨4202486,4445013⟩,
  ⟨4202199,4444740⟩,
  ⟨4201911,4444467⟩,
  ⟨4201624,4444194⟩,
  ⟨4201337,4443921⟩,
  ⟨4201050,4443649⟩,
  ⟨4200764,4443376⟩,
  ⟨4200477,4443104⟩,
  ⟨4200191,4442832⟩,
  ⟨4199905,4442560⟩,
  ⟨4199619,4442288⟩,
  ⟨4199333,4442016⟩,
  ⟨4199047,4441745⟩,
  ⟨4198762,4441473⟩,
  ⟨4198477,4441202⟩,
  ⟨4198191,4440931⟩,
  ⟨4197906,4440660⟩,
  ⟨4197622,4440389⟩,
  ⟨4197337,4440119⟩,
  ⟨4197052,4439848⟩,
  ⟨4196768,4439578⟩,
  ⟨4196484,4439308⟩,
  ⟨4196200,4439038⟩,
  ⟨4195916,4438768⟩,
  ⟨4195632,4438498⟩,
  ⟨4195349,4438229⟩,
  ⟨4195065,4437959⟩
]

theorem screenA102700Block01568_01600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01568 screenA102700Boundary01600 screenA102700Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1568 screenA102700Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01600_01632 : List CellEndpoint := [
  ⟨4194782,4437690⟩,
  ⟨4194499,4437421⟩,
  ⟨4194216,4437152⟩,
  ⟨4193933,4436883⟩,
  ⟨4193651,4436615⟩,
  ⟨4193368,4436346⟩,
  ⟨4193086,4436078⟩,
  ⟨4192804,4435810⟩,
  ⟨4192522,4435542⟩,
  ⟨4192240,4435274⟩,
  ⟨4191958,4435006⟩,
  ⟨4191677,4434739⟩,
  ⟨4191395,4434471⟩,
  ⟨4191114,4434204⟩,
  ⟨4190833,4433937⟩,
  ⟨4190552,4433670⟩,
  ⟨4190272,4433403⟩,
  ⟨4189991,4433137⟩,
  ⟨4189711,4432870⟩,
  ⟨4189430,4432604⟩,
  ⟨4189150,4432338⟩,
  ⟨4188870,4432072⟩,
  ⟨4188591,4431806⟩,
  ⟨4188311,4431540⟩,
  ⟨4188031,4431274⟩,
  ⟨4187752,4431009⟩,
  ⟨4187473,4430744⟩,
  ⟨4187194,4430479⟩,
  ⟨4186915,4430214⟩,
  ⟨4186636,4429949⟩,
  ⟨4186358,4429684⟩,
  ⟨4186079,4429420⟩
]

theorem screenA102700Block01600_01632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01600 screenA102700Boundary01632 screenA102700Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1600 screenA102700Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01632_01664 : List CellEndpoint := [
  ⟨4185801,4429155⟩,
  ⟨4185523,4428891⟩,
  ⟨4185245,4428627⟩,
  ⟨4184967,4428363⟩,
  ⟨4184690,4428099⟩,
  ⟨4184412,4427835⟩,
  ⟨4184135,4427572⟩,
  ⟨4183858,4427308⟩,
  ⟨4183581,4427045⟩,
  ⟨4183304,4426782⟩,
  ⟨4183027,4426519⟩,
  ⟨4182751,4426256⟩,
  ⟨4182474,4425994⟩,
  ⟨4182198,4425731⟩,
  ⟨4181922,4425469⟩,
  ⟨4181646,4425207⟩,
  ⟨4181370,4424945⟩,
  ⟨4181095,4424683⟩,
  ⟨4180819,4424421⟩,
  ⟨4180544,4424159⟩,
  ⟨4180269,4423898⟩,
  ⟨4179994,4423637⟩,
  ⟨4179719,4423375⟩,
  ⟨4179444,4423114⟩,
  ⟨4179169,4422853⟩,
  ⟨4178895,4422593⟩,
  ⟨4178621,4422332⟩,
  ⟨4178346,4422071⟩,
  ⟨4178072,4421811⟩,
  ⟨4177799,4421551⟩,
  ⟨4177525,4421291⟩,
  ⟨4177251,4421031⟩
]

theorem screenA102700Block01632_01664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01632 screenA102700Boundary01664 screenA102700Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1632 screenA102700Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01664_01696 : List CellEndpoint := [
  ⟨4176978,4420771⟩,
  ⟨4176705,4420512⟩,
  ⟨4176431,4420252⟩,
  ⟨4176158,4419993⟩,
  ⟨4175886,4419734⟩,
  ⟨4175613,4419475⟩,
  ⟨4175340,4419216⟩,
  ⟨4175068,4418957⟩,
  ⟨4174796,4418698⟩,
  ⟨4174524,4418440⟩,
  ⟨4174252,4418181⟩,
  ⟨4173980,4417923⟩,
  ⟨4173708,4417665⟩,
  ⟨4173437,4417407⟩,
  ⟨4173166,4417149⟩,
  ⟨4172894,4416892⟩,
  ⟨4172623,4416634⟩,
  ⟨4172352,4416377⟩,
  ⟨4172082,4416120⟩,
  ⟨4171811,4415862⟩,
  ⟨4171540,4415606⟩,
  ⟨4171270,4415349⟩,
  ⟨4171000,4415092⟩,
  ⟨4170730,4414835⟩,
  ⟨4170460,4414579⟩,
  ⟨4170190,4414323⟩,
  ⟨4169921,4414067⟩,
  ⟨4169651,4413811⟩,
  ⟨4169382,4413555⟩,
  ⟨4169113,4413299⟩,
  ⟨4168844,4413044⟩,
  ⟨4168575,4412788⟩
]

theorem screenA102700Block01664_01696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01664 screenA102700Boundary01696 screenA102700Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1664 screenA102700Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01696_01728 : List CellEndpoint := [
  ⟨4168306,4412533⟩,
  ⟨4168037,4412278⟩,
  ⟨4167769,4412023⟩,
  ⟨4167500,4411768⟩,
  ⟨4167232,4411513⟩,
  ⟨4166964,4411258⟩,
  ⟨4166696,4411004⟩,
  ⟨4166429,4410750⟩,
  ⟨4166161,4410495⟩,
  ⟨4165893,4410241⟩,
  ⟨4165626,4409987⟩,
  ⟨4165359,4409734⟩,
  ⟨4165092,4409480⟩,
  ⟨4164825,4409226⟩,
  ⟨4164558,4408973⟩,
  ⟨4164292,4408720⟩,
  ⟨4164025,4408467⟩,
  ⟨4163759,4408214⟩,
  ⟨4163492,4407961⟩,
  ⟨4163226,4407708⟩,
  ⟨4162960,4407455⟩,
  ⟨4162695,4407203⟩,
  ⟨4162429,4406951⟩,
  ⟨4162163,4406698⟩,
  ⟨4161898,4406446⟩,
  ⟨4161633,4406194⟩,
  ⟨4161368,4405943⟩,
  ⟨4161103,4405691⟩,
  ⟨4160838,4405439⟩,
  ⟨4160573,4405188⟩,
  ⟨4160309,4404937⟩,
  ⟨4160044,4404686⟩
]

theorem screenA102700Block01696_01728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01696 screenA102700Boundary01728 screenA102700Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1696 screenA102700Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01728_01760 : List CellEndpoint := [
  ⟨4159780,4404435⟩,
  ⟨4159516,4404184⟩,
  ⟨4159252,4403933⟩,
  ⟨4158988,4403683⟩,
  ⟨4158724,4403432⟩,
  ⟨4158461,4403182⟩,
  ⟨4158197,4402932⟩,
  ⟨4157934,4402681⟩,
  ⟨4157671,4402432⟩,
  ⟨4157408,4402182⟩,
  ⟨4157145,4401932⟩,
  ⟨4156882,4401682⟩,
  ⟨4156619,4401433⟩,
  ⟨4156357,4401184⟩,
  ⟨4156095,4400935⟩,
  ⟨4155832,4400686⟩,
  ⟨4155570,4400437⟩,
  ⟨4155308,4400188⟩,
  ⟨4155046,4399939⟩,
  ⟨4154785,4399691⟩,
  ⟨4154523,4399442⟩,
  ⟨4154262,4399194⟩,
  ⟨4154000,4398946⟩,
  ⟨4153739,4398698⟩,
  ⟨4153478,4398450⟩,
  ⟨4153217,4398202⟩,
  ⟨4152957,4397955⟩,
  ⟨4152696,4397707⟩,
  ⟨4152436,4397460⟩,
  ⟨4152175,4397213⟩,
  ⟨4151915,4396966⟩,
  ⟨4151655,4396719⟩
]

theorem screenA102700Block01728_01760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01728 screenA102700Boundary01760 screenA102700Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1728 screenA102700Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01760_01792 : List CellEndpoint := [
  ⟨4151395,4396472⟩,
  ⟨4151135,4396225⟩,
  ⟨4150875,4395979⟩,
  ⟨4150616,4395732⟩,
  ⟨4150357,4395486⟩,
  ⟨4150097,4395240⟩,
  ⟨4149838,4394994⟩,
  ⟨4149579,4394748⟩,
  ⟨4149320,4394502⟩,
  ⟨4149061,4394256⟩,
  ⟨4148803,4394011⟩,
  ⟨4148544,4393765⟩,
  ⟨4148286,4393520⟩,
  ⟨4148028,4393275⟩,
  ⟨4147770,4393030⟩,
  ⟨4147512,4392785⟩,
  ⟨4147254,4392540⟩,
  ⟨4146996,4392295⟩,
  ⟨4146738,4392051⟩,
  ⟨4146481,4391806⟩,
  ⟨4146224,4391562⟩,
  ⟨4145967,4391318⟩,
  ⟨4145709,4391073⟩,
  ⟨4145453,4390830⟩,
  ⟨4145196,4390586⟩,
  ⟨4144939,4390342⟩,
  ⟨4144683,4390098⟩,
  ⟨4144426,4389855⟩,
  ⟨4144170,4389612⟩,
  ⟨4143914,4389369⟩,
  ⟨4143658,4389125⟩,
  ⟨4143402,4388883⟩
]

theorem screenA102700Block01760_01792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01760 screenA102700Boundary01792 screenA102700Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1760 screenA102700Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01792_01824 : List CellEndpoint := [
  ⟨4143146,4388640⟩,
  ⟨4142890,4388397⟩,
  ⟨4142635,4388154⟩,
  ⟨4142379,4387912⟩,
  ⟨4142124,4387670⟩,
  ⟨4141869,4387427⟩,
  ⟨4141614,4387185⟩,
  ⟨4141359,4386943⟩,
  ⟨4141104,4386702⟩,
  ⟨4140850,4386460⟩,
  ⟨4140595,4386218⟩,
  ⟨4140341,4385977⟩,
  ⟨4140087,4385735⟩,
  ⟨4139833,4385494⟩,
  ⟨4139579,4385253⟩,
  ⟨4139325,4385012⟩,
  ⟨4139071,4384771⟩,
  ⟨4138817,4384530⟩,
  ⟨4138564,4384290⟩,
  ⟨4138311,4384049⟩,
  ⟨4138057,4383809⟩,
  ⟨4137804,4383569⟩,
  ⟨4137551,4383328⟩,
  ⟨4137298,4383088⟩,
  ⟨4137046,4382849⟩,
  ⟨4136793,4382609⟩,
  ⟨4136541,4382369⟩,
  ⟨4136288,4382130⟩,
  ⟨4136036,4381890⟩,
  ⟨4135784,4381651⟩,
  ⟨4135532,4381412⟩,
  ⟨4135280,4381173⟩
]

theorem screenA102700Block01792_01824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01792 screenA102700Boundary01824 screenA102700Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1792 screenA102700Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01824_01856 : List CellEndpoint := [
  ⟨4135028,4380934⟩,
  ⟨4134777,4380695⟩,
  ⟨4134525,4380456⟩,
  ⟨4134274,4380217⟩,
  ⟨4134023,4379979⟩,
  ⟨4133772,4379741⟩,
  ⟨4133521,4379502⟩,
  ⟨4133270,4379264⟩,
  ⟨4133019,4379026⟩,
  ⟨4132768,4378788⟩,
  ⟨4132518,4378551⟩,
  ⟨4132267,4378313⟩,
  ⟨4132017,4378075⟩,
  ⟨4131767,4377838⟩,
  ⟨4131517,4377601⟩,
  ⟨4131267,4377364⟩,
  ⟨4131017,4377127⟩,
  ⟨4130768,4376890⟩,
  ⟨4130518,4376653⟩,
  ⟨4130269,4376416⟩,
  ⟨4130020,4376179⟩,
  ⟨4129770,4375943⟩,
  ⟨4129521,4375707⟩,
  ⟨4129273,4375470⟩,
  ⟨4129024,4375234⟩,
  ⟨4128775,4374998⟩,
  ⟨4128527,4374762⟩,
  ⟨4128278,4374527⟩,
  ⟨4128030,4374291⟩,
  ⟨4127782,4374055⟩,
  ⟨4127534,4373820⟩,
  ⟨4127286,4373585⟩
]

theorem screenA102700Block01824_01856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01824 screenA102700Boundary01856 screenA102700Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1824 screenA102700Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01856_01888 : List CellEndpoint := [
  ⟨4127038,4373349⟩,
  ⟨4126790,4373114⟩,
  ⟨4126542,4372879⟩,
  ⟨4126295,4372645⟩,
  ⟨4126048,4372410⟩,
  ⟨4125800,4372175⟩,
  ⟨4125553,4371941⟩,
  ⟨4125306,4371706⟩,
  ⟨4125059,4371472⟩,
  ⟨4124813,4371238⟩,
  ⟨4124566,4371004⟩,
  ⟨4124320,4370770⟩,
  ⟨4124073,4370536⟩,
  ⟨4123827,4370302⟩,
  ⟨4123581,4370069⟩,
  ⟨4123335,4369835⟩,
  ⟨4123089,4369602⟩,
  ⟨4122843,4369369⟩,
  ⟨4122597,4369135⟩,
  ⟨4122352,4368902⟩,
  ⟨4122106,4368669⟩,
  ⟨4121861,4368437⟩,
  ⟨4121616,4368204⟩,
  ⟨4121371,4367971⟩,
  ⟨4121126,4367739⟩,
  ⟨4120881,4367507⟩,
  ⟨4120636,4367274⟩,
  ⟨4120391,4367042⟩,
  ⟨4120147,4366810⟩,
  ⟨4119902,4366578⟩,
  ⟨4119658,4366346⟩,
  ⟨4119414,4366115⟩
]

theorem screenA102700Block01856_01888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01856 screenA102700Boundary01888 screenA102700Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1856 screenA102700Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01888_01920 : List CellEndpoint := [
  ⟨4119170,4365883⟩,
  ⟨4118926,4365652⟩,
  ⟨4118682,4365420⟩,
  ⟨4118439,4365189⟩,
  ⟨4118195,4364958⟩,
  ⟨4117951,4364727⟩,
  ⟨4117708,4364496⟩,
  ⟨4117465,4364265⟩,
  ⟨4117222,4364035⟩,
  ⟨4116979,4363804⟩,
  ⟨4116736,4363574⟩,
  ⟨4116493,4363343⟩,
  ⟨4116250,4363113⟩,
  ⟨4116008,4362883⟩,
  ⟨4115765,4362653⟩,
  ⟨4115523,4362423⟩,
  ⟨4115281,4362193⟩,
  ⟨4115039,4361963⟩,
  ⟨4114797,4361734⟩,
  ⟨4114555,4361504⟩,
  ⟨4114313,4361275⟩,
  ⟨4114072,4361046⟩,
  ⟨4113830,4360817⟩,
  ⟨4113589,4360588⟩,
  ⟨4113347,4360359⟩,
  ⟨4113106,4360130⟩,
  ⟨4112865,4359901⟩,
  ⟨4112624,4359672⟩,
  ⟨4112383,4359444⟩,
  ⟨4112143,4359216⟩,
  ⟨4111902,4358987⟩,
  ⟨4111661,4358759⟩
]

theorem screenA102700Block01888_01920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01888 screenA102700Boundary01920 screenA102700Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1888 screenA102700Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01920_01952 : List CellEndpoint := [
  ⟨4111421,4358531⟩,
  ⟨4111181,4358303⟩,
  ⟨4110941,4358075⟩,
  ⟨4110701,4357847⟩,
  ⟨4110461,4357620⟩,
  ⟨4110221,4357392⟩,
  ⟨4109981,4357165⟩,
  ⟨4109741,4356938⟩,
  ⟨4109502,4356710⟩,
  ⟨4109263,4356483⟩,
  ⟨4109023,4356256⟩,
  ⟨4108784,4356029⟩,
  ⟨4108545,4355803⟩,
  ⟨4108306,4355576⟩,
  ⟨4108067,4355349⟩,
  ⟨4107829,4355123⟩,
  ⟨4107590,4354897⟩,
  ⟨4107351,4354670⟩,
  ⟨4107113,4354444⟩,
  ⟨4106875,4354218⟩,
  ⟨4106637,4353992⟩,
  ⟨4106399,4353766⟩,
  ⟨4106161,4353541⟩,
  ⟨4105923,4353315⟩,
  ⟨4105685,4353090⟩,
  ⟨4105447,4352864⟩,
  ⟨4105210,4352639⟩,
  ⟨4104973,4352414⟩,
  ⟨4104735,4352189⟩,
  ⟨4104498,4351964⟩,
  ⟨4104261,4351739⟩,
  ⟨4104024,4351514⟩
]

theorem screenA102700Block01920_01952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01920 screenA102700Boundary01952 screenA102700Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1920 screenA102700Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01952_01984 : List CellEndpoint := [
  ⟨4103787,4351289⟩,
  ⟨4103550,4351065⟩,
  ⟨4103314,4350840⟩,
  ⟨4103077,4350616⟩,
  ⟨4102841,4350392⟩,
  ⟨4102605,4350168⟩,
  ⟨4102368,4349943⟩,
  ⟨4102132,4349720⟩,
  ⟨4101896,4349496⟩,
  ⟨4101660,4349272⟩,
  ⟨4101425,4349048⟩,
  ⟨4101189,4348825⟩,
  ⟨4100953,4348601⟩,
  ⟨4100718,4348378⟩,
  ⟨4100483,4348155⟩,
  ⟨4100247,4347932⟩,
  ⟨4100012,4347709⟩,
  ⟨4099777,4347486⟩,
  ⟨4099542,4347263⟩,
  ⟨4099308,4347040⟩,
  ⟨4099073,4346818⟩,
  ⟨4098838,4346595⟩,
  ⟨4098604,4346373⟩,
  ⟨4098369,4346151⟩,
  ⟨4098135,4345928⟩,
  ⟨4097901,4345706⟩,
  ⟨4097667,4345484⟩,
  ⟨4097433,4345262⟩,
  ⟨4097199,4345041⟩,
  ⟨4096965,4344819⟩,
  ⟨4096732,4344597⟩,
  ⟨4096498,4344376⟩
]

theorem screenA102700Block01952_01984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01952 screenA102700Boundary01984 screenA102700Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1952 screenA102700Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01984_02016 : List CellEndpoint := [
  ⟨4096265,4344155⟩,
  ⟨4096031,4343933⟩,
  ⟨4095798,4343712⟩,
  ⟨4095565,4343491⟩,
  ⟨4095332,4343270⟩,
  ⟨4095099,4343049⟩,
  ⟨4094866,4342828⟩,
  ⟨4094634,4342608⟩,
  ⟨4094401,4342387⟩,
  ⟨4094169,4342167⟩,
  ⟨4093936,4341946⟩,
  ⟨4093704,4341726⟩,
  ⟨4093472,4341506⟩,
  ⟨4093240,4341286⟩,
  ⟨4093008,4341066⟩,
  ⟨4092776,4340846⟩,
  ⟨4092544,4340626⟩,
  ⟨4092313,4340407⟩,
  ⟨4092081,4340187⟩,
  ⟨4091850,4339968⟩,
  ⟨4091618,4339748⟩,
  ⟨4091387,4339529⟩,
  ⟨4091156,4339310⟩,
  ⟨4090925,4339091⟩,
  ⟨4090694,4338872⟩,
  ⟨4090463,4338653⟩,
  ⟨4090233,4338434⟩,
  ⟨4090002,4338215⟩,
  ⟨4089771,4337997⟩,
  ⟨4089541,4337778⟩,
  ⟨4089311,4337560⟩,
  ⟨4089081,4337342⟩
]

theorem screenA102700Block01984_02016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01984 screenA102700Boundary02016 screenA102700Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1984 screenA102700Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02016_02048 : List CellEndpoint := [
  ⟨4088851,4337123⟩,
  ⟨4088621,4336905⟩,
  ⟨4088391,4336687⟩,
  ⟨4088161,4336469⟩,
  ⟨4087931,4336252⟩,
  ⟨4087702,4336034⟩,
  ⟨4087472,4335816⟩,
  ⟨4087243,4335599⟩,
  ⟨4087013,4335382⟩,
  ⟨4086784,4335164⟩,
  ⟨4086555,4334947⟩,
  ⟨4086326,4334730⟩,
  ⟨4086097,4334513⟩,
  ⟨4085869,4334296⟩,
  ⟨4085640,4334079⟩,
  ⟨4085411,4333862⟩,
  ⟨4085183,4333646⟩,
  ⟨4084954,4333429⟩,
  ⟨4084726,4333213⟩,
  ⟨4084498,4332997⟩,
  ⟨4084270,4332780⟩,
  ⟨4084042,4332564⟩,
  ⟨4083814,4332348⟩,
  ⟨4083586,4332132⟩,
  ⟨4083359,4331916⟩,
  ⟨4083131,4331701⟩,
  ⟨4082904,4331485⟩,
  ⟨4082676,4331269⟩,
  ⟨4082449,4331054⟩,
  ⟨4082222,4330838⟩,
  ⟨4081995,4330623⟩,
  ⟨4081768,4330408⟩
]

theorem screenA102700Block02016_02048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02016 screenA102700Boundary02048 screenA102700Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2016 screenA102700Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01536_01600 : List CellEndpoint := screenA102700Rows01536_01568++screenA102700Rows01568_01600
theorem screenA102700Block01536_01600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01536 screenA102700Boundary01600 screenA102700Rows01536_01600 :=
  screenA102700Block01536_01568.append screenA102700Block01568_01600

def screenA102700Rows01600_01664 : List CellEndpoint := screenA102700Rows01600_01632++screenA102700Rows01632_01664
theorem screenA102700Block01600_01664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01600 screenA102700Boundary01664 screenA102700Rows01600_01664 :=
  screenA102700Block01600_01632.append screenA102700Block01632_01664

def screenA102700Rows01536_01664 : List CellEndpoint := screenA102700Rows01536_01600++screenA102700Rows01600_01664
theorem screenA102700Block01536_01664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01536 screenA102700Boundary01664 screenA102700Rows01536_01664 :=
  screenA102700Block01536_01600.append screenA102700Block01600_01664

def screenA102700Rows01664_01728 : List CellEndpoint := screenA102700Rows01664_01696++screenA102700Rows01696_01728
theorem screenA102700Block01664_01728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01664 screenA102700Boundary01728 screenA102700Rows01664_01728 :=
  screenA102700Block01664_01696.append screenA102700Block01696_01728

def screenA102700Rows01728_01792 : List CellEndpoint := screenA102700Rows01728_01760++screenA102700Rows01760_01792
theorem screenA102700Block01728_01792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01728 screenA102700Boundary01792 screenA102700Rows01728_01792 :=
  screenA102700Block01728_01760.append screenA102700Block01760_01792

def screenA102700Rows01664_01792 : List CellEndpoint := screenA102700Rows01664_01728++screenA102700Rows01728_01792
theorem screenA102700Block01664_01792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01664 screenA102700Boundary01792 screenA102700Rows01664_01792 :=
  screenA102700Block01664_01728.append screenA102700Block01728_01792

def screenA102700Rows01536_01792 : List CellEndpoint := screenA102700Rows01536_01664++screenA102700Rows01664_01792
theorem screenA102700Block01536_01792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01536 screenA102700Boundary01792 screenA102700Rows01536_01792 :=
  screenA102700Block01536_01664.append screenA102700Block01664_01792

def screenA102700Rows01792_01856 : List CellEndpoint := screenA102700Rows01792_01824++screenA102700Rows01824_01856
theorem screenA102700Block01792_01856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01792 screenA102700Boundary01856 screenA102700Rows01792_01856 :=
  screenA102700Block01792_01824.append screenA102700Block01824_01856

def screenA102700Rows01856_01920 : List CellEndpoint := screenA102700Rows01856_01888++screenA102700Rows01888_01920
theorem screenA102700Block01856_01920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01856 screenA102700Boundary01920 screenA102700Rows01856_01920 :=
  screenA102700Block01856_01888.append screenA102700Block01888_01920

def screenA102700Rows01792_01920 : List CellEndpoint := screenA102700Rows01792_01856++screenA102700Rows01856_01920
theorem screenA102700Block01792_01920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01792 screenA102700Boundary01920 screenA102700Rows01792_01920 :=
  screenA102700Block01792_01856.append screenA102700Block01856_01920

def screenA102700Rows01920_01984 : List CellEndpoint := screenA102700Rows01920_01952++screenA102700Rows01952_01984
theorem screenA102700Block01920_01984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01920 screenA102700Boundary01984 screenA102700Rows01920_01984 :=
  screenA102700Block01920_01952.append screenA102700Block01952_01984

def screenA102700Rows01984_02048 : List CellEndpoint := screenA102700Rows01984_02016++screenA102700Rows02016_02048
theorem screenA102700Block01984_02048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01984 screenA102700Boundary02048 screenA102700Rows01984_02048 :=
  screenA102700Block01984_02016.append screenA102700Block02016_02048

def screenA102700Rows01920_02048 : List CellEndpoint := screenA102700Rows01920_01984++screenA102700Rows01984_02048
theorem screenA102700Block01920_02048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01920 screenA102700Boundary02048 screenA102700Rows01920_02048 :=
  screenA102700Block01920_01984.append screenA102700Block01984_02048

def screenA102700Rows01792_02048 : List CellEndpoint := screenA102700Rows01792_01920++screenA102700Rows01920_02048
theorem screenA102700Block01792_02048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01792 screenA102700Boundary02048 screenA102700Rows01792_02048 :=
  screenA102700Block01792_01920.append screenA102700Block01920_02048

def screenA102700Rows01536_02048 : List CellEndpoint := screenA102700Rows01536_01792++screenA102700Rows01792_02048
theorem screenA102700Block01536_02048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01536 screenA102700Boundary02048 screenA102700Rows01536_02048 :=
  screenA102700Block01536_01792.append screenA102700Block01792_02048

end V8.RealModel.ScreenGrid
