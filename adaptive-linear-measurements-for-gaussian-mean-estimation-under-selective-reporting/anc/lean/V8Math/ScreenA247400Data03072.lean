import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows03072_03104 : List CellEndpoint := [
  ⟨4109652,4356769⟩,
  ⟨4109502,4356626⟩,
  ⟨4109352,4356483⟩,
  ⟨4109202,4356341⟩,
  ⟨4109052,4356199⟩,
  ⟨4108901,4356056⟩,
  ⟨4108751,4355914⟩,
  ⟨4108601,4355772⟩,
  ⟨4108451,4355629⟩,
  ⟨4108301,4355487⟩,
  ⟨4108152,4355345⟩,
  ⟨4108002,4355203⟩,
  ⟨4107852,4355061⟩,
  ⟨4107702,4354919⟩,
  ⟨4107552,4354777⟩,
  ⟨4107403,4354635⟩,
  ⟨4107253,4354493⟩,
  ⟨4107104,4354351⟩,
  ⟨4106954,4354209⟩,
  ⟨4106805,4354067⟩,
  ⟨4106655,4353926⟩,
  ⟨4106506,4353784⟩,
  ⟨4106356,4353642⟩,
  ⟨4106207,4353501⟩,
  ⟨4106058,4353359⟩,
  ⟨4105909,4353218⟩,
  ⟨4105759,4353076⟩,
  ⟨4105610,4352935⟩,
  ⟨4105461,4352793⟩,
  ⟨4105312,4352652⟩,
  ⟨4105163,4352511⟩,
  ⟨4105014,4352369⟩
]

theorem screenA247400Block03072_03104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary03104 screenA247400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3072 screenA247400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03104_03136 : List CellEndpoint := [
  ⟨4104865,4352228⟩,
  ⟨4104716,4352087⟩,
  ⟨4104567,4351946⟩,
  ⟨4104419,4351805⟩,
  ⟨4104270,4351663⟩,
  ⟨4104121,4351522⟩,
  ⟨4103972,4351381⟩,
  ⟨4103824,4351240⟩,
  ⟨4103675,4351100⟩,
  ⟨4103527,4350959⟩,
  ⟨4103378,4350818⟩,
  ⟨4103230,4350677⟩,
  ⟨4103081,4350536⟩,
  ⟨4102933,4350396⟩,
  ⟨4102785,4350255⟩,
  ⟨4102636,4350114⟩,
  ⟨4102488,4349974⟩,
  ⟨4102340,4349833⟩,
  ⟨4102192,4349693⟩,
  ⟨4102044,4349552⟩,
  ⟨4101896,4349412⟩,
  ⟨4101748,4349271⟩,
  ⟨4101600,4349131⟩,
  ⟨4101452,4348991⟩,
  ⟨4101304,4348850⟩,
  ⟨4101156,4348710⟩,
  ⟨4101008,4348570⟩,
  ⟨4100860,4348430⟩,
  ⟨4100713,4348290⟩,
  ⟨4100565,4348150⟩,
  ⟨4100417,4348010⟩,
  ⟨4100270,4347870⟩
]

theorem screenA247400Block03104_03136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03104 screenA247400Boundary03136 screenA247400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3104 screenA247400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03136_03168 : List CellEndpoint := [
  ⟨4100122,4347730⟩,
  ⟨4099974,4347590⟩,
  ⟨4099827,4347450⟩,
  ⟨4099680,4347310⟩,
  ⟨4099532,4347171⟩,
  ⟨4099385,4347031⟩,
  ⟨4099238,4346891⟩,
  ⟨4099090,4346751⟩,
  ⟨4098943,4346612⟩,
  ⟨4098796,4346472⟩,
  ⟨4098649,4346333⟩,
  ⟨4098502,4346193⟩,
  ⟨4098355,4346054⟩,
  ⟨4098208,4345914⟩,
  ⟨4098061,4345775⟩,
  ⟨4097914,4345636⟩,
  ⟨4097767,4345496⟩,
  ⟨4097620,4345357⟩,
  ⟨4097473,4345218⟩,
  ⟨4097326,4345079⟩,
  ⟨4097180,4344940⟩,
  ⟨4097033,4344801⟩,
  ⟨4096886,4344661⟩,
  ⟨4096740,4344522⟩,
  ⟨4096593,4344383⟩,
  ⟨4096447,4344245⟩,
  ⟨4096300,4344106⟩,
  ⟨4096154,4343967⟩,
  ⟨4096007,4343828⟩,
  ⟨4095861,4343689⟩,
  ⟨4095715,4343550⟩,
  ⟨4095568,4343412⟩
]

theorem screenA247400Block03136_03168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03136 screenA247400Boundary03168 screenA247400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3136 screenA247400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03168_03200 : List CellEndpoint := [
  ⟨4095422,4343273⟩,
  ⟨4095276,4343135⟩,
  ⟨4095130,4342996⟩,
  ⟨4094984,4342857⟩,
  ⟨4094838,4342719⟩,
  ⟨4094692,4342580⟩,
  ⟨4094546,4342442⟩,
  ⟨4094400,4342304⟩,
  ⟨4094254,4342165⟩,
  ⟨4094108,4342027⟩,
  ⟨4093962,4341889⟩,
  ⟨4093816,4341751⟩,
  ⟨4093671,4341612⟩,
  ⟨4093525,4341474⟩,
  ⟨4093379,4341336⟩,
  ⟨4093234,4341198⟩,
  ⟨4093088,4341060⟩,
  ⟨4092943,4340922⟩,
  ⟨4092797,4340784⟩,
  ⟨4092652,4340646⟩,
  ⟨4092506,4340508⟩,
  ⟨4092361,4340371⟩,
  ⟨4092216,4340233⟩,
  ⟨4092070,4340095⟩,
  ⟨4091925,4339957⟩,
  ⟨4091780,4339820⟩,
  ⟨4091635,4339682⟩,
  ⟨4091490,4339544⟩,
  ⟨4091345,4339407⟩,
  ⟨4091199,4339269⟩,
  ⟨4091054,4339132⟩,
  ⟨4090910,4338994⟩
]

theorem screenA247400Block03168_03200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03168 screenA247400Boundary03200 screenA247400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3168 screenA247400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03200_03232 : List CellEndpoint := [
  ⟨4090765,4338857⟩,
  ⟨4090620,4338720⟩,
  ⟨4090475,4338582⟩,
  ⟨4090330,4338445⟩,
  ⟨4090185,4338308⟩,
  ⟨4090041,4338171⟩,
  ⟨4089896,4338034⟩,
  ⟨4089751,4337896⟩,
  ⟨4089607,4337759⟩,
  ⟨4089462,4337622⟩,
  ⟨4089318,4337485⟩,
  ⟨4089173,4337348⟩,
  ⟨4089029,4337211⟩,
  ⟨4088884,4337074⟩,
  ⟨4088740,4336938⟩,
  ⟨4088596,4336801⟩,
  ⟨4088452,4336664⟩,
  ⟨4088307,4336527⟩,
  ⟨4088163,4336391⟩,
  ⟨4088019,4336254⟩,
  ⟨4087875,4336117⟩,
  ⟨4087731,4335981⟩,
  ⟨4087587,4335844⟩,
  ⟨4087443,4335708⟩,
  ⟨4087299,4335571⟩,
  ⟨4087155,4335435⟩,
  ⟨4087011,4335298⟩,
  ⟨4086867,4335162⟩,
  ⟨4086723,4335026⟩,
  ⟨4086580,4334890⟩,
  ⟨4086436,4334753⟩,
  ⟨4086292,4334617⟩
]

theorem screenA247400Block03200_03232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03200 screenA247400Boundary03232 screenA247400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3200 screenA247400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03232_03264 : List CellEndpoint := [
  ⟨4086149,4334481⟩,
  ⟨4086005,4334345⟩,
  ⟨4085862,4334209⟩,
  ⟨4085718,4334073⟩,
  ⟨4085575,4333937⟩,
  ⟨4085431,4333801⟩,
  ⟨4085288,4333665⟩,
  ⟨4085144,4333529⟩,
  ⟨4085001,4333393⟩,
  ⟨4084858,4333257⟩,
  ⟨4084715,4333121⟩,
  ⟨4084571,4332986⟩,
  ⟨4084428,4332850⟩,
  ⟨4084285,4332714⟩,
  ⟨4084142,4332579⟩,
  ⟨4083999,4332443⟩,
  ⟨4083856,4332308⟩,
  ⟨4083713,4332172⟩,
  ⟨4083570,4332037⟩,
  ⟨4083427,4331901⟩,
  ⟨4083285,4331766⟩,
  ⟨4083142,4331630⟩,
  ⟨4082999,4331495⟩,
  ⟨4082856,4331360⟩,
  ⟨4082714,4331225⟩,
  ⟨4082571,4331089⟩,
  ⟨4082428,4330954⟩,
  ⟨4082286,4330819⟩,
  ⟨4082143,4330684⟩,
  ⟨4082001,4330549⟩,
  ⟨4081858,4330414⟩,
  ⟨4081716,4330279⟩
]

theorem screenA247400Block03232_03264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03232 screenA247400Boundary03264 screenA247400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3232 screenA247400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03264_03296 : List CellEndpoint := [
  ⟨4081574,4330144⟩,
  ⟨4081431,4330009⟩,
  ⟨4081289,4329874⟩,
  ⟨4081147,4329739⟩,
  ⟨4081005,4329604⟩,
  ⟨4080862,4329470⟩,
  ⟨4080720,4329335⟩,
  ⟨4080578,4329200⟩,
  ⟨4080436,4329066⟩,
  ⟨4080294,4328931⟩,
  ⟨4080152,4328796⟩,
  ⟨4080010,4328662⟩,
  ⟨4079868,4328527⟩,
  ⟨4079726,4328393⟩,
  ⟨4079585,4328259⟩,
  ⟨4079443,4328124⟩,
  ⟨4079301,4327990⟩,
  ⟨4079159,4327856⟩,
  ⟨4079018,4327721⟩,
  ⟨4078876,4327587⟩,
  ⟨4078735,4327453⟩,
  ⟨4078593,4327319⟩,
  ⟨4078452,4327185⟩,
  ⟨4078310,4327050⟩,
  ⟨4078169,4326916⟩,
  ⟨4078027,4326782⟩,
  ⟨4077886,4326648⟩,
  ⟨4077745,4326514⟩,
  ⟨4077603,4326381⟩,
  ⟨4077462,4326247⟩,
  ⟨4077321,4326113⟩,
  ⟨4077180,4325979⟩
]

theorem screenA247400Block03264_03296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03264 screenA247400Boundary03296 screenA247400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3264 screenA247400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03296_03328 : List CellEndpoint := [
  ⟨4077039,4325845⟩,
  ⟨4076897,4325712⟩,
  ⟨4076756,4325578⟩,
  ⟨4076615,4325444⟩,
  ⟨4076474,4325311⟩,
  ⟨4076334,4325177⟩,
  ⟨4076193,4325043⟩,
  ⟨4076052,4324910⟩,
  ⟨4075911,4324777⟩,
  ⟨4075770,4324643⟩,
  ⟨4075629,4324510⟩,
  ⟨4075489,4324376⟩,
  ⟨4075348,4324243⟩,
  ⟨4075207,4324110⟩,
  ⟨4075067,4323976⟩,
  ⟨4074926,4323843⟩,
  ⟨4074786,4323710⟩,
  ⟨4074645,4323577⟩,
  ⟨4074505,4323444⟩,
  ⟨4074365,4323311⟩,
  ⟨4074224,4323178⟩,
  ⟨4074084,4323045⟩,
  ⟨4073944,4322912⟩,
  ⟨4073803,4322779⟩,
  ⟨4073663,4322646⟩,
  ⟨4073523,4322513⟩,
  ⟨4073383,4322380⟩,
  ⟨4073243,4322248⟩,
  ⟨4073103,4322115⟩,
  ⟨4072963,4321982⟩,
  ⟨4072823,4321850⟩,
  ⟨4072683,4321717⟩
]

theorem screenA247400Block03296_03328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03296 screenA247400Boundary03328 screenA247400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3296 screenA247400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03328_03360 : List CellEndpoint := [
  ⟨4072543,4321584⟩,
  ⟨4072403,4321452⟩,
  ⟨4072263,4321319⟩,
  ⟨4072123,4321187⟩,
  ⟨4071984,4321054⟩,
  ⟨4071844,4320922⟩,
  ⟨4071704,4320790⟩,
  ⟨4071565,4320657⟩,
  ⟨4071425,4320525⟩,
  ⟨4071285,4320393⟩,
  ⟨4071146,4320260⟩,
  ⟨4071006,4320128⟩,
  ⟨4070867,4319996⟩,
  ⟨4070727,4319864⟩,
  ⟨4070588,4319732⟩,
  ⟨4070449,4319600⟩,
  ⟨4070309,4319468⟩,
  ⟨4070170,4319336⟩,
  ⟨4070031,4319204⟩,
  ⟨4069892,4319072⟩,
  ⟨4069753,4318940⟩,
  ⟨4069613,4318808⟩,
  ⟨4069474,4318676⟩,
  ⟨4069335,4318545⟩,
  ⟨4069196,4318413⟩,
  ⟨4069057,4318281⟩,
  ⟨4068918,4318150⟩,
  ⟨4068780,4318018⟩,
  ⟨4068641,4317886⟩,
  ⟨4068502,4317755⟩,
  ⟨4068363,4317623⟩,
  ⟨4068224,4317492⟩
]

theorem screenA247400Block03328_03360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03328 screenA247400Boundary03360 screenA247400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3328 screenA247400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03360_03392 : List CellEndpoint := [
  ⟨4068086,4317360⟩,
  ⟨4067947,4317229⟩,
  ⟨4067808,4317098⟩,
  ⟨4067670,4316966⟩,
  ⟨4067531,4316835⟩,
  ⟨4067393,4316704⟩,
  ⟨4067254,4316572⟩,
  ⟨4067116,4316441⟩,
  ⟨4066977,4316310⟩,
  ⟨4066839,4316179⟩,
  ⟨4066701,4316048⟩,
  ⟨4066562,4315917⟩,
  ⟨4066424,4315786⟩,
  ⟨4066286,4315655⟩,
  ⟨4066148,4315524⟩,
  ⟨4066009,4315393⟩,
  ⟨4065871,4315262⟩,
  ⟨4065733,4315131⟩,
  ⟨4065595,4315000⟩,
  ⟨4065457,4314870⟩,
  ⟨4065319,4314739⟩,
  ⟨4065181,4314608⟩,
  ⟨4065043,4314477⟩,
  ⟨4064905,4314347⟩,
  ⟨4064768,4314216⟩,
  ⟨4064630,4314086⟩,
  ⟨4064492,4313955⟩,
  ⟨4064354,4313825⟩,
  ⟨4064217,4313694⟩,
  ⟨4064079,4313564⟩,
  ⟨4063941,4313433⟩,
  ⟨4063804,4313303⟩
]

theorem screenA247400Block03360_03392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03360 screenA247400Boundary03392 screenA247400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3360 screenA247400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03392_03424 : List CellEndpoint := [
  ⟨4063666,4313173⟩,
  ⟨4063529,4313042⟩,
  ⟨4063391,4312912⟩,
  ⟨4063254,4312782⟩,
  ⟨4063117,4312652⟩,
  ⟨4062979,4312522⟩,
  ⟨4062842,4312391⟩,
  ⟨4062705,4312261⟩,
  ⟨4062567,4312131⟩,
  ⟨4062430,4312001⟩,
  ⟨4062293,4311871⟩,
  ⟨4062156,4311741⟩,
  ⟨4062019,4311612⟩,
  ⟨4061882,4311482⟩,
  ⟨4061745,4311352⟩,
  ⟨4061608,4311222⟩,
  ⟨4061471,4311092⟩,
  ⟨4061334,4310963⟩,
  ⟨4061197,4310833⟩,
  ⟨4061060,4310703⟩,
  ⟨4060923,4310574⟩,
  ⟨4060786,4310444⟩,
  ⟨4060650,4310314⟩,
  ⟨4060513,4310185⟩,
  ⟨4060376,4310055⟩,
  ⟨4060240,4309926⟩,
  ⟨4060103,4309797⟩,
  ⟨4059966,4309667⟩,
  ⟨4059830,4309538⟩,
  ⟨4059693,4309408⟩,
  ⟨4059557,4309279⟩,
  ⟨4059421,4309150⟩
]

theorem screenA247400Block03392_03424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03392 screenA247400Boundary03424 screenA247400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3392 screenA247400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03424_03456 : List CellEndpoint := [
  ⟨4059284,4309021⟩,
  ⟨4059148,4308892⟩,
  ⟨4059012,4308762⟩,
  ⟨4058875,4308633⟩,
  ⟨4058739,4308504⟩,
  ⟨4058603,4308375⟩,
  ⟨4058467,4308246⟩,
  ⟨4058330,4308117⟩,
  ⟨4058194,4307988⟩,
  ⟨4058058,4307859⟩,
  ⟨4057922,4307730⟩,
  ⟨4057786,4307602⟩,
  ⟨4057650,4307473⟩,
  ⟨4057514,4307344⟩,
  ⟨4057379,4307215⟩,
  ⟨4057243,4307087⟩,
  ⟨4057107,4306958⟩,
  ⟨4056971,4306829⟩,
  ⟨4056835,4306701⟩,
  ⟨4056700,4306572⟩,
  ⟨4056564,4306444⟩,
  ⟨4056428,4306315⟩,
  ⟨4056293,4306187⟩,
  ⟨4056157,4306058⟩,
  ⟨4056022,4305930⟩,
  ⟨4055886,4305801⟩,
  ⟨4055751,4305673⟩,
  ⟨4055615,4305545⟩,
  ⟨4055480,4305416⟩,
  ⟨4055344,4305288⟩,
  ⟨4055209,4305160⟩,
  ⟨4055074,4305032⟩
]

theorem screenA247400Block03424_03456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03424 screenA247400Boundary03456 screenA247400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3424 screenA247400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03456_03488 : List CellEndpoint := [
  ⟨4054939,4304904⟩,
  ⟨4054803,4304776⟩,
  ⟨4054668,4304648⟩,
  ⟨4054533,4304520⟩,
  ⟨4054398,4304392⟩,
  ⟨4054263,4304264⟩,
  ⟨4054128,4304136⟩,
  ⟨4053993,4304008⟩,
  ⟨4053858,4303880⟩,
  ⟨4053723,4303752⟩,
  ⟨4053588,4303624⟩,
  ⟨4053453,4303496⟩,
  ⟨4053318,4303369⟩,
  ⟨4053183,4303241⟩,
  ⟨4053049,4303113⟩,
  ⟨4052914,4302986⟩,
  ⟨4052779,4302858⟩,
  ⟨4052645,4302731⟩,
  ⟨4052510,4302603⟩,
  ⟨4052375,4302476⟩,
  ⟨4052241,4302348⟩,
  ⟨4052106,4302221⟩,
  ⟨4051972,4302093⟩,
  ⟨4051837,4301966⟩,
  ⟨4051703,4301839⟩,
  ⟨4051569,4301711⟩,
  ⟨4051434,4301584⟩,
  ⟨4051300,4301457⟩,
  ⟨4051166,4301330⟩,
  ⟨4051031,4301202⟩,
  ⟨4050897,4301075⟩,
  ⟨4050763,4300948⟩
]

theorem screenA247400Block03456_03488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03456 screenA247400Boundary03488 screenA247400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3456 screenA247400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03488_03520 : List CellEndpoint := [
  ⟨4050629,4300821⟩,
  ⟨4050495,4300694⟩,
  ⟨4050361,4300567⟩,
  ⟨4050227,4300440⟩,
  ⟨4050093,4300313⟩,
  ⟨4049959,4300186⟩,
  ⟨4049825,4300059⟩,
  ⟨4049691,4299933⟩,
  ⟨4049557,4299806⟩,
  ⟨4049423,4299679⟩,
  ⟨4049289,4299552⟩,
  ⟨4049156,4299426⟩,
  ⟨4049022,4299299⟩,
  ⟨4048888,4299172⟩,
  ⟨4048754,4299046⟩,
  ⟨4048621,4298919⟩,
  ⟨4048487,4298793⟩,
  ⟨4048354,4298666⟩,
  ⟨4048220,4298540⟩,
  ⟨4048087,4298413⟩,
  ⟨4047953,4298287⟩,
  ⟨4047820,4298160⟩,
  ⟨4047686,4298034⟩,
  ⟨4047553,4297908⟩,
  ⟨4047420,4297781⟩,
  ⟨4047286,4297655⟩,
  ⟨4047153,4297529⟩,
  ⟨4047020,4297403⟩,
  ⟨4046887,4297277⟩,
  ⟨4046754,4297151⟩,
  ⟨4046621,4297024⟩,
  ⟨4046487,4296898⟩
]

theorem screenA247400Block03488_03520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03488 screenA247400Boundary03520 screenA247400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3488 screenA247400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03520_03552 : List CellEndpoint := [
  ⟨4046354,4296772⟩,
  ⟨4046221,4296646⟩,
  ⟨4046088,4296520⟩,
  ⟨4045955,4296394⟩,
  ⟨4045823,4296269⟩,
  ⟨4045690,4296143⟩,
  ⟨4045557,4296017⟩,
  ⟨4045424,4295891⟩,
  ⟨4045291,4295765⟩,
  ⟨4045158,4295640⟩,
  ⟨4045026,4295514⟩,
  ⟨4044893,4295388⟩,
  ⟨4044760,4295263⟩,
  ⟨4044628,4295137⟩,
  ⟨4044495,4295011⟩,
  ⟨4044363,4294886⟩,
  ⟨4044230,4294760⟩,
  ⟨4044098,4294635⟩,
  ⟨4043965,4294510⟩,
  ⟨4043833,4294384⟩,
  ⟨4043700,4294259⟩,
  ⟨4043568,4294133⟩,
  ⟨4043436,4294008⟩,
  ⟨4043304,4293883⟩,
  ⟨4043171,4293758⟩,
  ⟨4043039,4293632⟩,
  ⟨4042907,4293507⟩,
  ⟨4042775,4293382⟩,
  ⟨4042643,4293257⟩,
  ⟨4042511,4293132⟩,
  ⟨4042379,4293007⟩,
  ⟨4042247,4292882⟩
]

theorem screenA247400Block03520_03552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03520 screenA247400Boundary03552 screenA247400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3520 screenA247400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03552_03584 : List CellEndpoint := [
  ⟨4042115,4292757⟩,
  ⟨4041983,4292632⟩,
  ⟨4041851,4292507⟩,
  ⟨4041719,4292382⟩,
  ⟨4041587,4292257⟩,
  ⟨4041455,4292132⟩,
  ⟨4041323,4292007⟩,
  ⟨4041192,4291883⟩,
  ⟨4041060,4291758⟩,
  ⟨4040928,4291633⟩,
  ⟨4040797,4291509⟩,
  ⟨4040665,4291384⟩,
  ⟨4040533,4291259⟩,
  ⟨4040402,4291135⟩,
  ⟨4040270,4291010⟩,
  ⟨4040139,4290886⟩,
  ⟨4040007,4290761⟩,
  ⟨4039876,4290637⟩,
  ⟨4039745,4290512⟩,
  ⟨4039613,4290388⟩,
  ⟨4039482,4290264⟩,
  ⟨4039351,4290139⟩,
  ⟨4039219,4290015⟩,
  ⟨4039088,4289891⟩,
  ⟨4038957,4289767⟩,
  ⟨4038826,4289642⟩,
  ⟨4038695,4289518⟩,
  ⟨4038564,4289394⟩,
  ⟨4038433,4289270⟩,
  ⟨4038302,4289146⟩,
  ⟨4038171,4289022⟩,
  ⟨4038040,4288898⟩
]

theorem screenA247400Block03552_03584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03552 screenA247400Boundary03584 screenA247400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3552 screenA247400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03072_03136 : List CellEndpoint := screenA247400Rows03072_03104++screenA247400Rows03104_03136
theorem screenA247400Block03072_03136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary03136 screenA247400Rows03072_03136 :=
  screenA247400Block03072_03104.append screenA247400Block03104_03136

def screenA247400Rows03136_03200 : List CellEndpoint := screenA247400Rows03136_03168++screenA247400Rows03168_03200
theorem screenA247400Block03136_03200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03136 screenA247400Boundary03200 screenA247400Rows03136_03200 :=
  screenA247400Block03136_03168.append screenA247400Block03168_03200

def screenA247400Rows03072_03200 : List CellEndpoint := screenA247400Rows03072_03136++screenA247400Rows03136_03200
theorem screenA247400Block03072_03200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary03200 screenA247400Rows03072_03200 :=
  screenA247400Block03072_03136.append screenA247400Block03136_03200

def screenA247400Rows03200_03264 : List CellEndpoint := screenA247400Rows03200_03232++screenA247400Rows03232_03264
theorem screenA247400Block03200_03264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03200 screenA247400Boundary03264 screenA247400Rows03200_03264 :=
  screenA247400Block03200_03232.append screenA247400Block03232_03264

def screenA247400Rows03264_03328 : List CellEndpoint := screenA247400Rows03264_03296++screenA247400Rows03296_03328
theorem screenA247400Block03264_03328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03264 screenA247400Boundary03328 screenA247400Rows03264_03328 :=
  screenA247400Block03264_03296.append screenA247400Block03296_03328

def screenA247400Rows03200_03328 : List CellEndpoint := screenA247400Rows03200_03264++screenA247400Rows03264_03328
theorem screenA247400Block03200_03328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03200 screenA247400Boundary03328 screenA247400Rows03200_03328 :=
  screenA247400Block03200_03264.append screenA247400Block03264_03328

def screenA247400Rows03072_03328 : List CellEndpoint := screenA247400Rows03072_03200++screenA247400Rows03200_03328
theorem screenA247400Block03072_03328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary03328 screenA247400Rows03072_03328 :=
  screenA247400Block03072_03200.append screenA247400Block03200_03328

def screenA247400Rows03328_03392 : List CellEndpoint := screenA247400Rows03328_03360++screenA247400Rows03360_03392
theorem screenA247400Block03328_03392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03328 screenA247400Boundary03392 screenA247400Rows03328_03392 :=
  screenA247400Block03328_03360.append screenA247400Block03360_03392

def screenA247400Rows03392_03456 : List CellEndpoint := screenA247400Rows03392_03424++screenA247400Rows03424_03456
theorem screenA247400Block03392_03456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03392 screenA247400Boundary03456 screenA247400Rows03392_03456 :=
  screenA247400Block03392_03424.append screenA247400Block03424_03456

def screenA247400Rows03328_03456 : List CellEndpoint := screenA247400Rows03328_03392++screenA247400Rows03392_03456
theorem screenA247400Block03328_03456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03328 screenA247400Boundary03456 screenA247400Rows03328_03456 :=
  screenA247400Block03328_03392.append screenA247400Block03392_03456

def screenA247400Rows03456_03520 : List CellEndpoint := screenA247400Rows03456_03488++screenA247400Rows03488_03520
theorem screenA247400Block03456_03520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03456 screenA247400Boundary03520 screenA247400Rows03456_03520 :=
  screenA247400Block03456_03488.append screenA247400Block03488_03520

def screenA247400Rows03520_03584 : List CellEndpoint := screenA247400Rows03520_03552++screenA247400Rows03552_03584
theorem screenA247400Block03520_03584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03520 screenA247400Boundary03584 screenA247400Rows03520_03584 :=
  screenA247400Block03520_03552.append screenA247400Block03552_03584

def screenA247400Rows03456_03584 : List CellEndpoint := screenA247400Rows03456_03520++screenA247400Rows03520_03584
theorem screenA247400Block03456_03584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03456 screenA247400Boundary03584 screenA247400Rows03456_03584 :=
  screenA247400Block03456_03520.append screenA247400Block03520_03584

def screenA247400Rows03328_03584 : List CellEndpoint := screenA247400Rows03328_03456++screenA247400Rows03456_03584
theorem screenA247400Block03328_03584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03328 screenA247400Boundary03584 screenA247400Rows03328_03584 :=
  screenA247400Block03328_03456.append screenA247400Block03456_03584

def screenA247400Rows03072_03584 : List CellEndpoint := screenA247400Rows03072_03328++screenA247400Rows03328_03584
theorem screenA247400Block03072_03584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary03584 screenA247400Rows03072_03584 :=
  screenA247400Block03072_03328.append screenA247400Block03328_03584

end V8.RealModel.ScreenGrid
