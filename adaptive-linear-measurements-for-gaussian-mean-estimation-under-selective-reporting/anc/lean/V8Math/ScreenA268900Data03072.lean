import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows03072_03104 : List CellEndpoint := [
  ⟨4129105,4375218⟩,
  ⟨4128956,4375076⟩,
  ⟨4128806,4374934⟩,
  ⟨4128657,4374792⟩,
  ⟨4128507,4374650⟩,
  ⟨4128358,4374508⟩,
  ⟨4128208,4374367⟩,
  ⟨4128059,4374225⟩,
  ⟨4127910,4374083⟩,
  ⟨4127760,4373941⟩,
  ⟨4127611,4373800⟩,
  ⟨4127462,4373658⟩,
  ⟨4127313,4373517⟩,
  ⟨4127164,4373375⟩,
  ⟨4127015,4373234⟩,
  ⟨4126866,4373092⟩,
  ⟨4126717,4372951⟩,
  ⟨4126568,4372810⟩,
  ⟨4126419,4372668⟩,
  ⟨4126270,4372527⟩,
  ⟨4126121,4372386⟩,
  ⟨4125972,4372245⟩,
  ⟨4125824,4372104⟩,
  ⟨4125675,4371963⟩,
  ⟨4125526,4371822⟩,
  ⟨4125378,4371681⟩,
  ⟨4125229,4371540⟩,
  ⟨4125081,4371399⟩,
  ⟨4124932,4371258⟩,
  ⟨4124784,4371117⟩,
  ⟨4124635,4370976⟩,
  ⟨4124487,4370836⟩
]

theorem screenA268900Block03072_03104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03072 screenA268900Boundary03104 screenA268900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3072 screenA268900Rows03072_03104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03104_03136 : List CellEndpoint := [
  ⟨4124339,4370695⟩,
  ⟨4124190,4370554⟩,
  ⟨4124042,4370414⟩,
  ⟨4123894,4370273⟩,
  ⟨4123746,4370132⟩,
  ⟨4123598,4369992⟩,
  ⟨4123450,4369852⟩,
  ⟨4123302,4369711⟩,
  ⟨4123154,4369571⟩,
  ⟨4123006,4369430⟩,
  ⟨4122858,4369290⟩,
  ⟨4122710,4369150⟩,
  ⟨4122563,4369010⟩,
  ⟨4122415,4368870⟩,
  ⟨4122267,4368729⟩,
  ⟨4122119,4368589⟩,
  ⟨4121972,4368449⟩,
  ⟨4121824,4368309⟩,
  ⟨4121677,4368169⟩,
  ⟨4121529,4368029⟩,
  ⟨4121382,4367890⟩,
  ⟨4121234,4367750⟩,
  ⟨4121087,4367610⟩,
  ⟨4120940,4367470⟩,
  ⟨4120793,4367330⟩,
  ⟨4120645,4367191⟩,
  ⟨4120498,4367051⟩,
  ⟨4120351,4366911⟩,
  ⟨4120204,4366772⟩,
  ⟨4120057,4366632⟩,
  ⟨4119910,4366493⟩,
  ⟨4119763,4366353⟩
]

theorem screenA268900Block03104_03136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03104 screenA268900Boundary03136 screenA268900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3104 screenA268900Rows03104_03136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03136_03168 : List CellEndpoint := [
  ⟨4119616,4366214⟩,
  ⟨4119469,4366075⟩,
  ⟨4119322,4365935⟩,
  ⟨4119175,4365796⟩,
  ⟨4119029,4365657⟩,
  ⟨4118882,4365518⟩,
  ⟨4118735,4365379⟩,
  ⟨4118589,4365239⟩,
  ⟨4118442,4365100⟩,
  ⟨4118295,4364961⟩,
  ⟨4118149,4364822⟩,
  ⟨4118002,4364683⟩,
  ⟨4117856,4364545⟩,
  ⟨4117710,4364406⟩,
  ⟨4117563,4364267⟩,
  ⟨4117417,4364128⟩,
  ⟨4117271,4363989⟩,
  ⟨4117125,4363851⟩,
  ⟨4116978,4363712⟩,
  ⟨4116832,4363573⟩,
  ⟨4116686,4363435⟩,
  ⟨4116540,4363296⟩,
  ⟨4116394,4363158⟩,
  ⟨4116248,4363019⟩,
  ⟨4116102,4362881⟩,
  ⟨4115956,4362742⟩,
  ⟨4115810,4362604⟩,
  ⟨4115665,4362466⟩,
  ⟨4115519,4362327⟩,
  ⟨4115373,4362189⟩,
  ⟨4115227,4362051⟩,
  ⟨4115082,4361913⟩
]

theorem screenA268900Block03136_03168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03136 screenA268900Boundary03168 screenA268900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3136 screenA268900Rows03136_03168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03168_03200 : List CellEndpoint := [
  ⟨4114936,4361775⟩,
  ⟨4114791,4361637⟩,
  ⟨4114645,4361499⟩,
  ⟨4114500,4361361⟩,
  ⟨4114354,4361223⟩,
  ⟨4114209,4361085⟩,
  ⟨4114064,4360947⟩,
  ⟨4113918,4360809⟩,
  ⟨4113773,4360671⟩,
  ⟨4113628,4360533⟩,
  ⟨4113483,4360396⟩,
  ⟨4113337,4360258⟩,
  ⟨4113192,4360120⟩,
  ⟨4113047,4359983⟩,
  ⟨4112902,4359845⟩,
  ⟨4112757,4359708⟩,
  ⟨4112612,4359570⟩,
  ⟨4112467,4359433⟩,
  ⟨4112323,4359295⟩,
  ⟨4112178,4359158⟩,
  ⟨4112033,4359021⟩,
  ⟨4111888,4358883⟩,
  ⟨4111743,4358746⟩,
  ⟨4111599,4358609⟩,
  ⟨4111454,4358472⟩,
  ⟨4111310,4358335⟩,
  ⟨4111165,4358198⟩,
  ⟨4111021,4358060⟩,
  ⟨4110876,4357923⟩,
  ⟨4110732,4357786⟩,
  ⟨4110587,4357650⟩,
  ⟨4110443,4357513⟩
]

theorem screenA268900Block03168_03200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03168 screenA268900Boundary03200 screenA268900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3168 screenA268900Rows03168_03200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03200_03232 : List CellEndpoint := [
  ⟨4110299,4357376⟩,
  ⟨4110155,4357239⟩,
  ⟨4110010,4357102⟩,
  ⟨4109866,4356965⟩,
  ⟨4109722,4356829⟩,
  ⟨4109578,4356692⟩,
  ⟨4109434,4356555⟩,
  ⟨4109290,4356419⟩,
  ⟨4109146,4356282⟩,
  ⟨4109002,4356146⟩,
  ⟨4108858,4356009⟩,
  ⟨4108714,4355873⟩,
  ⟨4108570,4355736⟩,
  ⟨4108427,4355600⟩,
  ⟨4108283,4355464⟩,
  ⟨4108139,4355328⟩,
  ⟨4107996,4355191⟩,
  ⟨4107852,4355055⟩,
  ⟨4107708,4354919⟩,
  ⟨4107565,4354783⟩,
  ⟨4107421,4354647⟩,
  ⟨4107278,4354511⟩,
  ⟨4107135,4354375⟩,
  ⟨4106991,4354239⟩,
  ⟨4106848,4354103⟩,
  ⟨4106705,4353967⟩,
  ⟨4106561,4353831⟩,
  ⟨4106418,4353695⟩,
  ⟨4106275,4353559⟩,
  ⟨4106132,4353424⟩,
  ⟨4105989,4353288⟩,
  ⟨4105846,4353152⟩
]

theorem screenA268900Block03200_03232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03200 screenA268900Boundary03232 screenA268900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3200 screenA268900Rows03200_03232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03232_03264 : List CellEndpoint := [
  ⟨4105703,4353017⟩,
  ⟨4105560,4352881⟩,
  ⟨4105417,4352746⟩,
  ⟨4105274,4352610⟩,
  ⟨4105131,4352475⟩,
  ⟨4104988,4352339⟩,
  ⟨4104846,4352204⟩,
  ⟨4104703,4352068⟩,
  ⟨4104560,4351933⟩,
  ⟨4104418,4351798⟩,
  ⟨4104275,4351662⟩,
  ⟨4104132,4351527⟩,
  ⟨4103990,4351392⟩,
  ⟨4103847,4351257⟩,
  ⟨4103705,4351122⟩,
  ⟨4103562,4350987⟩,
  ⟨4103420,4350852⟩,
  ⟨4103278,4350717⟩,
  ⟨4103135,4350582⟩,
  ⟨4102993,4350447⟩,
  ⟨4102851,4350312⟩,
  ⟨4102709,4350177⟩,
  ⟨4102567,4350042⟩,
  ⟨4102425,4349908⟩,
  ⟨4102283,4349773⟩,
  ⟨4102141,4349638⟩,
  ⟨4101999,4349504⟩,
  ⟨4101857,4349369⟩,
  ⟨4101715,4349234⟩,
  ⟨4101573,4349100⟩,
  ⟨4101431,4348965⟩,
  ⟨4101289,4348831⟩
]

theorem screenA268900Block03232_03264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03232 screenA268900Boundary03264 screenA268900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3232 screenA268900Rows03232_03264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03264_03296 : List CellEndpoint := [
  ⟨4101147,4348697⟩,
  ⟨4101006,4348562⟩,
  ⟨4100864,4348428⟩,
  ⟨4100722,4348293⟩,
  ⟨4100581,4348159⟩,
  ⟨4100439,4348025⟩,
  ⟨4100298,4347891⟩,
  ⟨4100156,4347757⟩,
  ⟨4100015,4347623⟩,
  ⟨4099874,4347488⟩,
  ⟨4099732,4347354⟩,
  ⟨4099591,4347220⟩,
  ⟨4099450,4347086⟩,
  ⟨4099308,4346952⟩,
  ⟨4099167,4346819⟩,
  ⟨4099026,4346685⟩,
  ⟨4098885,4346551⟩,
  ⟨4098744,4346417⟩,
  ⟨4098603,4346283⟩,
  ⟨4098462,4346150⟩,
  ⟨4098321,4346016⟩,
  ⟨4098180,4345882⟩,
  ⟨4098039,4345749⟩,
  ⟨4097898,4345615⟩,
  ⟨4097757,4345482⟩,
  ⟨4097616,4345348⟩,
  ⟨4097476,4345215⟩,
  ⟨4097335,4345081⟩,
  ⟨4097194,4344948⟩,
  ⟨4097054,4344814⟩,
  ⟨4096913,4344681⟩,
  ⟨4096773,4344548⟩
]

theorem screenA268900Block03264_03296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03264 screenA268900Boundary03296 screenA268900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3264 screenA268900Rows03264_03296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03296_03328 : List CellEndpoint := [
  ⟨4096632,4344415⟩,
  ⟨4096492,4344281⟩,
  ⟨4096351,4344148⟩,
  ⟨4096211,4344015⟩,
  ⟨4096070,4343882⟩,
  ⟨4095930,4343749⟩,
  ⟨4095790,4343616⟩,
  ⟨4095650,4343483⟩,
  ⟨4095509,4343350⟩,
  ⟨4095369,4343217⟩,
  ⟨4095229,4343084⟩,
  ⟨4095089,4342952⟩,
  ⟨4094949,4342819⟩,
  ⟨4094809,4342686⟩,
  ⟨4094669,4342553⟩,
  ⟨4094529,4342421⟩,
  ⟨4094389,4342288⟩,
  ⟨4094249,4342155⟩,
  ⟨4094109,4342023⟩,
  ⟨4093970,4341890⟩,
  ⟨4093830,4341758⟩,
  ⟨4093690,4341625⟩,
  ⟨4093550,4341493⟩,
  ⟨4093411,4341360⟩,
  ⟨4093271,4341228⟩,
  ⟨4093132,4341096⟩,
  ⟨4092992,4340963⟩,
  ⟨4092853,4340831⟩,
  ⟨4092713,4340699⟩,
  ⟨4092574,4340567⟩,
  ⟨4092434,4340435⟩,
  ⟨4092295,4340302⟩
]

theorem screenA268900Block03296_03328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03296 screenA268900Boundary03328 screenA268900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3296 screenA268900Rows03296_03328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03072_03136 : List CellEndpoint := screenA268900Rows03072_03104++screenA268900Rows03104_03136
theorem screenA268900Block03072_03136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03072 screenA268900Boundary03136 screenA268900Rows03072_03136 :=
  screenA268900Block03072_03104.append screenA268900Block03104_03136

def screenA268900Rows03136_03200 : List CellEndpoint := screenA268900Rows03136_03168++screenA268900Rows03168_03200
theorem screenA268900Block03136_03200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03136 screenA268900Boundary03200 screenA268900Rows03136_03200 :=
  screenA268900Block03136_03168.append screenA268900Block03168_03200

def screenA268900Rows03072_03200 : List CellEndpoint := screenA268900Rows03072_03136++screenA268900Rows03136_03200
theorem screenA268900Block03072_03200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03072 screenA268900Boundary03200 screenA268900Rows03072_03200 :=
  screenA268900Block03072_03136.append screenA268900Block03136_03200

def screenA268900Rows03200_03264 : List CellEndpoint := screenA268900Rows03200_03232++screenA268900Rows03232_03264
theorem screenA268900Block03200_03264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03200 screenA268900Boundary03264 screenA268900Rows03200_03264 :=
  screenA268900Block03200_03232.append screenA268900Block03232_03264

def screenA268900Rows03264_03328 : List CellEndpoint := screenA268900Rows03264_03296++screenA268900Rows03296_03328
theorem screenA268900Block03264_03328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03264 screenA268900Boundary03328 screenA268900Rows03264_03328 :=
  screenA268900Block03264_03296.append screenA268900Block03296_03328

def screenA268900Rows03200_03328 : List CellEndpoint := screenA268900Rows03200_03264++screenA268900Rows03264_03328
theorem screenA268900Block03200_03328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03200 screenA268900Boundary03328 screenA268900Rows03200_03328 :=
  screenA268900Block03200_03264.append screenA268900Block03264_03328

def screenA268900Rows03072_03328 : List CellEndpoint := screenA268900Rows03072_03200++screenA268900Rows03200_03328
theorem screenA268900Block03072_03328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03072 screenA268900Boundary03328 screenA268900Rows03072_03328 :=
  screenA268900Block03072_03200.append screenA268900Block03200_03328

end V8.RealModel.ScreenGrid
