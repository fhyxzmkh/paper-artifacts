import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows02048_02080 : List CellEndpoint := [
  ⟨4130667,4376770⟩,
  ⟨4130443,4376557⟩,
  ⟨4130218,4376344⟩,
  ⟨4129994,4376132⟩,
  ⟨4129770,4375919⟩,
  ⟨4129546,4375707⟩,
  ⟨4129323,4375494⟩,
  ⟨4129099,4375282⟩,
  ⟨4128875,4375070⟩,
  ⟨4128652,4374857⟩,
  ⟨4128428,4374645⟩,
  ⟨4128205,4374433⟩,
  ⟨4127982,4374222⟩,
  ⟨4127758,4374010⟩,
  ⟨4127535,4373798⟩,
  ⟨4127312,4373586⟩,
  ⟨4127090,4373375⟩,
  ⟨4126867,4373164⟩,
  ⟨4126644,4372952⟩,
  ⟨4126422,4372741⟩,
  ⟨4126199,4372530⟩,
  ⟨4125977,4372319⟩,
  ⟨4125755,4372108⟩,
  ⟨4125532,4371897⟩,
  ⟨4125310,4371686⟩,
  ⟨4125088,4371476⟩,
  ⟨4124866,4371265⟩,
  ⟨4124645,4371055⟩,
  ⟨4124423,4370844⟩,
  ⟨4124201,4370634⟩,
  ⟨4123980,4370424⟩,
  ⟨4123758,4370214⟩
]

theorem screenA125000Block02048_02080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary02080 screenA125000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2048 screenA125000Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02080_02112 : List CellEndpoint := [
  ⟨4123537,4370004⟩,
  ⟨4123316,4369794⟩,
  ⟨4123095,4369584⟩,
  ⟨4122874,4369374⟩,
  ⟨4122653,4369165⟩,
  ⟨4122432,4368955⟩,
  ⟨4122211,4368746⟩,
  ⟨4121991,4368536⟩,
  ⟨4121770,4368327⟩,
  ⟨4121550,4368118⟩,
  ⟨4121329,4367909⟩,
  ⟨4121109,4367700⟩,
  ⟨4120889,4367491⟩,
  ⟨4120669,4367282⟩,
  ⟨4120449,4367073⟩,
  ⟨4120229,4366865⟩,
  ⟨4120009,4366656⟩,
  ⟨4119789,4366447⟩,
  ⟨4119570,4366239⟩,
  ⟨4119350,4366031⟩,
  ⟨4119131,4365823⟩,
  ⟨4118911,4365615⟩,
  ⟨4118692,4365407⟩,
  ⟨4118473,4365199⟩,
  ⟨4118254,4364991⟩,
  ⟨4118035,4364783⟩,
  ⟨4117816,4364575⟩,
  ⟨4117597,4364368⟩,
  ⟨4117379,4364160⟩,
  ⟨4117160,4363953⟩,
  ⟨4116942,4363746⟩,
  ⟨4116723,4363538⟩
]

theorem screenA125000Block02080_02112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02080 screenA125000Boundary02112 screenA125000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2080 screenA125000Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02112_02144 : List CellEndpoint := [
  ⟨4116505,4363331⟩,
  ⟨4116287,4363124⟩,
  ⟨4116069,4362917⟩,
  ⟨4115851,4362710⟩,
  ⟨4115633,4362504⟩,
  ⟨4115415,4362297⟩,
  ⟨4115197,4362090⟩,
  ⟨4114979,4361884⟩,
  ⟨4114762,4361678⟩,
  ⟨4114544,4361471⟩,
  ⟨4114327,4361265⟩,
  ⟨4114110,4361059⟩,
  ⟨4113893,4360853⟩,
  ⟨4113675,4360647⟩,
  ⟨4113458,4360441⟩,
  ⟨4113242,4360235⟩,
  ⟨4113025,4360029⟩,
  ⟨4112808,4359824⟩,
  ⟨4112591,4359618⟩,
  ⟨4112375,4359413⟩,
  ⟨4112158,4359208⟩,
  ⟨4111942,4359002⟩,
  ⟨4111726,4358797⟩,
  ⟨4111509,4358592⟩,
  ⟨4111293,4358387⟩,
  ⟨4111077,4358182⟩,
  ⟨4110861,4357977⟩,
  ⟨4110646,4357772⟩,
  ⟨4110430,4357568⟩,
  ⟨4110214,4357363⟩,
  ⟨4109999,4357159⟩,
  ⟨4109783,4356954⟩
]

theorem screenA125000Block02112_02144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02112 screenA125000Boundary02144 screenA125000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2112 screenA125000Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02144_02176 : List CellEndpoint := [
  ⟨4109568,4356750⟩,
  ⟨4109353,4356546⟩,
  ⟨4109137,4356342⟩,
  ⟨4108922,4356138⟩,
  ⟨4108707,4355934⟩,
  ⟨4108492,4355730⟩,
  ⟨4108278,4355526⟩,
  ⟨4108063,4355322⟩,
  ⟨4107848,4355119⟩,
  ⟨4107634,4354915⟩,
  ⟨4107419,4354712⟩,
  ⟨4107205,4354508⟩,
  ⟨4106990,4354305⟩,
  ⟨4106776,4354102⟩,
  ⟨4106562,4353899⟩,
  ⟨4106348,4353696⟩,
  ⟨4106134,4353493⟩,
  ⟨4105920,4353290⟩,
  ⟨4105707,4353087⟩,
  ⟨4105493,4352885⟩,
  ⟨4105279,4352682⟩,
  ⟨4105066,4352479⟩,
  ⟨4104852,4352277⟩,
  ⟨4104639,4352075⟩,
  ⟨4104426,4351872⟩,
  ⟨4104213,4351670⟩,
  ⟨4104000,4351468⟩,
  ⟨4103787,4351266⟩,
  ⟨4103574,4351064⟩,
  ⟨4103361,4350862⟩,
  ⟨4103148,4350661⟩,
  ⟨4102936,4350459⟩
]

theorem screenA125000Block02144_02176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02144 screenA125000Boundary02176 screenA125000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2144 screenA125000Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02176_02208 : List CellEndpoint := [
  ⟨4102723,4350257⟩,
  ⟨4102511,4350056⟩,
  ⟨4102298,4349855⟩,
  ⟨4102086,4349653⟩,
  ⟨4101874,4349452⟩,
  ⟨4101662,4349251⟩,
  ⟨4101450,4349050⟩,
  ⟨4101238,4348849⟩,
  ⟨4101026,4348648⟩,
  ⟨4100814,4348447⟩,
  ⟨4100603,4348246⟩,
  ⟨4100391,4348046⟩,
  ⟨4100180,4347845⟩,
  ⟨4099968,4347645⟩,
  ⟨4099757,4347444⟩,
  ⟨4099546,4347244⟩,
  ⟨4099335,4347044⟩,
  ⟨4099124,4346843⟩,
  ⟨4098913,4346643⟩,
  ⟨4098702,4346443⟩,
  ⟨4098491,4346243⟩,
  ⟨4098280,4346044⟩,
  ⟨4098070,4345844⟩,
  ⟨4097859,4345644⟩,
  ⟨4097649,4345445⟩,
  ⟨4097438,4345245⟩,
  ⟨4097228,4345046⟩,
  ⟨4097018,4344846⟩,
  ⟨4096808,4344647⟩,
  ⟨4096598,4344448⟩,
  ⟨4096388,4344249⟩,
  ⟨4096178,4344050⟩
]

theorem screenA125000Block02176_02208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02176 screenA125000Boundary02208 screenA125000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2176 screenA125000Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02208_02240 : List CellEndpoint := [
  ⟨4095968,4343851⟩,
  ⟨4095758,4343652⟩,
  ⟨4095549,4343453⟩,
  ⟨4095339,4343255⟩,
  ⟨4095130,4343056⟩,
  ⟨4094921,4342858⟩,
  ⟨4094711,4342659⟩,
  ⟨4094502,4342461⟩,
  ⟨4094293,4342262⟩,
  ⟨4094084,4342064⟩,
  ⟨4093875,4341866⟩,
  ⟨4093666,4341668⟩,
  ⟨4093458,4341470⟩,
  ⟨4093249,4341272⟩,
  ⟨4093040,4341075⟩,
  ⟨4092832,4340877⟩,
  ⟨4092624,4340679⟩,
  ⟨4092415,4340482⟩,
  ⟨4092207,4340284⟩,
  ⟨4091999,4340087⟩,
  ⟨4091791,4339889⟩,
  ⟨4091583,4339692⟩,
  ⟨4091375,4339495⟩,
  ⟨4091167,4339298⟩,
  ⟨4090959,4339101⟩,
  ⟨4090752,4338904⟩,
  ⟨4090544,4338707⟩,
  ⟨4090337,4338511⟩,
  ⟨4090129,4338314⟩,
  ⟨4089922,4338117⟩,
  ⟨4089715,4337921⟩,
  ⟨4089507,4337724⟩
]

theorem screenA125000Block02208_02240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02208 screenA125000Boundary02240 screenA125000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2208 screenA125000Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02240_02272 : List CellEndpoint := [
  ⟨4089300,4337528⟩,
  ⟨4089093,4337332⟩,
  ⟨4088887,4337136⟩,
  ⟨4088680,4336940⟩,
  ⟨4088473,4336744⟩,
  ⟨4088266,4336548⟩,
  ⟨4088060,4336352⟩,
  ⟨4087853,4336156⟩,
  ⟨4087647,4335960⟩,
  ⟨4087440,4335765⟩,
  ⟨4087234,4335569⟩,
  ⟨4087028,4335374⟩,
  ⟨4086822,4335178⟩,
  ⟨4086616,4334983⟩,
  ⟨4086410,4334788⟩,
  ⟨4086204,4334592⟩,
  ⟨4085999,4334397⟩,
  ⟨4085793,4334202⟩,
  ⟨4085587,4334007⟩,
  ⟨4085382,4333813⟩,
  ⟨4085176,4333618⟩,
  ⟨4084971,4333423⟩,
  ⟨4084766,4333229⟩,
  ⟨4084561,4333034⟩,
  ⟨4084355,4332840⟩,
  ⟨4084150,4332645⟩,
  ⟨4083945,4332451⟩,
  ⟨4083741,4332257⟩,
  ⟨4083536,4332063⟩,
  ⟨4083331,4331868⟩,
  ⟨4083127,4331674⟩,
  ⟨4082922,4331481⟩
]

theorem screenA125000Block02240_02272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02240 screenA125000Boundary02272 screenA125000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2240 screenA125000Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02272_02304 : List CellEndpoint := [
  ⟨4082718,4331287⟩,
  ⟨4082513,4331093⟩,
  ⟨4082309,4330899⟩,
  ⟨4082105,4330706⟩,
  ⟨4081901,4330512⟩,
  ⟨4081696,4330319⟩,
  ⟨4081493,4330125⟩,
  ⟨4081289,4329932⟩,
  ⟨4081085,4329739⟩,
  ⟨4080881,4329546⟩,
  ⟨4080677,4329353⟩,
  ⟨4080474,4329160⟩,
  ⟨4080270,4328967⟩,
  ⟨4080067,4328774⟩,
  ⟨4079864,4328581⟩,
  ⟨4079660,4328388⟩,
  ⟨4079457,4328196⟩,
  ⟨4079254,4328003⟩,
  ⟨4079051,4327811⟩,
  ⟨4078848,4327619⟩,
  ⟨4078645,4327426⟩,
  ⟨4078443,4327234⟩,
  ⟨4078240,4327042⟩,
  ⟨4078037,4326850⟩,
  ⟨4077835,4326658⟩,
  ⟨4077632,4326466⟩,
  ⟨4077430,4326274⟩,
  ⟨4077228,4326082⟩,
  ⟨4077025,4325891⟩,
  ⟨4076823,4325699⟩,
  ⟨4076621,4325507⟩,
  ⟨4076419,4325316⟩
]

theorem screenA125000Block02272_02304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02272 screenA125000Boundary02304 screenA125000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2272 screenA125000Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02304_02336 : List CellEndpoint := [
  ⟨4076217,4325125⟩,
  ⟨4076015,4324933⟩,
  ⟨4075814,4324742⟩,
  ⟨4075612,4324551⟩,
  ⟨4075410,4324360⟩,
  ⟨4075209,4324169⟩,
  ⟨4075008,4323978⟩,
  ⟨4074806,4323787⟩,
  ⟨4074605,4323596⟩,
  ⟨4074404,4323405⟩,
  ⟨4074203,4323215⟩,
  ⟨4074002,4323024⟩,
  ⟨4073801,4322834⟩,
  ⟨4073600,4322643⟩,
  ⟨4073399,4322453⟩,
  ⟨4073198,4322263⟩,
  ⟨4072997,4322073⟩,
  ⟨4072797,4321882⟩,
  ⟨4072596,4321692⟩,
  ⟨4072396,4321502⟩,
  ⟨4072196,4321313⟩,
  ⟨4071995,4321123⟩,
  ⟨4071795,4320933⟩,
  ⟨4071595,4320743⟩,
  ⟨4071395,4320554⟩,
  ⟨4071195,4320364⟩,
  ⟨4070995,4320175⟩,
  ⟨4070795,4319985⟩,
  ⟨4070596,4319796⟩,
  ⟨4070396,4319607⟩,
  ⟨4070196,4319418⟩,
  ⟨4069997,4319229⟩
]

theorem screenA125000Block02304_02336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02304 screenA125000Boundary02336 screenA125000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2304 screenA125000Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02336_02368 : List CellEndpoint := [
  ⟨4069797,4319040⟩,
  ⟨4069598,4318851⟩,
  ⟨4069399,4318662⟩,
  ⟨4069200,4318473⟩,
  ⟨4069001,4318284⟩,
  ⟨4068801,4318096⟩,
  ⟨4068603,4317907⟩,
  ⟨4068404,4317719⟩,
  ⟨4068205,4317530⟩,
  ⟨4068006,4317342⟩,
  ⟨4067807,4317153⟩,
  ⟨4067609,4316965⟩,
  ⟨4067410,4316777⟩,
  ⟨4067212,4316589⟩,
  ⟨4067014,4316401⟩,
  ⟨4066815,4316213⟩,
  ⟨4066617,4316025⟩,
  ⟨4066419,4315838⟩,
  ⟨4066221,4315650⟩,
  ⟨4066023,4315462⟩,
  ⟨4065825,4315275⟩,
  ⟨4065627,4315087⟩,
  ⟨4065429,4314900⟩,
  ⟨4065232,4314712⟩,
  ⟨4065034,4314525⟩,
  ⟨4064837,4314338⟩,
  ⟨4064639,4314151⟩,
  ⟨4064442,4313964⟩,
  ⟨4064244,4313777⟩,
  ⟨4064047,4313590⟩,
  ⟨4063850,4313403⟩,
  ⟨4063653,4313216⟩
]

theorem screenA125000Block02336_02368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02336 screenA125000Boundary02368 screenA125000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2336 screenA125000Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02368_02400 : List CellEndpoint := [
  ⟨4063456,4313030⟩,
  ⟨4063259,4312843⟩,
  ⟨4063062,4312656⟩,
  ⟨4062865,4312470⟩,
  ⟨4062669,4312284⟩,
  ⟨4062472,4312097⟩,
  ⟨4062275,4311911⟩,
  ⟨4062079,4311725⟩,
  ⟨4061883,4311539⟩,
  ⟨4061686,4311353⟩,
  ⟨4061490,4311167⟩,
  ⟨4061294,4310981⟩,
  ⟨4061098,4310795⟩,
  ⟨4060902,4310609⟩,
  ⟨4060706,4310423⟩,
  ⟨4060510,4310238⟩,
  ⟨4060314,4310052⟩,
  ⟨4060118,4309867⟩,
  ⟨4059922,4309681⟩,
  ⟨4059727,4309496⟩,
  ⟨4059531,4309311⟩,
  ⟨4059336,4309125⟩,
  ⟨4059141,4308940⟩,
  ⟨4058945,4308755⟩,
  ⟨4058750,4308570⟩,
  ⟨4058555,4308385⟩,
  ⟨4058360,4308201⟩,
  ⟨4058165,4308016⟩,
  ⟨4057970,4307831⟩,
  ⟨4057775,4307646⟩,
  ⟨4057580,4307462⟩,
  ⟨4057385,4307277⟩
]

theorem screenA125000Block02368_02400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02368 screenA125000Boundary02400 screenA125000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2368 screenA125000Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02400_02432 : List CellEndpoint := [
  ⟨4057191,4307093⟩,
  ⟨4056996,4306909⟩,
  ⟨4056802,4306724⟩,
  ⟨4056607,4306540⟩,
  ⟨4056413,4306356⟩,
  ⟨4056219,4306172⟩,
  ⟨4056024,4305988⟩,
  ⟨4055830,4305804⟩,
  ⟨4055636,4305620⟩,
  ⟨4055442,4305436⟩,
  ⟨4055248,4305252⟩,
  ⟨4055054,4305069⟩,
  ⟨4054861,4304885⟩,
  ⟨4054667,4304702⟩,
  ⟨4054473,4304518⟩,
  ⟨4054280,4304335⟩,
  ⟨4054086,4304151⟩,
  ⟨4053893,4303968⟩,
  ⟨4053699,4303785⟩,
  ⟨4053506,4303602⟩,
  ⟨4053313,4303419⟩,
  ⟨4053120,4303236⟩,
  ⟨4052927,4303053⟩,
  ⟨4052734,4302870⟩,
  ⟨4052541,4302687⟩,
  ⟨4052348,4302504⟩,
  ⟨4052155,4302322⟩,
  ⟨4051962,4302139⟩,
  ⟨4051770,4301957⟩,
  ⟨4051577,4301774⟩,
  ⟨4051385,4301592⟩,
  ⟨4051192,4301410⟩
]

theorem screenA125000Block02400_02432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02400 screenA125000Boundary02432 screenA125000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2400 screenA125000Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02432_02464 : List CellEndpoint := [
  ⟨4051000,4301227⟩,
  ⟨4050808,4301045⟩,
  ⟨4050615,4300863⟩,
  ⟨4050423,4300681⟩,
  ⟨4050231,4300499⟩,
  ⟨4050039,4300317⟩,
  ⟨4049847,4300135⟩,
  ⟨4049655,4299954⟩,
  ⟨4049464,4299772⟩,
  ⟨4049272,4299590⟩,
  ⟨4049080,4299409⟩,
  ⟨4048889,4299227⟩,
  ⟨4048697,4299046⟩,
  ⟨4048506,4298865⟩,
  ⟨4048314,4298683⟩,
  ⟨4048123,4298502⟩,
  ⟨4047932,4298321⟩,
  ⟨4047741,4298140⟩,
  ⟨4047549,4297959⟩,
  ⟨4047358,4297778⟩,
  ⟨4047167,4297597⟩,
  ⟨4046977,4297416⟩,
  ⟨4046786,4297235⟩,
  ⟨4046595,4297055⟩,
  ⟨4046404,4296874⟩,
  ⟨4046214,4296693⟩,
  ⟨4046023,4296513⟩,
  ⟨4045833,4296333⟩,
  ⟨4045642,4296152⟩,
  ⟨4045452,4295972⟩,
  ⟨4045262,4295792⟩,
  ⟨4045072,4295612⟩
]

theorem screenA125000Block02432_02464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02432 screenA125000Boundary02464 screenA125000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2432 screenA125000Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02464_02496 : List CellEndpoint := [
  ⟨4044881,4295431⟩,
  ⟨4044691,4295251⟩,
  ⟨4044501,4295071⟩,
  ⟨4044312,4294892⟩,
  ⟨4044122,4294712⟩,
  ⟨4043932,4294532⟩,
  ⟨4043742,4294352⟩,
  ⟨4043553,4294173⟩,
  ⟨4043363,4293993⟩,
  ⟨4043174,4293814⟩,
  ⟨4042984,4293634⟩,
  ⟨4042795,4293455⟩,
  ⟨4042605,4293276⟩,
  ⟨4042416,4293096⟩,
  ⟨4042227,4292917⟩,
  ⟨4042038,4292738⟩,
  ⟨4041849,4292559⟩,
  ⟨4041660,4292380⟩,
  ⟨4041471,4292201⟩,
  ⟨4041282,4292022⟩,
  ⟨4041094,4291844⟩,
  ⟨4040905,4291665⟩,
  ⟨4040716,4291486⟩,
  ⟨4040528,4291308⟩,
  ⟨4040339,4291129⟩,
  ⟨4040151,4290951⟩,
  ⟨4039962,4290772⟩,
  ⟨4039774,4290594⟩,
  ⟨4039586,4290416⟩,
  ⟨4039398,4290237⟩,
  ⟨4039210,4290059⟩,
  ⟨4039022,4289881⟩
]

theorem screenA125000Block02464_02496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02464 screenA125000Boundary02496 screenA125000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2464 screenA125000Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02496_02528 : List CellEndpoint := [
  ⟨4038834,4289703⟩,
  ⟨4038646,4289525⟩,
  ⟨4038458,4289347⟩,
  ⟨4038270,4289170⟩,
  ⟨4038083,4288992⟩,
  ⟨4037895,4288814⟩,
  ⟨4037708,4288637⟩,
  ⟨4037520,4288459⟩,
  ⟨4037333,4288282⟩,
  ⟨4037145,4288104⟩,
  ⟨4036958,4287927⟩,
  ⟨4036771,4287750⟩,
  ⟨4036584,4287572⟩,
  ⟨4036397,4287395⟩,
  ⟨4036210,4287218⟩,
  ⟨4036023,4287041⟩,
  ⟨4035836,4286864⟩,
  ⟨4035649,4286687⟩,
  ⟨4035462,4286510⟩,
  ⟨4035276,4286334⟩,
  ⟨4035089,4286157⟩,
  ⟨4034903,4285980⟩,
  ⟨4034716,4285804⟩,
  ⟨4034530,4285627⟩,
  ⟨4034343,4285451⟩,
  ⟨4034157,4285274⟩,
  ⟨4033971,4285098⟩,
  ⟨4033785,4284922⟩,
  ⟨4033599,4284745⟩,
  ⟨4033413,4284569⟩,
  ⟨4033227,4284393⟩,
  ⟨4033041,4284217⟩
]

theorem screenA125000Block02496_02528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02496 screenA125000Boundary02528 screenA125000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2496 screenA125000Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02528_02560 : List CellEndpoint := [
  ⟨4032855,4284041⟩,
  ⟨4032669,4283865⟩,
  ⟨4032484,4283690⟩,
  ⟨4032298,4283514⟩,
  ⟨4032113,4283338⟩,
  ⟨4031927,4283162⟩,
  ⟨4031742,4282987⟩,
  ⟨4031556,4282811⟩,
  ⟨4031371,4282636⟩,
  ⟨4031186,4282460⟩,
  ⟨4031001,4282285⟩,
  ⟨4030816,4282110⟩,
  ⟨4030631,4281935⟩,
  ⟨4030446,4281760⟩,
  ⟨4030261,4281584⟩,
  ⟨4030076,4281409⟩,
  ⟨4029891,4281235⟩,
  ⟨4029706,4281060⟩,
  ⟨4029522,4280885⟩,
  ⟨4029337,4280710⟩,
  ⟨4029153,4280535⟩,
  ⟨4028968,4280361⟩,
  ⟨4028784,4280186⟩,
  ⟨4028600,4280012⟩,
  ⟨4028415,4279837⟩,
  ⟨4028231,4279663⟩,
  ⟨4028047,4279488⟩,
  ⟨4027863,4279314⟩,
  ⟨4027679,4279140⟩,
  ⟨4027495,4278966⟩,
  ⟨4027311,4278792⟩,
  ⟨4027127,4278618⟩
]

theorem screenA125000Block02528_02560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02528 screenA125000Boundary02560 screenA125000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2528 screenA125000Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02048_02112 : List CellEndpoint := screenA125000Rows02048_02080++screenA125000Rows02080_02112
theorem screenA125000Block02048_02112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary02112 screenA125000Rows02048_02112 :=
  screenA125000Block02048_02080.append screenA125000Block02080_02112

def screenA125000Rows02112_02176 : List CellEndpoint := screenA125000Rows02112_02144++screenA125000Rows02144_02176
theorem screenA125000Block02112_02176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02112 screenA125000Boundary02176 screenA125000Rows02112_02176 :=
  screenA125000Block02112_02144.append screenA125000Block02144_02176

def screenA125000Rows02048_02176 : List CellEndpoint := screenA125000Rows02048_02112++screenA125000Rows02112_02176
theorem screenA125000Block02048_02176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary02176 screenA125000Rows02048_02176 :=
  screenA125000Block02048_02112.append screenA125000Block02112_02176

def screenA125000Rows02176_02240 : List CellEndpoint := screenA125000Rows02176_02208++screenA125000Rows02208_02240
theorem screenA125000Block02176_02240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02176 screenA125000Boundary02240 screenA125000Rows02176_02240 :=
  screenA125000Block02176_02208.append screenA125000Block02208_02240

def screenA125000Rows02240_02304 : List CellEndpoint := screenA125000Rows02240_02272++screenA125000Rows02272_02304
theorem screenA125000Block02240_02304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02240 screenA125000Boundary02304 screenA125000Rows02240_02304 :=
  screenA125000Block02240_02272.append screenA125000Block02272_02304

def screenA125000Rows02176_02304 : List CellEndpoint := screenA125000Rows02176_02240++screenA125000Rows02240_02304
theorem screenA125000Block02176_02304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02176 screenA125000Boundary02304 screenA125000Rows02176_02304 :=
  screenA125000Block02176_02240.append screenA125000Block02240_02304

def screenA125000Rows02048_02304 : List CellEndpoint := screenA125000Rows02048_02176++screenA125000Rows02176_02304
theorem screenA125000Block02048_02304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary02304 screenA125000Rows02048_02304 :=
  screenA125000Block02048_02176.append screenA125000Block02176_02304

def screenA125000Rows02304_02368 : List CellEndpoint := screenA125000Rows02304_02336++screenA125000Rows02336_02368
theorem screenA125000Block02304_02368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02304 screenA125000Boundary02368 screenA125000Rows02304_02368 :=
  screenA125000Block02304_02336.append screenA125000Block02336_02368

def screenA125000Rows02368_02432 : List CellEndpoint := screenA125000Rows02368_02400++screenA125000Rows02400_02432
theorem screenA125000Block02368_02432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02368 screenA125000Boundary02432 screenA125000Rows02368_02432 :=
  screenA125000Block02368_02400.append screenA125000Block02400_02432

def screenA125000Rows02304_02432 : List CellEndpoint := screenA125000Rows02304_02368++screenA125000Rows02368_02432
theorem screenA125000Block02304_02432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02304 screenA125000Boundary02432 screenA125000Rows02304_02432 :=
  screenA125000Block02304_02368.append screenA125000Block02368_02432

def screenA125000Rows02432_02496 : List CellEndpoint := screenA125000Rows02432_02464++screenA125000Rows02464_02496
theorem screenA125000Block02432_02496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02432 screenA125000Boundary02496 screenA125000Rows02432_02496 :=
  screenA125000Block02432_02464.append screenA125000Block02464_02496

def screenA125000Rows02496_02560 : List CellEndpoint := screenA125000Rows02496_02528++screenA125000Rows02528_02560
theorem screenA125000Block02496_02560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02496 screenA125000Boundary02560 screenA125000Rows02496_02560 :=
  screenA125000Block02496_02528.append screenA125000Block02528_02560

def screenA125000Rows02432_02560 : List CellEndpoint := screenA125000Rows02432_02496++screenA125000Rows02496_02560
theorem screenA125000Block02432_02560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02432 screenA125000Boundary02560 screenA125000Rows02432_02560 :=
  screenA125000Block02432_02496.append screenA125000Block02496_02560

def screenA125000Rows02304_02560 : List CellEndpoint := screenA125000Rows02304_02432++screenA125000Rows02432_02560
theorem screenA125000Block02304_02560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02304 screenA125000Boundary02560 screenA125000Rows02304_02560 :=
  screenA125000Block02304_02432.append screenA125000Block02432_02560

def screenA125000Rows02048_02560 : List CellEndpoint := screenA125000Rows02048_02304++screenA125000Rows02304_02560
theorem screenA125000Block02048_02560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary02560 screenA125000Rows02048_02560 :=
  screenA125000Block02048_02304.append screenA125000Block02304_02560

end V8.RealModel.ScreenGrid
