import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows02048_02080 : List CellEndpoint := [
  ⟨4160346,4404933⟩,
  ⟨4160123,4404721⟩,
  ⟨4159900,4404510⟩,
  ⟨4159678,4404298⟩,
  ⟨4159455,4404087⟩,
  ⟨4159233,4403875⟩,
  ⟨4159010,4403664⟩,
  ⟨4158788,4403453⟩,
  ⟨4158566,4403242⟩,
  ⟨4158344,4403031⟩,
  ⟨4158122,4402820⟩,
  ⟨4157900,4402610⟩,
  ⟨4157678,4402399⟩,
  ⟨4157456,4402189⟩,
  ⟨4157235,4401978⟩,
  ⟨4157013,4401768⟩,
  ⟨4156792,4401558⟩,
  ⟨4156570,4401347⟩,
  ⟨4156349,4401137⟩,
  ⟨4156128,4400927⟩,
  ⟨4155907,4400718⟩,
  ⟨4155686,4400508⟩,
  ⟨4155465,4400298⟩,
  ⟨4155245,4400088⟩,
  ⟨4155024,4399879⟩,
  ⟨4154803,4399669⟩,
  ⟨4154583,4399460⟩,
  ⟨4154363,4399251⟩,
  ⟨4154142,4399042⟩,
  ⟨4153922,4398833⟩,
  ⟨4153702,4398624⟩,
  ⟨4153482,4398415⟩
]

theorem screenA142000Block02048_02080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary02080 screenA142000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2048 screenA142000Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02080_02112 : List CellEndpoint := [
  ⟨4153262,4398206⟩,
  ⟨4153042,4397997⟩,
  ⟨4152823,4397789⟩,
  ⟨4152603,4397580⟩,
  ⟨4152384,4397372⟩,
  ⟨4152164,4397164⟩,
  ⟨4151945,4396955⟩,
  ⟨4151726,4396747⟩,
  ⟨4151507,4396539⟩,
  ⟨4151288,4396331⟩,
  ⟨4151069,4396123⟩,
  ⟨4150850,4395916⟩,
  ⟨4150631,4395708⟩,
  ⟨4150412,4395500⟩,
  ⟨4150194,4395293⟩,
  ⟨4149975,4395085⟩,
  ⟨4149757,4394878⟩,
  ⟨4149539,4394671⟩,
  ⟨4149321,4394464⟩,
  ⟨4149103,4394257⟩,
  ⟨4148885,4394050⟩,
  ⟨4148667,4393843⟩,
  ⟨4148449,4393636⟩,
  ⟨4148231,4393429⟩,
  ⟨4148014,4393223⟩,
  ⟨4147796,4393016⟩,
  ⟨4147579,4392810⟩,
  ⟨4147361,4392603⟩,
  ⟨4147144,4392397⟩,
  ⟨4146927,4392191⟩,
  ⟨4146710,4391985⟩,
  ⟨4146493,4391779⟩
]

theorem screenA142000Block02080_02112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02080 screenA142000Boundary02112 screenA142000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2080 screenA142000Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02112_02144 : List CellEndpoint := [
  ⟨4146276,4391573⟩,
  ⟨4146059,4391367⟩,
  ⟨4145842,4391161⟩,
  ⟨4145626,4390956⟩,
  ⟨4145409,4390750⟩,
  ⟨4145193,4390545⟩,
  ⟨4144977,4390339⟩,
  ⟨4144760,4390134⟩,
  ⟨4144544,4389929⟩,
  ⟨4144328,4389724⟩,
  ⟨4144112,4389519⟩,
  ⟨4143896,4389314⟩,
  ⟨4143681,4389109⟩,
  ⟨4143465,4388904⟩,
  ⟨4143249,4388700⟩,
  ⟨4143034,4388495⟩,
  ⟨4142818,4388291⟩,
  ⟨4142603,4388086⟩,
  ⟨4142388,4387882⟩,
  ⟨4142173,4387678⟩,
  ⟨4141958,4387473⟩,
  ⟨4141743,4387269⟩,
  ⟨4141528,4387065⟩,
  ⟨4141313,4386862⟩,
  ⟨4141098,4386658⟩,
  ⟨4140884,4386454⟩,
  ⟨4140669,4386250⟩,
  ⟨4140455,4386047⟩,
  ⟨4140241,4385843⟩,
  ⟨4140026,4385640⟩,
  ⟨4139812,4385437⟩,
  ⟨4139598,4385234⟩
]

theorem screenA142000Block02112_02144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02112 screenA142000Boundary02144 screenA142000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2112 screenA142000Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02144_02176 : List CellEndpoint := [
  ⟨4139384,4385031⟩,
  ⟨4139170,4384828⟩,
  ⟨4138956,4384625⟩,
  ⟨4138743,4384422⟩,
  ⟨4138529,4384219⟩,
  ⟨4138316,4384016⟩,
  ⟨4138102,4383814⟩,
  ⟨4137889,4383611⟩,
  ⟨4137676,4383409⟩,
  ⟨4137462,4383206⟩,
  ⟨4137249,4383004⟩,
  ⟨4137036,4382802⟩,
  ⟨4136824,4382600⟩,
  ⟨4136611,4382398⟩,
  ⟨4136398,4382196⟩,
  ⟨4136185,4381994⟩,
  ⟨4135973,4381793⟩,
  ⟨4135760,4381591⟩,
  ⟨4135548,4381389⟩,
  ⟨4135336,4381188⟩,
  ⟨4135124,4380986⟩,
  ⟨4134911,4380785⟩,
  ⟨4134699,4380584⟩,
  ⟨4134488,4380383⟩,
  ⟨4134276,4380182⟩,
  ⟨4134064,4379981⟩,
  ⟨4133852,4379780⟩,
  ⟨4133641,4379579⟩,
  ⟨4133429,4379378⟩,
  ⟨4133218,4379178⟩,
  ⟨4133007,4378977⟩,
  ⟨4132795,4378777⟩
]

theorem screenA142000Block02144_02176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02144 screenA142000Boundary02176 screenA142000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2144 screenA142000Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02176_02208 : List CellEndpoint := [
  ⟨4132584,4378576⟩,
  ⟨4132373,4378376⟩,
  ⟨4132162,4378176⟩,
  ⟨4131951,4377976⟩,
  ⟨4131741,4377776⟩,
  ⟨4131530,4377576⟩,
  ⟨4131319,4377376⟩,
  ⟨4131109,4377176⟩,
  ⟨4130898,4376976⟩,
  ⟨4130688,4376777⟩,
  ⟨4130478,4376577⟩,
  ⟨4130267,4376378⟩,
  ⟨4130057,4376178⟩,
  ⟨4129847,4375979⟩,
  ⟨4129637,4375780⟩,
  ⟨4129428,4375581⟩,
  ⟨4129218,4375381⟩,
  ⟨4129008,4375182⟩,
  ⟨4128799,4374984⟩,
  ⟨4128589,4374785⟩,
  ⟨4128380,4374586⟩,
  ⟨4128170,4374387⟩,
  ⟨4127961,4374189⟩,
  ⟨4127752,4373990⟩,
  ⟨4127543,4373792⟩,
  ⟨4127334,4373594⟩,
  ⟨4127125,4373395⟩,
  ⟨4126916,4373197⟩,
  ⟨4126708,4372999⟩,
  ⟨4126499,4372801⟩,
  ⟨4126290,4372603⟩,
  ⟨4126082,4372405⟩
]

theorem screenA142000Block02176_02208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02176 screenA142000Boundary02208 screenA142000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2176 screenA142000Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02208_02240 : List CellEndpoint := [
  ⟨4125874,4372208⟩,
  ⟨4125665,4372010⟩,
  ⟨4125457,4371813⟩,
  ⟨4125249,4371615⟩,
  ⟨4125041,4371418⟩,
  ⟨4124833,4371220⟩,
  ⟨4124625,4371023⟩,
  ⟨4124417,4370826⟩,
  ⟨4124210,4370629⟩,
  ⟨4124002,4370432⟩,
  ⟨4123794,4370235⟩,
  ⟨4123587,4370038⟩,
  ⟨4123380,4369841⟩,
  ⟨4123172,4369644⟩,
  ⟨4122965,4369448⟩,
  ⟨4122758,4369251⟩,
  ⟨4122551,4369055⟩,
  ⟨4122344,4368858⟩,
  ⟨4122137,4368662⟩,
  ⟨4121930,4368466⟩,
  ⟨4121724,4368270⟩,
  ⟨4121517,4368074⟩,
  ⟨4121310,4367878⟩,
  ⟨4121104,4367682⟩,
  ⟨4120898,4367486⟩,
  ⟨4120691,4367290⟩,
  ⟨4120485,4367095⟩,
  ⟨4120279,4366899⟩,
  ⟨4120073,4366704⟩,
  ⟨4119867,4366508⟩,
  ⟨4119661,4366313⟩,
  ⟨4119455,4366118⟩
]

theorem screenA142000Block02208_02240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02208 screenA142000Boundary02240 screenA142000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2208 screenA142000Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02240_02272 : List CellEndpoint := [
  ⟨4119250,4365923⟩,
  ⟨4119044,4365727⟩,
  ⟨4118839,4365532⟩,
  ⟨4118633,4365337⟩,
  ⟨4118428,4365143⟩,
  ⟨4118222,4364948⟩,
  ⟨4118017,4364753⟩,
  ⟨4117812,4364559⟩,
  ⟨4117607,4364364⟩,
  ⟨4117402,4364169⟩,
  ⟨4117197,4363975⟩,
  ⟨4116992,4363781⟩,
  ⟨4116788,4363587⟩,
  ⟨4116583,4363392⟩,
  ⟨4116378,4363198⟩,
  ⟨4116174,4363004⟩,
  ⟨4115970,4362810⟩,
  ⟨4115765,4362617⟩,
  ⟨4115561,4362423⟩,
  ⟨4115357,4362229⟩,
  ⟨4115153,4362036⟩,
  ⟨4114949,4361842⟩,
  ⟨4114745,4361649⟩,
  ⟨4114541,4361455⟩,
  ⟨4114337,4361262⟩,
  ⟨4114134,4361069⟩,
  ⟨4113930,4360876⟩,
  ⟨4113727,4360682⟩,
  ⟨4113523,4360489⟩,
  ⟨4113320,4360297⟩,
  ⟨4113117,4360104⟩,
  ⟨4112913,4359911⟩
]

theorem screenA142000Block02240_02272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02240 screenA142000Boundary02272 screenA142000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2240 screenA142000Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02272_02304 : List CellEndpoint := [
  ⟨4112710,4359718⟩,
  ⟨4112507,4359526⟩,
  ⟨4112304,4359333⟩,
  ⟨4112102,4359141⟩,
  ⟨4111899,4358948⟩,
  ⟨4111696,4358756⟩,
  ⟨4111493,4358564⟩,
  ⟨4111291,4358372⟩,
  ⟨4111088,4358180⟩,
  ⟨4110886,4357988⟩,
  ⟨4110684,4357796⟩,
  ⟨4110482,4357604⟩,
  ⟨4110279,4357412⟩,
  ⟨4110077,4357221⟩,
  ⟨4109875,4357029⟩,
  ⟨4109673,4356837⟩,
  ⟨4109472,4356646⟩,
  ⟨4109270,4356455⟩,
  ⟨4109068,4356263⟩,
  ⟨4108867,4356072⟩,
  ⟨4108665,4355881⟩,
  ⟨4108464,4355690⟩,
  ⟨4108262,4355499⟩,
  ⟨4108061,4355308⟩,
  ⟨4107860,4355117⟩,
  ⟨4107659,4354926⟩,
  ⟨4107458,4354736⟩,
  ⟨4107257,4354545⟩,
  ⟨4107056,4354354⟩,
  ⟨4106855,4354164⟩,
  ⟨4106654,4353974⟩,
  ⟨4106454,4353783⟩
]

theorem screenA142000Block02272_02304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02272 screenA142000Boundary02304 screenA142000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2272 screenA142000Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02304_02336 : List CellEndpoint := [
  ⟨4106253,4353593⟩,
  ⟨4106053,4353403⟩,
  ⟨4105852,4353213⟩,
  ⟨4105652,4353023⟩,
  ⟨4105452,4352833⟩,
  ⟨4105251,4352643⟩,
  ⟨4105051,4352453⟩,
  ⟨4104851,4352263⟩,
  ⟨4104651,4352074⟩,
  ⟨4104452,4351884⟩,
  ⟨4104252,4351695⟩,
  ⟨4104052,4351505⟩,
  ⟨4103852,4351316⟩,
  ⟨4103653,4351127⟩,
  ⟨4103453,4350937⟩,
  ⟨4103254,4350748⟩,
  ⟨4103055,4350559⟩,
  ⟨4102855,4350370⟩,
  ⟨4102656,4350181⟩,
  ⟨4102457,4349993⟩,
  ⟨4102258,4349804⟩,
  ⟨4102059,4349615⟩,
  ⟨4101860,4349426⟩,
  ⟨4101662,4349238⟩,
  ⟨4101463,4349049⟩,
  ⟨4101264,4348861⟩,
  ⟨4101066,4348673⟩,
  ⟨4100867,4348485⟩,
  ⟨4100669,4348296⟩,
  ⟨4100470,4348108⟩,
  ⟨4100272,4347920⟩,
  ⟨4100074,4347732⟩
]

theorem screenA142000Block02304_02336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02304 screenA142000Boundary02336 screenA142000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2304 screenA142000Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02336_02368 : List CellEndpoint := [
  ⟨4099876,4347544⟩,
  ⟨4099678,4347357⟩,
  ⟨4099480,4347169⟩,
  ⟨4099282,4346981⟩,
  ⟨4099084,4346794⟩,
  ⟨4098887,4346606⟩,
  ⟨4098689,4346419⟩,
  ⟨4098491,4346231⟩,
  ⟨4098294,4346044⟩,
  ⟨4098096,4345857⟩,
  ⟨4097899,4345670⟩,
  ⟨4097702,4345483⟩,
  ⟨4097505,4345296⟩,
  ⟨4097308,4345109⟩,
  ⟨4097110,4344922⟩,
  ⟨4096914,4344735⟩,
  ⟨4096717,4344548⟩,
  ⟨4096520,4344362⟩,
  ⟨4096323,4344175⟩,
  ⟨4096126,4343989⟩,
  ⟨4095930,4343802⟩,
  ⟨4095733,4343616⟩,
  ⟨4095537,4343429⟩,
  ⟨4095341,4343243⟩,
  ⟨4095144,4343057⟩,
  ⟨4094948,4342871⟩,
  ⟨4094752,4342685⟩,
  ⟨4094556,4342499⟩,
  ⟨4094360,4342313⟩,
  ⟨4094164,4342127⟩,
  ⟨4093968,4341942⟩,
  ⟨4093772,4341756⟩
]

theorem screenA142000Block02336_02368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02336 screenA142000Boundary02368 screenA142000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2336 screenA142000Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02368_02400 : List CellEndpoint := [
  ⟨4093577,4341571⟩,
  ⟨4093381,4341385⟩,
  ⟨4093185,4341200⟩,
  ⟨4092990,4341014⟩,
  ⟨4092795,4340829⟩,
  ⟨4092599,4340644⟩,
  ⟨4092404,4340459⟩,
  ⟨4092209,4340274⟩,
  ⟨4092014,4340089⟩,
  ⟨4091819,4339904⟩,
  ⟨4091624,4339719⟩,
  ⟨4091429,4339534⟩,
  ⟨4091234,4339349⟩,
  ⟨4091039,4339165⟩,
  ⟨4090845,4338980⟩,
  ⟨4090650,4338796⟩,
  ⟨4090456,4338611⟩,
  ⟨4090261,4338427⟩,
  ⟨4090067,4338242⟩,
  ⟨4089872,4338058⟩,
  ⟨4089678,4337874⟩,
  ⟨4089484,4337690⟩,
  ⟨4089290,4337506⟩,
  ⟨4089096,4337322⟩,
  ⟨4088902,4337138⟩,
  ⟨4088708,4336954⟩,
  ⟨4088514,4336771⟩,
  ⟨4088321,4336587⟩,
  ⟨4088127,4336403⟩,
  ⟨4087933,4336220⟩,
  ⟨4087740,4336036⟩,
  ⟨4087547,4335853⟩
]

theorem screenA142000Block02368_02400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02368 screenA142000Boundary02400 screenA142000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2368 screenA142000Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02400_02432 : List CellEndpoint := [
  ⟨4087353,4335670⟩,
  ⟨4087160,4335486⟩,
  ⟨4086967,4335303⟩,
  ⟨4086774,4335120⟩,
  ⟨4086581,4334937⟩,
  ⟨4086388,4334754⟩,
  ⟨4086195,4334571⟩,
  ⟨4086002,4334388⟩,
  ⟨4085809,4334205⟩,
  ⟨4085616,4334023⟩,
  ⟨4085424,4333840⟩,
  ⟨4085231,4333658⟩,
  ⟨4085039,4333475⟩,
  ⟨4084846,4333293⟩,
  ⟨4084654,4333110⟩,
  ⟨4084462,4332928⟩,
  ⟨4084269,4332746⟩,
  ⟨4084077,4332564⟩,
  ⟨4083885,4332382⟩,
  ⟨4083693,4332199⟩,
  ⟨4083501,4332018⟩,
  ⟨4083309,4331836⟩,
  ⟨4083118,4331654⟩,
  ⟨4082926,4331472⟩,
  ⟨4082734,4331290⟩,
  ⟨4082543,4331109⟩,
  ⟨4082351,4330927⟩,
  ⟨4082160,4330746⟩,
  ⟨4081968,4330564⟩,
  ⟨4081777,4330383⟩,
  ⟨4081586,4330202⟩,
  ⟨4081395,4330021⟩
]

theorem screenA142000Block02400_02432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02400 screenA142000Boundary02432 screenA142000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2400 screenA142000Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02432_02464 : List CellEndpoint := [
  ⟨4081204,4329839⟩,
  ⟨4081013,4329658⟩,
  ⟨4080822,4329477⟩,
  ⟨4080631,4329296⟩,
  ⟨4080440,4329116⟩,
  ⟨4080249,4328935⟩,
  ⟨4080059,4328754⟩,
  ⟨4079868,4328573⟩,
  ⟨4079678,4328393⟩,
  ⟨4079487,4328212⟩,
  ⟨4079297,4328032⟩,
  ⟨4079107,4327851⟩,
  ⟨4078916,4327671⟩,
  ⟨4078726,4327491⟩,
  ⟨4078536,4327311⟩,
  ⟨4078346,4327131⟩,
  ⟨4078156,4326950⟩,
  ⟨4077966,4326770⟩,
  ⟨4077777,4326591⟩,
  ⟨4077587,4326411⟩,
  ⟨4077397,4326231⟩,
  ⟨4077208,4326051⟩,
  ⟨4077018,4325872⟩,
  ⟨4076829,4325692⟩,
  ⟨4076639,4325512⟩,
  ⟨4076450,4325333⟩,
  ⟨4076261,4325154⟩,
  ⟨4076071,4324974⟩,
  ⟨4075882,4324795⟩,
  ⟨4075693,4324616⟩,
  ⟨4075504,4324437⟩,
  ⟨4075315,4324258⟩
]

theorem screenA142000Block02432_02464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02432 screenA142000Boundary02464 screenA142000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2432 screenA142000Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02464_02496 : List CellEndpoint := [
  ⟨4075126,4324079⟩,
  ⟨4074938,4323900⟩,
  ⟨4074749,4323721⟩,
  ⟨4074560,4323542⟩,
  ⟨4074372,4323363⟩,
  ⟨4074183,4323185⟩,
  ⟨4073995,4323006⟩,
  ⟨4073806,4322827⟩,
  ⟨4073618,4322649⟩,
  ⟨4073430,4322471⟩,
  ⟨4073242,4322292⟩,
  ⟨4073054,4322114⟩,
  ⟨4072866,4321936⟩,
  ⟨4072678,4321758⟩,
  ⟨4072490,4321579⟩,
  ⟨4072302,4321401⟩,
  ⟨4072114,4321224⟩,
  ⟨4071927,4321046⟩,
  ⟨4071739,4320868⟩,
  ⟨4071551,4320690⟩,
  ⟨4071364,4320512⟩,
  ⟨4071177,4320335⟩,
  ⟨4070989,4320157⟩,
  ⟨4070802,4319980⟩,
  ⟨4070615,4319802⟩,
  ⟨4070428,4319625⟩,
  ⟨4070240,4319448⟩,
  ⟨4070053,4319270⟩,
  ⟨4069867,4319093⟩,
  ⟨4069680,4318916⟩,
  ⟨4069493,4318739⟩,
  ⟨4069306,4318562⟩
]

theorem screenA142000Block02464_02496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02464 screenA142000Boundary02496 screenA142000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2464 screenA142000Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02496_02528 : List CellEndpoint := [
  ⟨4069119,4318385⟩,
  ⟨4068933,4318208⟩,
  ⟨4068746,4318031⟩,
  ⟨4068560,4317855⟩,
  ⟨4068373,4317678⟩,
  ⟨4068187,4317501⟩,
  ⟨4068001,4317325⟩,
  ⟨4067815,4317148⟩,
  ⟨4067629,4316972⟩,
  ⟨4067442,4316796⟩,
  ⟨4067256,4316619⟩,
  ⟨4067070,4316443⟩,
  ⟨4066885,4316267⟩,
  ⟨4066699,4316091⟩,
  ⟨4066513,4315915⟩,
  ⟨4066327,4315739⟩,
  ⟨4066142,4315563⟩,
  ⟨4065956,4315387⟩,
  ⟨4065771,4315212⟩,
  ⟨4065585,4315036⟩,
  ⟨4065400,4314860⟩,
  ⟨4065215,4314685⟩,
  ⟨4065030,4314509⟩,
  ⟨4064844,4314334⟩,
  ⟨4064659,4314158⟩,
  ⟨4064474,4313983⟩,
  ⟨4064289,4313808⟩,
  ⟨4064105,4313633⟩,
  ⟨4063920,4313457⟩,
  ⟨4063735,4313282⟩,
  ⟨4063550,4313107⟩,
  ⟨4063366,4312932⟩
]

theorem screenA142000Block02496_02528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02496 screenA142000Boundary02528 screenA142000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2496 screenA142000Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02528_02560 : List CellEndpoint := [
  ⟨4063181,4312757⟩,
  ⟨4062997,4312583⟩,
  ⟨4062812,4312408⟩,
  ⟨4062628,4312233⟩,
  ⟨4062444,4312059⟩,
  ⟨4062259,4311884⟩,
  ⟨4062075,4311709⟩,
  ⟨4061891,4311535⟩,
  ⟨4061707,4311361⟩,
  ⟨4061523,4311186⟩,
  ⟨4061339,4311012⟩,
  ⟨4061155,4310838⟩,
  ⟨4060972,4310664⟩,
  ⟨4060788,4310490⟩,
  ⟨4060604,4310316⟩,
  ⟨4060421,4310142⟩,
  ⟨4060237,4309968⟩,
  ⟨4060054,4309794⟩,
  ⟨4059870,4309620⟩,
  ⟨4059687,4309447⟩,
  ⟨4059504,4309273⟩,
  ⟨4059321,4309099⟩,
  ⟨4059137,4308926⟩,
  ⟨4058954,4308752⟩,
  ⟨4058771,4308579⟩,
  ⟨4058588,4308406⟩,
  ⟨4058406,4308232⟩,
  ⟨4058223,4308059⟩,
  ⟨4058040,4307886⟩,
  ⟨4057857,4307713⟩,
  ⟨4057675,4307540⟩,
  ⟨4057492,4307367⟩
]

theorem screenA142000Block02528_02560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02528 screenA142000Boundary02560 screenA142000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 2528 screenA142000Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows02048_02112 : List CellEndpoint := screenA142000Rows02048_02080++screenA142000Rows02080_02112
theorem screenA142000Block02048_02112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary02112 screenA142000Rows02048_02112 :=
  screenA142000Block02048_02080.append screenA142000Block02080_02112

def screenA142000Rows02112_02176 : List CellEndpoint := screenA142000Rows02112_02144++screenA142000Rows02144_02176
theorem screenA142000Block02112_02176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02112 screenA142000Boundary02176 screenA142000Rows02112_02176 :=
  screenA142000Block02112_02144.append screenA142000Block02144_02176

def screenA142000Rows02048_02176 : List CellEndpoint := screenA142000Rows02048_02112++screenA142000Rows02112_02176
theorem screenA142000Block02048_02176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary02176 screenA142000Rows02048_02176 :=
  screenA142000Block02048_02112.append screenA142000Block02112_02176

def screenA142000Rows02176_02240 : List CellEndpoint := screenA142000Rows02176_02208++screenA142000Rows02208_02240
theorem screenA142000Block02176_02240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02176 screenA142000Boundary02240 screenA142000Rows02176_02240 :=
  screenA142000Block02176_02208.append screenA142000Block02208_02240

def screenA142000Rows02240_02304 : List CellEndpoint := screenA142000Rows02240_02272++screenA142000Rows02272_02304
theorem screenA142000Block02240_02304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02240 screenA142000Boundary02304 screenA142000Rows02240_02304 :=
  screenA142000Block02240_02272.append screenA142000Block02272_02304

def screenA142000Rows02176_02304 : List CellEndpoint := screenA142000Rows02176_02240++screenA142000Rows02240_02304
theorem screenA142000Block02176_02304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02176 screenA142000Boundary02304 screenA142000Rows02176_02304 :=
  screenA142000Block02176_02240.append screenA142000Block02240_02304

def screenA142000Rows02048_02304 : List CellEndpoint := screenA142000Rows02048_02176++screenA142000Rows02176_02304
theorem screenA142000Block02048_02304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary02304 screenA142000Rows02048_02304 :=
  screenA142000Block02048_02176.append screenA142000Block02176_02304

def screenA142000Rows02304_02368 : List CellEndpoint := screenA142000Rows02304_02336++screenA142000Rows02336_02368
theorem screenA142000Block02304_02368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02304 screenA142000Boundary02368 screenA142000Rows02304_02368 :=
  screenA142000Block02304_02336.append screenA142000Block02336_02368

def screenA142000Rows02368_02432 : List CellEndpoint := screenA142000Rows02368_02400++screenA142000Rows02400_02432
theorem screenA142000Block02368_02432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02368 screenA142000Boundary02432 screenA142000Rows02368_02432 :=
  screenA142000Block02368_02400.append screenA142000Block02400_02432

def screenA142000Rows02304_02432 : List CellEndpoint := screenA142000Rows02304_02368++screenA142000Rows02368_02432
theorem screenA142000Block02304_02432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02304 screenA142000Boundary02432 screenA142000Rows02304_02432 :=
  screenA142000Block02304_02368.append screenA142000Block02368_02432

def screenA142000Rows02432_02496 : List CellEndpoint := screenA142000Rows02432_02464++screenA142000Rows02464_02496
theorem screenA142000Block02432_02496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02432 screenA142000Boundary02496 screenA142000Rows02432_02496 :=
  screenA142000Block02432_02464.append screenA142000Block02464_02496

def screenA142000Rows02496_02560 : List CellEndpoint := screenA142000Rows02496_02528++screenA142000Rows02528_02560
theorem screenA142000Block02496_02560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02496 screenA142000Boundary02560 screenA142000Rows02496_02560 :=
  screenA142000Block02496_02528.append screenA142000Block02528_02560

def screenA142000Rows02432_02560 : List CellEndpoint := screenA142000Rows02432_02496++screenA142000Rows02496_02560
theorem screenA142000Block02432_02560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02432 screenA142000Boundary02560 screenA142000Rows02432_02560 :=
  screenA142000Block02432_02496.append screenA142000Block02496_02560

def screenA142000Rows02304_02560 : List CellEndpoint := screenA142000Rows02304_02432++screenA142000Rows02432_02560
theorem screenA142000Block02304_02560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02304 screenA142000Boundary02560 screenA142000Rows02304_02560 :=
  screenA142000Block02304_02432.append screenA142000Block02432_02560

def screenA142000Rows02048_02560 : List CellEndpoint := screenA142000Rows02048_02304++screenA142000Rows02304_02560
theorem screenA142000Block02048_02560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary02560 screenA142000Rows02048_02560 :=
  screenA142000Block02048_02304.append screenA142000Block02304_02560

end V8.RealModel.ScreenGrid
