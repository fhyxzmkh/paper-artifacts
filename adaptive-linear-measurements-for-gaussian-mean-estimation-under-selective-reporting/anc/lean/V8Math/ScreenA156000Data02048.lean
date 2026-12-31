import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows02048_02080 : List CellEndpoint := [
  ⟨4184557,4427920⟩,
  ⟨4184336,4427710⟩,
  ⟨4184114,4427499⟩,
  ⟨4183893,4427289⟩,
  ⟨4183671,4427078⟩,
  ⟨4183450,4426868⟩,
  ⟨4183229,4426658⟩,
  ⟨4183008,4426448⟩,
  ⟨4182787,4426238⟩,
  ⟨4182566,4426028⟩,
  ⟨4182345,4425818⟩,
  ⟨4182124,4425608⟩,
  ⟨4181903,4425399⟩,
  ⟨4181683,4425189⟩,
  ⟨4181462,4424980⟩,
  ⟨4181242,4424770⟩,
  ⟨4181022,4424561⟩,
  ⟨4180802,4424352⟩,
  ⟨4180582,4424143⟩,
  ⟨4180362,4423934⟩,
  ⟨4180142,4423725⟩,
  ⟨4179922,4423516⟩,
  ⟨4179702,4423308⟩,
  ⟨4179483,4423099⟩,
  ⟨4179263,4422890⟩,
  ⟨4179044,4422682⟩,
  ⟨4178825,4422474⟩,
  ⟨4178606,4422265⟩,
  ⟨4178386,4422057⟩,
  ⟨4178167,4421849⟩,
  ⟨4177949,4421641⟩,
  ⟨4177730,4421433⟩
]

theorem screenA156000Block02048_02080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary02080 screenA156000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2048 screenA156000Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02080_02112 : List CellEndpoint := [
  ⟨4177511,4421226⟩,
  ⟨4177292,4421018⟩,
  ⟨4177074,4420810⟩,
  ⟨4176855,4420603⟩,
  ⟨4176637,4420395⟩,
  ⟨4176419,4420188⟩,
  ⟨4176201,4419981⟩,
  ⟨4175983,4419774⟩,
  ⟨4175765,4419567⟩,
  ⟨4175547,4419360⟩,
  ⟨4175329,4419153⟩,
  ⟨4175111,4418946⟩,
  ⟨4174894,4418739⟩,
  ⟨4174676,4418533⟩,
  ⟨4174459,4418326⟩,
  ⟨4174242,4418120⟩,
  ⟨4174024,4417913⟩,
  ⟨4173807,4417707⟩,
  ⟨4173590,4417501⟩,
  ⟨4173373,4417295⟩,
  ⟨4173156,4417089⟩,
  ⟨4172940,4416883⟩,
  ⟨4172723,4416677⟩,
  ⟨4172506,4416472⟩,
  ⟨4172290,4416266⟩,
  ⟨4172074,4416060⟩,
  ⟨4171857,4415855⟩,
  ⟨4171641,4415650⟩,
  ⟨4171425,4415444⟩,
  ⟨4171209,4415239⟩,
  ⟨4170993,4415034⟩,
  ⟨4170777,4414829⟩
]

theorem screenA156000Block02080_02112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02080 screenA156000Boundary02112 screenA156000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2080 screenA156000Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02112_02144 : List CellEndpoint := [
  ⟨4170562,4414624⟩,
  ⟨4170346,4414419⟩,
  ⟨4170130,4414215⟩,
  ⟨4169915,4414010⟩,
  ⟨4169700,4413805⟩,
  ⟨4169484,4413601⟩,
  ⟨4169269,4413397⟩,
  ⟨4169054,4413192⟩,
  ⟨4168839,4412988⟩,
  ⟨4168624,4412784⟩,
  ⟨4168409,4412580⟩,
  ⟨4168195,4412376⟩,
  ⟨4167980,4412172⟩,
  ⟨4167765,4411968⟩,
  ⟨4167551,4411765⟩,
  ⟨4167337,4411561⟩,
  ⟨4167122,4411357⟩,
  ⟨4166908,4411154⟩,
  ⟨4166694,4410951⟩,
  ⟨4166480,4410747⟩,
  ⟨4166266,4410544⟩,
  ⟨4166052,4410341⟩,
  ⟨4165839,4410138⟩,
  ⟨4165625,4409935⟩,
  ⟨4165411,4409733⟩,
  ⟨4165198,4409530⟩,
  ⟨4164985,4409327⟩,
  ⟨4164771,4409125⟩,
  ⟨4164558,4408922⟩,
  ⟨4164345,4408720⟩,
  ⟨4164132,4408517⟩,
  ⟨4163919,4408315⟩
]

theorem screenA156000Block02112_02144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02112 screenA156000Boundary02144 screenA156000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2112 screenA156000Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02144_02176 : List CellEndpoint := [
  ⟨4163706,4408113⟩,
  ⟨4163494,4407911⟩,
  ⟨4163281,4407709⟩,
  ⟨4163068,4407507⟩,
  ⟨4162856,4407305⟩,
  ⟨4162643,4407104⟩,
  ⟨4162431,4406902⟩,
  ⟨4162219,4406701⟩,
  ⟨4162007,4406499⟩,
  ⟨4161795,4406298⟩,
  ⟨4161583,4406097⟩,
  ⟨4161371,4405895⟩,
  ⟨4161159,4405694⟩,
  ⟨4160948,4405493⟩,
  ⟨4160736,4405292⟩,
  ⟨4160525,4405091⟩,
  ⟨4160313,4404891⟩,
  ⟨4160102,4404690⟩,
  ⟨4159891,4404489⟩,
  ⟨4159679,4404289⟩,
  ⟨4159468,4404088⟩,
  ⟨4159257,4403888⟩,
  ⟨4159046,4403688⟩,
  ⟨4158836,4403488⟩,
  ⟨4158625,4403288⟩,
  ⟨4158414,4403088⟩,
  ⟨4158204,4402888⟩,
  ⟨4157993,4402688⟩,
  ⟨4157783,4402488⟩,
  ⟨4157573,4402288⟩,
  ⟨4157363,4402089⟩,
  ⟨4157152,4401889⟩
]

theorem screenA156000Block02144_02176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02144 screenA156000Boundary02176 screenA156000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2144 screenA156000Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02176_02208 : List CellEndpoint := [
  ⟨4156942,4401690⟩,
  ⟨4156733,4401491⟩,
  ⟨4156523,4401291⟩,
  ⟨4156313,4401092⟩,
  ⟨4156103,4400893⟩,
  ⟨4155894,4400694⟩,
  ⟨4155684,4400495⟩,
  ⟨4155475,4400296⟩,
  ⟨4155266,4400097⟩,
  ⟨4155056,4399899⟩,
  ⟨4154847,4399700⟩,
  ⟨4154638,4399502⟩,
  ⟨4154429,4399303⟩,
  ⟨4154220,4399105⟩,
  ⟨4154011,4398907⟩,
  ⟨4153803,4398708⟩,
  ⟨4153594,4398510⟩,
  ⟨4153386,4398312⟩,
  ⟨4153177,4398114⟩,
  ⟨4152969,4397917⟩,
  ⟨4152760,4397719⟩,
  ⟨4152552,4397521⟩,
  ⟨4152344,4397324⟩,
  ⟨4152136,4397126⟩,
  ⟨4151928,4396929⟩,
  ⟨4151720,4396731⟩,
  ⟨4151512,4396534⟩,
  ⟨4151305,4396337⟩,
  ⟨4151097,4396140⟩,
  ⟨4150890,4395943⟩,
  ⟨4150682,4395746⟩,
  ⟨4150475,4395549⟩
]

theorem screenA156000Block02176_02208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02176 screenA156000Boundary02208 screenA156000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2176 screenA156000Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02208_02240 : List CellEndpoint := [
  ⟨4150268,4395352⟩,
  ⟨4150060,4395155⟩,
  ⟨4149853,4394959⟩,
  ⟨4149646,4394762⟩,
  ⟨4149439,4394566⟩,
  ⟨4149232,4394369⟩,
  ⟨4149026,4394173⟩,
  ⟨4148819,4393977⟩,
  ⟨4148612,4393781⟩,
  ⟨4148406,4393585⟩,
  ⟨4148200,4393389⟩,
  ⟨4147993,4393193⟩,
  ⟨4147787,4392997⟩,
  ⟨4147581,4392801⟩,
  ⟨4147375,4392605⟩,
  ⟨4147169,4392410⟩,
  ⟨4146963,4392214⟩,
  ⟨4146757,4392019⟩,
  ⟨4146551,4391824⟩,
  ⟨4146345,4391628⟩,
  ⟨4146140,4391433⟩,
  ⟨4145934,4391238⟩,
  ⟨4145729,4391043⟩,
  ⟨4145524,4390848⟩,
  ⟨4145318,4390653⟩,
  ⟨4145113,4390458⟩,
  ⟨4144908,4390264⟩,
  ⟨4144703,4390069⟩,
  ⟨4144498,4389875⟩,
  ⟨4144293,4389680⟩,
  ⟨4144088,4389486⟩,
  ⟨4143884,4389291⟩
]

theorem screenA156000Block02208_02240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02208 screenA156000Boundary02240 screenA156000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2208 screenA156000Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02240_02272 : List CellEndpoint := [
  ⟨4143679,4389097⟩,
  ⟨4143475,4388903⟩,
  ⟨4143270,4388709⟩,
  ⟨4143066,4388515⟩,
  ⟨4142862,4388321⟩,
  ⟨4142657,4388127⟩,
  ⟨4142453,4387933⟩,
  ⟨4142249,4387740⟩,
  ⟨4142045,4387546⟩,
  ⟨4141841,4387353⟩,
  ⟨4141638,4387159⟩,
  ⟨4141434,4386966⟩,
  ⟨4141230,4386772⟩,
  ⟨4141027,4386579⟩,
  ⟨4140823,4386386⟩,
  ⟨4140620,4386193⟩,
  ⟨4140417,4386000⟩,
  ⟨4140213,4385807⟩,
  ⟨4140010,4385614⟩,
  ⟨4139807,4385422⟩,
  ⟨4139604,4385229⟩,
  ⟨4139401,4385036⟩,
  ⟨4139198,4384844⟩,
  ⟨4138996,4384651⟩,
  ⟨4138793,4384459⟩,
  ⟨4138591,4384267⟩,
  ⟨4138388,4384075⟩,
  ⟨4138186,4383882⟩,
  ⟨4137983,4383690⟩,
  ⟨4137781,4383498⟩,
  ⟨4137579,4383307⟩,
  ⟨4137377,4383115⟩
]

theorem screenA156000Block02240_02272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02240 screenA156000Boundary02272 screenA156000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2240 screenA156000Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02272_02304 : List CellEndpoint := [
  ⟨4137175,4382923⟩,
  ⟨4136973,4382731⟩,
  ⟨4136771,4382540⟩,
  ⟨4136569,4382348⟩,
  ⟨4136368,4382157⟩,
  ⟨4136166,4381965⟩,
  ⟨4135964,4381774⟩,
  ⟨4135763,4381583⟩,
  ⟨4135562,4381392⟩,
  ⟨4135360,4381201⟩,
  ⟨4135159,4381010⟩,
  ⟨4134958,4380819⟩,
  ⟨4134757,4380628⟩,
  ⟨4134556,4380437⟩,
  ⟨4134355,4380247⟩,
  ⟨4134154,4380056⟩,
  ⟨4133953,4379865⟩,
  ⟨4133753,4379675⟩,
  ⟨4133552,4379485⟩,
  ⟨4133352,4379294⟩,
  ⟨4133151,4379104⟩,
  ⟨4132951,4378914⟩,
  ⟨4132751,4378724⟩,
  ⟨4132550,4378534⟩,
  ⟨4132350,4378344⟩,
  ⟨4132150,4378154⟩,
  ⟨4131950,4377964⟩,
  ⟨4131750,4377775⟩,
  ⟨4131551,4377585⟩,
  ⟨4131351,4377396⟩,
  ⟨4131151,4377206⟩,
  ⟨4130952,4377017⟩
]

theorem screenA156000Block02272_02304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02272 screenA156000Boundary02304 screenA156000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2272 screenA156000Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02304_02336 : List CellEndpoint := [
  ⟨4130752,4376827⟩,
  ⟨4130553,4376638⟩,
  ⟨4130353,4376449⟩,
  ⟨4130154,4376260⟩,
  ⟨4129955,4376071⟩,
  ⟨4129756,4375882⟩,
  ⟨4129557,4375693⟩,
  ⟨4129358,4375504⟩,
  ⟨4129159,4375315⟩,
  ⟨4128960,4375127⟩,
  ⟨4128762,4374938⟩,
  ⟨4128563,4374750⟩,
  ⟨4128364,4374561⟩,
  ⟨4128166,4374373⟩,
  ⟨4127968,4374185⟩,
  ⟨4127769,4373996⟩,
  ⟨4127571,4373808⟩,
  ⟨4127373,4373620⟩,
  ⟨4127175,4373432⟩,
  ⟨4126977,4373244⟩,
  ⟨4126779,4373057⟩,
  ⟨4126581,4372869⟩,
  ⟨4126383,4372681⟩,
  ⟨4126185,4372493⟩,
  ⟨4125988,4372306⟩,
  ⟨4125790,4372118⟩,
  ⟨4125593,4371931⟩,
  ⟨4125395,4371744⟩,
  ⟨4125198,4371556⟩,
  ⟨4125001,4371369⟩,
  ⟨4124804,4371182⟩,
  ⟨4124606,4370995⟩
]

theorem screenA156000Block02304_02336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02304 screenA156000Boundary02336 screenA156000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2304 screenA156000Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02336_02368 : List CellEndpoint := [
  ⟨4124409,4370808⟩,
  ⟨4124212,4370621⟩,
  ⟨4124016,4370434⟩,
  ⟨4123819,4370248⟩,
  ⟨4123622,4370061⟩,
  ⟨4123425,4369874⟩,
  ⟨4123229,4369688⟩,
  ⟨4123032,4369502⟩,
  ⟨4122836,4369315⟩,
  ⟨4122640,4369129⟩,
  ⟨4122443,4368943⟩,
  ⟨4122247,4368756⟩,
  ⟨4122051,4368570⟩,
  ⟨4121855,4368384⟩,
  ⟨4121659,4368198⟩,
  ⟨4121463,4368012⟩,
  ⟨4121267,4367827⟩,
  ⟨4121071,4367641⟩,
  ⟨4120876,4367455⟩,
  ⟨4120680,4367270⟩,
  ⟨4120485,4367084⟩,
  ⟨4120289,4366899⟩,
  ⟨4120094,4366713⟩,
  ⟨4119898,4366528⟩,
  ⟨4119703,4366343⟩,
  ⟨4119508,4366158⟩,
  ⟨4119313,4365973⟩,
  ⟨4119118,4365788⟩,
  ⟨4118923,4365603⟩,
  ⟨4118728,4365418⟩,
  ⟨4118533,4365233⟩,
  ⟨4118339,4365048⟩
]

theorem screenA156000Block02336_02368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02336 screenA156000Boundary02368 screenA156000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2336 screenA156000Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02368_02400 : List CellEndpoint := [
  ⟨4118144,4364864⟩,
  ⟨4117950,4364679⟩,
  ⟨4117755,4364494⟩,
  ⟨4117561,4364310⟩,
  ⟨4117366,4364126⟩,
  ⟨4117172,4363941⟩,
  ⟨4116978,4363757⟩,
  ⟨4116784,4363573⟩,
  ⟨4116590,4363389⟩,
  ⟨4116396,4363205⟩,
  ⟨4116202,4363021⟩,
  ⟨4116008,4362837⟩,
  ⟨4115814,4362653⟩,
  ⟨4115621,4362469⟩,
  ⟨4115427,4362286⟩,
  ⟨4115233,4362102⟩,
  ⟨4115040,4361918⟩,
  ⟨4114847,4361735⟩,
  ⟨4114653,4361552⟩,
  ⟨4114460,4361368⟩,
  ⟨4114267,4361185⟩,
  ⟨4114074,4361002⟩,
  ⟨4113881,4360819⟩,
  ⟨4113688,4360636⟩,
  ⟨4113495,4360453⟩,
  ⟨4113302,4360270⟩,
  ⟨4113109,4360087⟩,
  ⟨4112917,4359904⟩,
  ⟨4112724,4359721⟩,
  ⟨4112532,4359539⟩,
  ⟨4112339,4359356⟩,
  ⟨4112147,4359174⟩
]

theorem screenA156000Block02368_02400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02368 screenA156000Boundary02400 screenA156000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2368 screenA156000Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02400_02432 : List CellEndpoint := [
  ⟨4111954,4358991⟩,
  ⟨4111762,4358809⟩,
  ⟨4111570,4358627⟩,
  ⟨4111378,4358444⟩,
  ⟨4111186,4358262⟩,
  ⟨4110994,4358080⟩,
  ⟨4110802,4357898⟩,
  ⟨4110610,4357716⟩,
  ⟨4110419,4357534⟩,
  ⟨4110227,4357353⟩,
  ⟨4110035,4357171⟩,
  ⟨4109844,4356989⟩,
  ⟨4109652,4356808⟩,
  ⟨4109461,4356626⟩,
  ⟨4109270,4356445⟩,
  ⟨4109078,4356263⟩,
  ⟨4108887,4356082⟩,
  ⟨4108696,4355901⟩,
  ⟨4108505,4355719⟩,
  ⟨4108314,4355538⟩,
  ⟨4108123,4355357⟩,
  ⟨4107933,4355176⟩,
  ⟨4107742,4354995⟩,
  ⟨4107551,4354814⟩,
  ⟨4107361,4354634⟩,
  ⟨4107170,4354453⟩,
  ⟨4106980,4354272⟩,
  ⟨4106789,4354092⟩,
  ⟨4106599,4353911⟩,
  ⟨4106409,4353731⟩,
  ⟨4106218,4353550⟩,
  ⟨4106028,4353370⟩
]

theorem screenA156000Block02400_02432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02400 screenA156000Boundary02432 screenA156000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2400 screenA156000Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02432_02464 : List CellEndpoint := [
  ⟨4105838,4353190⟩,
  ⟨4105648,4353010⟩,
  ⟨4105458,4352830⟩,
  ⟨4105269,4352650⟩,
  ⟨4105079,4352470⟩,
  ⟨4104889,4352290⟩,
  ⟨4104700,4352110⟩,
  ⟨4104510,4351930⟩,
  ⟨4104321,4351750⟩,
  ⟨4104131,4351571⟩,
  ⟨4103942,4351391⟩,
  ⟨4103753,4351212⟩,
  ⟨4103563,4351032⟩,
  ⟨4103374,4350853⟩,
  ⟨4103185,4350673⟩,
  ⟨4102996,4350494⟩,
  ⟨4102807,4350315⟩,
  ⟨4102619,4350136⟩,
  ⟨4102430,4349957⟩,
  ⟨4102241,4349778⟩,
  ⟨4102052,4349599⟩,
  ⟨4101864,4349420⟩,
  ⟨4101675,4349241⟩,
  ⟨4101487,4349063⟩,
  ⟨4101299,4348884⟩,
  ⟨4101110,4348705⟩,
  ⟨4100922,4348527⟩,
  ⟨4100734,4348348⟩,
  ⟨4100546,4348170⟩,
  ⟨4100358,4347992⟩,
  ⟨4100170,4347814⟩,
  ⟨4099982,4347635⟩
]

theorem screenA156000Block02432_02464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02432 screenA156000Boundary02464 screenA156000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2432 screenA156000Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02464_02496 : List CellEndpoint := [
  ⟨4099794,4347457⟩,
  ⟨4099606,4347279⟩,
  ⟨4099419,4347101⟩,
  ⟨4099231,4346923⟩,
  ⟨4099044,4346745⟩,
  ⟨4098856,4346568⟩,
  ⟨4098669,4346390⟩,
  ⟨4098481,4346212⟩,
  ⟨4098294,4346035⟩,
  ⟨4098107,4345857⟩,
  ⟨4097920,4345680⟩,
  ⟨4097733,4345502⟩,
  ⟨4097546,4345325⟩,
  ⟨4097359,4345148⟩,
  ⟨4097172,4344970⟩,
  ⟨4096985,4344793⟩,
  ⟨4096798,4344616⟩,
  ⟨4096612,4344439⟩,
  ⟨4096425,4344262⟩,
  ⟨4096239,4344085⟩,
  ⟨4096052,4343909⟩,
  ⟨4095866,4343732⟩,
  ⟨4095679,4343555⟩,
  ⟨4095493,4343379⟩,
  ⟨4095307,4343202⟩,
  ⟨4095121,4343025⟩,
  ⟨4094935,4342849⟩,
  ⟨4094749,4342673⟩,
  ⟨4094563,4342496⟩,
  ⟨4094377,4342320⟩,
  ⟨4094191,4342144⟩,
  ⟨4094006,4341968⟩
]

theorem screenA156000Block02464_02496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02464 screenA156000Boundary02496 screenA156000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2464 screenA156000Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02496_02528 : List CellEndpoint := [
  ⟨4093820,4341792⟩,
  ⟨4093634,4341616⟩,
  ⟨4093449,4341440⟩,
  ⟨4093263,4341264⟩,
  ⟨4093078,4341088⟩,
  ⟨4092893,4340913⟩,
  ⟨4092707,4340737⟩,
  ⟨4092522,4340561⟩,
  ⟨4092337,4340386⟩,
  ⟨4092152,4340210⟩,
  ⟨4091967,4340035⟩,
  ⟨4091782,4339860⟩,
  ⟨4091597,4339684⟩,
  ⟨4091412,4339509⟩,
  ⟨4091228,4339334⟩,
  ⟨4091043,4339159⟩,
  ⟨4090859,4338984⟩,
  ⟨4090674,4338809⟩,
  ⟨4090490,4338634⟩,
  ⟨4090305,4338459⟩,
  ⟨4090121,4338284⟩,
  ⟨4089937,4338110⟩,
  ⟨4089752,4337935⟩,
  ⟨4089568,4337760⟩,
  ⟨4089384,4337586⟩,
  ⟨4089200,4337411⟩,
  ⟨4089016,4337237⟩,
  ⟨4088832,4337063⟩,
  ⟨4088649,4336888⟩,
  ⟨4088465,4336714⟩,
  ⟨4088281,4336540⟩,
  ⟨4088098,4336366⟩
]

theorem screenA156000Block02496_02528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02496 screenA156000Boundary02528 screenA156000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2496 screenA156000Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02528_02560 : List CellEndpoint := [
  ⟨4087914,4336192⟩,
  ⟨4087731,4336018⟩,
  ⟨4087547,4335844⟩,
  ⟨4087364,4335670⟩,
  ⟨4087180,4335496⟩,
  ⟨4086997,4335323⟩,
  ⟨4086814,4335149⟩,
  ⟨4086631,4334976⟩,
  ⟨4086448,4334802⟩,
  ⟨4086265,4334629⟩,
  ⟨4086082,4334455⟩,
  ⟨4085899,4334282⟩,
  ⟨4085717,4334109⟩,
  ⟨4085534,4333935⟩,
  ⟨4085351,4333762⟩,
  ⟨4085169,4333589⟩,
  ⟨4084986,4333416⟩,
  ⟨4084804,4333243⟩,
  ⟨4084621,4333070⟩,
  ⟨4084439,4332897⟩,
  ⟨4084257,4332725⟩,
  ⟨4084075,4332552⟩,
  ⟨4083892,4332379⟩,
  ⟨4083710,4332207⟩,
  ⟨4083528,4332034⟩,
  ⟨4083346,4331862⟩,
  ⟨4083165,4331689⟩,
  ⟨4082983,4331517⟩,
  ⟨4082801,4331345⟩,
  ⟨4082619,4331172⟩,
  ⟨4082438,4331000⟩,
  ⟨4082256,4330828⟩
]

theorem screenA156000Block02528_02560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02528 screenA156000Boundary02560 screenA156000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2528 screenA156000Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02048_02112 : List CellEndpoint := screenA156000Rows02048_02080++screenA156000Rows02080_02112
theorem screenA156000Block02048_02112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary02112 screenA156000Rows02048_02112 :=
  screenA156000Block02048_02080.append screenA156000Block02080_02112

def screenA156000Rows02112_02176 : List CellEndpoint := screenA156000Rows02112_02144++screenA156000Rows02144_02176
theorem screenA156000Block02112_02176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02112 screenA156000Boundary02176 screenA156000Rows02112_02176 :=
  screenA156000Block02112_02144.append screenA156000Block02144_02176

def screenA156000Rows02048_02176 : List CellEndpoint := screenA156000Rows02048_02112++screenA156000Rows02112_02176
theorem screenA156000Block02048_02176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary02176 screenA156000Rows02048_02176 :=
  screenA156000Block02048_02112.append screenA156000Block02112_02176

def screenA156000Rows02176_02240 : List CellEndpoint := screenA156000Rows02176_02208++screenA156000Rows02208_02240
theorem screenA156000Block02176_02240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02176 screenA156000Boundary02240 screenA156000Rows02176_02240 :=
  screenA156000Block02176_02208.append screenA156000Block02208_02240

def screenA156000Rows02240_02304 : List CellEndpoint := screenA156000Rows02240_02272++screenA156000Rows02272_02304
theorem screenA156000Block02240_02304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02240 screenA156000Boundary02304 screenA156000Rows02240_02304 :=
  screenA156000Block02240_02272.append screenA156000Block02272_02304

def screenA156000Rows02176_02304 : List CellEndpoint := screenA156000Rows02176_02240++screenA156000Rows02240_02304
theorem screenA156000Block02176_02304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02176 screenA156000Boundary02304 screenA156000Rows02176_02304 :=
  screenA156000Block02176_02240.append screenA156000Block02240_02304

def screenA156000Rows02048_02304 : List CellEndpoint := screenA156000Rows02048_02176++screenA156000Rows02176_02304
theorem screenA156000Block02048_02304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary02304 screenA156000Rows02048_02304 :=
  screenA156000Block02048_02176.append screenA156000Block02176_02304

def screenA156000Rows02304_02368 : List CellEndpoint := screenA156000Rows02304_02336++screenA156000Rows02336_02368
theorem screenA156000Block02304_02368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02304 screenA156000Boundary02368 screenA156000Rows02304_02368 :=
  screenA156000Block02304_02336.append screenA156000Block02336_02368

def screenA156000Rows02368_02432 : List CellEndpoint := screenA156000Rows02368_02400++screenA156000Rows02400_02432
theorem screenA156000Block02368_02432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02368 screenA156000Boundary02432 screenA156000Rows02368_02432 :=
  screenA156000Block02368_02400.append screenA156000Block02400_02432

def screenA156000Rows02304_02432 : List CellEndpoint := screenA156000Rows02304_02368++screenA156000Rows02368_02432
theorem screenA156000Block02304_02432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02304 screenA156000Boundary02432 screenA156000Rows02304_02432 :=
  screenA156000Block02304_02368.append screenA156000Block02368_02432

def screenA156000Rows02432_02496 : List CellEndpoint := screenA156000Rows02432_02464++screenA156000Rows02464_02496
theorem screenA156000Block02432_02496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02432 screenA156000Boundary02496 screenA156000Rows02432_02496 :=
  screenA156000Block02432_02464.append screenA156000Block02464_02496

def screenA156000Rows02496_02560 : List CellEndpoint := screenA156000Rows02496_02528++screenA156000Rows02528_02560
theorem screenA156000Block02496_02560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02496 screenA156000Boundary02560 screenA156000Rows02496_02560 :=
  screenA156000Block02496_02528.append screenA156000Block02528_02560

def screenA156000Rows02432_02560 : List CellEndpoint := screenA156000Rows02432_02496++screenA156000Rows02496_02560
theorem screenA156000Block02432_02560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02432 screenA156000Boundary02560 screenA156000Rows02432_02560 :=
  screenA156000Block02432_02496.append screenA156000Block02496_02560

def screenA156000Rows02304_02560 : List CellEndpoint := screenA156000Rows02304_02432++screenA156000Rows02432_02560
theorem screenA156000Block02304_02560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02304 screenA156000Boundary02560 screenA156000Rows02304_02560 :=
  screenA156000Block02304_02432.append screenA156000Block02432_02560

def screenA156000Rows02048_02560 : List CellEndpoint := screenA156000Rows02048_02304++screenA156000Rows02304_02560
theorem screenA156000Block02048_02560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary02560 screenA156000Rows02048_02560 :=
  screenA156000Block02048_02304.append screenA156000Block02304_02560

end V8.RealModel.ScreenGrid
