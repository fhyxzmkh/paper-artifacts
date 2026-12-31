import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows03072_03104 : List CellEndpoint := [
  ⟨4297629,4535356⟩,
  ⟨4297485,4535218⟩,
  ⟨4297340,4535081⟩,
  ⟨4297196,4534944⟩,
  ⟨4297052,4534807⟩,
  ⟨4296908,4534669⟩,
  ⟨4296764,4534532⟩,
  ⟨4296620,4534395⟩,
  ⟨4296476,4534258⟩,
  ⟨4296332,4534121⟩,
  ⟨4296188,4533984⟩,
  ⟨4296044,4533847⟩,
  ⟨4295900,4533710⟩,
  ⟨4295756,4533573⟩,
  ⟨4295613,4533436⟩,
  ⟨4295469,4533299⟩,
  ⟨4295325,4533163⟩,
  ⟨4295182,4533026⟩,
  ⟨4295038,4532889⟩,
  ⟨4294895,4532753⟩,
  ⟨4294751,4532616⟩,
  ⟨4294608,4532479⟩,
  ⟨4294464,4532343⟩,
  ⟨4294321,4532206⟩,
  ⟨4294178,4532070⟩,
  ⟨4294034,4531934⟩,
  ⟨4293891,4531797⟩,
  ⟨4293748,4531661⟩,
  ⟨4293605,4531525⟩,
  ⟨4293462,4531388⟩,
  ⟨4293319,4531252⟩,
  ⟨4293176,4531116⟩
]

theorem screenB541500Block03072_03104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary03104 screenB541500Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3072 screenB541500Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03104_03136 : List CellEndpoint := [
  ⟨4293033,4530980⟩,
  ⟨4292890,4530844⟩,
  ⟨4292747,4530708⟩,
  ⟨4292604,4530572⟩,
  ⟨4292461,4530436⟩,
  ⟨4292318,4530300⟩,
  ⟨4292176,4530164⟩,
  ⟨4292033,4530028⟩,
  ⟨4291890,4529892⟩,
  ⟨4291748,4529756⟩,
  ⟨4291605,4529621⟩,
  ⟨4291463,4529485⟩,
  ⟨4291320,4529349⟩,
  ⟨4291178,4529214⟩,
  ⟨4291035,4529078⟩,
  ⟨4290893,4528943⟩,
  ⟨4290751,4528807⟩,
  ⟨4290608,4528672⟩,
  ⟨4290466,4528536⟩,
  ⟨4290324,4528401⟩,
  ⟨4290182,4528266⟩,
  ⟨4290040,4528130⟩,
  ⟨4289898,4527995⟩,
  ⟨4289756,4527860⟩,
  ⟨4289614,4527725⟩,
  ⟨4289472,4527590⟩,
  ⟨4289330,4527455⟩,
  ⟨4289188,4527320⟩,
  ⟨4289046,4527185⟩,
  ⟨4288904,4527050⟩,
  ⟨4288763,4526915⟩,
  ⟨4288621,4526780⟩
]

theorem screenB541500Block03104_03136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03104 screenB541500Boundary03136 screenB541500Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3104 screenB541500Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03136_03168 : List CellEndpoint := [
  ⟨4288479,4526645⟩,
  ⟨4288338,4526510⟩,
  ⟨4288196,4526375⟩,
  ⟨4288055,4526241⟩,
  ⟨4287913,4526106⟩,
  ⟨4287772,4525971⟩,
  ⟨4287630,4525837⟩,
  ⟨4287489,4525702⟩,
  ⟨4287348,4525567⟩,
  ⟨4287206,4525433⟩,
  ⟨4287065,4525298⟩,
  ⟨4286924,4525164⟩,
  ⟨4286783,4525030⟩,
  ⟨4286641,4524895⟩,
  ⟨4286500,4524761⟩,
  ⟨4286359,4524627⟩,
  ⟨4286218,4524493⟩,
  ⟨4286077,4524358⟩,
  ⟨4285936,4524224⟩,
  ⟨4285796,4524090⟩,
  ⟨4285655,4523956⟩,
  ⟨4285514,4523822⟩,
  ⟨4285373,4523688⟩,
  ⟨4285232,4523554⟩,
  ⟨4285092,4523420⟩,
  ⟨4284951,4523286⟩,
  ⟨4284810,4523152⟩,
  ⟨4284670,4523019⟩,
  ⟨4284529,4522885⟩,
  ⟨4284389,4522751⟩,
  ⟨4284248,4522617⟩,
  ⟨4284108,4522484⟩
]

theorem screenB541500Block03136_03168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03136 screenB541500Boundary03168 screenB541500Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3136 screenB541500Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03168_03200 : List CellEndpoint := [
  ⟨4283968,4522350⟩,
  ⟨4283827,4522217⟩,
  ⟨4283687,4522083⟩,
  ⟨4283547,4521950⟩,
  ⟨4283407,4521816⟩,
  ⟨4283267,4521683⟩,
  ⟨4283126,4521549⟩,
  ⟨4282986,4521416⟩,
  ⟨4282846,4521283⟩,
  ⟨4282706,4521149⟩,
  ⟨4282566,4521016⟩,
  ⟨4282426,4520883⟩,
  ⟨4282287,4520750⟩,
  ⟨4282147,4520617⟩,
  ⟨4282007,4520484⟩,
  ⟨4281867,4520351⟩,
  ⟨4281727,4520218⟩,
  ⟨4281588,4520085⟩,
  ⟨4281448,4519952⟩,
  ⟨4281308,4519819⟩,
  ⟨4281169,4519686⟩,
  ⟨4281029,4519553⟩,
  ⟨4280890,4519421⟩,
  ⟨4280750,4519288⟩,
  ⟨4280611,4519155⟩,
  ⟨4280472,4519022⟩,
  ⟨4280332,4518890⟩,
  ⟨4280193,4518757⟩,
  ⟨4280054,4518625⟩,
  ⟨4279915,4518492⟩,
  ⟨4279775,4518360⟩,
  ⟨4279636,4518227⟩
]

theorem screenB541500Block03168_03200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03168 screenB541500Boundary03200 screenB541500Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3168 screenB541500Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03200_03232 : List CellEndpoint := [
  ⟨4279497,4518095⟩,
  ⟨4279358,4517963⟩,
  ⟨4279219,4517830⟩,
  ⟨4279080,4517698⟩,
  ⟨4278941,4517566⟩,
  ⟨4278802,4517434⟩,
  ⟨4278663,4517301⟩,
  ⟨4278525,4517169⟩,
  ⟨4278386,4517037⟩,
  ⟨4278247,4516905⟩,
  ⟨4278108,4516773⟩,
  ⟨4277970,4516641⟩,
  ⟨4277831,4516509⟩,
  ⟨4277693,4516377⟩,
  ⟨4277554,4516245⟩,
  ⟨4277416,4516114⟩,
  ⟨4277277,4515982⟩,
  ⟨4277139,4515850⟩,
  ⟨4277000,4515718⟩,
  ⟨4276862,4515587⟩,
  ⟨4276724,4515455⟩,
  ⟨4276585,4515324⟩,
  ⟨4276447,4515192⟩,
  ⟨4276309,4515060⟩,
  ⟨4276171,4514929⟩,
  ⟨4276033,4514798⟩,
  ⟨4275895,4514666⟩,
  ⟨4275757,4514535⟩,
  ⟨4275619,4514403⟩,
  ⟨4275481,4514272⟩,
  ⟨4275343,4514141⟩,
  ⟨4275205,4514010⟩
]

theorem screenB541500Block03200_03232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03200 screenB541500Boundary03232 screenB541500Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3200 screenB541500Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03232_03264 : List CellEndpoint := [
  ⟨4275067,4513878⟩,
  ⟨4274929,4513747⟩,
  ⟨4274791,4513616⟩,
  ⟨4274654,4513485⟩,
  ⟨4274516,4513354⟩,
  ⟨4274378,4513223⟩,
  ⟨4274241,4513092⟩,
  ⟨4274103,4512961⟩,
  ⟨4273966,4512830⟩,
  ⟨4273828,4512699⟩,
  ⟨4273691,4512569⟩,
  ⟨4273553,4512438⟩,
  ⟨4273416,4512307⟩,
  ⟨4273279,4512176⟩,
  ⟨4273141,4512046⟩,
  ⟨4273004,4511915⟩,
  ⟨4272867,4511784⟩,
  ⟨4272730,4511654⟩,
  ⟨4272592,4511523⟩,
  ⟨4272455,4511393⟩,
  ⟨4272318,4511262⟩,
  ⟨4272181,4511132⟩,
  ⟨4272044,4511002⟩,
  ⟨4271907,4510871⟩,
  ⟨4271770,4510741⟩,
  ⟨4271633,4510611⟩,
  ⟨4271497,4510480⟩,
  ⟨4271360,4510350⟩,
  ⟨4271223,4510220⟩,
  ⟨4271086,4510090⟩,
  ⟨4270949,4509960⟩,
  ⟨4270813,4509830⟩
]

theorem screenB541500Block03232_03264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03232 screenB541500Boundary03264 screenB541500Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3232 screenB541500Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03264_03296 : List CellEndpoint := [
  ⟨4270676,4509700⟩,
  ⟨4270540,4509570⟩,
  ⟨4270403,4509440⟩,
  ⟨4270267,4509310⟩,
  ⟨4270130,4509180⟩,
  ⟨4269994,4509050⟩,
  ⟨4269857,4508921⟩,
  ⟨4269721,4508791⟩,
  ⟨4269585,4508661⟩,
  ⟨4269448,4508531⟩,
  ⟨4269312,4508402⟩,
  ⟨4269176,4508272⟩,
  ⟨4269040,4508143⟩,
  ⟨4268904,4508013⟩,
  ⟨4268768,4507884⟩,
  ⟨4268631,4507754⟩,
  ⟨4268495,4507625⟩,
  ⟨4268359,4507495⟩,
  ⟨4268224,4507366⟩,
  ⟨4268088,4507237⟩,
  ⟨4267952,4507107⟩,
  ⟨4267816,4506978⟩,
  ⟨4267680,4506849⟩,
  ⟨4267544,4506720⟩,
  ⟨4267409,4506590⟩,
  ⟨4267273,4506461⟩,
  ⟨4267137,4506332⟩,
  ⟨4267002,4506203⟩,
  ⟨4266866,4506074⟩,
  ⟨4266731,4505945⟩,
  ⟨4266595,4505816⟩,
  ⟨4266460,4505687⟩
]

theorem screenB541500Block03264_03296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03264 screenB541500Boundary03296 screenB541500Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3264 screenB541500Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03296_03328 : List CellEndpoint := [
  ⟨4266324,4505559⟩,
  ⟨4266189,4505430⟩,
  ⟨4266054,4505301⟩,
  ⟨4265918,4505172⟩,
  ⟨4265783,4505043⟩,
  ⟨4265648,4504915⟩,
  ⟨4265512,4504786⟩,
  ⟨4265377,4504658⟩,
  ⟨4265242,4504529⟩,
  ⟨4265107,4504400⟩,
  ⟨4264972,4504272⟩,
  ⟨4264837,4504143⟩,
  ⟨4264702,4504015⟩,
  ⟨4264567,4503887⟩,
  ⟨4264432,4503758⟩,
  ⟨4264297,4503630⟩,
  ⟨4264163,4503502⟩,
  ⟨4264028,4503373⟩,
  ⟨4263893,4503245⟩,
  ⟨4263758,4503117⟩,
  ⟨4263624,4502989⟩,
  ⟨4263489,4502861⟩,
  ⟨4263354,4502733⟩,
  ⟨4263220,4502605⟩,
  ⟨4263085,4502477⟩,
  ⟨4262951,4502349⟩,
  ⟨4262816,4502221⟩,
  ⟨4262682,4502093⟩,
  ⟨4262547,4501965⟩,
  ⟨4262413,4501837⟩,
  ⟨4262279,4501709⟩,
  ⟨4262145,4501582⟩
]

theorem screenB541500Block03296_03328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03296 screenB541500Boundary03328 screenB541500Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3296 screenB541500Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03328_03360 : List CellEndpoint := [
  ⟨4262010,4501454⟩,
  ⟨4261876,4501326⟩,
  ⟨4261742,4501198⟩,
  ⟨4261608,4501071⟩,
  ⟨4261474,4500943⟩,
  ⟨4261340,4500816⟩,
  ⟨4261206,4500688⟩,
  ⟨4261072,4500561⟩,
  ⟨4260938,4500433⟩,
  ⟨4260804,4500306⟩,
  ⟨4260670,4500178⟩,
  ⟨4260536,4500051⟩,
  ⟨4260402,4499924⟩,
  ⟨4260268,4499797⟩,
  ⟨4260135,4499669⟩,
  ⟨4260001,4499542⟩,
  ⟨4259867,4499415⟩,
  ⟨4259734,4499288⟩,
  ⟨4259600,4499161⟩,
  ⟨4259467,4499034⟩,
  ⟨4259333,4498907⟩,
  ⟨4259200,4498780⟩,
  ⟨4259066,4498653⟩,
  ⟨4258933,4498526⟩,
  ⟨4258799,4498399⟩,
  ⟨4258666,4498272⟩,
  ⟨4258533,4498145⟩,
  ⟨4258399,4498018⟩,
  ⟨4258266,4497892⟩,
  ⟨4258133,4497765⟩,
  ⟨4258000,4497638⟩,
  ⟨4257867,4497512⟩
]

theorem screenB541500Block03328_03360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03328 screenB541500Boundary03360 screenB541500Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3328 screenB541500Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03360_03392 : List CellEndpoint := [
  ⟨4257734,4497385⟩,
  ⟨4257601,4497258⟩,
  ⟨4257468,4497132⟩,
  ⟨4257335,4497005⟩,
  ⟨4257202,4496879⟩,
  ⟨4257069,4496752⟩,
  ⟨4256936,4496626⟩,
  ⟨4256803,4496500⟩,
  ⟨4256670,4496373⟩,
  ⟨4256538,4496247⟩,
  ⟨4256405,4496121⟩,
  ⟨4256272,4495994⟩,
  ⟨4256139,4495868⟩,
  ⟨4256007,4495742⟩,
  ⟨4255874,4495616⟩,
  ⟨4255742,4495490⟩,
  ⟨4255609,4495364⟩,
  ⟨4255477,4495238⟩,
  ⟨4255344,4495112⟩,
  ⟨4255212,4494986⟩,
  ⟨4255079,4494860⟩,
  ⟨4254947,4494734⟩,
  ⟨4254815,4494608⟩,
  ⟨4254683,4494482⟩,
  ⟨4254550,4494356⟩,
  ⟨4254418,4494231⟩,
  ⟨4254286,4494105⟩,
  ⟨4254154,4493979⟩,
  ⟨4254022,4493854⟩,
  ⟨4253890,4493728⟩,
  ⟨4253758,4493602⟩,
  ⟨4253626,4493477⟩
]

theorem screenB541500Block03360_03392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03360 screenB541500Boundary03392 screenB541500Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3360 screenB541500Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03392_03424 : List CellEndpoint := [
  ⟨4253494,4493351⟩,
  ⟨4253362,4493226⟩,
  ⟨4253230,4493100⟩,
  ⟨4253098,4492975⟩,
  ⟨4252966,4492850⟩,
  ⟨4252835,4492724⟩,
  ⟨4252703,4492599⟩,
  ⟨4252571,4492474⟩,
  ⟨4252439,4492348⟩,
  ⟨4252308,4492223⟩,
  ⟨4252176,4492098⟩,
  ⟨4252045,4491973⟩,
  ⟨4251913,4491848⟩,
  ⟨4251782,4491723⟩,
  ⟨4251650,4491598⟩,
  ⟨4251519,4491473⟩,
  ⟨4251387,4491348⟩,
  ⟨4251256,4491223⟩,
  ⟨4251125,4491098⟩,
  ⟨4250993,4490973⟩,
  ⟨4250862,4490848⟩,
  ⟨4250731,4490723⟩,
  ⟨4250600,4490598⟩,
  ⟨4250469,4490474⟩,
  ⟨4250337,4490349⟩,
  ⟨4250206,4490224⟩,
  ⟨4250075,4490100⟩,
  ⟨4249944,4489975⟩,
  ⟨4249813,4489850⟩,
  ⟨4249682,4489726⟩,
  ⟨4249552,4489601⟩,
  ⟨4249421,4489477⟩
]

theorem screenB541500Block03392_03424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03392 screenB541500Boundary03424 screenB541500Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3392 screenB541500Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03424_03456 : List CellEndpoint := [
  ⟨4249290,4489352⟩,
  ⟨4249159,4489228⟩,
  ⟨4249028,4489104⟩,
  ⟨4248898,4488979⟩,
  ⟨4248767,4488855⟩,
  ⟨4248636,4488731⟩,
  ⟨4248506,4488606⟩,
  ⟨4248375,4488482⟩,
  ⟨4248244,4488358⟩,
  ⟨4248114,4488234⟩,
  ⟨4247983,4488110⟩,
  ⟨4247853,4487986⟩,
  ⟨4247722,4487861⟩,
  ⟨4247592,4487737⟩,
  ⟨4247462,4487613⟩,
  ⟨4247331,4487490⟩,
  ⟨4247201,4487366⟩,
  ⟨4247071,4487242⟩,
  ⟨4246941,4487118⟩,
  ⟨4246810,4486994⟩,
  ⟨4246680,4486870⟩,
  ⟨4246550,4486746⟩,
  ⟨4246420,4486623⟩,
  ⟨4246290,4486499⟩,
  ⟨4246160,4486375⟩,
  ⟨4246030,4486252⟩,
  ⟨4245900,4486128⟩,
  ⟨4245770,4486005⟩,
  ⟨4245640,4485881⟩,
  ⟨4245511,4485758⟩,
  ⟨4245381,4485634⟩,
  ⟨4245251,4485511⟩
]

theorem screenB541500Block03424_03456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03424 screenB541500Boundary03456 screenB541500Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3424 screenB541500Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03456_03488 : List CellEndpoint := [
  ⟨4245121,4485387⟩,
  ⟨4244992,4485264⟩,
  ⟨4244862,4485141⟩,
  ⟨4244732,4485017⟩,
  ⟨4244603,4484894⟩,
  ⟨4244473,4484771⟩,
  ⟨4244343,4484648⟩,
  ⟨4244214,4484524⟩,
  ⟨4244085,4484401⟩,
  ⟨4243955,4484278⟩,
  ⟨4243826,4484155⟩,
  ⟨4243696,4484032⟩,
  ⟨4243567,4483909⟩,
  ⟨4243438,4483786⟩,
  ⟨4243308,4483663⟩,
  ⟨4243179,4483540⟩,
  ⟨4243050,4483417⟩,
  ⟨4242921,4483294⟩,
  ⟨4242792,4483172⟩,
  ⟨4242663,4483049⟩,
  ⟨4242534,4482926⟩,
  ⟨4242404,4482803⟩,
  ⟨4242276,4482681⟩,
  ⟨4242147,4482558⟩,
  ⟨4242018,4482435⟩,
  ⟨4241889,4482313⟩,
  ⟨4241760,4482190⟩,
  ⟨4241631,4482068⟩,
  ⟨4241502,4481945⟩,
  ⟨4241373,4481823⟩,
  ⟨4241245,4481700⟩,
  ⟨4241116,4481578⟩
]

theorem screenB541500Block03456_03488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03456 screenB541500Boundary03488 screenB541500Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3456 screenB541500Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03488_03520 : List CellEndpoint := [
  ⟨4240987,4481456⟩,
  ⟨4240859,4481333⟩,
  ⟨4240730,4481211⟩,
  ⟨4240602,4481089⟩,
  ⟨4240473,4480966⟩,
  ⟨4240345,4480844⟩,
  ⟨4240216,4480722⟩,
  ⟨4240088,4480600⟩,
  ⟨4239959,4480478⟩,
  ⟨4239831,4480356⟩,
  ⟨4239703,4480234⟩,
  ⟨4239574,4480112⟩,
  ⟨4239446,4479990⟩,
  ⟨4239318,4479868⟩,
  ⟨4239190,4479746⟩,
  ⟨4239061,4479624⟩,
  ⟨4238933,4479502⟩,
  ⟨4238805,4479380⟩,
  ⟨4238677,4479258⟩,
  ⟨4238549,4479137⟩,
  ⟨4238421,4479015⟩,
  ⟨4238293,4478893⟩,
  ⟨4238165,4478772⟩,
  ⟨4238037,4478650⟩,
  ⟨4237909,4478528⟩,
  ⟨4237782,4478407⟩,
  ⟨4237654,4478285⟩,
  ⟨4237526,4478164⟩,
  ⟨4237398,4478042⟩,
  ⟨4237271,4477921⟩,
  ⟨4237143,4477799⟩,
  ⟨4237015,4477678⟩
]

theorem screenB541500Block03488_03520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03488 screenB541500Boundary03520 screenB541500Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3488 screenB541500Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03520_03552 : List CellEndpoint := [
  ⟨4236888,4477557⟩,
  ⟨4236760,4477435⟩,
  ⟨4236632,4477314⟩,
  ⟨4236505,4477193⟩,
  ⟨4236378,4477072⟩,
  ⟨4236250,4476950⟩,
  ⟨4236123,4476829⟩,
  ⟨4235995,4476708⟩,
  ⟨4235868,4476587⟩,
  ⟨4235741,4476466⟩,
  ⟨4235613,4476345⟩,
  ⟨4235486,4476224⟩,
  ⟨4235359,4476103⟩,
  ⟨4235232,4475982⟩,
  ⟨4235105,4475861⟩,
  ⟨4234977,4475740⟩,
  ⟨4234850,4475619⟩,
  ⟨4234723,4475498⟩,
  ⟨4234596,4475378⟩,
  ⟨4234469,4475257⟩,
  ⟨4234342,4475136⟩,
  ⟨4234215,4475016⟩,
  ⟨4234089,4474895⟩,
  ⟨4233962,4474774⟩,
  ⟨4233835,4474654⟩,
  ⟨4233708,4474533⟩,
  ⟨4233581,4474413⟩,
  ⟨4233455,4474292⟩,
  ⟨4233328,4474172⟩,
  ⟨4233201,4474051⟩,
  ⟨4233075,4473931⟩,
  ⟨4232948,4473810⟩
]

theorem screenB541500Block03520_03552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03520 screenB541500Boundary03552 screenB541500Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3520 screenB541500Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03552_03584 : List CellEndpoint := [
  ⟨4232821,4473690⟩,
  ⟨4232695,4473570⟩,
  ⟨4232568,4473449⟩,
  ⟨4232442,4473329⟩,
  ⟨4232315,4473209⟩,
  ⟨4232189,4473089⟩,
  ⟨4232063,4472968⟩,
  ⟨4231936,4472848⟩,
  ⟨4231810,4472728⟩,
  ⟨4231684,4472608⟩,
  ⟨4231557,4472488⟩,
  ⟨4231431,4472368⟩,
  ⟨4231305,4472248⟩,
  ⟨4231179,4472128⟩,
  ⟨4231053,4472008⟩,
  ⟨4230927,4471888⟩,
  ⟨4230801,4471768⟩,
  ⟨4230675,4471649⟩,
  ⟨4230549,4471529⟩,
  ⟨4230423,4471409⟩,
  ⟨4230297,4471289⟩,
  ⟨4230171,4471170⟩,
  ⟨4230045,4471050⟩,
  ⟨4229919,4470930⟩,
  ⟨4229793,4470811⟩,
  ⟨4229668,4470691⟩,
  ⟨4229542,4470572⟩,
  ⟨4229416,4470452⟩,
  ⟨4229290,4470333⟩,
  ⟨4229165,4470213⟩,
  ⟨4229039,4470094⟩,
  ⟨4228914,4469974⟩
]

theorem screenB541500Block03552_03584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03552 screenB541500Boundary03584 screenB541500Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3552 screenB541500Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03584_03616 : List CellEndpoint := [
  ⟨4228788,4469855⟩,
  ⟨4228663,4469736⟩,
  ⟨4228537,4469616⟩,
  ⟨4228412,4469497⟩,
  ⟨4228286,4469378⟩,
  ⟨4228161,4469258⟩,
  ⟨4228035,4469139⟩,
  ⟨4227910,4469020⟩,
  ⟨4227785,4468901⟩,
  ⟨4227660,4468782⟩,
  ⟨4227534,4468663⟩,
  ⟨4227409,4468544⟩,
  ⟨4227284,4468425⟩,
  ⟨4227159,4468306⟩,
  ⟨4227034,4468187⟩,
  ⟨4226909,4468068⟩,
  ⟨4226784,4467949⟩,
  ⟨4226659,4467830⟩,
  ⟨4226534,4467711⟩,
  ⟨4226409,4467593⟩,
  ⟨4226284,4467474⟩,
  ⟨4226159,4467355⟩,
  ⟨4226034,4467236⟩,
  ⟨4225909,4467118⟩,
  ⟨4225784,4466999⟩,
  ⟨4225660,4466880⟩,
  ⟨4225535,4466762⟩,
  ⟨4225410,4466643⟩,
  ⟨4225286,4466525⟩,
  ⟨4225161,4466406⟩,
  ⟨4225036,4466288⟩,
  ⟨4224912,4466169⟩
]

theorem screenB541500Block03584_03616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03584 screenB541500Boundary03616 screenB541500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3584 screenB541500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03616_03648 : List CellEndpoint := [
  ⟨4224787,4466051⟩,
  ⟨4224663,4465933⟩,
  ⟨4224538,4465814⟩,
  ⟨4224414,4465696⟩,
  ⟨4224289,4465578⟩,
  ⟨4224165,4465459⟩,
  ⟨4224041,4465341⟩,
  ⟨4223916,4465223⟩,
  ⟨4223792,4465105⟩,
  ⟨4223668,4464987⟩,
  ⟨4223543,4464868⟩,
  ⟨4223419,4464750⟩,
  ⟨4223295,4464632⟩,
  ⟨4223171,4464514⟩,
  ⟨4223047,4464396⟩,
  ⟨4222923,4464278⟩,
  ⟨4222799,4464160⟩,
  ⟨4222675,4464043⟩,
  ⟨4222551,4463925⟩,
  ⟨4222427,4463807⟩,
  ⟨4222303,4463689⟩,
  ⟨4222179,4463571⟩,
  ⟨4222055,4463453⟩,
  ⟨4221931,4463336⟩,
  ⟨4221807,4463218⟩,
  ⟨4221684,4463100⟩,
  ⟨4221560,4462983⟩,
  ⟨4221436,4462865⟩,
  ⟨4221313,4462748⟩,
  ⟨4221189,4462630⟩,
  ⟨4221065,4462512⟩,
  ⟨4220942,4462395⟩
]

theorem screenB541500Block03616_03648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03616 screenB541500Boundary03648 screenB541500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3616 screenB541500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03648_03680 : List CellEndpoint := [
  ⟨4220818,4462278⟩,
  ⟨4220695,4462160⟩,
  ⟨4220571,4462043⟩,
  ⟨4220448,4461925⟩,
  ⟨4220324,4461808⟩,
  ⟨4220201,4461691⟩,
  ⟨4220077,4461573⟩,
  ⟨4219954,4461456⟩,
  ⟨4219831,4461339⟩,
  ⟨4219707,4461222⟩,
  ⟨4219584,4461105⟩,
  ⟨4219461,4460987⟩,
  ⟨4219338,4460870⟩,
  ⟨4219215,4460753⟩,
  ⟨4219092,4460636⟩,
  ⟨4218968,4460519⟩,
  ⟨4218845,4460402⟩,
  ⟨4218722,4460285⟩,
  ⟨4218599,4460168⟩,
  ⟨4218476,4460051⟩,
  ⟨4218353,4459934⟩,
  ⟨4218230,4459818⟩,
  ⟨4218108,4459701⟩,
  ⟨4217985,4459584⟩,
  ⟨4217862,4459467⟩,
  ⟨4217739,4459351⟩,
  ⟨4217616,4459234⟩,
  ⟨4217494,4459117⟩,
  ⟨4217371,4459000⟩,
  ⟨4217248,4458884⟩,
  ⟨4217126,4458767⟩,
  ⟨4217003,4458651⟩
]

theorem screenB541500Block03648_03680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03648 screenB541500Boundary03680 screenB541500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3648 screenB541500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03680_03712 : List CellEndpoint := [
  ⟨4216880,4458534⟩,
  ⟨4216758,4458418⟩,
  ⟨4216635,4458301⟩,
  ⟨4216513,4458185⟩,
  ⟨4216390,4458068⟩,
  ⟨4216268,4457952⟩,
  ⟨4216145,4457836⟩,
  ⟨4216023,4457719⟩,
  ⟨4215901,4457603⟩,
  ⟨4215778,4457487⟩,
  ⟨4215656,4457370⟩,
  ⟨4215534,4457254⟩,
  ⟨4215412,4457138⟩,
  ⟨4215289,4457022⟩,
  ⟨4215167,4456906⟩,
  ⟨4215045,4456790⟩,
  ⟨4214923,4456674⟩,
  ⟨4214801,4456558⟩,
  ⟨4214679,4456442⟩,
  ⟨4214557,4456326⟩,
  ⟨4214435,4456210⟩,
  ⟨4214313,4456094⟩,
  ⟨4214191,4455978⟩,
  ⟨4214069,4455862⟩,
  ⟨4213947,4455746⟩,
  ⟨4213825,4455630⟩,
  ⟨4213704,4455515⟩,
  ⟨4213582,4455399⟩,
  ⟨4213460,4455283⟩,
  ⟨4213338,4455167⟩,
  ⟨4213217,4455052⟩,
  ⟨4213095,4454936⟩
]

theorem screenB541500Block03680_03712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03680 screenB541500Boundary03712 screenB541500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3680 screenB541500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03712_03744 : List CellEndpoint := [
  ⟨4212973,4454820⟩,
  ⟨4212852,4454705⟩,
  ⟨4212730,4454589⟩,
  ⟨4212609,4454474⟩,
  ⟨4212487,4454358⟩,
  ⟨4212366,4454243⟩,
  ⟨4212244,4454127⟩,
  ⟨4212123,4454012⟩,
  ⟨4212001,4453897⟩,
  ⟨4211880,4453781⟩,
  ⟨4211759,4453666⟩,
  ⟨4211637,4453551⟩,
  ⟨4211516,4453435⟩,
  ⟨4211395,4453320⟩,
  ⟨4211274,4453205⟩,
  ⟨4211152,4453090⟩,
  ⟨4211031,4452974⟩,
  ⟨4210910,4452859⟩,
  ⟨4210789,4452744⟩,
  ⟨4210668,4452629⟩,
  ⟨4210547,4452514⟩,
  ⟨4210426,4452399⟩,
  ⟨4210305,4452284⟩,
  ⟨4210184,4452169⟩,
  ⟨4210063,4452054⟩,
  ⟨4209942,4451939⟩,
  ⟨4209821,4451824⟩,
  ⟨4209700,4451710⟩,
  ⟨4209580,4451595⟩,
  ⟨4209459,4451480⟩,
  ⟨4209338,4451365⟩,
  ⟨4209217,4451250⟩
]

theorem screenB541500Block03712_03744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03712 screenB541500Boundary03744 screenB541500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3712 screenB541500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03744_03776 : List CellEndpoint := [
  ⟨4209097,4451136⟩,
  ⟨4208976,4451021⟩,
  ⟨4208855,4450906⟩,
  ⟨4208735,4450792⟩,
  ⟨4208614,4450677⟩,
  ⟨4208494,4450563⟩,
  ⟨4208373,4450448⟩,
  ⟨4208253,4450334⟩,
  ⟨4208132,4450219⟩,
  ⟨4208012,4450105⟩,
  ⟨4207891,4449990⟩,
  ⟨4207771,4449876⟩,
  ⟨4207651,4449761⟩,
  ⟨4207530,4449647⟩,
  ⟨4207410,4449533⟩,
  ⟨4207290,4449418⟩,
  ⟨4207169,4449304⟩,
  ⟨4207049,4449190⟩,
  ⟨4206929,4449076⟩,
  ⟨4206809,4448962⟩,
  ⟨4206689,4448847⟩,
  ⟨4206569,4448733⟩,
  ⟨4206449,4448619⟩,
  ⟨4206329,4448505⟩,
  ⟨4206209,4448391⟩,
  ⟨4206089,4448277⟩,
  ⟨4205969,4448163⟩,
  ⟨4205849,4448049⟩,
  ⟨4205729,4447935⟩,
  ⟨4205609,4447821⟩,
  ⟨4205489,4447707⟩,
  ⟨4205369,4447593⟩
]

theorem screenB541500Block03744_03776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03744 screenB541500Boundary03776 screenB541500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3744 screenB541500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03776_03808 : List CellEndpoint := [
  ⟨4205250,4447480⟩,
  ⟨4205130,4447366⟩,
  ⟨4205010,4447252⟩,
  ⟨4204891,4447138⟩,
  ⟨4204771,4447025⟩,
  ⟨4204651,4446911⟩,
  ⟨4204532,4446797⟩,
  ⟨4204412,4446684⟩,
  ⟨4204293,4446570⟩,
  ⟨4204173,4446456⟩,
  ⟨4204054,4446343⟩,
  ⟨4203934,4446229⟩,
  ⟨4203815,4446116⟩,
  ⟨4203695,4446002⟩,
  ⟨4203576,4445889⟩,
  ⟨4203457,4445776⟩,
  ⟨4203337,4445662⟩,
  ⟨4203218,4445549⟩,
  ⟨4203099,4445435⟩,
  ⟨4202979,4445322⟩,
  ⟨4202860,4445209⟩,
  ⟨4202741,4445096⟩,
  ⟨4202622,4444982⟩,
  ⟨4202503,4444869⟩,
  ⟨4202384,4444756⟩,
  ⟨4202265,4444643⟩,
  ⟨4202146,4444530⟩,
  ⟨4202027,4444417⟩,
  ⟨4201908,4444304⟩,
  ⟨4201789,4444191⟩,
  ⟨4201670,4444078⟩,
  ⟨4201551,4443965⟩
]

theorem screenB541500Block03776_03808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03776 screenB541500Boundary03808 screenB541500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3776 screenB541500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03808_03840 : List CellEndpoint := [
  ⟨4201432,4443852⟩,
  ⟨4201313,4443739⟩,
  ⟨4201194,4443626⟩,
  ⟨4201076,4443513⟩,
  ⟨4200957,4443400⟩,
  ⟨4200838,4443287⟩,
  ⟨4200719,4443175⟩,
  ⟨4200601,4443062⟩,
  ⟨4200482,4442949⟩,
  ⟨4200364,4442836⟩,
  ⟨4200245,4442724⟩,
  ⟨4200126,4442611⟩,
  ⟨4200008,4442498⟩,
  ⟨4199889,4442386⟩,
  ⟨4199771,4442273⟩,
  ⟨4199652,4442161⟩,
  ⟨4199534,4442048⟩,
  ⟨4199416,4441936⟩,
  ⟨4199297,4441823⟩,
  ⟨4199179,4441711⟩,
  ⟨4199061,4441598⟩,
  ⟨4198942,4441486⟩,
  ⟨4198824,4441374⟩,
  ⟨4198706,4441261⟩,
  ⟨4198588,4441149⟩,
  ⟨4198470,4441037⟩,
  ⟨4198351,4440924⟩,
  ⟨4198233,4440812⟩,
  ⟨4198115,4440700⟩,
  ⟨4197997,4440588⟩,
  ⟨4197879,4440476⟩,
  ⟨4197761,4440363⟩
]

theorem screenB541500Block03808_03840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03808 screenB541500Boundary03840 screenB541500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3808 screenB541500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03840_03872 : List CellEndpoint := [
  ⟨4197643,4440251⟩,
  ⟨4197525,4440139⟩,
  ⟨4197407,4440027⟩,
  ⟨4197289,4439915⟩,
  ⟨4197172,4439803⟩,
  ⟨4197054,4439691⟩,
  ⟨4196936,4439579⟩,
  ⟨4196818,4439467⟩,
  ⟨4196700,4439356⟩,
  ⟨4196583,4439244⟩,
  ⟨4196465,4439132⟩,
  ⟨4196347,4439020⟩,
  ⟨4196230,4438908⟩,
  ⟨4196112,4438797⟩,
  ⟨4195994,4438685⟩,
  ⟨4195877,4438573⟩,
  ⟨4195759,4438461⟩,
  ⟨4195642,4438350⟩,
  ⟨4195524,4438238⟩,
  ⟨4195407,4438127⟩,
  ⟨4195290,4438015⟩,
  ⟨4195172,4437904⟩,
  ⟨4195055,4437792⟩,
  ⟨4194937,4437681⟩,
  ⟨4194820,4437569⟩,
  ⟨4194703,4437458⟩,
  ⟨4194586,4437346⟩,
  ⟨4194468,4437235⟩,
  ⟨4194351,4437123⟩,
  ⟨4194234,4437012⟩,
  ⟨4194117,4436901⟩,
  ⟨4194000,4436790⟩
]

theorem screenB541500Block03840_03872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03840 screenB541500Boundary03872 screenB541500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3840 screenB541500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03872_03904 : List CellEndpoint := [
  ⟨4193883,4436678⟩,
  ⟨4193766,4436567⟩,
  ⟨4193649,4436456⟩,
  ⟨4193532,4436345⟩,
  ⟨4193415,4436234⟩,
  ⟨4193298,4436122⟩,
  ⟨4193181,4436011⟩,
  ⟨4193064,4435900⟩,
  ⟨4192947,4435789⟩,
  ⟨4192830,4435678⟩,
  ⟨4192713,4435567⟩,
  ⟨4192596,4435456⟩,
  ⟨4192480,4435345⟩,
  ⟨4192363,4435234⟩,
  ⟨4192246,4435124⟩,
  ⟨4192130,4435013⟩,
  ⟨4192013,4434902⟩,
  ⟨4191896,4434791⟩,
  ⟨4191780,4434680⟩,
  ⟨4191663,4434570⟩,
  ⟨4191547,4434459⟩,
  ⟨4191430,4434348⟩,
  ⟨4191314,4434237⟩,
  ⟨4191197,4434127⟩,
  ⟨4191081,4434016⟩,
  ⟨4190964,4433906⟩,
  ⟨4190848,4433795⟩,
  ⟨4190731,4433684⟩,
  ⟨4190615,4433574⟩,
  ⟨4190499,4433463⟩,
  ⟨4190383,4433353⟩,
  ⟨4190266,4433242⟩
]

theorem screenB541500Block03872_03904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03872 screenB541500Boundary03904 screenB541500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3872 screenB541500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03904_03936 : List CellEndpoint := [
  ⟨4190150,4433132⟩,
  ⟨4190034,4433022⟩,
  ⟨4189918,4432911⟩,
  ⟨4189802,4432801⟩,
  ⟨4189685,4432691⟩,
  ⟨4189569,4432580⟩,
  ⟨4189453,4432470⟩,
  ⟨4189337,4432360⟩,
  ⟨4189221,4432250⟩,
  ⟨4189105,4432139⟩,
  ⟨4188989,4432029⟩,
  ⟨4188873,4431919⟩,
  ⟨4188757,4431809⟩,
  ⟨4188642,4431699⟩,
  ⟨4188526,4431589⟩,
  ⟨4188410,4431479⟩,
  ⟨4188294,4431369⟩,
  ⟨4188178,4431259⟩,
  ⟨4188063,4431149⟩,
  ⟨4187947,4431039⟩,
  ⟨4187831,4430929⟩,
  ⟨4187716,4430819⟩,
  ⟨4187600,4430709⟩,
  ⟨4187484,4430599⟩,
  ⟨4187369,4430490⟩,
  ⟨4187253,4430380⟩,
  ⟨4187138,4430270⟩,
  ⟨4187022,4430160⟩,
  ⟨4186907,4430051⟩,
  ⟨4186791,4429941⟩,
  ⟨4186676,4429831⟩,
  ⟨4186560,4429722⟩
]

theorem screenB541500Block03904_03936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03904 screenB541500Boundary03936 screenB541500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3904 screenB541500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03936_03968 : List CellEndpoint := [
  ⟨4186445,4429612⟩,
  ⟨4186330,4429503⟩,
  ⟨4186214,4429393⟩,
  ⟨4186099,4429283⟩,
  ⟨4185984,4429174⟩,
  ⟨4185868,4429065⟩,
  ⟨4185753,4428955⟩,
  ⟨4185638,4428846⟩,
  ⟨4185523,4428736⟩,
  ⟨4185408,4428627⟩,
  ⟨4185293,4428518⟩,
  ⟨4185178,4428408⟩,
  ⟨4185063,4428299⟩,
  ⟨4184948,4428190⟩,
  ⟨4184833,4428080⟩,
  ⟨4184718,4427971⟩,
  ⟨4184603,4427862⟩,
  ⟨4184488,4427753⟩,
  ⟨4184373,4427644⟩,
  ⟨4184258,4427535⟩,
  ⟨4184143,4427425⟩,
  ⟨4184028,4427316⟩,
  ⟨4183913,4427207⟩,
  ⟨4183799,4427098⟩,
  ⟨4183684,4426989⟩,
  ⟨4183569,4426880⟩,
  ⟨4183454,4426771⟩,
  ⟨4183340,4426662⟩,
  ⟨4183225,4426554⟩,
  ⟨4183111,4426445⟩,
  ⟨4182996,4426336⟩,
  ⟨4182881,4426227⟩
]

theorem screenB541500Block03936_03968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03936 screenB541500Boundary03968 screenB541500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3936 screenB541500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03968_04000 : List CellEndpoint := [
  ⟨4182767,4426118⟩,
  ⟨4182652,4426009⟩,
  ⟨4182538,4425901⟩,
  ⟨4182423,4425792⟩,
  ⟨4182309,4425683⟩,
  ⟨4182195,4425575⟩,
  ⟨4182080,4425466⟩,
  ⟨4181966,4425357⟩,
  ⟨4181852,4425249⟩,
  ⟨4181737,4425140⟩,
  ⟨4181623,4425032⟩,
  ⟨4181509,4424923⟩,
  ⟨4181395,4424815⟩,
  ⟨4181280,4424706⟩,
  ⟨4181166,4424598⟩,
  ⟨4181052,4424489⟩,
  ⟨4180938,4424381⟩,
  ⟨4180824,4424272⟩,
  ⟨4180710,4424164⟩,
  ⟨4180596,4424056⟩,
  ⟨4180482,4423948⟩,
  ⟨4180368,4423839⟩,
  ⟨4180254,4423731⟩,
  ⟨4180140,4423623⟩,
  ⟨4180026,4423515⟩,
  ⟨4179912,4423406⟩,
  ⟨4179798,4423298⟩,
  ⟨4179684,4423190⟩,
  ⟨4179570,4423082⟩,
  ⟨4179457,4422974⟩,
  ⟨4179343,4422866⟩,
  ⟨4179229,4422758⟩
]

theorem screenB541500Block03968_04000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03968 screenB541500Boundary04000 screenB541500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3968 screenB541500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04000_04032 : List CellEndpoint := [
  ⟨4179115,4422650⟩,
  ⟨4179002,4422542⟩,
  ⟨4178888,4422434⟩,
  ⟨4178774,4422326⟩,
  ⟨4178661,4422218⟩,
  ⟨4178547,4422110⟩,
  ⟨4178434,4422002⟩,
  ⟨4178320,4421895⟩,
  ⟨4178207,4421787⟩,
  ⟨4178093,4421679⟩,
  ⟨4177980,4421571⟩,
  ⟨4177866,4421463⟩,
  ⟨4177753,4421356⟩,
  ⟨4177640,4421248⟩,
  ⟨4177526,4421140⟩,
  ⟨4177413,4421033⟩,
  ⟨4177300,4420925⟩,
  ⟨4177186,4420818⟩,
  ⟨4177073,4420710⟩,
  ⟨4176960,4420602⟩,
  ⟨4176847,4420495⟩,
  ⟨4176733,4420387⟩,
  ⟨4176620,4420280⟩,
  ⟨4176507,4420173⟩,
  ⟨4176394,4420065⟩,
  ⟨4176281,4419958⟩,
  ⟨4176168,4419850⟩,
  ⟨4176055,4419743⟩,
  ⟨4175942,4419636⟩,
  ⟨4175829,4419528⟩,
  ⟨4175716,4419421⟩,
  ⟨4175603,4419314⟩
]

theorem screenB541500Block04000_04032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04000 screenB541500Boundary04032 screenB541500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4000 screenB541500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04032_04064 : List CellEndpoint := [
  ⟨4175490,4419207⟩,
  ⟨4175377,4419099⟩,
  ⟨4175264,4418992⟩,
  ⟨4175152,4418885⟩,
  ⟨4175039,4418778⟩,
  ⟨4174926,4418671⟩,
  ⟨4174813,4418564⟩,
  ⟨4174701,4418457⟩,
  ⟨4174588,4418350⟩,
  ⟨4174475,4418243⟩,
  ⟨4174363,4418136⟩,
  ⟨4174250,4418029⟩,
  ⟨4174137,4417922⟩,
  ⟨4174025,4417815⟩,
  ⟨4173912,4417708⟩,
  ⟨4173800,4417601⟩,
  ⟨4173687,4417494⟩,
  ⟨4173575,4417388⟩,
  ⟨4173462,4417281⟩,
  ⟨4173350,4417174⟩,
  ⟨4173238,4417067⟩,
  ⟨4173125,4416961⟩,
  ⟨4173013,4416854⟩,
  ⟨4172901,4416747⟩,
  ⟨4172788,4416641⟩,
  ⟨4172676,4416534⟩,
  ⟨4172564,4416427⟩,
  ⟨4172452,4416321⟩,
  ⟨4172339,4416214⟩,
  ⟨4172227,4416108⟩,
  ⟨4172115,4416001⟩,
  ⟨4172003,4415895⟩
]

theorem screenB541500Block04032_04064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04032 screenB541500Boundary04064 screenB541500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4032 screenB541500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04064_04096 : List CellEndpoint := [
  ⟨4171891,4415788⟩,
  ⟨4171779,4415682⟩,
  ⟨4171667,4415575⟩,
  ⟨4171555,4415469⟩,
  ⟨4171443,4415363⟩,
  ⟨4171331,4415256⟩,
  ⟨4171219,4415150⟩,
  ⟨4171107,4415044⟩,
  ⟨4170995,4414937⟩,
  ⟨4170883,4414831⟩,
  ⟨4170771,4414725⟩,
  ⟨4170659,4414619⟩,
  ⟨4170548,4414513⟩,
  ⟨4170436,4414407⟩,
  ⟨4170324,4414300⟩,
  ⟨4170212,4414194⟩,
  ⟨4170101,4414088⟩,
  ⟨4169989,4413982⟩,
  ⟨4169877,4413876⟩,
  ⟨4169766,4413770⟩,
  ⟨4169654,4413664⟩,
  ⟨4169543,4413558⟩,
  ⟨4169431,4413452⟩,
  ⟨4169319,4413346⟩,
  ⟨4169208,4413240⟩,
  ⟨4169096,4413135⟩,
  ⟨4168985,4413029⟩,
  ⟨4168874,4412923⟩,
  ⟨4168762,4412817⟩,
  ⟨4168651,4412711⟩,
  ⟨4168539,4412606⟩,
  ⟨4168428,4412500⟩
]

theorem screenB541500Block04064_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04064 screenB541500Boundary04096 screenB541500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4064 screenB541500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03072_03136 : List CellEndpoint := screenB541500Rows03072_03104++screenB541500Rows03104_03136
theorem screenB541500Block03072_03136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary03136 screenB541500Rows03072_03136 :=
  screenB541500Block03072_03104.append screenB541500Block03104_03136

def screenB541500Rows03136_03200 : List CellEndpoint := screenB541500Rows03136_03168++screenB541500Rows03168_03200
theorem screenB541500Block03136_03200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03136 screenB541500Boundary03200 screenB541500Rows03136_03200 :=
  screenB541500Block03136_03168.append screenB541500Block03168_03200

def screenB541500Rows03072_03200 : List CellEndpoint := screenB541500Rows03072_03136++screenB541500Rows03136_03200
theorem screenB541500Block03072_03200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary03200 screenB541500Rows03072_03200 :=
  screenB541500Block03072_03136.append screenB541500Block03136_03200

def screenB541500Rows03200_03264 : List CellEndpoint := screenB541500Rows03200_03232++screenB541500Rows03232_03264
theorem screenB541500Block03200_03264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03200 screenB541500Boundary03264 screenB541500Rows03200_03264 :=
  screenB541500Block03200_03232.append screenB541500Block03232_03264

def screenB541500Rows03264_03328 : List CellEndpoint := screenB541500Rows03264_03296++screenB541500Rows03296_03328
theorem screenB541500Block03264_03328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03264 screenB541500Boundary03328 screenB541500Rows03264_03328 :=
  screenB541500Block03264_03296.append screenB541500Block03296_03328

def screenB541500Rows03200_03328 : List CellEndpoint := screenB541500Rows03200_03264++screenB541500Rows03264_03328
theorem screenB541500Block03200_03328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03200 screenB541500Boundary03328 screenB541500Rows03200_03328 :=
  screenB541500Block03200_03264.append screenB541500Block03264_03328

def screenB541500Rows03072_03328 : List CellEndpoint := screenB541500Rows03072_03200++screenB541500Rows03200_03328
theorem screenB541500Block03072_03328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary03328 screenB541500Rows03072_03328 :=
  screenB541500Block03072_03200.append screenB541500Block03200_03328

def screenB541500Rows03328_03392 : List CellEndpoint := screenB541500Rows03328_03360++screenB541500Rows03360_03392
theorem screenB541500Block03328_03392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03328 screenB541500Boundary03392 screenB541500Rows03328_03392 :=
  screenB541500Block03328_03360.append screenB541500Block03360_03392

def screenB541500Rows03392_03456 : List CellEndpoint := screenB541500Rows03392_03424++screenB541500Rows03424_03456
theorem screenB541500Block03392_03456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03392 screenB541500Boundary03456 screenB541500Rows03392_03456 :=
  screenB541500Block03392_03424.append screenB541500Block03424_03456

def screenB541500Rows03328_03456 : List CellEndpoint := screenB541500Rows03328_03392++screenB541500Rows03392_03456
theorem screenB541500Block03328_03456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03328 screenB541500Boundary03456 screenB541500Rows03328_03456 :=
  screenB541500Block03328_03392.append screenB541500Block03392_03456

def screenB541500Rows03456_03520 : List CellEndpoint := screenB541500Rows03456_03488++screenB541500Rows03488_03520
theorem screenB541500Block03456_03520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03456 screenB541500Boundary03520 screenB541500Rows03456_03520 :=
  screenB541500Block03456_03488.append screenB541500Block03488_03520

def screenB541500Rows03520_03584 : List CellEndpoint := screenB541500Rows03520_03552++screenB541500Rows03552_03584
theorem screenB541500Block03520_03584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03520 screenB541500Boundary03584 screenB541500Rows03520_03584 :=
  screenB541500Block03520_03552.append screenB541500Block03552_03584

def screenB541500Rows03456_03584 : List CellEndpoint := screenB541500Rows03456_03520++screenB541500Rows03520_03584
theorem screenB541500Block03456_03584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03456 screenB541500Boundary03584 screenB541500Rows03456_03584 :=
  screenB541500Block03456_03520.append screenB541500Block03520_03584

def screenB541500Rows03328_03584 : List CellEndpoint := screenB541500Rows03328_03456++screenB541500Rows03456_03584
theorem screenB541500Block03328_03584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03328 screenB541500Boundary03584 screenB541500Rows03328_03584 :=
  screenB541500Block03328_03456.append screenB541500Block03456_03584

def screenB541500Rows03072_03584 : List CellEndpoint := screenB541500Rows03072_03328++screenB541500Rows03328_03584
theorem screenB541500Block03072_03584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary03584 screenB541500Rows03072_03584 :=
  screenB541500Block03072_03328.append screenB541500Block03328_03584

def screenB541500Rows03584_03648 : List CellEndpoint := screenB541500Rows03584_03616++screenB541500Rows03616_03648
theorem screenB541500Block03584_03648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03584 screenB541500Boundary03648 screenB541500Rows03584_03648 :=
  screenB541500Block03584_03616.append screenB541500Block03616_03648

def screenB541500Rows03648_03712 : List CellEndpoint := screenB541500Rows03648_03680++screenB541500Rows03680_03712
theorem screenB541500Block03648_03712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03648 screenB541500Boundary03712 screenB541500Rows03648_03712 :=
  screenB541500Block03648_03680.append screenB541500Block03680_03712

def screenB541500Rows03584_03712 : List CellEndpoint := screenB541500Rows03584_03648++screenB541500Rows03648_03712
theorem screenB541500Block03584_03712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03584 screenB541500Boundary03712 screenB541500Rows03584_03712 :=
  screenB541500Block03584_03648.append screenB541500Block03648_03712

def screenB541500Rows03712_03776 : List CellEndpoint := screenB541500Rows03712_03744++screenB541500Rows03744_03776
theorem screenB541500Block03712_03776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03712 screenB541500Boundary03776 screenB541500Rows03712_03776 :=
  screenB541500Block03712_03744.append screenB541500Block03744_03776

def screenB541500Rows03776_03840 : List CellEndpoint := screenB541500Rows03776_03808++screenB541500Rows03808_03840
theorem screenB541500Block03776_03840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03776 screenB541500Boundary03840 screenB541500Rows03776_03840 :=
  screenB541500Block03776_03808.append screenB541500Block03808_03840

def screenB541500Rows03712_03840 : List CellEndpoint := screenB541500Rows03712_03776++screenB541500Rows03776_03840
theorem screenB541500Block03712_03840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03712 screenB541500Boundary03840 screenB541500Rows03712_03840 :=
  screenB541500Block03712_03776.append screenB541500Block03776_03840

def screenB541500Rows03584_03840 : List CellEndpoint := screenB541500Rows03584_03712++screenB541500Rows03712_03840
theorem screenB541500Block03584_03840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03584 screenB541500Boundary03840 screenB541500Rows03584_03840 :=
  screenB541500Block03584_03712.append screenB541500Block03712_03840

def screenB541500Rows03840_03904 : List CellEndpoint := screenB541500Rows03840_03872++screenB541500Rows03872_03904
theorem screenB541500Block03840_03904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03840 screenB541500Boundary03904 screenB541500Rows03840_03904 :=
  screenB541500Block03840_03872.append screenB541500Block03872_03904

def screenB541500Rows03904_03968 : List CellEndpoint := screenB541500Rows03904_03936++screenB541500Rows03936_03968
theorem screenB541500Block03904_03968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03904 screenB541500Boundary03968 screenB541500Rows03904_03968 :=
  screenB541500Block03904_03936.append screenB541500Block03936_03968

def screenB541500Rows03840_03968 : List CellEndpoint := screenB541500Rows03840_03904++screenB541500Rows03904_03968
theorem screenB541500Block03840_03968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03840 screenB541500Boundary03968 screenB541500Rows03840_03968 :=
  screenB541500Block03840_03904.append screenB541500Block03904_03968

def screenB541500Rows03968_04032 : List CellEndpoint := screenB541500Rows03968_04000++screenB541500Rows04000_04032
theorem screenB541500Block03968_04032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03968 screenB541500Boundary04032 screenB541500Rows03968_04032 :=
  screenB541500Block03968_04000.append screenB541500Block04000_04032

def screenB541500Rows04032_04096 : List CellEndpoint := screenB541500Rows04032_04064++screenB541500Rows04064_04096
theorem screenB541500Block04032_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04032 screenB541500Boundary04096 screenB541500Rows04032_04096 :=
  screenB541500Block04032_04064.append screenB541500Block04064_04096

def screenB541500Rows03968_04096 : List CellEndpoint := screenB541500Rows03968_04032++screenB541500Rows04032_04096
theorem screenB541500Block03968_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03968 screenB541500Boundary04096 screenB541500Rows03968_04096 :=
  screenB541500Block03968_04032.append screenB541500Block04032_04096

def screenB541500Rows03840_04096 : List CellEndpoint := screenB541500Rows03840_03968++screenB541500Rows03968_04096
theorem screenB541500Block03840_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03840 screenB541500Boundary04096 screenB541500Rows03840_04096 :=
  screenB541500Block03840_03968.append screenB541500Block03968_04096

def screenB541500Rows03584_04096 : List CellEndpoint := screenB541500Rows03584_03840++screenB541500Rows03840_04096
theorem screenB541500Block03584_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03584 screenB541500Boundary04096 screenB541500Rows03584_04096 :=
  screenB541500Block03584_03840.append screenB541500Block03840_04096

def screenB541500Rows03072_04096 : List CellEndpoint := screenB541500Rows03072_03584++screenB541500Rows03584_04096
theorem screenB541500Block03072_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03072 screenB541500Boundary04096 screenB541500Rows03072_04096 :=
  screenB541500Block03072_03584.append screenB541500Block03584_04096

end V8.RealModel.ScreenGrid
