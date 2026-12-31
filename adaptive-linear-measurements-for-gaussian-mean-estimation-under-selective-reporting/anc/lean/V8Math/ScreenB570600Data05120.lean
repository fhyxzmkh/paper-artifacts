import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows05120_05152 : List CellEndpoint := [
  ⟨4077723,4326451⟩,
  ⟨4077632,4326365⟩,
  ⟨4077541,4326279⟩,
  ⟨4077450,4326193⟩,
  ⟨4077360,4326107⟩,
  ⟨4077269,4326021⟩,
  ⟨4077178,4325935⟩,
  ⟨4077087,4325849⟩,
  ⟨4076997,4325763⟩,
  ⟨4076906,4325677⟩,
  ⟨4076815,4325591⟩,
  ⟨4076725,4325505⟩,
  ⟨4076634,4325419⟩,
  ⟨4076543,4325333⟩,
  ⟨4076453,4325248⟩,
  ⟨4076362,4325162⟩,
  ⟨4076271,4325076⟩,
  ⟨4076181,4324990⟩,
  ⟨4076090,4324904⟩,
  ⟨4076000,4324818⟩,
  ⟨4075909,4324733⟩,
  ⟨4075819,4324647⟩,
  ⟨4075728,4324561⟩,
  ⟨4075638,4324475⟩,
  ⟨4075547,4324390⟩,
  ⟨4075457,4324304⟩,
  ⟨4075366,4324218⟩,
  ⟨4075276,4324132⟩,
  ⟨4075185,4324047⟩,
  ⟨4075095,4323961⟩,
  ⟨4075005,4323876⟩,
  ⟨4074914,4323790⟩
]

theorem screenB570600Block05120_05152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary05152 screenB570600Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5120 screenB570600Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05152_05184 : List CellEndpoint := [
  ⟨4074824,4323704⟩,
  ⟨4074734,4323619⟩,
  ⟨4074643,4323533⟩,
  ⟨4074553,4323448⟩,
  ⟨4074463,4323362⟩,
  ⟨4074373,4323276⟩,
  ⟨4074282,4323191⟩,
  ⟨4074192,4323105⟩,
  ⟨4074102,4323020⟩,
  ⟨4074012,4322935⟩,
  ⟨4073921,4322849⟩,
  ⟨4073831,4322764⟩,
  ⟨4073741,4322678⟩,
  ⟨4073651,4322593⟩,
  ⟨4073561,4322507⟩,
  ⟨4073471,4322422⟩,
  ⟨4073381,4322337⟩,
  ⟨4073291,4322251⟩,
  ⟨4073200,4322166⟩,
  ⟨4073110,4322081⟩,
  ⟨4073020,4321995⟩,
  ⟨4072930,4321910⟩,
  ⟨4072840,4321825⟩,
  ⟨4072750,4321739⟩,
  ⟨4072660,4321654⟩,
  ⟨4072570,4321569⟩,
  ⟨4072481,4321484⟩,
  ⟨4072391,4321399⟩,
  ⟨4072301,4321313⟩,
  ⟨4072211,4321228⟩,
  ⟨4072121,4321143⟩,
  ⟨4072031,4321058⟩
]

theorem screenB570600Block05152_05184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05152 screenB570600Boundary05184 screenB570600Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5152 screenB570600Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05184_05216 : List CellEndpoint := [
  ⟨4071941,4320973⟩,
  ⟨4071851,4320888⟩,
  ⟨4071762,4320803⟩,
  ⟨4071672,4320718⟩,
  ⟨4071582,4320632⟩,
  ⟨4071492,4320547⟩,
  ⟨4071403,4320462⟩,
  ⟨4071313,4320377⟩,
  ⟨4071223,4320292⟩,
  ⟨4071133,4320207⟩,
  ⟨4071044,4320122⟩,
  ⟨4070954,4320037⟩,
  ⟨4070864,4319952⟩,
  ⟨4070775,4319868⟩,
  ⟨4070685,4319783⟩,
  ⟨4070595,4319698⟩,
  ⟨4070506,4319613⟩,
  ⟨4070416,4319528⟩,
  ⟨4070327,4319443⟩,
  ⟨4070237,4319358⟩,
  ⟨4070148,4319273⟩,
  ⟨4070058,4319189⟩,
  ⟨4069969,4319104⟩,
  ⟨4069879,4319019⟩,
  ⟨4069790,4318934⟩,
  ⟨4069700,4318849⟩,
  ⟨4069611,4318765⟩,
  ⟨4069521,4318680⟩,
  ⟨4069432,4318595⟩,
  ⟨4069342,4318511⟩,
  ⟨4069253,4318426⟩,
  ⟨4069164,4318341⟩
]

theorem screenB570600Block05184_05216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05184 screenB570600Boundary05216 screenB570600Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5184 screenB570600Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05216_05248 : List CellEndpoint := [
  ⟨4069074,4318257⟩,
  ⟨4068985,4318172⟩,
  ⟨4068896,4318087⟩,
  ⟨4068806,4318003⟩,
  ⟨4068717,4317918⟩,
  ⟨4068628,4317834⟩,
  ⟨4068539,4317749⟩,
  ⟨4068449,4317664⟩,
  ⟨4068360,4317580⟩,
  ⟨4068271,4317495⟩,
  ⟨4068182,4317411⟩,
  ⟨4068092,4317326⟩,
  ⟨4068003,4317242⟩,
  ⟨4067914,4317157⟩,
  ⟨4067825,4317073⟩,
  ⟨4067736,4316989⟩,
  ⟨4067647,4316904⟩,
  ⟨4067558,4316820⟩,
  ⟨4067469,4316735⟩,
  ⟨4067380,4316651⟩,
  ⟨4067290,4316567⟩,
  ⟨4067201,4316482⟩,
  ⟨4067112,4316398⟩,
  ⟨4067023,4316314⟩,
  ⟨4066934,4316229⟩,
  ⟨4066845,4316145⟩,
  ⟨4066757,4316061⟩,
  ⟨4066668,4315976⟩,
  ⟨4066579,4315892⟩,
  ⟨4066490,4315808⟩,
  ⟨4066401,4315724⟩,
  ⟨4066312,4315640⟩
]

theorem screenB570600Block05216_05248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05216 screenB570600Boundary05248 screenB570600Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5216 screenB570600Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05248_05280 : List CellEndpoint := [
  ⟨4066223,4315555⟩,
  ⟨4066134,4315471⟩,
  ⟨4066045,4315387⟩,
  ⟨4065957,4315303⟩,
  ⟨4065868,4315219⟩,
  ⟨4065779,4315135⟩,
  ⟨4065690,4315051⟩,
  ⟨4065601,4314966⟩,
  ⟨4065513,4314882⟩,
  ⟨4065424,4314798⟩,
  ⟨4065335,4314714⟩,
  ⟨4065247,4314630⟩,
  ⟨4065158,4314546⟩,
  ⟨4065069,4314462⟩,
  ⟨4064981,4314378⟩,
  ⟨4064892,4314294⟩,
  ⟨4064803,4314210⟩,
  ⟨4064715,4314126⟩,
  ⟨4064626,4314043⟩,
  ⟨4064538,4313959⟩,
  ⟨4064449,4313875⟩,
  ⟨4064360,4313791⟩,
  ⟨4064272,4313707⟩,
  ⟨4064183,4313623⟩,
  ⟨4064095,4313539⟩,
  ⟨4064006,4313455⟩,
  ⟨4063918,4313372⟩,
  ⟨4063829,4313288⟩,
  ⟨4063741,4313204⟩,
  ⟨4063653,4313120⟩,
  ⟨4063564,4313037⟩,
  ⟨4063476,4312953⟩
]

theorem screenB570600Block05248_05280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05248 screenB570600Boundary05280 screenB570600Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5248 screenB570600Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05280_05312 : List CellEndpoint := [
  ⟨4063387,4312869⟩,
  ⟨4063299,4312785⟩,
  ⟨4063211,4312702⟩,
  ⟨4063122,4312618⟩,
  ⟨4063034,4312534⟩,
  ⟨4062946,4312451⟩,
  ⟨4062857,4312367⟩,
  ⟨4062769,4312283⟩,
  ⟨4062681,4312200⟩,
  ⟨4062593,4312116⟩,
  ⟨4062504,4312033⟩,
  ⟨4062416,4311949⟩,
  ⟨4062328,4311866⟩,
  ⟨4062240,4311782⟩,
  ⟨4062152,4311698⟩,
  ⟨4062063,4311615⟩,
  ⟨4061975,4311531⟩,
  ⟨4061887,4311448⟩,
  ⟨4061799,4311365⟩,
  ⟨4061711,4311281⟩,
  ⟨4061623,4311198⟩,
  ⟨4061535,4311114⟩,
  ⟨4061447,4311031⟩,
  ⟨4061359,4310947⟩,
  ⟨4061271,4310864⟩,
  ⟨4061183,4310781⟩,
  ⟨4061095,4310697⟩,
  ⟨4061007,4310614⟩,
  ⟨4060919,4310531⟩,
  ⟨4060831,4310447⟩,
  ⟨4060743,4310364⟩,
  ⟨4060655,4310281⟩
]

theorem screenB570600Block05280_05312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05280 screenB570600Boundary05312 screenB570600Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5280 screenB570600Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05312_05344 : List CellEndpoint := [
  ⟨4060567,4310198⟩,
  ⟨4060479,4310114⟩,
  ⟨4060391,4310031⟩,
  ⟨4060303,4309948⟩,
  ⟨4060216,4309865⟩,
  ⟨4060128,4309781⟩,
  ⟨4060040,4309698⟩,
  ⟨4059952,4309615⟩,
  ⟨4059864,4309532⟩,
  ⟨4059777,4309449⟩,
  ⟨4059689,4309366⟩,
  ⟨4059601,4309283⟩,
  ⟨4059513,4309199⟩,
  ⟨4059426,4309116⟩,
  ⟨4059338,4309033⟩,
  ⟨4059250,4308950⟩,
  ⟨4059163,4308867⟩,
  ⟨4059075,4308784⟩,
  ⟨4058987,4308701⟩,
  ⟨4058900,4308618⟩,
  ⟨4058812,4308535⟩,
  ⟨4058724,4308452⟩,
  ⟨4058637,4308369⟩,
  ⟨4058549,4308286⟩,
  ⟨4058462,4308203⟩,
  ⟨4058374,4308121⟩,
  ⟨4058287,4308038⟩,
  ⟨4058199,4307955⟩,
  ⟨4058112,4307872⟩,
  ⟨4058024,4307789⟩,
  ⟨4057937,4307706⟩,
  ⟨4057849,4307623⟩
]

theorem screenB570600Block05312_05344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05312 screenB570600Boundary05344 screenB570600Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5312 screenB570600Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05344_05376 : List CellEndpoint := [
  ⟨4057762,4307541⟩,
  ⟨4057674,4307458⟩,
  ⟨4057587,4307375⟩,
  ⟨4057500,4307292⟩,
  ⟨4057412,4307209⟩,
  ⟨4057325,4307127⟩,
  ⟨4057237,4307044⟩,
  ⟨4057150,4306961⟩,
  ⟨4057063,4306879⟩,
  ⟨4056976,4306796⟩,
  ⟨4056888,4306713⟩,
  ⟨4056801,4306630⟩,
  ⟨4056714,4306548⟩,
  ⟨4056626,4306465⟩,
  ⟨4056539,4306383⟩,
  ⟨4056452,4306300⟩,
  ⟨4056365,4306217⟩,
  ⟨4056278,4306135⟩,
  ⟨4056190,4306052⟩,
  ⟨4056103,4305970⟩,
  ⟨4056016,4305887⟩,
  ⟨4055929,4305805⟩,
  ⟨4055842,4305722⟩,
  ⟨4055755,4305640⟩,
  ⟨4055668,4305557⟩,
  ⟨4055581,4305475⟩,
  ⟨4055494,4305392⟩,
  ⟨4055407,4305310⟩,
  ⟨4055320,4305227⟩,
  ⟨4055233,4305145⟩,
  ⟨4055146,4305063⟩,
  ⟨4055059,4304980⟩
]

theorem screenB570600Block05344_05376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05344 screenB570600Boundary05376 screenB570600Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5344 screenB570600Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05376_05408 : List CellEndpoint := [
  ⟨4054972,4304898⟩,
  ⟨4054885,4304816⟩,
  ⟨4054798,4304733⟩,
  ⟨4054711,4304651⟩,
  ⟨4054624,4304569⟩,
  ⟨4054537,4304486⟩,
  ⟨4054450,4304404⟩,
  ⟨4054363,4304322⟩,
  ⟨4054276,4304239⟩,
  ⟨4054189,4304157⟩,
  ⟨4054103,4304075⟩,
  ⟨4054016,4303993⟩,
  ⟨4053929,4303911⟩,
  ⟨4053842,4303828⟩,
  ⟨4053755,4303746⟩,
  ⟨4053669,4303664⟩,
  ⟨4053582,4303582⟩,
  ⟨4053495,4303500⟩,
  ⟨4053409,4303418⟩,
  ⟨4053322,4303336⟩,
  ⟨4053235,4303253⟩,
  ⟨4053149,4303171⟩,
  ⟨4053062,4303089⟩,
  ⟨4052975,4303007⟩,
  ⟨4052889,4302925⟩,
  ⟨4052802,4302843⟩,
  ⟨4052715,4302761⟩,
  ⟨4052629,4302679⟩,
  ⟨4052542,4302597⟩,
  ⟨4052456,4302515⟩,
  ⟨4052369,4302433⟩,
  ⟨4052283,4302351⟩
]

theorem screenB570600Block05376_05408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05376 screenB570600Boundary05408 screenB570600Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5376 screenB570600Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05408_05440 : List CellEndpoint := [
  ⟨4052196,4302269⟩,
  ⟨4052110,4302188⟩,
  ⟨4052023,4302106⟩,
  ⟨4051937,4302024⟩,
  ⟨4051850,4301942⟩,
  ⟨4051764,4301860⟩,
  ⟨4051677,4301778⟩,
  ⟨4051591,4301696⟩,
  ⟨4051505,4301615⟩,
  ⟨4051418,4301533⟩,
  ⟨4051332,4301451⟩,
  ⟨4051245,4301369⟩,
  ⟨4051159,4301287⟩,
  ⟨4051073,4301206⟩,
  ⟨4050986,4301124⟩,
  ⟨4050900,4301042⟩,
  ⟨4050814,4300961⟩,
  ⟨4050728,4300879⟩,
  ⟨4050641,4300797⟩,
  ⟨4050555,4300715⟩,
  ⟨4050469,4300634⟩,
  ⟨4050383,4300552⟩,
  ⟨4050296,4300471⟩,
  ⟨4050210,4300389⟩,
  ⟨4050124,4300307⟩,
  ⟨4050038,4300226⟩,
  ⟨4049952,4300144⟩,
  ⟨4049866,4300063⟩,
  ⟨4049780,4299981⟩,
  ⟨4049693,4299900⟩,
  ⟨4049607,4299818⟩,
  ⟨4049521,4299737⟩
]

theorem screenB570600Block05408_05440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05408 screenB570600Boundary05440 screenB570600Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5408 screenB570600Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05440_05472 : List CellEndpoint := [
  ⟨4049435,4299655⟩,
  ⟨4049349,4299574⟩,
  ⟨4049263,4299492⟩,
  ⟨4049177,4299411⟩,
  ⟨4049091,4299329⟩,
  ⟨4049005,4299248⟩,
  ⟨4048919,4299166⟩,
  ⟨4048833,4299085⟩,
  ⟨4048747,4299004⟩,
  ⟨4048661,4298922⟩,
  ⟨4048575,4298841⟩,
  ⟨4048490,4298760⟩,
  ⟨4048404,4298678⟩,
  ⟨4048318,4298597⟩,
  ⟨4048232,4298516⟩,
  ⟨4048146,4298434⟩,
  ⟨4048060,4298353⟩,
  ⟨4047974,4298272⟩,
  ⟨4047889,4298191⟩,
  ⟨4047803,4298109⟩,
  ⟨4047717,4298028⟩,
  ⟨4047631,4297947⟩,
  ⟨4047546,4297866⟩,
  ⟨4047460,4297785⟩,
  ⟨4047374,4297703⟩,
  ⟨4047288,4297622⟩,
  ⟨4047203,4297541⟩,
  ⟨4047117,4297460⟩,
  ⟨4047031,4297379⟩,
  ⟨4046946,4297298⟩,
  ⟨4046860,4297217⟩,
  ⟨4046775,4297136⟩
]

theorem screenB570600Block05440_05472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05440 screenB570600Boundary05472 screenB570600Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5440 screenB570600Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05472_05504 : List CellEndpoint := [
  ⟨4046689,4297055⟩,
  ⟨4046603,4296974⟩,
  ⟨4046518,4296893⟩,
  ⟨4046432,4296811⟩,
  ⟨4046347,4296730⟩,
  ⟨4046261,4296649⟩,
  ⟨4046176,4296569⟩,
  ⟨4046090,4296488⟩,
  ⟨4046005,4296407⟩,
  ⟨4045919,4296326⟩,
  ⟨4045834,4296245⟩,
  ⟨4045748,4296164⟩,
  ⟨4045663,4296083⟩,
  ⟨4045577,4296002⟩,
  ⟨4045492,4295921⟩,
  ⟨4045406,4295840⟩,
  ⟨4045321,4295759⟩,
  ⟨4045236,4295679⟩,
  ⟨4045150,4295598⟩,
  ⟨4045065,4295517⟩,
  ⟨4044980,4295436⟩,
  ⟨4044894,4295355⟩,
  ⟨4044809,4295275⟩,
  ⟨4044724,4295194⟩,
  ⟨4044639,4295113⟩,
  ⟨4044553,4295033⟩,
  ⟨4044468,4294952⟩,
  ⟨4044383,4294871⟩,
  ⟨4044298,4294790⟩,
  ⟨4044212,4294710⟩,
  ⟨4044127,4294629⟩,
  ⟨4044042,4294548⟩
]

theorem screenB570600Block05472_05504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05472 screenB570600Boundary05504 screenB570600Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5472 screenB570600Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05504_05536 : List CellEndpoint := [
  ⟨4043957,4294468⟩,
  ⟨4043872,4294387⟩,
  ⟨4043787,4294307⟩,
  ⟨4043701,4294226⟩,
  ⟨4043616,4294145⟩,
  ⟨4043531,4294065⟩,
  ⟨4043446,4293984⟩,
  ⟨4043361,4293904⟩,
  ⟨4043276,4293823⟩,
  ⟨4043191,4293743⟩,
  ⟨4043106,4293662⟩,
  ⟨4043021,4293582⟩,
  ⟨4042936,4293501⟩,
  ⟨4042851,4293421⟩,
  ⟨4042766,4293340⟩,
  ⟨4042681,4293260⟩,
  ⟨4042596,4293180⟩,
  ⟨4042511,4293099⟩,
  ⟨4042426,4293019⟩,
  ⟨4042341,4292938⟩,
  ⟨4042257,4292858⟩,
  ⟨4042172,4292778⟩,
  ⟨4042087,4292697⟩,
  ⟨4042002,4292617⟩,
  ⟨4041917,4292537⟩,
  ⟨4041832,4292456⟩,
  ⟨4041748,4292376⟩,
  ⟨4041663,4292296⟩,
  ⟨4041578,4292216⟩,
  ⟨4041493,4292135⟩,
  ⟨4041408,4292055⟩,
  ⟨4041324,4291975⟩
]

theorem screenB570600Block05504_05536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05504 screenB570600Boundary05536 screenB570600Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5504 screenB570600Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05536_05568 : List CellEndpoint := [
  ⟨4041239,4291895⟩,
  ⟨4041154,4291814⟩,
  ⟨4041070,4291734⟩,
  ⟨4040985,4291654⟩,
  ⟨4040900,4291574⟩,
  ⟨4040816,4291494⟩,
  ⟨4040731,4291414⟩,
  ⟨4040646,4291334⟩,
  ⟨4040562,4291253⟩,
  ⟨4040477,4291173⟩,
  ⟨4040392,4291093⟩,
  ⟨4040308,4291013⟩,
  ⟨4040223,4290933⟩,
  ⟨4040139,4290853⟩,
  ⟨4040054,4290773⟩,
  ⟨4039970,4290693⟩,
  ⟨4039885,4290613⟩,
  ⟨4039801,4290533⟩,
  ⟨4039716,4290453⟩,
  ⟨4039632,4290373⟩,
  ⟨4039547,4290293⟩,
  ⟨4039463,4290213⟩,
  ⟨4039378,4290133⟩,
  ⟨4039294,4290054⟩,
  ⟨4039210,4289974⟩,
  ⟨4039125,4289894⟩,
  ⟨4039041,4289814⟩,
  ⟨4038957,4289734⟩,
  ⟨4038872,4289654⟩,
  ⟨4038788,4289574⟩,
  ⟨4038704,4289495⟩,
  ⟨4038619,4289415⟩
]

theorem screenB570600Block05536_05568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05536 screenB570600Boundary05568 screenB570600Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5536 screenB570600Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05568_05600 : List CellEndpoint := [
  ⟨4038535,4289335⟩,
  ⟨4038451,4289255⟩,
  ⟨4038366,4289175⟩,
  ⟨4038282,4289096⟩,
  ⟨4038198,4289016⟩,
  ⟨4038114,4288936⟩,
  ⟨4038030,4288856⟩,
  ⟨4037945,4288777⟩,
  ⟨4037861,4288697⟩,
  ⟨4037777,4288617⟩,
  ⟨4037693,4288538⟩,
  ⟨4037609,4288458⟩,
  ⟨4037525,4288378⟩,
  ⟨4037440,4288299⟩,
  ⟨4037356,4288219⟩,
  ⟨4037272,4288140⟩,
  ⟨4037188,4288060⟩,
  ⟨4037104,4287980⟩,
  ⟨4037020,4287901⟩,
  ⟨4036936,4287821⟩,
  ⟨4036852,4287742⟩,
  ⟨4036768,4287662⟩,
  ⟨4036684,4287583⟩,
  ⟨4036600,4287503⟩,
  ⟨4036516,4287424⟩,
  ⟨4036432,4287344⟩,
  ⟨4036348,4287265⟩,
  ⟨4036264,4287186⟩,
  ⟨4036180,4287106⟩,
  ⟨4036097,4287027⟩,
  ⟨4036013,4286947⟩,
  ⟨4035929,4286868⟩
]

theorem screenB570600Block05568_05600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05568 screenB570600Boundary05600 screenB570600Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5568 screenB570600Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05600_05632 : List CellEndpoint := [
  ⟨4035845,4286788⟩,
  ⟨4035761,4286709⟩,
  ⟨4035677,4286630⟩,
  ⟨4035593,4286550⟩,
  ⟨4035510,4286471⟩,
  ⟨4035426,4286392⟩,
  ⟨4035342,4286313⟩,
  ⟨4035258,4286233⟩,
  ⟨4035175,4286154⟩,
  ⟨4035091,4286075⟩,
  ⟨4035007,4285995⟩,
  ⟨4034923,4285916⟩,
  ⟨4034840,4285837⟩,
  ⟨4034756,4285758⟩,
  ⟨4034672,4285679⟩,
  ⟨4034589,4285599⟩,
  ⟨4034505,4285520⟩,
  ⟨4034421,4285441⟩,
  ⟨4034338,4285362⟩,
  ⟨4034254,4285283⟩,
  ⟨4034171,4285204⟩,
  ⟨4034087,4285125⟩,
  ⟨4034003,4285045⟩,
  ⟨4033920,4284966⟩,
  ⟨4033836,4284887⟩,
  ⟨4033753,4284808⟩,
  ⟨4033669,4284729⟩,
  ⟨4033586,4284650⟩,
  ⟨4033502,4284571⟩,
  ⟨4033419,4284492⟩,
  ⟨4033335,4284413⟩,
  ⟨4033252,4284334⟩
]

theorem screenB570600Block05600_05632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05600 screenB570600Boundary05632 screenB570600Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5600 screenB570600Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05632_05664 : List CellEndpoint := [
  ⟨4033168,4284255⟩,
  ⟨4033085,4284176⟩,
  ⟨4033002,4284097⟩,
  ⟨4032918,4284018⟩,
  ⟨4032835,4283939⟩,
  ⟨4032752,4283861⟩,
  ⟨4032668,4283782⟩,
  ⟨4032585,4283703⟩,
  ⟨4032501,4283624⟩,
  ⟨4032418,4283545⟩,
  ⟨4032335,4283466⟩,
  ⟨4032252,4283387⟩,
  ⟨4032168,4283309⟩,
  ⟨4032085,4283230⟩,
  ⟨4032002,4283151⟩,
  ⟨4031919,4283072⟩,
  ⟨4031835,4282993⟩,
  ⟨4031752,4282915⟩,
  ⟨4031669,4282836⟩,
  ⟨4031586,4282757⟩,
  ⟨4031503,4282678⟩,
  ⟨4031419,4282600⟩,
  ⟨4031336,4282521⟩,
  ⟨4031253,4282442⟩,
  ⟨4031170,4282364⟩,
  ⟨4031087,4282285⟩,
  ⟨4031004,4282206⟩,
  ⟨4030921,4282128⟩,
  ⟨4030838,4282049⟩,
  ⟨4030755,4281971⟩,
  ⟨4030672,4281892⟩,
  ⟨4030589,4281813⟩
]

theorem screenB570600Block05632_05664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05632 screenB570600Boundary05664 screenB570600Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5632 screenB570600Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05664_05696 : List CellEndpoint := [
  ⟨4030506,4281735⟩,
  ⟨4030423,4281656⟩,
  ⟨4030340,4281578⟩,
  ⟨4030257,4281499⟩,
  ⟨4030174,4281421⟩,
  ⟨4030091,4281342⟩,
  ⟨4030008,4281264⟩,
  ⟨4029925,4281185⟩,
  ⟨4029842,4281107⟩,
  ⟨4029759,4281028⟩,
  ⟨4029676,4280950⟩,
  ⟨4029593,4280872⟩,
  ⟨4029510,4280793⟩,
  ⟨4029428,4280715⟩,
  ⟨4029345,4280636⟩,
  ⟨4029262,4280558⟩,
  ⟨4029179,4280480⟩,
  ⟨4029096,4280401⟩,
  ⟨4029014,4280323⟩,
  ⟨4028931,4280245⟩,
  ⟨4028848,4280166⟩,
  ⟨4028765,4280088⟩,
  ⟨4028683,4280010⟩,
  ⟨4028600,4279931⟩,
  ⟨4028517,4279853⟩,
  ⟨4028434,4279775⟩,
  ⟨4028352,4279697⟩,
  ⟨4028269,4279618⟩,
  ⟨4028186,4279540⟩,
  ⟨4028104,4279462⟩,
  ⟨4028021,4279384⟩,
  ⟨4027939,4279306⟩
]

theorem screenB570600Block05664_05696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05664 screenB570600Boundary05696 screenB570600Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5664 screenB570600Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05696_05728 : List CellEndpoint := [
  ⟨4027856,4279227⟩,
  ⟨4027773,4279149⟩,
  ⟨4027691,4279071⟩,
  ⟨4027608,4278993⟩,
  ⟨4027526,4278915⟩,
  ⟨4027443,4278837⟩,
  ⟨4027361,4278759⟩,
  ⟨4027278,4278681⟩,
  ⟨4027196,4278603⟩,
  ⟨4027113,4278525⟩,
  ⟨4027031,4278446⟩,
  ⟨4026948,4278368⟩,
  ⟨4026866,4278290⟩,
  ⟨4026783,4278212⟩,
  ⟨4026701,4278134⟩,
  ⟨4026619,4278056⟩,
  ⟨4026536,4277978⟩,
  ⟨4026454,4277901⟩,
  ⟨4026371,4277823⟩,
  ⟨4026289,4277745⟩,
  ⟨4026207,4277667⟩,
  ⟨4026124,4277589⟩,
  ⟨4026042,4277511⟩,
  ⟨4025960,4277433⟩,
  ⟨4025878,4277355⟩,
  ⟨4025795,4277277⟩,
  ⟨4025713,4277200⟩,
  ⟨4025631,4277122⟩,
  ⟨4025549,4277044⟩,
  ⟨4025466,4276966⟩,
  ⟨4025384,4276888⟩,
  ⟨4025302,4276810⟩
]

theorem screenB570600Block05696_05728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05696 screenB570600Boundary05728 screenB570600Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5696 screenB570600Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05728_05760 : List CellEndpoint := [
  ⟨4025220,4276733⟩,
  ⟨4025138,4276655⟩,
  ⟨4025055,4276577⟩,
  ⟨4024973,4276499⟩,
  ⟨4024891,4276422⟩,
  ⟨4024809,4276344⟩,
  ⟨4024727,4276266⟩,
  ⟨4024645,4276189⟩,
  ⟨4024563,4276111⟩,
  ⟨4024481,4276033⟩,
  ⟨4024399,4275956⟩,
  ⟨4024317,4275878⟩,
  ⟨4024235,4275800⟩,
  ⟨4024152,4275723⟩,
  ⟨4024070,4275645⟩,
  ⟨4023988,4275568⟩,
  ⟨4023906,4275490⟩,
  ⟨4023825,4275413⟩,
  ⟨4023743,4275335⟩,
  ⟨4023661,4275257⟩,
  ⟨4023579,4275180⟩,
  ⟨4023497,4275102⟩,
  ⟨4023415,4275025⟩,
  ⟨4023333,4274947⟩,
  ⟨4023251,4274870⟩,
  ⟨4023169,4274792⟩,
  ⟨4023087,4274715⟩,
  ⟨4023006,4274638⟩,
  ⟨4022924,4274560⟩,
  ⟨4022842,4274483⟩,
  ⟨4022760,4274405⟩,
  ⟨4022678,4274328⟩
]

theorem screenB570600Block05728_05760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05728 screenB570600Boundary05760 screenB570600Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5728 screenB570600Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05760_05792 : List CellEndpoint := [
  ⟨4022597,4274251⟩,
  ⟨4022515,4274173⟩,
  ⟨4022433,4274096⟩,
  ⟨4022351,4274018⟩,
  ⟨4022270,4273941⟩,
  ⟨4022188,4273864⟩,
  ⟨4022106,4273787⟩,
  ⟨4022024,4273709⟩,
  ⟨4021943,4273632⟩,
  ⟨4021861,4273555⟩,
  ⟨4021779,4273477⟩,
  ⟨4021698,4273400⟩,
  ⟨4021616,4273323⟩,
  ⟨4021535,4273246⟩,
  ⟨4021453,4273169⟩,
  ⟨4021371,4273091⟩,
  ⟨4021290,4273014⟩,
  ⟨4021208,4272937⟩,
  ⟨4021127,4272860⟩,
  ⟨4021045,4272783⟩,
  ⟨4020964,4272706⟩,
  ⟨4020882,4272628⟩,
  ⟨4020801,4272551⟩,
  ⟨4020719,4272474⟩,
  ⟨4020638,4272397⟩,
  ⟨4020556,4272320⟩,
  ⟨4020475,4272243⟩,
  ⟨4020393,4272166⟩,
  ⟨4020312,4272089⟩,
  ⟨4020230,4272012⟩,
  ⟨4020149,4271935⟩,
  ⟨4020068,4271858⟩
]

theorem screenB570600Block05760_05792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05760 screenB570600Boundary05792 screenB570600Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5760 screenB570600Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05792_05824 : List CellEndpoint := [
  ⟨4019986,4271781⟩,
  ⟨4019905,4271704⟩,
  ⟨4019824,4271627⟩,
  ⟨4019742,4271550⟩,
  ⟨4019661,4271473⟩,
  ⟨4019580,4271396⟩,
  ⟨4019498,4271319⟩,
  ⟨4019417,4271242⟩,
  ⟨4019336,4271165⟩,
  ⟨4019254,4271088⟩,
  ⟨4019173,4271012⟩,
  ⟨4019092,4270935⟩,
  ⟨4019011,4270858⟩,
  ⟨4018929,4270781⟩,
  ⟨4018848,4270704⟩,
  ⟨4018767,4270627⟩,
  ⟨4018686,4270551⟩,
  ⟨4018605,4270474⟩,
  ⟨4018524,4270397⟩,
  ⟨4018442,4270320⟩,
  ⟨4018361,4270244⟩,
  ⟨4018280,4270167⟩,
  ⟨4018199,4270090⟩,
  ⟨4018118,4270013⟩,
  ⟨4018037,4269937⟩,
  ⟨4017956,4269860⟩,
  ⟨4017875,4269783⟩,
  ⟨4017794,4269707⟩,
  ⟨4017713,4269630⟩,
  ⟨4017632,4269553⟩,
  ⟨4017551,4269477⟩,
  ⟨4017470,4269400⟩
]

theorem screenB570600Block05792_05824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05792 screenB570600Boundary05824 screenB570600Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5792 screenB570600Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05824_05856 : List CellEndpoint := [
  ⟨4017389,4269323⟩,
  ⟨4017308,4269247⟩,
  ⟨4017227,4269170⟩,
  ⟨4017146,4269094⟩,
  ⟨4017065,4269017⟩,
  ⟨4016984,4268941⟩,
  ⟨4016903,4268864⟩,
  ⟨4016822,4268788⟩,
  ⟨4016741,4268711⟩,
  ⟨4016661,4268635⟩,
  ⟨4016580,4268558⟩,
  ⟨4016499,4268482⟩,
  ⟨4016418,4268405⟩,
  ⟨4016337,4268329⟩,
  ⟨4016256,4268252⟩,
  ⟨4016176,4268176⟩,
  ⟨4016095,4268099⟩,
  ⟨4016014,4268023⟩,
  ⟨4015933,4267947⟩,
  ⟨4015853,4267870⟩,
  ⟨4015772,4267794⟩,
  ⟨4015691,4267717⟩,
  ⟨4015610,4267641⟩,
  ⟨4015530,4267565⟩,
  ⟨4015449,4267488⟩,
  ⟨4015368,4267412⟩,
  ⟨4015288,4267336⟩,
  ⟨4015207,4267260⟩,
  ⟨4015126,4267183⟩,
  ⟨4015046,4267107⟩,
  ⟨4014965,4267031⟩,
  ⟨4014885,4266954⟩
]

theorem screenB570600Block05824_05856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05824 screenB570600Boundary05856 screenB570600Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5824 screenB570600Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05856_05888 : List CellEndpoint := [
  ⟨4014804,4266878⟩,
  ⟨4014723,4266802⟩,
  ⟨4014643,4266726⟩,
  ⟨4014562,4266650⟩,
  ⟨4014482,4266573⟩,
  ⟨4014401,4266497⟩,
  ⟨4014321,4266421⟩,
  ⟨4014240,4266345⟩,
  ⟨4014160,4266269⟩,
  ⟨4014079,4266193⟩,
  ⟨4013999,4266117⟩,
  ⟨4013918,4266041⟩,
  ⟨4013838,4265964⟩,
  ⟨4013757,4265888⟩,
  ⟨4013677,4265812⟩,
  ⟨4013597,4265736⟩,
  ⟨4013516,4265660⟩,
  ⟨4013436,4265584⟩,
  ⟨4013356,4265508⟩,
  ⟨4013275,4265432⟩,
  ⟨4013195,4265356⟩,
  ⟨4013115,4265280⟩,
  ⟨4013034,4265204⟩,
  ⟨4012954,4265128⟩,
  ⟨4012874,4265052⟩,
  ⟨4012793,4264976⟩,
  ⟨4012713,4264900⟩,
  ⟨4012633,4264825⟩,
  ⟨4012553,4264749⟩,
  ⟨4012472,4264673⟩,
  ⟨4012392,4264597⟩,
  ⟨4012312,4264521⟩
]

theorem screenB570600Block05856_05888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05856 screenB570600Boundary05888 screenB570600Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5856 screenB570600Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05888_05920 : List CellEndpoint := [
  ⟨4012232,4264445⟩,
  ⟨4012152,4264369⟩,
  ⟨4012071,4264293⟩,
  ⟨4011991,4264218⟩,
  ⟨4011911,4264142⟩,
  ⟨4011831,4264066⟩,
  ⟨4011751,4263990⟩,
  ⟨4011671,4263914⟩,
  ⟨4011591,4263839⟩,
  ⟨4011511,4263763⟩,
  ⟨4011430,4263687⟩,
  ⟨4011350,4263611⟩,
  ⟨4011270,4263536⟩,
  ⟨4011190,4263460⟩,
  ⟨4011110,4263384⟩,
  ⟨4011030,4263309⟩,
  ⟨4010950,4263233⟩,
  ⟨4010870,4263157⟩,
  ⟨4010790,4263082⟩,
  ⟨4010710,4263006⟩,
  ⟨4010630,4262930⟩,
  ⟨4010550,4262855⟩,
  ⟨4010470,4262779⟩,
  ⟨4010391,4262704⟩,
  ⟨4010311,4262628⟩,
  ⟨4010231,4262553⟩,
  ⟨4010151,4262477⟩,
  ⟨4010071,4262401⟩,
  ⟨4009991,4262326⟩,
  ⟨4009911,4262250⟩,
  ⟨4009831,4262175⟩,
  ⟨4009752,4262099⟩
]

theorem screenB570600Block05888_05920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05888 screenB570600Boundary05920 screenB570600Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5888 screenB570600Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05920_05952 : List CellEndpoint := [
  ⟨4009672,4262024⟩,
  ⟨4009592,4261948⟩,
  ⟨4009512,4261873⟩,
  ⟨4009432,4261798⟩,
  ⟨4009353,4261722⟩,
  ⟨4009273,4261647⟩,
  ⟨4009193,4261571⟩,
  ⟨4009114,4261496⟩,
  ⟨4009034,4261420⟩,
  ⟨4008954,4261345⟩,
  ⟨4008874,4261270⟩,
  ⟨4008795,4261194⟩,
  ⟨4008715,4261119⟩,
  ⟨4008635,4261044⟩,
  ⟨4008556,4260968⟩,
  ⟨4008476,4260893⟩,
  ⟨4008397,4260818⟩,
  ⟨4008317,4260742⟩,
  ⟨4008237,4260667⟩,
  ⟨4008158,4260592⟩,
  ⟨4008078,4260517⟩,
  ⟨4007999,4260441⟩,
  ⟨4007919,4260366⟩,
  ⟨4007840,4260291⟩,
  ⟨4007760,4260216⟩,
  ⟨4007681,4260141⟩,
  ⟨4007601,4260065⟩,
  ⟨4007522,4259990⟩,
  ⟨4007442,4259915⟩,
  ⟨4007363,4259840⟩,
  ⟨4007283,4259765⟩,
  ⟨4007204,4259690⟩
]

theorem screenB570600Block05920_05952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05920 screenB570600Boundary05952 screenB570600Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5920 screenB570600Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05952_05984 : List CellEndpoint := [
  ⟨4007124,4259614⟩,
  ⟨4007045,4259539⟩,
  ⟨4006965,4259464⟩,
  ⟨4006886,4259389⟩,
  ⟨4006807,4259314⟩,
  ⟨4006727,4259239⟩,
  ⟨4006648,4259164⟩,
  ⟨4006569,4259089⟩,
  ⟨4006489,4259014⟩,
  ⟨4006410,4258939⟩,
  ⟨4006331,4258864⟩,
  ⟨4006251,4258789⟩,
  ⟨4006172,4258714⟩,
  ⟨4006093,4258639⟩,
  ⟨4006014,4258564⟩,
  ⟨4005934,4258489⟩,
  ⟨4005855,4258414⟩,
  ⟨4005776,4258339⟩,
  ⟨4005697,4258264⟩,
  ⟨4005617,4258189⟩,
  ⟨4005538,4258115⟩,
  ⟨4005459,4258040⟩,
  ⟨4005380,4257965⟩,
  ⟨4005301,4257890⟩,
  ⟨4005222,4257815⟩,
  ⟨4005142,4257740⟩,
  ⟨4005063,4257665⟩,
  ⟨4004984,4257591⟩,
  ⟨4004905,4257516⟩,
  ⟨4004826,4257441⟩,
  ⟨4004747,4257366⟩,
  ⟨4004668,4257292⟩
]

theorem screenB570600Block05952_05984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05952 screenB570600Boundary05984 screenB570600Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5952 screenB570600Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05984_06016 : List CellEndpoint := [
  ⟨4004589,4257217⟩,
  ⟨4004510,4257142⟩,
  ⟨4004431,4257067⟩,
  ⟨4004352,4256993⟩,
  ⟨4004273,4256918⟩,
  ⟨4004194,4256843⟩,
  ⟨4004115,4256768⟩,
  ⟨4004036,4256694⟩,
  ⟨4003957,4256619⟩,
  ⟨4003878,4256544⟩,
  ⟨4003799,4256470⟩,
  ⟨4003720,4256395⟩,
  ⟨4003641,4256321⟩,
  ⟨4003562,4256246⟩,
  ⟨4003483,4256171⟩,
  ⟨4003404,4256097⟩,
  ⟨4003326,4256022⟩,
  ⟨4003247,4255948⟩,
  ⟨4003168,4255873⟩,
  ⟨4003089,4255799⟩,
  ⟨4003010,4255724⟩,
  ⟨4002931,4255650⟩,
  ⟨4002853,4255575⟩,
  ⟨4002774,4255501⟩,
  ⟨4002695,4255426⟩,
  ⟨4002616,4255352⟩,
  ⟨4002538,4255277⟩,
  ⟨4002459,4255203⟩,
  ⟨4002380,4255128⟩,
  ⟨4002301,4255054⟩,
  ⟨4002223,4254979⟩,
  ⟨4002144,4254905⟩
]

theorem screenB570600Block05984_06016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05984 screenB570600Boundary06016 screenB570600Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5984 screenB570600Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06016_06048 : List CellEndpoint := [
  ⟨4002065,4254831⟩,
  ⟨4001987,4254756⟩,
  ⟨4001908,4254682⟩,
  ⟨4001829,4254607⟩,
  ⟨4001751,4254533⟩,
  ⟨4001672,4254459⟩,
  ⟨4001594,4254384⟩,
  ⟨4001515,4254310⟩,
  ⟨4001436,4254236⟩,
  ⟨4001358,4254162⟩,
  ⟨4001279,4254087⟩,
  ⟨4001201,4254013⟩,
  ⟨4001122,4253939⟩,
  ⟨4001044,4253865⟩,
  ⟨4000965,4253790⟩,
  ⟨4000887,4253716⟩,
  ⟨4000808,4253642⟩,
  ⟨4000730,4253568⟩,
  ⟨4000651,4253493⟩,
  ⟨4000573,4253419⟩,
  ⟨4000494,4253345⟩,
  ⟨4000416,4253271⟩,
  ⟨4000337,4253197⟩,
  ⟨4000259,4253123⟩,
  ⟨4000181,4253049⟩,
  ⟨4000102,4252974⟩,
  ⟨4000024,4252900⟩,
  ⟨3999946,4252826⟩,
  ⟨3999867,4252752⟩,
  ⟨3999789,4252678⟩,
  ⟨3999710,4252604⟩,
  ⟨3999632,4252530⟩
]

theorem screenB570600Block06016_06048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06016 screenB570600Boundary06048 screenB570600Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6016 screenB570600Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06048_06080 : List CellEndpoint := [
  ⟨3999554,4252456⟩,
  ⟨3999476,4252382⟩,
  ⟨3999397,4252308⟩,
  ⟨3999319,4252234⟩,
  ⟨3999241,4252160⟩,
  ⟨3999163,4252086⟩,
  ⟨3999084,4252012⟩,
  ⟨3999006,4251938⟩,
  ⟨3998928,4251864⟩,
  ⟨3998850,4251790⟩,
  ⟨3998771,4251716⟩,
  ⟨3998693,4251642⟩,
  ⟨3998615,4251568⟩,
  ⟨3998537,4251494⟩,
  ⟨3998459,4251421⟩,
  ⟨3998381,4251347⟩,
  ⟨3998303,4251273⟩,
  ⟨3998224,4251199⟩,
  ⟨3998146,4251125⟩,
  ⟨3998068,4251051⟩,
  ⟨3997990,4250977⟩,
  ⟨3997912,4250904⟩,
  ⟨3997834,4250830⟩,
  ⟨3997756,4250756⟩,
  ⟨3997678,4250682⟩,
  ⟨3997600,4250609⟩,
  ⟨3997522,4250535⟩,
  ⟨3997444,4250461⟩,
  ⟨3997366,4250387⟩,
  ⟨3997288,4250314⟩,
  ⟨3997210,4250240⟩,
  ⟨3997132,4250166⟩
]

theorem screenB570600Block06048_06080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06048 screenB570600Boundary06080 screenB570600Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6048 screenB570600Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06080_06112 : List CellEndpoint := [
  ⟨3997054,4250093⟩,
  ⟨3996976,4250019⟩,
  ⟨3996898,4249945⟩,
  ⟨3996820,4249872⟩,
  ⟨3996742,4249798⟩,
  ⟨3996665,4249724⟩,
  ⟨3996587,4249651⟩,
  ⟨3996509,4249577⟩,
  ⟨3996431,4249503⟩,
  ⟨3996353,4249430⟩,
  ⟨3996275,4249356⟩,
  ⟨3996197,4249283⟩,
  ⟨3996120,4249209⟩,
  ⟨3996042,4249136⟩,
  ⟨3995964,4249062⟩,
  ⟨3995886,4248989⟩,
  ⟨3995809,4248915⟩,
  ⟨3995731,4248842⟩,
  ⟨3995653,4248768⟩,
  ⟨3995575,4248695⟩,
  ⟨3995498,4248621⟩,
  ⟨3995420,4248548⟩,
  ⟨3995342,4248474⟩,
  ⟨3995265,4248401⟩,
  ⟨3995187,4248327⟩,
  ⟨3995109,4248254⟩,
  ⟨3995032,4248181⟩,
  ⟨3994954,4248107⟩,
  ⟨3994876,4248034⟩,
  ⟨3994799,4247960⟩,
  ⟨3994721,4247887⟩,
  ⟨3994644,4247814⟩
]

theorem screenB570600Block06080_06112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06080 screenB570600Boundary06112 screenB570600Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6080 screenB570600Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06112_06144 : List CellEndpoint := [
  ⟨3994566,4247740⟩,
  ⟨3994488,4247667⟩,
  ⟨3994411,4247594⟩,
  ⟨3994333,4247520⟩,
  ⟨3994256,4247447⟩,
  ⟨3994178,4247374⟩,
  ⟨3994101,4247301⟩,
  ⟨3994023,4247227⟩,
  ⟨3993946,4247154⟩,
  ⟨3993868,4247081⟩,
  ⟨3993791,4247008⟩,
  ⟨3993713,4246934⟩,
  ⟨3993636,4246861⟩,
  ⟨3993558,4246788⟩,
  ⟨3993481,4246715⟩,
  ⟨3993404,4246642⟩,
  ⟨3993326,4246568⟩,
  ⟨3993249,4246495⟩,
  ⟨3993171,4246422⟩,
  ⟨3993094,4246349⟩,
  ⟨3993017,4246276⟩,
  ⟨3992939,4246203⟩,
  ⟨3992862,4246130⟩,
  ⟨3992785,4246057⟩,
  ⟨3992707,4245984⟩,
  ⟨3992630,4245910⟩,
  ⟨3992553,4245837⟩,
  ⟨3992476,4245764⟩,
  ⟨3992398,4245691⟩,
  ⟨3992321,4245618⟩,
  ⟨3992244,4245545⟩,
  ⟨3992167,4245472⟩
]

theorem screenB570600Block06112_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06112 screenB570600Boundary06144 screenB570600Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6112 screenB570600Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05120_05184 : List CellEndpoint := screenB570600Rows05120_05152++screenB570600Rows05152_05184
theorem screenB570600Block05120_05184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary05184 screenB570600Rows05120_05184 :=
  screenB570600Block05120_05152.append screenB570600Block05152_05184

def screenB570600Rows05184_05248 : List CellEndpoint := screenB570600Rows05184_05216++screenB570600Rows05216_05248
theorem screenB570600Block05184_05248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05184 screenB570600Boundary05248 screenB570600Rows05184_05248 :=
  screenB570600Block05184_05216.append screenB570600Block05216_05248

def screenB570600Rows05120_05248 : List CellEndpoint := screenB570600Rows05120_05184++screenB570600Rows05184_05248
theorem screenB570600Block05120_05248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary05248 screenB570600Rows05120_05248 :=
  screenB570600Block05120_05184.append screenB570600Block05184_05248

def screenB570600Rows05248_05312 : List CellEndpoint := screenB570600Rows05248_05280++screenB570600Rows05280_05312
theorem screenB570600Block05248_05312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05248 screenB570600Boundary05312 screenB570600Rows05248_05312 :=
  screenB570600Block05248_05280.append screenB570600Block05280_05312

def screenB570600Rows05312_05376 : List CellEndpoint := screenB570600Rows05312_05344++screenB570600Rows05344_05376
theorem screenB570600Block05312_05376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05312 screenB570600Boundary05376 screenB570600Rows05312_05376 :=
  screenB570600Block05312_05344.append screenB570600Block05344_05376

def screenB570600Rows05248_05376 : List CellEndpoint := screenB570600Rows05248_05312++screenB570600Rows05312_05376
theorem screenB570600Block05248_05376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05248 screenB570600Boundary05376 screenB570600Rows05248_05376 :=
  screenB570600Block05248_05312.append screenB570600Block05312_05376

def screenB570600Rows05120_05376 : List CellEndpoint := screenB570600Rows05120_05248++screenB570600Rows05248_05376
theorem screenB570600Block05120_05376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary05376 screenB570600Rows05120_05376 :=
  screenB570600Block05120_05248.append screenB570600Block05248_05376

def screenB570600Rows05376_05440 : List CellEndpoint := screenB570600Rows05376_05408++screenB570600Rows05408_05440
theorem screenB570600Block05376_05440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05376 screenB570600Boundary05440 screenB570600Rows05376_05440 :=
  screenB570600Block05376_05408.append screenB570600Block05408_05440

def screenB570600Rows05440_05504 : List CellEndpoint := screenB570600Rows05440_05472++screenB570600Rows05472_05504
theorem screenB570600Block05440_05504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05440 screenB570600Boundary05504 screenB570600Rows05440_05504 :=
  screenB570600Block05440_05472.append screenB570600Block05472_05504

def screenB570600Rows05376_05504 : List CellEndpoint := screenB570600Rows05376_05440++screenB570600Rows05440_05504
theorem screenB570600Block05376_05504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05376 screenB570600Boundary05504 screenB570600Rows05376_05504 :=
  screenB570600Block05376_05440.append screenB570600Block05440_05504

def screenB570600Rows05504_05568 : List CellEndpoint := screenB570600Rows05504_05536++screenB570600Rows05536_05568
theorem screenB570600Block05504_05568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05504 screenB570600Boundary05568 screenB570600Rows05504_05568 :=
  screenB570600Block05504_05536.append screenB570600Block05536_05568

def screenB570600Rows05568_05632 : List CellEndpoint := screenB570600Rows05568_05600++screenB570600Rows05600_05632
theorem screenB570600Block05568_05632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05568 screenB570600Boundary05632 screenB570600Rows05568_05632 :=
  screenB570600Block05568_05600.append screenB570600Block05600_05632

def screenB570600Rows05504_05632 : List CellEndpoint := screenB570600Rows05504_05568++screenB570600Rows05568_05632
theorem screenB570600Block05504_05632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05504 screenB570600Boundary05632 screenB570600Rows05504_05632 :=
  screenB570600Block05504_05568.append screenB570600Block05568_05632

def screenB570600Rows05376_05632 : List CellEndpoint := screenB570600Rows05376_05504++screenB570600Rows05504_05632
theorem screenB570600Block05376_05632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05376 screenB570600Boundary05632 screenB570600Rows05376_05632 :=
  screenB570600Block05376_05504.append screenB570600Block05504_05632

def screenB570600Rows05120_05632 : List CellEndpoint := screenB570600Rows05120_05376++screenB570600Rows05376_05632
theorem screenB570600Block05120_05632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary05632 screenB570600Rows05120_05632 :=
  screenB570600Block05120_05376.append screenB570600Block05376_05632

def screenB570600Rows05632_05696 : List CellEndpoint := screenB570600Rows05632_05664++screenB570600Rows05664_05696
theorem screenB570600Block05632_05696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05632 screenB570600Boundary05696 screenB570600Rows05632_05696 :=
  screenB570600Block05632_05664.append screenB570600Block05664_05696

def screenB570600Rows05696_05760 : List CellEndpoint := screenB570600Rows05696_05728++screenB570600Rows05728_05760
theorem screenB570600Block05696_05760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05696 screenB570600Boundary05760 screenB570600Rows05696_05760 :=
  screenB570600Block05696_05728.append screenB570600Block05728_05760

def screenB570600Rows05632_05760 : List CellEndpoint := screenB570600Rows05632_05696++screenB570600Rows05696_05760
theorem screenB570600Block05632_05760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05632 screenB570600Boundary05760 screenB570600Rows05632_05760 :=
  screenB570600Block05632_05696.append screenB570600Block05696_05760

def screenB570600Rows05760_05824 : List CellEndpoint := screenB570600Rows05760_05792++screenB570600Rows05792_05824
theorem screenB570600Block05760_05824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05760 screenB570600Boundary05824 screenB570600Rows05760_05824 :=
  screenB570600Block05760_05792.append screenB570600Block05792_05824

def screenB570600Rows05824_05888 : List CellEndpoint := screenB570600Rows05824_05856++screenB570600Rows05856_05888
theorem screenB570600Block05824_05888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05824 screenB570600Boundary05888 screenB570600Rows05824_05888 :=
  screenB570600Block05824_05856.append screenB570600Block05856_05888

def screenB570600Rows05760_05888 : List CellEndpoint := screenB570600Rows05760_05824++screenB570600Rows05824_05888
theorem screenB570600Block05760_05888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05760 screenB570600Boundary05888 screenB570600Rows05760_05888 :=
  screenB570600Block05760_05824.append screenB570600Block05824_05888

def screenB570600Rows05632_05888 : List CellEndpoint := screenB570600Rows05632_05760++screenB570600Rows05760_05888
theorem screenB570600Block05632_05888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05632 screenB570600Boundary05888 screenB570600Rows05632_05888 :=
  screenB570600Block05632_05760.append screenB570600Block05760_05888

def screenB570600Rows05888_05952 : List CellEndpoint := screenB570600Rows05888_05920++screenB570600Rows05920_05952
theorem screenB570600Block05888_05952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05888 screenB570600Boundary05952 screenB570600Rows05888_05952 :=
  screenB570600Block05888_05920.append screenB570600Block05920_05952

def screenB570600Rows05952_06016 : List CellEndpoint := screenB570600Rows05952_05984++screenB570600Rows05984_06016
theorem screenB570600Block05952_06016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05952 screenB570600Boundary06016 screenB570600Rows05952_06016 :=
  screenB570600Block05952_05984.append screenB570600Block05984_06016

def screenB570600Rows05888_06016 : List CellEndpoint := screenB570600Rows05888_05952++screenB570600Rows05952_06016
theorem screenB570600Block05888_06016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05888 screenB570600Boundary06016 screenB570600Rows05888_06016 :=
  screenB570600Block05888_05952.append screenB570600Block05952_06016

def screenB570600Rows06016_06080 : List CellEndpoint := screenB570600Rows06016_06048++screenB570600Rows06048_06080
theorem screenB570600Block06016_06080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06016 screenB570600Boundary06080 screenB570600Rows06016_06080 :=
  screenB570600Block06016_06048.append screenB570600Block06048_06080

def screenB570600Rows06080_06144 : List CellEndpoint := screenB570600Rows06080_06112++screenB570600Rows06112_06144
theorem screenB570600Block06080_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06080 screenB570600Boundary06144 screenB570600Rows06080_06144 :=
  screenB570600Block06080_06112.append screenB570600Block06112_06144

def screenB570600Rows06016_06144 : List CellEndpoint := screenB570600Rows06016_06080++screenB570600Rows06080_06144
theorem screenB570600Block06016_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06016 screenB570600Boundary06144 screenB570600Rows06016_06144 :=
  screenB570600Block06016_06080.append screenB570600Block06080_06144

def screenB570600Rows05888_06144 : List CellEndpoint := screenB570600Rows05888_06016++screenB570600Rows06016_06144
theorem screenB570600Block05888_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05888 screenB570600Boundary06144 screenB570600Rows05888_06144 :=
  screenB570600Block05888_06016.append screenB570600Block06016_06144

def screenB570600Rows05632_06144 : List CellEndpoint := screenB570600Rows05632_05888++screenB570600Rows05888_06144
theorem screenB570600Block05632_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05632 screenB570600Boundary06144 screenB570600Rows05632_06144 :=
  screenB570600Block05632_05888.append screenB570600Block05888_06144

def screenB570600Rows05120_06144 : List CellEndpoint := screenB570600Rows05120_05632++screenB570600Rows05632_06144
theorem screenB570600Block05120_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05120 screenB570600Boundary06144 screenB570600Rows05120_06144 :=
  screenB570600Block05120_05632.append screenB570600Block05632_06144

end V8.RealModel.ScreenGrid
