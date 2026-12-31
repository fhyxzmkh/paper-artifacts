import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows05120_05152 : List CellEndpoint := [
  ⟨4072685,4321679⟩,
  ⟨4072594,4321592⟩,
  ⟨4072503,4321506⟩,
  ⟨4072412,4321420⟩,
  ⟨4072322,4321334⟩,
  ⟨4072231,4321248⟩,
  ⟨4072140,4321162⟩,
  ⟨4072049,4321076⟩,
  ⟨4071958,4320990⟩,
  ⟨4071867,4320904⟩,
  ⟨4071777,4320818⟩,
  ⟨4071686,4320732⟩,
  ⟨4071595,4320646⟩,
  ⟨4071504,4320560⟩,
  ⟨4071413,4320474⟩,
  ⟨4071323,4320388⟩,
  ⟨4071232,4320302⟩,
  ⟨4071141,4320216⟩,
  ⟨4071051,4320130⟩,
  ⟨4070960,4320044⟩,
  ⟨4070869,4319958⟩,
  ⟨4070779,4319872⟩,
  ⟨4070688,4319787⟩,
  ⟨4070598,4319701⟩,
  ⟨4070507,4319615⟩,
  ⟨4070416,4319529⟩,
  ⟨4070326,4319443⟩,
  ⟨4070235,4319358⟩,
  ⟨4070145,4319272⟩,
  ⟨4070054,4319186⟩,
  ⟨4069964,4319100⟩,
  ⟨4069873,4319015⟩
]

theorem screenB558500Block05120_05152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary05152 screenB558500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5120 screenB558500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05152_05184 : List CellEndpoint := [
  ⟨4069783,4318929⟩,
  ⟨4069693,4318843⟩,
  ⟨4069602,4318758⟩,
  ⟨4069512,4318672⟩,
  ⟨4069421,4318586⟩,
  ⟨4069331,4318501⟩,
  ⟨4069241,4318415⟩,
  ⟨4069150,4318329⟩,
  ⟨4069060,4318244⟩,
  ⟨4068970,4318158⟩,
  ⟨4068879,4318073⟩,
  ⟨4068789,4317987⟩,
  ⟨4068699,4317902⟩,
  ⟨4068609,4317816⟩,
  ⟨4068518,4317731⟩,
  ⟨4068428,4317645⟩,
  ⟨4068338,4317560⟩,
  ⟨4068248,4317474⟩,
  ⟨4068158,4317389⟩,
  ⟨4068067,4317304⟩,
  ⟨4067977,4317218⟩,
  ⟨4067887,4317133⟩,
  ⟨4067797,4317047⟩,
  ⟨4067707,4316962⟩,
  ⟨4067617,4316877⟩,
  ⟨4067527,4316791⟩,
  ⟨4067437,4316706⟩,
  ⟨4067347,4316621⟩,
  ⟨4067257,4316536⟩,
  ⟨4067167,4316450⟩,
  ⟨4067077,4316365⟩,
  ⟨4066987,4316280⟩
]

theorem screenB558500Block05152_05184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05152 screenB558500Boundary05184 screenB558500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5152 screenB558500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05184_05216 : List CellEndpoint := [
  ⟨4066897,4316195⟩,
  ⟨4066807,4316109⟩,
  ⟨4066717,4316024⟩,
  ⟨4066627,4315939⟩,
  ⟨4066537,4315854⟩,
  ⟨4066447,4315769⟩,
  ⟨4066358,4315684⟩,
  ⟨4066268,4315599⟩,
  ⟨4066178,4315513⟩,
  ⟨4066088,4315428⟩,
  ⟨4065998,4315343⟩,
  ⟨4065909,4315258⟩,
  ⟨4065819,4315173⟩,
  ⟨4065729,4315088⟩,
  ⟨4065639,4315003⟩,
  ⟨4065550,4314918⟩,
  ⟨4065460,4314833⟩,
  ⟨4065370,4314748⟩,
  ⟨4065281,4314663⟩,
  ⟨4065191,4314578⟩,
  ⟨4065101,4314494⟩,
  ⟨4065012,4314409⟩,
  ⟨4064922,4314324⟩,
  ⟨4064832,4314239⟩,
  ⟨4064743,4314154⟩,
  ⟨4064653,4314069⟩,
  ⟨4064564,4313984⟩,
  ⟨4064474,4313900⟩,
  ⟨4064385,4313815⟩,
  ⟨4064295,4313730⟩,
  ⟨4064206,4313645⟩,
  ⟨4064116,4313560⟩
]

theorem screenB558500Block05184_05216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05184 screenB558500Boundary05216 screenB558500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5184 screenB558500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05216_05248 : List CellEndpoint := [
  ⟨4064027,4313476⟩,
  ⟨4063937,4313391⟩,
  ⟨4063848,4313306⟩,
  ⟨4063759,4313222⟩,
  ⟨4063669,4313137⟩,
  ⟨4063580,4313052⟩,
  ⟨4063490,4312968⟩,
  ⟨4063401,4312883⟩,
  ⟨4063312,4312798⟩,
  ⟨4063222,4312714⟩,
  ⟨4063133,4312629⟩,
  ⟨4063044,4312545⟩,
  ⟨4062955,4312460⟩,
  ⟨4062865,4312375⟩,
  ⟨4062776,4312291⟩,
  ⟨4062687,4312206⟩,
  ⟨4062598,4312122⟩,
  ⟨4062508,4312037⟩,
  ⟨4062419,4311953⟩,
  ⟨4062330,4311868⟩,
  ⟨4062241,4311784⟩,
  ⟨4062152,4311700⟩,
  ⟨4062063,4311615⟩,
  ⟨4061974,4311531⟩,
  ⟨4061884,4311446⟩,
  ⟨4061795,4311362⟩,
  ⟨4061706,4311278⟩,
  ⟨4061617,4311193⟩,
  ⟨4061528,4311109⟩,
  ⟨4061439,4311025⟩,
  ⟨4061350,4310940⟩,
  ⟨4061261,4310856⟩
]

theorem screenB558500Block05216_05248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05216 screenB558500Boundary05248 screenB558500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5216 screenB558500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05248_05280 : List CellEndpoint := [
  ⟨4061172,4310772⟩,
  ⟨4061083,4310687⟩,
  ⟨4060994,4310603⟩,
  ⟨4060906,4310519⟩,
  ⟨4060817,4310435⟩,
  ⟨4060728,4310351⟩,
  ⟨4060639,4310266⟩,
  ⟨4060550,4310182⟩,
  ⟨4060461,4310098⟩,
  ⟨4060372,4310014⟩,
  ⟨4060283,4309930⟩,
  ⟨4060195,4309846⟩,
  ⟨4060106,4309762⟩,
  ⟨4060017,4309678⟩,
  ⟨4059928,4309593⟩,
  ⟨4059840,4309509⟩,
  ⟨4059751,4309425⟩,
  ⟨4059662,4309341⟩,
  ⟨4059574,4309257⟩,
  ⟨4059485,4309173⟩,
  ⟨4059396,4309089⟩,
  ⟨4059308,4309005⟩,
  ⟨4059219,4308921⟩,
  ⟨4059130,4308838⟩,
  ⟨4059042,4308754⟩,
  ⟨4058953,4308670⟩,
  ⟨4058864,4308586⟩,
  ⟨4058776,4308502⟩,
  ⟨4058687,4308418⟩,
  ⟨4058599,4308334⟩,
  ⟨4058510,4308250⟩,
  ⟨4058422,4308167⟩
]

theorem screenB558500Block05248_05280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05248 screenB558500Boundary05280 screenB558500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5248 screenB558500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05280_05312 : List CellEndpoint := [
  ⟨4058333,4308083⟩,
  ⟨4058245,4307999⟩,
  ⟨4058156,4307915⟩,
  ⟨4058068,4307831⟩,
  ⟨4057980,4307748⟩,
  ⟨4057891,4307664⟩,
  ⟨4057803,4307580⟩,
  ⟨4057714,4307496⟩,
  ⟨4057626,4307413⟩,
  ⟨4057538,4307329⟩,
  ⟨4057449,4307245⟩,
  ⟨4057361,4307162⟩,
  ⟨4057273,4307078⟩,
  ⟨4057184,4306995⟩,
  ⟨4057096,4306911⟩,
  ⟨4057008,4306827⟩,
  ⟨4056920,4306744⟩,
  ⟨4056831,4306660⟩,
  ⟨4056743,4306577⟩,
  ⟨4056655,4306493⟩,
  ⟨4056567,4306410⟩,
  ⟨4056479,4306326⟩,
  ⟨4056390,4306243⟩,
  ⟨4056302,4306159⟩,
  ⟨4056214,4306076⟩,
  ⟨4056126,4305992⟩,
  ⟨4056038,4305909⟩,
  ⟨4055950,4305825⟩,
  ⟨4055862,4305742⟩,
  ⟨4055774,4305659⟩,
  ⟨4055686,4305575⟩,
  ⟨4055598,4305492⟩
]

theorem screenB558500Block05280_05312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05280 screenB558500Boundary05312 screenB558500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5280 screenB558500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05312_05344 : List CellEndpoint := [
  ⟨4055510,4305408⟩,
  ⟨4055422,4305325⟩,
  ⟨4055334,4305242⟩,
  ⟨4055246,4305158⟩,
  ⟨4055158,4305075⟩,
  ⟨4055070,4304992⟩,
  ⟨4054982,4304909⟩,
  ⟨4054894,4304825⟩,
  ⟨4054806,4304742⟩,
  ⟨4054718,4304659⟩,
  ⟨4054630,4304576⟩,
  ⟨4054543,4304493⟩,
  ⟨4054455,4304409⟩,
  ⟨4054367,4304326⟩,
  ⟨4054279,4304243⟩,
  ⟨4054191,4304160⟩,
  ⟨4054104,4304077⟩,
  ⟨4054016,4303994⟩,
  ⟨4053928,4303911⟩,
  ⟨4053840,4303828⟩,
  ⟨4053753,4303744⟩,
  ⟨4053665,4303661⟩,
  ⟨4053577,4303578⟩,
  ⟨4053490,4303495⟩,
  ⟨4053402,4303412⟩,
  ⟨4053314,4303329⟩,
  ⟨4053227,4303246⟩,
  ⟨4053139,4303163⟩,
  ⟨4053052,4303080⟩,
  ⟨4052964,4302997⟩,
  ⟨4052876,4302915⟩,
  ⟨4052789,4302832⟩
]

theorem screenB558500Block05312_05344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05312 screenB558500Boundary05344 screenB558500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5312 screenB558500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05344_05376 : List CellEndpoint := [
  ⟨4052701,4302749⟩,
  ⟨4052614,4302666⟩,
  ⟨4052526,4302583⟩,
  ⟨4052439,4302500⟩,
  ⟨4052351,4302417⟩,
  ⟨4052264,4302334⟩,
  ⟨4052176,4302252⟩,
  ⟨4052089,4302169⟩,
  ⟨4052002,4302086⟩,
  ⟨4051914,4302003⟩,
  ⟨4051827,4301921⟩,
  ⟨4051739,4301838⟩,
  ⟨4051652,4301755⟩,
  ⟨4051565,4301672⟩,
  ⟨4051477,4301590⟩,
  ⟨4051390,4301507⟩,
  ⟨4051303,4301424⟩,
  ⟨4051215,4301342⟩,
  ⟨4051128,4301259⟩,
  ⟨4051041,4301176⟩,
  ⟨4050954,4301094⟩,
  ⟨4050866,4301011⟩,
  ⟨4050779,4300929⟩,
  ⟨4050692,4300846⟩,
  ⟨4050605,4300763⟩,
  ⟨4050518,4300681⟩,
  ⟨4050430,4300598⟩,
  ⟨4050343,4300516⟩,
  ⟨4050256,4300433⟩,
  ⟨4050169,4300351⟩,
  ⟨4050082,4300268⟩,
  ⟨4049995,4300186⟩
]

theorem screenB558500Block05344_05376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05344 screenB558500Boundary05376 screenB558500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5344 screenB558500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05376_05408 : List CellEndpoint := [
  ⟨4049908,4300103⟩,
  ⟨4049821,4300021⟩,
  ⟨4049734,4299939⟩,
  ⟨4049647,4299856⟩,
  ⟨4049560,4299774⟩,
  ⟨4049473,4299691⟩,
  ⟨4049386,4299609⟩,
  ⟨4049299,4299527⟩,
  ⟨4049212,4299444⟩,
  ⟨4049125,4299362⟩,
  ⟨4049038,4299280⟩,
  ⟨4048951,4299197⟩,
  ⟨4048864,4299115⟩,
  ⟨4048777,4299033⟩,
  ⟨4048690,4298951⟩,
  ⟨4048603,4298868⟩,
  ⟨4048517,4298786⟩,
  ⟨4048430,4298704⟩,
  ⟨4048343,4298622⟩,
  ⟨4048256,4298539⟩,
  ⟨4048169,4298457⟩,
  ⟨4048083,4298375⟩,
  ⟨4047996,4298293⟩,
  ⟨4047909,4298211⟩,
  ⟨4047822,4298129⟩,
  ⟨4047736,4298047⟩,
  ⟨4047649,4297965⟩,
  ⟨4047562,4297882⟩,
  ⟨4047476,4297800⟩,
  ⟨4047389,4297718⟩,
  ⟨4047302,4297636⟩,
  ⟨4047216,4297554⟩
]

theorem screenB558500Block05376_05408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05376 screenB558500Boundary05408 screenB558500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5376 screenB558500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05408_05440 : List CellEndpoint := [
  ⟨4047129,4297472⟩,
  ⟨4047043,4297390⟩,
  ⟨4046956,4297308⟩,
  ⟨4046869,4297226⟩,
  ⟨4046783,4297144⟩,
  ⟨4046696,4297062⟩,
  ⟨4046610,4296981⟩,
  ⟨4046523,4296899⟩,
  ⟨4046437,4296817⟩,
  ⟨4046350,4296735⟩,
  ⟨4046264,4296653⟩,
  ⟨4046177,4296571⟩,
  ⟨4046091,4296489⟩,
  ⟨4046005,4296407⟩,
  ⟨4045918,4296326⟩,
  ⟨4045832,4296244⟩,
  ⟨4045745,4296162⟩,
  ⟨4045659,4296080⟩,
  ⟨4045573,4295998⟩,
  ⟨4045486,4295917⟩,
  ⟨4045400,4295835⟩,
  ⟨4045314,4295753⟩,
  ⟨4045227,4295672⟩,
  ⟨4045141,4295590⟩,
  ⟨4045055,4295508⟩,
  ⟨4044969,4295427⟩,
  ⟨4044882,4295345⟩,
  ⟨4044796,4295263⟩,
  ⟨4044710,4295182⟩,
  ⟨4044624,4295100⟩,
  ⟨4044537,4295018⟩,
  ⟨4044451,4294937⟩
]

theorem screenB558500Block05408_05440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05408 screenB558500Boundary05440 screenB558500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5408 screenB558500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05440_05472 : List CellEndpoint := [
  ⟨4044365,4294855⟩,
  ⟨4044279,4294774⟩,
  ⟨4044193,4294692⟩,
  ⟨4044107,4294611⟩,
  ⟨4044021,4294529⟩,
  ⟨4043935,4294448⟩,
  ⟨4043849,4294366⟩,
  ⟨4043762,4294285⟩,
  ⟨4043676,4294203⟩,
  ⟨4043590,4294122⟩,
  ⟨4043504,4294040⟩,
  ⟨4043418,4293959⟩,
  ⟨4043332,4293877⟩,
  ⟨4043246,4293796⟩,
  ⟨4043160,4293715⟩,
  ⟨4043075,4293633⟩,
  ⟨4042989,4293552⟩,
  ⟨4042903,4293471⟩,
  ⟨4042817,4293389⟩,
  ⟨4042731,4293308⟩,
  ⟨4042645,4293227⟩,
  ⟨4042559,4293145⟩,
  ⟨4042473,4293064⟩,
  ⟨4042387,4292983⟩,
  ⟨4042302,4292902⟩,
  ⟨4042216,4292820⟩,
  ⟨4042130,4292739⟩,
  ⟨4042044,4292658⟩,
  ⟨4041959,4292577⟩,
  ⟨4041873,4292496⟩,
  ⟨4041787,4292414⟩,
  ⟨4041701,4292333⟩
]

theorem screenB558500Block05440_05472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05440 screenB558500Boundary05472 screenB558500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5440 screenB558500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05472_05504 : List CellEndpoint := [
  ⟨4041616,4292252⟩,
  ⟨4041530,4292171⟩,
  ⟨4041444,4292090⟩,
  ⟨4041359,4292009⟩,
  ⟨4041273,4291928⟩,
  ⟨4041187,4291847⟩,
  ⟨4041102,4291766⟩,
  ⟨4041016,4291685⟩,
  ⟨4040930,4291603⟩,
  ⟨4040845,4291522⟩,
  ⟨4040759,4291441⟩,
  ⟨4040674,4291360⟩,
  ⟨4040588,4291279⟩,
  ⟨4040503,4291199⟩,
  ⟨4040417,4291118⟩,
  ⟨4040332,4291037⟩,
  ⟨4040246,4290956⟩,
  ⟨4040161,4290875⟩,
  ⟨4040075,4290794⟩,
  ⟨4039990,4290713⟩,
  ⟨4039904,4290632⟩,
  ⟨4039819,4290551⟩,
  ⟨4039734,4290470⟩,
  ⟨4039648,4290390⟩,
  ⟨4039563,4290309⟩,
  ⟨4039477,4290228⟩,
  ⟨4039392,4290147⟩,
  ⟨4039307,4290066⟩,
  ⟨4039221,4289986⟩,
  ⟨4039136,4289905⟩,
  ⟨4039051,4289824⟩,
  ⟨4038966,4289743⟩
]

theorem screenB558500Block05472_05504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05472 screenB558500Boundary05504 screenB558500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5472 screenB558500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05504_05536 : List CellEndpoint := [
  ⟨4038880,4289663⟩,
  ⟨4038795,4289582⟩,
  ⟨4038710,4289501⟩,
  ⟨4038625,4289421⟩,
  ⟨4038539,4289340⟩,
  ⟨4038454,4289259⟩,
  ⟨4038369,4289179⟩,
  ⟨4038284,4289098⟩,
  ⟨4038199,4289018⟩,
  ⟨4038114,4288937⟩,
  ⟨4038028,4288856⟩,
  ⟨4037943,4288776⟩,
  ⟨4037858,4288695⟩,
  ⟨4037773,4288615⟩,
  ⟨4037688,4288534⟩,
  ⟨4037603,4288454⟩,
  ⟨4037518,4288373⟩,
  ⟨4037433,4288293⟩,
  ⟨4037348,4288212⟩,
  ⟨4037263,4288132⟩,
  ⟨4037178,4288051⟩,
  ⟨4037093,4287971⟩,
  ⟨4037008,4287890⟩,
  ⟨4036923,4287810⟩,
  ⟨4036838,4287730⟩,
  ⟨4036753,4287649⟩,
  ⟨4036668,4287569⟩,
  ⟨4036584,4287489⟩,
  ⟨4036499,4287408⟩,
  ⟨4036414,4287328⟩,
  ⟨4036329,4287248⟩,
  ⟨4036244,4287167⟩
]

theorem screenB558500Block05504_05536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05504 screenB558500Boundary05536 screenB558500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5504 screenB558500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05536_05568 : List CellEndpoint := [
  ⟨4036159,4287087⟩,
  ⟨4036074,4287007⟩,
  ⟨4035990,4286926⟩,
  ⟨4035905,4286846⟩,
  ⟨4035820,4286766⟩,
  ⟨4035735,4286686⟩,
  ⟨4035651,4286605⟩,
  ⟨4035566,4286525⟩,
  ⟨4035481,4286445⟩,
  ⟨4035396,4286365⟩,
  ⟨4035312,4286285⟩,
  ⟨4035227,4286205⟩,
  ⟨4035142,4286124⟩,
  ⟨4035058,4286044⟩,
  ⟨4034973,4285964⟩,
  ⟨4034889,4285884⟩,
  ⟨4034804,4285804⟩,
  ⟨4034719,4285724⟩,
  ⟨4034635,4285644⟩,
  ⟨4034550,4285564⟩,
  ⟨4034466,4285484⟩,
  ⟨4034381,4285404⟩,
  ⟨4034297,4285324⟩,
  ⟨4034212,4285244⟩,
  ⟨4034128,4285164⟩,
  ⟨4034043,4285084⟩,
  ⟨4033959,4285004⟩,
  ⟨4033874,4284924⟩,
  ⟨4033790,4284844⟩,
  ⟨4033705,4284764⟩,
  ⟨4033621,4284684⟩,
  ⟨4033537,4284604⟩
]

theorem screenB558500Block05536_05568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05536 screenB558500Boundary05568 screenB558500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5536 screenB558500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05568_05600 : List CellEndpoint := [
  ⟨4033452,4284525⟩,
  ⟨4033368,4284445⟩,
  ⟨4033283,4284365⟩,
  ⟨4033199,4284285⟩,
  ⟨4033115,4284205⟩,
  ⟨4033030,4284125⟩,
  ⟨4032946,4284046⟩,
  ⟨4032862,4283966⟩,
  ⟨4032778,4283886⟩,
  ⟨4032693,4283806⟩,
  ⟨4032609,4283727⟩,
  ⟨4032525,4283647⟩,
  ⟨4032441,4283567⟩,
  ⟨4032356,4283487⟩,
  ⟨4032272,4283408⟩,
  ⟨4032188,4283328⟩,
  ⟨4032104,4283248⟩,
  ⟨4032020,4283169⟩,
  ⟨4031936,4283089⟩,
  ⟨4031851,4283009⟩,
  ⟨4031767,4282930⟩,
  ⟨4031683,4282850⟩,
  ⟨4031599,4282771⟩,
  ⟨4031515,4282691⟩,
  ⟨4031431,4282612⟩,
  ⟨4031347,4282532⟩,
  ⟨4031263,4282452⟩,
  ⟨4031179,4282373⟩,
  ⟨4031095,4282293⟩,
  ⟨4031011,4282214⟩,
  ⟨4030927,4282134⟩,
  ⟨4030843,4282055⟩
]

theorem screenB558500Block05568_05600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05568 screenB558500Boundary05600 screenB558500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5568 screenB558500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05600_05632 : List CellEndpoint := [
  ⟨4030759,4281976⟩,
  ⟨4030675,4281896⟩,
  ⟨4030591,4281817⟩,
  ⟨4030507,4281737⟩,
  ⟨4030423,4281658⟩,
  ⟨4030339,4281578⟩,
  ⟨4030255,4281499⟩,
  ⟨4030172,4281420⟩,
  ⟨4030088,4281340⟩,
  ⟨4030004,4281261⟩,
  ⟨4029920,4281182⟩,
  ⟨4029836,4281102⟩,
  ⟨4029752,4281023⟩,
  ⟨4029669,4280944⟩,
  ⟨4029585,4280864⟩,
  ⟨4029501,4280785⟩,
  ⟨4029417,4280706⟩,
  ⟨4029334,4280627⟩,
  ⟨4029250,4280547⟩,
  ⟨4029166,4280468⟩,
  ⟨4029083,4280389⟩,
  ⟨4028999,4280310⟩,
  ⟨4028915,4280231⟩,
  ⟨4028832,4280152⟩,
  ⟨4028748,4280072⟩,
  ⟨4028664,4279993⟩,
  ⟨4028581,4279914⟩,
  ⟨4028497,4279835⟩,
  ⟨4028414,4279756⟩,
  ⟨4028330,4279677⟩,
  ⟨4028246,4279598⟩,
  ⟨4028163,4279519⟩
]

theorem screenB558500Block05600_05632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05600 screenB558500Boundary05632 screenB558500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5600 screenB558500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05632_05664 : List CellEndpoint := [
  ⟨4028079,4279440⟩,
  ⟨4027996,4279361⟩,
  ⟨4027912,4279282⟩,
  ⟨4027829,4279203⟩,
  ⟨4027745,4279124⟩,
  ⟨4027662,4279045⟩,
  ⟨4027578,4278966⟩,
  ⟨4027495,4278887⟩,
  ⟨4027412,4278808⟩,
  ⟨4027328,4278729⟩,
  ⟨4027245,4278650⟩,
  ⟨4027161,4278571⟩,
  ⟨4027078,4278492⟩,
  ⟨4026995,4278413⟩,
  ⟨4026911,4278334⟩,
  ⟨4026828,4278255⟩,
  ⟨4026745,4278177⟩,
  ⟨4026661,4278098⟩,
  ⟨4026578,4278019⟩,
  ⟨4026495,4277940⟩,
  ⟨4026411,4277861⟩,
  ⟨4026328,4277783⟩,
  ⟨4026245,4277704⟩,
  ⟨4026162,4277625⟩,
  ⟨4026079,4277546⟩,
  ⟨4025995,4277468⟩,
  ⟨4025912,4277389⟩,
  ⟨4025829,4277310⟩,
  ⟨4025746,4277231⟩,
  ⟨4025663,4277153⟩,
  ⟨4025580,4277074⟩,
  ⟨4025496,4276995⟩
]

theorem screenB558500Block05632_05664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05632 screenB558500Boundary05664 screenB558500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5632 screenB558500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05664_05696 : List CellEndpoint := [
  ⟨4025413,4276917⟩,
  ⟨4025330,4276838⟩,
  ⟨4025247,4276759⟩,
  ⟨4025164,4276681⟩,
  ⟨4025081,4276602⟩,
  ⟨4024998,4276524⟩,
  ⟨4024915,4276445⟩,
  ⟨4024832,4276367⟩,
  ⟨4024749,4276288⟩,
  ⟨4024666,4276209⟩,
  ⟨4024583,4276131⟩,
  ⟨4024500,4276052⟩,
  ⟨4024417,4275974⟩,
  ⟨4024334,4275895⟩,
  ⟨4024251,4275817⟩,
  ⟨4024168,4275739⟩,
  ⟨4024085,4275660⟩,
  ⟨4024002,4275582⟩,
  ⟨4023920,4275503⟩,
  ⟨4023837,4275425⟩,
  ⟨4023754,4275346⟩,
  ⟨4023671,4275268⟩,
  ⟨4023588,4275190⟩,
  ⟨4023505,4275111⟩,
  ⟨4023423,4275033⟩,
  ⟨4023340,4274955⟩,
  ⟨4023257,4274876⟩,
  ⟨4023174,4274798⟩,
  ⟨4023092,4274720⟩,
  ⟨4023009,4274641⟩,
  ⟨4022926,4274563⟩,
  ⟨4022843,4274485⟩
]

theorem screenB558500Block05664_05696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05664 screenB558500Boundary05696 screenB558500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5664 screenB558500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05696_05728 : List CellEndpoint := [
  ⟨4022761,4274407⟩,
  ⟨4022678,4274328⟩,
  ⟨4022595,4274250⟩,
  ⟨4022513,4274172⟩,
  ⟨4022430,4274094⟩,
  ⟨4022347,4274016⟩,
  ⟨4022265,4273937⟩,
  ⟨4022182,4273859⟩,
  ⟨4022100,4273781⟩,
  ⟨4022017,4273703⟩,
  ⟨4021934,4273625⟩,
  ⟨4021852,4273547⟩,
  ⟨4021769,4273469⟩,
  ⟨4021687,4273391⟩,
  ⟨4021604,4273313⟩,
  ⟨4021522,4273235⟩,
  ⟨4021439,4273156⟩,
  ⟨4021357,4273078⟩,
  ⟨4021274,4273000⟩,
  ⟨4021192,4272922⟩,
  ⟨4021109,4272844⟩,
  ⟨4021027,4272766⟩,
  ⟨4020945,4272688⟩,
  ⟨4020862,4272610⟩,
  ⟨4020780,4272533⟩,
  ⟨4020697,4272455⟩,
  ⟨4020615,4272377⟩,
  ⟨4020533,4272299⟩,
  ⟨4020450,4272221⟩,
  ⟨4020368,4272143⟩,
  ⟨4020286,4272065⟩,
  ⟨4020204,4271987⟩
]

theorem screenB558500Block05696_05728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05696 screenB558500Boundary05728 screenB558500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5696 screenB558500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05728_05760 : List CellEndpoint := [
  ⟨4020121,4271909⟩,
  ⟨4020039,4271832⟩,
  ⟨4019957,4271754⟩,
  ⟨4019874,4271676⟩,
  ⟨4019792,4271598⟩,
  ⟨4019710,4271520⟩,
  ⟨4019628,4271443⟩,
  ⟨4019546,4271365⟩,
  ⟨4019463,4271287⟩,
  ⟨4019381,4271209⟩,
  ⟨4019299,4271132⟩,
  ⟨4019217,4271054⟩,
  ⟨4019135,4270976⟩,
  ⟨4019053,4270898⟩,
  ⟨4018971,4270821⟩,
  ⟨4018888,4270743⟩,
  ⟨4018806,4270665⟩,
  ⟨4018724,4270588⟩,
  ⟨4018642,4270510⟩,
  ⟨4018560,4270433⟩,
  ⟨4018478,4270355⟩,
  ⟨4018396,4270277⟩,
  ⟨4018314,4270200⟩,
  ⟨4018232,4270122⟩,
  ⟨4018150,4270045⟩,
  ⟨4018068,4269967⟩,
  ⟨4017986,4269890⟩,
  ⟨4017904,4269812⟩,
  ⟨4017822,4269735⟩,
  ⟨4017741,4269657⟩,
  ⟨4017659,4269580⟩,
  ⟨4017577,4269502⟩
]

theorem screenB558500Block05728_05760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05728 screenB558500Boundary05760 screenB558500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5728 screenB558500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05760_05792 : List CellEndpoint := [
  ⟨4017495,4269425⟩,
  ⟨4017413,4269347⟩,
  ⟨4017331,4269270⟩,
  ⟨4017249,4269192⟩,
  ⟨4017168,4269115⟩,
  ⟨4017086,4269038⟩,
  ⟨4017004,4268960⟩,
  ⟨4016922,4268883⟩,
  ⟨4016840,4268805⟩,
  ⟨4016759,4268728⟩,
  ⟨4016677,4268651⟩,
  ⟨4016595,4268573⟩,
  ⟨4016513,4268496⟩,
  ⟨4016432,4268419⟩,
  ⟨4016350,4268342⟩,
  ⟨4016268,4268264⟩,
  ⟨4016187,4268187⟩,
  ⟨4016105,4268110⟩,
  ⟨4016023,4268033⟩,
  ⟨4015942,4267955⟩,
  ⟨4015860,4267878⟩,
  ⟨4015778,4267801⟩,
  ⟨4015697,4267724⟩,
  ⟨4015615,4267647⟩,
  ⟨4015534,4267569⟩,
  ⟨4015452,4267492⟩,
  ⟨4015371,4267415⟩,
  ⟨4015289,4267338⟩,
  ⟨4015207,4267261⟩,
  ⟨4015126,4267184⟩,
  ⟨4015044,4267107⟩,
  ⟨4014963,4267030⟩
]

theorem screenB558500Block05760_05792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05760 screenB558500Boundary05792 screenB558500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5760 screenB558500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05792_05824 : List CellEndpoint := [
  ⟨4014882,4266952⟩,
  ⟨4014800,4266875⟩,
  ⟨4014719,4266798⟩,
  ⟨4014637,4266721⟩,
  ⟨4014556,4266644⟩,
  ⟨4014474,4266567⟩,
  ⟨4014393,4266490⟩,
  ⟨4014312,4266413⟩,
  ⟨4014230,4266336⟩,
  ⟨4014149,4266259⟩,
  ⟨4014067,4266182⟩,
  ⟨4013986,4266105⟩,
  ⟨4013905,4266029⟩,
  ⟨4013823,4265952⟩,
  ⟨4013742,4265875⟩,
  ⟨4013661,4265798⟩,
  ⟨4013580,4265721⟩,
  ⟨4013498,4265644⟩,
  ⟨4013417,4265567⟩,
  ⟨4013336,4265490⟩,
  ⟨4013255,4265414⟩,
  ⟨4013173,4265337⟩,
  ⟨4013092,4265260⟩,
  ⟨4013011,4265183⟩,
  ⟨4012930,4265106⟩,
  ⟨4012849,4265030⟩,
  ⟨4012768,4264953⟩,
  ⟨4012686,4264876⟩,
  ⟨4012605,4264799⟩,
  ⟨4012524,4264723⟩,
  ⟨4012443,4264646⟩,
  ⟨4012362,4264569⟩
]

theorem screenB558500Block05792_05824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05792 screenB558500Boundary05824 screenB558500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5792 screenB558500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05824_05856 : List CellEndpoint := [
  ⟨4012281,4264493⟩,
  ⟨4012200,4264416⟩,
  ⟨4012119,4264339⟩,
  ⟨4012038,4264263⟩,
  ⟨4011957,4264186⟩,
  ⟨4011876,4264109⟩,
  ⟨4011795,4264033⟩,
  ⟨4011714,4263956⟩,
  ⟨4011633,4263879⟩,
  ⟨4011552,4263803⟩,
  ⟨4011471,4263726⟩,
  ⟨4011390,4263650⟩,
  ⟨4011309,4263573⟩,
  ⟨4011228,4263497⟩,
  ⟨4011147,4263420⟩,
  ⟨4011066,4263344⟩,
  ⟨4010985,4263267⟩,
  ⟨4010905,4263191⟩,
  ⟨4010824,4263114⟩,
  ⟨4010743,4263038⟩,
  ⟨4010662,4262961⟩,
  ⟨4010581,4262885⟩,
  ⟨4010500,4262808⟩,
  ⟨4010420,4262732⟩,
  ⟨4010339,4262656⟩,
  ⟨4010258,4262579⟩,
  ⟨4010177,4262503⟩,
  ⟨4010097,4262426⟩,
  ⟨4010016,4262350⟩,
  ⟨4009935,4262274⟩,
  ⟨4009854,4262197⟩,
  ⟨4009774,4262121⟩
]

theorem screenB558500Block05824_05856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05824 screenB558500Boundary05856 screenB558500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5824 screenB558500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05856_05888 : List CellEndpoint := [
  ⟨4009693,4262045⟩,
  ⟨4009612,4261968⟩,
  ⟨4009532,4261892⟩,
  ⟨4009451,4261816⟩,
  ⟨4009370,4261740⟩,
  ⟨4009290,4261663⟩,
  ⟨4009209,4261587⟩,
  ⟨4009129,4261511⟩,
  ⟨4009048,4261435⟩,
  ⟨4008967,4261359⟩,
  ⟨4008887,4261282⟩,
  ⟨4008806,4261206⟩,
  ⟨4008726,4261130⟩,
  ⟨4008645,4261054⟩,
  ⟨4008565,4260978⟩,
  ⟨4008484,4260902⟩,
  ⟨4008404,4260825⟩,
  ⟨4008323,4260749⟩,
  ⟨4008243,4260673⟩,
  ⟨4008162,4260597⟩,
  ⟨4008082,4260521⟩,
  ⟨4008002,4260445⟩,
  ⟨4007921,4260369⟩,
  ⟨4007841,4260293⟩,
  ⟨4007760,4260217⟩,
  ⟨4007680,4260141⟩,
  ⟨4007600,4260065⟩,
  ⟨4007519,4259989⟩,
  ⟨4007439,4259913⟩,
  ⟨4007359,4259837⟩,
  ⟨4007278,4259761⟩,
  ⟨4007198,4259685⟩
]

theorem screenB558500Block05856_05888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05856 screenB558500Boundary05888 screenB558500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5856 screenB558500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05888_05920 : List CellEndpoint := [
  ⟨4007118,4259609⟩,
  ⟨4007037,4259533⟩,
  ⟨4006957,4259457⟩,
  ⟨4006877,4259381⟩,
  ⟨4006797,4259306⟩,
  ⟨4006716,4259230⟩,
  ⟨4006636,4259154⟩,
  ⟨4006556,4259078⟩,
  ⟨4006476,4259002⟩,
  ⟨4006396,4258926⟩,
  ⟨4006315,4258850⟩,
  ⟨4006235,4258775⟩,
  ⟨4006155,4258699⟩,
  ⟨4006075,4258623⟩,
  ⟨4005995,4258547⟩,
  ⟨4005915,4258472⟩,
  ⟨4005835,4258396⟩,
  ⟨4005755,4258320⟩,
  ⟨4005675,4258244⟩,
  ⟨4005594,4258169⟩,
  ⟨4005514,4258093⟩,
  ⟨4005434,4258017⟩,
  ⟨4005354,4257942⟩,
  ⟨4005274,4257866⟩,
  ⟨4005194,4257790⟩,
  ⟨4005114,4257715⟩,
  ⟨4005034,4257639⟩,
  ⟨4004954,4257563⟩,
  ⟨4004874,4257488⟩,
  ⟨4004795,4257412⟩,
  ⟨4004715,4257337⟩,
  ⟨4004635,4257261⟩
]

theorem screenB558500Block05888_05920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05888 screenB558500Boundary05920 screenB558500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5888 screenB558500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05920_05952 : List CellEndpoint := [
  ⟨4004555,4257185⟩,
  ⟨4004475,4257110⟩,
  ⟨4004395,4257034⟩,
  ⟨4004315,4256959⟩,
  ⟨4004235,4256883⟩,
  ⟨4004155,4256808⟩,
  ⟨4004076,4256732⟩,
  ⟨4003996,4256657⟩,
  ⟨4003916,4256581⟩,
  ⟨4003836,4256506⟩,
  ⟨4003756,4256430⟩,
  ⟨4003677,4256355⟩,
  ⟨4003597,4256280⟩,
  ⟨4003517,4256204⟩,
  ⟨4003437,4256129⟩,
  ⟨4003358,4256053⟩,
  ⟨4003278,4255978⟩,
  ⟨4003198,4255903⟩,
  ⟨4003119,4255827⟩,
  ⟨4003039,4255752⟩,
  ⟨4002959,4255677⟩,
  ⟨4002880,4255601⟩,
  ⟨4002800,4255526⟩,
  ⟨4002720,4255451⟩,
  ⟨4002641,4255375⟩,
  ⟨4002561,4255300⟩,
  ⟨4002481,4255225⟩,
  ⟨4002402,4255150⟩,
  ⟨4002322,4255074⟩,
  ⟨4002243,4254999⟩,
  ⟨4002163,4254924⟩,
  ⟨4002084,4254849⟩
]

theorem screenB558500Block05920_05952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05920 screenB558500Boundary05952 screenB558500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5920 screenB558500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05952_05984 : List CellEndpoint := [
  ⟨4002004,4254773⟩,
  ⟨4001925,4254698⟩,
  ⟨4001845,4254623⟩,
  ⟨4001766,4254548⟩,
  ⟨4001686,4254473⟩,
  ⟨4001607,4254398⟩,
  ⟨4001527,4254323⟩,
  ⟨4001448,4254247⟩,
  ⟨4001368,4254172⟩,
  ⟨4001289,4254097⟩,
  ⟨4001210,4254022⟩,
  ⟨4001130,4253947⟩,
  ⟨4001051,4253872⟩,
  ⟨4000971,4253797⟩,
  ⟨4000892,4253722⟩,
  ⟨4000813,4253647⟩,
  ⟨4000733,4253572⟩,
  ⟨4000654,4253497⟩,
  ⟨4000575,4253422⟩,
  ⟨4000495,4253347⟩,
  ⟨4000416,4253272⟩,
  ⟨4000337,4253197⟩,
  ⟨4000258,4253122⟩,
  ⟨4000178,4253047⟩,
  ⟨4000099,4252972⟩,
  ⟨4000020,4252897⟩,
  ⟨3999941,4252822⟩,
  ⟨3999861,4252748⟩,
  ⟨3999782,4252673⟩,
  ⟨3999703,4252598⟩,
  ⟨3999624,4252523⟩,
  ⟨3999545,4252448⟩
]

theorem screenB558500Block05952_05984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05952 screenB558500Boundary05984 screenB558500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5952 screenB558500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05984_06016 : List CellEndpoint := [
  ⟨3999466,4252373⟩,
  ⟨3999386,4252298⟩,
  ⟨3999307,4252224⟩,
  ⟨3999228,4252149⟩,
  ⟨3999149,4252074⟩,
  ⟨3999070,4251999⟩,
  ⟨3998991,4251925⟩,
  ⟨3998912,4251850⟩,
  ⟨3998833,4251775⟩,
  ⟨3998754,4251700⟩,
  ⟨3998675,4251626⟩,
  ⟨3998596,4251551⟩,
  ⟨3998517,4251476⟩,
  ⟨3998438,4251402⟩,
  ⟨3998359,4251327⟩,
  ⟨3998280,4251252⟩,
  ⟨3998201,4251178⟩,
  ⟨3998122,4251103⟩,
  ⟨3998043,4251028⟩,
  ⟨3997964,4250954⟩,
  ⟨3997885,4250879⟩,
  ⟨3997806,4250804⟩,
  ⟨3997727,4250730⟩,
  ⟨3997648,4250655⟩,
  ⟨3997570,4250581⟩,
  ⟨3997491,4250506⟩,
  ⟨3997412,4250432⟩,
  ⟨3997333,4250357⟩,
  ⟨3997254,4250283⟩,
  ⟨3997175,4250208⟩,
  ⟨3997097,4250134⟩,
  ⟨3997018,4250059⟩
]

theorem screenB558500Block05984_06016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05984 screenB558500Boundary06016 screenB558500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5984 screenB558500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06016_06048 : List CellEndpoint := [
  ⟨3996939,4249985⟩,
  ⟨3996860,4249910⟩,
  ⟨3996782,4249836⟩,
  ⟨3996703,4249761⟩,
  ⟨3996624,4249687⟩,
  ⟨3996545,4249612⟩,
  ⟨3996467,4249538⟩,
  ⟨3996388,4249464⟩,
  ⟨3996309,4249389⟩,
  ⟨3996231,4249315⟩,
  ⟨3996152,4249241⟩,
  ⟨3996073,4249166⟩,
  ⟨3995995,4249092⟩,
  ⟨3995916,4249018⟩,
  ⟨3995838,4248943⟩,
  ⟨3995759,4248869⟩,
  ⟨3995680,4248795⟩,
  ⟨3995602,4248720⟩,
  ⟨3995523,4248646⟩,
  ⟨3995445,4248572⟩,
  ⟨3995366,4248498⟩,
  ⟨3995288,4248423⟩,
  ⟨3995209,4248349⟩,
  ⟨3995131,4248275⟩,
  ⟨3995052,4248201⟩,
  ⟨3994974,4248126⟩,
  ⟨3994895,4248052⟩,
  ⟨3994817,4247978⟩,
  ⟨3994738,4247904⟩,
  ⟨3994660,4247830⟩,
  ⟨3994581,4247756⟩,
  ⟨3994503,4247682⟩
]

theorem screenB558500Block06016_06048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06016 screenB558500Boundary06048 screenB558500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6016 screenB558500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06048_06080 : List CellEndpoint := [
  ⟨3994425,4247607⟩,
  ⟨3994346,4247533⟩,
  ⟨3994268,4247459⟩,
  ⟨3994189,4247385⟩,
  ⟨3994111,4247311⟩,
  ⟨3994033,4247237⟩,
  ⟨3993954,4247163⟩,
  ⟨3993876,4247089⟩,
  ⟨3993798,4247015⟩,
  ⟨3993719,4246941⟩,
  ⟨3993641,4246867⟩,
  ⟨3993563,4246793⟩,
  ⟨3993485,4246719⟩,
  ⟨3993406,4246645⟩,
  ⟨3993328,4246571⟩,
  ⟨3993250,4246497⟩,
  ⟨3993172,4246423⟩,
  ⟨3993093,4246349⟩,
  ⟨3993015,4246275⟩,
  ⟨3992937,4246201⟩,
  ⟨3992859,4246127⟩,
  ⟨3992781,4246054⟩,
  ⟨3992703,4245980⟩,
  ⟨3992624,4245906⟩,
  ⟨3992546,4245832⟩,
  ⟨3992468,4245758⟩,
  ⟨3992390,4245684⟩,
  ⟨3992312,4245611⟩,
  ⟨3992234,4245537⟩,
  ⟨3992156,4245463⟩,
  ⟨3992078,4245389⟩,
  ⟨3992000,4245315⟩
]

theorem screenB558500Block06048_06080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06048 screenB558500Boundary06080 screenB558500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6048 screenB558500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06080_06112 : List CellEndpoint := [
  ⟨3991922,4245242⟩,
  ⟨3991844,4245168⟩,
  ⟨3991766,4245094⟩,
  ⟨3991688,4245020⟩,
  ⟨3991610,4244947⟩,
  ⟨3991532,4244873⟩,
  ⟨3991454,4244799⟩,
  ⟨3991376,4244726⟩,
  ⟨3991298,4244652⟩,
  ⟨3991220,4244578⟩,
  ⟨3991142,4244505⟩,
  ⟨3991064,4244431⟩,
  ⟨3990986,4244357⟩,
  ⟨3990908,4244284⟩,
  ⟨3990830,4244210⟩,
  ⟨3990753,4244137⟩,
  ⟨3990675,4244063⟩,
  ⟨3990597,4243989⟩,
  ⟨3990519,4243916⟩,
  ⟨3990441,4243842⟩,
  ⟨3990363,4243769⟩,
  ⟨3990286,4243695⟩,
  ⟨3990208,4243622⟩,
  ⟨3990130,4243548⟩,
  ⟨3990052,4243475⟩,
  ⟨3989975,4243401⟩,
  ⟨3989897,4243328⟩,
  ⟨3989819,4243254⟩,
  ⟨3989741,4243181⟩,
  ⟨3989664,4243107⟩,
  ⟨3989586,4243034⟩,
  ⟨3989508,4242960⟩
]

theorem screenB558500Block06080_06112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06080 screenB558500Boundary06112 screenB558500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6080 screenB558500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06112_06144 : List CellEndpoint := [
  ⟨3989431,4242887⟩,
  ⟨3989353,4242814⟩,
  ⟨3989275,4242740⟩,
  ⟨3989198,4242667⟩,
  ⟨3989120,4242593⟩,
  ⟨3989042,4242520⟩,
  ⟨3988965,4242447⟩,
  ⟨3988887,4242373⟩,
  ⟨3988810,4242300⟩,
  ⟨3988732,4242227⟩,
  ⟨3988654,4242153⟩,
  ⟨3988577,4242080⟩,
  ⟨3988499,4242007⟩,
  ⟨3988422,4241934⟩,
  ⟨3988344,4241860⟩,
  ⟨3988267,4241787⟩,
  ⟨3988189,4241714⟩,
  ⟨3988112,4241641⟩,
  ⟨3988034,4241567⟩,
  ⟨3987957,4241494⟩,
  ⟨3987879,4241421⟩,
  ⟨3987802,4241348⟩,
  ⟨3987725,4241275⟩,
  ⟨3987647,4241202⟩,
  ⟨3987570,4241128⟩,
  ⟨3987492,4241055⟩,
  ⟨3987415,4240982⟩,
  ⟨3987338,4240909⟩,
  ⟨3987260,4240836⟩,
  ⟨3987183,4240763⟩,
  ⟨3987106,4240690⟩,
  ⟨3987028,4240617⟩
]

theorem screenB558500Block06112_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06112 screenB558500Boundary06144 screenB558500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6112 screenB558500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05120_05184 : List CellEndpoint := screenB558500Rows05120_05152++screenB558500Rows05152_05184
theorem screenB558500Block05120_05184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary05184 screenB558500Rows05120_05184 :=
  screenB558500Block05120_05152.append screenB558500Block05152_05184

def screenB558500Rows05184_05248 : List CellEndpoint := screenB558500Rows05184_05216++screenB558500Rows05216_05248
theorem screenB558500Block05184_05248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05184 screenB558500Boundary05248 screenB558500Rows05184_05248 :=
  screenB558500Block05184_05216.append screenB558500Block05216_05248

def screenB558500Rows05120_05248 : List CellEndpoint := screenB558500Rows05120_05184++screenB558500Rows05184_05248
theorem screenB558500Block05120_05248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary05248 screenB558500Rows05120_05248 :=
  screenB558500Block05120_05184.append screenB558500Block05184_05248

def screenB558500Rows05248_05312 : List CellEndpoint := screenB558500Rows05248_05280++screenB558500Rows05280_05312
theorem screenB558500Block05248_05312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05248 screenB558500Boundary05312 screenB558500Rows05248_05312 :=
  screenB558500Block05248_05280.append screenB558500Block05280_05312

def screenB558500Rows05312_05376 : List CellEndpoint := screenB558500Rows05312_05344++screenB558500Rows05344_05376
theorem screenB558500Block05312_05376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05312 screenB558500Boundary05376 screenB558500Rows05312_05376 :=
  screenB558500Block05312_05344.append screenB558500Block05344_05376

def screenB558500Rows05248_05376 : List CellEndpoint := screenB558500Rows05248_05312++screenB558500Rows05312_05376
theorem screenB558500Block05248_05376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05248 screenB558500Boundary05376 screenB558500Rows05248_05376 :=
  screenB558500Block05248_05312.append screenB558500Block05312_05376

def screenB558500Rows05120_05376 : List CellEndpoint := screenB558500Rows05120_05248++screenB558500Rows05248_05376
theorem screenB558500Block05120_05376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary05376 screenB558500Rows05120_05376 :=
  screenB558500Block05120_05248.append screenB558500Block05248_05376

def screenB558500Rows05376_05440 : List CellEndpoint := screenB558500Rows05376_05408++screenB558500Rows05408_05440
theorem screenB558500Block05376_05440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05376 screenB558500Boundary05440 screenB558500Rows05376_05440 :=
  screenB558500Block05376_05408.append screenB558500Block05408_05440

def screenB558500Rows05440_05504 : List CellEndpoint := screenB558500Rows05440_05472++screenB558500Rows05472_05504
theorem screenB558500Block05440_05504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05440 screenB558500Boundary05504 screenB558500Rows05440_05504 :=
  screenB558500Block05440_05472.append screenB558500Block05472_05504

def screenB558500Rows05376_05504 : List CellEndpoint := screenB558500Rows05376_05440++screenB558500Rows05440_05504
theorem screenB558500Block05376_05504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05376 screenB558500Boundary05504 screenB558500Rows05376_05504 :=
  screenB558500Block05376_05440.append screenB558500Block05440_05504

def screenB558500Rows05504_05568 : List CellEndpoint := screenB558500Rows05504_05536++screenB558500Rows05536_05568
theorem screenB558500Block05504_05568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05504 screenB558500Boundary05568 screenB558500Rows05504_05568 :=
  screenB558500Block05504_05536.append screenB558500Block05536_05568

def screenB558500Rows05568_05632 : List CellEndpoint := screenB558500Rows05568_05600++screenB558500Rows05600_05632
theorem screenB558500Block05568_05632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05568 screenB558500Boundary05632 screenB558500Rows05568_05632 :=
  screenB558500Block05568_05600.append screenB558500Block05600_05632

def screenB558500Rows05504_05632 : List CellEndpoint := screenB558500Rows05504_05568++screenB558500Rows05568_05632
theorem screenB558500Block05504_05632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05504 screenB558500Boundary05632 screenB558500Rows05504_05632 :=
  screenB558500Block05504_05568.append screenB558500Block05568_05632

def screenB558500Rows05376_05632 : List CellEndpoint := screenB558500Rows05376_05504++screenB558500Rows05504_05632
theorem screenB558500Block05376_05632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05376 screenB558500Boundary05632 screenB558500Rows05376_05632 :=
  screenB558500Block05376_05504.append screenB558500Block05504_05632

def screenB558500Rows05120_05632 : List CellEndpoint := screenB558500Rows05120_05376++screenB558500Rows05376_05632
theorem screenB558500Block05120_05632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary05632 screenB558500Rows05120_05632 :=
  screenB558500Block05120_05376.append screenB558500Block05376_05632

def screenB558500Rows05632_05696 : List CellEndpoint := screenB558500Rows05632_05664++screenB558500Rows05664_05696
theorem screenB558500Block05632_05696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05632 screenB558500Boundary05696 screenB558500Rows05632_05696 :=
  screenB558500Block05632_05664.append screenB558500Block05664_05696

def screenB558500Rows05696_05760 : List CellEndpoint := screenB558500Rows05696_05728++screenB558500Rows05728_05760
theorem screenB558500Block05696_05760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05696 screenB558500Boundary05760 screenB558500Rows05696_05760 :=
  screenB558500Block05696_05728.append screenB558500Block05728_05760

def screenB558500Rows05632_05760 : List CellEndpoint := screenB558500Rows05632_05696++screenB558500Rows05696_05760
theorem screenB558500Block05632_05760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05632 screenB558500Boundary05760 screenB558500Rows05632_05760 :=
  screenB558500Block05632_05696.append screenB558500Block05696_05760

def screenB558500Rows05760_05824 : List CellEndpoint := screenB558500Rows05760_05792++screenB558500Rows05792_05824
theorem screenB558500Block05760_05824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05760 screenB558500Boundary05824 screenB558500Rows05760_05824 :=
  screenB558500Block05760_05792.append screenB558500Block05792_05824

def screenB558500Rows05824_05888 : List CellEndpoint := screenB558500Rows05824_05856++screenB558500Rows05856_05888
theorem screenB558500Block05824_05888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05824 screenB558500Boundary05888 screenB558500Rows05824_05888 :=
  screenB558500Block05824_05856.append screenB558500Block05856_05888

def screenB558500Rows05760_05888 : List CellEndpoint := screenB558500Rows05760_05824++screenB558500Rows05824_05888
theorem screenB558500Block05760_05888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05760 screenB558500Boundary05888 screenB558500Rows05760_05888 :=
  screenB558500Block05760_05824.append screenB558500Block05824_05888

def screenB558500Rows05632_05888 : List CellEndpoint := screenB558500Rows05632_05760++screenB558500Rows05760_05888
theorem screenB558500Block05632_05888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05632 screenB558500Boundary05888 screenB558500Rows05632_05888 :=
  screenB558500Block05632_05760.append screenB558500Block05760_05888

def screenB558500Rows05888_05952 : List CellEndpoint := screenB558500Rows05888_05920++screenB558500Rows05920_05952
theorem screenB558500Block05888_05952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05888 screenB558500Boundary05952 screenB558500Rows05888_05952 :=
  screenB558500Block05888_05920.append screenB558500Block05920_05952

def screenB558500Rows05952_06016 : List CellEndpoint := screenB558500Rows05952_05984++screenB558500Rows05984_06016
theorem screenB558500Block05952_06016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05952 screenB558500Boundary06016 screenB558500Rows05952_06016 :=
  screenB558500Block05952_05984.append screenB558500Block05984_06016

def screenB558500Rows05888_06016 : List CellEndpoint := screenB558500Rows05888_05952++screenB558500Rows05952_06016
theorem screenB558500Block05888_06016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05888 screenB558500Boundary06016 screenB558500Rows05888_06016 :=
  screenB558500Block05888_05952.append screenB558500Block05952_06016

def screenB558500Rows06016_06080 : List CellEndpoint := screenB558500Rows06016_06048++screenB558500Rows06048_06080
theorem screenB558500Block06016_06080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06016 screenB558500Boundary06080 screenB558500Rows06016_06080 :=
  screenB558500Block06016_06048.append screenB558500Block06048_06080

def screenB558500Rows06080_06144 : List CellEndpoint := screenB558500Rows06080_06112++screenB558500Rows06112_06144
theorem screenB558500Block06080_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06080 screenB558500Boundary06144 screenB558500Rows06080_06144 :=
  screenB558500Block06080_06112.append screenB558500Block06112_06144

def screenB558500Rows06016_06144 : List CellEndpoint := screenB558500Rows06016_06080++screenB558500Rows06080_06144
theorem screenB558500Block06016_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06016 screenB558500Boundary06144 screenB558500Rows06016_06144 :=
  screenB558500Block06016_06080.append screenB558500Block06080_06144

def screenB558500Rows05888_06144 : List CellEndpoint := screenB558500Rows05888_06016++screenB558500Rows06016_06144
theorem screenB558500Block05888_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05888 screenB558500Boundary06144 screenB558500Rows05888_06144 :=
  screenB558500Block05888_06016.append screenB558500Block06016_06144

def screenB558500Rows05632_06144 : List CellEndpoint := screenB558500Rows05632_05888++screenB558500Rows05888_06144
theorem screenB558500Block05632_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05632 screenB558500Boundary06144 screenB558500Rows05632_06144 :=
  screenB558500Block05632_05888.append screenB558500Block05888_06144

def screenB558500Rows05120_06144 : List CellEndpoint := screenB558500Rows05120_05632++screenB558500Rows05632_06144
theorem screenB558500Block05120_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05120 screenB558500Boundary06144 screenB558500Rows05120_06144 :=
  screenB558500Block05120_05632.append screenB558500Block05632_06144

end V8.RealModel.ScreenGrid
