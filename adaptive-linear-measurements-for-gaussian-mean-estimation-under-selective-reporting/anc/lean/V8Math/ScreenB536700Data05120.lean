import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows05120_05152 : List CellEndpoint := [
  ⟨4063318,4312806⟩,
  ⟨4063227,4312719⟩,
  ⟨4063136,4312633⟩,
  ⟨4063044,4312547⟩,
  ⟨4062953,4312461⟩,
  ⟨4062862,4312374⟩,
  ⟨4062771,4312288⟩,
  ⟨4062680,4312202⟩,
  ⟨4062589,4312116⟩,
  ⟨4062498,4312029⟩,
  ⟨4062407,4311943⟩,
  ⟨4062316,4311857⟩,
  ⟨4062225,4311771⟩,
  ⟨4062134,4311685⟩,
  ⟨4062043,4311599⟩,
  ⟨4061953,4311513⟩,
  ⟨4061862,4311426⟩,
  ⟨4061771,4311340⟩,
  ⟨4061680,4311254⟩,
  ⟨4061589,4311168⟩,
  ⟨4061498,4311082⟩,
  ⟨4061407,4310996⟩,
  ⟨4061317,4310910⟩,
  ⟨4061226,4310824⟩,
  ⟨4061135,4310738⟩,
  ⟨4061044,4310652⟩,
  ⟨4060954,4310566⟩,
  ⟨4060863,4310480⟩,
  ⟨4060772,4310394⟩,
  ⟨4060681,4310309⟩,
  ⟨4060591,4310223⟩,
  ⟨4060500,4310137⟩
]

theorem screenB536700Block05120_05152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary05152 screenB536700Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5120 screenB536700Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05152_05184 : List CellEndpoint := [
  ⟨4060410,4310051⟩,
  ⟨4060319,4309965⟩,
  ⟨4060228,4309879⟩,
  ⟨4060138,4309793⟩,
  ⟨4060047,4309708⟩,
  ⟨4059957,4309622⟩,
  ⟨4059866,4309536⟩,
  ⟨4059775,4309450⟩,
  ⟨4059685,4309365⟩,
  ⟨4059594,4309279⟩,
  ⟨4059504,4309193⟩,
  ⟨4059414,4309108⟩,
  ⟨4059323,4309022⟩,
  ⟨4059233,4308936⟩,
  ⟨4059142,4308851⟩,
  ⟨4059052,4308765⟩,
  ⟨4058961,4308679⟩,
  ⟨4058871,4308594⟩,
  ⟨4058781,4308508⟩,
  ⟨4058690,4308423⟩,
  ⟨4058600,4308337⟩,
  ⟨4058510,4308251⟩,
  ⟨4058419,4308166⟩,
  ⟨4058329,4308080⟩,
  ⟨4058239,4307995⟩,
  ⟨4058149,4307909⟩,
  ⟨4058058,4307824⟩,
  ⟨4057968,4307739⟩,
  ⟨4057878,4307653⟩,
  ⟨4057788,4307568⟩,
  ⟨4057698,4307482⟩,
  ⟨4057607,4307397⟩
]

theorem screenB536700Block05152_05184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05152 screenB536700Boundary05184 screenB536700Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5152 screenB536700Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05184_05216 : List CellEndpoint := [
  ⟨4057517,4307312⟩,
  ⟨4057427,4307226⟩,
  ⟨4057337,4307141⟩,
  ⟨4057247,4307055⟩,
  ⟨4057157,4306970⟩,
  ⟨4057067,4306885⟩,
  ⟨4056977,4306800⟩,
  ⟨4056887,4306714⟩,
  ⟨4056797,4306629⟩,
  ⟨4056707,4306544⟩,
  ⟨4056617,4306459⟩,
  ⟨4056527,4306373⟩,
  ⟨4056437,4306288⟩,
  ⟨4056347,4306203⟩,
  ⟨4056257,4306118⟩,
  ⟨4056167,4306033⟩,
  ⟨4056077,4305948⟩,
  ⟨4055987,4305862⟩,
  ⟨4055897,4305777⟩,
  ⟨4055808,4305692⟩,
  ⟨4055718,4305607⟩,
  ⟨4055628,4305522⟩,
  ⟨4055538,4305437⟩,
  ⟨4055448,4305352⟩,
  ⟨4055359,4305267⟩,
  ⟨4055269,4305182⟩,
  ⟨4055179,4305097⟩,
  ⟨4055089,4305012⟩,
  ⟨4055000,4304927⟩,
  ⟨4054910,4304842⟩,
  ⟨4054820,4304757⟩,
  ⟨4054731,4304672⟩
]

theorem screenB536700Block05184_05216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05184 screenB536700Boundary05216 screenB536700Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5184 screenB536700Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05216_05248 : List CellEndpoint := [
  ⟨4054641,4304587⟩,
  ⟨4054551,4304503⟩,
  ⟨4054462,4304418⟩,
  ⟨4054372,4304333⟩,
  ⟨4054283,4304248⟩,
  ⟨4054193,4304163⟩,
  ⟨4054103,4304078⟩,
  ⟨4054014,4303994⟩,
  ⟨4053924,4303909⟩,
  ⟨4053835,4303824⟩,
  ⟨4053745,4303739⟩,
  ⟨4053656,4303654⟩,
  ⟨4053566,4303570⟩,
  ⟨4053477,4303485⟩,
  ⟨4053388,4303400⟩,
  ⟨4053298,4303316⟩,
  ⟨4053209,4303231⟩,
  ⟨4053119,4303146⟩,
  ⟨4053030,4303062⟩,
  ⟨4052941,4302977⟩,
  ⟨4052851,4302893⟩,
  ⟨4052762,4302808⟩,
  ⟨4052673,4302723⟩,
  ⟨4052583,4302639⟩,
  ⟨4052494,4302554⟩,
  ⟨4052405,4302470⟩,
  ⟨4052316,4302385⟩,
  ⟨4052226,4302301⟩,
  ⟨4052137,4302216⟩,
  ⟨4052048,4302132⟩,
  ⟨4051959,4302047⟩,
  ⟨4051870,4301963⟩
]

theorem screenB536700Block05216_05248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05216 screenB536700Boundary05248 screenB536700Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5216 screenB536700Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05248_05280 : List CellEndpoint := [
  ⟨4051780,4301878⟩,
  ⟨4051691,4301794⟩,
  ⟨4051602,4301710⟩,
  ⟨4051513,4301625⟩,
  ⟨4051424,4301541⟩,
  ⟨4051335,4301456⟩,
  ⟨4051246,4301372⟩,
  ⟨4051157,4301288⟩,
  ⟨4051068,4301203⟩,
  ⟨4050979,4301119⟩,
  ⟨4050890,4301035⟩,
  ⟨4050801,4300951⟩,
  ⟨4050712,4300866⟩,
  ⟨4050623,4300782⟩,
  ⟨4050534,4300698⟩,
  ⟨4050445,4300614⟩,
  ⟨4050356,4300530⟩,
  ⟨4050267,4300445⟩,
  ⟨4050178,4300361⟩,
  ⟨4050089,4300277⟩,
  ⟨4050001,4300193⟩,
  ⟨4049912,4300109⟩,
  ⟨4049823,4300025⟩,
  ⟨4049734,4299941⟩,
  ⟨4049645,4299856⟩,
  ⟨4049556,4299772⟩,
  ⟨4049468,4299688⟩,
  ⟨4049379,4299604⟩,
  ⟨4049290,4299520⟩,
  ⟨4049202,4299436⟩,
  ⟨4049113,4299352⟩,
  ⟨4049024,4299268⟩
]

theorem screenB536700Block05248_05280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05248 screenB536700Boundary05280 screenB536700Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5248 screenB536700Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05280_05312 : List CellEndpoint := [
  ⟨4048935,4299184⟩,
  ⟨4048847,4299100⟩,
  ⟨4048758,4299016⟩,
  ⟨4048670,4298933⟩,
  ⟨4048581,4298849⟩,
  ⟨4048492,4298765⟩,
  ⟨4048404,4298681⟩,
  ⟨4048315,4298597⟩,
  ⟨4048227,4298513⟩,
  ⟨4048138,4298429⟩,
  ⟨4048050,4298345⟩,
  ⟨4047961,4298262⟩,
  ⟨4047873,4298178⟩,
  ⟨4047784,4298094⟩,
  ⟨4047696,4298010⟩,
  ⟨4047607,4297927⟩,
  ⟨4047519,4297843⟩,
  ⟨4047430,4297759⟩,
  ⟨4047342,4297675⟩,
  ⟨4047253,4297592⟩,
  ⟨4047165,4297508⟩,
  ⟨4047077,4297424⟩,
  ⟨4046988,4297341⟩,
  ⟨4046900,4297257⟩,
  ⟨4046812,4297173⟩,
  ⟨4046723,4297090⟩,
  ⟨4046635,4297006⟩,
  ⟨4046547,4296923⟩,
  ⟨4046459,4296839⟩,
  ⟨4046370,4296756⟩,
  ⟨4046282,4296672⟩,
  ⟨4046194,4296588⟩
]

theorem screenB536700Block05280_05312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05280 screenB536700Boundary05312 screenB536700Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5280 screenB536700Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05312_05344 : List CellEndpoint := [
  ⟨4046106,4296505⟩,
  ⟨4046018,4296421⟩,
  ⟨4045929,4296338⟩,
  ⟨4045841,4296255⟩,
  ⟨4045753,4296171⟩,
  ⟨4045665,4296088⟩,
  ⟨4045577,4296004⟩,
  ⟨4045489,4295921⟩,
  ⟨4045401,4295837⟩,
  ⟨4045313,4295754⟩,
  ⟨4045225,4295671⟩,
  ⟨4045137,4295587⟩,
  ⟨4045049,4295504⟩,
  ⟨4044961,4295421⟩,
  ⟨4044873,4295337⟩,
  ⟨4044785,4295254⟩,
  ⟨4044697,4295171⟩,
  ⟨4044609,4295088⟩,
  ⟨4044521,4295004⟩,
  ⟨4044433,4294921⟩,
  ⟨4044345,4294838⟩,
  ⟨4044257,4294755⟩,
  ⟨4044169,4294671⟩,
  ⟨4044081,4294588⟩,
  ⟨4043994,4294505⟩,
  ⟨4043906,4294422⟩,
  ⟨4043818,4294339⟩,
  ⟨4043730,4294256⟩,
  ⟨4043642,4294173⟩,
  ⟨4043555,4294089⟩,
  ⟨4043467,4294006⟩,
  ⟨4043379,4293923⟩
]

theorem screenB536700Block05312_05344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05312 screenB536700Boundary05344 screenB536700Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5312 screenB536700Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05344_05376 : List CellEndpoint := [
  ⟨4043291,4293840⟩,
  ⟨4043204,4293757⟩,
  ⟨4043116,4293674⟩,
  ⟨4043028,4293591⟩,
  ⟨4042941,4293508⟩,
  ⟨4042853,4293425⟩,
  ⟨4042765,4293342⟩,
  ⟨4042678,4293259⟩,
  ⟨4042590,4293176⟩,
  ⟨4042502,4293093⟩,
  ⟨4042415,4293010⟩,
  ⟨4042327,4292928⟩,
  ⟨4042240,4292845⟩,
  ⟨4042152,4292762⟩,
  ⟨4042065,4292679⟩,
  ⟨4041977,4292596⟩,
  ⟨4041890,4292513⟩,
  ⟨4041802,4292430⟩,
  ⟨4041715,4292348⟩,
  ⟨4041627,4292265⟩,
  ⟨4041540,4292182⟩,
  ⟨4041452,4292099⟩,
  ⟨4041365,4292017⟩,
  ⟨4041278,4291934⟩,
  ⟨4041190,4291851⟩,
  ⟨4041103,4291768⟩,
  ⟨4041016,4291686⟩,
  ⟨4040928,4291603⟩,
  ⟨4040841,4291520⟩,
  ⟨4040754,4291438⟩,
  ⟨4040666,4291355⟩,
  ⟨4040579,4291272⟩
]

theorem screenB536700Block05344_05376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05344 screenB536700Boundary05376 screenB536700Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5344 screenB536700Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05376_05408 : List CellEndpoint := [
  ⟨4040492,4291190⟩,
  ⟨4040405,4291107⟩,
  ⟨4040317,4291025⟩,
  ⟨4040230,4290942⟩,
  ⟨4040143,4290860⟩,
  ⟨4040056,4290777⟩,
  ⟨4039969,4290695⟩,
  ⟨4039881,4290612⟩,
  ⟨4039794,4290530⟩,
  ⟨4039707,4290447⟩,
  ⟨4039620,4290365⟩,
  ⟨4039533,4290282⟩,
  ⟨4039446,4290200⟩,
  ⟨4039359,4290117⟩,
  ⟨4039272,4290035⟩,
  ⟨4039185,4289952⟩,
  ⟨4039098,4289870⟩,
  ⟨4039011,4289788⟩,
  ⟨4038924,4289705⟩,
  ⟨4038837,4289623⟩,
  ⟨4038750,4289541⟩,
  ⟨4038663,4289458⟩,
  ⟨4038576,4289376⟩,
  ⟨4038489,4289294⟩,
  ⟨4038402,4289211⟩,
  ⟨4038315,4289129⟩,
  ⟨4038228,4289047⟩,
  ⟨4038141,4288965⟩,
  ⟨4038054,4288883⟩,
  ⟨4037968,4288800⟩,
  ⟨4037881,4288718⟩,
  ⟨4037794,4288636⟩
]

theorem screenB536700Block05376_05408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05376 screenB536700Boundary05408 screenB536700Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5376 screenB536700Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05408_05440 : List CellEndpoint := [
  ⟨4037707,4288554⟩,
  ⟨4037620,4288472⟩,
  ⟨4037534,4288389⟩,
  ⟨4037447,4288307⟩,
  ⟨4037360,4288225⟩,
  ⟨4037273,4288143⟩,
  ⟨4037187,4288061⟩,
  ⟨4037100,4287979⟩,
  ⟨4037013,4287897⟩,
  ⟨4036927,4287815⟩,
  ⟨4036840,4287733⟩,
  ⟨4036753,4287651⟩,
  ⟨4036667,4287569⟩,
  ⟨4036580,4287487⟩,
  ⟨4036493,4287405⟩,
  ⟨4036407,4287323⟩,
  ⟨4036320,4287241⟩,
  ⟨4036234,4287159⟩,
  ⟨4036147,4287077⟩,
  ⟨4036061,4286995⟩,
  ⟨4035974,4286913⟩,
  ⟨4035888,4286831⟩,
  ⟨4035801,4286750⟩,
  ⟨4035715,4286668⟩,
  ⟨4035628,4286586⟩,
  ⟨4035542,4286504⟩,
  ⟨4035455,4286422⟩,
  ⟨4035369,4286341⟩,
  ⟨4035283,4286259⟩,
  ⟨4035196,4286177⟩,
  ⟨4035110,4286095⟩,
  ⟨4035023,4286013⟩
]

theorem screenB536700Block05408_05440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05408 screenB536700Boundary05440 screenB536700Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5408 screenB536700Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05440_05472 : List CellEndpoint := [
  ⟨4034937,4285932⟩,
  ⟨4034851,4285850⟩,
  ⟨4034765,4285768⟩,
  ⟨4034678,4285687⟩,
  ⟨4034592,4285605⟩,
  ⟨4034506,4285523⟩,
  ⟨4034419,4285442⟩,
  ⟨4034333,4285360⟩,
  ⟨4034247,4285278⟩,
  ⟨4034161,4285197⟩,
  ⟨4034075,4285115⟩,
  ⟨4033988,4285034⟩,
  ⟨4033902,4284952⟩,
  ⟨4033816,4284871⟩,
  ⟨4033730,4284789⟩,
  ⟨4033644,4284707⟩,
  ⟨4033558,4284626⟩,
  ⟨4033472,4284544⟩,
  ⟨4033385,4284463⟩,
  ⟨4033299,4284382⟩,
  ⟨4033213,4284300⟩,
  ⟨4033127,4284219⟩,
  ⟨4033041,4284137⟩,
  ⟨4032955,4284056⟩,
  ⟨4032869,4283974⟩,
  ⟨4032783,4283893⟩,
  ⟨4032697,4283812⟩,
  ⟨4032611,4283730⟩,
  ⟨4032525,4283649⟩,
  ⟨4032439,4283568⟩,
  ⟨4032353,4283486⟩,
  ⟨4032268,4283405⟩
]

theorem screenB536700Block05440_05472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05440 screenB536700Boundary05472 screenB536700Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5440 screenB536700Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05472_05504 : List CellEndpoint := [
  ⟨4032182,4283324⟩,
  ⟨4032096,4283242⟩,
  ⟨4032010,4283161⟩,
  ⟨4031924,4283080⟩,
  ⟨4031838,4282999⟩,
  ⟨4031752,4282917⟩,
  ⟨4031667,4282836⟩,
  ⟨4031581,4282755⟩,
  ⟨4031495,4282674⟩,
  ⟨4031409,4282593⟩,
  ⟨4031324,4282511⟩,
  ⟨4031238,4282430⟩,
  ⟨4031152,4282349⟩,
  ⟨4031066,4282268⟩,
  ⟨4030981,4282187⟩,
  ⟨4030895,4282106⟩,
  ⟨4030809,4282025⟩,
  ⟨4030724,4281944⟩,
  ⟨4030638,4281863⟩,
  ⟨4030552,4281782⟩,
  ⟨4030467,4281701⟩,
  ⟨4030381,4281620⟩,
  ⟨4030296,4281539⟩,
  ⟨4030210,4281458⟩,
  ⟨4030124,4281377⟩,
  ⟨4030039,4281296⟩,
  ⟨4029953,4281215⟩,
  ⟨4029868,4281134⟩,
  ⟨4029782,4281053⟩,
  ⟨4029697,4280972⟩,
  ⟨4029611,4280891⟩,
  ⟨4029526,4280810⟩
]

theorem screenB536700Block05472_05504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05472 screenB536700Boundary05504 screenB536700Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5472 screenB536700Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05504_05536 : List CellEndpoint := [
  ⟨4029440,4280729⟩,
  ⟨4029355,4280648⟩,
  ⟨4029270,4280568⟩,
  ⟨4029184,4280487⟩,
  ⟨4029099,4280406⟩,
  ⟨4029013,4280325⟩,
  ⟨4028928,4280244⟩,
  ⟨4028843,4280164⟩,
  ⟨4028757,4280083⟩,
  ⟨4028672,4280002⟩,
  ⟨4028587,4279921⟩,
  ⟨4028501,4279841⟩,
  ⟨4028416,4279760⟩,
  ⟨4028331,4279679⟩,
  ⟨4028246,4279599⟩,
  ⟨4028160,4279518⟩,
  ⟨4028075,4279437⟩,
  ⟨4027990,4279357⟩,
  ⟨4027905,4279276⟩,
  ⟨4027820,4279195⟩,
  ⟨4027734,4279115⟩,
  ⟨4027649,4279034⟩,
  ⟨4027564,4278954⟩,
  ⟨4027479,4278873⟩,
  ⟨4027394,4278793⟩,
  ⟨4027309,4278712⟩,
  ⟨4027224,4278631⟩,
  ⟨4027139,4278551⟩,
  ⟨4027054,4278470⟩,
  ⟨4026968,4278390⟩,
  ⟨4026883,4278310⟩,
  ⟨4026798,4278229⟩
]

theorem screenB536700Block05504_05536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05504 screenB536700Boundary05536 screenB536700Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5504 screenB536700Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05536_05568 : List CellEndpoint := [
  ⟨4026713,4278149⟩,
  ⟨4026628,4278068⟩,
  ⟨4026543,4277988⟩,
  ⟨4026459,4277907⟩,
  ⟨4026374,4277827⟩,
  ⟨4026289,4277747⟩,
  ⟨4026204,4277666⟩,
  ⟨4026119,4277586⟩,
  ⟨4026034,4277506⟩,
  ⟨4025949,4277425⟩,
  ⟨4025864,4277345⟩,
  ⟨4025779,4277265⟩,
  ⟨4025694,4277184⟩,
  ⟨4025610,4277104⟩,
  ⟨4025525,4277024⟩,
  ⟨4025440,4276944⟩,
  ⟨4025355,4276863⟩,
  ⟨4025270,4276783⟩,
  ⟨4025186,4276703⟩,
  ⟨4025101,4276623⟩,
  ⟨4025016,4276543⟩,
  ⟨4024931,4276462⟩,
  ⟨4024847,4276382⟩,
  ⟨4024762,4276302⟩,
  ⟨4024677,4276222⟩,
  ⟨4024593,4276142⟩,
  ⟨4024508,4276062⟩,
  ⟨4024423,4275982⟩,
  ⟨4024339,4275902⟩,
  ⟨4024254,4275822⟩,
  ⟨4024170,4275741⟩,
  ⟨4024085,4275661⟩
]

theorem screenB536700Block05536_05568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05536 screenB536700Boundary05568 screenB536700Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5536 screenB536700Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05568_05600 : List CellEndpoint := [
  ⟨4024000,4275581⟩,
  ⟨4023916,4275501⟩,
  ⟨4023831,4275421⟩,
  ⟨4023747,4275341⟩,
  ⟨4023662,4275261⟩,
  ⟨4023578,4275181⟩,
  ⟨4023493,4275102⟩,
  ⟨4023409,4275022⟩,
  ⟨4023324,4274942⟩,
  ⟨4023240,4274862⟩,
  ⟨4023155,4274782⟩,
  ⟨4023071,4274702⟩,
  ⟨4022987,4274622⟩,
  ⟨4022902,4274542⟩,
  ⟨4022818,4274462⟩,
  ⟨4022733,4274383⟩,
  ⟨4022649,4274303⟩,
  ⟨4022565,4274223⟩,
  ⟨4022480,4274143⟩,
  ⟨4022396,4274063⟩,
  ⟨4022312,4273984⟩,
  ⟨4022228,4273904⟩,
  ⟨4022143,4273824⟩,
  ⟨4022059,4273744⟩,
  ⟨4021975,4273665⟩,
  ⟨4021891,4273585⟩,
  ⟨4021806,4273505⟩,
  ⟨4021722,4273426⟩,
  ⟨4021638,4273346⟩,
  ⟨4021554,4273266⟩,
  ⟨4021470,4273187⟩,
  ⟨4021385,4273107⟩
]

theorem screenB536700Block05568_05600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05568 screenB536700Boundary05600 screenB536700Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5568 screenB536700Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05600_05632 : List CellEndpoint := [
  ⟨4021301,4273027⟩,
  ⟨4021217,4272948⟩,
  ⟨4021133,4272868⟩,
  ⟨4021049,4272789⟩,
  ⟨4020965,4272709⟩,
  ⟨4020881,4272630⟩,
  ⟨4020797,4272550⟩,
  ⟨4020713,4272471⟩,
  ⟨4020629,4272391⟩,
  ⟨4020545,4272312⟩,
  ⟨4020461,4272232⟩,
  ⟨4020377,4272153⟩,
  ⟨4020293,4272073⟩,
  ⟨4020209,4271994⟩,
  ⟨4020125,4271914⟩,
  ⟨4020041,4271835⟩,
  ⟨4019957,4271755⟩,
  ⟨4019873,4271676⟩,
  ⟨4019789,4271597⟩,
  ⟨4019705,4271517⟩,
  ⟨4019621,4271438⟩,
  ⟨4019537,4271359⟩,
  ⟨4019454,4271279⟩,
  ⟨4019370,4271200⟩,
  ⟨4019286,4271121⟩,
  ⟨4019202,4271041⟩,
  ⟨4019118,4270962⟩,
  ⟨4019035,4270883⟩,
  ⟨4018951,4270804⟩,
  ⟨4018867,4270724⟩,
  ⟨4018783,4270645⟩,
  ⟨4018700,4270566⟩
]

theorem screenB536700Block05600_05632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05600 screenB536700Boundary05632 screenB536700Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5600 screenB536700Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05632_05664 : List CellEndpoint := [
  ⟨4018616,4270487⟩,
  ⟨4018532,4270408⟩,
  ⟨4018448,4270328⟩,
  ⟨4018365,4270249⟩,
  ⟨4018281,4270170⟩,
  ⟨4018197,4270091⟩,
  ⟨4018114,4270012⟩,
  ⟨4018030,4269933⟩,
  ⟨4017947,4269854⟩,
  ⟨4017863,4269774⟩,
  ⟨4017779,4269695⟩,
  ⟨4017696,4269616⟩,
  ⟨4017612,4269537⟩,
  ⟨4017529,4269458⟩,
  ⟨4017445,4269379⟩,
  ⟨4017362,4269300⟩,
  ⟨4017278,4269221⟩,
  ⟨4017195,4269142⟩,
  ⟨4017111,4269063⟩,
  ⟨4017028,4268984⟩,
  ⟨4016944,4268905⟩,
  ⟨4016861,4268826⟩,
  ⟨4016777,4268748⟩,
  ⟨4016694,4268669⟩,
  ⟨4016611,4268590⟩,
  ⟨4016527,4268511⟩,
  ⟨4016444,4268432⟩,
  ⟨4016361,4268353⟩,
  ⟨4016277,4268274⟩,
  ⟨4016194,4268195⟩,
  ⟨4016111,4268117⟩,
  ⟨4016027,4268038⟩
]

theorem screenB536700Block05632_05664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05632 screenB536700Boundary05664 screenB536700Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5632 screenB536700Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05664_05696 : List CellEndpoint := [
  ⟨4015944,4267959⟩,
  ⟨4015861,4267880⟩,
  ⟨4015777,4267801⟩,
  ⟨4015694,4267723⟩,
  ⟨4015611,4267644⟩,
  ⟨4015528,4267565⟩,
  ⟨4015444,4267487⟩,
  ⟨4015361,4267408⟩,
  ⟨4015278,4267329⟩,
  ⟨4015195,4267250⟩,
  ⟨4015112,4267172⟩,
  ⟨4015029,4267093⟩,
  ⟨4014945,4267014⟩,
  ⟨4014862,4266936⟩,
  ⟨4014779,4266857⟩,
  ⟨4014696,4266779⟩,
  ⟨4014613,4266700⟩,
  ⟨4014530,4266621⟩,
  ⟨4014447,4266543⟩,
  ⟨4014364,4266464⟩,
  ⟨4014281,4266386⟩,
  ⟨4014198,4266307⟩,
  ⟨4014115,4266229⟩,
  ⟨4014032,4266150⟩,
  ⟨4013949,4266072⟩,
  ⟨4013866,4265993⟩,
  ⟨4013783,4265915⟩,
  ⟨4013700,4265836⟩,
  ⟨4013617,4265758⟩,
  ⟨4013534,4265679⟩,
  ⟨4013451,4265601⟩,
  ⟨4013368,4265523⟩
]

theorem screenB536700Block05664_05696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05664 screenB536700Boundary05696 screenB536700Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5664 screenB536700Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05696_05728 : List CellEndpoint := [
  ⟨4013285,4265444⟩,
  ⟨4013203,4265366⟩,
  ⟨4013120,4265287⟩,
  ⟨4013037,4265209⟩,
  ⟨4012954,4265131⟩,
  ⟨4012871,4265052⟩,
  ⟨4012788,4264974⟩,
  ⟨4012706,4264896⟩,
  ⟨4012623,4264817⟩,
  ⟨4012540,4264739⟩,
  ⟨4012457,4264661⟩,
  ⟨4012375,4264583⟩,
  ⟨4012292,4264504⟩,
  ⟨4012209,4264426⟩,
  ⟨4012126,4264348⟩,
  ⟨4012044,4264270⟩,
  ⟨4011961,4264192⟩,
  ⟨4011878,4264113⟩,
  ⟨4011796,4264035⟩,
  ⟨4011713,4263957⟩,
  ⟨4011631,4263879⟩,
  ⟨4011548,4263801⟩,
  ⟨4011465,4263723⟩,
  ⟨4011383,4263645⟩,
  ⟨4011300,4263566⟩,
  ⟨4011218,4263488⟩,
  ⟨4011135,4263410⟩,
  ⟨4011053,4263332⟩,
  ⟨4010970,4263254⟩,
  ⟨4010888,4263176⟩,
  ⟨4010805,4263098⟩,
  ⟨4010723,4263020⟩
]

theorem screenB536700Block05696_05728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05696 screenB536700Boundary05728 screenB536700Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5696 screenB536700Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05728_05760 : List CellEndpoint := [
  ⟨4010640,4262942⟩,
  ⟨4010558,4262864⟩,
  ⟨4010475,4262786⟩,
  ⟨4010393,4262708⟩,
  ⟨4010310,4262630⟩,
  ⟨4010228,4262552⟩,
  ⟨4010146,4262474⟩,
  ⟨4010063,4262396⟩,
  ⟨4009981,4262319⟩,
  ⟨4009899,4262241⟩,
  ⟨4009816,4262163⟩,
  ⟨4009734,4262085⟩,
  ⟨4009652,4262007⟩,
  ⟨4009569,4261929⟩,
  ⟨4009487,4261851⟩,
  ⟨4009405,4261774⟩,
  ⟨4009322,4261696⟩,
  ⟨4009240,4261618⟩,
  ⟨4009158,4261540⟩,
  ⟨4009076,4261462⟩,
  ⟨4008994,4261385⟩,
  ⟨4008911,4261307⟩,
  ⟨4008829,4261229⟩,
  ⟨4008747,4261152⟩,
  ⟨4008665,4261074⟩,
  ⟨4008583,4260996⟩,
  ⟨4008501,4260918⟩,
  ⟨4008418,4260841⟩,
  ⟨4008336,4260763⟩,
  ⟨4008254,4260685⟩,
  ⟨4008172,4260608⟩,
  ⟨4008090,4260530⟩
]

theorem screenB536700Block05728_05760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05728 screenB536700Boundary05760 screenB536700Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5728 screenB536700Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05760_05792 : List CellEndpoint := [
  ⟨4008008,4260453⟩,
  ⟨4007926,4260375⟩,
  ⟨4007844,4260297⟩,
  ⟨4007762,4260220⟩,
  ⟨4007680,4260142⟩,
  ⟨4007598,4260065⟩,
  ⟨4007516,4259987⟩,
  ⟨4007434,4259910⟩,
  ⟨4007352,4259832⟩,
  ⟨4007270,4259755⟩,
  ⟨4007188,4259677⟩,
  ⟨4007106,4259600⟩,
  ⟨4007024,4259522⟩,
  ⟨4006942,4259445⟩,
  ⟨4006860,4259367⟩,
  ⟨4006779,4259290⟩,
  ⟨4006697,4259213⟩,
  ⟨4006615,4259135⟩,
  ⟨4006533,4259058⟩,
  ⟨4006451,4258980⟩,
  ⟨4006369,4258903⟩,
  ⟨4006288,4258826⟩,
  ⟨4006206,4258748⟩,
  ⟨4006124,4258671⟩,
  ⟨4006042,4258594⟩,
  ⟨4005961,4258516⟩,
  ⟨4005879,4258439⟩,
  ⟨4005797,4258362⟩,
  ⟨4005715,4258285⟩,
  ⟨4005634,4258207⟩,
  ⟨4005552,4258130⟩,
  ⟨4005470,4258053⟩
]

theorem screenB536700Block05760_05792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05760 screenB536700Boundary05792 screenB536700Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5760 screenB536700Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05792_05824 : List CellEndpoint := [
  ⟨4005389,4257976⟩,
  ⟨4005307,4257898⟩,
  ⟨4005225,4257821⟩,
  ⟨4005144,4257744⟩,
  ⟨4005062,4257667⟩,
  ⟨4004981,4257590⟩,
  ⟨4004899,4257513⟩,
  ⟨4004818,4257435⟩,
  ⟨4004736,4257358⟩,
  ⟨4004654,4257281⟩,
  ⟨4004573,4257204⟩,
  ⟨4004491,4257127⟩,
  ⟨4004410,4257050⟩,
  ⟨4004328,4256973⟩,
  ⟨4004247,4256896⟩,
  ⟨4004165,4256819⟩,
  ⟨4004084,4256742⟩,
  ⟨4004003,4256665⟩,
  ⟨4003921,4256588⟩,
  ⟨4003840,4256511⟩,
  ⟨4003758,4256434⟩,
  ⟨4003677,4256357⟩,
  ⟨4003596,4256280⟩,
  ⟨4003514,4256203⟩,
  ⟨4003433,4256126⟩,
  ⟨4003351,4256049⟩,
  ⟨4003270,4255972⟩,
  ⟨4003189,4255895⟩,
  ⟨4003108,4255818⟩,
  ⟨4003026,4255741⟩,
  ⟨4002945,4255665⟩,
  ⟨4002864,4255588⟩
]

theorem screenB536700Block05792_05824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05792 screenB536700Boundary05824 screenB536700Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5792 screenB536700Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05824_05856 : List CellEndpoint := [
  ⟨4002782,4255511⟩,
  ⟨4002701,4255434⟩,
  ⟨4002620,4255357⟩,
  ⟨4002539,4255281⟩,
  ⟨4002458,4255204⟩,
  ⟨4002376,4255127⟩,
  ⟨4002295,4255050⟩,
  ⟨4002214,4254973⟩,
  ⟨4002133,4254897⟩,
  ⟨4002052,4254820⟩,
  ⟨4001971,4254743⟩,
  ⟨4001889,4254667⟩,
  ⟨4001808,4254590⟩,
  ⟨4001727,4254513⟩,
  ⟨4001646,4254437⟩,
  ⟨4001565,4254360⟩,
  ⟨4001484,4254283⟩,
  ⟨4001403,4254207⟩,
  ⟨4001322,4254130⟩,
  ⟨4001241,4254053⟩,
  ⟨4001160,4253977⟩,
  ⟨4001079,4253900⟩,
  ⟨4000998,4253824⟩,
  ⟨4000917,4253747⟩,
  ⟨4000836,4253670⟩,
  ⟨4000755,4253594⟩,
  ⟨4000674,4253517⟩,
  ⟨4000593,4253441⟩,
  ⟨4000512,4253364⟩,
  ⟨4000431,4253288⟩,
  ⟨4000350,4253211⟩,
  ⟨4000270,4253135⟩
]

theorem screenB536700Block05824_05856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05824 screenB536700Boundary05856 screenB536700Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5824 screenB536700Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05856_05888 : List CellEndpoint := [
  ⟨4000189,4253059⟩,
  ⟨4000108,4252982⟩,
  ⟨4000027,4252906⟩,
  ⟨3999946,4252829⟩,
  ⟨3999865,4252753⟩,
  ⟨3999785,4252676⟩,
  ⟨3999704,4252600⟩,
  ⟨3999623,4252524⟩,
  ⟨3999542,4252447⟩,
  ⟨3999462,4252371⟩,
  ⟨3999381,4252295⟩,
  ⟨3999300,4252218⟩,
  ⟨3999219,4252142⟩,
  ⟨3999139,4252066⟩,
  ⟨3999058,4251989⟩,
  ⟨3998977,4251913⟩,
  ⟨3998897,4251837⟩,
  ⟨3998816,4251761⟩,
  ⟨3998735,4251684⟩,
  ⟨3998655,4251608⟩,
  ⟨3998574,4251532⟩,
  ⟨3998493,4251456⟩,
  ⟨3998413,4251379⟩,
  ⟨3998332,4251303⟩,
  ⟨3998252,4251227⟩,
  ⟨3998171,4251151⟩,
  ⟨3998091,4251075⟩,
  ⟨3998010,4250999⟩,
  ⟨3997930,4250923⟩,
  ⟨3997849,4250846⟩,
  ⟨3997769,4250770⟩,
  ⟨3997688,4250694⟩
]

theorem screenB536700Block05856_05888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05856 screenB536700Boundary05888 screenB536700Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5856 screenB536700Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05888_05920 : List CellEndpoint := [
  ⟨3997608,4250618⟩,
  ⟨3997527,4250542⟩,
  ⟨3997447,4250466⟩,
  ⟨3997366,4250390⟩,
  ⟨3997286,4250314⟩,
  ⟨3997205,4250238⟩,
  ⟨3997125,4250162⟩,
  ⟨3997045,4250086⟩,
  ⟨3996964,4250010⟩,
  ⟨3996884,4249934⟩,
  ⟨3996804,4249858⟩,
  ⟨3996723,4249782⟩,
  ⟨3996643,4249706⟩,
  ⟨3996563,4249630⟩,
  ⟨3996482,4249554⟩,
  ⟨3996402,4249478⟩,
  ⟨3996322,4249402⟩,
  ⟨3996241,4249327⟩,
  ⟨3996161,4249251⟩,
  ⟨3996081,4249175⟩,
  ⟨3996001,4249099⟩,
  ⟨3995920,4249023⟩,
  ⟨3995840,4248947⟩,
  ⟨3995760,4248872⟩,
  ⟨3995680,4248796⟩,
  ⟨3995600,4248720⟩,
  ⟨3995520,4248644⟩,
  ⟨3995439,4248568⟩,
  ⟨3995359,4248493⟩,
  ⟨3995279,4248417⟩,
  ⟨3995199,4248341⟩,
  ⟨3995119,4248265⟩
]

theorem screenB536700Block05888_05920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05888 screenB536700Boundary05920 screenB536700Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5888 screenB536700Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05920_05952 : List CellEndpoint := [
  ⟨3995039,4248190⟩,
  ⟨3994959,4248114⟩,
  ⟨3994879,4248038⟩,
  ⟨3994799,4247963⟩,
  ⟨3994719,4247887⟩,
  ⟨3994639,4247811⟩,
  ⟨3994559,4247736⟩,
  ⟨3994479,4247660⟩,
  ⟨3994399,4247584⟩,
  ⟨3994319,4247509⟩,
  ⟨3994239,4247433⟩,
  ⟨3994159,4247358⟩,
  ⟨3994079,4247282⟩,
  ⟨3993999,4247207⟩,
  ⟨3993919,4247131⟩,
  ⟨3993839,4247056⟩,
  ⟨3993759,4246980⟩,
  ⟨3993679,4246904⟩,
  ⟨3993599,4246829⟩,
  ⟨3993520,4246753⟩,
  ⟨3993440,4246678⟩,
  ⟨3993360,4246603⟩,
  ⟨3993280,4246527⟩,
  ⟨3993200,4246452⟩,
  ⟨3993120,4246376⟩,
  ⟨3993041,4246301⟩,
  ⟨3992961,4246225⟩,
  ⟨3992881,4246150⟩,
  ⟨3992801,4246075⟩,
  ⟨3992722,4245999⟩,
  ⟨3992642,4245924⟩,
  ⟨3992562,4245849⟩
]

theorem screenB536700Block05920_05952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05920 screenB536700Boundary05952 screenB536700Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5920 screenB536700Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05952_05984 : List CellEndpoint := [
  ⟨3992482,4245773⟩,
  ⟨3992403,4245698⟩,
  ⟨3992323,4245623⟩,
  ⟨3992243,4245547⟩,
  ⟨3992164,4245472⟩,
  ⟨3992084,4245397⟩,
  ⟨3992005,4245321⟩,
  ⟨3991925,4245246⟩,
  ⟨3991845,4245171⟩,
  ⟨3991766,4245096⟩,
  ⟨3991686,4245020⟩,
  ⟨3991607,4244945⟩,
  ⟨3991527,4244870⟩,
  ⟨3991447,4244795⟩,
  ⟨3991368,4244720⟩,
  ⟨3991288,4244644⟩,
  ⟨3991209,4244569⟩,
  ⟨3991129,4244494⟩,
  ⟨3991050,4244419⟩,
  ⟨3990970,4244344⟩,
  ⟨3990891,4244269⟩,
  ⟨3990811,4244194⟩,
  ⟨3990732,4244119⟩,
  ⟨3990653,4244044⟩,
  ⟨3990573,4243968⟩,
  ⟨3990494,4243893⟩,
  ⟨3990414,4243818⟩,
  ⟨3990335,4243743⟩,
  ⟨3990256,4243668⟩,
  ⟨3990176,4243593⟩,
  ⟨3990097,4243518⟩,
  ⟨3990018,4243443⟩
]

theorem screenB536700Block05952_05984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05952 screenB536700Boundary05984 screenB536700Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5952 screenB536700Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05984_06016 : List CellEndpoint := [
  ⟨3989938,4243368⟩,
  ⟨3989859,4243293⟩,
  ⟨3989780,4243218⟩,
  ⟨3989700,4243143⟩,
  ⟨3989621,4243069⟩,
  ⟨3989542,4242994⟩,
  ⟨3989463,4242919⟩,
  ⟨3989383,4242844⟩,
  ⟨3989304,4242769⟩,
  ⟨3989225,4242694⟩,
  ⟨3989146,4242619⟩,
  ⟨3989066,4242544⟩,
  ⟨3988987,4242470⟩,
  ⟨3988908,4242395⟩,
  ⟨3988829,4242320⟩,
  ⟨3988750,4242245⟩,
  ⟨3988671,4242170⟩,
  ⟨3988591,4242095⟩,
  ⟨3988512,4242021⟩,
  ⟨3988433,4241946⟩,
  ⟨3988354,4241871⟩,
  ⟨3988275,4241796⟩,
  ⟨3988196,4241722⟩,
  ⟨3988117,4241647⟩,
  ⟨3988038,4241572⟩,
  ⟨3987959,4241498⟩,
  ⟨3987880,4241423⟩,
  ⟨3987801,4241348⟩,
  ⟨3987722,4241274⟩,
  ⟨3987643,4241199⟩,
  ⟨3987564,4241124⟩,
  ⟨3987485,4241050⟩
]

theorem screenB536700Block05984_06016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05984 screenB536700Boundary06016 screenB536700Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5984 screenB536700Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06016_06048 : List CellEndpoint := [
  ⟨3987406,4240975⟩,
  ⟨3987327,4240900⟩,
  ⟨3987248,4240826⟩,
  ⟨3987169,4240751⟩,
  ⟨3987090,4240677⟩,
  ⟨3987011,4240602⟩,
  ⟨3986933,4240528⟩,
  ⟨3986854,4240453⟩,
  ⟨3986775,4240379⟩,
  ⟨3986696,4240304⟩,
  ⟨3986617,4240230⟩,
  ⟨3986538,4240155⟩,
  ⟨3986459,4240081⟩,
  ⟨3986381,4240006⟩,
  ⟨3986302,4239932⟩,
  ⟨3986223,4239857⟩,
  ⟨3986144,4239783⟩,
  ⟨3986066,4239708⟩,
  ⟨3985987,4239634⟩,
  ⟨3985908,4239560⟩,
  ⟨3985829,4239485⟩,
  ⟨3985751,4239411⟩,
  ⟨3985672,4239336⟩,
  ⟨3985593,4239262⟩,
  ⟨3985515,4239188⟩,
  ⟨3985436,4239113⟩,
  ⟨3985357,4239039⟩,
  ⟨3985279,4238965⟩,
  ⟨3985200,4238890⟩,
  ⟨3985121,4238816⟩,
  ⟨3985043,4238742⟩,
  ⟨3984964,4238668⟩
]

theorem screenB536700Block06016_06048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06016 screenB536700Boundary06048 screenB536700Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6016 screenB536700Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06048_06080 : List CellEndpoint := [
  ⟨3984886,4238593⟩,
  ⟨3984807,4238519⟩,
  ⟨3984729,4238445⟩,
  ⟨3984650,4238371⟩,
  ⟨3984571,4238296⟩,
  ⟨3984493,4238222⟩,
  ⟨3984414,4238148⟩,
  ⟨3984336,4238074⟩,
  ⟨3984257,4238000⟩,
  ⟨3984179,4237925⟩,
  ⟨3984101,4237851⟩,
  ⟨3984022,4237777⟩,
  ⟨3983944,4237703⟩,
  ⟨3983865,4237629⟩,
  ⟨3983787,4237555⟩,
  ⟨3983708,4237481⟩,
  ⟨3983630,4237407⟩,
  ⟨3983552,4237333⟩,
  ⟨3983473,4237259⟩,
  ⟨3983395,4237184⟩,
  ⟨3983316,4237110⟩,
  ⟨3983238,4237036⟩,
  ⟨3983160,4236962⟩,
  ⟨3983081,4236888⟩,
  ⟨3983003,4236814⟩,
  ⟨3982925,4236740⟩,
  ⟨3982847,4236666⟩,
  ⟨3982768,4236593⟩,
  ⟨3982690,4236519⟩,
  ⟨3982612,4236445⟩,
  ⟨3982534,4236371⟩,
  ⟨3982455,4236297⟩
]

theorem screenB536700Block06048_06080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06048 screenB536700Boundary06080 screenB536700Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6048 screenB536700Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06080_06112 : List CellEndpoint := [
  ⟨3982377,4236223⟩,
  ⟨3982299,4236149⟩,
  ⟨3982221,4236075⟩,
  ⟨3982143,4236001⟩,
  ⟨3982064,4235927⟩,
  ⟨3981986,4235854⟩,
  ⟨3981908,4235780⟩,
  ⟨3981830,4235706⟩,
  ⟨3981752,4235632⟩,
  ⟨3981674,4235558⟩,
  ⟨3981596,4235484⟩,
  ⟨3981518,4235411⟩,
  ⟨3981439,4235337⟩,
  ⟨3981361,4235263⟩,
  ⟨3981283,4235189⟩,
  ⟨3981205,4235116⟩,
  ⟨3981127,4235042⟩,
  ⟨3981049,4234968⟩,
  ⟨3980971,4234894⟩,
  ⟨3980893,4234821⟩,
  ⟨3980815,4234747⟩,
  ⟨3980737,4234673⟩,
  ⟨3980659,4234600⟩,
  ⟨3980581,4234526⟩,
  ⟨3980503,4234452⟩,
  ⟨3980425,4234379⟩,
  ⟨3980348,4234305⟩,
  ⟨3980270,4234232⟩,
  ⟨3980192,4234158⟩,
  ⟨3980114,4234084⟩,
  ⟨3980036,4234011⟩,
  ⟨3979958,4233937⟩
]

theorem screenB536700Block06080_06112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06080 screenB536700Boundary06112 screenB536700Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6080 screenB536700Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06112_06144 : List CellEndpoint := [
  ⟨3979880,4233864⟩,
  ⟨3979802,4233790⟩,
  ⟨3979725,4233717⟩,
  ⟨3979647,4233643⟩,
  ⟨3979569,4233570⟩,
  ⟨3979491,4233496⟩,
  ⟨3979413,4233423⟩,
  ⟨3979336,4233349⟩,
  ⟨3979258,4233276⟩,
  ⟨3979180,4233202⟩,
  ⟨3979102,4233129⟩,
  ⟨3979025,4233055⟩,
  ⟨3978947,4232982⟩,
  ⟨3978869,4232908⟩,
  ⟨3978791,4232835⟩,
  ⟨3978714,4232762⟩,
  ⟨3978636,4232688⟩,
  ⟨3978558,4232615⟩,
  ⟨3978481,4232542⟩,
  ⟨3978403,4232468⟩,
  ⟨3978326,4232395⟩,
  ⟨3978248,4232322⟩,
  ⟨3978170,4232248⟩,
  ⟨3978093,4232175⟩,
  ⟨3978015,4232102⟩,
  ⟨3977938,4232028⟩,
  ⟨3977860,4231955⟩,
  ⟨3977782,4231882⟩,
  ⟨3977705,4231809⟩,
  ⟨3977627,4231735⟩,
  ⟨3977550,4231662⟩,
  ⟨3977472,4231589⟩
]

theorem screenB536700Block06112_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06112 screenB536700Boundary06144 screenB536700Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6112 screenB536700Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05120_05184 : List CellEndpoint := screenB536700Rows05120_05152++screenB536700Rows05152_05184
theorem screenB536700Block05120_05184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary05184 screenB536700Rows05120_05184 :=
  screenB536700Block05120_05152.append screenB536700Block05152_05184

def screenB536700Rows05184_05248 : List CellEndpoint := screenB536700Rows05184_05216++screenB536700Rows05216_05248
theorem screenB536700Block05184_05248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05184 screenB536700Boundary05248 screenB536700Rows05184_05248 :=
  screenB536700Block05184_05216.append screenB536700Block05216_05248

def screenB536700Rows05120_05248 : List CellEndpoint := screenB536700Rows05120_05184++screenB536700Rows05184_05248
theorem screenB536700Block05120_05248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary05248 screenB536700Rows05120_05248 :=
  screenB536700Block05120_05184.append screenB536700Block05184_05248

def screenB536700Rows05248_05312 : List CellEndpoint := screenB536700Rows05248_05280++screenB536700Rows05280_05312
theorem screenB536700Block05248_05312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05248 screenB536700Boundary05312 screenB536700Rows05248_05312 :=
  screenB536700Block05248_05280.append screenB536700Block05280_05312

def screenB536700Rows05312_05376 : List CellEndpoint := screenB536700Rows05312_05344++screenB536700Rows05344_05376
theorem screenB536700Block05312_05376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05312 screenB536700Boundary05376 screenB536700Rows05312_05376 :=
  screenB536700Block05312_05344.append screenB536700Block05344_05376

def screenB536700Rows05248_05376 : List CellEndpoint := screenB536700Rows05248_05312++screenB536700Rows05312_05376
theorem screenB536700Block05248_05376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05248 screenB536700Boundary05376 screenB536700Rows05248_05376 :=
  screenB536700Block05248_05312.append screenB536700Block05312_05376

def screenB536700Rows05120_05376 : List CellEndpoint := screenB536700Rows05120_05248++screenB536700Rows05248_05376
theorem screenB536700Block05120_05376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary05376 screenB536700Rows05120_05376 :=
  screenB536700Block05120_05248.append screenB536700Block05248_05376

def screenB536700Rows05376_05440 : List CellEndpoint := screenB536700Rows05376_05408++screenB536700Rows05408_05440
theorem screenB536700Block05376_05440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05376 screenB536700Boundary05440 screenB536700Rows05376_05440 :=
  screenB536700Block05376_05408.append screenB536700Block05408_05440

def screenB536700Rows05440_05504 : List CellEndpoint := screenB536700Rows05440_05472++screenB536700Rows05472_05504
theorem screenB536700Block05440_05504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05440 screenB536700Boundary05504 screenB536700Rows05440_05504 :=
  screenB536700Block05440_05472.append screenB536700Block05472_05504

def screenB536700Rows05376_05504 : List CellEndpoint := screenB536700Rows05376_05440++screenB536700Rows05440_05504
theorem screenB536700Block05376_05504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05376 screenB536700Boundary05504 screenB536700Rows05376_05504 :=
  screenB536700Block05376_05440.append screenB536700Block05440_05504

def screenB536700Rows05504_05568 : List CellEndpoint := screenB536700Rows05504_05536++screenB536700Rows05536_05568
theorem screenB536700Block05504_05568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05504 screenB536700Boundary05568 screenB536700Rows05504_05568 :=
  screenB536700Block05504_05536.append screenB536700Block05536_05568

def screenB536700Rows05568_05632 : List CellEndpoint := screenB536700Rows05568_05600++screenB536700Rows05600_05632
theorem screenB536700Block05568_05632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05568 screenB536700Boundary05632 screenB536700Rows05568_05632 :=
  screenB536700Block05568_05600.append screenB536700Block05600_05632

def screenB536700Rows05504_05632 : List CellEndpoint := screenB536700Rows05504_05568++screenB536700Rows05568_05632
theorem screenB536700Block05504_05632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05504 screenB536700Boundary05632 screenB536700Rows05504_05632 :=
  screenB536700Block05504_05568.append screenB536700Block05568_05632

def screenB536700Rows05376_05632 : List CellEndpoint := screenB536700Rows05376_05504++screenB536700Rows05504_05632
theorem screenB536700Block05376_05632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05376 screenB536700Boundary05632 screenB536700Rows05376_05632 :=
  screenB536700Block05376_05504.append screenB536700Block05504_05632

def screenB536700Rows05120_05632 : List CellEndpoint := screenB536700Rows05120_05376++screenB536700Rows05376_05632
theorem screenB536700Block05120_05632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary05632 screenB536700Rows05120_05632 :=
  screenB536700Block05120_05376.append screenB536700Block05376_05632

def screenB536700Rows05632_05696 : List CellEndpoint := screenB536700Rows05632_05664++screenB536700Rows05664_05696
theorem screenB536700Block05632_05696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05632 screenB536700Boundary05696 screenB536700Rows05632_05696 :=
  screenB536700Block05632_05664.append screenB536700Block05664_05696

def screenB536700Rows05696_05760 : List CellEndpoint := screenB536700Rows05696_05728++screenB536700Rows05728_05760
theorem screenB536700Block05696_05760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05696 screenB536700Boundary05760 screenB536700Rows05696_05760 :=
  screenB536700Block05696_05728.append screenB536700Block05728_05760

def screenB536700Rows05632_05760 : List CellEndpoint := screenB536700Rows05632_05696++screenB536700Rows05696_05760
theorem screenB536700Block05632_05760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05632 screenB536700Boundary05760 screenB536700Rows05632_05760 :=
  screenB536700Block05632_05696.append screenB536700Block05696_05760

def screenB536700Rows05760_05824 : List CellEndpoint := screenB536700Rows05760_05792++screenB536700Rows05792_05824
theorem screenB536700Block05760_05824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05760 screenB536700Boundary05824 screenB536700Rows05760_05824 :=
  screenB536700Block05760_05792.append screenB536700Block05792_05824

def screenB536700Rows05824_05888 : List CellEndpoint := screenB536700Rows05824_05856++screenB536700Rows05856_05888
theorem screenB536700Block05824_05888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05824 screenB536700Boundary05888 screenB536700Rows05824_05888 :=
  screenB536700Block05824_05856.append screenB536700Block05856_05888

def screenB536700Rows05760_05888 : List CellEndpoint := screenB536700Rows05760_05824++screenB536700Rows05824_05888
theorem screenB536700Block05760_05888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05760 screenB536700Boundary05888 screenB536700Rows05760_05888 :=
  screenB536700Block05760_05824.append screenB536700Block05824_05888

def screenB536700Rows05632_05888 : List CellEndpoint := screenB536700Rows05632_05760++screenB536700Rows05760_05888
theorem screenB536700Block05632_05888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05632 screenB536700Boundary05888 screenB536700Rows05632_05888 :=
  screenB536700Block05632_05760.append screenB536700Block05760_05888

def screenB536700Rows05888_05952 : List CellEndpoint := screenB536700Rows05888_05920++screenB536700Rows05920_05952
theorem screenB536700Block05888_05952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05888 screenB536700Boundary05952 screenB536700Rows05888_05952 :=
  screenB536700Block05888_05920.append screenB536700Block05920_05952

def screenB536700Rows05952_06016 : List CellEndpoint := screenB536700Rows05952_05984++screenB536700Rows05984_06016
theorem screenB536700Block05952_06016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05952 screenB536700Boundary06016 screenB536700Rows05952_06016 :=
  screenB536700Block05952_05984.append screenB536700Block05984_06016

def screenB536700Rows05888_06016 : List CellEndpoint := screenB536700Rows05888_05952++screenB536700Rows05952_06016
theorem screenB536700Block05888_06016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05888 screenB536700Boundary06016 screenB536700Rows05888_06016 :=
  screenB536700Block05888_05952.append screenB536700Block05952_06016

def screenB536700Rows06016_06080 : List CellEndpoint := screenB536700Rows06016_06048++screenB536700Rows06048_06080
theorem screenB536700Block06016_06080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06016 screenB536700Boundary06080 screenB536700Rows06016_06080 :=
  screenB536700Block06016_06048.append screenB536700Block06048_06080

def screenB536700Rows06080_06144 : List CellEndpoint := screenB536700Rows06080_06112++screenB536700Rows06112_06144
theorem screenB536700Block06080_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06080 screenB536700Boundary06144 screenB536700Rows06080_06144 :=
  screenB536700Block06080_06112.append screenB536700Block06112_06144

def screenB536700Rows06016_06144 : List CellEndpoint := screenB536700Rows06016_06080++screenB536700Rows06080_06144
theorem screenB536700Block06016_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06016 screenB536700Boundary06144 screenB536700Rows06016_06144 :=
  screenB536700Block06016_06080.append screenB536700Block06080_06144

def screenB536700Rows05888_06144 : List CellEndpoint := screenB536700Rows05888_06016++screenB536700Rows06016_06144
theorem screenB536700Block05888_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05888 screenB536700Boundary06144 screenB536700Rows05888_06144 :=
  screenB536700Block05888_06016.append screenB536700Block06016_06144

def screenB536700Rows05632_06144 : List CellEndpoint := screenB536700Rows05632_05888++screenB536700Rows05888_06144
theorem screenB536700Block05632_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05632 screenB536700Boundary06144 screenB536700Rows05632_06144 :=
  screenB536700Block05632_05888.append screenB536700Block05888_06144

def screenB536700Rows05120_06144 : List CellEndpoint := screenB536700Rows05120_05632++screenB536700Rows05632_06144
theorem screenB536700Block05120_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05120 screenB536700Boundary06144 screenB536700Rows05120_06144 :=
  screenB536700Block05120_05632.append screenB536700Block05632_06144

end V8.RealModel.ScreenGrid
