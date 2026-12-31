import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows05120_05152 : List CellEndpoint := [
  ⟨4067530,4316795⟩,
  ⟨4067439,4316709⟩,
  ⟨4067348,4316623⟩,
  ⟨4067257,4316537⟩,
  ⟨4067166,4316450⟩,
  ⟨4067075,4316364⟩,
  ⟨4066984,4316278⟩,
  ⟨4066893,4316192⟩,
  ⟨4066802,4316106⟩,
  ⟨4066711,4316020⟩,
  ⟨4066620,4315934⟩,
  ⟨4066529,4315847⟩,
  ⟨4066439,4315761⟩,
  ⟨4066348,4315675⟩,
  ⟨4066257,4315589⟩,
  ⟨4066166,4315503⟩,
  ⟨4066075,4315417⟩,
  ⟨4065984,4315331⟩,
  ⟨4065894,4315245⟩,
  ⟨4065803,4315159⟩,
  ⟨4065712,4315073⟩,
  ⟨4065621,4314987⟩,
  ⟨4065531,4314901⟩,
  ⟨4065440,4314815⟩,
  ⟨4065349,4314730⟩,
  ⟨4065259,4314644⟩,
  ⟨4065168,4314558⟩,
  ⟨4065077,4314472⟩,
  ⟨4064987,4314386⟩,
  ⟨4064896,4314300⟩,
  ⟨4064806,4314214⟩,
  ⟨4064715,4314129⟩
]

theorem screenB546400Block05120_05152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary05152 screenB546400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5120 screenB546400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05152_05184 : List CellEndpoint := [
  ⟨4064625,4314043⟩,
  ⟨4064534,4313957⟩,
  ⟨4064443,4313871⟩,
  ⟨4064353,4313786⟩,
  ⟨4064262,4313700⟩,
  ⟨4064172,4313614⟩,
  ⟨4064082,4313528⟩,
  ⟨4063991,4313443⟩,
  ⟨4063901,4313357⟩,
  ⟨4063810,4313272⟩,
  ⟨4063720,4313186⟩,
  ⟨4063629,4313100⟩,
  ⟨4063539,4313015⟩,
  ⟨4063449,4312929⟩,
  ⟨4063358,4312844⟩,
  ⟨4063268,4312758⟩,
  ⟨4063178,4312672⟩,
  ⟨4063088,4312587⟩,
  ⟨4062997,4312501⟩,
  ⟨4062907,4312416⟩,
  ⟨4062817,4312330⟩,
  ⟨4062727,4312245⟩,
  ⟨4062636,4312159⟩,
  ⟨4062546,4312074⟩,
  ⟨4062456,4311989⟩,
  ⟨4062366,4311903⟩,
  ⟨4062276,4311818⟩,
  ⟨4062186,4311732⟩,
  ⟨4062095,4311647⟩,
  ⟨4062005,4311562⟩,
  ⟨4061915,4311476⟩,
  ⟨4061825,4311391⟩
]

theorem screenB546400Block05152_05184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05152 screenB546400Boundary05184 screenB546400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5152 screenB546400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05184_05216 : List CellEndpoint := [
  ⟨4061735,4311306⟩,
  ⟨4061645,4311220⟩,
  ⟨4061555,4311135⟩,
  ⟨4061465,4311050⟩,
  ⟨4061375,4310965⟩,
  ⟨4061285,4310880⟩,
  ⟨4061195,4310794⟩,
  ⟨4061105,4310709⟩,
  ⟨4061015,4310624⟩,
  ⟨4060925,4310539⟩,
  ⟨4060835,4310454⟩,
  ⟨4060746,4310368⟩,
  ⟨4060656,4310283⟩,
  ⟨4060566,4310198⟩,
  ⟨4060476,4310113⟩,
  ⟨4060386,4310028⟩,
  ⟨4060296,4309943⟩,
  ⟨4060207,4309858⟩,
  ⟨4060117,4309773⟩,
  ⟨4060027,4309688⟩,
  ⟨4059937,4309603⟩,
  ⟨4059848,4309518⟩,
  ⟨4059758,4309433⟩,
  ⟨4059668,4309348⟩,
  ⟨4059578,4309263⟩,
  ⟨4059489,4309178⟩,
  ⟨4059399,4309093⟩,
  ⟨4059310,4309008⟩,
  ⟨4059220,4308923⟩,
  ⟨4059130,4308839⟩,
  ⟨4059041,4308754⟩,
  ⟨4058951,4308669⟩
]

theorem screenB546400Block05184_05216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05184 screenB546400Boundary05216 screenB546400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5184 screenB546400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05216_05248 : List CellEndpoint := [
  ⟨4058862,4308584⟩,
  ⟨4058772,4308499⟩,
  ⟨4058682,4308414⟩,
  ⟨4058593,4308330⟩,
  ⟨4058503,4308245⟩,
  ⟨4058414,4308160⟩,
  ⟨4058325,4308075⟩,
  ⟨4058235,4307991⟩,
  ⟨4058146,4307906⟩,
  ⟨4058056,4307821⟩,
  ⟨4057967,4307737⟩,
  ⟨4057877,4307652⟩,
  ⟨4057788,4307567⟩,
  ⟨4057699,4307483⟩,
  ⟨4057609,4307398⟩,
  ⟨4057520,4307313⟩,
  ⟨4057431,4307229⟩,
  ⟨4057341,4307144⟩,
  ⟨4057252,4307060⟩,
  ⟨4057163,4306975⟩,
  ⟨4057074,4306891⟩,
  ⟨4056984,4306806⟩,
  ⟨4056895,4306722⟩,
  ⟨4056806,4306637⟩,
  ⟨4056717,4306553⟩,
  ⟨4056628,4306468⟩,
  ⟨4056538,4306384⟩,
  ⟨4056449,4306299⟩,
  ⟨4056360,4306215⟩,
  ⟨4056271,4306130⟩,
  ⟨4056182,4306046⟩,
  ⟨4056093,4305962⟩
]

theorem screenB546400Block05216_05248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05216 screenB546400Boundary05248 screenB546400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5216 screenB546400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05248_05280 : List CellEndpoint := [
  ⟨4056004,4305877⟩,
  ⟨4055915,4305793⟩,
  ⟨4055826,4305709⟩,
  ⟨4055737,4305624⟩,
  ⟨4055648,4305540⟩,
  ⟨4055559,4305456⟩,
  ⟨4055470,4305371⟩,
  ⟨4055381,4305287⟩,
  ⟨4055292,4305203⟩,
  ⟨4055203,4305119⟩,
  ⟨4055114,4305034⟩,
  ⟨4055025,4304950⟩,
  ⟨4054936,4304866⟩,
  ⟨4054847,4304782⟩,
  ⟨4054758,4304698⟩,
  ⟨4054670,4304614⟩,
  ⟨4054581,4304530⟩,
  ⟨4054492,4304445⟩,
  ⟨4054403,4304361⟩,
  ⟨4054314,4304277⟩,
  ⟨4054226,4304193⟩,
  ⟨4054137,4304109⟩,
  ⟨4054048,4304025⟩,
  ⟨4053959,4303941⟩,
  ⟨4053871,4303857⟩,
  ⟨4053782,4303773⟩,
  ⟨4053693,4303689⟩,
  ⟨4053605,4303605⟩,
  ⟨4053516,4303521⟩,
  ⟨4053427,4303437⟩,
  ⟨4053339,4303353⟩,
  ⟨4053250,4303269⟩
]

theorem screenB546400Block05248_05280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05248 screenB546400Boundary05280 screenB546400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5248 screenB546400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05280_05312 : List CellEndpoint := [
  ⟨4053161,4303185⟩,
  ⟨4053073,4303102⟩,
  ⟨4052984,4303018⟩,
  ⟨4052896,4302934⟩,
  ⟨4052807,4302850⟩,
  ⟨4052719,4302766⟩,
  ⟨4052630,4302682⟩,
  ⟨4052542,4302599⟩,
  ⟨4052453,4302515⟩,
  ⟨4052365,4302431⟩,
  ⟨4052276,4302347⟩,
  ⟨4052188,4302264⟩,
  ⟨4052100,4302180⟩,
  ⟨4052011,4302096⟩,
  ⟨4051923,4302012⟩,
  ⟨4051834,4301929⟩,
  ⟨4051746,4301845⟩,
  ⟨4051658,4301761⟩,
  ⟨4051569,4301678⟩,
  ⟨4051481,4301594⟩,
  ⟨4051393,4301511⟩,
  ⟨4051305,4301427⟩,
  ⟨4051216,4301343⟩,
  ⟨4051128,4301260⟩,
  ⟨4051040,4301176⟩,
  ⟨4050952,4301093⟩,
  ⟨4050863,4301009⟩,
  ⟨4050775,4300926⟩,
  ⟨4050687,4300842⟩,
  ⟨4050599,4300759⟩,
  ⟨4050511,4300675⟩,
  ⟨4050423,4300592⟩
]

theorem screenB546400Block05280_05312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05280 screenB546400Boundary05312 screenB546400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5280 screenB546400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05312_05344 : List CellEndpoint := [
  ⟨4050335,4300508⟩,
  ⟨4050246,4300425⟩,
  ⟨4050158,4300342⟩,
  ⟨4050070,4300258⟩,
  ⟨4049982,4300175⟩,
  ⟨4049894,4300091⟩,
  ⟨4049806,4300008⟩,
  ⟨4049718,4299925⟩,
  ⟨4049630,4299841⟩,
  ⟨4049542,4299758⟩,
  ⟨4049454,4299675⟩,
  ⟨4049366,4299592⟩,
  ⟨4049278,4299508⟩,
  ⟨4049190,4299425⟩,
  ⟨4049103,4299342⟩,
  ⟨4049015,4299259⟩,
  ⟨4048927,4299175⟩,
  ⟨4048839,4299092⟩,
  ⟨4048751,4299009⟩,
  ⟨4048663,4298926⟩,
  ⟨4048575,4298843⟩,
  ⟨4048488,4298760⟩,
  ⟨4048400,4298676⟩,
  ⟨4048312,4298593⟩,
  ⟨4048224,4298510⟩,
  ⟨4048137,4298427⟩,
  ⟨4048049,4298344⟩,
  ⟨4047961,4298261⟩,
  ⟨4047873,4298178⟩,
  ⟨4047786,4298095⟩,
  ⟨4047698,4298012⟩,
  ⟨4047610,4297929⟩
]

theorem screenB546400Block05312_05344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05312 screenB546400Boundary05344 screenB546400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5312 screenB546400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05344_05376 : List CellEndpoint := [
  ⟨4047523,4297846⟩,
  ⟨4047435,4297763⟩,
  ⟨4047348,4297680⟩,
  ⟨4047260,4297597⟩,
  ⟨4047172,4297514⟩,
  ⟨4047085,4297431⟩,
  ⟨4046997,4297348⟩,
  ⟨4046910,4297265⟩,
  ⟨4046822,4297183⟩,
  ⟨4046735,4297100⟩,
  ⟨4046647,4297017⟩,
  ⟨4046560,4296934⟩,
  ⟨4046472,4296851⟩,
  ⟨4046385,4296768⟩,
  ⟨4046297,4296686⟩,
  ⟨4046210,4296603⟩,
  ⟨4046122,4296520⟩,
  ⟨4046035,4296437⟩,
  ⟨4045948,4296355⟩,
  ⟨4045860,4296272⟩,
  ⟨4045773,4296189⟩,
  ⟨4045686,4296106⟩,
  ⟨4045598,4296024⟩,
  ⟨4045511,4295941⟩,
  ⟨4045424,4295858⟩,
  ⟨4045337,4295776⟩,
  ⟨4045249,4295693⟩,
  ⟨4045162,4295611⟩,
  ⟨4045075,4295528⟩,
  ⟨4044988,4295445⟩,
  ⟨4044900,4295363⟩,
  ⟨4044813,4295280⟩
]

theorem screenB546400Block05344_05376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05344 screenB546400Boundary05376 screenB546400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5344 screenB546400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05376_05408 : List CellEndpoint := [
  ⟨4044726,4295198⟩,
  ⟨4044639,4295115⟩,
  ⟨4044552,4295033⟩,
  ⟨4044465,4294950⟩,
  ⟨4044377,4294868⟩,
  ⟨4044290,4294785⟩,
  ⟨4044203,4294703⟩,
  ⟨4044116,4294620⟩,
  ⟨4044029,4294538⟩,
  ⟨4043942,4294456⟩,
  ⟨4043855,4294373⟩,
  ⟨4043768,4294291⟩,
  ⟨4043681,4294208⟩,
  ⟨4043594,4294126⟩,
  ⟨4043507,4294044⟩,
  ⟨4043420,4293961⟩,
  ⟨4043333,4293879⟩,
  ⟨4043246,4293797⟩,
  ⟨4043159,4293715⟩,
  ⟨4043072,4293632⟩,
  ⟨4042986,4293550⟩,
  ⟨4042899,4293468⟩,
  ⟨4042812,4293386⟩,
  ⟨4042725,4293303⟩,
  ⟨4042638,4293221⟩,
  ⟨4042551,4293139⟩,
  ⟨4042465,4293057⟩,
  ⟨4042378,4292975⟩,
  ⟨4042291,4292892⟩,
  ⟨4042204,4292810⟩,
  ⟨4042117,4292728⟩,
  ⟨4042031,4292646⟩
]

theorem screenB546400Block05376_05408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05376 screenB546400Boundary05408 screenB546400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5376 screenB546400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05408_05440 : List CellEndpoint := [
  ⟨4041944,4292564⟩,
  ⟨4041857,4292482⟩,
  ⟨4041771,4292400⟩,
  ⟨4041684,4292318⟩,
  ⟨4041597,4292236⟩,
  ⟨4041511,4292154⟩,
  ⟨4041424,4292072⟩,
  ⟨4041337,4291990⟩,
  ⟨4041251,4291908⟩,
  ⟨4041164,4291826⟩,
  ⟨4041078,4291744⟩,
  ⟨4040991,4291662⟩,
  ⟨4040905,4291580⟩,
  ⟨4040818,4291498⟩,
  ⟨4040732,4291416⟩,
  ⟨4040645,4291334⟩,
  ⟨4040559,4291252⟩,
  ⟨4040472,4291170⟩,
  ⟨4040386,4291089⟩,
  ⟨4040299,4291007⟩,
  ⟨4040213,4290925⟩,
  ⟨4040126,4290843⟩,
  ⟨4040040,4290761⟩,
  ⟨4039954,4290680⟩,
  ⟨4039867,4290598⟩,
  ⟨4039781,4290516⟩,
  ⟨4039694,4290434⟩,
  ⟨4039608,4290353⟩,
  ⟨4039522,4290271⟩,
  ⟨4039436,4290189⟩,
  ⟨4039349,4290108⟩,
  ⟨4039263,4290026⟩
]

theorem screenB546400Block05408_05440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05408 screenB546400Boundary05440 screenB546400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5408 screenB546400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05440_05472 : List CellEndpoint := [
  ⟨4039177,4289944⟩,
  ⟨4039090,4289863⟩,
  ⟨4039004,4289781⟩,
  ⟨4038918,4289699⟩,
  ⟨4038832,4289618⟩,
  ⟨4038746,4289536⟩,
  ⟨4038659,4289455⟩,
  ⟨4038573,4289373⟩,
  ⟨4038487,4289291⟩,
  ⟨4038401,4289210⟩,
  ⟨4038315,4289128⟩,
  ⟨4038229,4289047⟩,
  ⟨4038143,4288965⟩,
  ⟨4038057,4288884⟩,
  ⟨4037971,4288802⟩,
  ⟨4037885,4288721⟩,
  ⟨4037799,4288640⟩,
  ⟨4037712,4288558⟩,
  ⟨4037626,4288477⟩,
  ⟨4037540,4288395⟩,
  ⟨4037455,4288314⟩,
  ⟨4037369,4288233⟩,
  ⟨4037283,4288151⟩,
  ⟨4037197,4288070⟩,
  ⟨4037111,4287988⟩,
  ⟨4037025,4287907⟩,
  ⟨4036939,4287826⟩,
  ⟨4036853,4287745⟩,
  ⟨4036767,4287663⟩,
  ⟨4036681,4287582⟩,
  ⟨4036596,4287501⟩,
  ⟨4036510,4287420⟩
]

theorem screenB546400Block05440_05472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05440 screenB546400Boundary05472 screenB546400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5440 screenB546400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05472_05504 : List CellEndpoint := [
  ⟨4036424,4287338⟩,
  ⟨4036338,4287257⟩,
  ⟨4036252,4287176⟩,
  ⟨4036167,4287095⟩,
  ⟨4036081,4287014⟩,
  ⟨4035995,4286932⟩,
  ⟨4035909,4286851⟩,
  ⟨4035824,4286770⟩,
  ⟨4035738,4286689⟩,
  ⟨4035652,4286608⟩,
  ⟨4035567,4286527⟩,
  ⟨4035481,4286446⟩,
  ⟨4035395,4286365⟩,
  ⟨4035310,4286284⟩,
  ⟨4035224,4286203⟩,
  ⟨4035138,4286122⟩,
  ⟨4035053,4286041⟩,
  ⟨4034967,4285960⟩,
  ⟨4034882,4285879⟩,
  ⟨4034796,4285798⟩,
  ⟨4034711,4285717⟩,
  ⟨4034625,4285636⟩,
  ⟨4034540,4285555⟩,
  ⟨4034454,4285474⟩,
  ⟨4034369,4285393⟩,
  ⟨4034283,4285312⟩,
  ⟨4034198,4285231⟩,
  ⟨4034112,4285150⟩,
  ⟨4034027,4285069⟩,
  ⟨4033942,4284989⟩,
  ⟨4033856,4284908⟩,
  ⟨4033771,4284827⟩
]

theorem screenB546400Block05472_05504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05472 screenB546400Boundary05504 screenB546400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5472 screenB546400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05504_05536 : List CellEndpoint := [
  ⟨4033685,4284746⟩,
  ⟨4033600,4284665⟩,
  ⟨4033515,4284585⟩,
  ⟨4033429,4284504⟩,
  ⟨4033344,4284423⟩,
  ⟨4033259,4284342⟩,
  ⟨4033174,4284262⟩,
  ⟨4033088,4284181⟩,
  ⟨4033003,4284100⟩,
  ⟨4032918,4284020⟩,
  ⟨4032833,4283939⟩,
  ⟨4032747,4283858⟩,
  ⟨4032662,4283778⟩,
  ⟨4032577,4283697⟩,
  ⟨4032492,4283616⟩,
  ⟨4032407,4283536⟩,
  ⟨4032321,4283455⟩,
  ⟨4032236,4283375⟩,
  ⟨4032151,4283294⟩,
  ⟨4032066,4283214⟩,
  ⟨4031981,4283133⟩,
  ⟨4031896,4283053⟩,
  ⟨4031811,4282972⟩,
  ⟨4031726,4282892⟩,
  ⟨4031641,4282811⟩,
  ⟨4031556,4282731⟩,
  ⟨4031471,4282650⟩,
  ⟨4031386,4282570⟩,
  ⟨4031301,4282489⟩,
  ⟨4031216,4282409⟩,
  ⟨4031131,4282328⟩,
  ⟨4031046,4282248⟩
]

theorem screenB546400Block05504_05536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05504 screenB546400Boundary05536 screenB546400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5504 screenB546400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05536_05568 : List CellEndpoint := [
  ⟨4030961,4282168⟩,
  ⟨4030876,4282087⟩,
  ⟨4030791,4282007⟩,
  ⟨4030706,4281927⟩,
  ⟨4030622,4281846⟩,
  ⟨4030537,4281766⟩,
  ⟨4030452,4281686⟩,
  ⟨4030367,4281605⟩,
  ⟨4030282,4281525⟩,
  ⟨4030197,4281445⟩,
  ⟨4030113,4281365⟩,
  ⟨4030028,4281284⟩,
  ⟨4029943,4281204⟩,
  ⟨4029858,4281124⟩,
  ⟨4029774,4281044⟩,
  ⟨4029689,4280964⟩,
  ⟨4029604,4280884⟩,
  ⟨4029519,4280803⟩,
  ⟨4029435,4280723⟩,
  ⟨4029350,4280643⟩,
  ⟨4029265,4280563⟩,
  ⟨4029181,4280483⟩,
  ⟨4029096,4280403⟩,
  ⟨4029012,4280323⟩,
  ⟨4028927,4280243⟩,
  ⟨4028842,4280163⟩,
  ⟨4028758,4280083⟩,
  ⟨4028673,4280003⟩,
  ⟨4028589,4279923⟩,
  ⟨4028504,4279843⟩,
  ⟨4028420,4279763⟩,
  ⟨4028335,4279683⟩
]

theorem screenB546400Block05536_05568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05536 screenB546400Boundary05568 screenB546400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5536 screenB546400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05568_05600 : List CellEndpoint := [
  ⟨4028251,4279603⟩,
  ⟨4028166,4279523⟩,
  ⟨4028082,4279443⟩,
  ⟨4027997,4279363⟩,
  ⟨4027913,4279283⟩,
  ⟨4027828,4279203⟩,
  ⟨4027744,4279123⟩,
  ⟨4027660,4279043⟩,
  ⟨4027575,4278964⟩,
  ⟨4027491,4278884⟩,
  ⟨4027407,4278804⟩,
  ⟨4027322,4278724⟩,
  ⟨4027238,4278644⟩,
  ⟨4027154,4278564⟩,
  ⟨4027069,4278485⟩,
  ⟨4026985,4278405⟩,
  ⟨4026901,4278325⟩,
  ⟨4026816,4278245⟩,
  ⟨4026732,4278166⟩,
  ⟨4026648,4278086⟩,
  ⟨4026564,4278006⟩,
  ⟨4026480,4277927⟩,
  ⟨4026395,4277847⟩,
  ⟨4026311,4277767⟩,
  ⟨4026227,4277688⟩,
  ⟨4026143,4277608⟩,
  ⟨4026059,4277528⟩,
  ⟨4025975,4277449⟩,
  ⟨4025891,4277369⟩,
  ⟨4025806,4277290⟩,
  ⟨4025722,4277210⟩,
  ⟨4025638,4277130⟩
]

theorem screenB546400Block05568_05600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05568 screenB546400Boundary05600 screenB546400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5568 screenB546400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05600_05632 : List CellEndpoint := [
  ⟨4025554,4277051⟩,
  ⟨4025470,4276971⟩,
  ⟨4025386,4276892⟩,
  ⟨4025302,4276812⟩,
  ⟨4025218,4276733⟩,
  ⟨4025134,4276653⟩,
  ⟨4025050,4276574⟩,
  ⟨4024966,4276495⟩,
  ⟨4024882,4276415⟩,
  ⟨4024798,4276336⟩,
  ⟨4024714,4276256⟩,
  ⟨4024630,4276177⟩,
  ⟨4024547,4276097⟩,
  ⟨4024463,4276018⟩,
  ⟨4024379,4275939⟩,
  ⟨4024295,4275859⟩,
  ⟨4024211,4275780⟩,
  ⟨4024127,4275701⟩,
  ⟨4024043,4275621⟩,
  ⟨4023960,4275542⟩,
  ⟨4023876,4275463⟩,
  ⟨4023792,4275384⟩,
  ⟨4023708,4275304⟩,
  ⟨4023625,4275225⟩,
  ⟨4023541,4275146⟩,
  ⟨4023457,4275067⟩,
  ⟨4023373,4274987⟩,
  ⟨4023290,4274908⟩,
  ⟨4023206,4274829⟩,
  ⟨4023122,4274750⟩,
  ⟨4023039,4274671⟩,
  ⟨4022955,4274592⟩
]

theorem screenB546400Block05600_05632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05600 screenB546400Boundary05632 screenB546400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5600 screenB546400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05632_05664 : List CellEndpoint := [
  ⟨4022871,4274512⟩,
  ⟨4022788,4274433⟩,
  ⟨4022704,4274354⟩,
  ⟨4022621,4274275⟩,
  ⟨4022537,4274196⟩,
  ⟨4022453,4274117⟩,
  ⟨4022370,4274038⟩,
  ⟨4022286,4273959⟩,
  ⟨4022203,4273880⟩,
  ⟨4022119,4273801⟩,
  ⟨4022036,4273722⟩,
  ⟨4021952,4273643⟩,
  ⟨4021869,4273564⟩,
  ⟨4021785,4273485⟩,
  ⟨4021702,4273406⟩,
  ⟨4021619,4273327⟩,
  ⟨4021535,4273248⟩,
  ⟨4021452,4273169⟩,
  ⟨4021368,4273090⟩,
  ⟨4021285,4273011⟩,
  ⟨4021202,4272932⟩,
  ⟨4021118,4272854⟩,
  ⟨4021035,4272775⟩,
  ⟨4020952,4272696⟩,
  ⟨4020868,4272617⟩,
  ⟨4020785,4272538⟩,
  ⟨4020702,4272459⟩,
  ⟨4020618,4272381⟩,
  ⟨4020535,4272302⟩,
  ⟨4020452,4272223⟩,
  ⟨4020369,4272144⟩,
  ⟨4020285,4272066⟩
]

theorem screenB546400Block05632_05664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05632 screenB546400Boundary05664 screenB546400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5632 screenB546400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05664_05696 : List CellEndpoint := [
  ⟨4020202,4271987⟩,
  ⟨4020119,4271908⟩,
  ⟨4020036,4271829⟩,
  ⟨4019953,4271751⟩,
  ⟨4019869,4271672⟩,
  ⟨4019786,4271593⟩,
  ⟨4019703,4271515⟩,
  ⟨4019620,4271436⟩,
  ⟨4019537,4271357⟩,
  ⟨4019454,4271279⟩,
  ⟨4019371,4271200⟩,
  ⟨4019288,4271122⟩,
  ⟨4019205,4271043⟩,
  ⟨4019122,4270965⟩,
  ⟨4019039,4270886⟩,
  ⟨4018956,4270807⟩,
  ⟨4018873,4270729⟩,
  ⟨4018790,4270650⟩,
  ⟨4018707,4270572⟩,
  ⟨4018624,4270493⟩,
  ⟨4018541,4270415⟩,
  ⟨4018458,4270336⟩,
  ⟨4018375,4270258⟩,
  ⟨4018292,4270180⟩,
  ⟨4018209,4270101⟩,
  ⟨4018126,4270023⟩,
  ⟨4018043,4269944⟩,
  ⟨4017960,4269866⟩,
  ⟨4017878,4269788⟩,
  ⟨4017795,4269709⟩,
  ⟨4017712,4269631⟩,
  ⟨4017629,4269552⟩
]

theorem screenB546400Block05664_05696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05664 screenB546400Boundary05696 screenB546400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5664 screenB546400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05696_05728 : List CellEndpoint := [
  ⟨4017546,4269474⟩,
  ⟨4017463,4269396⟩,
  ⟨4017381,4269318⟩,
  ⟨4017298,4269239⟩,
  ⟨4017215,4269161⟩,
  ⟨4017133,4269083⟩,
  ⟨4017050,4269004⟩,
  ⟨4016967,4268926⟩,
  ⟨4016884,4268848⟩,
  ⟨4016802,4268770⟩,
  ⟨4016719,4268692⟩,
  ⟨4016636,4268613⟩,
  ⟨4016554,4268535⟩,
  ⟨4016471,4268457⟩,
  ⟨4016389,4268379⟩,
  ⟨4016306,4268301⟩,
  ⟨4016223,4268223⟩,
  ⟨4016141,4268145⟩,
  ⟨4016058,4268066⟩,
  ⟨4015976,4267988⟩,
  ⟨4015893,4267910⟩,
  ⟨4015811,4267832⟩,
  ⟨4015728,4267754⟩,
  ⟨4015646,4267676⟩,
  ⟨4015563,4267598⟩,
  ⟨4015481,4267520⟩,
  ⟨4015398,4267442⟩,
  ⟨4015316,4267364⟩,
  ⟨4015233,4267286⟩,
  ⟨4015151,4267208⟩,
  ⟨4015068,4267130⟩,
  ⟨4014986,4267052⟩
]

theorem screenB546400Block05696_05728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05696 screenB546400Boundary05728 screenB546400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5696 screenB546400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05728_05760 : List CellEndpoint := [
  ⟨4014904,4266974⟩,
  ⟨4014821,4266896⟩,
  ⟨4014739,4266818⟩,
  ⟨4014657,4266741⟩,
  ⟨4014574,4266663⟩,
  ⟨4014492,4266585⟩,
  ⟨4014410,4266507⟩,
  ⟨4014327,4266429⟩,
  ⟨4014245,4266351⟩,
  ⟨4014163,4266273⟩,
  ⟨4014081,4266196⟩,
  ⟨4013998,4266118⟩,
  ⟨4013916,4266040⟩,
  ⟨4013834,4265962⟩,
  ⟨4013752,4265884⟩,
  ⟨4013669,4265807⟩,
  ⟨4013587,4265729⟩,
  ⟨4013505,4265651⟩,
  ⟨4013423,4265574⟩,
  ⟨4013341,4265496⟩,
  ⟨4013259,4265418⟩,
  ⟨4013177,4265341⟩,
  ⟨4013094,4265263⟩,
  ⟨4013012,4265185⟩,
  ⟨4012930,4265108⟩,
  ⟨4012848,4265030⟩,
  ⟨4012766,4264952⟩,
  ⟨4012684,4264875⟩,
  ⟨4012602,4264797⟩,
  ⟨4012520,4264720⟩,
  ⟨4012438,4264642⟩,
  ⟨4012356,4264564⟩
]

theorem screenB546400Block05728_05760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05728 screenB546400Boundary05760 screenB546400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5728 screenB546400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05760_05792 : List CellEndpoint := [
  ⟨4012274,4264487⟩,
  ⟨4012192,4264409⟩,
  ⟨4012110,4264332⟩,
  ⟨4012028,4264254⟩,
  ⟨4011946,4264177⟩,
  ⟨4011864,4264099⟩,
  ⟨4011783,4264022⟩,
  ⟨4011701,4263944⟩,
  ⟨4011619,4263867⟩,
  ⟨4011537,4263790⟩,
  ⟨4011455,4263712⟩,
  ⟨4011373,4263635⟩,
  ⟨4011291,4263557⟩,
  ⟨4011210,4263480⟩,
  ⟨4011128,4263403⟩,
  ⟨4011046,4263325⟩,
  ⟨4010964,4263248⟩,
  ⟨4010882,4263171⟩,
  ⟨4010801,4263093⟩,
  ⟨4010719,4263016⟩,
  ⟨4010637,4262939⟩,
  ⟨4010556,4262861⟩,
  ⟨4010474,4262784⟩,
  ⟨4010392,4262707⟩,
  ⟨4010310,4262630⟩,
  ⟨4010229,4262552⟩,
  ⟨4010147,4262475⟩,
  ⟨4010066,4262398⟩,
  ⟨4009984,4262321⟩,
  ⟨4009902,4262244⟩,
  ⟨4009821,4262166⟩,
  ⟨4009739,4262089⟩
]

theorem screenB546400Block05760_05792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05760 screenB546400Boundary05792 screenB546400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5760 screenB546400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05792_05824 : List CellEndpoint := [
  ⟨4009658,4262012⟩,
  ⟨4009576,4261935⟩,
  ⟨4009494,4261858⟩,
  ⟨4009413,4261781⟩,
  ⟨4009331,4261704⟩,
  ⟨4009250,4261626⟩,
  ⟨4009168,4261549⟩,
  ⟨4009087,4261472⟩,
  ⟨4009005,4261395⟩,
  ⟨4008924,4261318⟩,
  ⟨4008843,4261241⟩,
  ⟨4008761,4261164⟩,
  ⟨4008680,4261087⟩,
  ⟨4008598,4261010⟩,
  ⟨4008517,4260933⟩,
  ⟨4008435,4260856⟩,
  ⟨4008354,4260779⟩,
  ⟨4008273,4260702⟩,
  ⟨4008191,4260625⟩,
  ⟨4008110,4260548⟩,
  ⟨4008029,4260472⟩,
  ⟨4007947,4260395⟩,
  ⟨4007866,4260318⟩,
  ⟨4007785,4260241⟩,
  ⟨4007704,4260164⟩,
  ⟨4007622,4260087⟩,
  ⟨4007541,4260010⟩,
  ⟨4007460,4259933⟩,
  ⟨4007379,4259857⟩,
  ⟨4007297,4259780⟩,
  ⟨4007216,4259703⟩,
  ⟨4007135,4259626⟩
]

theorem screenB546400Block05792_05824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05792 screenB546400Boundary05824 screenB546400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5792 screenB546400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05824_05856 : List CellEndpoint := [
  ⟨4007054,4259550⟩,
  ⟨4006973,4259473⟩,
  ⟨4006891,4259396⟩,
  ⟨4006810,4259319⟩,
  ⟨4006729,4259243⟩,
  ⟨4006648,4259166⟩,
  ⟨4006567,4259089⟩,
  ⟨4006486,4259012⟩,
  ⟨4006405,4258936⟩,
  ⟨4006324,4258859⟩,
  ⟨4006243,4258782⟩,
  ⟨4006162,4258706⟩,
  ⟨4006081,4258629⟩,
  ⟨4006000,4258553⟩,
  ⟨4005919,4258476⟩,
  ⟨4005838,4258399⟩,
  ⟨4005757,4258323⟩,
  ⟨4005676,4258246⟩,
  ⟨4005595,4258170⟩,
  ⟨4005514,4258093⟩,
  ⟨4005433,4258017⟩,
  ⟨4005352,4257940⟩,
  ⟨4005271,4257864⟩,
  ⟨4005190,4257787⟩,
  ⟨4005109,4257711⟩,
  ⟨4005028,4257634⟩,
  ⟨4004948,4257558⟩,
  ⟨4004867,4257481⟩,
  ⟨4004786,4257405⟩,
  ⟨4004705,4257328⟩,
  ⟨4004624,4257252⟩,
  ⟨4004544,4257176⟩
]

theorem screenB546400Block05824_05856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05824 screenB546400Boundary05856 screenB546400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5824 screenB546400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05856_05888 : List CellEndpoint := [
  ⟨4004463,4257099⟩,
  ⟨4004382,4257023⟩,
  ⟨4004301,4256946⟩,
  ⟨4004220,4256870⟩,
  ⟨4004140,4256794⟩,
  ⟨4004059,4256717⟩,
  ⟨4003978,4256641⟩,
  ⟨4003898,4256565⟩,
  ⟨4003817,4256489⟩,
  ⟨4003736,4256412⟩,
  ⟨4003656,4256336⟩,
  ⟨4003575,4256260⟩,
  ⟨4003494,4256183⟩,
  ⟨4003414,4256107⟩,
  ⟨4003333,4256031⟩,
  ⟨4003252,4255955⟩,
  ⟨4003172,4255879⟩,
  ⟨4003091,4255802⟩,
  ⟨4003011,4255726⟩,
  ⟨4002930,4255650⟩,
  ⟨4002850,4255574⟩,
  ⟨4002769,4255498⟩,
  ⟨4002689,4255422⟩,
  ⟨4002608,4255345⟩,
  ⟨4002528,4255269⟩,
  ⟨4002447,4255193⟩,
  ⟨4002367,4255117⟩,
  ⟨4002286,4255041⟩,
  ⟨4002206,4254965⟩,
  ⟨4002125,4254889⟩,
  ⟨4002045,4254813⟩,
  ⟨4001965,4254737⟩
]

theorem screenB546400Block05856_05888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05856 screenB546400Boundary05888 screenB546400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5856 screenB546400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05888_05920 : List CellEndpoint := [
  ⟨4001884,4254661⟩,
  ⟨4001804,4254585⟩,
  ⟨4001723,4254509⟩,
  ⟨4001643,4254433⟩,
  ⟨4001563,4254357⟩,
  ⟨4001482,4254281⟩,
  ⟨4001402,4254205⟩,
  ⟨4001322,4254129⟩,
  ⟨4001242,4254053⟩,
  ⟨4001161,4253977⟩,
  ⟨4001081,4253901⟩,
  ⟨4001001,4253826⟩,
  ⟨4000920,4253750⟩,
  ⟨4000840,4253674⟩,
  ⟨4000760,4253598⟩,
  ⟨4000680,4253522⟩,
  ⟨4000600,4253446⟩,
  ⟨4000519,4253370⟩,
  ⟨4000439,4253295⟩,
  ⟨4000359,4253219⟩,
  ⟨4000279,4253143⟩,
  ⟨4000199,4253067⟩,
  ⟨4000119,4252992⟩,
  ⟨4000039,4252916⟩,
  ⟨3999958,4252840⟩,
  ⟨3999878,4252764⟩,
  ⟨3999798,4252689⟩,
  ⟨3999718,4252613⟩,
  ⟨3999638,4252537⟩,
  ⟨3999558,4252462⟩,
  ⟨3999478,4252386⟩,
  ⟨3999398,4252310⟩
]

theorem screenB546400Block05888_05920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05888 screenB546400Boundary05920 screenB546400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5888 screenB546400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05920_05952 : List CellEndpoint := [
  ⟨3999318,4252235⟩,
  ⟨3999238,4252159⟩,
  ⟨3999158,4252083⟩,
  ⟨3999078,4252008⟩,
  ⟨3998998,4251932⟩,
  ⟨3998918,4251857⟩,
  ⟨3998838,4251781⟩,
  ⟨3998758,4251705⟩,
  ⟨3998679,4251630⟩,
  ⟨3998599,4251554⟩,
  ⟨3998519,4251479⟩,
  ⟨3998439,4251403⟩,
  ⟨3998359,4251328⟩,
  ⟨3998279,4251252⟩,
  ⟨3998199,4251177⟩,
  ⟨3998119,4251101⟩,
  ⟨3998040,4251026⟩,
  ⟨3997960,4250950⟩,
  ⟨3997880,4250875⟩,
  ⟨3997800,4250800⟩,
  ⟨3997721,4250724⟩,
  ⟨3997641,4250649⟩,
  ⟨3997561,4250573⟩,
  ⟨3997481,4250498⟩,
  ⟨3997402,4250423⟩,
  ⟨3997322,4250347⟩,
  ⟨3997242,4250272⟩,
  ⟨3997163,4250197⟩,
  ⟨3997083,4250121⟩,
  ⟨3997003,4250046⟩,
  ⟨3996924,4249971⟩,
  ⟨3996844,4249895⟩
]

theorem screenB546400Block05920_05952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05920 screenB546400Boundary05952 screenB546400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5920 screenB546400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05952_05984 : List CellEndpoint := [
  ⟨3996764,4249820⟩,
  ⟨3996685,4249745⟩,
  ⟨3996605,4249670⟩,
  ⟨3996525,4249594⟩,
  ⟨3996446,4249519⟩,
  ⟨3996366,4249444⟩,
  ⟨3996287,4249369⟩,
  ⟨3996207,4249294⟩,
  ⟨3996128,4249218⟩,
  ⟨3996048,4249143⟩,
  ⟨3995969,4249068⟩,
  ⟨3995889,4248993⟩,
  ⟨3995810,4248918⟩,
  ⟨3995730,4248843⟩,
  ⟨3995651,4248768⟩,
  ⟨3995571,4248692⟩,
  ⟨3995492,4248617⟩,
  ⟨3995413,4248542⟩,
  ⟨3995333,4248467⟩,
  ⟨3995254,4248392⟩,
  ⟨3995174,4248317⟩,
  ⟨3995095,4248242⟩,
  ⟨3995016,4248167⟩,
  ⟨3994936,4248092⟩,
  ⟨3994857,4248017⟩,
  ⟨3994778,4247942⟩,
  ⟨3994698,4247867⟩,
  ⟨3994619,4247792⟩,
  ⟨3994540,4247717⟩,
  ⟨3994460,4247642⟩,
  ⟨3994381,4247567⟩,
  ⟨3994302,4247492⟩
]

theorem screenB546400Block05952_05984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05952 screenB546400Boundary05984 screenB546400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5952 screenB546400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05984_06016 : List CellEndpoint := [
  ⟨3994223,4247417⟩,
  ⟨3994143,4247343⟩,
  ⟨3994064,4247268⟩,
  ⟨3993985,4247193⟩,
  ⟨3993906,4247118⟩,
  ⟨3993827,4247043⟩,
  ⟨3993747,4246968⟩,
  ⟨3993668,4246893⟩,
  ⟨3993589,4246819⟩,
  ⟨3993510,4246744⟩,
  ⟨3993431,4246669⟩,
  ⟨3993352,4246594⟩,
  ⟨3993273,4246519⟩,
  ⟨3993194,4246445⟩,
  ⟨3993114,4246370⟩,
  ⟨3993035,4246295⟩,
  ⟨3992956,4246220⟩,
  ⟨3992877,4246146⟩,
  ⟨3992798,4246071⟩,
  ⟨3992719,4245996⟩,
  ⟨3992640,4245922⟩,
  ⟨3992561,4245847⟩,
  ⟨3992482,4245772⟩,
  ⟨3992403,4245698⟩,
  ⟨3992324,4245623⟩,
  ⟨3992245,4245548⟩,
  ⟨3992166,4245474⟩,
  ⟨3992087,4245399⟩,
  ⟨3992009,4245325⟩,
  ⟨3991930,4245250⟩,
  ⟨3991851,4245175⟩,
  ⟨3991772,4245101⟩
]

theorem screenB546400Block05984_06016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05984 screenB546400Boundary06016 screenB546400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5984 screenB546400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06016_06048 : List CellEndpoint := [
  ⟨3991693,4245026⟩,
  ⟨3991614,4244952⟩,
  ⟨3991535,4244877⟩,
  ⟨3991456,4244803⟩,
  ⟨3991378,4244728⟩,
  ⟨3991299,4244654⟩,
  ⟨3991220,4244579⟩,
  ⟨3991141,4244505⟩,
  ⟨3991062,4244430⟩,
  ⟨3990984,4244356⟩,
  ⟨3990905,4244281⟩,
  ⟨3990826,4244207⟩,
  ⟨3990747,4244133⟩,
  ⟨3990669,4244058⟩,
  ⟨3990590,4243984⟩,
  ⟨3990511,4243909⟩,
  ⟨3990433,4243835⟩,
  ⟨3990354,4243761⟩,
  ⟨3990275,4243686⟩,
  ⟨3990197,4243612⟩,
  ⟨3990118,4243538⟩,
  ⟨3990039,4243463⟩,
  ⟨3989961,4243389⟩,
  ⟨3989882,4243315⟩,
  ⟨3989804,4243240⟩,
  ⟨3989725,4243166⟩,
  ⟨3989646,4243092⟩,
  ⟨3989568,4243018⟩,
  ⟨3989489,4242943⟩,
  ⟨3989411,4242869⟩,
  ⟨3989332,4242795⟩,
  ⟨3989254,4242721⟩
]

theorem screenB546400Block06016_06048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06016 screenB546400Boundary06048 screenB546400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6016 screenB546400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06048_06080 : List CellEndpoint := [
  ⟨3989175,4242647⟩,
  ⟨3989097,4242572⟩,
  ⟨3989018,4242498⟩,
  ⟨3988940,4242424⟩,
  ⟨3988861,4242350⟩,
  ⟨3988783,4242276⟩,
  ⟨3988704,4242202⟩,
  ⟨3988626,4242127⟩,
  ⟨3988548,4242053⟩,
  ⟨3988469,4241979⟩,
  ⟨3988391,4241905⟩,
  ⟨3988312,4241831⟩,
  ⟨3988234,4241757⟩,
  ⟨3988156,4241683⟩,
  ⟨3988077,4241609⟩,
  ⟨3987999,4241535⟩,
  ⟨3987921,4241461⟩,
  ⟨3987842,4241387⟩,
  ⟨3987764,4241313⟩,
  ⟨3987686,4241239⟩,
  ⟨3987608,4241165⟩,
  ⟨3987529,4241091⟩,
  ⟨3987451,4241017⟩,
  ⟨3987373,4240943⟩,
  ⟨3987295,4240869⟩,
  ⟨3987216,4240795⟩,
  ⟨3987138,4240721⟩,
  ⟨3987060,4240647⟩,
  ⟨3986982,4240574⟩,
  ⟨3986904,4240500⟩,
  ⟨3986826,4240426⟩,
  ⟨3986747,4240352⟩
]

theorem screenB546400Block06048_06080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06048 screenB546400Boundary06080 screenB546400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6048 screenB546400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06080_06112 : List CellEndpoint := [
  ⟨3986669,4240278⟩,
  ⟨3986591,4240204⟩,
  ⟨3986513,4240131⟩,
  ⟨3986435,4240057⟩,
  ⟨3986357,4239983⟩,
  ⟨3986279,4239909⟩,
  ⟨3986201,4239835⟩,
  ⟨3986123,4239762⟩,
  ⟨3986045,4239688⟩,
  ⟨3985967,4239614⟩,
  ⟨3985889,4239540⟩,
  ⟨3985811,4239467⟩,
  ⟨3985733,4239393⟩,
  ⟨3985655,4239319⟩,
  ⟨3985577,4239246⟩,
  ⟨3985499,4239172⟩,
  ⟨3985421,4239098⟩,
  ⟨3985343,4239025⟩,
  ⟨3985265,4238951⟩,
  ⟨3985187,4238877⟩,
  ⟨3985109,4238804⟩,
  ⟨3985031,4238730⟩,
  ⟨3984953,4238656⟩,
  ⟨3984875,4238583⟩,
  ⟨3984797,4238509⟩,
  ⟨3984720,4238436⟩,
  ⟨3984642,4238362⟩,
  ⟨3984564,4238289⟩,
  ⟨3984486,4238215⟩,
  ⟨3984408,4238142⟩,
  ⟨3984331,4238068⟩,
  ⟨3984253,4237995⟩
]

theorem screenB546400Block06080_06112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06080 screenB546400Boundary06112 screenB546400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6080 screenB546400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06112_06144 : List CellEndpoint := [
  ⟨3984175,4237921⟩,
  ⟨3984097,4237848⟩,
  ⟨3984019,4237774⟩,
  ⟨3983942,4237701⟩,
  ⟨3983864,4237627⟩,
  ⟨3983786,4237554⟩,
  ⟨3983709,4237480⟩,
  ⟨3983631,4237407⟩,
  ⟨3983553,4237334⟩,
  ⟨3983476,4237260⟩,
  ⟨3983398,4237187⟩,
  ⟨3983320,4237113⟩,
  ⟨3983243,4237040⟩,
  ⟨3983165,4236967⟩,
  ⟨3983087,4236893⟩,
  ⟨3983010,4236820⟩,
  ⟨3982932,4236747⟩,
  ⟨3982855,4236673⟩,
  ⟨3982777,4236600⟩,
  ⟨3982699,4236527⟩,
  ⟨3982622,4236454⟩,
  ⟨3982544,4236380⟩,
  ⟨3982467,4236307⟩,
  ⟨3982389,4236234⟩,
  ⟨3982312,4236161⟩,
  ⟨3982234,4236087⟩,
  ⟨3982157,4236014⟩,
  ⟨3982079,4235941⟩,
  ⟨3982002,4235868⟩,
  ⟨3981925,4235795⟩,
  ⟨3981847,4235721⟩,
  ⟨3981770,4235648⟩
]

theorem screenB546400Block06112_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06112 screenB546400Boundary06144 screenB546400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6112 screenB546400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05120_05184 : List CellEndpoint := screenB546400Rows05120_05152++screenB546400Rows05152_05184
theorem screenB546400Block05120_05184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary05184 screenB546400Rows05120_05184 :=
  screenB546400Block05120_05152.append screenB546400Block05152_05184

def screenB546400Rows05184_05248 : List CellEndpoint := screenB546400Rows05184_05216++screenB546400Rows05216_05248
theorem screenB546400Block05184_05248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05184 screenB546400Boundary05248 screenB546400Rows05184_05248 :=
  screenB546400Block05184_05216.append screenB546400Block05216_05248

def screenB546400Rows05120_05248 : List CellEndpoint := screenB546400Rows05120_05184++screenB546400Rows05184_05248
theorem screenB546400Block05120_05248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary05248 screenB546400Rows05120_05248 :=
  screenB546400Block05120_05184.append screenB546400Block05184_05248

def screenB546400Rows05248_05312 : List CellEndpoint := screenB546400Rows05248_05280++screenB546400Rows05280_05312
theorem screenB546400Block05248_05312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05248 screenB546400Boundary05312 screenB546400Rows05248_05312 :=
  screenB546400Block05248_05280.append screenB546400Block05280_05312

def screenB546400Rows05312_05376 : List CellEndpoint := screenB546400Rows05312_05344++screenB546400Rows05344_05376
theorem screenB546400Block05312_05376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05312 screenB546400Boundary05376 screenB546400Rows05312_05376 :=
  screenB546400Block05312_05344.append screenB546400Block05344_05376

def screenB546400Rows05248_05376 : List CellEndpoint := screenB546400Rows05248_05312++screenB546400Rows05312_05376
theorem screenB546400Block05248_05376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05248 screenB546400Boundary05376 screenB546400Rows05248_05376 :=
  screenB546400Block05248_05312.append screenB546400Block05312_05376

def screenB546400Rows05120_05376 : List CellEndpoint := screenB546400Rows05120_05248++screenB546400Rows05248_05376
theorem screenB546400Block05120_05376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary05376 screenB546400Rows05120_05376 :=
  screenB546400Block05120_05248.append screenB546400Block05248_05376

def screenB546400Rows05376_05440 : List CellEndpoint := screenB546400Rows05376_05408++screenB546400Rows05408_05440
theorem screenB546400Block05376_05440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05376 screenB546400Boundary05440 screenB546400Rows05376_05440 :=
  screenB546400Block05376_05408.append screenB546400Block05408_05440

def screenB546400Rows05440_05504 : List CellEndpoint := screenB546400Rows05440_05472++screenB546400Rows05472_05504
theorem screenB546400Block05440_05504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05440 screenB546400Boundary05504 screenB546400Rows05440_05504 :=
  screenB546400Block05440_05472.append screenB546400Block05472_05504

def screenB546400Rows05376_05504 : List CellEndpoint := screenB546400Rows05376_05440++screenB546400Rows05440_05504
theorem screenB546400Block05376_05504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05376 screenB546400Boundary05504 screenB546400Rows05376_05504 :=
  screenB546400Block05376_05440.append screenB546400Block05440_05504

def screenB546400Rows05504_05568 : List CellEndpoint := screenB546400Rows05504_05536++screenB546400Rows05536_05568
theorem screenB546400Block05504_05568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05504 screenB546400Boundary05568 screenB546400Rows05504_05568 :=
  screenB546400Block05504_05536.append screenB546400Block05536_05568

def screenB546400Rows05568_05632 : List CellEndpoint := screenB546400Rows05568_05600++screenB546400Rows05600_05632
theorem screenB546400Block05568_05632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05568 screenB546400Boundary05632 screenB546400Rows05568_05632 :=
  screenB546400Block05568_05600.append screenB546400Block05600_05632

def screenB546400Rows05504_05632 : List CellEndpoint := screenB546400Rows05504_05568++screenB546400Rows05568_05632
theorem screenB546400Block05504_05632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05504 screenB546400Boundary05632 screenB546400Rows05504_05632 :=
  screenB546400Block05504_05568.append screenB546400Block05568_05632

def screenB546400Rows05376_05632 : List CellEndpoint := screenB546400Rows05376_05504++screenB546400Rows05504_05632
theorem screenB546400Block05376_05632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05376 screenB546400Boundary05632 screenB546400Rows05376_05632 :=
  screenB546400Block05376_05504.append screenB546400Block05504_05632

def screenB546400Rows05120_05632 : List CellEndpoint := screenB546400Rows05120_05376++screenB546400Rows05376_05632
theorem screenB546400Block05120_05632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary05632 screenB546400Rows05120_05632 :=
  screenB546400Block05120_05376.append screenB546400Block05376_05632

def screenB546400Rows05632_05696 : List CellEndpoint := screenB546400Rows05632_05664++screenB546400Rows05664_05696
theorem screenB546400Block05632_05696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05632 screenB546400Boundary05696 screenB546400Rows05632_05696 :=
  screenB546400Block05632_05664.append screenB546400Block05664_05696

def screenB546400Rows05696_05760 : List CellEndpoint := screenB546400Rows05696_05728++screenB546400Rows05728_05760
theorem screenB546400Block05696_05760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05696 screenB546400Boundary05760 screenB546400Rows05696_05760 :=
  screenB546400Block05696_05728.append screenB546400Block05728_05760

def screenB546400Rows05632_05760 : List CellEndpoint := screenB546400Rows05632_05696++screenB546400Rows05696_05760
theorem screenB546400Block05632_05760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05632 screenB546400Boundary05760 screenB546400Rows05632_05760 :=
  screenB546400Block05632_05696.append screenB546400Block05696_05760

def screenB546400Rows05760_05824 : List CellEndpoint := screenB546400Rows05760_05792++screenB546400Rows05792_05824
theorem screenB546400Block05760_05824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05760 screenB546400Boundary05824 screenB546400Rows05760_05824 :=
  screenB546400Block05760_05792.append screenB546400Block05792_05824

def screenB546400Rows05824_05888 : List CellEndpoint := screenB546400Rows05824_05856++screenB546400Rows05856_05888
theorem screenB546400Block05824_05888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05824 screenB546400Boundary05888 screenB546400Rows05824_05888 :=
  screenB546400Block05824_05856.append screenB546400Block05856_05888

def screenB546400Rows05760_05888 : List CellEndpoint := screenB546400Rows05760_05824++screenB546400Rows05824_05888
theorem screenB546400Block05760_05888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05760 screenB546400Boundary05888 screenB546400Rows05760_05888 :=
  screenB546400Block05760_05824.append screenB546400Block05824_05888

def screenB546400Rows05632_05888 : List CellEndpoint := screenB546400Rows05632_05760++screenB546400Rows05760_05888
theorem screenB546400Block05632_05888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05632 screenB546400Boundary05888 screenB546400Rows05632_05888 :=
  screenB546400Block05632_05760.append screenB546400Block05760_05888

def screenB546400Rows05888_05952 : List CellEndpoint := screenB546400Rows05888_05920++screenB546400Rows05920_05952
theorem screenB546400Block05888_05952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05888 screenB546400Boundary05952 screenB546400Rows05888_05952 :=
  screenB546400Block05888_05920.append screenB546400Block05920_05952

def screenB546400Rows05952_06016 : List CellEndpoint := screenB546400Rows05952_05984++screenB546400Rows05984_06016
theorem screenB546400Block05952_06016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05952 screenB546400Boundary06016 screenB546400Rows05952_06016 :=
  screenB546400Block05952_05984.append screenB546400Block05984_06016

def screenB546400Rows05888_06016 : List CellEndpoint := screenB546400Rows05888_05952++screenB546400Rows05952_06016
theorem screenB546400Block05888_06016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05888 screenB546400Boundary06016 screenB546400Rows05888_06016 :=
  screenB546400Block05888_05952.append screenB546400Block05952_06016

def screenB546400Rows06016_06080 : List CellEndpoint := screenB546400Rows06016_06048++screenB546400Rows06048_06080
theorem screenB546400Block06016_06080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06016 screenB546400Boundary06080 screenB546400Rows06016_06080 :=
  screenB546400Block06016_06048.append screenB546400Block06048_06080

def screenB546400Rows06080_06144 : List CellEndpoint := screenB546400Rows06080_06112++screenB546400Rows06112_06144
theorem screenB546400Block06080_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06080 screenB546400Boundary06144 screenB546400Rows06080_06144 :=
  screenB546400Block06080_06112.append screenB546400Block06112_06144

def screenB546400Rows06016_06144 : List CellEndpoint := screenB546400Rows06016_06080++screenB546400Rows06080_06144
theorem screenB546400Block06016_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06016 screenB546400Boundary06144 screenB546400Rows06016_06144 :=
  screenB546400Block06016_06080.append screenB546400Block06080_06144

def screenB546400Rows05888_06144 : List CellEndpoint := screenB546400Rows05888_06016++screenB546400Rows06016_06144
theorem screenB546400Block05888_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05888 screenB546400Boundary06144 screenB546400Rows05888_06144 :=
  screenB546400Block05888_06016.append screenB546400Block06016_06144

def screenB546400Rows05632_06144 : List CellEndpoint := screenB546400Rows05632_05888++screenB546400Rows05888_06144
theorem screenB546400Block05632_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05632 screenB546400Boundary06144 screenB546400Rows05632_06144 :=
  screenB546400Block05632_05888.append screenB546400Block05888_06144

def screenB546400Rows05120_06144 : List CellEndpoint := screenB546400Rows05120_05632++screenB546400Rows05632_06144
theorem screenB546400Block05120_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05120 screenB546400Boundary06144 screenB546400Rows05120_06144 :=
  screenB546400Block05120_05632.append screenB546400Block05632_06144

end V8.RealModel.ScreenGrid
