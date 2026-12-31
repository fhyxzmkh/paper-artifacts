import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows05120_05152 : List CellEndpoint := [
  ⟨4070123,4319251⟩,
  ⟨4070032,4319165⟩,
  ⟨4069941,4319079⟩,
  ⟨4069850,4318993⟩,
  ⟨4069759,4318906⟩,
  ⟨4069668,4318820⟩,
  ⟨4069577,4318734⟩,
  ⟨4069486,4318648⟩,
  ⟨4069395,4318562⟩,
  ⟨4069304,4318476⟩,
  ⟨4069213,4318390⟩,
  ⟨4069123,4318304⟩,
  ⟨4069032,4318218⟩,
  ⟨4068941,4318132⟩,
  ⟨4068850,4318046⟩,
  ⟨4068759,4317960⟩,
  ⟨4068669,4317874⟩,
  ⟨4068578,4317788⟩,
  ⟨4068487,4317702⟩,
  ⟨4068397,4317616⟩,
  ⟨4068306,4317530⟩,
  ⟨4068215,4317444⟩,
  ⟨4068124,4317358⟩,
  ⟨4068034,4317272⟩,
  ⟨4067943,4317186⟩,
  ⟨4067853,4317101⟩,
  ⟨4067762,4317015⟩,
  ⟨4067671,4316929⟩,
  ⟨4067581,4316843⟩,
  ⟨4067490,4316757⟩,
  ⟨4067400,4316672⟩,
  ⟨4067309,4316586⟩
]

theorem screenB552400Block05120_05152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary05152 screenB552400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5120 screenB552400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05152_05184 : List CellEndpoint := [
  ⟨4067219,4316500⟩,
  ⟨4067128,4316414⟩,
  ⟨4067038,4316329⟩,
  ⟨4066947,4316243⟩,
  ⟨4066857,4316157⟩,
  ⟨4066767,4316072⟩,
  ⟨4066676,4315986⟩,
  ⟨4066586,4315900⟩,
  ⟨4066495,4315815⟩,
  ⟨4066405,4315729⟩,
  ⟨4066315,4315643⟩,
  ⟨4066224,4315558⟩,
  ⟨4066134,4315472⟩,
  ⟨4066044,4315387⟩,
  ⟨4065953,4315301⟩,
  ⟨4065863,4315216⟩,
  ⟨4065773,4315130⟩,
  ⟨4065683,4315045⟩,
  ⟨4065592,4314959⟩,
  ⟨4065502,4314874⟩,
  ⟨4065412,4314788⟩,
  ⟨4065322,4314703⟩,
  ⟨4065232,4314618⟩,
  ⟨4065142,4314532⟩,
  ⟨4065051,4314447⟩,
  ⟨4064961,4314361⟩,
  ⟨4064871,4314276⟩,
  ⟨4064781,4314191⟩,
  ⟨4064691,4314105⟩,
  ⟨4064601,4314020⟩,
  ⟨4064511,4313935⟩,
  ⟨4064421,4313850⟩
]

theorem screenB552400Block05152_05184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05152 screenB552400Boundary05184 screenB552400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5152 screenB552400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05184_05216 : List CellEndpoint := [
  ⟨4064331,4313764⟩,
  ⟨4064241,4313679⟩,
  ⟨4064151,4313594⟩,
  ⟨4064061,4313509⟩,
  ⟨4063971,4313423⟩,
  ⟨4063881,4313338⟩,
  ⟨4063791,4313253⟩,
  ⟨4063701,4313168⟩,
  ⟨4063612,4313083⟩,
  ⟨4063522,4312998⟩,
  ⟨4063432,4312913⟩,
  ⟨4063342,4312828⟩,
  ⟨4063252,4312742⟩,
  ⟨4063162,4312657⟩,
  ⟨4063073,4312572⟩,
  ⟨4062983,4312487⟩,
  ⟨4062893,4312402⟩,
  ⟨4062803,4312317⟩,
  ⟨4062714,4312232⟩,
  ⟨4062624,4312147⟩,
  ⟨4062534,4312062⟩,
  ⟨4062445,4311977⟩,
  ⟨4062355,4311892⟩,
  ⟨4062265,4311808⟩,
  ⟨4062176,4311723⟩,
  ⟨4062086,4311638⟩,
  ⟨4061996,4311553⟩,
  ⟨4061907,4311468⟩,
  ⟨4061817,4311383⟩,
  ⟨4061728,4311298⟩,
  ⟨4061638,4311214⟩,
  ⟨4061549,4311129⟩
]

theorem screenB552400Block05184_05216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05184 screenB552400Boundary05216 screenB552400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5184 screenB552400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05216_05248 : List CellEndpoint := [
  ⟨4061459,4311044⟩,
  ⟨4061370,4310959⟩,
  ⟨4061280,4310874⟩,
  ⟨4061191,4310790⟩,
  ⟨4061101,4310705⟩,
  ⟨4061012,4310620⟩,
  ⟨4060923,4310536⟩,
  ⟨4060833,4310451⟩,
  ⟨4060744,4310366⟩,
  ⟨4060654,4310282⟩,
  ⟨4060565,4310197⟩,
  ⟨4060476,4310112⟩,
  ⟨4060386,4310028⟩,
  ⟨4060297,4309943⟩,
  ⟨4060208,4309859⟩,
  ⟨4060118,4309774⟩,
  ⟨4060029,4309689⟩,
  ⟨4059940,4309605⟩,
  ⟨4059851,4309520⟩,
  ⟨4059762,4309436⟩,
  ⟨4059672,4309351⟩,
  ⟨4059583,4309267⟩,
  ⟨4059494,4309182⟩,
  ⟨4059405,4309098⟩,
  ⟨4059316,4309014⟩,
  ⟨4059227,4308929⟩,
  ⟨4059137,4308845⟩,
  ⟨4059048,4308760⟩,
  ⟨4058959,4308676⟩,
  ⟨4058870,4308592⟩,
  ⟨4058781,4308507⟩,
  ⟨4058692,4308423⟩
]

theorem screenB552400Block05216_05248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05216 screenB552400Boundary05248 screenB552400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5216 screenB552400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05248_05280 : List CellEndpoint := [
  ⟨4058603,4308339⟩,
  ⟨4058514,4308254⟩,
  ⟨4058425,4308170⟩,
  ⟨4058336,4308086⟩,
  ⟨4058247,4308002⟩,
  ⟨4058158,4307917⟩,
  ⟨4058069,4307833⟩,
  ⟨4057980,4307749⟩,
  ⟨4057891,4307665⟩,
  ⟨4057803,4307581⟩,
  ⟨4057714,4307496⟩,
  ⟨4057625,4307412⟩,
  ⟨4057536,4307328⟩,
  ⟨4057447,4307244⟩,
  ⟨4057358,4307160⟩,
  ⟨4057270,4307076⟩,
  ⟨4057181,4306992⟩,
  ⟨4057092,4306908⟩,
  ⟨4057003,4306824⟩,
  ⟨4056915,4306739⟩,
  ⟨4056826,4306655⟩,
  ⟨4056737,4306571⟩,
  ⟨4056649,4306487⟩,
  ⟨4056560,4306403⟩,
  ⟨4056471,4306319⟩,
  ⟨4056383,4306236⟩,
  ⟨4056294,4306152⟩,
  ⟨4056205,4306068⟩,
  ⟨4056117,4305984⟩,
  ⟨4056028,4305900⟩,
  ⟨4055940,4305816⟩,
  ⟨4055851,4305732⟩
]

theorem screenB552400Block05248_05280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05248 screenB552400Boundary05280 screenB552400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5248 screenB552400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05280_05312 : List CellEndpoint := [
  ⟨4055762,4305648⟩,
  ⟨4055674,4305564⟩,
  ⟨4055585,4305481⟩,
  ⟨4055497,4305397⟩,
  ⟨4055408,4305313⟩,
  ⟨4055320,4305229⟩,
  ⟨4055232,4305145⟩,
  ⟨4055143,4305062⟩,
  ⟨4055055,4304978⟩,
  ⟨4054966,4304894⟩,
  ⟨4054878,4304811⟩,
  ⟨4054790,4304727⟩,
  ⟨4054701,4304643⟩,
  ⟨4054613,4304560⟩,
  ⟨4054525,4304476⟩,
  ⟨4054436,4304392⟩,
  ⟨4054348,4304309⟩,
  ⟨4054260,4304225⟩,
  ⟨4054171,4304141⟩,
  ⟨4054083,4304058⟩,
  ⟨4053995,4303974⟩,
  ⟨4053907,4303891⟩,
  ⟨4053818,4303807⟩,
  ⟨4053730,4303724⟩,
  ⟨4053642,4303640⟩,
  ⟨4053554,4303557⟩,
  ⟨4053466,4303473⟩,
  ⟨4053378,4303390⟩,
  ⟨4053290,4303306⟩,
  ⟨4053201,4303223⟩,
  ⟨4053113,4303139⟩,
  ⟨4053025,4303056⟩
]

theorem screenB552400Block05280_05312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05280 screenB552400Boundary05312 screenB552400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5280 screenB552400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05312_05344 : List CellEndpoint := [
  ⟨4052937,4302973⟩,
  ⟨4052849,4302889⟩,
  ⟨4052761,4302806⟩,
  ⟨4052673,4302723⟩,
  ⟨4052585,4302639⟩,
  ⟨4052497,4302556⟩,
  ⟨4052409,4302473⟩,
  ⟨4052321,4302389⟩,
  ⟨4052233,4302306⟩,
  ⟨4052145,4302223⟩,
  ⟨4052057,4302139⟩,
  ⟨4051970,4302056⟩,
  ⟨4051882,4301973⟩,
  ⟨4051794,4301890⟩,
  ⟨4051706,4301807⟩,
  ⟨4051618,4301723⟩,
  ⟨4051530,4301640⟩,
  ⟨4051442,4301557⟩,
  ⟨4051355,4301474⟩,
  ⟨4051267,4301391⟩,
  ⟨4051179,4301308⟩,
  ⟨4051091,4301225⟩,
  ⟨4051004,4301142⟩,
  ⟨4050916,4301058⟩,
  ⟨4050828,4300975⟩,
  ⟨4050741,4300892⟩,
  ⟨4050653,4300809⟩,
  ⟨4050565,4300726⟩,
  ⟨4050478,4300643⟩,
  ⟨4050390,4300560⟩,
  ⟨4050302,4300477⟩,
  ⟨4050215,4300394⟩
]

theorem screenB552400Block05312_05344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05312 screenB552400Boundary05344 screenB552400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5312 screenB552400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05344_05376 : List CellEndpoint := [
  ⟨4050127,4300312⟩,
  ⟨4050040,4300229⟩,
  ⟨4049952,4300146⟩,
  ⟨4049864,4300063⟩,
  ⟨4049777,4299980⟩,
  ⟨4049689,4299897⟩,
  ⟨4049602,4299814⟩,
  ⟨4049514,4299731⟩,
  ⟨4049427,4299648⟩,
  ⟨4049339,4299566⟩,
  ⟨4049252,4299483⟩,
  ⟨4049165,4299400⟩,
  ⟨4049077,4299317⟩,
  ⟨4048990,4299235⟩,
  ⟨4048902,4299152⟩,
  ⟨4048815,4299069⟩,
  ⟨4048728,4298986⟩,
  ⟨4048640,4298904⟩,
  ⟨4048553,4298821⟩,
  ⟨4048466,4298738⟩,
  ⟨4048378,4298656⟩,
  ⟨4048291,4298573⟩,
  ⟨4048204,4298490⟩,
  ⟨4048117,4298408⟩,
  ⟨4048029,4298325⟩,
  ⟨4047942,4298243⟩,
  ⟨4047855,4298160⟩,
  ⟨4047768,4298077⟩,
  ⟨4047681,4297995⟩,
  ⟨4047593,4297912⟩,
  ⟨4047506,4297830⟩,
  ⟨4047419,4297747⟩
]

theorem screenB552400Block05344_05376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05344 screenB552400Boundary05376 screenB552400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5344 screenB552400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05376_05408 : List CellEndpoint := [
  ⟨4047332,4297665⟩,
  ⟨4047245,4297582⟩,
  ⟨4047158,4297500⟩,
  ⟨4047071,4297417⟩,
  ⟨4046984,4297335⟩,
  ⟨4046897,4297253⟩,
  ⟨4046810,4297170⟩,
  ⟨4046723,4297088⟩,
  ⟨4046636,4297005⟩,
  ⟨4046549,4296923⟩,
  ⟨4046462,4296841⟩,
  ⟨4046375,4296758⟩,
  ⟨4046288,4296676⟩,
  ⟨4046201,4296594⟩,
  ⟨4046114,4296511⟩,
  ⟨4046027,4296429⟩,
  ⟨4045940,4296347⟩,
  ⟨4045853,4296265⟩,
  ⟨4045766,4296182⟩,
  ⟨4045679,4296100⟩,
  ⟨4045593,4296018⟩,
  ⟨4045506,4295936⟩,
  ⟨4045419,4295853⟩,
  ⟨4045332,4295771⟩,
  ⟨4045245,4295689⟩,
  ⟨4045159,4295607⟩,
  ⟨4045072,4295525⟩,
  ⟨4044985,4295443⟩,
  ⟨4044898,4295361⟩,
  ⟨4044812,4295279⟩,
  ⟨4044725,4295196⟩,
  ⟨4044638,4295114⟩
]

theorem screenB552400Block05376_05408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05376 screenB552400Boundary05408 screenB552400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5376 screenB552400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05408_05440 : List CellEndpoint := [
  ⟨4044552,4295032⟩,
  ⟨4044465,4294950⟩,
  ⟨4044378,4294868⟩,
  ⟨4044292,4294786⟩,
  ⟨4044205,4294704⟩,
  ⟨4044119,4294622⟩,
  ⟨4044032,4294540⟩,
  ⟨4043945,4294458⟩,
  ⟨4043859,4294376⟩,
  ⟨4043772,4294294⟩,
  ⟨4043686,4294213⟩,
  ⟨4043599,4294131⟩,
  ⟨4043513,4294049⟩,
  ⟨4043426,4293967⟩,
  ⟨4043340,4293885⟩,
  ⟨4043254,4293803⟩,
  ⟨4043167,4293721⟩,
  ⟨4043081,4293640⟩,
  ⟨4042994,4293558⟩,
  ⟨4042908,4293476⟩,
  ⟨4042821,4293394⟩,
  ⟨4042735,4293312⟩,
  ⟨4042649,4293231⟩,
  ⟨4042562,4293149⟩,
  ⟨4042476,4293067⟩,
  ⟨4042390,4292986⟩,
  ⟨4042304,4292904⟩,
  ⟨4042217,4292822⟩,
  ⟨4042131,4292740⟩,
  ⟨4042045,4292659⟩,
  ⟨4041958,4292577⟩,
  ⟨4041872,4292496⟩
]

theorem screenB552400Block05408_05440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05408 screenB552400Boundary05440 screenB552400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5408 screenB552400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05440_05472 : List CellEndpoint := [
  ⟨4041786,4292414⟩,
  ⟨4041700,4292332⟩,
  ⟨4041614,4292251⟩,
  ⟨4041528,4292169⟩,
  ⟨4041441,4292088⟩,
  ⟨4041355,4292006⟩,
  ⟨4041269,4291925⟩,
  ⟨4041183,4291843⟩,
  ⟨4041097,4291762⟩,
  ⟨4041011,4291680⟩,
  ⟨4040925,4291599⟩,
  ⟨4040839,4291517⟩,
  ⟨4040753,4291436⟩,
  ⟨4040667,4291354⟩,
  ⟨4040581,4291273⟩,
  ⟨4040495,4291191⟩,
  ⟨4040409,4291110⟩,
  ⟨4040323,4291029⟩,
  ⟨4040237,4290947⟩,
  ⟨4040151,4290866⟩,
  ⟨4040065,4290785⟩,
  ⟨4039979,4290703⟩,
  ⟨4039893,4290622⟩,
  ⟨4039807,4290541⟩,
  ⟨4039721,4290459⟩,
  ⟨4039635,4290378⟩,
  ⟨4039550,4290297⟩,
  ⟨4039464,4290215⟩,
  ⟨4039378,4290134⟩,
  ⟨4039292,4290053⟩,
  ⟨4039206,4289972⟩,
  ⟨4039121,4289891⟩
]

theorem screenB552400Block05440_05472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05440 screenB552400Boundary05472 screenB552400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5440 screenB552400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05472_05504 : List CellEndpoint := [
  ⟨4039035,4289809⟩,
  ⟨4038949,4289728⟩,
  ⟨4038863,4289647⟩,
  ⟨4038778,4289566⟩,
  ⟨4038692,4289485⟩,
  ⟨4038606,4289404⟩,
  ⟨4038521,4289323⟩,
  ⟨4038435,4289242⟩,
  ⟨4038349,4289160⟩,
  ⟨4038264,4289079⟩,
  ⟨4038178,4288998⟩,
  ⟨4038092,4288917⟩,
  ⟨4038007,4288836⟩,
  ⟨4037921,4288755⟩,
  ⟨4037836,4288674⟩,
  ⟨4037750,4288593⟩,
  ⟨4037665,4288512⟩,
  ⟨4037579,4288431⟩,
  ⟨4037494,4288350⟩,
  ⟨4037408,4288270⟩,
  ⟨4037323,4288189⟩,
  ⟨4037237,4288108⟩,
  ⟨4037152,4288027⟩,
  ⟨4037066,4287946⟩,
  ⟨4036981,4287865⟩,
  ⟨4036895,4287784⟩,
  ⟨4036810,4287703⟩,
  ⟨4036725,4287623⟩,
  ⟨4036639,4287542⟩,
  ⟨4036554,4287461⟩,
  ⟨4036469,4287380⟩,
  ⟨4036383,4287299⟩
]

theorem screenB552400Block05472_05504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05472 screenB552400Boundary05504 screenB552400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5472 screenB552400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05504_05536 : List CellEndpoint := [
  ⟨4036298,4287219⟩,
  ⟨4036213,4287138⟩,
  ⟨4036127,4287057⟩,
  ⟨4036042,4286977⟩,
  ⟨4035957,4286896⟩,
  ⟨4035872,4286815⟩,
  ⟨4035786,4286734⟩,
  ⟨4035701,4286654⟩,
  ⟨4035616,4286573⟩,
  ⟨4035531,4286493⟩,
  ⟨4035446,4286412⟩,
  ⟨4035361,4286331⟩,
  ⟨4035275,4286251⟩,
  ⟨4035190,4286170⟩,
  ⟨4035105,4286090⟩,
  ⟨4035020,4286009⟩,
  ⟨4034935,4285928⟩,
  ⟨4034850,4285848⟩,
  ⟨4034765,4285767⟩,
  ⟨4034680,4285687⟩,
  ⟨4034595,4285606⟩,
  ⟨4034510,4285526⟩,
  ⟨4034425,4285445⟩,
  ⟨4034340,4285365⟩,
  ⟨4034255,4285285⟩,
  ⟨4034170,4285204⟩,
  ⟨4034085,4285124⟩,
  ⟨4034000,4285043⟩,
  ⟨4033915,4284963⟩,
  ⟨4033830,4284883⟩,
  ⟨4033745,4284802⟩,
  ⟨4033660,4284722⟩
]

theorem screenB552400Block05504_05536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05504 screenB552400Boundary05536 screenB552400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5504 screenB552400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05536_05568 : List CellEndpoint := [
  ⟨4033575,4284642⟩,
  ⟨4033490,4284561⟩,
  ⟨4033406,4284481⟩,
  ⟨4033321,4284401⟩,
  ⟨4033236,4284320⟩,
  ⟨4033151,4284240⟩,
  ⟨4033066,4284160⟩,
  ⟨4032982,4284080⟩,
  ⟨4032897,4283999⟩,
  ⟨4032812,4283919⟩,
  ⟨4032727,4283839⟩,
  ⟨4032643,4283759⟩,
  ⟨4032558,4283679⟩,
  ⟨4032473,4283598⟩,
  ⟨4032389,4283518⟩,
  ⟨4032304,4283438⟩,
  ⟨4032219,4283358⟩,
  ⟨4032135,4283278⟩,
  ⟨4032050,4283198⟩,
  ⟨4031965,4283118⟩,
  ⟨4031881,4283038⟩,
  ⟨4031796,4282958⟩,
  ⟨4031712,4282878⟩,
  ⟨4031627,4282798⟩,
  ⟨4031543,4282718⟩,
  ⟨4031458,4282638⟩,
  ⟨4031373,4282558⟩,
  ⟨4031289,4282478⟩,
  ⟨4031204,4282398⟩,
  ⟨4031120,4282318⟩,
  ⟨4031036,4282238⟩,
  ⟨4030951,4282158⟩
]

theorem screenB552400Block05536_05568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05536 screenB552400Boundary05568 screenB552400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5536 screenB552400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05568_05600 : List CellEndpoint := [
  ⟨4030867,4282078⟩,
  ⟨4030782,4281998⟩,
  ⟨4030698,4281918⟩,
  ⟨4030613,4281838⟩,
  ⟨4030529,4281758⟩,
  ⟨4030445,4281679⟩,
  ⟨4030360,4281599⟩,
  ⟨4030276,4281519⟩,
  ⟨4030192,4281439⟩,
  ⟨4030107,4281359⟩,
  ⟨4030023,4281279⟩,
  ⟨4029939,4281200⟩,
  ⟨4029854,4281120⟩,
  ⟨4029770,4281040⟩,
  ⟨4029686,4280960⟩,
  ⟨4029602,4280881⟩,
  ⟨4029517,4280801⟩,
  ⟨4029433,4280721⟩,
  ⟨4029349,4280642⟩,
  ⟨4029265,4280562⟩,
  ⟨4029181,4280482⟩,
  ⟨4029097,4280403⟩,
  ⟨4029012,4280323⟩,
  ⟨4028928,4280243⟩,
  ⟨4028844,4280164⟩,
  ⟨4028760,4280084⟩,
  ⟨4028676,4280005⟩,
  ⟨4028592,4279925⟩,
  ⟨4028508,4279846⟩,
  ⟨4028424,4279766⟩,
  ⟨4028340,4279687⟩,
  ⟨4028256,4279607⟩
]

theorem screenB552400Block05568_05600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05568 screenB552400Boundary05600 screenB552400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5568 screenB552400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05600_05632 : List CellEndpoint := [
  ⟨4028172,4279528⟩,
  ⟨4028088,4279448⟩,
  ⟨4028004,4279369⟩,
  ⟨4027920,4279289⟩,
  ⟨4027836,4279210⟩,
  ⟨4027752,4279130⟩,
  ⟨4027668,4279051⟩,
  ⟨4027584,4278971⟩,
  ⟨4027500,4278892⟩,
  ⟨4027416,4278813⟩,
  ⟨4027332,4278733⟩,
  ⟨4027249,4278654⟩,
  ⟨4027165,4278575⟩,
  ⟨4027081,4278495⟩,
  ⟨4026997,4278416⟩,
  ⟨4026913,4278337⟩,
  ⟨4026829,4278257⟩,
  ⟨4026746,4278178⟩,
  ⟨4026662,4278099⟩,
  ⟨4026578,4278019⟩,
  ⟨4026494,4277940⟩,
  ⟨4026411,4277861⟩,
  ⟨4026327,4277782⟩,
  ⟨4026243,4277703⟩,
  ⟨4026160,4277623⟩,
  ⟨4026076,4277544⟩,
  ⟨4025992,4277465⟩,
  ⟨4025909,4277386⟩,
  ⟨4025825,4277307⟩,
  ⟨4025741,4277228⟩,
  ⟨4025658,4277148⟩,
  ⟨4025574,4277069⟩
]

theorem screenB552400Block05600_05632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05600 screenB552400Boundary05632 screenB552400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5600 screenB552400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05632_05664 : List CellEndpoint := [
  ⟨4025491,4276990⟩,
  ⟨4025407,4276911⟩,
  ⟨4025323,4276832⟩,
  ⟨4025240,4276753⟩,
  ⟨4025156,4276674⟩,
  ⟨4025073,4276595⟩,
  ⟨4024989,4276516⟩,
  ⟨4024906,4276437⟩,
  ⟨4024822,4276358⟩,
  ⟨4024739,4276279⟩,
  ⟨4024655,4276200⟩,
  ⟨4024572,4276121⟩,
  ⟨4024489,4276042⟩,
  ⟨4024405,4275963⟩,
  ⟨4024322,4275884⟩,
  ⟨4024238,4275805⟩,
  ⟨4024155,4275727⟩,
  ⟨4024072,4275648⟩,
  ⟨4023988,4275569⟩,
  ⟨4023905,4275490⟩,
  ⟨4023822,4275411⟩,
  ⟨4023738,4275332⟩,
  ⟨4023655,4275253⟩,
  ⟨4023572,4275175⟩,
  ⟨4023489,4275096⟩,
  ⟨4023405,4275017⟩,
  ⟨4023322,4274938⟩,
  ⟨4023239,4274860⟩,
  ⟨4023156,4274781⟩,
  ⟨4023072,4274702⟩,
  ⟨4022989,4274623⟩,
  ⟨4022906,4274545⟩
]

theorem screenB552400Block05632_05664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05632 screenB552400Boundary05664 screenB552400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5632 screenB552400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05664_05696 : List CellEndpoint := [
  ⟨4022823,4274466⟩,
  ⟨4022740,4274387⟩,
  ⟨4022657,4274309⟩,
  ⟨4022574,4274230⟩,
  ⟨4022490,4274151⟩,
  ⟨4022407,4274073⟩,
  ⟨4022324,4273994⟩,
  ⟨4022241,4273916⟩,
  ⟨4022158,4273837⟩,
  ⟨4022075,4273758⟩,
  ⟨4021992,4273680⟩,
  ⟨4021909,4273601⟩,
  ⟨4021826,4273523⟩,
  ⟨4021743,4273444⟩,
  ⟨4021660,4273366⟩,
  ⟨4021577,4273287⟩,
  ⟨4021494,4273209⟩,
  ⟨4021411,4273130⟩,
  ⟨4021328,4273052⟩,
  ⟨4021245,4272973⟩,
  ⟨4021162,4272895⟩,
  ⟨4021080,4272817⟩,
  ⟨4020997,4272738⟩,
  ⟨4020914,4272660⟩,
  ⟨4020831,4272581⟩,
  ⟨4020748,4272503⟩,
  ⟨4020665,4272425⟩,
  ⟨4020583,4272346⟩,
  ⟨4020500,4272268⟩,
  ⟨4020417,4272190⟩,
  ⟨4020334,4272111⟩,
  ⟨4020251,4272033⟩
]

theorem screenB552400Block05664_05696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05664 screenB552400Boundary05696 screenB552400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5664 screenB552400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05696_05728 : List CellEndpoint := [
  ⟨4020169,4271955⟩,
  ⟨4020086,4271876⟩,
  ⟨4020003,4271798⟩,
  ⟨4019921,4271720⟩,
  ⟨4019838,4271642⟩,
  ⟨4019755,4271563⟩,
  ⟨4019672,4271485⟩,
  ⟨4019590,4271407⟩,
  ⟨4019507,4271329⟩,
  ⟨4019425,4271251⟩,
  ⟨4019342,4271173⟩,
  ⟨4019259,4271094⟩,
  ⟨4019177,4271016⟩,
  ⟨4019094,4270938⟩,
  ⟨4019012,4270860⟩,
  ⟨4018929,4270782⟩,
  ⟨4018847,4270704⟩,
  ⟨4018764,4270626⟩,
  ⟨4018681,4270548⟩,
  ⟨4018599,4270470⟩,
  ⟨4018516,4270392⟩,
  ⟨4018434,4270314⟩,
  ⟨4018352,4270236⟩,
  ⟨4018269,4270158⟩,
  ⟨4018187,4270080⟩,
  ⟨4018104,4270002⟩,
  ⟨4018022,4269924⟩,
  ⟨4017939,4269846⟩,
  ⟨4017857,4269768⟩,
  ⟨4017775,4269690⟩,
  ⟨4017692,4269612⟩,
  ⟨4017610,4269534⟩
]

theorem screenB552400Block05696_05728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05696 screenB552400Boundary05728 screenB552400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5696 screenB552400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05728_05760 : List CellEndpoint := [
  ⟨4017528,4269456⟩,
  ⟨4017445,4269378⟩,
  ⟨4017363,4269300⟩,
  ⟨4017281,4269223⟩,
  ⟨4017198,4269145⟩,
  ⟨4017116,4269067⟩,
  ⟨4017034,4268989⟩,
  ⟨4016952,4268911⟩,
  ⟨4016869,4268833⟩,
  ⟨4016787,4268756⟩,
  ⟨4016705,4268678⟩,
  ⟨4016623,4268600⟩,
  ⟨4016541,4268522⟩,
  ⟨4016459,4268445⟩,
  ⟨4016376,4268367⟩,
  ⟨4016294,4268289⟩,
  ⟨4016212,4268212⟩,
  ⟨4016130,4268134⟩,
  ⟨4016048,4268056⟩,
  ⟨4015966,4267979⟩,
  ⟨4015884,4267901⟩,
  ⟨4015802,4267823⟩,
  ⟨4015720,4267746⟩,
  ⟨4015638,4267668⟩,
  ⟨4015556,4267590⟩,
  ⟨4015473,4267513⟩,
  ⟨4015391,4267435⟩,
  ⟨4015309,4267358⟩,
  ⟨4015228,4267280⟩,
  ⟨4015146,4267203⟩,
  ⟨4015064,4267125⟩,
  ⟨4014982,4267048⟩
]

theorem screenB552400Block05728_05760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05728 screenB552400Boundary05760 screenB552400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5728 screenB552400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05760_05792 : List CellEndpoint := [
  ⟨4014900,4266970⟩,
  ⟨4014818,4266893⟩,
  ⟨4014736,4266815⟩,
  ⟨4014654,4266738⟩,
  ⟨4014572,4266660⟩,
  ⟨4014490,4266583⟩,
  ⟨4014408,4266505⟩,
  ⟨4014327,4266428⟩,
  ⟨4014245,4266351⟩,
  ⟨4014163,4266273⟩,
  ⟨4014081,4266196⟩,
  ⟨4013999,4266118⟩,
  ⟨4013918,4266041⟩,
  ⟨4013836,4265964⟩,
  ⟨4013754,4265886⟩,
  ⟨4013672,4265809⟩,
  ⟨4013591,4265732⟩,
  ⟨4013509,4265654⟩,
  ⟨4013427,4265577⟩,
  ⟨4013346,4265500⟩,
  ⟨4013264,4265423⟩,
  ⟨4013182,4265345⟩,
  ⟨4013101,4265268⟩,
  ⟨4013019,4265191⟩,
  ⟨4012937,4265114⟩,
  ⟨4012856,4265037⟩,
  ⟨4012774,4264959⟩,
  ⟨4012693,4264882⟩,
  ⟨4012611,4264805⟩,
  ⟨4012529,4264728⟩,
  ⟨4012448,4264651⟩,
  ⟨4012366,4264574⟩
]

theorem screenB552400Block05760_05792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05760 screenB552400Boundary05792 screenB552400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5760 screenB552400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05792_05824 : List CellEndpoint := [
  ⟨4012285,4264497⟩,
  ⟨4012203,4264419⟩,
  ⟨4012122,4264342⟩,
  ⟨4012040,4264265⟩,
  ⟨4011959,4264188⟩,
  ⟨4011877,4264111⟩,
  ⟨4011796,4264034⟩,
  ⟨4011714,4263957⟩,
  ⟨4011633,4263880⟩,
  ⟨4011552,4263803⟩,
  ⟨4011470,4263726⟩,
  ⟨4011389,4263649⟩,
  ⟨4011307,4263572⟩,
  ⟨4011226,4263495⟩,
  ⟨4011145,4263418⟩,
  ⟨4011063,4263341⟩,
  ⟨4010982,4263264⟩,
  ⟨4010901,4263188⟩,
  ⟨4010820,4263111⟩,
  ⟨4010738,4263034⟩,
  ⟨4010657,4262957⟩,
  ⟨4010576,4262880⟩,
  ⟨4010494,4262803⟩,
  ⟨4010413,4262726⟩,
  ⟨4010332,4262649⟩,
  ⟨4010251,4262573⟩,
  ⟨4010170,4262496⟩,
  ⟨4010088,4262419⟩,
  ⟨4010007,4262342⟩,
  ⟨4009926,4262266⟩,
  ⟨4009845,4262189⟩,
  ⟨4009764,4262112⟩
]

theorem screenB552400Block05792_05824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05792 screenB552400Boundary05824 screenB552400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5792 screenB552400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05824_05856 : List CellEndpoint := [
  ⟨4009683,4262035⟩,
  ⟨4009602,4261959⟩,
  ⟨4009520,4261882⟩,
  ⟨4009439,4261805⟩,
  ⟨4009358,4261729⟩,
  ⟨4009277,4261652⟩,
  ⟨4009196,4261575⟩,
  ⟨4009115,4261499⟩,
  ⟨4009034,4261422⟩,
  ⟨4008953,4261345⟩,
  ⟨4008872,4261269⟩,
  ⟨4008791,4261192⟩,
  ⟨4008710,4261116⟩,
  ⟨4008629,4261039⟩,
  ⟨4008548,4260962⟩,
  ⟨4008467,4260886⟩,
  ⟨4008386,4260809⟩,
  ⟨4008305,4260733⟩,
  ⟨4008225,4260656⟩,
  ⟨4008144,4260580⟩,
  ⟨4008063,4260503⟩,
  ⟨4007982,4260427⟩,
  ⟨4007901,4260350⟩,
  ⟨4007820,4260274⟩,
  ⟨4007739,4260197⟩,
  ⟨4007659,4260121⟩,
  ⟨4007578,4260045⟩,
  ⟨4007497,4259968⟩,
  ⟨4007416,4259892⟩,
  ⟨4007335,4259815⟩,
  ⟨4007255,4259739⟩,
  ⟨4007174,4259663⟩
]

theorem screenB552400Block05824_05856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05824 screenB552400Boundary05856 screenB552400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5824 screenB552400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05856_05888 : List CellEndpoint := [
  ⟨4007093,4259586⟩,
  ⟨4007012,4259510⟩,
  ⟨4006932,4259434⟩,
  ⟨4006851,4259357⟩,
  ⟨4006770,4259281⟩,
  ⟨4006690,4259205⟩,
  ⟨4006609,4259128⟩,
  ⟨4006528,4259052⟩,
  ⟨4006448,4258976⟩,
  ⟨4006367,4258900⟩,
  ⟨4006287,4258823⟩,
  ⟨4006206,4258747⟩,
  ⟨4006125,4258671⟩,
  ⟨4006045,4258595⟩,
  ⟨4005964,4258519⟩,
  ⟨4005884,4258443⟩,
  ⟨4005803,4258366⟩,
  ⟨4005723,4258290⟩,
  ⟨4005642,4258214⟩,
  ⟨4005562,4258138⟩,
  ⟨4005481,4258062⟩,
  ⟨4005401,4257986⟩,
  ⟨4005320,4257910⟩,
  ⟨4005240,4257834⟩,
  ⟨4005159,4257757⟩,
  ⟨4005079,4257681⟩,
  ⟨4004998,4257605⟩,
  ⟨4004918,4257529⟩,
  ⟨4004838,4257453⟩,
  ⟨4004757,4257377⟩,
  ⟨4004677,4257301⟩,
  ⟨4004597,4257225⟩
]

theorem screenB552400Block05856_05888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05856 screenB552400Boundary05888 screenB552400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5856 screenB552400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05888_05920 : List CellEndpoint := [
  ⟨4004516,4257149⟩,
  ⟨4004436,4257073⟩,
  ⟨4004356,4256997⟩,
  ⟨4004275,4256922⟩,
  ⟨4004195,4256846⟩,
  ⟨4004115,4256770⟩,
  ⟨4004034,4256694⟩,
  ⟨4003954,4256618⟩,
  ⟨4003874,4256542⟩,
  ⟨4003794,4256466⟩,
  ⟨4003714,4256390⟩,
  ⟨4003633,4256314⟩,
  ⟨4003553,4256239⟩,
  ⟨4003473,4256163⟩,
  ⟨4003393,4256087⟩,
  ⟨4003313,4256011⟩,
  ⟨4003232,4255935⟩,
  ⟨4003152,4255860⟩,
  ⟨4003072,4255784⟩,
  ⟨4002992,4255708⟩,
  ⟨4002912,4255632⟩,
  ⟨4002832,4255557⟩,
  ⟨4002752,4255481⟩,
  ⟨4002672,4255405⟩,
  ⟨4002592,4255330⟩,
  ⟨4002512,4255254⟩,
  ⟨4002432,4255178⟩,
  ⟨4002352,4255102⟩,
  ⟨4002272,4255027⟩,
  ⟨4002192,4254951⟩,
  ⟨4002112,4254876⟩,
  ⟨4002032,4254800⟩
]

theorem screenB552400Block05888_05920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05888 screenB552400Boundary05920 screenB552400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5888 screenB552400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05920_05952 : List CellEndpoint := [
  ⟨4001952,4254724⟩,
  ⟨4001872,4254649⟩,
  ⟨4001792,4254573⟩,
  ⟨4001712,4254498⟩,
  ⟨4001632,4254422⟩,
  ⟨4001552,4254347⟩,
  ⟨4001472,4254271⟩,
  ⟨4001392,4254195⟩,
  ⟨4001313,4254120⟩,
  ⟨4001233,4254044⟩,
  ⟨4001153,4253969⟩,
  ⟨4001073,4253894⟩,
  ⟨4000993,4253818⟩,
  ⟨4000913,4253743⟩,
  ⟨4000834,4253667⟩,
  ⟨4000754,4253592⟩,
  ⟨4000674,4253516⟩,
  ⟨4000594,4253441⟩,
  ⟨4000515,4253366⟩,
  ⟨4000435,4253290⟩,
  ⟨4000355,4253215⟩,
  ⟨4000275,4253139⟩,
  ⟨4000196,4253064⟩,
  ⟨4000116,4252989⟩,
  ⟨4000036,4252913⟩,
  ⟨3999957,4252838⟩,
  ⟨3999877,4252763⟩,
  ⟨3999798,4252687⟩,
  ⟨3999718,4252612⟩,
  ⟨3999638,4252537⟩,
  ⟨3999559,4252462⟩,
  ⟨3999479,4252386⟩
]

theorem screenB552400Block05920_05952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05920 screenB552400Boundary05952 screenB552400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5920 screenB552400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05952_05984 : List CellEndpoint := [
  ⟨3999400,4252311⟩,
  ⟨3999320,4252236⟩,
  ⟨3999240,4252161⟩,
  ⟨3999161,4252086⟩,
  ⟨3999081,4252010⟩,
  ⟨3999002,4251935⟩,
  ⟨3998922,4251860⟩,
  ⟨3998843,4251785⟩,
  ⟨3998763,4251710⟩,
  ⟨3998684,4251635⟩,
  ⟨3998604,4251559⟩,
  ⟨3998525,4251484⟩,
  ⟨3998446,4251409⟩,
  ⟨3998366,4251334⟩,
  ⟨3998287,4251259⟩,
  ⟨3998207,4251184⟩,
  ⟨3998128,4251109⟩,
  ⟨3998049,4251034⟩,
  ⟨3997969,4250959⟩,
  ⟨3997890,4250884⟩,
  ⟨3997811,4250809⟩,
  ⟨3997731,4250734⟩,
  ⟨3997652,4250659⟩,
  ⟨3997573,4250584⟩,
  ⟨3997493,4250509⟩,
  ⟨3997414,4250434⟩,
  ⟨3997335,4250359⟩,
  ⟨3997256,4250284⟩,
  ⟨3997176,4250209⟩,
  ⟨3997097,4250134⟩,
  ⟨3997018,4250059⟩,
  ⟨3996939,4249985⟩
]

theorem screenB552400Block05952_05984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05952 screenB552400Boundary05984 screenB552400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5952 screenB552400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05984_06016 : List CellEndpoint := [
  ⟨3996859,4249910⟩,
  ⟨3996780,4249835⟩,
  ⟨3996701,4249760⟩,
  ⟨3996622,4249685⟩,
  ⟨3996543,4249610⟩,
  ⟨3996464,4249536⟩,
  ⟨3996384,4249461⟩,
  ⟨3996305,4249386⟩,
  ⟨3996226,4249311⟩,
  ⟨3996147,4249236⟩,
  ⟨3996068,4249162⟩,
  ⟨3995989,4249087⟩,
  ⟨3995910,4249012⟩,
  ⟨3995831,4248937⟩,
  ⟨3995752,4248863⟩,
  ⟨3995673,4248788⟩,
  ⟨3995594,4248713⟩,
  ⟨3995515,4248639⟩,
  ⟨3995436,4248564⟩,
  ⟨3995357,4248489⟩,
  ⟨3995278,4248415⟩,
  ⟨3995199,4248340⟩,
  ⟨3995120,4248265⟩,
  ⟨3995041,4248191⟩,
  ⟨3994962,4248116⟩,
  ⟨3994883,4248042⟩,
  ⟨3994804,4247967⟩,
  ⟨3994726,4247892⟩,
  ⟨3994647,4247818⟩,
  ⟨3994568,4247743⟩,
  ⟨3994489,4247669⟩,
  ⟨3994410,4247594⟩
]

theorem screenB552400Block05984_06016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05984 screenB552400Boundary06016 screenB552400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5984 screenB552400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06016_06048 : List CellEndpoint := [
  ⟨3994331,4247520⟩,
  ⟨3994253,4247445⟩,
  ⟨3994174,4247371⟩,
  ⟨3994095,4247296⟩,
  ⟨3994016,4247222⟩,
  ⟨3993937,4247147⟩,
  ⟨3993859,4247073⟩,
  ⟨3993780,4246999⟩,
  ⟨3993701,4246924⟩,
  ⟨3993623,4246850⟩,
  ⟨3993544,4246775⟩,
  ⟨3993465,4246701⟩,
  ⟨3993386,4246627⟩,
  ⟨3993308,4246552⟩,
  ⟨3993229,4246478⟩,
  ⟨3993150,4246404⟩,
  ⟨3993072,4246329⟩,
  ⟨3992993,4246255⟩,
  ⟨3992915,4246181⟩,
  ⟨3992836,4246106⟩,
  ⟨3992757,4246032⟩,
  ⟨3992679,4245958⟩,
  ⟨3992600,4245883⟩,
  ⟨3992522,4245809⟩,
  ⟨3992443,4245735⟩,
  ⟨3992365,4245661⟩,
  ⟨3992286,4245586⟩,
  ⟨3992208,4245512⟩,
  ⟨3992129,4245438⟩,
  ⟨3992051,4245364⟩,
  ⟨3991972,4245290⟩,
  ⟨3991894,4245216⟩
]

theorem screenB552400Block06016_06048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06016 screenB552400Boundary06048 screenB552400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6016 screenB552400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06048_06080 : List CellEndpoint := [
  ⟨3991815,4245141⟩,
  ⟨3991737,4245067⟩,
  ⟨3991658,4244993⟩,
  ⟨3991580,4244919⟩,
  ⟨3991502,4244845⟩,
  ⟨3991423,4244771⟩,
  ⟨3991345,4244697⟩,
  ⟨3991266,4244623⟩,
  ⟨3991188,4244549⟩,
  ⟨3991110,4244474⟩,
  ⟨3991031,4244400⟩,
  ⟨3990953,4244326⟩,
  ⟨3990875,4244252⟩,
  ⟨3990796,4244178⟩,
  ⟨3990718,4244104⟩,
  ⟨3990640,4244030⟩,
  ⟨3990562,4243956⟩,
  ⟨3990483,4243882⟩,
  ⟨3990405,4243809⟩,
  ⟨3990327,4243735⟩,
  ⟨3990249,4243661⟩,
  ⟨3990170,4243587⟩,
  ⟨3990092,4243513⟩,
  ⟨3990014,4243439⟩,
  ⟨3989936,4243365⟩,
  ⟨3989858,4243291⟩,
  ⟨3989780,4243217⟩,
  ⟨3989701,4243143⟩,
  ⟨3989623,4243070⟩,
  ⟨3989545,4242996⟩,
  ⟨3989467,4242922⟩,
  ⟨3989389,4242848⟩
]

theorem screenB552400Block06048_06080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06048 screenB552400Boundary06080 screenB552400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6048 screenB552400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06080_06112 : List CellEndpoint := [
  ⟨3989311,4242774⟩,
  ⟨3989233,4242700⟩,
  ⟨3989155,4242627⟩,
  ⟨3989077,4242553⟩,
  ⟨3988999,4242479⟩,
  ⟨3988921,4242405⟩,
  ⟨3988843,4242332⟩,
  ⟨3988765,4242258⟩,
  ⟨3988687,4242184⟩,
  ⟨3988609,4242111⟩,
  ⟨3988531,4242037⟩,
  ⟨3988453,4241963⟩,
  ⟨3988375,4241890⟩,
  ⟨3988297,4241816⟩,
  ⟨3988219,4241742⟩,
  ⟨3988141,4241669⟩,
  ⟨3988063,4241595⟩,
  ⟨3987985,4241521⟩,
  ⟨3987907,4241448⟩,
  ⟨3987829,4241374⟩,
  ⟨3987752,4241301⟩,
  ⟨3987674,4241227⟩,
  ⟨3987596,4241153⟩,
  ⟨3987518,4241080⟩,
  ⟨3987440,4241006⟩,
  ⟨3987362,4240933⟩,
  ⟨3987285,4240859⟩,
  ⟨3987207,4240786⟩,
  ⟨3987129,4240712⟩,
  ⟨3987051,4240639⟩,
  ⟨3986974,4240565⟩,
  ⟨3986896,4240492⟩
]

theorem screenB552400Block06080_06112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06080 screenB552400Boundary06112 screenB552400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6080 screenB552400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06112_06144 : List CellEndpoint := [
  ⟨3986818,4240418⟩,
  ⟨3986740,4240345⟩,
  ⟨3986663,4240272⟩,
  ⟨3986585,4240198⟩,
  ⟨3986507,4240125⟩,
  ⟨3986430,4240051⟩,
  ⟨3986352,4239978⟩,
  ⟨3986274,4239905⟩,
  ⟨3986197,4239831⟩,
  ⟨3986119,4239758⟩,
  ⟨3986042,4239685⟩,
  ⟨3985964,4239611⟩,
  ⟨3985886,4239538⟩,
  ⟨3985809,4239465⟩,
  ⟨3985731,4239391⟩,
  ⟨3985654,4239318⟩,
  ⟨3985576,4239245⟩,
  ⟨3985499,4239171⟩,
  ⟨3985421,4239098⟩,
  ⟨3985344,4239025⟩,
  ⟨3985266,4238952⟩,
  ⟨3985189,4238878⟩,
  ⟨3985111,4238805⟩,
  ⟨3985034,4238732⟩,
  ⟨3984956,4238659⟩,
  ⟨3984879,4238586⟩,
  ⟨3984801,4238512⟩,
  ⟨3984724,4238439⟩,
  ⟨3984646,4238366⟩,
  ⟨3984569,4238293⟩,
  ⟨3984492,4238220⟩,
  ⟨3984414,4238147⟩
]

theorem screenB552400Block06112_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06112 screenB552400Boundary06144 screenB552400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6112 screenB552400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05120_05184 : List CellEndpoint := screenB552400Rows05120_05152++screenB552400Rows05152_05184
theorem screenB552400Block05120_05184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary05184 screenB552400Rows05120_05184 :=
  screenB552400Block05120_05152.append screenB552400Block05152_05184

def screenB552400Rows05184_05248 : List CellEndpoint := screenB552400Rows05184_05216++screenB552400Rows05216_05248
theorem screenB552400Block05184_05248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05184 screenB552400Boundary05248 screenB552400Rows05184_05248 :=
  screenB552400Block05184_05216.append screenB552400Block05216_05248

def screenB552400Rows05120_05248 : List CellEndpoint := screenB552400Rows05120_05184++screenB552400Rows05184_05248
theorem screenB552400Block05120_05248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary05248 screenB552400Rows05120_05248 :=
  screenB552400Block05120_05184.append screenB552400Block05184_05248

def screenB552400Rows05248_05312 : List CellEndpoint := screenB552400Rows05248_05280++screenB552400Rows05280_05312
theorem screenB552400Block05248_05312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05248 screenB552400Boundary05312 screenB552400Rows05248_05312 :=
  screenB552400Block05248_05280.append screenB552400Block05280_05312

def screenB552400Rows05312_05376 : List CellEndpoint := screenB552400Rows05312_05344++screenB552400Rows05344_05376
theorem screenB552400Block05312_05376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05312 screenB552400Boundary05376 screenB552400Rows05312_05376 :=
  screenB552400Block05312_05344.append screenB552400Block05344_05376

def screenB552400Rows05248_05376 : List CellEndpoint := screenB552400Rows05248_05312++screenB552400Rows05312_05376
theorem screenB552400Block05248_05376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05248 screenB552400Boundary05376 screenB552400Rows05248_05376 :=
  screenB552400Block05248_05312.append screenB552400Block05312_05376

def screenB552400Rows05120_05376 : List CellEndpoint := screenB552400Rows05120_05248++screenB552400Rows05248_05376
theorem screenB552400Block05120_05376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary05376 screenB552400Rows05120_05376 :=
  screenB552400Block05120_05248.append screenB552400Block05248_05376

def screenB552400Rows05376_05440 : List CellEndpoint := screenB552400Rows05376_05408++screenB552400Rows05408_05440
theorem screenB552400Block05376_05440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05376 screenB552400Boundary05440 screenB552400Rows05376_05440 :=
  screenB552400Block05376_05408.append screenB552400Block05408_05440

def screenB552400Rows05440_05504 : List CellEndpoint := screenB552400Rows05440_05472++screenB552400Rows05472_05504
theorem screenB552400Block05440_05504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05440 screenB552400Boundary05504 screenB552400Rows05440_05504 :=
  screenB552400Block05440_05472.append screenB552400Block05472_05504

def screenB552400Rows05376_05504 : List CellEndpoint := screenB552400Rows05376_05440++screenB552400Rows05440_05504
theorem screenB552400Block05376_05504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05376 screenB552400Boundary05504 screenB552400Rows05376_05504 :=
  screenB552400Block05376_05440.append screenB552400Block05440_05504

def screenB552400Rows05504_05568 : List CellEndpoint := screenB552400Rows05504_05536++screenB552400Rows05536_05568
theorem screenB552400Block05504_05568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05504 screenB552400Boundary05568 screenB552400Rows05504_05568 :=
  screenB552400Block05504_05536.append screenB552400Block05536_05568

def screenB552400Rows05568_05632 : List CellEndpoint := screenB552400Rows05568_05600++screenB552400Rows05600_05632
theorem screenB552400Block05568_05632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05568 screenB552400Boundary05632 screenB552400Rows05568_05632 :=
  screenB552400Block05568_05600.append screenB552400Block05600_05632

def screenB552400Rows05504_05632 : List CellEndpoint := screenB552400Rows05504_05568++screenB552400Rows05568_05632
theorem screenB552400Block05504_05632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05504 screenB552400Boundary05632 screenB552400Rows05504_05632 :=
  screenB552400Block05504_05568.append screenB552400Block05568_05632

def screenB552400Rows05376_05632 : List CellEndpoint := screenB552400Rows05376_05504++screenB552400Rows05504_05632
theorem screenB552400Block05376_05632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05376 screenB552400Boundary05632 screenB552400Rows05376_05632 :=
  screenB552400Block05376_05504.append screenB552400Block05504_05632

def screenB552400Rows05120_05632 : List CellEndpoint := screenB552400Rows05120_05376++screenB552400Rows05376_05632
theorem screenB552400Block05120_05632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary05632 screenB552400Rows05120_05632 :=
  screenB552400Block05120_05376.append screenB552400Block05376_05632

def screenB552400Rows05632_05696 : List CellEndpoint := screenB552400Rows05632_05664++screenB552400Rows05664_05696
theorem screenB552400Block05632_05696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05632 screenB552400Boundary05696 screenB552400Rows05632_05696 :=
  screenB552400Block05632_05664.append screenB552400Block05664_05696

def screenB552400Rows05696_05760 : List CellEndpoint := screenB552400Rows05696_05728++screenB552400Rows05728_05760
theorem screenB552400Block05696_05760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05696 screenB552400Boundary05760 screenB552400Rows05696_05760 :=
  screenB552400Block05696_05728.append screenB552400Block05728_05760

def screenB552400Rows05632_05760 : List CellEndpoint := screenB552400Rows05632_05696++screenB552400Rows05696_05760
theorem screenB552400Block05632_05760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05632 screenB552400Boundary05760 screenB552400Rows05632_05760 :=
  screenB552400Block05632_05696.append screenB552400Block05696_05760

def screenB552400Rows05760_05824 : List CellEndpoint := screenB552400Rows05760_05792++screenB552400Rows05792_05824
theorem screenB552400Block05760_05824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05760 screenB552400Boundary05824 screenB552400Rows05760_05824 :=
  screenB552400Block05760_05792.append screenB552400Block05792_05824

def screenB552400Rows05824_05888 : List CellEndpoint := screenB552400Rows05824_05856++screenB552400Rows05856_05888
theorem screenB552400Block05824_05888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05824 screenB552400Boundary05888 screenB552400Rows05824_05888 :=
  screenB552400Block05824_05856.append screenB552400Block05856_05888

def screenB552400Rows05760_05888 : List CellEndpoint := screenB552400Rows05760_05824++screenB552400Rows05824_05888
theorem screenB552400Block05760_05888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05760 screenB552400Boundary05888 screenB552400Rows05760_05888 :=
  screenB552400Block05760_05824.append screenB552400Block05824_05888

def screenB552400Rows05632_05888 : List CellEndpoint := screenB552400Rows05632_05760++screenB552400Rows05760_05888
theorem screenB552400Block05632_05888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05632 screenB552400Boundary05888 screenB552400Rows05632_05888 :=
  screenB552400Block05632_05760.append screenB552400Block05760_05888

def screenB552400Rows05888_05952 : List CellEndpoint := screenB552400Rows05888_05920++screenB552400Rows05920_05952
theorem screenB552400Block05888_05952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05888 screenB552400Boundary05952 screenB552400Rows05888_05952 :=
  screenB552400Block05888_05920.append screenB552400Block05920_05952

def screenB552400Rows05952_06016 : List CellEndpoint := screenB552400Rows05952_05984++screenB552400Rows05984_06016
theorem screenB552400Block05952_06016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05952 screenB552400Boundary06016 screenB552400Rows05952_06016 :=
  screenB552400Block05952_05984.append screenB552400Block05984_06016

def screenB552400Rows05888_06016 : List CellEndpoint := screenB552400Rows05888_05952++screenB552400Rows05952_06016
theorem screenB552400Block05888_06016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05888 screenB552400Boundary06016 screenB552400Rows05888_06016 :=
  screenB552400Block05888_05952.append screenB552400Block05952_06016

def screenB552400Rows06016_06080 : List CellEndpoint := screenB552400Rows06016_06048++screenB552400Rows06048_06080
theorem screenB552400Block06016_06080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06016 screenB552400Boundary06080 screenB552400Rows06016_06080 :=
  screenB552400Block06016_06048.append screenB552400Block06048_06080

def screenB552400Rows06080_06144 : List CellEndpoint := screenB552400Rows06080_06112++screenB552400Rows06112_06144
theorem screenB552400Block06080_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06080 screenB552400Boundary06144 screenB552400Rows06080_06144 :=
  screenB552400Block06080_06112.append screenB552400Block06112_06144

def screenB552400Rows06016_06144 : List CellEndpoint := screenB552400Rows06016_06080++screenB552400Rows06080_06144
theorem screenB552400Block06016_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06016 screenB552400Boundary06144 screenB552400Rows06016_06144 :=
  screenB552400Block06016_06080.append screenB552400Block06080_06144

def screenB552400Rows05888_06144 : List CellEndpoint := screenB552400Rows05888_06016++screenB552400Rows06016_06144
theorem screenB552400Block05888_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05888 screenB552400Boundary06144 screenB552400Rows05888_06144 :=
  screenB552400Block05888_06016.append screenB552400Block06016_06144

def screenB552400Rows05632_06144 : List CellEndpoint := screenB552400Rows05632_05888++screenB552400Rows05888_06144
theorem screenB552400Block05632_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05632 screenB552400Boundary06144 screenB552400Rows05632_06144 :=
  screenB552400Block05632_05888.append screenB552400Block05888_06144

def screenB552400Rows05120_06144 : List CellEndpoint := screenB552400Rows05120_05632++screenB552400Rows05632_06144
theorem screenB552400Block05120_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05120 screenB552400Boundary06144 screenB552400Rows05120_06144 :=
  screenB552400Block05120_05632.append screenB552400Block05632_06144

end V8.RealModel.ScreenGrid
