import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows12288_12320 : List CellEndpoint := [
  ⟨3141913,3458360⟩,
  ⟨3141863,3458316⟩,
  ⟨3141813,3458272⟩,
  ⟨3141763,3458228⟩,
  ⟨3141713,3458184⟩,
  ⟨3141663,3458141⟩,
  ⟨3141614,3458097⟩,
  ⟨3141564,3458053⟩,
  ⟨3141514,3458009⟩,
  ⟨3141464,3457965⟩,
  ⟨3141414,3457921⟩,
  ⟨3141364,3457878⟩,
  ⟨3141314,3457834⟩,
  ⟨3141265,3457790⟩,
  ⟨3141215,3457746⟩,
  ⟨3141165,3457702⟩,
  ⟨3141115,3457659⟩,
  ⟨3141065,3457615⟩,
  ⟨3141015,3457571⟩,
  ⟨3140966,3457527⟩,
  ⟨3140916,3457483⟩,
  ⟨3140866,3457440⟩,
  ⟨3140816,3457396⟩,
  ⟨3140766,3457352⟩,
  ⟨3140716,3457308⟩,
  ⟨3140667,3457265⟩,
  ⟨3140617,3457221⟩,
  ⟨3140567,3457177⟩,
  ⟨3140517,3457133⟩,
  ⟨3140467,3457089⟩,
  ⟨3140418,3457046⟩,
  ⟨3140368,3457002⟩
]

theorem screenA101300Block12288_12320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12288 screenA101300Boundary12320 screenA101300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12288 screenA101300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12320_12352 : List CellEndpoint := [
  ⟨3140318,3456958⟩,
  ⟨3140268,3456914⟩,
  ⟨3140218,3456871⟩,
  ⟨3140169,3456827⟩,
  ⟨3140119,3456783⟩,
  ⟨3140069,3456740⟩,
  ⟨3140019,3456696⟩,
  ⟨3139970,3456652⟩,
  ⟨3139920,3456608⟩,
  ⟨3139870,3456565⟩,
  ⟨3139820,3456521⟩,
  ⟨3139770,3456477⟩,
  ⟨3139721,3456433⟩,
  ⟨3139671,3456390⟩,
  ⟨3139621,3456346⟩,
  ⟨3139571,3456302⟩,
  ⟨3139522,3456259⟩,
  ⟨3139472,3456215⟩,
  ⟨3139422,3456171⟩,
  ⟨3139372,3456128⟩,
  ⟨3139323,3456084⟩,
  ⟨3139273,3456040⟩,
  ⟨3139223,3455997⟩,
  ⟨3139174,3455953⟩,
  ⟨3139124,3455909⟩,
  ⟨3139074,3455866⟩,
  ⟨3139024,3455822⟩,
  ⟨3138975,3455778⟩,
  ⟨3138925,3455735⟩,
  ⟨3138875,3455691⟩,
  ⟨3138826,3455647⟩,
  ⟨3138776,3455604⟩
]

theorem screenA101300Block12320_12352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12320 screenA101300Boundary12352 screenA101300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12320 screenA101300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12352_12384 : List CellEndpoint := [
  ⟨3138726,3455560⟩,
  ⟨3138677,3455516⟩,
  ⟨3138627,3455473⟩,
  ⟨3138577,3455429⟩,
  ⟨3138527,3455385⟩,
  ⟨3138478,3455342⟩,
  ⟨3138428,3455298⟩,
  ⟨3138378,3455254⟩,
  ⟨3138329,3455211⟩,
  ⟨3138279,3455167⟩,
  ⟨3138229,3455124⟩,
  ⟨3138180,3455080⟩,
  ⟨3138130,3455036⟩,
  ⟨3138080,3454993⟩,
  ⟨3138031,3454949⟩,
  ⟨3137981,3454905⟩,
  ⟨3137932,3454862⟩,
  ⟨3137882,3454818⟩,
  ⟨3137832,3454775⟩,
  ⟨3137783,3454731⟩,
  ⟨3137733,3454688⟩,
  ⟨3137683,3454644⟩,
  ⟨3137634,3454600⟩,
  ⟨3137584,3454557⟩,
  ⟨3137534,3454513⟩,
  ⟨3137485,3454470⟩,
  ⟨3137435,3454426⟩,
  ⟨3137386,3454382⟩,
  ⟨3137336,3454339⟩,
  ⟨3137286,3454295⟩,
  ⟨3137237,3454252⟩,
  ⟨3137187,3454208⟩
]

theorem screenA101300Block12352_12384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12352 screenA101300Boundary12384 screenA101300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12352 screenA101300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12384_12416 : List CellEndpoint := [
  ⟨3137138,3454165⟩,
  ⟨3137088,3454121⟩,
  ⟨3137038,3454078⟩,
  ⟨3136989,3454034⟩,
  ⟨3136939,3453990⟩,
  ⟨3136890,3453947⟩,
  ⟨3136840,3453903⟩,
  ⟨3136791,3453860⟩,
  ⟨3136741,3453816⟩,
  ⟨3136691,3453773⟩,
  ⟨3136642,3453729⟩,
  ⟨3136592,3453686⟩,
  ⟨3136543,3453642⟩,
  ⟨3136493,3453599⟩,
  ⟨3136444,3453555⟩,
  ⟨3136394,3453512⟩,
  ⟨3136344,3453468⟩,
  ⟨3136295,3453425⟩,
  ⟨3136245,3453381⟩,
  ⟨3136196,3453338⟩,
  ⟨3136146,3453294⟩,
  ⟨3136097,3453251⟩,
  ⟨3136047,3453207⟩,
  ⟨3135998,3453164⟩,
  ⟨3135948,3453120⟩,
  ⟨3135899,3453077⟩,
  ⟨3135849,3453033⟩,
  ⟨3135800,3452990⟩,
  ⟨3135750,3452946⟩,
  ⟨3135701,3452903⟩,
  ⟨3135651,3452859⟩,
  ⟨3135602,3452816⟩
]

theorem screenA101300Block12384_12416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12384 screenA101300Boundary12416 screenA101300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12384 screenA101300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12416_12448 : List CellEndpoint := [
  ⟨3135552,3452773⟩,
  ⟨3135503,3452729⟩,
  ⟨3135453,3452686⟩,
  ⟨3135404,3452642⟩,
  ⟨3135354,3452599⟩,
  ⟨3135305,3452555⟩,
  ⟨3135255,3452512⟩,
  ⟨3135206,3452468⟩,
  ⟨3135156,3452425⟩,
  ⟨3135107,3452382⟩,
  ⟨3135057,3452338⟩,
  ⟨3135008,3452295⟩,
  ⟨3134958,3452251⟩,
  ⟨3134909,3452208⟩,
  ⟨3134859,3452164⟩,
  ⟨3134810,3452121⟩,
  ⟨3134760,3452078⟩,
  ⟨3134711,3452034⟩,
  ⟨3134661,3451991⟩,
  ⟨3134612,3451947⟩,
  ⟨3134563,3451904⟩,
  ⟨3134513,3451861⟩,
  ⟨3134464,3451817⟩,
  ⟨3134414,3451774⟩,
  ⟨3134365,3451731⟩,
  ⟨3134315,3451687⟩,
  ⟨3134266,3451644⟩,
  ⟨3134217,3451600⟩,
  ⟨3134167,3451557⟩,
  ⟨3134118,3451514⟩,
  ⟨3134068,3451470⟩,
  ⟨3134019,3451427⟩
]

theorem screenA101300Block12416_12448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12416 screenA101300Boundary12448 screenA101300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12416 screenA101300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12448_12480 : List CellEndpoint := [
  ⟨3133969,3451384⟩,
  ⟨3133920,3451340⟩,
  ⟨3133871,3451297⟩,
  ⟨3133821,3451253⟩,
  ⟨3133772,3451210⟩,
  ⟨3133722,3451167⟩,
  ⟨3133673,3451123⟩,
  ⟨3133624,3451080⟩,
  ⟨3133574,3451037⟩,
  ⟨3133525,3450993⟩,
  ⟨3133475,3450950⟩,
  ⟨3133426,3450907⟩,
  ⟨3133377,3450863⟩,
  ⟨3133327,3450820⟩,
  ⟨3133278,3450777⟩,
  ⟨3133228,3450734⟩,
  ⟨3133179,3450690⟩,
  ⟨3133130,3450647⟩,
  ⟨3133080,3450604⟩,
  ⟨3133031,3450560⟩,
  ⟨3132982,3450517⟩,
  ⟨3132932,3450474⟩,
  ⟨3132883,3450430⟩,
  ⟨3132834,3450387⟩,
  ⟨3132784,3450344⟩,
  ⟨3132735,3450301⟩,
  ⟨3132686,3450257⟩,
  ⟨3132636,3450214⟩,
  ⟨3132587,3450171⟩,
  ⟨3132538,3450127⟩,
  ⟨3132488,3450084⟩,
  ⟨3132439,3450041⟩
]

theorem screenA101300Block12448_12480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12448 screenA101300Boundary12480 screenA101300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12448 screenA101300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12480_12512 : List CellEndpoint := [
  ⟨3132390,3449998⟩,
  ⟨3132340,3449954⟩,
  ⟨3132291,3449911⟩,
  ⟨3132242,3449868⟩,
  ⟨3132192,3449825⟩,
  ⟨3132143,3449781⟩,
  ⟨3132094,3449738⟩,
  ⟨3132044,3449695⟩,
  ⟨3131995,3449652⟩,
  ⟨3131946,3449608⟩,
  ⟨3131896,3449565⟩,
  ⟨3131847,3449522⟩,
  ⟨3131798,3449479⟩,
  ⟨3131749,3449435⟩,
  ⟨3131699,3449392⟩,
  ⟨3131650,3449349⟩,
  ⟨3131601,3449306⟩,
  ⟨3131552,3449263⟩,
  ⟨3131502,3449219⟩,
  ⟨3131453,3449176⟩,
  ⟨3131404,3449133⟩,
  ⟨3131354,3449090⟩,
  ⟨3131305,3449047⟩,
  ⟨3131256,3449003⟩,
  ⟨3131207,3448960⟩,
  ⟨3131157,3448917⟩,
  ⟨3131108,3448874⟩,
  ⟨3131059,3448831⟩,
  ⟨3131010,3448787⟩,
  ⟨3130961,3448744⟩,
  ⟨3130911,3448701⟩,
  ⟨3130862,3448658⟩
]

theorem screenA101300Block12480_12512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12480 screenA101300Boundary12512 screenA101300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12480 screenA101300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12512_12544 : List CellEndpoint := [
  ⟨3130813,3448615⟩,
  ⟨3130764,3448572⟩,
  ⟨3130714,3448528⟩,
  ⟨3130665,3448485⟩,
  ⟨3130616,3448442⟩,
  ⟨3130567,3448399⟩,
  ⟨3130517,3448356⟩,
  ⟨3130468,3448313⟩,
  ⟨3130419,3448269⟩,
  ⟨3130370,3448226⟩,
  ⟨3130321,3448183⟩,
  ⟨3130271,3448140⟩,
  ⟨3130222,3448097⟩,
  ⟨3130173,3448054⟩,
  ⟨3130124,3448011⟩,
  ⟨3130075,3447968⟩,
  ⟨3130026,3447924⟩,
  ⟨3129976,3447881⟩,
  ⟨3129927,3447838⟩,
  ⟨3129878,3447795⟩,
  ⟨3129829,3447752⟩,
  ⟨3129780,3447709⟩,
  ⟨3129731,3447666⟩,
  ⟨3129681,3447623⟩,
  ⟨3129632,3447580⟩,
  ⟨3129583,3447536⟩,
  ⟨3129534,3447493⟩,
  ⟨3129485,3447450⟩,
  ⟨3129436,3447407⟩,
  ⟨3129386,3447364⟩,
  ⟨3129337,3447321⟩,
  ⟨3129288,3447278⟩
]

theorem screenA101300Block12512_12544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12512 screenA101300Boundary12544 screenA101300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12512 screenA101300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12544_12576 : List CellEndpoint := [
  ⟨3129239,3447235⟩,
  ⟨3129190,3447192⟩,
  ⟨3129141,3447149⟩,
  ⟨3129092,3447106⟩,
  ⟨3129042,3447063⟩,
  ⟨3128993,3447020⟩,
  ⟨3128944,3446977⟩,
  ⟨3128895,3446933⟩,
  ⟨3128846,3446890⟩,
  ⟨3128797,3446847⟩,
  ⟨3128748,3446804⟩,
  ⟨3128699,3446761⟩,
  ⟨3128650,3446718⟩,
  ⟨3128600,3446675⟩,
  ⟨3128551,3446632⟩,
  ⟨3128502,3446589⟩,
  ⟨3128453,3446546⟩,
  ⟨3128404,3446503⟩,
  ⟨3128355,3446460⟩,
  ⟨3128306,3446417⟩,
  ⟨3128257,3446374⟩,
  ⟨3128208,3446331⟩,
  ⟨3128159,3446288⟩,
  ⟨3128110,3446245⟩,
  ⟨3128061,3446202⟩,
  ⟨3128011,3446159⟩,
  ⟨3127962,3446116⟩,
  ⟨3127913,3446073⟩,
  ⟨3127864,3446030⟩,
  ⟨3127815,3445987⟩,
  ⟨3127766,3445944⟩,
  ⟨3127717,3445901⟩
]

theorem screenA101300Block12544_12576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12544 screenA101300Boundary12576 screenA101300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12544 screenA101300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12576_12608 : List CellEndpoint := [
  ⟨3127668,3445858⟩,
  ⟨3127619,3445815⟩,
  ⟨3127570,3445772⟩,
  ⟨3127521,3445729⟩,
  ⟨3127472,3445686⟩,
  ⟨3127423,3445643⟩,
  ⟨3127374,3445600⟩,
  ⟨3127325,3445557⟩,
  ⟨3127276,3445514⟩,
  ⟨3127227,3445471⟩,
  ⟨3127178,3445428⟩,
  ⟨3127129,3445386⟩,
  ⟨3127080,3445343⟩,
  ⟨3127031,3445300⟩,
  ⟨3126982,3445257⟩,
  ⟨3126933,3445214⟩,
  ⟨3126884,3445171⟩,
  ⟨3126835,3445128⟩,
  ⟨3126786,3445085⟩,
  ⟨3126737,3445042⟩,
  ⟨3126688,3444999⟩,
  ⟨3126639,3444956⟩,
  ⟨3126590,3444913⟩,
  ⟨3126541,3444870⟩,
  ⟨3126492,3444827⟩,
  ⟨3126443,3444785⟩,
  ⟨3126394,3444742⟩,
  ⟨3126345,3444699⟩,
  ⟨3126296,3444656⟩,
  ⟨3126247,3444613⟩,
  ⟨3126198,3444570⟩,
  ⟨3126149,3444527⟩
]

theorem screenA101300Block12576_12608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12576 screenA101300Boundary12608 screenA101300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12576 screenA101300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12608_12640 : List CellEndpoint := [
  ⟨3126100,3444484⟩,
  ⟨3126051,3444441⟩,
  ⟨3126002,3444399⟩,
  ⟨3125953,3444356⟩,
  ⟨3125904,3444313⟩,
  ⟨3125855,3444270⟩,
  ⟨3125806,3444227⟩,
  ⟨3125757,3444184⟩,
  ⟨3125709,3444141⟩,
  ⟨3125660,3444098⟩,
  ⟨3125611,3444056⟩,
  ⟨3125562,3444013⟩,
  ⟨3125513,3443970⟩,
  ⟨3125464,3443927⟩,
  ⟨3125415,3443884⟩,
  ⟨3125366,3443841⟩,
  ⟨3125317,3443799⟩,
  ⟨3125268,3443756⟩,
  ⟨3125219,3443713⟩,
  ⟨3125170,3443670⟩,
  ⟨3125121,3443627⟩,
  ⟨3125073,3443584⟩,
  ⟨3125024,3443542⟩,
  ⟨3124975,3443499⟩,
  ⟨3124926,3443456⟩,
  ⟨3124877,3443413⟩,
  ⟨3124828,3443370⟩,
  ⟨3124779,3443328⟩,
  ⟨3124730,3443285⟩,
  ⟨3124681,3443242⟩,
  ⟨3124633,3443199⟩,
  ⟨3124584,3443156⟩
]

theorem screenA101300Block12608_12640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12608 screenA101300Boundary12640 screenA101300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12608 screenA101300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12640_12672 : List CellEndpoint := [
  ⟨3124535,3443114⟩,
  ⟨3124486,3443071⟩,
  ⟨3124437,3443028⟩,
  ⟨3124388,3442985⟩,
  ⟨3124339,3442942⟩,
  ⟨3124291,3442900⟩,
  ⟨3124242,3442857⟩,
  ⟨3124193,3442814⟩,
  ⟨3124144,3442771⟩,
  ⟨3124095,3442729⟩,
  ⟨3124046,3442686⟩,
  ⟨3123998,3442643⟩,
  ⟨3123949,3442600⟩,
  ⟨3123900,3442558⟩,
  ⟨3123851,3442515⟩,
  ⟨3123802,3442472⟩,
  ⟨3123753,3442429⟩,
  ⟨3123705,3442387⟩,
  ⟨3123656,3442344⟩,
  ⟨3123607,3442301⟩,
  ⟨3123558,3442258⟩,
  ⟨3123509,3442216⟩,
  ⟨3123461,3442173⟩,
  ⟨3123412,3442130⟩,
  ⟨3123363,3442087⟩,
  ⟨3123314,3442045⟩,
  ⟨3123265,3442002⟩,
  ⟨3123217,3441959⟩,
  ⟨3123168,3441917⟩,
  ⟨3123119,3441874⟩,
  ⟨3123070,3441831⟩,
  ⟨3123021,3441788⟩
]

theorem screenA101300Block12640_12672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12640 screenA101300Boundary12672 screenA101300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12640 screenA101300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12672_12704 : List CellEndpoint := [
  ⟨3122973,3441746⟩,
  ⟨3122924,3441703⟩,
  ⟨3122875,3441660⟩,
  ⟨3122826,3441618⟩,
  ⟨3122777,3441575⟩,
  ⟨3122729,3441532⟩,
  ⟨3122680,3441490⟩,
  ⟨3122631,3441447⟩,
  ⟨3122582,3441404⟩,
  ⟨3122534,3441362⟩,
  ⟨3122485,3441319⟩,
  ⟨3122436,3441276⟩,
  ⟨3122387,3441234⟩,
  ⟨3122339,3441191⟩,
  ⟨3122290,3441148⟩,
  ⟨3122241,3441106⟩,
  ⟨3122192,3441063⟩,
  ⟨3122144,3441020⟩,
  ⟨3122095,3440978⟩,
  ⟨3122046,3440935⟩,
  ⟨3121998,3440892⟩,
  ⟨3121949,3440850⟩,
  ⟨3121900,3440807⟩,
  ⟨3121851,3440765⟩,
  ⟨3121803,3440722⟩,
  ⟨3121754,3440679⟩,
  ⟨3121705,3440637⟩,
  ⟨3121657,3440594⟩,
  ⟨3121608,3440551⟩,
  ⟨3121559,3440509⟩,
  ⟨3121511,3440466⟩,
  ⟨3121462,3440424⟩
]

theorem screenA101300Block12672_12704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12672 screenA101300Boundary12704 screenA101300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12672 screenA101300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12704_12736 : List CellEndpoint := [
  ⟨3121413,3440381⟩,
  ⟨3121364,3440338⟩,
  ⟨3121316,3440296⟩,
  ⟨3121267,3440253⟩,
  ⟨3121218,3440211⟩,
  ⟨3121170,3440168⟩,
  ⟨3121121,3440125⟩,
  ⟨3121072,3440083⟩,
  ⟨3121024,3440040⟩,
  ⟨3120975,3439998⟩,
  ⟨3120926,3439955⟩,
  ⟨3120878,3439912⟩,
  ⟨3120829,3439870⟩,
  ⟨3120780,3439827⟩,
  ⟨3120732,3439785⟩,
  ⟨3120683,3439742⟩,
  ⟨3120635,3439700⟩,
  ⟨3120586,3439657⟩,
  ⟨3120537,3439615⟩,
  ⟨3120489,3439572⟩,
  ⟨3120440,3439529⟩,
  ⟨3120391,3439487⟩,
  ⟨3120343,3439444⟩,
  ⟨3120294,3439402⟩,
  ⟨3120245,3439359⟩,
  ⟨3120197,3439317⟩,
  ⟨3120148,3439274⟩,
  ⟨3120100,3439232⟩,
  ⟨3120051,3439189⟩,
  ⟨3120002,3439147⟩,
  ⟨3119954,3439104⟩,
  ⟨3119905,3439062⟩
]

theorem screenA101300Block12704_12736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12704 screenA101300Boundary12736 screenA101300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12704 screenA101300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12736_12768 : List CellEndpoint := [
  ⟨3119857,3439019⟩,
  ⟨3119808,3438977⟩,
  ⟨3119759,3438934⟩,
  ⟨3119711,3438892⟩,
  ⟨3119662,3438849⟩,
  ⟨3119614,3438807⟩,
  ⟨3119565,3438764⟩,
  ⟨3119517,3438722⟩,
  ⟨3119468,3438679⟩,
  ⟨3119419,3438637⟩,
  ⟨3119371,3438594⟩,
  ⟨3119322,3438552⟩,
  ⟨3119274,3438509⟩,
  ⟨3119225,3438467⟩,
  ⟨3119177,3438424⟩,
  ⟨3119128,3438382⟩,
  ⟨3119079,3438339⟩,
  ⟨3119031,3438297⟩,
  ⟨3118982,3438254⟩,
  ⟨3118934,3438212⟩,
  ⟨3118885,3438169⟩,
  ⟨3118837,3438127⟩,
  ⟨3118788,3438085⟩,
  ⟨3118740,3438042⟩,
  ⟨3118691,3438000⟩,
  ⟨3118643,3437957⟩,
  ⟨3118594,3437915⟩,
  ⟨3118546,3437872⟩,
  ⟨3118497,3437830⟩,
  ⟨3118449,3437787⟩,
  ⟨3118400,3437745⟩,
  ⟨3118351,3437703⟩
]

theorem screenA101300Block12736_12768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12736 screenA101300Boundary12768 screenA101300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12736 screenA101300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12768_12800 : List CellEndpoint := [
  ⟨3118303,3437660⟩,
  ⟨3118254,3437618⟩,
  ⟨3118206,3437575⟩,
  ⟨3118157,3437533⟩,
  ⟨3118109,3437491⟩,
  ⟨3118060,3437448⟩,
  ⟨3118012,3437406⟩,
  ⟨3117963,3437363⟩,
  ⟨3117915,3437321⟩,
  ⟨3117866,3437279⟩,
  ⟨3117818,3437236⟩,
  ⟨3117770,3437194⟩,
  ⟨3117721,3437151⟩,
  ⟨3117673,3437109⟩,
  ⟨3117624,3437067⟩,
  ⟨3117576,3437024⟩,
  ⟨3117527,3436982⟩,
  ⟨3117479,3436939⟩,
  ⟨3117430,3436897⟩,
  ⟨3117382,3436855⟩,
  ⟨3117333,3436812⟩,
  ⟨3117285,3436770⟩,
  ⟨3117236,3436728⟩,
  ⟨3117188,3436685⟩,
  ⟨3117139,3436643⟩,
  ⟨3117091,3436601⟩,
  ⟨3117043,3436558⟩,
  ⟨3116994,3436516⟩,
  ⟨3116946,3436474⟩,
  ⟨3116897,3436431⟩,
  ⟨3116849,3436389⟩,
  ⟨3116800,3436347⟩
]

theorem screenA101300Block12768_12800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12768 screenA101300Boundary12800 screenA101300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12768 screenA101300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12288_12352 : List CellEndpoint := screenA101300Rows12288_12320++screenA101300Rows12320_12352
theorem screenA101300Block12288_12352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12288 screenA101300Boundary12352 screenA101300Rows12288_12352 :=
  screenA101300Block12288_12320.append screenA101300Block12320_12352

def screenA101300Rows12352_12416 : List CellEndpoint := screenA101300Rows12352_12384++screenA101300Rows12384_12416
theorem screenA101300Block12352_12416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12352 screenA101300Boundary12416 screenA101300Rows12352_12416 :=
  screenA101300Block12352_12384.append screenA101300Block12384_12416

def screenA101300Rows12288_12416 : List CellEndpoint := screenA101300Rows12288_12352++screenA101300Rows12352_12416
theorem screenA101300Block12288_12416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12288 screenA101300Boundary12416 screenA101300Rows12288_12416 :=
  screenA101300Block12288_12352.append screenA101300Block12352_12416

def screenA101300Rows12416_12480 : List CellEndpoint := screenA101300Rows12416_12448++screenA101300Rows12448_12480
theorem screenA101300Block12416_12480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12416 screenA101300Boundary12480 screenA101300Rows12416_12480 :=
  screenA101300Block12416_12448.append screenA101300Block12448_12480

def screenA101300Rows12480_12544 : List CellEndpoint := screenA101300Rows12480_12512++screenA101300Rows12512_12544
theorem screenA101300Block12480_12544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12480 screenA101300Boundary12544 screenA101300Rows12480_12544 :=
  screenA101300Block12480_12512.append screenA101300Block12512_12544

def screenA101300Rows12416_12544 : List CellEndpoint := screenA101300Rows12416_12480++screenA101300Rows12480_12544
theorem screenA101300Block12416_12544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12416 screenA101300Boundary12544 screenA101300Rows12416_12544 :=
  screenA101300Block12416_12480.append screenA101300Block12480_12544

def screenA101300Rows12288_12544 : List CellEndpoint := screenA101300Rows12288_12416++screenA101300Rows12416_12544
theorem screenA101300Block12288_12544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12288 screenA101300Boundary12544 screenA101300Rows12288_12544 :=
  screenA101300Block12288_12416.append screenA101300Block12416_12544

def screenA101300Rows12544_12608 : List CellEndpoint := screenA101300Rows12544_12576++screenA101300Rows12576_12608
theorem screenA101300Block12544_12608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12544 screenA101300Boundary12608 screenA101300Rows12544_12608 :=
  screenA101300Block12544_12576.append screenA101300Block12576_12608

def screenA101300Rows12608_12672 : List CellEndpoint := screenA101300Rows12608_12640++screenA101300Rows12640_12672
theorem screenA101300Block12608_12672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12608 screenA101300Boundary12672 screenA101300Rows12608_12672 :=
  screenA101300Block12608_12640.append screenA101300Block12640_12672

def screenA101300Rows12544_12672 : List CellEndpoint := screenA101300Rows12544_12608++screenA101300Rows12608_12672
theorem screenA101300Block12544_12672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12544 screenA101300Boundary12672 screenA101300Rows12544_12672 :=
  screenA101300Block12544_12608.append screenA101300Block12608_12672

def screenA101300Rows12672_12736 : List CellEndpoint := screenA101300Rows12672_12704++screenA101300Rows12704_12736
theorem screenA101300Block12672_12736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12672 screenA101300Boundary12736 screenA101300Rows12672_12736 :=
  screenA101300Block12672_12704.append screenA101300Block12704_12736

def screenA101300Rows12736_12800 : List CellEndpoint := screenA101300Rows12736_12768++screenA101300Rows12768_12800
theorem screenA101300Block12736_12800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12736 screenA101300Boundary12800 screenA101300Rows12736_12800 :=
  screenA101300Block12736_12768.append screenA101300Block12768_12800

def screenA101300Rows12672_12800 : List CellEndpoint := screenA101300Rows12672_12736++screenA101300Rows12736_12800
theorem screenA101300Block12672_12800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12672 screenA101300Boundary12800 screenA101300Rows12672_12800 :=
  screenA101300Block12672_12736.append screenA101300Block12736_12800

def screenA101300Rows12544_12800 : List CellEndpoint := screenA101300Rows12544_12672++screenA101300Rows12672_12800
theorem screenA101300Block12544_12800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12544 screenA101300Boundary12800 screenA101300Rows12544_12800 :=
  screenA101300Block12544_12672.append screenA101300Block12672_12800

def screenA101300Rows12288_12800 : List CellEndpoint := screenA101300Rows12288_12544++screenA101300Rows12544_12800
theorem screenA101300Block12288_12800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12288 screenA101300Boundary12800 screenA101300Rows12288_12800 :=
  screenA101300Block12288_12544.append screenA101300Block12544_12800

end V8.RealModel.ScreenGrid
