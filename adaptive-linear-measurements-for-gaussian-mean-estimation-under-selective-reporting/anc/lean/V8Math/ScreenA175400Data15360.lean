import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows15360_15392 : List CellEndpoint := [
  ⟨3177656,3494311⟩,
  ⟨3177616,3494276⟩,
  ⟨3177576,3494241⟩,
  ⟨3177536,3494207⟩,
  ⟨3177496,3494172⟩,
  ⟨3177456,3494137⟩,
  ⟨3177416,3494102⟩,
  ⟨3177376,3494068⟩,
  ⟨3177337,3494033⟩,
  ⟨3177297,3493998⟩,
  ⟨3177257,3493963⟩,
  ⟨3177217,3493929⟩,
  ⟨3177177,3493894⟩,
  ⟨3177137,3493859⟩,
  ⟨3177097,3493824⟩,
  ⟨3177057,3493790⟩,
  ⟨3177017,3493755⟩,
  ⟨3176977,3493720⟩,
  ⟨3176938,3493685⟩,
  ⟨3176898,3493651⟩,
  ⟨3176858,3493616⟩,
  ⟨3176818,3493581⟩,
  ⟨3176778,3493547⟩,
  ⟨3176738,3493512⟩,
  ⟨3176698,3493477⟩,
  ⟨3176658,3493442⟩,
  ⟨3176618,3493408⟩,
  ⟨3176579,3493373⟩,
  ⟨3176539,3493338⟩,
  ⟨3176499,3493304⟩,
  ⟨3176459,3493269⟩,
  ⟨3176419,3493234⟩
]

theorem screenA175400Block15360_15392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary15392 screenA175400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15360 screenA175400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15392_15424 : List CellEndpoint := [
  ⟨3176379,3493200⟩,
  ⟨3176339,3493165⟩,
  ⟨3176300,3493130⟩,
  ⟨3176260,3493095⟩,
  ⟨3176220,3493061⟩,
  ⟨3176180,3493026⟩,
  ⟨3176140,3492991⟩,
  ⟨3176100,3492957⟩,
  ⟨3176060,3492922⟩,
  ⟨3176021,3492887⟩,
  ⟨3175981,3492853⟩,
  ⟨3175941,3492818⟩,
  ⟨3175901,3492783⟩,
  ⟨3175861,3492749⟩,
  ⟨3175821,3492714⟩,
  ⟨3175782,3492679⟩,
  ⟨3175742,3492645⟩,
  ⟨3175702,3492610⟩,
  ⟨3175662,3492575⟩,
  ⟨3175622,3492541⟩,
  ⟨3175582,3492506⟩,
  ⟨3175543,3492471⟩,
  ⟨3175503,3492437⟩,
  ⟨3175463,3492402⟩,
  ⟨3175423,3492367⟩,
  ⟨3175383,3492333⟩,
  ⟨3175343,3492298⟩,
  ⟨3175304,3492263⟩,
  ⟨3175264,3492229⟩,
  ⟨3175224,3492194⟩,
  ⟨3175184,3492160⟩,
  ⟨3175144,3492125⟩
]

theorem screenA175400Block15392_15424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15392 screenA175400Boundary15424 screenA175400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15392 screenA175400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15424_15456 : List CellEndpoint := [
  ⟨3175105,3492090⟩,
  ⟨3175065,3492056⟩,
  ⟨3175025,3492021⟩,
  ⟨3174985,3491986⟩,
  ⟨3174945,3491952⟩,
  ⟨3174906,3491917⟩,
  ⟨3174866,3491882⟩,
  ⟨3174826,3491848⟩,
  ⟨3174786,3491813⟩,
  ⟨3174746,3491779⟩,
  ⟨3174707,3491744⟩,
  ⟨3174667,3491709⟩,
  ⟨3174627,3491675⟩,
  ⟨3174587,3491640⟩,
  ⟨3174548,3491606⟩,
  ⟨3174508,3491571⟩,
  ⟨3174468,3491536⟩,
  ⟨3174428,3491502⟩,
  ⟨3174388,3491467⟩,
  ⟨3174349,3491433⟩,
  ⟨3174309,3491398⟩,
  ⟨3174269,3491363⟩,
  ⟨3174229,3491329⟩,
  ⟨3174190,3491294⟩,
  ⟨3174150,3491260⟩,
  ⟨3174110,3491225⟩,
  ⟨3174070,3491190⟩,
  ⟨3174031,3491156⟩,
  ⟨3173991,3491121⟩,
  ⟨3173951,3491087⟩,
  ⟨3173911,3491052⟩,
  ⟨3173872,3491018⟩
]

theorem screenA175400Block15424_15456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15424 screenA175400Boundary15456 screenA175400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15424 screenA175400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15456_15488 : List CellEndpoint := [
  ⟨3173832,3490983⟩,
  ⟨3173792,3490948⟩,
  ⟨3173752,3490914⟩,
  ⟨3173713,3490879⟩,
  ⟨3173673,3490845⟩,
  ⟨3173633,3490810⟩,
  ⟨3173594,3490776⟩,
  ⟨3173554,3490741⟩,
  ⟨3173514,3490706⟩,
  ⟨3173474,3490672⟩,
  ⟨3173435,3490637⟩,
  ⟨3173395,3490603⟩,
  ⟨3173355,3490568⟩,
  ⟨3173316,3490534⟩,
  ⟨3173276,3490499⟩,
  ⟨3173236,3490465⟩,
  ⟨3173196,3490430⟩,
  ⟨3173157,3490395⟩,
  ⟨3173117,3490361⟩,
  ⟨3173077,3490326⟩,
  ⟨3173038,3490292⟩,
  ⟨3172998,3490257⟩,
  ⟨3172958,3490223⟩,
  ⟨3172918,3490188⟩,
  ⟨3172879,3490154⟩,
  ⟨3172839,3490119⟩,
  ⟨3172799,3490085⟩,
  ⟨3172760,3490050⟩,
  ⟨3172720,3490016⟩,
  ⟨3172680,3489981⟩,
  ⟨3172641,3489947⟩,
  ⟨3172601,3489912⟩
]

theorem screenA175400Block15456_15488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15456 screenA175400Boundary15488 screenA175400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15456 screenA175400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15488_15520 : List CellEndpoint := [
  ⟨3172561,3489878⟩,
  ⟨3172522,3489843⟩,
  ⟨3172482,3489809⟩,
  ⟨3172442,3489774⟩,
  ⟨3172402,3489740⟩,
  ⟨3172363,3489705⟩,
  ⟨3172323,3489671⟩,
  ⟨3172283,3489636⟩,
  ⟨3172244,3489602⟩,
  ⟨3172204,3489567⟩,
  ⟨3172164,3489533⟩,
  ⟨3172125,3489498⟩,
  ⟨3172085,3489464⟩,
  ⟨3172045,3489429⟩,
  ⟨3172006,3489395⟩,
  ⟨3171966,3489360⟩,
  ⟨3171926,3489326⟩,
  ⟨3171887,3489291⟩,
  ⟨3171847,3489257⟩,
  ⟨3171807,3489222⟩,
  ⟨3171768,3489188⟩,
  ⟨3171728,3489153⟩,
  ⟨3171689,3489119⟩,
  ⟨3171649,3489084⟩,
  ⟨3171609,3489050⟩,
  ⟨3171570,3489015⟩,
  ⟨3171530,3488981⟩,
  ⟨3171490,3488947⟩,
  ⟨3171451,3488912⟩,
  ⟨3171411,3488878⟩,
  ⟨3171371,3488843⟩,
  ⟨3171332,3488809⟩
]

theorem screenA175400Block15488_15520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15488 screenA175400Boundary15520 screenA175400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15488 screenA175400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15520_15552 : List CellEndpoint := [
  ⟨3171292,3488774⟩,
  ⟨3171253,3488740⟩,
  ⟨3171213,3488705⟩,
  ⟨3171173,3488671⟩,
  ⟨3171134,3488636⟩,
  ⟨3171094,3488602⟩,
  ⟨3171054,3488568⟩,
  ⟨3171015,3488533⟩,
  ⟨3170975,3488499⟩,
  ⟨3170936,3488464⟩,
  ⟨3170896,3488430⟩,
  ⟨3170856,3488395⟩,
  ⟨3170817,3488361⟩,
  ⟨3170777,3488327⟩,
  ⟨3170738,3488292⟩,
  ⟨3170698,3488258⟩,
  ⟨3170658,3488223⟩,
  ⟨3170619,3488189⟩,
  ⟨3170579,3488155⟩,
  ⟨3170540,3488120⟩,
  ⟨3170500,3488086⟩,
  ⟨3170460,3488051⟩,
  ⟨3170421,3488017⟩,
  ⟨3170381,3487982⟩,
  ⟨3170342,3487948⟩,
  ⟨3170302,3487914⟩,
  ⟨3170262,3487879⟩,
  ⟨3170223,3487845⟩,
  ⟨3170183,3487810⟩,
  ⟨3170144,3487776⟩,
  ⟨3170104,3487742⟩,
  ⟨3170065,3487707⟩
]

theorem screenA175400Block15520_15552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15520 screenA175400Boundary15552 screenA175400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15520 screenA175400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15552_15584 : List CellEndpoint := [
  ⟨3170025,3487673⟩,
  ⟨3169985,3487639⟩,
  ⟨3169946,3487604⟩,
  ⟨3169906,3487570⟩,
  ⟨3169867,3487535⟩,
  ⟨3169827,3487501⟩,
  ⟨3169788,3487467⟩,
  ⟨3169748,3487432⟩,
  ⟨3169709,3487398⟩,
  ⟨3169669,3487363⟩,
  ⟨3169630,3487329⟩,
  ⟨3169590,3487295⟩,
  ⟨3169550,3487260⟩,
  ⟨3169511,3487226⟩,
  ⟨3169471,3487192⟩,
  ⟨3169432,3487157⟩,
  ⟨3169392,3487123⟩,
  ⟨3169353,3487089⟩,
  ⟨3169313,3487054⟩,
  ⟨3169274,3487020⟩,
  ⟨3169234,3486986⟩,
  ⟨3169195,3486951⟩,
  ⟨3169155,3486917⟩,
  ⟨3169116,3486882⟩,
  ⟨3169076,3486848⟩,
  ⟨3169037,3486814⟩,
  ⟨3168997,3486779⟩,
  ⟨3168958,3486745⟩,
  ⟨3168918,3486711⟩,
  ⟨3168878,3486676⟩,
  ⟨3168839,3486642⟩,
  ⟨3168799,3486608⟩
]

theorem screenA175400Block15552_15584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15552 screenA175400Boundary15584 screenA175400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15552 screenA175400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15584_15616 : List CellEndpoint := [
  ⟨3168760,3486573⟩,
  ⟨3168720,3486539⟩,
  ⟨3168681,3486505⟩,
  ⟨3168641,3486471⟩,
  ⟨3168602,3486436⟩,
  ⟨3168562,3486402⟩,
  ⟨3168523,3486368⟩,
  ⟨3168483,3486333⟩,
  ⟨3168444,3486299⟩,
  ⟨3168405,3486265⟩,
  ⟨3168365,3486230⟩,
  ⟨3168326,3486196⟩,
  ⟨3168286,3486162⟩,
  ⟨3168247,3486127⟩,
  ⟨3168207,3486093⟩,
  ⟨3168168,3486059⟩,
  ⟨3168128,3486025⟩,
  ⟨3168089,3485990⟩,
  ⟨3168049,3485956⟩,
  ⟨3168010,3485922⟩,
  ⟨3167970,3485887⟩,
  ⟨3167931,3485853⟩,
  ⟨3167891,3485819⟩,
  ⟨3167852,3485784⟩,
  ⟨3167812,3485750⟩,
  ⟨3167773,3485716⟩,
  ⟨3167734,3485682⟩,
  ⟨3167694,3485647⟩,
  ⟨3167655,3485613⟩,
  ⟨3167615,3485579⟩,
  ⟨3167576,3485545⟩,
  ⟨3167536,3485510⟩
]

theorem screenA175400Block15584_15616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15584 screenA175400Boundary15616 screenA175400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15584 screenA175400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15616_15648 : List CellEndpoint := [
  ⟨3167497,3485476⟩,
  ⟨3167457,3485442⟩,
  ⟨3167418,3485407⟩,
  ⟨3167379,3485373⟩,
  ⟨3167339,3485339⟩,
  ⟨3167300,3485305⟩,
  ⟨3167260,3485270⟩,
  ⟨3167221,3485236⟩,
  ⟨3167181,3485202⟩,
  ⟨3167142,3485168⟩,
  ⟨3167102,3485133⟩,
  ⟨3167063,3485099⟩,
  ⟨3167024,3485065⟩,
  ⟨3166984,3485031⟩,
  ⟨3166945,3484996⟩,
  ⟨3166905,3484962⟩,
  ⟨3166866,3484928⟩,
  ⟨3166826,3484894⟩,
  ⟨3166787,3484860⟩,
  ⟨3166748,3484825⟩,
  ⟨3166708,3484791⟩,
  ⟨3166669,3484757⟩,
  ⟨3166629,3484723⟩,
  ⟨3166590,3484688⟩,
  ⟨3166551,3484654⟩,
  ⟨3166511,3484620⟩,
  ⟨3166472,3484586⟩,
  ⟨3166432,3484552⟩,
  ⟨3166393,3484517⟩,
  ⟨3166354,3484483⟩,
  ⟨3166314,3484449⟩,
  ⟨3166275,3484415⟩
]

theorem screenA175400Block15616_15648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15616 screenA175400Boundary15648 screenA175400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15616 screenA175400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15648_15680 : List CellEndpoint := [
  ⟨3166235,3484380⟩,
  ⟨3166196,3484346⟩,
  ⟨3166157,3484312⟩,
  ⟨3166117,3484278⟩,
  ⟨3166078,3484244⟩,
  ⟨3166039,3484209⟩,
  ⟨3165999,3484175⟩,
  ⟨3165960,3484141⟩,
  ⟨3165920,3484107⟩,
  ⟨3165881,3484073⟩,
  ⟨3165842,3484039⟩,
  ⟨3165802,3484004⟩,
  ⟨3165763,3483970⟩,
  ⟨3165724,3483936⟩,
  ⟨3165684,3483902⟩,
  ⟨3165645,3483868⟩,
  ⟨3165605,3483833⟩,
  ⟨3165566,3483799⟩,
  ⟨3165527,3483765⟩,
  ⟨3165487,3483731⟩,
  ⟨3165448,3483697⟩,
  ⟨3165409,3483663⟩,
  ⟨3165369,3483628⟩,
  ⟨3165330,3483594⟩,
  ⟨3165291,3483560⟩,
  ⟨3165251,3483526⟩,
  ⟨3165212,3483492⟩,
  ⟨3165173,3483458⟩,
  ⟨3165133,3483423⟩,
  ⟨3165094,3483389⟩,
  ⟨3165055,3483355⟩,
  ⟨3165015,3483321⟩
]

theorem screenA175400Block15648_15680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15648 screenA175400Boundary15680 screenA175400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15648 screenA175400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15680_15712 : List CellEndpoint := [
  ⟨3164976,3483287⟩,
  ⟨3164937,3483253⟩,
  ⟨3164897,3483219⟩,
  ⟨3164858,3483184⟩,
  ⟨3164819,3483150⟩,
  ⟨3164779,3483116⟩,
  ⟨3164740,3483082⟩,
  ⟨3164701,3483048⟩,
  ⟨3164661,3483014⟩,
  ⟨3164622,3482980⟩,
  ⟨3164583,3482946⟩,
  ⟨3164543,3482911⟩,
  ⟨3164504,3482877⟩,
  ⟨3164465,3482843⟩,
  ⟨3164425,3482809⟩,
  ⟨3164386,3482775⟩,
  ⟨3164347,3482741⟩,
  ⟨3164307,3482707⟩,
  ⟨3164268,3482673⟩,
  ⟨3164229,3482639⟩,
  ⟨3164190,3482604⟩,
  ⟨3164150,3482570⟩,
  ⟨3164111,3482536⟩,
  ⟨3164072,3482502⟩,
  ⟨3164032,3482468⟩,
  ⟨3163993,3482434⟩,
  ⟨3163954,3482400⟩,
  ⟨3163915,3482366⟩,
  ⟨3163875,3482332⟩,
  ⟨3163836,3482298⟩,
  ⟨3163797,3482263⟩,
  ⟨3163757,3482229⟩
]

theorem screenA175400Block15680_15712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15680 screenA175400Boundary15712 screenA175400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15680 screenA175400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15712_15744 : List CellEndpoint := [
  ⟨3163718,3482195⟩,
  ⟨3163679,3482161⟩,
  ⟨3163640,3482127⟩,
  ⟨3163600,3482093⟩,
  ⟨3163561,3482059⟩,
  ⟨3163522,3482025⟩,
  ⟨3163483,3481991⟩,
  ⟨3163443,3481957⟩,
  ⟨3163404,3481923⟩,
  ⟨3163365,3481889⟩,
  ⟨3163326,3481854⟩,
  ⟨3163286,3481820⟩,
  ⟨3163247,3481786⟩,
  ⟨3163208,3481752⟩,
  ⟨3163169,3481718⟩,
  ⟨3163129,3481684⟩,
  ⟨3163090,3481650⟩,
  ⟨3163051,3481616⟩,
  ⟨3163012,3481582⟩,
  ⟨3162972,3481548⟩,
  ⟨3162933,3481514⟩,
  ⟨3162894,3481480⟩,
  ⟨3162855,3481446⟩,
  ⟨3162815,3481412⟩,
  ⟨3162776,3481378⟩,
  ⟨3162737,3481344⟩,
  ⟨3162698,3481310⟩,
  ⟨3162658,3481276⟩,
  ⟨3162619,3481242⟩,
  ⟨3162580,3481208⟩,
  ⟨3162541,3481174⟩,
  ⟨3162502,3481140⟩
]

theorem screenA175400Block15712_15744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15712 screenA175400Boundary15744 screenA175400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15712 screenA175400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15744_15776 : List CellEndpoint := [
  ⟨3162462,3481106⟩,
  ⟨3162423,3481071⟩,
  ⟨3162384,3481037⟩,
  ⟨3162345,3481003⟩,
  ⟨3162306,3480969⟩,
  ⟨3162266,3480935⟩,
  ⟨3162227,3480901⟩,
  ⟨3162188,3480867⟩,
  ⟨3162149,3480833⟩,
  ⟨3162110,3480799⟩,
  ⟨3162070,3480765⟩,
  ⟨3162031,3480731⟩,
  ⟨3161992,3480697⟩,
  ⟨3161953,3480663⟩,
  ⟨3161914,3480629⟩,
  ⟨3161874,3480595⟩,
  ⟨3161835,3480561⟩,
  ⟨3161796,3480527⟩,
  ⟨3161757,3480493⟩,
  ⟨3161718,3480459⟩,
  ⟨3161678,3480425⟩,
  ⟨3161639,3480391⟩,
  ⟨3161600,3480357⟩,
  ⟨3161561,3480323⟩,
  ⟨3161522,3480289⟩,
  ⟨3161483,3480255⟩,
  ⟨3161443,3480222⟩,
  ⟨3161404,3480188⟩,
  ⟨3161365,3480154⟩,
  ⟨3161326,3480120⟩,
  ⟨3161287,3480086⟩,
  ⟨3161248,3480052⟩
]

theorem screenA175400Block15744_15776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15744 screenA175400Boundary15776 screenA175400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15744 screenA175400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15776_15808 : List CellEndpoint := [
  ⟨3161208,3480018⟩,
  ⟨3161169,3479984⟩,
  ⟨3161130,3479950⟩,
  ⟨3161091,3479916⟩,
  ⟨3161052,3479882⟩,
  ⟨3161013,3479848⟩,
  ⟨3160973,3479814⟩,
  ⟨3160934,3479780⟩,
  ⟨3160895,3479746⟩,
  ⟨3160856,3479712⟩,
  ⟨3160817,3479678⟩,
  ⟨3160778,3479644⟩,
  ⟨3160739,3479610⟩,
  ⟨3160700,3479576⟩,
  ⟨3160660,3479542⟩,
  ⟨3160621,3479508⟩,
  ⟨3160582,3479474⟩,
  ⟨3160543,3479441⟩,
  ⟨3160504,3479407⟩,
  ⟨3160465,3479373⟩,
  ⟨3160426,3479339⟩,
  ⟨3160386,3479305⟩,
  ⟨3160347,3479271⟩,
  ⟨3160308,3479237⟩,
  ⟨3160269,3479203⟩,
  ⟨3160230,3479169⟩,
  ⟨3160191,3479135⟩,
  ⟨3160152,3479101⟩,
  ⟨3160113,3479067⟩,
  ⟨3160074,3479033⟩,
  ⟨3160035,3479000⟩,
  ⟨3159995,3478966⟩
]

theorem screenA175400Block15776_15808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15776 screenA175400Boundary15808 screenA175400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15776 screenA175400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15808_15840 : List CellEndpoint := [
  ⟨3159956,3478932⟩,
  ⟨3159917,3478898⟩,
  ⟨3159878,3478864⟩,
  ⟨3159839,3478830⟩,
  ⟨3159800,3478796⟩,
  ⟨3159761,3478762⟩,
  ⟨3159722,3478728⟩,
  ⟨3159683,3478694⟩,
  ⟨3159644,3478661⟩,
  ⟨3159604,3478627⟩,
  ⟨3159565,3478593⟩,
  ⟨3159526,3478559⟩,
  ⟨3159487,3478525⟩,
  ⟨3159448,3478491⟩,
  ⟨3159409,3478457⟩,
  ⟨3159370,3478423⟩,
  ⟨3159331,3478390⟩,
  ⟨3159292,3478356⟩,
  ⟨3159253,3478322⟩,
  ⟨3159214,3478288⟩,
  ⟨3159175,3478254⟩,
  ⟨3159136,3478220⟩,
  ⟨3159097,3478186⟩,
  ⟨3159058,3478152⟩,
  ⟨3159018,3478119⟩,
  ⟨3158979,3478085⟩,
  ⟨3158940,3478051⟩,
  ⟨3158901,3478017⟩,
  ⟨3158862,3477983⟩,
  ⟨3158823,3477949⟩,
  ⟨3158784,3477915⟩,
  ⟨3158745,3477882⟩
]

theorem screenA175400Block15808_15840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15808 screenA175400Boundary15840 screenA175400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15808 screenA175400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15840_15872 : List CellEndpoint := [
  ⟨3158706,3477848⟩,
  ⟨3158667,3477814⟩,
  ⟨3158628,3477780⟩,
  ⟨3158589,3477746⟩,
  ⟨3158550,3477712⟩,
  ⟨3158511,3477679⟩,
  ⟨3158472,3477645⟩,
  ⟨3158433,3477611⟩,
  ⟨3158394,3477577⟩,
  ⟨3158355,3477543⟩,
  ⟨3158316,3477509⟩,
  ⟨3158277,3477476⟩,
  ⟨3158238,3477442⟩,
  ⟨3158199,3477408⟩,
  ⟨3158160,3477374⟩,
  ⟨3158121,3477340⟩,
  ⟨3158082,3477306⟩,
  ⟨3158043,3477273⟩,
  ⟨3158004,3477239⟩,
  ⟨3157965,3477205⟩,
  ⟨3157926,3477171⟩,
  ⟨3157887,3477137⟩,
  ⟨3157848,3477104⟩,
  ⟨3157809,3477070⟩,
  ⟨3157770,3477036⟩,
  ⟨3157731,3477002⟩,
  ⟨3157692,3476968⟩,
  ⟨3157653,3476935⟩,
  ⟨3157614,3476901⟩,
  ⟨3157575,3476867⟩,
  ⟨3157536,3476833⟩,
  ⟨3157497,3476799⟩
]

theorem screenA175400Block15840_15872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15840 screenA175400Boundary15872 screenA175400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15840 screenA175400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15360_15424 : List CellEndpoint := screenA175400Rows15360_15392++screenA175400Rows15392_15424
theorem screenA175400Block15360_15424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary15424 screenA175400Rows15360_15424 :=
  screenA175400Block15360_15392.append screenA175400Block15392_15424

def screenA175400Rows15424_15488 : List CellEndpoint := screenA175400Rows15424_15456++screenA175400Rows15456_15488
theorem screenA175400Block15424_15488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15424 screenA175400Boundary15488 screenA175400Rows15424_15488 :=
  screenA175400Block15424_15456.append screenA175400Block15456_15488

def screenA175400Rows15360_15488 : List CellEndpoint := screenA175400Rows15360_15424++screenA175400Rows15424_15488
theorem screenA175400Block15360_15488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary15488 screenA175400Rows15360_15488 :=
  screenA175400Block15360_15424.append screenA175400Block15424_15488

def screenA175400Rows15488_15552 : List CellEndpoint := screenA175400Rows15488_15520++screenA175400Rows15520_15552
theorem screenA175400Block15488_15552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15488 screenA175400Boundary15552 screenA175400Rows15488_15552 :=
  screenA175400Block15488_15520.append screenA175400Block15520_15552

def screenA175400Rows15552_15616 : List CellEndpoint := screenA175400Rows15552_15584++screenA175400Rows15584_15616
theorem screenA175400Block15552_15616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15552 screenA175400Boundary15616 screenA175400Rows15552_15616 :=
  screenA175400Block15552_15584.append screenA175400Block15584_15616

def screenA175400Rows15488_15616 : List CellEndpoint := screenA175400Rows15488_15552++screenA175400Rows15552_15616
theorem screenA175400Block15488_15616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15488 screenA175400Boundary15616 screenA175400Rows15488_15616 :=
  screenA175400Block15488_15552.append screenA175400Block15552_15616

def screenA175400Rows15360_15616 : List CellEndpoint := screenA175400Rows15360_15488++screenA175400Rows15488_15616
theorem screenA175400Block15360_15616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary15616 screenA175400Rows15360_15616 :=
  screenA175400Block15360_15488.append screenA175400Block15488_15616

def screenA175400Rows15616_15680 : List CellEndpoint := screenA175400Rows15616_15648++screenA175400Rows15648_15680
theorem screenA175400Block15616_15680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15616 screenA175400Boundary15680 screenA175400Rows15616_15680 :=
  screenA175400Block15616_15648.append screenA175400Block15648_15680

def screenA175400Rows15680_15744 : List CellEndpoint := screenA175400Rows15680_15712++screenA175400Rows15712_15744
theorem screenA175400Block15680_15744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15680 screenA175400Boundary15744 screenA175400Rows15680_15744 :=
  screenA175400Block15680_15712.append screenA175400Block15712_15744

def screenA175400Rows15616_15744 : List CellEndpoint := screenA175400Rows15616_15680++screenA175400Rows15680_15744
theorem screenA175400Block15616_15744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15616 screenA175400Boundary15744 screenA175400Rows15616_15744 :=
  screenA175400Block15616_15680.append screenA175400Block15680_15744

def screenA175400Rows15744_15808 : List CellEndpoint := screenA175400Rows15744_15776++screenA175400Rows15776_15808
theorem screenA175400Block15744_15808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15744 screenA175400Boundary15808 screenA175400Rows15744_15808 :=
  screenA175400Block15744_15776.append screenA175400Block15776_15808

def screenA175400Rows15808_15872 : List CellEndpoint := screenA175400Rows15808_15840++screenA175400Rows15840_15872
theorem screenA175400Block15808_15872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15808 screenA175400Boundary15872 screenA175400Rows15808_15872 :=
  screenA175400Block15808_15840.append screenA175400Block15840_15872

def screenA175400Rows15744_15872 : List CellEndpoint := screenA175400Rows15744_15808++screenA175400Rows15808_15872
theorem screenA175400Block15744_15872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15744 screenA175400Boundary15872 screenA175400Rows15744_15872 :=
  screenA175400Block15744_15808.append screenA175400Block15808_15872

def screenA175400Rows15616_15872 : List CellEndpoint := screenA175400Rows15616_15744++screenA175400Rows15744_15872
theorem screenA175400Block15616_15872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15616 screenA175400Boundary15872 screenA175400Rows15616_15872 :=
  screenA175400Block15616_15744.append screenA175400Block15744_15872

def screenA175400Rows15360_15872 : List CellEndpoint := screenA175400Rows15360_15616++screenA175400Rows15616_15872
theorem screenA175400Block15360_15872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary15872 screenA175400Rows15360_15872 :=
  screenA175400Block15360_15616.append screenA175400Block15616_15872

end V8.RealModel.ScreenGrid
