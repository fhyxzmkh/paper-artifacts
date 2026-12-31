import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows08704_08736 : List CellEndpoint := [
  ⟨3397731,3689453⟩,
  ⟨3397667,3689394⟩,
  ⟨3397603,3689336⟩,
  ⟨3397539,3689277⟩,
  ⟨3397475,3689219⟩,
  ⟨3397411,3689160⟩,
  ⟨3397347,3689102⟩,
  ⟨3397283,3689043⟩,
  ⟨3397219,3688985⟩,
  ⟨3397155,3688927⟩,
  ⟨3397092,3688868⟩,
  ⟨3397028,3688810⟩,
  ⟨3396964,3688751⟩,
  ⟨3396900,3688693⟩,
  ⟨3396836,3688635⟩,
  ⟨3396772,3688576⟩,
  ⟨3396709,3688518⟩,
  ⟨3396645,3688460⟩,
  ⟨3396581,3688401⟩,
  ⟨3396517,3688343⟩,
  ⟨3396453,3688285⟩,
  ⟨3396389,3688226⟩,
  ⟨3396326,3688168⟩,
  ⟨3396262,3688109⟩,
  ⟨3396198,3688051⟩,
  ⟨3396134,3687993⟩,
  ⟨3396071,3687935⟩,
  ⟨3396007,3687876⟩,
  ⟨3395943,3687818⟩,
  ⟨3395879,3687760⟩,
  ⟨3395816,3687701⟩,
  ⟨3395752,3687643⟩
]

theorem screenA121100Block08704_08736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08704 screenA121100Boundary08736 screenA121100Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8704 screenA121100Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08736_08768 : List CellEndpoint := [
  ⟨3395688,3687585⟩,
  ⟨3395624,3687527⟩,
  ⟨3395561,3687468⟩,
  ⟨3395497,3687410⟩,
  ⟨3395433,3687352⟩,
  ⟨3395369,3687294⟩,
  ⟨3395306,3687235⟩,
  ⟨3395242,3687177⟩,
  ⟨3395178,3687119⟩,
  ⟨3395115,3687061⟩,
  ⟨3395051,3687002⟩,
  ⟨3394987,3686944⟩,
  ⟨3394924,3686886⟩,
  ⟨3394860,3686828⟩,
  ⟨3394796,3686770⟩,
  ⟨3394733,3686711⟩,
  ⟨3394669,3686653⟩,
  ⟨3394605,3686595⟩,
  ⟨3394542,3686537⟩,
  ⟨3394478,3686479⟩,
  ⟨3394415,3686421⟩,
  ⟨3394351,3686362⟩,
  ⟨3394287,3686304⟩,
  ⟨3394224,3686246⟩,
  ⟨3394160,3686188⟩,
  ⟨3394097,3686130⟩,
  ⟨3394033,3686072⟩,
  ⟨3393969,3686014⟩,
  ⟨3393906,3685955⟩,
  ⟨3393842,3685897⟩,
  ⟨3393779,3685839⟩,
  ⟨3393715,3685781⟩
]

theorem screenA121100Block08736_08768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08736 screenA121100Boundary08768 screenA121100Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8736 screenA121100Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08768_08800 : List CellEndpoint := [
  ⟨3393652,3685723⟩,
  ⟨3393588,3685665⟩,
  ⟨3393525,3685607⟩,
  ⟨3393461,3685549⟩,
  ⟨3393398,3685491⟩,
  ⟨3393334,3685433⟩,
  ⟨3393271,3685375⟩,
  ⟨3393207,3685317⟩,
  ⟨3393144,3685259⟩,
  ⟨3393080,3685201⟩,
  ⟨3393017,3685142⟩,
  ⟨3392953,3685084⟩,
  ⟨3392890,3685026⟩,
  ⟨3392826,3684968⟩,
  ⟨3392763,3684910⟩,
  ⟨3392699,3684852⟩,
  ⟨3392636,3684794⟩,
  ⟨3392572,3684736⟩,
  ⟨3392509,3684678⟩,
  ⟨3392445,3684620⟩,
  ⟨3392382,3684562⟩,
  ⟨3392318,3684505⟩,
  ⟨3392255,3684447⟩,
  ⟨3392192,3684389⟩,
  ⟨3392128,3684331⟩,
  ⟨3392065,3684273⟩,
  ⟨3392001,3684215⟩,
  ⟨3391938,3684157⟩,
  ⟨3391875,3684099⟩,
  ⟨3391811,3684041⟩,
  ⟨3391748,3683983⟩,
  ⟨3391685,3683925⟩
]

theorem screenA121100Block08768_08800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08768 screenA121100Boundary08800 screenA121100Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8768 screenA121100Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08800_08832 : List CellEndpoint := [
  ⟨3391621,3683867⟩,
  ⟨3391558,3683809⟩,
  ⟨3391494,3683751⟩,
  ⟨3391431,3683694⟩,
  ⟨3391368,3683636⟩,
  ⟨3391304,3683578⟩,
  ⟨3391241,3683520⟩,
  ⟨3391178,3683462⟩,
  ⟨3391114,3683404⟩,
  ⟨3391051,3683346⟩,
  ⟨3390988,3683289⟩,
  ⟨3390924,3683231⟩,
  ⟨3390861,3683173⟩,
  ⟨3390798,3683115⟩,
  ⟨3390735,3683057⟩,
  ⟨3390671,3682999⟩,
  ⟨3390608,3682942⟩,
  ⟨3390545,3682884⟩,
  ⟨3390482,3682826⟩,
  ⟨3390418,3682768⟩,
  ⟨3390355,3682710⟩,
  ⟨3390292,3682653⟩,
  ⟨3390229,3682595⟩,
  ⟨3390165,3682537⟩,
  ⟨3390102,3682479⟩,
  ⟨3390039,3682422⟩,
  ⟨3389976,3682364⟩,
  ⟨3389912,3682306⟩,
  ⟨3389849,3682248⟩,
  ⟨3389786,3682191⟩,
  ⟨3389723,3682133⟩,
  ⟨3389660,3682075⟩
]

theorem screenA121100Block08800_08832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08800 screenA121100Boundary08832 screenA121100Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8800 screenA121100Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08832_08864 : List CellEndpoint := [
  ⟨3389597,3682017⟩,
  ⟨3389533,3681960⟩,
  ⟨3389470,3681902⟩,
  ⟨3389407,3681844⟩,
  ⟨3389344,3681787⟩,
  ⟨3389281,3681729⟩,
  ⟨3389218,3681671⟩,
  ⟨3389155,3681613⟩,
  ⟨3389091,3681556⟩,
  ⟨3389028,3681498⟩,
  ⟨3388965,3681440⟩,
  ⟨3388902,3681383⟩,
  ⟨3388839,3681325⟩,
  ⟨3388776,3681268⟩,
  ⟨3388713,3681210⟩,
  ⟨3388650,3681152⟩,
  ⟨3388587,3681095⟩,
  ⟨3388523,3681037⟩,
  ⟨3388460,3680979⟩,
  ⟨3388397,3680922⟩,
  ⟨3388334,3680864⟩,
  ⟨3388271,3680807⟩,
  ⟨3388208,3680749⟩,
  ⟨3388145,3680691⟩,
  ⟨3388082,3680634⟩,
  ⟨3388019,3680576⟩,
  ⟨3387956,3680519⟩,
  ⟨3387893,3680461⟩,
  ⟨3387830,3680404⟩,
  ⟨3387767,3680346⟩,
  ⟨3387704,3680288⟩,
  ⟨3387641,3680231⟩
]

theorem screenA121100Block08832_08864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08832 screenA121100Boundary08864 screenA121100Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8832 screenA121100Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08864_08896 : List CellEndpoint := [
  ⟨3387578,3680173⟩,
  ⟨3387515,3680116⟩,
  ⟨3387452,3680058⟩,
  ⟨3387389,3680001⟩,
  ⟨3387326,3679943⟩,
  ⟨3387263,3679886⟩,
  ⟨3387200,3679828⟩,
  ⟨3387137,3679771⟩,
  ⟨3387074,3679713⟩,
  ⟨3387011,3679656⟩,
  ⟨3386948,3679598⟩,
  ⟨3386885,3679541⟩,
  ⟨3386822,3679483⟩,
  ⟨3386759,3679426⟩,
  ⟨3386696,3679368⟩,
  ⟨3386633,3679311⟩,
  ⟨3386570,3679253⟩,
  ⟨3386508,3679196⟩,
  ⟨3386445,3679139⟩,
  ⟨3386382,3679081⟩,
  ⟨3386319,3679024⟩,
  ⟨3386256,3678966⟩,
  ⟨3386193,3678909⟩,
  ⟨3386130,3678852⟩,
  ⟨3386067,3678794⟩,
  ⟨3386005,3678737⟩,
  ⟨3385942,3678679⟩,
  ⟨3385879,3678622⟩,
  ⟨3385816,3678565⟩,
  ⟨3385753,3678507⟩,
  ⟨3385690,3678450⟩,
  ⟨3385627,3678392⟩
]

theorem screenA121100Block08864_08896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08864 screenA121100Boundary08896 screenA121100Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8864 screenA121100Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08896_08928 : List CellEndpoint := [
  ⟨3385565,3678335⟩,
  ⟨3385502,3678278⟩,
  ⟨3385439,3678220⟩,
  ⟨3385376,3678163⟩,
  ⟨3385313,3678106⟩,
  ⟨3385251,3678048⟩,
  ⟨3385188,3677991⟩,
  ⟨3385125,3677934⟩,
  ⟨3385062,3677876⟩,
  ⟨3384999,3677819⟩,
  ⟨3384937,3677762⟩,
  ⟨3384874,3677705⟩,
  ⟨3384811,3677647⟩,
  ⟨3384748,3677590⟩,
  ⟨3384686,3677533⟩,
  ⟨3384623,3677475⟩,
  ⟨3384560,3677418⟩,
  ⟨3384498,3677361⟩,
  ⟨3384435,3677304⟩,
  ⟨3384372,3677246⟩,
  ⟨3384309,3677189⟩,
  ⟨3384247,3677132⟩,
  ⟨3384184,3677075⟩,
  ⟨3384121,3677017⟩,
  ⟨3384059,3676960⟩,
  ⟨3383996,3676903⟩,
  ⟨3383933,3676846⟩,
  ⟨3383871,3676789⟩,
  ⟨3383808,3676731⟩,
  ⟨3383745,3676674⟩,
  ⟨3383683,3676617⟩,
  ⟨3383620,3676560⟩
]

theorem screenA121100Block08896_08928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08896 screenA121100Boundary08928 screenA121100Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8896 screenA121100Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08928_08960 : List CellEndpoint := [
  ⟨3383557,3676503⟩,
  ⟨3383495,3676446⟩,
  ⟨3383432,3676388⟩,
  ⟨3383369,3676331⟩,
  ⟨3383307,3676274⟩,
  ⟨3383244,3676217⟩,
  ⟨3383182,3676160⟩,
  ⟨3383119,3676103⟩,
  ⟨3383056,3676046⟩,
  ⟨3382994,3675988⟩,
  ⟨3382931,3675931⟩,
  ⟨3382869,3675874⟩,
  ⟨3382806,3675817⟩,
  ⟨3382744,3675760⟩,
  ⟨3382681,3675703⟩,
  ⟨3382618,3675646⟩,
  ⟨3382556,3675589⟩,
  ⟨3382493,3675532⟩,
  ⟨3382431,3675475⟩,
  ⟨3382368,3675417⟩,
  ⟨3382306,3675360⟩,
  ⟨3382243,3675303⟩,
  ⟨3382181,3675246⟩,
  ⟨3382118,3675189⟩,
  ⟨3382056,3675132⟩,
  ⟨3381993,3675075⟩,
  ⟨3381931,3675018⟩,
  ⟨3381868,3674961⟩,
  ⟨3381806,3674904⟩,
  ⟨3381743,3674847⟩,
  ⟨3381681,3674790⟩,
  ⟨3381618,3674733⟩
]

theorem screenA121100Block08928_08960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08928 screenA121100Boundary08960 screenA121100Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8928 screenA121100Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08960_08992 : List CellEndpoint := [
  ⟨3381556,3674676⟩,
  ⟨3381493,3674619⟩,
  ⟨3381431,3674562⟩,
  ⟨3381369,3674505⟩,
  ⟨3381306,3674448⟩,
  ⟨3381244,3674391⟩,
  ⟨3381181,3674334⟩,
  ⟨3381119,3674277⟩,
  ⟨3381056,3674220⟩,
  ⟨3380994,3674163⟩,
  ⟨3380932,3674106⟩,
  ⟨3380869,3674049⟩,
  ⟨3380807,3673993⟩,
  ⟨3380744,3673936⟩,
  ⟨3380682,3673879⟩,
  ⟨3380620,3673822⟩,
  ⟨3380557,3673765⟩,
  ⟨3380495,3673708⟩,
  ⟨3380432,3673651⟩,
  ⟨3380370,3673594⟩,
  ⟨3380308,3673537⟩,
  ⟨3380245,3673480⟩,
  ⟨3380183,3673424⟩,
  ⟨3380121,3673367⟩,
  ⟨3380058,3673310⟩,
  ⟨3379996,3673253⟩,
  ⟨3379934,3673196⟩,
  ⟨3379871,3673139⟩,
  ⟨3379809,3673082⟩,
  ⟨3379747,3673026⟩,
  ⟨3379684,3672969⟩,
  ⟨3379622,3672912⟩
]

theorem screenA121100Block08960_08992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08960 screenA121100Boundary08992 screenA121100Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8960 screenA121100Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08992_09024 : List CellEndpoint := [
  ⟨3379560,3672855⟩,
  ⟨3379498,3672798⟩,
  ⟨3379435,3672741⟩,
  ⟨3379373,3672685⟩,
  ⟨3379311,3672628⟩,
  ⟨3379248,3672571⟩,
  ⟨3379186,3672514⟩,
  ⟨3379124,3672458⟩,
  ⟨3379062,3672401⟩,
  ⟨3378999,3672344⟩,
  ⟨3378937,3672287⟩,
  ⟨3378875,3672230⟩,
  ⟨3378813,3672174⟩,
  ⟨3378751,3672117⟩,
  ⟨3378688,3672060⟩,
  ⟨3378626,3672003⟩,
  ⟨3378564,3671947⟩,
  ⟨3378502,3671890⟩,
  ⟨3378440,3671833⟩,
  ⟨3378377,3671777⟩,
  ⟨3378315,3671720⟩,
  ⟨3378253,3671663⟩,
  ⟨3378191,3671606⟩,
  ⟨3378129,3671550⟩,
  ⟨3378067,3671493⟩,
  ⟨3378004,3671436⟩,
  ⟨3377942,3671380⟩,
  ⟨3377880,3671323⟩,
  ⟨3377818,3671266⟩,
  ⟨3377756,3671210⟩,
  ⟨3377694,3671153⟩,
  ⟨3377632,3671096⟩
]

theorem screenA121100Block08992_09024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08992 screenA121100Boundary09024 screenA121100Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8992 screenA121100Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09024_09056 : List CellEndpoint := [
  ⟨3377569,3671040⟩,
  ⟨3377507,3670983⟩,
  ⟨3377445,3670927⟩,
  ⟨3377383,3670870⟩,
  ⟨3377321,3670813⟩,
  ⟨3377259,3670757⟩,
  ⟨3377197,3670700⟩,
  ⟨3377135,3670643⟩,
  ⟨3377073,3670587⟩,
  ⟨3377011,3670530⟩,
  ⟨3376949,3670474⟩,
  ⟨3376887,3670417⟩,
  ⟨3376825,3670361⟩,
  ⟨3376763,3670304⟩,
  ⟨3376700,3670247⟩,
  ⟨3376638,3670191⟩,
  ⟨3376576,3670134⟩,
  ⟨3376514,3670078⟩,
  ⟨3376452,3670021⟩,
  ⟨3376390,3669965⟩,
  ⟨3376328,3669908⟩,
  ⟨3376266,3669852⟩,
  ⟨3376204,3669795⟩,
  ⟨3376142,3669739⟩,
  ⟨3376080,3669682⟩,
  ⟨3376018,3669626⟩,
  ⟨3375957,3669569⟩,
  ⟨3375895,3669513⟩,
  ⟨3375833,3669456⟩,
  ⟨3375771,3669400⟩,
  ⟨3375709,3669343⟩,
  ⟨3375647,3669287⟩
]

theorem screenA121100Block09024_09056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09024 screenA121100Boundary09056 screenA121100Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9024 screenA121100Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09056_09088 : List CellEndpoint := [
  ⟨3375585,3669230⟩,
  ⟨3375523,3669174⟩,
  ⟨3375461,3669117⟩,
  ⟨3375399,3669061⟩,
  ⟨3375337,3669004⟩,
  ⟨3375275,3668948⟩,
  ⟨3375213,3668891⟩,
  ⟨3375151,3668835⟩,
  ⟨3375089,3668779⟩,
  ⟨3375028,3668722⟩,
  ⟨3374966,3668666⟩,
  ⟨3374904,3668609⟩,
  ⟨3374842,3668553⟩,
  ⟨3374780,3668497⟩,
  ⟨3374718,3668440⟩,
  ⟨3374656,3668384⟩,
  ⟨3374595,3668327⟩,
  ⟨3374533,3668271⟩,
  ⟨3374471,3668215⟩,
  ⟨3374409,3668158⟩,
  ⟨3374347,3668102⟩,
  ⟨3374285,3668046⟩,
  ⟨3374223,3667989⟩,
  ⟨3374162,3667933⟩,
  ⟨3374100,3667877⟩,
  ⟨3374038,3667820⟩,
  ⟨3373976,3667764⟩,
  ⟨3373914,3667708⟩,
  ⟨3373853,3667651⟩,
  ⟨3373791,3667595⟩,
  ⟨3373729,3667539⟩,
  ⟨3373667,3667482⟩
]

theorem screenA121100Block09056_09088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09056 screenA121100Boundary09088 screenA121100Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9056 screenA121100Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09088_09120 : List CellEndpoint := [
  ⟨3373606,3667426⟩,
  ⟨3373544,3667370⟩,
  ⟨3373482,3667314⟩,
  ⟨3373420,3667257⟩,
  ⟨3373359,3667201⟩,
  ⟨3373297,3667145⟩,
  ⟨3373235,3667088⟩,
  ⟨3373173,3667032⟩,
  ⟨3373112,3666976⟩,
  ⟨3373050,3666920⟩,
  ⟨3372988,3666863⟩,
  ⟨3372927,3666807⟩,
  ⟨3372865,3666751⟩,
  ⟨3372803,3666695⟩,
  ⟨3372741,3666639⟩,
  ⟨3372680,3666582⟩,
  ⟨3372618,3666526⟩,
  ⟨3372556,3666470⟩,
  ⟨3372495,3666414⟩,
  ⟨3372433,3666358⟩,
  ⟨3372371,3666301⟩,
  ⟨3372310,3666245⟩,
  ⟨3372248,3666189⟩,
  ⟨3372186,3666133⟩,
  ⟨3372125,3666077⟩,
  ⟨3372063,3666021⟩,
  ⟨3372002,3665964⟩,
  ⟨3371940,3665908⟩,
  ⟨3371878,3665852⟩,
  ⟨3371817,3665796⟩,
  ⟨3371755,3665740⟩,
  ⟨3371693,3665684⟩
]

theorem screenA121100Block09088_09120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09088 screenA121100Boundary09120 screenA121100Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9088 screenA121100Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09120_09152 : List CellEndpoint := [
  ⟨3371632,3665628⟩,
  ⟨3371570,3665572⟩,
  ⟨3371509,3665515⟩,
  ⟨3371447,3665459⟩,
  ⟨3371385,3665403⟩,
  ⟨3371324,3665347⟩,
  ⟨3371262,3665291⟩,
  ⟨3371201,3665235⟩,
  ⟨3371139,3665179⟩,
  ⟨3371078,3665123⟩,
  ⟨3371016,3665067⟩,
  ⟨3370955,3665011⟩,
  ⟨3370893,3664955⟩,
  ⟨3370832,3664899⟩,
  ⟨3370770,3664843⟩,
  ⟨3370708,3664786⟩,
  ⟨3370647,3664730⟩,
  ⟨3370585,3664674⟩,
  ⟨3370524,3664618⟩,
  ⟨3370462,3664562⟩,
  ⟨3370401,3664506⟩,
  ⟨3370340,3664450⟩,
  ⟨3370278,3664394⟩,
  ⟨3370217,3664338⟩,
  ⟨3370155,3664282⟩,
  ⟨3370094,3664226⟩,
  ⟨3370032,3664170⟩,
  ⟨3369971,3664114⟩,
  ⟨3369909,3664058⟩,
  ⟨3369848,3664002⟩,
  ⟨3369786,3663947⟩,
  ⟨3369725,3663891⟩
]

theorem screenA121100Block09120_09152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09120 screenA121100Boundary09152 screenA121100Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9120 screenA121100Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09152_09184 : List CellEndpoint := [
  ⟨3369664,3663835⟩,
  ⟨3369602,3663779⟩,
  ⟨3369541,3663723⟩,
  ⟨3369479,3663667⟩,
  ⟨3369418,3663611⟩,
  ⟨3369356,3663555⟩,
  ⟨3369295,3663499⟩,
  ⟨3369234,3663443⟩,
  ⟨3369172,3663387⟩,
  ⟨3369111,3663331⟩,
  ⟨3369050,3663275⟩,
  ⟨3368988,3663220⟩,
  ⟨3368927,3663164⟩,
  ⟨3368865,3663108⟩,
  ⟨3368804,3663052⟩,
  ⟨3368743,3662996⟩,
  ⟨3368681,3662940⟩,
  ⟨3368620,3662884⟩,
  ⟨3368559,3662828⟩,
  ⟨3368497,3662773⟩,
  ⟨3368436,3662717⟩,
  ⟨3368375,3662661⟩,
  ⟨3368314,3662605⟩,
  ⟨3368252,3662549⟩,
  ⟨3368191,3662494⟩,
  ⟨3368130,3662438⟩,
  ⟨3368068,3662382⟩,
  ⟨3368007,3662326⟩,
  ⟨3367946,3662270⟩,
  ⟨3367885,3662214⟩,
  ⟨3367823,3662159⟩,
  ⟨3367762,3662103⟩
]

theorem screenA121100Block09152_09184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09152 screenA121100Boundary09184 screenA121100Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9152 screenA121100Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09184_09216 : List CellEndpoint := [
  ⟨3367701,3662047⟩,
  ⟨3367640,3661991⟩,
  ⟨3367578,3661936⟩,
  ⟨3367517,3661880⟩,
  ⟨3367456,3661824⟩,
  ⟨3367395,3661768⟩,
  ⟨3367333,3661713⟩,
  ⟨3367272,3661657⟩,
  ⟨3367211,3661601⟩,
  ⟨3367150,3661545⟩,
  ⟨3367089,3661490⟩,
  ⟨3367027,3661434⟩,
  ⟨3366966,3661378⟩,
  ⟨3366905,3661323⟩,
  ⟨3366844,3661267⟩,
  ⟨3366783,3661211⟩,
  ⟨3366721,3661155⟩,
  ⟨3366660,3661100⟩,
  ⟨3366599,3661044⟩,
  ⟨3366538,3660988⟩,
  ⟨3366477,3660933⟩,
  ⟨3366416,3660877⟩,
  ⟨3366354,3660821⟩,
  ⟨3366293,3660766⟩,
  ⟨3366232,3660710⟩,
  ⟨3366171,3660654⟩,
  ⟨3366110,3660599⟩,
  ⟨3366049,3660543⟩,
  ⟨3365988,3660488⟩,
  ⟨3365927,3660432⟩,
  ⟨3365865,3660376⟩,
  ⟨3365804,3660321⟩
]

theorem screenA121100Block09184_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09184 screenA121100Boundary09216 screenA121100Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9184 screenA121100Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08704_08768 : List CellEndpoint := screenA121100Rows08704_08736++screenA121100Rows08736_08768
theorem screenA121100Block08704_08768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08704 screenA121100Boundary08768 screenA121100Rows08704_08768 :=
  screenA121100Block08704_08736.append screenA121100Block08736_08768

def screenA121100Rows08768_08832 : List CellEndpoint := screenA121100Rows08768_08800++screenA121100Rows08800_08832
theorem screenA121100Block08768_08832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08768 screenA121100Boundary08832 screenA121100Rows08768_08832 :=
  screenA121100Block08768_08800.append screenA121100Block08800_08832

def screenA121100Rows08704_08832 : List CellEndpoint := screenA121100Rows08704_08768++screenA121100Rows08768_08832
theorem screenA121100Block08704_08832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08704 screenA121100Boundary08832 screenA121100Rows08704_08832 :=
  screenA121100Block08704_08768.append screenA121100Block08768_08832

def screenA121100Rows08832_08896 : List CellEndpoint := screenA121100Rows08832_08864++screenA121100Rows08864_08896
theorem screenA121100Block08832_08896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08832 screenA121100Boundary08896 screenA121100Rows08832_08896 :=
  screenA121100Block08832_08864.append screenA121100Block08864_08896

def screenA121100Rows08896_08960 : List CellEndpoint := screenA121100Rows08896_08928++screenA121100Rows08928_08960
theorem screenA121100Block08896_08960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08896 screenA121100Boundary08960 screenA121100Rows08896_08960 :=
  screenA121100Block08896_08928.append screenA121100Block08928_08960

def screenA121100Rows08832_08960 : List CellEndpoint := screenA121100Rows08832_08896++screenA121100Rows08896_08960
theorem screenA121100Block08832_08960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08832 screenA121100Boundary08960 screenA121100Rows08832_08960 :=
  screenA121100Block08832_08896.append screenA121100Block08896_08960

def screenA121100Rows08704_08960 : List CellEndpoint := screenA121100Rows08704_08832++screenA121100Rows08832_08960
theorem screenA121100Block08704_08960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08704 screenA121100Boundary08960 screenA121100Rows08704_08960 :=
  screenA121100Block08704_08832.append screenA121100Block08832_08960

def screenA121100Rows08960_09024 : List CellEndpoint := screenA121100Rows08960_08992++screenA121100Rows08992_09024
theorem screenA121100Block08960_09024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08960 screenA121100Boundary09024 screenA121100Rows08960_09024 :=
  screenA121100Block08960_08992.append screenA121100Block08992_09024

def screenA121100Rows09024_09088 : List CellEndpoint := screenA121100Rows09024_09056++screenA121100Rows09056_09088
theorem screenA121100Block09024_09088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09024 screenA121100Boundary09088 screenA121100Rows09024_09088 :=
  screenA121100Block09024_09056.append screenA121100Block09056_09088

def screenA121100Rows08960_09088 : List CellEndpoint := screenA121100Rows08960_09024++screenA121100Rows09024_09088
theorem screenA121100Block08960_09088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08960 screenA121100Boundary09088 screenA121100Rows08960_09088 :=
  screenA121100Block08960_09024.append screenA121100Block09024_09088

def screenA121100Rows09088_09152 : List CellEndpoint := screenA121100Rows09088_09120++screenA121100Rows09120_09152
theorem screenA121100Block09088_09152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09088 screenA121100Boundary09152 screenA121100Rows09088_09152 :=
  screenA121100Block09088_09120.append screenA121100Block09120_09152

def screenA121100Rows09152_09216 : List CellEndpoint := screenA121100Rows09152_09184++screenA121100Rows09184_09216
theorem screenA121100Block09152_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09152 screenA121100Boundary09216 screenA121100Rows09152_09216 :=
  screenA121100Block09152_09184.append screenA121100Block09184_09216

def screenA121100Rows09088_09216 : List CellEndpoint := screenA121100Rows09088_09152++screenA121100Rows09152_09216
theorem screenA121100Block09088_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09088 screenA121100Boundary09216 screenA121100Rows09088_09216 :=
  screenA121100Block09088_09152.append screenA121100Block09152_09216

def screenA121100Rows08960_09216 : List CellEndpoint := screenA121100Rows08960_09088++screenA121100Rows09088_09216
theorem screenA121100Block08960_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08960 screenA121100Boundary09216 screenA121100Rows08960_09216 :=
  screenA121100Block08960_09088.append screenA121100Block09088_09216

def screenA121100Rows08704_09216 : List CellEndpoint := screenA121100Rows08704_08960++screenA121100Rows08960_09216
theorem screenA121100Block08704_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08704 screenA121100Boundary09216 screenA121100Rows08704_09216 :=
  screenA121100Block08704_08960.append screenA121100Block08960_09216

end V8.RealModel.ScreenGrid
