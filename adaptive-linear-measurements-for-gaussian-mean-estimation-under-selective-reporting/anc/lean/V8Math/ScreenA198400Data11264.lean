import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows11264_11296 : List CellEndpoint := [
  ⟨3396756,3690450⟩,
  ⟨3396706,3690405⟩,
  ⟨3396656,3690359⟩,
  ⟨3396606,3690314⟩,
  ⟨3396556,3690269⟩,
  ⟨3396506,3690224⟩,
  ⟨3396456,3690179⟩,
  ⟨3396406,3690134⟩,
  ⟨3396356,3690089⟩,
  ⟨3396306,3690043⟩,
  ⟨3396256,3689998⟩,
  ⟨3396206,3689953⟩,
  ⟨3396156,3689908⟩,
  ⟨3396106,3689863⟩,
  ⟨3396056,3689818⟩,
  ⟨3396006,3689773⟩,
  ⟨3395956,3689728⟩,
  ⟨3395906,3689683⟩,
  ⟨3395856,3689637⟩,
  ⟨3395806,3689592⟩,
  ⟨3395756,3689547⟩,
  ⟨3395706,3689502⟩,
  ⟨3395656,3689457⟩,
  ⟨3395606,3689412⟩,
  ⟨3395556,3689367⟩,
  ⟨3395506,3689322⟩,
  ⟨3395456,3689277⟩,
  ⟨3395406,3689232⟩,
  ⟨3395356,3689187⟩,
  ⟨3395307,3689142⟩,
  ⟨3395257,3689096⟩,
  ⟨3395207,3689051⟩
]

theorem screenA198400Block11264_11296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary11296 screenA198400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11264 screenA198400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11296_11328 : List CellEndpoint := [
  ⟨3395157,3689006⟩,
  ⟨3395107,3688961⟩,
  ⟨3395057,3688916⟩,
  ⟨3395007,3688871⟩,
  ⟨3394957,3688826⟩,
  ⟨3394907,3688781⟩,
  ⟨3394857,3688736⟩,
  ⟨3394807,3688691⟩,
  ⟨3394758,3688646⟩,
  ⟨3394708,3688601⟩,
  ⟨3394658,3688556⟩,
  ⟨3394608,3688511⟩,
  ⟨3394558,3688466⟩,
  ⟨3394508,3688421⟩,
  ⟨3394458,3688376⟩,
  ⟨3394408,3688331⟩,
  ⟨3394359,3688286⟩,
  ⟨3394309,3688241⟩,
  ⟨3394259,3688196⟩,
  ⟨3394209,3688151⟩,
  ⟨3394159,3688106⟩,
  ⟨3394109,3688061⟩,
  ⟨3394060,3688016⟩,
  ⟨3394010,3687971⟩,
  ⟨3393960,3687926⟩,
  ⟨3393910,3687881⟩,
  ⟨3393860,3687836⟩,
  ⟨3393810,3687791⟩,
  ⟨3393761,3687746⟩,
  ⟨3393711,3687701⟩,
  ⟨3393661,3687656⟩,
  ⟨3393611,3687611⟩
]

theorem screenA198400Block11296_11328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11296 screenA198400Boundary11328 screenA198400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11296 screenA198400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11328_11360 : List CellEndpoint := [
  ⟨3393561,3687567⟩,
  ⟨3393512,3687522⟩,
  ⟨3393462,3687477⟩,
  ⟨3393412,3687432⟩,
  ⟨3393362,3687387⟩,
  ⟨3393312,3687342⟩,
  ⟨3393263,3687297⟩,
  ⟨3393213,3687252⟩,
  ⟨3393163,3687207⟩,
  ⟨3393113,3687162⟩,
  ⟨3393064,3687117⟩,
  ⟨3393014,3687072⟩,
  ⟨3392964,3687027⟩,
  ⟨3392914,3686983⟩,
  ⟨3392865,3686938⟩,
  ⟨3392815,3686893⟩,
  ⟨3392765,3686848⟩,
  ⟨3392715,3686803⟩,
  ⟨3392666,3686758⟩,
  ⟨3392616,3686713⟩,
  ⟨3392566,3686668⟩,
  ⟨3392516,3686624⟩,
  ⟨3392467,3686579⟩,
  ⟨3392417,3686534⟩,
  ⟨3392367,3686489⟩,
  ⟨3392318,3686444⟩,
  ⟨3392268,3686399⟩,
  ⟨3392218,3686354⟩,
  ⟨3392168,3686310⟩,
  ⟨3392119,3686265⟩,
  ⟨3392069,3686220⟩,
  ⟨3392019,3686175⟩
]

theorem screenA198400Block11328_11360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11328 screenA198400Boundary11360 screenA198400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11328 screenA198400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11360_11392 : List CellEndpoint := [
  ⟨3391970,3686130⟩,
  ⟨3391920,3686085⟩,
  ⟨3391870,3686041⟩,
  ⟨3391821,3685996⟩,
  ⟨3391771,3685951⟩,
  ⟨3391721,3685906⟩,
  ⟨3391672,3685861⟩,
  ⟨3391622,3685817⟩,
  ⟨3391572,3685772⟩,
  ⟨3391523,3685727⟩,
  ⟨3391473,3685682⟩,
  ⟨3391423,3685637⟩,
  ⟨3391374,3685593⟩,
  ⟨3391324,3685548⟩,
  ⟨3391274,3685503⟩,
  ⟨3391225,3685458⟩,
  ⟨3391175,3685413⟩,
  ⟨3391125,3685369⟩,
  ⟨3391076,3685324⟩,
  ⟨3391026,3685279⟩,
  ⟨3390976,3685234⟩,
  ⟨3390927,3685190⟩,
  ⟨3390877,3685145⟩,
  ⟨3390828,3685100⟩,
  ⟨3390778,3685055⟩,
  ⟨3390728,3685011⟩,
  ⟨3390679,3684966⟩,
  ⟨3390629,3684921⟩,
  ⟨3390580,3684876⟩,
  ⟨3390530,3684832⟩,
  ⟨3390480,3684787⟩,
  ⟨3390431,3684742⟩
]

theorem screenA198400Block11360_11392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11360 screenA198400Boundary11392 screenA198400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11360 screenA198400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11392_11424 : List CellEndpoint := [
  ⟨3390381,3684697⟩,
  ⟨3390332,3684653⟩,
  ⟨3390282,3684608⟩,
  ⟨3390232,3684563⟩,
  ⟨3390183,3684519⟩,
  ⟨3390133,3684474⟩,
  ⟨3390084,3684429⟩,
  ⟨3390034,3684385⟩,
  ⟨3389985,3684340⟩,
  ⟨3389935,3684295⟩,
  ⟨3389885,3684250⟩,
  ⟨3389836,3684206⟩,
  ⟨3389786,3684161⟩,
  ⟨3389737,3684116⟩,
  ⟨3389687,3684072⟩,
  ⟨3389638,3684027⟩,
  ⟨3389588,3683982⟩,
  ⟨3389539,3683938⟩,
  ⟨3389489,3683893⟩,
  ⟨3389440,3683848⟩,
  ⟨3389390,3683804⟩,
  ⟨3389341,3683759⟩,
  ⟨3389291,3683715⟩,
  ⟨3389242,3683670⟩,
  ⟨3389192,3683625⟩,
  ⟨3389143,3683581⟩,
  ⟨3389093,3683536⟩,
  ⟨3389044,3683491⟩,
  ⟨3388994,3683447⟩,
  ⟨3388945,3683402⟩,
  ⟨3388895,3683357⟩,
  ⟨3388846,3683313⟩
]

theorem screenA198400Block11392_11424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11392 screenA198400Boundary11424 screenA198400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11392 screenA198400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11424_11456 : List CellEndpoint := [
  ⟨3388796,3683268⟩,
  ⟨3388747,3683224⟩,
  ⟨3388697,3683179⟩,
  ⟨3388648,3683134⟩,
  ⟨3388598,3683090⟩,
  ⟨3388549,3683045⟩,
  ⟨3388499,3683001⟩,
  ⟨3388450,3682956⟩,
  ⟨3388400,3682912⟩,
  ⟨3388351,3682867⟩,
  ⟨3388302,3682822⟩,
  ⟨3388252,3682778⟩,
  ⟨3388203,3682733⟩,
  ⟨3388153,3682689⟩,
  ⟨3388104,3682644⟩,
  ⟨3388054,3682600⟩,
  ⟨3388005,3682555⟩,
  ⟨3387956,3682510⟩,
  ⟨3387906,3682466⟩,
  ⟨3387857,3682421⟩,
  ⟨3387807,3682377⟩,
  ⟨3387758,3682332⟩,
  ⟨3387708,3682288⟩,
  ⟨3387659,3682243⟩,
  ⟨3387610,3682199⟩,
  ⟨3387560,3682154⟩,
  ⟨3387511,3682110⟩,
  ⟨3387462,3682065⟩,
  ⟨3387412,3682021⟩,
  ⟨3387363,3681976⟩,
  ⟨3387313,3681932⟩,
  ⟨3387264,3681887⟩
]

theorem screenA198400Block11424_11456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11424 screenA198400Boundary11456 screenA198400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11424 screenA198400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11456_11488 : List CellEndpoint := [
  ⟨3387215,3681843⟩,
  ⟨3387165,3681798⟩,
  ⟨3387116,3681754⟩,
  ⟨3387067,3681709⟩,
  ⟨3387017,3681665⟩,
  ⟨3386968,3681620⟩,
  ⟨3386918,3681576⟩,
  ⟨3386869,3681531⟩,
  ⟨3386820,3681487⟩,
  ⟨3386770,3681442⟩,
  ⟨3386721,3681398⟩,
  ⟨3386672,3681353⟩,
  ⟨3386622,3681309⟩,
  ⟨3386573,3681264⟩,
  ⟨3386524,3681220⟩,
  ⟨3386474,3681175⟩,
  ⟨3386425,3681131⟩,
  ⟨3386376,3681087⟩,
  ⟨3386326,3681042⟩,
  ⟨3386277,3680998⟩,
  ⟨3386228,3680953⟩,
  ⟨3386179,3680909⟩,
  ⟨3386129,3680864⟩,
  ⟨3386080,3680820⟩,
  ⟨3386031,3680776⟩,
  ⟨3385981,3680731⟩,
  ⟨3385932,3680687⟩,
  ⟨3385883,3680642⟩,
  ⟨3385834,3680598⟩,
  ⟨3385784,3680554⟩,
  ⟨3385735,3680509⟩,
  ⟨3385686,3680465⟩
]

theorem screenA198400Block11456_11488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11456 screenA198400Boundary11488 screenA198400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11456 screenA198400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11488_11520 : List CellEndpoint := [
  ⟨3385636,3680420⟩,
  ⟨3385587,3680376⟩,
  ⟨3385538,3680332⟩,
  ⟨3385489,3680287⟩,
  ⟨3385439,3680243⟩,
  ⟨3385390,3680198⟩,
  ⟨3385341,3680154⟩,
  ⟨3385292,3680110⟩,
  ⟨3385242,3680065⟩,
  ⟨3385193,3680021⟩,
  ⟨3385144,3679977⟩,
  ⟨3385095,3679932⟩,
  ⟨3385046,3679888⟩,
  ⟨3384996,3679844⟩,
  ⟨3384947,3679799⟩,
  ⟨3384898,3679755⟩,
  ⟨3384849,3679711⟩,
  ⟨3384799,3679666⟩,
  ⟨3384750,3679622⟩,
  ⟨3384701,3679578⟩,
  ⟨3384652,3679533⟩,
  ⟨3384603,3679489⟩,
  ⟨3384553,3679445⟩,
  ⟨3384504,3679400⟩,
  ⟨3384455,3679356⟩,
  ⟨3384406,3679312⟩,
  ⟨3384357,3679267⟩,
  ⟨3384307,3679223⟩,
  ⟨3384258,3679179⟩,
  ⟨3384209,3679134⟩,
  ⟨3384160,3679090⟩,
  ⟨3384111,3679046⟩
]

theorem screenA198400Block11488_11520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11488 screenA198400Boundary11520 screenA198400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11488 screenA198400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11520_11552 : List CellEndpoint := [
  ⟨3384062,3679002⟩,
  ⟨3384012,3678957⟩,
  ⟨3383963,3678913⟩,
  ⟨3383914,3678869⟩,
  ⟨3383865,3678824⟩,
  ⟨3383816,3678780⟩,
  ⟨3383767,3678736⟩,
  ⟨3383718,3678692⟩,
  ⟨3383668,3678647⟩,
  ⟨3383619,3678603⟩,
  ⟨3383570,3678559⟩,
  ⟨3383521,3678515⟩,
  ⟨3383472,3678470⟩,
  ⟨3383423,3678426⟩,
  ⟨3383374,3678382⟩,
  ⟨3383325,3678338⟩,
  ⟨3383276,3678293⟩,
  ⟨3383226,3678249⟩,
  ⟨3383177,3678205⟩,
  ⟨3383128,3678161⟩,
  ⟨3383079,3678117⟩,
  ⟨3383030,3678072⟩,
  ⟨3382981,3678028⟩,
  ⟨3382932,3677984⟩,
  ⟨3382883,3677940⟩,
  ⟨3382834,3677896⟩,
  ⟨3382785,3677851⟩,
  ⟨3382736,3677807⟩,
  ⟨3382687,3677763⟩,
  ⟨3382637,3677719⟩,
  ⟨3382588,3677675⟩,
  ⟨3382539,3677630⟩
]

theorem screenA198400Block11520_11552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11520 screenA198400Boundary11552 screenA198400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11520 screenA198400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11552_11584 : List CellEndpoint := [
  ⟨3382490,3677586⟩,
  ⟨3382441,3677542⟩,
  ⟨3382392,3677498⟩,
  ⟨3382343,3677454⟩,
  ⟨3382294,3677410⟩,
  ⟨3382245,3677365⟩,
  ⟨3382196,3677321⟩,
  ⟨3382147,3677277⟩,
  ⟨3382098,3677233⟩,
  ⟨3382049,3677189⟩,
  ⟨3382000,3677145⟩,
  ⟨3381951,3677101⟩,
  ⟨3381902,3677056⟩,
  ⟨3381853,3677012⟩,
  ⟨3381804,3676968⟩,
  ⟨3381755,3676924⟩,
  ⟨3381706,3676880⟩,
  ⟨3381657,3676836⟩,
  ⟨3381608,3676792⟩,
  ⟨3381559,3676748⟩,
  ⟨3381510,3676703⟩,
  ⟨3381461,3676659⟩,
  ⟨3381412,3676615⟩,
  ⟨3381363,3676571⟩,
  ⟨3381314,3676527⟩,
  ⟨3381265,3676483⟩,
  ⟨3381216,3676439⟩,
  ⟨3381167,3676395⟩,
  ⟨3381118,3676351⟩,
  ⟨3381069,3676307⟩,
  ⟨3381020,3676263⟩,
  ⟨3380971,3676218⟩
]

theorem screenA198400Block11552_11584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11552 screenA198400Boundary11584 screenA198400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11552 screenA198400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11584_11616 : List CellEndpoint := [
  ⟨3380922,3676174⟩,
  ⟨3380873,3676130⟩,
  ⟨3380824,3676086⟩,
  ⟨3380775,3676042⟩,
  ⟨3380727,3675998⟩,
  ⟨3380678,3675954⟩,
  ⟨3380629,3675910⟩,
  ⟨3380580,3675866⟩,
  ⟨3380531,3675822⟩,
  ⟨3380482,3675778⟩,
  ⟨3380433,3675734⟩,
  ⟨3380384,3675690⟩,
  ⟨3380335,3675646⟩,
  ⟨3380286,3675602⟩,
  ⟨3380237,3675558⟩,
  ⟨3380188,3675514⟩,
  ⟨3380139,3675470⟩,
  ⟨3380091,3675426⟩,
  ⟨3380042,3675382⟩,
  ⟨3379993,3675338⟩,
  ⟨3379944,3675294⟩,
  ⟨3379895,3675250⟩,
  ⟨3379846,3675206⟩,
  ⟨3379797,3675162⟩,
  ⟨3379748,3675118⟩,
  ⟨3379700,3675074⟩,
  ⟨3379651,3675030⟩,
  ⟨3379602,3674986⟩,
  ⟨3379553,3674942⟩,
  ⟨3379504,3674898⟩,
  ⟨3379455,3674854⟩,
  ⟨3379406,3674810⟩
]

theorem screenA198400Block11584_11616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11584 screenA198400Boundary11616 screenA198400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11584 screenA198400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11616_11648 : List CellEndpoint := [
  ⟨3379358,3674766⟩,
  ⟨3379309,3674722⟩,
  ⟨3379260,3674678⟩,
  ⟨3379211,3674634⟩,
  ⟨3379162,3674590⟩,
  ⟨3379113,3674546⟩,
  ⟨3379064,3674502⟩,
  ⟨3379016,3674458⟩,
  ⟨3378967,3674414⟩,
  ⟨3378918,3674370⟩,
  ⟨3378869,3674326⟩,
  ⟨3378820,3674283⟩,
  ⟨3378772,3674239⟩,
  ⟨3378723,3674195⟩,
  ⟨3378674,3674151⟩,
  ⟨3378625,3674107⟩,
  ⟨3378576,3674063⟩,
  ⟨3378528,3674019⟩,
  ⟨3378479,3673975⟩,
  ⟨3378430,3673931⟩,
  ⟨3378381,3673887⟩,
  ⟨3378332,3673843⟩,
  ⟨3378284,3673800⟩,
  ⟨3378235,3673756⟩,
  ⟨3378186,3673712⟩,
  ⟨3378137,3673668⟩,
  ⟨3378089,3673624⟩,
  ⟨3378040,3673580⟩,
  ⟨3377991,3673536⟩,
  ⟨3377942,3673492⟩,
  ⟨3377894,3673449⟩,
  ⟨3377845,3673405⟩
]

theorem screenA198400Block11616_11648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11616 screenA198400Boundary11648 screenA198400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11616 screenA198400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11648_11680 : List CellEndpoint := [
  ⟨3377796,3673361⟩,
  ⟨3377747,3673317⟩,
  ⟨3377699,3673273⟩,
  ⟨3377650,3673229⟩,
  ⟨3377601,3673185⟩,
  ⟨3377552,3673142⟩,
  ⟨3377504,3673098⟩,
  ⟨3377455,3673054⟩,
  ⟨3377406,3673010⟩,
  ⟨3377357,3672966⟩,
  ⟨3377309,3672922⟩,
  ⟨3377260,3672879⟩,
  ⟨3377211,3672835⟩,
  ⟨3377163,3672791⟩,
  ⟨3377114,3672747⟩,
  ⟨3377065,3672703⟩,
  ⟨3377017,3672660⟩,
  ⟨3376968,3672616⟩,
  ⟨3376919,3672572⟩,
  ⟨3376871,3672528⟩,
  ⟨3376822,3672484⟩,
  ⟨3376773,3672441⟩,
  ⟨3376725,3672397⟩,
  ⟨3376676,3672353⟩,
  ⟨3376627,3672309⟩,
  ⟨3376579,3672266⟩,
  ⟨3376530,3672222⟩,
  ⟨3376481,3672178⟩,
  ⟨3376433,3672134⟩,
  ⟨3376384,3672090⟩,
  ⟨3376335,3672047⟩,
  ⟨3376287,3672003⟩
]

theorem screenA198400Block11648_11680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11648 screenA198400Boundary11680 screenA198400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11648 screenA198400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11680_11712 : List CellEndpoint := [
  ⟨3376238,3671959⟩,
  ⟨3376189,3671915⟩,
  ⟨3376141,3671872⟩,
  ⟨3376092,3671828⟩,
  ⟨3376043,3671784⟩,
  ⟨3375995,3671740⟩,
  ⟨3375946,3671697⟩,
  ⟨3375898,3671653⟩,
  ⟨3375849,3671609⟩,
  ⟨3375800,3671566⟩,
  ⟨3375752,3671522⟩,
  ⟨3375703,3671478⟩,
  ⟨3375655,3671434⟩,
  ⟨3375606,3671391⟩,
  ⟨3375557,3671347⟩,
  ⟨3375509,3671303⟩,
  ⟨3375460,3671260⟩,
  ⟨3375412,3671216⟩,
  ⟨3375363,3671172⟩,
  ⟨3375314,3671129⟩,
  ⟨3375266,3671085⟩,
  ⟨3375217,3671041⟩,
  ⟨3375169,3670997⟩,
  ⟨3375120,3670954⟩,
  ⟨3375072,3670910⟩,
  ⟨3375023,3670866⟩,
  ⟨3374974,3670823⟩,
  ⟨3374926,3670779⟩,
  ⟨3374877,3670735⟩,
  ⟨3374829,3670692⟩,
  ⟨3374780,3670648⟩,
  ⟨3374732,3670604⟩
]

theorem screenA198400Block11680_11712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11680 screenA198400Boundary11712 screenA198400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11680 screenA198400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11712_11744 : List CellEndpoint := [
  ⟨3374683,3670561⟩,
  ⟨3374635,3670517⟩,
  ⟨3374586,3670474⟩,
  ⟨3374538,3670430⟩,
  ⟨3374489,3670386⟩,
  ⟨3374441,3670343⟩,
  ⟨3374392,3670299⟩,
  ⟨3374343,3670255⟩,
  ⟨3374295,3670212⟩,
  ⟨3374246,3670168⟩,
  ⟨3374198,3670125⟩,
  ⟨3374149,3670081⟩,
  ⟨3374101,3670037⟩,
  ⟨3374052,3669994⟩,
  ⟨3374004,3669950⟩,
  ⟨3373955,3669907⟩,
  ⟨3373907,3669863⟩,
  ⟨3373858,3669819⟩,
  ⟨3373810,3669776⟩,
  ⟨3373762,3669732⟩,
  ⟨3373713,3669689⟩,
  ⟨3373665,3669645⟩,
  ⟨3373616,3669601⟩,
  ⟨3373568,3669558⟩,
  ⟨3373519,3669514⟩,
  ⟨3373471,3669471⟩,
  ⟨3373422,3669427⟩,
  ⟨3373374,3669384⟩,
  ⟨3373325,3669340⟩,
  ⟨3373277,3669297⟩,
  ⟨3373228,3669253⟩,
  ⟨3373180,3669209⟩
]

theorem screenA198400Block11712_11744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11712 screenA198400Boundary11744 screenA198400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11712 screenA198400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11744_11776 : List CellEndpoint := [
  ⟨3373132,3669166⟩,
  ⟨3373083,3669122⟩,
  ⟨3373035,3669079⟩,
  ⟨3372986,3669035⟩,
  ⟨3372938,3668992⟩,
  ⟨3372889,3668948⟩,
  ⟨3372841,3668905⟩,
  ⟨3372793,3668861⟩,
  ⟨3372744,3668818⟩,
  ⟨3372696,3668774⟩,
  ⟨3372647,3668731⟩,
  ⟨3372599,3668687⟩,
  ⟨3372551,3668644⟩,
  ⟨3372502,3668600⟩,
  ⟨3372454,3668557⟩,
  ⟨3372405,3668513⟩,
  ⟨3372357,3668470⟩,
  ⟨3372309,3668426⟩,
  ⟨3372260,3668383⟩,
  ⟨3372212,3668339⟩,
  ⟨3372163,3668296⟩,
  ⟨3372115,3668252⟩,
  ⟨3372067,3668209⟩,
  ⟨3372018,3668165⟩,
  ⟨3371970,3668122⟩,
  ⟨3371922,3668078⟩,
  ⟨3371873,3668035⟩,
  ⟨3371825,3667991⟩,
  ⟨3371777,3667948⟩,
  ⟨3371728,3667905⟩,
  ⟨3371680,3667861⟩,
  ⟨3371632,3667818⟩
]

theorem screenA198400Block11744_11776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11744 screenA198400Boundary11776 screenA198400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11744 screenA198400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11264_11328 : List CellEndpoint := screenA198400Rows11264_11296++screenA198400Rows11296_11328
theorem screenA198400Block11264_11328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary11328 screenA198400Rows11264_11328 :=
  screenA198400Block11264_11296.append screenA198400Block11296_11328

def screenA198400Rows11328_11392 : List CellEndpoint := screenA198400Rows11328_11360++screenA198400Rows11360_11392
theorem screenA198400Block11328_11392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11328 screenA198400Boundary11392 screenA198400Rows11328_11392 :=
  screenA198400Block11328_11360.append screenA198400Block11360_11392

def screenA198400Rows11264_11392 : List CellEndpoint := screenA198400Rows11264_11328++screenA198400Rows11328_11392
theorem screenA198400Block11264_11392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary11392 screenA198400Rows11264_11392 :=
  screenA198400Block11264_11328.append screenA198400Block11328_11392

def screenA198400Rows11392_11456 : List CellEndpoint := screenA198400Rows11392_11424++screenA198400Rows11424_11456
theorem screenA198400Block11392_11456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11392 screenA198400Boundary11456 screenA198400Rows11392_11456 :=
  screenA198400Block11392_11424.append screenA198400Block11424_11456

def screenA198400Rows11456_11520 : List CellEndpoint := screenA198400Rows11456_11488++screenA198400Rows11488_11520
theorem screenA198400Block11456_11520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11456 screenA198400Boundary11520 screenA198400Rows11456_11520 :=
  screenA198400Block11456_11488.append screenA198400Block11488_11520

def screenA198400Rows11392_11520 : List CellEndpoint := screenA198400Rows11392_11456++screenA198400Rows11456_11520
theorem screenA198400Block11392_11520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11392 screenA198400Boundary11520 screenA198400Rows11392_11520 :=
  screenA198400Block11392_11456.append screenA198400Block11456_11520

def screenA198400Rows11264_11520 : List CellEndpoint := screenA198400Rows11264_11392++screenA198400Rows11392_11520
theorem screenA198400Block11264_11520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary11520 screenA198400Rows11264_11520 :=
  screenA198400Block11264_11392.append screenA198400Block11392_11520

def screenA198400Rows11520_11584 : List CellEndpoint := screenA198400Rows11520_11552++screenA198400Rows11552_11584
theorem screenA198400Block11520_11584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11520 screenA198400Boundary11584 screenA198400Rows11520_11584 :=
  screenA198400Block11520_11552.append screenA198400Block11552_11584

def screenA198400Rows11584_11648 : List CellEndpoint := screenA198400Rows11584_11616++screenA198400Rows11616_11648
theorem screenA198400Block11584_11648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11584 screenA198400Boundary11648 screenA198400Rows11584_11648 :=
  screenA198400Block11584_11616.append screenA198400Block11616_11648

def screenA198400Rows11520_11648 : List CellEndpoint := screenA198400Rows11520_11584++screenA198400Rows11584_11648
theorem screenA198400Block11520_11648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11520 screenA198400Boundary11648 screenA198400Rows11520_11648 :=
  screenA198400Block11520_11584.append screenA198400Block11584_11648

def screenA198400Rows11648_11712 : List CellEndpoint := screenA198400Rows11648_11680++screenA198400Rows11680_11712
theorem screenA198400Block11648_11712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11648 screenA198400Boundary11712 screenA198400Rows11648_11712 :=
  screenA198400Block11648_11680.append screenA198400Block11680_11712

def screenA198400Rows11712_11776 : List CellEndpoint := screenA198400Rows11712_11744++screenA198400Rows11744_11776
theorem screenA198400Block11712_11776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11712 screenA198400Boundary11776 screenA198400Rows11712_11776 :=
  screenA198400Block11712_11744.append screenA198400Block11744_11776

def screenA198400Rows11648_11776 : List CellEndpoint := screenA198400Rows11648_11712++screenA198400Rows11712_11776
theorem screenA198400Block11648_11776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11648 screenA198400Boundary11776 screenA198400Rows11648_11776 :=
  screenA198400Block11648_11712.append screenA198400Block11712_11776

def screenA198400Rows11520_11776 : List CellEndpoint := screenA198400Rows11520_11648++screenA198400Rows11648_11776
theorem screenA198400Block11520_11776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11520 screenA198400Boundary11776 screenA198400Rows11520_11776 :=
  screenA198400Block11520_11648.append screenA198400Block11648_11776

def screenA198400Rows11264_11776 : List CellEndpoint := screenA198400Rows11264_11520++screenA198400Rows11520_11776
theorem screenA198400Block11264_11776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary11776 screenA198400Rows11264_11776 :=
  screenA198400Block11264_11520.append screenA198400Block11520_11776

end V8.RealModel.ScreenGrid
