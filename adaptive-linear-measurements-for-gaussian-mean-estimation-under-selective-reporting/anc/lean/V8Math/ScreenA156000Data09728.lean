import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows09728_09760 : List CellEndpoint := [
  ⟨3409521,3701092⟩,
  ⟨3409464,3701040⟩,
  ⟨3409407,3700988⟩,
  ⟨3409350,3700936⟩,
  ⟨3409292,3700883⟩,
  ⟨3409235,3700831⟩,
  ⟨3409178,3700779⟩,
  ⟨3409121,3700727⟩,
  ⟨3409064,3700675⟩,
  ⟨3409006,3700623⟩,
  ⟨3408949,3700571⟩,
  ⟨3408892,3700519⟩,
  ⟨3408835,3700466⟩,
  ⟨3408777,3700414⟩,
  ⟨3408720,3700362⟩,
  ⟨3408663,3700310⟩,
  ⟨3408606,3700258⟩,
  ⟨3408549,3700206⟩,
  ⟨3408492,3700154⟩,
  ⟨3408434,3700102⟩,
  ⟨3408377,3700050⟩,
  ⟨3408320,3699998⟩,
  ⟨3408263,3699946⟩,
  ⟨3408206,3699894⟩,
  ⟨3408149,3699842⟩,
  ⟨3408091,3699789⟩,
  ⟨3408034,3699737⟩,
  ⟨3407977,3699685⟩,
  ⟨3407920,3699633⟩,
  ⟨3407863,3699581⟩,
  ⟨3407806,3699529⟩,
  ⟨3407749,3699477⟩
]

theorem screenA156000Block09728_09760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09728 screenA156000Boundary09760 screenA156000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9728 screenA156000Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09760_09792 : List CellEndpoint := [
  ⟨3407692,3699425⟩,
  ⟨3407634,3699373⟩,
  ⟨3407577,3699321⟩,
  ⟨3407520,3699269⟩,
  ⟨3407463,3699217⟩,
  ⟨3407406,3699165⟩,
  ⟨3407349,3699113⟩,
  ⟨3407292,3699061⟩,
  ⟨3407235,3699009⟩,
  ⟨3407178,3698957⟩,
  ⟨3407121,3698905⟩,
  ⟨3407064,3698853⟩,
  ⟨3407007,3698801⟩,
  ⟨3406950,3698750⟩,
  ⟨3406893,3698698⟩,
  ⟨3406835,3698646⟩,
  ⟨3406778,3698594⟩,
  ⟨3406721,3698542⟩,
  ⟨3406664,3698490⟩,
  ⟨3406607,3698438⟩,
  ⟨3406550,3698386⟩,
  ⟨3406493,3698334⟩,
  ⟨3406436,3698282⟩,
  ⟨3406379,3698230⟩,
  ⟨3406322,3698178⟩,
  ⟨3406265,3698126⟩,
  ⟨3406208,3698075⟩,
  ⟨3406151,3698023⟩,
  ⟨3406094,3697971⟩,
  ⟨3406037,3697919⟩,
  ⟨3405980,3697867⟩,
  ⟨3405923,3697815⟩
]

theorem screenA156000Block09760_09792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09760 screenA156000Boundary09792 screenA156000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9760 screenA156000Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09792_09824 : List CellEndpoint := [
  ⟨3405867,3697763⟩,
  ⟨3405810,3697711⟩,
  ⟨3405753,3697660⟩,
  ⟨3405696,3697608⟩,
  ⟨3405639,3697556⟩,
  ⟨3405582,3697504⟩,
  ⟨3405525,3697452⟩,
  ⟨3405468,3697400⟩,
  ⟨3405411,3697349⟩,
  ⟨3405354,3697297⟩,
  ⟨3405297,3697245⟩,
  ⟨3405240,3697193⟩,
  ⟨3405183,3697141⟩,
  ⟨3405126,3697090⟩,
  ⟨3405070,3697038⟩,
  ⟨3405013,3696986⟩,
  ⟨3404956,3696934⟩,
  ⟨3404899,3696882⟩,
  ⟨3404842,3696831⟩,
  ⟨3404785,3696779⟩,
  ⟨3404728,3696727⟩,
  ⟨3404671,3696675⟩,
  ⟨3404614,3696623⟩,
  ⟨3404558,3696572⟩,
  ⟨3404501,3696520⟩,
  ⟨3404444,3696468⟩,
  ⟨3404387,3696416⟩,
  ⟨3404330,3696365⟩,
  ⟨3404273,3696313⟩,
  ⟨3404217,3696261⟩,
  ⟨3404160,3696210⟩,
  ⟨3404103,3696158⟩
]

theorem screenA156000Block09792_09824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09792 screenA156000Boundary09824 screenA156000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9792 screenA156000Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09824_09856 : List CellEndpoint := [
  ⟨3404046,3696106⟩,
  ⟨3403989,3696054⟩,
  ⟨3403932,3696003⟩,
  ⟨3403876,3695951⟩,
  ⟨3403819,3695899⟩,
  ⟨3403762,3695848⟩,
  ⟨3403705,3695796⟩,
  ⟨3403648,3695744⟩,
  ⟨3403592,3695693⟩,
  ⟨3403535,3695641⟩,
  ⟨3403478,3695589⟩,
  ⟨3403421,3695538⟩,
  ⟨3403365,3695486⟩,
  ⟨3403308,3695434⟩,
  ⟨3403251,3695383⟩,
  ⟨3403194,3695331⟩,
  ⟨3403137,3695279⟩,
  ⟨3403081,3695228⟩,
  ⟨3403024,3695176⟩,
  ⟨3402967,3695124⟩,
  ⟨3402911,3695073⟩,
  ⟨3402854,3695021⟩,
  ⟨3402797,3694970⟩,
  ⟨3402740,3694918⟩,
  ⟨3402684,3694866⟩,
  ⟨3402627,3694815⟩,
  ⟨3402570,3694763⟩,
  ⟨3402514,3694712⟩,
  ⟨3402457,3694660⟩,
  ⟨3402400,3694608⟩,
  ⟨3402343,3694557⟩,
  ⟨3402287,3694505⟩
]

theorem screenA156000Block09824_09856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09824 screenA156000Boundary09856 screenA156000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9824 screenA156000Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09856_09888 : List CellEndpoint := [
  ⟨3402230,3694454⟩,
  ⟨3402173,3694402⟩,
  ⟨3402117,3694351⟩,
  ⟨3402060,3694299⟩,
  ⟨3402003,3694247⟩,
  ⟨3401947,3694196⟩,
  ⟨3401890,3694144⟩,
  ⟨3401834,3694093⟩,
  ⟨3401777,3694041⟩,
  ⟨3401720,3693990⟩,
  ⟨3401664,3693938⟩,
  ⟨3401607,3693887⟩,
  ⟨3401550,3693835⟩,
  ⟨3401494,3693784⟩,
  ⟨3401437,3693732⟩,
  ⟨3401381,3693681⟩,
  ⟨3401324,3693629⟩,
  ⟨3401267,3693578⟩,
  ⟨3401211,3693526⟩,
  ⟨3401154,3693475⟩,
  ⟨3401098,3693423⟩,
  ⟨3401041,3693372⟩,
  ⟨3400984,3693320⟩,
  ⟨3400928,3693269⟩,
  ⟨3400871,3693217⟩,
  ⟨3400815,3693166⟩,
  ⟨3400758,3693115⟩,
  ⟨3400702,3693063⟩,
  ⟨3400645,3693012⟩,
  ⟨3400589,3692960⟩,
  ⟨3400532,3692909⟩,
  ⟨3400475,3692857⟩
]

theorem screenA156000Block09856_09888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09856 screenA156000Boundary09888 screenA156000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9856 screenA156000Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09888_09920 : List CellEndpoint := [
  ⟨3400419,3692806⟩,
  ⟨3400362,3692754⟩,
  ⟨3400306,3692703⟩,
  ⟨3400249,3692652⟩,
  ⟨3400193,3692600⟩,
  ⟨3400136,3692549⟩,
  ⟨3400080,3692497⟩,
  ⟨3400023,3692446⟩,
  ⟨3399967,3692395⟩,
  ⟨3399910,3692343⟩,
  ⟨3399854,3692292⟩,
  ⟨3399797,3692241⟩,
  ⟨3399741,3692189⟩,
  ⟨3399685,3692138⟩,
  ⟨3399628,3692086⟩,
  ⟨3399572,3692035⟩,
  ⟨3399515,3691984⟩,
  ⟨3399459,3691932⟩,
  ⟨3399402,3691881⟩,
  ⟨3399346,3691830⟩,
  ⟨3399289,3691778⟩,
  ⟨3399233,3691727⟩,
  ⟨3399177,3691676⟩,
  ⟨3399120,3691624⟩,
  ⟨3399064,3691573⟩,
  ⟨3399007,3691522⟩,
  ⟨3398951,3691471⟩,
  ⟨3398895,3691419⟩,
  ⟨3398838,3691368⟩,
  ⟨3398782,3691317⟩,
  ⟨3398725,3691265⟩,
  ⟨3398669,3691214⟩
]

theorem screenA156000Block09888_09920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09888 screenA156000Boundary09920 screenA156000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9888 screenA156000Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09920_09952 : List CellEndpoint := [
  ⟨3398613,3691163⟩,
  ⟨3398556,3691112⟩,
  ⟨3398500,3691060⟩,
  ⟨3398443,3691009⟩,
  ⟨3398387,3690958⟩,
  ⟨3398331,3690907⟩,
  ⟨3398274,3690855⟩,
  ⟨3398218,3690804⟩,
  ⟨3398162,3690753⟩,
  ⟨3398105,3690702⟩,
  ⟨3398049,3690650⟩,
  ⟨3397993,3690599⟩,
  ⟨3397936,3690548⟩,
  ⟨3397880,3690497⟩,
  ⟨3397824,3690445⟩,
  ⟨3397767,3690394⟩,
  ⟨3397711,3690343⟩,
  ⟨3397655,3690292⟩,
  ⟨3397598,3690241⟩,
  ⟨3397542,3690189⟩,
  ⟨3397486,3690138⟩,
  ⟨3397429,3690087⟩,
  ⟨3397373,3690036⟩,
  ⟨3397317,3689985⟩,
  ⟨3397261,3689934⟩,
  ⟨3397204,3689882⟩,
  ⟨3397148,3689831⟩,
  ⟨3397092,3689780⟩,
  ⟨3397035,3689729⟩,
  ⟨3396979,3689678⟩,
  ⟨3396923,3689627⟩,
  ⟨3396867,3689576⟩
]

theorem screenA156000Block09920_09952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09920 screenA156000Boundary09952 screenA156000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9920 screenA156000Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09952_09984 : List CellEndpoint := [
  ⟨3396810,3689524⟩,
  ⟨3396754,3689473⟩,
  ⟨3396698,3689422⟩,
  ⟨3396642,3689371⟩,
  ⟨3396586,3689320⟩,
  ⟨3396529,3689269⟩,
  ⟨3396473,3689218⟩,
  ⟨3396417,3689167⟩,
  ⟨3396361,3689115⟩,
  ⟨3396304,3689064⟩,
  ⟨3396248,3689013⟩,
  ⟨3396192,3688962⟩,
  ⟨3396136,3688911⟩,
  ⟨3396080,3688860⟩,
  ⟨3396023,3688809⟩,
  ⟨3395967,3688758⟩,
  ⟨3395911,3688707⟩,
  ⟨3395855,3688656⟩,
  ⟨3395799,3688605⟩,
  ⟨3395743,3688554⟩,
  ⟨3395686,3688503⟩,
  ⟨3395630,3688452⟩,
  ⟨3395574,3688401⟩,
  ⟨3395518,3688350⟩,
  ⟨3395462,3688299⟩,
  ⟨3395406,3688248⟩,
  ⟨3395350,3688197⟩,
  ⟨3395294,3688146⟩,
  ⟨3395237,3688095⟩,
  ⟨3395181,3688044⟩,
  ⟨3395125,3687993⟩,
  ⟨3395069,3687942⟩
]

theorem screenA156000Block09952_09984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09952 screenA156000Boundary09984 screenA156000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9952 screenA156000Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09984_10016 : List CellEndpoint := [
  ⟨3395013,3687891⟩,
  ⟨3394957,3687840⟩,
  ⟨3394901,3687789⟩,
  ⟨3394845,3687738⟩,
  ⟨3394789,3687687⟩,
  ⟨3394733,3687636⟩,
  ⟨3394676,3687585⟩,
  ⟨3394620,3687534⟩,
  ⟨3394564,3687483⟩,
  ⟨3394508,3687432⟩,
  ⟨3394452,3687381⟩,
  ⟨3394396,3687330⟩,
  ⟨3394340,3687279⟩,
  ⟨3394284,3687228⟩,
  ⟨3394228,3687177⟩,
  ⟨3394172,3687126⟩,
  ⟨3394116,3687075⟩,
  ⟨3394060,3687024⟩,
  ⟨3394004,3686974⟩,
  ⟨3393948,3686923⟩,
  ⟨3393892,3686872⟩,
  ⟨3393836,3686821⟩,
  ⟨3393780,3686770⟩,
  ⟨3393724,3686719⟩,
  ⟨3393668,3686668⟩,
  ⟨3393612,3686617⟩,
  ⟨3393556,3686566⟩,
  ⟨3393500,3686516⟩,
  ⟨3393444,3686465⟩,
  ⟨3393388,3686414⟩,
  ⟨3393332,3686363⟩,
  ⟨3393276,3686312⟩
]

theorem screenA156000Block09984_10016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09984 screenA156000Boundary10016 screenA156000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9984 screenA156000Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10016_10048 : List CellEndpoint := [
  ⟨3393220,3686261⟩,
  ⟨3393164,3686210⟩,
  ⟨3393108,3686160⟩,
  ⟨3393052,3686109⟩,
  ⟨3392996,3686058⟩,
  ⟨3392940,3686007⟩,
  ⟨3392885,3685956⟩,
  ⟨3392829,3685906⟩,
  ⟨3392773,3685855⟩,
  ⟨3392717,3685804⟩,
  ⟨3392661,3685753⟩,
  ⟨3392605,3685702⟩,
  ⟨3392549,3685652⟩,
  ⟨3392493,3685601⟩,
  ⟨3392437,3685550⟩,
  ⟨3392381,3685499⟩,
  ⟨3392325,3685448⟩,
  ⟨3392270,3685398⟩,
  ⟨3392214,3685347⟩,
  ⟨3392158,3685296⟩,
  ⟨3392102,3685245⟩,
  ⟨3392046,3685195⟩,
  ⟨3391990,3685144⟩,
  ⟨3391934,3685093⟩,
  ⟨3391879,3685042⟩,
  ⟨3391823,3684992⟩,
  ⟨3391767,3684941⟩,
  ⟨3391711,3684890⟩,
  ⟨3391655,3684839⟩,
  ⟨3391599,3684789⟩,
  ⟨3391543,3684738⟩,
  ⟨3391488,3684687⟩
]

theorem screenA156000Block10016_10048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10016 screenA156000Boundary10048 screenA156000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10016 screenA156000Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10048_10080 : List CellEndpoint := [
  ⟨3391432,3684637⟩,
  ⟨3391376,3684586⟩,
  ⟨3391320,3684535⟩,
  ⟨3391264,3684485⟩,
  ⟨3391209,3684434⟩,
  ⟨3391153,3684383⟩,
  ⟨3391097,3684332⟩,
  ⟨3391041,3684282⟩,
  ⟨3390985,3684231⟩,
  ⟨3390930,3684180⟩,
  ⟨3390874,3684130⟩,
  ⟨3390818,3684079⟩,
  ⟨3390762,3684029⟩,
  ⟨3390707,3683978⟩,
  ⟨3390651,3683927⟩,
  ⟨3390595,3683877⟩,
  ⟨3390539,3683826⟩,
  ⟨3390484,3683775⟩,
  ⟨3390428,3683725⟩,
  ⟨3390372,3683674⟩,
  ⟨3390316,3683623⟩,
  ⟨3390261,3683573⟩,
  ⟨3390205,3683522⟩,
  ⟨3390149,3683472⟩,
  ⟨3390093,3683421⟩,
  ⟨3390038,3683370⟩,
  ⟨3389982,3683320⟩,
  ⟨3389926,3683269⟩,
  ⟨3389871,3683219⟩,
  ⟨3389815,3683168⟩,
  ⟨3389759,3683118⟩,
  ⟨3389703,3683067⟩
]

theorem screenA156000Block10048_10080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10048 screenA156000Boundary10080 screenA156000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10048 screenA156000Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10080_10112 : List CellEndpoint := [
  ⟨3389648,3683016⟩,
  ⟨3389592,3682966⟩,
  ⟨3389536,3682915⟩,
  ⟨3389481,3682865⟩,
  ⟨3389425,3682814⟩,
  ⟨3389369,3682764⟩,
  ⟨3389314,3682713⟩,
  ⟨3389258,3682663⟩,
  ⟨3389202,3682612⟩,
  ⟨3389147,3682562⟩,
  ⟨3389091,3682511⟩,
  ⟨3389036,3682461⟩,
  ⟨3388980,3682410⟩,
  ⟨3388924,3682360⟩,
  ⟨3388869,3682309⟩,
  ⟨3388813,3682259⟩,
  ⟨3388757,3682208⟩,
  ⟨3388702,3682158⟩,
  ⟨3388646,3682107⟩,
  ⟨3388591,3682057⟩,
  ⟨3388535,3682006⟩,
  ⟨3388479,3681956⟩,
  ⟨3388424,3681905⟩,
  ⟨3388368,3681855⟩,
  ⟨3388313,3681804⟩,
  ⟨3388257,3681754⟩,
  ⟨3388202,3681703⟩,
  ⟨3388146,3681653⟩,
  ⟨3388090,3681603⟩,
  ⟨3388035,3681552⟩,
  ⟨3387979,3681502⟩,
  ⟨3387924,3681451⟩
]

theorem screenA156000Block10080_10112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10080 screenA156000Boundary10112 screenA156000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10080 screenA156000Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10112_10144 : List CellEndpoint := [
  ⟨3387868,3681401⟩,
  ⟨3387813,3681350⟩,
  ⟨3387757,3681300⟩,
  ⟨3387702,3681250⟩,
  ⟨3387646,3681199⟩,
  ⟨3387591,3681149⟩,
  ⟨3387535,3681098⟩,
  ⟨3387480,3681048⟩,
  ⟨3387424,3680998⟩,
  ⟨3387369,3680947⟩,
  ⟨3387313,3680897⟩,
  ⟨3387258,3680846⟩,
  ⟨3387202,3680796⟩,
  ⟨3387147,3680746⟩,
  ⟨3387091,3680695⟩,
  ⟨3387036,3680645⟩,
  ⟨3386980,3680595⟩,
  ⟨3386925,3680544⟩,
  ⟨3386869,3680494⟩,
  ⟨3386814,3680444⟩,
  ⟨3386758,3680393⟩,
  ⟨3386703,3680343⟩,
  ⟨3386647,3680293⟩,
  ⟨3386592,3680242⟩,
  ⟨3386537,3680192⟩,
  ⟨3386481,3680142⟩,
  ⟨3386426,3680091⟩,
  ⟨3386370,3680041⟩,
  ⟨3386315,3679991⟩,
  ⟨3386259,3679941⟩,
  ⟨3386204,3679890⟩,
  ⟨3386149,3679840⟩
]

theorem screenA156000Block10112_10144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10112 screenA156000Boundary10144 screenA156000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10112 screenA156000Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10144_10176 : List CellEndpoint := [
  ⟨3386093,3679790⟩,
  ⟨3386038,3679739⟩,
  ⟨3385982,3679689⟩,
  ⟨3385927,3679639⟩,
  ⟨3385872,3679589⟩,
  ⟨3385816,3679538⟩,
  ⟨3385761,3679488⟩,
  ⟨3385705,3679438⟩,
  ⟨3385650,3679388⟩,
  ⟨3385595,3679337⟩,
  ⟨3385539,3679287⟩,
  ⟨3385484,3679237⟩,
  ⟨3385429,3679187⟩,
  ⟨3385373,3679136⟩,
  ⟨3385318,3679086⟩,
  ⟨3385263,3679036⟩,
  ⟨3385207,3678986⟩,
  ⟨3385152,3678936⟩,
  ⟨3385097,3678885⟩,
  ⟨3385041,3678835⟩,
  ⟨3384986,3678785⟩,
  ⟨3384931,3678735⟩,
  ⟨3384875,3678685⟩,
  ⟨3384820,3678634⟩,
  ⟨3384765,3678584⟩,
  ⟨3384709,3678534⟩,
  ⟨3384654,3678484⟩,
  ⟨3384599,3678434⟩,
  ⟨3384544,3678384⟩,
  ⟨3384488,3678333⟩,
  ⟨3384433,3678283⟩,
  ⟨3384378,3678233⟩
]

theorem screenA156000Block10144_10176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10144 screenA156000Boundary10176 screenA156000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10144 screenA156000Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10176_10208 : List CellEndpoint := [
  ⟨3384322,3678183⟩,
  ⟨3384267,3678133⟩,
  ⟨3384212,3678083⟩,
  ⟨3384157,3678033⟩,
  ⟨3384101,3677982⟩,
  ⟨3384046,3677932⟩,
  ⟨3383991,3677882⟩,
  ⟨3383936,3677832⟩,
  ⟨3383880,3677782⟩,
  ⟨3383825,3677732⟩,
  ⟨3383770,3677682⟩,
  ⟨3383715,3677632⟩,
  ⟨3383660,3677582⟩,
  ⟨3383604,3677531⟩,
  ⟨3383549,3677481⟩,
  ⟨3383494,3677431⟩,
  ⟨3383439,3677381⟩,
  ⟨3383384,3677331⟩,
  ⟨3383328,3677281⟩,
  ⟨3383273,3677231⟩,
  ⟨3383218,3677181⟩,
  ⟨3383163,3677131⟩,
  ⟨3383108,3677081⟩,
  ⟨3383052,3677031⟩,
  ⟨3382997,3676981⟩,
  ⟨3382942,3676931⟩,
  ⟨3382887,3676881⟩,
  ⟨3382832,3676831⟩,
  ⟨3382777,3676781⟩,
  ⟨3382722,3676731⟩,
  ⟨3382666,3676681⟩,
  ⟨3382611,3676631⟩
]

theorem screenA156000Block10176_10208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10176 screenA156000Boundary10208 screenA156000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10176 screenA156000Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10208_10240 : List CellEndpoint := [
  ⟨3382556,3676581⟩,
  ⟨3382501,3676531⟩,
  ⟨3382446,3676481⟩,
  ⟨3382391,3676431⟩,
  ⟨3382336,3676381⟩,
  ⟨3382281,3676331⟩,
  ⟨3382225,3676281⟩,
  ⟨3382170,3676231⟩,
  ⟨3382115,3676181⟩,
  ⟨3382060,3676131⟩,
  ⟨3382005,3676081⟩,
  ⟨3381950,3676031⟩,
  ⟨3381895,3675981⟩,
  ⟨3381840,3675931⟩,
  ⟨3381785,3675881⟩,
  ⟨3381730,3675831⟩,
  ⟨3381675,3675781⟩,
  ⟨3381620,3675731⟩,
  ⟨3381564,3675681⟩,
  ⟨3381509,3675631⟩,
  ⟨3381454,3675581⟩,
  ⟨3381399,3675532⟩,
  ⟨3381344,3675482⟩,
  ⟨3381289,3675432⟩,
  ⟨3381234,3675382⟩,
  ⟨3381179,3675332⟩,
  ⟨3381124,3675282⟩,
  ⟨3381069,3675232⟩,
  ⟨3381014,3675182⟩,
  ⟨3380959,3675132⟩,
  ⟨3380904,3675082⟩,
  ⟨3380849,3675033⟩
]

theorem screenA156000Block10208_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10208 screenA156000Boundary10240 screenA156000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10208 screenA156000Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09728_09792 : List CellEndpoint := screenA156000Rows09728_09760++screenA156000Rows09760_09792
theorem screenA156000Block09728_09792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09728 screenA156000Boundary09792 screenA156000Rows09728_09792 :=
  screenA156000Block09728_09760.append screenA156000Block09760_09792

def screenA156000Rows09792_09856 : List CellEndpoint := screenA156000Rows09792_09824++screenA156000Rows09824_09856
theorem screenA156000Block09792_09856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09792 screenA156000Boundary09856 screenA156000Rows09792_09856 :=
  screenA156000Block09792_09824.append screenA156000Block09824_09856

def screenA156000Rows09728_09856 : List CellEndpoint := screenA156000Rows09728_09792++screenA156000Rows09792_09856
theorem screenA156000Block09728_09856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09728 screenA156000Boundary09856 screenA156000Rows09728_09856 :=
  screenA156000Block09728_09792.append screenA156000Block09792_09856

def screenA156000Rows09856_09920 : List CellEndpoint := screenA156000Rows09856_09888++screenA156000Rows09888_09920
theorem screenA156000Block09856_09920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09856 screenA156000Boundary09920 screenA156000Rows09856_09920 :=
  screenA156000Block09856_09888.append screenA156000Block09888_09920

def screenA156000Rows09920_09984 : List CellEndpoint := screenA156000Rows09920_09952++screenA156000Rows09952_09984
theorem screenA156000Block09920_09984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09920 screenA156000Boundary09984 screenA156000Rows09920_09984 :=
  screenA156000Block09920_09952.append screenA156000Block09952_09984

def screenA156000Rows09856_09984 : List CellEndpoint := screenA156000Rows09856_09920++screenA156000Rows09920_09984
theorem screenA156000Block09856_09984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09856 screenA156000Boundary09984 screenA156000Rows09856_09984 :=
  screenA156000Block09856_09920.append screenA156000Block09920_09984

def screenA156000Rows09728_09984 : List CellEndpoint := screenA156000Rows09728_09856++screenA156000Rows09856_09984
theorem screenA156000Block09728_09984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09728 screenA156000Boundary09984 screenA156000Rows09728_09984 :=
  screenA156000Block09728_09856.append screenA156000Block09856_09984

def screenA156000Rows09984_10048 : List CellEndpoint := screenA156000Rows09984_10016++screenA156000Rows10016_10048
theorem screenA156000Block09984_10048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09984 screenA156000Boundary10048 screenA156000Rows09984_10048 :=
  screenA156000Block09984_10016.append screenA156000Block10016_10048

def screenA156000Rows10048_10112 : List CellEndpoint := screenA156000Rows10048_10080++screenA156000Rows10080_10112
theorem screenA156000Block10048_10112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10048 screenA156000Boundary10112 screenA156000Rows10048_10112 :=
  screenA156000Block10048_10080.append screenA156000Block10080_10112

def screenA156000Rows09984_10112 : List CellEndpoint := screenA156000Rows09984_10048++screenA156000Rows10048_10112
theorem screenA156000Block09984_10112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09984 screenA156000Boundary10112 screenA156000Rows09984_10112 :=
  screenA156000Block09984_10048.append screenA156000Block10048_10112

def screenA156000Rows10112_10176 : List CellEndpoint := screenA156000Rows10112_10144++screenA156000Rows10144_10176
theorem screenA156000Block10112_10176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10112 screenA156000Boundary10176 screenA156000Rows10112_10176 :=
  screenA156000Block10112_10144.append screenA156000Block10144_10176

def screenA156000Rows10176_10240 : List CellEndpoint := screenA156000Rows10176_10208++screenA156000Rows10208_10240
theorem screenA156000Block10176_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10176 screenA156000Boundary10240 screenA156000Rows10176_10240 :=
  screenA156000Block10176_10208.append screenA156000Block10208_10240

def screenA156000Rows10112_10240 : List CellEndpoint := screenA156000Rows10112_10176++screenA156000Rows10176_10240
theorem screenA156000Block10112_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10112 screenA156000Boundary10240 screenA156000Rows10112_10240 :=
  screenA156000Block10112_10176.append screenA156000Block10176_10240

def screenA156000Rows09984_10240 : List CellEndpoint := screenA156000Rows09984_10112++screenA156000Rows10112_10240
theorem screenA156000Block09984_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09984 screenA156000Boundary10240 screenA156000Rows09984_10240 :=
  screenA156000Block09984_10112.append screenA156000Block10112_10240

def screenA156000Rows09728_10240 : List CellEndpoint := screenA156000Rows09728_09984++screenA156000Rows09984_10240
theorem screenA156000Block09728_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09728 screenA156000Boundary10240 screenA156000Rows09728_10240 :=
  screenA156000Block09728_09984.append screenA156000Block09984_10240

end V8.RealModel.ScreenGrid
