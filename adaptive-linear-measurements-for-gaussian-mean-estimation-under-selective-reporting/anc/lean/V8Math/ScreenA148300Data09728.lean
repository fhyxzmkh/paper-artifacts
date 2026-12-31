import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows09728_09760 : List CellEndpoint := [
  ⟨3395072,3687945⟩,
  ⟨3395014,3687893⟩,
  ⟨3394957,3687841⟩,
  ⟨3394899,3687788⟩,
  ⟨3394842,3687736⟩,
  ⟨3394784,3687684⟩,
  ⟨3394726,3687631⟩,
  ⟨3394669,3687579⟩,
  ⟨3394611,3687527⟩,
  ⟨3394554,3687475⟩,
  ⟨3394496,3687422⟩,
  ⟨3394439,3687370⟩,
  ⟨3394381,3687318⟩,
  ⟨3394324,3687265⟩,
  ⟨3394266,3687213⟩,
  ⟨3394209,3687161⟩,
  ⟨3394151,3687109⟩,
  ⟨3394094,3687056⟩,
  ⟨3394036,3687004⟩,
  ⟨3393979,3686952⟩,
  ⟨3393921,3686900⟩,
  ⟨3393864,3686848⟩,
  ⟨3393806,3686795⟩,
  ⟨3393749,3686743⟩,
  ⟨3393691,3686691⟩,
  ⟨3393634,3686639⟩,
  ⟨3393577,3686586⟩,
  ⟨3393519,3686534⟩,
  ⟨3393462,3686482⟩,
  ⟨3393404,3686430⟩,
  ⟨3393347,3686378⟩,
  ⟨3393289,3686325⟩
]

theorem screenA148300Block09728_09760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09728 screenA148300Boundary09760 screenA148300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9728 screenA148300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09760_09792 : List CellEndpoint := [
  ⟨3393232,3686273⟩,
  ⟨3393175,3686221⟩,
  ⟨3393117,3686169⟩,
  ⟨3393060,3686117⟩,
  ⟨3393002,3686065⟩,
  ⟨3392945,3686012⟩,
  ⟨3392887,3685960⟩,
  ⟨3392830,3685908⟩,
  ⟨3392773,3685856⟩,
  ⟨3392715,3685804⟩,
  ⟨3392658,3685752⟩,
  ⟨3392601,3685700⟩,
  ⟨3392543,3685648⟩,
  ⟨3392486,3685595⟩,
  ⟨3392428,3685543⟩,
  ⟨3392371,3685491⟩,
  ⟨3392314,3685439⟩,
  ⟨3392256,3685387⟩,
  ⟨3392199,3685335⟩,
  ⟨3392142,3685283⟩,
  ⟨3392084,3685231⟩,
  ⟨3392027,3685179⟩,
  ⟨3391970,3685127⟩,
  ⟨3391912,3685075⟩,
  ⟨3391855,3685022⟩,
  ⟨3391798,3684970⟩,
  ⟨3391740,3684918⟩,
  ⟨3391683,3684866⟩,
  ⟨3391626,3684814⟩,
  ⟨3391569,3684762⟩,
  ⟨3391511,3684710⟩,
  ⟨3391454,3684658⟩
]

theorem screenA148300Block09760_09792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09760 screenA148300Boundary09792 screenA148300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9760 screenA148300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09792_09824 : List CellEndpoint := [
  ⟨3391397,3684606⟩,
  ⟨3391339,3684554⟩,
  ⟨3391282,3684502⟩,
  ⟨3391225,3684450⟩,
  ⟨3391168,3684398⟩,
  ⟨3391110,3684346⟩,
  ⟨3391053,3684294⟩,
  ⟨3390996,3684242⟩,
  ⟨3390939,3684190⟩,
  ⟨3390881,3684138⟩,
  ⟨3390824,3684086⟩,
  ⟨3390767,3684034⟩,
  ⟨3390710,3683982⟩,
  ⟨3390653,3683930⟩,
  ⟨3390595,3683878⟩,
  ⟨3390538,3683826⟩,
  ⟨3390481,3683774⟩,
  ⟨3390424,3683722⟩,
  ⟨3390366,3683670⟩,
  ⟨3390309,3683618⟩,
  ⟨3390252,3683566⟩,
  ⟨3390195,3683515⟩,
  ⟨3390138,3683463⟩,
  ⟨3390080,3683411⟩,
  ⟨3390023,3683359⟩,
  ⟨3389966,3683307⟩,
  ⟨3389909,3683255⟩,
  ⟨3389852,3683203⟩,
  ⟨3389795,3683151⟩,
  ⟨3389738,3683099⟩,
  ⟨3389680,3683047⟩,
  ⟨3389623,3682995⟩
]

theorem screenA148300Block09792_09824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09792 screenA148300Boundary09824 screenA148300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9792 screenA148300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09824_09856 : List CellEndpoint := [
  ⟨3389566,3682944⟩,
  ⟨3389509,3682892⟩,
  ⟨3389452,3682840⟩,
  ⟨3389395,3682788⟩,
  ⟨3389338,3682736⟩,
  ⟨3389280,3682684⟩,
  ⟨3389223,3682632⟩,
  ⟨3389166,3682581⟩,
  ⟨3389109,3682529⟩,
  ⟨3389052,3682477⟩,
  ⟨3388995,3682425⟩,
  ⟨3388938,3682373⟩,
  ⟨3388881,3682321⟩,
  ⟨3388824,3682270⟩,
  ⟨3388767,3682218⟩,
  ⟨3388710,3682166⟩,
  ⟨3388653,3682114⟩,
  ⟨3388595,3682062⟩,
  ⟨3388538,3682011⟩,
  ⟨3388481,3681959⟩,
  ⟨3388424,3681907⟩,
  ⟨3388367,3681855⟩,
  ⟨3388310,3681803⟩,
  ⟨3388253,3681752⟩,
  ⟨3388196,3681700⟩,
  ⟨3388139,3681648⟩,
  ⟨3388082,3681596⟩,
  ⟨3388025,3681545⟩,
  ⟨3387968,3681493⟩,
  ⟨3387911,3681441⟩,
  ⟨3387854,3681389⟩,
  ⟨3387797,3681338⟩
]

theorem screenA148300Block09824_09856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09824 screenA148300Boundary09856 screenA148300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9824 screenA148300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09856_09888 : List CellEndpoint := [
  ⟨3387740,3681286⟩,
  ⟨3387683,3681234⟩,
  ⟨3387626,3681182⟩,
  ⟨3387569,3681131⟩,
  ⟨3387512,3681079⟩,
  ⟨3387455,3681027⟩,
  ⟨3387398,3680976⟩,
  ⟨3387341,3680924⟩,
  ⟨3387284,3680872⟩,
  ⟨3387228,3680821⟩,
  ⟨3387171,3680769⟩,
  ⟨3387114,3680717⟩,
  ⟨3387057,3680665⟩,
  ⟨3387000,3680614⟩,
  ⟨3386943,3680562⟩,
  ⟨3386886,3680510⟩,
  ⟨3386829,3680459⟩,
  ⟨3386772,3680407⟩,
  ⟨3386715,3680356⟩,
  ⟨3386658,3680304⟩,
  ⟨3386601,3680252⟩,
  ⟨3386544,3680201⟩,
  ⟨3386488,3680149⟩,
  ⟨3386431,3680097⟩,
  ⟨3386374,3680046⟩,
  ⟨3386317,3679994⟩,
  ⟨3386260,3679942⟩,
  ⟨3386203,3679891⟩,
  ⟨3386146,3679839⟩,
  ⟨3386090,3679788⟩,
  ⟨3386033,3679736⟩,
  ⟨3385976,3679684⟩
]

theorem screenA148300Block09856_09888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09856 screenA148300Boundary09888 screenA148300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9856 screenA148300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09888_09920 : List CellEndpoint := [
  ⟨3385919,3679633⟩,
  ⟨3385862,3679581⟩,
  ⟨3385805,3679530⟩,
  ⟨3385748,3679478⟩,
  ⟨3385692,3679427⟩,
  ⟨3385635,3679375⟩,
  ⟨3385578,3679323⟩,
  ⟨3385521,3679272⟩,
  ⟨3385464,3679220⟩,
  ⟨3385408,3679169⟩,
  ⟨3385351,3679117⟩,
  ⟨3385294,3679066⟩,
  ⟨3385237,3679014⟩,
  ⟨3385180,3678963⟩,
  ⟨3385124,3678911⟩,
  ⟨3385067,3678860⟩,
  ⟨3385010,3678808⟩,
  ⟨3384953,3678757⟩,
  ⟨3384897,3678705⟩,
  ⟨3384840,3678654⟩,
  ⟨3384783,3678602⟩,
  ⟨3384726,3678551⟩,
  ⟨3384670,3678499⟩,
  ⟨3384613,3678448⟩,
  ⟨3384556,3678396⟩,
  ⟨3384499,3678345⟩,
  ⟨3384443,3678293⟩,
  ⟨3384386,3678242⟩,
  ⟨3384329,3678190⟩,
  ⟨3384272,3678139⟩,
  ⟨3384216,3678087⟩,
  ⟨3384159,3678036⟩
]

theorem screenA148300Block09888_09920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09888 screenA148300Boundary09920 screenA148300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9888 screenA148300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09920_09952 : List CellEndpoint := [
  ⟨3384102,3677985⟩,
  ⟨3384046,3677933⟩,
  ⟨3383989,3677882⟩,
  ⟨3383932,3677830⟩,
  ⟨3383876,3677779⟩,
  ⟨3383819,3677727⟩,
  ⟨3383762,3677676⟩,
  ⟨3383706,3677625⟩,
  ⟨3383649,3677573⟩,
  ⟨3383592,3677522⟩,
  ⟨3383536,3677470⟩,
  ⟨3383479,3677419⟩,
  ⟨3383422,3677368⟩,
  ⟨3383366,3677316⟩,
  ⟨3383309,3677265⟩,
  ⟨3383252,3677214⟩,
  ⟨3383196,3677162⟩,
  ⟨3383139,3677111⟩,
  ⟨3383083,3677059⟩,
  ⟨3383026,3677008⟩,
  ⟨3382969,3676957⟩,
  ⟨3382913,3676905⟩,
  ⟨3382856,3676854⟩,
  ⟨3382800,3676803⟩,
  ⟨3382743,3676751⟩,
  ⟨3382686,3676700⟩,
  ⟨3382630,3676649⟩,
  ⟨3382573,3676597⟩,
  ⟨3382517,3676546⟩,
  ⟨3382460,3676495⟩,
  ⟨3382404,3676444⟩,
  ⟨3382347,3676392⟩
]

theorem screenA148300Block09920_09952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09920 screenA148300Boundary09952 screenA148300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9920 screenA148300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09952_09984 : List CellEndpoint := [
  ⟨3382290,3676341⟩,
  ⟨3382234,3676290⟩,
  ⟨3382177,3676238⟩,
  ⟨3382121,3676187⟩,
  ⟨3382064,3676136⟩,
  ⟨3382008,3676085⟩,
  ⟨3381951,3676033⟩,
  ⟨3381895,3675982⟩,
  ⟨3381838,3675931⟩,
  ⟨3381782,3675879⟩,
  ⟨3381725,3675828⟩,
  ⟨3381669,3675777⟩,
  ⟨3381612,3675726⟩,
  ⟨3381556,3675675⟩,
  ⟨3381499,3675623⟩,
  ⟨3381443,3675572⟩,
  ⟨3381386,3675521⟩,
  ⟨3381330,3675470⟩,
  ⟨3381273,3675418⟩,
  ⟨3381217,3675367⟩,
  ⟨3381160,3675316⟩,
  ⟨3381104,3675265⟩,
  ⟨3381047,3675214⟩,
  ⟨3380991,3675162⟩,
  ⟨3380934,3675111⟩,
  ⟨3380878,3675060⟩,
  ⟨3380821,3675009⟩,
  ⟨3380765,3674958⟩,
  ⟨3380709,3674907⟩,
  ⟨3380652,3674855⟩,
  ⟨3380596,3674804⟩,
  ⟨3380539,3674753⟩
]

theorem screenA148300Block09952_09984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09952 screenA148300Boundary09984 screenA148300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9952 screenA148300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09984_10016 : List CellEndpoint := [
  ⟨3380483,3674702⟩,
  ⟨3380426,3674651⟩,
  ⟨3380370,3674600⟩,
  ⟨3380314,3674548⟩,
  ⟨3380257,3674497⟩,
  ⟨3380201,3674446⟩,
  ⟨3380144,3674395⟩,
  ⟨3380088,3674344⟩,
  ⟨3380032,3674293⟩,
  ⟨3379975,3674242⟩,
  ⟨3379919,3674191⟩,
  ⟨3379862,3674140⟩,
  ⟨3379806,3674088⟩,
  ⟨3379750,3674037⟩,
  ⟨3379693,3673986⟩,
  ⟨3379637,3673935⟩,
  ⟨3379581,3673884⟩,
  ⟨3379524,3673833⟩,
  ⟨3379468,3673782⟩,
  ⟨3379412,3673731⟩,
  ⟨3379355,3673680⟩,
  ⟨3379299,3673629⟩,
  ⟨3379243,3673578⟩,
  ⟨3379186,3673527⟩,
  ⟨3379130,3673476⟩,
  ⟨3379074,3673425⟩,
  ⟨3379017,3673374⟩,
  ⟨3378961,3673323⟩,
  ⟨3378905,3673271⟩,
  ⟨3378849,3673220⟩,
  ⟨3378792,3673169⟩,
  ⟨3378736,3673118⟩
]

theorem screenA148300Block09984_10016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09984 screenA148300Boundary10016 screenA148300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9984 screenA148300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10016_10048 : List CellEndpoint := [
  ⟨3378680,3673067⟩,
  ⟨3378624,3673016⟩,
  ⟨3378567,3672965⟩,
  ⟨3378511,3672914⟩,
  ⟨3378455,3672863⟩,
  ⟨3378399,3672812⟩,
  ⟨3378342,3672761⟩,
  ⟨3378286,3672711⟩,
  ⟨3378230,3672660⟩,
  ⟨3378174,3672609⟩,
  ⟨3378117,3672558⟩,
  ⟨3378061,3672507⟩,
  ⟨3378005,3672456⟩,
  ⟨3377949,3672405⟩,
  ⟨3377892,3672354⟩,
  ⟨3377836,3672303⟩,
  ⟨3377780,3672252⟩,
  ⟨3377724,3672201⟩,
  ⟨3377668,3672150⟩,
  ⟨3377611,3672099⟩,
  ⟨3377555,3672048⟩,
  ⟨3377499,3671997⟩,
  ⟨3377443,3671946⟩,
  ⟨3377387,3671896⟩,
  ⟨3377331,3671845⟩,
  ⟨3377274,3671794⟩,
  ⟨3377218,3671743⟩,
  ⟨3377162,3671692⟩,
  ⟨3377106,3671641⟩,
  ⟨3377050,3671590⟩,
  ⟨3376994,3671539⟩,
  ⟨3376938,3671488⟩
]

theorem screenA148300Block10016_10048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10016 screenA148300Boundary10048 screenA148300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10016 screenA148300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10048_10080 : List CellEndpoint := [
  ⟨3376881,3671438⟩,
  ⟨3376825,3671387⟩,
  ⟨3376769,3671336⟩,
  ⟨3376713,3671285⟩,
  ⟨3376657,3671234⟩,
  ⟨3376601,3671183⟩,
  ⟨3376545,3671132⟩,
  ⟨3376489,3671082⟩,
  ⟨3376432,3671031⟩,
  ⟨3376376,3670980⟩,
  ⟨3376320,3670929⟩,
  ⟨3376264,3670878⟩,
  ⟨3376208,3670828⟩,
  ⟨3376152,3670777⟩,
  ⟨3376096,3670726⟩,
  ⟨3376040,3670675⟩,
  ⟨3375984,3670624⟩,
  ⟨3375928,3670574⟩,
  ⟨3375872,3670523⟩,
  ⟨3375816,3670472⟩,
  ⟨3375760,3670421⟩,
  ⟨3375704,3670370⟩,
  ⟨3375648,3670320⟩,
  ⟨3375592,3670269⟩,
  ⟨3375535,3670218⟩,
  ⟨3375479,3670167⟩,
  ⟨3375423,3670117⟩,
  ⟨3375367,3670066⟩,
  ⟨3375311,3670015⟩,
  ⟨3375255,3669964⟩,
  ⟨3375199,3669914⟩,
  ⟨3375143,3669863⟩
]

theorem screenA148300Block10048_10080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10048 screenA148300Boundary10080 screenA148300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10048 screenA148300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10080_10112 : List CellEndpoint := [
  ⟨3375087,3669812⟩,
  ⟨3375031,3669762⟩,
  ⟨3374975,3669711⟩,
  ⟨3374919,3669660⟩,
  ⟨3374863,3669609⟩,
  ⟨3374807,3669559⟩,
  ⟨3374751,3669508⟩,
  ⟨3374695,3669457⟩,
  ⟨3374639,3669407⟩,
  ⟨3374584,3669356⟩,
  ⟨3374528,3669305⟩,
  ⟨3374472,3669255⟩,
  ⟨3374416,3669204⟩,
  ⟨3374360,3669153⟩,
  ⟨3374304,3669103⟩,
  ⟨3374248,3669052⟩,
  ⟨3374192,3669001⟩,
  ⟨3374136,3668951⟩,
  ⟨3374080,3668900⟩,
  ⟨3374024,3668849⟩,
  ⟨3373968,3668799⟩,
  ⟨3373912,3668748⟩,
  ⟨3373856,3668697⟩,
  ⟨3373801,3668647⟩,
  ⟨3373745,3668596⟩,
  ⟨3373689,3668546⟩,
  ⟨3373633,3668495⟩,
  ⟨3373577,3668444⟩,
  ⟨3373521,3668394⟩,
  ⟨3373465,3668343⟩,
  ⟨3373409,3668293⟩,
  ⟨3373354,3668242⟩
]

theorem screenA148300Block10080_10112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10080 screenA148300Boundary10112 screenA148300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10080 screenA148300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10112_10144 : List CellEndpoint := [
  ⟨3373298,3668191⟩,
  ⟨3373242,3668141⟩,
  ⟨3373186,3668090⟩,
  ⟨3373130,3668040⟩,
  ⟨3373074,3667989⟩,
  ⟨3373018,3667939⟩,
  ⟨3372963,3667888⟩,
  ⟨3372907,3667837⟩,
  ⟨3372851,3667787⟩,
  ⟨3372795,3667736⟩,
  ⟨3372739,3667686⟩,
  ⟨3372684,3667635⟩,
  ⟨3372628,3667585⟩,
  ⟨3372572,3667534⟩,
  ⟨3372516,3667484⟩,
  ⟨3372460,3667433⟩,
  ⟨3372405,3667383⟩,
  ⟨3372349,3667332⟩,
  ⟨3372293,3667282⟩,
  ⟨3372237,3667231⟩,
  ⟨3372182,3667181⟩,
  ⟨3372126,3667130⟩,
  ⟨3372070,3667080⟩,
  ⟨3372014,3667029⟩,
  ⟨3371958,3666979⟩,
  ⟨3371903,3666928⟩,
  ⟨3371847,3666878⟩,
  ⟨3371791,3666827⟩,
  ⟨3371736,3666777⟩,
  ⟨3371680,3666726⟩,
  ⟨3371624,3666676⟩,
  ⟨3371568,3666626⟩
]

theorem screenA148300Block10112_10144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10112 screenA148300Boundary10144 screenA148300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10112 screenA148300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10144_10176 : List CellEndpoint := [
  ⟨3371513,3666575⟩,
  ⟨3371457,3666525⟩,
  ⟨3371401,3666474⟩,
  ⟨3371345,3666424⟩,
  ⟨3371290,3666373⟩,
  ⟨3371234,3666323⟩,
  ⟨3371178,3666273⟩,
  ⟨3371123,3666222⟩,
  ⟨3371067,3666172⟩,
  ⟨3371011,3666121⟩,
  ⟨3370956,3666071⟩,
  ⟨3370900,3666021⟩,
  ⟨3370844,3665970⟩,
  ⟨3370789,3665920⟩,
  ⟨3370733,3665869⟩,
  ⟨3370677,3665819⟩,
  ⟨3370622,3665769⟩,
  ⟨3370566,3665718⟩,
  ⟨3370510,3665668⟩,
  ⟨3370455,3665618⟩,
  ⟨3370399,3665567⟩,
  ⟨3370343,3665517⟩,
  ⟨3370288,3665466⟩,
  ⟨3370232,3665416⟩,
  ⟨3370177,3665366⟩,
  ⟨3370121,3665315⟩,
  ⟨3370065,3665265⟩,
  ⟨3370010,3665215⟩,
  ⟨3369954,3665164⟩,
  ⟨3369899,3665114⟩,
  ⟨3369843,3665064⟩,
  ⟨3369787,3665014⟩
]

theorem screenA148300Block10144_10176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10144 screenA148300Boundary10176 screenA148300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10144 screenA148300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10176_10208 : List CellEndpoint := [
  ⟨3369732,3664963⟩,
  ⟨3369676,3664913⟩,
  ⟨3369621,3664863⟩,
  ⟨3369565,3664812⟩,
  ⟨3369509,3664762⟩,
  ⟨3369454,3664712⟩,
  ⟨3369398,3664662⟩,
  ⟨3369343,3664611⟩,
  ⟨3369287,3664561⟩,
  ⟨3369232,3664511⟩,
  ⟨3369176,3664460⟩,
  ⟨3369121,3664410⟩,
  ⟨3369065,3664360⟩,
  ⟨3369010,3664310⟩,
  ⟨3368954,3664259⟩,
  ⟨3368898,3664209⟩,
  ⟨3368843,3664159⟩,
  ⟨3368787,3664109⟩,
  ⟨3368732,3664059⟩,
  ⟨3368676,3664008⟩,
  ⟨3368621,3663958⟩,
  ⟨3368565,3663908⟩,
  ⟨3368510,3663858⟩,
  ⟨3368454,3663807⟩,
  ⟨3368399,3663757⟩,
  ⟨3368343,3663707⟩,
  ⟨3368288,3663657⟩,
  ⟨3368233,3663607⟩,
  ⟨3368177,3663557⟩,
  ⟨3368122,3663506⟩,
  ⟨3368066,3663456⟩,
  ⟨3368011,3663406⟩
]

theorem screenA148300Block10176_10208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10176 screenA148300Boundary10208 screenA148300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10176 screenA148300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10208_10240 : List CellEndpoint := [
  ⟨3367955,3663356⟩,
  ⟨3367900,3663306⟩,
  ⟨3367844,3663255⟩,
  ⟨3367789,3663205⟩,
  ⟨3367734,3663155⟩,
  ⟨3367678,3663105⟩,
  ⟨3367623,3663055⟩,
  ⟨3367567,3663005⟩,
  ⟨3367512,3662955⟩,
  ⟨3367456,3662905⟩,
  ⟨3367401,3662854⟩,
  ⟨3367346,3662804⟩,
  ⟨3367290,3662754⟩,
  ⟨3367235,3662704⟩,
  ⟨3367179,3662654⟩,
  ⟨3367124,3662604⟩,
  ⟨3367069,3662554⟩,
  ⟨3367013,3662504⟩,
  ⟨3366958,3662454⟩,
  ⟨3366903,3662403⟩,
  ⟨3366847,3662353⟩,
  ⟨3366792,3662303⟩,
  ⟨3366737,3662253⟩,
  ⟨3366681,3662203⟩,
  ⟨3366626,3662153⟩,
  ⟨3366570,3662103⟩,
  ⟨3366515,3662053⟩,
  ⟨3366460,3662003⟩,
  ⟨3366405,3661953⟩,
  ⟨3366349,3661903⟩,
  ⟨3366294,3661853⟩,
  ⟨3366239,3661803⟩
]

theorem screenA148300Block10208_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10208 screenA148300Boundary10240 screenA148300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10208 screenA148300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09728_09792 : List CellEndpoint := screenA148300Rows09728_09760++screenA148300Rows09760_09792
theorem screenA148300Block09728_09792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09728 screenA148300Boundary09792 screenA148300Rows09728_09792 :=
  screenA148300Block09728_09760.append screenA148300Block09760_09792

def screenA148300Rows09792_09856 : List CellEndpoint := screenA148300Rows09792_09824++screenA148300Rows09824_09856
theorem screenA148300Block09792_09856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09792 screenA148300Boundary09856 screenA148300Rows09792_09856 :=
  screenA148300Block09792_09824.append screenA148300Block09824_09856

def screenA148300Rows09728_09856 : List CellEndpoint := screenA148300Rows09728_09792++screenA148300Rows09792_09856
theorem screenA148300Block09728_09856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09728 screenA148300Boundary09856 screenA148300Rows09728_09856 :=
  screenA148300Block09728_09792.append screenA148300Block09792_09856

def screenA148300Rows09856_09920 : List CellEndpoint := screenA148300Rows09856_09888++screenA148300Rows09888_09920
theorem screenA148300Block09856_09920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09856 screenA148300Boundary09920 screenA148300Rows09856_09920 :=
  screenA148300Block09856_09888.append screenA148300Block09888_09920

def screenA148300Rows09920_09984 : List CellEndpoint := screenA148300Rows09920_09952++screenA148300Rows09952_09984
theorem screenA148300Block09920_09984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09920 screenA148300Boundary09984 screenA148300Rows09920_09984 :=
  screenA148300Block09920_09952.append screenA148300Block09952_09984

def screenA148300Rows09856_09984 : List CellEndpoint := screenA148300Rows09856_09920++screenA148300Rows09920_09984
theorem screenA148300Block09856_09984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09856 screenA148300Boundary09984 screenA148300Rows09856_09984 :=
  screenA148300Block09856_09920.append screenA148300Block09920_09984

def screenA148300Rows09728_09984 : List CellEndpoint := screenA148300Rows09728_09856++screenA148300Rows09856_09984
theorem screenA148300Block09728_09984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09728 screenA148300Boundary09984 screenA148300Rows09728_09984 :=
  screenA148300Block09728_09856.append screenA148300Block09856_09984

def screenA148300Rows09984_10048 : List CellEndpoint := screenA148300Rows09984_10016++screenA148300Rows10016_10048
theorem screenA148300Block09984_10048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09984 screenA148300Boundary10048 screenA148300Rows09984_10048 :=
  screenA148300Block09984_10016.append screenA148300Block10016_10048

def screenA148300Rows10048_10112 : List CellEndpoint := screenA148300Rows10048_10080++screenA148300Rows10080_10112
theorem screenA148300Block10048_10112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10048 screenA148300Boundary10112 screenA148300Rows10048_10112 :=
  screenA148300Block10048_10080.append screenA148300Block10080_10112

def screenA148300Rows09984_10112 : List CellEndpoint := screenA148300Rows09984_10048++screenA148300Rows10048_10112
theorem screenA148300Block09984_10112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09984 screenA148300Boundary10112 screenA148300Rows09984_10112 :=
  screenA148300Block09984_10048.append screenA148300Block10048_10112

def screenA148300Rows10112_10176 : List CellEndpoint := screenA148300Rows10112_10144++screenA148300Rows10144_10176
theorem screenA148300Block10112_10176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10112 screenA148300Boundary10176 screenA148300Rows10112_10176 :=
  screenA148300Block10112_10144.append screenA148300Block10144_10176

def screenA148300Rows10176_10240 : List CellEndpoint := screenA148300Rows10176_10208++screenA148300Rows10208_10240
theorem screenA148300Block10176_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10176 screenA148300Boundary10240 screenA148300Rows10176_10240 :=
  screenA148300Block10176_10208.append screenA148300Block10208_10240

def screenA148300Rows10112_10240 : List CellEndpoint := screenA148300Rows10112_10176++screenA148300Rows10176_10240
theorem screenA148300Block10112_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10112 screenA148300Boundary10240 screenA148300Rows10112_10240 :=
  screenA148300Block10112_10176.append screenA148300Block10176_10240

def screenA148300Rows09984_10240 : List CellEndpoint := screenA148300Rows09984_10112++screenA148300Rows10112_10240
theorem screenA148300Block09984_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09984 screenA148300Boundary10240 screenA148300Rows09984_10240 :=
  screenA148300Block09984_10112.append screenA148300Block10112_10240

def screenA148300Rows09728_10240 : List CellEndpoint := screenA148300Rows09728_09984++screenA148300Rows09984_10240
theorem screenA148300Block09728_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09728 screenA148300Boundary10240 screenA148300Rows09728_10240 :=
  screenA148300Block09728_09984.append screenA148300Block09984_10240

end V8.RealModel.ScreenGrid
