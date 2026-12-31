import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows14336_14368 : List CellEndpoint := [
  ⟨3153786,3471011⟩,
  ⟨3153743,3470974⟩,
  ⟨3153700,3470936⟩,
  ⟨3153658,3470899⟩,
  ⟨3153615,3470861⟩,
  ⟨3153572,3470824⟩,
  ⟨3153529,3470786⟩,
  ⟨3153486,3470749⟩,
  ⟨3153443,3470712⟩,
  ⟨3153400,3470674⟩,
  ⟨3153358,3470637⟩,
  ⟨3153315,3470599⟩,
  ⟨3153272,3470562⟩,
  ⟨3153229,3470524⟩,
  ⟨3153186,3470487⟩,
  ⟨3153143,3470449⟩,
  ⟨3153100,3470412⟩,
  ⟨3153058,3470375⟩,
  ⟨3153015,3470337⟩,
  ⟨3152972,3470300⟩,
  ⟨3152929,3470262⟩,
  ⟨3152886,3470225⟩,
  ⟨3152843,3470188⟩,
  ⟨3152801,3470150⟩,
  ⟨3152758,3470113⟩,
  ⟨3152715,3470075⟩,
  ⟨3152672,3470038⟩,
  ⟨3152629,3470001⟩,
  ⟨3152586,3469963⟩,
  ⟨3152544,3469926⟩,
  ⟨3152501,3469888⟩,
  ⟨3152458,3469851⟩
]

theorem screenA142000Block14336_14368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary14368 screenA142000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14336 screenA142000Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14368_14400 : List CellEndpoint := [
  ⟨3152415,3469814⟩,
  ⟨3152372,3469776⟩,
  ⟨3152330,3469739⟩,
  ⟨3152287,3469701⟩,
  ⟨3152244,3469664⟩,
  ⟨3152201,3469627⟩,
  ⟨3152158,3469589⟩,
  ⟨3152116,3469552⟩,
  ⟨3152073,3469515⟩,
  ⟨3152030,3469477⟩,
  ⟨3151987,3469440⟩,
  ⟨3151945,3469402⟩,
  ⟨3151902,3469365⟩,
  ⟨3151859,3469328⟩,
  ⟨3151816,3469290⟩,
  ⟨3151773,3469253⟩,
  ⟨3151731,3469216⟩,
  ⟨3151688,3469178⟩,
  ⟨3151645,3469141⟩,
  ⟨3151602,3469104⟩,
  ⟨3151560,3469066⟩,
  ⟨3151517,3469029⟩,
  ⟨3151474,3468992⟩,
  ⟨3151431,3468954⟩,
  ⟨3151389,3468917⟩,
  ⟨3151346,3468880⟩,
  ⟨3151303,3468842⟩,
  ⟨3151260,3468805⟩,
  ⟨3151218,3468768⟩,
  ⟨3151175,3468730⟩,
  ⟨3151132,3468693⟩,
  ⟨3151089,3468656⟩
]

theorem screenA142000Block14368_14400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14368 screenA142000Boundary14400 screenA142000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14368 screenA142000Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14400_14432 : List CellEndpoint := [
  ⟨3151047,3468618⟩,
  ⟨3151004,3468581⟩,
  ⟨3150961,3468544⟩,
  ⟨3150918,3468506⟩,
  ⟨3150876,3468469⟩,
  ⟨3150833,3468432⟩,
  ⟨3150790,3468394⟩,
  ⟨3150747,3468357⟩,
  ⟨3150705,3468320⟩,
  ⟨3150662,3468282⟩,
  ⟨3150619,3468245⟩,
  ⟨3150577,3468208⟩,
  ⟨3150534,3468171⟩,
  ⟨3150491,3468133⟩,
  ⟨3150448,3468096⟩,
  ⟨3150406,3468059⟩,
  ⟨3150363,3468021⟩,
  ⟨3150320,3467984⟩,
  ⟨3150278,3467947⟩,
  ⟨3150235,3467910⟩,
  ⟨3150192,3467872⟩,
  ⟨3150149,3467835⟩,
  ⟨3150107,3467798⟩,
  ⟨3150064,3467761⟩,
  ⟨3150021,3467723⟩,
  ⟨3149979,3467686⟩,
  ⟨3149936,3467649⟩,
  ⟨3149893,3467611⟩,
  ⟨3149851,3467574⟩,
  ⟨3149808,3467537⟩,
  ⟨3149765,3467500⟩,
  ⟨3149723,3467462⟩
]

theorem screenA142000Block14400_14432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14400 screenA142000Boundary14432 screenA142000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14400 screenA142000Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14432_14464 : List CellEndpoint := [
  ⟨3149680,3467425⟩,
  ⟨3149637,3467388⟩,
  ⟨3149595,3467351⟩,
  ⟨3149552,3467313⟩,
  ⟨3149509,3467276⟩,
  ⟨3149467,3467239⟩,
  ⟨3149424,3467202⟩,
  ⟨3149381,3467165⟩,
  ⟨3149339,3467127⟩,
  ⟨3149296,3467090⟩,
  ⟨3149253,3467053⟩,
  ⟨3149211,3467016⟩,
  ⟨3149168,3466978⟩,
  ⟨3149125,3466941⟩,
  ⟨3149083,3466904⟩,
  ⟨3149040,3466867⟩,
  ⟨3148997,3466830⟩,
  ⟨3148955,3466792⟩,
  ⟨3148912,3466755⟩,
  ⟨3148870,3466718⟩,
  ⟨3148827,3466681⟩,
  ⟨3148784,3466644⟩,
  ⟨3148742,3466606⟩,
  ⟨3148699,3466569⟩,
  ⟨3148656,3466532⟩,
  ⟨3148614,3466495⟩,
  ⟨3148571,3466458⟩,
  ⟨3148529,3466420⟩,
  ⟨3148486,3466383⟩,
  ⟨3148443,3466346⟩,
  ⟨3148401,3466309⟩,
  ⟨3148358,3466272⟩
]

theorem screenA142000Block14432_14464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14432 screenA142000Boundary14464 screenA142000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14432 screenA142000Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14464_14496 : List CellEndpoint := [
  ⟨3148316,3466234⟩,
  ⟨3148273,3466197⟩,
  ⟨3148230,3466160⟩,
  ⟨3148188,3466123⟩,
  ⟨3148145,3466086⟩,
  ⟨3148103,3466049⟩,
  ⟨3148060,3466011⟩,
  ⟨3148017,3465974⟩,
  ⟨3147975,3465937⟩,
  ⟨3147932,3465900⟩,
  ⟨3147890,3465863⟩,
  ⟨3147847,3465826⟩,
  ⟨3147804,3465789⟩,
  ⟨3147762,3465751⟩,
  ⟨3147719,3465714⟩,
  ⟨3147677,3465677⟩,
  ⟨3147634,3465640⟩,
  ⟨3147592,3465603⟩,
  ⟨3147549,3465566⟩,
  ⟨3147507,3465529⟩,
  ⟨3147464,3465491⟩,
  ⟨3147421,3465454⟩,
  ⟨3147379,3465417⟩,
  ⟨3147336,3465380⟩,
  ⟨3147294,3465343⟩,
  ⟨3147251,3465306⟩,
  ⟨3147209,3465269⟩,
  ⟨3147166,3465232⟩,
  ⟨3147124,3465194⟩,
  ⟨3147081,3465157⟩,
  ⟨3147039,3465120⟩,
  ⟨3146996,3465083⟩
]

theorem screenA142000Block14464_14496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14464 screenA142000Boundary14496 screenA142000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14464 screenA142000Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14496_14528 : List CellEndpoint := [
  ⟨3146953,3465046⟩,
  ⟨3146911,3465009⟩,
  ⟨3146868,3464972⟩,
  ⟨3146826,3464935⟩,
  ⟨3146783,3464898⟩,
  ⟨3146741,3464861⟩,
  ⟨3146698,3464823⟩,
  ⟨3146656,3464786⟩,
  ⟨3146613,3464749⟩,
  ⟨3146571,3464712⟩,
  ⟨3146528,3464675⟩,
  ⟨3146486,3464638⟩,
  ⟨3146443,3464601⟩,
  ⟨3146401,3464564⟩,
  ⟨3146358,3464527⟩,
  ⟨3146316,3464490⟩,
  ⟨3146273,3464453⟩,
  ⟨3146231,3464416⟩,
  ⟨3146188,3464379⟩,
  ⟨3146146,3464341⟩,
  ⟨3146103,3464304⟩,
  ⟨3146061,3464267⟩,
  ⟨3146018,3464230⟩,
  ⟨3145976,3464193⟩,
  ⟨3145933,3464156⟩,
  ⟨3145891,3464119⟩,
  ⟨3145848,3464082⟩,
  ⟨3145806,3464045⟩,
  ⟨3145763,3464008⟩,
  ⟨3145721,3463971⟩,
  ⟨3145679,3463934⟩,
  ⟨3145636,3463897⟩
]

theorem screenA142000Block14496_14528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14496 screenA142000Boundary14528 screenA142000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14496 screenA142000Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14528_14560 : List CellEndpoint := [
  ⟨3145594,3463860⟩,
  ⟨3145551,3463823⟩,
  ⟨3145509,3463786⟩,
  ⟨3145466,3463749⟩,
  ⟨3145424,3463712⟩,
  ⟨3145381,3463675⟩,
  ⟨3145339,3463638⟩,
  ⟨3145296,3463601⟩,
  ⟨3145254,3463564⟩,
  ⟨3145211,3463527⟩,
  ⟨3145169,3463490⟩,
  ⟨3145127,3463453⟩,
  ⟨3145084,3463416⟩,
  ⟨3145042,3463379⟩,
  ⟨3144999,3463342⟩,
  ⟨3144957,3463305⟩,
  ⟨3144914,3463268⟩,
  ⟨3144872,3463231⟩,
  ⟨3144830,3463194⟩,
  ⟨3144787,3463157⟩,
  ⟨3144745,3463120⟩,
  ⟨3144702,3463083⟩,
  ⟨3144660,3463046⟩,
  ⟨3144617,3463009⟩,
  ⟨3144575,3462972⟩,
  ⟨3144533,3462935⟩,
  ⟨3144490,3462898⟩,
  ⟨3144448,3462861⟩,
  ⟨3144405,3462824⟩,
  ⟨3144363,3462787⟩,
  ⟨3144321,3462750⟩,
  ⟨3144278,3462713⟩
]

theorem screenA142000Block14528_14560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14528 screenA142000Boundary14560 screenA142000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14528 screenA142000Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14560_14592 : List CellEndpoint := [
  ⟨3144236,3462676⟩,
  ⟨3144193,3462639⟩,
  ⟨3144151,3462602⟩,
  ⟨3144109,3462565⟩,
  ⟨3144066,3462528⟩,
  ⟨3144024,3462491⟩,
  ⟨3143981,3462454⟩,
  ⟨3143939,3462417⟩,
  ⟨3143897,3462380⟩,
  ⟨3143854,3462343⟩,
  ⟨3143812,3462306⟩,
  ⟨3143769,3462269⟩,
  ⟨3143727,3462232⟩,
  ⟨3143685,3462196⟩,
  ⟨3143642,3462159⟩,
  ⟨3143600,3462122⟩,
  ⟨3143558,3462085⟩,
  ⟨3143515,3462048⟩,
  ⟨3143473,3462011⟩,
  ⟨3143430,3461974⟩,
  ⟨3143388,3461937⟩,
  ⟨3143346,3461900⟩,
  ⟨3143303,3461863⟩,
  ⟨3143261,3461826⟩,
  ⟨3143219,3461789⟩,
  ⟨3143176,3461752⟩,
  ⟨3143134,3461716⟩,
  ⟨3143092,3461679⟩,
  ⟨3143049,3461642⟩,
  ⟨3143007,3461605⟩,
  ⟨3142965,3461568⟩,
  ⟨3142922,3461531⟩
]

theorem screenA142000Block14560_14592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14560 screenA142000Boundary14592 screenA142000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14560 screenA142000Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14592_14624 : List CellEndpoint := [
  ⟨3142880,3461494⟩,
  ⟨3142838,3461457⟩,
  ⟨3142795,3461420⟩,
  ⟨3142753,3461384⟩,
  ⟨3142711,3461347⟩,
  ⟨3142668,3461310⟩,
  ⟨3142626,3461273⟩,
  ⟨3142584,3461236⟩,
  ⟨3142541,3461199⟩,
  ⟨3142499,3461162⟩,
  ⟨3142457,3461125⟩,
  ⟨3142414,3461088⟩,
  ⟨3142372,3461052⟩,
  ⟨3142330,3461015⟩,
  ⟨3142288,3460978⟩,
  ⟨3142245,3460941⟩,
  ⟨3142203,3460904⟩,
  ⟨3142161,3460867⟩,
  ⟨3142118,3460830⟩,
  ⟨3142076,3460794⟩,
  ⟨3142034,3460757⟩,
  ⟨3141991,3460720⟩,
  ⟨3141949,3460683⟩,
  ⟨3141907,3460646⟩,
  ⟨3141865,3460609⟩,
  ⟨3141822,3460573⟩,
  ⟨3141780,3460536⟩,
  ⟨3141738,3460499⟩,
  ⟨3141696,3460462⟩,
  ⟨3141653,3460425⟩,
  ⟨3141611,3460388⟩,
  ⟨3141569,3460352⟩
]

theorem screenA142000Block14592_14624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14592 screenA142000Boundary14624 screenA142000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14592 screenA142000Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14624_14656 : List CellEndpoint := [
  ⟨3141526,3460315⟩,
  ⟨3141484,3460278⟩,
  ⟨3141442,3460241⟩,
  ⟨3141400,3460204⟩,
  ⟨3141357,3460167⟩,
  ⟨3141315,3460131⟩,
  ⟨3141273,3460094⟩,
  ⟨3141231,3460057⟩,
  ⟨3141188,3460020⟩,
  ⟨3141146,3459983⟩,
  ⟨3141104,3459947⟩,
  ⟨3141062,3459910⟩,
  ⟨3141019,3459873⟩,
  ⟨3140977,3459836⟩,
  ⟨3140935,3459799⟩,
  ⟨3140893,3459763⟩,
  ⟨3140851,3459726⟩,
  ⟨3140808,3459689⟩,
  ⟨3140766,3459652⟩,
  ⟨3140724,3459615⟩,
  ⟨3140682,3459579⟩,
  ⟨3140639,3459542⟩,
  ⟨3140597,3459505⟩,
  ⟨3140555,3459468⟩,
  ⟨3140513,3459432⟩,
  ⟨3140471,3459395⟩,
  ⟨3140428,3459358⟩,
  ⟨3140386,3459321⟩,
  ⟨3140344,3459285⟩,
  ⟨3140302,3459248⟩,
  ⟨3140260,3459211⟩,
  ⟨3140217,3459174⟩
]

theorem screenA142000Block14624_14656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14624 screenA142000Boundary14656 screenA142000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14624 screenA142000Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14656_14688 : List CellEndpoint := [
  ⟨3140175,3459137⟩,
  ⟨3140133,3459101⟩,
  ⟨3140091,3459064⟩,
  ⟨3140049,3459027⟩,
  ⟨3140006,3458990⟩,
  ⟨3139964,3458954⟩,
  ⟨3139922,3458917⟩,
  ⟨3139880,3458880⟩,
  ⟨3139838,3458844⟩,
  ⟨3139796,3458807⟩,
  ⟨3139753,3458770⟩,
  ⟨3139711,3458733⟩,
  ⟨3139669,3458697⟩,
  ⟨3139627,3458660⟩,
  ⟨3139585,3458623⟩,
  ⟨3139543,3458586⟩,
  ⟨3139500,3458550⟩,
  ⟨3139458,3458513⟩,
  ⟨3139416,3458476⟩,
  ⟨3139374,3458440⟩,
  ⟨3139332,3458403⟩,
  ⟨3139290,3458366⟩,
  ⟨3139247,3458329⟩,
  ⟨3139205,3458293⟩,
  ⟨3139163,3458256⟩,
  ⟨3139121,3458219⟩,
  ⟨3139079,3458183⟩,
  ⟨3139037,3458146⟩,
  ⟨3138995,3458109⟩,
  ⟨3138952,3458073⟩,
  ⟨3138910,3458036⟩,
  ⟨3138868,3457999⟩
]

theorem screenA142000Block14656_14688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14656 screenA142000Boundary14688 screenA142000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14656 screenA142000Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14688_14720 : List CellEndpoint := [
  ⟨3138826,3457962⟩,
  ⟨3138784,3457926⟩,
  ⟨3138742,3457889⟩,
  ⟨3138700,3457852⟩,
  ⟨3138658,3457816⟩,
  ⟨3138615,3457779⟩,
  ⟨3138573,3457742⟩,
  ⟨3138531,3457706⟩,
  ⟨3138489,3457669⟩,
  ⟨3138447,3457632⟩,
  ⟨3138405,3457596⟩,
  ⟨3138363,3457559⟩,
  ⟨3138321,3457522⟩,
  ⟨3138279,3457486⟩,
  ⟨3138236,3457449⟩,
  ⟨3138194,3457412⟩,
  ⟨3138152,3457376⟩,
  ⟨3138110,3457339⟩,
  ⟨3138068,3457302⟩,
  ⟨3138026,3457266⟩,
  ⟨3137984,3457229⟩,
  ⟨3137942,3457193⟩,
  ⟨3137900,3457156⟩,
  ⟨3137858,3457119⟩,
  ⟨3137816,3457083⟩,
  ⟨3137773,3457046⟩,
  ⟨3137731,3457009⟩,
  ⟨3137689,3456973⟩,
  ⟨3137647,3456936⟩,
  ⟨3137605,3456899⟩,
  ⟨3137563,3456863⟩,
  ⟨3137521,3456826⟩
]

theorem screenA142000Block14688_14720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14688 screenA142000Boundary14720 screenA142000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14688 screenA142000Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14720_14752 : List CellEndpoint := [
  ⟨3137479,3456790⟩,
  ⟨3137437,3456753⟩,
  ⟨3137395,3456716⟩,
  ⟨3137353,3456680⟩,
  ⟨3137311,3456643⟩,
  ⟨3137269,3456607⟩,
  ⟨3137227,3456570⟩,
  ⟨3137184,3456533⟩,
  ⟨3137142,3456497⟩,
  ⟨3137100,3456460⟩,
  ⟨3137058,3456424⟩,
  ⟨3137016,3456387⟩,
  ⟨3136974,3456350⟩,
  ⟨3136932,3456314⟩,
  ⟨3136890,3456277⟩,
  ⟨3136848,3456241⟩,
  ⟨3136806,3456204⟩,
  ⟨3136764,3456167⟩,
  ⟨3136722,3456131⟩,
  ⟨3136680,3456094⟩,
  ⟨3136638,3456058⟩,
  ⟨3136596,3456021⟩,
  ⟨3136554,3455985⟩,
  ⟨3136512,3455948⟩,
  ⟨3136470,3455911⟩,
  ⟨3136428,3455875⟩,
  ⟨3136386,3455838⟩,
  ⟨3136344,3455802⟩,
  ⟨3136302,3455765⟩,
  ⟨3136260,3455729⟩,
  ⟨3136218,3455692⟩,
  ⟨3136176,3455656⟩
]

theorem screenA142000Block14720_14752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14720 screenA142000Boundary14752 screenA142000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14720 screenA142000Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14752_14784 : List CellEndpoint := [
  ⟨3136134,3455619⟩,
  ⟨3136092,3455582⟩,
  ⟨3136050,3455546⟩,
  ⟨3136008,3455509⟩,
  ⟨3135966,3455473⟩,
  ⟨3135924,3455436⟩,
  ⟨3135882,3455400⟩,
  ⟨3135840,3455363⟩,
  ⟨3135798,3455327⟩,
  ⟨3135756,3455290⟩,
  ⟨3135714,3455254⟩,
  ⟨3135672,3455217⟩,
  ⟨3135630,3455181⟩,
  ⟨3135588,3455144⟩,
  ⟨3135546,3455108⟩,
  ⟨3135504,3455071⟩,
  ⟨3135462,3455035⟩,
  ⟨3135420,3454998⟩,
  ⟨3135378,3454962⟩,
  ⟨3135336,3454925⟩,
  ⟨3135294,3454889⟩,
  ⟨3135252,3454852⟩,
  ⟨3135210,3454816⟩,
  ⟨3135168,3454779⟩,
  ⟨3135126,3454743⟩,
  ⟨3135085,3454706⟩,
  ⟨3135043,3454670⟩,
  ⟨3135001,3454633⟩,
  ⟨3134959,3454597⟩,
  ⟨3134917,3454560⟩,
  ⟨3134875,3454524⟩,
  ⟨3134833,3454487⟩
]

theorem screenA142000Block14752_14784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14752 screenA142000Boundary14784 screenA142000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14752 screenA142000Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14784_14816 : List CellEndpoint := [
  ⟨3134791,3454451⟩,
  ⟨3134749,3454414⟩,
  ⟨3134707,3454378⟩,
  ⟨3134665,3454341⟩,
  ⟨3134623,3454305⟩,
  ⟨3134581,3454268⟩,
  ⟨3134539,3454232⟩,
  ⟨3134498,3454195⟩,
  ⟨3134456,3454159⟩,
  ⟨3134414,3454122⟩,
  ⟨3134372,3454086⟩,
  ⟨3134330,3454049⟩,
  ⟨3134288,3454013⟩,
  ⟨3134246,3453977⟩,
  ⟨3134204,3453940⟩,
  ⟨3134162,3453904⟩,
  ⟨3134120,3453867⟩,
  ⟨3134078,3453831⟩,
  ⟨3134037,3453794⟩,
  ⟨3133995,3453758⟩,
  ⟨3133953,3453721⟩,
  ⟨3133911,3453685⟩,
  ⟨3133869,3453649⟩,
  ⟨3133827,3453612⟩,
  ⟨3133785,3453576⟩,
  ⟨3133743,3453539⟩,
  ⟨3133701,3453503⟩,
  ⟨3133660,3453466⟩,
  ⟨3133618,3453430⟩,
  ⟨3133576,3453394⟩,
  ⟨3133534,3453357⟩,
  ⟨3133492,3453321⟩
]

theorem screenA142000Block14784_14816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14784 screenA142000Boundary14816 screenA142000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14784 screenA142000Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14816_14848 : List CellEndpoint := [
  ⟨3133450,3453284⟩,
  ⟨3133408,3453248⟩,
  ⟨3133367,3453212⟩,
  ⟨3133325,3453175⟩,
  ⟨3133283,3453139⟩,
  ⟨3133241,3453102⟩,
  ⟨3133199,3453066⟩,
  ⟨3133157,3453030⟩,
  ⟨3133115,3452993⟩,
  ⟨3133074,3452957⟩,
  ⟨3133032,3452920⟩,
  ⟨3132990,3452884⟩,
  ⟨3132948,3452848⟩,
  ⟨3132906,3452811⟩,
  ⟨3132864,3452775⟩,
  ⟨3132822,3452738⟩,
  ⟨3132781,3452702⟩,
  ⟨3132739,3452666⟩,
  ⟨3132697,3452629⟩,
  ⟨3132655,3452593⟩,
  ⟨3132613,3452557⟩,
  ⟨3132571,3452520⟩,
  ⟨3132530,3452484⟩,
  ⟨3132488,3452447⟩,
  ⟨3132446,3452411⟩,
  ⟨3132404,3452375⟩,
  ⟨3132362,3452338⟩,
  ⟨3132321,3452302⟩,
  ⟨3132279,3452266⟩,
  ⟨3132237,3452229⟩,
  ⟨3132195,3452193⟩,
  ⟨3132153,3452157⟩
]

theorem screenA142000Block14816_14848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14816 screenA142000Boundary14848 screenA142000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14816 screenA142000Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14336_14400 : List CellEndpoint := screenA142000Rows14336_14368++screenA142000Rows14368_14400
theorem screenA142000Block14336_14400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary14400 screenA142000Rows14336_14400 :=
  screenA142000Block14336_14368.append screenA142000Block14368_14400

def screenA142000Rows14400_14464 : List CellEndpoint := screenA142000Rows14400_14432++screenA142000Rows14432_14464
theorem screenA142000Block14400_14464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14400 screenA142000Boundary14464 screenA142000Rows14400_14464 :=
  screenA142000Block14400_14432.append screenA142000Block14432_14464

def screenA142000Rows14336_14464 : List CellEndpoint := screenA142000Rows14336_14400++screenA142000Rows14400_14464
theorem screenA142000Block14336_14464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary14464 screenA142000Rows14336_14464 :=
  screenA142000Block14336_14400.append screenA142000Block14400_14464

def screenA142000Rows14464_14528 : List CellEndpoint := screenA142000Rows14464_14496++screenA142000Rows14496_14528
theorem screenA142000Block14464_14528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14464 screenA142000Boundary14528 screenA142000Rows14464_14528 :=
  screenA142000Block14464_14496.append screenA142000Block14496_14528

def screenA142000Rows14528_14592 : List CellEndpoint := screenA142000Rows14528_14560++screenA142000Rows14560_14592
theorem screenA142000Block14528_14592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14528 screenA142000Boundary14592 screenA142000Rows14528_14592 :=
  screenA142000Block14528_14560.append screenA142000Block14560_14592

def screenA142000Rows14464_14592 : List CellEndpoint := screenA142000Rows14464_14528++screenA142000Rows14528_14592
theorem screenA142000Block14464_14592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14464 screenA142000Boundary14592 screenA142000Rows14464_14592 :=
  screenA142000Block14464_14528.append screenA142000Block14528_14592

def screenA142000Rows14336_14592 : List CellEndpoint := screenA142000Rows14336_14464++screenA142000Rows14464_14592
theorem screenA142000Block14336_14592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary14592 screenA142000Rows14336_14592 :=
  screenA142000Block14336_14464.append screenA142000Block14464_14592

def screenA142000Rows14592_14656 : List CellEndpoint := screenA142000Rows14592_14624++screenA142000Rows14624_14656
theorem screenA142000Block14592_14656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14592 screenA142000Boundary14656 screenA142000Rows14592_14656 :=
  screenA142000Block14592_14624.append screenA142000Block14624_14656

def screenA142000Rows14656_14720 : List CellEndpoint := screenA142000Rows14656_14688++screenA142000Rows14688_14720
theorem screenA142000Block14656_14720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14656 screenA142000Boundary14720 screenA142000Rows14656_14720 :=
  screenA142000Block14656_14688.append screenA142000Block14688_14720

def screenA142000Rows14592_14720 : List CellEndpoint := screenA142000Rows14592_14656++screenA142000Rows14656_14720
theorem screenA142000Block14592_14720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14592 screenA142000Boundary14720 screenA142000Rows14592_14720 :=
  screenA142000Block14592_14656.append screenA142000Block14656_14720

def screenA142000Rows14720_14784 : List CellEndpoint := screenA142000Rows14720_14752++screenA142000Rows14752_14784
theorem screenA142000Block14720_14784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14720 screenA142000Boundary14784 screenA142000Rows14720_14784 :=
  screenA142000Block14720_14752.append screenA142000Block14752_14784

def screenA142000Rows14784_14848 : List CellEndpoint := screenA142000Rows14784_14816++screenA142000Rows14816_14848
theorem screenA142000Block14784_14848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14784 screenA142000Boundary14848 screenA142000Rows14784_14848 :=
  screenA142000Block14784_14816.append screenA142000Block14816_14848

def screenA142000Rows14720_14848 : List CellEndpoint := screenA142000Rows14720_14784++screenA142000Rows14784_14848
theorem screenA142000Block14720_14848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14720 screenA142000Boundary14848 screenA142000Rows14720_14848 :=
  screenA142000Block14720_14784.append screenA142000Block14784_14848

def screenA142000Rows14592_14848 : List CellEndpoint := screenA142000Rows14592_14720++screenA142000Rows14720_14848
theorem screenA142000Block14592_14848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14592 screenA142000Boundary14848 screenA142000Rows14592_14848 :=
  screenA142000Block14592_14720.append screenA142000Block14720_14848

def screenA142000Rows14336_14848 : List CellEndpoint := screenA142000Rows14336_14592++screenA142000Rows14592_14848
theorem screenA142000Block14336_14848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary14848 screenA142000Rows14336_14848 :=
  screenA142000Block14336_14592.append screenA142000Block14592_14848

end V8.RealModel.ScreenGrid
