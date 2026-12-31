import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows14848_14880 : List CellEndpoint := [
  ⟨3047541,3376279⟩,
  ⟨3047498,3376242⟩,
  ⟨3047455,3376205⟩,
  ⟨3047412,3376168⟩,
  ⟨3047369,3376131⟩,
  ⟨3047325,3376094⟩,
  ⟨3047282,3376057⟩,
  ⟨3047239,3376020⟩,
  ⟨3047196,3375983⟩,
  ⟨3047153,3375946⟩,
  ⟨3047110,3375909⟩,
  ⟨3047067,3375872⟩,
  ⟨3047024,3375835⟩,
  ⟨3046981,3375798⟩,
  ⟨3046938,3375761⟩,
  ⟨3046895,3375724⟩,
  ⟨3046852,3375687⟩,
  ⟨3046809,3375650⟩,
  ⟨3046766,3375613⟩,
  ⟨3046723,3375576⟩,
  ⟨3046680,3375539⟩,
  ⟨3046637,3375502⟩,
  ⟨3046594,3375465⟩,
  ⟨3046551,3375428⟩,
  ⟨3046508,3375391⟩,
  ⟨3046465,3375354⟩,
  ⟨3046422,3375316⟩,
  ⟨3046379,3375279⟩,
  ⟨3046336,3375243⟩,
  ⟨3046292,3375206⟩,
  ⟨3046249,3375169⟩,
  ⟨3046206,3375132⟩
]

theorem screenA109300Block14848_14880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14848 screenA109300Boundary14880 screenA109300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14848 screenA109300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14880_14912 : List CellEndpoint := [
  ⟨3046163,3375095⟩,
  ⟨3046120,3375058⟩,
  ⟨3046077,3375021⟩,
  ⟨3046034,3374984⟩,
  ⟨3045991,3374947⟩,
  ⟨3045948,3374910⟩,
  ⟨3045905,3374873⟩,
  ⟨3045862,3374836⟩,
  ⟨3045819,3374799⟩,
  ⟨3045776,3374762⟩,
  ⟨3045733,3374725⟩,
  ⟨3045690,3374688⟩,
  ⟨3045647,3374651⟩,
  ⟨3045604,3374614⟩,
  ⟨3045561,3374577⟩,
  ⟨3045518,3374540⟩,
  ⟨3045476,3374503⟩,
  ⟨3045433,3374466⟩,
  ⟨3045390,3374429⟩,
  ⟨3045347,3374392⟩,
  ⟨3045304,3374355⟩,
  ⟨3045261,3374318⟩,
  ⟨3045218,3374281⟩,
  ⟨3045175,3374244⟩,
  ⟨3045132,3374207⟩,
  ⟨3045089,3374170⟩,
  ⟨3045046,3374134⟩,
  ⟨3045003,3374097⟩,
  ⟨3044960,3374060⟩,
  ⟨3044917,3374023⟩,
  ⟨3044874,3373986⟩,
  ⟨3044831,3373949⟩
]

theorem screenA109300Block14880_14912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14880 screenA109300Boundary14912 screenA109300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14880 screenA109300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14912_14944 : List CellEndpoint := [
  ⟨3044788,3373912⟩,
  ⟨3044745,3373875⟩,
  ⟨3044702,3373838⟩,
  ⟨3044659,3373801⟩,
  ⟨3044616,3373764⟩,
  ⟨3044573,3373727⟩,
  ⟨3044530,3373690⟩,
  ⟨3044487,3373654⟩,
  ⟨3044444,3373617⟩,
  ⟨3044402,3373580⟩,
  ⟨3044359,3373543⟩,
  ⟨3044316,3373506⟩,
  ⟨3044273,3373469⟩,
  ⟨3044230,3373432⟩,
  ⟨3044187,3373395⟩,
  ⟨3044144,3373358⟩,
  ⟨3044101,3373322⟩,
  ⟨3044058,3373285⟩,
  ⟨3044015,3373248⟩,
  ⟨3043972,3373211⟩,
  ⟨3043929,3373174⟩,
  ⟨3043886,3373137⟩,
  ⟨3043844,3373100⟩,
  ⟨3043801,3373063⟩,
  ⟨3043758,3373027⟩,
  ⟨3043715,3372990⟩,
  ⟨3043672,3372953⟩,
  ⟨3043629,3372916⟩,
  ⟨3043586,3372879⟩,
  ⟨3043543,3372842⟩,
  ⟨3043500,3372805⟩,
  ⟨3043457,3372768⟩
]

theorem screenA109300Block14912_14944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14912 screenA109300Boundary14944 screenA109300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14912 screenA109300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14944_14976 : List CellEndpoint := [
  ⟨3043415,3372732⟩,
  ⟨3043372,3372695⟩,
  ⟨3043329,3372658⟩,
  ⟨3043286,3372621⟩,
  ⟨3043243,3372584⟩,
  ⟨3043200,3372547⟩,
  ⟨3043157,3372511⟩,
  ⟨3043114,3372474⟩,
  ⟨3043072,3372437⟩,
  ⟨3043029,3372400⟩,
  ⟨3042986,3372363⟩,
  ⟨3042943,3372326⟩,
  ⟨3042900,3372290⟩,
  ⟨3042857,3372253⟩,
  ⟨3042814,3372216⟩,
  ⟨3042772,3372179⟩,
  ⟨3042729,3372142⟩,
  ⟨3042686,3372105⟩,
  ⟨3042643,3372069⟩,
  ⟨3042600,3372032⟩,
  ⟨3042557,3371995⟩,
  ⟨3042514,3371958⟩,
  ⟨3042472,3371921⟩,
  ⟨3042429,3371885⟩,
  ⟨3042386,3371848⟩,
  ⟨3042343,3371811⟩,
  ⟨3042300,3371774⟩,
  ⟨3042257,3371737⟩,
  ⟨3042215,3371701⟩,
  ⟨3042172,3371664⟩,
  ⟨3042129,3371627⟩,
  ⟨3042086,3371590⟩
]

theorem screenA109300Block14944_14976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14944 screenA109300Boundary14976 screenA109300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14944 screenA109300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14976_15008 : List CellEndpoint := [
  ⟨3042043,3371553⟩,
  ⟨3042001,3371517⟩,
  ⟨3041958,3371480⟩,
  ⟨3041915,3371443⟩,
  ⟨3041872,3371406⟩,
  ⟨3041829,3371370⟩,
  ⟨3041786,3371333⟩,
  ⟨3041744,3371296⟩,
  ⟨3041701,3371259⟩,
  ⟨3041658,3371222⟩,
  ⟨3041615,3371186⟩,
  ⟨3041572,3371149⟩,
  ⟨3041530,3371112⟩,
  ⟨3041487,3371075⟩,
  ⟨3041444,3371039⟩,
  ⟨3041401,3371002⟩,
  ⟨3041359,3370965⟩,
  ⟨3041316,3370928⟩,
  ⟨3041273,3370892⟩,
  ⟨3041230,3370855⟩,
  ⟨3041187,3370818⟩,
  ⟨3041145,3370781⟩,
  ⟨3041102,3370745⟩,
  ⟨3041059,3370708⟩,
  ⟨3041016,3370671⟩,
  ⟨3040974,3370634⟩,
  ⟨3040931,3370598⟩,
  ⟨3040888,3370561⟩,
  ⟨3040845,3370524⟩,
  ⟨3040802,3370488⟩,
  ⟨3040760,3370451⟩,
  ⟨3040717,3370414⟩
]

theorem screenA109300Block14976_15008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14976 screenA109300Boundary15008 screenA109300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14976 screenA109300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15008_15040 : List CellEndpoint := [
  ⟨3040674,3370377⟩,
  ⟨3040631,3370341⟩,
  ⟨3040589,3370304⟩,
  ⟨3040546,3370267⟩,
  ⟨3040503,3370231⟩,
  ⟨3040460,3370194⟩,
  ⟨3040418,3370157⟩,
  ⟨3040375,3370120⟩,
  ⟨3040332,3370084⟩,
  ⟨3040289,3370047⟩,
  ⟨3040247,3370010⟩,
  ⟨3040204,3369974⟩,
  ⟨3040161,3369937⟩,
  ⟨3040119,3369900⟩,
  ⟨3040076,3369864⟩,
  ⟨3040033,3369827⟩,
  ⟨3039990,3369790⟩,
  ⟨3039948,3369753⟩,
  ⟨3039905,3369717⟩,
  ⟨3039862,3369680⟩,
  ⟨3039819,3369643⟩,
  ⟨3039777,3369607⟩,
  ⟨3039734,3369570⟩,
  ⟨3039691,3369533⟩,
  ⟨3039649,3369497⟩,
  ⟨3039606,3369460⟩,
  ⟨3039563,3369423⟩,
  ⟨3039520,3369387⟩,
  ⟨3039478,3369350⟩,
  ⟨3039435,3369313⟩,
  ⟨3039392,3369277⟩,
  ⟨3039350,3369240⟩
]

theorem screenA109300Block15008_15040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15008 screenA109300Boundary15040 screenA109300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15008 screenA109300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15040_15072 : List CellEndpoint := [
  ⟨3039307,3369203⟩,
  ⟨3039264,3369167⟩,
  ⟨3039222,3369130⟩,
  ⟨3039179,3369094⟩,
  ⟨3039136,3369057⟩,
  ⟨3039094,3369020⟩,
  ⟨3039051,3368984⟩,
  ⟨3039008,3368947⟩,
  ⟨3038966,3368910⟩,
  ⟨3038923,3368874⟩,
  ⟨3038880,3368837⟩,
  ⟨3038838,3368800⟩,
  ⟨3038795,3368764⟩,
  ⟨3038752,3368727⟩,
  ⟨3038710,3368691⟩,
  ⟨3038667,3368654⟩,
  ⟨3038624,3368617⟩,
  ⟨3038582,3368581⟩,
  ⟨3038539,3368544⟩,
  ⟨3038496,3368507⟩,
  ⟨3038454,3368471⟩,
  ⟨3038411,3368434⟩,
  ⟨3038368,3368398⟩,
  ⟨3038326,3368361⟩,
  ⟨3038283,3368324⟩,
  ⟨3038240,3368288⟩,
  ⟨3038198,3368251⟩,
  ⟨3038155,3368215⟩,
  ⟨3038112,3368178⟩,
  ⟨3038070,3368141⟩,
  ⟨3038027,3368105⟩,
  ⟨3037985,3368068⟩
]

theorem screenA109300Block15040_15072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15040 screenA109300Boundary15072 screenA109300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15040 screenA109300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15072_15104 : List CellEndpoint := [
  ⟨3037942,3368032⟩,
  ⟨3037899,3367995⟩,
  ⟨3037857,3367959⟩,
  ⟨3037814,3367922⟩,
  ⟨3037771,3367885⟩,
  ⟨3037729,3367849⟩,
  ⟨3037686,3367812⟩,
  ⟨3037644,3367776⟩,
  ⟨3037601,3367739⟩,
  ⟨3037558,3367703⟩,
  ⟨3037516,3367666⟩,
  ⟨3037473,3367629⟩,
  ⟨3037431,3367593⟩,
  ⟨3037388,3367556⟩,
  ⟨3037345,3367520⟩,
  ⟨3037303,3367483⟩,
  ⟨3037260,3367447⟩,
  ⟨3037218,3367410⟩,
  ⟨3037175,3367374⟩,
  ⟨3037132,3367337⟩,
  ⟨3037090,3367300⟩,
  ⟨3037047,3367264⟩,
  ⟨3037005,3367227⟩,
  ⟨3036962,3367191⟩,
  ⟨3036919,3367154⟩,
  ⟨3036877,3367118⟩,
  ⟨3036834,3367081⟩,
  ⟨3036792,3367045⟩,
  ⟨3036749,3367008⟩,
  ⟨3036707,3366972⟩,
  ⟨3036664,3366935⟩,
  ⟨3036621,3366899⟩
]

theorem screenA109300Block15072_15104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15072 screenA109300Boundary15104 screenA109300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15072 screenA109300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15104_15136 : List CellEndpoint := [
  ⟨3036579,3366862⟩,
  ⟨3036536,3366826⟩,
  ⟨3036494,3366789⟩,
  ⟨3036451,3366753⟩,
  ⟨3036409,3366716⟩,
  ⟨3036366,3366679⟩,
  ⟨3036323,3366643⟩,
  ⟨3036281,3366606⟩,
  ⟨3036238,3366570⟩,
  ⟨3036196,3366533⟩,
  ⟨3036153,3366497⟩,
  ⟨3036111,3366460⟩,
  ⟨3036068,3366424⟩,
  ⟨3036026,3366388⟩,
  ⟨3035983,3366351⟩,
  ⟨3035941,3366315⟩,
  ⟨3035898,3366278⟩,
  ⟨3035855,3366242⟩,
  ⟨3035813,3366205⟩,
  ⟨3035770,3366169⟩,
  ⟨3035728,3366132⟩,
  ⟨3035685,3366096⟩,
  ⟨3035643,3366059⟩,
  ⟨3035600,3366023⟩,
  ⟨3035558,3365986⟩,
  ⟨3035515,3365950⟩,
  ⟨3035473,3365913⟩,
  ⟨3035430,3365877⟩,
  ⟨3035388,3365840⟩,
  ⟨3035345,3365804⟩,
  ⟨3035303,3365767⟩,
  ⟨3035260,3365731⟩
]

theorem screenA109300Block15104_15136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15104 screenA109300Boundary15136 screenA109300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15104 screenA109300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15136_15168 : List CellEndpoint := [
  ⟨3035218,3365695⟩,
  ⟨3035175,3365658⟩,
  ⟨3035133,3365622⟩,
  ⟨3035090,3365585⟩,
  ⟨3035048,3365549⟩,
  ⟨3035005,3365512⟩,
  ⟨3034963,3365476⟩,
  ⟨3034920,3365439⟩,
  ⟨3034878,3365403⟩,
  ⟨3034835,3365367⟩,
  ⟨3034793,3365330⟩,
  ⟨3034750,3365294⟩,
  ⟨3034708,3365257⟩,
  ⟨3034665,3365221⟩,
  ⟨3034623,3365184⟩,
  ⟨3034580,3365148⟩,
  ⟨3034538,3365112⟩,
  ⟨3034495,3365075⟩,
  ⟨3034453,3365039⟩,
  ⟨3034410,3365002⟩,
  ⟨3034368,3364966⟩,
  ⟨3034326,3364930⟩,
  ⟨3034283,3364893⟩,
  ⟨3034241,3364857⟩,
  ⟨3034198,3364820⟩,
  ⟨3034156,3364784⟩,
  ⟨3034113,3364748⟩,
  ⟨3034071,3364711⟩,
  ⟨3034028,3364675⟩,
  ⟨3033986,3364638⟩,
  ⟨3033943,3364602⟩,
  ⟨3033901,3364566⟩
]

theorem screenA109300Block15136_15168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15136 screenA109300Boundary15168 screenA109300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15136 screenA109300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15168_15200 : List CellEndpoint := [
  ⟨3033859,3364529⟩,
  ⟨3033816,3364493⟩,
  ⟨3033774,3364456⟩,
  ⟨3033731,3364420⟩,
  ⟨3033689,3364384⟩,
  ⟨3033646,3364347⟩,
  ⟨3033604,3364311⟩,
  ⟨3033562,3364275⟩,
  ⟨3033519,3364238⟩,
  ⟨3033477,3364202⟩,
  ⟨3033434,3364165⟩,
  ⟨3033392,3364129⟩,
  ⟨3033349,3364093⟩,
  ⟨3033307,3364056⟩,
  ⟨3033265,3364020⟩,
  ⟨3033222,3363984⟩,
  ⟨3033180,3363947⟩,
  ⟨3033137,3363911⟩,
  ⟨3033095,3363875⟩,
  ⟨3033053,3363838⟩,
  ⟨3033010,3363802⟩,
  ⟨3032968,3363766⟩,
  ⟨3032925,3363729⟩,
  ⟨3032883,3363693⟩,
  ⟨3032841,3363656⟩,
  ⟨3032798,3363620⟩,
  ⟨3032756,3363584⟩,
  ⟨3032713,3363547⟩,
  ⟨3032671,3363511⟩,
  ⟨3032629,3363475⟩,
  ⟨3032586,3363439⟩,
  ⟨3032544,3363402⟩
]

theorem screenA109300Block15168_15200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15168 screenA109300Boundary15200 screenA109300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15168 screenA109300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15200_15232 : List CellEndpoint := [
  ⟨3032502,3363366⟩,
  ⟨3032459,3363330⟩,
  ⟨3032417,3363293⟩,
  ⟨3032374,3363257⟩,
  ⟨3032332,3363221⟩,
  ⟨3032290,3363184⟩,
  ⟨3032247,3363148⟩,
  ⟨3032205,3363112⟩,
  ⟨3032163,3363075⟩,
  ⟨3032120,3363039⟩,
  ⟨3032078,3363003⟩,
  ⟨3032036,3362966⟩,
  ⟨3031993,3362930⟩,
  ⟨3031951,3362894⟩,
  ⟨3031909,3362858⟩,
  ⟨3031866,3362821⟩,
  ⟨3031824,3362785⟩,
  ⟨3031782,3362749⟩,
  ⟨3031739,3362712⟩,
  ⟨3031697,3362676⟩,
  ⟨3031655,3362640⟩,
  ⟨3031612,3362604⟩,
  ⟨3031570,3362567⟩,
  ⟨3031528,3362531⟩,
  ⟨3031485,3362495⟩,
  ⟨3031443,3362458⟩,
  ⟨3031401,3362422⟩,
  ⟨3031358,3362386⟩,
  ⟨3031316,3362350⟩,
  ⟨3031274,3362313⟩,
  ⟨3031231,3362277⟩,
  ⟨3031189,3362241⟩
]

theorem screenA109300Block15200_15232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15200 screenA109300Boundary15232 screenA109300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15200 screenA109300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15232_15264 : List CellEndpoint := [
  ⟨3031147,3362205⟩,
  ⟨3031104,3362168⟩,
  ⟨3031062,3362132⟩,
  ⟨3031020,3362096⟩,
  ⟨3030977,3362060⟩,
  ⟨3030935,3362023⟩,
  ⟨3030893,3361987⟩,
  ⟨3030850,3361951⟩,
  ⟨3030808,3361915⟩,
  ⟨3030766,3361878⟩,
  ⟨3030724,3361842⟩,
  ⟨3030681,3361806⟩,
  ⟨3030639,3361770⟩,
  ⟨3030597,3361734⟩,
  ⟨3030554,3361697⟩,
  ⟨3030512,3361661⟩,
  ⟨3030470,3361625⟩,
  ⟨3030428,3361589⟩,
  ⟨3030385,3361552⟩,
  ⟨3030343,3361516⟩,
  ⟨3030301,3361480⟩,
  ⟨3030258,3361444⟩,
  ⟨3030216,3361408⟩,
  ⟨3030174,3361371⟩,
  ⟨3030132,3361335⟩,
  ⟨3030089,3361299⟩,
  ⟨3030047,3361263⟩,
  ⟨3030005,3361227⟩,
  ⟨3029962,3361190⟩,
  ⟨3029920,3361154⟩,
  ⟨3029878,3361118⟩,
  ⟨3029836,3361082⟩
]

theorem screenA109300Block15232_15264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15232 screenA109300Boundary15264 screenA109300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15232 screenA109300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15264_15296 : List CellEndpoint := [
  ⟨3029793,3361046⟩,
  ⟨3029751,3361009⟩,
  ⟨3029709,3360973⟩,
  ⟨3029667,3360937⟩,
  ⟨3029624,3360901⟩,
  ⟨3029582,3360865⟩,
  ⟨3029540,3360828⟩,
  ⟨3029498,3360792⟩,
  ⟨3029455,3360756⟩,
  ⟨3029413,3360720⟩,
  ⟨3029371,3360684⟩,
  ⟨3029329,3360648⟩,
  ⟨3029286,3360611⟩,
  ⟨3029244,3360575⟩,
  ⟨3029202,3360539⟩,
  ⟨3029160,3360503⟩,
  ⟨3029118,3360467⟩,
  ⟨3029075,3360431⟩,
  ⟨3029033,3360394⟩,
  ⟨3028991,3360358⟩,
  ⟨3028949,3360322⟩,
  ⟨3028906,3360286⟩,
  ⟨3028864,3360250⟩,
  ⟨3028822,3360214⟩,
  ⟨3028780,3360178⟩,
  ⟨3028738,3360141⟩,
  ⟨3028695,3360105⟩,
  ⟨3028653,3360069⟩,
  ⟨3028611,3360033⟩,
  ⟨3028569,3359997⟩,
  ⟨3028527,3359961⟩,
  ⟨3028484,3359925⟩
]

theorem screenA109300Block15264_15296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15264 screenA109300Boundary15296 screenA109300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15264 screenA109300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15296_15328 : List CellEndpoint := [
  ⟨3028442,3359889⟩,
  ⟨3028400,3359852⟩,
  ⟨3028358,3359816⟩,
  ⟨3028316,3359780⟩,
  ⟨3028274,3359744⟩,
  ⟨3028231,3359708⟩,
  ⟨3028189,3359672⟩,
  ⟨3028147,3359636⟩,
  ⟨3028105,3359600⟩,
  ⟨3028063,3359563⟩,
  ⟨3028020,3359527⟩,
  ⟨3027978,3359491⟩,
  ⟨3027936,3359455⟩,
  ⟨3027894,3359419⟩,
  ⟨3027852,3359383⟩,
  ⟨3027810,3359347⟩,
  ⟨3027767,3359311⟩,
  ⟨3027725,3359275⟩,
  ⟨3027683,3359239⟩,
  ⟨3027641,3359203⟩,
  ⟨3027599,3359166⟩,
  ⟨3027557,3359130⟩,
  ⟨3027515,3359094⟩,
  ⟨3027472,3359058⟩,
  ⟨3027430,3359022⟩,
  ⟨3027388,3358986⟩,
  ⟨3027346,3358950⟩,
  ⟨3027304,3358914⟩,
  ⟨3027262,3358878⟩,
  ⟨3027220,3358842⟩,
  ⟨3027177,3358806⟩,
  ⟨3027135,3358770⟩
]

theorem screenA109300Block15296_15328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15296 screenA109300Boundary15328 screenA109300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15296 screenA109300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15328_15360 : List CellEndpoint := [
  ⟨3027093,3358734⟩,
  ⟨3027051,3358698⟩,
  ⟨3027009,3358661⟩,
  ⟨3026967,3358625⟩,
  ⟨3026925,3358589⟩,
  ⟨3026883,3358553⟩,
  ⟨3026840,3358517⟩,
  ⟨3026798,3358481⟩,
  ⟨3026756,3358445⟩,
  ⟨3026714,3358409⟩,
  ⟨3026672,3358373⟩,
  ⟨3026630,3358337⟩,
  ⟨3026588,3358301⟩,
  ⟨3026546,3358265⟩,
  ⟨3026504,3358229⟩,
  ⟨3026461,3358193⟩,
  ⟨3026419,3358157⟩,
  ⟨3026377,3358121⟩,
  ⟨3026335,3358085⟩,
  ⟨3026293,3358049⟩,
  ⟨3026251,3358013⟩,
  ⟨3026209,3357977⟩,
  ⟨3026167,3357941⟩,
  ⟨3026125,3357905⟩,
  ⟨3026083,3357869⟩,
  ⟨3026041,3357833⟩,
  ⟨3025999,3357797⟩,
  ⟨3025956,3357761⟩,
  ⟨3025914,3357725⟩,
  ⟨3025872,3357689⟩,
  ⟨3025830,3357653⟩,
  ⟨3025788,3357617⟩
]

theorem screenA109300Block15328_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15328 screenA109300Boundary15360 screenA109300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15328 screenA109300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14848_14912 : List CellEndpoint := screenA109300Rows14848_14880++screenA109300Rows14880_14912
theorem screenA109300Block14848_14912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14848 screenA109300Boundary14912 screenA109300Rows14848_14912 :=
  screenA109300Block14848_14880.append screenA109300Block14880_14912

def screenA109300Rows14912_14976 : List CellEndpoint := screenA109300Rows14912_14944++screenA109300Rows14944_14976
theorem screenA109300Block14912_14976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14912 screenA109300Boundary14976 screenA109300Rows14912_14976 :=
  screenA109300Block14912_14944.append screenA109300Block14944_14976

def screenA109300Rows14848_14976 : List CellEndpoint := screenA109300Rows14848_14912++screenA109300Rows14912_14976
theorem screenA109300Block14848_14976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14848 screenA109300Boundary14976 screenA109300Rows14848_14976 :=
  screenA109300Block14848_14912.append screenA109300Block14912_14976

def screenA109300Rows14976_15040 : List CellEndpoint := screenA109300Rows14976_15008++screenA109300Rows15008_15040
theorem screenA109300Block14976_15040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14976 screenA109300Boundary15040 screenA109300Rows14976_15040 :=
  screenA109300Block14976_15008.append screenA109300Block15008_15040

def screenA109300Rows15040_15104 : List CellEndpoint := screenA109300Rows15040_15072++screenA109300Rows15072_15104
theorem screenA109300Block15040_15104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15040 screenA109300Boundary15104 screenA109300Rows15040_15104 :=
  screenA109300Block15040_15072.append screenA109300Block15072_15104

def screenA109300Rows14976_15104 : List CellEndpoint := screenA109300Rows14976_15040++screenA109300Rows15040_15104
theorem screenA109300Block14976_15104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14976 screenA109300Boundary15104 screenA109300Rows14976_15104 :=
  screenA109300Block14976_15040.append screenA109300Block15040_15104

def screenA109300Rows14848_15104 : List CellEndpoint := screenA109300Rows14848_14976++screenA109300Rows14976_15104
theorem screenA109300Block14848_15104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14848 screenA109300Boundary15104 screenA109300Rows14848_15104 :=
  screenA109300Block14848_14976.append screenA109300Block14976_15104

def screenA109300Rows15104_15168 : List CellEndpoint := screenA109300Rows15104_15136++screenA109300Rows15136_15168
theorem screenA109300Block15104_15168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15104 screenA109300Boundary15168 screenA109300Rows15104_15168 :=
  screenA109300Block15104_15136.append screenA109300Block15136_15168

def screenA109300Rows15168_15232 : List CellEndpoint := screenA109300Rows15168_15200++screenA109300Rows15200_15232
theorem screenA109300Block15168_15232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15168 screenA109300Boundary15232 screenA109300Rows15168_15232 :=
  screenA109300Block15168_15200.append screenA109300Block15200_15232

def screenA109300Rows15104_15232 : List CellEndpoint := screenA109300Rows15104_15168++screenA109300Rows15168_15232
theorem screenA109300Block15104_15232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15104 screenA109300Boundary15232 screenA109300Rows15104_15232 :=
  screenA109300Block15104_15168.append screenA109300Block15168_15232

def screenA109300Rows15232_15296 : List CellEndpoint := screenA109300Rows15232_15264++screenA109300Rows15264_15296
theorem screenA109300Block15232_15296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15232 screenA109300Boundary15296 screenA109300Rows15232_15296 :=
  screenA109300Block15232_15264.append screenA109300Block15264_15296

def screenA109300Rows15296_15360 : List CellEndpoint := screenA109300Rows15296_15328++screenA109300Rows15328_15360
theorem screenA109300Block15296_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15296 screenA109300Boundary15360 screenA109300Rows15296_15360 :=
  screenA109300Block15296_15328.append screenA109300Block15328_15360

def screenA109300Rows15232_15360 : List CellEndpoint := screenA109300Rows15232_15296++screenA109300Rows15296_15360
theorem screenA109300Block15232_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15232 screenA109300Boundary15360 screenA109300Rows15232_15360 :=
  screenA109300Block15232_15296.append screenA109300Block15296_15360

def screenA109300Rows15104_15360 : List CellEndpoint := screenA109300Rows15104_15232++screenA109300Rows15232_15360
theorem screenA109300Block15104_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15104 screenA109300Boundary15360 screenA109300Rows15104_15360 :=
  screenA109300Block15104_15232.append screenA109300Block15232_15360

def screenA109300Rows14848_15360 : List CellEndpoint := screenA109300Rows14848_15104++screenA109300Rows15104_15360
theorem screenA109300Block14848_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14848 screenA109300Boundary15360 screenA109300Rows14848_15360 :=
  screenA109300Block14848_15104.append screenA109300Block15104_15360

end V8.RealModel.ScreenGrid
