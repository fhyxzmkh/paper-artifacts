import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows13824_13856 : List CellEndpoint := [
  ⟨3205688,3518796⟩,
  ⟨3205645,3518758⟩,
  ⟨3205601,3518719⟩,
  ⟨3205557,3518681⟩,
  ⟨3205513,3518642⟩,
  ⟨3205469,3518604⟩,
  ⟨3205426,3518566⟩,
  ⟨3205382,3518527⟩,
  ⟨3205338,3518489⟩,
  ⟨3205294,3518451⟩,
  ⟨3205250,3518412⟩,
  ⟨3205207,3518374⟩,
  ⟨3205163,3518336⟩,
  ⟨3205119,3518297⟩,
  ⟨3205075,3518259⟩,
  ⟨3205031,3518220⟩,
  ⟨3204988,3518182⟩,
  ⟨3204944,3518144⟩,
  ⟨3204900,3518105⟩,
  ⟨3204856,3518067⟩,
  ⟨3204813,3518029⟩,
  ⟨3204769,3517990⟩,
  ⟨3204725,3517952⟩,
  ⟨3204681,3517914⟩,
  ⟨3204638,3517875⟩,
  ⟨3204594,3517837⟩,
  ⟨3204550,3517799⟩,
  ⟨3204506,3517760⟩,
  ⟨3204463,3517722⟩,
  ⟨3204419,3517684⟩,
  ⟨3204375,3517646⟩,
  ⟨3204331,3517607⟩
]

theorem screenA156000Block13824_13856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13824 screenA156000Boundary13856 screenA156000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13824 screenA156000Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13856_13888 : List CellEndpoint := [
  ⟨3204288,3517569⟩,
  ⟨3204244,3517531⟩,
  ⟨3204200,3517492⟩,
  ⟨3204156,3517454⟩,
  ⟨3204113,3517416⟩,
  ⟨3204069,3517377⟩,
  ⟨3204025,3517339⟩,
  ⟨3203981,3517301⟩,
  ⟨3203938,3517263⟩,
  ⟨3203894,3517224⟩,
  ⟨3203850,3517186⟩,
  ⟨3203807,3517148⟩,
  ⟨3203763,3517109⟩,
  ⟨3203719,3517071⟩,
  ⟨3203675,3517033⟩,
  ⟨3203632,3516995⟩,
  ⟨3203588,3516956⟩,
  ⟨3203544,3516918⟩,
  ⟨3203501,3516880⟩,
  ⟨3203457,3516841⟩,
  ⟨3203413,3516803⟩,
  ⟨3203370,3516765⟩,
  ⟨3203326,3516727⟩,
  ⟨3203282,3516688⟩,
  ⟨3203239,3516650⟩,
  ⟨3203195,3516612⟩,
  ⟨3203151,3516574⟩,
  ⟨3203107,3516535⟩,
  ⟨3203064,3516497⟩,
  ⟨3203020,3516459⟩,
  ⟨3202976,3516421⟩,
  ⟨3202933,3516383⟩
]

theorem screenA156000Block13856_13888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13856 screenA156000Boundary13888 screenA156000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13856 screenA156000Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13888_13920 : List CellEndpoint := [
  ⟨3202889,3516344⟩,
  ⟨3202845,3516306⟩,
  ⟨3202802,3516268⟩,
  ⟨3202758,3516230⟩,
  ⟨3202714,3516191⟩,
  ⟨3202671,3516153⟩,
  ⟨3202627,3516115⟩,
  ⟨3202584,3516077⟩,
  ⟨3202540,3516039⟩,
  ⟨3202496,3516000⟩,
  ⟨3202453,3515962⟩,
  ⟨3202409,3515924⟩,
  ⟨3202365,3515886⟩,
  ⟨3202322,3515847⟩,
  ⟨3202278,3515809⟩,
  ⟨3202234,3515771⟩,
  ⟨3202191,3515733⟩,
  ⟨3202147,3515695⟩,
  ⟨3202104,3515657⟩,
  ⟨3202060,3515618⟩,
  ⟨3202016,3515580⟩,
  ⟨3201973,3515542⟩,
  ⟨3201929,3515504⟩,
  ⟨3201885,3515466⟩,
  ⟨3201842,3515427⟩,
  ⟨3201798,3515389⟩,
  ⟨3201755,3515351⟩,
  ⟨3201711,3515313⟩,
  ⟨3201667,3515275⟩,
  ⟨3201624,3515237⟩,
  ⟨3201580,3515198⟩,
  ⟨3201537,3515160⟩
]

theorem screenA156000Block13888_13920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13888 screenA156000Boundary13920 screenA156000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13888 screenA156000Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13920_13952 : List CellEndpoint := [
  ⟨3201493,3515122⟩,
  ⟨3201449,3515084⟩,
  ⟨3201406,3515046⟩,
  ⟨3201362,3515008⟩,
  ⟨3201319,3514970⟩,
  ⟨3201275,3514931⟩,
  ⟨3201232,3514893⟩,
  ⟨3201188,3514855⟩,
  ⟨3201144,3514817⟩,
  ⟨3201101,3514779⟩,
  ⟨3201057,3514741⟩,
  ⟨3201014,3514703⟩,
  ⟨3200970,3514664⟩,
  ⟨3200927,3514626⟩,
  ⟨3200883,3514588⟩,
  ⟨3200839,3514550⟩,
  ⟨3200796,3514512⟩,
  ⟨3200752,3514474⟩,
  ⟨3200709,3514436⟩,
  ⟨3200665,3514398⟩,
  ⟨3200622,3514359⟩,
  ⟨3200578,3514321⟩,
  ⟨3200535,3514283⟩,
  ⟨3200491,3514245⟩,
  ⟨3200448,3514207⟩,
  ⟨3200404,3514169⟩,
  ⟨3200360,3514131⟩,
  ⟨3200317,3514093⟩,
  ⟨3200273,3514055⟩,
  ⟨3200230,3514017⟩,
  ⟨3200186,3513979⟩,
  ⟨3200143,3513940⟩
]

theorem screenA156000Block13920_13952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13920 screenA156000Boundary13952 screenA156000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13920 screenA156000Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13952_13984 : List CellEndpoint := [
  ⟨3200099,3513902⟩,
  ⟨3200056,3513864⟩,
  ⟨3200012,3513826⟩,
  ⟨3199969,3513788⟩,
  ⟨3199925,3513750⟩,
  ⟨3199882,3513712⟩,
  ⟨3199838,3513674⟩,
  ⟨3199795,3513636⟩,
  ⟨3199751,3513598⟩,
  ⟨3199708,3513560⟩,
  ⟨3199664,3513522⟩,
  ⟨3199621,3513484⟩,
  ⟨3199577,3513446⟩,
  ⟨3199534,3513408⟩,
  ⟨3199490,3513369⟩,
  ⟨3199447,3513331⟩,
  ⟨3199403,3513293⟩,
  ⟨3199360,3513255⟩,
  ⟨3199316,3513217⟩,
  ⟨3199273,3513179⟩,
  ⟨3199229,3513141⟩,
  ⟨3199186,3513103⟩,
  ⟨3199142,3513065⟩,
  ⟨3199099,3513027⟩,
  ⟨3199055,3512989⟩,
  ⟨3199012,3512951⟩,
  ⟨3198968,3512913⟩,
  ⟨3198925,3512875⟩,
  ⟨3198882,3512837⟩,
  ⟨3198838,3512799⟩,
  ⟨3198795,3512761⟩,
  ⟨3198751,3512723⟩
]

theorem screenA156000Block13952_13984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13952 screenA156000Boundary13984 screenA156000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13952 screenA156000Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13984_14016 : List CellEndpoint := [
  ⟨3198708,3512685⟩,
  ⟨3198664,3512647⟩,
  ⟨3198621,3512609⟩,
  ⟨3198577,3512571⟩,
  ⟨3198534,3512533⟩,
  ⟨3198491,3512495⟩,
  ⟨3198447,3512457⟩,
  ⟨3198404,3512419⟩,
  ⟨3198360,3512381⟩,
  ⟨3198317,3512343⟩,
  ⟨3198273,3512305⟩,
  ⟨3198230,3512267⟩,
  ⟨3198187,3512229⟩,
  ⟨3198143,3512191⟩,
  ⟨3198100,3512153⟩,
  ⟨3198056,3512115⟩,
  ⟨3198013,3512077⟩,
  ⟨3197970,3512039⟩,
  ⟨3197926,3512001⟩,
  ⟨3197883,3511963⟩,
  ⟨3197839,3511925⟩,
  ⟨3197796,3511887⟩,
  ⟨3197753,3511850⟩,
  ⟨3197709,3511812⟩,
  ⟨3197666,3511774⟩,
  ⟨3197622,3511736⟩,
  ⟨3197579,3511698⟩,
  ⟨3197536,3511660⟩,
  ⟨3197492,3511622⟩,
  ⟨3197449,3511584⟩,
  ⟨3197406,3511546⟩,
  ⟨3197362,3511508⟩
]

theorem screenA156000Block13984_14016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13984 screenA156000Boundary14016 screenA156000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13984 screenA156000Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14016_14048 : List CellEndpoint := [
  ⟨3197319,3511470⟩,
  ⟨3197275,3511432⟩,
  ⟨3197232,3511394⟩,
  ⟨3197189,3511356⟩,
  ⟨3197145,3511318⟩,
  ⟨3197102,3511281⟩,
  ⟨3197059,3511243⟩,
  ⟨3197015,3511205⟩,
  ⟨3196972,3511167⟩,
  ⟨3196929,3511129⟩,
  ⟨3196885,3511091⟩,
  ⟨3196842,3511053⟩,
  ⟨3196798,3511015⟩,
  ⟨3196755,3510977⟩,
  ⟨3196712,3510939⟩,
  ⟨3196668,3510901⟩,
  ⟨3196625,3510864⟩,
  ⟨3196582,3510826⟩,
  ⟨3196538,3510788⟩,
  ⟨3196495,3510750⟩,
  ⟨3196452,3510712⟩,
  ⟨3196409,3510674⟩,
  ⟨3196365,3510636⟩,
  ⟨3196322,3510598⟩,
  ⟨3196279,3510561⟩,
  ⟨3196235,3510523⟩,
  ⟨3196192,3510485⟩,
  ⟨3196149,3510447⟩,
  ⟨3196105,3510409⟩,
  ⟨3196062,3510371⟩,
  ⟨3196019,3510333⟩,
  ⟨3195975,3510295⟩
]

theorem screenA156000Block14016_14048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14016 screenA156000Boundary14048 screenA156000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14016 screenA156000Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14048_14080 : List CellEndpoint := [
  ⟨3195932,3510258⟩,
  ⟨3195889,3510220⟩,
  ⟨3195846,3510182⟩,
  ⟨3195802,3510144⟩,
  ⟨3195759,3510106⟩,
  ⟨3195716,3510068⟩,
  ⟨3195672,3510031⟩,
  ⟨3195629,3509993⟩,
  ⟨3195586,3509955⟩,
  ⟨3195543,3509917⟩,
  ⟨3195499,3509879⟩,
  ⟨3195456,3509841⟩,
  ⟨3195413,3509804⟩,
  ⟨3195369,3509766⟩,
  ⟨3195326,3509728⟩,
  ⟨3195283,3509690⟩,
  ⟨3195240,3509652⟩,
  ⟨3195196,3509614⟩,
  ⟨3195153,3509577⟩,
  ⟨3195110,3509539⟩,
  ⟨3195067,3509501⟩,
  ⟨3195023,3509463⟩,
  ⟨3194980,3509425⟩,
  ⟨3194937,3509388⟩,
  ⟨3194894,3509350⟩,
  ⟨3194850,3509312⟩,
  ⟨3194807,3509274⟩,
  ⟨3194764,3509236⟩,
  ⟨3194721,3509199⟩,
  ⟨3194677,3509161⟩,
  ⟨3194634,3509123⟩,
  ⟨3194591,3509085⟩
]

theorem screenA156000Block14048_14080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14048 screenA156000Boundary14080 screenA156000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14048 screenA156000Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14080_14112 : List CellEndpoint := [
  ⟨3194548,3509048⟩,
  ⟨3194504,3509010⟩,
  ⟨3194461,3508972⟩,
  ⟨3194418,3508934⟩,
  ⟨3194375,3508896⟩,
  ⟨3194332,3508859⟩,
  ⟨3194288,3508821⟩,
  ⟨3194245,3508783⟩,
  ⟨3194202,3508745⟩,
  ⟨3194159,3508708⟩,
  ⟨3194115,3508670⟩,
  ⟨3194072,3508632⟩,
  ⟨3194029,3508594⟩,
  ⟨3193986,3508557⟩,
  ⟨3193943,3508519⟩,
  ⟨3193899,3508481⟩,
  ⟨3193856,3508443⟩,
  ⟨3193813,3508406⟩,
  ⟨3193770,3508368⟩,
  ⟨3193727,3508330⟩,
  ⟨3193683,3508292⟩,
  ⟨3193640,3508255⟩,
  ⟨3193597,3508217⟩,
  ⟨3193554,3508179⟩,
  ⟨3193511,3508141⟩,
  ⟨3193468,3508104⟩,
  ⟨3193424,3508066⟩,
  ⟨3193381,3508028⟩,
  ⟨3193338,3507991⟩,
  ⟨3193295,3507953⟩,
  ⟨3193252,3507915⟩,
  ⟨3193209,3507877⟩
]

theorem screenA156000Block14080_14112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14080 screenA156000Boundary14112 screenA156000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14080 screenA156000Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14112_14144 : List CellEndpoint := [
  ⟨3193165,3507840⟩,
  ⟨3193122,3507802⟩,
  ⟨3193079,3507764⟩,
  ⟨3193036,3507727⟩,
  ⟨3192993,3507689⟩,
  ⟨3192950,3507651⟩,
  ⟨3192906,3507614⟩,
  ⟨3192863,3507576⟩,
  ⟨3192820,3507538⟩,
  ⟨3192777,3507501⟩,
  ⟨3192734,3507463⟩,
  ⟨3192691,3507425⟩,
  ⟨3192648,3507387⟩,
  ⟨3192605,3507350⟩,
  ⟨3192561,3507312⟩,
  ⟨3192518,3507274⟩,
  ⟨3192475,3507237⟩,
  ⟨3192432,3507199⟩,
  ⟨3192389,3507161⟩,
  ⟨3192346,3507124⟩,
  ⟨3192303,3507086⟩,
  ⟨3192260,3507049⟩,
  ⟨3192216,3507011⟩,
  ⟨3192173,3506973⟩,
  ⟨3192130,3506936⟩,
  ⟨3192087,3506898⟩,
  ⟨3192044,3506860⟩,
  ⟨3192001,3506823⟩,
  ⟨3191958,3506785⟩,
  ⟨3191915,3506747⟩,
  ⟨3191872,3506710⟩,
  ⟨3191829,3506672⟩
]

theorem screenA156000Block14112_14144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14112 screenA156000Boundary14144 screenA156000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14112 screenA156000Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14144_14176 : List CellEndpoint := [
  ⟨3191786,3506634⟩,
  ⟨3191742,3506597⟩,
  ⟨3191699,3506559⟩,
  ⟨3191656,3506522⟩,
  ⟨3191613,3506484⟩,
  ⟨3191570,3506446⟩,
  ⟨3191527,3506409⟩,
  ⟨3191484,3506371⟩,
  ⟨3191441,3506333⟩,
  ⟨3191398,3506296⟩,
  ⟨3191355,3506258⟩,
  ⟨3191312,3506221⟩,
  ⟨3191269,3506183⟩,
  ⟨3191226,3506145⟩,
  ⟨3191183,3506108⟩,
  ⟨3191139,3506070⟩,
  ⟨3191096,3506033⟩,
  ⟨3191053,3505995⟩,
  ⟨3191010,3505957⟩,
  ⟨3190967,3505920⟩,
  ⟨3190924,3505882⟩,
  ⟨3190881,3505845⟩,
  ⟨3190838,3505807⟩,
  ⟨3190795,3505770⟩,
  ⟨3190752,3505732⟩,
  ⟨3190709,3505694⟩,
  ⟨3190666,3505657⟩,
  ⟨3190623,3505619⟩,
  ⟨3190580,3505582⟩,
  ⟨3190537,3505544⟩,
  ⟨3190494,3505507⟩,
  ⟨3190451,3505469⟩
]

theorem screenA156000Block14144_14176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14144 screenA156000Boundary14176 screenA156000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14144 screenA156000Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14176_14208 : List CellEndpoint := [
  ⟨3190408,3505431⟩,
  ⟨3190365,3505394⟩,
  ⟨3190322,3505356⟩,
  ⟨3190279,3505319⟩,
  ⟨3190236,3505281⟩,
  ⟨3190193,3505244⟩,
  ⟨3190150,3505206⟩,
  ⟨3190107,3505169⟩,
  ⟨3190064,3505131⟩,
  ⟨3190021,3505094⟩,
  ⟨3189978,3505056⟩,
  ⟨3189935,3505018⟩,
  ⟨3189892,3504981⟩,
  ⟨3189849,3504943⟩,
  ⟨3189806,3504906⟩,
  ⟨3189763,3504868⟩,
  ⟨3189720,3504831⟩,
  ⟨3189677,3504793⟩,
  ⟨3189634,3504756⟩,
  ⟨3189591,3504718⟩,
  ⟨3189548,3504681⟩,
  ⟨3189505,3504643⟩,
  ⟨3189462,3504606⟩,
  ⟨3189419,3504568⟩,
  ⟨3189376,3504531⟩,
  ⟨3189333,3504493⟩,
  ⟨3189290,3504456⟩,
  ⟨3189247,3504418⟩,
  ⟨3189205,3504381⟩,
  ⟨3189162,3504343⟩,
  ⟨3189119,3504306⟩,
  ⟨3189076,3504268⟩
]

theorem screenA156000Block14176_14208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14176 screenA156000Boundary14208 screenA156000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14176 screenA156000Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14208_14240 : List CellEndpoint := [
  ⟨3189033,3504231⟩,
  ⟨3188990,3504193⟩,
  ⟨3188947,3504156⟩,
  ⟨3188904,3504118⟩,
  ⟨3188861,3504081⟩,
  ⟨3188818,3504043⟩,
  ⟨3188775,3504006⟩,
  ⟨3188732,3503968⟩,
  ⟨3188689,3503931⟩,
  ⟨3188646,3503894⟩,
  ⟨3188603,3503856⟩,
  ⟨3188561,3503819⟩,
  ⟨3188518,3503781⟩,
  ⟨3188475,3503744⟩,
  ⟨3188432,3503706⟩,
  ⟨3188389,3503669⟩,
  ⟨3188346,3503631⟩,
  ⟨3188303,3503594⟩,
  ⟨3188260,3503556⟩,
  ⟨3188217,3503519⟩,
  ⟨3188174,3503482⟩,
  ⟨3188131,3503444⟩,
  ⟨3188089,3503407⟩,
  ⟨3188046,3503369⟩,
  ⟨3188003,3503332⟩,
  ⟨3187960,3503294⟩,
  ⟨3187917,3503257⟩,
  ⟨3187874,3503220⟩,
  ⟨3187831,3503182⟩,
  ⟨3187788,3503145⟩,
  ⟨3187745,3503107⟩,
  ⟨3187703,3503070⟩
]

theorem screenA156000Block14208_14240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14208 screenA156000Boundary14240 screenA156000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14208 screenA156000Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14240_14272 : List CellEndpoint := [
  ⟨3187660,3503032⟩,
  ⟨3187617,3502995⟩,
  ⟨3187574,3502958⟩,
  ⟨3187531,3502920⟩,
  ⟨3187488,3502883⟩,
  ⟨3187445,3502845⟩,
  ⟨3187402,3502808⟩,
  ⟨3187360,3502771⟩,
  ⟨3187317,3502733⟩,
  ⟨3187274,3502696⟩,
  ⟨3187231,3502658⟩,
  ⟨3187188,3502621⟩,
  ⟨3187145,3502584⟩,
  ⟨3187102,3502546⟩,
  ⟨3187060,3502509⟩,
  ⟨3187017,3502472⟩,
  ⟨3186974,3502434⟩,
  ⟨3186931,3502397⟩,
  ⟨3186888,3502359⟩,
  ⟨3186845,3502322⟩,
  ⟨3186803,3502285⟩,
  ⟨3186760,3502247⟩,
  ⟨3186717,3502210⟩,
  ⟨3186674,3502173⟩,
  ⟨3186631,3502135⟩,
  ⟨3186589,3502098⟩,
  ⟨3186546,3502061⟩,
  ⟨3186503,3502023⟩,
  ⟨3186460,3501986⟩,
  ⟨3186417,3501949⟩,
  ⟨3186374,3501911⟩,
  ⟨3186332,3501874⟩
]

theorem screenA156000Block14240_14272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14240 screenA156000Boundary14272 screenA156000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14240 screenA156000Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14272_14304 : List CellEndpoint := [
  ⟨3186289,3501836⟩,
  ⟨3186246,3501799⟩,
  ⟨3186203,3501762⟩,
  ⟨3186160,3501724⟩,
  ⟨3186118,3501687⟩,
  ⟨3186075,3501650⟩,
  ⟨3186032,3501612⟩,
  ⟨3185989,3501575⟩,
  ⟨3185946,3501538⟩,
  ⟨3185904,3501501⟩,
  ⟨3185861,3501463⟩,
  ⟨3185818,3501426⟩,
  ⟨3185775,3501389⟩,
  ⟨3185733,3501351⟩,
  ⟨3185690,3501314⟩,
  ⟨3185647,3501277⟩,
  ⟨3185604,3501239⟩,
  ⟨3185561,3501202⟩,
  ⟨3185519,3501165⟩,
  ⟨3185476,3501127⟩,
  ⟨3185433,3501090⟩,
  ⟨3185390,3501053⟩,
  ⟨3185348,3501016⟩,
  ⟨3185305,3500978⟩,
  ⟨3185262,3500941⟩,
  ⟨3185219,3500904⟩,
  ⟨3185177,3500866⟩,
  ⟨3185134,3500829⟩,
  ⟨3185091,3500792⟩,
  ⟨3185048,3500755⟩,
  ⟨3185006,3500717⟩,
  ⟨3184963,3500680⟩
]

theorem screenA156000Block14272_14304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14272 screenA156000Boundary14304 screenA156000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14272 screenA156000Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14304_14336 : List CellEndpoint := [
  ⟨3184920,3500643⟩,
  ⟨3184878,3500606⟩,
  ⟨3184835,3500568⟩,
  ⟨3184792,3500531⟩,
  ⟨3184749,3500494⟩,
  ⟨3184707,3500457⟩,
  ⟨3184664,3500419⟩,
  ⟨3184621,3500382⟩,
  ⟨3184578,3500345⟩,
  ⟨3184536,3500308⟩,
  ⟨3184493,3500270⟩,
  ⟨3184450,3500233⟩,
  ⟨3184408,3500196⟩,
  ⟨3184365,3500159⟩,
  ⟨3184322,3500121⟩,
  ⟨3184280,3500084⟩,
  ⟨3184237,3500047⟩,
  ⟨3184194,3500010⟩,
  ⟨3184151,3499972⟩,
  ⟨3184109,3499935⟩,
  ⟨3184066,3499898⟩,
  ⟨3184023,3499861⟩,
  ⟨3183981,3499824⟩,
  ⟨3183938,3499786⟩,
  ⟨3183895,3499749⟩,
  ⟨3183853,3499712⟩,
  ⟨3183810,3499675⟩,
  ⟨3183767,3499637⟩,
  ⟨3183725,3499600⟩,
  ⟨3183682,3499563⟩,
  ⟨3183639,3499526⟩,
  ⟨3183597,3499489⟩
]

theorem screenA156000Block14304_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14304 screenA156000Boundary14336 screenA156000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14304 screenA156000Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13824_13888 : List CellEndpoint := screenA156000Rows13824_13856++screenA156000Rows13856_13888
theorem screenA156000Block13824_13888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13824 screenA156000Boundary13888 screenA156000Rows13824_13888 :=
  screenA156000Block13824_13856.append screenA156000Block13856_13888

def screenA156000Rows13888_13952 : List CellEndpoint := screenA156000Rows13888_13920++screenA156000Rows13920_13952
theorem screenA156000Block13888_13952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13888 screenA156000Boundary13952 screenA156000Rows13888_13952 :=
  screenA156000Block13888_13920.append screenA156000Block13920_13952

def screenA156000Rows13824_13952 : List CellEndpoint := screenA156000Rows13824_13888++screenA156000Rows13888_13952
theorem screenA156000Block13824_13952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13824 screenA156000Boundary13952 screenA156000Rows13824_13952 :=
  screenA156000Block13824_13888.append screenA156000Block13888_13952

def screenA156000Rows13952_14016 : List CellEndpoint := screenA156000Rows13952_13984++screenA156000Rows13984_14016
theorem screenA156000Block13952_14016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13952 screenA156000Boundary14016 screenA156000Rows13952_14016 :=
  screenA156000Block13952_13984.append screenA156000Block13984_14016

def screenA156000Rows14016_14080 : List CellEndpoint := screenA156000Rows14016_14048++screenA156000Rows14048_14080
theorem screenA156000Block14016_14080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14016 screenA156000Boundary14080 screenA156000Rows14016_14080 :=
  screenA156000Block14016_14048.append screenA156000Block14048_14080

def screenA156000Rows13952_14080 : List CellEndpoint := screenA156000Rows13952_14016++screenA156000Rows14016_14080
theorem screenA156000Block13952_14080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13952 screenA156000Boundary14080 screenA156000Rows13952_14080 :=
  screenA156000Block13952_14016.append screenA156000Block14016_14080

def screenA156000Rows13824_14080 : List CellEndpoint := screenA156000Rows13824_13952++screenA156000Rows13952_14080
theorem screenA156000Block13824_14080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13824 screenA156000Boundary14080 screenA156000Rows13824_14080 :=
  screenA156000Block13824_13952.append screenA156000Block13952_14080

def screenA156000Rows14080_14144 : List CellEndpoint := screenA156000Rows14080_14112++screenA156000Rows14112_14144
theorem screenA156000Block14080_14144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14080 screenA156000Boundary14144 screenA156000Rows14080_14144 :=
  screenA156000Block14080_14112.append screenA156000Block14112_14144

def screenA156000Rows14144_14208 : List CellEndpoint := screenA156000Rows14144_14176++screenA156000Rows14176_14208
theorem screenA156000Block14144_14208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14144 screenA156000Boundary14208 screenA156000Rows14144_14208 :=
  screenA156000Block14144_14176.append screenA156000Block14176_14208

def screenA156000Rows14080_14208 : List CellEndpoint := screenA156000Rows14080_14144++screenA156000Rows14144_14208
theorem screenA156000Block14080_14208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14080 screenA156000Boundary14208 screenA156000Rows14080_14208 :=
  screenA156000Block14080_14144.append screenA156000Block14144_14208

def screenA156000Rows14208_14272 : List CellEndpoint := screenA156000Rows14208_14240++screenA156000Rows14240_14272
theorem screenA156000Block14208_14272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14208 screenA156000Boundary14272 screenA156000Rows14208_14272 :=
  screenA156000Block14208_14240.append screenA156000Block14240_14272

def screenA156000Rows14272_14336 : List CellEndpoint := screenA156000Rows14272_14304++screenA156000Rows14304_14336
theorem screenA156000Block14272_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14272 screenA156000Boundary14336 screenA156000Rows14272_14336 :=
  screenA156000Block14272_14304.append screenA156000Block14304_14336

def screenA156000Rows14208_14336 : List CellEndpoint := screenA156000Rows14208_14272++screenA156000Rows14272_14336
theorem screenA156000Block14208_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14208 screenA156000Boundary14336 screenA156000Rows14208_14336 :=
  screenA156000Block14208_14272.append screenA156000Block14272_14336

def screenA156000Rows14080_14336 : List CellEndpoint := screenA156000Rows14080_14208++screenA156000Rows14208_14336
theorem screenA156000Block14080_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14080 screenA156000Boundary14336 screenA156000Rows14080_14336 :=
  screenA156000Block14080_14208.append screenA156000Block14208_14336

def screenA156000Rows13824_14336 : List CellEndpoint := screenA156000Rows13824_14080++screenA156000Rows14080_14336
theorem screenA156000Block13824_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13824 screenA156000Boundary14336 screenA156000Rows13824_14336 :=
  screenA156000Block13824_14080.append screenA156000Block14080_14336

end V8.RealModel.ScreenGrid
