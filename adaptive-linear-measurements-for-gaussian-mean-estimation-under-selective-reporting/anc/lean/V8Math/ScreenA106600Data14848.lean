import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows14848_14880 : List CellEndpoint := [
  ⟨3039530,3369395⟩,
  ⟨3039486,3369358⟩,
  ⟨3039443,3369321⟩,
  ⟨3039400,3369284⟩,
  ⟨3039357,3369247⟩,
  ⟨3039313,3369209⟩,
  ⟨3039270,3369172⟩,
  ⟨3039227,3369135⟩,
  ⟨3039184,3369098⟩,
  ⟨3039141,3369061⟩,
  ⟨3039097,3369024⟩,
  ⟨3039054,3368987⟩,
  ⟨3039011,3368950⟩,
  ⟨3038968,3368913⟩,
  ⟨3038924,3368875⟩,
  ⟨3038881,3368838⟩,
  ⟨3038838,3368801⟩,
  ⟨3038795,3368764⟩,
  ⟨3038752,3368727⟩,
  ⟨3038708,3368690⟩,
  ⟨3038665,3368653⟩,
  ⟨3038622,3368616⟩,
  ⟨3038579,3368579⟩,
  ⟨3038536,3368542⟩,
  ⟨3038492,3368505⟩,
  ⟨3038449,3368468⟩,
  ⟨3038406,3368431⟩,
  ⟨3038363,3368393⟩,
  ⟨3038320,3368356⟩,
  ⟨3038277,3368319⟩,
  ⟨3038233,3368282⟩,
  ⟨3038190,3368245⟩
]

theorem screenA106600Block14848_14880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14848 screenA106600Boundary14880 screenA106600Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14848 screenA106600Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14880_14912 : List CellEndpoint := [
  ⟨3038147,3368208⟩,
  ⟨3038104,3368171⟩,
  ⟨3038061,3368134⟩,
  ⟨3038018,3368097⟩,
  ⟨3037974,3368060⟩,
  ⟨3037931,3368023⟩,
  ⟨3037888,3367986⟩,
  ⟨3037845,3367949⟩,
  ⟨3037802,3367912⟩,
  ⟨3037759,3367875⟩,
  ⟨3037715,3367838⟩,
  ⟨3037672,3367801⟩,
  ⟨3037629,3367764⟩,
  ⟨3037586,3367727⟩,
  ⟨3037543,3367690⟩,
  ⟨3037500,3367653⟩,
  ⟨3037456,3367616⟩,
  ⟨3037413,3367579⟩,
  ⟨3037370,3367542⟩,
  ⟨3037327,3367505⟩,
  ⟨3037284,3367467⟩,
  ⟨3037241,3367430⟩,
  ⟨3037198,3367393⟩,
  ⟨3037155,3367356⟩,
  ⟨3037111,3367319⟩,
  ⟨3037068,3367282⟩,
  ⟨3037025,3367245⟩,
  ⟨3036982,3367208⟩,
  ⟨3036939,3367171⟩,
  ⟨3036896,3367134⟩,
  ⟨3036853,3367097⟩,
  ⟨3036810,3367060⟩
]

theorem screenA106600Block14880_14912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14880 screenA106600Boundary14912 screenA106600Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14880 screenA106600Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14912_14944 : List CellEndpoint := [
  ⟨3036766,3367023⟩,
  ⟨3036723,3366987⟩,
  ⟨3036680,3366950⟩,
  ⟨3036637,3366913⟩,
  ⟨3036594,3366876⟩,
  ⟨3036551,3366839⟩,
  ⟨3036508,3366802⟩,
  ⟨3036465,3366765⟩,
  ⟨3036422,3366728⟩,
  ⟨3036379,3366691⟩,
  ⟨3036335,3366654⟩,
  ⟨3036292,3366617⟩,
  ⟨3036249,3366580⟩,
  ⟨3036206,3366543⟩,
  ⟨3036163,3366506⟩,
  ⟨3036120,3366469⟩,
  ⟨3036077,3366432⟩,
  ⟨3036034,3366395⟩,
  ⟨3035991,3366358⟩,
  ⟨3035948,3366321⟩,
  ⟨3035905,3366284⟩,
  ⟨3035862,3366247⟩,
  ⟨3035819,3366210⟩,
  ⟨3035775,3366173⟩,
  ⟨3035732,3366136⟩,
  ⟨3035689,3366100⟩,
  ⟨3035646,3366063⟩,
  ⟨3035603,3366026⟩,
  ⟨3035560,3365989⟩,
  ⟨3035517,3365952⟩,
  ⟨3035474,3365915⟩,
  ⟨3035431,3365878⟩
]

theorem screenA106600Block14912_14944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14912 screenA106600Boundary14944 screenA106600Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14912 screenA106600Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14944_14976 : List CellEndpoint := [
  ⟨3035388,3365841⟩,
  ⟨3035345,3365804⟩,
  ⟨3035302,3365767⟩,
  ⟨3035259,3365730⟩,
  ⟨3035216,3365693⟩,
  ⟨3035173,3365656⟩,
  ⟨3035130,3365620⟩,
  ⟨3035087,3365583⟩,
  ⟨3035044,3365546⟩,
  ⟨3035001,3365509⟩,
  ⟨3034958,3365472⟩,
  ⟨3034915,3365435⟩,
  ⟨3034872,3365398⟩,
  ⟨3034828,3365361⟩,
  ⟨3034785,3365324⟩,
  ⟨3034742,3365287⟩,
  ⟨3034699,3365251⟩,
  ⟨3034656,3365214⟩,
  ⟨3034613,3365177⟩,
  ⟨3034570,3365140⟩,
  ⟨3034527,3365103⟩,
  ⟨3034484,3365066⟩,
  ⟨3034441,3365029⟩,
  ⟨3034398,3364992⟩,
  ⟨3034355,3364956⟩,
  ⟨3034312,3364919⟩,
  ⟨3034269,3364882⟩,
  ⟨3034226,3364845⟩,
  ⟨3034183,3364808⟩,
  ⟨3034140,3364771⟩,
  ⟨3034097,3364734⟩,
  ⟨3034054,3364698⟩
]

theorem screenA106600Block14944_14976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14944 screenA106600Boundary14976 screenA106600Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14944 screenA106600Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14976_15008 : List CellEndpoint := [
  ⟨3034011,3364661⟩,
  ⟨3033969,3364624⟩,
  ⟨3033926,3364587⟩,
  ⟨3033883,3364550⟩,
  ⟨3033840,3364513⟩,
  ⟨3033797,3364476⟩,
  ⟨3033754,3364440⟩,
  ⟨3033711,3364403⟩,
  ⟨3033668,3364366⟩,
  ⟨3033625,3364329⟩,
  ⟨3033582,3364292⟩,
  ⟨3033539,3364255⟩,
  ⟨3033496,3364219⟩,
  ⟨3033453,3364182⟩,
  ⟨3033410,3364145⟩,
  ⟨3033367,3364108⟩,
  ⟨3033324,3364071⟩,
  ⟨3033281,3364035⟩,
  ⟨3033238,3363998⟩,
  ⟨3033195,3363961⟩,
  ⟨3033152,3363924⟩,
  ⟨3033109,3363887⟩,
  ⟨3033066,3363850⟩,
  ⟨3033023,3363814⟩,
  ⟨3032981,3363777⟩,
  ⟨3032938,3363740⟩,
  ⟨3032895,3363703⟩,
  ⟨3032852,3363666⟩,
  ⟨3032809,3363630⟩,
  ⟨3032766,3363593⟩,
  ⟨3032723,3363556⟩,
  ⟨3032680,3363519⟩
]

theorem screenA106600Block14976_15008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14976 screenA106600Boundary15008 screenA106600Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14976 screenA106600Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15008_15040 : List CellEndpoint := [
  ⟨3032637,3363483⟩,
  ⟨3032594,3363446⟩,
  ⟨3032551,3363409⟩,
  ⟨3032508,3363372⟩,
  ⟨3032466,3363335⟩,
  ⟨3032423,3363299⟩,
  ⟨3032380,3363262⟩,
  ⟨3032337,3363225⟩,
  ⟨3032294,3363188⟩,
  ⟨3032251,3363152⟩,
  ⟨3032208,3363115⟩,
  ⟨3032165,3363078⟩,
  ⟨3032122,3363041⟩,
  ⟨3032080,3363005⟩,
  ⟨3032037,3362968⟩,
  ⟨3031994,3362931⟩,
  ⟨3031951,3362894⟩,
  ⟨3031908,3362858⟩,
  ⟨3031865,3362821⟩,
  ⟨3031822,3362784⟩,
  ⟨3031779,3362747⟩,
  ⟨3031736,3362711⟩,
  ⟨3031694,3362674⟩,
  ⟨3031651,3362637⟩,
  ⟨3031608,3362600⟩,
  ⟨3031565,3362564⟩,
  ⟨3031522,3362527⟩,
  ⟨3031479,3362490⟩,
  ⟨3031436,3362453⟩,
  ⟨3031394,3362417⟩,
  ⟨3031351,3362380⟩,
  ⟨3031308,3362343⟩
]

theorem screenA106600Block15008_15040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15008 screenA106600Boundary15040 screenA106600Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15008 screenA106600Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15040_15072 : List CellEndpoint := [
  ⟨3031265,3362307⟩,
  ⟨3031222,3362270⟩,
  ⟨3031179,3362233⟩,
  ⟨3031136,3362196⟩,
  ⟨3031094,3362160⟩,
  ⟨3031051,3362123⟩,
  ⟨3031008,3362086⟩,
  ⟨3030965,3362050⟩,
  ⟨3030922,3362013⟩,
  ⟨3030879,3361976⟩,
  ⟨3030837,3361939⟩,
  ⟨3030794,3361903⟩,
  ⟨3030751,3361866⟩,
  ⟨3030708,3361829⟩,
  ⟨3030665,3361793⟩,
  ⟨3030622,3361756⟩,
  ⟨3030580,3361719⟩,
  ⟨3030537,3361683⟩,
  ⟨3030494,3361646⟩,
  ⟨3030451,3361609⟩,
  ⟨3030408,3361573⟩,
  ⟨3030366,3361536⟩,
  ⟨3030323,3361499⟩,
  ⟨3030280,3361463⟩,
  ⟨3030237,3361426⟩,
  ⟨3030194,3361389⟩,
  ⟨3030151,3361353⟩,
  ⟨3030109,3361316⟩,
  ⟨3030066,3361279⟩,
  ⟨3030023,3361243⟩,
  ⟨3029980,3361206⟩,
  ⟨3029937,3361169⟩
]

theorem screenA106600Block15040_15072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15040 screenA106600Boundary15072 screenA106600Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15040 screenA106600Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15072_15104 : List CellEndpoint := [
  ⟨3029895,3361133⟩,
  ⟨3029852,3361096⟩,
  ⟨3029809,3361059⟩,
  ⟨3029766,3361023⟩,
  ⟨3029723,3360986⟩,
  ⟨3029681,3360949⟩,
  ⟨3029638,3360913⟩,
  ⟨3029595,3360876⟩,
  ⟨3029552,3360840⟩,
  ⟨3029510,3360803⟩,
  ⟨3029467,3360766⟩,
  ⟨3029424,3360730⟩,
  ⟨3029381,3360693⟩,
  ⟨3029339,3360656⟩,
  ⟨3029296,3360620⟩,
  ⟨3029253,3360583⟩,
  ⟨3029210,3360547⟩,
  ⟨3029167,3360510⟩,
  ⟨3029125,3360473⟩,
  ⟨3029082,3360437⟩,
  ⟨3029039,3360400⟩,
  ⟨3028996,3360364⟩,
  ⟨3028954,3360327⟩,
  ⟨3028911,3360290⟩,
  ⟨3028868,3360254⟩,
  ⟨3028825,3360217⟩,
  ⟨3028783,3360181⟩,
  ⟨3028740,3360144⟩,
  ⟨3028697,3360107⟩,
  ⟨3028655,3360071⟩,
  ⟨3028612,3360034⟩,
  ⟨3028569,3359998⟩
]

theorem screenA106600Block15072_15104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15072 screenA106600Boundary15104 screenA106600Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15072 screenA106600Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15104_15136 : List CellEndpoint := [
  ⟨3028526,3359961⟩,
  ⟨3028484,3359924⟩,
  ⟨3028441,3359888⟩,
  ⟨3028398,3359851⟩,
  ⟨3028355,3359815⟩,
  ⟨3028313,3359778⟩,
  ⟨3028270,3359742⟩,
  ⟨3028227,3359705⟩,
  ⟨3028185,3359668⟩,
  ⟨3028142,3359632⟩,
  ⟨3028099,3359595⟩,
  ⟨3028056,3359559⟩,
  ⟨3028014,3359522⟩,
  ⟨3027971,3359486⟩,
  ⟨3027928,3359449⟩,
  ⟨3027886,3359412⟩,
  ⟨3027843,3359376⟩,
  ⟨3027800,3359339⟩,
  ⟨3027758,3359303⟩,
  ⟨3027715,3359266⟩,
  ⟨3027672,3359230⟩,
  ⟨3027630,3359193⟩,
  ⟨3027587,3359157⟩,
  ⟨3027544,3359120⟩,
  ⟨3027502,3359084⟩,
  ⟨3027459,3359047⟩,
  ⟨3027416,3359011⟩,
  ⟨3027373,3358974⟩,
  ⟨3027331,3358937⟩,
  ⟨3027288,3358901⟩,
  ⟨3027245,3358864⟩,
  ⟨3027203,3358828⟩
]

theorem screenA106600Block15104_15136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15104 screenA106600Boundary15136 screenA106600Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15104 screenA106600Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15136_15168 : List CellEndpoint := [
  ⟨3027160,3358791⟩,
  ⟨3027118,3358755⟩,
  ⟨3027075,3358718⟩,
  ⟨3027032,3358682⟩,
  ⟨3026990,3358645⟩,
  ⟨3026947,3358609⟩,
  ⟨3026904,3358572⟩,
  ⟨3026862,3358536⟩,
  ⟨3026819,3358499⟩,
  ⟨3026776,3358463⟩,
  ⟨3026734,3358426⟩,
  ⟨3026691,3358390⟩,
  ⟨3026648,3358353⟩,
  ⟨3026606,3358317⟩,
  ⟨3026563,3358280⟩,
  ⟨3026520,3358244⟩,
  ⟨3026478,3358207⟩,
  ⟨3026435,3358171⟩,
  ⟨3026393,3358134⟩,
  ⟨3026350,3358098⟩,
  ⟨3026307,3358061⟩,
  ⟨3026265,3358025⟩,
  ⟨3026222,3357988⟩,
  ⟨3026179,3357952⟩,
  ⟨3026137,3357916⟩,
  ⟨3026094,3357879⟩,
  ⟨3026052,3357843⟩,
  ⟨3026009,3357806⟩,
  ⟨3025966,3357770⟩,
  ⟨3025924,3357733⟩,
  ⟨3025881,3357697⟩,
  ⟨3025839,3357660⟩
]

theorem screenA106600Block15136_15168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15136 screenA106600Boundary15168 screenA106600Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15136 screenA106600Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15168_15200 : List CellEndpoint := [
  ⟨3025796,3357624⟩,
  ⟨3025753,3357587⟩,
  ⟨3025711,3357551⟩,
  ⟨3025668,3357515⟩,
  ⟨3025626,3357478⟩,
  ⟨3025583,3357442⟩,
  ⟨3025540,3357405⟩,
  ⟨3025498,3357369⟩,
  ⟨3025455,3357332⟩,
  ⟨3025413,3357296⟩,
  ⟨3025370,3357259⟩,
  ⟨3025328,3357223⟩,
  ⟨3025285,3357187⟩,
  ⟨3025242,3357150⟩,
  ⟨3025200,3357114⟩,
  ⟨3025157,3357077⟩,
  ⟨3025115,3357041⟩,
  ⟨3025072,3357005⟩,
  ⟨3025030,3356968⟩,
  ⟨3024987,3356932⟩,
  ⟨3024944,3356895⟩,
  ⟨3024902,3356859⟩,
  ⟨3024859,3356822⟩,
  ⟨3024817,3356786⟩,
  ⟨3024774,3356750⟩,
  ⟨3024732,3356713⟩,
  ⟨3024689,3356677⟩,
  ⟨3024647,3356640⟩,
  ⟨3024604,3356604⟩,
  ⟨3024561,3356568⟩,
  ⟨3024519,3356531⟩,
  ⟨3024476,3356495⟩
]

theorem screenA106600Block15168_15200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15168 screenA106600Boundary15200 screenA106600Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15168 screenA106600Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15200_15232 : List CellEndpoint := [
  ⟨3024434,3356458⟩,
  ⟨3024391,3356422⟩,
  ⟨3024349,3356386⟩,
  ⟨3024306,3356349⟩,
  ⟨3024264,3356313⟩,
  ⟨3024221,3356277⟩,
  ⟨3024179,3356240⟩,
  ⟨3024136,3356204⟩,
  ⟨3024094,3356167⟩,
  ⟨3024051,3356131⟩,
  ⟨3024009,3356095⟩,
  ⟨3023966,3356058⟩,
  ⟨3023924,3356022⟩,
  ⟨3023881,3355986⟩,
  ⟨3023838,3355949⟩,
  ⟨3023796,3355913⟩,
  ⟨3023753,3355877⟩,
  ⟨3023711,3355840⟩,
  ⟨3023668,3355804⟩,
  ⟨3023626,3355768⟩,
  ⟨3023583,3355731⟩,
  ⟨3023541,3355695⟩,
  ⟨3023498,3355659⟩,
  ⟨3023456,3355622⟩,
  ⟨3023413,3355586⟩,
  ⟨3023371,3355550⟩,
  ⟨3023328,3355513⟩,
  ⟨3023286,3355477⟩,
  ⟨3023244,3355441⟩,
  ⟨3023201,3355404⟩,
  ⟨3023159,3355368⟩,
  ⟨3023116,3355332⟩
]

theorem screenA106600Block15200_15232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15200 screenA106600Boundary15232 screenA106600Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15200 screenA106600Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15232_15264 : List CellEndpoint := [
  ⟨3023074,3355295⟩,
  ⟨3023031,3355259⟩,
  ⟨3022989,3355223⟩,
  ⟨3022946,3355186⟩,
  ⟨3022904,3355150⟩,
  ⟨3022861,3355114⟩,
  ⟨3022819,3355077⟩,
  ⟨3022776,3355041⟩,
  ⟨3022734,3355005⟩,
  ⟨3022691,3354968⟩,
  ⟨3022649,3354932⟩,
  ⟨3022606,3354896⟩,
  ⟨3022564,3354860⟩,
  ⟨3022522,3354823⟩,
  ⟨3022479,3354787⟩,
  ⟨3022437,3354751⟩,
  ⟨3022394,3354714⟩,
  ⟨3022352,3354678⟩,
  ⟨3022309,3354642⟩,
  ⟨3022267,3354606⟩,
  ⟨3022224,3354569⟩,
  ⟨3022182,3354533⟩,
  ⟨3022140,3354497⟩,
  ⟨3022097,3354460⟩,
  ⟨3022055,3354424⟩,
  ⟨3022012,3354388⟩,
  ⟨3021970,3354352⟩,
  ⟨3021927,3354315⟩,
  ⟨3021885,3354279⟩,
  ⟨3021843,3354243⟩,
  ⟨3021800,3354207⟩,
  ⟨3021758,3354170⟩
]

theorem screenA106600Block15232_15264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15232 screenA106600Boundary15264 screenA106600Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15232 screenA106600Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15264_15296 : List CellEndpoint := [
  ⟨3021715,3354134⟩,
  ⟨3021673,3354098⟩,
  ⟨3021631,3354062⟩,
  ⟨3021588,3354025⟩,
  ⟨3021546,3353989⟩,
  ⟨3021503,3353953⟩,
  ⟨3021461,3353917⟩,
  ⟨3021418,3353880⟩,
  ⟨3021376,3353844⟩,
  ⟨3021334,3353808⟩,
  ⟨3021291,3353772⟩,
  ⟨3021249,3353735⟩,
  ⟨3021207,3353699⟩,
  ⟨3021164,3353663⟩,
  ⟨3021122,3353627⟩,
  ⟨3021079,3353590⟩,
  ⟨3021037,3353554⟩,
  ⟨3020995,3353518⟩,
  ⟨3020952,3353482⟩,
  ⟨3020910,3353446⟩,
  ⟨3020867,3353409⟩,
  ⟨3020825,3353373⟩,
  ⟨3020783,3353337⟩,
  ⟨3020740,3353301⟩,
  ⟨3020698,3353264⟩,
  ⟨3020656,3353228⟩,
  ⟨3020613,3353192⟩,
  ⟨3020571,3353156⟩,
  ⟨3020529,3353120⟩,
  ⟨3020486,3353083⟩,
  ⟨3020444,3353047⟩,
  ⟨3020401,3353011⟩
]

theorem screenA106600Block15264_15296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15264 screenA106600Boundary15296 screenA106600Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15264 screenA106600Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15296_15328 : List CellEndpoint := [
  ⟨3020359,3352975⟩,
  ⟨3020317,3352939⟩,
  ⟨3020274,3352903⟩,
  ⟨3020232,3352866⟩,
  ⟨3020190,3352830⟩,
  ⟨3020147,3352794⟩,
  ⟨3020105,3352758⟩,
  ⟨3020063,3352722⟩,
  ⟨3020020,3352685⟩,
  ⟨3019978,3352649⟩,
  ⟨3019936,3352613⟩,
  ⟨3019893,3352577⟩,
  ⟨3019851,3352541⟩,
  ⟨3019809,3352505⟩,
  ⟨3019766,3352468⟩,
  ⟨3019724,3352432⟩,
  ⟨3019682,3352396⟩,
  ⟨3019639,3352360⟩,
  ⟨3019597,3352324⟩,
  ⟨3019555,3352288⟩,
  ⟨3019512,3352252⟩,
  ⟨3019470,3352215⟩,
  ⟨3019428,3352179⟩,
  ⟨3019386,3352143⟩,
  ⟨3019343,3352107⟩,
  ⟨3019301,3352071⟩,
  ⟨3019259,3352035⟩,
  ⟨3019216,3351999⟩,
  ⟨3019174,3351962⟩,
  ⟨3019132,3351926⟩,
  ⟨3019089,3351890⟩,
  ⟨3019047,3351854⟩
]

theorem screenA106600Block15296_15328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15296 screenA106600Boundary15328 screenA106600Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15296 screenA106600Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15328_15360 : List CellEndpoint := [
  ⟨3019005,3351818⟩,
  ⟨3018963,3351782⟩,
  ⟨3018920,3351746⟩,
  ⟨3018878,3351710⟩,
  ⟨3018836,3351673⟩,
  ⟨3018793,3351637⟩,
  ⟨3018751,3351601⟩,
  ⟨3018709,3351565⟩,
  ⟨3018667,3351529⟩,
  ⟨3018624,3351493⟩,
  ⟨3018582,3351457⟩,
  ⟨3018540,3351421⟩,
  ⟨3018498,3351385⟩,
  ⟨3018455,3351348⟩,
  ⟨3018413,3351312⟩,
  ⟨3018371,3351276⟩,
  ⟨3018329,3351240⟩,
  ⟨3018286,3351204⟩,
  ⟨3018244,3351168⟩,
  ⟨3018202,3351132⟩,
  ⟨3018160,3351096⟩,
  ⟨3018117,3351060⟩,
  ⟨3018075,3351024⟩,
  ⟨3018033,3350988⟩,
  ⟨3017991,3350951⟩,
  ⟨3017948,3350915⟩,
  ⟨3017906,3350879⟩,
  ⟨3017864,3350843⟩,
  ⟨3017822,3350807⟩,
  ⟨3017779,3350771⟩,
  ⟨3017737,3350735⟩,
  ⟨3017695,3350699⟩
]

theorem screenA106600Block15328_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15328 screenA106600Boundary15360 screenA106600Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15328 screenA106600Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14848_14912 : List CellEndpoint := screenA106600Rows14848_14880++screenA106600Rows14880_14912
theorem screenA106600Block14848_14912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14848 screenA106600Boundary14912 screenA106600Rows14848_14912 :=
  screenA106600Block14848_14880.append screenA106600Block14880_14912

def screenA106600Rows14912_14976 : List CellEndpoint := screenA106600Rows14912_14944++screenA106600Rows14944_14976
theorem screenA106600Block14912_14976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14912 screenA106600Boundary14976 screenA106600Rows14912_14976 :=
  screenA106600Block14912_14944.append screenA106600Block14944_14976

def screenA106600Rows14848_14976 : List CellEndpoint := screenA106600Rows14848_14912++screenA106600Rows14912_14976
theorem screenA106600Block14848_14976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14848 screenA106600Boundary14976 screenA106600Rows14848_14976 :=
  screenA106600Block14848_14912.append screenA106600Block14912_14976

def screenA106600Rows14976_15040 : List CellEndpoint := screenA106600Rows14976_15008++screenA106600Rows15008_15040
theorem screenA106600Block14976_15040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14976 screenA106600Boundary15040 screenA106600Rows14976_15040 :=
  screenA106600Block14976_15008.append screenA106600Block15008_15040

def screenA106600Rows15040_15104 : List CellEndpoint := screenA106600Rows15040_15072++screenA106600Rows15072_15104
theorem screenA106600Block15040_15104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15040 screenA106600Boundary15104 screenA106600Rows15040_15104 :=
  screenA106600Block15040_15072.append screenA106600Block15072_15104

def screenA106600Rows14976_15104 : List CellEndpoint := screenA106600Rows14976_15040++screenA106600Rows15040_15104
theorem screenA106600Block14976_15104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14976 screenA106600Boundary15104 screenA106600Rows14976_15104 :=
  screenA106600Block14976_15040.append screenA106600Block15040_15104

def screenA106600Rows14848_15104 : List CellEndpoint := screenA106600Rows14848_14976++screenA106600Rows14976_15104
theorem screenA106600Block14848_15104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14848 screenA106600Boundary15104 screenA106600Rows14848_15104 :=
  screenA106600Block14848_14976.append screenA106600Block14976_15104

def screenA106600Rows15104_15168 : List CellEndpoint := screenA106600Rows15104_15136++screenA106600Rows15136_15168
theorem screenA106600Block15104_15168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15104 screenA106600Boundary15168 screenA106600Rows15104_15168 :=
  screenA106600Block15104_15136.append screenA106600Block15136_15168

def screenA106600Rows15168_15232 : List CellEndpoint := screenA106600Rows15168_15200++screenA106600Rows15200_15232
theorem screenA106600Block15168_15232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15168 screenA106600Boundary15232 screenA106600Rows15168_15232 :=
  screenA106600Block15168_15200.append screenA106600Block15200_15232

def screenA106600Rows15104_15232 : List CellEndpoint := screenA106600Rows15104_15168++screenA106600Rows15168_15232
theorem screenA106600Block15104_15232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15104 screenA106600Boundary15232 screenA106600Rows15104_15232 :=
  screenA106600Block15104_15168.append screenA106600Block15168_15232

def screenA106600Rows15232_15296 : List CellEndpoint := screenA106600Rows15232_15264++screenA106600Rows15264_15296
theorem screenA106600Block15232_15296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15232 screenA106600Boundary15296 screenA106600Rows15232_15296 :=
  screenA106600Block15232_15264.append screenA106600Block15264_15296

def screenA106600Rows15296_15360 : List CellEndpoint := screenA106600Rows15296_15328++screenA106600Rows15328_15360
theorem screenA106600Block15296_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15296 screenA106600Boundary15360 screenA106600Rows15296_15360 :=
  screenA106600Block15296_15328.append screenA106600Block15328_15360

def screenA106600Rows15232_15360 : List CellEndpoint := screenA106600Rows15232_15296++screenA106600Rows15296_15360
theorem screenA106600Block15232_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15232 screenA106600Boundary15360 screenA106600Rows15232_15360 :=
  screenA106600Block15232_15296.append screenA106600Block15296_15360

def screenA106600Rows15104_15360 : List CellEndpoint := screenA106600Rows15104_15232++screenA106600Rows15232_15360
theorem screenA106600Block15104_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15104 screenA106600Boundary15360 screenA106600Rows15104_15360 :=
  screenA106600Block15104_15232.append screenA106600Block15232_15360

def screenA106600Rows14848_15360 : List CellEndpoint := screenA106600Rows14848_15104++screenA106600Rows15104_15360
theorem screenA106600Block14848_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14848 screenA106600Boundary15360 screenA106600Rows14848_15360 :=
  screenA106600Block14848_15104.append screenA106600Block15104_15360

end V8.RealModel.ScreenGrid
