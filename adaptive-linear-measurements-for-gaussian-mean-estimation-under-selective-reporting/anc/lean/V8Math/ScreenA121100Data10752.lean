import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows10752_10784 : List CellEndpoint := [
  ⟨3277459,3580499⟩,
  ⟨3277404,3580451⟩,
  ⟨3277350,3580402⟩,
  ⟨3277296,3580354⟩,
  ⟨3277242,3580305⟩,
  ⟨3277188,3580257⟩,
  ⟨3277133,3580208⟩,
  ⟨3277079,3580159⟩,
  ⟨3277025,3580111⟩,
  ⟨3276971,3580062⟩,
  ⟨3276917,3580014⟩,
  ⟨3276862,3579965⟩,
  ⟨3276808,3579917⟩,
  ⟨3276754,3579868⟩,
  ⟨3276700,3579819⟩,
  ⟨3276646,3579771⟩,
  ⟨3276592,3579722⟩,
  ⟨3276537,3579674⟩,
  ⟨3276483,3579625⟩,
  ⟨3276429,3579577⟩,
  ⟨3276375,3579528⟩,
  ⟨3276321,3579480⟩,
  ⟨3276267,3579431⟩,
  ⟨3276213,3579383⟩,
  ⟨3276158,3579334⟩,
  ⟨3276104,3579286⟩,
  ⟨3276050,3579237⟩,
  ⟨3275996,3579189⟩,
  ⟨3275942,3579140⟩,
  ⟨3275888,3579092⟩,
  ⟨3275834,3579043⟩,
  ⟨3275780,3578995⟩
]

theorem screenA121100Block10752_10784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10752 screenA121100Boundary10784 screenA121100Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10752 screenA121100Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10784_10816 : List CellEndpoint := [
  ⟨3275726,3578946⟩,
  ⟨3275671,3578898⟩,
  ⟨3275617,3578849⟩,
  ⟨3275563,3578801⟩,
  ⟨3275509,3578752⟩,
  ⟨3275455,3578704⟩,
  ⟨3275401,3578655⟩,
  ⟨3275347,3578607⟩,
  ⟨3275293,3578559⟩,
  ⟨3275239,3578510⟩,
  ⟨3275185,3578462⟩,
  ⟨3275131,3578413⟩,
  ⟨3275077,3578365⟩,
  ⟨3275023,3578316⟩,
  ⟨3274969,3578268⟩,
  ⟨3274915,3578220⟩,
  ⟨3274861,3578171⟩,
  ⟨3274806,3578123⟩,
  ⟨3274752,3578074⟩,
  ⟨3274698,3578026⟩,
  ⟨3274644,3577978⟩,
  ⟨3274590,3577929⟩,
  ⟨3274536,3577881⟩,
  ⟨3274482,3577832⟩,
  ⟨3274428,3577784⟩,
  ⟨3274374,3577736⟩,
  ⟨3274320,3577687⟩,
  ⟨3274266,3577639⟩,
  ⟨3274212,3577591⟩,
  ⟨3274158,3577542⟩,
  ⟨3274104,3577494⟩,
  ⟨3274050,3577445⟩
]

theorem screenA121100Block10784_10816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10784 screenA121100Boundary10816 screenA121100Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10784 screenA121100Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10816_10848 : List CellEndpoint := [
  ⟨3273996,3577397⟩,
  ⟨3273942,3577349⟩,
  ⟨3273888,3577300⟩,
  ⟨3273835,3577252⟩,
  ⟨3273781,3577204⟩,
  ⟨3273727,3577155⟩,
  ⟨3273673,3577107⟩,
  ⟨3273619,3577059⟩,
  ⟨3273565,3577010⟩,
  ⟨3273511,3576962⟩,
  ⟨3273457,3576914⟩,
  ⟨3273403,3576865⟩,
  ⟨3273349,3576817⟩,
  ⟨3273295,3576769⟩,
  ⟨3273241,3576721⟩,
  ⟨3273187,3576672⟩,
  ⟨3273133,3576624⟩,
  ⟨3273079,3576576⟩,
  ⟨3273025,3576527⟩,
  ⟨3272972,3576479⟩,
  ⟨3272918,3576431⟩,
  ⟨3272864,3576383⟩,
  ⟨3272810,3576334⟩,
  ⟨3272756,3576286⟩,
  ⟨3272702,3576238⟩,
  ⟨3272648,3576190⟩,
  ⟨3272594,3576141⟩,
  ⟨3272540,3576093⟩,
  ⟨3272487,3576045⟩,
  ⟨3272433,3575997⟩,
  ⟨3272379,3575948⟩,
  ⟨3272325,3575900⟩
]

theorem screenA121100Block10816_10848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10816 screenA121100Boundary10848 screenA121100Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10816 screenA121100Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10848_10880 : List CellEndpoint := [
  ⟨3272271,3575852⟩,
  ⟨3272217,3575804⟩,
  ⟨3272163,3575755⟩,
  ⟨3272110,3575707⟩,
  ⟨3272056,3575659⟩,
  ⟨3272002,3575611⟩,
  ⟨3271948,3575563⟩,
  ⟨3271894,3575514⟩,
  ⟨3271840,3575466⟩,
  ⟨3271787,3575418⟩,
  ⟨3271733,3575370⟩,
  ⟨3271679,3575322⟩,
  ⟨3271625,3575273⟩,
  ⟨3271571,3575225⟩,
  ⟨3271518,3575177⟩,
  ⟨3271464,3575129⟩,
  ⟨3271410,3575081⟩,
  ⟨3271356,3575033⟩,
  ⟨3271302,3574984⟩,
  ⟨3271249,3574936⟩,
  ⟨3271195,3574888⟩,
  ⟨3271141,3574840⟩,
  ⟨3271087,3574792⟩,
  ⟨3271033,3574744⟩,
  ⟨3270980,3574696⟩,
  ⟨3270926,3574647⟩,
  ⟨3270872,3574599⟩,
  ⟨3270818,3574551⟩,
  ⟨3270765,3574503⟩,
  ⟨3270711,3574455⟩,
  ⟨3270657,3574407⟩,
  ⟨3270603,3574359⟩
]

theorem screenA121100Block10848_10880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10848 screenA121100Boundary10880 screenA121100Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10848 screenA121100Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10880_10912 : List CellEndpoint := [
  ⟨3270550,3574311⟩,
  ⟨3270496,3574263⟩,
  ⟨3270442,3574214⟩,
  ⟨3270388,3574166⟩,
  ⟨3270335,3574118⟩,
  ⟨3270281,3574070⟩,
  ⟨3270227,3574022⟩,
  ⟨3270174,3573974⟩,
  ⟨3270120,3573926⟩,
  ⟨3270066,3573878⟩,
  ⟨3270013,3573830⟩,
  ⟨3269959,3573782⟩,
  ⟨3269905,3573734⟩,
  ⟨3269851,3573686⟩,
  ⟨3269798,3573638⟩,
  ⟨3269744,3573590⟩,
  ⟨3269690,3573541⟩,
  ⟨3269637,3573493⟩,
  ⟨3269583,3573445⟩,
  ⟨3269529,3573397⟩,
  ⟨3269476,3573349⟩,
  ⟨3269422,3573301⟩,
  ⟨3269368,3573253⟩,
  ⟨3269315,3573205⟩,
  ⟨3269261,3573157⟩,
  ⟨3269207,3573109⟩,
  ⟨3269154,3573061⟩,
  ⟨3269100,3573013⟩,
  ⟨3269047,3572965⟩,
  ⟨3268993,3572917⟩,
  ⟨3268939,3572869⟩,
  ⟨3268886,3572821⟩
]

theorem screenA121100Block10880_10912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10880 screenA121100Boundary10912 screenA121100Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10880 screenA121100Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10912_10944 : List CellEndpoint := [
  ⟨3268832,3572773⟩,
  ⟨3268779,3572725⟩,
  ⟨3268725,3572677⟩,
  ⟨3268671,3572629⟩,
  ⟨3268618,3572581⟩,
  ⟨3268564,3572533⟩,
  ⟨3268511,3572486⟩,
  ⟨3268457,3572438⟩,
  ⟨3268403,3572390⟩,
  ⟨3268350,3572342⟩,
  ⟨3268296,3572294⟩,
  ⟨3268243,3572246⟩,
  ⟨3268189,3572198⟩,
  ⟨3268136,3572150⟩,
  ⟨3268082,3572102⟩,
  ⟨3268028,3572054⟩,
  ⟨3267975,3572006⟩,
  ⟨3267921,3571958⟩,
  ⟨3267868,3571910⟩,
  ⟨3267814,3571862⟩,
  ⟨3267761,3571815⟩,
  ⟨3267707,3571767⟩,
  ⟨3267654,3571719⟩,
  ⟨3267600,3571671⟩,
  ⟨3267547,3571623⟩,
  ⟨3267493,3571575⟩,
  ⟨3267439,3571527⟩,
  ⟨3267386,3571479⟩,
  ⟨3267332,3571431⟩,
  ⟨3267279,3571384⟩,
  ⟨3267225,3571336⟩,
  ⟨3267172,3571288⟩
]

theorem screenA121100Block10912_10944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10912 screenA121100Boundary10944 screenA121100Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10912 screenA121100Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10944_10976 : List CellEndpoint := [
  ⟨3267118,3571240⟩,
  ⟨3267065,3571192⟩,
  ⟨3267011,3571144⟩,
  ⟨3266958,3571096⟩,
  ⟨3266904,3571049⟩,
  ⟨3266851,3571001⟩,
  ⟨3266797,3570953⟩,
  ⟨3266744,3570905⟩,
  ⟨3266691,3570857⟩,
  ⟨3266637,3570809⟩,
  ⟨3266584,3570762⟩,
  ⟨3266530,3570714⟩,
  ⟨3266477,3570666⟩,
  ⟨3266423,3570618⟩,
  ⟨3266370,3570570⟩,
  ⟨3266316,3570523⟩,
  ⟨3266263,3570475⟩,
  ⟨3266209,3570427⟩,
  ⟨3266156,3570379⟩,
  ⟨3266103,3570331⟩,
  ⟨3266049,3570284⟩,
  ⟨3265996,3570236⟩,
  ⟨3265942,3570188⟩,
  ⟨3265889,3570140⟩,
  ⟨3265835,3570092⟩,
  ⟨3265782,3570045⟩,
  ⟨3265729,3569997⟩,
  ⟨3265675,3569949⟩,
  ⟨3265622,3569901⟩,
  ⟨3265568,3569854⟩,
  ⟨3265515,3569806⟩,
  ⟨3265462,3569758⟩
]

theorem screenA121100Block10944_10976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10944 screenA121100Boundary10976 screenA121100Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10944 screenA121100Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10976_11008 : List CellEndpoint := [
  ⟨3265408,3569710⟩,
  ⟨3265355,3569663⟩,
  ⟨3265302,3569615⟩,
  ⟨3265248,3569567⟩,
  ⟨3265195,3569520⟩,
  ⟨3265141,3569472⟩,
  ⟨3265088,3569424⟩,
  ⟨3265035,3569376⟩,
  ⟨3264981,3569329⟩,
  ⟨3264928,3569281⟩,
  ⟨3264875,3569233⟩,
  ⟨3264821,3569186⟩,
  ⟨3264768,3569138⟩,
  ⟨3264715,3569090⟩,
  ⟨3264661,3569043⟩,
  ⟨3264608,3568995⟩,
  ⟨3264555,3568947⟩,
  ⟨3264501,3568900⟩,
  ⟨3264448,3568852⟩,
  ⟨3264395,3568804⟩,
  ⟨3264341,3568757⟩,
  ⟨3264288,3568709⟩,
  ⟨3264235,3568661⟩,
  ⟨3264182,3568614⟩,
  ⟨3264128,3568566⟩,
  ⟨3264075,3568518⟩,
  ⟨3264022,3568471⟩,
  ⟨3263968,3568423⟩,
  ⟨3263915,3568375⟩,
  ⟨3263862,3568328⟩,
  ⟨3263809,3568280⟩,
  ⟨3263755,3568232⟩
]

theorem screenA121100Block10976_11008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10976 screenA121100Boundary11008 screenA121100Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10976 screenA121100Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11008_11040 : List CellEndpoint := [
  ⟨3263702,3568185⟩,
  ⟨3263649,3568137⟩,
  ⟨3263596,3568090⟩,
  ⟨3263542,3568042⟩,
  ⟨3263489,3567994⟩,
  ⟨3263436,3567947⟩,
  ⟨3263383,3567899⟩,
  ⟨3263329,3567852⟩,
  ⟨3263276,3567804⟩,
  ⟨3263223,3567756⟩,
  ⟨3263170,3567709⟩,
  ⟨3263117,3567661⟩,
  ⟨3263063,3567614⟩,
  ⟨3263010,3567566⟩,
  ⟨3262957,3567519⟩,
  ⟨3262904,3567471⟩,
  ⟨3262850,3567424⟩,
  ⟨3262797,3567376⟩,
  ⟨3262744,3567328⟩,
  ⟨3262691,3567281⟩,
  ⟨3262638,3567233⟩,
  ⟨3262585,3567186⟩,
  ⟨3262531,3567138⟩,
  ⟨3262478,3567091⟩,
  ⟨3262425,3567043⟩,
  ⟨3262372,3566996⟩,
  ⟨3262319,3566948⟩,
  ⟨3262266,3566901⟩,
  ⟨3262212,3566853⟩,
  ⟨3262159,3566806⟩,
  ⟨3262106,3566758⟩,
  ⟨3262053,3566711⟩
]

theorem screenA121100Block11008_11040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11008 screenA121100Boundary11040 screenA121100Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11008 screenA121100Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11040_11072 : List CellEndpoint := [
  ⟨3262000,3566663⟩,
  ⟨3261947,3566616⟩,
  ⟨3261894,3566568⟩,
  ⟨3261840,3566521⟩,
  ⟨3261787,3566473⟩,
  ⟨3261734,3566426⟩,
  ⟨3261681,3566378⟩,
  ⟨3261628,3566331⟩,
  ⟨3261575,3566283⟩,
  ⟨3261522,3566236⟩,
  ⟨3261469,3566188⟩,
  ⟨3261416,3566141⟩,
  ⟨3261362,3566093⟩,
  ⟨3261309,3566046⟩,
  ⟨3261256,3565999⟩,
  ⟨3261203,3565951⟩,
  ⟨3261150,3565904⟩,
  ⟨3261097,3565856⟩,
  ⟨3261044,3565809⟩,
  ⟨3260991,3565761⟩,
  ⟨3260938,3565714⟩,
  ⟨3260885,3565667⟩,
  ⟨3260832,3565619⟩,
  ⟨3260778,3565572⟩,
  ⟨3260725,3565524⟩,
  ⟨3260672,3565477⟩,
  ⟨3260619,3565430⟩,
  ⟨3260566,3565382⟩,
  ⟨3260513,3565335⟩,
  ⟨3260460,3565287⟩,
  ⟨3260407,3565240⟩,
  ⟨3260354,3565193⟩
]

theorem screenA121100Block11040_11072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11040 screenA121100Boundary11072 screenA121100Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11040 screenA121100Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11072_11104 : List CellEndpoint := [
  ⟨3260301,3565145⟩,
  ⟨3260248,3565098⟩,
  ⟨3260195,3565050⟩,
  ⟨3260142,3565003⟩,
  ⟨3260089,3564956⟩,
  ⟨3260036,3564908⟩,
  ⟨3259983,3564861⟩,
  ⟨3259930,3564814⟩,
  ⟨3259877,3564766⟩,
  ⟨3259824,3564719⟩,
  ⟨3259771,3564672⟩,
  ⟨3259718,3564624⟩,
  ⟨3259665,3564577⟩,
  ⟨3259612,3564530⟩,
  ⟨3259559,3564482⟩,
  ⟨3259506,3564435⟩,
  ⟨3259453,3564388⟩,
  ⟨3259400,3564340⟩,
  ⟨3259347,3564293⟩,
  ⟨3259294,3564246⟩,
  ⟨3259241,3564198⟩,
  ⟨3259188,3564151⟩,
  ⟨3259135,3564104⟩,
  ⟨3259082,3564057⟩,
  ⟨3259029,3564009⟩,
  ⟨3258976,3563962⟩,
  ⟨3258923,3563915⟩,
  ⟨3258870,3563867⟩,
  ⟨3258818,3563820⟩,
  ⟨3258765,3563773⟩,
  ⟨3258712,3563726⟩,
  ⟨3258659,3563678⟩
]

theorem screenA121100Block11072_11104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11072 screenA121100Boundary11104 screenA121100Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11072 screenA121100Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11104_11136 : List CellEndpoint := [
  ⟨3258606,3563631⟩,
  ⟨3258553,3563584⟩,
  ⟨3258500,3563537⟩,
  ⟨3258447,3563489⟩,
  ⟨3258394,3563442⟩,
  ⟨3258341,3563395⟩,
  ⟨3258288,3563348⟩,
  ⟨3258236,3563300⟩,
  ⟨3258183,3563253⟩,
  ⟨3258130,3563206⟩,
  ⟨3258077,3563159⟩,
  ⟨3258024,3563112⟩,
  ⟨3257971,3563064⟩,
  ⟨3257918,3563017⟩,
  ⟨3257865,3562970⟩,
  ⟨3257813,3562923⟩,
  ⟨3257760,3562875⟩,
  ⟨3257707,3562828⟩,
  ⟨3257654,3562781⟩,
  ⟨3257601,3562734⟩,
  ⟨3257548,3562687⟩,
  ⟨3257496,3562640⟩,
  ⟨3257443,3562592⟩,
  ⟨3257390,3562545⟩,
  ⟨3257337,3562498⟩,
  ⟨3257284,3562451⟩,
  ⟨3257231,3562404⟩,
  ⟨3257179,3562357⟩,
  ⟨3257126,3562309⟩,
  ⟨3257073,3562262⟩,
  ⟨3257020,3562215⟩,
  ⟨3256967,3562168⟩
]

theorem screenA121100Block11104_11136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11104 screenA121100Boundary11136 screenA121100Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11104 screenA121100Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11136_11168 : List CellEndpoint := [
  ⟨3256915,3562121⟩,
  ⟨3256862,3562074⟩,
  ⟨3256809,3562027⟩,
  ⟨3256756,3561979⟩,
  ⟨3256703,3561932⟩,
  ⟨3256651,3561885⟩,
  ⟨3256598,3561838⟩,
  ⟨3256545,3561791⟩,
  ⟨3256492,3561744⟩,
  ⟨3256440,3561697⟩,
  ⟨3256387,3561650⟩,
  ⟨3256334,3561602⟩,
  ⟨3256281,3561555⟩,
  ⟨3256229,3561508⟩,
  ⟨3256176,3561461⟩,
  ⟨3256123,3561414⟩,
  ⟨3256070,3561367⟩,
  ⟨3256018,3561320⟩,
  ⟨3255965,3561273⟩,
  ⟨3255912,3561226⟩,
  ⟨3255859,3561179⟩,
  ⟨3255807,3561132⟩,
  ⟨3255754,3561085⟩,
  ⟨3255701,3561038⟩,
  ⟨3255649,3560991⟩,
  ⟨3255596,3560943⟩,
  ⟨3255543,3560896⟩,
  ⟨3255490,3560849⟩,
  ⟨3255438,3560802⟩,
  ⟨3255385,3560755⟩,
  ⟨3255332,3560708⟩,
  ⟨3255280,3560661⟩
]

theorem screenA121100Block11136_11168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11136 screenA121100Boundary11168 screenA121100Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11136 screenA121100Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11168_11200 : List CellEndpoint := [
  ⟨3255227,3560614⟩,
  ⟨3255174,3560567⟩,
  ⟨3255122,3560520⟩,
  ⟨3255069,3560473⟩,
  ⟨3255016,3560426⟩,
  ⟨3254964,3560379⟩,
  ⟨3254911,3560332⟩,
  ⟨3254858,3560285⟩,
  ⟨3254806,3560238⟩,
  ⟨3254753,3560191⟩,
  ⟨3254700,3560144⟩,
  ⟨3254648,3560097⟩,
  ⟨3254595,3560050⟩,
  ⟨3254542,3560003⟩,
  ⟨3254490,3559956⟩,
  ⟨3254437,3559909⟩,
  ⟨3254385,3559862⟩,
  ⟨3254332,3559815⟩,
  ⟨3254279,3559768⟩,
  ⟨3254227,3559722⟩,
  ⟨3254174,3559675⟩,
  ⟨3254121,3559628⟩,
  ⟨3254069,3559581⟩,
  ⟨3254016,3559534⟩,
  ⟨3253964,3559487⟩,
  ⟨3253911,3559440⟩,
  ⟨3253858,3559393⟩,
  ⟨3253806,3559346⟩,
  ⟨3253753,3559299⟩,
  ⟨3253701,3559252⟩,
  ⟨3253648,3559205⟩,
  ⟨3253595,3559158⟩
]

theorem screenA121100Block11168_11200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11168 screenA121100Boundary11200 screenA121100Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11168 screenA121100Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11200_11232 : List CellEndpoint := [
  ⟨3253543,3559111⟩,
  ⟨3253490,3559065⟩,
  ⟨3253438,3559018⟩,
  ⟨3253385,3558971⟩,
  ⟨3253333,3558924⟩,
  ⟨3253280,3558877⟩,
  ⟨3253228,3558830⟩,
  ⟨3253175,3558783⟩,
  ⟨3253122,3558736⟩,
  ⟨3253070,3558689⟩,
  ⟨3253017,3558643⟩,
  ⟨3252965,3558596⟩,
  ⟨3252912,3558549⟩,
  ⟨3252860,3558502⟩,
  ⟨3252807,3558455⟩,
  ⟨3252755,3558408⟩,
  ⟨3252702,3558361⟩,
  ⟨3252650,3558315⟩,
  ⟨3252597,3558268⟩,
  ⟨3252545,3558221⟩,
  ⟨3252492,3558174⟩,
  ⟨3252440,3558127⟩,
  ⟨3252387,3558080⟩,
  ⟨3252335,3558034⟩,
  ⟨3252282,3557987⟩,
  ⟨3252230,3557940⟩,
  ⟨3252177,3557893⟩,
  ⟨3252125,3557846⟩,
  ⟨3252072,3557800⟩,
  ⟨3252020,3557753⟩,
  ⟨3251967,3557706⟩,
  ⟨3251915,3557659⟩
]

theorem screenA121100Block11200_11232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11200 screenA121100Boundary11232 screenA121100Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11200 screenA121100Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11232_11264 : List CellEndpoint := [
  ⟨3251862,3557612⟩,
  ⟨3251810,3557566⟩,
  ⟨3251758,3557519⟩,
  ⟨3251705,3557472⟩,
  ⟨3251653,3557425⟩,
  ⟨3251600,3557379⟩,
  ⟨3251548,3557332⟩,
  ⟨3251495,3557285⟩,
  ⟨3251443,3557238⟩,
  ⟨3251391,3557191⟩,
  ⟨3251338,3557145⟩,
  ⟨3251286,3557098⟩,
  ⟨3251233,3557051⟩,
  ⟨3251181,3557004⟩,
  ⟨3251128,3556958⟩,
  ⟨3251076,3556911⟩,
  ⟨3251024,3556864⟩,
  ⟨3250971,3556818⟩,
  ⟨3250919,3556771⟩,
  ⟨3250866,3556724⟩,
  ⟨3250814,3556677⟩,
  ⟨3250762,3556631⟩,
  ⟨3250709,3556584⟩,
  ⟨3250657,3556537⟩,
  ⟨3250605,3556491⟩,
  ⟨3250552,3556444⟩,
  ⟨3250500,3556397⟩,
  ⟨3250447,3556350⟩,
  ⟨3250395,3556304⟩,
  ⟨3250343,3556257⟩,
  ⟨3250290,3556210⟩,
  ⟨3250238,3556164⟩
]

theorem screenA121100Block11232_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11232 screenA121100Boundary11264 screenA121100Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11232 screenA121100Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10752_10816 : List CellEndpoint := screenA121100Rows10752_10784++screenA121100Rows10784_10816
theorem screenA121100Block10752_10816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10752 screenA121100Boundary10816 screenA121100Rows10752_10816 :=
  screenA121100Block10752_10784.append screenA121100Block10784_10816

def screenA121100Rows10816_10880 : List CellEndpoint := screenA121100Rows10816_10848++screenA121100Rows10848_10880
theorem screenA121100Block10816_10880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10816 screenA121100Boundary10880 screenA121100Rows10816_10880 :=
  screenA121100Block10816_10848.append screenA121100Block10848_10880

def screenA121100Rows10752_10880 : List CellEndpoint := screenA121100Rows10752_10816++screenA121100Rows10816_10880
theorem screenA121100Block10752_10880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10752 screenA121100Boundary10880 screenA121100Rows10752_10880 :=
  screenA121100Block10752_10816.append screenA121100Block10816_10880

def screenA121100Rows10880_10944 : List CellEndpoint := screenA121100Rows10880_10912++screenA121100Rows10912_10944
theorem screenA121100Block10880_10944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10880 screenA121100Boundary10944 screenA121100Rows10880_10944 :=
  screenA121100Block10880_10912.append screenA121100Block10912_10944

def screenA121100Rows10944_11008 : List CellEndpoint := screenA121100Rows10944_10976++screenA121100Rows10976_11008
theorem screenA121100Block10944_11008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10944 screenA121100Boundary11008 screenA121100Rows10944_11008 :=
  screenA121100Block10944_10976.append screenA121100Block10976_11008

def screenA121100Rows10880_11008 : List CellEndpoint := screenA121100Rows10880_10944++screenA121100Rows10944_11008
theorem screenA121100Block10880_11008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10880 screenA121100Boundary11008 screenA121100Rows10880_11008 :=
  screenA121100Block10880_10944.append screenA121100Block10944_11008

def screenA121100Rows10752_11008 : List CellEndpoint := screenA121100Rows10752_10880++screenA121100Rows10880_11008
theorem screenA121100Block10752_11008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10752 screenA121100Boundary11008 screenA121100Rows10752_11008 :=
  screenA121100Block10752_10880.append screenA121100Block10880_11008

def screenA121100Rows11008_11072 : List CellEndpoint := screenA121100Rows11008_11040++screenA121100Rows11040_11072
theorem screenA121100Block11008_11072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11008 screenA121100Boundary11072 screenA121100Rows11008_11072 :=
  screenA121100Block11008_11040.append screenA121100Block11040_11072

def screenA121100Rows11072_11136 : List CellEndpoint := screenA121100Rows11072_11104++screenA121100Rows11104_11136
theorem screenA121100Block11072_11136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11072 screenA121100Boundary11136 screenA121100Rows11072_11136 :=
  screenA121100Block11072_11104.append screenA121100Block11104_11136

def screenA121100Rows11008_11136 : List CellEndpoint := screenA121100Rows11008_11072++screenA121100Rows11072_11136
theorem screenA121100Block11008_11136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11008 screenA121100Boundary11136 screenA121100Rows11008_11136 :=
  screenA121100Block11008_11072.append screenA121100Block11072_11136

def screenA121100Rows11136_11200 : List CellEndpoint := screenA121100Rows11136_11168++screenA121100Rows11168_11200
theorem screenA121100Block11136_11200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11136 screenA121100Boundary11200 screenA121100Rows11136_11200 :=
  screenA121100Block11136_11168.append screenA121100Block11168_11200

def screenA121100Rows11200_11264 : List CellEndpoint := screenA121100Rows11200_11232++screenA121100Rows11232_11264
theorem screenA121100Block11200_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11200 screenA121100Boundary11264 screenA121100Rows11200_11264 :=
  screenA121100Block11200_11232.append screenA121100Block11232_11264

def screenA121100Rows11136_11264 : List CellEndpoint := screenA121100Rows11136_11200++screenA121100Rows11200_11264
theorem screenA121100Block11136_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11136 screenA121100Boundary11264 screenA121100Rows11136_11264 :=
  screenA121100Block11136_11200.append screenA121100Block11200_11264

def screenA121100Rows11008_11264 : List CellEndpoint := screenA121100Rows11008_11136++screenA121100Rows11136_11264
theorem screenA121100Block11008_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11008 screenA121100Boundary11264 screenA121100Rows11008_11264 :=
  screenA121100Block11008_11136.append screenA121100Block11136_11264

def screenA121100Rows10752_11264 : List CellEndpoint := screenA121100Rows10752_11008++screenA121100Rows11008_11264
theorem screenA121100Block10752_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10752 screenA121100Boundary11264 screenA121100Rows10752_11264 :=
  screenA121100Block10752_11008.append screenA121100Block11008_11264

end V8.RealModel.ScreenGrid
