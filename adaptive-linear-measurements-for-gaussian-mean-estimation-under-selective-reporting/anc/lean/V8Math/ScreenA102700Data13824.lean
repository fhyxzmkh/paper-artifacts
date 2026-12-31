import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows13824_13856 : List CellEndpoint := [
  ⟨3072723,3398008⟩,
  ⟨3072677,3397968⟩,
  ⟨3072631,3397928⟩,
  ⟨3072586,3397889⟩,
  ⟨3072540,3397849⟩,
  ⟨3072494,3397810⟩,
  ⟨3072448,3397770⟩,
  ⟨3072403,3397731⟩,
  ⟨3072357,3397691⟩,
  ⟨3072311,3397651⟩,
  ⟨3072266,3397612⟩,
  ⟨3072220,3397572⟩,
  ⟨3072174,3397533⟩,
  ⟨3072128,3397493⟩,
  ⟨3072083,3397454⟩,
  ⟨3072037,3397414⟩,
  ⟨3071991,3397375⟩,
  ⟨3071946,3397335⟩,
  ⟨3071900,3397296⟩,
  ⟨3071854,3397256⟩,
  ⟨3071808,3397216⟩,
  ⟨3071763,3397177⟩,
  ⟨3071717,3397137⟩,
  ⟨3071671,3397098⟩,
  ⟨3071626,3397058⟩,
  ⟨3071580,3397019⟩,
  ⟨3071534,3396979⟩,
  ⟨3071489,3396940⟩,
  ⟨3071443,3396900⟩,
  ⟨3071397,3396861⟩,
  ⟨3071352,3396821⟩,
  ⟨3071306,3396782⟩
]

theorem screenA102700Block13824_13856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13824 screenA102700Boundary13856 screenA102700Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13824 screenA102700Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13856_13888 : List CellEndpoint := [
  ⟨3071260,3396742⟩,
  ⟨3071215,3396703⟩,
  ⟨3071169,3396663⟩,
  ⟨3071123,3396624⟩,
  ⟨3071078,3396584⟩,
  ⟨3071032,3396545⟩,
  ⟨3070986,3396505⟩,
  ⟨3070941,3396466⟩,
  ⟨3070895,3396426⟩,
  ⟨3070849,3396387⟩,
  ⟨3070804,3396347⟩,
  ⟨3070758,3396308⟩,
  ⟨3070713,3396268⟩,
  ⟨3070667,3396229⟩,
  ⟨3070621,3396190⟩,
  ⟨3070576,3396150⟩,
  ⟨3070530,3396111⟩,
  ⟨3070484,3396071⟩,
  ⟨3070439,3396032⟩,
  ⟨3070393,3395992⟩,
  ⟨3070348,3395953⟩,
  ⟨3070302,3395913⟩,
  ⟨3070256,3395874⟩,
  ⟨3070211,3395834⟩,
  ⟨3070165,3395795⟩,
  ⟨3070119,3395756⟩,
  ⟨3070074,3395716⟩,
  ⟨3070028,3395677⟩,
  ⟨3069983,3395637⟩,
  ⟨3069937,3395598⟩,
  ⟨3069891,3395558⟩,
  ⟨3069846,3395519⟩
]

theorem screenA102700Block13856_13888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13856 screenA102700Boundary13888 screenA102700Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13856 screenA102700Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13888_13920 : List CellEndpoint := [
  ⟨3069800,3395480⟩,
  ⟨3069755,3395440⟩,
  ⟨3069709,3395401⟩,
  ⟨3069664,3395361⟩,
  ⟨3069618,3395322⟩,
  ⟨3069572,3395282⟩,
  ⟨3069527,3395243⟩,
  ⟨3069481,3395204⟩,
  ⟨3069436,3395164⟩,
  ⟨3069390,3395125⟩,
  ⟨3069345,3395085⟩,
  ⟨3069299,3395046⟩,
  ⟨3069253,3395007⟩,
  ⟨3069208,3394967⟩,
  ⟨3069162,3394928⟩,
  ⟨3069117,3394888⟩,
  ⟨3069071,3394849⟩,
  ⟨3069026,3394810⟩,
  ⟨3068980,3394770⟩,
  ⟨3068935,3394731⟩,
  ⟨3068889,3394692⟩,
  ⟨3068844,3394652⟩,
  ⟨3068798,3394613⟩,
  ⟨3068752,3394573⟩,
  ⟨3068707,3394534⟩,
  ⟨3068661,3394495⟩,
  ⟨3068616,3394455⟩,
  ⟨3068570,3394416⟩,
  ⟨3068525,3394377⟩,
  ⟨3068479,3394337⟩,
  ⟨3068434,3394298⟩,
  ⟨3068388,3394259⟩
]

theorem screenA102700Block13888_13920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13888 screenA102700Boundary13920 screenA102700Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13888 screenA102700Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13920_13952 : List CellEndpoint := [
  ⟨3068343,3394219⟩,
  ⟨3068297,3394180⟩,
  ⟨3068252,3394141⟩,
  ⟨3068206,3394101⟩,
  ⟨3068161,3394062⟩,
  ⟨3068115,3394023⟩,
  ⟨3068070,3393983⟩,
  ⟨3068024,3393944⟩,
  ⟨3067979,3393905⟩,
  ⟨3067933,3393865⟩,
  ⟨3067888,3393826⟩,
  ⟨3067842,3393787⟩,
  ⟨3067797,3393747⟩,
  ⟨3067751,3393708⟩,
  ⟨3067706,3393669⟩,
  ⟨3067660,3393629⟩,
  ⟨3067615,3393590⟩,
  ⟨3067570,3393551⟩,
  ⟨3067524,3393511⟩,
  ⟨3067479,3393472⟩,
  ⟨3067433,3393433⟩,
  ⟨3067388,3393394⟩,
  ⟨3067342,3393354⟩,
  ⟨3067297,3393315⟩,
  ⟨3067251,3393276⟩,
  ⟨3067206,3393236⟩,
  ⟨3067160,3393197⟩,
  ⟨3067115,3393158⟩,
  ⟨3067069,3393119⟩,
  ⟨3067024,3393079⟩,
  ⟨3066979,3393040⟩,
  ⟨3066933,3393001⟩
]

theorem screenA102700Block13920_13952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13920 screenA102700Boundary13952 screenA102700Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13920 screenA102700Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13952_13984 : List CellEndpoint := [
  ⟨3066888,3392961⟩,
  ⟨3066842,3392922⟩,
  ⟨3066797,3392883⟩,
  ⟨3066751,3392844⟩,
  ⟨3066706,3392804⟩,
  ⟨3066661,3392765⟩,
  ⟨3066615,3392726⟩,
  ⟨3066570,3392687⟩,
  ⟨3066524,3392647⟩,
  ⟨3066479,3392608⟩,
  ⟨3066433,3392569⟩,
  ⟨3066388,3392530⟩,
  ⟨3066343,3392490⟩,
  ⟨3066297,3392451⟩,
  ⟨3066252,3392412⟩,
  ⟨3066206,3392373⟩,
  ⟨3066161,3392333⟩,
  ⟨3066116,3392294⟩,
  ⟨3066070,3392255⟩,
  ⟨3066025,3392216⟩,
  ⟨3065979,3392177⟩,
  ⟨3065934,3392137⟩,
  ⟨3065889,3392098⟩,
  ⟨3065843,3392059⟩,
  ⟨3065798,3392020⟩,
  ⟨3065752,3391981⟩,
  ⟨3065707,3391941⟩,
  ⟨3065662,3391902⟩,
  ⟨3065616,3391863⟩,
  ⟨3065571,3391824⟩,
  ⟨3065526,3391784⟩,
  ⟨3065480,3391745⟩
]

theorem screenA102700Block13952_13984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13952 screenA102700Boundary13984 screenA102700Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13952 screenA102700Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13984_14016 : List CellEndpoint := [
  ⟨3065435,3391706⟩,
  ⟨3065389,3391667⟩,
  ⟨3065344,3391628⟩,
  ⟨3065299,3391589⟩,
  ⟨3065253,3391549⟩,
  ⟨3065208,3391510⟩,
  ⟨3065163,3391471⟩,
  ⟨3065117,3391432⟩,
  ⟨3065072,3391393⟩,
  ⟨3065027,3391353⟩,
  ⟨3064981,3391314⟩,
  ⟨3064936,3391275⟩,
  ⟨3064891,3391236⟩,
  ⟨3064845,3391197⟩,
  ⟨3064800,3391158⟩,
  ⟨3064755,3391119⟩,
  ⟨3064709,3391079⟩,
  ⟨3064664,3391040⟩,
  ⟨3064619,3391001⟩,
  ⟨3064573,3390962⟩,
  ⟨3064528,3390923⟩,
  ⟨3064483,3390884⟩,
  ⟨3064437,3390845⟩,
  ⟨3064392,3390805⟩,
  ⟨3064347,3390766⟩,
  ⟨3064301,3390727⟩,
  ⟨3064256,3390688⟩,
  ⟨3064211,3390649⟩,
  ⟨3064165,3390610⟩,
  ⟨3064120,3390571⟩,
  ⟨3064075,3390531⟩,
  ⟨3064030,3390492⟩
]

theorem screenA102700Block13984_14016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13984 screenA102700Boundary14016 screenA102700Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13984 screenA102700Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14016_14048 : List CellEndpoint := [
  ⟨3063984,3390453⟩,
  ⟨3063939,3390414⟩,
  ⟨3063894,3390375⟩,
  ⟨3063848,3390336⟩,
  ⟨3063803,3390297⟩,
  ⟨3063758,3390258⟩,
  ⟨3063713,3390219⟩,
  ⟨3063667,3390180⟩,
  ⟨3063622,3390140⟩,
  ⟨3063577,3390101⟩,
  ⟨3063531,3390062⟩,
  ⟨3063486,3390023⟩,
  ⟨3063441,3389984⟩,
  ⟨3063396,3389945⟩,
  ⟨3063350,3389906⟩,
  ⟨3063305,3389867⟩,
  ⟨3063260,3389828⟩,
  ⟨3063215,3389789⟩,
  ⟨3063169,3389750⟩,
  ⟨3063124,3389711⟩,
  ⟨3063079,3389671⟩,
  ⟨3063034,3389632⟩,
  ⟨3062988,3389593⟩,
  ⟨3062943,3389554⟩,
  ⟨3062898,3389515⟩,
  ⟨3062853,3389476⟩,
  ⟨3062807,3389437⟩,
  ⟨3062762,3389398⟩,
  ⟨3062717,3389359⟩,
  ⟨3062672,3389320⟩,
  ⟨3062627,3389281⟩,
  ⟨3062581,3389242⟩
]

theorem screenA102700Block14016_14048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14016 screenA102700Boundary14048 screenA102700Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14016 screenA102700Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14048_14080 : List CellEndpoint := [
  ⟨3062536,3389203⟩,
  ⟨3062491,3389164⟩,
  ⟨3062446,3389125⟩,
  ⟨3062401,3389086⟩,
  ⟨3062355,3389047⟩,
  ⟨3062310,3389008⟩,
  ⟨3062265,3388969⟩,
  ⟨3062220,3388930⟩,
  ⟨3062174,3388891⟩,
  ⟨3062129,3388852⟩,
  ⟨3062084,3388813⟩,
  ⟨3062039,3388774⟩,
  ⟨3061994,3388735⟩,
  ⟨3061949,3388696⟩,
  ⟨3061903,3388657⟩,
  ⟨3061858,3388618⟩,
  ⟨3061813,3388579⟩,
  ⟨3061768,3388540⟩,
  ⟨3061723,3388501⟩,
  ⟨3061677,3388462⟩,
  ⟨3061632,3388423⟩,
  ⟨3061587,3388384⟩,
  ⟨3061542,3388345⟩,
  ⟨3061497,3388306⟩,
  ⟨3061452,3388267⟩,
  ⟨3061406,3388228⟩,
  ⟨3061361,3388189⟩,
  ⟨3061316,3388150⟩,
  ⟨3061271,3388111⟩,
  ⟨3061226,3388072⟩,
  ⟨3061181,3388033⟩,
  ⟨3061135,3387994⟩
]

theorem screenA102700Block14048_14080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14048 screenA102700Boundary14080 screenA102700Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14048 screenA102700Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14080_14112 : List CellEndpoint := [
  ⟨3061090,3387955⟩,
  ⟨3061045,3387916⟩,
  ⟨3061000,3387877⟩,
  ⟨3060955,3387838⟩,
  ⟨3060910,3387799⟩,
  ⟨3060865,3387760⟩,
  ⟨3060819,3387721⟩,
  ⟨3060774,3387682⟩,
  ⟨3060729,3387643⟩,
  ⟨3060684,3387604⟩,
  ⟨3060639,3387565⟩,
  ⟨3060594,3387526⟩,
  ⟨3060549,3387488⟩,
  ⟨3060504,3387449⟩,
  ⟨3060459,3387410⟩,
  ⟨3060413,3387371⟩,
  ⟨3060368,3387332⟩,
  ⟨3060323,3387293⟩,
  ⟨3060278,3387254⟩,
  ⟨3060233,3387215⟩,
  ⟨3060188,3387176⟩,
  ⟨3060143,3387137⟩,
  ⟨3060098,3387098⟩,
  ⟨3060053,3387059⟩,
  ⟨3060008,3387021⟩,
  ⟨3059962,3386982⟩,
  ⟨3059917,3386943⟩,
  ⟨3059872,3386904⟩,
  ⟨3059827,3386865⟩,
  ⟨3059782,3386826⟩,
  ⟨3059737,3386787⟩,
  ⟨3059692,3386748⟩
]

theorem screenA102700Block14080_14112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14080 screenA102700Boundary14112 screenA102700Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14080 screenA102700Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14112_14144 : List CellEndpoint := [
  ⟨3059647,3386709⟩,
  ⟨3059602,3386670⟩,
  ⟨3059557,3386632⟩,
  ⟨3059512,3386593⟩,
  ⟨3059467,3386554⟩,
  ⟨3059422,3386515⟩,
  ⟨3059377,3386476⟩,
  ⟨3059331,3386437⟩,
  ⟨3059286,3386398⟩,
  ⟨3059241,3386360⟩,
  ⟨3059196,3386321⟩,
  ⟨3059151,3386282⟩,
  ⟨3059106,3386243⟩,
  ⟨3059061,3386204⟩,
  ⟨3059016,3386165⟩,
  ⟨3058971,3386126⟩,
  ⟨3058926,3386088⟩,
  ⟨3058881,3386049⟩,
  ⟨3058836,3386010⟩,
  ⟨3058791,3385971⟩,
  ⟨3058746,3385932⟩,
  ⟨3058701,3385893⟩,
  ⟨3058656,3385854⟩,
  ⟨3058611,3385816⟩,
  ⟨3058566,3385777⟩,
  ⟨3058521,3385738⟩,
  ⟨3058476,3385699⟩,
  ⟨3058431,3385660⟩,
  ⟨3058386,3385622⟩,
  ⟨3058341,3385583⟩,
  ⟨3058296,3385544⟩,
  ⟨3058251,3385505⟩
]

theorem screenA102700Block14112_14144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14112 screenA102700Boundary14144 screenA102700Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14112 screenA102700Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14144_14176 : List CellEndpoint := [
  ⟨3058206,3385466⟩,
  ⟨3058161,3385427⟩,
  ⟨3058116,3385389⟩,
  ⟨3058071,3385350⟩,
  ⟨3058026,3385311⟩,
  ⟨3057981,3385272⟩,
  ⟨3057936,3385233⟩,
  ⟨3057891,3385195⟩,
  ⟨3057846,3385156⟩,
  ⟨3057801,3385117⟩,
  ⟨3057756,3385078⟩,
  ⟨3057711,3385040⟩,
  ⟨3057666,3385001⟩,
  ⟨3057621,3384962⟩,
  ⟨3057576,3384923⟩,
  ⟨3057531,3384884⟩,
  ⟨3057486,3384846⟩,
  ⟨3057441,3384807⟩,
  ⟨3057396,3384768⟩,
  ⟨3057351,3384729⟩,
  ⟨3057306,3384691⟩,
  ⟨3057261,3384652⟩,
  ⟨3057216,3384613⟩,
  ⟨3057171,3384574⟩,
  ⟨3057126,3384536⟩,
  ⟨3057081,3384497⟩,
  ⟨3057036,3384458⟩,
  ⟨3056992,3384419⟩,
  ⟨3056947,3384381⟩,
  ⟨3056902,3384342⟩,
  ⟨3056857,3384303⟩,
  ⟨3056812,3384264⟩
]

theorem screenA102700Block14144_14176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14144 screenA102700Boundary14176 screenA102700Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14144 screenA102700Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14176_14208 : List CellEndpoint := [
  ⟨3056767,3384226⟩,
  ⟨3056722,3384187⟩,
  ⟨3056677,3384148⟩,
  ⟨3056632,3384109⟩,
  ⟨3056587,3384071⟩,
  ⟨3056542,3384032⟩,
  ⟨3056497,3383993⟩,
  ⟨3056452,3383955⟩,
  ⟨3056407,3383916⟩,
  ⟨3056363,3383877⟩,
  ⟨3056318,3383838⟩,
  ⟨3056273,3383800⟩,
  ⟨3056228,3383761⟩,
  ⟨3056183,3383722⟩,
  ⟨3056138,3383684⟩,
  ⟨3056093,3383645⟩,
  ⟨3056048,3383606⟩,
  ⟨3056003,3383567⟩,
  ⟨3055958,3383529⟩,
  ⟨3055914,3383490⟩,
  ⟨3055869,3383451⟩,
  ⟨3055824,3383413⟩,
  ⟨3055779,3383374⟩,
  ⟨3055734,3383335⟩,
  ⟨3055689,3383297⟩,
  ⟨3055644,3383258⟩,
  ⟨3055599,3383219⟩,
  ⟨3055555,3383181⟩,
  ⟨3055510,3383142⟩,
  ⟨3055465,3383103⟩,
  ⟨3055420,3383065⟩,
  ⟨3055375,3383026⟩
]

theorem screenA102700Block14176_14208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14176 screenA102700Boundary14208 screenA102700Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14176 screenA102700Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14208_14240 : List CellEndpoint := [
  ⟨3055330,3382987⟩,
  ⟨3055285,3382949⟩,
  ⟨3055240,3382910⟩,
  ⟨3055196,3382871⟩,
  ⟨3055151,3382833⟩,
  ⟨3055106,3382794⟩,
  ⟨3055061,3382755⟩,
  ⟨3055016,3382717⟩,
  ⟨3054971,3382678⟩,
  ⟨3054927,3382639⟩,
  ⟨3054882,3382601⟩,
  ⟨3054837,3382562⟩,
  ⟨3054792,3382524⟩,
  ⟨3054747,3382485⟩,
  ⟨3054702,3382446⟩,
  ⟨3054658,3382408⟩,
  ⟨3054613,3382369⟩,
  ⟨3054568,3382330⟩,
  ⟨3054523,3382292⟩,
  ⟨3054478,3382253⟩,
  ⟨3054434,3382215⟩,
  ⟨3054389,3382176⟩,
  ⟨3054344,3382137⟩,
  ⟨3054299,3382099⟩,
  ⟨3054254,3382060⟩,
  ⟨3054209,3382022⟩,
  ⟨3054165,3381983⟩,
  ⟨3054120,3381944⟩,
  ⟨3054075,3381906⟩,
  ⟨3054030,3381867⟩,
  ⟨3053986,3381829⟩,
  ⟨3053941,3381790⟩
]

theorem screenA102700Block14208_14240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14208 screenA102700Boundary14240 screenA102700Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14208 screenA102700Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14240_14272 : List CellEndpoint := [
  ⟨3053896,3381751⟩,
  ⟨3053851,3381713⟩,
  ⟨3053806,3381674⟩,
  ⟨3053762,3381636⟩,
  ⟨3053717,3381597⟩,
  ⟨3053672,3381558⟩,
  ⟨3053627,3381520⟩,
  ⟨3053582,3381481⟩,
  ⟨3053538,3381443⟩,
  ⟨3053493,3381404⟩,
  ⟨3053448,3381366⟩,
  ⟨3053403,3381327⟩,
  ⟨3053359,3381289⟩,
  ⟨3053314,3381250⟩,
  ⟨3053269,3381211⟩,
  ⟨3053224,3381173⟩,
  ⟨3053180,3381134⟩,
  ⟨3053135,3381096⟩,
  ⟨3053090,3381057⟩,
  ⟨3053045,3381019⟩,
  ⟨3053001,3380980⟩,
  ⟨3052956,3380942⟩,
  ⟨3052911,3380903⟩,
  ⟨3052866,3380865⟩,
  ⟨3052822,3380826⟩,
  ⟨3052777,3380788⟩,
  ⟨3052732,3380749⟩,
  ⟨3052688,3380710⟩,
  ⟨3052643,3380672⟩,
  ⟨3052598,3380633⟩,
  ⟨3052553,3380595⟩,
  ⟨3052509,3380556⟩
]

theorem screenA102700Block14240_14272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14240 screenA102700Boundary14272 screenA102700Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14240 screenA102700Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14272_14304 : List CellEndpoint := [
  ⟨3052464,3380518⟩,
  ⟨3052419,3380479⟩,
  ⟨3052375,3380441⟩,
  ⟨3052330,3380402⟩,
  ⟨3052285,3380364⟩,
  ⟨3052240,3380325⟩,
  ⟨3052196,3380287⟩,
  ⟨3052151,3380248⟩,
  ⟨3052106,3380210⟩,
  ⟨3052062,3380171⟩,
  ⟨3052017,3380133⟩,
  ⟨3051972,3380094⟩,
  ⟨3051928,3380056⟩,
  ⟨3051883,3380017⟩,
  ⟨3051838,3379979⟩,
  ⟨3051794,3379940⟩,
  ⟨3051749,3379902⟩,
  ⟨3051704,3379864⟩,
  ⟨3051660,3379825⟩,
  ⟨3051615,3379787⟩,
  ⟨3051570,3379748⟩,
  ⟨3051526,3379710⟩,
  ⟨3051481,3379671⟩,
  ⟨3051436,3379633⟩,
  ⟨3051392,3379594⟩,
  ⟨3051347,3379556⟩,
  ⟨3051302,3379517⟩,
  ⟨3051258,3379479⟩,
  ⟨3051213,3379440⟩,
  ⟨3051168,3379402⟩,
  ⟨3051124,3379364⟩,
  ⟨3051079,3379325⟩
]

theorem screenA102700Block14272_14304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14272 screenA102700Boundary14304 screenA102700Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14272 screenA102700Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14304_14336 : List CellEndpoint := [
  ⟨3051034,3379287⟩,
  ⟨3050990,3379248⟩,
  ⟨3050945,3379210⟩,
  ⟨3050900,3379171⟩,
  ⟨3050856,3379133⟩,
  ⟨3050811,3379095⟩,
  ⟨3050766,3379056⟩,
  ⟨3050722,3379018⟩,
  ⟨3050677,3378979⟩,
  ⟨3050632,3378941⟩,
  ⟨3050588,3378902⟩,
  ⟨3050543,3378864⟩,
  ⟨3050499,3378826⟩,
  ⟨3050454,3378787⟩,
  ⟨3050409,3378749⟩,
  ⟨3050365,3378710⟩,
  ⟨3050320,3378672⟩,
  ⟨3050276,3378634⟩,
  ⟨3050231,3378595⟩,
  ⟨3050186,3378557⟩,
  ⟨3050142,3378518⟩,
  ⟨3050097,3378480⟩,
  ⟨3050053,3378442⟩,
  ⟨3050008,3378403⟩,
  ⟨3049963,3378365⟩,
  ⟨3049919,3378327⟩,
  ⟨3049874,3378288⟩,
  ⟨3049830,3378250⟩,
  ⟨3049785,3378211⟩,
  ⟨3049740,3378173⟩,
  ⟨3049696,3378135⟩,
  ⟨3049651,3378096⟩
]

theorem screenA102700Block14304_14336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14304 screenA102700Boundary14336 screenA102700Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14304 screenA102700Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13824_13888 : List CellEndpoint := screenA102700Rows13824_13856++screenA102700Rows13856_13888
theorem screenA102700Block13824_13888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13824 screenA102700Boundary13888 screenA102700Rows13824_13888 :=
  screenA102700Block13824_13856.append screenA102700Block13856_13888

def screenA102700Rows13888_13952 : List CellEndpoint := screenA102700Rows13888_13920++screenA102700Rows13920_13952
theorem screenA102700Block13888_13952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13888 screenA102700Boundary13952 screenA102700Rows13888_13952 :=
  screenA102700Block13888_13920.append screenA102700Block13920_13952

def screenA102700Rows13824_13952 : List CellEndpoint := screenA102700Rows13824_13888++screenA102700Rows13888_13952
theorem screenA102700Block13824_13952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13824 screenA102700Boundary13952 screenA102700Rows13824_13952 :=
  screenA102700Block13824_13888.append screenA102700Block13888_13952

def screenA102700Rows13952_14016 : List CellEndpoint := screenA102700Rows13952_13984++screenA102700Rows13984_14016
theorem screenA102700Block13952_14016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13952 screenA102700Boundary14016 screenA102700Rows13952_14016 :=
  screenA102700Block13952_13984.append screenA102700Block13984_14016

def screenA102700Rows14016_14080 : List CellEndpoint := screenA102700Rows14016_14048++screenA102700Rows14048_14080
theorem screenA102700Block14016_14080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14016 screenA102700Boundary14080 screenA102700Rows14016_14080 :=
  screenA102700Block14016_14048.append screenA102700Block14048_14080

def screenA102700Rows13952_14080 : List CellEndpoint := screenA102700Rows13952_14016++screenA102700Rows14016_14080
theorem screenA102700Block13952_14080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13952 screenA102700Boundary14080 screenA102700Rows13952_14080 :=
  screenA102700Block13952_14016.append screenA102700Block14016_14080

def screenA102700Rows13824_14080 : List CellEndpoint := screenA102700Rows13824_13952++screenA102700Rows13952_14080
theorem screenA102700Block13824_14080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13824 screenA102700Boundary14080 screenA102700Rows13824_14080 :=
  screenA102700Block13824_13952.append screenA102700Block13952_14080

def screenA102700Rows14080_14144 : List CellEndpoint := screenA102700Rows14080_14112++screenA102700Rows14112_14144
theorem screenA102700Block14080_14144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14080 screenA102700Boundary14144 screenA102700Rows14080_14144 :=
  screenA102700Block14080_14112.append screenA102700Block14112_14144

def screenA102700Rows14144_14208 : List CellEndpoint := screenA102700Rows14144_14176++screenA102700Rows14176_14208
theorem screenA102700Block14144_14208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14144 screenA102700Boundary14208 screenA102700Rows14144_14208 :=
  screenA102700Block14144_14176.append screenA102700Block14176_14208

def screenA102700Rows14080_14208 : List CellEndpoint := screenA102700Rows14080_14144++screenA102700Rows14144_14208
theorem screenA102700Block14080_14208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14080 screenA102700Boundary14208 screenA102700Rows14080_14208 :=
  screenA102700Block14080_14144.append screenA102700Block14144_14208

def screenA102700Rows14208_14272 : List CellEndpoint := screenA102700Rows14208_14240++screenA102700Rows14240_14272
theorem screenA102700Block14208_14272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14208 screenA102700Boundary14272 screenA102700Rows14208_14272 :=
  screenA102700Block14208_14240.append screenA102700Block14240_14272

def screenA102700Rows14272_14336 : List CellEndpoint := screenA102700Rows14272_14304++screenA102700Rows14304_14336
theorem screenA102700Block14272_14336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14272 screenA102700Boundary14336 screenA102700Rows14272_14336 :=
  screenA102700Block14272_14304.append screenA102700Block14304_14336

def screenA102700Rows14208_14336 : List CellEndpoint := screenA102700Rows14208_14272++screenA102700Rows14272_14336
theorem screenA102700Block14208_14336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14208 screenA102700Boundary14336 screenA102700Rows14208_14336 :=
  screenA102700Block14208_14272.append screenA102700Block14272_14336

def screenA102700Rows14080_14336 : List CellEndpoint := screenA102700Rows14080_14208++screenA102700Rows14208_14336
theorem screenA102700Block14080_14336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14080 screenA102700Boundary14336 screenA102700Rows14080_14336 :=
  screenA102700Block14080_14208.append screenA102700Block14208_14336

def screenA102700Rows13824_14336 : List CellEndpoint := screenA102700Rows13824_14080++screenA102700Rows14080_14336
theorem screenA102700Block13824_14336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13824 screenA102700Boundary14336 screenA102700Rows13824_14336 :=
  screenA102700Block13824_14080.append screenA102700Block14080_14336

end V8.RealModel.ScreenGrid
