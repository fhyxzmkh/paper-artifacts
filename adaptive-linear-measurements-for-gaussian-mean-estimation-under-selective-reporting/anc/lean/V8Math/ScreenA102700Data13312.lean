import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows13312_13344 : List CellEndpoint := [
  ⟨3096456,3418602⟩,
  ⟨3096409,3418562⟩,
  ⟨3096362,3418521⟩,
  ⟨3096315,3418480⟩,
  ⟨3096268,3418439⟩,
  ⟨3096221,3418398⟩,
  ⟨3096174,3418357⟩,
  ⟨3096127,3418316⟩,
  ⟨3096080,3418275⟩,
  ⟨3096033,3418235⟩,
  ⟨3095986,3418194⟩,
  ⟨3095939,3418153⟩,
  ⟨3095892,3418112⟩,
  ⟨3095845,3418071⟩,
  ⟨3095798,3418030⟩,
  ⟨3095751,3417989⟩,
  ⟨3095704,3417949⟩,
  ⟨3095657,3417908⟩,
  ⟨3095610,3417867⟩,
  ⟨3095564,3417826⟩,
  ⟨3095517,3417785⟩,
  ⟨3095470,3417744⟩,
  ⟨3095423,3417704⟩,
  ⟨3095376,3417663⟩,
  ⟨3095329,3417622⟩,
  ⟨3095282,3417581⟩,
  ⟨3095235,3417540⟩,
  ⟨3095188,3417500⟩,
  ⟨3095141,3417459⟩,
  ⟨3095094,3417418⟩,
  ⟨3095047,3417377⟩,
  ⟨3095000,3417336⟩
]

theorem screenA102700Block13312_13344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13312 screenA102700Boundary13344 screenA102700Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13312 screenA102700Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13344_13376 : List CellEndpoint := [
  ⟨3094954,3417295⟩,
  ⟨3094907,3417255⟩,
  ⟨3094860,3417214⟩,
  ⟨3094813,3417173⟩,
  ⟨3094766,3417132⟩,
  ⟨3094719,3417092⟩,
  ⟨3094672,3417051⟩,
  ⟨3094625,3417010⟩,
  ⟨3094578,3416969⟩,
  ⟨3094531,3416928⟩,
  ⟨3094485,3416888⟩,
  ⟨3094438,3416847⟩,
  ⟨3094391,3416806⟩,
  ⟨3094344,3416765⟩,
  ⟨3094297,3416725⟩,
  ⟨3094250,3416684⟩,
  ⟨3094203,3416643⟩,
  ⟨3094156,3416602⟩,
  ⟨3094110,3416562⟩,
  ⟨3094063,3416521⟩,
  ⟨3094016,3416480⟩,
  ⟨3093969,3416439⟩,
  ⟨3093922,3416399⟩,
  ⟨3093875,3416358⟩,
  ⟨3093828,3416317⟩,
  ⟨3093782,3416276⟩,
  ⟨3093735,3416236⟩,
  ⟨3093688,3416195⟩,
  ⟨3093641,3416154⟩,
  ⟨3093594,3416113⟩,
  ⟨3093547,3416073⟩,
  ⟨3093501,3416032⟩
]

theorem screenA102700Block13344_13376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13344 screenA102700Boundary13376 screenA102700Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13344 screenA102700Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13376_13408 : List CellEndpoint := [
  ⟨3093454,3415991⟩,
  ⟨3093407,3415951⟩,
  ⟨3093360,3415910⟩,
  ⟨3093313,3415869⟩,
  ⟨3093266,3415828⟩,
  ⟨3093220,3415788⟩,
  ⟨3093173,3415747⟩,
  ⟨3093126,3415706⟩,
  ⟨3093079,3415666⟩,
  ⟨3093032,3415625⟩,
  ⟨3092986,3415584⟩,
  ⟨3092939,3415543⟩,
  ⟨3092892,3415503⟩,
  ⟨3092845,3415462⟩,
  ⟨3092798,3415421⟩,
  ⟨3092752,3415381⟩,
  ⟨3092705,3415340⟩,
  ⟨3092658,3415299⟩,
  ⟨3092611,3415259⟩,
  ⟨3092565,3415218⟩,
  ⟨3092518,3415177⟩,
  ⟨3092471,3415137⟩,
  ⟨3092424,3415096⟩,
  ⟨3092377,3415055⟩,
  ⟨3092331,3415015⟩,
  ⟨3092284,3414974⟩,
  ⟨3092237,3414933⟩,
  ⟨3092190,3414893⟩,
  ⟨3092144,3414852⟩,
  ⟨3092097,3414812⟩,
  ⟨3092050,3414771⟩,
  ⟨3092003,3414730⟩
]

theorem screenA102700Block13376_13408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13376 screenA102700Boundary13408 screenA102700Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13376 screenA102700Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13408_13440 : List CellEndpoint := [
  ⟨3091957,3414690⟩,
  ⟨3091910,3414649⟩,
  ⟨3091863,3414608⟩,
  ⟨3091816,3414568⟩,
  ⟨3091770,3414527⟩,
  ⟨3091723,3414486⟩,
  ⟨3091676,3414446⟩,
  ⟨3091629,3414405⟩,
  ⟨3091583,3414365⟩,
  ⟨3091536,3414324⟩,
  ⟨3091489,3414283⟩,
  ⟨3091443,3414243⟩,
  ⟨3091396,3414202⟩,
  ⟨3091349,3414162⟩,
  ⟨3091302,3414121⟩,
  ⟨3091256,3414080⟩,
  ⟨3091209,3414040⟩,
  ⟨3091162,3413999⟩,
  ⟨3091116,3413959⟩,
  ⟨3091069,3413918⟩,
  ⟨3091022,3413877⟩,
  ⟨3090976,3413837⟩,
  ⟨3090929,3413796⟩,
  ⟨3090882,3413756⟩,
  ⟨3090835,3413715⟩,
  ⟨3090789,3413675⟩,
  ⟨3090742,3413634⟩,
  ⟨3090695,3413593⟩,
  ⟨3090649,3413553⟩,
  ⟨3090602,3413512⟩,
  ⟨3090555,3413472⟩,
  ⟨3090509,3413431⟩
]

theorem screenA102700Block13408_13440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13408 screenA102700Boundary13440 screenA102700Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13408 screenA102700Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13440_13472 : List CellEndpoint := [
  ⟨3090462,3413391⟩,
  ⟨3090415,3413350⟩,
  ⟨3090369,3413310⟩,
  ⟨3090322,3413269⟩,
  ⟨3090275,3413229⟩,
  ⟨3090229,3413188⟩,
  ⟨3090182,3413147⟩,
  ⟨3090136,3413107⟩,
  ⟨3090089,3413066⟩,
  ⟨3090042,3413026⟩,
  ⟨3089996,3412985⟩,
  ⟨3089949,3412945⟩,
  ⟨3089902,3412904⟩,
  ⟨3089856,3412864⟩,
  ⟨3089809,3412823⟩,
  ⟨3089762,3412783⟩,
  ⟨3089716,3412742⟩,
  ⟨3089669,3412702⟩,
  ⟨3089623,3412661⟩,
  ⟨3089576,3412621⟩,
  ⟨3089529,3412580⟩,
  ⟨3089483,3412540⟩,
  ⟨3089436,3412499⟩,
  ⟨3089390,3412459⟩,
  ⟨3089343,3412418⟩,
  ⟨3089296,3412378⟩,
  ⟨3089250,3412337⟩,
  ⟨3089203,3412297⟩,
  ⟨3089157,3412256⟩,
  ⟨3089110,3412216⟩,
  ⟨3089063,3412175⟩,
  ⟨3089017,3412135⟩
]

theorem screenA102700Block13440_13472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13440 screenA102700Boundary13472 screenA102700Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13440 screenA102700Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13472_13504 : List CellEndpoint := [
  ⟨3088970,3412094⟩,
  ⟨3088924,3412054⟩,
  ⟨3088877,3412014⟩,
  ⟨3088830,3411973⟩,
  ⟨3088784,3411933⟩,
  ⟨3088737,3411892⟩,
  ⟨3088691,3411852⟩,
  ⟨3088644,3411811⟩,
  ⟨3088598,3411771⟩,
  ⟨3088551,3411730⟩,
  ⟨3088504,3411690⟩,
  ⟨3088458,3411649⟩,
  ⟨3088411,3411609⟩,
  ⟨3088365,3411569⟩,
  ⟨3088318,3411528⟩,
  ⟨3088272,3411488⟩,
  ⟨3088225,3411447⟩,
  ⟨3088179,3411407⟩,
  ⟨3088132,3411366⟩,
  ⟨3088086,3411326⟩,
  ⟨3088039,3411286⟩,
  ⟨3087992,3411245⟩,
  ⟨3087946,3411205⟩,
  ⟨3087899,3411164⟩,
  ⟨3087853,3411124⟩,
  ⟨3087806,3411084⟩,
  ⟨3087760,3411043⟩,
  ⟨3087713,3411003⟩,
  ⟨3087667,3410962⟩,
  ⟨3087620,3410922⟩,
  ⟨3087574,3410882⟩,
  ⟨3087527,3410841⟩
]

theorem screenA102700Block13472_13504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13472 screenA102700Boundary13504 screenA102700Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13472 screenA102700Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13504_13536 : List CellEndpoint := [
  ⟨3087481,3410801⟩,
  ⟨3087434,3410760⟩,
  ⟨3087388,3410720⟩,
  ⟨3087341,3410680⟩,
  ⟨3087295,3410639⟩,
  ⟨3087248,3410599⟩,
  ⟨3087202,3410559⟩,
  ⟨3087155,3410518⟩,
  ⟨3087109,3410478⟩,
  ⟨3087062,3410437⟩,
  ⟨3087016,3410397⟩,
  ⟨3086969,3410357⟩,
  ⟨3086923,3410316⟩,
  ⟨3086876,3410276⟩,
  ⟨3086830,3410236⟩,
  ⟨3086783,3410195⟩,
  ⟨3086737,3410155⟩,
  ⟨3086690,3410115⟩,
  ⟨3086644,3410074⟩,
  ⟨3086597,3410034⟩,
  ⟨3086551,3409994⟩,
  ⟨3086505,3409953⟩,
  ⟨3086458,3409913⟩,
  ⟨3086412,3409873⟩,
  ⟨3086365,3409832⟩,
  ⟨3086319,3409792⟩,
  ⟨3086272,3409752⟩,
  ⟨3086226,3409711⟩,
  ⟨3086179,3409671⟩,
  ⟨3086133,3409631⟩,
  ⟨3086087,3409590⟩,
  ⟨3086040,3409550⟩
]

theorem screenA102700Block13504_13536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13504 screenA102700Boundary13536 screenA102700Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13504 screenA102700Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13536_13568 : List CellEndpoint := [
  ⟨3085994,3409510⟩,
  ⟨3085947,3409470⟩,
  ⟨3085901,3409429⟩,
  ⟨3085854,3409389⟩,
  ⟨3085808,3409349⟩,
  ⟨3085762,3409308⟩,
  ⟨3085715,3409268⟩,
  ⟨3085669,3409228⟩,
  ⟨3085622,3409188⟩,
  ⟨3085576,3409147⟩,
  ⟨3085529,3409107⟩,
  ⟨3085483,3409067⟩,
  ⟨3085437,3409026⟩,
  ⟨3085390,3408986⟩,
  ⟨3085344,3408946⟩,
  ⟨3085298,3408906⟩,
  ⟨3085251,3408865⟩,
  ⟨3085205,3408825⟩,
  ⟨3085158,3408785⟩,
  ⟨3085112,3408745⟩,
  ⟨3085066,3408704⟩,
  ⟨3085019,3408664⟩,
  ⟨3084973,3408624⟩,
  ⟨3084926,3408584⟩,
  ⟨3084880,3408543⟩,
  ⟨3084834,3408503⟩,
  ⟨3084787,3408463⟩,
  ⟨3084741,3408423⟩,
  ⟨3084695,3408382⟩,
  ⟨3084648,3408342⟩,
  ⟨3084602,3408302⟩,
  ⟨3084556,3408262⟩
]

theorem screenA102700Block13536_13568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13536 screenA102700Boundary13568 screenA102700Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13536 screenA102700Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13568_13600 : List CellEndpoint := [
  ⟨3084509,3408221⟩,
  ⟨3084463,3408181⟩,
  ⟨3084417,3408141⟩,
  ⟨3084370,3408101⟩,
  ⟨3084324,3408061⟩,
  ⟨3084278,3408020⟩,
  ⟨3084231,3407980⟩,
  ⟨3084185,3407940⟩,
  ⟨3084139,3407900⟩,
  ⟨3084092,3407860⟩,
  ⟨3084046,3407819⟩,
  ⟨3084000,3407779⟩,
  ⟨3083953,3407739⟩,
  ⟨3083907,3407699⟩,
  ⟨3083861,3407659⟩,
  ⟨3083814,3407618⟩,
  ⟨3083768,3407578⟩,
  ⟨3083722,3407538⟩,
  ⟨3083675,3407498⟩,
  ⟨3083629,3407458⟩,
  ⟨3083583,3407418⟩,
  ⟨3083536,3407377⟩,
  ⟨3083490,3407337⟩,
  ⟨3083444,3407297⟩,
  ⟨3083398,3407257⟩,
  ⟨3083351,3407217⟩,
  ⟨3083305,3407177⟩,
  ⟨3083259,3407136⟩,
  ⟨3083212,3407096⟩,
  ⟨3083166,3407056⟩,
  ⟨3083120,3407016⟩,
  ⟨3083074,3406976⟩
]

theorem screenA102700Block13568_13600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13568 screenA102700Boundary13600 screenA102700Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13568 screenA102700Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13600_13632 : List CellEndpoint := [
  ⟨3083027,3406936⟩,
  ⟨3082981,3406896⟩,
  ⟨3082935,3406855⟩,
  ⟨3082888,3406815⟩,
  ⟨3082842,3406775⟩,
  ⟨3082796,3406735⟩,
  ⟨3082750,3406695⟩,
  ⟨3082703,3406655⟩,
  ⟨3082657,3406615⟩,
  ⟨3082611,3406575⟩,
  ⟨3082565,3406534⟩,
  ⟨3082518,3406494⟩,
  ⟨3082472,3406454⟩,
  ⟨3082426,3406414⟩,
  ⟨3082380,3406374⟩,
  ⟨3082334,3406334⟩,
  ⟨3082287,3406294⟩,
  ⟨3082241,3406254⟩,
  ⟨3082195,3406214⟩,
  ⟨3082149,3406174⟩,
  ⟨3082102,3406133⟩,
  ⟨3082056,3406093⟩,
  ⟨3082010,3406053⟩,
  ⟨3081964,3406013⟩,
  ⟨3081918,3405973⟩,
  ⟨3081871,3405933⟩,
  ⟨3081825,3405893⟩,
  ⟨3081779,3405853⟩,
  ⟨3081733,3405813⟩,
  ⟨3081686,3405773⟩,
  ⟨3081640,3405733⟩,
  ⟨3081594,3405693⟩
]

theorem screenA102700Block13600_13632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13600 screenA102700Boundary13632 screenA102700Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13600 screenA102700Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13632_13664 : List CellEndpoint := [
  ⟨3081548,3405653⟩,
  ⟨3081502,3405613⟩,
  ⟨3081455,3405572⟩,
  ⟨3081409,3405532⟩,
  ⟨3081363,3405492⟩,
  ⟨3081317,3405452⟩,
  ⟨3081271,3405412⟩,
  ⟨3081225,3405372⟩,
  ⟨3081178,3405332⟩,
  ⟨3081132,3405292⟩,
  ⟨3081086,3405252⟩,
  ⟨3081040,3405212⟩,
  ⟨3080994,3405172⟩,
  ⟨3080948,3405132⟩,
  ⟨3080901,3405092⟩,
  ⟨3080855,3405052⟩,
  ⟨3080809,3405012⟩,
  ⟨3080763,3404972⟩,
  ⟨3080717,3404932⟩,
  ⟨3080671,3404892⟩,
  ⟨3080625,3404852⟩,
  ⟨3080578,3404812⟩,
  ⟨3080532,3404772⟩,
  ⟨3080486,3404732⟩,
  ⟨3080440,3404692⟩,
  ⟨3080394,3404652⟩,
  ⟨3080348,3404612⟩,
  ⟨3080302,3404572⟩,
  ⟨3080255,3404532⟩,
  ⟨3080209,3404492⟩,
  ⟨3080163,3404452⟩,
  ⟨3080117,3404412⟩
]

theorem screenA102700Block13632_13664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13632 screenA102700Boundary13664 screenA102700Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13632 screenA102700Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13664_13696 : List CellEndpoint := [
  ⟨3080071,3404372⟩,
  ⟨3080025,3404332⟩,
  ⟨3079979,3404292⟩,
  ⟨3079933,3404252⟩,
  ⟨3079886,3404212⟩,
  ⟨3079840,3404172⟩,
  ⟨3079794,3404132⟩,
  ⟨3079748,3404092⟩,
  ⟨3079702,3404052⟩,
  ⟨3079656,3404012⟩,
  ⟨3079610,3403972⟩,
  ⟨3079564,3403932⟩,
  ⟨3079518,3403892⟩,
  ⟨3079472,3403853⟩,
  ⟨3079425,3403813⟩,
  ⟨3079379,3403773⟩,
  ⟨3079333,3403733⟩,
  ⟨3079287,3403693⟩,
  ⟨3079241,3403653⟩,
  ⟨3079195,3403613⟩,
  ⟨3079149,3403573⟩,
  ⟨3079103,3403533⟩,
  ⟨3079057,3403493⟩,
  ⟨3079011,3403453⟩,
  ⟨3078965,3403413⟩,
  ⟨3078919,3403373⟩,
  ⟨3078873,3403333⟩,
  ⟨3078827,3403294⟩,
  ⟨3078781,3403254⟩,
  ⟨3078735,3403214⟩,
  ⟨3078688,3403174⟩,
  ⟨3078642,3403134⟩
]

theorem screenA102700Block13664_13696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13664 screenA102700Boundary13696 screenA102700Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13664 screenA102700Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13696_13728 : List CellEndpoint := [
  ⟨3078596,3403094⟩,
  ⟨3078550,3403054⟩,
  ⟨3078504,3403014⟩,
  ⟨3078458,3402974⟩,
  ⟨3078412,3402934⟩,
  ⟨3078366,3402895⟩,
  ⟨3078320,3402855⟩,
  ⟨3078274,3402815⟩,
  ⟨3078228,3402775⟩,
  ⟨3078182,3402735⟩,
  ⟨3078136,3402695⟩,
  ⟨3078090,3402655⟩,
  ⟨3078044,3402615⟩,
  ⟨3077998,3402576⟩,
  ⟨3077952,3402536⟩,
  ⟨3077906,3402496⟩,
  ⟨3077860,3402456⟩,
  ⟨3077814,3402416⟩,
  ⟨3077768,3402376⟩,
  ⟨3077722,3402336⟩,
  ⟨3077676,3402297⟩,
  ⟨3077630,3402257⟩,
  ⟨3077584,3402217⟩,
  ⟨3077538,3402177⟩,
  ⟨3077492,3402137⟩,
  ⟨3077446,3402097⟩,
  ⟨3077400,3402058⟩,
  ⟨3077354,3402018⟩,
  ⟨3077308,3401978⟩,
  ⟨3077262,3401938⟩,
  ⟨3077216,3401898⟩,
  ⟨3077170,3401858⟩
]

theorem screenA102700Block13696_13728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13696 screenA102700Boundary13728 screenA102700Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13696 screenA102700Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13728_13760 : List CellEndpoint := [
  ⟨3077124,3401819⟩,
  ⟨3077078,3401779⟩,
  ⟨3077032,3401739⟩,
  ⟨3076986,3401699⟩,
  ⟨3076940,3401659⟩,
  ⟨3076894,3401620⟩,
  ⟨3076849,3401580⟩,
  ⟨3076803,3401540⟩,
  ⟨3076757,3401500⟩,
  ⟨3076711,3401460⟩,
  ⟨3076665,3401421⟩,
  ⟨3076619,3401381⟩,
  ⟨3076573,3401341⟩,
  ⟨3076527,3401301⟩,
  ⟨3076481,3401261⟩,
  ⟨3076435,3401222⟩,
  ⟨3076389,3401182⟩,
  ⟨3076343,3401142⟩,
  ⟨3076297,3401102⟩,
  ⟨3076251,3401063⟩,
  ⟨3076205,3401023⟩,
  ⟨3076160,3400983⟩,
  ⟨3076114,3400943⟩,
  ⟨3076068,3400903⟩,
  ⟨3076022,3400864⟩,
  ⟨3075976,3400824⟩,
  ⟨3075930,3400784⟩,
  ⟨3075884,3400744⟩,
  ⟨3075838,3400705⟩,
  ⟨3075792,3400665⟩,
  ⟨3075746,3400625⟩,
  ⟨3075701,3400585⟩
]

theorem screenA102700Block13728_13760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13728 screenA102700Boundary13760 screenA102700Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13728 screenA102700Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13760_13792 : List CellEndpoint := [
  ⟨3075655,3400546⟩,
  ⟨3075609,3400506⟩,
  ⟨3075563,3400466⟩,
  ⟨3075517,3400427⟩,
  ⟨3075471,3400387⟩,
  ⟨3075425,3400347⟩,
  ⟨3075379,3400307⟩,
  ⟨3075333,3400268⟩,
  ⟨3075288,3400228⟩,
  ⟨3075242,3400188⟩,
  ⟨3075196,3400148⟩,
  ⟨3075150,3400109⟩,
  ⟨3075104,3400069⟩,
  ⟨3075058,3400029⟩,
  ⟨3075012,3399990⟩,
  ⟨3074967,3399950⟩,
  ⟨3074921,3399910⟩,
  ⟨3074875,3399871⟩,
  ⟨3074829,3399831⟩,
  ⟨3074783,3399791⟩,
  ⟨3074737,3399751⟩,
  ⟨3074692,3399712⟩,
  ⟨3074646,3399672⟩,
  ⟨3074600,3399632⟩,
  ⟨3074554,3399593⟩,
  ⟨3074508,3399553⟩,
  ⟨3074462,3399513⟩,
  ⟨3074417,3399474⟩,
  ⟨3074371,3399434⟩,
  ⟨3074325,3399394⟩,
  ⟨3074279,3399355⟩,
  ⟨3074233,3399315⟩
]

theorem screenA102700Block13760_13792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13760 screenA102700Boundary13792 screenA102700Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13760 screenA102700Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13792_13824 : List CellEndpoint := [
  ⟨3074187,3399275⟩,
  ⟨3074142,3399236⟩,
  ⟨3074096,3399196⟩,
  ⟨3074050,3399156⟩,
  ⟨3074004,3399117⟩,
  ⟨3073958,3399077⟩,
  ⟨3073913,3399037⟩,
  ⟨3073867,3398998⟩,
  ⟨3073821,3398958⟩,
  ⟨3073775,3398919⟩,
  ⟨3073730,3398879⟩,
  ⟨3073684,3398839⟩,
  ⟨3073638,3398800⟩,
  ⟨3073592,3398760⟩,
  ⟨3073546,3398720⟩,
  ⟨3073501,3398681⟩,
  ⟨3073455,3398641⟩,
  ⟨3073409,3398602⟩,
  ⟨3073363,3398562⟩,
  ⟨3073318,3398522⟩,
  ⟨3073272,3398483⟩,
  ⟨3073226,3398443⟩,
  ⟨3073180,3398403⟩,
  ⟨3073135,3398364⟩,
  ⟨3073089,3398324⟩,
  ⟨3073043,3398285⟩,
  ⟨3072997,3398245⟩,
  ⟨3072952,3398205⟩,
  ⟨3072906,3398166⟩,
  ⟨3072860,3398126⟩,
  ⟨3072814,3398087⟩,
  ⟨3072769,3398047⟩
]

theorem screenA102700Block13792_13824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13792 screenA102700Boundary13824 screenA102700Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13792 screenA102700Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13312_13376 : List CellEndpoint := screenA102700Rows13312_13344++screenA102700Rows13344_13376
theorem screenA102700Block13312_13376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13312 screenA102700Boundary13376 screenA102700Rows13312_13376 :=
  screenA102700Block13312_13344.append screenA102700Block13344_13376

def screenA102700Rows13376_13440 : List CellEndpoint := screenA102700Rows13376_13408++screenA102700Rows13408_13440
theorem screenA102700Block13376_13440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13376 screenA102700Boundary13440 screenA102700Rows13376_13440 :=
  screenA102700Block13376_13408.append screenA102700Block13408_13440

def screenA102700Rows13312_13440 : List CellEndpoint := screenA102700Rows13312_13376++screenA102700Rows13376_13440
theorem screenA102700Block13312_13440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13312 screenA102700Boundary13440 screenA102700Rows13312_13440 :=
  screenA102700Block13312_13376.append screenA102700Block13376_13440

def screenA102700Rows13440_13504 : List CellEndpoint := screenA102700Rows13440_13472++screenA102700Rows13472_13504
theorem screenA102700Block13440_13504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13440 screenA102700Boundary13504 screenA102700Rows13440_13504 :=
  screenA102700Block13440_13472.append screenA102700Block13472_13504

def screenA102700Rows13504_13568 : List CellEndpoint := screenA102700Rows13504_13536++screenA102700Rows13536_13568
theorem screenA102700Block13504_13568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13504 screenA102700Boundary13568 screenA102700Rows13504_13568 :=
  screenA102700Block13504_13536.append screenA102700Block13536_13568

def screenA102700Rows13440_13568 : List CellEndpoint := screenA102700Rows13440_13504++screenA102700Rows13504_13568
theorem screenA102700Block13440_13568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13440 screenA102700Boundary13568 screenA102700Rows13440_13568 :=
  screenA102700Block13440_13504.append screenA102700Block13504_13568

def screenA102700Rows13312_13568 : List CellEndpoint := screenA102700Rows13312_13440++screenA102700Rows13440_13568
theorem screenA102700Block13312_13568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13312 screenA102700Boundary13568 screenA102700Rows13312_13568 :=
  screenA102700Block13312_13440.append screenA102700Block13440_13568

def screenA102700Rows13568_13632 : List CellEndpoint := screenA102700Rows13568_13600++screenA102700Rows13600_13632
theorem screenA102700Block13568_13632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13568 screenA102700Boundary13632 screenA102700Rows13568_13632 :=
  screenA102700Block13568_13600.append screenA102700Block13600_13632

def screenA102700Rows13632_13696 : List CellEndpoint := screenA102700Rows13632_13664++screenA102700Rows13664_13696
theorem screenA102700Block13632_13696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13632 screenA102700Boundary13696 screenA102700Rows13632_13696 :=
  screenA102700Block13632_13664.append screenA102700Block13664_13696

def screenA102700Rows13568_13696 : List CellEndpoint := screenA102700Rows13568_13632++screenA102700Rows13632_13696
theorem screenA102700Block13568_13696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13568 screenA102700Boundary13696 screenA102700Rows13568_13696 :=
  screenA102700Block13568_13632.append screenA102700Block13632_13696

def screenA102700Rows13696_13760 : List CellEndpoint := screenA102700Rows13696_13728++screenA102700Rows13728_13760
theorem screenA102700Block13696_13760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13696 screenA102700Boundary13760 screenA102700Rows13696_13760 :=
  screenA102700Block13696_13728.append screenA102700Block13728_13760

def screenA102700Rows13760_13824 : List CellEndpoint := screenA102700Rows13760_13792++screenA102700Rows13792_13824
theorem screenA102700Block13760_13824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13760 screenA102700Boundary13824 screenA102700Rows13760_13824 :=
  screenA102700Block13760_13792.append screenA102700Block13792_13824

def screenA102700Rows13696_13824 : List CellEndpoint := screenA102700Rows13696_13760++screenA102700Rows13760_13824
theorem screenA102700Block13696_13824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13696 screenA102700Boundary13824 screenA102700Rows13696_13824 :=
  screenA102700Block13696_13760.append screenA102700Block13760_13824

def screenA102700Rows13568_13824 : List CellEndpoint := screenA102700Rows13568_13696++screenA102700Rows13696_13824
theorem screenA102700Block13568_13824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13568 screenA102700Boundary13824 screenA102700Rows13568_13824 :=
  screenA102700Block13568_13696.append screenA102700Block13696_13824

def screenA102700Rows13312_13824 : List CellEndpoint := screenA102700Rows13312_13568++screenA102700Rows13568_13824
theorem screenA102700Block13312_13824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13312 screenA102700Boundary13824 screenA102700Rows13312_13824 :=
  screenA102700Block13312_13568.append screenA102700Block13568_13824

end V8.RealModel.ScreenGrid
