import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows15872_15904 : List CellEndpoint := [
  ⟨2983553,3321670⟩,
  ⟨2983511,3321635⟩,
  ⟨2983470,3321600⟩,
  ⟨2983428,3321564⟩,
  ⟨2983387,3321529⟩,
  ⟨2983345,3321494⟩,
  ⟨2983303,3321459⟩,
  ⟨2983262,3321424⟩,
  ⟨2983220,3321389⟩,
  ⟨2983179,3321353⟩,
  ⟨2983137,3321318⟩,
  ⟨2983096,3321283⟩,
  ⟨2983054,3321248⟩,
  ⟨2983013,3321213⟩,
  ⟨2982971,3321178⟩,
  ⟨2982930,3321143⟩,
  ⟨2982888,3321107⟩,
  ⟨2982847,3321072⟩,
  ⟨2982805,3321037⟩,
  ⟨2982764,3321002⟩,
  ⟨2982722,3320967⟩,
  ⟨2982681,3320932⟩,
  ⟨2982639,3320897⟩,
  ⟨2982598,3320862⟩,
  ⟨2982556,3320826⟩,
  ⟨2982515,3320791⟩,
  ⟨2982473,3320756⟩,
  ⟨2982432,3320721⟩,
  ⟨2982390,3320686⟩,
  ⟨2982349,3320651⟩,
  ⟨2982307,3320616⟩,
  ⟨2982266,3320581⟩
]

theorem screenA102700Block15872_15904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15872 screenA102700Boundary15904 screenA102700Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15872 screenA102700Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15904_15936 : List CellEndpoint := [
  ⟨2982224,3320546⟩,
  ⟨2982183,3320511⟩,
  ⟨2982142,3320475⟩,
  ⟨2982100,3320440⟩,
  ⟨2982059,3320405⟩,
  ⟨2982017,3320370⟩,
  ⟨2981976,3320335⟩,
  ⟨2981934,3320300⟩,
  ⟨2981893,3320265⟩,
  ⟨2981851,3320230⟩,
  ⟨2981810,3320195⟩,
  ⟨2981768,3320160⟩,
  ⟨2981727,3320125⟩,
  ⟨2981685,3320089⟩,
  ⟨2981644,3320054⟩,
  ⟨2981603,3320019⟩,
  ⟨2981561,3319984⟩,
  ⟨2981520,3319949⟩,
  ⟨2981478,3319914⟩,
  ⟨2981437,3319879⟩,
  ⟨2981395,3319844⟩,
  ⟨2981354,3319809⟩,
  ⟨2981312,3319774⟩,
  ⟨2981271,3319739⟩,
  ⟨2981230,3319704⟩,
  ⟨2981188,3319669⟩,
  ⟨2981147,3319634⟩,
  ⟨2981105,3319599⟩,
  ⟨2981064,3319563⟩,
  ⟨2981022,3319528⟩,
  ⟨2980981,3319493⟩,
  ⟨2980940,3319458⟩
]

theorem screenA102700Block15904_15936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15904 screenA102700Boundary15936 screenA102700Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15904 screenA102700Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15936_15968 : List CellEndpoint := [
  ⟨2980898,3319423⟩,
  ⟨2980857,3319388⟩,
  ⟨2980815,3319353⟩,
  ⟨2980774,3319318⟩,
  ⟨2980732,3319283⟩,
  ⟨2980691,3319248⟩,
  ⟨2980650,3319213⟩,
  ⟨2980608,3319178⟩,
  ⟨2980567,3319143⟩,
  ⟨2980525,3319108⟩,
  ⟨2980484,3319073⟩,
  ⟨2980443,3319038⟩,
  ⟨2980401,3319003⟩,
  ⟨2980360,3318968⟩,
  ⟨2980318,3318933⟩,
  ⟨2980277,3318898⟩,
  ⟨2980236,3318863⟩,
  ⟨2980194,3318828⟩,
  ⟨2980153,3318793⟩,
  ⟨2980111,3318758⟩,
  ⟨2980070,3318723⟩,
  ⟨2980029,3318688⟩,
  ⟨2979987,3318653⟩,
  ⟨2979946,3318618⟩,
  ⟨2979905,3318583⟩,
  ⟨2979863,3318548⟩,
  ⟨2979822,3318513⟩,
  ⟨2979780,3318478⟩,
  ⟨2979739,3318443⟩,
  ⟨2979698,3318408⟩,
  ⟨2979656,3318373⟩,
  ⟨2979615,3318338⟩
]

theorem screenA102700Block15936_15968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15936 screenA102700Boundary15968 screenA102700Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15936 screenA102700Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15968_16000 : List CellEndpoint := [
  ⟨2979574,3318303⟩,
  ⟨2979532,3318268⟩,
  ⟨2979491,3318233⟩,
  ⟨2979449,3318198⟩,
  ⟨2979408,3318163⟩,
  ⟨2979367,3318128⟩,
  ⟨2979325,3318093⟩,
  ⟨2979284,3318058⟩,
  ⟨2979243,3318023⟩,
  ⟨2979201,3317988⟩,
  ⟨2979160,3317953⟩,
  ⟨2979119,3317918⟩,
  ⟨2979077,3317883⟩,
  ⟨2979036,3317848⟩,
  ⟨2978995,3317813⟩,
  ⟨2978953,3317778⟩,
  ⟨2978912,3317743⟩,
  ⟨2978871,3317709⟩,
  ⟨2978829,3317674⟩,
  ⟨2978788,3317639⟩,
  ⟨2978747,3317604⟩,
  ⟨2978705,3317569⟩,
  ⟨2978664,3317534⟩,
  ⟨2978623,3317499⟩,
  ⟨2978581,3317464⟩,
  ⟨2978540,3317429⟩,
  ⟨2978499,3317394⟩,
  ⟨2978457,3317359⟩,
  ⟨2978416,3317324⟩,
  ⟨2978375,3317289⟩,
  ⟨2978333,3317254⟩,
  ⟨2978292,3317219⟩
]

theorem screenA102700Block15968_16000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15968 screenA102700Boundary16000 screenA102700Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15968 screenA102700Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16000_16032 : List CellEndpoint := [
  ⟨2978251,3317184⟩,
  ⟨2978209,3317150⟩,
  ⟨2978168,3317115⟩,
  ⟨2978127,3317080⟩,
  ⟨2978085,3317045⟩,
  ⟨2978044,3317010⟩,
  ⟨2978003,3316975⟩,
  ⟨2977962,3316940⟩,
  ⟨2977920,3316905⟩,
  ⟨2977879,3316870⟩,
  ⟨2977838,3316835⟩,
  ⟨2977796,3316800⟩,
  ⟨2977755,3316766⟩,
  ⟨2977714,3316731⟩,
  ⟨2977673,3316696⟩,
  ⟨2977631,3316661⟩,
  ⟨2977590,3316626⟩,
  ⟨2977549,3316591⟩,
  ⟨2977507,3316556⟩,
  ⟨2977466,3316521⟩,
  ⟨2977425,3316486⟩,
  ⟨2977384,3316452⟩,
  ⟨2977342,3316417⟩,
  ⟨2977301,3316382⟩,
  ⟨2977260,3316347⟩,
  ⟨2977219,3316312⟩,
  ⟨2977177,3316277⟩,
  ⟨2977136,3316242⟩,
  ⟨2977095,3316207⟩,
  ⟨2977053,3316173⟩,
  ⟨2977012,3316138⟩,
  ⟨2976971,3316103⟩
]

theorem screenA102700Block16000_16032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16000 screenA102700Boundary16032 screenA102700Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16000 screenA102700Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16032_16064 : List CellEndpoint := [
  ⟨2976930,3316068⟩,
  ⟨2976888,3316033⟩,
  ⟨2976847,3315998⟩,
  ⟨2976806,3315963⟩,
  ⟨2976765,3315928⟩,
  ⟨2976723,3315894⟩,
  ⟨2976682,3315859⟩,
  ⟨2976641,3315824⟩,
  ⟨2976600,3315789⟩,
  ⟨2976558,3315754⟩,
  ⟨2976517,3315719⟩,
  ⟨2976476,3315685⟩,
  ⟨2976435,3315650⟩,
  ⟨2976394,3315615⟩,
  ⟨2976352,3315580⟩,
  ⟨2976311,3315545⟩,
  ⟨2976270,3315510⟩,
  ⟨2976229,3315476⟩,
  ⟨2976187,3315441⟩,
  ⟨2976146,3315406⟩,
  ⟨2976105,3315371⟩,
  ⟨2976064,3315336⟩,
  ⟨2976023,3315301⟩,
  ⟨2975981,3315267⟩,
  ⟨2975940,3315232⟩,
  ⟨2975899,3315197⟩,
  ⟨2975858,3315162⟩,
  ⟨2975816,3315127⟩,
  ⟨2975775,3315092⟩,
  ⟨2975734,3315058⟩,
  ⟨2975693,3315023⟩,
  ⟨2975652,3314988⟩
]

theorem screenA102700Block16032_16064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16032 screenA102700Boundary16064 screenA102700Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16032 screenA102700Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16064_16096 : List CellEndpoint := [
  ⟨2975610,3314953⟩,
  ⟨2975569,3314918⟩,
  ⟨2975528,3314884⟩,
  ⟨2975487,3314849⟩,
  ⟨2975446,3314814⟩,
  ⟨2975404,3314779⟩,
  ⟨2975363,3314744⟩,
  ⟨2975322,3314710⟩,
  ⟨2975281,3314675⟩,
  ⟨2975240,3314640⟩,
  ⟨2975199,3314605⟩,
  ⟨2975157,3314571⟩,
  ⟨2975116,3314536⟩,
  ⟨2975075,3314501⟩,
  ⟨2975034,3314466⟩,
  ⟨2974993,3314431⟩,
  ⟨2974952,3314397⟩,
  ⟨2974910,3314362⟩,
  ⟨2974869,3314327⟩,
  ⟨2974828,3314292⟩,
  ⟨2974787,3314258⟩,
  ⟨2974746,3314223⟩,
  ⟨2974705,3314188⟩,
  ⟨2974663,3314153⟩,
  ⟨2974622,3314119⟩,
  ⟨2974581,3314084⟩,
  ⟨2974540,3314049⟩,
  ⟨2974499,3314014⟩,
  ⟨2974458,3313979⟩,
  ⟨2974417,3313945⟩,
  ⟨2974375,3313910⟩,
  ⟨2974334,3313875⟩
]

theorem screenA102700Block16064_16096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16064 screenA102700Boundary16096 screenA102700Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16064 screenA102700Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16096_16128 : List CellEndpoint := [
  ⟨2974293,3313840⟩,
  ⟨2974252,3313806⟩,
  ⟨2974211,3313771⟩,
  ⟨2974170,3313736⟩,
  ⟨2974129,3313702⟩,
  ⟨2974087,3313667⟩,
  ⟨2974046,3313632⟩,
  ⟨2974005,3313597⟩,
  ⟨2973964,3313563⟩,
  ⟨2973923,3313528⟩,
  ⟨2973882,3313493⟩,
  ⟨2973841,3313458⟩,
  ⟨2973800,3313424⟩,
  ⟨2973758,3313389⟩,
  ⟨2973717,3313354⟩,
  ⟨2973676,3313320⟩,
  ⟨2973635,3313285⟩,
  ⟨2973594,3313250⟩,
  ⟨2973553,3313215⟩,
  ⟨2973512,3313181⟩,
  ⟨2973471,3313146⟩,
  ⟨2973430,3313111⟩,
  ⟨2973389,3313077⟩,
  ⟨2973347,3313042⟩,
  ⟨2973306,3313007⟩,
  ⟨2973265,3312972⟩,
  ⟨2973224,3312938⟩,
  ⟨2973183,3312903⟩,
  ⟨2973142,3312868⟩,
  ⟨2973101,3312834⟩,
  ⟨2973060,3312799⟩,
  ⟨2973019,3312764⟩
]

theorem screenA102700Block16096_16128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16096 screenA102700Boundary16128 screenA102700Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16096 screenA102700Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16128_16160 : List CellEndpoint := [
  ⟨2972978,3312730⟩,
  ⟨2972936,3312695⟩,
  ⟨2972895,3312660⟩,
  ⟨2972854,3312626⟩,
  ⟨2972813,3312591⟩,
  ⟨2972772,3312556⟩,
  ⟨2972731,3312522⟩,
  ⟨2972690,3312487⟩,
  ⟨2972649,3312452⟩,
  ⟨2972608,3312418⟩,
  ⟨2972567,3312383⟩,
  ⟨2972526,3312348⟩,
  ⟨2972485,3312314⟩,
  ⟨2972444,3312279⟩,
  ⟨2972403,3312244⟩,
  ⟨2972361,3312210⟩,
  ⟨2972320,3312175⟩,
  ⟨2972279,3312140⟩,
  ⟨2972238,3312106⟩,
  ⟨2972197,3312071⟩,
  ⟨2972156,3312036⟩,
  ⟨2972115,3312002⟩,
  ⟨2972074,3311967⟩,
  ⟨2972033,3311932⟩,
  ⟨2971992,3311898⟩,
  ⟨2971951,3311863⟩,
  ⟨2971910,3311828⟩,
  ⟨2971869,3311794⟩,
  ⟨2971828,3311759⟩,
  ⟨2971787,3311725⟩,
  ⟨2971746,3311690⟩,
  ⟨2971705,3311655⟩
]

theorem screenA102700Block16128_16160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16128 screenA102700Boundary16160 screenA102700Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16128 screenA102700Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16160_16192 : List CellEndpoint := [
  ⟨2971664,3311621⟩,
  ⟨2971623,3311586⟩,
  ⟨2971582,3311551⟩,
  ⟨2971541,3311517⟩,
  ⟨2971499,3311482⟩,
  ⟨2971458,3311448⟩,
  ⟨2971417,3311413⟩,
  ⟨2971376,3311378⟩,
  ⟨2971335,3311344⟩,
  ⟨2971294,3311309⟩,
  ⟨2971253,3311274⟩,
  ⟨2971212,3311240⟩,
  ⟨2971171,3311205⟩,
  ⟨2971130,3311171⟩,
  ⟨2971089,3311136⟩,
  ⟨2971048,3311101⟩,
  ⟨2971007,3311067⟩,
  ⟨2970966,3311032⟩,
  ⟨2970925,3310998⟩,
  ⟨2970884,3310963⟩,
  ⟨2970843,3310928⟩,
  ⟨2970802,3310894⟩,
  ⟨2970761,3310859⟩,
  ⟨2970720,3310825⟩,
  ⟨2970679,3310790⟩,
  ⟨2970638,3310756⟩,
  ⟨2970597,3310721⟩,
  ⟨2970556,3310686⟩,
  ⟨2970515,3310652⟩,
  ⟨2970474,3310617⟩,
  ⟨2970433,3310583⟩,
  ⟨2970392,3310548⟩
]

theorem screenA102700Block16160_16192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16160 screenA102700Boundary16192 screenA102700Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16160 screenA102700Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16192_16224 : List CellEndpoint := [
  ⟨2970351,3310513⟩,
  ⟨2970310,3310479⟩,
  ⟨2970269,3310444⟩,
  ⟨2970229,3310410⟩,
  ⟨2970188,3310375⟩,
  ⟨2970147,3310341⟩,
  ⟨2970106,3310306⟩,
  ⟨2970065,3310272⟩,
  ⟨2970024,3310237⟩,
  ⟨2969983,3310202⟩,
  ⟨2969942,3310168⟩,
  ⟨2969901,3310133⟩,
  ⟨2969860,3310099⟩,
  ⟨2969819,3310064⟩,
  ⟨2969778,3310030⟩,
  ⟨2969737,3309995⟩,
  ⟨2969696,3309961⟩,
  ⟨2969655,3309926⟩,
  ⟨2969614,3309892⟩,
  ⟨2969573,3309857⟩,
  ⟨2969532,3309822⟩,
  ⟨2969491,3309788⟩,
  ⟨2969450,3309753⟩,
  ⟨2969409,3309719⟩,
  ⟨2969369,3309684⟩,
  ⟨2969328,3309650⟩,
  ⟨2969287,3309615⟩,
  ⟨2969246,3309581⟩,
  ⟨2969205,3309546⟩,
  ⟨2969164,3309512⟩,
  ⟨2969123,3309477⟩,
  ⟨2969082,3309443⟩
]

theorem screenA102700Block16192_16224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16192 screenA102700Boundary16224 screenA102700Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16192 screenA102700Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16224_16256 : List CellEndpoint := [
  ⟨2969041,3309408⟩,
  ⟨2969000,3309374⟩,
  ⟨2968959,3309339⟩,
  ⟨2968918,3309305⟩,
  ⟨2968877,3309270⟩,
  ⟨2968837,3309236⟩,
  ⟨2968796,3309201⟩,
  ⟨2968755,3309167⟩,
  ⟨2968714,3309132⟩,
  ⟨2968673,3309098⟩,
  ⟨2968632,3309063⟩,
  ⟨2968591,3309029⟩,
  ⟨2968550,3308994⟩,
  ⟨2968509,3308960⟩,
  ⟨2968468,3308925⟩,
  ⟨2968428,3308891⟩,
  ⟨2968387,3308856⟩,
  ⟨2968346,3308822⟩,
  ⟨2968305,3308787⟩,
  ⟨2968264,3308753⟩,
  ⟨2968223,3308718⟩,
  ⟨2968182,3308684⟩,
  ⟨2968141,3308649⟩,
  ⟨2968101,3308615⟩,
  ⟨2968060,3308581⟩,
  ⟨2968019,3308546⟩,
  ⟨2967978,3308512⟩,
  ⟨2967937,3308477⟩,
  ⟨2967896,3308443⟩,
  ⟨2967855,3308408⟩,
  ⟨2967814,3308374⟩,
  ⟨2967774,3308339⟩
]

theorem screenA102700Block16224_16256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16224 screenA102700Boundary16256 screenA102700Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16224 screenA102700Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16256_16288 : List CellEndpoint := [
  ⟨2967733,3308305⟩,
  ⟨2967692,3308270⟩,
  ⟨2967651,3308236⟩,
  ⟨2967610,3308201⟩,
  ⟨2967569,3308167⟩,
  ⟨2967528,3308133⟩,
  ⟨2967488,3308098⟩,
  ⟨2967447,3308064⟩,
  ⟨2967406,3308029⟩,
  ⟨2967365,3307995⟩,
  ⟨2967324,3307960⟩,
  ⟨2967283,3307926⟩,
  ⟨2967242,3307892⟩,
  ⟨2967202,3307857⟩,
  ⟨2967161,3307823⟩,
  ⟨2967120,3307788⟩,
  ⟨2967079,3307754⟩,
  ⟨2967038,3307719⟩,
  ⟨2966997,3307685⟩,
  ⟨2966957,3307651⟩,
  ⟨2966916,3307616⟩,
  ⟨2966875,3307582⟩,
  ⟨2966834,3307547⟩,
  ⟨2966793,3307513⟩,
  ⟨2966752,3307478⟩,
  ⟨2966712,3307444⟩,
  ⟨2966671,3307410⟩,
  ⟨2966630,3307375⟩,
  ⟨2966589,3307341⟩,
  ⟨2966548,3307306⟩,
  ⟨2966507,3307272⟩,
  ⟨2966467,3307238⟩
]

theorem screenA102700Block16256_16288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16256 screenA102700Boundary16288 screenA102700Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16256 screenA102700Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16288_16320 : List CellEndpoint := [
  ⟨2966426,3307203⟩,
  ⟨2966385,3307169⟩,
  ⟨2966344,3307134⟩,
  ⟨2966303,3307100⟩,
  ⟨2966263,3307066⟩,
  ⟨2966222,3307031⟩,
  ⟨2966181,3306997⟩,
  ⟨2966140,3306963⟩,
  ⟨2966099,3306928⟩,
  ⟨2966058,3306894⟩,
  ⟨2966018,3306859⟩,
  ⟨2965977,3306825⟩,
  ⟨2965936,3306791⟩,
  ⟨2965895,3306756⟩,
  ⟨2965855,3306722⟩,
  ⟨2965814,3306688⟩,
  ⟨2965773,3306653⟩,
  ⟨2965732,3306619⟩,
  ⟨2965691,3306584⟩,
  ⟨2965651,3306550⟩,
  ⟨2965610,3306516⟩,
  ⟨2965569,3306481⟩,
  ⟨2965528,3306447⟩,
  ⟨2965487,3306413⟩,
  ⟨2965447,3306378⟩,
  ⟨2965406,3306344⟩,
  ⟨2965365,3306310⟩,
  ⟨2965324,3306275⟩,
  ⟨2965284,3306241⟩,
  ⟨2965243,3306207⟩,
  ⟨2965202,3306172⟩,
  ⟨2965161,3306138⟩
]

theorem screenA102700Block16288_16320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16288 screenA102700Boundary16320 screenA102700Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16288 screenA102700Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16320_16352 : List CellEndpoint := [
  ⟨2965121,3306104⟩,
  ⟨2965080,3306069⟩,
  ⟨2965039,3306035⟩,
  ⟨2964998,3306001⟩,
  ⟨2964958,3305966⟩,
  ⟨2964917,3305932⟩,
  ⟨2964876,3305898⟩,
  ⟨2964835,3305863⟩,
  ⟨2964795,3305829⟩,
  ⟨2964754,3305795⟩,
  ⟨2964713,3305760⟩,
  ⟨2964672,3305726⟩,
  ⟨2964632,3305692⟩,
  ⟨2964591,3305657⟩,
  ⟨2964550,3305623⟩,
  ⟨2964509,3305589⟩,
  ⟨2964469,3305554⟩,
  ⟨2964428,3305520⟩,
  ⟨2964387,3305486⟩,
  ⟨2964347,3305451⟩,
  ⟨2964306,3305417⟩,
  ⟨2964265,3305383⟩,
  ⟨2964224,3305349⟩,
  ⟨2964184,3305314⟩,
  ⟨2964143,3305280⟩,
  ⟨2964102,3305246⟩,
  ⟨2964061,3305211⟩,
  ⟨2964021,3305177⟩,
  ⟨2963980,3305143⟩,
  ⟨2963939,3305109⟩,
  ⟨2963899,3305074⟩,
  ⟨2963858,3305040⟩
]

theorem screenA102700Block16320_16352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16320 screenA102700Boundary16352 screenA102700Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16320 screenA102700Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows16352_16384 : List CellEndpoint := [
  ⟨2963817,3305006⟩,
  ⟨2963777,3304971⟩,
  ⟨2963736,3304937⟩,
  ⟨2963695,3304903⟩,
  ⟨2963654,3304869⟩,
  ⟨2963614,3304834⟩,
  ⟨2963573,3304800⟩,
  ⟨2963532,3304766⟩,
  ⟨2963492,3304732⟩,
  ⟨2963451,3304697⟩,
  ⟨2963410,3304663⟩,
  ⟨2963370,3304629⟩,
  ⟨2963329,3304594⟩,
  ⟨2963288,3304560⟩,
  ⟨2963248,3304526⟩,
  ⟨2963207,3304492⟩,
  ⟨2963166,3304457⟩,
  ⟨2963126,3304423⟩,
  ⟨2963085,3304389⟩,
  ⟨2963044,3304355⟩,
  ⟨2963004,3304320⟩,
  ⟨2962963,3304286⟩,
  ⟨2962922,3304252⟩,
  ⟨2962882,3304218⟩,
  ⟨2962841,3304183⟩,
  ⟨2962800,3304149⟩,
  ⟨2962760,3304115⟩,
  ⟨2962719,3304081⟩,
  ⟨2962678,3304047⟩,
  ⟨2962638,3304012⟩,
  ⟨2962597,3303978⟩,
  ⟨2962556,3303944⟩
]

theorem screenA102700Block16352_16384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16352 screenA102700Boundary16384 screenA102700Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 16352 screenA102700Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15872_15936 : List CellEndpoint := screenA102700Rows15872_15904++screenA102700Rows15904_15936
theorem screenA102700Block15872_15936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15872 screenA102700Boundary15936 screenA102700Rows15872_15936 :=
  screenA102700Block15872_15904.append screenA102700Block15904_15936

def screenA102700Rows15936_16000 : List CellEndpoint := screenA102700Rows15936_15968++screenA102700Rows15968_16000
theorem screenA102700Block15936_16000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15936 screenA102700Boundary16000 screenA102700Rows15936_16000 :=
  screenA102700Block15936_15968.append screenA102700Block15968_16000

def screenA102700Rows15872_16000 : List CellEndpoint := screenA102700Rows15872_15936++screenA102700Rows15936_16000
theorem screenA102700Block15872_16000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15872 screenA102700Boundary16000 screenA102700Rows15872_16000 :=
  screenA102700Block15872_15936.append screenA102700Block15936_16000

def screenA102700Rows16000_16064 : List CellEndpoint := screenA102700Rows16000_16032++screenA102700Rows16032_16064
theorem screenA102700Block16000_16064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16000 screenA102700Boundary16064 screenA102700Rows16000_16064 :=
  screenA102700Block16000_16032.append screenA102700Block16032_16064

def screenA102700Rows16064_16128 : List CellEndpoint := screenA102700Rows16064_16096++screenA102700Rows16096_16128
theorem screenA102700Block16064_16128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16064 screenA102700Boundary16128 screenA102700Rows16064_16128 :=
  screenA102700Block16064_16096.append screenA102700Block16096_16128

def screenA102700Rows16000_16128 : List CellEndpoint := screenA102700Rows16000_16064++screenA102700Rows16064_16128
theorem screenA102700Block16000_16128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16000 screenA102700Boundary16128 screenA102700Rows16000_16128 :=
  screenA102700Block16000_16064.append screenA102700Block16064_16128

def screenA102700Rows15872_16128 : List CellEndpoint := screenA102700Rows15872_16000++screenA102700Rows16000_16128
theorem screenA102700Block15872_16128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15872 screenA102700Boundary16128 screenA102700Rows15872_16128 :=
  screenA102700Block15872_16000.append screenA102700Block16000_16128

def screenA102700Rows16128_16192 : List CellEndpoint := screenA102700Rows16128_16160++screenA102700Rows16160_16192
theorem screenA102700Block16128_16192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16128 screenA102700Boundary16192 screenA102700Rows16128_16192 :=
  screenA102700Block16128_16160.append screenA102700Block16160_16192

def screenA102700Rows16192_16256 : List CellEndpoint := screenA102700Rows16192_16224++screenA102700Rows16224_16256
theorem screenA102700Block16192_16256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16192 screenA102700Boundary16256 screenA102700Rows16192_16256 :=
  screenA102700Block16192_16224.append screenA102700Block16224_16256

def screenA102700Rows16128_16256 : List CellEndpoint := screenA102700Rows16128_16192++screenA102700Rows16192_16256
theorem screenA102700Block16128_16256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16128 screenA102700Boundary16256 screenA102700Rows16128_16256 :=
  screenA102700Block16128_16192.append screenA102700Block16192_16256

def screenA102700Rows16256_16320 : List CellEndpoint := screenA102700Rows16256_16288++screenA102700Rows16288_16320
theorem screenA102700Block16256_16320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16256 screenA102700Boundary16320 screenA102700Rows16256_16320 :=
  screenA102700Block16256_16288.append screenA102700Block16288_16320

def screenA102700Rows16320_16384 : List CellEndpoint := screenA102700Rows16320_16352++screenA102700Rows16352_16384
theorem screenA102700Block16320_16384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16320 screenA102700Boundary16384 screenA102700Rows16320_16384 :=
  screenA102700Block16320_16352.append screenA102700Block16352_16384

def screenA102700Rows16256_16384 : List CellEndpoint := screenA102700Rows16256_16320++screenA102700Rows16320_16384
theorem screenA102700Block16256_16384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16256 screenA102700Boundary16384 screenA102700Rows16256_16384 :=
  screenA102700Block16256_16320.append screenA102700Block16320_16384

def screenA102700Rows16128_16384 : List CellEndpoint := screenA102700Rows16128_16256++screenA102700Rows16256_16384
theorem screenA102700Block16128_16384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary16128 screenA102700Boundary16384 screenA102700Rows16128_16384 :=
  screenA102700Block16128_16256.append screenA102700Block16256_16384

def screenA102700Rows15872_16384 : List CellEndpoint := screenA102700Rows15872_16128++screenA102700Rows16128_16384
theorem screenA102700Block15872_16384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15872 screenA102700Boundary16384 screenA102700Rows15872_16384 :=
  screenA102700Block15872_16128.append screenA102700Block16128_16384

end V8.RealModel.ScreenGrid
