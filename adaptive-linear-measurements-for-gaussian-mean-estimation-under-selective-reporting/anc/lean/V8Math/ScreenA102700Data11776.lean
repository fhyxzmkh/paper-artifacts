import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows11776_11808 : List CellEndpoint := [
  ⟨3171862,3484769⟩,
  ⟨3171810,3484724⟩,
  ⟨3171759,3484678⟩,
  ⟨3171707,3484633⟩,
  ⟨3171656,3484587⟩,
  ⟨3171605,3484542⟩,
  ⟨3171553,3484497⟩,
  ⟨3171502,3484451⟩,
  ⟨3171451,3484406⟩,
  ⟨3171399,3484360⟩,
  ⟨3171348,3484315⟩,
  ⟨3171297,3484270⟩,
  ⟨3171245,3484224⟩,
  ⟨3171194,3484179⟩,
  ⟨3171143,3484133⟩,
  ⟨3171091,3484088⟩,
  ⟨3171040,3484043⟩,
  ⟨3170989,3483997⟩,
  ⟨3170937,3483952⟩,
  ⟨3170886,3483906⟩,
  ⟨3170835,3483861⟩,
  ⟨3170783,3483816⟩,
  ⟨3170732,3483770⟩,
  ⟨3170681,3483725⟩,
  ⟨3170629,3483679⟩,
  ⟨3170578,3483634⟩,
  ⟨3170527,3483589⟩,
  ⟨3170476,3483543⟩,
  ⟨3170424,3483498⟩,
  ⟨3170373,3483453⟩,
  ⟨3170322,3483407⟩,
  ⟨3170270,3483362⟩
]

theorem screenA102700Block11776_11808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11776 screenA102700Boundary11808 screenA102700Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11776 screenA102700Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11808_11840 : List CellEndpoint := [
  ⟨3170219,3483317⟩,
  ⟨3170168,3483271⟩,
  ⟨3170117,3483226⟩,
  ⟨3170065,3483181⟩,
  ⟨3170014,3483135⟩,
  ⟨3169963,3483090⟩,
  ⟨3169912,3483045⟩,
  ⟨3169860,3482999⟩,
  ⟨3169809,3482954⟩,
  ⟨3169758,3482909⟩,
  ⟨3169707,3482863⟩,
  ⟨3169655,3482818⟩,
  ⟨3169604,3482773⟩,
  ⟨3169553,3482727⟩,
  ⟨3169502,3482682⟩,
  ⟨3169450,3482637⟩,
  ⟨3169399,3482592⟩,
  ⟨3169348,3482546⟩,
  ⟨3169297,3482501⟩,
  ⟨3169246,3482456⟩,
  ⟨3169194,3482410⟩,
  ⟨3169143,3482365⟩,
  ⟨3169092,3482320⟩,
  ⟨3169041,3482275⟩,
  ⟨3168990,3482229⟩,
  ⟨3168938,3482184⟩,
  ⟨3168887,3482139⟩,
  ⟨3168836,3482094⟩,
  ⟨3168785,3482048⟩,
  ⟨3168734,3482003⟩,
  ⟨3168682,3481958⟩,
  ⟨3168631,3481913⟩
]

theorem screenA102700Block11808_11840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11808 screenA102700Boundary11840 screenA102700Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11808 screenA102700Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11840_11872 : List CellEndpoint := [
  ⟨3168580,3481867⟩,
  ⟨3168529,3481822⟩,
  ⟨3168478,3481777⟩,
  ⟨3168427,3481732⟩,
  ⟨3168376,3481687⟩,
  ⟨3168324,3481641⟩,
  ⟨3168273,3481596⟩,
  ⟨3168222,3481551⟩,
  ⟨3168171,3481506⟩,
  ⟨3168120,3481460⟩,
  ⟨3168069,3481415⟩,
  ⟨3168018,3481370⟩,
  ⟨3167966,3481325⟩,
  ⟨3167915,3481280⟩,
  ⟨3167864,3481234⟩,
  ⟨3167813,3481189⟩,
  ⟨3167762,3481144⟩,
  ⟨3167711,3481099⟩,
  ⟨3167660,3481054⟩,
  ⟨3167609,3481009⟩,
  ⟨3167558,3480963⟩,
  ⟨3167506,3480918⟩,
  ⟨3167455,3480873⟩,
  ⟨3167404,3480828⟩,
  ⟨3167353,3480783⟩,
  ⟨3167302,3480738⟩,
  ⟨3167251,3480692⟩,
  ⟨3167200,3480647⟩,
  ⟨3167149,3480602⟩,
  ⟨3167098,3480557⟩,
  ⟨3167047,3480512⟩,
  ⟨3166996,3480467⟩
]

theorem screenA102700Block11840_11872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11840 screenA102700Boundary11872 screenA102700Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11840 screenA102700Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11872_11904 : List CellEndpoint := [
  ⟨3166944,3480422⟩,
  ⟨3166893,3480376⟩,
  ⟨3166842,3480331⟩,
  ⟨3166791,3480286⟩,
  ⟨3166740,3480241⟩,
  ⟨3166689,3480196⟩,
  ⟨3166638,3480151⟩,
  ⟨3166587,3480106⟩,
  ⟨3166536,3480061⟩,
  ⟨3166485,3480016⟩,
  ⟨3166434,3479970⟩,
  ⟨3166383,3479925⟩,
  ⟨3166332,3479880⟩,
  ⟨3166281,3479835⟩,
  ⟨3166230,3479790⟩,
  ⟨3166179,3479745⟩,
  ⟨3166128,3479700⟩,
  ⟨3166077,3479655⟩,
  ⟨3166026,3479610⟩,
  ⟨3165975,3479565⟩,
  ⟨3165924,3479520⟩,
  ⟨3165873,3479475⟩,
  ⟨3165822,3479430⟩,
  ⟨3165771,3479385⟩,
  ⟨3165720,3479339⟩,
  ⟨3165669,3479294⟩,
  ⟨3165618,3479249⟩,
  ⟨3165567,3479204⟩,
  ⟨3165516,3479159⟩,
  ⟨3165465,3479114⟩,
  ⟨3165414,3479069⟩,
  ⟨3165363,3479024⟩
]

theorem screenA102700Block11872_11904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11872 screenA102700Boundary11904 screenA102700Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11872 screenA102700Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11904_11936 : List CellEndpoint := [
  ⟨3165312,3478979⟩,
  ⟨3165261,3478934⟩,
  ⟨3165210,3478889⟩,
  ⟨3165159,3478844⟩,
  ⟨3165108,3478799⟩,
  ⟨3165057,3478754⟩,
  ⟨3165006,3478709⟩,
  ⟨3164955,3478664⟩,
  ⟨3164904,3478619⟩,
  ⟨3164853,3478574⟩,
  ⟨3164802,3478529⟩,
  ⟨3164751,3478484⟩,
  ⟨3164700,3478439⟩,
  ⟨3164650,3478394⟩,
  ⟨3164599,3478349⟩,
  ⟨3164548,3478304⟩,
  ⟨3164497,3478259⟩,
  ⟨3164446,3478214⟩,
  ⟨3164395,3478169⟩,
  ⟨3164344,3478124⟩,
  ⟨3164293,3478079⟩,
  ⟨3164242,3478034⟩,
  ⟨3164191,3477989⟩,
  ⟨3164140,3477944⟩,
  ⟨3164089,3477900⟩,
  ⟨3164039,3477855⟩,
  ⟨3163988,3477810⟩,
  ⟨3163937,3477765⟩,
  ⟨3163886,3477720⟩,
  ⟨3163835,3477675⟩,
  ⟨3163784,3477630⟩,
  ⟨3163733,3477585⟩
]

theorem screenA102700Block11904_11936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11904 screenA102700Boundary11936 screenA102700Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11904 screenA102700Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11936_11968 : List CellEndpoint := [
  ⟨3163682,3477540⟩,
  ⟨3163632,3477495⟩,
  ⟨3163581,3477450⟩,
  ⟨3163530,3477405⟩,
  ⟨3163479,3477360⟩,
  ⟨3163428,3477316⟩,
  ⟨3163377,3477271⟩,
  ⟨3163326,3477226⟩,
  ⟨3163276,3477181⟩,
  ⟨3163225,3477136⟩,
  ⟨3163174,3477091⟩,
  ⟨3163123,3477046⟩,
  ⟨3163072,3477001⟩,
  ⟨3163021,3476956⟩,
  ⟨3162971,3476912⟩,
  ⟨3162920,3476867⟩,
  ⟨3162869,3476822⟩,
  ⟨3162818,3476777⟩,
  ⟨3162767,3476732⟩,
  ⟨3162717,3476687⟩,
  ⟨3162666,3476642⟩,
  ⟨3162615,3476597⟩,
  ⟨3162564,3476553⟩,
  ⟨3162513,3476508⟩,
  ⟨3162463,3476463⟩,
  ⟨3162412,3476418⟩,
  ⟨3162361,3476373⟩,
  ⟨3162310,3476328⟩,
  ⟨3162260,3476284⟩,
  ⟨3162209,3476239⟩,
  ⟨3162158,3476194⟩,
  ⟨3162107,3476149⟩
]

theorem screenA102700Block11936_11968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11936 screenA102700Boundary11968 screenA102700Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11936 screenA102700Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11968_12000 : List CellEndpoint := [
  ⟨3162056,3476104⟩,
  ⟨3162006,3476059⟩,
  ⟨3161955,3476015⟩,
  ⟨3161904,3475970⟩,
  ⟨3161853,3475925⟩,
  ⟨3161803,3475880⟩,
  ⟨3161752,3475835⟩,
  ⟨3161701,3475791⟩,
  ⟨3161650,3475746⟩,
  ⟨3161600,3475701⟩,
  ⟨3161549,3475656⟩,
  ⟨3161498,3475612⟩,
  ⟨3161448,3475567⟩,
  ⟨3161397,3475522⟩,
  ⟨3161346,3475477⟩,
  ⟨3161295,3475432⟩,
  ⟨3161245,3475388⟩,
  ⟨3161194,3475343⟩,
  ⟨3161143,3475298⟩,
  ⟨3161093,3475253⟩,
  ⟨3161042,3475209⟩,
  ⟨3160991,3475164⟩,
  ⟨3160940,3475119⟩,
  ⟨3160890,3475074⟩,
  ⟨3160839,3475030⟩,
  ⟨3160788,3474985⟩,
  ⟨3160738,3474940⟩,
  ⟨3160687,3474895⟩,
  ⟨3160636,3474851⟩,
  ⟨3160586,3474806⟩,
  ⟨3160535,3474761⟩,
  ⟨3160484,3474717⟩
]

theorem screenA102700Block11968_12000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11968 screenA102700Boundary12000 screenA102700Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11968 screenA102700Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12000_12032 : List CellEndpoint := [
  ⟨3160434,3474672⟩,
  ⟨3160383,3474627⟩,
  ⟨3160332,3474582⟩,
  ⟨3160282,3474538⟩,
  ⟨3160231,3474493⟩,
  ⟨3160180,3474448⟩,
  ⟨3160130,3474404⟩,
  ⟨3160079,3474359⟩,
  ⟨3160028,3474314⟩,
  ⟨3159978,3474270⟩,
  ⟨3159927,3474225⟩,
  ⟨3159876,3474180⟩,
  ⟨3159826,3474136⟩,
  ⟨3159775,3474091⟩,
  ⟨3159725,3474046⟩,
  ⟨3159674,3474002⟩,
  ⟨3159623,3473957⟩,
  ⟨3159573,3473912⟩,
  ⟨3159522,3473868⟩,
  ⟨3159472,3473823⟩,
  ⟨3159421,3473778⟩,
  ⟨3159370,3473734⟩,
  ⟨3159320,3473689⟩,
  ⟨3159269,3473644⟩,
  ⟨3159219,3473600⟩,
  ⟨3159168,3473555⟩,
  ⟨3159117,3473510⟩,
  ⟨3159067,3473466⟩,
  ⟨3159016,3473421⟩,
  ⟨3158966,3473377⟩,
  ⟨3158915,3473332⟩,
  ⟨3158864,3473287⟩
]

theorem screenA102700Block12000_12032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12000 screenA102700Boundary12032 screenA102700Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12000 screenA102700Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12032_12064 : List CellEndpoint := [
  ⟨3158814,3473243⟩,
  ⟨3158763,3473198⟩,
  ⟨3158713,3473153⟩,
  ⟨3158662,3473109⟩,
  ⟨3158612,3473064⟩,
  ⟨3158561,3473020⟩,
  ⟨3158511,3472975⟩,
  ⟨3158460,3472930⟩,
  ⟨3158409,3472886⟩,
  ⟨3158359,3472841⟩,
  ⟨3158308,3472797⟩,
  ⟨3158258,3472752⟩,
  ⟨3158207,3472708⟩,
  ⟨3158157,3472663⟩,
  ⟨3158106,3472618⟩,
  ⟨3158056,3472574⟩,
  ⟨3158005,3472529⟩,
  ⟨3157955,3472485⟩,
  ⟨3157904,3472440⟩,
  ⟨3157854,3472396⟩,
  ⟨3157803,3472351⟩,
  ⟨3157753,3472307⟩,
  ⟨3157702,3472262⟩,
  ⟨3157652,3472218⟩,
  ⟨3157601,3472173⟩,
  ⟨3157551,3472128⟩,
  ⟨3157500,3472084⟩,
  ⟨3157450,3472039⟩,
  ⟨3157399,3471995⟩,
  ⟨3157349,3471950⟩,
  ⟨3157298,3471906⟩,
  ⟨3157248,3471861⟩
]

theorem screenA102700Block12032_12064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12032 screenA102700Boundary12064 screenA102700Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12032 screenA102700Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12064_12096 : List CellEndpoint := [
  ⟨3157197,3471817⟩,
  ⟨3157147,3471772⟩,
  ⟨3157096,3471728⟩,
  ⟨3157046,3471683⟩,
  ⟨3156995,3471639⟩,
  ⟨3156945,3471594⟩,
  ⟨3156895,3471550⟩,
  ⟨3156844,3471505⟩,
  ⟨3156794,3471461⟩,
  ⟨3156743,3471416⟩,
  ⟨3156693,3471372⟩,
  ⟨3156642,3471327⟩,
  ⟨3156592,3471283⟩,
  ⟨3156541,3471238⟩,
  ⟨3156491,3471194⟩,
  ⟨3156441,3471150⟩,
  ⟨3156390,3471105⟩,
  ⟨3156340,3471061⟩,
  ⟨3156289,3471016⟩,
  ⟨3156239,3470972⟩,
  ⟨3156189,3470927⟩,
  ⟨3156138,3470883⟩,
  ⟨3156088,3470838⟩,
  ⟨3156037,3470794⟩,
  ⟨3155987,3470750⟩,
  ⟨3155937,3470705⟩,
  ⟨3155886,3470661⟩,
  ⟨3155836,3470616⟩,
  ⟨3155785,3470572⟩,
  ⟨3155735,3470527⟩,
  ⟨3155685,3470483⟩,
  ⟨3155634,3470439⟩
]

theorem screenA102700Block12064_12096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12064 screenA102700Boundary12096 screenA102700Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12064 screenA102700Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12096_12128 : List CellEndpoint := [
  ⟨3155584,3470394⟩,
  ⟨3155533,3470350⟩,
  ⟨3155483,3470305⟩,
  ⟨3155433,3470261⟩,
  ⟨3155382,3470217⟩,
  ⟨3155332,3470172⟩,
  ⟨3155282,3470128⟩,
  ⟨3155231,3470083⟩,
  ⟨3155181,3470039⟩,
  ⟨3155131,3469995⟩,
  ⟨3155080,3469950⟩,
  ⟨3155030,3469906⟩,
  ⟨3154980,3469862⟩,
  ⟨3154929,3469817⟩,
  ⟨3154879,3469773⟩,
  ⟨3154829,3469728⟩,
  ⟨3154778,3469684⟩,
  ⟨3154728,3469640⟩,
  ⟨3154678,3469595⟩,
  ⟨3154627,3469551⟩,
  ⟨3154577,3469507⟩,
  ⟨3154527,3469462⟩,
  ⟨3154476,3469418⟩,
  ⟨3154426,3469374⟩,
  ⟨3154376,3469329⟩,
  ⟨3154326,3469285⟩,
  ⟨3154275,3469241⟩,
  ⟨3154225,3469196⟩,
  ⟨3154175,3469152⟩,
  ⟨3154124,3469108⟩,
  ⟨3154074,3469063⟩,
  ⟨3154024,3469019⟩
]

theorem screenA102700Block12096_12128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12096 screenA102700Boundary12128 screenA102700Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12096 screenA102700Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12128_12160 : List CellEndpoint := [
  ⟨3153974,3468975⟩,
  ⟨3153923,3468931⟩,
  ⟨3153873,3468886⟩,
  ⟨3153823,3468842⟩,
  ⟨3153773,3468798⟩,
  ⟨3153722,3468753⟩,
  ⟨3153672,3468709⟩,
  ⟨3153622,3468665⟩,
  ⟨3153572,3468620⟩,
  ⟨3153521,3468576⟩,
  ⟨3153471,3468532⟩,
  ⟨3153421,3468488⟩,
  ⟨3153371,3468443⟩,
  ⟨3153320,3468399⟩,
  ⟨3153270,3468355⟩,
  ⟨3153220,3468311⟩,
  ⟨3153170,3468266⟩,
  ⟨3153119,3468222⟩,
  ⟨3153069,3468178⟩,
  ⟨3153019,3468134⟩,
  ⟨3152969,3468089⟩,
  ⟨3152919,3468045⟩,
  ⟨3152868,3468001⟩,
  ⟨3152818,3467957⟩,
  ⟨3152768,3467912⟩,
  ⟨3152718,3467868⟩,
  ⟨3152668,3467824⟩,
  ⟨3152617,3467780⟩,
  ⟨3152567,3467736⟩,
  ⟨3152517,3467691⟩,
  ⟨3152467,3467647⟩,
  ⟨3152417,3467603⟩
]

theorem screenA102700Block12128_12160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12128 screenA102700Boundary12160 screenA102700Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12128 screenA102700Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12160_12192 : List CellEndpoint := [
  ⟨3152366,3467559⟩,
  ⟨3152316,3467515⟩,
  ⟨3152266,3467470⟩,
  ⟨3152216,3467426⟩,
  ⟨3152166,3467382⟩,
  ⟨3152116,3467338⟩,
  ⟨3152065,3467294⟩,
  ⟨3152015,3467249⟩,
  ⟨3151965,3467205⟩,
  ⟨3151915,3467161⟩,
  ⟨3151865,3467117⟩,
  ⟨3151815,3467073⟩,
  ⟨3151765,3467028⟩,
  ⟨3151714,3466984⟩,
  ⟨3151664,3466940⟩,
  ⟨3151614,3466896⟩,
  ⟨3151564,3466852⟩,
  ⟨3151514,3466808⟩,
  ⟨3151464,3466764⟩,
  ⟨3151414,3466719⟩,
  ⟨3151364,3466675⟩,
  ⟨3151313,3466631⟩,
  ⟨3151263,3466587⟩,
  ⟨3151213,3466543⟩,
  ⟨3151163,3466499⟩,
  ⟨3151113,3466455⟩,
  ⟨3151063,3466410⟩,
  ⟨3151013,3466366⟩,
  ⟨3150963,3466322⟩,
  ⟨3150913,3466278⟩,
  ⟨3150863,3466234⟩,
  ⟨3150812,3466190⟩
]

theorem screenA102700Block12160_12192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12160 screenA102700Boundary12192 screenA102700Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12160 screenA102700Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12192_12224 : List CellEndpoint := [
  ⟨3150762,3466146⟩,
  ⟨3150712,3466102⟩,
  ⟨3150662,3466058⟩,
  ⟨3150612,3466013⟩,
  ⟨3150562,3465969⟩,
  ⟨3150512,3465925⟩,
  ⟨3150462,3465881⟩,
  ⟨3150412,3465837⟩,
  ⟨3150362,3465793⟩,
  ⟨3150312,3465749⟩,
  ⟨3150262,3465705⟩,
  ⟨3150212,3465661⟩,
  ⟨3150162,3465617⟩,
  ⟨3150112,3465573⟩,
  ⟨3150062,3465529⟩,
  ⟨3150011,3465485⟩,
  ⟨3149961,3465441⟩,
  ⟨3149911,3465396⟩,
  ⟨3149861,3465352⟩,
  ⟨3149811,3465308⟩,
  ⟨3149761,3465264⟩,
  ⟨3149711,3465220⟩,
  ⟨3149661,3465176⟩,
  ⟨3149611,3465132⟩,
  ⟨3149561,3465088⟩,
  ⟨3149511,3465044⟩,
  ⟨3149461,3465000⟩,
  ⟨3149411,3464956⟩,
  ⟨3149361,3464912⟩,
  ⟨3149311,3464868⟩,
  ⟨3149261,3464824⟩,
  ⟨3149211,3464780⟩
]

theorem screenA102700Block12192_12224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12192 screenA102700Boundary12224 screenA102700Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12192 screenA102700Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12224_12256 : List CellEndpoint := [
  ⟨3149161,3464736⟩,
  ⟨3149111,3464692⟩,
  ⟨3149061,3464648⟩,
  ⟨3149011,3464604⟩,
  ⟨3148961,3464560⟩,
  ⟨3148911,3464516⟩,
  ⟨3148861,3464472⟩,
  ⟨3148812,3464428⟩,
  ⟨3148762,3464384⟩,
  ⟨3148712,3464340⟩,
  ⟨3148662,3464296⟩,
  ⟨3148612,3464252⟩,
  ⟨3148562,3464208⟩,
  ⟨3148512,3464164⟩,
  ⟨3148462,3464120⟩,
  ⟨3148412,3464076⟩,
  ⟨3148362,3464032⟩,
  ⟨3148312,3463988⟩,
  ⟨3148262,3463945⟩,
  ⟨3148212,3463901⟩,
  ⟨3148162,3463857⟩,
  ⟨3148112,3463813⟩,
  ⟨3148062,3463769⟩,
  ⟨3148013,3463725⟩,
  ⟨3147963,3463681⟩,
  ⟨3147913,3463637⟩,
  ⟨3147863,3463593⟩,
  ⟨3147813,3463549⟩,
  ⟨3147763,3463505⟩,
  ⟨3147713,3463461⟩,
  ⟨3147663,3463417⟩,
  ⟨3147613,3463373⟩
]

theorem screenA102700Block12224_12256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12224 screenA102700Boundary12256 screenA102700Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12224 screenA102700Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12256_12288 : List CellEndpoint := [
  ⟨3147564,3463330⟩,
  ⟨3147514,3463286⟩,
  ⟨3147464,3463242⟩,
  ⟨3147414,3463198⟩,
  ⟨3147364,3463154⟩,
  ⟨3147314,3463110⟩,
  ⟨3147264,3463066⟩,
  ⟨3147214,3463022⟩,
  ⟨3147165,3462978⟩,
  ⟨3147115,3462935⟩,
  ⟨3147065,3462891⟩,
  ⟨3147015,3462847⟩,
  ⟨3146965,3462803⟩,
  ⟨3146915,3462759⟩,
  ⟨3146865,3462715⟩,
  ⟨3146816,3462671⟩,
  ⟨3146766,3462627⟩,
  ⟨3146716,3462584⟩,
  ⟨3146666,3462540⟩,
  ⟨3146616,3462496⟩,
  ⟨3146566,3462452⟩,
  ⟨3146517,3462408⟩,
  ⟨3146467,3462364⟩,
  ⟨3146417,3462321⟩,
  ⟨3146367,3462277⟩,
  ⟨3146317,3462233⟩,
  ⟨3146267,3462189⟩,
  ⟨3146218,3462145⟩,
  ⟨3146168,3462101⟩,
  ⟨3146118,3462058⟩,
  ⟨3146068,3462014⟩,
  ⟨3146018,3461970⟩
]

theorem screenA102700Block12256_12288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12256 screenA102700Boundary12288 screenA102700Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12256 screenA102700Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11776_11840 : List CellEndpoint := screenA102700Rows11776_11808++screenA102700Rows11808_11840
theorem screenA102700Block11776_11840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11776 screenA102700Boundary11840 screenA102700Rows11776_11840 :=
  screenA102700Block11776_11808.append screenA102700Block11808_11840

def screenA102700Rows11840_11904 : List CellEndpoint := screenA102700Rows11840_11872++screenA102700Rows11872_11904
theorem screenA102700Block11840_11904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11840 screenA102700Boundary11904 screenA102700Rows11840_11904 :=
  screenA102700Block11840_11872.append screenA102700Block11872_11904

def screenA102700Rows11776_11904 : List CellEndpoint := screenA102700Rows11776_11840++screenA102700Rows11840_11904
theorem screenA102700Block11776_11904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11776 screenA102700Boundary11904 screenA102700Rows11776_11904 :=
  screenA102700Block11776_11840.append screenA102700Block11840_11904

def screenA102700Rows11904_11968 : List CellEndpoint := screenA102700Rows11904_11936++screenA102700Rows11936_11968
theorem screenA102700Block11904_11968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11904 screenA102700Boundary11968 screenA102700Rows11904_11968 :=
  screenA102700Block11904_11936.append screenA102700Block11936_11968

def screenA102700Rows11968_12032 : List CellEndpoint := screenA102700Rows11968_12000++screenA102700Rows12000_12032
theorem screenA102700Block11968_12032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11968 screenA102700Boundary12032 screenA102700Rows11968_12032 :=
  screenA102700Block11968_12000.append screenA102700Block12000_12032

def screenA102700Rows11904_12032 : List CellEndpoint := screenA102700Rows11904_11968++screenA102700Rows11968_12032
theorem screenA102700Block11904_12032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11904 screenA102700Boundary12032 screenA102700Rows11904_12032 :=
  screenA102700Block11904_11968.append screenA102700Block11968_12032

def screenA102700Rows11776_12032 : List CellEndpoint := screenA102700Rows11776_11904++screenA102700Rows11904_12032
theorem screenA102700Block11776_12032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11776 screenA102700Boundary12032 screenA102700Rows11776_12032 :=
  screenA102700Block11776_11904.append screenA102700Block11904_12032

def screenA102700Rows12032_12096 : List CellEndpoint := screenA102700Rows12032_12064++screenA102700Rows12064_12096
theorem screenA102700Block12032_12096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12032 screenA102700Boundary12096 screenA102700Rows12032_12096 :=
  screenA102700Block12032_12064.append screenA102700Block12064_12096

def screenA102700Rows12096_12160 : List CellEndpoint := screenA102700Rows12096_12128++screenA102700Rows12128_12160
theorem screenA102700Block12096_12160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12096 screenA102700Boundary12160 screenA102700Rows12096_12160 :=
  screenA102700Block12096_12128.append screenA102700Block12128_12160

def screenA102700Rows12032_12160 : List CellEndpoint := screenA102700Rows12032_12096++screenA102700Rows12096_12160
theorem screenA102700Block12032_12160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12032 screenA102700Boundary12160 screenA102700Rows12032_12160 :=
  screenA102700Block12032_12096.append screenA102700Block12096_12160

def screenA102700Rows12160_12224 : List CellEndpoint := screenA102700Rows12160_12192++screenA102700Rows12192_12224
theorem screenA102700Block12160_12224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12160 screenA102700Boundary12224 screenA102700Rows12160_12224 :=
  screenA102700Block12160_12192.append screenA102700Block12192_12224

def screenA102700Rows12224_12288 : List CellEndpoint := screenA102700Rows12224_12256++screenA102700Rows12256_12288
theorem screenA102700Block12224_12288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12224 screenA102700Boundary12288 screenA102700Rows12224_12288 :=
  screenA102700Block12224_12256.append screenA102700Block12256_12288

def screenA102700Rows12160_12288 : List CellEndpoint := screenA102700Rows12160_12224++screenA102700Rows12224_12288
theorem screenA102700Block12160_12288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12160 screenA102700Boundary12288 screenA102700Rows12160_12288 :=
  screenA102700Block12160_12224.append screenA102700Block12224_12288

def screenA102700Rows12032_12288 : List CellEndpoint := screenA102700Rows12032_12160++screenA102700Rows12160_12288
theorem screenA102700Block12032_12288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12032 screenA102700Boundary12288 screenA102700Rows12032_12288 :=
  screenA102700Block12032_12160.append screenA102700Block12160_12288

def screenA102700Rows11776_12288 : List CellEndpoint := screenA102700Rows11776_12032++screenA102700Rows12032_12288
theorem screenA102700Block11776_12288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11776 screenA102700Boundary12288 screenA102700Rows11776_12288 :=
  screenA102700Block11776_12032.append screenA102700Block12032_12288

end V8.RealModel.ScreenGrid
