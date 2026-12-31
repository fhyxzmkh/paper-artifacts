import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows11776_11808 : List CellEndpoint := [
  ⟨3300827,3602990⟩,
  ⟨3300778,3602946⟩,
  ⟨3300728,3602902⟩,
  ⟨3300679,3602858⟩,
  ⟨3300629,3602814⟩,
  ⟨3300580,3602770⟩,
  ⟨3300531,3602726⟩,
  ⟨3300481,3602682⟩,
  ⟨3300432,3602637⟩,
  ⟨3300383,3602593⟩,
  ⟨3300333,3602549⟩,
  ⟨3300284,3602505⟩,
  ⟨3300235,3602461⟩,
  ⟨3300185,3602417⟩,
  ⟨3300136,3602373⟩,
  ⟨3300087,3602329⟩,
  ⟨3300037,3602285⟩,
  ⟨3299988,3602241⟩,
  ⟨3299939,3602197⟩,
  ⟨3299889,3602153⟩,
  ⟨3299840,3602108⟩,
  ⟨3299791,3602064⟩,
  ⟨3299741,3602020⟩,
  ⟨3299692,3601976⟩,
  ⟨3299643,3601932⟩,
  ⟨3299593,3601888⟩,
  ⟨3299544,3601844⟩,
  ⟨3299495,3601800⟩,
  ⟨3299445,3601756⟩,
  ⟨3299396,3601712⟩,
  ⟨3299347,3601668⟩,
  ⟨3299297,3601624⟩
]

theorem screenA156000Block11776_11808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11776 screenA156000Boundary11808 screenA156000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11776 screenA156000Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11808_11840 : List CellEndpoint := [
  ⟨3299248,3601580⟩,
  ⟨3299199,3601536⟩,
  ⟨3299150,3601492⟩,
  ⟨3299100,3601448⟩,
  ⟨3299051,3601404⟩,
  ⟨3299002,3601360⟩,
  ⟨3298953,3601316⟩,
  ⟨3298903,3601272⟩,
  ⟨3298854,3601228⟩,
  ⟨3298805,3601184⟩,
  ⟨3298756,3601140⟩,
  ⟨3298706,3601096⟩,
  ⟨3298657,3601052⟩,
  ⟨3298608,3601008⟩,
  ⟨3298559,3600964⟩,
  ⟨3298509,3600920⟩,
  ⟨3298460,3600876⟩,
  ⟨3298411,3600832⟩,
  ⟨3298362,3600788⟩,
  ⟨3298312,3600744⟩,
  ⟨3298263,3600700⟩,
  ⟨3298214,3600656⟩,
  ⟨3298165,3600612⟩,
  ⟨3298116,3600568⟩,
  ⟨3298066,3600524⟩,
  ⟨3298017,3600480⟩,
  ⟨3297968,3600436⟩,
  ⟨3297919,3600392⟩,
  ⟨3297870,3600349⟩,
  ⟨3297820,3600305⟩,
  ⟨3297771,3600261⟩,
  ⟨3297722,3600217⟩
]

theorem screenA156000Block11808_11840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11808 screenA156000Boundary11840 screenA156000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11808 screenA156000Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11840_11872 : List CellEndpoint := [
  ⟨3297673,3600173⟩,
  ⟨3297624,3600129⟩,
  ⟨3297574,3600085⟩,
  ⟨3297525,3600041⟩,
  ⟨3297476,3599997⟩,
  ⟨3297427,3599953⟩,
  ⟨3297378,3599909⟩,
  ⟨3297329,3599865⟩,
  ⟨3297279,3599822⟩,
  ⟨3297230,3599778⟩,
  ⟨3297181,3599734⟩,
  ⟨3297132,3599690⟩,
  ⟨3297083,3599646⟩,
  ⟨3297034,3599602⟩,
  ⟨3296985,3599558⟩,
  ⟨3296935,3599514⟩,
  ⟨3296886,3599470⟩,
  ⟨3296837,3599427⟩,
  ⟨3296788,3599383⟩,
  ⟨3296739,3599339⟩,
  ⟨3296690,3599295⟩,
  ⟨3296641,3599251⟩,
  ⟨3296592,3599207⟩,
  ⟨3296542,3599163⟩,
  ⟨3296493,3599120⟩,
  ⟨3296444,3599076⟩,
  ⟨3296395,3599032⟩,
  ⟨3296346,3598988⟩,
  ⟨3296297,3598944⟩,
  ⟨3296248,3598900⟩,
  ⟨3296199,3598857⟩,
  ⟨3296150,3598813⟩
]

theorem screenA156000Block11840_11872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11840 screenA156000Boundary11872 screenA156000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11840 screenA156000Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11872_11904 : List CellEndpoint := [
  ⟨3296101,3598769⟩,
  ⟨3296051,3598725⟩,
  ⟨3296002,3598681⟩,
  ⟨3295953,3598638⟩,
  ⟨3295904,3598594⟩,
  ⟨3295855,3598550⟩,
  ⟨3295806,3598506⟩,
  ⟨3295757,3598462⟩,
  ⟨3295708,3598419⟩,
  ⟨3295659,3598375⟩,
  ⟨3295610,3598331⟩,
  ⟨3295561,3598287⟩,
  ⟨3295512,3598243⟩,
  ⟨3295463,3598200⟩,
  ⟨3295414,3598156⟩,
  ⟨3295365,3598112⟩,
  ⟨3295316,3598068⟩,
  ⟨3295267,3598025⟩,
  ⟨3295218,3597981⟩,
  ⟨3295169,3597937⟩,
  ⟨3295120,3597893⟩,
  ⟨3295071,3597850⟩,
  ⟨3295021,3597806⟩,
  ⟨3294972,3597762⟩,
  ⟨3294923,3597718⟩,
  ⟨3294874,3597675⟩,
  ⟨3294825,3597631⟩,
  ⟨3294776,3597587⟩,
  ⟨3294727,3597543⟩,
  ⟨3294678,3597500⟩,
  ⟨3294629,3597456⟩,
  ⟨3294580,3597412⟩
]

theorem screenA156000Block11872_11904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11872 screenA156000Boundary11904 screenA156000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11872 screenA156000Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11904_11936 : List CellEndpoint := [
  ⟨3294532,3597368⟩,
  ⟨3294483,3597325⟩,
  ⟨3294434,3597281⟩,
  ⟨3294385,3597237⟩,
  ⟨3294336,3597194⟩,
  ⟨3294287,3597150⟩,
  ⟨3294238,3597106⟩,
  ⟨3294189,3597063⟩,
  ⟨3294140,3597019⟩,
  ⟨3294091,3596975⟩,
  ⟨3294042,3596931⟩,
  ⟨3293993,3596888⟩,
  ⟨3293944,3596844⟩,
  ⟨3293895,3596800⟩,
  ⟨3293846,3596757⟩,
  ⟨3293797,3596713⟩,
  ⟨3293748,3596669⟩,
  ⟨3293699,3596626⟩,
  ⟨3293650,3596582⟩,
  ⟨3293601,3596538⟩,
  ⟨3293552,3596495⟩,
  ⟨3293504,3596451⟩,
  ⟨3293455,3596408⟩,
  ⟨3293406,3596364⟩,
  ⟨3293357,3596320⟩,
  ⟨3293308,3596277⟩,
  ⟨3293259,3596233⟩,
  ⟨3293210,3596189⟩,
  ⟨3293161,3596146⟩,
  ⟨3293112,3596102⟩,
  ⟨3293063,3596058⟩,
  ⟨3293015,3596015⟩
]

theorem screenA156000Block11904_11936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11904 screenA156000Boundary11936 screenA156000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11904 screenA156000Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11936_11968 : List CellEndpoint := [
  ⟨3292966,3595971⟩,
  ⟨3292917,3595928⟩,
  ⟨3292868,3595884⟩,
  ⟨3292819,3595840⟩,
  ⟨3292770,3595797⟩,
  ⟨3292721,3595753⟩,
  ⟨3292672,3595710⟩,
  ⟨3292624,3595666⟩,
  ⟨3292575,3595622⟩,
  ⟨3292526,3595579⟩,
  ⟨3292477,3595535⟩,
  ⟨3292428,3595492⟩,
  ⟨3292379,3595448⟩,
  ⟨3292330,3595405⟩,
  ⟨3292282,3595361⟩,
  ⟨3292233,3595317⟩,
  ⟨3292184,3595274⟩,
  ⟨3292135,3595230⟩,
  ⟨3292086,3595187⟩,
  ⟨3292037,3595143⟩,
  ⟨3291989,3595100⟩,
  ⟨3291940,3595056⟩,
  ⟨3291891,3595013⟩,
  ⟨3291842,3594969⟩,
  ⟨3291793,3594925⟩,
  ⟨3291745,3594882⟩,
  ⟨3291696,3594838⟩,
  ⟨3291647,3594795⟩,
  ⟨3291598,3594751⟩,
  ⟨3291549,3594708⟩,
  ⟨3291501,3594664⟩,
  ⟨3291452,3594621⟩
]

theorem screenA156000Block11936_11968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11936 screenA156000Boundary11968 screenA156000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11936 screenA156000Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11968_12000 : List CellEndpoint := [
  ⟨3291403,3594577⟩,
  ⟨3291354,3594534⟩,
  ⟨3291305,3594490⟩,
  ⟨3291257,3594447⟩,
  ⟨3291208,3594403⟩,
  ⟨3291159,3594360⟩,
  ⟨3291110,3594316⟩,
  ⟨3291062,3594273⟩,
  ⟨3291013,3594229⟩,
  ⟨3290964,3594186⟩,
  ⟨3290915,3594142⟩,
  ⟨3290867,3594099⟩,
  ⟨3290818,3594055⟩,
  ⟨3290769,3594012⟩,
  ⟨3290720,3593968⟩,
  ⟨3290672,3593925⟩,
  ⟨3290623,3593881⟩,
  ⟨3290574,3593838⟩,
  ⟨3290525,3593795⟩,
  ⟨3290477,3593751⟩,
  ⟨3290428,3593708⟩,
  ⟨3290379,3593664⟩,
  ⟨3290330,3593621⟩,
  ⟨3290282,3593577⟩,
  ⟨3290233,3593534⟩,
  ⟨3290184,3593490⟩,
  ⟨3290136,3593447⟩,
  ⟨3290087,3593404⟩,
  ⟨3290038,3593360⟩,
  ⟨3289989,3593317⟩,
  ⟨3289941,3593273⟩,
  ⟨3289892,3593230⟩
]

theorem screenA156000Block11968_12000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11968 screenA156000Boundary12000 screenA156000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11968 screenA156000Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12000_12032 : List CellEndpoint := [
  ⟨3289843,3593187⟩,
  ⟨3289795,3593143⟩,
  ⟨3289746,3593100⟩,
  ⟨3289697,3593056⟩,
  ⟨3289649,3593013⟩,
  ⟨3289600,3592970⟩,
  ⟨3289551,3592926⟩,
  ⟨3289503,3592883⟩,
  ⟨3289454,3592839⟩,
  ⟨3289405,3592796⟩,
  ⟨3289357,3592753⟩,
  ⟨3289308,3592709⟩,
  ⟨3289259,3592666⟩,
  ⟨3289211,3592622⟩,
  ⟨3289162,3592579⟩,
  ⟨3289113,3592536⟩,
  ⟨3289065,3592492⟩,
  ⟨3289016,3592449⟩,
  ⟨3288968,3592406⟩,
  ⟨3288919,3592362⟩,
  ⟨3288870,3592319⟩,
  ⟨3288822,3592276⟩,
  ⟨3288773,3592232⟩,
  ⟨3288724,3592189⟩,
  ⟨3288676,3592146⟩,
  ⟨3288627,3592102⟩,
  ⟨3288579,3592059⟩,
  ⟨3288530,3592016⟩,
  ⟨3288481,3591972⟩,
  ⟨3288433,3591929⟩,
  ⟨3288384,3591886⟩,
  ⟨3288336,3591842⟩
]

theorem screenA156000Block12000_12032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12000 screenA156000Boundary12032 screenA156000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12000 screenA156000Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12032_12064 : List CellEndpoint := [
  ⟨3288287,3591799⟩,
  ⟨3288238,3591756⟩,
  ⟨3288190,3591712⟩,
  ⟨3288141,3591669⟩,
  ⟨3288093,3591626⟩,
  ⟨3288044,3591583⟩,
  ⟨3287996,3591539⟩,
  ⟨3287947,3591496⟩,
  ⟨3287898,3591453⟩,
  ⟨3287850,3591409⟩,
  ⟨3287801,3591366⟩,
  ⟨3287753,3591323⟩,
  ⟨3287704,3591280⟩,
  ⟨3287656,3591236⟩,
  ⟨3287607,3591193⟩,
  ⟨3287559,3591150⟩,
  ⟨3287510,3591106⟩,
  ⟨3287461,3591063⟩,
  ⟨3287413,3591020⟩,
  ⟨3287364,3590977⟩,
  ⟨3287316,3590933⟩,
  ⟨3287267,3590890⟩,
  ⟨3287219,3590847⟩,
  ⟨3287170,3590804⟩,
  ⟨3287122,3590761⟩,
  ⟨3287073,3590717⟩,
  ⟨3287025,3590674⟩,
  ⟨3286976,3590631⟩,
  ⟨3286928,3590588⟩,
  ⟨3286879,3590544⟩,
  ⟨3286831,3590501⟩,
  ⟨3286782,3590458⟩
]

theorem screenA156000Block12032_12064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12032 screenA156000Boundary12064 screenA156000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12032 screenA156000Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12064_12096 : List CellEndpoint := [
  ⟨3286734,3590415⟩,
  ⟨3286685,3590372⟩,
  ⟨3286637,3590328⟩,
  ⟨3286588,3590285⟩,
  ⟨3286540,3590242⟩,
  ⟨3286491,3590199⟩,
  ⟨3286443,3590156⟩,
  ⟨3286394,3590112⟩,
  ⟨3286346,3590069⟩,
  ⟨3286298,3590026⟩,
  ⟨3286249,3589983⟩,
  ⟨3286201,3589940⟩,
  ⟨3286152,3589896⟩,
  ⟨3286104,3589853⟩,
  ⟨3286055,3589810⟩,
  ⟨3286007,3589767⟩,
  ⟨3285958,3589724⟩,
  ⟨3285910,3589681⟩,
  ⟨3285862,3589637⟩,
  ⟨3285813,3589594⟩,
  ⟨3285765,3589551⟩,
  ⟨3285716,3589508⟩,
  ⟨3285668,3589465⟩,
  ⟨3285619,3589422⟩,
  ⟨3285571,3589379⟩,
  ⟨3285523,3589335⟩,
  ⟨3285474,3589292⟩,
  ⟨3285426,3589249⟩,
  ⟨3285377,3589206⟩,
  ⟨3285329,3589163⟩,
  ⟨3285281,3589120⟩,
  ⟨3285232,3589077⟩
]

theorem screenA156000Block12064_12096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12064 screenA156000Boundary12096 screenA156000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12064 screenA156000Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12096_12128 : List CellEndpoint := [
  ⟨3285184,3589034⟩,
  ⟨3285135,3588991⟩,
  ⟨3285087,3588947⟩,
  ⟨3285039,3588904⟩,
  ⟨3284990,3588861⟩,
  ⟨3284942,3588818⟩,
  ⟨3284893,3588775⟩,
  ⟨3284845,3588732⟩,
  ⟨3284797,3588689⟩,
  ⟨3284748,3588646⟩,
  ⟨3284700,3588603⟩,
  ⟨3284652,3588560⟩,
  ⟨3284603,3588517⟩,
  ⟨3284555,3588473⟩,
  ⟨3284507,3588430⟩,
  ⟨3284458,3588387⟩,
  ⟨3284410,3588344⟩,
  ⟨3284361,3588301⟩,
  ⟨3284313,3588258⟩,
  ⟨3284265,3588215⟩,
  ⟨3284216,3588172⟩,
  ⟨3284168,3588129⟩,
  ⟨3284120,3588086⟩,
  ⟨3284071,3588043⟩,
  ⟨3284023,3588000⟩,
  ⟨3283975,3587957⟩,
  ⟨3283927,3587914⟩,
  ⟨3283878,3587871⟩,
  ⟨3283830,3587828⟩,
  ⟨3283782,3587785⟩,
  ⟨3283733,3587742⟩,
  ⟨3283685,3587699⟩
]

theorem screenA156000Block12096_12128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12096 screenA156000Boundary12128 screenA156000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12096 screenA156000Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12128_12160 : List CellEndpoint := [
  ⟨3283637,3587656⟩,
  ⟨3283588,3587613⟩,
  ⟨3283540,3587570⟩,
  ⟨3283492,3587527⟩,
  ⟨3283444,3587484⟩,
  ⟨3283395,3587441⟩,
  ⟨3283347,3587398⟩,
  ⟨3283299,3587355⟩,
  ⟨3283250,3587312⟩,
  ⟨3283202,3587269⟩,
  ⟨3283154,3587226⟩,
  ⟨3283106,3587183⟩,
  ⟨3283057,3587140⟩,
  ⟨3283009,3587097⟩,
  ⟨3282961,3587054⟩,
  ⟨3282912,3587011⟩,
  ⟨3282864,3586968⟩,
  ⟨3282816,3586925⟩,
  ⟨3282768,3586882⟩,
  ⟨3282719,3586839⟩,
  ⟨3282671,3586796⟩,
  ⟨3282623,3586753⟩,
  ⟨3282575,3586710⟩,
  ⟨3282527,3586667⟩,
  ⟨3282478,3586624⟩,
  ⟨3282430,3586581⟩,
  ⟨3282382,3586538⟩,
  ⟨3282334,3586496⟩,
  ⟨3282285,3586453⟩,
  ⟨3282237,3586410⟩,
  ⟨3282189,3586367⟩,
  ⟨3282141,3586324⟩
]

theorem screenA156000Block12128_12160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12128 screenA156000Boundary12160 screenA156000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12128 screenA156000Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12160_12192 : List CellEndpoint := [
  ⟨3282093,3586281⟩,
  ⟨3282044,3586238⟩,
  ⟨3281996,3586195⟩,
  ⟨3281948,3586152⟩,
  ⟨3281900,3586109⟩,
  ⟨3281852,3586066⟩,
  ⟨3281803,3586024⟩,
  ⟨3281755,3585981⟩,
  ⟨3281707,3585938⟩,
  ⟨3281659,3585895⟩,
  ⟨3281611,3585852⟩,
  ⟨3281563,3585809⟩,
  ⟨3281514,3585766⟩,
  ⟨3281466,3585723⟩,
  ⟨3281418,3585681⟩,
  ⟨3281370,3585638⟩,
  ⟨3281322,3585595⟩,
  ⟨3281274,3585552⟩,
  ⟨3281225,3585509⟩,
  ⟨3281177,3585466⟩,
  ⟨3281129,3585423⟩,
  ⟨3281081,3585381⟩,
  ⟨3281033,3585338⟩,
  ⟨3280985,3585295⟩,
  ⟨3280937,3585252⟩,
  ⟨3280888,3585209⟩,
  ⟨3280840,3585166⟩,
  ⟨3280792,3585123⟩,
  ⟨3280744,3585081⟩,
  ⟨3280696,3585038⟩,
  ⟨3280648,3584995⟩,
  ⟨3280600,3584952⟩
]

theorem screenA156000Block12160_12192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12160 screenA156000Boundary12192 screenA156000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12160 screenA156000Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12192_12224 : List CellEndpoint := [
  ⟨3280552,3584909⟩,
  ⟨3280504,3584867⟩,
  ⟨3280455,3584824⟩,
  ⟨3280407,3584781⟩,
  ⟨3280359,3584738⟩,
  ⟨3280311,3584695⟩,
  ⟨3280263,3584653⟩,
  ⟨3280215,3584610⟩,
  ⟨3280167,3584567⟩,
  ⟨3280119,3584524⟩,
  ⟨3280071,3584481⟩,
  ⟨3280023,3584439⟩,
  ⟨3279975,3584396⟩,
  ⟨3279927,3584353⟩,
  ⟨3279878,3584310⟩,
  ⟨3279830,3584268⟩,
  ⟨3279782,3584225⟩,
  ⟨3279734,3584182⟩,
  ⟨3279686,3584139⟩,
  ⟨3279638,3584096⟩,
  ⟨3279590,3584054⟩,
  ⟨3279542,3584011⟩,
  ⟨3279494,3583968⟩,
  ⟨3279446,3583925⟩,
  ⟨3279398,3583883⟩,
  ⟨3279350,3583840⟩,
  ⟨3279302,3583797⟩,
  ⟨3279254,3583755⟩,
  ⟨3279206,3583712⟩,
  ⟨3279158,3583669⟩,
  ⟨3279110,3583626⟩,
  ⟨3279062,3583584⟩
]

theorem screenA156000Block12192_12224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12192 screenA156000Boundary12224 screenA156000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12192 screenA156000Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12224_12256 : List CellEndpoint := [
  ⟨3279014,3583541⟩,
  ⟨3278966,3583498⟩,
  ⟨3278918,3583455⟩,
  ⟨3278870,3583413⟩,
  ⟨3278822,3583370⟩,
  ⟨3278774,3583327⟩,
  ⟨3278726,3583285⟩,
  ⟨3278678,3583242⟩,
  ⟨3278630,3583199⟩,
  ⟨3278582,3583157⟩,
  ⟨3278534,3583114⟩,
  ⟨3278486,3583071⟩,
  ⟨3278438,3583029⟩,
  ⟨3278390,3582986⟩,
  ⟨3278342,3582943⟩,
  ⟨3278294,3582901⟩,
  ⟨3278246,3582858⟩,
  ⟨3278198,3582815⟩,
  ⟨3278150,3582773⟩,
  ⟨3278102,3582730⟩,
  ⟨3278054,3582687⟩,
  ⟨3278006,3582645⟩,
  ⟨3277958,3582602⟩,
  ⟨3277910,3582559⟩,
  ⟨3277863,3582517⟩,
  ⟨3277815,3582474⟩,
  ⟨3277767,3582431⟩,
  ⟨3277719,3582389⟩,
  ⟨3277671,3582346⟩,
  ⟨3277623,3582303⟩,
  ⟨3277575,3582261⟩,
  ⟨3277527,3582218⟩
]

theorem screenA156000Block12224_12256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12224 screenA156000Boundary12256 screenA156000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12224 screenA156000Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12256_12288 : List CellEndpoint := [
  ⟨3277479,3582176⟩,
  ⟨3277431,3582133⟩,
  ⟨3277383,3582090⟩,
  ⟨3277335,3582048⟩,
  ⟨3277287,3582005⟩,
  ⟨3277239,3581962⟩,
  ⟨3277192,3581920⟩,
  ⟨3277144,3581877⟩,
  ⟨3277096,3581835⟩,
  ⟨3277048,3581792⟩,
  ⟨3277000,3581750⟩,
  ⟨3276952,3581707⟩,
  ⟨3276904,3581664⟩,
  ⟨3276856,3581622⟩,
  ⟨3276808,3581579⟩,
  ⟨3276761,3581537⟩,
  ⟨3276713,3581494⟩,
  ⟨3276665,3581451⟩,
  ⟨3276617,3581409⟩,
  ⟨3276569,3581366⟩,
  ⟨3276521,3581324⟩,
  ⟨3276473,3581281⟩,
  ⟨3276426,3581239⟩,
  ⟨3276378,3581196⟩,
  ⟨3276330,3581154⟩,
  ⟨3276282,3581111⟩,
  ⟨3276234,3581068⟩,
  ⟨3276186,3581026⟩,
  ⟨3276139,3580983⟩,
  ⟨3276091,3580941⟩,
  ⟨3276043,3580898⟩,
  ⟨3275995,3580856⟩
]

theorem screenA156000Block12256_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12256 screenA156000Boundary12288 screenA156000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12256 screenA156000Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11776_11840 : List CellEndpoint := screenA156000Rows11776_11808++screenA156000Rows11808_11840
theorem screenA156000Block11776_11840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11776 screenA156000Boundary11840 screenA156000Rows11776_11840 :=
  screenA156000Block11776_11808.append screenA156000Block11808_11840

def screenA156000Rows11840_11904 : List CellEndpoint := screenA156000Rows11840_11872++screenA156000Rows11872_11904
theorem screenA156000Block11840_11904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11840 screenA156000Boundary11904 screenA156000Rows11840_11904 :=
  screenA156000Block11840_11872.append screenA156000Block11872_11904

def screenA156000Rows11776_11904 : List CellEndpoint := screenA156000Rows11776_11840++screenA156000Rows11840_11904
theorem screenA156000Block11776_11904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11776 screenA156000Boundary11904 screenA156000Rows11776_11904 :=
  screenA156000Block11776_11840.append screenA156000Block11840_11904

def screenA156000Rows11904_11968 : List CellEndpoint := screenA156000Rows11904_11936++screenA156000Rows11936_11968
theorem screenA156000Block11904_11968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11904 screenA156000Boundary11968 screenA156000Rows11904_11968 :=
  screenA156000Block11904_11936.append screenA156000Block11936_11968

def screenA156000Rows11968_12032 : List CellEndpoint := screenA156000Rows11968_12000++screenA156000Rows12000_12032
theorem screenA156000Block11968_12032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11968 screenA156000Boundary12032 screenA156000Rows11968_12032 :=
  screenA156000Block11968_12000.append screenA156000Block12000_12032

def screenA156000Rows11904_12032 : List CellEndpoint := screenA156000Rows11904_11968++screenA156000Rows11968_12032
theorem screenA156000Block11904_12032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11904 screenA156000Boundary12032 screenA156000Rows11904_12032 :=
  screenA156000Block11904_11968.append screenA156000Block11968_12032

def screenA156000Rows11776_12032 : List CellEndpoint := screenA156000Rows11776_11904++screenA156000Rows11904_12032
theorem screenA156000Block11776_12032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11776 screenA156000Boundary12032 screenA156000Rows11776_12032 :=
  screenA156000Block11776_11904.append screenA156000Block11904_12032

def screenA156000Rows12032_12096 : List CellEndpoint := screenA156000Rows12032_12064++screenA156000Rows12064_12096
theorem screenA156000Block12032_12096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12032 screenA156000Boundary12096 screenA156000Rows12032_12096 :=
  screenA156000Block12032_12064.append screenA156000Block12064_12096

def screenA156000Rows12096_12160 : List CellEndpoint := screenA156000Rows12096_12128++screenA156000Rows12128_12160
theorem screenA156000Block12096_12160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12096 screenA156000Boundary12160 screenA156000Rows12096_12160 :=
  screenA156000Block12096_12128.append screenA156000Block12128_12160

def screenA156000Rows12032_12160 : List CellEndpoint := screenA156000Rows12032_12096++screenA156000Rows12096_12160
theorem screenA156000Block12032_12160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12032 screenA156000Boundary12160 screenA156000Rows12032_12160 :=
  screenA156000Block12032_12096.append screenA156000Block12096_12160

def screenA156000Rows12160_12224 : List CellEndpoint := screenA156000Rows12160_12192++screenA156000Rows12192_12224
theorem screenA156000Block12160_12224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12160 screenA156000Boundary12224 screenA156000Rows12160_12224 :=
  screenA156000Block12160_12192.append screenA156000Block12192_12224

def screenA156000Rows12224_12288 : List CellEndpoint := screenA156000Rows12224_12256++screenA156000Rows12256_12288
theorem screenA156000Block12224_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12224 screenA156000Boundary12288 screenA156000Rows12224_12288 :=
  screenA156000Block12224_12256.append screenA156000Block12256_12288

def screenA156000Rows12160_12288 : List CellEndpoint := screenA156000Rows12160_12224++screenA156000Rows12224_12288
theorem screenA156000Block12160_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12160 screenA156000Boundary12288 screenA156000Rows12160_12288 :=
  screenA156000Block12160_12224.append screenA156000Block12224_12288

def screenA156000Rows12032_12288 : List CellEndpoint := screenA156000Rows12032_12160++screenA156000Rows12160_12288
theorem screenA156000Block12032_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12032 screenA156000Boundary12288 screenA156000Rows12032_12288 :=
  screenA156000Block12032_12160.append screenA156000Block12160_12288

def screenA156000Rows11776_12288 : List CellEndpoint := screenA156000Rows11776_12032++screenA156000Rows12032_12288
theorem screenA156000Block11776_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11776 screenA156000Boundary12288 screenA156000Rows11776_12288 :=
  screenA156000Block11776_12032.append screenA156000Block12032_12288

end V8.RealModel.ScreenGrid
