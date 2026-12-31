import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows13824_13856 : List CellEndpoint := [
  ⟨3084928,3408584⟩,
  ⟨3084883,3408545⟩,
  ⟨3084837,3408505⟩,
  ⟨3084792,3408466⟩,
  ⟨3084746,3408427⟩,
  ⟨3084701,3408387⟩,
  ⟨3084655,3408348⟩,
  ⟨3084610,3408308⟩,
  ⟨3084565,3408269⟩,
  ⟨3084519,3408229⟩,
  ⟨3084474,3408190⟩,
  ⟨3084428,3408150⟩,
  ⟨3084383,3408111⟩,
  ⟨3084337,3408071⟩,
  ⟨3084292,3408032⟩,
  ⟨3084246,3407993⟩,
  ⟨3084201,3407953⟩,
  ⟨3084156,3407914⟩,
  ⟨3084110,3407874⟩,
  ⟨3084065,3407835⟩,
  ⟨3084019,3407795⟩,
  ⟨3083974,3407756⟩,
  ⟨3083928,3407717⟩,
  ⟨3083883,3407677⟩,
  ⟨3083837,3407638⟩,
  ⟨3083792,3407598⟩,
  ⟨3083747,3407559⟩,
  ⟨3083701,3407520⟩,
  ⟨3083656,3407480⟩,
  ⟨3083610,3407441⟩,
  ⟨3083565,3407401⟩,
  ⟨3083520,3407362⟩
]

theorem screenA106600Block13824_13856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13824 screenA106600Boundary13856 screenA106600Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13824 screenA106600Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13856_13888 : List CellEndpoint := [
  ⟨3083474,3407323⟩,
  ⟨3083429,3407283⟩,
  ⟨3083383,3407244⟩,
  ⟨3083338,3407204⟩,
  ⟨3083293,3407165⟩,
  ⟨3083247,3407126⟩,
  ⟨3083202,3407086⟩,
  ⟨3083156,3407047⟩,
  ⟨3083111,3407008⟩,
  ⟨3083066,3406968⟩,
  ⟨3083020,3406929⟩,
  ⟨3082975,3406889⟩,
  ⟨3082929,3406850⟩,
  ⟨3082884,3406811⟩,
  ⟨3082839,3406771⟩,
  ⟨3082793,3406732⟩,
  ⟨3082748,3406693⟩,
  ⟨3082703,3406653⟩,
  ⟨3082657,3406614⟩,
  ⟨3082612,3406575⟩,
  ⟨3082566,3406535⟩,
  ⟨3082521,3406496⟩,
  ⟨3082476,3406457⟩,
  ⟨3082430,3406417⟩,
  ⟨3082385,3406378⟩,
  ⟨3082340,3406338⟩,
  ⟨3082294,3406299⟩,
  ⟨3082249,3406260⟩,
  ⟨3082204,3406221⟩,
  ⟨3082158,3406181⟩,
  ⟨3082113,3406142⟩,
  ⟨3082068,3406103⟩
]

theorem screenA106600Block13856_13888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13856 screenA106600Boundary13888 screenA106600Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13856 screenA106600Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13888_13920 : List CellEndpoint := [
  ⟨3082022,3406063⟩,
  ⟨3081977,3406024⟩,
  ⟨3081932,3405985⟩,
  ⟨3081886,3405945⟩,
  ⟨3081841,3405906⟩,
  ⟨3081796,3405867⟩,
  ⟨3081750,3405827⟩,
  ⟨3081705,3405788⟩,
  ⟨3081660,3405749⟩,
  ⟨3081614,3405709⟩,
  ⟨3081569,3405670⟩,
  ⟨3081524,3405631⟩,
  ⟨3081478,3405592⟩,
  ⟨3081433,3405552⟩,
  ⟨3081388,3405513⟩,
  ⟨3081343,3405474⟩,
  ⟨3081297,3405434⟩,
  ⟨3081252,3405395⟩,
  ⟨3081207,3405356⟩,
  ⟨3081161,3405317⟩,
  ⟨3081116,3405277⟩,
  ⟨3081071,3405238⟩,
  ⟨3081026,3405199⟩,
  ⟨3080980,3405160⟩,
  ⟨3080935,3405120⟩,
  ⟨3080890,3405081⟩,
  ⟨3080844,3405042⟩,
  ⟨3080799,3405003⟩,
  ⟨3080754,3404963⟩,
  ⟨3080709,3404924⟩,
  ⟨3080663,3404885⟩,
  ⟨3080618,3404846⟩
]

theorem screenA106600Block13888_13920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13888 screenA106600Boundary13920 screenA106600Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13888 screenA106600Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13920_13952 : List CellEndpoint := [
  ⟨3080573,3404806⟩,
  ⟨3080528,3404767⟩,
  ⟨3080482,3404728⟩,
  ⟨3080437,3404689⟩,
  ⟨3080392,3404649⟩,
  ⟨3080347,3404610⟩,
  ⟨3080301,3404571⟩,
  ⟨3080256,3404532⟩,
  ⟨3080211,3404493⟩,
  ⟨3080166,3404453⟩,
  ⟨3080120,3404414⟩,
  ⟨3080075,3404375⟩,
  ⟨3080030,3404336⟩,
  ⟨3079985,3404296⟩,
  ⟨3079939,3404257⟩,
  ⟨3079894,3404218⟩,
  ⟨3079849,3404179⟩,
  ⟨3079804,3404140⟩,
  ⟨3079759,3404100⟩,
  ⟨3079713,3404061⟩,
  ⟨3079668,3404022⟩,
  ⟨3079623,3403983⟩,
  ⟨3079578,3403944⟩,
  ⟨3079532,3403905⟩,
  ⟨3079487,3403865⟩,
  ⟨3079442,3403826⟩,
  ⟨3079397,3403787⟩,
  ⟨3079352,3403748⟩,
  ⟨3079306,3403709⟩,
  ⟨3079261,3403669⟩,
  ⟨3079216,3403630⟩,
  ⟨3079171,3403591⟩
]

theorem screenA106600Block13920_13952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13920 screenA106600Boundary13952 screenA106600Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13920 screenA106600Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13952_13984 : List CellEndpoint := [
  ⟨3079126,3403552⟩,
  ⟨3079081,3403513⟩,
  ⟨3079035,3403474⟩,
  ⟨3078990,3403435⟩,
  ⟨3078945,3403395⟩,
  ⟨3078900,3403356⟩,
  ⟨3078855,3403317⟩,
  ⟨3078809,3403278⟩,
  ⟨3078764,3403239⟩,
  ⟨3078719,3403200⟩,
  ⟨3078674,3403161⟩,
  ⟨3078629,3403121⟩,
  ⟨3078584,3403082⟩,
  ⟨3078539,3403043⟩,
  ⟨3078493,3403004⟩,
  ⟨3078448,3402965⟩,
  ⟨3078403,3402926⟩,
  ⟨3078358,3402887⟩,
  ⟨3078313,3402848⟩,
  ⟨3078268,3402808⟩,
  ⟨3078223,3402769⟩,
  ⟨3078177,3402730⟩,
  ⟨3078132,3402691⟩,
  ⟨3078087,3402652⟩,
  ⟨3078042,3402613⟩,
  ⟨3077997,3402574⟩,
  ⟨3077952,3402535⟩,
  ⟨3077907,3402496⟩,
  ⟨3077861,3402456⟩,
  ⟨3077816,3402417⟩,
  ⟨3077771,3402378⟩,
  ⟨3077726,3402339⟩
]

theorem screenA106600Block13952_13984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13952 screenA106600Boundary13984 screenA106600Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13952 screenA106600Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13984_14016 : List CellEndpoint := [
  ⟨3077681,3402300⟩,
  ⟨3077636,3402261⟩,
  ⟨3077591,3402222⟩,
  ⟨3077546,3402183⟩,
  ⟨3077501,3402144⟩,
  ⟨3077455,3402105⟩,
  ⟨3077410,3402066⟩,
  ⟨3077365,3402027⟩,
  ⟨3077320,3401988⟩,
  ⟨3077275,3401948⟩,
  ⟨3077230,3401909⟩,
  ⟨3077185,3401870⟩,
  ⟨3077140,3401831⟩,
  ⟨3077095,3401792⟩,
  ⟨3077050,3401753⟩,
  ⟨3077005,3401714⟩,
  ⟨3076959,3401675⟩,
  ⟨3076914,3401636⟩,
  ⟨3076869,3401597⟩,
  ⟨3076824,3401558⟩,
  ⟨3076779,3401519⟩,
  ⟨3076734,3401480⟩,
  ⟨3076689,3401441⟩,
  ⟨3076644,3401402⟩,
  ⟨3076599,3401363⟩,
  ⟨3076554,3401324⟩,
  ⟨3076509,3401285⟩,
  ⟨3076464,3401246⟩,
  ⟨3076419,3401207⟩,
  ⟨3076374,3401168⟩,
  ⟨3076329,3401129⟩,
  ⟨3076284,3401090⟩
]

theorem screenA106600Block13984_14016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13984 screenA106600Boundary14016 screenA106600Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13984 screenA106600Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14016_14048 : List CellEndpoint := [
  ⟨3076239,3401051⟩,
  ⟨3076194,3401012⟩,
  ⟨3076149,3400973⟩,
  ⟨3076103,3400934⟩,
  ⟨3076058,3400895⟩,
  ⟨3076013,3400856⟩,
  ⟨3075968,3400817⟩,
  ⟨3075923,3400778⟩,
  ⟨3075878,3400739⟩,
  ⟨3075833,3400700⟩,
  ⟨3075788,3400661⟩,
  ⟨3075743,3400622⟩,
  ⟨3075698,3400583⟩,
  ⟨3075653,3400544⟩,
  ⟨3075608,3400505⟩,
  ⟨3075563,3400466⟩,
  ⟨3075518,3400427⟩,
  ⟨3075473,3400388⟩,
  ⟨3075428,3400349⟩,
  ⟨3075383,3400310⟩,
  ⟨3075338,3400271⟩,
  ⟨3075293,3400232⟩,
  ⟨3075248,3400193⟩,
  ⟨3075203,3400154⟩,
  ⟨3075158,3400115⟩,
  ⟨3075113,3400076⟩,
  ⟨3075068,3400037⟩,
  ⟨3075023,3399998⟩,
  ⟨3074978,3399959⟩,
  ⟨3074933,3399920⟩,
  ⟨3074888,3399882⟩,
  ⟨3074844,3399843⟩
]

theorem screenA106600Block14016_14048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14016 screenA106600Boundary14048 screenA106600Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14016 screenA106600Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14048_14080 : List CellEndpoint := [
  ⟨3074799,3399804⟩,
  ⟨3074754,3399765⟩,
  ⟨3074709,3399726⟩,
  ⟨3074664,3399687⟩,
  ⟨3074619,3399648⟩,
  ⟨3074574,3399609⟩,
  ⟨3074529,3399570⟩,
  ⟨3074484,3399531⟩,
  ⟨3074439,3399492⟩,
  ⟨3074394,3399453⟩,
  ⟨3074349,3399414⟩,
  ⟨3074304,3399376⟩,
  ⟨3074259,3399337⟩,
  ⟨3074214,3399298⟩,
  ⟨3074169,3399259⟩,
  ⟨3074124,3399220⟩,
  ⟨3074079,3399181⟩,
  ⟨3074035,3399142⟩,
  ⟨3073990,3399103⟩,
  ⟨3073945,3399064⟩,
  ⟨3073900,3399026⟩,
  ⟨3073855,3398987⟩,
  ⟨3073810,3398948⟩,
  ⟨3073765,3398909⟩,
  ⟨3073720,3398870⟩,
  ⟨3073675,3398831⟩,
  ⟨3073630,3398792⟩,
  ⟨3073585,3398753⟩,
  ⟨3073541,3398715⟩,
  ⟨3073496,3398676⟩,
  ⟨3073451,3398637⟩,
  ⟨3073406,3398598⟩
]

theorem screenA106600Block14048_14080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14048 screenA106600Boundary14080 screenA106600Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14048 screenA106600Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14080_14112 : List CellEndpoint := [
  ⟨3073361,3398559⟩,
  ⟨3073316,3398520⟩,
  ⟨3073271,3398481⟩,
  ⟨3073226,3398443⟩,
  ⟨3073181,3398404⟩,
  ⟨3073137,3398365⟩,
  ⟨3073092,3398326⟩,
  ⟨3073047,3398287⟩,
  ⟨3073002,3398248⟩,
  ⟨3072957,3398210⟩,
  ⟨3072912,3398171⟩,
  ⟨3072867,3398132⟩,
  ⟨3072823,3398093⟩,
  ⟨3072778,3398054⟩,
  ⟨3072733,3398015⟩,
  ⟨3072688,3397977⟩,
  ⟨3072643,3397938⟩,
  ⟨3072598,3397899⟩,
  ⟨3072553,3397860⟩,
  ⟨3072508,3397821⟩,
  ⟨3072464,3397783⟩,
  ⟨3072419,3397744⟩,
  ⟨3072374,3397705⟩,
  ⟨3072329,3397666⟩,
  ⟨3072284,3397627⟩,
  ⟨3072239,3397588⟩,
  ⟨3072195,3397550⟩,
  ⟨3072150,3397511⟩,
  ⟨3072105,3397472⟩,
  ⟨3072060,3397433⟩,
  ⟨3072015,3397395⟩,
  ⟨3071970,3397356⟩
]

theorem screenA106600Block14080_14112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14080 screenA106600Boundary14112 screenA106600Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14080 screenA106600Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14112_14144 : List CellEndpoint := [
  ⟨3071926,3397317⟩,
  ⟨3071881,3397278⟩,
  ⟨3071836,3397239⟩,
  ⟨3071791,3397201⟩,
  ⟨3071746,3397162⟩,
  ⟨3071701,3397123⟩,
  ⟨3071657,3397084⟩,
  ⟨3071612,3397046⟩,
  ⟨3071567,3397007⟩,
  ⟨3071522,3396968⟩,
  ⟨3071477,3396929⟩,
  ⟨3071433,3396891⟩,
  ⟨3071388,3396852⟩,
  ⟨3071343,3396813⟩,
  ⟨3071298,3396774⟩,
  ⟨3071253,3396736⟩,
  ⟨3071209,3396697⟩,
  ⟨3071164,3396658⟩,
  ⟨3071119,3396619⟩,
  ⟨3071074,3396581⟩,
  ⟨3071030,3396542⟩,
  ⟨3070985,3396503⟩,
  ⟨3070940,3396464⟩,
  ⟨3070895,3396426⟩,
  ⟨3070850,3396387⟩,
  ⟨3070806,3396348⟩,
  ⟨3070761,3396310⟩,
  ⟨3070716,3396271⟩,
  ⟨3070671,3396232⟩,
  ⟨3070627,3396193⟩,
  ⟨3070582,3396155⟩,
  ⟨3070537,3396116⟩
]

theorem screenA106600Block14112_14144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14112 screenA106600Boundary14144 screenA106600Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14112 screenA106600Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14144_14176 : List CellEndpoint := [
  ⟨3070492,3396077⟩,
  ⟨3070448,3396039⟩,
  ⟨3070403,3396000⟩,
  ⟨3070358,3395961⟩,
  ⟨3070313,3395922⟩,
  ⟨3070269,3395884⟩,
  ⟨3070224,3395845⟩,
  ⟨3070179,3395806⟩,
  ⟨3070134,3395768⟩,
  ⟨3070090,3395729⟩,
  ⟨3070045,3395690⟩,
  ⟨3070000,3395652⟩,
  ⟨3069956,3395613⟩,
  ⟨3069911,3395574⟩,
  ⟨3069866,3395536⟩,
  ⟨3069821,3395497⟩,
  ⟨3069777,3395458⟩,
  ⟨3069732,3395420⟩,
  ⟨3069687,3395381⟩,
  ⟨3069643,3395342⟩,
  ⟨3069598,3395304⟩,
  ⟨3069553,3395265⟩,
  ⟨3069508,3395226⟩,
  ⟨3069464,3395188⟩,
  ⟨3069419,3395149⟩,
  ⟨3069374,3395110⟩,
  ⟨3069330,3395072⟩,
  ⟨3069285,3395033⟩,
  ⟨3069240,3394995⟩,
  ⟨3069196,3394956⟩,
  ⟨3069151,3394917⟩,
  ⟨3069106,3394879⟩
]

theorem screenA106600Block14144_14176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14144 screenA106600Boundary14176 screenA106600Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14144 screenA106600Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14176_14208 : List CellEndpoint := [
  ⟨3069062,3394840⟩,
  ⟨3069017,3394801⟩,
  ⟨3068972,3394763⟩,
  ⟨3068928,3394724⟩,
  ⟨3068883,3394685⟩,
  ⟨3068838,3394647⟩,
  ⟨3068794,3394608⟩,
  ⟨3068749,3394570⟩,
  ⟨3068704,3394531⟩,
  ⟨3068660,3394492⟩,
  ⟨3068615,3394454⟩,
  ⟨3068570,3394415⟩,
  ⟨3068526,3394377⟩,
  ⟨3068481,3394338⟩,
  ⟨3068436,3394299⟩,
  ⟨3068392,3394261⟩,
  ⟨3068347,3394222⟩,
  ⟨3068303,3394184⟩,
  ⟨3068258,3394145⟩,
  ⟨3068213,3394106⟩,
  ⟨3068169,3394068⟩,
  ⟨3068124,3394029⟩,
  ⟨3068079,3393991⟩,
  ⟨3068035,3393952⟩,
  ⟨3067990,3393914⟩,
  ⟨3067946,3393875⟩,
  ⟨3067901,3393836⟩,
  ⟨3067856,3393798⟩,
  ⟨3067812,3393759⟩,
  ⟨3067767,3393721⟩,
  ⟨3067722,3393682⟩,
  ⟨3067678,3393644⟩
]

theorem screenA106600Block14176_14208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14176 screenA106600Boundary14208 screenA106600Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14176 screenA106600Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14208_14240 : List CellEndpoint := [
  ⟨3067633,3393605⟩,
  ⟨3067589,3393567⟩,
  ⟨3067544,3393528⟩,
  ⟨3067499,3393489⟩,
  ⟨3067455,3393451⟩,
  ⟨3067410,3393412⟩,
  ⟨3067366,3393374⟩,
  ⟨3067321,3393335⟩,
  ⟨3067277,3393297⟩,
  ⟨3067232,3393258⟩,
  ⟨3067187,3393220⟩,
  ⟨3067143,3393181⟩,
  ⟨3067098,3393143⟩,
  ⟨3067054,3393104⟩,
  ⟨3067009,3393066⟩,
  ⟨3066964,3393027⟩,
  ⟨3066920,3392989⟩,
  ⟨3066875,3392950⟩,
  ⟨3066831,3392911⟩,
  ⟨3066786,3392873⟩,
  ⟨3066742,3392834⟩,
  ⟨3066697,3392796⟩,
  ⟨3066653,3392757⟩,
  ⟨3066608,3392719⟩,
  ⟨3066563,3392680⟩,
  ⟨3066519,3392642⟩,
  ⟨3066474,3392603⟩,
  ⟨3066430,3392565⟩,
  ⟨3066385,3392526⟩,
  ⟨3066341,3392488⟩,
  ⟨3066296,3392450⟩,
  ⟨3066252,3392411⟩
]

theorem screenA106600Block14208_14240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14208 screenA106600Boundary14240 screenA106600Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14208 screenA106600Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14240_14272 : List CellEndpoint := [
  ⟨3066207,3392373⟩,
  ⟨3066163,3392334⟩,
  ⟨3066118,3392296⟩,
  ⟨3066074,3392257⟩,
  ⟨3066029,3392219⟩,
  ⟨3065984,3392180⟩,
  ⟨3065940,3392142⟩,
  ⟨3065895,3392103⟩,
  ⟨3065851,3392065⟩,
  ⟨3065806,3392026⟩,
  ⟨3065762,3391988⟩,
  ⟨3065717,3391949⟩,
  ⟨3065673,3391911⟩,
  ⟨3065628,3391873⟩,
  ⟨3065584,3391834⟩,
  ⟨3065539,3391796⟩,
  ⟨3065495,3391757⟩,
  ⟨3065450,3391719⟩,
  ⟨3065406,3391680⟩,
  ⟨3065361,3391642⟩,
  ⟨3065317,3391603⟩,
  ⟨3065272,3391565⟩,
  ⟨3065228,3391527⟩,
  ⟨3065183,3391488⟩,
  ⟨3065139,3391450⟩,
  ⟨3065094,3391411⟩,
  ⟨3065050,3391373⟩,
  ⟨3065005,3391334⟩,
  ⟨3064961,3391296⟩,
  ⟨3064916,3391258⟩,
  ⟨3064872,3391219⟩,
  ⟨3064828,3391181⟩
]

theorem screenA106600Block14240_14272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14240 screenA106600Boundary14272 screenA106600Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14240 screenA106600Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14272_14304 : List CellEndpoint := [
  ⟨3064783,3391142⟩,
  ⟨3064739,3391104⟩,
  ⟨3064694,3391066⟩,
  ⟨3064650,3391027⟩,
  ⟨3064605,3390989⟩,
  ⟨3064561,3390950⟩,
  ⟨3064516,3390912⟩,
  ⟨3064472,3390874⟩,
  ⟨3064427,3390835⟩,
  ⟨3064383,3390797⟩,
  ⟨3064339,3390758⟩,
  ⟨3064294,3390720⟩,
  ⟨3064250,3390682⟩,
  ⟨3064205,3390643⟩,
  ⟨3064161,3390605⟩,
  ⟨3064116,3390567⟩,
  ⟨3064072,3390528⟩,
  ⟨3064028,3390490⟩,
  ⟨3063983,3390452⟩,
  ⟨3063939,3390413⟩,
  ⟨3063894,3390375⟩,
  ⟨3063850,3390336⟩,
  ⟨3063805,3390298⟩,
  ⟨3063761,3390260⟩,
  ⟨3063717,3390221⟩,
  ⟨3063672,3390183⟩,
  ⟨3063628,3390145⟩,
  ⟨3063583,3390106⟩,
  ⟨3063539,3390068⟩,
  ⟨3063495,3390030⟩,
  ⟨3063450,3389991⟩,
  ⟨3063406,3389953⟩
]

theorem screenA106600Block14272_14304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14272 screenA106600Boundary14304 screenA106600Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14272 screenA106600Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14304_14336 : List CellEndpoint := [
  ⟨3063361,3389915⟩,
  ⟨3063317,3389876⟩,
  ⟨3063273,3389838⟩,
  ⟨3063228,3389800⟩,
  ⟨3063184,3389761⟩,
  ⟨3063139,3389723⟩,
  ⟨3063095,3389685⟩,
  ⟨3063051,3389646⟩,
  ⟨3063006,3389608⟩,
  ⟨3062962,3389570⟩,
  ⟨3062918,3389531⟩,
  ⟨3062873,3389493⟩,
  ⟨3062829,3389455⟩,
  ⟨3062785,3389417⟩,
  ⟨3062740,3389378⟩,
  ⟨3062696,3389340⟩,
  ⟨3062651,3389302⟩,
  ⟨3062607,3389263⟩,
  ⟨3062563,3389225⟩,
  ⟨3062518,3389187⟩,
  ⟨3062474,3389148⟩,
  ⟨3062430,3389110⟩,
  ⟨3062385,3389072⟩,
  ⟨3062341,3389034⟩,
  ⟨3062297,3388995⟩,
  ⟨3062252,3388957⟩,
  ⟨3062208,3388919⟩,
  ⟨3062164,3388881⟩,
  ⟨3062119,3388842⟩,
  ⟨3062075,3388804⟩,
  ⟨3062031,3388766⟩,
  ⟨3061986,3388727⟩
]

theorem screenA106600Block14304_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14304 screenA106600Boundary14336 screenA106600Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14304 screenA106600Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13824_13888 : List CellEndpoint := screenA106600Rows13824_13856++screenA106600Rows13856_13888
theorem screenA106600Block13824_13888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13824 screenA106600Boundary13888 screenA106600Rows13824_13888 :=
  screenA106600Block13824_13856.append screenA106600Block13856_13888

def screenA106600Rows13888_13952 : List CellEndpoint := screenA106600Rows13888_13920++screenA106600Rows13920_13952
theorem screenA106600Block13888_13952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13888 screenA106600Boundary13952 screenA106600Rows13888_13952 :=
  screenA106600Block13888_13920.append screenA106600Block13920_13952

def screenA106600Rows13824_13952 : List CellEndpoint := screenA106600Rows13824_13888++screenA106600Rows13888_13952
theorem screenA106600Block13824_13952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13824 screenA106600Boundary13952 screenA106600Rows13824_13952 :=
  screenA106600Block13824_13888.append screenA106600Block13888_13952

def screenA106600Rows13952_14016 : List CellEndpoint := screenA106600Rows13952_13984++screenA106600Rows13984_14016
theorem screenA106600Block13952_14016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13952 screenA106600Boundary14016 screenA106600Rows13952_14016 :=
  screenA106600Block13952_13984.append screenA106600Block13984_14016

def screenA106600Rows14016_14080 : List CellEndpoint := screenA106600Rows14016_14048++screenA106600Rows14048_14080
theorem screenA106600Block14016_14080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14016 screenA106600Boundary14080 screenA106600Rows14016_14080 :=
  screenA106600Block14016_14048.append screenA106600Block14048_14080

def screenA106600Rows13952_14080 : List CellEndpoint := screenA106600Rows13952_14016++screenA106600Rows14016_14080
theorem screenA106600Block13952_14080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13952 screenA106600Boundary14080 screenA106600Rows13952_14080 :=
  screenA106600Block13952_14016.append screenA106600Block14016_14080

def screenA106600Rows13824_14080 : List CellEndpoint := screenA106600Rows13824_13952++screenA106600Rows13952_14080
theorem screenA106600Block13824_14080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13824 screenA106600Boundary14080 screenA106600Rows13824_14080 :=
  screenA106600Block13824_13952.append screenA106600Block13952_14080

def screenA106600Rows14080_14144 : List CellEndpoint := screenA106600Rows14080_14112++screenA106600Rows14112_14144
theorem screenA106600Block14080_14144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14080 screenA106600Boundary14144 screenA106600Rows14080_14144 :=
  screenA106600Block14080_14112.append screenA106600Block14112_14144

def screenA106600Rows14144_14208 : List CellEndpoint := screenA106600Rows14144_14176++screenA106600Rows14176_14208
theorem screenA106600Block14144_14208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14144 screenA106600Boundary14208 screenA106600Rows14144_14208 :=
  screenA106600Block14144_14176.append screenA106600Block14176_14208

def screenA106600Rows14080_14208 : List CellEndpoint := screenA106600Rows14080_14144++screenA106600Rows14144_14208
theorem screenA106600Block14080_14208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14080 screenA106600Boundary14208 screenA106600Rows14080_14208 :=
  screenA106600Block14080_14144.append screenA106600Block14144_14208

def screenA106600Rows14208_14272 : List CellEndpoint := screenA106600Rows14208_14240++screenA106600Rows14240_14272
theorem screenA106600Block14208_14272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14208 screenA106600Boundary14272 screenA106600Rows14208_14272 :=
  screenA106600Block14208_14240.append screenA106600Block14240_14272

def screenA106600Rows14272_14336 : List CellEndpoint := screenA106600Rows14272_14304++screenA106600Rows14304_14336
theorem screenA106600Block14272_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14272 screenA106600Boundary14336 screenA106600Rows14272_14336 :=
  screenA106600Block14272_14304.append screenA106600Block14304_14336

def screenA106600Rows14208_14336 : List CellEndpoint := screenA106600Rows14208_14272++screenA106600Rows14272_14336
theorem screenA106600Block14208_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14208 screenA106600Boundary14336 screenA106600Rows14208_14336 :=
  screenA106600Block14208_14272.append screenA106600Block14272_14336

def screenA106600Rows14080_14336 : List CellEndpoint := screenA106600Rows14080_14208++screenA106600Rows14208_14336
theorem screenA106600Block14080_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14080 screenA106600Boundary14336 screenA106600Rows14080_14336 :=
  screenA106600Block14080_14208.append screenA106600Block14208_14336

def screenA106600Rows13824_14336 : List CellEndpoint := screenA106600Rows13824_14080++screenA106600Rows14080_14336
theorem screenA106600Block13824_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13824 screenA106600Boundary14336 screenA106600Rows13824_14336 :=
  screenA106600Block13824_14080.append screenA106600Block14080_14336

end V8.RealModel.ScreenGrid
