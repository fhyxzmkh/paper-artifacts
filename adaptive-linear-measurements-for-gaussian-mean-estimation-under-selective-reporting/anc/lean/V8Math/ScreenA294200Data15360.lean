import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows15360_15392 : List CellEndpoint := [
  ⟨3334044,3635998⟩,
  ⟨3334006,3635964⟩,
  ⟨3333968,3635931⟩,
  ⟨3333930,3635897⟩,
  ⟨3333893,3635864⟩,
  ⟨3333855,3635830⟩,
  ⟨3333817,3635797⟩,
  ⟨3333779,3635763⟩,
  ⟨3333741,3635730⟩,
  ⟨3333703,3635696⟩,
  ⟨3333665,3635663⟩,
  ⟨3333627,3635629⟩,
  ⟨3333589,3635595⟩,
  ⟨3333551,3635562⟩,
  ⟨3333513,3635528⟩,
  ⟨3333475,3635495⟩,
  ⟨3333437,3635461⟩,
  ⟨3333399,3635428⟩,
  ⟨3333362,3635394⟩,
  ⟨3333324,3635361⟩,
  ⟨3333286,3635327⟩,
  ⟨3333248,3635294⟩,
  ⟨3333210,3635260⟩,
  ⟨3333172,3635227⟩,
  ⟨3333134,3635193⟩,
  ⟨3333096,3635160⟩,
  ⟨3333058,3635126⟩,
  ⟨3333020,3635093⟩,
  ⟨3332983,3635059⟩,
  ⟨3332945,3635026⟩,
  ⟨3332907,3634992⟩,
  ⟨3332869,3634959⟩
]

theorem screenA294200Block15360_15392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary15392 screenA294200Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15360 screenA294200Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15392_15424 : List CellEndpoint := [
  ⟨3332831,3634925⟩,
  ⟨3332793,3634892⟩,
  ⟨3332755,3634858⟩,
  ⟨3332717,3634825⟩,
  ⟨3332679,3634791⟩,
  ⟨3332642,3634758⟩,
  ⟨3332604,3634724⟩,
  ⟨3332566,3634691⟩,
  ⟨3332528,3634657⟩,
  ⟨3332490,3634624⟩,
  ⟨3332452,3634590⟩,
  ⟨3332414,3634557⟩,
  ⟨3332377,3634523⟩,
  ⟨3332339,3634490⟩,
  ⟨3332301,3634456⟩,
  ⟨3332263,3634423⟩,
  ⟨3332225,3634389⟩,
  ⟨3332187,3634356⟩,
  ⟨3332149,3634322⟩,
  ⟨3332112,3634289⟩,
  ⟨3332074,3634255⟩,
  ⟨3332036,3634222⟩,
  ⟨3331998,3634189⟩,
  ⟨3331960,3634155⟩,
  ⟨3331922,3634122⟩,
  ⟨3331885,3634088⟩,
  ⟨3331847,3634055⟩,
  ⟨3331809,3634021⟩,
  ⟨3331771,3633988⟩,
  ⟨3331733,3633954⟩,
  ⟨3331695,3633921⟩,
  ⟨3331658,3633888⟩
]

theorem screenA294200Block15392_15424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15392 screenA294200Boundary15424 screenA294200Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15392 screenA294200Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15424_15456 : List CellEndpoint := [
  ⟨3331620,3633854⟩,
  ⟨3331582,3633821⟩,
  ⟨3331544,3633787⟩,
  ⟨3331506,3633754⟩,
  ⟨3331468,3633720⟩,
  ⟨3331431,3633687⟩,
  ⟨3331393,3633653⟩,
  ⟨3331355,3633620⟩,
  ⟨3331317,3633587⟩,
  ⟨3331279,3633553⟩,
  ⟨3331242,3633520⟩,
  ⟨3331204,3633486⟩,
  ⟨3331166,3633453⟩,
  ⟨3331128,3633420⟩,
  ⟨3331090,3633386⟩,
  ⟨3331053,3633353⟩,
  ⟨3331015,3633319⟩,
  ⟨3330977,3633286⟩,
  ⟨3330939,3633252⟩,
  ⟨3330901,3633219⟩,
  ⟨3330864,3633186⟩,
  ⟨3330826,3633152⟩,
  ⟨3330788,3633119⟩,
  ⟨3330750,3633085⟩,
  ⟨3330713,3633052⟩,
  ⟨3330675,3633019⟩,
  ⟨3330637,3632985⟩,
  ⟨3330599,3632952⟩,
  ⟨3330561,3632919⟩,
  ⟨3330524,3632885⟩,
  ⟨3330486,3632852⟩,
  ⟨3330448,3632818⟩
]

theorem screenA294200Block15424_15456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15424 screenA294200Boundary15456 screenA294200Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15424 screenA294200Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15456_15488 : List CellEndpoint := [
  ⟨3330410,3632785⟩,
  ⟨3330373,3632752⟩,
  ⟨3330335,3632718⟩,
  ⟨3330297,3632685⟩,
  ⟨3330259,3632652⟩,
  ⟨3330222,3632618⟩,
  ⟨3330184,3632585⟩,
  ⟨3330146,3632551⟩,
  ⟨3330108,3632518⟩,
  ⟨3330071,3632485⟩,
  ⟨3330033,3632451⟩,
  ⟨3329995,3632418⟩,
  ⟨3329957,3632385⟩,
  ⟨3329920,3632351⟩,
  ⟨3329882,3632318⟩,
  ⟨3329844,3632285⟩,
  ⟨3329806,3632251⟩,
  ⟨3329769,3632218⟩,
  ⟨3329731,3632185⟩,
  ⟨3329693,3632151⟩,
  ⟨3329655,3632118⟩,
  ⟨3329618,3632084⟩,
  ⟨3329580,3632051⟩,
  ⟨3329542,3632018⟩,
  ⟨3329505,3631984⟩,
  ⟨3329467,3631951⟩,
  ⟨3329429,3631918⟩,
  ⟨3329391,3631884⟩,
  ⟨3329354,3631851⟩,
  ⟨3329316,3631818⟩,
  ⟨3329278,3631785⟩,
  ⟨3329241,3631751⟩
]

theorem screenA294200Block15456_15488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15456 screenA294200Boundary15488 screenA294200Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15456 screenA294200Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15488_15520 : List CellEndpoint := [
  ⟨3329203,3631718⟩,
  ⟨3329165,3631685⟩,
  ⟨3329127,3631651⟩,
  ⟨3329090,3631618⟩,
  ⟨3329052,3631585⟩,
  ⟨3329014,3631551⟩,
  ⟨3328977,3631518⟩,
  ⟨3328939,3631485⟩,
  ⟨3328901,3631451⟩,
  ⟨3328864,3631418⟩,
  ⟨3328826,3631385⟩,
  ⟨3328788,3631352⟩,
  ⟨3328751,3631318⟩,
  ⟨3328713,3631285⟩,
  ⟨3328675,3631252⟩,
  ⟨3328637,3631218⟩,
  ⟨3328600,3631185⟩,
  ⟨3328562,3631152⟩,
  ⟨3328524,3631118⟩,
  ⟨3328487,3631085⟩,
  ⟨3328449,3631052⟩,
  ⟨3328411,3631019⟩,
  ⟨3328374,3630985⟩,
  ⟨3328336,3630952⟩,
  ⟨3328298,3630919⟩,
  ⟨3328261,3630886⟩,
  ⟨3328223,3630852⟩,
  ⟨3328185,3630819⟩,
  ⟨3328148,3630786⟩,
  ⟨3328110,3630752⟩,
  ⟨3328072,3630719⟩,
  ⟨3328035,3630686⟩
]

theorem screenA294200Block15488_15520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15488 screenA294200Boundary15520 screenA294200Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15488 screenA294200Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15520_15552 : List CellEndpoint := [
  ⟨3327997,3630653⟩,
  ⟨3327960,3630619⟩,
  ⟨3327922,3630586⟩,
  ⟨3327884,3630553⟩,
  ⟨3327847,3630520⟩,
  ⟨3327809,3630486⟩,
  ⟨3327771,3630453⟩,
  ⟨3327734,3630420⟩,
  ⟨3327696,3630387⟩,
  ⟨3327658,3630353⟩,
  ⟨3327621,3630320⟩,
  ⟨3327583,3630287⟩,
  ⟨3327546,3630254⟩,
  ⟨3327508,3630220⟩,
  ⟨3327470,3630187⟩,
  ⟨3327433,3630154⟩,
  ⟨3327395,3630121⟩,
  ⟨3327357,3630088⟩,
  ⟨3327320,3630054⟩,
  ⟨3327282,3630021⟩,
  ⟨3327245,3629988⟩,
  ⟨3327207,3629955⟩,
  ⟨3327169,3629921⟩,
  ⟨3327132,3629888⟩,
  ⟨3327094,3629855⟩,
  ⟨3327057,3629822⟩,
  ⟨3327019,3629789⟩,
  ⟨3326981,3629755⟩,
  ⟨3326944,3629722⟩,
  ⟨3326906,3629689⟩,
  ⟨3326869,3629656⟩,
  ⟨3326831,3629623⟩
]

theorem screenA294200Block15520_15552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15520 screenA294200Boundary15552 screenA294200Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15520 screenA294200Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15552_15584 : List CellEndpoint := [
  ⟨3326793,3629589⟩,
  ⟨3326756,3629556⟩,
  ⟨3326718,3629523⟩,
  ⟨3326681,3629490⟩,
  ⟨3326643,3629457⟩,
  ⟨3326606,3629423⟩,
  ⟨3326568,3629390⟩,
  ⟨3326530,3629357⟩,
  ⟨3326493,3629324⟩,
  ⟨3326455,3629291⟩,
  ⟨3326418,3629258⟩,
  ⟨3326380,3629224⟩,
  ⟨3326343,3629191⟩,
  ⟨3326305,3629158⟩,
  ⟨3326267,3629125⟩,
  ⟨3326230,3629092⟩,
  ⟨3326192,3629058⟩,
  ⟨3326155,3629025⟩,
  ⟨3326117,3628992⟩,
  ⟨3326080,3628959⟩,
  ⟨3326042,3628926⟩,
  ⟨3326005,3628893⟩,
  ⟨3325967,3628860⟩,
  ⟨3325929,3628826⟩,
  ⟨3325892,3628793⟩,
  ⟨3325854,3628760⟩,
  ⟨3325817,3628727⟩,
  ⟨3325779,3628694⟩,
  ⟨3325742,3628661⟩,
  ⟨3325704,3628627⟩,
  ⟨3325667,3628594⟩,
  ⟨3325629,3628561⟩
]

theorem screenA294200Block15552_15584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15552 screenA294200Boundary15584 screenA294200Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15552 screenA294200Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15584_15616 : List CellEndpoint := [
  ⟨3325592,3628528⟩,
  ⟨3325554,3628495⟩,
  ⟨3325516,3628462⟩,
  ⟨3325479,3628429⟩,
  ⟨3325441,3628395⟩,
  ⟨3325404,3628362⟩,
  ⟨3325366,3628329⟩,
  ⟨3325329,3628296⟩,
  ⟨3325291,3628263⟩,
  ⟨3325254,3628230⟩,
  ⟨3325216,3628197⟩,
  ⟨3325179,3628164⟩,
  ⟨3325141,3628131⟩,
  ⟨3325104,3628097⟩,
  ⟨3325066,3628064⟩,
  ⟨3325029,3628031⟩,
  ⟨3324991,3627998⟩,
  ⟨3324954,3627965⟩,
  ⟨3324916,3627932⟩,
  ⟨3324879,3627899⟩,
  ⟨3324841,3627866⟩,
  ⟨3324804,3627833⟩,
  ⟨3324766,3627799⟩,
  ⟨3324729,3627766⟩,
  ⟨3324691,3627733⟩,
  ⟨3324654,3627700⟩,
  ⟨3324616,3627667⟩,
  ⟨3324579,3627634⟩,
  ⟨3324541,3627601⟩,
  ⟨3324504,3627568⟩,
  ⟨3324466,3627535⟩,
  ⟨3324429,3627502⟩
]

theorem screenA294200Block15584_15616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15584 screenA294200Boundary15616 screenA294200Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15584 screenA294200Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15616_15648 : List CellEndpoint := [
  ⟨3324391,3627469⟩,
  ⟨3324354,3627435⟩,
  ⟨3324317,3627402⟩,
  ⟨3324279,3627369⟩,
  ⟨3324242,3627336⟩,
  ⟨3324204,3627303⟩,
  ⟨3324167,3627270⟩,
  ⟨3324129,3627237⟩,
  ⟨3324092,3627204⟩,
  ⟨3324054,3627171⟩,
  ⟨3324017,3627138⟩,
  ⟨3323979,3627105⟩,
  ⟨3323942,3627072⟩,
  ⟨3323904,3627039⟩,
  ⟨3323867,3627006⟩,
  ⟨3323830,3626973⟩,
  ⟨3323792,3626940⟩,
  ⟨3323755,3626906⟩,
  ⟨3323717,3626873⟩,
  ⟨3323680,3626840⟩,
  ⟨3323642,3626807⟩,
  ⟨3323605,3626774⟩,
  ⟨3323568,3626741⟩,
  ⟨3323530,3626708⟩,
  ⟨3323493,3626675⟩,
  ⟨3323455,3626642⟩,
  ⟨3323418,3626609⟩,
  ⟨3323380,3626576⟩,
  ⟨3323343,3626543⟩,
  ⟨3323306,3626510⟩,
  ⟨3323268,3626477⟩,
  ⟨3323231,3626444⟩
]

theorem screenA294200Block15616_15648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15616 screenA294200Boundary15648 screenA294200Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15616 screenA294200Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15648_15680 : List CellEndpoint := [
  ⟨3323193,3626411⟩,
  ⟨3323156,3626378⟩,
  ⟨3323118,3626345⟩,
  ⟨3323081,3626312⟩,
  ⟨3323044,3626279⟩,
  ⟨3323006,3626246⟩,
  ⟨3322969,3626213⟩,
  ⟨3322931,3626180⟩,
  ⟨3322894,3626147⟩,
  ⟨3322857,3626114⟩,
  ⟨3322819,3626081⟩,
  ⟨3322782,3626048⟩,
  ⟨3322744,3626015⟩,
  ⟨3322707,3625982⟩,
  ⟨3322670,3625949⟩,
  ⟨3322632,3625916⟩,
  ⟨3322595,3625883⟩,
  ⟨3322557,3625850⟩,
  ⟨3322520,3625817⟩,
  ⟨3322483,3625784⟩,
  ⟨3322445,3625751⟩,
  ⟨3322408,3625718⟩,
  ⟨3322370,3625685⟩,
  ⟨3322333,3625652⟩,
  ⟨3322296,3625619⟩,
  ⟨3322258,3625586⟩,
  ⟨3322221,3625553⟩,
  ⟨3322184,3625520⟩,
  ⟨3322146,3625487⟩,
  ⟨3322109,3625454⟩,
  ⟨3322072,3625421⟩,
  ⟨3322034,3625388⟩
]

theorem screenA294200Block15648_15680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15648 screenA294200Boundary15680 screenA294200Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15648 screenA294200Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15680_15712 : List CellEndpoint := [
  ⟨3321997,3625355⟩,
  ⟨3321959,3625322⟩,
  ⟨3321922,3625289⟩,
  ⟨3321885,3625256⟩,
  ⟨3321847,3625223⟩,
  ⟨3321810,3625191⟩,
  ⟨3321773,3625158⟩,
  ⟨3321735,3625125⟩,
  ⟨3321698,3625092⟩,
  ⟨3321661,3625059⟩,
  ⟨3321623,3625026⟩,
  ⟨3321586,3624993⟩,
  ⟨3321549,3624960⟩,
  ⟨3321511,3624927⟩,
  ⟨3321474,3624894⟩,
  ⟨3321437,3624861⟩,
  ⟨3321399,3624828⟩,
  ⟨3321362,3624795⟩,
  ⟨3321325,3624762⟩,
  ⟨3321287,3624729⟩,
  ⟨3321250,3624696⟩,
  ⟨3321213,3624664⟩,
  ⟨3321175,3624631⟩,
  ⟨3321138,3624598⟩,
  ⟨3321101,3624565⟩,
  ⟨3321063,3624532⟩,
  ⟨3321026,3624499⟩,
  ⟨3320989,3624466⟩,
  ⟨3320952,3624433⟩,
  ⟨3320914,3624400⟩,
  ⟨3320877,3624367⟩,
  ⟨3320840,3624334⟩
]

theorem screenA294200Block15680_15712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15680 screenA294200Boundary15712 screenA294200Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15680 screenA294200Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15712_15744 : List CellEndpoint := [
  ⟨3320802,3624302⟩,
  ⟨3320765,3624269⟩,
  ⟨3320728,3624236⟩,
  ⟨3320690,3624203⟩,
  ⟨3320653,3624170⟩,
  ⟨3320616,3624137⟩,
  ⟨3320579,3624104⟩,
  ⟨3320541,3624071⟩,
  ⟨3320504,3624038⟩,
  ⟨3320467,3624005⟩,
  ⟨3320429,3623973⟩,
  ⟨3320392,3623940⟩,
  ⟨3320355,3623907⟩,
  ⟨3320318,3623874⟩,
  ⟨3320280,3623841⟩,
  ⟨3320243,3623808⟩,
  ⟨3320206,3623775⟩,
  ⟨3320168,3623742⟩,
  ⟨3320131,3623710⟩,
  ⟨3320094,3623677⟩,
  ⟨3320057,3623644⟩,
  ⟨3320019,3623611⟩,
  ⟨3319982,3623578⟩,
  ⟨3319945,3623545⟩,
  ⟨3319908,3623512⟩,
  ⟨3319870,3623480⟩,
  ⟨3319833,3623447⟩,
  ⟨3319796,3623414⟩,
  ⟨3319759,3623381⟩,
  ⟨3319721,3623348⟩,
  ⟨3319684,3623315⟩,
  ⟨3319647,3623282⟩
]

theorem screenA294200Block15712_15744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15712 screenA294200Boundary15744 screenA294200Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15712 screenA294200Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15744_15776 : List CellEndpoint := [
  ⟨3319610,3623250⟩,
  ⟨3319572,3623217⟩,
  ⟨3319535,3623184⟩,
  ⟨3319498,3623151⟩,
  ⟨3319461,3623118⟩,
  ⟨3319423,3623085⟩,
  ⟨3319386,3623053⟩,
  ⟨3319349,3623020⟩,
  ⟨3319312,3622987⟩,
  ⟨3319274,3622954⟩,
  ⟨3319237,3622921⟩,
  ⟨3319200,3622888⟩,
  ⟨3319163,3622856⟩,
  ⟨3319126,3622823⟩,
  ⟨3319088,3622790⟩,
  ⟨3319051,3622757⟩,
  ⟨3319014,3622724⟩,
  ⟨3318977,3622691⟩,
  ⟨3318940,3622659⟩,
  ⟨3318902,3622626⟩,
  ⟨3318865,3622593⟩,
  ⟨3318828,3622560⟩,
  ⟨3318791,3622527⟩,
  ⟨3318753,3622495⟩,
  ⟨3318716,3622462⟩,
  ⟨3318679,3622429⟩,
  ⟨3318642,3622396⟩,
  ⟨3318605,3622363⟩,
  ⟨3318568,3622331⟩,
  ⟨3318530,3622298⟩,
  ⟨3318493,3622265⟩,
  ⟨3318456,3622232⟩
]

theorem screenA294200Block15744_15776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15744 screenA294200Boundary15776 screenA294200Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15744 screenA294200Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15776_15808 : List CellEndpoint := [
  ⟨3318419,3622200⟩,
  ⟨3318382,3622167⟩,
  ⟨3318344,3622134⟩,
  ⟨3318307,3622101⟩,
  ⟨3318270,3622068⟩,
  ⟨3318233,3622036⟩,
  ⟨3318196,3622003⟩,
  ⟨3318158,3621970⟩,
  ⟨3318121,3621937⟩,
  ⟨3318084,3621905⟩,
  ⟨3318047,3621872⟩,
  ⟨3318010,3621839⟩,
  ⟨3317973,3621806⟩,
  ⟨3317935,3621773⟩,
  ⟨3317898,3621741⟩,
  ⟨3317861,3621708⟩,
  ⟨3317824,3621675⟩,
  ⟨3317787,3621642⟩,
  ⟨3317750,3621610⟩,
  ⟨3317713,3621577⟩,
  ⟨3317675,3621544⟩,
  ⟨3317638,3621511⟩,
  ⟨3317601,3621479⟩,
  ⟨3317564,3621446⟩,
  ⟨3317527,3621413⟩,
  ⟨3317490,3621380⟩,
  ⟨3317453,3621348⟩,
  ⟨3317415,3621315⟩,
  ⟨3317378,3621282⟩,
  ⟨3317341,3621249⟩,
  ⟨3317304,3621217⟩,
  ⟨3317267,3621184⟩
]

theorem screenA294200Block15776_15808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15776 screenA294200Boundary15808 screenA294200Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15776 screenA294200Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15808_15840 : List CellEndpoint := [
  ⟨3317230,3621151⟩,
  ⟨3317193,3621119⟩,
  ⟨3317155,3621086⟩,
  ⟨3317118,3621053⟩,
  ⟨3317081,3621020⟩,
  ⟨3317044,3620988⟩,
  ⟨3317007,3620955⟩,
  ⟨3316970,3620922⟩,
  ⟨3316933,3620890⟩,
  ⟨3316896,3620857⟩,
  ⟨3316858,3620824⟩,
  ⟨3316821,3620791⟩,
  ⟨3316784,3620759⟩,
  ⟨3316747,3620726⟩,
  ⟨3316710,3620693⟩,
  ⟨3316673,3620661⟩,
  ⟨3316636,3620628⟩,
  ⟨3316599,3620595⟩,
  ⟨3316562,3620563⟩,
  ⟨3316524,3620530⟩,
  ⟨3316487,3620497⟩,
  ⟨3316450,3620464⟩,
  ⟨3316413,3620432⟩,
  ⟨3316376,3620399⟩,
  ⟨3316339,3620366⟩,
  ⟨3316302,3620334⟩,
  ⟨3316265,3620301⟩,
  ⟨3316228,3620268⟩,
  ⟨3316191,3620236⟩,
  ⟨3316154,3620203⟩,
  ⟨3316116,3620170⟩,
  ⟨3316079,3620138⟩
]

theorem screenA294200Block15808_15840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15808 screenA294200Boundary15840 screenA294200Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15808 screenA294200Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15840_15872 : List CellEndpoint := [
  ⟨3316042,3620105⟩,
  ⟨3316005,3620072⟩,
  ⟨3315968,3620040⟩,
  ⟨3315931,3620007⟩,
  ⟨3315894,3619974⟩,
  ⟨3315857,3619942⟩,
  ⟨3315820,3619909⟩,
  ⟨3315783,3619876⟩,
  ⟨3315746,3619844⟩,
  ⟨3315709,3619811⟩,
  ⟨3315672,3619778⟩,
  ⟨3315635,3619746⟩,
  ⟨3315598,3619713⟩,
  ⟨3315560,3619680⟩,
  ⟨3315523,3619648⟩,
  ⟨3315486,3619615⟩,
  ⟨3315449,3619582⟩,
  ⟨3315412,3619550⟩,
  ⟨3315375,3619517⟩,
  ⟨3315338,3619485⟩,
  ⟨3315301,3619452⟩,
  ⟨3315264,3619419⟩,
  ⟨3315227,3619387⟩,
  ⟨3315190,3619354⟩,
  ⟨3315153,3619321⟩,
  ⟨3315116,3619289⟩,
  ⟨3315079,3619256⟩,
  ⟨3315042,3619224⟩,
  ⟨3315005,3619191⟩,
  ⟨3314968,3619158⟩,
  ⟨3314931,3619126⟩,
  ⟨3314894,3619093⟩
]

theorem screenA294200Block15840_15872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15840 screenA294200Boundary15872 screenA294200Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15840 screenA294200Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15360_15424 : List CellEndpoint := screenA294200Rows15360_15392++screenA294200Rows15392_15424
theorem screenA294200Block15360_15424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary15424 screenA294200Rows15360_15424 :=
  screenA294200Block15360_15392.append screenA294200Block15392_15424

def screenA294200Rows15424_15488 : List CellEndpoint := screenA294200Rows15424_15456++screenA294200Rows15456_15488
theorem screenA294200Block15424_15488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15424 screenA294200Boundary15488 screenA294200Rows15424_15488 :=
  screenA294200Block15424_15456.append screenA294200Block15456_15488

def screenA294200Rows15360_15488 : List CellEndpoint := screenA294200Rows15360_15424++screenA294200Rows15424_15488
theorem screenA294200Block15360_15488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary15488 screenA294200Rows15360_15488 :=
  screenA294200Block15360_15424.append screenA294200Block15424_15488

def screenA294200Rows15488_15552 : List CellEndpoint := screenA294200Rows15488_15520++screenA294200Rows15520_15552
theorem screenA294200Block15488_15552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15488 screenA294200Boundary15552 screenA294200Rows15488_15552 :=
  screenA294200Block15488_15520.append screenA294200Block15520_15552

def screenA294200Rows15552_15616 : List CellEndpoint := screenA294200Rows15552_15584++screenA294200Rows15584_15616
theorem screenA294200Block15552_15616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15552 screenA294200Boundary15616 screenA294200Rows15552_15616 :=
  screenA294200Block15552_15584.append screenA294200Block15584_15616

def screenA294200Rows15488_15616 : List CellEndpoint := screenA294200Rows15488_15552++screenA294200Rows15552_15616
theorem screenA294200Block15488_15616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15488 screenA294200Boundary15616 screenA294200Rows15488_15616 :=
  screenA294200Block15488_15552.append screenA294200Block15552_15616

def screenA294200Rows15360_15616 : List CellEndpoint := screenA294200Rows15360_15488++screenA294200Rows15488_15616
theorem screenA294200Block15360_15616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary15616 screenA294200Rows15360_15616 :=
  screenA294200Block15360_15488.append screenA294200Block15488_15616

def screenA294200Rows15616_15680 : List CellEndpoint := screenA294200Rows15616_15648++screenA294200Rows15648_15680
theorem screenA294200Block15616_15680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15616 screenA294200Boundary15680 screenA294200Rows15616_15680 :=
  screenA294200Block15616_15648.append screenA294200Block15648_15680

def screenA294200Rows15680_15744 : List CellEndpoint := screenA294200Rows15680_15712++screenA294200Rows15712_15744
theorem screenA294200Block15680_15744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15680 screenA294200Boundary15744 screenA294200Rows15680_15744 :=
  screenA294200Block15680_15712.append screenA294200Block15712_15744

def screenA294200Rows15616_15744 : List CellEndpoint := screenA294200Rows15616_15680++screenA294200Rows15680_15744
theorem screenA294200Block15616_15744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15616 screenA294200Boundary15744 screenA294200Rows15616_15744 :=
  screenA294200Block15616_15680.append screenA294200Block15680_15744

def screenA294200Rows15744_15808 : List CellEndpoint := screenA294200Rows15744_15776++screenA294200Rows15776_15808
theorem screenA294200Block15744_15808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15744 screenA294200Boundary15808 screenA294200Rows15744_15808 :=
  screenA294200Block15744_15776.append screenA294200Block15776_15808

def screenA294200Rows15808_15872 : List CellEndpoint := screenA294200Rows15808_15840++screenA294200Rows15840_15872
theorem screenA294200Block15808_15872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15808 screenA294200Boundary15872 screenA294200Rows15808_15872 :=
  screenA294200Block15808_15840.append screenA294200Block15840_15872

def screenA294200Rows15744_15872 : List CellEndpoint := screenA294200Rows15744_15808++screenA294200Rows15808_15872
theorem screenA294200Block15744_15872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15744 screenA294200Boundary15872 screenA294200Rows15744_15872 :=
  screenA294200Block15744_15808.append screenA294200Block15808_15872

def screenA294200Rows15616_15872 : List CellEndpoint := screenA294200Rows15616_15744++screenA294200Rows15744_15872
theorem screenA294200Block15616_15872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15616 screenA294200Boundary15872 screenA294200Rows15616_15872 :=
  screenA294200Block15616_15744.append screenA294200Block15744_15872

def screenA294200Rows15360_15872 : List CellEndpoint := screenA294200Rows15360_15616++screenA294200Rows15616_15872
theorem screenA294200Block15360_15872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary15872 screenA294200Rows15360_15872 :=
  screenA294200Block15360_15616.append screenA294200Block15616_15872

end V8.RealModel.ScreenGrid
