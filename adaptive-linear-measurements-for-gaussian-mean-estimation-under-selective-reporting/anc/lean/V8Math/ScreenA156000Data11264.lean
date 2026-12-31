import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows11264_11296 : List CellEndpoint := [
  ⟨3326542,3626025⟩,
  ⟨3326491,3625979⟩,
  ⟨3326440,3625933⟩,
  ⟨3326389,3625888⟩,
  ⟨3326337,3625842⟩,
  ⟨3326286,3625796⟩,
  ⟨3326235,3625750⟩,
  ⟨3326184,3625704⟩,
  ⟨3326133,3625658⟩,
  ⟨3326082,3625612⟩,
  ⟨3326031,3625567⟩,
  ⟨3325980,3625521⟩,
  ⟨3325929,3625475⟩,
  ⟨3325878,3625429⟩,
  ⟨3325827,3625383⟩,
  ⟨3325776,3625337⟩,
  ⟨3325725,3625292⟩,
  ⟨3325674,3625246⟩,
  ⟨3325623,3625200⟩,
  ⟨3325572,3625154⟩,
  ⟨3325521,3625108⟩,
  ⟨3325470,3625063⟩,
  ⟨3325419,3625017⟩,
  ⟨3325368,3624971⟩,
  ⟨3325317,3624925⟩,
  ⟨3325266,3624879⟩,
  ⟨3325215,3624834⟩,
  ⟨3325164,3624788⟩,
  ⟨3325113,3624742⟩,
  ⟨3325062,3624696⟩,
  ⟨3325011,3624651⟩,
  ⟨3324960,3624605⟩
]

theorem screenA156000Block11264_11296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary11296 screenA156000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11264 screenA156000Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11296_11328 : List CellEndpoint := [
  ⟨3324909,3624559⟩,
  ⟨3324858,3624513⟩,
  ⟨3324807,3624468⟩,
  ⟨3324756,3624422⟩,
  ⟨3324705,3624376⟩,
  ⟨3324654,3624330⟩,
  ⟨3324603,3624285⟩,
  ⟨3324552,3624239⟩,
  ⟨3324501,3624193⟩,
  ⟨3324450,3624147⟩,
  ⟨3324399,3624102⟩,
  ⟨3324348,3624056⟩,
  ⟨3324297,3624010⟩,
  ⟨3324246,3623964⟩,
  ⟨3324195,3623919⟩,
  ⟨3324145,3623873⟩,
  ⟨3324094,3623827⟩,
  ⟨3324043,3623782⟩,
  ⟨3323992,3623736⟩,
  ⟨3323941,3623690⟩,
  ⟨3323890,3623644⟩,
  ⟨3323839,3623599⟩,
  ⟨3323788,3623553⟩,
  ⟨3323737,3623507⟩,
  ⟨3323686,3623462⟩,
  ⟨3323635,3623416⟩,
  ⟨3323585,3623370⟩,
  ⟨3323534,3623325⟩,
  ⟨3323483,3623279⟩,
  ⟨3323432,3623233⟩,
  ⟨3323381,3623188⟩,
  ⟨3323330,3623142⟩
]

theorem screenA156000Block11296_11328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11296 screenA156000Boundary11328 screenA156000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11296 screenA156000Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11328_11360 : List CellEndpoint := [
  ⟨3323279,3623096⟩,
  ⟨3323228,3623051⟩,
  ⟨3323178,3623005⟩,
  ⟨3323127,3622960⟩,
  ⟨3323076,3622914⟩,
  ⟨3323025,3622868⟩,
  ⟨3322974,3622823⟩,
  ⟨3322923,3622777⟩,
  ⟨3322872,3622731⟩,
  ⟨3322822,3622686⟩,
  ⟨3322771,3622640⟩,
  ⟨3322720,3622595⟩,
  ⟨3322669,3622549⟩,
  ⟨3322618,3622503⟩,
  ⟨3322567,3622458⟩,
  ⟨3322517,3622412⟩,
  ⟨3322466,3622367⟩,
  ⟨3322415,3622321⟩,
  ⟨3322364,3622275⟩,
  ⟨3322313,3622230⟩,
  ⟨3322263,3622184⟩,
  ⟨3322212,3622139⟩,
  ⟨3322161,3622093⟩,
  ⟨3322110,3622047⟩,
  ⟨3322059,3622002⟩,
  ⟨3322009,3621956⟩,
  ⟨3321958,3621911⟩,
  ⟨3321907,3621865⟩,
  ⟨3321856,3621820⟩,
  ⟨3321806,3621774⟩,
  ⟨3321755,3621729⟩,
  ⟨3321704,3621683⟩
]

theorem screenA156000Block11328_11360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11328 screenA156000Boundary11360 screenA156000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11328 screenA156000Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11360_11392 : List CellEndpoint := [
  ⟨3321653,3621637⟩,
  ⟨3321603,3621592⟩,
  ⟨3321552,3621546⟩,
  ⟨3321501,3621501⟩,
  ⟨3321450,3621455⟩,
  ⟨3321400,3621410⟩,
  ⟨3321349,3621364⟩,
  ⟨3321298,3621319⟩,
  ⟨3321247,3621273⟩,
  ⟨3321197,3621228⟩,
  ⟨3321146,3621182⟩,
  ⟨3321095,3621137⟩,
  ⟨3321044,3621091⟩,
  ⟨3320994,3621046⟩,
  ⟨3320943,3621000⟩,
  ⟨3320892,3620955⟩,
  ⟨3320842,3620909⟩,
  ⟨3320791,3620864⟩,
  ⟨3320740,3620818⟩,
  ⟨3320689,3620773⟩,
  ⟨3320639,3620727⟩,
  ⟨3320588,3620682⟩,
  ⟨3320537,3620637⟩,
  ⟨3320487,3620591⟩,
  ⟨3320436,3620546⟩,
  ⟨3320385,3620500⟩,
  ⟨3320335,3620455⟩,
  ⟨3320284,3620409⟩,
  ⟨3320233,3620364⟩,
  ⟨3320183,3620318⟩,
  ⟨3320132,3620273⟩,
  ⟨3320081,3620228⟩
]

theorem screenA156000Block11360_11392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11360 screenA156000Boundary11392 screenA156000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11360 screenA156000Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11392_11424 : List CellEndpoint := [
  ⟨3320031,3620182⟩,
  ⟨3319980,3620137⟩,
  ⟨3319929,3620091⟩,
  ⟨3319879,3620046⟩,
  ⟨3319828,3620000⟩,
  ⟨3319778,3619955⟩,
  ⟨3319727,3619910⟩,
  ⟨3319676,3619864⟩,
  ⟨3319626,3619819⟩,
  ⟨3319575,3619773⟩,
  ⟨3319524,3619728⟩,
  ⟨3319474,3619683⟩,
  ⟨3319423,3619637⟩,
  ⟨3319373,3619592⟩,
  ⟨3319322,3619547⟩,
  ⟨3319271,3619501⟩,
  ⟨3319221,3619456⟩,
  ⟨3319170,3619410⟩,
  ⟨3319120,3619365⟩,
  ⟨3319069,3619320⟩,
  ⟨3319019,3619274⟩,
  ⟨3318968,3619229⟩,
  ⟨3318917,3619184⟩,
  ⟨3318867,3619138⟩,
  ⟨3318816,3619093⟩,
  ⟨3318766,3619048⟩,
  ⟨3318715,3619002⟩,
  ⟨3318665,3618957⟩,
  ⟨3318614,3618912⟩,
  ⟨3318563,3618866⟩,
  ⟨3318513,3618821⟩,
  ⟨3318462,3618776⟩
]

theorem screenA156000Block11392_11424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11392 screenA156000Boundary11424 screenA156000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11392 screenA156000Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11424_11456 : List CellEndpoint := [
  ⟨3318412,3618730⟩,
  ⟨3318361,3618685⟩,
  ⟨3318311,3618640⟩,
  ⟨3318260,3618594⟩,
  ⟨3318210,3618549⟩,
  ⟨3318159,3618504⟩,
  ⟨3318109,3618458⟩,
  ⟨3318058,3618413⟩,
  ⟨3318008,3618368⟩,
  ⟨3317957,3618323⟩,
  ⟨3317907,3618277⟩,
  ⟨3317856,3618232⟩,
  ⟨3317806,3618187⟩,
  ⟨3317755,3618142⟩,
  ⟨3317705,3618096⟩,
  ⟨3317654,3618051⟩,
  ⟨3317604,3618006⟩,
  ⟨3317553,3617960⟩,
  ⟨3317503,3617915⟩,
  ⟨3317452,3617870⟩,
  ⟨3317402,3617825⟩,
  ⟨3317351,3617779⟩,
  ⟨3317301,3617734⟩,
  ⟨3317250,3617689⟩,
  ⟨3317200,3617644⟩,
  ⟨3317149,3617599⟩,
  ⟨3317099,3617553⟩,
  ⟨3317048,3617508⟩,
  ⟨3316998,3617463⟩,
  ⟨3316948,3617418⟩,
  ⟨3316897,3617372⟩,
  ⟨3316847,3617327⟩
]

theorem screenA156000Block11424_11456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11424 screenA156000Boundary11456 screenA156000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11424 screenA156000Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11456_11488 : List CellEndpoint := [
  ⟨3316796,3617282⟩,
  ⟨3316746,3617237⟩,
  ⟨3316695,3617192⟩,
  ⟨3316645,3617146⟩,
  ⟨3316595,3617101⟩,
  ⟨3316544,3617056⟩,
  ⟨3316494,3617011⟩,
  ⟨3316443,3616966⟩,
  ⟨3316393,3616921⟩,
  ⟨3316343,3616875⟩,
  ⟨3316292,3616830⟩,
  ⟨3316242,3616785⟩,
  ⟨3316191,3616740⟩,
  ⟨3316141,3616695⟩,
  ⟨3316091,3616650⟩,
  ⟨3316040,3616604⟩,
  ⟨3315990,3616559⟩,
  ⟨3315939,3616514⟩,
  ⟨3315889,3616469⟩,
  ⟨3315839,3616424⟩,
  ⟨3315788,3616379⟩,
  ⟨3315738,3616334⟩,
  ⟨3315688,3616288⟩,
  ⟨3315637,3616243⟩,
  ⟨3315587,3616198⟩,
  ⟨3315536,3616153⟩,
  ⟨3315486,3616108⟩,
  ⟨3315436,3616063⟩,
  ⟨3315385,3616018⟩,
  ⟨3315335,3615973⟩,
  ⟨3315285,3615928⟩,
  ⟨3315234,3615882⟩
]

theorem screenA156000Block11456_11488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11456 screenA156000Boundary11488 screenA156000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11456 screenA156000Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11488_11520 : List CellEndpoint := [
  ⟨3315184,3615837⟩,
  ⟨3315134,3615792⟩,
  ⟨3315083,3615747⟩,
  ⟨3315033,3615702⟩,
  ⟨3314983,3615657⟩,
  ⟨3314932,3615612⟩,
  ⟨3314882,3615567⟩,
  ⟨3314832,3615522⟩,
  ⟨3314782,3615477⟩,
  ⟨3314731,3615432⟩,
  ⟨3314681,3615387⟩,
  ⟨3314631,3615341⟩,
  ⟨3314580,3615296⟩,
  ⟨3314530,3615251⟩,
  ⟨3314480,3615206⟩,
  ⟨3314430,3615161⟩,
  ⟨3314379,3615116⟩,
  ⟨3314329,3615071⟩,
  ⟨3314279,3615026⟩,
  ⟨3314229,3614981⟩,
  ⟨3314178,3614936⟩,
  ⟨3314128,3614891⟩,
  ⟨3314078,3614846⟩,
  ⟨3314027,3614801⟩,
  ⟨3313977,3614756⟩,
  ⟨3313927,3614711⟩,
  ⟨3313877,3614666⟩,
  ⟨3313827,3614621⟩,
  ⟨3313776,3614576⟩,
  ⟨3313726,3614531⟩,
  ⟨3313676,3614486⟩,
  ⟨3313626,3614441⟩
]

theorem screenA156000Block11488_11520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11488 screenA156000Boundary11520 screenA156000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11488 screenA156000Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11520_11552 : List CellEndpoint := [
  ⟨3313575,3614396⟩,
  ⟨3313525,3614351⟩,
  ⟨3313475,3614306⟩,
  ⟨3313425,3614261⟩,
  ⟨3313375,3614216⟩,
  ⟨3313324,3614171⟩,
  ⟨3313274,3614126⟩,
  ⟨3313224,3614081⟩,
  ⟨3313174,3614036⟩,
  ⟨3313124,3613991⟩,
  ⟨3313073,3613946⟩,
  ⟨3313023,3613901⟩,
  ⟨3312973,3613857⟩,
  ⟨3312923,3613812⟩,
  ⟨3312873,3613767⟩,
  ⟨3312823,3613722⟩,
  ⟨3312772,3613677⟩,
  ⟨3312722,3613632⟩,
  ⟨3312672,3613587⟩,
  ⟨3312622,3613542⟩,
  ⟨3312572,3613497⟩,
  ⟨3312522,3613452⟩,
  ⟨3312472,3613407⟩,
  ⟨3312421,3613362⟩,
  ⟨3312371,3613317⟩,
  ⟨3312321,3613273⟩,
  ⟨3312271,3613228⟩,
  ⟨3312221,3613183⟩,
  ⟨3312171,3613138⟩,
  ⟨3312121,3613093⟩,
  ⟨3312071,3613048⟩,
  ⟨3312020,3613003⟩
]

theorem screenA156000Block11520_11552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11520 screenA156000Boundary11552 screenA156000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11520 screenA156000Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11552_11584 : List CellEndpoint := [
  ⟨3311970,3612958⟩,
  ⟨3311920,3612913⟩,
  ⟨3311870,3612869⟩,
  ⟨3311820,3612824⟩,
  ⟨3311770,3612779⟩,
  ⟨3311720,3612734⟩,
  ⟨3311670,3612689⟩,
  ⟨3311620,3612644⟩,
  ⟨3311570,3612599⟩,
  ⟨3311519,3612555⟩,
  ⟨3311469,3612510⟩,
  ⟨3311419,3612465⟩,
  ⟨3311369,3612420⟩,
  ⟨3311319,3612375⟩,
  ⟨3311269,3612330⟩,
  ⟨3311219,3612286⟩,
  ⟨3311169,3612241⟩,
  ⟨3311119,3612196⟩,
  ⟨3311069,3612151⟩,
  ⟨3311019,3612106⟩,
  ⟨3310969,3612062⟩,
  ⟨3310919,3612017⟩,
  ⟨3310869,3611972⟩,
  ⟨3310819,3611927⟩,
  ⟨3310769,3611882⟩,
  ⟨3310719,3611838⟩,
  ⟨3310668,3611793⟩,
  ⟨3310618,3611748⟩,
  ⟨3310568,3611703⟩,
  ⟨3310518,3611658⟩,
  ⟨3310468,3611614⟩,
  ⟨3310418,3611569⟩
]

theorem screenA156000Block11552_11584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11552 screenA156000Boundary11584 screenA156000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11552 screenA156000Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11584_11616 : List CellEndpoint := [
  ⟨3310368,3611524⟩,
  ⟨3310318,3611479⟩,
  ⟨3310268,3611435⟩,
  ⟨3310218,3611390⟩,
  ⟨3310168,3611345⟩,
  ⟨3310118,3611300⟩,
  ⟨3310068,3611256⟩,
  ⟨3310018,3611211⟩,
  ⟨3309968,3611166⟩,
  ⟨3309918,3611121⟩,
  ⟨3309868,3611077⟩,
  ⟨3309818,3611032⟩,
  ⟨3309768,3610987⟩,
  ⟨3309718,3610942⟩,
  ⟨3309668,3610898⟩,
  ⟨3309619,3610853⟩,
  ⟨3309569,3610808⟩,
  ⟨3309519,3610764⟩,
  ⟨3309469,3610719⟩,
  ⟨3309419,3610674⟩,
  ⟨3309369,3610629⟩,
  ⟨3309319,3610585⟩,
  ⟨3309269,3610540⟩,
  ⟨3309219,3610495⟩,
  ⟨3309169,3610451⟩,
  ⟨3309119,3610406⟩,
  ⟨3309069,3610361⟩,
  ⟨3309019,3610317⟩,
  ⟨3308969,3610272⟩,
  ⟨3308919,3610227⟩,
  ⟨3308869,3610183⟩,
  ⟨3308820,3610138⟩
]

theorem screenA156000Block11584_11616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11584 screenA156000Boundary11616 screenA156000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11584 screenA156000Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11616_11648 : List CellEndpoint := [
  ⟨3308770,3610093⟩,
  ⟨3308720,3610049⟩,
  ⟨3308670,3610004⟩,
  ⟨3308620,3609959⟩,
  ⟨3308570,3609915⟩,
  ⟨3308520,3609870⟩,
  ⟨3308470,3609825⟩,
  ⟨3308420,3609781⟩,
  ⟨3308371,3609736⟩,
  ⟨3308321,3609691⟩,
  ⟨3308271,3609647⟩,
  ⟨3308221,3609602⟩,
  ⟨3308171,3609558⟩,
  ⟨3308121,3609513⟩,
  ⟨3308071,3609468⟩,
  ⟨3308021,3609424⟩,
  ⟨3307972,3609379⟩,
  ⟨3307922,3609335⟩,
  ⟨3307872,3609290⟩,
  ⟨3307822,3609245⟩,
  ⟨3307772,3609201⟩,
  ⟨3307722,3609156⟩,
  ⟨3307673,3609112⟩,
  ⟨3307623,3609067⟩,
  ⟨3307573,3609022⟩,
  ⟨3307523,3608978⟩,
  ⟨3307473,3608933⟩,
  ⟨3307424,3608889⟩,
  ⟨3307374,3608844⟩,
  ⟨3307324,3608800⟩,
  ⟨3307274,3608755⟩,
  ⟨3307224,3608710⟩
]

theorem screenA156000Block11616_11648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11616 screenA156000Boundary11648 screenA156000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11616 screenA156000Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11648_11680 : List CellEndpoint := [
  ⟨3307175,3608666⟩,
  ⟨3307125,3608621⟩,
  ⟨3307075,3608577⟩,
  ⟨3307025,3608532⟩,
  ⟨3306975,3608488⟩,
  ⟨3306926,3608443⟩,
  ⟨3306876,3608399⟩,
  ⟨3306826,3608354⟩,
  ⟨3306776,3608310⟩,
  ⟨3306727,3608265⟩,
  ⟨3306677,3608221⟩,
  ⟨3306627,3608176⟩,
  ⟨3306577,3608132⟩,
  ⟨3306528,3608087⟩,
  ⟨3306478,3608042⟩,
  ⟨3306428,3607998⟩,
  ⟨3306378,3607953⟩,
  ⟨3306329,3607909⟩,
  ⟨3306279,3607865⟩,
  ⟨3306229,3607820⟩,
  ⟨3306179,3607776⟩,
  ⟨3306130,3607731⟩,
  ⟨3306080,3607687⟩,
  ⟨3306030,3607642⟩,
  ⟨3305980,3607598⟩,
  ⟨3305931,3607553⟩,
  ⟨3305881,3607509⟩,
  ⟨3305831,3607464⟩,
  ⟨3305782,3607420⟩,
  ⟨3305732,3607375⟩,
  ⟨3305682,3607331⟩,
  ⟨3305632,3607286⟩
]

theorem screenA156000Block11648_11680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11648 screenA156000Boundary11680 screenA156000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11648 screenA156000Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11680_11712 : List CellEndpoint := [
  ⟨3305583,3607242⟩,
  ⟨3305533,3607198⟩,
  ⟨3305483,3607153⟩,
  ⟨3305434,3607109⟩,
  ⟨3305384,3607064⟩,
  ⟨3305334,3607020⟩,
  ⟨3305285,3606975⟩,
  ⟨3305235,3606931⟩,
  ⟨3305185,3606886⟩,
  ⟨3305136,3606842⟩,
  ⟨3305086,3606798⟩,
  ⟨3305036,3606753⟩,
  ⟨3304987,3606709⟩,
  ⟨3304937,3606664⟩,
  ⟨3304887,3606620⟩,
  ⟨3304838,3606576⟩,
  ⟨3304788,3606531⟩,
  ⟨3304738,3606487⟩,
  ⟨3304689,3606442⟩,
  ⟨3304639,3606398⟩,
  ⟨3304590,3606354⟩,
  ⟨3304540,3606309⟩,
  ⟨3304490,3606265⟩,
  ⟨3304441,3606221⟩,
  ⟨3304391,3606176⟩,
  ⟨3304341,3606132⟩,
  ⟨3304292,3606087⟩,
  ⟨3304242,3606043⟩,
  ⟨3304193,3605999⟩,
  ⟨3304143,3605954⟩,
  ⟨3304093,3605910⟩,
  ⟨3304044,3605866⟩
]

theorem screenA156000Block11680_11712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11680 screenA156000Boundary11712 screenA156000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11680 screenA156000Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11712_11744 : List CellEndpoint := [
  ⟨3303994,3605821⟩,
  ⟨3303945,3605777⟩,
  ⟨3303895,3605733⟩,
  ⟨3303845,3605688⟩,
  ⟨3303796,3605644⟩,
  ⟨3303746,3605600⟩,
  ⟨3303697,3605555⟩,
  ⟨3303647,3605511⟩,
  ⟨3303598,3605467⟩,
  ⟨3303548,3605422⟩,
  ⟨3303498,3605378⟩,
  ⟨3303449,3605334⟩,
  ⟨3303399,3605290⟩,
  ⟨3303350,3605245⟩,
  ⟨3303300,3605201⟩,
  ⟨3303251,3605157⟩,
  ⟨3303201,3605112⟩,
  ⟨3303152,3605068⟩,
  ⟨3303102,3605024⟩,
  ⟨3303053,3604980⟩,
  ⟨3303003,3604935⟩,
  ⟨3302953,3604891⟩,
  ⟨3302904,3604847⟩,
  ⟨3302854,3604802⟩,
  ⟨3302805,3604758⟩,
  ⟨3302755,3604714⟩,
  ⟨3302706,3604670⟩,
  ⟨3302656,3604625⟩,
  ⟨3302607,3604581⟩,
  ⟨3302557,3604537⟩,
  ⟨3302508,3604493⟩,
  ⟨3302458,3604448⟩
]

theorem screenA156000Block11712_11744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11712 screenA156000Boundary11744 screenA156000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11712 screenA156000Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11744_11776 : List CellEndpoint := [
  ⟨3302409,3604404⟩,
  ⟨3302359,3604360⟩,
  ⟨3302310,3604316⟩,
  ⟨3302260,3604272⟩,
  ⟨3302211,3604227⟩,
  ⟨3302162,3604183⟩,
  ⟨3302112,3604139⟩,
  ⟨3302063,3604095⟩,
  ⟨3302013,3604050⟩,
  ⟨3301964,3604006⟩,
  ⟨3301914,3603962⟩,
  ⟨3301865,3603918⟩,
  ⟨3301815,3603874⟩,
  ⟨3301766,3603829⟩,
  ⟨3301716,3603785⟩,
  ⟨3301667,3603741⟩,
  ⟨3301618,3603697⟩,
  ⟨3301568,3603653⟩,
  ⟨3301519,3603609⟩,
  ⟨3301469,3603564⟩,
  ⟨3301420,3603520⟩,
  ⟨3301370,3603476⟩,
  ⟨3301321,3603432⟩,
  ⟨3301272,3603388⟩,
  ⟨3301222,3603344⟩,
  ⟨3301173,3603299⟩,
  ⟨3301123,3603255⟩,
  ⟨3301074,3603211⟩,
  ⟨3301025,3603167⟩,
  ⟨3300975,3603123⟩,
  ⟨3300926,3603079⟩,
  ⟨3300876,3603035⟩
]

theorem screenA156000Block11744_11776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11744 screenA156000Boundary11776 screenA156000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11744 screenA156000Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11264_11328 : List CellEndpoint := screenA156000Rows11264_11296++screenA156000Rows11296_11328
theorem screenA156000Block11264_11328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary11328 screenA156000Rows11264_11328 :=
  screenA156000Block11264_11296.append screenA156000Block11296_11328

def screenA156000Rows11328_11392 : List CellEndpoint := screenA156000Rows11328_11360++screenA156000Rows11360_11392
theorem screenA156000Block11328_11392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11328 screenA156000Boundary11392 screenA156000Rows11328_11392 :=
  screenA156000Block11328_11360.append screenA156000Block11360_11392

def screenA156000Rows11264_11392 : List CellEndpoint := screenA156000Rows11264_11328++screenA156000Rows11328_11392
theorem screenA156000Block11264_11392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary11392 screenA156000Rows11264_11392 :=
  screenA156000Block11264_11328.append screenA156000Block11328_11392

def screenA156000Rows11392_11456 : List CellEndpoint := screenA156000Rows11392_11424++screenA156000Rows11424_11456
theorem screenA156000Block11392_11456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11392 screenA156000Boundary11456 screenA156000Rows11392_11456 :=
  screenA156000Block11392_11424.append screenA156000Block11424_11456

def screenA156000Rows11456_11520 : List CellEndpoint := screenA156000Rows11456_11488++screenA156000Rows11488_11520
theorem screenA156000Block11456_11520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11456 screenA156000Boundary11520 screenA156000Rows11456_11520 :=
  screenA156000Block11456_11488.append screenA156000Block11488_11520

def screenA156000Rows11392_11520 : List CellEndpoint := screenA156000Rows11392_11456++screenA156000Rows11456_11520
theorem screenA156000Block11392_11520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11392 screenA156000Boundary11520 screenA156000Rows11392_11520 :=
  screenA156000Block11392_11456.append screenA156000Block11456_11520

def screenA156000Rows11264_11520 : List CellEndpoint := screenA156000Rows11264_11392++screenA156000Rows11392_11520
theorem screenA156000Block11264_11520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary11520 screenA156000Rows11264_11520 :=
  screenA156000Block11264_11392.append screenA156000Block11392_11520

def screenA156000Rows11520_11584 : List CellEndpoint := screenA156000Rows11520_11552++screenA156000Rows11552_11584
theorem screenA156000Block11520_11584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11520 screenA156000Boundary11584 screenA156000Rows11520_11584 :=
  screenA156000Block11520_11552.append screenA156000Block11552_11584

def screenA156000Rows11584_11648 : List CellEndpoint := screenA156000Rows11584_11616++screenA156000Rows11616_11648
theorem screenA156000Block11584_11648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11584 screenA156000Boundary11648 screenA156000Rows11584_11648 :=
  screenA156000Block11584_11616.append screenA156000Block11616_11648

def screenA156000Rows11520_11648 : List CellEndpoint := screenA156000Rows11520_11584++screenA156000Rows11584_11648
theorem screenA156000Block11520_11648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11520 screenA156000Boundary11648 screenA156000Rows11520_11648 :=
  screenA156000Block11520_11584.append screenA156000Block11584_11648

def screenA156000Rows11648_11712 : List CellEndpoint := screenA156000Rows11648_11680++screenA156000Rows11680_11712
theorem screenA156000Block11648_11712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11648 screenA156000Boundary11712 screenA156000Rows11648_11712 :=
  screenA156000Block11648_11680.append screenA156000Block11680_11712

def screenA156000Rows11712_11776 : List CellEndpoint := screenA156000Rows11712_11744++screenA156000Rows11744_11776
theorem screenA156000Block11712_11776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11712 screenA156000Boundary11776 screenA156000Rows11712_11776 :=
  screenA156000Block11712_11744.append screenA156000Block11744_11776

def screenA156000Rows11648_11776 : List CellEndpoint := screenA156000Rows11648_11712++screenA156000Rows11712_11776
theorem screenA156000Block11648_11776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11648 screenA156000Boundary11776 screenA156000Rows11648_11776 :=
  screenA156000Block11648_11712.append screenA156000Block11712_11776

def screenA156000Rows11520_11776 : List CellEndpoint := screenA156000Rows11520_11648++screenA156000Rows11648_11776
theorem screenA156000Block11520_11776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11520 screenA156000Boundary11776 screenA156000Rows11520_11776 :=
  screenA156000Block11520_11648.append screenA156000Block11648_11776

def screenA156000Rows11264_11776 : List CellEndpoint := screenA156000Rows11264_11520++screenA156000Rows11520_11776
theorem screenA156000Block11264_11776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary11776 screenA156000Rows11264_11776 :=
  screenA156000Block11264_11520.append screenA156000Block11520_11776

end V8.RealModel.ScreenGrid
