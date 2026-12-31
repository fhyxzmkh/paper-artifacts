import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows08960_08992 : List CellEndpoint := [
  ⟨3324201,3621534⟩,
  ⟨3324137,3621476⟩,
  ⟨3324074,3621418⟩,
  ⟨3324010,3621360⟩,
  ⟨3323947,3621303⟩,
  ⟨3323883,3621245⟩,
  ⟨3323820,3621187⟩,
  ⟨3323756,3621130⟩,
  ⟨3323693,3621072⟩,
  ⟨3323630,3621014⟩,
  ⟨3323566,3620956⟩,
  ⟨3323503,3620899⟩,
  ⟨3323439,3620841⟩,
  ⟨3323376,3620783⟩,
  ⟨3323313,3620726⟩,
  ⟨3323249,3620668⟩,
  ⟨3323186,3620610⟩,
  ⟨3323123,3620553⟩,
  ⟨3323059,3620495⟩,
  ⟨3322996,3620438⟩,
  ⟨3322932,3620380⟩,
  ⟨3322869,3620322⟩,
  ⟨3322806,3620265⟩,
  ⟨3322742,3620207⟩,
  ⟨3322679,3620149⟩,
  ⟨3322616,3620092⟩,
  ⟨3322552,3620034⟩,
  ⟨3322489,3619977⟩,
  ⟨3322426,3619919⟩,
  ⟨3322363,3619862⟩,
  ⟨3322299,3619804⟩,
  ⟨3322236,3619746⟩
]

theorem screenExample100000Block08960_08992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08960 screenExample100000Boundary08992 screenExample100000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8960 screenExample100000Rows08960_08992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08992_09024 : List CellEndpoint := [
  ⟨3322173,3619689⟩,
  ⟨3322109,3619631⟩,
  ⟨3322046,3619574⟩,
  ⟨3321983,3619516⟩,
  ⟨3321920,3619459⟩,
  ⟨3321856,3619401⟩,
  ⟨3321793,3619344⟩,
  ⟨3321730,3619286⟩,
  ⟨3321667,3619229⟩,
  ⟨3321603,3619171⟩,
  ⟨3321540,3619114⟩,
  ⟨3321477,3619056⟩,
  ⟨3321414,3618999⟩,
  ⟨3321350,3618941⟩,
  ⟨3321287,3618884⟩,
  ⟨3321224,3618826⟩,
  ⟨3321161,3618769⟩,
  ⟨3321098,3618711⟩,
  ⟨3321034,3618654⟩,
  ⟨3320971,3618596⟩,
  ⟨3320908,3618539⟩,
  ⟨3320845,3618481⟩,
  ⟨3320782,3618424⟩,
  ⟨3320719,3618367⟩,
  ⟨3320655,3618309⟩,
  ⟨3320592,3618252⟩,
  ⟨3320529,3618194⟩,
  ⟨3320466,3618137⟩,
  ⟨3320403,3618079⟩,
  ⟨3320340,3618022⟩,
  ⟨3320277,3617965⟩,
  ⟨3320213,3617907⟩
]

theorem screenExample100000Block08992_09024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08992 screenExample100000Boundary09024 screenExample100000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8992 screenExample100000Rows08992_09024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09024_09056 : List CellEndpoint := [
  ⟨3320150,3617850⟩,
  ⟨3320087,3617793⟩,
  ⟨3320024,3617735⟩,
  ⟨3319961,3617678⟩,
  ⟨3319898,3617620⟩,
  ⟨3319835,3617563⟩,
  ⟨3319772,3617506⟩,
  ⟨3319709,3617448⟩,
  ⟨3319646,3617391⟩,
  ⟨3319583,3617334⟩,
  ⟨3319520,3617276⟩,
  ⟨3319457,3617219⟩,
  ⟨3319393,3617162⟩,
  ⟨3319330,3617104⟩,
  ⟨3319267,3617047⟩,
  ⟨3319204,3616990⟩,
  ⟨3319141,3616933⟩,
  ⟨3319078,3616875⟩,
  ⟨3319015,3616818⟩,
  ⟨3318952,3616761⟩,
  ⟨3318889,3616703⟩,
  ⟨3318826,3616646⟩,
  ⟨3318763,3616589⟩,
  ⟨3318700,3616532⟩,
  ⟨3318637,3616474⟩,
  ⟨3318574,3616417⟩,
  ⟨3318511,3616360⟩,
  ⟨3318449,3616303⟩,
  ⟨3318386,3616246⟩,
  ⟨3318323,3616188⟩,
  ⟨3318260,3616131⟩,
  ⟨3318197,3616074⟩
]

theorem screenExample100000Block09024_09056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09024 screenExample100000Boundary09056 screenExample100000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9024 screenExample100000Rows09024_09056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09056_09088 : List CellEndpoint := [
  ⟨3318134,3616017⟩,
  ⟨3318071,3615959⟩,
  ⟨3318008,3615902⟩,
  ⟨3317945,3615845⟩,
  ⟨3317882,3615788⟩,
  ⟨3317819,3615731⟩,
  ⟨3317756,3615674⟩,
  ⟨3317693,3615616⟩,
  ⟨3317631,3615559⟩,
  ⟨3317568,3615502⟩,
  ⟨3317505,3615445⟩,
  ⟨3317442,3615388⟩,
  ⟨3317379,3615331⟩,
  ⟨3317316,3615274⟩,
  ⟨3317253,3615216⟩,
  ⟨3317191,3615159⟩,
  ⟨3317128,3615102⟩,
  ⟨3317065,3615045⟩,
  ⟨3317002,3614988⟩,
  ⟨3316939,3614931⟩,
  ⟨3316876,3614874⟩,
  ⟨3316814,3614817⟩,
  ⟨3316751,3614760⟩,
  ⟨3316688,3614703⟩,
  ⟨3316625,3614645⟩,
  ⟨3316562,3614588⟩,
  ⟨3316499,3614531⟩,
  ⟨3316437,3614474⟩,
  ⟨3316374,3614417⟩,
  ⟨3316311,3614360⟩,
  ⟨3316248,3614303⟩,
  ⟨3316186,3614246⟩
]

theorem screenExample100000Block09056_09088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09056 screenExample100000Boundary09088 screenExample100000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9056 screenExample100000Rows09056_09088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09088_09120 : List CellEndpoint := [
  ⟨3316123,3614189⟩,
  ⟨3316060,3614132⟩,
  ⟨3315997,3614075⟩,
  ⟨3315935,3614018⟩,
  ⟨3315872,3613961⟩,
  ⟨3315809,3613904⟩,
  ⟨3315746,3613847⟩,
  ⟨3315684,3613790⟩,
  ⟨3315621,3613733⟩,
  ⟨3315558,3613676⟩,
  ⟨3315495,3613619⟩,
  ⟨3315433,3613562⟩,
  ⟨3315370,3613505⟩,
  ⟨3315307,3613448⟩,
  ⟨3315245,3613391⟩,
  ⟨3315182,3613334⟩,
  ⟨3315119,3613277⟩,
  ⟨3315057,3613220⟩,
  ⟨3314994,3613164⟩,
  ⟨3314931,3613107⟩,
  ⟨3314869,3613050⟩,
  ⟨3314806,3612993⟩,
  ⟨3314743,3612936⟩,
  ⟨3314681,3612879⟩,
  ⟨3314618,3612822⟩,
  ⟨3314556,3612765⟩,
  ⟨3314493,3612708⟩,
  ⟨3314430,3612651⟩,
  ⟨3314368,3612595⟩,
  ⟨3314305,3612538⟩,
  ⟨3314243,3612481⟩,
  ⟨3314180,3612424⟩
]

theorem screenExample100000Block09088_09120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09088 screenExample100000Boundary09120 screenExample100000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9088 screenExample100000Rows09088_09120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09120_09152 : List CellEndpoint := [
  ⟨3314117,3612367⟩,
  ⟨3314055,3612310⟩,
  ⟨3313992,3612253⟩,
  ⟨3313930,3612197⟩,
  ⟨3313867,3612140⟩,
  ⟨3313804,3612083⟩,
  ⟨3313742,3612026⟩,
  ⟨3313679,3611969⟩,
  ⟨3313617,3611912⟩,
  ⟨3313554,3611856⟩,
  ⟨3313492,3611799⟩,
  ⟨3313429,3611742⟩,
  ⟨3313367,3611685⟩,
  ⟨3313304,3611629⟩,
  ⟨3313242,3611572⟩,
  ⟨3313179,3611515⟩,
  ⟨3313117,3611458⟩,
  ⟨3313054,3611401⟩,
  ⟨3312992,3611345⟩,
  ⟨3312929,3611288⟩,
  ⟨3312867,3611231⟩,
  ⟨3312804,3611174⟩,
  ⟨3312742,3611118⟩,
  ⟨3312679,3611061⟩,
  ⟨3312617,3611004⟩,
  ⟨3312554,3610948⟩,
  ⟨3312492,3610891⟩,
  ⟨3312429,3610834⟩,
  ⟨3312367,3610777⟩,
  ⟨3312305,3610721⟩,
  ⟨3312242,3610664⟩,
  ⟨3312180,3610607⟩
]

theorem screenExample100000Block09120_09152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09120 screenExample100000Boundary09152 screenExample100000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9120 screenExample100000Rows09120_09152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09152_09184 : List CellEndpoint := [
  ⟨3312117,3610551⟩,
  ⟨3312055,3610494⟩,
  ⟨3311993,3610437⟩,
  ⟨3311930,3610381⟩,
  ⟨3311868,3610324⟩,
  ⟨3311805,3610267⟩,
  ⟨3311743,3610211⟩,
  ⟨3311681,3610154⟩,
  ⟨3311618,3610097⟩,
  ⟨3311556,3610041⟩,
  ⟨3311494,3609984⟩,
  ⟨3311431,3609928⟩,
  ⟨3311369,3609871⟩,
  ⟨3311306,3609814⟩,
  ⟨3311244,3609758⟩,
  ⟨3311182,3609701⟩,
  ⟨3311119,3609645⟩,
  ⟨3311057,3609588⟩,
  ⟨3310995,3609531⟩,
  ⟨3310932,3609475⟩,
  ⟨3310870,3609418⟩,
  ⟨3310808,3609362⟩,
  ⟨3310746,3609305⟩,
  ⟨3310683,3609249⟩,
  ⟨3310621,3609192⟩,
  ⟨3310559,3609135⟩,
  ⟨3310496,3609079⟩,
  ⟨3310434,3609022⟩,
  ⟨3310372,3608966⟩,
  ⟨3310310,3608909⟩,
  ⟨3310247,3608853⟩,
  ⟨3310185,3608796⟩
]

theorem screenExample100000Block09152_09184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09152 screenExample100000Boundary09184 screenExample100000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9152 screenExample100000Rows09152_09184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09184_09216 : List CellEndpoint := [
  ⟨3310123,3608740⟩,
  ⟨3310061,3608683⟩,
  ⟨3309998,3608627⟩,
  ⟨3309936,3608570⟩,
  ⟨3309874,3608514⟩,
  ⟨3309812,3608457⟩,
  ⟨3309749,3608401⟩,
  ⟨3309687,3608344⟩,
  ⟨3309625,3608288⟩,
  ⟨3309563,3608232⟩,
  ⟨3309501,3608175⟩,
  ⟨3309438,3608119⟩,
  ⟨3309376,3608062⟩,
  ⟨3309314,3608006⟩,
  ⟨3309252,3607949⟩,
  ⟨3309190,3607893⟩,
  ⟨3309127,3607836⟩,
  ⟨3309065,3607780⟩,
  ⟨3309003,3607724⟩,
  ⟨3308941,3607667⟩,
  ⟨3308879,3607611⟩,
  ⟨3308817,3607554⟩,
  ⟨3308755,3607498⟩,
  ⟨3308692,3607442⟩,
  ⟨3308630,3607385⟩,
  ⟨3308568,3607329⟩,
  ⟨3308506,3607273⟩,
  ⟨3308444,3607216⟩,
  ⟨3308382,3607160⟩,
  ⟨3308320,3607103⟩,
  ⟨3308258,3607047⟩,
  ⟨3308196,3606991⟩
]

theorem screenExample100000Block09184_09216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09184 screenExample100000Boundary09216 screenExample100000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9184 screenExample100000Rows09184_09216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08960_09024 : List CellEndpoint := screenExample100000Rows08960_08992++screenExample100000Rows08992_09024
theorem screenExample100000Block08960_09024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08960 screenExample100000Boundary09024 screenExample100000Rows08960_09024 :=
  screenExample100000Block08960_08992.append screenExample100000Block08992_09024

def screenExample100000Rows09024_09088 : List CellEndpoint := screenExample100000Rows09024_09056++screenExample100000Rows09056_09088
theorem screenExample100000Block09024_09088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09024 screenExample100000Boundary09088 screenExample100000Rows09024_09088 :=
  screenExample100000Block09024_09056.append screenExample100000Block09056_09088

def screenExample100000Rows08960_09088 : List CellEndpoint := screenExample100000Rows08960_09024++screenExample100000Rows09024_09088
theorem screenExample100000Block08960_09088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08960 screenExample100000Boundary09088 screenExample100000Rows08960_09088 :=
  screenExample100000Block08960_09024.append screenExample100000Block09024_09088

def screenExample100000Rows09088_09152 : List CellEndpoint := screenExample100000Rows09088_09120++screenExample100000Rows09120_09152
theorem screenExample100000Block09088_09152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09088 screenExample100000Boundary09152 screenExample100000Rows09088_09152 :=
  screenExample100000Block09088_09120.append screenExample100000Block09120_09152

def screenExample100000Rows09152_09216 : List CellEndpoint := screenExample100000Rows09152_09184++screenExample100000Rows09184_09216
theorem screenExample100000Block09152_09216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09152 screenExample100000Boundary09216 screenExample100000Rows09152_09216 :=
  screenExample100000Block09152_09184.append screenExample100000Block09184_09216

def screenExample100000Rows09088_09216 : List CellEndpoint := screenExample100000Rows09088_09152++screenExample100000Rows09152_09216
theorem screenExample100000Block09088_09216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09088 screenExample100000Boundary09216 screenExample100000Rows09088_09216 :=
  screenExample100000Block09088_09152.append screenExample100000Block09152_09216

def screenExample100000Rows08960_09216 : List CellEndpoint := screenExample100000Rows08960_09088++screenExample100000Rows09088_09216
theorem screenExample100000Block08960_09216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08960 screenExample100000Boundary09216 screenExample100000Rows08960_09216 :=
  screenExample100000Block08960_09088.append screenExample100000Block09088_09216

end V8.RealModel.ScreenGrid
