import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows12288_12320 : List CellEndpoint := [
  ⟨3246634,3552947⟩,
  ⟨3246586,3552905⟩,
  ⟨3246538,3552862⟩,
  ⟨3246490,3552819⟩,
  ⟨3246442,3552776⟩,
  ⟨3246393,3552733⟩,
  ⟨3246345,3552691⟩,
  ⟨3246297,3552648⟩,
  ⟨3246249,3552605⟩,
  ⟨3246201,3552562⟩,
  ⟨3246153,3552519⟩,
  ⟨3246105,3552477⟩,
  ⟨3246057,3552434⟩,
  ⟨3246009,3552391⟩,
  ⟨3245961,3552348⟩,
  ⟨3245913,3552306⟩,
  ⟨3245865,3552263⟩,
  ⟨3245817,3552220⟩,
  ⟨3245769,3552177⟩,
  ⟨3245721,3552134⟩,
  ⟨3245673,3552092⟩,
  ⟨3245625,3552049⟩,
  ⟨3245577,3552006⟩,
  ⟨3245529,3551963⟩,
  ⟨3245481,3551921⟩,
  ⟨3245433,3551878⟩,
  ⟨3245385,3551835⟩,
  ⟨3245337,3551793⟩,
  ⟨3245289,3551750⟩,
  ⟨3245241,3551707⟩,
  ⟨3245193,3551664⟩,
  ⟨3245145,3551622⟩
]

theorem screenA142000Block12288_12320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary12320 screenA142000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12288 screenA142000Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12320_12352 : List CellEndpoint := [
  ⟨3245097,3551579⟩,
  ⟨3245050,3551536⟩,
  ⟨3245002,3551493⟩,
  ⟨3244954,3551451⟩,
  ⟨3244906,3551408⟩,
  ⟨3244858,3551365⟩,
  ⟨3244810,3551323⟩,
  ⟨3244762,3551280⟩,
  ⟨3244714,3551237⟩,
  ⟨3244666,3551195⟩,
  ⟨3244618,3551152⟩,
  ⟨3244570,3551109⟩,
  ⟨3244522,3551066⟩,
  ⟨3244474,3551024⟩,
  ⟨3244426,3550981⟩,
  ⟨3244378,3550938⟩,
  ⟨3244331,3550896⟩,
  ⟨3244283,3550853⟩,
  ⟨3244235,3550810⟩,
  ⟨3244187,3550768⟩,
  ⟨3244139,3550725⟩,
  ⟨3244091,3550682⟩,
  ⟨3244043,3550640⟩,
  ⟨3243995,3550597⟩,
  ⟨3243947,3550554⟩,
  ⟨3243899,3550512⟩,
  ⟨3243852,3550469⟩,
  ⟨3243804,3550427⟩,
  ⟨3243756,3550384⟩,
  ⟨3243708,3550341⟩,
  ⟨3243660,3550299⟩,
  ⟨3243612,3550256⟩
]

theorem screenA142000Block12320_12352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12320 screenA142000Boundary12352 screenA142000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12320 screenA142000Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12352_12384 : List CellEndpoint := [
  ⟨3243564,3550213⟩,
  ⟨3243516,3550171⟩,
  ⟨3243469,3550128⟩,
  ⟨3243421,3550086⟩,
  ⟨3243373,3550043⟩,
  ⟨3243325,3550000⟩,
  ⟨3243277,3549958⟩,
  ⟨3243229,3549915⟩,
  ⟨3243181,3549873⟩,
  ⟨3243134,3549830⟩,
  ⟨3243086,3549787⟩,
  ⟨3243038,3549745⟩,
  ⟨3242990,3549702⟩,
  ⟨3242942,3549660⟩,
  ⟨3242894,3549617⟩,
  ⟨3242847,3549574⟩,
  ⟨3242799,3549532⟩,
  ⟨3242751,3549489⟩,
  ⟨3242703,3549447⟩,
  ⟨3242655,3549404⟩,
  ⟨3242607,3549362⟩,
  ⟨3242560,3549319⟩,
  ⟨3242512,3549276⟩,
  ⟨3242464,3549234⟩,
  ⟨3242416,3549191⟩,
  ⟨3242368,3549149⟩,
  ⟨3242321,3549106⟩,
  ⟨3242273,3549064⟩,
  ⟨3242225,3549021⟩,
  ⟨3242177,3548979⟩,
  ⟨3242130,3548936⟩,
  ⟨3242082,3548894⟩
]

theorem screenA142000Block12352_12384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12352 screenA142000Boundary12384 screenA142000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12352 screenA142000Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12384_12416 : List CellEndpoint := [
  ⟨3242034,3548851⟩,
  ⟨3241986,3548808⟩,
  ⟨3241938,3548766⟩,
  ⟨3241891,3548723⟩,
  ⟨3241843,3548681⟩,
  ⟨3241795,3548638⟩,
  ⟨3241747,3548596⟩,
  ⟨3241700,3548553⟩,
  ⟨3241652,3548511⟩,
  ⟨3241604,3548468⟩,
  ⟨3241556,3548426⟩,
  ⟨3241509,3548383⟩,
  ⟨3241461,3548341⟩,
  ⟨3241413,3548298⟩,
  ⟨3241366,3548256⟩,
  ⟨3241318,3548213⟩,
  ⟨3241270,3548171⟩,
  ⟨3241222,3548128⟩,
  ⟨3241175,3548086⟩,
  ⟨3241127,3548043⟩,
  ⟨3241079,3548001⟩,
  ⟨3241031,3547959⟩,
  ⟨3240984,3547916⟩,
  ⟨3240936,3547874⟩,
  ⟨3240888,3547831⟩,
  ⟨3240841,3547789⟩,
  ⟨3240793,3547746⟩,
  ⟨3240745,3547704⟩,
  ⟨3240697,3547661⟩,
  ⟨3240650,3547619⟩,
  ⟨3240602,3547576⟩,
  ⟨3240554,3547534⟩
]

theorem screenA142000Block12384_12416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12384 screenA142000Boundary12416 screenA142000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12384 screenA142000Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12416_12448 : List CellEndpoint := [
  ⟨3240507,3547492⟩,
  ⟨3240459,3547449⟩,
  ⟨3240411,3547407⟩,
  ⟨3240364,3547364⟩,
  ⟨3240316,3547322⟩,
  ⟨3240268,3547279⟩,
  ⟨3240221,3547237⟩,
  ⟨3240173,3547195⟩,
  ⟨3240125,3547152⟩,
  ⟨3240078,3547110⟩,
  ⟨3240030,3547067⟩,
  ⟨3239982,3547025⟩,
  ⟨3239935,3546983⟩,
  ⟨3239887,3546940⟩,
  ⟨3239839,3546898⟩,
  ⟨3239792,3546855⟩,
  ⟨3239744,3546813⟩,
  ⟨3239697,3546771⟩,
  ⟨3239649,3546728⟩,
  ⟨3239601,3546686⟩,
  ⟨3239554,3546644⟩,
  ⟨3239506,3546601⟩,
  ⟨3239458,3546559⟩,
  ⟨3239411,3546516⟩,
  ⟨3239363,3546474⟩,
  ⟨3239316,3546432⟩,
  ⟨3239268,3546389⟩,
  ⟨3239220,3546347⟩,
  ⟨3239173,3546305⟩,
  ⟨3239125,3546262⟩,
  ⟨3239078,3546220⟩,
  ⟨3239030,3546178⟩
]

theorem screenA142000Block12416_12448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12416 screenA142000Boundary12448 screenA142000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12416 screenA142000Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12448_12480 : List CellEndpoint := [
  ⟨3238982,3546135⟩,
  ⟨3238935,3546093⟩,
  ⟨3238887,3546051⟩,
  ⟨3238840,3546008⟩,
  ⟨3238792,3545966⟩,
  ⟨3238744,3545924⟩,
  ⟨3238697,3545881⟩,
  ⟨3238649,3545839⟩,
  ⟨3238602,3545797⟩,
  ⟨3238554,3545754⟩,
  ⟨3238507,3545712⟩,
  ⟨3238459,3545670⟩,
  ⟨3238411,3545627⟩,
  ⟨3238364,3545585⟩,
  ⟨3238316,3545543⟩,
  ⟨3238269,3545501⟩,
  ⟨3238221,3545458⟩,
  ⟨3238174,3545416⟩,
  ⟨3238126,3545374⟩,
  ⟨3238079,3545331⟩,
  ⟨3238031,3545289⟩,
  ⟨3237984,3545247⟩,
  ⟨3237936,3545205⟩,
  ⟨3237889,3545162⟩,
  ⟨3237841,3545120⟩,
  ⟨3237793,3545078⟩,
  ⟨3237746,3545036⟩,
  ⟨3237698,3544993⟩,
  ⟨3237651,3544951⟩,
  ⟨3237603,3544909⟩,
  ⟨3237556,3544866⟩,
  ⟨3237508,3544824⟩
]

theorem screenA142000Block12448_12480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12448 screenA142000Boundary12480 screenA142000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12448 screenA142000Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12480_12512 : List CellEndpoint := [
  ⟨3237461,3544782⟩,
  ⟨3237413,3544740⟩,
  ⟨3237366,3544698⟩,
  ⟨3237318,3544655⟩,
  ⟨3237271,3544613⟩,
  ⟨3237223,3544571⟩,
  ⟨3237176,3544529⟩,
  ⟨3237128,3544486⟩,
  ⟨3237081,3544444⟩,
  ⟨3237034,3544402⟩,
  ⟨3236986,3544360⟩,
  ⟨3236939,3544317⟩,
  ⟨3236891,3544275⟩,
  ⟨3236844,3544233⟩,
  ⟨3236796,3544191⟩,
  ⟨3236749,3544149⟩,
  ⟨3236701,3544106⟩,
  ⟨3236654,3544064⟩,
  ⟨3236606,3544022⟩,
  ⟨3236559,3543980⟩,
  ⟨3236512,3543938⟩,
  ⟨3236464,3543896⟩,
  ⟨3236417,3543853⟩,
  ⟨3236369,3543811⟩,
  ⟨3236322,3543769⟩,
  ⟨3236274,3543727⟩,
  ⟨3236227,3543685⟩,
  ⟨3236180,3543642⟩,
  ⟨3236132,3543600⟩,
  ⟨3236085,3543558⟩,
  ⟨3236037,3543516⟩,
  ⟨3235990,3543474⟩
]

theorem screenA142000Block12480_12512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12480 screenA142000Boundary12512 screenA142000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12480 screenA142000Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12512_12544 : List CellEndpoint := [
  ⟨3235943,3543432⟩,
  ⟨3235895,3543390⟩,
  ⟨3235848,3543347⟩,
  ⟨3235800,3543305⟩,
  ⟨3235753,3543263⟩,
  ⟨3235706,3543221⟩,
  ⟨3235658,3543179⟩,
  ⟨3235611,3543137⟩,
  ⟨3235563,3543095⟩,
  ⟨3235516,3543052⟩,
  ⟨3235469,3543010⟩,
  ⟨3235421,3542968⟩,
  ⟨3235374,3542926⟩,
  ⟨3235327,3542884⟩,
  ⟨3235279,3542842⟩,
  ⟨3235232,3542800⟩,
  ⟨3235184,3542758⟩,
  ⟨3235137,3542716⟩,
  ⟨3235090,3542673⟩,
  ⟨3235042,3542631⟩,
  ⟨3234995,3542589⟩,
  ⟨3234948,3542547⟩,
  ⟨3234900,3542505⟩,
  ⟨3234853,3542463⟩,
  ⟨3234806,3542421⟩,
  ⟨3234758,3542379⟩,
  ⟨3234711,3542337⟩,
  ⟨3234664,3542295⟩,
  ⟨3234616,3542253⟩,
  ⟨3234569,3542211⟩,
  ⟨3234522,3542169⟩,
  ⟨3234474,3542126⟩
]

theorem screenA142000Block12512_12544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12512 screenA142000Boundary12544 screenA142000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12512 screenA142000Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12544_12576 : List CellEndpoint := [
  ⟨3234427,3542084⟩,
  ⟨3234380,3542042⟩,
  ⟨3234332,3542000⟩,
  ⟨3234285,3541958⟩,
  ⟨3234238,3541916⟩,
  ⟨3234190,3541874⟩,
  ⟨3234143,3541832⟩,
  ⟨3234096,3541790⟩,
  ⟨3234049,3541748⟩,
  ⟨3234001,3541706⟩,
  ⟨3233954,3541664⟩,
  ⟨3233907,3541622⟩,
  ⟨3233859,3541580⟩,
  ⟨3233812,3541538⟩,
  ⟨3233765,3541496⟩,
  ⟨3233718,3541454⟩,
  ⟨3233670,3541412⟩,
  ⟨3233623,3541370⟩,
  ⟨3233576,3541328⟩,
  ⟨3233528,3541286⟩,
  ⟨3233481,3541244⟩,
  ⟨3233434,3541202⟩,
  ⟨3233387,3541160⟩,
  ⟨3233339,3541118⟩,
  ⟨3233292,3541076⟩,
  ⟨3233245,3541034⟩,
  ⟨3233198,3540992⟩,
  ⟨3233150,3540950⟩,
  ⟨3233103,3540908⟩,
  ⟨3233056,3540866⟩,
  ⟨3233009,3540824⟩,
  ⟨3232961,3540782⟩
]

theorem screenA142000Block12544_12576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12544 screenA142000Boundary12576 screenA142000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12544 screenA142000Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12576_12608 : List CellEndpoint := [
  ⟨3232914,3540740⟩,
  ⟨3232867,3540698⟩,
  ⟨3232820,3540656⟩,
  ⟨3232773,3540614⟩,
  ⟨3232725,3540572⟩,
  ⟨3232678,3540530⟩,
  ⟨3232631,3540488⟩,
  ⟨3232584,3540446⟩,
  ⟨3232536,3540405⟩,
  ⟨3232489,3540363⟩,
  ⟨3232442,3540321⟩,
  ⟨3232395,3540279⟩,
  ⟨3232348,3540237⟩,
  ⟨3232300,3540195⟩,
  ⟨3232253,3540153⟩,
  ⟨3232206,3540111⟩,
  ⟨3232159,3540069⟩,
  ⟨3232112,3540027⟩,
  ⟨3232065,3539985⟩,
  ⟨3232017,3539943⟩,
  ⟨3231970,3539901⟩,
  ⟨3231923,3539860⟩,
  ⟨3231876,3539818⟩,
  ⟨3231829,3539776⟩,
  ⟨3231782,3539734⟩,
  ⟨3231734,3539692⟩,
  ⟨3231687,3539650⟩,
  ⟨3231640,3539608⟩,
  ⟨3231593,3539566⟩,
  ⟨3231546,3539524⟩,
  ⟨3231499,3539483⟩,
  ⟨3231451,3539441⟩
]

theorem screenA142000Block12576_12608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12576 screenA142000Boundary12608 screenA142000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12576 screenA142000Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12608_12640 : List CellEndpoint := [
  ⟨3231404,3539399⟩,
  ⟨3231357,3539357⟩,
  ⟨3231310,3539315⟩,
  ⟨3231263,3539273⟩,
  ⟨3231216,3539231⟩,
  ⟨3231169,3539189⟩,
  ⟨3231122,3539148⟩,
  ⟨3231074,3539106⟩,
  ⟨3231027,3539064⟩,
  ⟨3230980,3539022⟩,
  ⟨3230933,3538980⟩,
  ⟨3230886,3538938⟩,
  ⟨3230839,3538897⟩,
  ⟨3230792,3538855⟩,
  ⟨3230745,3538813⟩,
  ⟨3230698,3538771⟩,
  ⟨3230651,3538729⟩,
  ⟨3230603,3538687⟩,
  ⟨3230556,3538646⟩,
  ⟨3230509,3538604⟩,
  ⟨3230462,3538562⟩,
  ⟨3230415,3538520⟩,
  ⟨3230368,3538478⟩,
  ⟨3230321,3538437⟩,
  ⟨3230274,3538395⟩,
  ⟨3230227,3538353⟩,
  ⟨3230180,3538311⟩,
  ⟨3230133,3538269⟩,
  ⟨3230086,3538228⟩,
  ⟨3230039,3538186⟩,
  ⟨3229992,3538144⟩,
  ⟨3229944,3538102⟩
]

theorem screenA142000Block12608_12640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12608 screenA142000Boundary12640 screenA142000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12608 screenA142000Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12640_12672 : List CellEndpoint := [
  ⟨3229897,3538060⟩,
  ⟨3229850,3538019⟩,
  ⟨3229803,3537977⟩,
  ⟨3229756,3537935⟩,
  ⟨3229709,3537893⟩,
  ⟨3229662,3537852⟩,
  ⟨3229615,3537810⟩,
  ⟨3229568,3537768⟩,
  ⟨3229521,3537726⟩,
  ⟨3229474,3537685⟩,
  ⟨3229427,3537643⟩,
  ⟨3229380,3537601⟩,
  ⟨3229333,3537559⟩,
  ⟨3229286,3537518⟩,
  ⟨3229239,3537476⟩,
  ⟨3229192,3537434⟩,
  ⟨3229145,3537392⟩,
  ⟨3229098,3537351⟩,
  ⟨3229051,3537309⟩,
  ⟨3229004,3537267⟩,
  ⟨3228957,3537225⟩,
  ⟨3228910,3537184⟩,
  ⟨3228863,3537142⟩,
  ⟨3228816,3537100⟩,
  ⟨3228769,3537059⟩,
  ⟨3228722,3537017⟩,
  ⟨3228675,3536975⟩,
  ⟨3228628,3536933⟩,
  ⟨3228581,3536892⟩,
  ⟨3228534,3536850⟩,
  ⟨3228487,3536808⟩,
  ⟨3228440,3536767⟩
]

theorem screenA142000Block12640_12672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12640 screenA142000Boundary12672 screenA142000Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12640 screenA142000Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12672_12704 : List CellEndpoint := [
  ⟨3228393,3536725⟩,
  ⟨3228347,3536683⟩,
  ⟨3228300,3536642⟩,
  ⟨3228253,3536600⟩,
  ⟨3228206,3536558⟩,
  ⟨3228159,3536517⟩,
  ⟨3228112,3536475⟩,
  ⟨3228065,3536433⟩,
  ⟨3228018,3536392⟩,
  ⟨3227971,3536350⟩,
  ⟨3227924,3536308⟩,
  ⟨3227877,3536267⟩,
  ⟨3227830,3536225⟩,
  ⟨3227783,3536183⟩,
  ⟨3227736,3536142⟩,
  ⟨3227689,3536100⟩,
  ⟨3227642,3536058⟩,
  ⟨3227596,3536017⟩,
  ⟨3227549,3535975⟩,
  ⟨3227502,3535933⟩,
  ⟨3227455,3535892⟩,
  ⟨3227408,3535850⟩,
  ⟨3227361,3535809⟩,
  ⟨3227314,3535767⟩,
  ⟨3227267,3535725⟩,
  ⟨3227220,3535684⟩,
  ⟨3227173,3535642⟩,
  ⟨3227126,3535600⟩,
  ⟨3227080,3535559⟩,
  ⟨3227033,3535517⟩,
  ⟨3226986,3535476⟩,
  ⟨3226939,3535434⟩
]

theorem screenA142000Block12672_12704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12672 screenA142000Boundary12704 screenA142000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12672 screenA142000Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12704_12736 : List CellEndpoint := [
  ⟨3226892,3535392⟩,
  ⟨3226845,3535351⟩,
  ⟨3226798,3535309⟩,
  ⟨3226752,3535268⟩,
  ⟨3226705,3535226⟩,
  ⟨3226658,3535184⟩,
  ⟨3226611,3535143⟩,
  ⟨3226564,3535101⟩,
  ⟨3226517,3535060⟩,
  ⟨3226470,3535018⟩,
  ⟨3226424,3534977⟩,
  ⟨3226377,3534935⟩,
  ⟨3226330,3534893⟩,
  ⟨3226283,3534852⟩,
  ⟨3226236,3534810⟩,
  ⟨3226189,3534769⟩,
  ⟨3226143,3534727⟩,
  ⟨3226096,3534686⟩,
  ⟨3226049,3534644⟩,
  ⟨3226002,3534603⟩,
  ⟨3225955,3534561⟩,
  ⟨3225908,3534520⟩,
  ⟨3225862,3534478⟩,
  ⟨3225815,3534436⟩,
  ⟨3225768,3534395⟩,
  ⟨3225721,3534353⟩,
  ⟨3225674,3534312⟩,
  ⟨3225628,3534270⟩,
  ⟨3225581,3534229⟩,
  ⟨3225534,3534187⟩,
  ⟨3225487,3534146⟩,
  ⟨3225440,3534104⟩
]

theorem screenA142000Block12704_12736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12704 screenA142000Boundary12736 screenA142000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12704 screenA142000Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12736_12768 : List CellEndpoint := [
  ⟨3225394,3534063⟩,
  ⟨3225347,3534021⟩,
  ⟨3225300,3533980⟩,
  ⟨3225253,3533938⟩,
  ⟨3225207,3533897⟩,
  ⟨3225160,3533855⟩,
  ⟨3225113,3533814⟩,
  ⟨3225066,3533772⟩,
  ⟨3225019,3533731⟩,
  ⟨3224973,3533689⟩,
  ⟨3224926,3533648⟩,
  ⟨3224879,3533606⟩,
  ⟨3224832,3533565⟩,
  ⟨3224786,3533523⟩,
  ⟨3224739,3533482⟩,
  ⟨3224692,3533441⟩,
  ⟨3224645,3533399⟩,
  ⟨3224599,3533358⟩,
  ⟨3224552,3533316⟩,
  ⟨3224505,3533275⟩,
  ⟨3224459,3533233⟩,
  ⟨3224412,3533192⟩,
  ⟨3224365,3533150⟩,
  ⟨3224318,3533109⟩,
  ⟨3224272,3533068⟩,
  ⟨3224225,3533026⟩,
  ⟨3224178,3532985⟩,
  ⟨3224131,3532943⟩,
  ⟨3224085,3532902⟩,
  ⟨3224038,3532860⟩,
  ⟨3223991,3532819⟩,
  ⟨3223945,3532778⟩
]

theorem screenA142000Block12736_12768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12736 screenA142000Boundary12768 screenA142000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12736 screenA142000Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12768_12800 : List CellEndpoint := [
  ⟨3223898,3532736⟩,
  ⟨3223851,3532695⟩,
  ⟨3223805,3532653⟩,
  ⟨3223758,3532612⟩,
  ⟨3223711,3532570⟩,
  ⟨3223665,3532529⟩,
  ⟨3223618,3532488⟩,
  ⟨3223571,3532446⟩,
  ⟨3223525,3532405⟩,
  ⟨3223478,3532363⟩,
  ⟨3223431,3532322⟩,
  ⟨3223385,3532281⟩,
  ⟨3223338,3532239⟩,
  ⟨3223291,3532198⟩,
  ⟨3223245,3532157⟩,
  ⟨3223198,3532115⟩,
  ⟨3223151,3532074⟩,
  ⟨3223105,3532032⟩,
  ⟨3223058,3531991⟩,
  ⟨3223011,3531950⟩,
  ⟨3222965,3531908⟩,
  ⟨3222918,3531867⟩,
  ⟨3222871,3531826⟩,
  ⟨3222825,3531784⟩,
  ⟨3222778,3531743⟩,
  ⟨3222732,3531702⟩,
  ⟨3222685,3531660⟩,
  ⟨3222638,3531619⟩,
  ⟨3222592,3531578⟩,
  ⟨3222545,3531536⟩,
  ⟨3222498,3531495⟩,
  ⟨3222452,3531454⟩
]

theorem screenA142000Block12768_12800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12768 screenA142000Boundary12800 screenA142000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12768 screenA142000Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12288_12352 : List CellEndpoint := screenA142000Rows12288_12320++screenA142000Rows12320_12352
theorem screenA142000Block12288_12352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary12352 screenA142000Rows12288_12352 :=
  screenA142000Block12288_12320.append screenA142000Block12320_12352

def screenA142000Rows12352_12416 : List CellEndpoint := screenA142000Rows12352_12384++screenA142000Rows12384_12416
theorem screenA142000Block12352_12416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12352 screenA142000Boundary12416 screenA142000Rows12352_12416 :=
  screenA142000Block12352_12384.append screenA142000Block12384_12416

def screenA142000Rows12288_12416 : List CellEndpoint := screenA142000Rows12288_12352++screenA142000Rows12352_12416
theorem screenA142000Block12288_12416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary12416 screenA142000Rows12288_12416 :=
  screenA142000Block12288_12352.append screenA142000Block12352_12416

def screenA142000Rows12416_12480 : List CellEndpoint := screenA142000Rows12416_12448++screenA142000Rows12448_12480
theorem screenA142000Block12416_12480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12416 screenA142000Boundary12480 screenA142000Rows12416_12480 :=
  screenA142000Block12416_12448.append screenA142000Block12448_12480

def screenA142000Rows12480_12544 : List CellEndpoint := screenA142000Rows12480_12512++screenA142000Rows12512_12544
theorem screenA142000Block12480_12544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12480 screenA142000Boundary12544 screenA142000Rows12480_12544 :=
  screenA142000Block12480_12512.append screenA142000Block12512_12544

def screenA142000Rows12416_12544 : List CellEndpoint := screenA142000Rows12416_12480++screenA142000Rows12480_12544
theorem screenA142000Block12416_12544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12416 screenA142000Boundary12544 screenA142000Rows12416_12544 :=
  screenA142000Block12416_12480.append screenA142000Block12480_12544

def screenA142000Rows12288_12544 : List CellEndpoint := screenA142000Rows12288_12416++screenA142000Rows12416_12544
theorem screenA142000Block12288_12544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary12544 screenA142000Rows12288_12544 :=
  screenA142000Block12288_12416.append screenA142000Block12416_12544

def screenA142000Rows12544_12608 : List CellEndpoint := screenA142000Rows12544_12576++screenA142000Rows12576_12608
theorem screenA142000Block12544_12608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12544 screenA142000Boundary12608 screenA142000Rows12544_12608 :=
  screenA142000Block12544_12576.append screenA142000Block12576_12608

def screenA142000Rows12608_12672 : List CellEndpoint := screenA142000Rows12608_12640++screenA142000Rows12640_12672
theorem screenA142000Block12608_12672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12608 screenA142000Boundary12672 screenA142000Rows12608_12672 :=
  screenA142000Block12608_12640.append screenA142000Block12640_12672

def screenA142000Rows12544_12672 : List CellEndpoint := screenA142000Rows12544_12608++screenA142000Rows12608_12672
theorem screenA142000Block12544_12672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12544 screenA142000Boundary12672 screenA142000Rows12544_12672 :=
  screenA142000Block12544_12608.append screenA142000Block12608_12672

def screenA142000Rows12672_12736 : List CellEndpoint := screenA142000Rows12672_12704++screenA142000Rows12704_12736
theorem screenA142000Block12672_12736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12672 screenA142000Boundary12736 screenA142000Rows12672_12736 :=
  screenA142000Block12672_12704.append screenA142000Block12704_12736

def screenA142000Rows12736_12800 : List CellEndpoint := screenA142000Rows12736_12768++screenA142000Rows12768_12800
theorem screenA142000Block12736_12800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12736 screenA142000Boundary12800 screenA142000Rows12736_12800 :=
  screenA142000Block12736_12768.append screenA142000Block12768_12800

def screenA142000Rows12672_12800 : List CellEndpoint := screenA142000Rows12672_12736++screenA142000Rows12736_12800
theorem screenA142000Block12672_12800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12672 screenA142000Boundary12800 screenA142000Rows12672_12800 :=
  screenA142000Block12672_12736.append screenA142000Block12736_12800

def screenA142000Rows12544_12800 : List CellEndpoint := screenA142000Rows12544_12672++screenA142000Rows12672_12800
theorem screenA142000Block12544_12800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12544 screenA142000Boundary12800 screenA142000Rows12544_12800 :=
  screenA142000Block12544_12672.append screenA142000Block12672_12800

def screenA142000Rows12288_12800 : List CellEndpoint := screenA142000Rows12288_12544++screenA142000Rows12544_12800
theorem screenA142000Block12288_12800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary12800 screenA142000Rows12288_12800 :=
  screenA142000Block12288_12544.append screenA142000Block12544_12800

end V8.RealModel.ScreenGrid
