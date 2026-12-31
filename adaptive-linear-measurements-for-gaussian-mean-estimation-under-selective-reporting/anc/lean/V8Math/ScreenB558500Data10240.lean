import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows10240_10272 : List CellEndpoint := [
  ⟨3735888,4005301⟩,
  ⟨3735838,4005254⟩,
  ⟨3735788,4005208⟩,
  ⟨3735738,4005162⟩,
  ⟨3735688,4005116⟩,
  ⟨3735638,4005070⟩,
  ⟨3735588,4005024⟩,
  ⟨3735538,4004977⟩,
  ⟨3735488,4004931⟩,
  ⟨3735438,4004885⟩,
  ⟨3735389,4004839⟩,
  ⟨3735339,4004793⟩,
  ⟨3735289,4004747⟩,
  ⟨3735239,4004701⟩,
  ⟨3735189,4004655⟩,
  ⟨3735139,4004608⟩,
  ⟨3735089,4004562⟩,
  ⟨3735039,4004516⟩,
  ⟨3734989,4004470⟩,
  ⟨3734939,4004424⟩,
  ⟨3734890,4004378⟩,
  ⟨3734840,4004332⟩,
  ⟨3734790,4004286⟩,
  ⟨3734740,4004240⟩,
  ⟨3734690,4004194⟩,
  ⟨3734640,4004148⟩,
  ⟨3734590,4004102⟩,
  ⟨3734541,4004055⟩,
  ⟨3734491,4004009⟩,
  ⟨3734441,4003963⟩,
  ⟨3734391,4003917⟩,
  ⟨3734341,4003871⟩
]

theorem screenB558500Block10240_10272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary10272 screenB558500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10240 screenB558500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10272_10304 : List CellEndpoint := [
  ⟨3734291,4003825⟩,
  ⟨3734241,4003779⟩,
  ⟨3734192,4003733⟩,
  ⟨3734142,4003687⟩,
  ⟨3734092,4003641⟩,
  ⟨3734042,4003595⟩,
  ⟨3733992,4003549⟩,
  ⟨3733943,4003503⟩,
  ⟨3733893,4003457⟩,
  ⟨3733843,4003411⟩,
  ⟨3733793,4003365⟩,
  ⟨3733743,4003319⟩,
  ⟨3733694,4003273⟩,
  ⟨3733644,4003227⟩,
  ⟨3733594,4003181⟩,
  ⟨3733544,4003135⟩,
  ⟨3733495,4003089⟩,
  ⟨3733445,4003043⟩,
  ⟨3733395,4002997⟩,
  ⟨3733345,4002951⟩,
  ⟨3733296,4002905⟩,
  ⟨3733246,4002859⟩,
  ⟨3733196,4002813⟩,
  ⟨3733146,4002767⟩,
  ⟨3733097,4002722⟩,
  ⟨3733047,4002676⟩,
  ⟨3732997,4002630⟩,
  ⟨3732947,4002584⟩,
  ⟨3732898,4002538⟩,
  ⟨3732848,4002492⟩,
  ⟨3732798,4002446⟩,
  ⟨3732749,4002400⟩
]

theorem screenB558500Block10272_10304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10272 screenB558500Boundary10304 screenB558500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10272 screenB558500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10304_10336 : List CellEndpoint := [
  ⟨3732699,4002354⟩,
  ⟨3732649,4002308⟩,
  ⟨3732600,4002262⟩,
  ⟨3732550,4002216⟩,
  ⟨3732500,4002171⟩,
  ⟨3732450,4002125⟩,
  ⟨3732401,4002079⟩,
  ⟨3732351,4002033⟩,
  ⟨3732301,4001987⟩,
  ⟨3732252,4001941⟩,
  ⟨3732202,4001895⟩,
  ⟨3732152,4001849⟩,
  ⟨3732103,4001803⟩,
  ⟨3732053,4001758⟩,
  ⟨3732004,4001712⟩,
  ⟨3731954,4001666⟩,
  ⟨3731904,4001620⟩,
  ⟨3731855,4001574⟩,
  ⟨3731805,4001528⟩,
  ⟨3731755,4001483⟩,
  ⟨3731706,4001437⟩,
  ⟨3731656,4001391⟩,
  ⟨3731606,4001345⟩,
  ⟨3731557,4001299⟩,
  ⟨3731507,4001253⟩,
  ⟨3731458,4001208⟩,
  ⟨3731408,4001162⟩,
  ⟨3731358,4001116⟩,
  ⟨3731309,4001070⟩,
  ⟨3731259,4001024⟩,
  ⟨3731210,4000979⟩,
  ⟨3731160,4000933⟩
]

theorem screenB558500Block10304_10336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10304 screenB558500Boundary10336 screenB558500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10304 screenB558500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10336_10368 : List CellEndpoint := [
  ⟨3731110,4000887⟩,
  ⟨3731061,4000841⟩,
  ⟨3731011,4000795⟩,
  ⟨3730962,4000750⟩,
  ⟨3730912,4000704⟩,
  ⟨3730863,4000658⟩,
  ⟨3730813,4000612⟩,
  ⟨3730763,4000567⟩,
  ⟨3730714,4000521⟩,
  ⟨3730664,4000475⟩,
  ⟨3730615,4000429⟩,
  ⟨3730565,4000384⟩,
  ⟨3730516,4000338⟩,
  ⟨3730466,4000292⟩,
  ⟨3730417,4000246⟩,
  ⟨3730367,4000201⟩,
  ⟨3730318,4000155⟩,
  ⟨3730268,4000109⟩,
  ⟨3730219,4000064⟩,
  ⟨3730169,4000018⟩,
  ⟨3730120,3999972⟩,
  ⟨3730070,3999926⟩,
  ⟨3730021,3999881⟩,
  ⟨3729971,3999835⟩,
  ⟨3729922,3999789⟩,
  ⟨3729872,3999744⟩,
  ⟨3729823,3999698⟩,
  ⟨3729773,3999652⟩,
  ⟨3729724,3999607⟩,
  ⟨3729674,3999561⟩,
  ⟨3729625,3999515⟩,
  ⟨3729575,3999470⟩
]

theorem screenB558500Block10336_10368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10336 screenB558500Boundary10368 screenB558500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10336 screenB558500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10368_10400 : List CellEndpoint := [
  ⟨3729526,3999424⟩,
  ⟨3729476,3999378⟩,
  ⟨3729427,3999333⟩,
  ⟨3729378,3999287⟩,
  ⟨3729328,3999241⟩,
  ⟨3729279,3999196⟩,
  ⟨3729229,3999150⟩,
  ⟨3729180,3999105⟩,
  ⟨3729130,3999059⟩,
  ⟨3729081,3999013⟩,
  ⟨3729032,3998968⟩,
  ⟨3728982,3998922⟩,
  ⟨3728933,3998876⟩,
  ⟨3728883,3998831⟩,
  ⟨3728834,3998785⟩,
  ⟨3728784,3998740⟩,
  ⟨3728735,3998694⟩,
  ⟨3728686,3998648⟩,
  ⟨3728636,3998603⟩,
  ⟨3728587,3998557⟩,
  ⟨3728538,3998512⟩,
  ⟨3728488,3998466⟩,
  ⟨3728439,3998421⟩,
  ⟨3728389,3998375⟩,
  ⟨3728340,3998329⟩,
  ⟨3728291,3998284⟩,
  ⟨3728241,3998238⟩,
  ⟨3728192,3998193⟩,
  ⟨3728143,3998147⟩,
  ⟨3728093,3998102⟩,
  ⟨3728044,3998056⟩,
  ⟨3727995,3998011⟩
]

theorem screenB558500Block10368_10400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10368 screenB558500Boundary10400 screenB558500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10368 screenB558500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10400_10432 : List CellEndpoint := [
  ⟨3727945,3997965⟩,
  ⟨3727896,3997919⟩,
  ⟨3727847,3997874⟩,
  ⟨3727797,3997828⟩,
  ⟨3727748,3997783⟩,
  ⟨3727699,3997737⟩,
  ⟨3727649,3997692⟩,
  ⟨3727600,3997646⟩,
  ⟨3727551,3997601⟩,
  ⟨3727501,3997555⟩,
  ⟨3727452,3997510⟩,
  ⟨3727403,3997464⟩,
  ⟨3727354,3997419⟩,
  ⟨3727304,3997373⟩,
  ⟨3727255,3997328⟩,
  ⟨3727206,3997282⟩,
  ⟨3727157,3997237⟩,
  ⟨3727107,3997192⟩,
  ⟨3727058,3997146⟩,
  ⟨3727009,3997101⟩,
  ⟨3726959,3997055⟩,
  ⟨3726910,3997010⟩,
  ⟨3726861,3996964⟩,
  ⟨3726812,3996919⟩,
  ⟨3726762,3996873⟩,
  ⟨3726713,3996828⟩,
  ⟨3726664,3996783⟩,
  ⟨3726615,3996737⟩,
  ⟨3726566,3996692⟩,
  ⟨3726516,3996646⟩,
  ⟨3726467,3996601⟩,
  ⟨3726418,3996555⟩
]

theorem screenB558500Block10400_10432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10400 screenB558500Boundary10432 screenB558500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10400 screenB558500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10432_10464 : List CellEndpoint := [
  ⟨3726369,3996510⟩,
  ⟨3726320,3996465⟩,
  ⟨3726270,3996419⟩,
  ⟨3726221,3996374⟩,
  ⟨3726172,3996328⟩,
  ⟨3726123,3996283⟩,
  ⟨3726074,3996238⟩,
  ⟨3726024,3996192⟩,
  ⟨3725975,3996147⟩,
  ⟨3725926,3996102⟩,
  ⟨3725877,3996056⟩,
  ⟨3725828,3996011⟩,
  ⟨3725779,3995965⟩,
  ⟨3725729,3995920⟩,
  ⟨3725680,3995875⟩,
  ⟨3725631,3995829⟩,
  ⟨3725582,3995784⟩,
  ⟨3725533,3995739⟩,
  ⟨3725484,3995693⟩,
  ⟨3725435,3995648⟩,
  ⟨3725385,3995603⟩,
  ⟨3725336,3995557⟩,
  ⟨3725287,3995512⟩,
  ⟨3725238,3995467⟩,
  ⟨3725189,3995421⟩,
  ⟨3725140,3995376⟩,
  ⟨3725091,3995331⟩,
  ⟨3725042,3995285⟩,
  ⟨3724992,3995240⟩,
  ⟨3724943,3995195⟩,
  ⟨3724894,3995150⟩,
  ⟨3724845,3995104⟩
]

theorem screenB558500Block10432_10464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10432 screenB558500Boundary10464 screenB558500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10432 screenB558500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10464_10496 : List CellEndpoint := [
  ⟨3724796,3995059⟩,
  ⟨3724747,3995014⟩,
  ⟨3724698,3994968⟩,
  ⟨3724649,3994923⟩,
  ⟨3724600,3994878⟩,
  ⟨3724551,3994833⟩,
  ⟨3724502,3994787⟩,
  ⟨3724453,3994742⟩,
  ⟨3724404,3994697⟩,
  ⟨3724354,3994652⟩,
  ⟨3724305,3994606⟩,
  ⟨3724256,3994561⟩,
  ⟨3724207,3994516⟩,
  ⟨3724158,3994471⟩,
  ⟨3724109,3994425⟩,
  ⟨3724060,3994380⟩,
  ⟨3724011,3994335⟩,
  ⟨3723962,3994290⟩,
  ⟨3723913,3994245⟩,
  ⟨3723864,3994199⟩,
  ⟨3723815,3994154⟩,
  ⟨3723766,3994109⟩,
  ⟨3723717,3994064⟩,
  ⟨3723668,3994019⟩,
  ⟨3723619,3993973⟩,
  ⟨3723570,3993928⟩,
  ⟨3723521,3993883⟩,
  ⟨3723472,3993838⟩,
  ⟨3723423,3993793⟩,
  ⟨3723374,3993747⟩,
  ⟨3723325,3993702⟩,
  ⟨3723276,3993657⟩
]

theorem screenB558500Block10464_10496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10464 screenB558500Boundary10496 screenB558500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10464 screenB558500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10496_10528 : List CellEndpoint := [
  ⟨3723227,3993612⟩,
  ⟨3723178,3993567⟩,
  ⟨3723129,3993522⟩,
  ⟨3723080,3993476⟩,
  ⟨3723032,3993431⟩,
  ⟨3722983,3993386⟩,
  ⟨3722934,3993341⟩,
  ⟨3722885,3993296⟩,
  ⟨3722836,3993251⟩,
  ⟨3722787,3993206⟩,
  ⟨3722738,3993161⟩,
  ⟨3722689,3993115⟩,
  ⟨3722640,3993070⟩,
  ⟨3722591,3993025⟩,
  ⟨3722542,3992980⟩,
  ⟨3722493,3992935⟩,
  ⟨3722444,3992890⟩,
  ⟨3722396,3992845⟩,
  ⟨3722347,3992800⟩,
  ⟨3722298,3992755⟩,
  ⟨3722249,3992710⟩,
  ⟨3722200,3992664⟩,
  ⟨3722151,3992619⟩,
  ⟨3722102,3992574⟩,
  ⟨3722053,3992529⟩,
  ⟨3722004,3992484⟩,
  ⟨3721956,3992439⟩,
  ⟨3721907,3992394⟩,
  ⟨3721858,3992349⟩,
  ⟨3721809,3992304⟩,
  ⟨3721760,3992259⟩,
  ⟨3721711,3992214⟩
]

theorem screenB558500Block10496_10528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10496 screenB558500Boundary10528 screenB558500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10496 screenB558500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10528_10560 : List CellEndpoint := [
  ⟨3721662,3992169⟩,
  ⟨3721614,3992124⟩,
  ⟨3721565,3992079⟩,
  ⟨3721516,3992034⟩,
  ⟨3721467,3991989⟩,
  ⟨3721418,3991944⟩,
  ⟨3721369,3991899⟩,
  ⟨3721321,3991854⟩,
  ⟨3721272,3991809⟩,
  ⟨3721223,3991764⟩,
  ⟨3721174,3991719⟩,
  ⟨3721125,3991674⟩,
  ⟨3721077,3991629⟩,
  ⟨3721028,3991584⟩,
  ⟨3720979,3991539⟩,
  ⟨3720930,3991494⟩,
  ⟨3720881,3991449⟩,
  ⟨3720833,3991404⟩,
  ⟨3720784,3991359⟩,
  ⟨3720735,3991314⟩,
  ⟨3720686,3991269⟩,
  ⟨3720637,3991224⟩,
  ⟨3720589,3991179⟩,
  ⟨3720540,3991134⟩,
  ⟨3720491,3991089⟩,
  ⟨3720442,3991044⟩,
  ⟨3720394,3990999⟩,
  ⟨3720345,3990954⟩,
  ⟨3720296,3990909⟩,
  ⟨3720248,3990864⟩,
  ⟨3720199,3990819⟩,
  ⟨3720150,3990775⟩
]

theorem screenB558500Block10528_10560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10528 screenB558500Boundary10560 screenB558500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10528 screenB558500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10560_10592 : List CellEndpoint := [
  ⟨3720101,3990730⟩,
  ⟨3720053,3990685⟩,
  ⟨3720004,3990640⟩,
  ⟨3719955,3990595⟩,
  ⟨3719906,3990550⟩,
  ⟨3719858,3990505⟩,
  ⟨3719809,3990460⟩,
  ⟨3719760,3990415⟩,
  ⟨3719712,3990370⟩,
  ⟨3719663,3990326⟩,
  ⟨3719614,3990281⟩,
  ⟨3719566,3990236⟩,
  ⟨3719517,3990191⟩,
  ⟨3719468,3990146⟩,
  ⟨3719420,3990101⟩,
  ⟨3719371,3990056⟩,
  ⟨3719322,3990011⟩,
  ⟨3719274,3989967⟩,
  ⟨3719225,3989922⟩,
  ⟨3719176,3989877⟩,
  ⟨3719128,3989832⟩,
  ⟨3719079,3989787⟩,
  ⟨3719030,3989742⟩,
  ⟨3718982,3989698⟩,
  ⟨3718933,3989653⟩,
  ⟨3718884,3989608⟩,
  ⟨3718836,3989563⟩,
  ⟨3718787,3989518⟩,
  ⟨3718739,3989473⟩,
  ⟨3718690,3989429⟩,
  ⟨3718641,3989384⟩,
  ⟨3718593,3989339⟩
]

theorem screenB558500Block10560_10592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10560 screenB558500Boundary10592 screenB558500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10560 screenB558500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10592_10624 : List CellEndpoint := [
  ⟨3718544,3989294⟩,
  ⟨3718496,3989249⟩,
  ⟨3718447,3989205⟩,
  ⟨3718398,3989160⟩,
  ⟨3718350,3989115⟩,
  ⟨3718301,3989070⟩,
  ⟨3718253,3989026⟩,
  ⟨3718204,3988981⟩,
  ⟨3718155,3988936⟩,
  ⟨3718107,3988891⟩,
  ⟨3718058,3988847⟩,
  ⟨3718010,3988802⟩,
  ⟨3717961,3988757⟩,
  ⟨3717913,3988712⟩,
  ⟨3717864,3988668⟩,
  ⟨3717816,3988623⟩,
  ⟨3717767,3988578⟩,
  ⟨3717718,3988533⟩,
  ⟨3717670,3988489⟩,
  ⟨3717621,3988444⟩,
  ⟨3717573,3988399⟩,
  ⟨3717524,3988354⟩,
  ⟨3717476,3988310⟩,
  ⟨3717427,3988265⟩,
  ⟨3717379,3988220⟩,
  ⟨3717330,3988176⟩,
  ⟨3717282,3988131⟩,
  ⟨3717233,3988086⟩,
  ⟨3717185,3988042⟩,
  ⟨3717136,3987997⟩,
  ⟨3717088,3987952⟩,
  ⟨3717039,3987908⟩
]

theorem screenB558500Block10592_10624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10592 screenB558500Boundary10624 screenB558500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10592 screenB558500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10624_10656 : List CellEndpoint := [
  ⟨3716991,3987863⟩,
  ⟨3716942,3987818⟩,
  ⟨3716894,3987773⟩,
  ⟨3716845,3987729⟩,
  ⟨3716797,3987684⟩,
  ⟨3716748,3987640⟩,
  ⟨3716700,3987595⟩,
  ⟨3716651,3987550⟩,
  ⟨3716603,3987506⟩,
  ⟨3716555,3987461⟩,
  ⟨3716506,3987416⟩,
  ⟨3716458,3987372⟩,
  ⟨3716409,3987327⟩,
  ⟨3716361,3987282⟩,
  ⟨3716312,3987238⟩,
  ⟨3716264,3987193⟩,
  ⟨3716215,3987149⟩,
  ⟨3716167,3987104⟩,
  ⟨3716119,3987059⟩,
  ⟨3716070,3987015⟩,
  ⟨3716022,3986970⟩,
  ⟨3715973,3986926⟩,
  ⟨3715925,3986881⟩,
  ⟨3715877,3986836⟩,
  ⟨3715828,3986792⟩,
  ⟨3715780,3986747⟩,
  ⟨3715731,3986703⟩,
  ⟨3715683,3986658⟩,
  ⟨3715635,3986613⟩,
  ⟨3715586,3986569⟩,
  ⟨3715538,3986524⟩,
  ⟨3715489,3986480⟩
]

theorem screenB558500Block10624_10656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10624 screenB558500Boundary10656 screenB558500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10624 screenB558500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10656_10688 : List CellEndpoint := [
  ⟨3715441,3986435⟩,
  ⟨3715393,3986391⟩,
  ⟨3715344,3986346⟩,
  ⟨3715296,3986302⟩,
  ⟨3715248,3986257⟩,
  ⟨3715199,3986213⟩,
  ⟨3715151,3986168⟩,
  ⟨3715103,3986123⟩,
  ⟨3715054,3986079⟩,
  ⟨3715006,3986034⟩,
  ⟨3714958,3985990⟩,
  ⟨3714909,3985945⟩,
  ⟨3714861,3985901⟩,
  ⟨3714813,3985856⟩,
  ⟨3714764,3985812⟩,
  ⟨3714716,3985767⟩,
  ⟨3714668,3985723⟩,
  ⟨3714619,3985678⟩,
  ⟨3714571,3985634⟩,
  ⟨3714523,3985589⟩,
  ⟨3714474,3985545⟩,
  ⟨3714426,3985500⟩,
  ⟨3714378,3985456⟩,
  ⟨3714330,3985411⟩,
  ⟨3714281,3985367⟩,
  ⟨3714233,3985323⟩,
  ⟨3714185,3985278⟩,
  ⟨3714136,3985234⟩,
  ⟨3714088,3985189⟩,
  ⟨3714040,3985145⟩,
  ⟨3713992,3985100⟩,
  ⟨3713943,3985056⟩
]

theorem screenB558500Block10656_10688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10656 screenB558500Boundary10688 screenB558500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10656 screenB558500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10688_10720 : List CellEndpoint := [
  ⟨3713895,3985011⟩,
  ⟨3713847,3984967⟩,
  ⟨3713799,3984923⟩,
  ⟨3713750,3984878⟩,
  ⟨3713702,3984834⟩,
  ⟨3713654,3984789⟩,
  ⟨3713606,3984745⟩,
  ⟨3713557,3984700⟩,
  ⟨3713509,3984656⟩,
  ⟨3713461,3984612⟩,
  ⟨3713413,3984567⟩,
  ⟨3713365,3984523⟩,
  ⟨3713316,3984478⟩,
  ⟨3713268,3984434⟩,
  ⟨3713220,3984390⟩,
  ⟨3713172,3984345⟩,
  ⟨3713124,3984301⟩,
  ⟨3713075,3984257⟩,
  ⟨3713027,3984212⟩,
  ⟨3712979,3984168⟩,
  ⟨3712931,3984123⟩,
  ⟨3712883,3984079⟩,
  ⟨3712835,3984035⟩,
  ⟨3712786,3983990⟩,
  ⟨3712738,3983946⟩,
  ⟨3712690,3983902⟩,
  ⟨3712642,3983857⟩,
  ⟨3712594,3983813⟩,
  ⟨3712546,3983769⟩,
  ⟨3712497,3983724⟩,
  ⟨3712449,3983680⟩,
  ⟨3712401,3983636⟩
]

theorem screenB558500Block10688_10720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10688 screenB558500Boundary10720 screenB558500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10688 screenB558500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10720_10752 : List CellEndpoint := [
  ⟨3712353,3983591⟩,
  ⟨3712305,3983547⟩,
  ⟨3712257,3983503⟩,
  ⟨3712209,3983459⟩,
  ⟨3712161,3983414⟩,
  ⟨3712112,3983370⟩,
  ⟨3712064,3983326⟩,
  ⟨3712016,3983281⟩,
  ⟨3711968,3983237⟩,
  ⟨3711920,3983193⟩,
  ⟨3711872,3983148⟩,
  ⟨3711824,3983104⟩,
  ⟨3711776,3983060⟩,
  ⟨3711728,3983016⟩,
  ⟨3711680,3982971⟩,
  ⟨3711632,3982927⟩,
  ⟨3711584,3982883⟩,
  ⟨3711535,3982839⟩,
  ⟨3711487,3982794⟩,
  ⟨3711439,3982750⟩,
  ⟨3711391,3982706⟩,
  ⟨3711343,3982662⟩,
  ⟨3711295,3982617⟩,
  ⟨3711247,3982573⟩,
  ⟨3711199,3982529⟩,
  ⟨3711151,3982485⟩,
  ⟨3711103,3982440⟩,
  ⟨3711055,3982396⟩,
  ⟨3711007,3982352⟩,
  ⟨3710959,3982308⟩,
  ⟨3710911,3982264⟩,
  ⟨3710863,3982219⟩
]

theorem screenB558500Block10720_10752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10720 screenB558500Boundary10752 screenB558500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10720 screenB558500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10752_10784 : List CellEndpoint := [
  ⟨3710815,3982175⟩,
  ⟨3710767,3982131⟩,
  ⟨3710719,3982087⟩,
  ⟨3710671,3982043⟩,
  ⟨3710623,3981998⟩,
  ⟨3710575,3981954⟩,
  ⟨3710527,3981910⟩,
  ⟨3710479,3981866⟩,
  ⟨3710431,3981822⟩,
  ⟨3710383,3981778⟩,
  ⟨3710335,3981733⟩,
  ⟨3710287,3981689⟩,
  ⟨3710239,3981645⟩,
  ⟨3710191,3981601⟩,
  ⟨3710143,3981557⟩,
  ⟨3710095,3981513⟩,
  ⟨3710047,3981469⟩,
  ⟨3709999,3981424⟩,
  ⟨3709951,3981380⟩,
  ⟨3709903,3981336⟩,
  ⟨3709855,3981292⟩,
  ⟨3709807,3981248⟩,
  ⟨3709759,3981204⟩,
  ⟨3709711,3981160⟩,
  ⟨3709663,3981116⟩,
  ⟨3709615,3981071⟩,
  ⟨3709567,3981027⟩,
  ⟨3709519,3980983⟩,
  ⟨3709472,3980939⟩,
  ⟨3709424,3980895⟩,
  ⟨3709376,3980851⟩,
  ⟨3709328,3980807⟩
]

theorem screenB558500Block10752_10784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10752 screenB558500Boundary10784 screenB558500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10752 screenB558500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10784_10816 : List CellEndpoint := [
  ⟨3709280,3980763⟩,
  ⟨3709232,3980719⟩,
  ⟨3709184,3980675⟩,
  ⟨3709136,3980631⟩,
  ⟨3709088,3980586⟩,
  ⟨3709040,3980542⟩,
  ⟨3708993,3980498⟩,
  ⟨3708945,3980454⟩,
  ⟨3708897,3980410⟩,
  ⟨3708849,3980366⟩,
  ⟨3708801,3980322⟩,
  ⟨3708753,3980278⟩,
  ⟨3708705,3980234⟩,
  ⟨3708657,3980190⟩,
  ⟨3708610,3980146⟩,
  ⟨3708562,3980102⟩,
  ⟨3708514,3980058⟩,
  ⟨3708466,3980014⟩,
  ⟨3708418,3979970⟩,
  ⟨3708370,3979926⟩,
  ⟨3708322,3979882⟩,
  ⟨3708275,3979838⟩,
  ⟨3708227,3979794⟩,
  ⟨3708179,3979750⟩,
  ⟨3708131,3979706⟩,
  ⟨3708083,3979662⟩,
  ⟨3708036,3979618⟩,
  ⟨3707988,3979574⟩,
  ⟨3707940,3979530⟩,
  ⟨3707892,3979486⟩,
  ⟨3707844,3979442⟩,
  ⟨3707797,3979398⟩
]

theorem screenB558500Block10784_10816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10784 screenB558500Boundary10816 screenB558500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10784 screenB558500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10816_10848 : List CellEndpoint := [
  ⟨3707749,3979354⟩,
  ⟨3707701,3979310⟩,
  ⟨3707653,3979266⟩,
  ⟨3707605,3979222⟩,
  ⟨3707558,3979178⟩,
  ⟨3707510,3979134⟩,
  ⟨3707462,3979090⟩,
  ⟨3707414,3979046⟩,
  ⟨3707367,3979002⟩,
  ⟨3707319,3978959⟩,
  ⟨3707271,3978915⟩,
  ⟨3707223,3978871⟩,
  ⟨3707176,3978827⟩,
  ⟨3707128,3978783⟩,
  ⟨3707080,3978739⟩,
  ⟨3707032,3978695⟩,
  ⟨3706985,3978651⟩,
  ⟨3706937,3978607⟩,
  ⟨3706889,3978563⟩,
  ⟨3706842,3978519⟩,
  ⟨3706794,3978475⟩,
  ⟨3706746,3978432⟩,
  ⟨3706698,3978388⟩,
  ⟨3706651,3978344⟩,
  ⟨3706603,3978300⟩,
  ⟨3706555,3978256⟩,
  ⟨3706508,3978212⟩,
  ⟨3706460,3978168⟩,
  ⟨3706412,3978124⟩,
  ⟨3706365,3978081⟩,
  ⟨3706317,3978037⟩,
  ⟨3706269,3977993⟩
]

theorem screenB558500Block10816_10848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10816 screenB558500Boundary10848 screenB558500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10816 screenB558500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10848_10880 : List CellEndpoint := [
  ⟨3706222,3977949⟩,
  ⟨3706174,3977905⟩,
  ⟨3706126,3977861⟩,
  ⟨3706079,3977818⟩,
  ⟨3706031,3977774⟩,
  ⟨3705983,3977730⟩,
  ⟨3705936,3977686⟩,
  ⟨3705888,3977642⟩,
  ⟨3705840,3977598⟩,
  ⟨3705793,3977555⟩,
  ⟨3705745,3977511⟩,
  ⟨3705697,3977467⟩,
  ⟨3705650,3977423⟩,
  ⟨3705602,3977379⟩,
  ⟨3705554,3977336⟩,
  ⟨3705507,3977292⟩,
  ⟨3705459,3977248⟩,
  ⟨3705412,3977204⟩,
  ⟨3705364,3977160⟩,
  ⟨3705316,3977117⟩,
  ⟨3705269,3977073⟩,
  ⟨3705221,3977029⟩,
  ⟨3705174,3976985⟩,
  ⟨3705126,3976941⟩,
  ⟨3705078,3976898⟩,
  ⟨3705031,3976854⟩,
  ⟨3704983,3976810⟩,
  ⟨3704936,3976766⟩,
  ⟨3704888,3976723⟩,
  ⟨3704840,3976679⟩,
  ⟨3704793,3976635⟩,
  ⟨3704745,3976591⟩
]

theorem screenB558500Block10848_10880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10848 screenB558500Boundary10880 screenB558500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10848 screenB558500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10880_10912 : List CellEndpoint := [
  ⟨3704698,3976548⟩,
  ⟨3704650,3976504⟩,
  ⟨3704603,3976460⟩,
  ⟨3704555,3976417⟩,
  ⟨3704508,3976373⟩,
  ⟨3704460,3976329⟩,
  ⟨3704412,3976285⟩,
  ⟨3704365,3976242⟩,
  ⟨3704317,3976198⟩,
  ⟨3704270,3976154⟩,
  ⟨3704222,3976111⟩,
  ⟨3704175,3976067⟩,
  ⟨3704127,3976023⟩,
  ⟨3704080,3975979⟩,
  ⟨3704032,3975936⟩,
  ⟨3703985,3975892⟩,
  ⟨3703937,3975848⟩,
  ⟨3703890,3975805⟩,
  ⟨3703842,3975761⟩,
  ⟨3703795,3975717⟩,
  ⟨3703747,3975674⟩,
  ⟨3703700,3975630⟩,
  ⟨3703652,3975586⟩,
  ⟨3703605,3975543⟩,
  ⟨3703557,3975499⟩,
  ⟨3703510,3975455⟩,
  ⟨3703462,3975412⟩,
  ⟨3703415,3975368⟩,
  ⟨3703367,3975325⟩,
  ⟨3703320,3975281⟩,
  ⟨3703272,3975237⟩,
  ⟨3703225,3975194⟩
]

theorem screenB558500Block10880_10912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10880 screenB558500Boundary10912 screenB558500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10880 screenB558500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10912_10944 : List CellEndpoint := [
  ⟨3703177,3975150⟩,
  ⟨3703130,3975106⟩,
  ⟨3703083,3975063⟩,
  ⟨3703035,3975019⟩,
  ⟨3702988,3974976⟩,
  ⟨3702940,3974932⟩,
  ⟨3702893,3974888⟩,
  ⟨3702845,3974845⟩,
  ⟨3702798,3974801⟩,
  ⟨3702751,3974758⟩,
  ⟨3702703,3974714⟩,
  ⟨3702656,3974670⟩,
  ⟨3702608,3974627⟩,
  ⟨3702561,3974583⟩,
  ⟨3702513,3974540⟩,
  ⟨3702466,3974496⟩,
  ⟨3702419,3974453⟩,
  ⟨3702371,3974409⟩,
  ⟨3702324,3974366⟩,
  ⟨3702276,3974322⟩,
  ⟨3702229,3974278⟩,
  ⟨3702182,3974235⟩,
  ⟨3702134,3974191⟩,
  ⟨3702087,3974148⟩,
  ⟨3702040,3974104⟩,
  ⟨3701992,3974061⟩,
  ⟨3701945,3974017⟩,
  ⟨3701898,3973974⟩,
  ⟨3701850,3973930⟩,
  ⟨3701803,3973887⟩,
  ⟨3701755,3973843⟩,
  ⟨3701708,3973800⟩
]

theorem screenB558500Block10912_10944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10912 screenB558500Boundary10944 screenB558500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10912 screenB558500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10944_10976 : List CellEndpoint := [
  ⟨3701661,3973756⟩,
  ⟨3701613,3973713⟩,
  ⟨3701566,3973669⟩,
  ⟨3701519,3973626⟩,
  ⟨3701471,3973582⟩,
  ⟨3701424,3973539⟩,
  ⟨3701377,3973495⟩,
  ⟨3701330,3973452⟩,
  ⟨3701282,3973408⟩,
  ⟨3701235,3973365⟩,
  ⟨3701188,3973321⟩,
  ⟨3701140,3973278⟩,
  ⟨3701093,3973234⟩,
  ⟨3701046,3973191⟩,
  ⟨3700998,3973147⟩,
  ⟨3700951,3973104⟩,
  ⟨3700904,3973060⟩,
  ⟨3700857,3973017⟩,
  ⟨3700809,3972974⟩,
  ⟨3700762,3972930⟩,
  ⟨3700715,3972887⟩,
  ⟨3700668,3972843⟩,
  ⟨3700620,3972800⟩,
  ⟨3700573,3972756⟩,
  ⟨3700526,3972713⟩,
  ⟨3700479,3972670⟩,
  ⟨3700431,3972626⟩,
  ⟨3700384,3972583⟩,
  ⟨3700337,3972539⟩,
  ⟨3700290,3972496⟩,
  ⟨3700242,3972453⟩,
  ⟨3700195,3972409⟩
]

theorem screenB558500Block10944_10976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10944 screenB558500Boundary10976 screenB558500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10944 screenB558500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10976_11008 : List CellEndpoint := [
  ⟨3700148,3972366⟩,
  ⟨3700101,3972322⟩,
  ⟨3700053,3972279⟩,
  ⟨3700006,3972236⟩,
  ⟨3699959,3972192⟩,
  ⟨3699912,3972149⟩,
  ⟨3699865,3972105⟩,
  ⟨3699817,3972062⟩,
  ⟨3699770,3972019⟩,
  ⟨3699723,3971975⟩,
  ⟨3699676,3971932⟩,
  ⟨3699629,3971889⟩,
  ⟨3699581,3971845⟩,
  ⟨3699534,3971802⟩,
  ⟨3699487,3971759⟩,
  ⟨3699440,3971715⟩,
  ⟨3699393,3971672⟩,
  ⟨3699346,3971629⟩,
  ⟨3699298,3971585⟩,
  ⟨3699251,3971542⟩,
  ⟨3699204,3971499⟩,
  ⟨3699157,3971455⟩,
  ⟨3699110,3971412⟩,
  ⟨3699063,3971369⟩,
  ⟨3699016,3971325⟩,
  ⟨3698968,3971282⟩,
  ⟨3698921,3971239⟩,
  ⟨3698874,3971195⟩,
  ⟨3698827,3971152⟩,
  ⟨3698780,3971109⟩,
  ⟨3698733,3971066⟩,
  ⟨3698686,3971022⟩
]

theorem screenB558500Block10976_11008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10976 screenB558500Boundary11008 screenB558500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10976 screenB558500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11008_11040 : List CellEndpoint := [
  ⟨3698639,3970979⟩,
  ⟨3698591,3970936⟩,
  ⟨3698544,3970892⟩,
  ⟨3698497,3970849⟩,
  ⟨3698450,3970806⟩,
  ⟨3698403,3970763⟩,
  ⟨3698356,3970719⟩,
  ⟨3698309,3970676⟩,
  ⟨3698262,3970633⟩,
  ⟨3698215,3970590⟩,
  ⟨3698168,3970546⟩,
  ⟨3698121,3970503⟩,
  ⟨3698073,3970460⟩,
  ⟨3698026,3970417⟩,
  ⟨3697979,3970373⟩,
  ⟨3697932,3970330⟩,
  ⟨3697885,3970287⟩,
  ⟨3697838,3970244⟩,
  ⟨3697791,3970201⟩,
  ⟨3697744,3970157⟩,
  ⟨3697697,3970114⟩,
  ⟨3697650,3970071⟩,
  ⟨3697603,3970028⟩,
  ⟨3697556,3969984⟩,
  ⟨3697509,3969941⟩,
  ⟨3697462,3969898⟩,
  ⟨3697415,3969855⟩,
  ⟨3697368,3969812⟩,
  ⟨3697321,3969769⟩,
  ⟨3697274,3969725⟩,
  ⟨3697227,3969682⟩,
  ⟨3697179,3969639⟩
]

theorem screenB558500Block11008_11040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11008 screenB558500Boundary11040 screenB558500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11008 screenB558500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11040_11072 : List CellEndpoint := [
  ⟨3697132,3969596⟩,
  ⟨3697085,3969553⟩,
  ⟨3697038,3969509⟩,
  ⟨3696991,3969466⟩,
  ⟨3696944,3969423⟩,
  ⟨3696897,3969380⟩,
  ⟨3696850,3969337⟩,
  ⟨3696803,3969294⟩,
  ⟨3696757,3969251⟩,
  ⟨3696710,3969207⟩,
  ⟨3696663,3969164⟩,
  ⟨3696616,3969121⟩,
  ⟨3696569,3969078⟩,
  ⟨3696522,3969035⟩,
  ⟨3696475,3968992⟩,
  ⟨3696428,3968949⟩,
  ⟨3696381,3968906⟩,
  ⟨3696334,3968862⟩,
  ⟨3696287,3968819⟩,
  ⟨3696240,3968776⟩,
  ⟨3696193,3968733⟩,
  ⟨3696146,3968690⟩,
  ⟨3696099,3968647⟩,
  ⟨3696052,3968604⟩,
  ⟨3696005,3968561⟩,
  ⟨3695958,3968518⟩,
  ⟨3695911,3968475⟩,
  ⟨3695864,3968432⟩,
  ⟨3695818,3968388⟩,
  ⟨3695771,3968345⟩,
  ⟨3695724,3968302⟩,
  ⟨3695677,3968259⟩
]

theorem screenB558500Block11040_11072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11040 screenB558500Boundary11072 screenB558500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11040 screenB558500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11072_11104 : List CellEndpoint := [
  ⟨3695630,3968216⟩,
  ⟨3695583,3968173⟩,
  ⟨3695536,3968130⟩,
  ⟨3695489,3968087⟩,
  ⟨3695442,3968044⟩,
  ⟨3695395,3968001⟩,
  ⟨3695349,3967958⟩,
  ⟨3695302,3967915⟩,
  ⟨3695255,3967872⟩,
  ⟨3695208,3967829⟩,
  ⟨3695161,3967786⟩,
  ⟨3695114,3967743⟩,
  ⟨3695067,3967700⟩,
  ⟨3695021,3967657⟩,
  ⟨3694974,3967614⟩,
  ⟨3694927,3967571⟩,
  ⟨3694880,3967528⟩,
  ⟨3694833,3967485⟩,
  ⟨3694786,3967442⟩,
  ⟨3694740,3967399⟩,
  ⟨3694693,3967356⟩,
  ⟨3694646,3967313⟩,
  ⟨3694599,3967270⟩,
  ⟨3694552,3967227⟩,
  ⟨3694505,3967184⟩,
  ⟨3694459,3967141⟩,
  ⟨3694412,3967098⟩,
  ⟨3694365,3967055⟩,
  ⟨3694318,3967012⟩,
  ⟨3694271,3966969⟩,
  ⟨3694225,3966926⟩,
  ⟨3694178,3966883⟩
]

theorem screenB558500Block11072_11104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11072 screenB558500Boundary11104 screenB558500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11072 screenB558500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11104_11136 : List CellEndpoint := [
  ⟨3694131,3966840⟩,
  ⟨3694084,3966797⟩,
  ⟨3694037,3966754⟩,
  ⟨3693991,3966711⟩,
  ⟨3693944,3966668⟩,
  ⟨3693897,3966625⟩,
  ⟨3693850,3966583⟩,
  ⟨3693804,3966540⟩,
  ⟨3693757,3966497⟩,
  ⟨3693710,3966454⟩,
  ⟨3693663,3966411⟩,
  ⟨3693617,3966368⟩,
  ⟨3693570,3966325⟩,
  ⟨3693523,3966282⟩,
  ⟨3693476,3966239⟩,
  ⟨3693430,3966196⟩,
  ⟨3693383,3966153⟩,
  ⟨3693336,3966111⟩,
  ⟨3693289,3966068⟩,
  ⟨3693243,3966025⟩,
  ⟨3693196,3965982⟩,
  ⟨3693149,3965939⟩,
  ⟨3693103,3965896⟩,
  ⟨3693056,3965853⟩,
  ⟨3693009,3965810⟩,
  ⟨3692962,3965768⟩,
  ⟨3692916,3965725⟩,
  ⟨3692869,3965682⟩,
  ⟨3692822,3965639⟩,
  ⟨3692776,3965596⟩,
  ⟨3692729,3965553⟩,
  ⟨3692682,3965511⟩
]

theorem screenB558500Block11104_11136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11104 screenB558500Boundary11136 screenB558500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11104 screenB558500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11136_11168 : List CellEndpoint := [
  ⟨3692636,3965468⟩,
  ⟨3692589,3965425⟩,
  ⟨3692542,3965382⟩,
  ⟨3692496,3965339⟩,
  ⟨3692449,3965296⟩,
  ⟨3692402,3965254⟩,
  ⟨3692356,3965211⟩,
  ⟨3692309,3965168⟩,
  ⟨3692262,3965125⟩,
  ⟨3692216,3965082⟩,
  ⟨3692169,3965039⟩,
  ⟨3692122,3964997⟩,
  ⟨3692076,3964954⟩,
  ⟨3692029,3964911⟩,
  ⟨3691982,3964868⟩,
  ⟨3691936,3964826⟩,
  ⟨3691889,3964783⟩,
  ⟨3691843,3964740⟩,
  ⟨3691796,3964697⟩,
  ⟨3691749,3964654⟩,
  ⟨3691703,3964612⟩,
  ⟨3691656,3964569⟩,
  ⟨3691610,3964526⟩,
  ⟨3691563,3964483⟩,
  ⟨3691516,3964441⟩,
  ⟨3691470,3964398⟩,
  ⟨3691423,3964355⟩,
  ⟨3691377,3964312⟩,
  ⟨3691330,3964270⟩,
  ⟨3691283,3964227⟩,
  ⟨3691237,3964184⟩,
  ⟨3691190,3964141⟩
]

theorem screenB558500Block11136_11168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11136 screenB558500Boundary11168 screenB558500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11136 screenB558500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11168_11200 : List CellEndpoint := [
  ⟨3691144,3964099⟩,
  ⟨3691097,3964056⟩,
  ⟨3691050,3964013⟩,
  ⟨3691004,3963971⟩,
  ⟨3690957,3963928⟩,
  ⟨3690911,3963885⟩,
  ⟨3690864,3963842⟩,
  ⟨3690818,3963800⟩,
  ⟨3690771,3963757⟩,
  ⟨3690725,3963714⟩,
  ⟨3690678,3963672⟩,
  ⟨3690632,3963629⟩,
  ⟨3690585,3963586⟩,
  ⟨3690538,3963544⟩,
  ⟨3690492,3963501⟩,
  ⟨3690445,3963458⟩,
  ⟨3690399,3963415⟩,
  ⟨3690352,3963373⟩,
  ⟨3690306,3963330⟩,
  ⟨3690259,3963287⟩,
  ⟨3690213,3963245⟩,
  ⟨3690166,3963202⟩,
  ⟨3690120,3963160⟩,
  ⟨3690073,3963117⟩,
  ⟨3690027,3963074⟩,
  ⟨3689980,3963032⟩,
  ⟨3689934,3962989⟩,
  ⟨3689887,3962946⟩,
  ⟨3689841,3962904⟩,
  ⟨3689794,3962861⟩,
  ⟨3689748,3962818⟩,
  ⟨3689701,3962776⟩
]

theorem screenB558500Block11168_11200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11168 screenB558500Boundary11200 screenB558500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11168 screenB558500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11200_11232 : List CellEndpoint := [
  ⟨3689655,3962733⟩,
  ⟨3689608,3962691⟩,
  ⟨3689562,3962648⟩,
  ⟨3689515,3962605⟩,
  ⟨3689469,3962563⟩,
  ⟨3689423,3962520⟩,
  ⟨3689376,3962478⟩,
  ⟨3689330,3962435⟩,
  ⟨3689283,3962392⟩,
  ⟨3689237,3962350⟩,
  ⟨3689190,3962307⟩,
  ⟨3689144,3962265⟩,
  ⟨3689097,3962222⟩,
  ⟨3689051,3962179⟩,
  ⟨3689005,3962137⟩,
  ⟨3688958,3962094⟩,
  ⟨3688912,3962052⟩,
  ⟨3688865,3962009⟩,
  ⟨3688819,3961967⟩,
  ⟨3688773,3961924⟩,
  ⟨3688726,3961882⟩,
  ⟨3688680,3961839⟩,
  ⟨3688633,3961796⟩,
  ⟨3688587,3961754⟩,
  ⟨3688541,3961711⟩,
  ⟨3688494,3961669⟩,
  ⟨3688448,3961626⟩,
  ⟨3688401,3961584⟩,
  ⟨3688355,3961541⟩,
  ⟨3688309,3961499⟩,
  ⟨3688262,3961456⟩,
  ⟨3688216,3961414⟩
]

theorem screenB558500Block11200_11232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11200 screenB558500Boundary11232 screenB558500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11200 screenB558500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11232_11264 : List CellEndpoint := [
  ⟨3688170,3961371⟩,
  ⟨3688123,3961329⟩,
  ⟨3688077,3961286⟩,
  ⟨3688031,3961244⟩,
  ⟨3687984,3961201⟩,
  ⟨3687938,3961159⟩,
  ⟨3687892,3961116⟩,
  ⟨3687845,3961074⟩,
  ⟨3687799,3961031⟩,
  ⟨3687753,3960989⟩,
  ⟨3687706,3960946⟩,
  ⟨3687660,3960904⟩,
  ⟨3687614,3960861⟩,
  ⟨3687567,3960819⟩,
  ⟨3687521,3960776⟩,
  ⟨3687475,3960734⟩,
  ⟨3687428,3960691⟩,
  ⟨3687382,3960649⟩,
  ⟨3687336,3960607⟩,
  ⟨3687289,3960564⟩,
  ⟨3687243,3960522⟩,
  ⟨3687197,3960479⟩,
  ⟨3687151,3960437⟩,
  ⟨3687104,3960394⟩,
  ⟨3687058,3960352⟩,
  ⟨3687012,3960309⟩,
  ⟨3686965,3960267⟩,
  ⟨3686919,3960225⟩,
  ⟨3686873,3960182⟩,
  ⟨3686827,3960140⟩,
  ⟨3686780,3960097⟩,
  ⟨3686734,3960055⟩
]

theorem screenB558500Block11232_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11232 screenB558500Boundary11264 screenB558500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11232 screenB558500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10240_10304 : List CellEndpoint := screenB558500Rows10240_10272++screenB558500Rows10272_10304
theorem screenB558500Block10240_10304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary10304 screenB558500Rows10240_10304 :=
  screenB558500Block10240_10272.append screenB558500Block10272_10304

def screenB558500Rows10304_10368 : List CellEndpoint := screenB558500Rows10304_10336++screenB558500Rows10336_10368
theorem screenB558500Block10304_10368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10304 screenB558500Boundary10368 screenB558500Rows10304_10368 :=
  screenB558500Block10304_10336.append screenB558500Block10336_10368

def screenB558500Rows10240_10368 : List CellEndpoint := screenB558500Rows10240_10304++screenB558500Rows10304_10368
theorem screenB558500Block10240_10368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary10368 screenB558500Rows10240_10368 :=
  screenB558500Block10240_10304.append screenB558500Block10304_10368

def screenB558500Rows10368_10432 : List CellEndpoint := screenB558500Rows10368_10400++screenB558500Rows10400_10432
theorem screenB558500Block10368_10432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10368 screenB558500Boundary10432 screenB558500Rows10368_10432 :=
  screenB558500Block10368_10400.append screenB558500Block10400_10432

def screenB558500Rows10432_10496 : List CellEndpoint := screenB558500Rows10432_10464++screenB558500Rows10464_10496
theorem screenB558500Block10432_10496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10432 screenB558500Boundary10496 screenB558500Rows10432_10496 :=
  screenB558500Block10432_10464.append screenB558500Block10464_10496

def screenB558500Rows10368_10496 : List CellEndpoint := screenB558500Rows10368_10432++screenB558500Rows10432_10496
theorem screenB558500Block10368_10496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10368 screenB558500Boundary10496 screenB558500Rows10368_10496 :=
  screenB558500Block10368_10432.append screenB558500Block10432_10496

def screenB558500Rows10240_10496 : List CellEndpoint := screenB558500Rows10240_10368++screenB558500Rows10368_10496
theorem screenB558500Block10240_10496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary10496 screenB558500Rows10240_10496 :=
  screenB558500Block10240_10368.append screenB558500Block10368_10496

def screenB558500Rows10496_10560 : List CellEndpoint := screenB558500Rows10496_10528++screenB558500Rows10528_10560
theorem screenB558500Block10496_10560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10496 screenB558500Boundary10560 screenB558500Rows10496_10560 :=
  screenB558500Block10496_10528.append screenB558500Block10528_10560

def screenB558500Rows10560_10624 : List CellEndpoint := screenB558500Rows10560_10592++screenB558500Rows10592_10624
theorem screenB558500Block10560_10624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10560 screenB558500Boundary10624 screenB558500Rows10560_10624 :=
  screenB558500Block10560_10592.append screenB558500Block10592_10624

def screenB558500Rows10496_10624 : List CellEndpoint := screenB558500Rows10496_10560++screenB558500Rows10560_10624
theorem screenB558500Block10496_10624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10496 screenB558500Boundary10624 screenB558500Rows10496_10624 :=
  screenB558500Block10496_10560.append screenB558500Block10560_10624

def screenB558500Rows10624_10688 : List CellEndpoint := screenB558500Rows10624_10656++screenB558500Rows10656_10688
theorem screenB558500Block10624_10688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10624 screenB558500Boundary10688 screenB558500Rows10624_10688 :=
  screenB558500Block10624_10656.append screenB558500Block10656_10688

def screenB558500Rows10688_10752 : List CellEndpoint := screenB558500Rows10688_10720++screenB558500Rows10720_10752
theorem screenB558500Block10688_10752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10688 screenB558500Boundary10752 screenB558500Rows10688_10752 :=
  screenB558500Block10688_10720.append screenB558500Block10720_10752

def screenB558500Rows10624_10752 : List CellEndpoint := screenB558500Rows10624_10688++screenB558500Rows10688_10752
theorem screenB558500Block10624_10752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10624 screenB558500Boundary10752 screenB558500Rows10624_10752 :=
  screenB558500Block10624_10688.append screenB558500Block10688_10752

def screenB558500Rows10496_10752 : List CellEndpoint := screenB558500Rows10496_10624++screenB558500Rows10624_10752
theorem screenB558500Block10496_10752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10496 screenB558500Boundary10752 screenB558500Rows10496_10752 :=
  screenB558500Block10496_10624.append screenB558500Block10624_10752

def screenB558500Rows10240_10752 : List CellEndpoint := screenB558500Rows10240_10496++screenB558500Rows10496_10752
theorem screenB558500Block10240_10752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary10752 screenB558500Rows10240_10752 :=
  screenB558500Block10240_10496.append screenB558500Block10496_10752

def screenB558500Rows10752_10816 : List CellEndpoint := screenB558500Rows10752_10784++screenB558500Rows10784_10816
theorem screenB558500Block10752_10816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10752 screenB558500Boundary10816 screenB558500Rows10752_10816 :=
  screenB558500Block10752_10784.append screenB558500Block10784_10816

def screenB558500Rows10816_10880 : List CellEndpoint := screenB558500Rows10816_10848++screenB558500Rows10848_10880
theorem screenB558500Block10816_10880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10816 screenB558500Boundary10880 screenB558500Rows10816_10880 :=
  screenB558500Block10816_10848.append screenB558500Block10848_10880

def screenB558500Rows10752_10880 : List CellEndpoint := screenB558500Rows10752_10816++screenB558500Rows10816_10880
theorem screenB558500Block10752_10880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10752 screenB558500Boundary10880 screenB558500Rows10752_10880 :=
  screenB558500Block10752_10816.append screenB558500Block10816_10880

def screenB558500Rows10880_10944 : List CellEndpoint := screenB558500Rows10880_10912++screenB558500Rows10912_10944
theorem screenB558500Block10880_10944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10880 screenB558500Boundary10944 screenB558500Rows10880_10944 :=
  screenB558500Block10880_10912.append screenB558500Block10912_10944

def screenB558500Rows10944_11008 : List CellEndpoint := screenB558500Rows10944_10976++screenB558500Rows10976_11008
theorem screenB558500Block10944_11008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10944 screenB558500Boundary11008 screenB558500Rows10944_11008 :=
  screenB558500Block10944_10976.append screenB558500Block10976_11008

def screenB558500Rows10880_11008 : List CellEndpoint := screenB558500Rows10880_10944++screenB558500Rows10944_11008
theorem screenB558500Block10880_11008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10880 screenB558500Boundary11008 screenB558500Rows10880_11008 :=
  screenB558500Block10880_10944.append screenB558500Block10944_11008

def screenB558500Rows10752_11008 : List CellEndpoint := screenB558500Rows10752_10880++screenB558500Rows10880_11008
theorem screenB558500Block10752_11008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10752 screenB558500Boundary11008 screenB558500Rows10752_11008 :=
  screenB558500Block10752_10880.append screenB558500Block10880_11008

def screenB558500Rows11008_11072 : List CellEndpoint := screenB558500Rows11008_11040++screenB558500Rows11040_11072
theorem screenB558500Block11008_11072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11008 screenB558500Boundary11072 screenB558500Rows11008_11072 :=
  screenB558500Block11008_11040.append screenB558500Block11040_11072

def screenB558500Rows11072_11136 : List CellEndpoint := screenB558500Rows11072_11104++screenB558500Rows11104_11136
theorem screenB558500Block11072_11136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11072 screenB558500Boundary11136 screenB558500Rows11072_11136 :=
  screenB558500Block11072_11104.append screenB558500Block11104_11136

def screenB558500Rows11008_11136 : List CellEndpoint := screenB558500Rows11008_11072++screenB558500Rows11072_11136
theorem screenB558500Block11008_11136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11008 screenB558500Boundary11136 screenB558500Rows11008_11136 :=
  screenB558500Block11008_11072.append screenB558500Block11072_11136

def screenB558500Rows11136_11200 : List CellEndpoint := screenB558500Rows11136_11168++screenB558500Rows11168_11200
theorem screenB558500Block11136_11200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11136 screenB558500Boundary11200 screenB558500Rows11136_11200 :=
  screenB558500Block11136_11168.append screenB558500Block11168_11200

def screenB558500Rows11200_11264 : List CellEndpoint := screenB558500Rows11200_11232++screenB558500Rows11232_11264
theorem screenB558500Block11200_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11200 screenB558500Boundary11264 screenB558500Rows11200_11264 :=
  screenB558500Block11200_11232.append screenB558500Block11232_11264

def screenB558500Rows11136_11264 : List CellEndpoint := screenB558500Rows11136_11200++screenB558500Rows11200_11264
theorem screenB558500Block11136_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11136 screenB558500Boundary11264 screenB558500Rows11136_11264 :=
  screenB558500Block11136_11200.append screenB558500Block11200_11264

def screenB558500Rows11008_11264 : List CellEndpoint := screenB558500Rows11008_11136++screenB558500Rows11136_11264
theorem screenB558500Block11008_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11008 screenB558500Boundary11264 screenB558500Rows11008_11264 :=
  screenB558500Block11008_11136.append screenB558500Block11136_11264

def screenB558500Rows10752_11264 : List CellEndpoint := screenB558500Rows10752_11008++screenB558500Rows11008_11264
theorem screenB558500Block10752_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10752 screenB558500Boundary11264 screenB558500Rows10752_11264 :=
  screenB558500Block10752_11008.append screenB558500Block11008_11264

def screenB558500Rows10240_11264 : List CellEndpoint := screenB558500Rows10240_10752++screenB558500Rows10752_11264
theorem screenB558500Block10240_11264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary11264 screenB558500Rows10240_11264 :=
  screenB558500Block10240_10752.append screenB558500Block10752_11264

end V8.RealModel.ScreenGrid
