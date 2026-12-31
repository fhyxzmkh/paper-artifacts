import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows08704_08736 : List CellEndpoint := [
  ⟨3442432,3730459⟩,
  ⟨3442369,3730401⟩,
  ⟨3442306,3730343⟩,
  ⟨3442243,3730285⟩,
  ⟨3442180,3730227⟩,
  ⟨3442118,3730169⟩,
  ⟨3442055,3730111⟩,
  ⟨3441992,3730053⟩,
  ⟨3441929,3729996⟩,
  ⟨3441866,3729938⟩,
  ⟨3441803,3729880⟩,
  ⟨3441740,3729822⟩,
  ⟨3441677,3729764⟩,
  ⟨3441615,3729707⟩,
  ⟨3441552,3729649⟩,
  ⟨3441489,3729591⟩,
  ⟨3441426,3729533⟩,
  ⟨3441363,3729475⟩,
  ⟨3441300,3729418⟩,
  ⟨3441238,3729360⟩,
  ⟨3441175,3729302⟩,
  ⟨3441112,3729244⟩,
  ⟨3441049,3729186⟩,
  ⟨3440986,3729129⟩,
  ⟨3440924,3729071⟩,
  ⟨3440861,3729013⟩,
  ⟨3440798,3728955⟩,
  ⟨3440735,3728898⟩,
  ⟨3440673,3728840⟩,
  ⟨3440610,3728782⟩,
  ⟨3440547,3728725⟩,
  ⟨3440484,3728667⟩
]

theorem screenA142000Block08704_08736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08704 screenA142000Boundary08736 screenA142000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8704 screenA142000Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08736_08768 : List CellEndpoint := [
  ⟨3440422,3728609⟩,
  ⟨3440359,3728551⟩,
  ⟨3440296,3728494⟩,
  ⟨3440234,3728436⟩,
  ⟨3440171,3728378⟩,
  ⟨3440108,3728321⟩,
  ⟨3440045,3728263⟩,
  ⟨3439983,3728205⟩,
  ⟨3439920,3728148⟩,
  ⟨3439857,3728090⟩,
  ⟨3439795,3728032⟩,
  ⟨3439732,3727975⟩,
  ⟨3439669,3727917⟩,
  ⟨3439607,3727859⟩,
  ⟨3439544,3727802⟩,
  ⟨3439481,3727744⟩,
  ⟨3439419,3727687⟩,
  ⟨3439356,3727629⟩,
  ⟨3439294,3727571⟩,
  ⟨3439231,3727514⟩,
  ⟨3439168,3727456⟩,
  ⟨3439106,3727399⟩,
  ⟨3439043,3727341⟩,
  ⟨3438980,3727283⟩,
  ⟨3438918,3727226⟩,
  ⟨3438855,3727168⟩,
  ⟨3438793,3727111⟩,
  ⟨3438730,3727053⟩,
  ⟨3438668,3726996⟩,
  ⟨3438605,3726938⟩,
  ⟨3438542,3726881⟩,
  ⟨3438480,3726823⟩
]

theorem screenA142000Block08736_08768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08736 screenA142000Boundary08768 screenA142000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8736 screenA142000Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08768_08800 : List CellEndpoint := [
  ⟨3438417,3726766⟩,
  ⟨3438355,3726708⟩,
  ⟨3438292,3726651⟩,
  ⟨3438230,3726593⟩,
  ⟨3438167,3726536⟩,
  ⟨3438105,3726478⟩,
  ⟨3438042,3726421⟩,
  ⟨3437980,3726363⟩,
  ⟨3437917,3726306⟩,
  ⟨3437855,3726248⟩,
  ⟨3437792,3726191⟩,
  ⟨3437730,3726133⟩,
  ⟨3437667,3726076⟩,
  ⟨3437605,3726018⟩,
  ⟨3437542,3725961⟩,
  ⟨3437480,3725904⟩,
  ⟨3437417,3725846⟩,
  ⟨3437355,3725789⟩,
  ⟨3437292,3725731⟩,
  ⟨3437230,3725674⟩,
  ⟨3437168,3725616⟩,
  ⟨3437105,3725559⟩,
  ⟨3437043,3725502⟩,
  ⟨3436980,3725444⟩,
  ⟨3436918,3725387⟩,
  ⟨3436856,3725329⟩,
  ⟨3436793,3725272⟩,
  ⟨3436731,3725215⟩,
  ⟨3436668,3725157⟩,
  ⟨3436606,3725100⟩,
  ⟨3436544,3725043⟩,
  ⟨3436481,3724985⟩
]

theorem screenA142000Block08768_08800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08768 screenA142000Boundary08800 screenA142000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8768 screenA142000Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08800_08832 : List CellEndpoint := [
  ⟨3436419,3724928⟩,
  ⟨3436357,3724871⟩,
  ⟨3436294,3724813⟩,
  ⟨3436232,3724756⟩,
  ⟨3436169,3724699⟩,
  ⟨3436107,3724641⟩,
  ⟨3436045,3724584⟩,
  ⟨3435983,3724527⟩,
  ⟨3435920,3724470⟩,
  ⟨3435858,3724412⟩,
  ⟨3435796,3724355⟩,
  ⟨3435733,3724298⟩,
  ⟨3435671,3724240⟩,
  ⟨3435609,3724183⟩,
  ⟨3435546,3724126⟩,
  ⟨3435484,3724069⟩,
  ⟨3435422,3724011⟩,
  ⟨3435360,3723954⟩,
  ⟨3435297,3723897⟩,
  ⟨3435235,3723840⟩,
  ⟨3435173,3723782⟩,
  ⟨3435111,3723725⟩,
  ⟨3435048,3723668⟩,
  ⟨3434986,3723611⟩,
  ⟨3434924,3723554⟩,
  ⟨3434862,3723496⟩,
  ⟨3434800,3723439⟩,
  ⟨3434737,3723382⟩,
  ⟨3434675,3723325⟩,
  ⟨3434613,3723268⟩,
  ⟨3434551,3723211⟩,
  ⟨3434489,3723153⟩
]

theorem screenA142000Block08800_08832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08800 screenA142000Boundary08832 screenA142000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8800 screenA142000Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08832_08864 : List CellEndpoint := [
  ⟨3434426,3723096⟩,
  ⟨3434364,3723039⟩,
  ⟨3434302,3722982⟩,
  ⟨3434240,3722925⟩,
  ⟨3434178,3722868⟩,
  ⟨3434116,3722811⟩,
  ⟨3434053,3722753⟩,
  ⟨3433991,3722696⟩,
  ⟨3433929,3722639⟩,
  ⟨3433867,3722582⟩,
  ⟨3433805,3722525⟩,
  ⟨3433743,3722468⟩,
  ⟨3433681,3722411⟩,
  ⟨3433619,3722354⟩,
  ⟨3433557,3722297⟩,
  ⟨3433494,3722240⟩,
  ⟨3433432,3722183⟩,
  ⟨3433370,3722126⟩,
  ⟨3433308,3722069⟩,
  ⟨3433246,3722011⟩,
  ⟨3433184,3721954⟩,
  ⟨3433122,3721897⟩,
  ⟨3433060,3721840⟩,
  ⟨3432998,3721783⟩,
  ⟨3432936,3721726⟩,
  ⟨3432874,3721669⟩,
  ⟨3432812,3721612⟩,
  ⟨3432750,3721555⟩,
  ⟨3432688,3721498⟩,
  ⟨3432626,3721441⟩,
  ⟨3432564,3721384⟩,
  ⟨3432502,3721327⟩
]

theorem screenA142000Block08832_08864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08832 screenA142000Boundary08864 screenA142000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8832 screenA142000Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08864_08896 : List CellEndpoint := [
  ⟨3432440,3721270⟩,
  ⟨3432378,3721213⟩,
  ⟨3432316,3721156⟩,
  ⟨3432254,3721100⟩,
  ⟨3432192,3721043⟩,
  ⟨3432130,3720986⟩,
  ⟨3432068,3720929⟩,
  ⟨3432006,3720872⟩,
  ⟨3431944,3720815⟩,
  ⟨3431882,3720758⟩,
  ⟨3431820,3720701⟩,
  ⟨3431758,3720644⟩,
  ⟨3431696,3720587⟩,
  ⟨3431634,3720530⟩,
  ⟨3431572,3720473⟩,
  ⟨3431510,3720416⟩,
  ⟨3431449,3720360⟩,
  ⟨3431387,3720303⟩,
  ⟨3431325,3720246⟩,
  ⟨3431263,3720189⟩,
  ⟨3431201,3720132⟩,
  ⟨3431139,3720075⟩,
  ⟨3431077,3720018⟩,
  ⟨3431015,3719962⟩,
  ⟨3430953,3719905⟩,
  ⟨3430892,3719848⟩,
  ⟨3430830,3719791⟩,
  ⟨3430768,3719734⟩,
  ⟨3430706,3719677⟩,
  ⟨3430644,3719621⟩,
  ⟨3430582,3719564⟩,
  ⟨3430521,3719507⟩
]

theorem screenA142000Block08864_08896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08864 screenA142000Boundary08896 screenA142000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8864 screenA142000Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08896_08928 : List CellEndpoint := [
  ⟨3430459,3719450⟩,
  ⟨3430397,3719393⟩,
  ⟨3430335,3719337⟩,
  ⟨3430273,3719280⟩,
  ⟨3430212,3719223⟩,
  ⟨3430150,3719166⟩,
  ⟨3430088,3719110⟩,
  ⟨3430026,3719053⟩,
  ⟨3429964,3718996⟩,
  ⟨3429903,3718939⟩,
  ⟨3429841,3718883⟩,
  ⟨3429779,3718826⟩,
  ⟨3429717,3718769⟩,
  ⟨3429656,3718712⟩,
  ⟨3429594,3718656⟩,
  ⟨3429532,3718599⟩,
  ⟨3429470,3718542⟩,
  ⟨3429409,3718486⟩,
  ⟨3429347,3718429⟩,
  ⟨3429285,3718372⟩,
  ⟨3429224,3718316⟩,
  ⟨3429162,3718259⟩,
  ⟨3429100,3718202⟩,
  ⟨3429039,3718146⟩,
  ⟨3428977,3718089⟩,
  ⟨3428915,3718032⟩,
  ⟨3428853,3717976⟩,
  ⟨3428792,3717919⟩,
  ⟨3428730,3717862⟩,
  ⟨3428668,3717806⟩,
  ⟨3428607,3717749⟩,
  ⟨3428545,3717693⟩
]

theorem screenA142000Block08896_08928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08896 screenA142000Boundary08928 screenA142000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8896 screenA142000Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08928_08960 : List CellEndpoint := [
  ⟨3428484,3717636⟩,
  ⟨3428422,3717579⟩,
  ⟨3428360,3717523⟩,
  ⟨3428299,3717466⟩,
  ⟨3428237,3717409⟩,
  ⟨3428175,3717353⟩,
  ⟨3428114,3717296⟩,
  ⟨3428052,3717240⟩,
  ⟨3427991,3717183⟩,
  ⟨3427929,3717127⟩,
  ⟨3427868,3717070⟩,
  ⟨3427806,3717014⟩,
  ⟨3427744,3716957⟩,
  ⟨3427683,3716900⟩,
  ⟨3427621,3716844⟩,
  ⟨3427560,3716787⟩,
  ⟨3427498,3716731⟩,
  ⟨3427437,3716674⟩,
  ⟨3427375,3716618⟩,
  ⟨3427314,3716561⟩,
  ⟨3427252,3716505⟩,
  ⟨3427190,3716448⟩,
  ⟨3427129,3716392⟩,
  ⟨3427067,3716335⟩,
  ⟨3427006,3716279⟩,
  ⟨3426944,3716222⟩,
  ⟨3426883,3716166⟩,
  ⟨3426821,3716109⟩,
  ⟨3426760,3716053⟩,
  ⟨3426699,3715997⟩,
  ⟨3426637,3715940⟩,
  ⟨3426576,3715884⟩
]

theorem screenA142000Block08928_08960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08928 screenA142000Boundary08960 screenA142000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8928 screenA142000Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08960_08992 : List CellEndpoint := [
  ⟨3426514,3715827⟩,
  ⟨3426453,3715771⟩,
  ⟨3426391,3715714⟩,
  ⟨3426330,3715658⟩,
  ⟨3426268,3715602⟩,
  ⟨3426207,3715545⟩,
  ⟨3426146,3715489⟩,
  ⟨3426084,3715432⟩,
  ⟨3426023,3715376⟩,
  ⟨3425961,3715320⟩,
  ⟨3425900,3715263⟩,
  ⟨3425839,3715207⟩,
  ⟨3425777,3715150⟩,
  ⟨3425716,3715094⟩,
  ⟨3425654,3715038⟩,
  ⟨3425593,3714981⟩,
  ⟨3425532,3714925⟩,
  ⟨3425470,3714869⟩,
  ⟨3425409,3714812⟩,
  ⟨3425348,3714756⟩,
  ⟨3425286,3714700⟩,
  ⟨3425225,3714643⟩,
  ⟨3425164,3714587⟩,
  ⟨3425102,3714531⟩,
  ⟨3425041,3714474⟩,
  ⟨3424980,3714418⟩,
  ⟨3424918,3714362⟩,
  ⟨3424857,3714306⟩,
  ⟨3424796,3714249⟩,
  ⟨3424734,3714193⟩,
  ⟨3424673,3714137⟩,
  ⟨3424612,3714080⟩
]

theorem screenA142000Block08960_08992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08960 screenA142000Boundary08992 screenA142000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8960 screenA142000Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08992_09024 : List CellEndpoint := [
  ⟨3424551,3714024⟩,
  ⟨3424489,3713968⟩,
  ⟨3424428,3713912⟩,
  ⟨3424367,3713855⟩,
  ⟨3424305,3713799⟩,
  ⟨3424244,3713743⟩,
  ⟨3424183,3713687⟩,
  ⟨3424122,3713631⟩,
  ⟨3424060,3713574⟩,
  ⟨3423999,3713518⟩,
  ⟨3423938,3713462⟩,
  ⟨3423877,3713406⟩,
  ⟨3423816,3713350⟩,
  ⟨3423754,3713293⟩,
  ⟨3423693,3713237⟩,
  ⟨3423632,3713181⟩,
  ⟨3423571,3713125⟩,
  ⟨3423510,3713069⟩,
  ⟨3423448,3713013⟩,
  ⟨3423387,3712956⟩,
  ⟨3423326,3712900⟩,
  ⟨3423265,3712844⟩,
  ⟨3423204,3712788⟩,
  ⟨3423142,3712732⟩,
  ⟨3423081,3712676⟩,
  ⟨3423020,3712620⟩,
  ⟨3422959,3712563⟩,
  ⟨3422898,3712507⟩,
  ⟨3422837,3712451⟩,
  ⟨3422776,3712395⟩,
  ⟨3422714,3712339⟩,
  ⟨3422653,3712283⟩
]

theorem screenA142000Block08992_09024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08992 screenA142000Boundary09024 screenA142000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8992 screenA142000Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09024_09056 : List CellEndpoint := [
  ⟨3422592,3712227⟩,
  ⟨3422531,3712171⟩,
  ⟨3422470,3712115⟩,
  ⟨3422409,3712059⟩,
  ⟨3422348,3712003⟩,
  ⟨3422287,3711947⟩,
  ⟨3422226,3711890⟩,
  ⟨3422165,3711834⟩,
  ⟨3422104,3711778⟩,
  ⟨3422043,3711722⟩,
  ⟨3421981,3711666⟩,
  ⟨3421920,3711610⟩,
  ⟨3421859,3711554⟩,
  ⟨3421798,3711498⟩,
  ⟨3421737,3711442⟩,
  ⟨3421676,3711386⟩,
  ⟨3421615,3711330⟩,
  ⟨3421554,3711274⟩,
  ⟨3421493,3711218⟩,
  ⟨3421432,3711162⟩,
  ⟨3421371,3711106⟩,
  ⟨3421310,3711050⟩,
  ⟨3421249,3710994⟩,
  ⟨3421188,3710938⟩,
  ⟨3421127,3710883⟩,
  ⟨3421066,3710827⟩,
  ⟨3421005,3710771⟩,
  ⟨3420944,3710715⟩,
  ⟨3420883,3710659⟩,
  ⟨3420822,3710603⟩,
  ⟨3420761,3710547⟩,
  ⟨3420701,3710491⟩
]

theorem screenA142000Block09024_09056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09024 screenA142000Boundary09056 screenA142000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9024 screenA142000Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09056_09088 : List CellEndpoint := [
  ⟨3420640,3710435⟩,
  ⟨3420579,3710379⟩,
  ⟨3420518,3710323⟩,
  ⟨3420457,3710267⟩,
  ⟨3420396,3710212⟩,
  ⟨3420335,3710156⟩,
  ⟨3420274,3710100⟩,
  ⟨3420213,3710044⟩,
  ⟨3420152,3709988⟩,
  ⟨3420091,3709932⟩,
  ⟨3420031,3709876⟩,
  ⟨3419970,3709820⟩,
  ⟨3419909,3709765⟩,
  ⟨3419848,3709709⟩,
  ⟨3419787,3709653⟩,
  ⟨3419726,3709597⟩,
  ⟨3419665,3709541⟩,
  ⟨3419605,3709485⟩,
  ⟨3419544,3709430⟩,
  ⟨3419483,3709374⟩,
  ⟨3419422,3709318⟩,
  ⟨3419361,3709262⟩,
  ⟨3419300,3709206⟩,
  ⟨3419240,3709151⟩,
  ⟨3419179,3709095⟩,
  ⟨3419118,3709039⟩,
  ⟨3419057,3708983⟩,
  ⟨3418996,3708928⟩,
  ⟨3418936,3708872⟩,
  ⟨3418875,3708816⟩,
  ⟨3418814,3708760⟩,
  ⟨3418753,3708705⟩
]

theorem screenA142000Block09056_09088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09056 screenA142000Boundary09088 screenA142000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9056 screenA142000Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09088_09120 : List CellEndpoint := [
  ⟨3418693,3708649⟩,
  ⟨3418632,3708593⟩,
  ⟨3418571,3708537⟩,
  ⟨3418510,3708482⟩,
  ⟨3418450,3708426⟩,
  ⟨3418389,3708370⟩,
  ⟨3418328,3708315⟩,
  ⟨3418268,3708259⟩,
  ⟨3418207,3708203⟩,
  ⟨3418146,3708147⟩,
  ⟨3418085,3708092⟩,
  ⟨3418025,3708036⟩,
  ⟨3417964,3707980⟩,
  ⟨3417903,3707925⟩,
  ⟨3417843,3707869⟩,
  ⟨3417782,3707813⟩,
  ⟨3417721,3707758⟩,
  ⟨3417661,3707702⟩,
  ⟨3417600,3707647⟩,
  ⟨3417539,3707591⟩,
  ⟨3417479,3707535⟩,
  ⟨3417418,3707480⟩,
  ⟨3417357,3707424⟩,
  ⟨3417297,3707368⟩,
  ⟨3417236,3707313⟩,
  ⟨3417175,3707257⟩,
  ⟨3417115,3707202⟩,
  ⟨3417054,3707146⟩,
  ⟨3416994,3707090⟩,
  ⟨3416933,3707035⟩,
  ⟨3416872,3706979⟩,
  ⟨3416812,3706924⟩
]

theorem screenA142000Block09088_09120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09088 screenA142000Boundary09120 screenA142000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9088 screenA142000Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09120_09152 : List CellEndpoint := [
  ⟨3416751,3706868⟩,
  ⟨3416691,3706813⟩,
  ⟨3416630,3706757⟩,
  ⟨3416569,3706702⟩,
  ⟨3416509,3706646⟩,
  ⟨3416448,3706590⟩,
  ⟨3416388,3706535⟩,
  ⟨3416327,3706479⟩,
  ⟨3416267,3706424⟩,
  ⟨3416206,3706368⟩,
  ⟨3416146,3706313⟩,
  ⟨3416085,3706257⟩,
  ⟨3416025,3706202⟩,
  ⟨3415964,3706146⟩,
  ⟨3415903,3706091⟩,
  ⟨3415843,3706035⟩,
  ⟨3415782,3705980⟩,
  ⟨3415722,3705924⟩,
  ⟨3415661,3705869⟩,
  ⟨3415601,3705813⟩,
  ⟨3415540,3705758⟩,
  ⟨3415480,3705703⟩,
  ⟨3415420,3705647⟩,
  ⟨3415359,3705592⟩,
  ⟨3415299,3705536⟩,
  ⟨3415238,3705481⟩,
  ⟨3415178,3705425⟩,
  ⟨3415117,3705370⟩,
  ⟨3415057,3705315⟩,
  ⟨3414996,3705259⟩,
  ⟨3414936,3705204⟩,
  ⟨3414875,3705148⟩
]

theorem screenA142000Block09120_09152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09120 screenA142000Boundary09152 screenA142000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9120 screenA142000Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09152_09184 : List CellEndpoint := [
  ⟨3414815,3705093⟩,
  ⟨3414755,3705038⟩,
  ⟨3414694,3704982⟩,
  ⟨3414634,3704927⟩,
  ⟨3414573,3704871⟩,
  ⟨3414513,3704816⟩,
  ⟨3414453,3704761⟩,
  ⟨3414392,3704705⟩,
  ⟨3414332,3704650⟩,
  ⟨3414272,3704595⟩,
  ⟨3414211,3704539⟩,
  ⟨3414151,3704484⟩,
  ⟨3414090,3704429⟩,
  ⟨3414030,3704373⟩,
  ⟨3413970,3704318⟩,
  ⟨3413909,3704263⟩,
  ⟨3413849,3704207⟩,
  ⟨3413789,3704152⟩,
  ⟨3413728,3704097⟩,
  ⟨3413668,3704041⟩,
  ⟨3413608,3703986⟩,
  ⟨3413547,3703931⟩,
  ⟨3413487,3703876⟩,
  ⟨3413427,3703820⟩,
  ⟨3413367,3703765⟩,
  ⟨3413306,3703710⟩,
  ⟨3413246,3703655⟩,
  ⟨3413186,3703599⟩,
  ⟨3413125,3703544⟩,
  ⟨3413065,3703489⟩,
  ⟨3413005,3703434⟩,
  ⟨3412945,3703378⟩
]

theorem screenA142000Block09152_09184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09152 screenA142000Boundary09184 screenA142000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9152 screenA142000Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09184_09216 : List CellEndpoint := [
  ⟨3412884,3703323⟩,
  ⟨3412824,3703268⟩,
  ⟨3412764,3703213⟩,
  ⟨3412704,3703158⟩,
  ⟨3412644,3703102⟩,
  ⟨3412583,3703047⟩,
  ⟨3412523,3702992⟩,
  ⟨3412463,3702937⟩,
  ⟨3412403,3702882⟩,
  ⟨3412342,3702826⟩,
  ⟨3412282,3702771⟩,
  ⟨3412222,3702716⟩,
  ⟨3412162,3702661⟩,
  ⟨3412102,3702606⟩,
  ⟨3412042,3702551⟩,
  ⟨3411981,3702495⟩,
  ⟨3411921,3702440⟩,
  ⟨3411861,3702385⟩,
  ⟨3411801,3702330⟩,
  ⟨3411741,3702275⟩,
  ⟨3411681,3702220⟩,
  ⟨3411621,3702165⟩,
  ⟨3411560,3702110⟩,
  ⟨3411500,3702054⟩,
  ⟨3411440,3701999⟩,
  ⟨3411380,3701944⟩,
  ⟨3411320,3701889⟩,
  ⟨3411260,3701834⟩,
  ⟨3411200,3701779⟩,
  ⟨3411140,3701724⟩,
  ⟨3411080,3701669⟩,
  ⟨3411019,3701614⟩
]

theorem screenA142000Block09184_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09184 screenA142000Boundary09216 screenA142000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9184 screenA142000Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08704_08768 : List CellEndpoint := screenA142000Rows08704_08736++screenA142000Rows08736_08768
theorem screenA142000Block08704_08768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08704 screenA142000Boundary08768 screenA142000Rows08704_08768 :=
  screenA142000Block08704_08736.append screenA142000Block08736_08768

def screenA142000Rows08768_08832 : List CellEndpoint := screenA142000Rows08768_08800++screenA142000Rows08800_08832
theorem screenA142000Block08768_08832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08768 screenA142000Boundary08832 screenA142000Rows08768_08832 :=
  screenA142000Block08768_08800.append screenA142000Block08800_08832

def screenA142000Rows08704_08832 : List CellEndpoint := screenA142000Rows08704_08768++screenA142000Rows08768_08832
theorem screenA142000Block08704_08832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08704 screenA142000Boundary08832 screenA142000Rows08704_08832 :=
  screenA142000Block08704_08768.append screenA142000Block08768_08832

def screenA142000Rows08832_08896 : List CellEndpoint := screenA142000Rows08832_08864++screenA142000Rows08864_08896
theorem screenA142000Block08832_08896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08832 screenA142000Boundary08896 screenA142000Rows08832_08896 :=
  screenA142000Block08832_08864.append screenA142000Block08864_08896

def screenA142000Rows08896_08960 : List CellEndpoint := screenA142000Rows08896_08928++screenA142000Rows08928_08960
theorem screenA142000Block08896_08960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08896 screenA142000Boundary08960 screenA142000Rows08896_08960 :=
  screenA142000Block08896_08928.append screenA142000Block08928_08960

def screenA142000Rows08832_08960 : List CellEndpoint := screenA142000Rows08832_08896++screenA142000Rows08896_08960
theorem screenA142000Block08832_08960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08832 screenA142000Boundary08960 screenA142000Rows08832_08960 :=
  screenA142000Block08832_08896.append screenA142000Block08896_08960

def screenA142000Rows08704_08960 : List CellEndpoint := screenA142000Rows08704_08832++screenA142000Rows08832_08960
theorem screenA142000Block08704_08960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08704 screenA142000Boundary08960 screenA142000Rows08704_08960 :=
  screenA142000Block08704_08832.append screenA142000Block08832_08960

def screenA142000Rows08960_09024 : List CellEndpoint := screenA142000Rows08960_08992++screenA142000Rows08992_09024
theorem screenA142000Block08960_09024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08960 screenA142000Boundary09024 screenA142000Rows08960_09024 :=
  screenA142000Block08960_08992.append screenA142000Block08992_09024

def screenA142000Rows09024_09088 : List CellEndpoint := screenA142000Rows09024_09056++screenA142000Rows09056_09088
theorem screenA142000Block09024_09088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09024 screenA142000Boundary09088 screenA142000Rows09024_09088 :=
  screenA142000Block09024_09056.append screenA142000Block09056_09088

def screenA142000Rows08960_09088 : List CellEndpoint := screenA142000Rows08960_09024++screenA142000Rows09024_09088
theorem screenA142000Block08960_09088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08960 screenA142000Boundary09088 screenA142000Rows08960_09088 :=
  screenA142000Block08960_09024.append screenA142000Block09024_09088

def screenA142000Rows09088_09152 : List CellEndpoint := screenA142000Rows09088_09120++screenA142000Rows09120_09152
theorem screenA142000Block09088_09152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09088 screenA142000Boundary09152 screenA142000Rows09088_09152 :=
  screenA142000Block09088_09120.append screenA142000Block09120_09152

def screenA142000Rows09152_09216 : List CellEndpoint := screenA142000Rows09152_09184++screenA142000Rows09184_09216
theorem screenA142000Block09152_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09152 screenA142000Boundary09216 screenA142000Rows09152_09216 :=
  screenA142000Block09152_09184.append screenA142000Block09184_09216

def screenA142000Rows09088_09216 : List CellEndpoint := screenA142000Rows09088_09152++screenA142000Rows09152_09216
theorem screenA142000Block09088_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09088 screenA142000Boundary09216 screenA142000Rows09088_09216 :=
  screenA142000Block09088_09152.append screenA142000Block09152_09216

def screenA142000Rows08960_09216 : List CellEndpoint := screenA142000Rows08960_09088++screenA142000Rows09088_09216
theorem screenA142000Block08960_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08960 screenA142000Boundary09216 screenA142000Rows08960_09216 :=
  screenA142000Block08960_09088.append screenA142000Block09088_09216

def screenA142000Rows08704_09216 : List CellEndpoint := screenA142000Rows08704_08960++screenA142000Rows08960_09216
theorem screenA142000Block08704_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08704 screenA142000Boundary09216 screenA142000Rows08704_09216 :=
  screenA142000Block08704_08960.append screenA142000Block08960_09216

end V8.RealModel.ScreenGrid
