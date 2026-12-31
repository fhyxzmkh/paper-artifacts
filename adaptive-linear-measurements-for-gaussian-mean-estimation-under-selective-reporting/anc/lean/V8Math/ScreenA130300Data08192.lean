import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows08192_08224 : List CellEndpoint := [
  ⟨3451557,3738862⟩,
  ⟨3451490,3738800⟩,
  ⟨3451424,3738739⟩,
  ⟨3451357,3738677⟩,
  ⟨3451290,3738616⟩,
  ⟨3451224,3738555⟩,
  ⟨3451157,3738493⟩,
  ⟨3451090,3738432⟩,
  ⟨3451024,3738371⟩,
  ⟨3450957,3738309⟩,
  ⟨3450891,3738248⟩,
  ⟨3450824,3738187⟩,
  ⟨3450758,3738125⟩,
  ⟨3450691,3738064⟩,
  ⟨3450624,3738003⟩,
  ⟨3450558,3737942⟩,
  ⟨3450491,3737880⟩,
  ⟨3450425,3737819⟩,
  ⟨3450358,3737758⟩,
  ⟨3450292,3737697⟩,
  ⟨3450225,3737635⟩,
  ⟨3450159,3737574⟩,
  ⟨3450092,3737513⟩,
  ⟨3450026,3737452⟩,
  ⟨3449959,3737390⟩,
  ⟨3449893,3737329⟩,
  ⟨3449826,3737268⟩,
  ⟨3449760,3737207⟩,
  ⟨3449693,3737145⟩,
  ⟨3449627,3737084⟩,
  ⟨3449561,3737023⟩,
  ⟨3449494,3736962⟩
]

theorem screenA130300Block08192_08224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary08224 screenA130300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8192 screenA130300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08224_08256 : List CellEndpoint := [
  ⟨3449428,3736901⟩,
  ⟨3449361,3736840⟩,
  ⟨3449295,3736778⟩,
  ⟨3449228,3736717⟩,
  ⟨3449162,3736656⟩,
  ⟨3449096,3736595⟩,
  ⟨3449029,3736534⟩,
  ⟨3448963,3736473⟩,
  ⟨3448896,3736412⟩,
  ⟨3448830,3736350⟩,
  ⟨3448764,3736289⟩,
  ⟨3448697,3736228⟩,
  ⟨3448631,3736167⟩,
  ⟨3448565,3736106⟩,
  ⟨3448498,3736045⟩,
  ⟨3448432,3735984⟩,
  ⟨3448366,3735923⟩,
  ⟨3448299,3735862⟩,
  ⟨3448233,3735801⟩,
  ⟨3448167,3735740⟩,
  ⟨3448100,3735679⟩,
  ⟨3448034,3735618⟩,
  ⟨3447968,3735556⟩,
  ⟨3447902,3735495⟩,
  ⟨3447835,3735434⟩,
  ⟨3447769,3735373⟩,
  ⟨3447703,3735312⟩,
  ⟨3447636,3735251⟩,
  ⟨3447570,3735190⟩,
  ⟨3447504,3735129⟩,
  ⟨3447438,3735068⟩,
  ⟨3447371,3735007⟩
]

theorem screenA130300Block08224_08256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08224 screenA130300Boundary08256 screenA130300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8224 screenA130300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08256_08288 : List CellEndpoint := [
  ⟨3447305,3734946⟩,
  ⟨3447239,3734886⟩,
  ⟨3447173,3734825⟩,
  ⟨3447107,3734764⟩,
  ⟨3447040,3734703⟩,
  ⟨3446974,3734642⟩,
  ⟨3446908,3734581⟩,
  ⟨3446842,3734520⟩,
  ⟨3446776,3734459⟩,
  ⟨3446710,3734398⟩,
  ⟨3446643,3734337⟩,
  ⟨3446577,3734276⟩,
  ⟨3446511,3734215⟩,
  ⟨3446445,3734155⟩,
  ⟨3446379,3734094⟩,
  ⟨3446313,3734033⟩,
  ⟨3446247,3733972⟩,
  ⟨3446180,3733911⟩,
  ⟨3446114,3733850⟩,
  ⟨3446048,3733789⟩,
  ⟨3445982,3733729⟩,
  ⟨3445916,3733668⟩,
  ⟨3445850,3733607⟩,
  ⟨3445784,3733546⟩,
  ⟨3445718,3733485⟩,
  ⟨3445652,3733424⟩,
  ⟨3445586,3733364⟩,
  ⟨3445520,3733303⟩,
  ⟨3445454,3733242⟩,
  ⟨3445388,3733181⟩,
  ⟨3445322,3733120⟩,
  ⟨3445256,3733060⟩
]

theorem screenA130300Block08256_08288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08256 screenA130300Boundary08288 screenA130300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8256 screenA130300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08288_08320 : List CellEndpoint := [
  ⟨3445190,3732999⟩,
  ⟨3445124,3732938⟩,
  ⟨3445058,3732877⟩,
  ⟨3444992,3732817⟩,
  ⟨3444926,3732756⟩,
  ⟨3444860,3732695⟩,
  ⟨3444794,3732635⟩,
  ⟨3444728,3732574⟩,
  ⟨3444662,3732513⟩,
  ⟨3444596,3732452⟩,
  ⟨3444530,3732392⟩,
  ⟨3444464,3732331⟩,
  ⟨3444398,3732270⟩,
  ⟨3444332,3732210⟩,
  ⟨3444266,3732149⟩,
  ⟨3444200,3732088⟩,
  ⟨3444134,3732028⟩,
  ⟨3444068,3731967⟩,
  ⟨3444002,3731906⟩,
  ⟨3443937,3731846⟩,
  ⟨3443871,3731785⟩,
  ⟨3443805,3731724⟩,
  ⟨3443739,3731664⟩,
  ⟨3443673,3731603⟩,
  ⟨3443607,3731543⟩,
  ⟨3443541,3731482⟩,
  ⟨3443476,3731421⟩,
  ⟨3443410,3731361⟩,
  ⟨3443344,3731300⟩,
  ⟨3443278,3731240⟩,
  ⟨3443212,3731179⟩,
  ⟨3443146,3731119⟩
]

theorem screenA130300Block08288_08320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08288 screenA130300Boundary08320 screenA130300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8288 screenA130300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08320_08352 : List CellEndpoint := [
  ⟨3443081,3731058⟩,
  ⟨3443015,3730997⟩,
  ⟨3442949,3730937⟩,
  ⟨3442883,3730876⟩,
  ⟨3442817,3730816⟩,
  ⟨3442752,3730755⟩,
  ⟨3442686,3730695⟩,
  ⟨3442620,3730634⟩,
  ⟨3442554,3730574⟩,
  ⟨3442489,3730513⟩,
  ⟨3442423,3730453⟩,
  ⟨3442357,3730392⟩,
  ⟨3442291,3730332⟩,
  ⟨3442226,3730271⟩,
  ⟨3442160,3730211⟩,
  ⟨3442094,3730150⟩,
  ⟨3442029,3730090⟩,
  ⟨3441963,3730030⟩,
  ⟨3441897,3729969⟩,
  ⟨3441832,3729909⟩,
  ⟨3441766,3729848⟩,
  ⟨3441700,3729788⟩,
  ⟨3441634,3729727⟩,
  ⟨3441569,3729667⟩,
  ⟨3441503,3729607⟩,
  ⟨3441438,3729546⟩,
  ⟨3441372,3729486⟩,
  ⟨3441306,3729425⟩,
  ⟨3441241,3729365⟩,
  ⟨3441175,3729305⟩,
  ⟨3441109,3729244⟩,
  ⟨3441044,3729184⟩
]

theorem screenA130300Block08320_08352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08320 screenA130300Boundary08352 screenA130300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8320 screenA130300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08352_08384 : List CellEndpoint := [
  ⟨3440978,3729124⟩,
  ⟨3440913,3729063⟩,
  ⟨3440847,3729003⟩,
  ⟨3440781,3728943⟩,
  ⟨3440716,3728882⟩,
  ⟨3440650,3728822⟩,
  ⟨3440585,3728762⟩,
  ⟨3440519,3728701⟩,
  ⟨3440454,3728641⟩,
  ⟨3440388,3728581⟩,
  ⟨3440322,3728520⟩,
  ⟨3440257,3728460⟩,
  ⟨3440191,3728400⟩,
  ⟨3440126,3728340⟩,
  ⟨3440060,3728279⟩,
  ⟨3439995,3728219⟩,
  ⟨3439929,3728159⟩,
  ⟨3439864,3728099⟩,
  ⟨3439798,3728038⟩,
  ⟨3439733,3727978⟩,
  ⟨3439667,3727918⟩,
  ⟨3439602,3727858⟩,
  ⟨3439537,3727797⟩,
  ⟨3439471,3727737⟩,
  ⟨3439406,3727677⟩,
  ⟨3439340,3727617⟩,
  ⟨3439275,3727557⟩,
  ⟨3439209,3727497⟩,
  ⟨3439144,3727436⟩,
  ⟨3439078,3727376⟩,
  ⟨3439013,3727316⟩,
  ⟨3438948,3727256⟩
]

theorem screenA130300Block08352_08384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08352 screenA130300Boundary08384 screenA130300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8352 screenA130300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08384_08416 : List CellEndpoint := [
  ⟨3438882,3727196⟩,
  ⟨3438817,3727136⟩,
  ⟨3438751,3727075⟩,
  ⟨3438686,3727015⟩,
  ⟨3438621,3726955⟩,
  ⟨3438555,3726895⟩,
  ⟨3438490,3726835⟩,
  ⟨3438425,3726775⟩,
  ⟨3438359,3726715⟩,
  ⟨3438294,3726655⟩,
  ⟨3438229,3726595⟩,
  ⟨3438163,3726535⟩,
  ⟨3438098,3726474⟩,
  ⟨3438033,3726414⟩,
  ⟨3437967,3726354⟩,
  ⟨3437902,3726294⟩,
  ⟨3437837,3726234⟩,
  ⟨3437771,3726174⟩,
  ⟨3437706,3726114⟩,
  ⟨3437641,3726054⟩,
  ⟨3437576,3725994⟩,
  ⟨3437510,3725934⟩,
  ⟨3437445,3725874⟩,
  ⟨3437380,3725814⟩,
  ⟨3437314,3725754⟩,
  ⟨3437249,3725694⟩,
  ⟨3437184,3725634⟩,
  ⟨3437119,3725574⟩,
  ⟨3437054,3725514⟩,
  ⟨3436988,3725454⟩,
  ⟨3436923,3725394⟩,
  ⟨3436858,3725334⟩
]

theorem screenA130300Block08384_08416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08384 screenA130300Boundary08416 screenA130300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8384 screenA130300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08416_08448 : List CellEndpoint := [
  ⟨3436793,3725274⟩,
  ⟨3436728,3725214⟩,
  ⟨3436662,3725154⟩,
  ⟨3436597,3725095⟩,
  ⟨3436532,3725035⟩,
  ⟨3436467,3724975⟩,
  ⟨3436402,3724915⟩,
  ⟨3436337,3724855⟩,
  ⟨3436271,3724795⟩,
  ⟨3436206,3724735⟩,
  ⟨3436141,3724675⟩,
  ⟨3436076,3724615⟩,
  ⟨3436011,3724555⟩,
  ⟨3435946,3724496⟩,
  ⟨3435881,3724436⟩,
  ⟨3435816,3724376⟩,
  ⟨3435750,3724316⟩,
  ⟨3435685,3724256⟩,
  ⟨3435620,3724196⟩,
  ⟨3435555,3724136⟩,
  ⟨3435490,3724077⟩,
  ⟨3435425,3724017⟩,
  ⟨3435360,3723957⟩,
  ⟨3435295,3723897⟩,
  ⟨3435230,3723837⟩,
  ⟨3435165,3723778⟩,
  ⟨3435100,3723718⟩,
  ⟨3435035,3723658⟩,
  ⟨3434970,3723598⟩,
  ⟨3434905,3723539⟩,
  ⟨3434840,3723479⟩,
  ⟨3434775,3723419⟩
]

theorem screenA130300Block08416_08448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08416 screenA130300Boundary08448 screenA130300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8416 screenA130300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08448_08480 : List CellEndpoint := [
  ⟨3434710,3723359⟩,
  ⟨3434645,3723300⟩,
  ⟨3434580,3723240⟩,
  ⟨3434515,3723180⟩,
  ⟨3434450,3723120⟩,
  ⟨3434385,3723061⟩,
  ⟨3434320,3723001⟩,
  ⟨3434255,3722941⟩,
  ⟨3434190,3722882⟩,
  ⟨3434125,3722822⟩,
  ⟨3434060,3722762⟩,
  ⟨3433995,3722702⟩,
  ⟨3433930,3722643⟩,
  ⟨3433865,3722583⟩,
  ⟨3433800,3722523⟩,
  ⟨3433736,3722464⟩,
  ⟨3433671,3722404⟩,
  ⟨3433606,3722345⟩,
  ⟨3433541,3722285⟩,
  ⟨3433476,3722225⟩,
  ⟨3433411,3722166⟩,
  ⟨3433346,3722106⟩,
  ⟨3433281,3722046⟩,
  ⟨3433217,3721987⟩,
  ⟨3433152,3721927⟩,
  ⟨3433087,3721868⟩,
  ⟨3433022,3721808⟩,
  ⟨3432957,3721748⟩,
  ⟨3432892,3721689⟩,
  ⟨3432828,3721629⟩,
  ⟨3432763,3721570⟩,
  ⟨3432698,3721510⟩
]

theorem screenA130300Block08448_08480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08448 screenA130300Boundary08480 screenA130300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8448 screenA130300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08480_08512 : List CellEndpoint := [
  ⟨3432633,3721451⟩,
  ⟨3432568,3721391⟩,
  ⟨3432504,3721332⟩,
  ⟨3432439,3721272⟩,
  ⟨3432374,3721213⟩,
  ⟨3432309,3721153⟩,
  ⟨3432244,3721093⟩,
  ⟨3432180,3721034⟩,
  ⟨3432115,3720974⟩,
  ⟨3432050,3720915⟩,
  ⟨3431985,3720856⟩,
  ⟨3431921,3720796⟩,
  ⟨3431856,3720737⟩,
  ⟨3431791,3720677⟩,
  ⟨3431727,3720618⟩,
  ⟨3431662,3720558⟩,
  ⟨3431597,3720499⟩,
  ⟨3431532,3720439⟩,
  ⟨3431468,3720380⟩,
  ⟨3431403,3720320⟩,
  ⟨3431338,3720261⟩,
  ⟨3431274,3720202⟩,
  ⟨3431209,3720142⟩,
  ⟨3431144,3720083⟩,
  ⟨3431080,3720023⟩,
  ⟨3431015,3719964⟩,
  ⟨3430950,3719905⟩,
  ⟨3430886,3719845⟩,
  ⟨3430821,3719786⟩,
  ⟨3430757,3719726⟩,
  ⟨3430692,3719667⟩,
  ⟨3430627,3719608⟩
]

theorem screenA130300Block08480_08512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08480 screenA130300Boundary08512 screenA130300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8480 screenA130300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08512_08544 : List CellEndpoint := [
  ⟨3430563,3719548⟩,
  ⟨3430498,3719489⟩,
  ⟨3430434,3719430⟩,
  ⟨3430369,3719370⟩,
  ⟨3430304,3719311⟩,
  ⟨3430240,3719252⟩,
  ⟨3430175,3719192⟩,
  ⟨3430111,3719133⟩,
  ⟨3430046,3719074⟩,
  ⟨3429982,3719014⟩,
  ⟨3429917,3718955⟩,
  ⟨3429853,3718896⟩,
  ⟨3429788,3718837⟩,
  ⟨3429723,3718777⟩,
  ⟨3429659,3718718⟩,
  ⟨3429594,3718659⟩,
  ⟨3429530,3718600⟩,
  ⟨3429465,3718540⟩,
  ⟨3429401,3718481⟩,
  ⟨3429336,3718422⟩,
  ⟨3429272,3718363⟩,
  ⟨3429207,3718303⟩,
  ⟨3429143,3718244⟩,
  ⟨3429079,3718185⟩,
  ⟨3429014,3718126⟩,
  ⟨3428950,3718067⟩,
  ⟨3428885,3718007⟩,
  ⟨3428821,3717948⟩,
  ⟨3428756,3717889⟩,
  ⟨3428692,3717830⟩,
  ⟨3428627,3717771⟩,
  ⟨3428563,3717711⟩
]

theorem screenA130300Block08512_08544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08512 screenA130300Boundary08544 screenA130300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8512 screenA130300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08544_08576 : List CellEndpoint := [
  ⟨3428499,3717652⟩,
  ⟨3428434,3717593⟩,
  ⟨3428370,3717534⟩,
  ⟨3428305,3717475⟩,
  ⟨3428241,3717416⟩,
  ⟨3428177,3717357⟩,
  ⟨3428112,3717297⟩,
  ⟨3428048,3717238⟩,
  ⟨3427984,3717179⟩,
  ⟨3427919,3717120⟩,
  ⟨3427855,3717061⟩,
  ⟨3427791,3717002⟩,
  ⟨3427726,3716943⟩,
  ⟨3427662,3716884⟩,
  ⟨3427598,3716825⟩,
  ⟨3427533,3716766⟩,
  ⟨3427469,3716707⟩,
  ⟨3427405,3716648⟩,
  ⟨3427340,3716589⟩,
  ⟨3427276,3716529⟩,
  ⟨3427212,3716470⟩,
  ⟨3427148,3716411⟩,
  ⟨3427083,3716352⟩,
  ⟨3427019,3716293⟩,
  ⟨3426955,3716234⟩,
  ⟨3426890,3716175⟩,
  ⟨3426826,3716116⟩,
  ⟨3426762,3716057⟩,
  ⟨3426698,3715998⟩,
  ⟨3426634,3715939⟩,
  ⟨3426569,3715880⟩,
  ⟨3426505,3715821⟩
]

theorem screenA130300Block08544_08576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08544 screenA130300Boundary08576 screenA130300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8544 screenA130300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08576_08608 : List CellEndpoint := [
  ⟨3426441,3715762⟩,
  ⟨3426377,3715704⟩,
  ⟨3426312,3715645⟩,
  ⟨3426248,3715586⟩,
  ⟨3426184,3715527⟩,
  ⟨3426120,3715468⟩,
  ⟨3426056,3715409⟩,
  ⟨3425992,3715350⟩,
  ⟨3425927,3715291⟩,
  ⟨3425863,3715232⟩,
  ⟨3425799,3715173⟩,
  ⟨3425735,3715114⟩,
  ⟨3425671,3715055⟩,
  ⟨3425607,3714997⟩,
  ⟨3425543,3714938⟩,
  ⟨3425479,3714879⟩,
  ⟨3425414,3714820⟩,
  ⟨3425350,3714761⟩,
  ⟨3425286,3714702⟩,
  ⟨3425222,3714643⟩,
  ⟨3425158,3714584⟩,
  ⟨3425094,3714526⟩,
  ⟨3425030,3714467⟩,
  ⟨3424966,3714408⟩,
  ⟨3424902,3714349⟩,
  ⟨3424838,3714290⟩,
  ⟨3424774,3714232⟩,
  ⟨3424710,3714173⟩,
  ⟨3424646,3714114⟩,
  ⟨3424581,3714055⟩,
  ⟨3424517,3713996⟩,
  ⟨3424453,3713938⟩
]

theorem screenA130300Block08576_08608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08576 screenA130300Boundary08608 screenA130300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8576 screenA130300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08608_08640 : List CellEndpoint := [
  ⟨3424389,3713879⟩,
  ⟨3424325,3713820⟩,
  ⟨3424261,3713761⟩,
  ⟨3424197,3713703⟩,
  ⟨3424133,3713644⟩,
  ⟨3424069,3713585⟩,
  ⟨3424005,3713526⟩,
  ⟨3423941,3713468⟩,
  ⟨3423877,3713409⟩,
  ⟨3423813,3713350⟩,
  ⟨3423750,3713291⟩,
  ⟨3423686,3713233⟩,
  ⟨3423622,3713174⟩,
  ⟨3423558,3713115⟩,
  ⟨3423494,3713057⟩,
  ⟨3423430,3712998⟩,
  ⟨3423366,3712939⟩,
  ⟨3423302,3712881⟩,
  ⟨3423238,3712822⟩,
  ⟨3423174,3712763⟩,
  ⟨3423110,3712705⟩,
  ⟨3423046,3712646⟩,
  ⟨3422982,3712587⟩,
  ⟨3422919,3712529⟩,
  ⟨3422855,3712470⟩,
  ⟨3422791,3712412⟩,
  ⟨3422727,3712353⟩,
  ⟨3422663,3712294⟩,
  ⟨3422599,3712236⟩,
  ⟨3422535,3712177⟩,
  ⟨3422471,3712119⟩,
  ⟨3422408,3712060⟩
]

theorem screenA130300Block08608_08640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08608 screenA130300Boundary08640 screenA130300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8608 screenA130300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08640_08672 : List CellEndpoint := [
  ⟨3422344,3712001⟩,
  ⟨3422280,3711943⟩,
  ⟨3422216,3711884⟩,
  ⟨3422152,3711826⟩,
  ⟨3422089,3711767⟩,
  ⟨3422025,3711709⟩,
  ⟨3421961,3711650⟩,
  ⟨3421897,3711591⟩,
  ⟨3421833,3711533⟩,
  ⟨3421770,3711474⟩,
  ⟨3421706,3711416⟩,
  ⟨3421642,3711357⟩,
  ⟨3421578,3711299⟩,
  ⟨3421515,3711240⟩,
  ⟨3421451,3711182⟩,
  ⟨3421387,3711123⟩,
  ⟨3421323,3711065⟩,
  ⟨3421260,3711006⟩,
  ⟨3421196,3710948⟩,
  ⟨3421132,3710890⟩,
  ⟨3421068,3710831⟩,
  ⟨3421005,3710773⟩,
  ⟨3420941,3710714⟩,
  ⟨3420877,3710656⟩,
  ⟨3420814,3710597⟩,
  ⟨3420750,3710539⟩,
  ⟨3420686,3710480⟩,
  ⟨3420623,3710422⟩,
  ⟨3420559,3710364⟩,
  ⟨3420495,3710305⟩,
  ⟨3420432,3710247⟩,
  ⟨3420368,3710188⟩
]

theorem screenA130300Block08640_08672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08640 screenA130300Boundary08672 screenA130300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8640 screenA130300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08672_08704 : List CellEndpoint := [
  ⟨3420304,3710130⟩,
  ⟨3420241,3710072⟩,
  ⟨3420177,3710013⟩,
  ⟨3420113,3709955⟩,
  ⟨3420050,3709896⟩,
  ⟨3419986,3709838⟩,
  ⟨3419923,3709780⟩,
  ⟨3419859,3709721⟩,
  ⟨3419795,3709663⟩,
  ⟨3419732,3709605⟩,
  ⟨3419668,3709546⟩,
  ⟨3419605,3709488⟩,
  ⟨3419541,3709430⟩,
  ⟨3419478,3709371⟩,
  ⟨3419414,3709313⟩,
  ⟨3419350,3709255⟩,
  ⟨3419287,3709197⟩,
  ⟨3419223,3709138⟩,
  ⟨3419160,3709080⟩,
  ⟨3419096,3709022⟩,
  ⟨3419033,3708963⟩,
  ⟨3418969,3708905⟩,
  ⟨3418906,3708847⟩,
  ⟨3418842,3708789⟩,
  ⟨3418779,3708730⟩,
  ⟨3418715,3708672⟩,
  ⟨3418652,3708614⟩,
  ⟨3418588,3708556⟩,
  ⟨3418525,3708497⟩,
  ⟨3418461,3708439⟩,
  ⟨3418398,3708381⟩,
  ⟨3418335,3708323⟩
]

theorem screenA130300Block08672_08704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08672 screenA130300Boundary08704 screenA130300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8672 screenA130300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08192_08256 : List CellEndpoint := screenA130300Rows08192_08224++screenA130300Rows08224_08256
theorem screenA130300Block08192_08256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary08256 screenA130300Rows08192_08256 :=
  screenA130300Block08192_08224.append screenA130300Block08224_08256

def screenA130300Rows08256_08320 : List CellEndpoint := screenA130300Rows08256_08288++screenA130300Rows08288_08320
theorem screenA130300Block08256_08320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08256 screenA130300Boundary08320 screenA130300Rows08256_08320 :=
  screenA130300Block08256_08288.append screenA130300Block08288_08320

def screenA130300Rows08192_08320 : List CellEndpoint := screenA130300Rows08192_08256++screenA130300Rows08256_08320
theorem screenA130300Block08192_08320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary08320 screenA130300Rows08192_08320 :=
  screenA130300Block08192_08256.append screenA130300Block08256_08320

def screenA130300Rows08320_08384 : List CellEndpoint := screenA130300Rows08320_08352++screenA130300Rows08352_08384
theorem screenA130300Block08320_08384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08320 screenA130300Boundary08384 screenA130300Rows08320_08384 :=
  screenA130300Block08320_08352.append screenA130300Block08352_08384

def screenA130300Rows08384_08448 : List CellEndpoint := screenA130300Rows08384_08416++screenA130300Rows08416_08448
theorem screenA130300Block08384_08448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08384 screenA130300Boundary08448 screenA130300Rows08384_08448 :=
  screenA130300Block08384_08416.append screenA130300Block08416_08448

def screenA130300Rows08320_08448 : List CellEndpoint := screenA130300Rows08320_08384++screenA130300Rows08384_08448
theorem screenA130300Block08320_08448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08320 screenA130300Boundary08448 screenA130300Rows08320_08448 :=
  screenA130300Block08320_08384.append screenA130300Block08384_08448

def screenA130300Rows08192_08448 : List CellEndpoint := screenA130300Rows08192_08320++screenA130300Rows08320_08448
theorem screenA130300Block08192_08448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary08448 screenA130300Rows08192_08448 :=
  screenA130300Block08192_08320.append screenA130300Block08320_08448

def screenA130300Rows08448_08512 : List CellEndpoint := screenA130300Rows08448_08480++screenA130300Rows08480_08512
theorem screenA130300Block08448_08512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08448 screenA130300Boundary08512 screenA130300Rows08448_08512 :=
  screenA130300Block08448_08480.append screenA130300Block08480_08512

def screenA130300Rows08512_08576 : List CellEndpoint := screenA130300Rows08512_08544++screenA130300Rows08544_08576
theorem screenA130300Block08512_08576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08512 screenA130300Boundary08576 screenA130300Rows08512_08576 :=
  screenA130300Block08512_08544.append screenA130300Block08544_08576

def screenA130300Rows08448_08576 : List CellEndpoint := screenA130300Rows08448_08512++screenA130300Rows08512_08576
theorem screenA130300Block08448_08576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08448 screenA130300Boundary08576 screenA130300Rows08448_08576 :=
  screenA130300Block08448_08512.append screenA130300Block08512_08576

def screenA130300Rows08576_08640 : List CellEndpoint := screenA130300Rows08576_08608++screenA130300Rows08608_08640
theorem screenA130300Block08576_08640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08576 screenA130300Boundary08640 screenA130300Rows08576_08640 :=
  screenA130300Block08576_08608.append screenA130300Block08608_08640

def screenA130300Rows08640_08704 : List CellEndpoint := screenA130300Rows08640_08672++screenA130300Rows08672_08704
theorem screenA130300Block08640_08704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08640 screenA130300Boundary08704 screenA130300Rows08640_08704 :=
  screenA130300Block08640_08672.append screenA130300Block08672_08704

def screenA130300Rows08576_08704 : List CellEndpoint := screenA130300Rows08576_08640++screenA130300Rows08640_08704
theorem screenA130300Block08576_08704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08576 screenA130300Boundary08704 screenA130300Rows08576_08704 :=
  screenA130300Block08576_08640.append screenA130300Block08640_08704

def screenA130300Rows08448_08704 : List CellEndpoint := screenA130300Rows08448_08576++screenA130300Rows08576_08704
theorem screenA130300Block08448_08704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08448 screenA130300Boundary08704 screenA130300Rows08448_08704 :=
  screenA130300Block08448_08576.append screenA130300Block08576_08704

def screenA130300Rows08192_08704 : List CellEndpoint := screenA130300Rows08192_08448++screenA130300Rows08448_08704
theorem screenA130300Block08192_08704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary08704 screenA130300Rows08192_08704 :=
  screenA130300Block08192_08448.append screenA130300Block08448_08704

end V8.RealModel.ScreenGrid
