import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows10240_10272 : List CellEndpoint := [
  ⟨3297404,3597202⟩,
  ⟨3297348,3597151⟩,
  ⟨3297292,3597100⟩,
  ⟨3297236,3597049⟩,
  ⟨3297180,3596998⟩,
  ⟨3297124,3596948⟩,
  ⟨3297068,3596897⟩,
  ⟨3297012,3596846⟩,
  ⟨3296956,3596795⟩,
  ⟨3296899,3596744⟩,
  ⟨3296843,3596694⟩,
  ⟨3296787,3596643⟩,
  ⟨3296731,3596592⟩,
  ⟨3296675,3596541⟩,
  ⟨3296619,3596491⟩,
  ⟨3296563,3596440⟩,
  ⟨3296507,3596389⟩,
  ⟨3296451,3596338⟩,
  ⟨3296395,3596288⟩,
  ⟨3296339,3596237⟩,
  ⟨3296283,3596186⟩,
  ⟨3296227,3596135⟩,
  ⟨3296171,3596085⟩,
  ⟨3296115,3596034⟩,
  ⟨3296059,3595983⟩,
  ⟨3296003,3595933⟩,
  ⟨3295947,3595882⟩,
  ⟨3295891,3595831⟩,
  ⟨3295835,3595780⟩,
  ⟨3295779,3595730⟩,
  ⟨3295723,3595679⟩,
  ⟨3295667,3595628⟩
]

theorem screenA118500Block10240_10272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary10272 screenA118500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10240 screenA118500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10272_10304 : List CellEndpoint := [
  ⟨3295611,3595578⟩,
  ⟨3295555,3595527⟩,
  ⟨3295499,3595476⟩,
  ⟨3295443,3595426⟩,
  ⟨3295387,3595375⟩,
  ⟨3295331,3595324⟩,
  ⟨3295275,3595274⟩,
  ⟨3295219,3595223⟩,
  ⟨3295163,3595172⟩,
  ⟨3295108,3595122⟩,
  ⟨3295052,3595071⟩,
  ⟨3294996,3595020⟩,
  ⟨3294940,3594970⟩,
  ⟨3294884,3594919⟩,
  ⟨3294828,3594869⟩,
  ⟨3294772,3594818⟩,
  ⟨3294716,3594767⟩,
  ⟨3294660,3594717⟩,
  ⟨3294604,3594666⟩,
  ⟨3294549,3594615⟩,
  ⟨3294493,3594565⟩,
  ⟨3294437,3594514⟩,
  ⟨3294381,3594464⟩,
  ⟨3294325,3594413⟩,
  ⟨3294269,3594363⟩,
  ⟨3294213,3594312⟩,
  ⟨3294157,3594261⟩,
  ⟨3294102,3594211⟩,
  ⟨3294046,3594160⟩,
  ⟨3293990,3594110⟩,
  ⟨3293934,3594059⟩,
  ⟨3293878,3594009⟩
]

theorem screenA118500Block10272_10304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10272 screenA118500Boundary10304 screenA118500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10272 screenA118500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10304_10336 : List CellEndpoint := [
  ⟨3293822,3593958⟩,
  ⟨3293767,3593907⟩,
  ⟨3293711,3593857⟩,
  ⟨3293655,3593806⟩,
  ⟨3293599,3593756⟩,
  ⟨3293543,3593705⟩,
  ⟨3293488,3593655⟩,
  ⟨3293432,3593604⟩,
  ⟨3293376,3593554⟩,
  ⟨3293320,3593503⟩,
  ⟨3293264,3593453⟩,
  ⟨3293209,3593402⟩,
  ⟨3293153,3593352⟩,
  ⟨3293097,3593301⟩,
  ⟨3293041,3593251⟩,
  ⟨3292985,3593200⟩,
  ⟨3292930,3593150⟩,
  ⟨3292874,3593099⟩,
  ⟨3292818,3593049⟩,
  ⟨3292762,3592998⟩,
  ⟨3292707,3592948⟩,
  ⟨3292651,3592897⟩,
  ⟨3292595,3592847⟩,
  ⟨3292539,3592797⟩,
  ⟨3292484,3592746⟩,
  ⟨3292428,3592696⟩,
  ⟨3292372,3592645⟩,
  ⟨3292317,3592595⟩,
  ⟨3292261,3592544⟩,
  ⟨3292205,3592494⟩,
  ⟨3292149,3592444⟩,
  ⟨3292094,3592393⟩
]

theorem screenA118500Block10304_10336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10304 screenA118500Boundary10336 screenA118500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10304 screenA118500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10336_10368 : List CellEndpoint := [
  ⟨3292038,3592343⟩,
  ⟨3291982,3592292⟩,
  ⟨3291927,3592242⟩,
  ⟨3291871,3592192⟩,
  ⟨3291815,3592141⟩,
  ⟨3291760,3592091⟩,
  ⟨3291704,3592040⟩,
  ⟨3291648,3591990⟩,
  ⟨3291593,3591940⟩,
  ⟨3291537,3591889⟩,
  ⟨3291481,3591839⟩,
  ⟨3291426,3591788⟩,
  ⟨3291370,3591738⟩,
  ⟨3291314,3591688⟩,
  ⟨3291259,3591637⟩,
  ⟨3291203,3591587⟩,
  ⟨3291147,3591537⟩,
  ⟨3291092,3591486⟩,
  ⟨3291036,3591436⟩,
  ⟨3290981,3591386⟩,
  ⟨3290925,3591335⟩,
  ⟨3290869,3591285⟩,
  ⟨3290814,3591235⟩,
  ⟨3290758,3591184⟩,
  ⟨3290703,3591134⟩,
  ⟨3290647,3591084⟩,
  ⟨3290591,3591034⟩,
  ⟨3290536,3590983⟩,
  ⟨3290480,3590933⟩,
  ⟨3290425,3590883⟩,
  ⟨3290369,3590832⟩,
  ⟨3290313,3590782⟩
]

theorem screenA118500Block10336_10368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10336 screenA118500Boundary10368 screenA118500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10336 screenA118500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10368_10400 : List CellEndpoint := [
  ⟨3290258,3590732⟩,
  ⟨3290202,3590682⟩,
  ⟨3290147,3590631⟩,
  ⟨3290091,3590581⟩,
  ⟨3290036,3590531⟩,
  ⟨3289980,3590481⟩,
  ⟨3289924,3590430⟩,
  ⟨3289869,3590380⟩,
  ⟨3289813,3590330⟩,
  ⟨3289758,3590280⟩,
  ⟨3289702,3590229⟩,
  ⟨3289647,3590179⟩,
  ⟨3289591,3590129⟩,
  ⟨3289536,3590079⟩,
  ⟨3289480,3590028⟩,
  ⟨3289425,3589978⟩,
  ⟨3289369,3589928⟩,
  ⟨3289314,3589878⟩,
  ⟨3289258,3589828⟩,
  ⟨3289203,3589777⟩,
  ⟨3289147,3589727⟩,
  ⟨3289092,3589677⟩,
  ⟨3289036,3589627⟩,
  ⟨3288981,3589577⟩,
  ⟨3288925,3589526⟩,
  ⟨3288870,3589476⟩,
  ⟨3288814,3589426⟩,
  ⟨3288759,3589376⟩,
  ⟨3288704,3589326⟩,
  ⟨3288648,3589276⟩,
  ⟨3288593,3589226⟩,
  ⟨3288537,3589175⟩
]

theorem screenA118500Block10368_10400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10368 screenA118500Boundary10400 screenA118500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10368 screenA118500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10400_10432 : List CellEndpoint := [
  ⟨3288482,3589125⟩,
  ⟨3288426,3589075⟩,
  ⟨3288371,3589025⟩,
  ⟨3288316,3588975⟩,
  ⟨3288260,3588925⟩,
  ⟨3288205,3588875⟩,
  ⟨3288149,3588824⟩,
  ⟨3288094,3588774⟩,
  ⟨3288039,3588724⟩,
  ⟨3287983,3588674⟩,
  ⟨3287928,3588624⟩,
  ⟨3287872,3588574⟩,
  ⟨3287817,3588524⟩,
  ⟨3287762,3588474⟩,
  ⟨3287706,3588424⟩,
  ⟨3287651,3588374⟩,
  ⟨3287596,3588324⟩,
  ⟨3287540,3588273⟩,
  ⟨3287485,3588223⟩,
  ⟨3287429,3588173⟩,
  ⟨3287374,3588123⟩,
  ⟨3287319,3588073⟩,
  ⟨3287263,3588023⟩,
  ⟨3287208,3587973⟩,
  ⟨3287153,3587923⟩,
  ⟨3287097,3587873⟩,
  ⟨3287042,3587823⟩,
  ⟨3286987,3587773⟩,
  ⟨3286931,3587723⟩,
  ⟨3286876,3587673⟩,
  ⟨3286821,3587623⟩,
  ⟨3286765,3587573⟩
]

theorem screenA118500Block10400_10432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10400 screenA118500Boundary10432 screenA118500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10400 screenA118500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10432_10464 : List CellEndpoint := [
  ⟨3286710,3587523⟩,
  ⟨3286655,3587473⟩,
  ⟨3286600,3587423⟩,
  ⟨3286544,3587373⟩,
  ⟨3286489,3587323⟩,
  ⟨3286434,3587273⟩,
  ⟨3286378,3587223⟩,
  ⟨3286323,3587173⟩,
  ⟨3286268,3587123⟩,
  ⟨3286213,3587073⟩,
  ⟨3286157,3587023⟩,
  ⟨3286102,3586973⟩,
  ⟨3286047,3586923⟩,
  ⟨3285992,3586873⟩,
  ⟨3285936,3586823⟩,
  ⟨3285881,3586773⟩,
  ⟨3285826,3586723⟩,
  ⟨3285771,3586673⟩,
  ⟨3285715,3586624⟩,
  ⟨3285660,3586574⟩,
  ⟨3285605,3586524⟩,
  ⟨3285550,3586474⟩,
  ⟨3285495,3586424⟩,
  ⟨3285439,3586374⟩,
  ⟨3285384,3586324⟩,
  ⟨3285329,3586274⟩,
  ⟨3285274,3586224⟩,
  ⟨3285219,3586174⟩,
  ⟨3285163,3586124⟩,
  ⟨3285108,3586075⟩,
  ⟨3285053,3586025⟩,
  ⟨3284998,3585975⟩
]

theorem screenA118500Block10432_10464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10432 screenA118500Boundary10464 screenA118500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10432 screenA118500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10464_10496 : List CellEndpoint := [
  ⟨3284943,3585925⟩,
  ⟨3284888,3585875⟩,
  ⟨3284832,3585825⟩,
  ⟨3284777,3585775⟩,
  ⟨3284722,3585725⟩,
  ⟨3284667,3585676⟩,
  ⟨3284612,3585626⟩,
  ⟨3284557,3585576⟩,
  ⟨3284501,3585526⟩,
  ⟨3284446,3585476⟩,
  ⟨3284391,3585426⟩,
  ⟨3284336,3585377⟩,
  ⟨3284281,3585327⟩,
  ⟨3284226,3585277⟩,
  ⟨3284171,3585227⟩,
  ⟨3284116,3585177⟩,
  ⟨3284060,3585128⟩,
  ⟨3284005,3585078⟩,
  ⟨3283950,3585028⟩,
  ⟨3283895,3584978⟩,
  ⟨3283840,3584928⟩,
  ⟨3283785,3584879⟩,
  ⟨3283730,3584829⟩,
  ⟨3283675,3584779⟩,
  ⟨3283620,3584729⟩,
  ⟨3283565,3584679⟩,
  ⟨3283510,3584630⟩,
  ⟨3283455,3584580⟩,
  ⟨3283400,3584530⟩,
  ⟨3283344,3584480⟩,
  ⟨3283289,3584431⟩,
  ⟨3283234,3584381⟩
]

theorem screenA118500Block10464_10496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10464 screenA118500Boundary10496 screenA118500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10464 screenA118500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10496_10528 : List CellEndpoint := [
  ⟨3283179,3584331⟩,
  ⟨3283124,3584281⟩,
  ⟨3283069,3584232⟩,
  ⟨3283014,3584182⟩,
  ⟨3282959,3584132⟩,
  ⟨3282904,3584083⟩,
  ⟨3282849,3584033⟩,
  ⟨3282794,3583983⟩,
  ⟨3282739,3583933⟩,
  ⟨3282684,3583884⟩,
  ⟨3282629,3583834⟩,
  ⟨3282574,3583784⟩,
  ⟨3282519,3583735⟩,
  ⟨3282464,3583685⟩,
  ⟨3282409,3583635⟩,
  ⟨3282354,3583586⟩,
  ⟨3282299,3583536⟩,
  ⟨3282244,3583486⟩,
  ⟨3282189,3583437⟩,
  ⟨3282134,3583387⟩,
  ⟨3282079,3583337⟩,
  ⟨3282024,3583288⟩,
  ⟨3281970,3583238⟩,
  ⟨3281915,3583188⟩,
  ⟨3281860,3583139⟩,
  ⟨3281805,3583089⟩,
  ⟨3281750,3583039⟩,
  ⟨3281695,3582990⟩,
  ⟨3281640,3582940⟩,
  ⟨3281585,3582891⟩,
  ⟨3281530,3582841⟩,
  ⟨3281475,3582791⟩
]

theorem screenA118500Block10496_10528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10496 screenA118500Boundary10528 screenA118500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10496 screenA118500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10528_10560 : List CellEndpoint := [
  ⟨3281420,3582742⟩,
  ⟨3281365,3582692⟩,
  ⟨3281310,3582642⟩,
  ⟨3281255,3582593⟩,
  ⟨3281201,3582543⟩,
  ⟨3281146,3582494⟩,
  ⟨3281091,3582444⟩,
  ⟨3281036,3582395⟩,
  ⟨3280981,3582345⟩,
  ⟨3280926,3582295⟩,
  ⟨3280871,3582246⟩,
  ⟨3280816,3582196⟩,
  ⟨3280762,3582147⟩,
  ⟨3280707,3582097⟩,
  ⟨3280652,3582048⟩,
  ⟨3280597,3581998⟩,
  ⟨3280542,3581948⟩,
  ⟨3280487,3581899⟩,
  ⟨3280432,3581849⟩,
  ⟨3280378,3581800⟩,
  ⟨3280323,3581750⟩,
  ⟨3280268,3581701⟩,
  ⟨3280213,3581651⟩,
  ⟨3280158,3581602⟩,
  ⟨3280103,3581552⟩,
  ⟨3280049,3581503⟩,
  ⟨3279994,3581453⟩,
  ⟨3279939,3581404⟩,
  ⟨3279884,3581354⟩,
  ⟨3279829,3581305⟩,
  ⟨3279775,3581255⟩,
  ⟨3279720,3581206⟩
]

theorem screenA118500Block10528_10560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10528 screenA118500Boundary10560 screenA118500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10528 screenA118500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10560_10592 : List CellEndpoint := [
  ⟨3279665,3581156⟩,
  ⟨3279610,3581107⟩,
  ⟨3279555,3581057⟩,
  ⟨3279501,3581008⟩,
  ⟨3279446,3580958⟩,
  ⟨3279391,3580909⟩,
  ⟨3279336,3580860⟩,
  ⟨3279282,3580810⟩,
  ⟨3279227,3580761⟩,
  ⟨3279172,3580711⟩,
  ⟨3279117,3580662⟩,
  ⟨3279063,3580612⟩,
  ⟨3279008,3580563⟩,
  ⟨3278953,3580514⟩,
  ⟨3278898,3580464⟩,
  ⟨3278844,3580415⟩,
  ⟨3278789,3580365⟩,
  ⟨3278734,3580316⟩,
  ⟨3278680,3580266⟩,
  ⟨3278625,3580217⟩,
  ⟨3278570,3580168⟩,
  ⟨3278515,3580118⟩,
  ⟨3278461,3580069⟩,
  ⟨3278406,3580019⟩,
  ⟨3278351,3579970⟩,
  ⟨3278297,3579921⟩,
  ⟨3278242,3579871⟩,
  ⟨3278187,3579822⟩,
  ⟨3278133,3579773⟩,
  ⟨3278078,3579723⟩,
  ⟨3278023,3579674⟩,
  ⟨3277969,3579625⟩
]

theorem screenA118500Block10560_10592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10560 screenA118500Boundary10592 screenA118500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10560 screenA118500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10592_10624 : List CellEndpoint := [
  ⟨3277914,3579575⟩,
  ⟨3277859,3579526⟩,
  ⟨3277805,3579477⟩,
  ⟨3277750,3579427⟩,
  ⟨3277695,3579378⟩,
  ⟨3277641,3579329⟩,
  ⟨3277586,3579279⟩,
  ⟨3277532,3579230⟩,
  ⟨3277477,3579181⟩,
  ⟨3277422,3579131⟩,
  ⟨3277368,3579082⟩,
  ⟨3277313,3579033⟩,
  ⟨3277259,3578983⟩,
  ⟨3277204,3578934⟩,
  ⟨3277149,3578885⟩,
  ⟨3277095,3578835⟩,
  ⟨3277040,3578786⟩,
  ⟨3276986,3578737⟩,
  ⟨3276931,3578688⟩,
  ⟨3276876,3578638⟩,
  ⟨3276822,3578589⟩,
  ⟨3276767,3578540⟩,
  ⟨3276713,3578491⟩,
  ⟨3276658,3578441⟩,
  ⟨3276604,3578392⟩,
  ⟨3276549,3578343⟩,
  ⟨3276494,3578294⟩,
  ⟨3276440,3578244⟩,
  ⟨3276385,3578195⟩,
  ⟨3276331,3578146⟩,
  ⟨3276276,3578097⟩,
  ⟨3276222,3578047⟩
]

theorem screenA118500Block10592_10624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10592 screenA118500Boundary10624 screenA118500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10592 screenA118500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10624_10656 : List CellEndpoint := [
  ⟨3276167,3577998⟩,
  ⟨3276113,3577949⟩,
  ⟨3276058,3577900⟩,
  ⟨3276004,3577851⟩,
  ⟨3275949,3577801⟩,
  ⟨3275895,3577752⟩,
  ⟨3275840,3577703⟩,
  ⟨3275786,3577654⟩,
  ⟨3275731,3577605⟩,
  ⟨3275677,3577555⟩,
  ⟨3275622,3577506⟩,
  ⟨3275568,3577457⟩,
  ⟨3275513,3577408⟩,
  ⟨3275459,3577359⟩,
  ⟨3275404,3577310⟩,
  ⟨3275350,3577260⟩,
  ⟨3275295,3577211⟩,
  ⟨3275241,3577162⟩,
  ⟨3275186,3577113⟩,
  ⟨3275132,3577064⟩,
  ⟨3275077,3577015⟩,
  ⟨3275023,3576966⟩,
  ⟨3274969,3576916⟩,
  ⟨3274914,3576867⟩,
  ⟨3274860,3576818⟩,
  ⟨3274805,3576769⟩,
  ⟨3274751,3576720⟩,
  ⟨3274696,3576671⟩,
  ⟨3274642,3576622⟩,
  ⟨3274587,3576573⟩,
  ⟨3274533,3576524⟩,
  ⟨3274479,3576474⟩
]

theorem screenA118500Block10624_10656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10624 screenA118500Boundary10656 screenA118500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10624 screenA118500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10656_10688 : List CellEndpoint := [
  ⟨3274424,3576425⟩,
  ⟨3274370,3576376⟩,
  ⟨3274315,3576327⟩,
  ⟨3274261,3576278⟩,
  ⟨3274207,3576229⟩,
  ⟨3274152,3576180⟩,
  ⟨3274098,3576131⟩,
  ⟨3274044,3576082⟩,
  ⟨3273989,3576033⟩,
  ⟨3273935,3575984⟩,
  ⟨3273880,3575935⟩,
  ⟨3273826,3575886⟩,
  ⟨3273772,3575837⟩,
  ⟨3273717,3575788⟩,
  ⟨3273663,3575739⟩,
  ⟨3273609,3575689⟩,
  ⟨3273554,3575640⟩,
  ⟨3273500,3575591⟩,
  ⟨3273446,3575542⟩,
  ⟨3273391,3575493⟩,
  ⟨3273337,3575444⟩,
  ⟨3273283,3575395⟩,
  ⟨3273228,3575346⟩,
  ⟨3273174,3575297⟩,
  ⟨3273120,3575248⟩,
  ⟨3273065,3575199⟩,
  ⟨3273011,3575150⟩,
  ⟨3272957,3575101⟩,
  ⟨3272903,3575052⟩,
  ⟨3272848,3575003⟩,
  ⟨3272794,3574955⟩,
  ⟨3272740,3574906⟩
]

theorem screenA118500Block10656_10688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10656 screenA118500Boundary10688 screenA118500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10656 screenA118500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10688_10720 : List CellEndpoint := [
  ⟨3272685,3574857⟩,
  ⟨3272631,3574808⟩,
  ⟨3272577,3574759⟩,
  ⟨3272523,3574710⟩,
  ⟨3272468,3574661⟩,
  ⟨3272414,3574612⟩,
  ⟨3272360,3574563⟩,
  ⟨3272306,3574514⟩,
  ⟨3272251,3574465⟩,
  ⟨3272197,3574416⟩,
  ⟨3272143,3574367⟩,
  ⟨3272089,3574318⟩,
  ⟨3272034,3574269⟩,
  ⟨3271980,3574220⟩,
  ⟨3271926,3574172⟩,
  ⟨3271872,3574123⟩,
  ⟨3271818,3574074⟩,
  ⟨3271763,3574025⟩,
  ⟨3271709,3573976⟩,
  ⟨3271655,3573927⟩,
  ⟨3271601,3573878⟩,
  ⟨3271547,3573829⟩,
  ⟨3271492,3573780⟩,
  ⟨3271438,3573732⟩,
  ⟨3271384,3573683⟩,
  ⟨3271330,3573634⟩,
  ⟨3271276,3573585⟩,
  ⟨3271221,3573536⟩,
  ⟨3271167,3573487⟩,
  ⟨3271113,3573438⟩,
  ⟨3271059,3573390⟩,
  ⟨3271005,3573341⟩
]

theorem screenA118500Block10688_10720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10688 screenA118500Boundary10720 screenA118500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10688 screenA118500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10720_10752 : List CellEndpoint := [
  ⟨3270951,3573292⟩,
  ⟨3270897,3573243⟩,
  ⟨3270842,3573194⟩,
  ⟨3270788,3573145⟩,
  ⟨3270734,3573097⟩,
  ⟨3270680,3573048⟩,
  ⟨3270626,3572999⟩,
  ⟨3270572,3572950⟩,
  ⟨3270518,3572901⟩,
  ⟨3270463,3572853⟩,
  ⟨3270409,3572804⟩,
  ⟨3270355,3572755⟩,
  ⟨3270301,3572706⟩,
  ⟨3270247,3572657⟩,
  ⟨3270193,3572609⟩,
  ⟨3270139,3572560⟩,
  ⟨3270085,3572511⟩,
  ⟨3270031,3572462⟩,
  ⟨3269976,3572414⟩,
  ⟨3269922,3572365⟩,
  ⟨3269868,3572316⟩,
  ⟨3269814,3572267⟩,
  ⟨3269760,3572219⟩,
  ⟨3269706,3572170⟩,
  ⟨3269652,3572121⟩,
  ⟨3269598,3572072⟩,
  ⟨3269544,3572024⟩,
  ⟨3269490,3571975⟩,
  ⟨3269436,3571926⟩,
  ⟨3269382,3571877⟩,
  ⟨3269328,3571829⟩,
  ⟨3269274,3571780⟩
]

theorem screenA118500Block10720_10752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10720 screenA118500Boundary10752 screenA118500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10720 screenA118500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10240_10304 : List CellEndpoint := screenA118500Rows10240_10272++screenA118500Rows10272_10304
theorem screenA118500Block10240_10304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary10304 screenA118500Rows10240_10304 :=
  screenA118500Block10240_10272.append screenA118500Block10272_10304

def screenA118500Rows10304_10368 : List CellEndpoint := screenA118500Rows10304_10336++screenA118500Rows10336_10368
theorem screenA118500Block10304_10368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10304 screenA118500Boundary10368 screenA118500Rows10304_10368 :=
  screenA118500Block10304_10336.append screenA118500Block10336_10368

def screenA118500Rows10240_10368 : List CellEndpoint := screenA118500Rows10240_10304++screenA118500Rows10304_10368
theorem screenA118500Block10240_10368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary10368 screenA118500Rows10240_10368 :=
  screenA118500Block10240_10304.append screenA118500Block10304_10368

def screenA118500Rows10368_10432 : List CellEndpoint := screenA118500Rows10368_10400++screenA118500Rows10400_10432
theorem screenA118500Block10368_10432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10368 screenA118500Boundary10432 screenA118500Rows10368_10432 :=
  screenA118500Block10368_10400.append screenA118500Block10400_10432

def screenA118500Rows10432_10496 : List CellEndpoint := screenA118500Rows10432_10464++screenA118500Rows10464_10496
theorem screenA118500Block10432_10496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10432 screenA118500Boundary10496 screenA118500Rows10432_10496 :=
  screenA118500Block10432_10464.append screenA118500Block10464_10496

def screenA118500Rows10368_10496 : List CellEndpoint := screenA118500Rows10368_10432++screenA118500Rows10432_10496
theorem screenA118500Block10368_10496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10368 screenA118500Boundary10496 screenA118500Rows10368_10496 :=
  screenA118500Block10368_10432.append screenA118500Block10432_10496

def screenA118500Rows10240_10496 : List CellEndpoint := screenA118500Rows10240_10368++screenA118500Rows10368_10496
theorem screenA118500Block10240_10496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary10496 screenA118500Rows10240_10496 :=
  screenA118500Block10240_10368.append screenA118500Block10368_10496

def screenA118500Rows10496_10560 : List CellEndpoint := screenA118500Rows10496_10528++screenA118500Rows10528_10560
theorem screenA118500Block10496_10560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10496 screenA118500Boundary10560 screenA118500Rows10496_10560 :=
  screenA118500Block10496_10528.append screenA118500Block10528_10560

def screenA118500Rows10560_10624 : List CellEndpoint := screenA118500Rows10560_10592++screenA118500Rows10592_10624
theorem screenA118500Block10560_10624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10560 screenA118500Boundary10624 screenA118500Rows10560_10624 :=
  screenA118500Block10560_10592.append screenA118500Block10592_10624

def screenA118500Rows10496_10624 : List CellEndpoint := screenA118500Rows10496_10560++screenA118500Rows10560_10624
theorem screenA118500Block10496_10624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10496 screenA118500Boundary10624 screenA118500Rows10496_10624 :=
  screenA118500Block10496_10560.append screenA118500Block10560_10624

def screenA118500Rows10624_10688 : List CellEndpoint := screenA118500Rows10624_10656++screenA118500Rows10656_10688
theorem screenA118500Block10624_10688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10624 screenA118500Boundary10688 screenA118500Rows10624_10688 :=
  screenA118500Block10624_10656.append screenA118500Block10656_10688

def screenA118500Rows10688_10752 : List CellEndpoint := screenA118500Rows10688_10720++screenA118500Rows10720_10752
theorem screenA118500Block10688_10752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10688 screenA118500Boundary10752 screenA118500Rows10688_10752 :=
  screenA118500Block10688_10720.append screenA118500Block10720_10752

def screenA118500Rows10624_10752 : List CellEndpoint := screenA118500Rows10624_10688++screenA118500Rows10688_10752
theorem screenA118500Block10624_10752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10624 screenA118500Boundary10752 screenA118500Rows10624_10752 :=
  screenA118500Block10624_10688.append screenA118500Block10688_10752

def screenA118500Rows10496_10752 : List CellEndpoint := screenA118500Rows10496_10624++screenA118500Rows10624_10752
theorem screenA118500Block10496_10752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10496 screenA118500Boundary10752 screenA118500Rows10496_10752 :=
  screenA118500Block10496_10624.append screenA118500Block10624_10752

def screenA118500Rows10240_10752 : List CellEndpoint := screenA118500Rows10240_10496++screenA118500Rows10496_10752
theorem screenA118500Block10240_10752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary10752 screenA118500Rows10240_10752 :=
  screenA118500Block10240_10496.append screenA118500Block10496_10752

end V8.RealModel.ScreenGrid
