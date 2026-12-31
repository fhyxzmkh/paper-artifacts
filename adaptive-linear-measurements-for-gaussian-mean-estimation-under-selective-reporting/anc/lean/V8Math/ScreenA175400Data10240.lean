import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows10240_10272 : List CellEndpoint := [
  ⟨3414013,3705182⟩,
  ⟨3413959,3705133⟩,
  ⟨3413905,3705083⟩,
  ⟨3413850,3705034⟩,
  ⟨3413796,3704984⟩,
  ⟨3413742,3704935⟩,
  ⟨3413688,3704885⟩,
  ⟨3413633,3704836⟩,
  ⟨3413579,3704786⟩,
  ⟨3413525,3704737⟩,
  ⟨3413470,3704687⟩,
  ⟨3413416,3704638⟩,
  ⟨3413362,3704589⟩,
  ⟨3413308,3704539⟩,
  ⟨3413253,3704490⟩,
  ⟨3413199,3704440⟩,
  ⟨3413145,3704391⟩,
  ⟨3413091,3704341⟩,
  ⟨3413036,3704292⟩,
  ⟨3412982,3704242⟩,
  ⟨3412928,3704193⟩,
  ⟨3412874,3704144⟩,
  ⟨3412820,3704094⟩,
  ⟨3412765,3704045⟩,
  ⟨3412711,3703995⟩,
  ⟨3412657,3703946⟩,
  ⟨3412603,3703897⟩,
  ⟨3412549,3703847⟩,
  ⟨3412494,3703798⟩,
  ⟨3412440,3703748⟩,
  ⟨3412386,3703699⟩,
  ⟨3412332,3703650⟩
]

theorem screenA175400Block10240_10272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary10272 screenA175400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10240 screenA175400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10272_10304 : List CellEndpoint := [
  ⟨3412278,3703600⟩,
  ⟨3412224,3703551⟩,
  ⟨3412169,3703502⟩,
  ⟨3412115,3703452⟩,
  ⟨3412061,3703403⟩,
  ⟨3412007,3703354⟩,
  ⟨3411953,3703304⟩,
  ⟨3411899,3703255⟩,
  ⟨3411844,3703206⟩,
  ⟨3411790,3703156⟩,
  ⟨3411736,3703107⟩,
  ⟨3411682,3703058⟩,
  ⟨3411628,3703008⟩,
  ⟨3411574,3702959⟩,
  ⟨3411520,3702910⟩,
  ⟨3411466,3702860⟩,
  ⟨3411412,3702811⟩,
  ⟨3411357,3702762⟩,
  ⟨3411303,3702712⟩,
  ⟨3411249,3702663⟩,
  ⟨3411195,3702614⟩,
  ⟨3411141,3702565⟩,
  ⟨3411087,3702515⟩,
  ⟨3411033,3702466⟩,
  ⟨3410979,3702417⟩,
  ⟨3410925,3702367⟩,
  ⟨3410871,3702318⟩,
  ⟨3410817,3702269⟩,
  ⟨3410763,3702220⟩,
  ⟨3410709,3702170⟩,
  ⟨3410654,3702121⟩,
  ⟨3410600,3702072⟩
]

theorem screenA175400Block10272_10304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10272 screenA175400Boundary10304 screenA175400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10272 screenA175400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10304_10336 : List CellEndpoint := [
  ⟨3410546,3702023⟩,
  ⟨3410492,3701973⟩,
  ⟨3410438,3701924⟩,
  ⟨3410384,3701875⟩,
  ⟨3410330,3701826⟩,
  ⟨3410276,3701777⟩,
  ⟨3410222,3701727⟩,
  ⟨3410168,3701678⟩,
  ⟨3410114,3701629⟩,
  ⟨3410060,3701580⟩,
  ⟨3410006,3701531⟩,
  ⟨3409952,3701481⟩,
  ⟨3409898,3701432⟩,
  ⟨3409844,3701383⟩,
  ⟨3409790,3701334⟩,
  ⟨3409736,3701285⟩,
  ⟨3409682,3701235⟩,
  ⟨3409628,3701186⟩,
  ⟨3409574,3701137⟩,
  ⟨3409520,3701088⟩,
  ⟨3409466,3701039⟩,
  ⟨3409412,3700990⟩,
  ⟨3409358,3700941⟩,
  ⟨3409305,3700891⟩,
  ⟨3409251,3700842⟩,
  ⟨3409197,3700793⟩,
  ⟨3409143,3700744⟩,
  ⟨3409089,3700695⟩,
  ⟨3409035,3700646⟩,
  ⟨3408981,3700597⟩,
  ⟨3408927,3700548⟩,
  ⟨3408873,3700498⟩
]

theorem screenA175400Block10304_10336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10304 screenA175400Boundary10336 screenA175400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10304 screenA175400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10336_10368 : List CellEndpoint := [
  ⟨3408819,3700449⟩,
  ⟨3408765,3700400⟩,
  ⟨3408711,3700351⟩,
  ⟨3408658,3700302⟩,
  ⟨3408604,3700253⟩,
  ⟨3408550,3700204⟩,
  ⟨3408496,3700155⟩,
  ⟨3408442,3700106⟩,
  ⟨3408388,3700057⟩,
  ⟨3408334,3700008⟩,
  ⟨3408280,3699959⟩,
  ⟨3408226,3699909⟩,
  ⟨3408173,3699860⟩,
  ⟨3408119,3699811⟩,
  ⟨3408065,3699762⟩,
  ⟨3408011,3699713⟩,
  ⟨3407957,3699664⟩,
  ⟨3407903,3699615⟩,
  ⟨3407850,3699566⟩,
  ⟨3407796,3699517⟩,
  ⟨3407742,3699468⟩,
  ⟨3407688,3699419⟩,
  ⟨3407634,3699370⟩,
  ⟨3407580,3699321⟩,
  ⟨3407527,3699272⟩,
  ⟨3407473,3699223⟩,
  ⟨3407419,3699174⟩,
  ⟨3407365,3699125⟩,
  ⟨3407312,3699076⟩,
  ⟨3407258,3699027⟩,
  ⟨3407204,3698978⟩,
  ⟨3407150,3698929⟩
]

theorem screenA175400Block10336_10368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10336 screenA175400Boundary10368 screenA175400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10336 screenA175400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10368_10400 : List CellEndpoint := [
  ⟨3407096,3698880⟩,
  ⟨3407043,3698831⟩,
  ⟨3406989,3698782⟩,
  ⟨3406935,3698733⟩,
  ⟨3406881,3698684⟩,
  ⟨3406828,3698635⟩,
  ⟨3406774,3698587⟩,
  ⟨3406720,3698538⟩,
  ⟨3406666,3698489⟩,
  ⟨3406613,3698440⟩,
  ⟨3406559,3698391⟩,
  ⟨3406505,3698342⟩,
  ⟨3406451,3698293⟩,
  ⟨3406398,3698244⟩,
  ⟨3406344,3698195⟩,
  ⟨3406290,3698146⟩,
  ⟨3406237,3698097⟩,
  ⟨3406183,3698048⟩,
  ⟨3406129,3698000⟩,
  ⟨3406076,3697951⟩,
  ⟨3406022,3697902⟩,
  ⟨3405968,3697853⟩,
  ⟨3405914,3697804⟩,
  ⟨3405861,3697755⟩,
  ⟨3405807,3697706⟩,
  ⟨3405753,3697657⟩,
  ⟨3405700,3697609⟩,
  ⟨3405646,3697560⟩,
  ⟨3405592,3697511⟩,
  ⟨3405539,3697462⟩,
  ⟨3405485,3697413⟩,
  ⟨3405431,3697364⟩
]

theorem screenA175400Block10368_10400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10368 screenA175400Boundary10400 screenA175400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10368 screenA175400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10400_10432 : List CellEndpoint := [
  ⟨3405378,3697315⟩,
  ⟨3405324,3697267⟩,
  ⟨3405271,3697218⟩,
  ⟨3405217,3697169⟩,
  ⟨3405163,3697120⟩,
  ⟨3405110,3697071⟩,
  ⟨3405056,3697022⟩,
  ⟨3405002,3696974⟩,
  ⟨3404949,3696925⟩,
  ⟨3404895,3696876⟩,
  ⟨3404842,3696827⟩,
  ⟨3404788,3696778⟩,
  ⟨3404734,3696730⟩,
  ⟨3404681,3696681⟩,
  ⟨3404627,3696632⟩,
  ⟨3404574,3696583⟩,
  ⟨3404520,3696535⟩,
  ⟨3404467,3696486⟩,
  ⟨3404413,3696437⟩,
  ⟨3404359,3696388⟩,
  ⟨3404306,3696340⟩,
  ⟨3404252,3696291⟩,
  ⟨3404199,3696242⟩,
  ⟨3404145,3696193⟩,
  ⟨3404092,3696145⟩,
  ⟨3404038,3696096⟩,
  ⟨3403984,3696047⟩,
  ⟨3403931,3695998⟩,
  ⟨3403877,3695950⟩,
  ⟨3403824,3695901⟩,
  ⟨3403770,3695852⟩,
  ⟨3403717,3695804⟩
]

theorem screenA175400Block10400_10432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10400 screenA175400Boundary10432 screenA175400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10400 screenA175400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10432_10464 : List CellEndpoint := [
  ⟨3403663,3695755⟩,
  ⟨3403610,3695706⟩,
  ⟨3403556,3695657⟩,
  ⟨3403503,3695609⟩,
  ⟨3403449,3695560⟩,
  ⟨3403396,3695511⟩,
  ⟨3403342,3695463⟩,
  ⟨3403289,3695414⟩,
  ⟨3403235,3695365⟩,
  ⟨3403182,3695317⟩,
  ⟨3403128,3695268⟩,
  ⟨3403075,3695219⟩,
  ⟨3403021,3695171⟩,
  ⟨3402968,3695122⟩,
  ⟨3402914,3695073⟩,
  ⟨3402861,3695025⟩,
  ⟨3402808,3694976⟩,
  ⟨3402754,3694927⟩,
  ⟨3402701,3694879⟩,
  ⟨3402647,3694830⟩,
  ⟨3402594,3694782⟩,
  ⟨3402540,3694733⟩,
  ⟨3402487,3694684⟩,
  ⟨3402433,3694636⟩,
  ⟨3402380,3694587⟩,
  ⟨3402327,3694539⟩,
  ⟨3402273,3694490⟩,
  ⟨3402220,3694441⟩,
  ⟨3402166,3694393⟩,
  ⟨3402113,3694344⟩,
  ⟨3402060,3694296⟩,
  ⟨3402006,3694247⟩
]

theorem screenA175400Block10432_10464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10432 screenA175400Boundary10464 screenA175400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10432 screenA175400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10464_10496 : List CellEndpoint := [
  ⟨3401953,3694198⟩,
  ⟨3401899,3694150⟩,
  ⟨3401846,3694101⟩,
  ⟨3401793,3694053⟩,
  ⟨3401739,3694004⟩,
  ⟨3401686,3693956⟩,
  ⟨3401633,3693907⟩,
  ⟨3401579,3693858⟩,
  ⟨3401526,3693810⟩,
  ⟨3401473,3693761⟩,
  ⟨3401419,3693713⟩,
  ⟨3401366,3693664⟩,
  ⟨3401313,3693616⟩,
  ⟨3401259,3693567⟩,
  ⟨3401206,3693519⟩,
  ⟨3401153,3693470⟩,
  ⟨3401099,3693422⟩,
  ⟨3401046,3693373⟩,
  ⟨3400993,3693325⟩,
  ⟨3400939,3693276⟩,
  ⟨3400886,3693228⟩,
  ⟨3400833,3693179⟩,
  ⟨3400779,3693131⟩,
  ⟨3400726,3693082⟩,
  ⟨3400673,3693034⟩,
  ⟨3400619,3692985⟩,
  ⟨3400566,3692937⟩,
  ⟨3400513,3692888⟩,
  ⟨3400460,3692840⟩,
  ⟨3400406,3692792⟩,
  ⟨3400353,3692743⟩,
  ⟨3400300,3692695⟩
]

theorem screenA175400Block10464_10496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10464 screenA175400Boundary10496 screenA175400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10464 screenA175400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10496_10528 : List CellEndpoint := [
  ⟨3400247,3692646⟩,
  ⟨3400193,3692598⟩,
  ⟨3400140,3692549⟩,
  ⟨3400087,3692501⟩,
  ⟨3400034,3692452⟩,
  ⟨3399980,3692404⟩,
  ⟨3399927,3692356⟩,
  ⟨3399874,3692307⟩,
  ⟨3399821,3692259⟩,
  ⟨3399768,3692210⟩,
  ⟨3399714,3692162⟩,
  ⟨3399661,3692114⟩,
  ⟨3399608,3692065⟩,
  ⟨3399555,3692017⟩,
  ⟨3399502,3691968⟩,
  ⟨3399448,3691920⟩,
  ⟨3399395,3691872⟩,
  ⟨3399342,3691823⟩,
  ⟨3399289,3691775⟩,
  ⟨3399236,3691726⟩,
  ⟨3399182,3691678⟩,
  ⟨3399129,3691630⟩,
  ⟨3399076,3691581⟩,
  ⟨3399023,3691533⟩,
  ⟨3398970,3691485⟩,
  ⟨3398917,3691436⟩,
  ⟨3398863,3691388⟩,
  ⟨3398810,3691340⟩,
  ⟨3398757,3691291⟩,
  ⟨3398704,3691243⟩,
  ⟨3398651,3691195⟩,
  ⟨3398598,3691146⟩
]

theorem screenA175400Block10496_10528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10496 screenA175400Boundary10528 screenA175400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10496 screenA175400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10528_10560 : List CellEndpoint := [
  ⟨3398545,3691098⟩,
  ⟨3398492,3691050⟩,
  ⟨3398438,3691001⟩,
  ⟨3398385,3690953⟩,
  ⟨3398332,3690905⟩,
  ⟨3398279,3690857⟩,
  ⟨3398226,3690808⟩,
  ⟨3398173,3690760⟩,
  ⟨3398120,3690712⟩,
  ⟨3398067,3690663⟩,
  ⟨3398014,3690615⟩,
  ⟨3397960,3690567⟩,
  ⟨3397907,3690519⟩,
  ⟨3397854,3690470⟩,
  ⟨3397801,3690422⟩,
  ⟨3397748,3690374⟩,
  ⟨3397695,3690326⟩,
  ⟨3397642,3690277⟩,
  ⟨3397589,3690229⟩,
  ⟨3397536,3690181⟩,
  ⟨3397483,3690133⟩,
  ⟨3397430,3690084⟩,
  ⟨3397377,3690036⟩,
  ⟨3397324,3689988⟩,
  ⟨3397271,3689940⟩,
  ⟨3397218,3689891⟩,
  ⟨3397165,3689843⟩,
  ⟨3397111,3689795⟩,
  ⟨3397058,3689747⟩,
  ⟨3397005,3689699⟩,
  ⟨3396952,3689650⟩,
  ⟨3396899,3689602⟩
]

theorem screenA175400Block10528_10560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10528 screenA175400Boundary10560 screenA175400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10528 screenA175400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10560_10592 : List CellEndpoint := [
  ⟨3396846,3689554⟩,
  ⟨3396793,3689506⟩,
  ⟨3396740,3689458⟩,
  ⟨3396687,3689410⟩,
  ⟨3396634,3689361⟩,
  ⟨3396581,3689313⟩,
  ⟨3396528,3689265⟩,
  ⟨3396475,3689217⟩,
  ⟨3396422,3689169⟩,
  ⟨3396370,3689121⟩,
  ⟨3396317,3689072⟩,
  ⟨3396264,3689024⟩,
  ⟨3396211,3688976⟩,
  ⟨3396158,3688928⟩,
  ⟨3396105,3688880⟩,
  ⟨3396052,3688832⟩,
  ⟨3395999,3688784⟩,
  ⟨3395946,3688736⟩,
  ⟨3395893,3688687⟩,
  ⟨3395840,3688639⟩,
  ⟨3395787,3688591⟩,
  ⟨3395734,3688543⟩,
  ⟨3395681,3688495⟩,
  ⟨3395628,3688447⟩,
  ⟨3395575,3688399⟩,
  ⟨3395523,3688351⟩,
  ⟨3395470,3688303⟩,
  ⟨3395417,3688255⟩,
  ⟨3395364,3688206⟩,
  ⟨3395311,3688158⟩,
  ⟨3395258,3688110⟩,
  ⟨3395205,3688062⟩
]

theorem screenA175400Block10560_10592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10560 screenA175400Boundary10592 screenA175400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10560 screenA175400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10592_10624 : List CellEndpoint := [
  ⟨3395152,3688014⟩,
  ⟨3395099,3687966⟩,
  ⟨3395047,3687918⟩,
  ⟨3394994,3687870⟩,
  ⟨3394941,3687822⟩,
  ⟨3394888,3687774⟩,
  ⟨3394835,3687726⟩,
  ⟨3394782,3687678⟩,
  ⟨3394729,3687630⟩,
  ⟨3394677,3687582⟩,
  ⟨3394624,3687534⟩,
  ⟨3394571,3687486⟩,
  ⟨3394518,3687438⟩,
  ⟨3394465,3687390⟩,
  ⟨3394412,3687342⟩,
  ⟨3394360,3687294⟩,
  ⟨3394307,3687246⟩,
  ⟨3394254,3687198⟩,
  ⟨3394201,3687150⟩,
  ⟨3394148,3687102⟩,
  ⟨3394096,3687054⟩,
  ⟨3394043,3687006⟩,
  ⟨3393990,3686958⟩,
  ⟨3393937,3686910⟩,
  ⟨3393884,3686862⟩,
  ⟨3393832,3686814⟩,
  ⟨3393779,3686766⟩,
  ⟨3393726,3686718⟩,
  ⟨3393673,3686670⟩,
  ⟨3393621,3686622⟩,
  ⟨3393568,3686574⟩,
  ⟨3393515,3686526⟩
]

theorem screenA175400Block10592_10624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10592 screenA175400Boundary10624 screenA175400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10592 screenA175400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10624_10656 : List CellEndpoint := [
  ⟨3393462,3686478⟩,
  ⟨3393410,3686430⟩,
  ⟨3393357,3686383⟩,
  ⟨3393304,3686335⟩,
  ⟨3393251,3686287⟩,
  ⟨3393199,3686239⟩,
  ⟨3393146,3686191⟩,
  ⟨3393093,3686143⟩,
  ⟨3393041,3686095⟩,
  ⟨3392988,3686047⟩,
  ⟨3392935,3685999⟩,
  ⟨3392882,3685951⟩,
  ⟨3392830,3685904⟩,
  ⟨3392777,3685856⟩,
  ⟨3392724,3685808⟩,
  ⟨3392672,3685760⟩,
  ⟨3392619,3685712⟩,
  ⟨3392566,3685664⟩,
  ⟨3392514,3685616⟩,
  ⟨3392461,3685568⟩,
  ⟨3392408,3685521⟩,
  ⟨3392356,3685473⟩,
  ⟨3392303,3685425⟩,
  ⟨3392250,3685377⟩,
  ⟨3392198,3685329⟩,
  ⟨3392145,3685281⟩,
  ⟨3392092,3685234⟩,
  ⟨3392040,3685186⟩,
  ⟨3391987,3685138⟩,
  ⟨3391934,3685090⟩,
  ⟨3391882,3685042⟩,
  ⟨3391829,3684994⟩
]

theorem screenA175400Block10624_10656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10624 screenA175400Boundary10656 screenA175400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10624 screenA175400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10656_10688 : List CellEndpoint := [
  ⟨3391776,3684947⟩,
  ⟨3391724,3684899⟩,
  ⟨3391671,3684851⟩,
  ⟨3391619,3684803⟩,
  ⟨3391566,3684755⟩,
  ⟨3391513,3684708⟩,
  ⟨3391461,3684660⟩,
  ⟨3391408,3684612⟩,
  ⟨3391356,3684564⟩,
  ⟨3391303,3684517⟩,
  ⟨3391250,3684469⟩,
  ⟨3391198,3684421⟩,
  ⟨3391145,3684373⟩,
  ⟨3391093,3684326⟩,
  ⟨3391040,3684278⟩,
  ⟨3390987,3684230⟩,
  ⟨3390935,3684182⟩,
  ⟨3390882,3684135⟩,
  ⟨3390830,3684087⟩,
  ⟨3390777,3684039⟩,
  ⟨3390725,3683991⟩,
  ⟨3390672,3683944⟩,
  ⟨3390620,3683896⟩,
  ⟨3390567,3683848⟩,
  ⟨3390514,3683801⟩,
  ⟨3390462,3683753⟩,
  ⟨3390409,3683705⟩,
  ⟨3390357,3683657⟩,
  ⟨3390304,3683610⟩,
  ⟨3390252,3683562⟩,
  ⟨3390199,3683514⟩,
  ⟨3390147,3683467⟩
]

theorem screenA175400Block10656_10688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10656 screenA175400Boundary10688 screenA175400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10656 screenA175400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10688_10720 : List CellEndpoint := [
  ⟨3390094,3683419⟩,
  ⟨3390042,3683371⟩,
  ⟨3389989,3683324⟩,
  ⟨3389937,3683276⟩,
  ⟨3389884,3683228⟩,
  ⟨3389832,3683181⟩,
  ⟨3389779,3683133⟩,
  ⟨3389727,3683085⟩,
  ⟨3389674,3683038⟩,
  ⟨3389622,3682990⟩,
  ⟨3389569,3682942⟩,
  ⟨3389517,3682895⟩,
  ⟨3389464,3682847⟩,
  ⟨3389412,3682799⟩,
  ⟨3389360,3682752⟩,
  ⟨3389307,3682704⟩,
  ⟨3389255,3682657⟩,
  ⟨3389202,3682609⟩,
  ⟨3389150,3682561⟩,
  ⟨3389097,3682514⟩,
  ⟨3389045,3682466⟩,
  ⟨3388992,3682419⟩,
  ⟨3388940,3682371⟩,
  ⟨3388888,3682323⟩,
  ⟨3388835,3682276⟩,
  ⟨3388783,3682228⟩,
  ⟨3388730,3682181⟩,
  ⟨3388678,3682133⟩,
  ⟨3388626,3682085⟩,
  ⟨3388573,3682038⟩,
  ⟨3388521,3681990⟩,
  ⟨3388468,3681943⟩
]

theorem screenA175400Block10688_10720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10688 screenA175400Boundary10720 screenA175400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10688 screenA175400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10720_10752 : List CellEndpoint := [
  ⟨3388416,3681895⟩,
  ⟨3388364,3681848⟩,
  ⟨3388311,3681800⟩,
  ⟨3388259,3681753⟩,
  ⟨3388207,3681705⟩,
  ⟨3388154,3681658⟩,
  ⟨3388102,3681610⟩,
  ⟨3388050,3681562⟩,
  ⟨3387997,3681515⟩,
  ⟨3387945,3681467⟩,
  ⟨3387892,3681420⟩,
  ⟨3387840,3681372⟩,
  ⟨3387788,3681325⟩,
  ⟨3387735,3681277⟩,
  ⟨3387683,3681230⟩,
  ⟨3387631,3681182⟩,
  ⟨3387579,3681135⟩,
  ⟨3387526,3681087⟩,
  ⟨3387474,3681040⟩,
  ⟨3387422,3680992⟩,
  ⟨3387369,3680945⟩,
  ⟨3387317,3680897⟩,
  ⟨3387265,3680850⟩,
  ⟨3387212,3680803⟩,
  ⟨3387160,3680755⟩,
  ⟨3387108,3680708⟩,
  ⟨3387056,3680660⟩,
  ⟨3387003,3680613⟩,
  ⟨3386951,3680565⟩,
  ⟨3386899,3680518⟩,
  ⟨3386846,3680470⟩,
  ⟨3386794,3680423⟩
]

theorem screenA175400Block10720_10752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10720 screenA175400Boundary10752 screenA175400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10720 screenA175400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10240_10304 : List CellEndpoint := screenA175400Rows10240_10272++screenA175400Rows10272_10304
theorem screenA175400Block10240_10304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary10304 screenA175400Rows10240_10304 :=
  screenA175400Block10240_10272.append screenA175400Block10272_10304

def screenA175400Rows10304_10368 : List CellEndpoint := screenA175400Rows10304_10336++screenA175400Rows10336_10368
theorem screenA175400Block10304_10368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10304 screenA175400Boundary10368 screenA175400Rows10304_10368 :=
  screenA175400Block10304_10336.append screenA175400Block10336_10368

def screenA175400Rows10240_10368 : List CellEndpoint := screenA175400Rows10240_10304++screenA175400Rows10304_10368
theorem screenA175400Block10240_10368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary10368 screenA175400Rows10240_10368 :=
  screenA175400Block10240_10304.append screenA175400Block10304_10368

def screenA175400Rows10368_10432 : List CellEndpoint := screenA175400Rows10368_10400++screenA175400Rows10400_10432
theorem screenA175400Block10368_10432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10368 screenA175400Boundary10432 screenA175400Rows10368_10432 :=
  screenA175400Block10368_10400.append screenA175400Block10400_10432

def screenA175400Rows10432_10496 : List CellEndpoint := screenA175400Rows10432_10464++screenA175400Rows10464_10496
theorem screenA175400Block10432_10496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10432 screenA175400Boundary10496 screenA175400Rows10432_10496 :=
  screenA175400Block10432_10464.append screenA175400Block10464_10496

def screenA175400Rows10368_10496 : List CellEndpoint := screenA175400Rows10368_10432++screenA175400Rows10432_10496
theorem screenA175400Block10368_10496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10368 screenA175400Boundary10496 screenA175400Rows10368_10496 :=
  screenA175400Block10368_10432.append screenA175400Block10432_10496

def screenA175400Rows10240_10496 : List CellEndpoint := screenA175400Rows10240_10368++screenA175400Rows10368_10496
theorem screenA175400Block10240_10496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary10496 screenA175400Rows10240_10496 :=
  screenA175400Block10240_10368.append screenA175400Block10368_10496

def screenA175400Rows10496_10560 : List CellEndpoint := screenA175400Rows10496_10528++screenA175400Rows10528_10560
theorem screenA175400Block10496_10560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10496 screenA175400Boundary10560 screenA175400Rows10496_10560 :=
  screenA175400Block10496_10528.append screenA175400Block10528_10560

def screenA175400Rows10560_10624 : List CellEndpoint := screenA175400Rows10560_10592++screenA175400Rows10592_10624
theorem screenA175400Block10560_10624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10560 screenA175400Boundary10624 screenA175400Rows10560_10624 :=
  screenA175400Block10560_10592.append screenA175400Block10592_10624

def screenA175400Rows10496_10624 : List CellEndpoint := screenA175400Rows10496_10560++screenA175400Rows10560_10624
theorem screenA175400Block10496_10624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10496 screenA175400Boundary10624 screenA175400Rows10496_10624 :=
  screenA175400Block10496_10560.append screenA175400Block10560_10624

def screenA175400Rows10624_10688 : List CellEndpoint := screenA175400Rows10624_10656++screenA175400Rows10656_10688
theorem screenA175400Block10624_10688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10624 screenA175400Boundary10688 screenA175400Rows10624_10688 :=
  screenA175400Block10624_10656.append screenA175400Block10656_10688

def screenA175400Rows10688_10752 : List CellEndpoint := screenA175400Rows10688_10720++screenA175400Rows10720_10752
theorem screenA175400Block10688_10752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10688 screenA175400Boundary10752 screenA175400Rows10688_10752 :=
  screenA175400Block10688_10720.append screenA175400Block10720_10752

def screenA175400Rows10624_10752 : List CellEndpoint := screenA175400Rows10624_10688++screenA175400Rows10688_10752
theorem screenA175400Block10624_10752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10624 screenA175400Boundary10752 screenA175400Rows10624_10752 :=
  screenA175400Block10624_10688.append screenA175400Block10688_10752

def screenA175400Rows10496_10752 : List CellEndpoint := screenA175400Rows10496_10624++screenA175400Rows10624_10752
theorem screenA175400Block10496_10752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10496 screenA175400Boundary10752 screenA175400Rows10496_10752 :=
  screenA175400Block10496_10624.append screenA175400Block10624_10752

def screenA175400Rows10240_10752 : List CellEndpoint := screenA175400Rows10240_10496++screenA175400Rows10496_10752
theorem screenA175400Block10240_10752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary10752 screenA175400Rows10240_10752 :=
  screenA175400Block10240_10496.append screenA175400Block10496_10752

end V8.RealModel.ScreenGrid
