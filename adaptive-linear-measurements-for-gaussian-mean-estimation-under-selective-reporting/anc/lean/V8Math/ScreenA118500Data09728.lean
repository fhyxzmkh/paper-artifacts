import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows09728_09760 : List CellEndpoint := [
  ⟨3326705,3623808⟩,
  ⟨3326647,3623755⟩,
  ⟨3326588,3623702⟩,
  ⟨3326530,3623648⟩,
  ⟨3326472,3623595⟩,
  ⟨3326413,3623542⟩,
  ⟨3326355,3623489⟩,
  ⟨3326296,3623436⟩,
  ⟨3326238,3623383⟩,
  ⟨3326180,3623330⟩,
  ⟨3326121,3623277⟩,
  ⟨3326063,3623224⟩,
  ⟨3326005,3623170⟩,
  ⟨3325946,3623117⟩,
  ⟨3325888,3623064⟩,
  ⟨3325830,3623011⟩,
  ⟨3325771,3622958⟩,
  ⟨3325713,3622905⟩,
  ⟨3325655,3622852⟩,
  ⟨3325597,3622799⟩,
  ⟨3325538,3622746⟩,
  ⟨3325480,3622693⟩,
  ⟨3325422,3622640⟩,
  ⟨3325363,3622587⟩,
  ⟨3325305,3622534⟩,
  ⟨3325247,3622481⟩,
  ⟨3325189,3622428⟩,
  ⟨3325130,3622375⟩,
  ⟨3325072,3622322⟩,
  ⟨3325014,3622269⟩,
  ⟨3324955,3622216⟩,
  ⟨3324897,3622163⟩
]

theorem screenA118500Block09728_09760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09728 screenA118500Boundary09760 screenA118500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9728 screenA118500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09760_09792 : List CellEndpoint := [
  ⟨3324839,3622110⟩,
  ⟨3324781,3622057⟩,
  ⟨3324722,3622004⟩,
  ⟨3324664,3621951⟩,
  ⟨3324606,3621898⟩,
  ⟨3324548,3621845⟩,
  ⟨3324490,3621792⟩,
  ⟨3324431,3621739⟩,
  ⟨3324373,3621686⟩,
  ⟨3324315,3621633⟩,
  ⟨3324257,3621580⟩,
  ⟨3324199,3621527⟩,
  ⟨3324140,3621474⟩,
  ⟨3324082,3621421⟩,
  ⟨3324024,3621368⟩,
  ⟨3323966,3621315⟩,
  ⟨3323908,3621262⟩,
  ⟨3323849,3621209⟩,
  ⟨3323791,3621156⟩,
  ⟨3323733,3621104⟩,
  ⟨3323675,3621051⟩,
  ⟨3323617,3620998⟩,
  ⟨3323559,3620945⟩,
  ⟨3323501,3620892⟩,
  ⟨3323442,3620839⟩,
  ⟨3323384,3620786⟩,
  ⟨3323326,3620733⟩,
  ⟨3323268,3620680⟩,
  ⟨3323210,3620628⟩,
  ⟨3323152,3620575⟩,
  ⟨3323094,3620522⟩,
  ⟨3323036,3620469⟩
]

theorem screenA118500Block09760_09792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09760 screenA118500Boundary09792 screenA118500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9760 screenA118500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09792_09824 : List CellEndpoint := [
  ⟨3322978,3620416⟩,
  ⟨3322919,3620363⟩,
  ⟨3322861,3620310⟩,
  ⟨3322803,3620258⟩,
  ⟨3322745,3620205⟩,
  ⟨3322687,3620152⟩,
  ⟨3322629,3620099⟩,
  ⟨3322571,3620046⟩,
  ⟨3322513,3619994⟩,
  ⟨3322455,3619941⟩,
  ⟨3322397,3619888⟩,
  ⟨3322339,3619835⟩,
  ⟨3322281,3619782⟩,
  ⟨3322223,3619730⟩,
  ⟨3322165,3619677⟩,
  ⟨3322107,3619624⟩,
  ⟨3322049,3619571⟩,
  ⟨3321991,3619518⟩,
  ⟨3321933,3619466⟩,
  ⟨3321875,3619413⟩,
  ⟨3321817,3619360⟩,
  ⟨3321759,3619307⟩,
  ⟨3321701,3619255⟩,
  ⟨3321643,3619202⟩,
  ⟨3321585,3619149⟩,
  ⟨3321527,3619097⟩,
  ⟨3321469,3619044⟩,
  ⟨3321411,3618991⟩,
  ⟨3321353,3618938⟩,
  ⟨3321295,3618886⟩,
  ⟨3321237,3618833⟩,
  ⟨3321179,3618780⟩
]

theorem screenA118500Block09792_09824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09792 screenA118500Boundary09824 screenA118500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9792 screenA118500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09824_09856 : List CellEndpoint := [
  ⟨3321121,3618728⟩,
  ⟨3321063,3618675⟩,
  ⟨3321005,3618622⟩,
  ⟨3320947,3618570⟩,
  ⟨3320889,3618517⟩,
  ⟨3320831,3618464⟩,
  ⟨3320773,3618411⟩,
  ⟨3320715,3618359⟩,
  ⟨3320657,3618306⟩,
  ⟨3320599,3618254⟩,
  ⟨3320542,3618201⟩,
  ⟨3320484,3618148⟩,
  ⟨3320426,3618096⟩,
  ⟨3320368,3618043⟩,
  ⟨3320310,3617990⟩,
  ⟨3320252,3617938⟩,
  ⟨3320194,3617885⟩,
  ⟨3320136,3617832⟩,
  ⟨3320079,3617780⟩,
  ⟨3320021,3617727⟩,
  ⟨3319963,3617675⟩,
  ⟨3319905,3617622⟩,
  ⟨3319847,3617569⟩,
  ⟨3319789,3617517⟩,
  ⟨3319731,3617464⟩,
  ⟨3319674,3617412⟩,
  ⟨3319616,3617359⟩,
  ⟨3319558,3617307⟩,
  ⟨3319500,3617254⟩,
  ⟨3319442,3617201⟩,
  ⟨3319384,3617149⟩,
  ⟨3319327,3617096⟩
]

theorem screenA118500Block09824_09856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09824 screenA118500Boundary09856 screenA118500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9824 screenA118500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09856_09888 : List CellEndpoint := [
  ⟨3319269,3617044⟩,
  ⟨3319211,3616991⟩,
  ⟨3319153,3616939⟩,
  ⟨3319095,3616886⟩,
  ⟨3319038,3616834⟩,
  ⟨3318980,3616781⟩,
  ⟨3318922,3616729⟩,
  ⟨3318864,3616676⟩,
  ⟨3318807,3616624⟩,
  ⟨3318749,3616571⟩,
  ⟨3318691,3616519⟩,
  ⟨3318633,3616466⟩,
  ⟨3318576,3616414⟩,
  ⟨3318518,3616361⟩,
  ⟨3318460,3616309⟩,
  ⟨3318402,3616256⟩,
  ⟨3318345,3616204⟩,
  ⟨3318287,3616151⟩,
  ⟨3318229,3616099⟩,
  ⟨3318172,3616046⟩,
  ⟨3318114,3615994⟩,
  ⟨3318056,3615941⟩,
  ⟨3317998,3615889⟩,
  ⟨3317941,3615836⟩,
  ⟨3317883,3615784⟩,
  ⟨3317825,3615732⟩,
  ⟨3317768,3615679⟩,
  ⟨3317710,3615627⟩,
  ⟨3317652,3615574⟩,
  ⟨3317595,3615522⟩,
  ⟨3317537,3615470⟩,
  ⟨3317479,3615417⟩
]

theorem screenA118500Block09856_09888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09856 screenA118500Boundary09888 screenA118500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9856 screenA118500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09888_09920 : List CellEndpoint := [
  ⟨3317422,3615365⟩,
  ⟨3317364,3615312⟩,
  ⟨3317306,3615260⟩,
  ⟨3317249,3615208⟩,
  ⟨3317191,3615155⟩,
  ⟨3317134,3615103⟩,
  ⟨3317076,3615050⟩,
  ⟨3317018,3614998⟩,
  ⟨3316961,3614946⟩,
  ⟨3316903,3614893⟩,
  ⟨3316845,3614841⟩,
  ⟨3316788,3614789⟩,
  ⟨3316730,3614736⟩,
  ⟨3316673,3614684⟩,
  ⟨3316615,3614632⟩,
  ⟨3316557,3614579⟩,
  ⟨3316500,3614527⟩,
  ⟨3316442,3614475⟩,
  ⟨3316385,3614422⟩,
  ⟨3316327,3614370⟩,
  ⟨3316270,3614318⟩,
  ⟨3316212,3614265⟩,
  ⟨3316154,3614213⟩,
  ⟨3316097,3614161⟩,
  ⟨3316039,3614109⟩,
  ⟨3315982,3614056⟩,
  ⟨3315924,3614004⟩,
  ⟨3315867,3613952⟩,
  ⟨3315809,3613899⟩,
  ⟨3315752,3613847⟩,
  ⟨3315694,3613795⟩,
  ⟨3315637,3613743⟩
]

theorem screenA118500Block09888_09920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09888 screenA118500Boundary09920 screenA118500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9888 screenA118500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09920_09952 : List CellEndpoint := [
  ⟨3315579,3613690⟩,
  ⟨3315522,3613638⟩,
  ⟨3315464,3613586⟩,
  ⟨3315407,3613534⟩,
  ⟨3315349,3613481⟩,
  ⟨3315292,3613429⟩,
  ⟨3315234,3613377⟩,
  ⟨3315177,3613325⟩,
  ⟨3315119,3613273⟩,
  ⟨3315062,3613220⟩,
  ⟨3315004,3613168⟩,
  ⟨3314947,3613116⟩,
  ⟨3314889,3613064⟩,
  ⟨3314832,3613012⟩,
  ⟨3314775,3612959⟩,
  ⟨3314717,3612907⟩,
  ⟨3314660,3612855⟩,
  ⟨3314602,3612803⟩,
  ⟨3314545,3612751⟩,
  ⟨3314487,3612699⟩,
  ⟨3314430,3612646⟩,
  ⟨3314373,3612594⟩,
  ⟨3314315,3612542⟩,
  ⟨3314258,3612490⟩,
  ⟨3314200,3612438⟩,
  ⟨3314143,3612386⟩,
  ⟨3314086,3612334⟩,
  ⟨3314028,3612281⟩,
  ⟨3313971,3612229⟩,
  ⟨3313913,3612177⟩,
  ⟨3313856,3612125⟩,
  ⟨3313799,3612073⟩
]

theorem screenA118500Block09920_09952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09920 screenA118500Boundary09952 screenA118500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9920 screenA118500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09952_09984 : List CellEndpoint := [
  ⟨3313741,3612021⟩,
  ⟨3313684,3611969⟩,
  ⟨3313627,3611917⟩,
  ⟨3313569,3611865⟩,
  ⟨3313512,3611812⟩,
  ⟨3313454,3611760⟩,
  ⟨3313397,3611708⟩,
  ⟨3313340,3611656⟩,
  ⟨3313282,3611604⟩,
  ⟨3313225,3611552⟩,
  ⟨3313168,3611500⟩,
  ⟨3313111,3611448⟩,
  ⟨3313053,3611396⟩,
  ⟨3312996,3611344⟩,
  ⟨3312939,3611292⟩,
  ⟨3312881,3611240⟩,
  ⟨3312824,3611188⟩,
  ⟨3312767,3611136⟩,
  ⟨3312709,3611084⟩,
  ⟨3312652,3611032⟩,
  ⟨3312595,3610980⟩,
  ⟨3312538,3610928⟩,
  ⟨3312480,3610876⟩,
  ⟨3312423,3610824⟩,
  ⟨3312366,3610772⟩,
  ⟨3312309,3610720⟩,
  ⟨3312251,3610668⟩,
  ⟨3312194,3610616⟩,
  ⟨3312137,3610564⟩,
  ⟨3312080,3610512⟩,
  ⟨3312022,3610460⟩,
  ⟨3311965,3610408⟩
]

theorem screenA118500Block09952_09984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09952 screenA118500Boundary09984 screenA118500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9952 screenA118500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09984_10016 : List CellEndpoint := [
  ⟨3311908,3610356⟩,
  ⟨3311851,3610304⟩,
  ⟨3311794,3610252⟩,
  ⟨3311736,3610200⟩,
  ⟨3311679,3610148⟩,
  ⟨3311622,3610096⟩,
  ⟨3311565,3610044⟩,
  ⟨3311508,3609992⟩,
  ⟨3311450,3609940⟩,
  ⟨3311393,3609888⟩,
  ⟨3311336,3609837⟩,
  ⟨3311279,3609785⟩,
  ⟨3311222,3609733⟩,
  ⟨3311165,3609681⟩,
  ⟨3311107,3609629⟩,
  ⟨3311050,3609577⟩,
  ⟨3310993,3609525⟩,
  ⟨3310936,3609473⟩,
  ⟨3310879,3609421⟩,
  ⟨3310822,3609370⟩,
  ⟨3310765,3609318⟩,
  ⟨3310707,3609266⟩,
  ⟨3310650,3609214⟩,
  ⟨3310593,3609162⟩,
  ⟨3310536,3609110⟩,
  ⟨3310479,3609058⟩,
  ⟨3310422,3609007⟩,
  ⟨3310365,3608955⟩,
  ⟨3310308,3608903⟩,
  ⟨3310251,3608851⟩,
  ⟨3310193,3608799⟩,
  ⟨3310136,3608747⟩
]

theorem screenA118500Block09984_10016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09984 screenA118500Boundary10016 screenA118500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9984 screenA118500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10016_10048 : List CellEndpoint := [
  ⟨3310079,3608696⟩,
  ⟨3310022,3608644⟩,
  ⟨3309965,3608592⟩,
  ⟨3309908,3608540⟩,
  ⟨3309851,3608488⟩,
  ⟨3309794,3608437⟩,
  ⟨3309737,3608385⟩,
  ⟨3309680,3608333⟩,
  ⟨3309623,3608281⟩,
  ⟨3309566,3608230⟩,
  ⟨3309509,3608178⟩,
  ⟨3309452,3608126⟩,
  ⟨3309395,3608074⟩,
  ⟨3309338,3608022⟩,
  ⟨3309281,3607971⟩,
  ⟨3309224,3607919⟩,
  ⟨3309167,3607867⟩,
  ⟨3309110,3607816⟩,
  ⟨3309053,3607764⟩,
  ⟨3308996,3607712⟩,
  ⟨3308939,3607660⟩,
  ⟨3308882,3607609⟩,
  ⟨3308825,3607557⟩,
  ⟨3308768,3607505⟩,
  ⟨3308711,3607453⟩,
  ⟨3308654,3607402⟩,
  ⟨3308597,3607350⟩,
  ⟨3308540,3607298⟩,
  ⟨3308483,3607247⟩,
  ⟨3308426,3607195⟩,
  ⟨3308369,3607143⟩,
  ⟨3308312,3607092⟩
]

theorem screenA118500Block10016_10048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10016 screenA118500Boundary10048 screenA118500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10016 screenA118500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10048_10080 : List CellEndpoint := [
  ⟨3308255,3607040⟩,
  ⟨3308198,3606988⟩,
  ⟨3308141,3606937⟩,
  ⟨3308084,3606885⟩,
  ⟨3308027,3606833⟩,
  ⟨3307970,3606782⟩,
  ⟨3307914,3606730⟩,
  ⟨3307857,3606678⟩,
  ⟨3307800,3606627⟩,
  ⟨3307743,3606575⟩,
  ⟨3307686,3606524⟩,
  ⟨3307629,3606472⟩,
  ⟨3307572,3606420⟩,
  ⟨3307515,3606369⟩,
  ⟨3307458,3606317⟩,
  ⟨3307402,3606266⟩,
  ⟨3307345,3606214⟩,
  ⟨3307288,3606162⟩,
  ⟨3307231,3606111⟩,
  ⟨3307174,3606059⟩,
  ⟨3307117,3606008⟩,
  ⟨3307060,3605956⟩,
  ⟨3307004,3605904⟩,
  ⟨3306947,3605853⟩,
  ⟨3306890,3605801⟩,
  ⟨3306833,3605750⟩,
  ⟨3306776,3605698⟩,
  ⟨3306720,3605647⟩,
  ⟨3306663,3605595⟩,
  ⟨3306606,3605544⟩,
  ⟨3306549,3605492⟩,
  ⟨3306492,3605440⟩
]

theorem screenA118500Block10048_10080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10048 screenA118500Boundary10080 screenA118500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10048 screenA118500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10080_10112 : List CellEndpoint := [
  ⟨3306436,3605389⟩,
  ⟨3306379,3605337⟩,
  ⟨3306322,3605286⟩,
  ⟨3306265,3605234⟩,
  ⟨3306208,3605183⟩,
  ⟨3306152,3605131⟩,
  ⟨3306095,3605080⟩,
  ⟨3306038,3605028⟩,
  ⟨3305981,3604977⟩,
  ⟨3305925,3604925⟩,
  ⟨3305868,3604874⟩,
  ⟨3305811,3604822⟩,
  ⟨3305754,3604771⟩,
  ⟨3305698,3604720⟩,
  ⟨3305641,3604668⟩,
  ⟨3305584,3604617⟩,
  ⟨3305527,3604565⟩,
  ⟨3305471,3604514⟩,
  ⟨3305414,3604462⟩,
  ⟨3305357,3604411⟩,
  ⟨3305301,3604359⟩,
  ⟨3305244,3604308⟩,
  ⟨3305187,3604257⟩,
  ⟨3305131,3604205⟩,
  ⟨3305074,3604154⟩,
  ⟨3305017,3604102⟩,
  ⟨3304960,3604051⟩,
  ⟨3304904,3603999⟩,
  ⟨3304847,3603948⟩,
  ⟨3304790,3603897⟩,
  ⟨3304734,3603845⟩,
  ⟨3304677,3603794⟩
]

theorem screenA118500Block10080_10112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10080 screenA118500Boundary10112 screenA118500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10080 screenA118500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10112_10144 : List CellEndpoint := [
  ⟨3304620,3603742⟩,
  ⟨3304564,3603691⟩,
  ⟨3304507,3603640⟩,
  ⟨3304451,3603588⟩,
  ⟨3304394,3603537⟩,
  ⟨3304337,3603486⟩,
  ⟨3304281,3603434⟩,
  ⟨3304224,3603383⟩,
  ⟨3304167,3603332⟩,
  ⟨3304111,3603280⟩,
  ⟨3304054,3603229⟩,
  ⟨3303998,3603178⟩,
  ⟨3303941,3603126⟩,
  ⟨3303884,3603075⟩,
  ⟨3303828,3603024⟩,
  ⟨3303771,3602972⟩,
  ⟨3303715,3602921⟩,
  ⟨3303658,3602870⟩,
  ⟨3303601,3602818⟩,
  ⟨3303545,3602767⟩,
  ⟨3303488,3602716⟩,
  ⟨3303432,3602664⟩,
  ⟨3303375,3602613⟩,
  ⟨3303319,3602562⟩,
  ⟨3303262,3602511⟩,
  ⟨3303205,3602459⟩,
  ⟨3303149,3602408⟩,
  ⟨3303092,3602357⟩,
  ⟨3303036,3602306⟩,
  ⟨3302979,3602254⟩,
  ⟨3302923,3602203⟩,
  ⟨3302866,3602152⟩
]

theorem screenA118500Block10112_10144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10112 screenA118500Boundary10144 screenA118500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10112 screenA118500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10144_10176 : List CellEndpoint := [
  ⟨3302810,3602101⟩,
  ⟨3302753,3602049⟩,
  ⟨3302697,3601998⟩,
  ⟨3302640,3601947⟩,
  ⟨3302584,3601896⟩,
  ⟨3302527,3601844⟩,
  ⟨3302471,3601793⟩,
  ⟨3302414,3601742⟩,
  ⟨3302358,3601691⟩,
  ⟨3302301,3601640⟩,
  ⟨3302245,3601588⟩,
  ⟨3302188,3601537⟩,
  ⟨3302132,3601486⟩,
  ⟨3302075,3601435⟩,
  ⟨3302019,3601384⟩,
  ⟨3301962,3601332⟩,
  ⟨3301906,3601281⟩,
  ⟨3301850,3601230⟩,
  ⟨3301793,3601179⟩,
  ⟨3301737,3601128⟩,
  ⟨3301680,3601077⟩,
  ⟨3301624,3601025⟩,
  ⟨3301567,3600974⟩,
  ⟨3301511,3600923⟩,
  ⟨3301455,3600872⟩,
  ⟨3301398,3600821⟩,
  ⟨3301342,3600770⟩,
  ⟨3301285,3600719⟩,
  ⟨3301229,3600668⟩,
  ⟨3301173,3600616⟩,
  ⟨3301116,3600565⟩,
  ⟨3301060,3600514⟩
]

theorem screenA118500Block10144_10176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10144 screenA118500Boundary10176 screenA118500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10144 screenA118500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10176_10208 : List CellEndpoint := [
  ⟨3301003,3600463⟩,
  ⟨3300947,3600412⟩,
  ⟨3300891,3600361⟩,
  ⟨3300834,3600310⟩,
  ⟨3300778,3600259⟩,
  ⟨3300722,3600208⟩,
  ⟨3300665,3600157⟩,
  ⟨3300609,3600106⟩,
  ⟨3300553,3600054⟩,
  ⟨3300496,3600003⟩,
  ⟨3300440,3599952⟩,
  ⟨3300384,3599901⟩,
  ⟨3300327,3599850⟩,
  ⟨3300271,3599799⟩,
  ⟨3300215,3599748⟩,
  ⟨3300158,3599697⟩,
  ⟨3300102,3599646⟩,
  ⟨3300046,3599595⟩,
  ⟨3299989,3599544⟩,
  ⟨3299933,3599493⟩,
  ⟨3299877,3599442⟩,
  ⟨3299821,3599391⟩,
  ⟨3299764,3599340⟩,
  ⟨3299708,3599289⟩,
  ⟨3299652,3599238⟩,
  ⟨3299595,3599187⟩,
  ⟨3299539,3599136⟩,
  ⟨3299483,3599085⟩,
  ⟨3299427,3599034⟩,
  ⟨3299370,3598983⟩,
  ⟨3299314,3598932⟩,
  ⟨3299258,3598881⟩
]

theorem screenA118500Block10176_10208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10176 screenA118500Boundary10208 screenA118500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10176 screenA118500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10208_10240 : List CellEndpoint := [
  ⟨3299202,3598830⟩,
  ⟨3299146,3598779⟩,
  ⟨3299089,3598728⟩,
  ⟨3299033,3598677⟩,
  ⟨3298977,3598626⟩,
  ⟨3298921,3598575⟩,
  ⟨3298864,3598525⟩,
  ⟨3298808,3598474⟩,
  ⟨3298752,3598423⟩,
  ⟨3298696,3598372⟩,
  ⟨3298640,3598321⟩,
  ⟨3298583,3598270⟩,
  ⟨3298527,3598219⟩,
  ⟨3298471,3598168⟩,
  ⟨3298415,3598117⟩,
  ⟨3298359,3598066⟩,
  ⟨3298303,3598015⟩,
  ⟨3298246,3597965⟩,
  ⟨3298190,3597914⟩,
  ⟨3298134,3597863⟩,
  ⟨3298078,3597812⟩,
  ⟨3298022,3597761⟩,
  ⟨3297966,3597710⟩,
  ⟨3297909,3597659⟩,
  ⟨3297853,3597608⟩,
  ⟨3297797,3597558⟩,
  ⟨3297741,3597507⟩,
  ⟨3297685,3597456⟩,
  ⟨3297629,3597405⟩,
  ⟨3297573,3597354⟩,
  ⟨3297517,3597303⟩,
  ⟨3297460,3597253⟩
]

theorem screenA118500Block10208_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10208 screenA118500Boundary10240 screenA118500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10208 screenA118500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09728_09792 : List CellEndpoint := screenA118500Rows09728_09760++screenA118500Rows09760_09792
theorem screenA118500Block09728_09792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09728 screenA118500Boundary09792 screenA118500Rows09728_09792 :=
  screenA118500Block09728_09760.append screenA118500Block09760_09792

def screenA118500Rows09792_09856 : List CellEndpoint := screenA118500Rows09792_09824++screenA118500Rows09824_09856
theorem screenA118500Block09792_09856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09792 screenA118500Boundary09856 screenA118500Rows09792_09856 :=
  screenA118500Block09792_09824.append screenA118500Block09824_09856

def screenA118500Rows09728_09856 : List CellEndpoint := screenA118500Rows09728_09792++screenA118500Rows09792_09856
theorem screenA118500Block09728_09856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09728 screenA118500Boundary09856 screenA118500Rows09728_09856 :=
  screenA118500Block09728_09792.append screenA118500Block09792_09856

def screenA118500Rows09856_09920 : List CellEndpoint := screenA118500Rows09856_09888++screenA118500Rows09888_09920
theorem screenA118500Block09856_09920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09856 screenA118500Boundary09920 screenA118500Rows09856_09920 :=
  screenA118500Block09856_09888.append screenA118500Block09888_09920

def screenA118500Rows09920_09984 : List CellEndpoint := screenA118500Rows09920_09952++screenA118500Rows09952_09984
theorem screenA118500Block09920_09984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09920 screenA118500Boundary09984 screenA118500Rows09920_09984 :=
  screenA118500Block09920_09952.append screenA118500Block09952_09984

def screenA118500Rows09856_09984 : List CellEndpoint := screenA118500Rows09856_09920++screenA118500Rows09920_09984
theorem screenA118500Block09856_09984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09856 screenA118500Boundary09984 screenA118500Rows09856_09984 :=
  screenA118500Block09856_09920.append screenA118500Block09920_09984

def screenA118500Rows09728_09984 : List CellEndpoint := screenA118500Rows09728_09856++screenA118500Rows09856_09984
theorem screenA118500Block09728_09984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09728 screenA118500Boundary09984 screenA118500Rows09728_09984 :=
  screenA118500Block09728_09856.append screenA118500Block09856_09984

def screenA118500Rows09984_10048 : List CellEndpoint := screenA118500Rows09984_10016++screenA118500Rows10016_10048
theorem screenA118500Block09984_10048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09984 screenA118500Boundary10048 screenA118500Rows09984_10048 :=
  screenA118500Block09984_10016.append screenA118500Block10016_10048

def screenA118500Rows10048_10112 : List CellEndpoint := screenA118500Rows10048_10080++screenA118500Rows10080_10112
theorem screenA118500Block10048_10112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10048 screenA118500Boundary10112 screenA118500Rows10048_10112 :=
  screenA118500Block10048_10080.append screenA118500Block10080_10112

def screenA118500Rows09984_10112 : List CellEndpoint := screenA118500Rows09984_10048++screenA118500Rows10048_10112
theorem screenA118500Block09984_10112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09984 screenA118500Boundary10112 screenA118500Rows09984_10112 :=
  screenA118500Block09984_10048.append screenA118500Block10048_10112

def screenA118500Rows10112_10176 : List CellEndpoint := screenA118500Rows10112_10144++screenA118500Rows10144_10176
theorem screenA118500Block10112_10176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10112 screenA118500Boundary10176 screenA118500Rows10112_10176 :=
  screenA118500Block10112_10144.append screenA118500Block10144_10176

def screenA118500Rows10176_10240 : List CellEndpoint := screenA118500Rows10176_10208++screenA118500Rows10208_10240
theorem screenA118500Block10176_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10176 screenA118500Boundary10240 screenA118500Rows10176_10240 :=
  screenA118500Block10176_10208.append screenA118500Block10208_10240

def screenA118500Rows10112_10240 : List CellEndpoint := screenA118500Rows10112_10176++screenA118500Rows10176_10240
theorem screenA118500Block10112_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10112 screenA118500Boundary10240 screenA118500Rows10112_10240 :=
  screenA118500Block10112_10176.append screenA118500Block10176_10240

def screenA118500Rows09984_10240 : List CellEndpoint := screenA118500Rows09984_10112++screenA118500Rows10112_10240
theorem screenA118500Block09984_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09984 screenA118500Boundary10240 screenA118500Rows09984_10240 :=
  screenA118500Block09984_10112.append screenA118500Block10112_10240

def screenA118500Rows09728_10240 : List CellEndpoint := screenA118500Rows09728_09984++screenA118500Rows09984_10240
theorem screenA118500Block09728_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09728 screenA118500Boundary10240 screenA118500Rows09728_10240 :=
  screenA118500Block09728_09984.append screenA118500Block09984_10240

end V8.RealModel.ScreenGrid
