import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows06144_06176 : List CellEndpoint := [
  ⟨3585472,3863051⟩,
  ⟨3585387,3862971⟩,
  ⟨3585302,3862892⟩,
  ⟨3585217,3862812⟩,
  ⟨3585132,3862733⟩,
  ⟨3585046,3862653⟩,
  ⟨3584961,3862574⟩,
  ⟨3584876,3862495⟩,
  ⟨3584791,3862415⟩,
  ⟨3584706,3862336⟩,
  ⟨3584621,3862256⟩,
  ⟨3584536,3862177⟩,
  ⟨3584450,3862098⟩,
  ⟨3584365,3862018⟩,
  ⟨3584280,3861939⟩,
  ⟨3584195,3861860⟩,
  ⟨3584110,3861780⟩,
  ⟨3584025,3861701⟩,
  ⟨3583940,3861622⟩,
  ⟨3583855,3861543⟩,
  ⟨3583770,3861463⟩,
  ⟨3583685,3861384⟩,
  ⟨3583600,3861305⟩,
  ⟨3583515,3861226⟩,
  ⟨3583430,3861146⟩,
  ⟨3583345,3861067⟩,
  ⟨3583260,3860988⟩,
  ⟨3583175,3860909⟩,
  ⟨3583090,3860830⟩,
  ⟨3583005,3860750⟩,
  ⟨3582920,3860671⟩,
  ⟨3582836,3860592⟩
]

theorem screenA121100Block06144_06176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary06176 screenA121100Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6144 screenA121100Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06176_06208 : List CellEndpoint := [
  ⟨3582751,3860513⟩,
  ⟨3582666,3860434⟩,
  ⟨3582581,3860355⟩,
  ⟨3582496,3860276⟩,
  ⟨3582411,3860197⟩,
  ⟨3582326,3860118⟩,
  ⟨3582242,3860038⟩,
  ⟨3582157,3859959⟩,
  ⟨3582072,3859880⟩,
  ⟨3581987,3859801⟩,
  ⟨3581903,3859722⟩,
  ⟨3581818,3859643⟩,
  ⟨3581733,3859564⟩,
  ⟨3581648,3859485⟩,
  ⟨3581564,3859406⟩,
  ⟨3581479,3859327⟩,
  ⟨3581394,3859248⟩,
  ⟨3581310,3859170⟩,
  ⟨3581225,3859091⟩,
  ⟨3581140,3859012⟩,
  ⟨3581056,3858933⟩,
  ⟨3580971,3858854⟩,
  ⟨3580886,3858775⟩,
  ⟨3580802,3858696⟩,
  ⟨3580717,3858617⟩,
  ⟨3580633,3858538⟩,
  ⟨3580548,3858460⟩,
  ⟨3580464,3858381⟩,
  ⟨3580379,3858302⟩,
  ⟨3580294,3858223⟩,
  ⟨3580210,3858144⟩,
  ⟨3580125,3858066⟩
]

theorem screenA121100Block06176_06208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06176 screenA121100Boundary06208 screenA121100Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6176 screenA121100Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06208_06240 : List CellEndpoint := [
  ⟨3580041,3857987⟩,
  ⟨3579956,3857908⟩,
  ⟨3579872,3857829⟩,
  ⟨3579787,3857751⟩,
  ⟨3579703,3857672⟩,
  ⟨3579619,3857593⟩,
  ⟨3579534,3857515⟩,
  ⟨3579450,3857436⟩,
  ⟨3579365,3857357⟩,
  ⟨3579281,3857278⟩,
  ⟨3579197,3857200⟩,
  ⟨3579112,3857121⟩,
  ⟨3579028,3857043⟩,
  ⟨3578943,3856964⟩,
  ⟨3578859,3856885⟩,
  ⟨3578775,3856807⟩,
  ⟨3578691,3856728⟩,
  ⟨3578606,3856650⟩,
  ⟨3578522,3856571⟩,
  ⟨3578438,3856492⟩,
  ⟨3578353,3856414⟩,
  ⟨3578269,3856335⟩,
  ⟨3578185,3856257⟩,
  ⟨3578101,3856178⟩,
  ⟨3578016,3856100⟩,
  ⟨3577932,3856021⟩,
  ⟨3577848,3855943⟩,
  ⟨3577764,3855864⟩,
  ⟨3577680,3855786⟩,
  ⟨3577596,3855708⟩,
  ⟨3577511,3855629⟩,
  ⟨3577427,3855551⟩
]

theorem screenA121100Block06208_06240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06208 screenA121100Boundary06240 screenA121100Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6208 screenA121100Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06240_06272 : List CellEndpoint := [
  ⟨3577343,3855472⟩,
  ⟨3577259,3855394⟩,
  ⟨3577175,3855315⟩,
  ⟨3577091,3855237⟩,
  ⟨3577007,3855159⟩,
  ⟨3576923,3855080⟩,
  ⟨3576839,3855002⟩,
  ⟨3576754,3854924⟩,
  ⟨3576670,3854845⟩,
  ⟨3576586,3854767⟩,
  ⟨3576502,3854689⟩,
  ⟨3576418,3854610⟩,
  ⟨3576334,3854532⟩,
  ⟨3576250,3854454⟩,
  ⟨3576166,3854376⟩,
  ⟨3576082,3854297⟩,
  ⟨3575999,3854219⟩,
  ⟨3575915,3854141⟩,
  ⟨3575831,3854063⟩,
  ⟨3575747,3853985⟩,
  ⟨3575663,3853906⟩,
  ⟨3575579,3853828⟩,
  ⟨3575495,3853750⟩,
  ⟨3575411,3853672⟩,
  ⟨3575327,3853594⟩,
  ⟨3575243,3853516⟩,
  ⟨3575160,3853438⟩,
  ⟨3575076,3853359⟩,
  ⟨3574992,3853281⟩,
  ⟨3574908,3853203⟩,
  ⟨3574824,3853125⟩,
  ⟨3574741,3853047⟩
]

theorem screenA121100Block06240_06272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06240 screenA121100Boundary06272 screenA121100Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6240 screenA121100Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06272_06304 : List CellEndpoint := [
  ⟨3574657,3852969⟩,
  ⟨3574573,3852891⟩,
  ⟨3574489,3852813⟩,
  ⟨3574406,3852735⟩,
  ⟨3574322,3852657⟩,
  ⟨3574238,3852579⟩,
  ⟨3574154,3852501⟩,
  ⟨3574071,3852423⟩,
  ⟨3573987,3852345⟩,
  ⟨3573903,3852267⟩,
  ⟨3573820,3852189⟩,
  ⟨3573736,3852111⟩,
  ⟨3573652,3852033⟩,
  ⟨3573569,3851955⟩,
  ⟨3573485,3851877⟩,
  ⟨3573402,3851800⟩,
  ⟨3573318,3851722⟩,
  ⟨3573235,3851644⟩,
  ⟨3573151,3851566⟩,
  ⟨3573067,3851488⟩,
  ⟨3572984,3851410⟩,
  ⟨3572900,3851332⟩,
  ⟨3572817,3851255⟩,
  ⟨3572733,3851177⟩,
  ⟨3572650,3851099⟩,
  ⟨3572566,3851021⟩,
  ⟨3572483,3850944⟩,
  ⟨3572399,3850866⟩,
  ⟨3572316,3850788⟩,
  ⟨3572233,3850710⟩,
  ⟨3572149,3850633⟩,
  ⟨3572066,3850555⟩
]

theorem screenA121100Block06272_06304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06272 screenA121100Boundary06304 screenA121100Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6272 screenA121100Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06304_06336 : List CellEndpoint := [
  ⟨3571982,3850477⟩,
  ⟨3571899,3850399⟩,
  ⟨3571816,3850322⟩,
  ⟨3571732,3850244⟩,
  ⟨3571649,3850166⟩,
  ⟨3571565,3850089⟩,
  ⟨3571482,3850011⟩,
  ⟨3571399,3849934⟩,
  ⟨3571315,3849856⟩,
  ⟨3571232,3849778⟩,
  ⟨3571149,3849701⟩,
  ⟨3571066,3849623⟩,
  ⟨3570982,3849546⟩,
  ⟨3570899,3849468⟩,
  ⟨3570816,3849390⟩,
  ⟨3570733,3849313⟩,
  ⟨3570649,3849235⟩,
  ⟨3570566,3849158⟩,
  ⟨3570483,3849080⟩,
  ⟨3570400,3849003⟩,
  ⟨3570317,3848925⟩,
  ⟨3570233,3848848⟩,
  ⟨3570150,3848770⟩,
  ⟨3570067,3848693⟩,
  ⟨3569984,3848616⟩,
  ⟨3569901,3848538⟩,
  ⟨3569818,3848461⟩,
  ⟨3569735,3848383⟩,
  ⟨3569652,3848306⟩,
  ⟨3569568,3848228⟩,
  ⟨3569485,3848151⟩,
  ⟨3569402,3848074⟩
]

theorem screenA121100Block06304_06336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06304 screenA121100Boundary06336 screenA121100Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6304 screenA121100Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06336_06368 : List CellEndpoint := [
  ⟨3569319,3847996⟩,
  ⟨3569236,3847919⟩,
  ⟨3569153,3847842⟩,
  ⟨3569070,3847764⟩,
  ⟨3568987,3847687⟩,
  ⟨3568904,3847610⟩,
  ⟨3568821,3847532⟩,
  ⟨3568738,3847455⟩,
  ⟨3568655,3847378⟩,
  ⟨3568572,3847301⟩,
  ⟨3568489,3847223⟩,
  ⟨3568407,3847146⟩,
  ⟨3568324,3847069⟩,
  ⟨3568241,3846992⟩,
  ⟨3568158,3846915⟩,
  ⟨3568075,3846837⟩,
  ⟨3567992,3846760⟩,
  ⟨3567909,3846683⟩,
  ⟨3567826,3846606⟩,
  ⟨3567744,3846529⟩,
  ⟨3567661,3846452⟩,
  ⟨3567578,3846374⟩,
  ⟨3567495,3846297⟩,
  ⟨3567412,3846220⟩,
  ⟨3567329,3846143⟩,
  ⟨3567247,3846066⟩,
  ⟨3567164,3845989⟩,
  ⟨3567081,3845912⟩,
  ⟨3566998,3845835⟩,
  ⟨3566916,3845758⟩,
  ⟨3566833,3845681⟩,
  ⟨3566750,3845604⟩
]

theorem screenA121100Block06336_06368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06336 screenA121100Boundary06368 screenA121100Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6336 screenA121100Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06368_06400 : List CellEndpoint := [
  ⟨3566668,3845527⟩,
  ⟨3566585,3845450⟩,
  ⟨3566502,3845373⟩,
  ⟨3566420,3845296⟩,
  ⟨3566337,3845219⟩,
  ⟨3566254,3845142⟩,
  ⟨3566172,3845065⟩,
  ⟨3566089,3844988⟩,
  ⟨3566006,3844911⟩,
  ⟨3565924,3844834⟩,
  ⟨3565841,3844757⟩,
  ⟨3565759,3844680⟩,
  ⟨3565676,3844603⟩,
  ⟨3565594,3844527⟩,
  ⟨3565511,3844450⟩,
  ⟨3565428,3844373⟩,
  ⟨3565346,3844296⟩,
  ⟨3565263,3844219⟩,
  ⟨3565181,3844142⟩,
  ⟨3565098,3844066⟩,
  ⟨3565016,3843989⟩,
  ⟨3564933,3843912⟩,
  ⟨3564851,3843835⟩,
  ⟨3564769,3843758⟩,
  ⟨3564686,3843682⟩,
  ⟨3564604,3843605⟩,
  ⟨3564521,3843528⟩,
  ⟨3564439,3843451⟩,
  ⟨3564357,3843375⟩,
  ⟨3564274,3843298⟩,
  ⟨3564192,3843221⟩,
  ⟨3564109,3843145⟩
]

theorem screenA121100Block06368_06400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06368 screenA121100Boundary06400 screenA121100Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6368 screenA121100Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06400_06432 : List CellEndpoint := [
  ⟨3564027,3843068⟩,
  ⟨3563945,3842991⟩,
  ⟨3563862,3842915⟩,
  ⟨3563780,3842838⟩,
  ⟨3563698,3842761⟩,
  ⟨3563616,3842685⟩,
  ⟨3563533,3842608⟩,
  ⟨3563451,3842532⟩,
  ⟨3563369,3842455⟩,
  ⟨3563287,3842378⟩,
  ⟨3563204,3842302⟩,
  ⟨3563122,3842225⟩,
  ⟨3563040,3842149⟩,
  ⟨3562958,3842072⟩,
  ⟨3562876,3841996⟩,
  ⟨3562793,3841919⟩,
  ⟨3562711,3841843⟩,
  ⟨3562629,3841766⟩,
  ⟨3562547,3841690⟩,
  ⟨3562465,3841613⟩,
  ⟨3562383,3841537⟩,
  ⟨3562300,3841460⟩,
  ⟨3562218,3841384⟩,
  ⟨3562136,3841308⟩,
  ⟨3562054,3841231⟩,
  ⟨3561972,3841155⟩,
  ⟨3561890,3841078⟩,
  ⟨3561808,3841002⟩,
  ⟨3561726,3840926⟩,
  ⟨3561644,3840849⟩,
  ⟨3561562,3840773⟩,
  ⟨3561480,3840697⟩
]

theorem screenA121100Block06400_06432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06400 screenA121100Boundary06432 screenA121100Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6400 screenA121100Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06432_06464 : List CellEndpoint := [
  ⟨3561398,3840620⟩,
  ⟨3561316,3840544⟩,
  ⟨3561234,3840468⟩,
  ⟨3561152,3840391⟩,
  ⟨3561070,3840315⟩,
  ⟨3560988,3840239⟩,
  ⟨3560906,3840162⟩,
  ⟨3560824,3840086⟩,
  ⟨3560742,3840010⟩,
  ⟨3560660,3839934⟩,
  ⟨3560579,3839857⟩,
  ⟨3560497,3839781⟩,
  ⟨3560415,3839705⟩,
  ⟨3560333,3839629⟩,
  ⟨3560251,3839553⟩,
  ⟨3560169,3839476⟩,
  ⟨3560087,3839400⟩,
  ⟨3560006,3839324⟩,
  ⟨3559924,3839248⟩,
  ⟨3559842,3839172⟩,
  ⟨3559760,3839096⟩,
  ⟨3559679,3839020⟩,
  ⟨3559597,3838944⟩,
  ⟨3559515,3838867⟩,
  ⟨3559433,3838791⟩,
  ⟨3559352,3838715⟩,
  ⟨3559270,3838639⟩,
  ⟨3559188,3838563⟩,
  ⟨3559106,3838487⟩,
  ⟨3559025,3838411⟩,
  ⟨3558943,3838335⟩,
  ⟨3558861,3838259⟩
]

theorem screenA121100Block06432_06464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06432 screenA121100Boundary06464 screenA121100Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6432 screenA121100Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06464_06496 : List CellEndpoint := [
  ⟨3558780,3838183⟩,
  ⟨3558698,3838107⟩,
  ⟨3558616,3838031⟩,
  ⟨3558535,3837955⟩,
  ⟨3558453,3837879⟩,
  ⟨3558372,3837803⟩,
  ⟨3558290,3837727⟩,
  ⟨3558208,3837651⟩,
  ⟨3558127,3837575⟩,
  ⟨3558045,3837500⟩,
  ⟨3557964,3837424⟩,
  ⟨3557882,3837348⟩,
  ⟨3557801,3837272⟩,
  ⟨3557719,3837196⟩,
  ⟨3557638,3837120⟩,
  ⟨3557556,3837044⟩,
  ⟨3557475,3836969⟩,
  ⟨3557393,3836893⟩,
  ⟨3557312,3836817⟩,
  ⟨3557230,3836741⟩,
  ⟨3557149,3836665⟩,
  ⟨3557067,3836590⟩,
  ⟨3556986,3836514⟩,
  ⟨3556905,3836438⟩,
  ⟨3556823,3836362⟩,
  ⟨3556742,3836287⟩,
  ⟨3556660,3836211⟩,
  ⟨3556579,3836135⟩,
  ⟨3556498,3836059⟩,
  ⟨3556416,3835984⟩,
  ⟨3556335,3835908⟩,
  ⟨3556254,3835832⟩
]

theorem screenA121100Block06464_06496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06464 screenA121100Boundary06496 screenA121100Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6464 screenA121100Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06496_06528 : List CellEndpoint := [
  ⟨3556172,3835757⟩,
  ⟨3556091,3835681⟩,
  ⟨3556010,3835605⟩,
  ⟨3555929,3835530⟩,
  ⟨3555847,3835454⟩,
  ⟨3555766,3835379⟩,
  ⟨3555685,3835303⟩,
  ⟨3555604,3835227⟩,
  ⟨3555522,3835152⟩,
  ⟨3555441,3835076⟩,
  ⟨3555360,3835001⟩,
  ⟨3555279,3834925⟩,
  ⟨3555197,3834850⟩,
  ⟨3555116,3834774⟩,
  ⟨3555035,3834698⟩,
  ⟨3554954,3834623⟩,
  ⟨3554873,3834547⟩,
  ⟨3554792,3834472⟩,
  ⟨3554711,3834396⟩,
  ⟨3554629,3834321⟩,
  ⟨3554548,3834246⟩,
  ⟨3554467,3834170⟩,
  ⟨3554386,3834095⟩,
  ⟨3554305,3834019⟩,
  ⟨3554224,3833944⟩,
  ⟨3554143,3833868⟩,
  ⟨3554062,3833793⟩,
  ⟨3553981,3833718⟩,
  ⟨3553900,3833642⟩,
  ⟨3553819,3833567⟩,
  ⟨3553738,3833492⟩,
  ⟨3553657,3833416⟩
]

theorem screenA121100Block06496_06528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06496 screenA121100Boundary06528 screenA121100Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6496 screenA121100Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06528_06560 : List CellEndpoint := [
  ⟨3553576,3833341⟩,
  ⟨3553495,3833265⟩,
  ⟨3553414,3833190⟩,
  ⟨3553333,3833115⟩,
  ⟨3553252,3833040⟩,
  ⟨3553171,3832964⟩,
  ⟨3553090,3832889⟩,
  ⟨3553009,3832814⟩,
  ⟨3552929,3832738⟩,
  ⟨3552848,3832663⟩,
  ⟨3552767,3832588⟩,
  ⟨3552686,3832513⟩,
  ⟨3552605,3832438⟩,
  ⟨3552524,3832362⟩,
  ⟨3552443,3832287⟩,
  ⟨3552363,3832212⟩,
  ⟨3552282,3832137⟩,
  ⟨3552201,3832062⟩,
  ⟨3552120,3831987⟩,
  ⟨3552039,3831911⟩,
  ⟨3551959,3831836⟩,
  ⟨3551878,3831761⟩,
  ⟨3551797,3831686⟩,
  ⟨3551716,3831611⟩,
  ⟨3551636,3831536⟩,
  ⟨3551555,3831461⟩,
  ⟨3551474,3831386⟩,
  ⟨3551394,3831311⟩,
  ⟨3551313,3831236⟩,
  ⟨3551232,3831160⟩,
  ⟨3551152,3831085⟩,
  ⟨3551071,3831010⟩
]

theorem screenA121100Block06528_06560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06528 screenA121100Boundary06560 screenA121100Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6528 screenA121100Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06560_06592 : List CellEndpoint := [
  ⟨3550990,3830935⟩,
  ⟨3550910,3830860⟩,
  ⟨3550829,3830785⟩,
  ⟨3550748,3830710⟩,
  ⟨3550668,3830635⟩,
  ⟨3550587,3830561⟩,
  ⟨3550507,3830486⟩,
  ⟨3550426,3830411⟩,
  ⟨3550346,3830336⟩,
  ⟨3550265,3830261⟩,
  ⟨3550184,3830186⟩,
  ⟨3550104,3830111⟩,
  ⟨3550023,3830036⟩,
  ⟨3549943,3829961⟩,
  ⟨3549862,3829886⟩,
  ⟨3549782,3829811⟩,
  ⟨3549701,3829737⟩,
  ⟨3549621,3829662⟩,
  ⟨3549540,3829587⟩,
  ⟨3549460,3829512⟩,
  ⟨3549380,3829437⟩,
  ⟨3549299,3829363⟩,
  ⟨3549219,3829288⟩,
  ⟨3549138,3829213⟩,
  ⟨3549058,3829138⟩,
  ⟨3548978,3829063⟩,
  ⟨3548897,3828989⟩,
  ⟨3548817,3828914⟩,
  ⟨3548736,3828839⟩,
  ⟨3548656,3828764⟩,
  ⟨3548576,3828690⟩,
  ⟨3548495,3828615⟩
]

theorem screenA121100Block06560_06592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06560 screenA121100Boundary06592 screenA121100Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6560 screenA121100Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06592_06624 : List CellEndpoint := [
  ⟨3548415,3828540⟩,
  ⟨3548335,3828466⟩,
  ⟨3548255,3828391⟩,
  ⟨3548174,3828316⟩,
  ⟨3548094,3828242⟩,
  ⟨3548014,3828167⟩,
  ⟨3547933,3828092⟩,
  ⟨3547853,3828018⟩,
  ⟨3547773,3827943⟩,
  ⟨3547693,3827869⟩,
  ⟨3547613,3827794⟩,
  ⟨3547532,3827719⟩,
  ⟨3547452,3827645⟩,
  ⟨3547372,3827570⟩,
  ⟨3547292,3827496⟩,
  ⟨3547212,3827421⟩,
  ⟨3547132,3827347⟩,
  ⟨3547051,3827272⟩,
  ⟨3546971,3827198⟩,
  ⟨3546891,3827123⟩,
  ⟨3546811,3827049⟩,
  ⟨3546731,3826974⟩,
  ⟨3546651,3826900⟩,
  ⟨3546571,3826825⟩,
  ⟨3546491,3826751⟩,
  ⟨3546411,3826676⟩,
  ⟨3546331,3826602⟩,
  ⟨3546251,3826528⟩,
  ⟨3546171,3826453⟩,
  ⟨3546091,3826379⟩,
  ⟨3546011,3826304⟩,
  ⟨3545931,3826230⟩
]

theorem screenA121100Block06592_06624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06592 screenA121100Boundary06624 screenA121100Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6592 screenA121100Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06624_06656 : List CellEndpoint := [
  ⟨3545851,3826156⟩,
  ⟨3545771,3826081⟩,
  ⟨3545691,3826007⟩,
  ⟨3545611,3825933⟩,
  ⟨3545531,3825858⟩,
  ⟨3545451,3825784⟩,
  ⟨3545371,3825710⟩,
  ⟨3545291,3825635⟩,
  ⟨3545211,3825561⟩,
  ⟨3545131,3825487⟩,
  ⟨3545051,3825412⟩,
  ⟨3544971,3825338⟩,
  ⟨3544892,3825264⟩,
  ⟨3544812,3825190⟩,
  ⟨3544732,3825115⟩,
  ⟨3544652,3825041⟩,
  ⟨3544572,3824967⟩,
  ⟨3544492,3824893⟩,
  ⟨3544413,3824819⟩,
  ⟨3544333,3824744⟩,
  ⟨3544253,3824670⟩,
  ⟨3544173,3824596⟩,
  ⟨3544093,3824522⟩,
  ⟨3544014,3824448⟩,
  ⟨3543934,3824374⟩,
  ⟨3543854,3824300⟩,
  ⟨3543775,3824225⟩,
  ⟨3543695,3824151⟩,
  ⟨3543615,3824077⟩,
  ⟨3543535,3824003⟩,
  ⟨3543456,3823929⟩,
  ⟨3543376,3823855⟩
]

theorem screenA121100Block06624_06656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06624 screenA121100Boundary06656 screenA121100Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6624 screenA121100Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06144_06208 : List CellEndpoint := screenA121100Rows06144_06176++screenA121100Rows06176_06208
theorem screenA121100Block06144_06208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary06208 screenA121100Rows06144_06208 :=
  screenA121100Block06144_06176.append screenA121100Block06176_06208

def screenA121100Rows06208_06272 : List CellEndpoint := screenA121100Rows06208_06240++screenA121100Rows06240_06272
theorem screenA121100Block06208_06272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06208 screenA121100Boundary06272 screenA121100Rows06208_06272 :=
  screenA121100Block06208_06240.append screenA121100Block06240_06272

def screenA121100Rows06144_06272 : List CellEndpoint := screenA121100Rows06144_06208++screenA121100Rows06208_06272
theorem screenA121100Block06144_06272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary06272 screenA121100Rows06144_06272 :=
  screenA121100Block06144_06208.append screenA121100Block06208_06272

def screenA121100Rows06272_06336 : List CellEndpoint := screenA121100Rows06272_06304++screenA121100Rows06304_06336
theorem screenA121100Block06272_06336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06272 screenA121100Boundary06336 screenA121100Rows06272_06336 :=
  screenA121100Block06272_06304.append screenA121100Block06304_06336

def screenA121100Rows06336_06400 : List CellEndpoint := screenA121100Rows06336_06368++screenA121100Rows06368_06400
theorem screenA121100Block06336_06400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06336 screenA121100Boundary06400 screenA121100Rows06336_06400 :=
  screenA121100Block06336_06368.append screenA121100Block06368_06400

def screenA121100Rows06272_06400 : List CellEndpoint := screenA121100Rows06272_06336++screenA121100Rows06336_06400
theorem screenA121100Block06272_06400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06272 screenA121100Boundary06400 screenA121100Rows06272_06400 :=
  screenA121100Block06272_06336.append screenA121100Block06336_06400

def screenA121100Rows06144_06400 : List CellEndpoint := screenA121100Rows06144_06272++screenA121100Rows06272_06400
theorem screenA121100Block06144_06400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary06400 screenA121100Rows06144_06400 :=
  screenA121100Block06144_06272.append screenA121100Block06272_06400

def screenA121100Rows06400_06464 : List CellEndpoint := screenA121100Rows06400_06432++screenA121100Rows06432_06464
theorem screenA121100Block06400_06464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06400 screenA121100Boundary06464 screenA121100Rows06400_06464 :=
  screenA121100Block06400_06432.append screenA121100Block06432_06464

def screenA121100Rows06464_06528 : List CellEndpoint := screenA121100Rows06464_06496++screenA121100Rows06496_06528
theorem screenA121100Block06464_06528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06464 screenA121100Boundary06528 screenA121100Rows06464_06528 :=
  screenA121100Block06464_06496.append screenA121100Block06496_06528

def screenA121100Rows06400_06528 : List CellEndpoint := screenA121100Rows06400_06464++screenA121100Rows06464_06528
theorem screenA121100Block06400_06528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06400 screenA121100Boundary06528 screenA121100Rows06400_06528 :=
  screenA121100Block06400_06464.append screenA121100Block06464_06528

def screenA121100Rows06528_06592 : List CellEndpoint := screenA121100Rows06528_06560++screenA121100Rows06560_06592
theorem screenA121100Block06528_06592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06528 screenA121100Boundary06592 screenA121100Rows06528_06592 :=
  screenA121100Block06528_06560.append screenA121100Block06560_06592

def screenA121100Rows06592_06656 : List CellEndpoint := screenA121100Rows06592_06624++screenA121100Rows06624_06656
theorem screenA121100Block06592_06656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06592 screenA121100Boundary06656 screenA121100Rows06592_06656 :=
  screenA121100Block06592_06624.append screenA121100Block06624_06656

def screenA121100Rows06528_06656 : List CellEndpoint := screenA121100Rows06528_06592++screenA121100Rows06592_06656
theorem screenA121100Block06528_06656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06528 screenA121100Boundary06656 screenA121100Rows06528_06656 :=
  screenA121100Block06528_06592.append screenA121100Block06592_06656

def screenA121100Rows06400_06656 : List CellEndpoint := screenA121100Rows06400_06528++screenA121100Rows06528_06656
theorem screenA121100Block06400_06656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06400 screenA121100Boundary06656 screenA121100Rows06400_06656 :=
  screenA121100Block06400_06528.append screenA121100Block06528_06656

def screenA121100Rows06144_06656 : List CellEndpoint := screenA121100Rows06144_06400++screenA121100Rows06400_06656
theorem screenA121100Block06144_06656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary06656 screenA121100Rows06144_06656 :=
  screenA121100Block06144_06400.append screenA121100Block06400_06656

end V8.RealModel.ScreenGrid
