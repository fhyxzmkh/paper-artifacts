import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows14336_14368 : List CellEndpoint := [
  ⟨3126617,3447347⟩,
  ⟨3126573,3447310⟩,
  ⟨3126530,3447272⟩,
  ⟨3126486,3447234⟩,
  ⟨3126443,3447197⟩,
  ⟨3126400,3447159⟩,
  ⟨3126356,3447121⟩,
  ⟨3126313,3447084⟩,
  ⟨3126269,3447046⟩,
  ⟨3126226,3447008⟩,
  ⟨3126183,3446971⟩,
  ⟨3126139,3446933⟩,
  ⟨3126096,3446895⟩,
  ⟨3126052,3446858⟩,
  ⟨3126009,3446820⟩,
  ⟨3125966,3446782⟩,
  ⟨3125922,3446745⟩,
  ⟨3125879,3446707⟩,
  ⟨3125836,3446669⟩,
  ⟨3125792,3446632⟩,
  ⟨3125749,3446594⟩,
  ⟨3125706,3446557⟩,
  ⟨3125662,3446519⟩,
  ⟨3125619,3446481⟩,
  ⟨3125575,3446444⟩,
  ⟨3125532,3446406⟩,
  ⟨3125489,3446368⟩,
  ⟨3125445,3446331⟩,
  ⟨3125402,3446293⟩,
  ⟨3125359,3446255⟩,
  ⟨3125315,3446218⟩,
  ⟨3125272,3446180⟩
]

theorem screenA130300Block14336_14368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary14368 screenA130300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14336 screenA130300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14368_14400 : List CellEndpoint := [
  ⟨3125229,3446143⟩,
  ⟨3125185,3446105⟩,
  ⟨3125142,3446067⟩,
  ⟨3125099,3446030⟩,
  ⟨3125055,3445992⟩,
  ⟨3125012,3445955⟩,
  ⟨3124969,3445917⟩,
  ⟨3124926,3445879⟩,
  ⟨3124882,3445842⟩,
  ⟨3124839,3445804⟩,
  ⟨3124796,3445767⟩,
  ⟨3124752,3445729⟩,
  ⟨3124709,3445691⟩,
  ⟨3124666,3445654⟩,
  ⟨3124622,3445616⟩,
  ⟨3124579,3445579⟩,
  ⟨3124536,3445541⟩,
  ⟨3124492,3445503⟩,
  ⟨3124449,3445466⟩,
  ⟨3124406,3445428⟩,
  ⟨3124363,3445391⟩,
  ⟨3124319,3445353⟩,
  ⟨3124276,3445316⟩,
  ⟨3124233,3445278⟩,
  ⟨3124189,3445241⟩,
  ⟨3124146,3445203⟩,
  ⟨3124103,3445165⟩,
  ⟨3124060,3445128⟩,
  ⟨3124016,3445090⟩,
  ⟨3123973,3445053⟩,
  ⟨3123930,3445015⟩,
  ⟨3123887,3444978⟩
]

theorem screenA130300Block14368_14400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14368 screenA130300Boundary14400 screenA130300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14368 screenA130300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14400_14432 : List CellEndpoint := [
  ⟨3123843,3444940⟩,
  ⟨3123800,3444903⟩,
  ⟨3123757,3444865⟩,
  ⟨3123714,3444827⟩,
  ⟨3123670,3444790⟩,
  ⟨3123627,3444752⟩,
  ⟨3123584,3444715⟩,
  ⟨3123541,3444677⟩,
  ⟨3123497,3444640⟩,
  ⟨3123454,3444602⟩,
  ⟨3123411,3444565⟩,
  ⟨3123368,3444527⟩,
  ⟨3123324,3444490⟩,
  ⟨3123281,3444452⟩,
  ⟨3123238,3444415⟩,
  ⟨3123195,3444377⟩,
  ⟨3123152,3444340⟩,
  ⟨3123108,3444302⟩,
  ⟨3123065,3444265⟩,
  ⟨3123022,3444227⟩,
  ⟨3122979,3444190⟩,
  ⟨3122935,3444152⟩,
  ⟨3122892,3444115⟩,
  ⟨3122849,3444077⟩,
  ⟨3122806,3444040⟩,
  ⟨3122763,3444002⟩,
  ⟨3122719,3443965⟩,
  ⟨3122676,3443927⟩,
  ⟨3122633,3443890⟩,
  ⟨3122590,3443852⟩,
  ⟨3122547,3443815⟩,
  ⟨3122503,3443777⟩
]

theorem screenA130300Block14400_14432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14400 screenA130300Boundary14432 screenA130300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14400 screenA130300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14432_14464 : List CellEndpoint := [
  ⟨3122460,3443740⟩,
  ⟨3122417,3443702⟩,
  ⟨3122374,3443665⟩,
  ⟨3122331,3443627⟩,
  ⟨3122287,3443590⟩,
  ⟨3122244,3443553⟩,
  ⟨3122201,3443515⟩,
  ⟨3122158,3443478⟩,
  ⟨3122115,3443440⟩,
  ⟨3122071,3443403⟩,
  ⟨3122028,3443365⟩,
  ⟨3121985,3443328⟩,
  ⟨3121942,3443290⟩,
  ⟨3121899,3443253⟩,
  ⟨3121856,3443216⟩,
  ⟨3121812,3443178⟩,
  ⟨3121769,3443141⟩,
  ⟨3121726,3443103⟩,
  ⟨3121683,3443066⟩,
  ⟨3121640,3443028⟩,
  ⟨3121597,3442991⟩,
  ⟨3121553,3442953⟩,
  ⟨3121510,3442916⟩,
  ⟨3121467,3442879⟩,
  ⟨3121424,3442841⟩,
  ⟨3121381,3442804⟩,
  ⟨3121338,3442766⟩,
  ⟨3121295,3442729⟩,
  ⟨3121251,3442692⟩,
  ⟨3121208,3442654⟩,
  ⟨3121165,3442617⟩,
  ⟨3121122,3442579⟩
]

theorem screenA130300Block14432_14464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14432 screenA130300Boundary14464 screenA130300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14432 screenA130300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14464_14496 : List CellEndpoint := [
  ⟨3121079,3442542⟩,
  ⟨3121036,3442505⟩,
  ⟨3120993,3442467⟩,
  ⟨3120949,3442430⟩,
  ⟨3120906,3442392⟩,
  ⟨3120863,3442355⟩,
  ⟨3120820,3442318⟩,
  ⟨3120777,3442280⟩,
  ⟨3120734,3442243⟩,
  ⟨3120691,3442205⟩,
  ⟨3120648,3442168⟩,
  ⟨3120605,3442131⟩,
  ⟨3120561,3442093⟩,
  ⟨3120518,3442056⟩,
  ⟨3120475,3442019⟩,
  ⟨3120432,3441981⟩,
  ⟨3120389,3441944⟩,
  ⟨3120346,3441906⟩,
  ⟨3120303,3441869⟩,
  ⟨3120260,3441832⟩,
  ⟨3120217,3441794⟩,
  ⟨3120174,3441757⟩,
  ⟨3120131,3441720⟩,
  ⟨3120087,3441682⟩,
  ⟨3120044,3441645⟩,
  ⟨3120001,3441608⟩,
  ⟨3119958,3441570⟩,
  ⟨3119915,3441533⟩,
  ⟨3119872,3441496⟩,
  ⟨3119829,3441458⟩,
  ⟨3119786,3441421⟩,
  ⟨3119743,3441384⟩
]

theorem screenA130300Block14464_14496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14464 screenA130300Boundary14496 screenA130300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14464 screenA130300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14496_14528 : List CellEndpoint := [
  ⟨3119700,3441346⟩,
  ⟨3119657,3441309⟩,
  ⟨3119614,3441272⟩,
  ⟨3119571,3441234⟩,
  ⟨3119528,3441197⟩,
  ⟨3119485,3441160⟩,
  ⟨3119442,3441122⟩,
  ⟨3119399,3441085⟩,
  ⟨3119356,3441048⟩,
  ⟨3119312,3441010⟩,
  ⟨3119269,3440973⟩,
  ⟨3119226,3440936⟩,
  ⟨3119183,3440899⟩,
  ⟨3119140,3440861⟩,
  ⟨3119097,3440824⟩,
  ⟨3119054,3440787⟩,
  ⟨3119011,3440749⟩,
  ⟨3118968,3440712⟩,
  ⟨3118925,3440675⟩,
  ⟨3118882,3440637⟩,
  ⟨3118839,3440600⟩,
  ⟨3118796,3440563⟩,
  ⟨3118753,3440526⟩,
  ⟨3118710,3440488⟩,
  ⟨3118667,3440451⟩,
  ⟨3118624,3440414⟩,
  ⟨3118581,3440377⟩,
  ⟨3118538,3440339⟩,
  ⟨3118495,3440302⟩,
  ⟨3118452,3440265⟩,
  ⟨3118409,3440227⟩,
  ⟨3118366,3440190⟩
]

theorem screenA130300Block14496_14528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14496 screenA130300Boundary14528 screenA130300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14496 screenA130300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14528_14560 : List CellEndpoint := [
  ⟨3118323,3440153⟩,
  ⟨3118280,3440116⟩,
  ⟨3118237,3440078⟩,
  ⟨3118194,3440041⟩,
  ⟨3118151,3440004⟩,
  ⟨3118108,3439967⟩,
  ⟨3118065,3439929⟩,
  ⟨3118022,3439892⟩,
  ⟨3117979,3439855⟩,
  ⟨3117936,3439818⟩,
  ⟨3117894,3439780⟩,
  ⟨3117851,3439743⟩,
  ⟨3117808,3439706⟩,
  ⟨3117765,3439669⟩,
  ⟨3117722,3439632⟩,
  ⟨3117679,3439594⟩,
  ⟨3117636,3439557⟩,
  ⟨3117593,3439520⟩,
  ⟨3117550,3439483⟩,
  ⟨3117507,3439445⟩,
  ⟨3117464,3439408⟩,
  ⟨3117421,3439371⟩,
  ⟨3117378,3439334⟩,
  ⟨3117335,3439297⟩,
  ⟨3117292,3439259⟩,
  ⟨3117249,3439222⟩,
  ⟨3117206,3439185⟩,
  ⟨3117163,3439148⟩,
  ⟨3117120,3439111⟩,
  ⟨3117078,3439073⟩,
  ⟨3117035,3439036⟩,
  ⟨3116992,3438999⟩
]

theorem screenA130300Block14528_14560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14528 screenA130300Boundary14560 screenA130300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14528 screenA130300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14560_14592 : List CellEndpoint := [
  ⟨3116949,3438962⟩,
  ⟨3116906,3438925⟩,
  ⟨3116863,3438887⟩,
  ⟨3116820,3438850⟩,
  ⟨3116777,3438813⟩,
  ⟨3116734,3438776⟩,
  ⟨3116691,3438739⟩,
  ⟨3116648,3438702⟩,
  ⟨3116605,3438664⟩,
  ⟨3116563,3438627⟩,
  ⟨3116520,3438590⟩,
  ⟨3116477,3438553⟩,
  ⟨3116434,3438516⟩,
  ⟨3116391,3438479⟩,
  ⟨3116348,3438441⟩,
  ⟨3116305,3438404⟩,
  ⟨3116262,3438367⟩,
  ⟨3116219,3438330⟩,
  ⟨3116177,3438293⟩,
  ⟨3116134,3438256⟩,
  ⟨3116091,3438219⟩,
  ⟨3116048,3438181⟩,
  ⟨3116005,3438144⟩,
  ⟨3115962,3438107⟩,
  ⟨3115919,3438070⟩,
  ⟨3115876,3438033⟩,
  ⟨3115834,3437996⟩,
  ⟨3115791,3437959⟩,
  ⟨3115748,3437921⟩,
  ⟨3115705,3437884⟩,
  ⟨3115662,3437847⟩,
  ⟨3115619,3437810⟩
]

theorem screenA130300Block14560_14592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14560 screenA130300Boundary14592 screenA130300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14560 screenA130300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14592_14624 : List CellEndpoint := [
  ⟨3115576,3437773⟩,
  ⟨3115533,3437736⟩,
  ⟨3115491,3437699⟩,
  ⟨3115448,3437662⟩,
  ⟨3115405,3437625⟩,
  ⟨3115362,3437587⟩,
  ⟨3115319,3437550⟩,
  ⟨3115276,3437513⟩,
  ⟨3115234,3437476⟩,
  ⟨3115191,3437439⟩,
  ⟨3115148,3437402⟩,
  ⟨3115105,3437365⟩,
  ⟨3115062,3437328⟩,
  ⟨3115019,3437291⟩,
  ⟨3114977,3437254⟩,
  ⟨3114934,3437217⟩,
  ⟨3114891,3437179⟩,
  ⟨3114848,3437142⟩,
  ⟨3114805,3437105⟩,
  ⟨3114762,3437068⟩,
  ⟨3114720,3437031⟩,
  ⟨3114677,3436994⟩,
  ⟨3114634,3436957⟩,
  ⟨3114591,3436920⟩,
  ⟨3114548,3436883⟩,
  ⟨3114506,3436846⟩,
  ⟨3114463,3436809⟩,
  ⟨3114420,3436772⟩,
  ⟨3114377,3436735⟩,
  ⟨3114334,3436698⟩,
  ⟨3114292,3436661⟩,
  ⟨3114249,3436623⟩
]

theorem screenA130300Block14592_14624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14592 screenA130300Boundary14624 screenA130300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14592 screenA130300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14624_14656 : List CellEndpoint := [
  ⟨3114206,3436586⟩,
  ⟨3114163,3436549⟩,
  ⟨3114120,3436512⟩,
  ⟨3114078,3436475⟩,
  ⟨3114035,3436438⟩,
  ⟨3113992,3436401⟩,
  ⟨3113949,3436364⟩,
  ⟨3113907,3436327⟩,
  ⟨3113864,3436290⟩,
  ⟨3113821,3436253⟩,
  ⟨3113778,3436216⟩,
  ⟨3113736,3436179⟩,
  ⟨3113693,3436142⟩,
  ⟨3113650,3436105⟩,
  ⟨3113607,3436068⟩,
  ⟨3113564,3436031⟩,
  ⟨3113522,3435994⟩,
  ⟨3113479,3435957⟩,
  ⟨3113436,3435920⟩,
  ⟨3113394,3435883⟩,
  ⟨3113351,3435846⟩,
  ⟨3113308,3435809⟩,
  ⟨3113265,3435772⟩,
  ⟨3113223,3435735⟩,
  ⟨3113180,3435698⟩,
  ⟨3113137,3435661⟩,
  ⟨3113094,3435624⟩,
  ⟨3113052,3435587⟩,
  ⟨3113009,3435550⟩,
  ⟨3112966,3435513⟩,
  ⟨3112923,3435476⟩,
  ⟨3112881,3435439⟩
]

theorem screenA130300Block14624_14656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14624 screenA130300Boundary14656 screenA130300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14624 screenA130300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14656_14688 : List CellEndpoint := [
  ⟨3112838,3435402⟩,
  ⟨3112795,3435365⟩,
  ⟨3112753,3435328⟩,
  ⟨3112710,3435291⟩,
  ⟨3112667,3435254⟩,
  ⟨3112624,3435217⟩,
  ⟨3112582,3435180⟩,
  ⟨3112539,3435143⟩,
  ⟨3112496,3435106⟩,
  ⟨3112454,3435069⟩,
  ⟨3112411,3435032⟩,
  ⟨3112368,3434995⟩,
  ⟨3112326,3434958⟩,
  ⟨3112283,3434922⟩,
  ⟨3112240,3434885⟩,
  ⟨3112197,3434848⟩,
  ⟨3112155,3434811⟩,
  ⟨3112112,3434774⟩,
  ⟨3112069,3434737⟩,
  ⟨3112027,3434700⟩,
  ⟨3111984,3434663⟩,
  ⟨3111941,3434626⟩,
  ⟨3111899,3434589⟩,
  ⟨3111856,3434552⟩,
  ⟨3111813,3434515⟩,
  ⟨3111771,3434478⟩,
  ⟨3111728,3434441⟩,
  ⟨3111685,3434404⟩,
  ⟨3111643,3434368⟩,
  ⟨3111600,3434331⟩,
  ⟨3111557,3434294⟩,
  ⟨3111515,3434257⟩
]

theorem screenA130300Block14656_14688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14656 screenA130300Boundary14688 screenA130300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14656 screenA130300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14688_14720 : List CellEndpoint := [
  ⟨3111472,3434220⟩,
  ⟨3111429,3434183⟩,
  ⟨3111387,3434146⟩,
  ⟨3111344,3434109⟩,
  ⟨3111301,3434072⟩,
  ⟨3111259,3434035⟩,
  ⟨3111216,3433998⟩,
  ⟨3111173,3433962⟩,
  ⟨3111131,3433925⟩,
  ⟨3111088,3433888⟩,
  ⟨3111046,3433851⟩,
  ⟨3111003,3433814⟩,
  ⟨3110960,3433777⟩,
  ⟨3110918,3433740⟩,
  ⟨3110875,3433703⟩,
  ⟨3110832,3433667⟩,
  ⟨3110790,3433630⟩,
  ⟨3110747,3433593⟩,
  ⟨3110705,3433556⟩,
  ⟨3110662,3433519⟩,
  ⟨3110619,3433482⟩,
  ⟨3110577,3433445⟩,
  ⟨3110534,3433408⟩,
  ⟨3110492,3433372⟩,
  ⟨3110449,3433335⟩,
  ⟨3110406,3433298⟩,
  ⟨3110364,3433261⟩,
  ⟨3110321,3433224⟩,
  ⟨3110279,3433187⟩,
  ⟨3110236,3433150⟩,
  ⟨3110193,3433114⟩,
  ⟨3110151,3433077⟩
]

theorem screenA130300Block14688_14720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14688 screenA130300Boundary14720 screenA130300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14688 screenA130300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14720_14752 : List CellEndpoint := [
  ⟨3110108,3433040⟩,
  ⟨3110066,3433003⟩,
  ⟨3110023,3432966⟩,
  ⟨3109980,3432929⟩,
  ⟨3109938,3432893⟩,
  ⟨3109895,3432856⟩,
  ⟨3109853,3432819⟩,
  ⟨3109810,3432782⟩,
  ⟨3109768,3432745⟩,
  ⟨3109725,3432709⟩,
  ⟨3109682,3432672⟩,
  ⟨3109640,3432635⟩,
  ⟨3109597,3432598⟩,
  ⟨3109555,3432561⟩,
  ⟨3109512,3432524⟩,
  ⟨3109470,3432488⟩,
  ⟨3109427,3432451⟩,
  ⟨3109385,3432414⟩,
  ⟨3109342,3432377⟩,
  ⟨3109299,3432340⟩,
  ⟨3109257,3432304⟩,
  ⟨3109214,3432267⟩,
  ⟨3109172,3432230⟩,
  ⟨3109129,3432193⟩,
  ⟨3109087,3432156⟩,
  ⟨3109044,3432120⟩,
  ⟨3109002,3432083⟩,
  ⟨3108959,3432046⟩,
  ⟨3108917,3432009⟩,
  ⟨3108874,3431973⟩,
  ⟨3108832,3431936⟩,
  ⟨3108789,3431899⟩
]

theorem screenA130300Block14720_14752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14720 screenA130300Boundary14752 screenA130300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14720 screenA130300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14752_14784 : List CellEndpoint := [
  ⟨3108747,3431862⟩,
  ⟨3108704,3431825⟩,
  ⟨3108662,3431789⟩,
  ⟨3108619,3431752⟩,
  ⟨3108577,3431715⟩,
  ⟨3108534,3431678⟩,
  ⟨3108491,3431642⟩,
  ⟨3108449,3431605⟩,
  ⟨3108406,3431568⟩,
  ⟨3108364,3431531⟩,
  ⟨3108321,3431495⟩,
  ⟨3108279,3431458⟩,
  ⟨3108236,3431421⟩,
  ⟨3108194,3431384⟩,
  ⟨3108151,3431348⟩,
  ⟨3108109,3431311⟩,
  ⟨3108066,3431274⟩,
  ⟨3108024,3431237⟩,
  ⟨3107981,3431201⟩,
  ⟨3107939,3431164⟩,
  ⟨3107897,3431127⟩,
  ⟨3107854,3431091⟩,
  ⟨3107812,3431054⟩,
  ⟨3107769,3431017⟩,
  ⟨3107727,3430980⟩,
  ⟨3107684,3430944⟩,
  ⟨3107642,3430907⟩,
  ⟨3107599,3430870⟩,
  ⟨3107557,3430834⟩,
  ⟨3107514,3430797⟩,
  ⟨3107472,3430760⟩,
  ⟨3107429,3430723⟩
]

theorem screenA130300Block14752_14784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14752 screenA130300Boundary14784 screenA130300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14752 screenA130300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14784_14816 : List CellEndpoint := [
  ⟨3107387,3430687⟩,
  ⟨3107344,3430650⟩,
  ⟨3107302,3430613⟩,
  ⟨3107260,3430577⟩,
  ⟨3107217,3430540⟩,
  ⟨3107175,3430503⟩,
  ⟨3107132,3430467⟩,
  ⟨3107090,3430430⟩,
  ⟨3107047,3430393⟩,
  ⟨3107005,3430357⟩,
  ⟨3106962,3430320⟩,
  ⟨3106920,3430283⟩,
  ⟨3106878,3430246⟩,
  ⟨3106835,3430210⟩,
  ⟨3106793,3430173⟩,
  ⟨3106750,3430136⟩,
  ⟨3106708,3430100⟩,
  ⟨3106665,3430063⟩,
  ⟨3106623,3430026⟩,
  ⟨3106581,3429990⟩,
  ⟨3106538,3429953⟩,
  ⟨3106496,3429917⟩,
  ⟨3106453,3429880⟩,
  ⟨3106411,3429843⟩,
  ⟨3106369,3429807⟩,
  ⟨3106326,3429770⟩,
  ⟨3106284,3429733⟩,
  ⟨3106241,3429697⟩,
  ⟨3106199,3429660⟩,
  ⟨3106157,3429623⟩,
  ⟨3106114,3429587⟩,
  ⟨3106072,3429550⟩
]

theorem screenA130300Block14784_14816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14784 screenA130300Boundary14816 screenA130300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14784 screenA130300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14816_14848 : List CellEndpoint := [
  ⟨3106029,3429513⟩,
  ⟨3105987,3429477⟩,
  ⟨3105945,3429440⟩,
  ⟨3105902,3429404⟩,
  ⟨3105860,3429367⟩,
  ⟨3105817,3429330⟩,
  ⟨3105775,3429294⟩,
  ⟨3105733,3429257⟩,
  ⟨3105690,3429220⟩,
  ⟨3105648,3429184⟩,
  ⟨3105606,3429147⟩,
  ⟨3105563,3429111⟩,
  ⟨3105521,3429074⟩,
  ⟨3105478,3429037⟩,
  ⟨3105436,3429001⟩,
  ⟨3105394,3428964⟩,
  ⟨3105351,3428928⟩,
  ⟨3105309,3428891⟩,
  ⟨3105267,3428854⟩,
  ⟨3105224,3428818⟩,
  ⟨3105182,3428781⟩,
  ⟨3105140,3428745⟩,
  ⟨3105097,3428708⟩,
  ⟨3105055,3428671⟩,
  ⟨3105013,3428635⟩,
  ⟨3104970,3428598⟩,
  ⟨3104928,3428562⟩,
  ⟨3104886,3428525⟩,
  ⟨3104843,3428489⟩,
  ⟨3104801,3428452⟩,
  ⟨3104759,3428415⟩,
  ⟨3104716,3428379⟩
]

theorem screenA130300Block14816_14848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14816 screenA130300Boundary14848 screenA130300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14816 screenA130300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14336_14400 : List CellEndpoint := screenA130300Rows14336_14368++screenA130300Rows14368_14400
theorem screenA130300Block14336_14400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary14400 screenA130300Rows14336_14400 :=
  screenA130300Block14336_14368.append screenA130300Block14368_14400

def screenA130300Rows14400_14464 : List CellEndpoint := screenA130300Rows14400_14432++screenA130300Rows14432_14464
theorem screenA130300Block14400_14464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14400 screenA130300Boundary14464 screenA130300Rows14400_14464 :=
  screenA130300Block14400_14432.append screenA130300Block14432_14464

def screenA130300Rows14336_14464 : List CellEndpoint := screenA130300Rows14336_14400++screenA130300Rows14400_14464
theorem screenA130300Block14336_14464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary14464 screenA130300Rows14336_14464 :=
  screenA130300Block14336_14400.append screenA130300Block14400_14464

def screenA130300Rows14464_14528 : List CellEndpoint := screenA130300Rows14464_14496++screenA130300Rows14496_14528
theorem screenA130300Block14464_14528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14464 screenA130300Boundary14528 screenA130300Rows14464_14528 :=
  screenA130300Block14464_14496.append screenA130300Block14496_14528

def screenA130300Rows14528_14592 : List CellEndpoint := screenA130300Rows14528_14560++screenA130300Rows14560_14592
theorem screenA130300Block14528_14592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14528 screenA130300Boundary14592 screenA130300Rows14528_14592 :=
  screenA130300Block14528_14560.append screenA130300Block14560_14592

def screenA130300Rows14464_14592 : List CellEndpoint := screenA130300Rows14464_14528++screenA130300Rows14528_14592
theorem screenA130300Block14464_14592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14464 screenA130300Boundary14592 screenA130300Rows14464_14592 :=
  screenA130300Block14464_14528.append screenA130300Block14528_14592

def screenA130300Rows14336_14592 : List CellEndpoint := screenA130300Rows14336_14464++screenA130300Rows14464_14592
theorem screenA130300Block14336_14592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary14592 screenA130300Rows14336_14592 :=
  screenA130300Block14336_14464.append screenA130300Block14464_14592

def screenA130300Rows14592_14656 : List CellEndpoint := screenA130300Rows14592_14624++screenA130300Rows14624_14656
theorem screenA130300Block14592_14656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14592 screenA130300Boundary14656 screenA130300Rows14592_14656 :=
  screenA130300Block14592_14624.append screenA130300Block14624_14656

def screenA130300Rows14656_14720 : List CellEndpoint := screenA130300Rows14656_14688++screenA130300Rows14688_14720
theorem screenA130300Block14656_14720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14656 screenA130300Boundary14720 screenA130300Rows14656_14720 :=
  screenA130300Block14656_14688.append screenA130300Block14688_14720

def screenA130300Rows14592_14720 : List CellEndpoint := screenA130300Rows14592_14656++screenA130300Rows14656_14720
theorem screenA130300Block14592_14720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14592 screenA130300Boundary14720 screenA130300Rows14592_14720 :=
  screenA130300Block14592_14656.append screenA130300Block14656_14720

def screenA130300Rows14720_14784 : List CellEndpoint := screenA130300Rows14720_14752++screenA130300Rows14752_14784
theorem screenA130300Block14720_14784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14720 screenA130300Boundary14784 screenA130300Rows14720_14784 :=
  screenA130300Block14720_14752.append screenA130300Block14752_14784

def screenA130300Rows14784_14848 : List CellEndpoint := screenA130300Rows14784_14816++screenA130300Rows14816_14848
theorem screenA130300Block14784_14848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14784 screenA130300Boundary14848 screenA130300Rows14784_14848 :=
  screenA130300Block14784_14816.append screenA130300Block14816_14848

def screenA130300Rows14720_14848 : List CellEndpoint := screenA130300Rows14720_14784++screenA130300Rows14784_14848
theorem screenA130300Block14720_14848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14720 screenA130300Boundary14848 screenA130300Rows14720_14848 :=
  screenA130300Block14720_14784.append screenA130300Block14784_14848

def screenA130300Rows14592_14848 : List CellEndpoint := screenA130300Rows14592_14720++screenA130300Rows14720_14848
theorem screenA130300Block14592_14848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14592 screenA130300Boundary14848 screenA130300Rows14592_14848 :=
  screenA130300Block14592_14720.append screenA130300Block14720_14848

def screenA130300Rows14336_14848 : List CellEndpoint := screenA130300Rows14336_14592++screenA130300Rows14592_14848
theorem screenA130300Block14336_14848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary14848 screenA130300Rows14336_14848 :=
  screenA130300Block14336_14592.append screenA130300Block14592_14848

end V8.RealModel.ScreenGrid
