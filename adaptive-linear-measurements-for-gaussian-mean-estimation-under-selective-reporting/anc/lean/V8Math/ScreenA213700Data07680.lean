import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows07680_07712 : List CellEndpoint := [
  ⟨3623961,3899234⟩,
  ⟨3623893,3899170⟩,
  ⟨3623825,3899107⟩,
  ⟨3623758,3899044⟩,
  ⟨3623690,3898981⟩,
  ⟨3623622,3898918⟩,
  ⟨3623555,3898855⟩,
  ⟨3623487,3898792⟩,
  ⟨3623419,3898729⟩,
  ⟨3623352,3898666⟩,
  ⟨3623284,3898603⟩,
  ⟨3623217,3898540⟩,
  ⟨3623149,3898477⟩,
  ⟨3623081,3898414⟩,
  ⟨3623014,3898351⟩,
  ⟨3622946,3898288⟩,
  ⟨3622879,3898225⟩,
  ⟨3622811,3898163⟩,
  ⟨3622743,3898100⟩,
  ⟨3622676,3898037⟩,
  ⟨3622608,3897974⟩,
  ⟨3622541,3897911⟩,
  ⟨3622473,3897848⟩,
  ⟨3622406,3897785⟩,
  ⟨3622338,3897722⟩,
  ⟨3622271,3897659⟩,
  ⟨3622203,3897596⟩,
  ⟨3622136,3897534⟩,
  ⟨3622068,3897471⟩,
  ⟨3622001,3897408⟩,
  ⟨3621933,3897345⟩,
  ⟨3621866,3897282⟩
]

theorem screenA213700Block07680_07712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07680 screenA213700Boundary07712 screenA213700Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7680 screenA213700Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07712_07744 : List CellEndpoint := [
  ⟨3621798,3897219⟩,
  ⟨3621731,3897156⟩,
  ⟨3621663,3897094⟩,
  ⟨3621596,3897031⟩,
  ⟨3621529,3896968⟩,
  ⟨3621461,3896905⟩,
  ⟨3621394,3896842⟩,
  ⟨3621326,3896780⟩,
  ⟨3621259,3896717⟩,
  ⟨3621191,3896654⟩,
  ⟨3621124,3896591⟩,
  ⟨3621057,3896529⟩,
  ⟨3620989,3896466⟩,
  ⟨3620922,3896403⟩,
  ⟨3620855,3896340⟩,
  ⟨3620787,3896278⟩,
  ⟨3620720,3896215⟩,
  ⟨3620653,3896152⟩,
  ⟨3620585,3896090⟩,
  ⟨3620518,3896027⟩,
  ⟨3620451,3895964⟩,
  ⟨3620383,3895902⟩,
  ⟨3620316,3895839⟩,
  ⟨3620249,3895776⟩,
  ⟨3620181,3895714⟩,
  ⟨3620114,3895651⟩,
  ⟨3620047,3895588⟩,
  ⟨3619980,3895526⟩,
  ⟨3619912,3895463⟩,
  ⟨3619845,3895400⟩,
  ⟨3619778,3895338⟩,
  ⟨3619711,3895275⟩
]

theorem screenA213700Block07712_07744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07712 screenA213700Boundary07744 screenA213700Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7712 screenA213700Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07744_07776 : List CellEndpoint := [
  ⟨3619643,3895213⟩,
  ⟨3619576,3895150⟩,
  ⟨3619509,3895087⟩,
  ⟨3619442,3895025⟩,
  ⟨3619375,3894962⟩,
  ⟨3619307,3894900⟩,
  ⟨3619240,3894837⟩,
  ⟨3619173,3894775⟩,
  ⟨3619106,3894712⟩,
  ⟨3619039,3894649⟩,
  ⟨3618972,3894587⟩,
  ⟨3618904,3894524⟩,
  ⟨3618837,3894462⟩,
  ⟨3618770,3894399⟩,
  ⟨3618703,3894337⟩,
  ⟨3618636,3894274⟩,
  ⟨3618569,3894212⟩,
  ⟨3618502,3894149⟩,
  ⟨3618435,3894087⟩,
  ⟨3618368,3894024⟩,
  ⟨3618300,3893962⟩,
  ⟨3618233,3893900⟩,
  ⟨3618166,3893837⟩,
  ⟨3618099,3893775⟩,
  ⟨3618032,3893712⟩,
  ⟨3617965,3893650⟩,
  ⟨3617898,3893587⟩,
  ⟨3617831,3893525⟩,
  ⟨3617764,3893463⟩,
  ⟨3617697,3893400⟩,
  ⟨3617630,3893338⟩,
  ⟨3617563,3893275⟩
]

theorem screenA213700Block07744_07776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07744 screenA213700Boundary07776 screenA213700Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7744 screenA213700Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07776_07808 : List CellEndpoint := [
  ⟨3617496,3893213⟩,
  ⟨3617429,3893151⟩,
  ⟨3617362,3893088⟩,
  ⟨3617295,3893026⟩,
  ⟨3617228,3892964⟩,
  ⟨3617161,3892901⟩,
  ⟨3617094,3892839⟩,
  ⟨3617027,3892777⟩,
  ⟨3616960,3892714⟩,
  ⟨3616894,3892652⟩,
  ⟨3616827,3892590⟩,
  ⟨3616760,3892527⟩,
  ⟨3616693,3892465⟩,
  ⟨3616626,3892403⟩,
  ⟨3616559,3892341⟩,
  ⟨3616492,3892278⟩,
  ⟨3616425,3892216⟩,
  ⟨3616358,3892154⟩,
  ⟨3616292,3892092⟩,
  ⟨3616225,3892029⟩,
  ⟨3616158,3891967⟩,
  ⟨3616091,3891905⟩,
  ⟨3616024,3891843⟩,
  ⟨3615957,3891780⟩,
  ⟨3615891,3891718⟩,
  ⟨3615824,3891656⟩,
  ⟨3615757,3891594⟩,
  ⟨3615690,3891532⟩,
  ⟨3615623,3891470⟩,
  ⟨3615557,3891407⟩,
  ⟨3615490,3891345⟩,
  ⟨3615423,3891283⟩
]

theorem screenA213700Block07776_07808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07776 screenA213700Boundary07808 screenA213700Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7776 screenA213700Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07808_07840 : List CellEndpoint := [
  ⟨3615356,3891221⟩,
  ⟨3615290,3891159⟩,
  ⟨3615223,3891097⟩,
  ⟨3615156,3891035⟩,
  ⟨3615089,3890972⟩,
  ⟨3615023,3890910⟩,
  ⟨3614956,3890848⟩,
  ⟨3614889,3890786⟩,
  ⟨3614822,3890724⟩,
  ⟨3614756,3890662⟩,
  ⟨3614689,3890600⟩,
  ⟨3614622,3890538⟩,
  ⟨3614556,3890476⟩,
  ⟨3614489,3890414⟩,
  ⟨3614422,3890352⟩,
  ⟨3614356,3890290⟩,
  ⟨3614289,3890228⟩,
  ⟨3614222,3890166⟩,
  ⟨3614156,3890104⟩,
  ⟨3614089,3890042⟩,
  ⟨3614023,3889979⟩,
  ⟨3613956,3889918⟩,
  ⟨3613889,3889856⟩,
  ⟨3613823,3889794⟩,
  ⟨3613756,3889732⟩,
  ⟨3613690,3889670⟩,
  ⟨3613623,3889608⟩,
  ⟨3613556,3889546⟩,
  ⟨3613490,3889484⟩,
  ⟨3613423,3889422⟩,
  ⟨3613357,3889360⟩,
  ⟨3613290,3889298⟩
]

theorem screenA213700Block07808_07840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07808 screenA213700Boundary07840 screenA213700Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7808 screenA213700Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07840_07872 : List CellEndpoint := [
  ⟨3613224,3889236⟩,
  ⟨3613157,3889174⟩,
  ⟨3613091,3889112⟩,
  ⟨3613024,3889050⟩,
  ⟨3612958,3888988⟩,
  ⟨3612891,3888927⟩,
  ⟨3612825,3888865⟩,
  ⟨3612758,3888803⟩,
  ⟨3612692,3888741⟩,
  ⟨3612625,3888679⟩,
  ⟨3612559,3888617⟩,
  ⟨3612492,3888555⟩,
  ⟨3612426,3888494⟩,
  ⟨3612359,3888432⟩,
  ⟨3612293,3888370⟩,
  ⟨3612227,3888308⟩,
  ⟨3612160,3888246⟩,
  ⟨3612094,3888184⟩,
  ⟨3612027,3888123⟩,
  ⟨3611961,3888061⟩,
  ⟨3611895,3887999⟩,
  ⟨3611828,3887937⟩,
  ⟨3611762,3887876⟩,
  ⟨3611695,3887814⟩,
  ⟨3611629,3887752⟩,
  ⟨3611563,3887690⟩,
  ⟨3611496,3887629⟩,
  ⟨3611430,3887567⟩,
  ⟨3611364,3887505⟩,
  ⟨3611297,3887443⟩,
  ⟨3611231,3887382⟩,
  ⟨3611165,3887320⟩
]

theorem screenA213700Block07840_07872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07840 screenA213700Boundary07872 screenA213700Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7840 screenA213700Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07872_07904 : List CellEndpoint := [
  ⟨3611098,3887258⟩,
  ⟨3611032,3887197⟩,
  ⟨3610966,3887135⟩,
  ⟨3610900,3887073⟩,
  ⟨3610833,3887012⟩,
  ⟨3610767,3886950⟩,
  ⟨3610701,3886888⟩,
  ⟨3610635,3886827⟩,
  ⟨3610568,3886765⟩,
  ⟨3610502,3886703⟩,
  ⟨3610436,3886642⟩,
  ⟨3610370,3886580⟩,
  ⟨3610303,3886518⟩,
  ⟨3610237,3886457⟩,
  ⟨3610171,3886395⟩,
  ⟨3610105,3886334⟩,
  ⟨3610039,3886272⟩,
  ⟨3609972,3886210⟩,
  ⟨3609906,3886149⟩,
  ⟨3609840,3886087⟩,
  ⟨3609774,3886026⟩,
  ⟨3609708,3885964⟩,
  ⟨3609642,3885903⟩,
  ⟨3609576,3885841⟩,
  ⟨3609509,3885780⟩,
  ⟨3609443,3885718⟩,
  ⟨3609377,3885657⟩,
  ⟨3609311,3885595⟩,
  ⟨3609245,3885534⟩,
  ⟨3609179,3885472⟩,
  ⟨3609113,3885411⟩,
  ⟨3609047,3885349⟩
]

theorem screenA213700Block07872_07904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07872 screenA213700Boundary07904 screenA213700Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7872 screenA213700Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07904_07936 : List CellEndpoint := [
  ⟨3608981,3885288⟩,
  ⟨3608915,3885226⟩,
  ⟨3608848,3885165⟩,
  ⟨3608782,3885103⟩,
  ⟨3608716,3885042⟩,
  ⟨3608650,3884980⟩,
  ⟨3608584,3884919⟩,
  ⟨3608518,3884858⟩,
  ⟨3608452,3884796⟩,
  ⟨3608386,3884735⟩,
  ⟨3608320,3884673⟩,
  ⟨3608254,3884612⟩,
  ⟨3608188,3884551⟩,
  ⟨3608122,3884489⟩,
  ⟨3608056,3884428⟩,
  ⟨3607990,3884366⟩,
  ⟨3607924,3884305⟩,
  ⟨3607858,3884244⟩,
  ⟨3607792,3884182⟩,
  ⟨3607726,3884121⟩,
  ⟨3607660,3884060⟩,
  ⟨3607595,3883998⟩,
  ⟨3607529,3883937⟩,
  ⟨3607463,3883876⟩,
  ⟨3607397,3883814⟩,
  ⟨3607331,3883753⟩,
  ⟨3607265,3883692⟩,
  ⟨3607199,3883630⟩,
  ⟨3607133,3883569⟩,
  ⟨3607067,3883508⟩,
  ⟨3607001,3883447⟩,
  ⟨3606936,3883385⟩
]

theorem screenA213700Block07904_07936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07904 screenA213700Boundary07936 screenA213700Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7904 screenA213700Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07936_07968 : List CellEndpoint := [
  ⟨3606870,3883324⟩,
  ⟨3606804,3883263⟩,
  ⟨3606738,3883202⟩,
  ⟨3606672,3883140⟩,
  ⟨3606606,3883079⟩,
  ⟨3606541,3883018⟩,
  ⟨3606475,3882957⟩,
  ⟨3606409,3882896⟩,
  ⟨3606343,3882834⟩,
  ⟨3606277,3882773⟩,
  ⟨3606212,3882712⟩,
  ⟨3606146,3882651⟩,
  ⟨3606080,3882590⟩,
  ⟨3606014,3882528⟩,
  ⟨3605948,3882467⟩,
  ⟨3605883,3882406⟩,
  ⟨3605817,3882345⟩,
  ⟨3605751,3882284⟩,
  ⟨3605686,3882223⟩,
  ⟨3605620,3882162⟩,
  ⟨3605554,3882100⟩,
  ⟨3605488,3882039⟩,
  ⟨3605423,3881978⟩,
  ⟨3605357,3881917⟩,
  ⟨3605291,3881856⟩,
  ⟨3605226,3881795⟩,
  ⟨3605160,3881734⟩,
  ⟨3605094,3881673⟩,
  ⟨3605029,3881612⟩,
  ⟨3604963,3881551⟩,
  ⟨3604897,3881490⟩,
  ⟨3604832,3881429⟩
]

theorem screenA213700Block07936_07968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07936 screenA213700Boundary07968 screenA213700Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7936 screenA213700Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07968_08000 : List CellEndpoint := [
  ⟨3604766,3881368⟩,
  ⟨3604700,3881307⟩,
  ⟨3604635,3881246⟩,
  ⟨3604569,3881185⟩,
  ⟨3604504,3881124⟩,
  ⟨3604438,3881063⟩,
  ⟨3604372,3881002⟩,
  ⟨3604307,3880941⟩,
  ⟨3604241,3880880⟩,
  ⟨3604176,3880819⟩,
  ⟨3604110,3880758⟩,
  ⟨3604045,3880697⟩,
  ⟨3603979,3880636⟩,
  ⟨3603913,3880575⟩,
  ⟨3603848,3880514⟩,
  ⟨3603782,3880453⟩,
  ⟨3603717,3880392⟩,
  ⟨3603651,3880331⟩,
  ⟨3603586,3880270⟩,
  ⟨3603520,3880209⟩,
  ⟨3603455,3880148⟩,
  ⟨3603389,3880087⟩,
  ⟨3603324,3880027⟩,
  ⟨3603258,3879966⟩,
  ⟨3603193,3879905⟩,
  ⟨3603128,3879844⟩,
  ⟨3603062,3879783⟩,
  ⟨3602997,3879722⟩,
  ⟨3602931,3879661⟩,
  ⟨3602866,3879601⟩,
  ⟨3602800,3879540⟩,
  ⟨3602735,3879479⟩
]

theorem screenA213700Block07968_08000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07968 screenA213700Boundary08000 screenA213700Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7968 screenA213700Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08000_08032 : List CellEndpoint := [
  ⟨3602670,3879418⟩,
  ⟨3602604,3879357⟩,
  ⟨3602539,3879296⟩,
  ⟨3602473,3879236⟩,
  ⟨3602408,3879175⟩,
  ⟨3602343,3879114⟩,
  ⟨3602277,3879053⟩,
  ⟨3602212,3878992⟩,
  ⟨3602147,3878932⟩,
  ⟨3602081,3878871⟩,
  ⟨3602016,3878810⟩,
  ⟨3601951,3878749⟩,
  ⟨3601885,3878689⟩,
  ⟨3601820,3878628⟩,
  ⟨3601755,3878567⟩,
  ⟨3601689,3878507⟩,
  ⟨3601624,3878446⟩,
  ⟨3601559,3878385⟩,
  ⟨3601493,3878324⟩,
  ⟨3601428,3878264⟩,
  ⟨3601363,3878203⟩,
  ⟨3601298,3878142⟩,
  ⟨3601232,3878082⟩,
  ⟨3601167,3878021⟩,
  ⟨3601102,3877960⟩,
  ⟨3601036,3877900⟩,
  ⟨3600971,3877839⟩,
  ⟨3600906,3877778⟩,
  ⟨3600841,3877718⟩,
  ⟨3600776,3877657⟩,
  ⟨3600710,3877597⟩,
  ⟨3600645,3877536⟩
]

theorem screenA213700Block08000_08032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08000 screenA213700Boundary08032 screenA213700Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8000 screenA213700Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08032_08064 : List CellEndpoint := [
  ⟨3600580,3877475⟩,
  ⟨3600515,3877415⟩,
  ⟨3600450,3877354⟩,
  ⟨3600384,3877294⟩,
  ⟨3600319,3877233⟩,
  ⟨3600254,3877172⟩,
  ⟨3600189,3877112⟩,
  ⟨3600124,3877051⟩,
  ⟨3600059,3876991⟩,
  ⟨3599993,3876930⟩,
  ⟨3599928,3876870⟩,
  ⟨3599863,3876809⟩,
  ⟨3599798,3876749⟩,
  ⟨3599733,3876688⟩,
  ⟨3599668,3876628⟩,
  ⟨3599603,3876567⟩,
  ⟨3599538,3876507⟩,
  ⟨3599473,3876446⟩,
  ⟨3599408,3876386⟩,
  ⟨3599342,3876325⟩,
  ⟨3599277,3876265⟩,
  ⟨3599212,3876204⟩,
  ⟨3599147,3876144⟩,
  ⟨3599082,3876083⟩,
  ⟨3599017,3876023⟩,
  ⟨3598952,3875962⟩,
  ⟨3598887,3875902⟩,
  ⟨3598822,3875842⟩,
  ⟨3598757,3875781⟩,
  ⟨3598692,3875721⟩,
  ⟨3598627,3875660⟩,
  ⟨3598562,3875600⟩
]

theorem screenA213700Block08032_08064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08032 screenA213700Boundary08064 screenA213700Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8032 screenA213700Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08064_08096 : List CellEndpoint := [
  ⟨3598497,3875540⟩,
  ⟨3598432,3875479⟩,
  ⟨3598367,3875419⟩,
  ⟨3598302,3875358⟩,
  ⟨3598237,3875298⟩,
  ⟨3598172,3875238⟩,
  ⟨3598108,3875177⟩,
  ⟨3598043,3875117⟩,
  ⟨3597978,3875057⟩,
  ⟨3597913,3874996⟩,
  ⟨3597848,3874936⟩,
  ⟨3597783,3874876⟩,
  ⟨3597718,3874815⟩,
  ⟨3597653,3874755⟩,
  ⟨3597588,3874695⟩,
  ⟨3597523,3874635⟩,
  ⟨3597459,3874574⟩,
  ⟨3597394,3874514⟩,
  ⟨3597329,3874454⟩,
  ⟨3597264,3874393⟩,
  ⟨3597199,3874333⟩,
  ⟨3597134,3874273⟩,
  ⟨3597069,3874213⟩,
  ⟨3597005,3874152⟩,
  ⟨3596940,3874092⟩,
  ⟨3596875,3874032⟩,
  ⟨3596810,3873972⟩,
  ⟨3596745,3873912⟩,
  ⟨3596681,3873851⟩,
  ⟨3596616,3873791⟩,
  ⟨3596551,3873731⟩,
  ⟨3596486,3873671⟩
]

theorem screenA213700Block08064_08096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08064 screenA213700Boundary08096 screenA213700Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8064 screenA213700Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08096_08128 : List CellEndpoint := [
  ⟨3596422,3873611⟩,
  ⟨3596357,3873550⟩,
  ⟨3596292,3873490⟩,
  ⟨3596227,3873430⟩,
  ⟨3596163,3873370⟩,
  ⟨3596098,3873310⟩,
  ⟨3596033,3873250⟩,
  ⟨3595968,3873190⟩,
  ⟨3595904,3873129⟩,
  ⟨3595839,3873069⟩,
  ⟨3595774,3873009⟩,
  ⟨3595710,3872949⟩,
  ⟨3595645,3872889⟩,
  ⟨3595580,3872829⟩,
  ⟨3595516,3872769⟩,
  ⟨3595451,3872709⟩,
  ⟨3595386,3872649⟩,
  ⟨3595322,3872589⟩,
  ⟨3595257,3872528⟩,
  ⟨3595192,3872468⟩,
  ⟨3595128,3872408⟩,
  ⟨3595063,3872348⟩,
  ⟨3594999,3872288⟩,
  ⟨3594934,3872228⟩,
  ⟨3594869,3872168⟩,
  ⟨3594805,3872108⟩,
  ⟨3594740,3872048⟩,
  ⟨3594676,3871988⟩,
  ⟨3594611,3871928⟩,
  ⟨3594546,3871868⟩,
  ⟨3594482,3871808⟩,
  ⟨3594417,3871748⟩
]

theorem screenA213700Block08096_08128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08096 screenA213700Boundary08128 screenA213700Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8096 screenA213700Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08128_08160 : List CellEndpoint := [
  ⟨3594353,3871688⟩,
  ⟨3594288,3871628⟩,
  ⟨3594224,3871568⟩,
  ⟨3594159,3871508⟩,
  ⟨3594095,3871449⟩,
  ⟨3594030,3871389⟩,
  ⟨3593966,3871329⟩,
  ⟨3593901,3871269⟩,
  ⟨3593837,3871209⟩,
  ⟨3593772,3871149⟩,
  ⟨3593708,3871089⟩,
  ⟨3593643,3871029⟩,
  ⟨3593579,3870969⟩,
  ⟨3593514,3870909⟩,
  ⟨3593450,3870849⟩,
  ⟨3593385,3870790⟩,
  ⟨3593321,3870730⟩,
  ⟨3593256,3870670⟩,
  ⟨3593192,3870610⟩,
  ⟨3593127,3870550⟩,
  ⟨3593063,3870490⟩,
  ⟨3592999,3870431⟩,
  ⟨3592934,3870371⟩,
  ⟨3592870,3870311⟩,
  ⟨3592805,3870251⟩,
  ⟨3592741,3870191⟩,
  ⟨3592677,3870131⟩,
  ⟨3592612,3870072⟩,
  ⟨3592548,3870012⟩,
  ⟨3592484,3869952⟩,
  ⟨3592419,3869892⟩,
  ⟨3592355,3869833⟩
]

theorem screenA213700Block08128_08160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08128 screenA213700Boundary08160 screenA213700Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8128 screenA213700Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08160_08192 : List CellEndpoint := [
  ⟨3592291,3869773⟩,
  ⟨3592226,3869713⟩,
  ⟨3592162,3869653⟩,
  ⟨3592098,3869594⟩,
  ⟨3592033,3869534⟩,
  ⟨3591969,3869474⟩,
  ⟨3591905,3869414⟩,
  ⟨3591840,3869355⟩,
  ⟨3591776,3869295⟩,
  ⟨3591712,3869235⟩,
  ⟨3591648,3869176⟩,
  ⟨3591583,3869116⟩,
  ⟨3591519,3869056⟩,
  ⟨3591455,3868997⟩,
  ⟨3591391,3868937⟩,
  ⟨3591326,3868877⟩,
  ⟨3591262,3868818⟩,
  ⟨3591198,3868758⟩,
  ⟨3591134,3868698⟩,
  ⟨3591069,3868639⟩,
  ⟨3591005,3868579⟩,
  ⟨3590941,3868519⟩,
  ⟨3590877,3868460⟩,
  ⟨3590813,3868400⟩,
  ⟨3590748,3868340⟩,
  ⟨3590684,3868281⟩,
  ⟨3590620,3868221⟩,
  ⟨3590556,3868162⟩,
  ⟨3590492,3868102⟩,
  ⟨3590428,3868043⟩,
  ⟨3590364,3867983⟩,
  ⟨3590299,3867923⟩
]

theorem screenA213700Block08160_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08160 screenA213700Boundary08192 screenA213700Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8160 screenA213700Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07680_07744 : List CellEndpoint := screenA213700Rows07680_07712++screenA213700Rows07712_07744
theorem screenA213700Block07680_07744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07680 screenA213700Boundary07744 screenA213700Rows07680_07744 :=
  screenA213700Block07680_07712.append screenA213700Block07712_07744

def screenA213700Rows07744_07808 : List CellEndpoint := screenA213700Rows07744_07776++screenA213700Rows07776_07808
theorem screenA213700Block07744_07808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07744 screenA213700Boundary07808 screenA213700Rows07744_07808 :=
  screenA213700Block07744_07776.append screenA213700Block07776_07808

def screenA213700Rows07680_07808 : List CellEndpoint := screenA213700Rows07680_07744++screenA213700Rows07744_07808
theorem screenA213700Block07680_07808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07680 screenA213700Boundary07808 screenA213700Rows07680_07808 :=
  screenA213700Block07680_07744.append screenA213700Block07744_07808

def screenA213700Rows07808_07872 : List CellEndpoint := screenA213700Rows07808_07840++screenA213700Rows07840_07872
theorem screenA213700Block07808_07872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07808 screenA213700Boundary07872 screenA213700Rows07808_07872 :=
  screenA213700Block07808_07840.append screenA213700Block07840_07872

def screenA213700Rows07872_07936 : List CellEndpoint := screenA213700Rows07872_07904++screenA213700Rows07904_07936
theorem screenA213700Block07872_07936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07872 screenA213700Boundary07936 screenA213700Rows07872_07936 :=
  screenA213700Block07872_07904.append screenA213700Block07904_07936

def screenA213700Rows07808_07936 : List CellEndpoint := screenA213700Rows07808_07872++screenA213700Rows07872_07936
theorem screenA213700Block07808_07936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07808 screenA213700Boundary07936 screenA213700Rows07808_07936 :=
  screenA213700Block07808_07872.append screenA213700Block07872_07936

def screenA213700Rows07680_07936 : List CellEndpoint := screenA213700Rows07680_07808++screenA213700Rows07808_07936
theorem screenA213700Block07680_07936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07680 screenA213700Boundary07936 screenA213700Rows07680_07936 :=
  screenA213700Block07680_07808.append screenA213700Block07808_07936

def screenA213700Rows07936_08000 : List CellEndpoint := screenA213700Rows07936_07968++screenA213700Rows07968_08000
theorem screenA213700Block07936_08000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07936 screenA213700Boundary08000 screenA213700Rows07936_08000 :=
  screenA213700Block07936_07968.append screenA213700Block07968_08000

def screenA213700Rows08000_08064 : List CellEndpoint := screenA213700Rows08000_08032++screenA213700Rows08032_08064
theorem screenA213700Block08000_08064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08000 screenA213700Boundary08064 screenA213700Rows08000_08064 :=
  screenA213700Block08000_08032.append screenA213700Block08032_08064

def screenA213700Rows07936_08064 : List CellEndpoint := screenA213700Rows07936_08000++screenA213700Rows08000_08064
theorem screenA213700Block07936_08064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07936 screenA213700Boundary08064 screenA213700Rows07936_08064 :=
  screenA213700Block07936_08000.append screenA213700Block08000_08064

def screenA213700Rows08064_08128 : List CellEndpoint := screenA213700Rows08064_08096++screenA213700Rows08096_08128
theorem screenA213700Block08064_08128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08064 screenA213700Boundary08128 screenA213700Rows08064_08128 :=
  screenA213700Block08064_08096.append screenA213700Block08096_08128

def screenA213700Rows08128_08192 : List CellEndpoint := screenA213700Rows08128_08160++screenA213700Rows08160_08192
theorem screenA213700Block08128_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08128 screenA213700Boundary08192 screenA213700Rows08128_08192 :=
  screenA213700Block08128_08160.append screenA213700Block08160_08192

def screenA213700Rows08064_08192 : List CellEndpoint := screenA213700Rows08064_08128++screenA213700Rows08128_08192
theorem screenA213700Block08064_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08064 screenA213700Boundary08192 screenA213700Rows08064_08192 :=
  screenA213700Block08064_08128.append screenA213700Block08128_08192

def screenA213700Rows07936_08192 : List CellEndpoint := screenA213700Rows07936_08064++screenA213700Rows08064_08192
theorem screenA213700Block07936_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07936 screenA213700Boundary08192 screenA213700Rows07936_08192 :=
  screenA213700Block07936_08064.append screenA213700Block08064_08192

def screenA213700Rows07680_08192 : List CellEndpoint := screenA213700Rows07680_07936++screenA213700Rows07936_08192
theorem screenA213700Block07680_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07680 screenA213700Boundary08192 screenA213700Rows07680_08192 :=
  screenA213700Block07680_07936.append screenA213700Block07936_08192

end V8.RealModel.ScreenGrid
