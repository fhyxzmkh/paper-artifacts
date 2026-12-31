import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows15360_15392 : List CellEndpoint := [
  ⟨3477916,3769914⟩,
  ⟨3477879,3769882⟩,
  ⟨3477842,3769849⟩,
  ⟨3477806,3769817⟩,
  ⟨3477769,3769784⟩,
  ⟨3477733,3769752⟩,
  ⟨3477696,3769719⟩,
  ⟨3477660,3769687⟩,
  ⟨3477623,3769654⟩,
  ⟨3477586,3769622⟩,
  ⟨3477550,3769589⟩,
  ⟨3477513,3769557⟩,
  ⟨3477477,3769524⟩,
  ⟨3477440,3769492⟩,
  ⟨3477404,3769459⟩,
  ⟨3477367,3769427⟩,
  ⟨3477330,3769394⟩,
  ⟨3477294,3769362⟩,
  ⟨3477257,3769329⟩,
  ⟨3477221,3769297⟩,
  ⟨3477184,3769264⟩,
  ⟨3477148,3769232⟩,
  ⟨3477111,3769200⟩,
  ⟨3477075,3769167⟩,
  ⟨3477038,3769135⟩,
  ⟨3477001,3769102⟩,
  ⟨3476965,3769070⟩,
  ⟨3476928,3769037⟩,
  ⟨3476892,3769005⟩,
  ⟨3476855,3768972⟩,
  ⟨3476819,3768940⟩,
  ⟨3476782,3768908⟩
]

theorem screenA482200Block15360_15392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary15392 screenA482200Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15360 screenA482200Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15392_15424 : List CellEndpoint := [
  ⟨3476746,3768875⟩,
  ⟨3476709,3768843⟩,
  ⟨3476673,3768810⟩,
  ⟨3476636,3768778⟩,
  ⟨3476600,3768745⟩,
  ⟨3476563,3768713⟩,
  ⟨3476527,3768680⟩,
  ⟨3476490,3768648⟩,
  ⟨3476454,3768616⟩,
  ⟨3476417,3768583⟩,
  ⟨3476381,3768551⟩,
  ⟨3476344,3768518⟩,
  ⟨3476308,3768486⟩,
  ⟨3476271,3768454⟩,
  ⟨3476235,3768421⟩,
  ⟨3476198,3768389⟩,
  ⟨3476162,3768356⟩,
  ⟨3476125,3768324⟩,
  ⟨3476089,3768292⟩,
  ⟨3476052,3768259⟩,
  ⟨3476016,3768227⟩,
  ⟨3475979,3768194⟩,
  ⟨3475943,3768162⟩,
  ⟨3475906,3768130⟩,
  ⟨3475870,3768097⟩,
  ⟨3475833,3768065⟩,
  ⟨3475797,3768032⟩,
  ⟨3475760,3768000⟩,
  ⟨3475724,3767968⟩,
  ⟨3475687,3767935⟩,
  ⟨3475651,3767903⟩,
  ⟨3475614,3767870⟩
]

theorem screenA482200Block15392_15424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15392 screenA482200Boundary15424 screenA482200Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15392 screenA482200Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15424_15456 : List CellEndpoint := [
  ⟨3475578,3767838⟩,
  ⟨3475541,3767806⟩,
  ⟨3475505,3767773⟩,
  ⟨3475468,3767741⟩,
  ⟨3475432,3767709⟩,
  ⟨3475396,3767676⟩,
  ⟨3475359,3767644⟩,
  ⟨3475323,3767611⟩,
  ⟨3475286,3767579⟩,
  ⟨3475250,3767547⟩,
  ⟨3475213,3767514⟩,
  ⟨3475177,3767482⟩,
  ⟨3475140,3767450⟩,
  ⟨3475104,3767417⟩,
  ⟨3475067,3767385⟩,
  ⟨3475031,3767353⟩,
  ⟨3474995,3767320⟩,
  ⟨3474958,3767288⟩,
  ⟨3474922,3767256⟩,
  ⟨3474885,3767223⟩,
  ⟨3474849,3767191⟩,
  ⟨3474812,3767158⟩,
  ⟨3474776,3767126⟩,
  ⟨3474739,3767094⟩,
  ⟨3474703,3767061⟩,
  ⟨3474667,3767029⟩,
  ⟨3474630,3766997⟩,
  ⟨3474594,3766964⟩,
  ⟨3474557,3766932⟩,
  ⟨3474521,3766900⟩,
  ⟨3474485,3766868⟩,
  ⟨3474448,3766835⟩
]

theorem screenA482200Block15424_15456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15424 screenA482200Boundary15456 screenA482200Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15424 screenA482200Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15456_15488 : List CellEndpoint := [
  ⟨3474412,3766803⟩,
  ⟨3474375,3766771⟩,
  ⟨3474339,3766738⟩,
  ⟨3474303,3766706⟩,
  ⟨3474266,3766674⟩,
  ⟨3474230,3766641⟩,
  ⟨3474193,3766609⟩,
  ⟨3474157,3766577⟩,
  ⟨3474121,3766544⟩,
  ⟨3474084,3766512⟩,
  ⟨3474048,3766480⟩,
  ⟨3474011,3766447⟩,
  ⟨3473975,3766415⟩,
  ⟨3473939,3766383⟩,
  ⟨3473902,3766351⟩,
  ⟨3473866,3766318⟩,
  ⟨3473829,3766286⟩,
  ⟨3473793,3766254⟩,
  ⟨3473757,3766221⟩,
  ⟨3473720,3766189⟩,
  ⟨3473684,3766157⟩,
  ⟨3473648,3766125⟩,
  ⟨3473611,3766092⟩,
  ⟨3473575,3766060⟩,
  ⟨3473538,3766028⟩,
  ⟨3473502,3765995⟩,
  ⟨3473466,3765963⟩,
  ⟨3473429,3765931⟩,
  ⟨3473393,3765899⟩,
  ⟨3473357,3765866⟩,
  ⟨3473320,3765834⟩,
  ⟨3473284,3765802⟩
]

theorem screenA482200Block15456_15488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15456 screenA482200Boundary15488 screenA482200Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15456 screenA482200Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15488_15520 : List CellEndpoint := [
  ⟨3473248,3765770⟩,
  ⟨3473211,3765737⟩,
  ⟨3473175,3765705⟩,
  ⟨3473138,3765673⟩,
  ⟨3473102,3765641⟩,
  ⟨3473066,3765608⟩,
  ⟨3473029,3765576⟩,
  ⟨3472993,3765544⟩,
  ⟨3472957,3765512⟩,
  ⟨3472920,3765479⟩,
  ⟨3472884,3765447⟩,
  ⟨3472848,3765415⟩,
  ⟨3472811,3765383⟩,
  ⟨3472775,3765350⟩,
  ⟨3472739,3765318⟩,
  ⟨3472702,3765286⟩,
  ⟨3472666,3765254⟩,
  ⟨3472630,3765221⟩,
  ⟨3472593,3765189⟩,
  ⟨3472557,3765157⟩,
  ⟨3472521,3765125⟩,
  ⟨3472484,3765093⟩,
  ⟨3472448,3765060⟩,
  ⟨3472412,3765028⟩,
  ⟨3472375,3764996⟩,
  ⟨3472339,3764964⟩,
  ⟨3472303,3764931⟩,
  ⟨3472267,3764899⟩,
  ⟨3472230,3764867⟩,
  ⟨3472194,3764835⟩,
  ⟨3472158,3764803⟩,
  ⟨3472121,3764770⟩
]

theorem screenA482200Block15488_15520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15488 screenA482200Boundary15520 screenA482200Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15488 screenA482200Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15520_15552 : List CellEndpoint := [
  ⟨3472085,3764738⟩,
  ⟨3472049,3764706⟩,
  ⟨3472012,3764674⟩,
  ⟨3471976,3764642⟩,
  ⟨3471940,3764609⟩,
  ⟨3471904,3764577⟩,
  ⟨3471867,3764545⟩,
  ⟨3471831,3764513⟩,
  ⟨3471795,3764481⟩,
  ⟨3471758,3764448⟩,
  ⟨3471722,3764416⟩,
  ⟨3471686,3764384⟩,
  ⟨3471650,3764352⟩,
  ⟨3471613,3764320⟩,
  ⟨3471577,3764288⟩,
  ⟨3471541,3764255⟩,
  ⟨3471505,3764223⟩,
  ⟨3471468,3764191⟩,
  ⟨3471432,3764159⟩,
  ⟨3471396,3764127⟩,
  ⟨3471359,3764095⟩,
  ⟨3471323,3764062⟩,
  ⟨3471287,3764030⟩,
  ⟨3471251,3763998⟩,
  ⟨3471214,3763966⟩,
  ⟨3471178,3763934⟩,
  ⟨3471142,3763902⟩,
  ⟨3471106,3763869⟩,
  ⟨3471069,3763837⟩,
  ⟨3471033,3763805⟩,
  ⟨3470997,3763773⟩,
  ⟨3470961,3763741⟩
]

theorem screenA482200Block15520_15552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15520 screenA482200Boundary15552 screenA482200Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15520 screenA482200Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15552_15584 : List CellEndpoint := [
  ⟨3470925,3763709⟩,
  ⟨3470888,3763677⟩,
  ⟨3470852,3763644⟩,
  ⟨3470816,3763612⟩,
  ⟨3470780,3763580⟩,
  ⟨3470743,3763548⟩,
  ⟨3470707,3763516⟩,
  ⟨3470671,3763484⟩,
  ⟨3470635,3763452⟩,
  ⟨3470598,3763419⟩,
  ⟨3470562,3763387⟩,
  ⟨3470526,3763355⟩,
  ⟨3470490,3763323⟩,
  ⟨3470454,3763291⟩,
  ⟨3470417,3763259⟩,
  ⟨3470381,3763227⟩,
  ⟨3470345,3763195⟩,
  ⟨3470309,3763163⟩,
  ⟨3470273,3763130⟩,
  ⟨3470236,3763098⟩,
  ⟨3470200,3763066⟩,
  ⟨3470164,3763034⟩,
  ⟨3470128,3763002⟩,
  ⟨3470092,3762970⟩,
  ⟨3470055,3762938⟩,
  ⟨3470019,3762906⟩,
  ⟨3469983,3762874⟩,
  ⟨3469947,3762841⟩,
  ⟨3469911,3762809⟩,
  ⟨3469874,3762777⟩,
  ⟨3469838,3762745⟩,
  ⟨3469802,3762713⟩
]

theorem screenA482200Block15552_15584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15552 screenA482200Boundary15584 screenA482200Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15552 screenA482200Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15584_15616 : List CellEndpoint := [
  ⟨3469766,3762681⟩,
  ⟨3469730,3762649⟩,
  ⟨3469693,3762617⟩,
  ⟨3469657,3762585⟩,
  ⟨3469621,3762553⟩,
  ⟨3469585,3762521⟩,
  ⟨3469549,3762489⟩,
  ⟨3469513,3762456⟩,
  ⟨3469476,3762424⟩,
  ⟨3469440,3762392⟩,
  ⟨3469404,3762360⟩,
  ⟨3469368,3762328⟩,
  ⟨3469332,3762296⟩,
  ⟨3469296,3762264⟩,
  ⟨3469259,3762232⟩,
  ⟨3469223,3762200⟩,
  ⟨3469187,3762168⟩,
  ⟨3469151,3762136⟩,
  ⟨3469115,3762104⟩,
  ⟨3469079,3762072⟩,
  ⟨3469043,3762040⟩,
  ⟨3469006,3762008⟩,
  ⟨3468970,3761976⟩,
  ⟨3468934,3761944⟩,
  ⟨3468898,3761912⟩,
  ⟨3468862,3761879⟩,
  ⟨3468826,3761847⟩,
  ⟨3468790,3761815⟩,
  ⟨3468753,3761783⟩,
  ⟨3468717,3761751⟩,
  ⟨3468681,3761719⟩,
  ⟨3468645,3761687⟩
]

theorem screenA482200Block15584_15616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15584 screenA482200Boundary15616 screenA482200Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15584 screenA482200Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15616_15648 : List CellEndpoint := [
  ⟨3468609,3761655⟩,
  ⟨3468573,3761623⟩,
  ⟨3468537,3761591⟩,
  ⟨3468501,3761559⟩,
  ⟨3468465,3761527⟩,
  ⟨3468428,3761495⟩,
  ⟨3468392,3761463⟩,
  ⟨3468356,3761431⟩,
  ⟨3468320,3761399⟩,
  ⟨3468284,3761367⟩,
  ⟨3468248,3761335⟩,
  ⟨3468212,3761303⟩,
  ⟨3468176,3761271⟩,
  ⟨3468140,3761239⟩,
  ⟨3468103,3761207⟩,
  ⟨3468067,3761175⟩,
  ⟨3468031,3761143⟩,
  ⟨3467995,3761111⟩,
  ⟨3467959,3761079⟩,
  ⟨3467923,3761047⟩,
  ⟨3467887,3761015⟩,
  ⟨3467851,3760983⟩,
  ⟨3467815,3760951⟩,
  ⟨3467779,3760919⟩,
  ⟨3467743,3760887⟩,
  ⟨3467706,3760855⟩,
  ⟨3467670,3760823⟩,
  ⟨3467634,3760791⟩,
  ⟨3467598,3760759⟩,
  ⟨3467562,3760727⟩,
  ⟨3467526,3760695⟩,
  ⟨3467490,3760663⟩
]

theorem screenA482200Block15616_15648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15616 screenA482200Boundary15648 screenA482200Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15616 screenA482200Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15648_15680 : List CellEndpoint := [
  ⟨3467454,3760631⟩,
  ⟨3467418,3760599⟩,
  ⟨3467382,3760567⟩,
  ⟨3467346,3760535⟩,
  ⟨3467310,3760503⟩,
  ⟨3467274,3760471⟩,
  ⟨3467238,3760440⟩,
  ⟨3467201,3760408⟩,
  ⟨3467165,3760376⟩,
  ⟨3467129,3760344⟩,
  ⟨3467093,3760312⟩,
  ⟨3467057,3760280⟩,
  ⟨3467021,3760248⟩,
  ⟨3466985,3760216⟩,
  ⟨3466949,3760184⟩,
  ⟨3466913,3760152⟩,
  ⟨3466877,3760120⟩,
  ⟨3466841,3760088⟩,
  ⟨3466805,3760056⟩,
  ⟨3466769,3760024⟩,
  ⟨3466733,3759992⟩,
  ⟨3466697,3759960⟩,
  ⟨3466661,3759928⟩,
  ⟨3466625,3759896⟩,
  ⟨3466589,3759865⟩,
  ⟨3466553,3759833⟩,
  ⟨3466517,3759801⟩,
  ⟨3466481,3759769⟩,
  ⟨3466445,3759737⟩,
  ⟨3466409,3759705⟩,
  ⟨3466373,3759673⟩,
  ⟨3466337,3759641⟩
]

theorem screenA482200Block15648_15680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15648 screenA482200Boundary15680 screenA482200Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15648 screenA482200Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15680_15712 : List CellEndpoint := [
  ⟨3466301,3759609⟩,
  ⟨3466265,3759577⟩,
  ⟨3466229,3759545⟩,
  ⟨3466193,3759513⟩,
  ⟨3466157,3759482⟩,
  ⟨3466121,3759450⟩,
  ⟨3466085,3759418⟩,
  ⟨3466049,3759386⟩,
  ⟨3466013,3759354⟩,
  ⟨3465977,3759322⟩,
  ⟨3465941,3759290⟩,
  ⟨3465905,3759258⟩,
  ⟨3465869,3759226⟩,
  ⟨3465833,3759194⟩,
  ⟨3465797,3759163⟩,
  ⟨3465761,3759131⟩,
  ⟨3465725,3759099⟩,
  ⟨3465689,3759067⟩,
  ⟨3465653,3759035⟩,
  ⟨3465617,3759003⟩,
  ⟨3465581,3758971⟩,
  ⟨3465545,3758939⟩,
  ⟨3465509,3758908⟩,
  ⟨3465473,3758876⟩,
  ⟨3465437,3758844⟩,
  ⟨3465401,3758812⟩,
  ⟨3465365,3758780⟩,
  ⟨3465329,3758748⟩,
  ⟨3465293,3758716⟩,
  ⟨3465257,3758685⟩,
  ⟨3465221,3758653⟩,
  ⟨3465185,3758621⟩
]

theorem screenA482200Block15680_15712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15680 screenA482200Boundary15712 screenA482200Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15680 screenA482200Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15712_15744 : List CellEndpoint := [
  ⟨3465149,3758589⟩,
  ⟨3465113,3758557⟩,
  ⟨3465077,3758525⟩,
  ⟨3465041,3758493⟩,
  ⟨3465005,3758462⟩,
  ⟨3464969,3758430⟩,
  ⟨3464933,3758398⟩,
  ⟨3464897,3758366⟩,
  ⟨3464862,3758334⟩,
  ⟨3464826,3758302⟩,
  ⟨3464790,3758270⟩,
  ⟨3464754,3758239⟩,
  ⟨3464718,3758207⟩,
  ⟨3464682,3758175⟩,
  ⟨3464646,3758143⟩,
  ⟨3464610,3758111⟩,
  ⟨3464574,3758079⟩,
  ⟨3464538,3758048⟩,
  ⟨3464502,3758016⟩,
  ⟨3464466,3757984⟩,
  ⟨3464430,3757952⟩,
  ⟨3464394,3757920⟩,
  ⟨3464358,3757889⟩,
  ⟨3464323,3757857⟩,
  ⟨3464287,3757825⟩,
  ⟨3464251,3757793⟩,
  ⟨3464215,3757761⟩,
  ⟨3464179,3757730⟩,
  ⟨3464143,3757698⟩,
  ⟨3464107,3757666⟩,
  ⟨3464071,3757634⟩,
  ⟨3464035,3757602⟩
]

theorem screenA482200Block15712_15744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15712 screenA482200Boundary15744 screenA482200Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15712 screenA482200Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15744_15776 : List CellEndpoint := [
  ⟨3463999,3757570⟩,
  ⟨3463964,3757539⟩,
  ⟨3463928,3757507⟩,
  ⟨3463892,3757475⟩,
  ⟨3463856,3757443⟩,
  ⟨3463820,3757412⟩,
  ⟨3463784,3757380⟩,
  ⟨3463748,3757348⟩,
  ⟨3463712,3757316⟩,
  ⟨3463676,3757284⟩,
  ⟨3463641,3757253⟩,
  ⟨3463605,3757221⟩,
  ⟨3463569,3757189⟩,
  ⟨3463533,3757157⟩,
  ⟨3463497,3757126⟩,
  ⟨3463461,3757094⟩,
  ⟨3463425,3757062⟩,
  ⟨3463389,3757030⟩,
  ⟨3463354,3756998⟩,
  ⟨3463318,3756967⟩,
  ⟨3463282,3756935⟩,
  ⟨3463246,3756903⟩,
  ⟨3463210,3756871⟩,
  ⟨3463174,3756840⟩,
  ⟨3463138,3756808⟩,
  ⟨3463103,3756776⟩,
  ⟨3463067,3756744⟩,
  ⟨3463031,3756713⟩,
  ⟨3462995,3756681⟩,
  ⟨3462959,3756649⟩,
  ⟨3462923,3756617⟩,
  ⟨3462887,3756586⟩
]

theorem screenA482200Block15744_15776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15744 screenA482200Boundary15776 screenA482200Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15744 screenA482200Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15776_15808 : List CellEndpoint := [
  ⟨3462852,3756554⟩,
  ⟨3462816,3756522⟩,
  ⟨3462780,3756490⟩,
  ⟨3462744,3756459⟩,
  ⟨3462708,3756427⟩,
  ⟨3462672,3756395⟩,
  ⟨3462637,3756363⟩,
  ⟨3462601,3756332⟩,
  ⟨3462565,3756300⟩,
  ⟨3462529,3756268⟩,
  ⟨3462493,3756237⟩,
  ⟨3462457,3756205⟩,
  ⟨3462422,3756173⟩,
  ⟨3462386,3756141⟩,
  ⟨3462350,3756110⟩,
  ⟨3462314,3756078⟩,
  ⟨3462278,3756046⟩,
  ⟨3462243,3756015⟩,
  ⟨3462207,3755983⟩,
  ⟨3462171,3755951⟩,
  ⟨3462135,3755919⟩,
  ⟨3462099,3755888⟩,
  ⟨3462064,3755856⟩,
  ⟨3462028,3755824⟩,
  ⟨3461992,3755793⟩,
  ⟨3461956,3755761⟩,
  ⟨3461920,3755729⟩,
  ⟨3461885,3755698⟩,
  ⟨3461849,3755666⟩,
  ⟨3461813,3755634⟩,
  ⟨3461777,3755602⟩,
  ⟨3461741,3755571⟩
]

theorem screenA482200Block15776_15808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15776 screenA482200Boundary15808 screenA482200Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15776 screenA482200Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15808_15840 : List CellEndpoint := [
  ⟨3461706,3755539⟩,
  ⟨3461670,3755507⟩,
  ⟨3461634,3755476⟩,
  ⟨3461598,3755444⟩,
  ⟨3461563,3755412⟩,
  ⟨3461527,3755381⟩,
  ⟨3461491,3755349⟩,
  ⟨3461455,3755317⟩,
  ⟨3461419,3755286⟩,
  ⟨3461384,3755254⟩,
  ⟨3461348,3755222⟩,
  ⟨3461312,3755191⟩,
  ⟨3461276,3755159⟩,
  ⟨3461241,3755127⟩,
  ⟨3461205,3755096⟩,
  ⟨3461169,3755064⟩,
  ⟨3461133,3755032⟩,
  ⟨3461098,3755001⟩,
  ⟨3461062,3754969⟩,
  ⟨3461026,3754937⟩,
  ⟨3460990,3754906⟩,
  ⟨3460955,3754874⟩,
  ⟨3460919,3754842⟩,
  ⟨3460883,3754811⟩,
  ⟨3460847,3754779⟩,
  ⟨3460812,3754748⟩,
  ⟨3460776,3754716⟩,
  ⟨3460740,3754684⟩,
  ⟨3460704,3754653⟩,
  ⟨3460669,3754621⟩,
  ⟨3460633,3754589⟩,
  ⟨3460597,3754558⟩
]

theorem screenA482200Block15808_15840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15808 screenA482200Boundary15840 screenA482200Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15808 screenA482200Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15840_15872 : List CellEndpoint := [
  ⟨3460561,3754526⟩,
  ⟨3460526,3754494⟩,
  ⟨3460490,3754463⟩,
  ⟨3460454,3754431⟩,
  ⟨3460418,3754400⟩,
  ⟨3460383,3754368⟩,
  ⟨3460347,3754336⟩,
  ⟨3460311,3754305⟩,
  ⟨3460276,3754273⟩,
  ⟨3460240,3754242⟩,
  ⟨3460204,3754210⟩,
  ⟨3460168,3754178⟩,
  ⟨3460133,3754147⟩,
  ⟨3460097,3754115⟩,
  ⟨3460061,3754083⟩,
  ⟨3460026,3754052⟩,
  ⟨3459990,3754020⟩,
  ⟨3459954,3753989⟩,
  ⟨3459918,3753957⟩,
  ⟨3459883,3753925⟩,
  ⟨3459847,3753894⟩,
  ⟨3459811,3753862⟩,
  ⟨3459776,3753831⟩,
  ⟨3459740,3753799⟩,
  ⟨3459704,3753768⟩,
  ⟨3459669,3753736⟩,
  ⟨3459633,3753704⟩,
  ⟨3459597,3753673⟩,
  ⟨3459561,3753641⟩,
  ⟨3459526,3753610⟩,
  ⟨3459490,3753578⟩,
  ⟨3459454,3753546⟩
]

theorem screenA482200Block15840_15872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15840 screenA482200Boundary15872 screenA482200Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15840 screenA482200Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15360_15424 : List CellEndpoint := screenA482200Rows15360_15392++screenA482200Rows15392_15424
theorem screenA482200Block15360_15424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary15424 screenA482200Rows15360_15424 :=
  screenA482200Block15360_15392.append screenA482200Block15392_15424

def screenA482200Rows15424_15488 : List CellEndpoint := screenA482200Rows15424_15456++screenA482200Rows15456_15488
theorem screenA482200Block15424_15488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15424 screenA482200Boundary15488 screenA482200Rows15424_15488 :=
  screenA482200Block15424_15456.append screenA482200Block15456_15488

def screenA482200Rows15360_15488 : List CellEndpoint := screenA482200Rows15360_15424++screenA482200Rows15424_15488
theorem screenA482200Block15360_15488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary15488 screenA482200Rows15360_15488 :=
  screenA482200Block15360_15424.append screenA482200Block15424_15488

def screenA482200Rows15488_15552 : List CellEndpoint := screenA482200Rows15488_15520++screenA482200Rows15520_15552
theorem screenA482200Block15488_15552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15488 screenA482200Boundary15552 screenA482200Rows15488_15552 :=
  screenA482200Block15488_15520.append screenA482200Block15520_15552

def screenA482200Rows15552_15616 : List CellEndpoint := screenA482200Rows15552_15584++screenA482200Rows15584_15616
theorem screenA482200Block15552_15616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15552 screenA482200Boundary15616 screenA482200Rows15552_15616 :=
  screenA482200Block15552_15584.append screenA482200Block15584_15616

def screenA482200Rows15488_15616 : List CellEndpoint := screenA482200Rows15488_15552++screenA482200Rows15552_15616
theorem screenA482200Block15488_15616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15488 screenA482200Boundary15616 screenA482200Rows15488_15616 :=
  screenA482200Block15488_15552.append screenA482200Block15552_15616

def screenA482200Rows15360_15616 : List CellEndpoint := screenA482200Rows15360_15488++screenA482200Rows15488_15616
theorem screenA482200Block15360_15616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary15616 screenA482200Rows15360_15616 :=
  screenA482200Block15360_15488.append screenA482200Block15488_15616

def screenA482200Rows15616_15680 : List CellEndpoint := screenA482200Rows15616_15648++screenA482200Rows15648_15680
theorem screenA482200Block15616_15680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15616 screenA482200Boundary15680 screenA482200Rows15616_15680 :=
  screenA482200Block15616_15648.append screenA482200Block15648_15680

def screenA482200Rows15680_15744 : List CellEndpoint := screenA482200Rows15680_15712++screenA482200Rows15712_15744
theorem screenA482200Block15680_15744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15680 screenA482200Boundary15744 screenA482200Rows15680_15744 :=
  screenA482200Block15680_15712.append screenA482200Block15712_15744

def screenA482200Rows15616_15744 : List CellEndpoint := screenA482200Rows15616_15680++screenA482200Rows15680_15744
theorem screenA482200Block15616_15744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15616 screenA482200Boundary15744 screenA482200Rows15616_15744 :=
  screenA482200Block15616_15680.append screenA482200Block15680_15744

def screenA482200Rows15744_15808 : List CellEndpoint := screenA482200Rows15744_15776++screenA482200Rows15776_15808
theorem screenA482200Block15744_15808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15744 screenA482200Boundary15808 screenA482200Rows15744_15808 :=
  screenA482200Block15744_15776.append screenA482200Block15776_15808

def screenA482200Rows15808_15872 : List CellEndpoint := screenA482200Rows15808_15840++screenA482200Rows15840_15872
theorem screenA482200Block15808_15872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15808 screenA482200Boundary15872 screenA482200Rows15808_15872 :=
  screenA482200Block15808_15840.append screenA482200Block15840_15872

def screenA482200Rows15744_15872 : List CellEndpoint := screenA482200Rows15744_15808++screenA482200Rows15808_15872
theorem screenA482200Block15744_15872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15744 screenA482200Boundary15872 screenA482200Rows15744_15872 :=
  screenA482200Block15744_15808.append screenA482200Block15808_15872

def screenA482200Rows15616_15872 : List CellEndpoint := screenA482200Rows15616_15744++screenA482200Rows15744_15872
theorem screenA482200Block15616_15872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15616 screenA482200Boundary15872 screenA482200Rows15616_15872 :=
  screenA482200Block15616_15744.append screenA482200Block15744_15872

def screenA482200Rows15360_15872 : List CellEndpoint := screenA482200Rows15360_15616++screenA482200Rows15616_15872
theorem screenA482200Block15360_15872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary15872 screenA482200Rows15360_15872 :=
  screenA482200Block15360_15616.append screenA482200Block15616_15872

end V8.RealModel.ScreenGrid
