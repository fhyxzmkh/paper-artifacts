import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows14336_14368 : List CellEndpoint := [
  ⟨3219574,3530977⟩,
  ⟨3219532,3530940⟩,
  ⟨3219490,3530903⟩,
  ⟨3219448,3530866⟩,
  ⟨3219406,3530829⟩,
  ⟨3219364,3530792⟩,
  ⟨3219322,3530755⟩,
  ⟨3219280,3530719⟩,
  ⟨3219238,3530682⟩,
  ⟨3219196,3530645⟩,
  ⟨3219154,3530608⟩,
  ⟨3219112,3530571⟩,
  ⟨3219070,3530534⟩,
  ⟨3219028,3530497⟩,
  ⟨3218986,3530460⟩,
  ⟨3218944,3530424⟩,
  ⟨3218902,3530387⟩,
  ⟨3218860,3530350⟩,
  ⟨3218818,3530313⟩,
  ⟨3218776,3530276⟩,
  ⟨3218734,3530239⟩,
  ⟨3218692,3530202⟩,
  ⟨3218650,3530166⟩,
  ⟨3218608,3530129⟩,
  ⟨3218566,3530092⟩,
  ⟨3218524,3530055⟩,
  ⟨3218483,3530018⟩,
  ⟨3218441,3529981⟩,
  ⟨3218399,3529944⟩,
  ⟨3218357,3529908⟩,
  ⟨3218315,3529871⟩,
  ⟨3218273,3529834⟩
]

theorem screenA175400Block14336_14368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary14368 screenA175400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14336 screenA175400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14368_14400 : List CellEndpoint := [
  ⟨3218231,3529797⟩,
  ⟨3218189,3529760⟩,
  ⟨3218147,3529723⟩,
  ⟨3218105,3529687⟩,
  ⟨3218063,3529650⟩,
  ⟨3218021,3529613⟩,
  ⟨3217979,3529576⟩,
  ⟨3217938,3529539⟩,
  ⟨3217896,3529503⟩,
  ⟨3217854,3529466⟩,
  ⟨3217812,3529429⟩,
  ⟨3217770,3529392⟩,
  ⟨3217728,3529355⟩,
  ⟨3217686,3529319⟩,
  ⟨3217644,3529282⟩,
  ⟨3217602,3529245⟩,
  ⟨3217560,3529208⟩,
  ⟨3217519,3529171⟩,
  ⟨3217477,3529135⟩,
  ⟨3217435,3529098⟩,
  ⟨3217393,3529061⟩,
  ⟨3217351,3529024⟩,
  ⟨3217309,3528987⟩,
  ⟨3217267,3528951⟩,
  ⟨3217225,3528914⟩,
  ⟨3217183,3528877⟩,
  ⟨3217142,3528840⟩,
  ⟨3217100,3528804⟩,
  ⟨3217058,3528767⟩,
  ⟨3217016,3528730⟩,
  ⟨3216974,3528693⟩,
  ⟨3216932,3528656⟩
]

theorem screenA175400Block14368_14400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14368 screenA175400Boundary14400 screenA175400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14368 screenA175400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14400_14432 : List CellEndpoint := [
  ⟨3216890,3528620⟩,
  ⟨3216849,3528583⟩,
  ⟨3216807,3528546⟩,
  ⟨3216765,3528509⟩,
  ⟨3216723,3528473⟩,
  ⟨3216681,3528436⟩,
  ⟨3216639,3528399⟩,
  ⟨3216597,3528362⟩,
  ⟨3216556,3528326⟩,
  ⟨3216514,3528289⟩,
  ⟨3216472,3528252⟩,
  ⟨3216430,3528215⟩,
  ⟨3216388,3528179⟩,
  ⟨3216346,3528142⟩,
  ⟨3216305,3528105⟩,
  ⟨3216263,3528069⟩,
  ⟨3216221,3528032⟩,
  ⟨3216179,3527995⟩,
  ⟨3216137,3527958⟩,
  ⟨3216096,3527922⟩,
  ⟨3216054,3527885⟩,
  ⟨3216012,3527848⟩,
  ⟨3215970,3527812⟩,
  ⟨3215928,3527775⟩,
  ⟨3215886,3527738⟩,
  ⟨3215845,3527701⟩,
  ⟨3215803,3527665⟩,
  ⟨3215761,3527628⟩,
  ⟨3215719,3527591⟩,
  ⟨3215677,3527555⟩,
  ⟨3215636,3527518⟩,
  ⟨3215594,3527481⟩
]

theorem screenA175400Block14400_14432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14400 screenA175400Boundary14432 screenA175400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14400 screenA175400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14432_14464 : List CellEndpoint := [
  ⟨3215552,3527445⟩,
  ⟨3215510,3527408⟩,
  ⟨3215469,3527371⟩,
  ⟨3215427,3527334⟩,
  ⟨3215385,3527298⟩,
  ⟨3215343,3527261⟩,
  ⟨3215301,3527224⟩,
  ⟨3215260,3527188⟩,
  ⟨3215218,3527151⟩,
  ⟨3215176,3527114⟩,
  ⟨3215134,3527078⟩,
  ⟨3215093,3527041⟩,
  ⟨3215051,3527004⟩,
  ⟨3215009,3526968⟩,
  ⟨3214967,3526931⟩,
  ⟨3214925,3526894⟩,
  ⟨3214884,3526858⟩,
  ⟨3214842,3526821⟩,
  ⟨3214800,3526785⟩,
  ⟨3214758,3526748⟩,
  ⟨3214717,3526711⟩,
  ⟨3214675,3526675⟩,
  ⟨3214633,3526638⟩,
  ⟨3214591,3526601⟩,
  ⟨3214550,3526565⟩,
  ⟨3214508,3526528⟩,
  ⟨3214466,3526491⟩,
  ⟨3214425,3526455⟩,
  ⟨3214383,3526418⟩,
  ⟨3214341,3526382⟩,
  ⟨3214299,3526345⟩,
  ⟨3214258,3526308⟩
]

theorem screenA175400Block14432_14464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14432 screenA175400Boundary14464 screenA175400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14432 screenA175400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14464_14496 : List CellEndpoint := [
  ⟨3214216,3526272⟩,
  ⟨3214174,3526235⟩,
  ⟨3214132,3526198⟩,
  ⟨3214091,3526162⟩,
  ⟨3214049,3526125⟩,
  ⟨3214007,3526089⟩,
  ⟨3213966,3526052⟩,
  ⟨3213924,3526015⟩,
  ⟨3213882,3525979⟩,
  ⟨3213841,3525942⟩,
  ⟨3213799,3525906⟩,
  ⟨3213757,3525869⟩,
  ⟨3213715,3525832⟩,
  ⟨3213674,3525796⟩,
  ⟨3213632,3525759⟩,
  ⟨3213590,3525723⟩,
  ⟨3213549,3525686⟩,
  ⟨3213507,3525649⟩,
  ⟨3213465,3525613⟩,
  ⟨3213424,3525576⟩,
  ⟨3213382,3525540⟩,
  ⟨3213340,3525503⟩,
  ⟨3213299,3525467⟩,
  ⟨3213257,3525430⟩,
  ⟨3213215,3525393⟩,
  ⟨3213174,3525357⟩,
  ⟨3213132,3525320⟩,
  ⟨3213090,3525284⟩,
  ⟨3213049,3525247⟩,
  ⟨3213007,3525211⟩,
  ⟨3212965,3525174⟩,
  ⟨3212924,3525138⟩
]

theorem screenA175400Block14464_14496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14464 screenA175400Boundary14496 screenA175400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14464 screenA175400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14496_14528 : List CellEndpoint := [
  ⟨3212882,3525101⟩,
  ⟨3212840,3525064⟩,
  ⟨3212799,3525028⟩,
  ⟨3212757,3524991⟩,
  ⟨3212715,3524955⟩,
  ⟨3212674,3524918⟩,
  ⟨3212632,3524882⟩,
  ⟨3212591,3524845⟩,
  ⟨3212549,3524809⟩,
  ⟨3212507,3524772⟩,
  ⟨3212466,3524736⟩,
  ⟨3212424,3524699⟩,
  ⟨3212382,3524663⟩,
  ⟨3212341,3524626⟩,
  ⟨3212299,3524590⟩,
  ⟨3212258,3524553⟩,
  ⟨3212216,3524517⟩,
  ⟨3212174,3524480⟩,
  ⟨3212133,3524444⟩,
  ⟨3212091,3524407⟩,
  ⟨3212050,3524371⟩,
  ⟨3212008,3524334⟩,
  ⟨3211966,3524298⟩,
  ⟨3211925,3524261⟩,
  ⟨3211883,3524225⟩,
  ⟨3211842,3524188⟩,
  ⟨3211800,3524152⟩,
  ⟨3211758,3524115⟩,
  ⟨3211717,3524079⟩,
  ⟨3211675,3524042⟩,
  ⟨3211634,3524006⟩,
  ⟨3211592,3523969⟩
]

theorem screenA175400Block14496_14528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14496 screenA175400Boundary14528 screenA175400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14496 screenA175400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14528_14560 : List CellEndpoint := [
  ⟨3211550,3523933⟩,
  ⟨3211509,3523896⟩,
  ⟨3211467,3523860⟩,
  ⟨3211426,3523823⟩,
  ⟨3211384,3523787⟩,
  ⟨3211343,3523750⟩,
  ⟨3211301,3523714⟩,
  ⟨3211259,3523677⟩,
  ⟨3211218,3523641⟩,
  ⟨3211176,3523604⟩,
  ⟨3211135,3523568⟩,
  ⟨3211093,3523532⟩,
  ⟨3211052,3523495⟩,
  ⟨3211010,3523459⟩,
  ⟨3210968,3523422⟩,
  ⟨3210927,3523386⟩,
  ⟨3210885,3523349⟩,
  ⟨3210844,3523313⟩,
  ⟨3210802,3523276⟩,
  ⟨3210761,3523240⟩,
  ⟨3210719,3523204⟩,
  ⟨3210678,3523167⟩,
  ⟨3210636,3523131⟩,
  ⟨3210595,3523094⟩,
  ⟨3210553,3523058⟩,
  ⟨3210512,3523021⟩,
  ⟨3210470,3522985⟩,
  ⟨3210428,3522949⟩,
  ⟨3210387,3522912⟩,
  ⟨3210345,3522876⟩,
  ⟨3210304,3522839⟩,
  ⟨3210262,3522803⟩
]

theorem screenA175400Block14528_14560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14528 screenA175400Boundary14560 screenA175400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14528 screenA175400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14560_14592 : List CellEndpoint := [
  ⟨3210221,3522766⟩,
  ⟨3210179,3522730⟩,
  ⟨3210138,3522694⟩,
  ⟨3210096,3522657⟩,
  ⟨3210055,3522621⟩,
  ⟨3210013,3522584⟩,
  ⟨3209972,3522548⟩,
  ⟨3209930,3522512⟩,
  ⟨3209889,3522475⟩,
  ⟨3209847,3522439⟩,
  ⟨3209806,3522402⟩,
  ⟨3209764,3522366⟩,
  ⟨3209723,3522330⟩,
  ⟨3209681,3522293⟩,
  ⟨3209640,3522257⟩,
  ⟨3209598,3522221⟩,
  ⟨3209557,3522184⟩,
  ⟨3209515,3522148⟩,
  ⟨3209474,3522111⟩,
  ⟨3209432,3522075⟩,
  ⟨3209391,3522039⟩,
  ⟨3209349,3522002⟩,
  ⟨3209308,3521966⟩,
  ⟨3209266,3521930⟩,
  ⟨3209225,3521893⟩,
  ⟨3209183,3521857⟩,
  ⟨3209142,3521821⟩,
  ⟨3209101,3521784⟩,
  ⟨3209059,3521748⟩,
  ⟨3209018,3521712⟩,
  ⟨3208976,3521675⟩,
  ⟨3208935,3521639⟩
]

theorem screenA175400Block14560_14592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14560 screenA175400Boundary14592 screenA175400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14560 screenA175400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14592_14624 : List CellEndpoint := [
  ⟨3208893,3521603⟩,
  ⟨3208852,3521566⟩,
  ⟨3208810,3521530⟩,
  ⟨3208769,3521494⟩,
  ⟨3208727,3521457⟩,
  ⟨3208686,3521421⟩,
  ⟨3208645,3521385⟩,
  ⟨3208603,3521348⟩,
  ⟨3208562,3521312⟩,
  ⟨3208520,3521276⟩,
  ⟨3208479,3521239⟩,
  ⟨3208437,3521203⟩,
  ⟨3208396,3521167⟩,
  ⟨3208355,3521130⟩,
  ⟨3208313,3521094⟩,
  ⟨3208272,3521058⟩,
  ⟨3208230,3521021⟩,
  ⟨3208189,3520985⟩,
  ⟨3208147,3520949⟩,
  ⟨3208106,3520912⟩,
  ⟨3208065,3520876⟩,
  ⟨3208023,3520840⟩,
  ⟨3207982,3520804⟩,
  ⟨3207940,3520767⟩,
  ⟨3207899,3520731⟩,
  ⟨3207858,3520695⟩,
  ⟨3207816,3520658⟩,
  ⟨3207775,3520622⟩,
  ⟨3207733,3520586⟩,
  ⟨3207692,3520550⟩,
  ⟨3207651,3520513⟩,
  ⟨3207609,3520477⟩
]

theorem screenA175400Block14592_14624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14592 screenA175400Boundary14624 screenA175400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14592 screenA175400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14624_14656 : List CellEndpoint := [
  ⟨3207568,3520441⟩,
  ⟨3207527,3520405⟩,
  ⟨3207485,3520368⟩,
  ⟨3207444,3520332⟩,
  ⟨3207402,3520296⟩,
  ⟨3207361,3520259⟩,
  ⟨3207320,3520223⟩,
  ⟨3207278,3520187⟩,
  ⟨3207237,3520151⟩,
  ⟨3207196,3520114⟩,
  ⟨3207154,3520078⟩,
  ⟨3207113,3520042⟩,
  ⟨3207072,3520006⟩,
  ⟨3207030,3519969⟩,
  ⟨3206989,3519933⟩,
  ⟨3206947,3519897⟩,
  ⟨3206906,3519861⟩,
  ⟨3206865,3519824⟩,
  ⟨3206823,3519788⟩,
  ⟨3206782,3519752⟩,
  ⟨3206741,3519716⟩,
  ⟨3206699,3519680⟩,
  ⟨3206658,3519643⟩,
  ⟨3206617,3519607⟩,
  ⟨3206575,3519571⟩,
  ⟨3206534,3519535⟩,
  ⟨3206493,3519498⟩,
  ⟨3206451,3519462⟩,
  ⟨3206410,3519426⟩,
  ⟨3206369,3519390⟩,
  ⟨3206327,3519354⟩,
  ⟨3206286,3519317⟩
]

theorem screenA175400Block14624_14656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14624 screenA175400Boundary14656 screenA175400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14624 screenA175400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14656_14688 : List CellEndpoint := [
  ⟨3206245,3519281⟩,
  ⟨3206204,3519245⟩,
  ⟨3206162,3519209⟩,
  ⟨3206121,3519173⟩,
  ⟨3206080,3519136⟩,
  ⟨3206038,3519100⟩,
  ⟨3205997,3519064⟩,
  ⟨3205956,3519028⟩,
  ⟨3205914,3518992⟩,
  ⟨3205873,3518956⟩,
  ⟨3205832,3518919⟩,
  ⟨3205791,3518883⟩,
  ⟨3205749,3518847⟩,
  ⟨3205708,3518811⟩,
  ⟨3205667,3518775⟩,
  ⟨3205625,3518738⟩,
  ⟨3205584,3518702⟩,
  ⟨3205543,3518666⟩,
  ⟨3205501,3518630⟩,
  ⟨3205460,3518594⟩,
  ⟨3205419,3518558⟩,
  ⟨3205378,3518521⟩,
  ⟨3205336,3518485⟩,
  ⟨3205295,3518449⟩,
  ⟨3205254,3518413⟩,
  ⟨3205213,3518377⟩,
  ⟨3205171,3518341⟩,
  ⟨3205130,3518305⟩,
  ⟨3205089,3518268⟩,
  ⟨3205048,3518232⟩,
  ⟨3205006,3518196⟩,
  ⟨3204965,3518160⟩
]

theorem screenA175400Block14656_14688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14656 screenA175400Boundary14688 screenA175400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14656 screenA175400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14688_14720 : List CellEndpoint := [
  ⟨3204924,3518124⟩,
  ⟨3204882,3518088⟩,
  ⟨3204841,3518052⟩,
  ⟨3204800,3518016⟩,
  ⟨3204759,3517979⟩,
  ⟨3204718,3517943⟩,
  ⟨3204676,3517907⟩,
  ⟨3204635,3517871⟩,
  ⟨3204594,3517835⟩,
  ⟨3204553,3517799⟩,
  ⟨3204511,3517763⟩,
  ⟨3204470,3517727⟩,
  ⟨3204429,3517690⟩,
  ⟨3204388,3517654⟩,
  ⟨3204346,3517618⟩,
  ⟨3204305,3517582⟩,
  ⟨3204264,3517546⟩,
  ⟨3204223,3517510⟩,
  ⟨3204182,3517474⟩,
  ⟨3204140,3517438⟩,
  ⟨3204099,3517402⟩,
  ⟨3204058,3517366⟩,
  ⟨3204017,3517329⟩,
  ⟨3203976,3517293⟩,
  ⟨3203934,3517257⟩,
  ⟨3203893,3517221⟩,
  ⟨3203852,3517185⟩,
  ⟨3203811,3517149⟩,
  ⟨3203770,3517113⟩,
  ⟨3203728,3517077⟩,
  ⟨3203687,3517041⟩,
  ⟨3203646,3517005⟩
]

theorem screenA175400Block14688_14720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14688 screenA175400Boundary14720 screenA175400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14688 screenA175400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14720_14752 : List CellEndpoint := [
  ⟨3203605,3516969⟩,
  ⟨3203564,3516933⟩,
  ⟨3203522,3516897⟩,
  ⟨3203481,3516861⟩,
  ⟨3203440,3516825⟩,
  ⟨3203399,3516788⟩,
  ⟨3203358,3516752⟩,
  ⟨3203317,3516716⟩,
  ⟨3203275,3516680⟩,
  ⟨3203234,3516644⟩,
  ⟨3203193,3516608⟩,
  ⟨3203152,3516572⟩,
  ⟨3203111,3516536⟩,
  ⟨3203070,3516500⟩,
  ⟨3203028,3516464⟩,
  ⟨3202987,3516428⟩,
  ⟨3202946,3516392⟩,
  ⟨3202905,3516356⟩,
  ⟨3202864,3516320⟩,
  ⟨3202823,3516284⟩,
  ⟨3202782,3516248⟩,
  ⟨3202740,3516212⟩,
  ⟨3202699,3516176⟩,
  ⟨3202658,3516140⟩,
  ⟨3202617,3516104⟩,
  ⟨3202576,3516068⟩,
  ⟨3202535,3516032⟩,
  ⟨3202494,3515996⟩,
  ⟨3202452,3515960⟩,
  ⟨3202411,3515924⟩,
  ⟨3202370,3515888⟩,
  ⟨3202329,3515852⟩
]

theorem screenA175400Block14720_14752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14720 screenA175400Boundary14752 screenA175400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14720 screenA175400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14752_14784 : List CellEndpoint := [
  ⟨3202288,3515816⟩,
  ⟨3202247,3515780⟩,
  ⟨3202206,3515744⟩,
  ⟨3202165,3515708⟩,
  ⟨3202124,3515672⟩,
  ⟨3202082,3515636⟩,
  ⟨3202041,3515600⟩,
  ⟨3202000,3515564⟩,
  ⟨3201959,3515528⟩,
  ⟨3201918,3515492⟩,
  ⟨3201877,3515456⟩,
  ⟨3201836,3515420⟩,
  ⟨3201795,3515384⟩,
  ⟨3201754,3515348⟩,
  ⟨3201713,3515312⟩,
  ⟨3201671,3515276⟩,
  ⟨3201630,3515240⟩,
  ⟨3201589,3515204⟩,
  ⟨3201548,3515168⟩,
  ⟨3201507,3515132⟩,
  ⟨3201466,3515096⟩,
  ⟨3201425,3515060⟩,
  ⟨3201384,3515024⟩,
  ⟨3201343,3514988⟩,
  ⟨3201302,3514952⟩,
  ⟨3201261,3514917⟩,
  ⟨3201220,3514881⟩,
  ⟨3201179,3514845⟩,
  ⟨3201137,3514809⟩,
  ⟨3201096,3514773⟩,
  ⟨3201055,3514737⟩,
  ⟨3201014,3514701⟩
]

theorem screenA175400Block14752_14784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14752 screenA175400Boundary14784 screenA175400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14752 screenA175400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14784_14816 : List CellEndpoint := [
  ⟨3200973,3514665⟩,
  ⟨3200932,3514629⟩,
  ⟨3200891,3514593⟩,
  ⟨3200850,3514557⟩,
  ⟨3200809,3514521⟩,
  ⟨3200768,3514485⟩,
  ⟨3200727,3514449⟩,
  ⟨3200686,3514413⟩,
  ⟨3200645,3514378⟩,
  ⟨3200604,3514342⟩,
  ⟨3200563,3514306⟩,
  ⟨3200522,3514270⟩,
  ⟨3200481,3514234⟩,
  ⟨3200440,3514198⟩,
  ⟨3200399,3514162⟩,
  ⟨3200358,3514126⟩,
  ⟨3200317,3514090⟩,
  ⟨3200276,3514054⟩,
  ⟨3200235,3514019⟩,
  ⟨3200194,3513983⟩,
  ⟨3200153,3513947⟩,
  ⟨3200112,3513911⟩,
  ⟨3200071,3513875⟩,
  ⟨3200030,3513839⟩,
  ⟨3199989,3513803⟩,
  ⟨3199947,3513767⟩,
  ⟨3199906,3513732⟩,
  ⟨3199865,3513696⟩,
  ⟨3199824,3513660⟩,
  ⟨3199783,3513624⟩,
  ⟨3199742,3513588⟩,
  ⟨3199701,3513552⟩
]

theorem screenA175400Block14784_14816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14784 screenA175400Boundary14816 screenA175400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14784 screenA175400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14816_14848 : List CellEndpoint := [
  ⟨3199661,3513516⟩,
  ⟨3199620,3513480⟩,
  ⟨3199579,3513445⟩,
  ⟨3199538,3513409⟩,
  ⟨3199497,3513373⟩,
  ⟨3199456,3513337⟩,
  ⟨3199415,3513301⟩,
  ⟨3199374,3513265⟩,
  ⟨3199333,3513229⟩,
  ⟨3199292,3513194⟩,
  ⟨3199251,3513158⟩,
  ⟨3199210,3513122⟩,
  ⟨3199169,3513086⟩,
  ⟨3199128,3513050⟩,
  ⟨3199087,3513014⟩,
  ⟨3199046,3512979⟩,
  ⟨3199005,3512943⟩,
  ⟨3198964,3512907⟩,
  ⟨3198923,3512871⟩,
  ⟨3198882,3512835⟩,
  ⟨3198841,3512799⟩,
  ⟨3198800,3512764⟩,
  ⟨3198759,3512728⟩,
  ⟨3198718,3512692⟩,
  ⟨3198677,3512656⟩,
  ⟨3198636,3512620⟩,
  ⟨3198595,3512585⟩,
  ⟨3198555,3512549⟩,
  ⟨3198514,3512513⟩,
  ⟨3198473,3512477⟩,
  ⟨3198432,3512441⟩,
  ⟨3198391,3512406⟩
]

theorem screenA175400Block14816_14848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14816 screenA175400Boundary14848 screenA175400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14816 screenA175400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14336_14400 : List CellEndpoint := screenA175400Rows14336_14368++screenA175400Rows14368_14400
theorem screenA175400Block14336_14400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary14400 screenA175400Rows14336_14400 :=
  screenA175400Block14336_14368.append screenA175400Block14368_14400

def screenA175400Rows14400_14464 : List CellEndpoint := screenA175400Rows14400_14432++screenA175400Rows14432_14464
theorem screenA175400Block14400_14464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14400 screenA175400Boundary14464 screenA175400Rows14400_14464 :=
  screenA175400Block14400_14432.append screenA175400Block14432_14464

def screenA175400Rows14336_14464 : List CellEndpoint := screenA175400Rows14336_14400++screenA175400Rows14400_14464
theorem screenA175400Block14336_14464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary14464 screenA175400Rows14336_14464 :=
  screenA175400Block14336_14400.append screenA175400Block14400_14464

def screenA175400Rows14464_14528 : List CellEndpoint := screenA175400Rows14464_14496++screenA175400Rows14496_14528
theorem screenA175400Block14464_14528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14464 screenA175400Boundary14528 screenA175400Rows14464_14528 :=
  screenA175400Block14464_14496.append screenA175400Block14496_14528

def screenA175400Rows14528_14592 : List CellEndpoint := screenA175400Rows14528_14560++screenA175400Rows14560_14592
theorem screenA175400Block14528_14592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14528 screenA175400Boundary14592 screenA175400Rows14528_14592 :=
  screenA175400Block14528_14560.append screenA175400Block14560_14592

def screenA175400Rows14464_14592 : List CellEndpoint := screenA175400Rows14464_14528++screenA175400Rows14528_14592
theorem screenA175400Block14464_14592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14464 screenA175400Boundary14592 screenA175400Rows14464_14592 :=
  screenA175400Block14464_14528.append screenA175400Block14528_14592

def screenA175400Rows14336_14592 : List CellEndpoint := screenA175400Rows14336_14464++screenA175400Rows14464_14592
theorem screenA175400Block14336_14592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary14592 screenA175400Rows14336_14592 :=
  screenA175400Block14336_14464.append screenA175400Block14464_14592

def screenA175400Rows14592_14656 : List CellEndpoint := screenA175400Rows14592_14624++screenA175400Rows14624_14656
theorem screenA175400Block14592_14656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14592 screenA175400Boundary14656 screenA175400Rows14592_14656 :=
  screenA175400Block14592_14624.append screenA175400Block14624_14656

def screenA175400Rows14656_14720 : List CellEndpoint := screenA175400Rows14656_14688++screenA175400Rows14688_14720
theorem screenA175400Block14656_14720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14656 screenA175400Boundary14720 screenA175400Rows14656_14720 :=
  screenA175400Block14656_14688.append screenA175400Block14688_14720

def screenA175400Rows14592_14720 : List CellEndpoint := screenA175400Rows14592_14656++screenA175400Rows14656_14720
theorem screenA175400Block14592_14720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14592 screenA175400Boundary14720 screenA175400Rows14592_14720 :=
  screenA175400Block14592_14656.append screenA175400Block14656_14720

def screenA175400Rows14720_14784 : List CellEndpoint := screenA175400Rows14720_14752++screenA175400Rows14752_14784
theorem screenA175400Block14720_14784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14720 screenA175400Boundary14784 screenA175400Rows14720_14784 :=
  screenA175400Block14720_14752.append screenA175400Block14752_14784

def screenA175400Rows14784_14848 : List CellEndpoint := screenA175400Rows14784_14816++screenA175400Rows14816_14848
theorem screenA175400Block14784_14848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14784 screenA175400Boundary14848 screenA175400Rows14784_14848 :=
  screenA175400Block14784_14816.append screenA175400Block14816_14848

def screenA175400Rows14720_14848 : List CellEndpoint := screenA175400Rows14720_14784++screenA175400Rows14784_14848
theorem screenA175400Block14720_14848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14720 screenA175400Boundary14848 screenA175400Rows14720_14848 :=
  screenA175400Block14720_14784.append screenA175400Block14784_14848

def screenA175400Rows14592_14848 : List CellEndpoint := screenA175400Rows14592_14720++screenA175400Rows14720_14848
theorem screenA175400Block14592_14848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14592 screenA175400Boundary14848 screenA175400Rows14592_14848 :=
  screenA175400Block14592_14720.append screenA175400Block14720_14848

def screenA175400Rows14336_14848 : List CellEndpoint := screenA175400Rows14336_14592++screenA175400Rows14592_14848
theorem screenA175400Block14336_14848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary14848 screenA175400Rows14336_14848 :=
  screenA175400Block14336_14592.append screenA175400Block14592_14848

end V8.RealModel.ScreenGrid
