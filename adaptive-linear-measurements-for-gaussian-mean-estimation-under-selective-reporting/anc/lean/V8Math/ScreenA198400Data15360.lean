import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows15360_15392 : List CellEndpoint := [
  ⟨3215324,3529551⟩,
  ⟨3215285,3529517⟩,
  ⟨3215245,3529483⟩,
  ⟨3215205,3529448⟩,
  ⟨3215166,3529414⟩,
  ⟨3215126,3529379⟩,
  ⟨3215087,3529345⟩,
  ⟨3215047,3529310⟩,
  ⟨3215007,3529276⟩,
  ⟨3214968,3529241⟩,
  ⟨3214928,3529207⟩,
  ⟨3214889,3529173⟩,
  ⟨3214849,3529138⟩,
  ⟨3214809,3529104⟩,
  ⟨3214770,3529069⟩,
  ⟨3214730,3529035⟩,
  ⟨3214691,3529000⟩,
  ⟨3214651,3528966⟩,
  ⟨3214612,3528932⟩,
  ⟨3214572,3528897⟩,
  ⟨3214532,3528863⟩,
  ⟨3214493,3528828⟩,
  ⟨3214453,3528794⟩,
  ⟨3214414,3528760⟩,
  ⟨3214374,3528725⟩,
  ⟨3214335,3528691⟩,
  ⟨3214295,3528656⟩,
  ⟨3214255,3528622⟩,
  ⟨3214216,3528588⟩,
  ⟨3214176,3528553⟩,
  ⟨3214137,3528519⟩,
  ⟨3214097,3528484⟩
]

theorem screenA198400Block15360_15392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary15392 screenA198400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15360 screenA198400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15392_15424 : List CellEndpoint := [
  ⟨3214058,3528450⟩,
  ⟨3214018,3528416⟩,
  ⟨3213979,3528381⟩,
  ⟨3213939,3528347⟩,
  ⟨3213900,3528312⟩,
  ⟨3213860,3528278⟩,
  ⟨3213820,3528244⟩,
  ⟨3213781,3528209⟩,
  ⟨3213741,3528175⟩,
  ⟨3213702,3528141⟩,
  ⟨3213662,3528106⟩,
  ⟨3213623,3528072⟩,
  ⟨3213583,3528037⟩,
  ⟨3213544,3528003⟩,
  ⟨3213504,3527969⟩,
  ⟨3213465,3527934⟩,
  ⟨3213425,3527900⟩,
  ⟨3213386,3527866⟩,
  ⟨3213346,3527831⟩,
  ⟨3213307,3527797⟩,
  ⟨3213267,3527763⟩,
  ⟨3213228,3527728⟩,
  ⟨3213188,3527694⟩,
  ⟨3213149,3527659⟩,
  ⟨3213109,3527625⟩,
  ⟨3213070,3527591⟩,
  ⟨3213030,3527556⟩,
  ⟨3212991,3527522⟩,
  ⟨3212951,3527488⟩,
  ⟨3212912,3527453⟩,
  ⟨3212872,3527419⟩,
  ⟨3212833,3527385⟩
]

theorem screenA198400Block15392_15424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15392 screenA198400Boundary15424 screenA198400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15392 screenA198400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15424_15456 : List CellEndpoint := [
  ⟨3212793,3527350⟩,
  ⟨3212754,3527316⟩,
  ⟨3212714,3527282⟩,
  ⟨3212675,3527247⟩,
  ⟨3212635,3527213⟩,
  ⟨3212596,3527179⟩,
  ⟨3212556,3527145⟩,
  ⟨3212517,3527110⟩,
  ⟨3212477,3527076⟩,
  ⟨3212438,3527042⟩,
  ⟨3212398,3527007⟩,
  ⟨3212359,3526973⟩,
  ⟨3212319,3526939⟩,
  ⟨3212280,3526904⟩,
  ⟨3212241,3526870⟩,
  ⟨3212201,3526836⟩,
  ⟨3212162,3526801⟩,
  ⟨3212122,3526767⟩,
  ⟨3212083,3526733⟩,
  ⟨3212043,3526699⟩,
  ⟨3212004,3526664⟩,
  ⟨3211964,3526630⟩,
  ⟨3211925,3526596⟩,
  ⟨3211885,3526561⟩,
  ⟨3211846,3526527⟩,
  ⟨3211807,3526493⟩,
  ⟨3211767,3526459⟩,
  ⟨3211728,3526424⟩,
  ⟨3211688,3526390⟩,
  ⟨3211649,3526356⟩,
  ⟨3211609,3526321⟩,
  ⟨3211570,3526287⟩
]

theorem screenA198400Block15424_15456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15424 screenA198400Boundary15456 screenA198400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15424 screenA198400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15456_15488 : List CellEndpoint := [
  ⟨3211531,3526253⟩,
  ⟨3211491,3526219⟩,
  ⟨3211452,3526184⟩,
  ⟨3211412,3526150⟩,
  ⟨3211373,3526116⟩,
  ⟨3211333,3526082⟩,
  ⟨3211294,3526047⟩,
  ⟨3211255,3526013⟩,
  ⟨3211215,3525979⟩,
  ⟨3211176,3525945⟩,
  ⟨3211136,3525910⟩,
  ⟨3211097,3525876⟩,
  ⟨3211057,3525842⟩,
  ⟨3211018,3525808⟩,
  ⟨3210979,3525773⟩,
  ⟨3210939,3525739⟩,
  ⟨3210900,3525705⟩,
  ⟨3210860,3525671⟩,
  ⟨3210821,3525636⟩,
  ⟨3210782,3525602⟩,
  ⟨3210742,3525568⟩,
  ⟨3210703,3525534⟩,
  ⟨3210664,3525499⟩,
  ⟨3210624,3525465⟩,
  ⟨3210585,3525431⟩,
  ⟨3210545,3525397⟩,
  ⟨3210506,3525363⟩,
  ⟨3210467,3525328⟩,
  ⟨3210427,3525294⟩,
  ⟨3210388,3525260⟩,
  ⟨3210348,3525226⟩,
  ⟨3210309,3525192⟩
]

theorem screenA198400Block15456_15488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15456 screenA198400Boundary15488 screenA198400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15456 screenA198400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15488_15520 : List CellEndpoint := [
  ⟨3210270,3525157⟩,
  ⟨3210230,3525123⟩,
  ⟨3210191,3525089⟩,
  ⟨3210152,3525055⟩,
  ⟨3210112,3525021⟩,
  ⟨3210073,3524986⟩,
  ⟨3210034,3524952⟩,
  ⟨3209994,3524918⟩,
  ⟨3209955,3524884⟩,
  ⟨3209916,3524850⟩,
  ⟨3209876,3524815⟩,
  ⟨3209837,3524781⟩,
  ⟨3209797,3524747⟩,
  ⟨3209758,3524713⟩,
  ⟨3209719,3524679⟩,
  ⟨3209679,3524644⟩,
  ⟨3209640,3524610⟩,
  ⟨3209601,3524576⟩,
  ⟨3209561,3524542⟩,
  ⟨3209522,3524508⟩,
  ⟨3209483,3524474⟩,
  ⟨3209443,3524439⟩,
  ⟨3209404,3524405⟩,
  ⟨3209365,3524371⟩,
  ⟨3209326,3524337⟩,
  ⟨3209286,3524303⟩,
  ⟨3209247,3524269⟩,
  ⟨3209208,3524234⟩,
  ⟨3209168,3524200⟩,
  ⟨3209129,3524166⟩,
  ⟨3209090,3524132⟩,
  ⟨3209050,3524098⟩
]

theorem screenA198400Block15488_15520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15488 screenA198400Boundary15520 screenA198400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15488 screenA198400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15520_15552 : List CellEndpoint := [
  ⟨3209011,3524064⟩,
  ⟨3208972,3524030⟩,
  ⟨3208932,3523995⟩,
  ⟨3208893,3523961⟩,
  ⟨3208854,3523927⟩,
  ⟨3208814,3523893⟩,
  ⟨3208775,3523859⟩,
  ⟨3208736,3523825⟩,
  ⟨3208697,3523791⟩,
  ⟨3208657,3523756⟩,
  ⟨3208618,3523722⟩,
  ⟨3208579,3523688⟩,
  ⟨3208539,3523654⟩,
  ⟨3208500,3523620⟩,
  ⟨3208461,3523586⟩,
  ⟨3208422,3523552⟩,
  ⟨3208382,3523518⟩,
  ⟨3208343,3523484⟩,
  ⟨3208304,3523449⟩,
  ⟨3208264,3523415⟩,
  ⟨3208225,3523381⟩,
  ⟨3208186,3523347⟩,
  ⟨3208147,3523313⟩,
  ⟨3208107,3523279⟩,
  ⟨3208068,3523245⟩,
  ⟨3208029,3523211⟩,
  ⟨3207990,3523177⟩,
  ⟨3207950,3523142⟩,
  ⟨3207911,3523108⟩,
  ⟨3207872,3523074⟩,
  ⟨3207833,3523040⟩,
  ⟨3207793,3523006⟩
]

theorem screenA198400Block15520_15552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15520 screenA198400Boundary15552 screenA198400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15520 screenA198400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15552_15584 : List CellEndpoint := [
  ⟨3207754,3522972⟩,
  ⟨3207715,3522938⟩,
  ⟨3207676,3522904⟩,
  ⟨3207636,3522870⟩,
  ⟨3207597,3522836⟩,
  ⟨3207558,3522802⟩,
  ⟨3207519,3522768⟩,
  ⟨3207479,3522734⟩,
  ⟨3207440,3522699⟩,
  ⟨3207401,3522665⟩,
  ⟨3207362,3522631⟩,
  ⟨3207322,3522597⟩,
  ⟨3207283,3522563⟩,
  ⟨3207244,3522529⟩,
  ⟨3207205,3522495⟩,
  ⟨3207165,3522461⟩,
  ⟨3207126,3522427⟩,
  ⟨3207087,3522393⟩,
  ⟨3207048,3522359⟩,
  ⟨3207009,3522325⟩,
  ⟨3206969,3522291⟩,
  ⟨3206930,3522257⟩,
  ⟨3206891,3522223⟩,
  ⟨3206852,3522189⟩,
  ⟨3206813,3522155⟩,
  ⟨3206773,3522121⟩,
  ⟨3206734,3522087⟩,
  ⟨3206695,3522052⟩,
  ⟨3206656,3522018⟩,
  ⟨3206617,3521984⟩,
  ⟨3206577,3521950⟩,
  ⟨3206538,3521916⟩
]

theorem screenA198400Block15552_15584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15552 screenA198400Boundary15584 screenA198400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15552 screenA198400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15584_15616 : List CellEndpoint := [
  ⟨3206499,3521882⟩,
  ⟨3206460,3521848⟩,
  ⟨3206421,3521814⟩,
  ⟨3206381,3521780⟩,
  ⟨3206342,3521746⟩,
  ⟨3206303,3521712⟩,
  ⟨3206264,3521678⟩,
  ⟨3206225,3521644⟩,
  ⟨3206185,3521610⟩,
  ⟨3206146,3521576⟩,
  ⟨3206107,3521542⟩,
  ⟨3206068,3521508⟩,
  ⟨3206029,3521474⟩,
  ⟨3205990,3521440⟩,
  ⟨3205950,3521406⟩,
  ⟨3205911,3521372⟩,
  ⟨3205872,3521338⟩,
  ⟨3205833,3521304⟩,
  ⟨3205794,3521270⟩,
  ⟨3205755,3521236⟩,
  ⟨3205715,3521202⟩,
  ⟨3205676,3521168⟩,
  ⟨3205637,3521134⟩,
  ⟨3205598,3521100⟩,
  ⟨3205559,3521066⟩,
  ⟨3205520,3521032⟩,
  ⟨3205481,3520998⟩,
  ⟨3205441,3520964⟩,
  ⟨3205402,3520930⟩,
  ⟨3205363,3520896⟩,
  ⟨3205324,3520862⟩,
  ⟨3205285,3520829⟩
]

theorem screenA198400Block15584_15616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15584 screenA198400Boundary15616 screenA198400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15584 screenA198400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15616_15648 : List CellEndpoint := [
  ⟨3205246,3520795⟩,
  ⟨3205207,3520761⟩,
  ⟨3205167,3520727⟩,
  ⟨3205128,3520693⟩,
  ⟨3205089,3520659⟩,
  ⟨3205050,3520625⟩,
  ⟨3205011,3520591⟩,
  ⟨3204972,3520557⟩,
  ⟨3204933,3520523⟩,
  ⟨3204894,3520489⟩,
  ⟨3204854,3520455⟩,
  ⟨3204815,3520421⟩,
  ⟨3204776,3520387⟩,
  ⟨3204737,3520353⟩,
  ⟨3204698,3520319⟩,
  ⟨3204659,3520285⟩,
  ⟨3204620,3520251⟩,
  ⟨3204581,3520217⟩,
  ⟨3204542,3520184⟩,
  ⟨3204502,3520150⟩,
  ⟨3204463,3520116⟩,
  ⟨3204424,3520082⟩,
  ⟨3204385,3520048⟩,
  ⟨3204346,3520014⟩,
  ⟨3204307,3519980⟩,
  ⟨3204268,3519946⟩,
  ⟨3204229,3519912⟩,
  ⟨3204190,3519878⟩,
  ⟨3204151,3519844⟩,
  ⟨3204112,3519810⟩,
  ⟨3204073,3519777⟩,
  ⟨3204033,3519743⟩
]

theorem screenA198400Block15616_15648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15616 screenA198400Boundary15648 screenA198400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15616 screenA198400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15648_15680 : List CellEndpoint := [
  ⟨3203994,3519709⟩,
  ⟨3203955,3519675⟩,
  ⟨3203916,3519641⟩,
  ⟨3203877,3519607⟩,
  ⟨3203838,3519573⟩,
  ⟨3203799,3519539⟩,
  ⟨3203760,3519505⟩,
  ⟨3203721,3519471⟩,
  ⟨3203682,3519438⟩,
  ⟨3203643,3519404⟩,
  ⟨3203604,3519370⟩,
  ⟨3203565,3519336⟩,
  ⟨3203526,3519302⟩,
  ⟨3203487,3519268⟩,
  ⟨3203448,3519234⟩,
  ⟨3203408,3519200⟩,
  ⟨3203369,3519167⟩,
  ⟨3203330,3519133⟩,
  ⟨3203291,3519099⟩,
  ⟨3203252,3519065⟩,
  ⟨3203213,3519031⟩,
  ⟨3203174,3518997⟩,
  ⟨3203135,3518963⟩,
  ⟨3203096,3518929⟩,
  ⟨3203057,3518896⟩,
  ⟨3203018,3518862⟩,
  ⟨3202979,3518828⟩,
  ⟨3202940,3518794⟩,
  ⟨3202901,3518760⟩,
  ⟨3202862,3518726⟩,
  ⟨3202823,3518692⟩,
  ⟨3202784,3518659⟩
]

theorem screenA198400Block15648_15680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15648 screenA198400Boundary15680 screenA198400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15648 screenA198400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15680_15712 : List CellEndpoint := [
  ⟨3202745,3518625⟩,
  ⟨3202706,3518591⟩,
  ⟨3202667,3518557⟩,
  ⟨3202628,3518523⟩,
  ⟨3202589,3518489⟩,
  ⟨3202550,3518456⟩,
  ⟨3202511,3518422⟩,
  ⟨3202472,3518388⟩,
  ⟨3202433,3518354⟩,
  ⟨3202394,3518320⟩,
  ⟨3202355,3518286⟩,
  ⟨3202316,3518253⟩,
  ⟨3202277,3518219⟩,
  ⟨3202238,3518185⟩,
  ⟨3202199,3518151⟩,
  ⟨3202160,3518117⟩,
  ⟨3202121,3518084⟩,
  ⟨3202082,3518050⟩,
  ⟨3202043,3518016⟩,
  ⟨3202004,3517982⟩,
  ⟨3201965,3517948⟩,
  ⟨3201926,3517915⟩,
  ⟨3201887,3517881⟩,
  ⟨3201848,3517847⟩,
  ⟨3201809,3517813⟩,
  ⟨3201770,3517779⟩,
  ⟨3201731,3517746⟩,
  ⟨3201692,3517712⟩,
  ⟨3201653,3517678⟩,
  ⟨3201614,3517644⟩,
  ⟨3201575,3517610⟩,
  ⟨3201536,3517577⟩
]

theorem screenA198400Block15680_15712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15680 screenA198400Boundary15712 screenA198400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15680 screenA198400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15712_15744 : List CellEndpoint := [
  ⟨3201497,3517543⟩,
  ⟨3201458,3517509⟩,
  ⟨3201420,3517475⟩,
  ⟨3201381,3517441⟩,
  ⟨3201342,3517408⟩,
  ⟨3201303,3517374⟩,
  ⟨3201264,3517340⟩,
  ⟨3201225,3517306⟩,
  ⟨3201186,3517273⟩,
  ⟨3201147,3517239⟩,
  ⟨3201108,3517205⟩,
  ⟨3201069,3517171⟩,
  ⟨3201030,3517138⟩,
  ⟨3200991,3517104⟩,
  ⟨3200952,3517070⟩,
  ⟨3200913,3517036⟩,
  ⟨3200874,3517003⟩,
  ⟨3200835,3516969⟩,
  ⟨3200796,3516935⟩,
  ⟨3200757,3516901⟩,
  ⟨3200719,3516868⟩,
  ⟨3200680,3516834⟩,
  ⟨3200641,3516800⟩,
  ⟨3200602,3516766⟩,
  ⟨3200563,3516733⟩,
  ⟨3200524,3516699⟩,
  ⟨3200485,3516665⟩,
  ⟨3200446,3516631⟩,
  ⟨3200407,3516598⟩,
  ⟨3200368,3516564⟩,
  ⟨3200329,3516530⟩,
  ⟨3200290,3516496⟩
]

theorem screenA198400Block15712_15744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15712 screenA198400Boundary15744 screenA198400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15712 screenA198400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15744_15776 : List CellEndpoint := [
  ⟨3200252,3516463⟩,
  ⟨3200213,3516429⟩,
  ⟨3200174,3516395⟩,
  ⟨3200135,3516362⟩,
  ⟨3200096,3516328⟩,
  ⟨3200057,3516294⟩,
  ⟨3200018,3516260⟩,
  ⟨3199979,3516227⟩,
  ⟨3199940,3516193⟩,
  ⟨3199902,3516159⟩,
  ⟨3199863,3516126⟩,
  ⟨3199824,3516092⟩,
  ⟨3199785,3516058⟩,
  ⟨3199746,3516024⟩,
  ⟨3199707,3515991⟩,
  ⟨3199668,3515957⟩,
  ⟨3199629,3515923⟩,
  ⟨3199590,3515890⟩,
  ⟨3199552,3515856⟩,
  ⟨3199513,3515822⟩,
  ⟨3199474,3515789⟩,
  ⟨3199435,3515755⟩,
  ⟨3199396,3515721⟩,
  ⟨3199357,3515688⟩,
  ⟨3199318,3515654⟩,
  ⟨3199280,3515620⟩,
  ⟨3199241,3515587⟩,
  ⟨3199202,3515553⟩,
  ⟨3199163,3515519⟩,
  ⟨3199124,3515486⟩,
  ⟨3199085,3515452⟩,
  ⟨3199046,3515418⟩
]

theorem screenA198400Block15744_15776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15744 screenA198400Boundary15776 screenA198400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15744 screenA198400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15776_15808 : List CellEndpoint := [
  ⟨3199008,3515385⟩,
  ⟨3198969,3515351⟩,
  ⟨3198930,3515317⟩,
  ⟨3198891,3515284⟩,
  ⟨3198852,3515250⟩,
  ⟨3198813,3515216⟩,
  ⟨3198775,3515183⟩,
  ⟨3198736,3515149⟩,
  ⟨3198697,3515115⟩,
  ⟨3198658,3515082⟩,
  ⟨3198619,3515048⟩,
  ⟨3198580,3515014⟩,
  ⟨3198542,3514981⟩,
  ⟨3198503,3514947⟩,
  ⟨3198464,3514913⟩,
  ⟨3198425,3514880⟩,
  ⟨3198386,3514846⟩,
  ⟨3198348,3514812⟩,
  ⟨3198309,3514779⟩,
  ⟨3198270,3514745⟩,
  ⟨3198231,3514712⟩,
  ⟨3198192,3514678⟩,
  ⟨3198153,3514644⟩,
  ⟨3198115,3514611⟩,
  ⟨3198076,3514577⟩,
  ⟨3198037,3514543⟩,
  ⟨3197998,3514510⟩,
  ⟨3197959,3514476⟩,
  ⟨3197921,3514443⟩,
  ⟨3197882,3514409⟩,
  ⟨3197843,3514375⟩,
  ⟨3197804,3514342⟩
]

theorem screenA198400Block15776_15808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15776 screenA198400Boundary15808 screenA198400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15776 screenA198400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15808_15840 : List CellEndpoint := [
  ⟨3197766,3514308⟩,
  ⟨3197727,3514275⟩,
  ⟨3197688,3514241⟩,
  ⟨3197649,3514207⟩,
  ⟨3197610,3514174⟩,
  ⟨3197572,3514140⟩,
  ⟨3197533,3514107⟩,
  ⟨3197494,3514073⟩,
  ⟨3197455,3514039⟩,
  ⟨3197417,3514006⟩,
  ⟨3197378,3513972⟩,
  ⟨3197339,3513939⟩,
  ⟨3197300,3513905⟩,
  ⟨3197261,3513872⟩,
  ⟨3197223,3513838⟩,
  ⟨3197184,3513804⟩,
  ⟨3197145,3513771⟩,
  ⟨3197106,3513737⟩,
  ⟨3197068,3513704⟩,
  ⟨3197029,3513670⟩,
  ⟨3196990,3513636⟩,
  ⟨3196951,3513603⟩,
  ⟨3196913,3513569⟩,
  ⟨3196874,3513536⟩,
  ⟨3196835,3513502⟩,
  ⟨3196796,3513469⟩,
  ⟨3196758,3513435⟩,
  ⟨3196719,3513402⟩,
  ⟨3196680,3513368⟩,
  ⟨3196642,3513334⟩,
  ⟨3196603,3513301⟩,
  ⟨3196564,3513267⟩
]

theorem screenA198400Block15808_15840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15808 screenA198400Boundary15840 screenA198400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15808 screenA198400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15840_15872 : List CellEndpoint := [
  ⟨3196525,3513234⟩,
  ⟨3196487,3513200⟩,
  ⟨3196448,3513167⟩,
  ⟨3196409,3513133⟩,
  ⟨3196370,3513100⟩,
  ⟨3196332,3513066⟩,
  ⟨3196293,3513033⟩,
  ⟨3196254,3512999⟩,
  ⟨3196216,3512965⟩,
  ⟨3196177,3512932⟩,
  ⟨3196138,3512898⟩,
  ⟨3196099,3512865⟩,
  ⟨3196061,3512831⟩,
  ⟨3196022,3512798⟩,
  ⟨3195983,3512764⟩,
  ⟨3195945,3512731⟩,
  ⟨3195906,3512697⟩,
  ⟨3195867,3512664⟩,
  ⟨3195829,3512630⟩,
  ⟨3195790,3512597⟩,
  ⟨3195751,3512563⟩,
  ⟨3195712,3512530⟩,
  ⟨3195674,3512496⟩,
  ⟨3195635,3512463⟩,
  ⟨3195596,3512429⟩,
  ⟨3195558,3512396⟩,
  ⟨3195519,3512362⟩,
  ⟨3195480,3512329⟩,
  ⟨3195442,3512295⟩,
  ⟨3195403,3512262⟩,
  ⟨3195364,3512228⟩,
  ⟨3195326,3512195⟩
]

theorem screenA198400Block15840_15872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15840 screenA198400Boundary15872 screenA198400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15840 screenA198400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15360_15424 : List CellEndpoint := screenA198400Rows15360_15392++screenA198400Rows15392_15424
theorem screenA198400Block15360_15424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary15424 screenA198400Rows15360_15424 :=
  screenA198400Block15360_15392.append screenA198400Block15392_15424

def screenA198400Rows15424_15488 : List CellEndpoint := screenA198400Rows15424_15456++screenA198400Rows15456_15488
theorem screenA198400Block15424_15488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15424 screenA198400Boundary15488 screenA198400Rows15424_15488 :=
  screenA198400Block15424_15456.append screenA198400Block15456_15488

def screenA198400Rows15360_15488 : List CellEndpoint := screenA198400Rows15360_15424++screenA198400Rows15424_15488
theorem screenA198400Block15360_15488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary15488 screenA198400Rows15360_15488 :=
  screenA198400Block15360_15424.append screenA198400Block15424_15488

def screenA198400Rows15488_15552 : List CellEndpoint := screenA198400Rows15488_15520++screenA198400Rows15520_15552
theorem screenA198400Block15488_15552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15488 screenA198400Boundary15552 screenA198400Rows15488_15552 :=
  screenA198400Block15488_15520.append screenA198400Block15520_15552

def screenA198400Rows15552_15616 : List CellEndpoint := screenA198400Rows15552_15584++screenA198400Rows15584_15616
theorem screenA198400Block15552_15616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15552 screenA198400Boundary15616 screenA198400Rows15552_15616 :=
  screenA198400Block15552_15584.append screenA198400Block15584_15616

def screenA198400Rows15488_15616 : List CellEndpoint := screenA198400Rows15488_15552++screenA198400Rows15552_15616
theorem screenA198400Block15488_15616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15488 screenA198400Boundary15616 screenA198400Rows15488_15616 :=
  screenA198400Block15488_15552.append screenA198400Block15552_15616

def screenA198400Rows15360_15616 : List CellEndpoint := screenA198400Rows15360_15488++screenA198400Rows15488_15616
theorem screenA198400Block15360_15616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary15616 screenA198400Rows15360_15616 :=
  screenA198400Block15360_15488.append screenA198400Block15488_15616

def screenA198400Rows15616_15680 : List CellEndpoint := screenA198400Rows15616_15648++screenA198400Rows15648_15680
theorem screenA198400Block15616_15680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15616 screenA198400Boundary15680 screenA198400Rows15616_15680 :=
  screenA198400Block15616_15648.append screenA198400Block15648_15680

def screenA198400Rows15680_15744 : List CellEndpoint := screenA198400Rows15680_15712++screenA198400Rows15712_15744
theorem screenA198400Block15680_15744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15680 screenA198400Boundary15744 screenA198400Rows15680_15744 :=
  screenA198400Block15680_15712.append screenA198400Block15712_15744

def screenA198400Rows15616_15744 : List CellEndpoint := screenA198400Rows15616_15680++screenA198400Rows15680_15744
theorem screenA198400Block15616_15744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15616 screenA198400Boundary15744 screenA198400Rows15616_15744 :=
  screenA198400Block15616_15680.append screenA198400Block15680_15744

def screenA198400Rows15744_15808 : List CellEndpoint := screenA198400Rows15744_15776++screenA198400Rows15776_15808
theorem screenA198400Block15744_15808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15744 screenA198400Boundary15808 screenA198400Rows15744_15808 :=
  screenA198400Block15744_15776.append screenA198400Block15776_15808

def screenA198400Rows15808_15872 : List CellEndpoint := screenA198400Rows15808_15840++screenA198400Rows15840_15872
theorem screenA198400Block15808_15872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15808 screenA198400Boundary15872 screenA198400Rows15808_15872 :=
  screenA198400Block15808_15840.append screenA198400Block15840_15872

def screenA198400Rows15744_15872 : List CellEndpoint := screenA198400Rows15744_15808++screenA198400Rows15808_15872
theorem screenA198400Block15744_15872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15744 screenA198400Boundary15872 screenA198400Rows15744_15872 :=
  screenA198400Block15744_15808.append screenA198400Block15808_15872

def screenA198400Rows15616_15872 : List CellEndpoint := screenA198400Rows15616_15744++screenA198400Rows15744_15872
theorem screenA198400Block15616_15872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15616 screenA198400Boundary15872 screenA198400Rows15616_15872 :=
  screenA198400Block15616_15744.append screenA198400Block15744_15872

def screenA198400Rows15360_15872 : List CellEndpoint := screenA198400Rows15360_15616++screenA198400Rows15616_15872
theorem screenA198400Block15360_15872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary15872 screenA198400Rows15360_15872 :=
  screenA198400Block15360_15616.append screenA198400Block15616_15872

end V8.RealModel.ScreenGrid
