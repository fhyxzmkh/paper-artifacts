import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows08192_08224 : List CellEndpoint := [
  ⟨3378423,3671062⟩,
  ⟨3378355,3671000⟩,
  ⟨3378287,3670938⟩,
  ⟨3378219,3670875⟩,
  ⟨3378151,3670813⟩,
  ⟨3378083,3670750⟩,
  ⟨3378015,3670688⟩,
  ⟨3377947,3670626⟩,
  ⟨3377879,3670563⟩,
  ⟨3377811,3670501⟩,
  ⟨3377743,3670439⟩,
  ⟨3377675,3670376⟩,
  ⟨3377607,3670314⟩,
  ⟨3377539,3670252⟩,
  ⟨3377471,3670189⟩,
  ⟨3377403,3670127⟩,
  ⟨3377335,3670065⟩,
  ⟨3377267,3670003⟩,
  ⟨3377199,3669940⟩,
  ⟨3377131,3669878⟩,
  ⟨3377063,3669816⟩,
  ⟨3376995,3669754⟩,
  ⟨3376927,3669691⟩,
  ⟨3376859,3669629⟩,
  ⟨3376792,3669567⟩,
  ⟨3376724,3669505⟩,
  ⟨3376656,3669442⟩,
  ⟨3376588,3669380⟩,
  ⟨3376520,3669318⟩,
  ⟨3376452,3669256⟩,
  ⟨3376384,3669194⟩,
  ⟨3376316,3669131⟩
]

theorem screenA101300Block08192_08224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08192 screenA101300Boundary08224 screenA101300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8192 screenA101300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08224_08256 : List CellEndpoint := [
  ⟨3376249,3669069⟩,
  ⟨3376181,3669007⟩,
  ⟨3376113,3668945⟩,
  ⟨3376045,3668883⟩,
  ⟨3375977,3668820⟩,
  ⟨3375910,3668758⟩,
  ⟨3375842,3668696⟩,
  ⟨3375774,3668634⟩,
  ⟨3375706,3668572⟩,
  ⟨3375638,3668510⟩,
  ⟨3375571,3668448⟩,
  ⟨3375503,3668386⟩,
  ⟨3375435,3668323⟩,
  ⟨3375367,3668261⟩,
  ⟨3375300,3668199⟩,
  ⟨3375232,3668137⟩,
  ⟨3375164,3668075⟩,
  ⟨3375097,3668013⟩,
  ⟨3375029,3667951⟩,
  ⟨3374961,3667889⟩,
  ⟨3374893,3667827⟩,
  ⟨3374826,3667765⟩,
  ⟨3374758,3667703⟩,
  ⟨3374690,3667641⟩,
  ⟨3374623,3667579⟩,
  ⟨3374555,3667517⟩,
  ⟨3374487,3667455⟩,
  ⟨3374420,3667393⟩,
  ⟨3374352,3667331⟩,
  ⟨3374284,3667269⟩,
  ⟨3374217,3667207⟩,
  ⟨3374149,3667145⟩
]

theorem screenA101300Block08224_08256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08224 screenA101300Boundary08256 screenA101300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8224 screenA101300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08256_08288 : List CellEndpoint := [
  ⟨3374081,3667083⟩,
  ⟨3374014,3667021⟩,
  ⟨3373946,3666959⟩,
  ⟨3373879,3666897⟩,
  ⟨3373811,3666835⟩,
  ⟨3373743,3666773⟩,
  ⟨3373676,3666711⟩,
  ⟨3373608,3666649⟩,
  ⟨3373541,3666587⟩,
  ⟨3373473,3666525⟩,
  ⟨3373406,3666463⟩,
  ⟨3373338,3666402⟩,
  ⟨3373270,3666340⟩,
  ⟨3373203,3666278⟩,
  ⟨3373135,3666216⟩,
  ⟨3373068,3666154⟩,
  ⟨3373000,3666092⟩,
  ⟨3372933,3666030⟩,
  ⟨3372865,3665968⟩,
  ⟨3372798,3665907⟩,
  ⟨3372730,3665845⟩,
  ⟨3372663,3665783⟩,
  ⟨3372595,3665721⟩,
  ⟨3372528,3665659⟩,
  ⟨3372460,3665597⟩,
  ⟨3372393,3665536⟩,
  ⟨3372325,3665474⟩,
  ⟨3372258,3665412⟩,
  ⟨3372191,3665350⟩,
  ⟨3372123,3665289⟩,
  ⟨3372056,3665227⟩,
  ⟨3371988,3665165⟩
]

theorem screenA101300Block08256_08288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08256 screenA101300Boundary08288 screenA101300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8256 screenA101300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08288_08320 : List CellEndpoint := [
  ⟨3371921,3665103⟩,
  ⟨3371853,3665041⟩,
  ⟨3371786,3664980⟩,
  ⟨3371719,3664918⟩,
  ⟨3371651,3664856⟩,
  ⟨3371584,3664795⟩,
  ⟨3371516,3664733⟩,
  ⟨3371449,3664671⟩,
  ⟨3371382,3664609⟩,
  ⟨3371314,3664548⟩,
  ⟨3371247,3664486⟩,
  ⟨3371180,3664424⟩,
  ⟨3371112,3664363⟩,
  ⟨3371045,3664301⟩,
  ⟨3370978,3664239⟩,
  ⟨3370910,3664178⟩,
  ⟨3370843,3664116⟩,
  ⟨3370776,3664054⟩,
  ⟨3370708,3663993⟩,
  ⟨3370641,3663931⟩,
  ⟨3370574,3663869⟩,
  ⟨3370507,3663808⟩,
  ⟨3370439,3663746⟩,
  ⟨3370372,3663685⟩,
  ⟨3370305,3663623⟩,
  ⟨3370237,3663561⟩,
  ⟨3370170,3663500⟩,
  ⟨3370103,3663438⟩,
  ⟨3370036,3663377⟩,
  ⟨3369969,3663315⟩,
  ⟨3369901,3663253⟩,
  ⟨3369834,3663192⟩
]

theorem screenA101300Block08288_08320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08288 screenA101300Boundary08320 screenA101300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8288 screenA101300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08320_08352 : List CellEndpoint := [
  ⟨3369767,3663130⟩,
  ⟨3369700,3663069⟩,
  ⟨3369632,3663007⟩,
  ⟨3369565,3662946⟩,
  ⟨3369498,3662884⟩,
  ⟨3369431,3662823⟩,
  ⟨3369364,3662761⟩,
  ⟨3369297,3662700⟩,
  ⟨3369229,3662638⟩,
  ⟨3369162,3662577⟩,
  ⟨3369095,3662515⟩,
  ⟨3369028,3662454⟩,
  ⟨3368961,3662392⟩,
  ⟨3368894,3662331⟩,
  ⟨3368827,3662269⟩,
  ⟨3368760,3662208⟩,
  ⟨3368693,3662146⟩,
  ⟨3368625,3662085⟩,
  ⟨3368558,3662023⟩,
  ⟨3368491,3661962⟩,
  ⟨3368424,3661901⟩,
  ⟨3368357,3661839⟩,
  ⟨3368290,3661778⟩,
  ⟨3368223,3661716⟩,
  ⟨3368156,3661655⟩,
  ⟨3368089,3661594⟩,
  ⟨3368022,3661532⟩,
  ⟨3367955,3661471⟩,
  ⟨3367888,3661409⟩,
  ⟨3367821,3661348⟩,
  ⟨3367754,3661287⟩,
  ⟨3367687,3661225⟩
]

theorem screenA101300Block08320_08352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08320 screenA101300Boundary08352 screenA101300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8320 screenA101300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08352_08384 : List CellEndpoint := [
  ⟨3367620,3661164⟩,
  ⟨3367553,3661103⟩,
  ⟨3367486,3661041⟩,
  ⟨3367419,3660980⟩,
  ⟨3367352,3660919⟩,
  ⟨3367285,3660857⟩,
  ⟨3367218,3660796⟩,
  ⟨3367151,3660735⟩,
  ⟨3367084,3660673⟩,
  ⟨3367017,3660612⟩,
  ⟨3366950,3660551⟩,
  ⟨3366883,3660490⟩,
  ⟨3366816,3660428⟩,
  ⟨3366749,3660367⟩,
  ⟨3366682,3660306⟩,
  ⟨3366615,3660245⟩,
  ⟨3366549,3660183⟩,
  ⟨3366482,3660122⟩,
  ⟨3366415,3660061⟩,
  ⟨3366348,3660000⟩,
  ⟨3366281,3659938⟩,
  ⟨3366214,3659877⟩,
  ⟨3366147,3659816⟩,
  ⟨3366080,3659755⟩,
  ⟨3366014,3659694⟩,
  ⟨3365947,3659632⟩,
  ⟨3365880,3659571⟩,
  ⟨3365813,3659510⟩,
  ⟨3365746,3659449⟩,
  ⟨3365679,3659388⟩,
  ⟨3365613,3659327⟩,
  ⟨3365546,3659265⟩
]

theorem screenA101300Block08352_08384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08352 screenA101300Boundary08384 screenA101300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8352 screenA101300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08384_08416 : List CellEndpoint := [
  ⟨3365479,3659204⟩,
  ⟨3365412,3659143⟩,
  ⟨3365345,3659082⟩,
  ⟨3365279,3659021⟩,
  ⟨3365212,3658960⟩,
  ⟨3365145,3658899⟩,
  ⟨3365078,3658838⟩,
  ⟨3365012,3658777⟩,
  ⟨3364945,3658715⟩,
  ⟨3364878,3658654⟩,
  ⟨3364811,3658593⟩,
  ⟨3364745,3658532⟩,
  ⟨3364678,3658471⟩,
  ⟨3364611,3658410⟩,
  ⟨3364544,3658349⟩,
  ⟨3364478,3658288⟩,
  ⟨3364411,3658227⟩,
  ⟨3364344,3658166⟩,
  ⟨3364278,3658105⟩,
  ⟨3364211,3658044⟩,
  ⟨3364144,3657983⟩,
  ⟨3364078,3657922⟩,
  ⟨3364011,3657861⟩,
  ⟨3363944,3657800⟩,
  ⟨3363878,3657739⟩,
  ⟨3363811,3657678⟩,
  ⟨3363744,3657617⟩,
  ⟨3363678,3657556⟩,
  ⟨3363611,3657495⟩,
  ⟨3363545,3657434⟩,
  ⟨3363478,3657373⟩,
  ⟨3363411,3657312⟩
]

theorem screenA101300Block08384_08416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08384 screenA101300Boundary08416 screenA101300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8384 screenA101300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08416_08448 : List CellEndpoint := [
  ⟨3363345,3657251⟩,
  ⟨3363278,3657190⟩,
  ⟨3363212,3657129⟩,
  ⟨3363145,3657068⟩,
  ⟨3363078,3657007⟩,
  ⟨3363012,3656947⟩,
  ⟨3362945,3656886⟩,
  ⟨3362879,3656825⟩,
  ⟨3362812,3656764⟩,
  ⟨3362746,3656703⟩,
  ⟨3362679,3656642⟩,
  ⟨3362613,3656581⟩,
  ⟨3362546,3656520⟩,
  ⟨3362480,3656460⟩,
  ⟨3362413,3656399⟩,
  ⟨3362347,3656338⟩,
  ⟨3362280,3656277⟩,
  ⟨3362214,3656216⟩,
  ⟨3362147,3656155⟩,
  ⟨3362081,3656095⟩,
  ⟨3362014,3656034⟩,
  ⟨3361948,3655973⟩,
  ⟨3361881,3655912⟩,
  ⟨3361815,3655851⟩,
  ⟨3361749,3655791⟩,
  ⟨3361682,3655730⟩,
  ⟨3361616,3655669⟩,
  ⟨3361549,3655608⟩,
  ⟨3361483,3655547⟩,
  ⟨3361416,3655487⟩,
  ⟨3361350,3655426⟩,
  ⟨3361284,3655365⟩
]

theorem screenA101300Block08416_08448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08416 screenA101300Boundary08448 screenA101300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8416 screenA101300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08448_08480 : List CellEndpoint := [
  ⟨3361217,3655305⟩,
  ⟨3361151,3655244⟩,
  ⟨3361084,3655183⟩,
  ⟨3361018,3655122⟩,
  ⟨3360952,3655062⟩,
  ⟨3360885,3655001⟩,
  ⟨3360819,3654940⟩,
  ⟨3360753,3654880⟩,
  ⟨3360686,3654819⟩,
  ⟨3360620,3654758⟩,
  ⟨3360554,3654697⟩,
  ⟨3360487,3654637⟩,
  ⟨3360421,3654576⟩,
  ⟨3360355,3654516⟩,
  ⟨3360288,3654455⟩,
  ⟨3360222,3654394⟩,
  ⟨3360156,3654334⟩,
  ⟨3360089,3654273⟩,
  ⟨3360023,3654212⟩,
  ⟨3359957,3654152⟩,
  ⟨3359891,3654091⟩,
  ⟨3359824,3654031⟩,
  ⟨3359758,3653970⟩,
  ⟨3359692,3653909⟩,
  ⟨3359626,3653849⟩,
  ⟨3359559,3653788⟩,
  ⟨3359493,3653728⟩,
  ⟨3359427,3653667⟩,
  ⟨3359361,3653606⟩,
  ⟨3359294,3653546⟩,
  ⟨3359228,3653485⟩,
  ⟨3359162,3653425⟩
]

theorem screenA101300Block08448_08480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08448 screenA101300Boundary08480 screenA101300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8448 screenA101300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08480_08512 : List CellEndpoint := [
  ⟨3359096,3653364⟩,
  ⟨3359030,3653304⟩,
  ⟨3358963,3653243⟩,
  ⟨3358897,3653183⟩,
  ⟨3358831,3653122⟩,
  ⟨3358765,3653062⟩,
  ⟨3358699,3653001⟩,
  ⟨3358633,3652941⟩,
  ⟨3358566,3652880⟩,
  ⟨3358500,3652820⟩,
  ⟨3358434,3652759⟩,
  ⟨3358368,3652699⟩,
  ⟨3358302,3652638⟩,
  ⟨3358236,3652578⟩,
  ⟨3358170,3652517⟩,
  ⟨3358104,3652457⟩,
  ⟨3358037,3652397⟩,
  ⟨3357971,3652336⟩,
  ⟨3357905,3652276⟩,
  ⟨3357839,3652215⟩,
  ⟨3357773,3652155⟩,
  ⟨3357707,3652094⟩,
  ⟨3357641,3652034⟩,
  ⟨3357575,3651974⟩,
  ⟨3357509,3651913⟩,
  ⟨3357443,3651853⟩,
  ⟨3357377,3651793⟩,
  ⟨3357311,3651732⟩,
  ⟨3357245,3651672⟩,
  ⟨3357179,3651611⟩,
  ⟨3357113,3651551⟩,
  ⟨3357047,3651491⟩
]

theorem screenA101300Block08480_08512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08480 screenA101300Boundary08512 screenA101300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8480 screenA101300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08512_08544 : List CellEndpoint := [
  ⟨3356981,3651430⟩,
  ⟨3356915,3651370⟩,
  ⟨3356849,3651310⟩,
  ⟨3356783,3651249⟩,
  ⟨3356717,3651189⟩,
  ⟨3356651,3651129⟩,
  ⟨3356585,3651069⟩,
  ⟨3356519,3651008⟩,
  ⟨3356453,3650948⟩,
  ⟨3356387,3650888⟩,
  ⟨3356321,3650827⟩,
  ⟨3356255,3650767⟩,
  ⟨3356189,3650707⟩,
  ⟨3356124,3650647⟩,
  ⟨3356058,3650586⟩,
  ⟨3355992,3650526⟩,
  ⟨3355926,3650466⟩,
  ⟨3355860,3650406⟩,
  ⟨3355794,3650345⟩,
  ⟨3355728,3650285⟩,
  ⟨3355662,3650225⟩,
  ⟨3355596,3650165⟩,
  ⟨3355531,3650105⟩,
  ⟨3355465,3650044⟩,
  ⟨3355399,3649984⟩,
  ⟨3355333,3649924⟩,
  ⟨3355267,3649864⟩,
  ⟨3355201,3649804⟩,
  ⟨3355136,3649744⟩,
  ⟨3355070,3649683⟩,
  ⟨3355004,3649623⟩,
  ⟨3354938,3649563⟩
]

theorem screenA101300Block08512_08544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08512 screenA101300Boundary08544 screenA101300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8512 screenA101300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08544_08576 : List CellEndpoint := [
  ⟨3354872,3649503⟩,
  ⟨3354807,3649443⟩,
  ⟨3354741,3649383⟩,
  ⟨3354675,3649323⟩,
  ⟨3354609,3649263⟩,
  ⟨3354544,3649202⟩,
  ⟨3354478,3649142⟩,
  ⟨3354412,3649082⟩,
  ⟨3354346,3649022⟩,
  ⟨3354280,3648962⟩,
  ⟨3354215,3648902⟩,
  ⟨3354149,3648842⟩,
  ⟨3354083,3648782⟩,
  ⟨3354018,3648722⟩,
  ⟨3353952,3648662⟩,
  ⟨3353886,3648602⟩,
  ⟨3353820,3648542⟩,
  ⟨3353755,3648482⟩,
  ⟨3353689,3648422⟩,
  ⟨3353623,3648362⟩,
  ⟨3353558,3648302⟩,
  ⟨3353492,3648242⟩,
  ⟨3353426,3648182⟩,
  ⟨3353361,3648122⟩,
  ⟨3353295,3648062⟩,
  ⟨3353229,3648002⟩,
  ⟨3353164,3647942⟩,
  ⟨3353098,3647882⟩,
  ⟨3353032,3647822⟩,
  ⟨3352967,3647762⟩,
  ⟨3352901,3647702⟩,
  ⟨3352836,3647642⟩
]

theorem screenA101300Block08544_08576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08544 screenA101300Boundary08576 screenA101300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8544 screenA101300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08576_08608 : List CellEndpoint := [
  ⟨3352770,3647582⟩,
  ⟨3352704,3647522⟩,
  ⟨3352639,3647462⟩,
  ⟨3352573,3647402⟩,
  ⟨3352508,3647342⟩,
  ⟨3352442,3647282⟩,
  ⟨3352376,3647222⟩,
  ⟨3352311,3647162⟩,
  ⟨3352245,3647103⟩,
  ⟨3352180,3647043⟩,
  ⟨3352114,3646983⟩,
  ⟨3352049,3646923⟩,
  ⟨3351983,3646863⟩,
  ⟨3351918,3646803⟩,
  ⟨3351852,3646743⟩,
  ⟨3351787,3646683⟩,
  ⟨3351721,3646624⟩,
  ⟨3351656,3646564⟩,
  ⟨3351590,3646504⟩,
  ⟨3351525,3646444⟩,
  ⟨3351459,3646384⟩,
  ⟨3351394,3646324⟩,
  ⟨3351328,3646265⟩,
  ⟨3351263,3646205⟩,
  ⟨3351197,3646145⟩,
  ⟨3351132,3646085⟩,
  ⟨3351066,3646025⟩,
  ⟨3351001,3645966⟩,
  ⟨3350935,3645906⟩,
  ⟨3350870,3645846⟩,
  ⟨3350805,3645786⟩,
  ⟨3350739,3645727⟩
]

theorem screenA101300Block08576_08608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08576 screenA101300Boundary08608 screenA101300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8576 screenA101300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08608_08640 : List CellEndpoint := [
  ⟨3350674,3645667⟩,
  ⟨3350608,3645607⟩,
  ⟨3350543,3645547⟩,
  ⟨3350478,3645488⟩,
  ⟨3350412,3645428⟩,
  ⟨3350347,3645368⟩,
  ⟨3350281,3645309⟩,
  ⟨3350216,3645249⟩,
  ⟨3350151,3645189⟩,
  ⟨3350085,3645129⟩,
  ⟨3350020,3645070⟩,
  ⟨3349955,3645010⟩,
  ⟨3349889,3644950⟩,
  ⟨3349824,3644891⟩,
  ⟨3349759,3644831⟩,
  ⟨3349693,3644771⟩,
  ⟨3349628,3644712⟩,
  ⟨3349563,3644652⟩,
  ⟨3349498,3644593⟩,
  ⟨3349432,3644533⟩,
  ⟨3349367,3644473⟩,
  ⟨3349302,3644414⟩,
  ⟨3349236,3644354⟩,
  ⟨3349171,3644294⟩,
  ⟨3349106,3644235⟩,
  ⟨3349041,3644175⟩,
  ⟨3348975,3644116⟩,
  ⟨3348910,3644056⟩,
  ⟨3348845,3643996⟩,
  ⟨3348780,3643937⟩,
  ⟨3348714,3643877⟩,
  ⟨3348649,3643818⟩
]

theorem screenA101300Block08608_08640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08608 screenA101300Boundary08640 screenA101300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8608 screenA101300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08640_08672 : List CellEndpoint := [
  ⟨3348584,3643758⟩,
  ⟨3348519,3643699⟩,
  ⟨3348454,3643639⟩,
  ⟨3348388,3643580⟩,
  ⟨3348323,3643520⟩,
  ⟨3348258,3643461⟩,
  ⟨3348193,3643401⟩,
  ⟨3348128,3643342⟩,
  ⟨3348062,3643282⟩,
  ⟨3347997,3643223⟩,
  ⟨3347932,3643163⟩,
  ⟨3347867,3643104⟩,
  ⟨3347802,3643044⟩,
  ⟨3347737,3642985⟩,
  ⟨3347672,3642925⟩,
  ⟨3347606,3642866⟩,
  ⟨3347541,3642806⟩,
  ⟨3347476,3642747⟩,
  ⟨3347411,3642687⟩,
  ⟨3347346,3642628⟩,
  ⟨3347281,3642568⟩,
  ⟨3347216,3642509⟩,
  ⟨3347151,3642450⟩,
  ⟨3347086,3642390⟩,
  ⟨3347020,3642331⟩,
  ⟨3346955,3642271⟩,
  ⟨3346890,3642212⟩,
  ⟨3346825,3642153⟩,
  ⟨3346760,3642093⟩,
  ⟨3346695,3642034⟩,
  ⟨3346630,3641974⟩,
  ⟨3346565,3641915⟩
]

theorem screenA101300Block08640_08672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08640 screenA101300Boundary08672 screenA101300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8640 screenA101300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08672_08704 : List CellEndpoint := [
  ⟨3346500,3641856⟩,
  ⟨3346435,3641796⟩,
  ⟨3346370,3641737⟩,
  ⟨3346305,3641678⟩,
  ⟨3346240,3641618⟩,
  ⟨3346175,3641559⟩,
  ⟨3346110,3641500⟩,
  ⟨3346045,3641440⟩,
  ⟨3345980,3641381⟩,
  ⟨3345915,3641322⟩,
  ⟨3345850,3641262⟩,
  ⟨3345785,3641203⟩,
  ⟨3345720,3641144⟩,
  ⟨3345655,3641085⟩,
  ⟨3345590,3641025⟩,
  ⟨3345525,3640966⟩,
  ⟨3345460,3640907⟩,
  ⟨3345396,3640848⟩,
  ⟨3345331,3640788⟩,
  ⟨3345266,3640729⟩,
  ⟨3345201,3640670⟩,
  ⟨3345136,3640611⟩,
  ⟨3345071,3640551⟩,
  ⟨3345006,3640492⟩,
  ⟨3344941,3640433⟩,
  ⟨3344876,3640374⟩,
  ⟨3344811,3640314⟩,
  ⟨3344747,3640255⟩,
  ⟨3344682,3640196⟩,
  ⟨3344617,3640137⟩,
  ⟨3344552,3640078⟩,
  ⟨3344487,3640019⟩
]

theorem screenA101300Block08672_08704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08672 screenA101300Boundary08704 screenA101300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8672 screenA101300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08192_08256 : List CellEndpoint := screenA101300Rows08192_08224++screenA101300Rows08224_08256
theorem screenA101300Block08192_08256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08192 screenA101300Boundary08256 screenA101300Rows08192_08256 :=
  screenA101300Block08192_08224.append screenA101300Block08224_08256

def screenA101300Rows08256_08320 : List CellEndpoint := screenA101300Rows08256_08288++screenA101300Rows08288_08320
theorem screenA101300Block08256_08320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08256 screenA101300Boundary08320 screenA101300Rows08256_08320 :=
  screenA101300Block08256_08288.append screenA101300Block08288_08320

def screenA101300Rows08192_08320 : List CellEndpoint := screenA101300Rows08192_08256++screenA101300Rows08256_08320
theorem screenA101300Block08192_08320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08192 screenA101300Boundary08320 screenA101300Rows08192_08320 :=
  screenA101300Block08192_08256.append screenA101300Block08256_08320

def screenA101300Rows08320_08384 : List CellEndpoint := screenA101300Rows08320_08352++screenA101300Rows08352_08384
theorem screenA101300Block08320_08384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08320 screenA101300Boundary08384 screenA101300Rows08320_08384 :=
  screenA101300Block08320_08352.append screenA101300Block08352_08384

def screenA101300Rows08384_08448 : List CellEndpoint := screenA101300Rows08384_08416++screenA101300Rows08416_08448
theorem screenA101300Block08384_08448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08384 screenA101300Boundary08448 screenA101300Rows08384_08448 :=
  screenA101300Block08384_08416.append screenA101300Block08416_08448

def screenA101300Rows08320_08448 : List CellEndpoint := screenA101300Rows08320_08384++screenA101300Rows08384_08448
theorem screenA101300Block08320_08448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08320 screenA101300Boundary08448 screenA101300Rows08320_08448 :=
  screenA101300Block08320_08384.append screenA101300Block08384_08448

def screenA101300Rows08192_08448 : List CellEndpoint := screenA101300Rows08192_08320++screenA101300Rows08320_08448
theorem screenA101300Block08192_08448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08192 screenA101300Boundary08448 screenA101300Rows08192_08448 :=
  screenA101300Block08192_08320.append screenA101300Block08320_08448

def screenA101300Rows08448_08512 : List CellEndpoint := screenA101300Rows08448_08480++screenA101300Rows08480_08512
theorem screenA101300Block08448_08512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08448 screenA101300Boundary08512 screenA101300Rows08448_08512 :=
  screenA101300Block08448_08480.append screenA101300Block08480_08512

def screenA101300Rows08512_08576 : List CellEndpoint := screenA101300Rows08512_08544++screenA101300Rows08544_08576
theorem screenA101300Block08512_08576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08512 screenA101300Boundary08576 screenA101300Rows08512_08576 :=
  screenA101300Block08512_08544.append screenA101300Block08544_08576

def screenA101300Rows08448_08576 : List CellEndpoint := screenA101300Rows08448_08512++screenA101300Rows08512_08576
theorem screenA101300Block08448_08576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08448 screenA101300Boundary08576 screenA101300Rows08448_08576 :=
  screenA101300Block08448_08512.append screenA101300Block08512_08576

def screenA101300Rows08576_08640 : List CellEndpoint := screenA101300Rows08576_08608++screenA101300Rows08608_08640
theorem screenA101300Block08576_08640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08576 screenA101300Boundary08640 screenA101300Rows08576_08640 :=
  screenA101300Block08576_08608.append screenA101300Block08608_08640

def screenA101300Rows08640_08704 : List CellEndpoint := screenA101300Rows08640_08672++screenA101300Rows08672_08704
theorem screenA101300Block08640_08704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08640 screenA101300Boundary08704 screenA101300Rows08640_08704 :=
  screenA101300Block08640_08672.append screenA101300Block08672_08704

def screenA101300Rows08576_08704 : List CellEndpoint := screenA101300Rows08576_08640++screenA101300Rows08640_08704
theorem screenA101300Block08576_08704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08576 screenA101300Boundary08704 screenA101300Rows08576_08704 :=
  screenA101300Block08576_08640.append screenA101300Block08640_08704

def screenA101300Rows08448_08704 : List CellEndpoint := screenA101300Rows08448_08576++screenA101300Rows08576_08704
theorem screenA101300Block08448_08704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08448 screenA101300Boundary08704 screenA101300Rows08448_08704 :=
  screenA101300Block08448_08576.append screenA101300Block08576_08704

def screenA101300Rows08192_08704 : List CellEndpoint := screenA101300Rows08192_08448++screenA101300Rows08448_08704
theorem screenA101300Block08192_08704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08192 screenA101300Boundary08704 screenA101300Rows08192_08704 :=
  screenA101300Block08192_08448.append screenA101300Block08448_08704

end V8.RealModel.ScreenGrid
