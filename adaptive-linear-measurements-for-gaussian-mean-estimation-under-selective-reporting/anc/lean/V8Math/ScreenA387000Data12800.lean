import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows12800_12832 : List CellEndpoint := [
  ⟨3517309,3803491⟩,
  ⟨3517266,3803452⟩,
  ⟨3517223,3803413⟩,
  ⟨3517181,3803375⟩,
  ⟨3517138,3803336⟩,
  ⟨3517095,3803297⟩,
  ⟨3517052,3803259⟩,
  ⟨3517009,3803220⟩,
  ⟨3516966,3803181⟩,
  ⟨3516923,3803143⟩,
  ⟨3516881,3803104⟩,
  ⟨3516838,3803065⟩,
  ⟨3516795,3803027⟩,
  ⟨3516752,3802988⟩,
  ⟨3516709,3802949⟩,
  ⟨3516666,3802911⟩,
  ⟨3516624,3802872⟩,
  ⟨3516581,3802833⟩,
  ⟨3516538,3802795⟩,
  ⟨3516495,3802756⟩,
  ⟨3516452,3802718⟩,
  ⟨3516410,3802679⟩,
  ⟨3516367,3802640⟩,
  ⟨3516324,3802602⟩,
  ⟨3516281,3802563⟩,
  ⟨3516238,3802524⟩,
  ⟨3516196,3802486⟩,
  ⟨3516153,3802447⟩,
  ⟨3516110,3802409⟩,
  ⟨3516067,3802370⟩,
  ⟨3516024,3802331⟩,
  ⟨3515982,3802293⟩
]

theorem screenA387000Block12800_12832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12800 screenA387000Boundary12832 screenA387000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12800 screenA387000Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12832_12864 : List CellEndpoint := [
  ⟨3515939,3802254⟩,
  ⟨3515896,3802215⟩,
  ⟨3515853,3802177⟩,
  ⟨3515810,3802138⟩,
  ⟨3515768,3802100⟩,
  ⟨3515725,3802061⟩,
  ⟨3515682,3802023⟩,
  ⟨3515639,3801984⟩,
  ⟨3515597,3801945⟩,
  ⟨3515554,3801907⟩,
  ⟨3515511,3801868⟩,
  ⟨3515468,3801830⟩,
  ⟨3515426,3801791⟩,
  ⟨3515383,3801752⟩,
  ⟨3515340,3801714⟩,
  ⟨3515297,3801675⟩,
  ⟨3515255,3801637⟩,
  ⟨3515212,3801598⟩,
  ⟨3515169,3801560⟩,
  ⟨3515126,3801521⟩,
  ⟨3515084,3801483⟩,
  ⟨3515041,3801444⟩,
  ⟨3514998,3801405⟩,
  ⟨3514955,3801367⟩,
  ⟨3514913,3801328⟩,
  ⟨3514870,3801290⟩,
  ⟨3514827,3801251⟩,
  ⟨3514785,3801213⟩,
  ⟨3514742,3801174⟩,
  ⟨3514699,3801136⟩,
  ⟨3514657,3801097⟩,
  ⟨3514614,3801059⟩
]

theorem screenA387000Block12832_12864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12832 screenA387000Boundary12864 screenA387000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12832 screenA387000Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12864_12896 : List CellEndpoint := [
  ⟨3514571,3801020⟩,
  ⟨3514528,3800982⟩,
  ⟨3514486,3800943⟩,
  ⟨3514443,3800905⟩,
  ⟨3514400,3800866⟩,
  ⟨3514358,3800828⟩,
  ⟨3514315,3800789⟩,
  ⟨3514272,3800751⟩,
  ⟨3514230,3800712⟩,
  ⟨3514187,3800674⟩,
  ⟨3514144,3800635⟩,
  ⟨3514102,3800597⟩,
  ⟨3514059,3800558⟩,
  ⟨3514016,3800520⟩,
  ⟨3513974,3800481⟩,
  ⟨3513931,3800443⟩,
  ⟨3513888,3800404⟩,
  ⟨3513846,3800366⟩,
  ⟨3513803,3800327⟩,
  ⟨3513760,3800289⟩,
  ⟨3513718,3800250⟩,
  ⟨3513675,3800212⟩,
  ⟨3513632,3800173⟩,
  ⟨3513590,3800135⟩,
  ⟨3513547,3800096⟩,
  ⟨3513505,3800058⟩,
  ⟨3513462,3800020⟩,
  ⟨3513419,3799981⟩,
  ⟨3513377,3799943⟩,
  ⟨3513334,3799904⟩,
  ⟨3513291,3799866⟩,
  ⟨3513249,3799827⟩
]

theorem screenA387000Block12864_12896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12864 screenA387000Boundary12896 screenA387000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12864 screenA387000Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12896_12928 : List CellEndpoint := [
  ⟨3513206,3799789⟩,
  ⟨3513164,3799750⟩,
  ⟨3513121,3799712⟩,
  ⟨3513078,3799674⟩,
  ⟨3513036,3799635⟩,
  ⟨3512993,3799597⟩,
  ⟨3512951,3799558⟩,
  ⟨3512908,3799520⟩,
  ⟨3512865,3799481⟩,
  ⟨3512823,3799443⟩,
  ⟨3512780,3799405⟩,
  ⟨3512738,3799366⟩,
  ⟨3512695,3799328⟩,
  ⟨3512653,3799289⟩,
  ⟨3512610,3799251⟩,
  ⟨3512567,3799213⟩,
  ⟨3512525,3799174⟩,
  ⟨3512482,3799136⟩,
  ⟨3512440,3799097⟩,
  ⟨3512397,3799059⟩,
  ⟨3512355,3799021⟩,
  ⟨3512312,3798982⟩,
  ⟨3512269,3798944⟩,
  ⟨3512227,3798906⟩,
  ⟨3512184,3798867⟩,
  ⟨3512142,3798829⟩,
  ⟨3512099,3798790⟩,
  ⟨3512057,3798752⟩,
  ⟨3512014,3798714⟩,
  ⟨3511972,3798675⟩,
  ⟨3511929,3798637⟩,
  ⟨3511887,3798599⟩
]

theorem screenA387000Block12896_12928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12896 screenA387000Boundary12928 screenA387000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12896 screenA387000Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12928_12960 : List CellEndpoint := [
  ⟨3511844,3798560⟩,
  ⟨3511802,3798522⟩,
  ⟨3511759,3798484⟩,
  ⟨3511717,3798445⟩,
  ⟨3511674,3798407⟩,
  ⟨3511631,3798369⟩,
  ⟨3511589,3798330⟩,
  ⟨3511546,3798292⟩,
  ⟨3511504,3798254⟩,
  ⟨3511461,3798215⟩,
  ⟨3511419,3798177⟩,
  ⟨3511376,3798139⟩,
  ⟨3511334,3798100⟩,
  ⟨3511291,3798062⟩,
  ⟨3511249,3798024⟩,
  ⟨3511206,3797985⟩,
  ⟨3511164,3797947⟩,
  ⟨3511121,3797909⟩,
  ⟨3511079,3797870⟩,
  ⟨3511036,3797832⟩,
  ⟨3510994,3797794⟩,
  ⟨3510951,3797756⟩,
  ⟨3510909,3797717⟩,
  ⟨3510867,3797679⟩,
  ⟨3510824,3797641⟩,
  ⟨3510782,3797602⟩,
  ⟨3510739,3797564⟩,
  ⟨3510697,3797526⟩,
  ⟨3510654,3797488⟩,
  ⟨3510612,3797449⟩,
  ⟨3510569,3797411⟩,
  ⟨3510527,3797373⟩
]

theorem screenA387000Block12928_12960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12928 screenA387000Boundary12960 screenA387000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12928 screenA387000Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12960_12992 : List CellEndpoint := [
  ⟨3510484,3797334⟩,
  ⟨3510442,3797296⟩,
  ⟨3510399,3797258⟩,
  ⟨3510357,3797220⟩,
  ⟨3510315,3797181⟩,
  ⟨3510272,3797143⟩,
  ⟨3510230,3797105⟩,
  ⟨3510187,3797067⟩,
  ⟨3510145,3797028⟩,
  ⟨3510102,3796990⟩,
  ⟨3510060,3796952⟩,
  ⟨3510017,3796914⟩,
  ⟨3509975,3796875⟩,
  ⟨3509933,3796837⟩,
  ⟨3509890,3796799⟩,
  ⟨3509848,3796761⟩,
  ⟨3509805,3796723⟩,
  ⟨3509763,3796684⟩,
  ⟨3509721,3796646⟩,
  ⟨3509678,3796608⟩,
  ⟨3509636,3796570⟩,
  ⟨3509593,3796531⟩,
  ⟨3509551,3796493⟩,
  ⟨3509509,3796455⟩,
  ⟨3509466,3796417⟩,
  ⟨3509424,3796379⟩,
  ⟨3509381,3796340⟩,
  ⟨3509339,3796302⟩,
  ⟨3509297,3796264⟩,
  ⟨3509254,3796226⟩,
  ⟨3509212,3796188⟩,
  ⟨3509169,3796149⟩
]

theorem screenA387000Block12960_12992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12960 screenA387000Boundary12992 screenA387000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12960 screenA387000Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12992_13024 : List CellEndpoint := [
  ⟨3509127,3796111⟩,
  ⟨3509085,3796073⟩,
  ⟨3509042,3796035⟩,
  ⟨3509000,3795997⟩,
  ⟨3508958,3795959⟩,
  ⟨3508915,3795920⟩,
  ⟨3508873,3795882⟩,
  ⟨3508831,3795844⟩,
  ⟨3508788,3795806⟩,
  ⟨3508746,3795768⟩,
  ⟨3508704,3795730⟩,
  ⟨3508661,3795691⟩,
  ⟨3508619,3795653⟩,
  ⟨3508576,3795615⟩,
  ⟨3508534,3795577⟩,
  ⟨3508492,3795539⟩,
  ⟨3508449,3795501⟩,
  ⟨3508407,3795463⟩,
  ⟨3508365,3795424⟩,
  ⟨3508323,3795386⟩,
  ⟨3508280,3795348⟩,
  ⟨3508238,3795310⟩,
  ⟨3508196,3795272⟩,
  ⟨3508153,3795234⟩,
  ⟨3508111,3795196⟩,
  ⟨3508069,3795157⟩,
  ⟨3508026,3795119⟩,
  ⟨3507984,3795081⟩,
  ⟨3507942,3795043⟩,
  ⟨3507899,3795005⟩,
  ⟨3507857,3794967⟩,
  ⟨3507815,3794929⟩
]

theorem screenA387000Block12992_13024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12992 screenA387000Boundary13024 screenA387000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12992 screenA387000Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13024_13056 : List CellEndpoint := [
  ⟨3507773,3794891⟩,
  ⟨3507730,3794853⟩,
  ⟨3507688,3794815⟩,
  ⟨3507646,3794776⟩,
  ⟨3507603,3794738⟩,
  ⟨3507561,3794700⟩,
  ⟨3507519,3794662⟩,
  ⟨3507477,3794624⟩,
  ⟨3507434,3794586⟩,
  ⟨3507392,3794548⟩,
  ⟨3507350,3794510⟩,
  ⟨3507308,3794472⟩,
  ⟨3507265,3794434⟩,
  ⟨3507223,3794396⟩,
  ⟨3507181,3794358⟩,
  ⟨3507139,3794320⟩,
  ⟨3507096,3794281⟩,
  ⟨3507054,3794243⟩,
  ⟨3507012,3794205⟩,
  ⟨3506970,3794167⟩,
  ⟨3506927,3794129⟩,
  ⟨3506885,3794091⟩,
  ⟨3506843,3794053⟩,
  ⟨3506801,3794015⟩,
  ⟨3506759,3793977⟩,
  ⟨3506716,3793939⟩,
  ⟨3506674,3793901⟩,
  ⟨3506632,3793863⟩,
  ⟨3506590,3793825⟩,
  ⟨3506547,3793787⟩,
  ⟨3506505,3793749⟩,
  ⟨3506463,3793711⟩
]

theorem screenA387000Block13024_13056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13024 screenA387000Boundary13056 screenA387000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13024 screenA387000Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13056_13088 : List CellEndpoint := [
  ⟨3506421,3793673⟩,
  ⟨3506379,3793635⟩,
  ⟨3506336,3793597⟩,
  ⟨3506294,3793559⟩,
  ⟨3506252,3793521⟩,
  ⟨3506210,3793483⟩,
  ⟨3506168,3793445⟩,
  ⟨3506126,3793407⟩,
  ⟨3506083,3793369⟩,
  ⟨3506041,3793331⟩,
  ⟨3505999,3793293⟩,
  ⟨3505957,3793255⟩,
  ⟨3505915,3793217⟩,
  ⟨3505872,3793179⟩,
  ⟨3505830,3793141⟩,
  ⟨3505788,3793103⟩,
  ⟨3505746,3793065⟩,
  ⟨3505704,3793027⟩,
  ⟨3505662,3792989⟩,
  ⟨3505619,3792951⟩,
  ⟨3505577,3792913⟩,
  ⟨3505535,3792875⟩,
  ⟨3505493,3792837⟩,
  ⟨3505451,3792799⟩,
  ⟨3505409,3792761⟩,
  ⟨3505367,3792723⟩,
  ⟨3505324,3792685⟩,
  ⟨3505282,3792647⟩,
  ⟨3505240,3792609⟩,
  ⟨3505198,3792571⟩,
  ⟨3505156,3792533⟩,
  ⟨3505114,3792495⟩
]

theorem screenA387000Block13056_13088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13056 screenA387000Boundary13088 screenA387000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13056 screenA387000Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13088_13120 : List CellEndpoint := [
  ⟨3505072,3792458⟩,
  ⟨3505029,3792420⟩,
  ⟨3504987,3792382⟩,
  ⟨3504945,3792344⟩,
  ⟨3504903,3792306⟩,
  ⟨3504861,3792268⟩,
  ⟨3504819,3792230⟩,
  ⟨3504777,3792192⟩,
  ⟨3504735,3792154⟩,
  ⟨3504693,3792116⟩,
  ⟨3504650,3792078⟩,
  ⟨3504608,3792040⟩,
  ⟨3504566,3792003⟩,
  ⟨3504524,3791965⟩,
  ⟨3504482,3791927⟩,
  ⟨3504440,3791889⟩,
  ⟨3504398,3791851⟩,
  ⟨3504356,3791813⟩,
  ⟨3504314,3791775⟩,
  ⟨3504272,3791737⟩,
  ⟨3504230,3791699⟩,
  ⟨3504187,3791661⟩,
  ⟨3504145,3791624⟩,
  ⟨3504103,3791586⟩,
  ⟨3504061,3791548⟩,
  ⟨3504019,3791510⟩,
  ⟨3503977,3791472⟩,
  ⟨3503935,3791434⟩,
  ⟨3503893,3791396⟩,
  ⟨3503851,3791358⟩,
  ⟨3503809,3791321⟩,
  ⟨3503767,3791283⟩
]

theorem screenA387000Block13088_13120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13088 screenA387000Boundary13120 screenA387000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13088 screenA387000Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13120_13152 : List CellEndpoint := [
  ⟨3503725,3791245⟩,
  ⟨3503683,3791207⟩,
  ⟨3503641,3791169⟩,
  ⟨3503599,3791131⟩,
  ⟨3503557,3791094⟩,
  ⟨3503515,3791056⟩,
  ⟨3503472,3791018⟩,
  ⟨3503430,3790980⟩,
  ⟨3503388,3790942⟩,
  ⟨3503346,3790904⟩,
  ⟨3503304,3790867⟩,
  ⟨3503262,3790829⟩,
  ⟨3503220,3790791⟩,
  ⟨3503178,3790753⟩,
  ⟨3503136,3790715⟩,
  ⟨3503094,3790677⟩,
  ⟨3503052,3790640⟩,
  ⟨3503010,3790602⟩,
  ⟨3502968,3790564⟩,
  ⟨3502926,3790526⟩,
  ⟨3502884,3790488⟩,
  ⟨3502842,3790451⟩,
  ⟨3502800,3790413⟩,
  ⟨3502758,3790375⟩,
  ⟨3502716,3790337⟩,
  ⟨3502674,3790299⟩,
  ⟨3502632,3790262⟩,
  ⟨3502590,3790224⟩,
  ⟨3502548,3790186⟩,
  ⟨3502506,3790148⟩,
  ⟨3502464,3790110⟩,
  ⟨3502422,3790073⟩
]

theorem screenA387000Block13120_13152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13120 screenA387000Boundary13152 screenA387000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13120 screenA387000Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13152_13184 : List CellEndpoint := [
  ⟨3502381,3790035⟩,
  ⟨3502339,3789997⟩,
  ⟨3502297,3789959⟩,
  ⟨3502255,3789922⟩,
  ⟨3502213,3789884⟩,
  ⟨3502171,3789846⟩,
  ⟨3502129,3789808⟩,
  ⟨3502087,3789771⟩,
  ⟨3502045,3789733⟩,
  ⟨3502003,3789695⟩,
  ⟨3501961,3789657⟩,
  ⟨3501919,3789620⟩,
  ⟨3501877,3789582⟩,
  ⟨3501835,3789544⟩,
  ⟨3501793,3789506⟩,
  ⟨3501751,3789469⟩,
  ⟨3501709,3789431⟩,
  ⟨3501667,3789393⟩,
  ⟨3501626,3789355⟩,
  ⟨3501584,3789318⟩,
  ⟨3501542,3789280⟩,
  ⟨3501500,3789242⟩,
  ⟨3501458,3789204⟩,
  ⟨3501416,3789167⟩,
  ⟨3501374,3789129⟩,
  ⟨3501332,3789091⟩,
  ⟨3501290,3789054⟩,
  ⟨3501248,3789016⟩,
  ⟨3501206,3788978⟩,
  ⟨3501165,3788941⟩,
  ⟨3501123,3788903⟩,
  ⟨3501081,3788865⟩
]

theorem screenA387000Block13152_13184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13152 screenA387000Boundary13184 screenA387000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13152 screenA387000Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13184_13216 : List CellEndpoint := [
  ⟨3501039,3788827⟩,
  ⟨3500997,3788790⟩,
  ⟨3500955,3788752⟩,
  ⟨3500913,3788714⟩,
  ⟨3500871,3788677⟩,
  ⟨3500830,3788639⟩,
  ⟨3500788,3788601⟩,
  ⟨3500746,3788564⟩,
  ⟨3500704,3788526⟩,
  ⟨3500662,3788488⟩,
  ⟨3500620,3788451⟩,
  ⟨3500578,3788413⟩,
  ⟨3500536,3788375⟩,
  ⟨3500495,3788338⟩,
  ⟨3500453,3788300⟩,
  ⟨3500411,3788262⟩,
  ⟨3500369,3788225⟩,
  ⟨3500327,3788187⟩,
  ⟨3500285,3788149⟩,
  ⟨3500244,3788112⟩,
  ⟨3500202,3788074⟩,
  ⟨3500160,3788036⟩,
  ⟨3500118,3787999⟩,
  ⟨3500076,3787961⟩,
  ⟨3500034,3787924⟩,
  ⟨3499992,3787886⟩,
  ⟨3499951,3787848⟩,
  ⟨3499909,3787811⟩,
  ⟨3499867,3787773⟩,
  ⟨3499825,3787735⟩,
  ⟨3499783,3787698⟩,
  ⟨3499742,3787660⟩
]

theorem screenA387000Block13184_13216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13184 screenA387000Boundary13216 screenA387000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13184 screenA387000Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13216_13248 : List CellEndpoint := [
  ⟨3499700,3787623⟩,
  ⟨3499658,3787585⟩,
  ⟨3499616,3787547⟩,
  ⟨3499574,3787510⟩,
  ⟨3499533,3787472⟩,
  ⟨3499491,3787435⟩,
  ⟨3499449,3787397⟩,
  ⟨3499407,3787359⟩,
  ⟨3499365,3787322⟩,
  ⟨3499324,3787284⟩,
  ⟨3499282,3787247⟩,
  ⟨3499240,3787209⟩,
  ⟨3499198,3787171⟩,
  ⟨3499156,3787134⟩,
  ⟨3499115,3787096⟩,
  ⟨3499073,3787059⟩,
  ⟨3499031,3787021⟩,
  ⟨3498989,3786984⟩,
  ⟨3498948,3786946⟩,
  ⟨3498906,3786908⟩,
  ⟨3498864,3786871⟩,
  ⟨3498822,3786833⟩,
  ⟨3498781,3786796⟩,
  ⟨3498739,3786758⟩,
  ⟨3498697,3786721⟩,
  ⟨3498655,3786683⟩,
  ⟨3498614,3786646⟩,
  ⟨3498572,3786608⟩,
  ⟨3498530,3786570⟩,
  ⟨3498488,3786533⟩,
  ⟨3498447,3786495⟩,
  ⟨3498405,3786458⟩
]

theorem screenA387000Block13216_13248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13216 screenA387000Boundary13248 screenA387000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13216 screenA387000Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13248_13280 : List CellEndpoint := [
  ⟨3498363,3786420⟩,
  ⟨3498321,3786383⟩,
  ⟨3498280,3786345⟩,
  ⟨3498238,3786308⟩,
  ⟨3498196,3786270⟩,
  ⟨3498155,3786233⟩,
  ⟨3498113,3786195⟩,
  ⟨3498071,3786158⟩,
  ⟨3498029,3786120⟩,
  ⟨3497988,3786083⟩,
  ⟨3497946,3786045⟩,
  ⟨3497904,3786008⟩,
  ⟨3497863,3785970⟩,
  ⟨3497821,3785933⟩,
  ⟨3497779,3785895⟩,
  ⟨3497738,3785858⟩,
  ⟨3497696,3785820⟩,
  ⟨3497654,3785783⟩,
  ⟨3497612,3785745⟩,
  ⟨3497571,3785708⟩,
  ⟨3497529,3785670⟩,
  ⟨3497487,3785633⟩,
  ⟨3497446,3785595⟩,
  ⟨3497404,3785558⟩,
  ⟨3497362,3785520⟩,
  ⟨3497321,3785483⟩,
  ⟨3497279,3785445⟩,
  ⟨3497237,3785408⟩,
  ⟨3497196,3785370⟩,
  ⟨3497154,3785333⟩,
  ⟨3497112,3785295⟩,
  ⟨3497071,3785258⟩
]

theorem screenA387000Block13248_13280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13248 screenA387000Boundary13280 screenA387000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13248 screenA387000Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13280_13312 : List CellEndpoint := [
  ⟨3497029,3785221⟩,
  ⟨3496987,3785183⟩,
  ⟨3496946,3785146⟩,
  ⟨3496904,3785108⟩,
  ⟨3496862,3785071⟩,
  ⟨3496821,3785033⟩,
  ⟨3496779,3784996⟩,
  ⟨3496738,3784958⟩,
  ⟨3496696,3784921⟩,
  ⟨3496654,3784884⟩,
  ⟨3496613,3784846⟩,
  ⟨3496571,3784809⟩,
  ⟨3496529,3784771⟩,
  ⟨3496488,3784734⟩,
  ⟨3496446,3784697⟩,
  ⟨3496405,3784659⟩,
  ⟨3496363,3784622⟩,
  ⟨3496321,3784584⟩,
  ⟨3496280,3784547⟩,
  ⟨3496238,3784509⟩,
  ⟨3496197,3784472⟩,
  ⟨3496155,3784435⟩,
  ⟨3496113,3784397⟩,
  ⟨3496072,3784360⟩,
  ⟨3496030,3784322⟩,
  ⟨3495989,3784285⟩,
  ⟨3495947,3784248⟩,
  ⟨3495905,3784210⟩,
  ⟨3495864,3784173⟩,
  ⟨3495822,3784136⟩,
  ⟨3495781,3784098⟩,
  ⟨3495739,3784061⟩
]

theorem screenA387000Block13280_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13280 screenA387000Boundary13312 screenA387000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13280 screenA387000Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12800_12864 : List CellEndpoint := screenA387000Rows12800_12832++screenA387000Rows12832_12864
theorem screenA387000Block12800_12864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12800 screenA387000Boundary12864 screenA387000Rows12800_12864 :=
  screenA387000Block12800_12832.append screenA387000Block12832_12864

def screenA387000Rows12864_12928 : List CellEndpoint := screenA387000Rows12864_12896++screenA387000Rows12896_12928
theorem screenA387000Block12864_12928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12864 screenA387000Boundary12928 screenA387000Rows12864_12928 :=
  screenA387000Block12864_12896.append screenA387000Block12896_12928

def screenA387000Rows12800_12928 : List CellEndpoint := screenA387000Rows12800_12864++screenA387000Rows12864_12928
theorem screenA387000Block12800_12928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12800 screenA387000Boundary12928 screenA387000Rows12800_12928 :=
  screenA387000Block12800_12864.append screenA387000Block12864_12928

def screenA387000Rows12928_12992 : List CellEndpoint := screenA387000Rows12928_12960++screenA387000Rows12960_12992
theorem screenA387000Block12928_12992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12928 screenA387000Boundary12992 screenA387000Rows12928_12992 :=
  screenA387000Block12928_12960.append screenA387000Block12960_12992

def screenA387000Rows12992_13056 : List CellEndpoint := screenA387000Rows12992_13024++screenA387000Rows13024_13056
theorem screenA387000Block12992_13056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12992 screenA387000Boundary13056 screenA387000Rows12992_13056 :=
  screenA387000Block12992_13024.append screenA387000Block13024_13056

def screenA387000Rows12928_13056 : List CellEndpoint := screenA387000Rows12928_12992++screenA387000Rows12992_13056
theorem screenA387000Block12928_13056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12928 screenA387000Boundary13056 screenA387000Rows12928_13056 :=
  screenA387000Block12928_12992.append screenA387000Block12992_13056

def screenA387000Rows12800_13056 : List CellEndpoint := screenA387000Rows12800_12928++screenA387000Rows12928_13056
theorem screenA387000Block12800_13056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12800 screenA387000Boundary13056 screenA387000Rows12800_13056 :=
  screenA387000Block12800_12928.append screenA387000Block12928_13056

def screenA387000Rows13056_13120 : List CellEndpoint := screenA387000Rows13056_13088++screenA387000Rows13088_13120
theorem screenA387000Block13056_13120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13056 screenA387000Boundary13120 screenA387000Rows13056_13120 :=
  screenA387000Block13056_13088.append screenA387000Block13088_13120

def screenA387000Rows13120_13184 : List CellEndpoint := screenA387000Rows13120_13152++screenA387000Rows13152_13184
theorem screenA387000Block13120_13184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13120 screenA387000Boundary13184 screenA387000Rows13120_13184 :=
  screenA387000Block13120_13152.append screenA387000Block13152_13184

def screenA387000Rows13056_13184 : List CellEndpoint := screenA387000Rows13056_13120++screenA387000Rows13120_13184
theorem screenA387000Block13056_13184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13056 screenA387000Boundary13184 screenA387000Rows13056_13184 :=
  screenA387000Block13056_13120.append screenA387000Block13120_13184

def screenA387000Rows13184_13248 : List CellEndpoint := screenA387000Rows13184_13216++screenA387000Rows13216_13248
theorem screenA387000Block13184_13248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13184 screenA387000Boundary13248 screenA387000Rows13184_13248 :=
  screenA387000Block13184_13216.append screenA387000Block13216_13248

def screenA387000Rows13248_13312 : List CellEndpoint := screenA387000Rows13248_13280++screenA387000Rows13280_13312
theorem screenA387000Block13248_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13248 screenA387000Boundary13312 screenA387000Rows13248_13312 :=
  screenA387000Block13248_13280.append screenA387000Block13280_13312

def screenA387000Rows13184_13312 : List CellEndpoint := screenA387000Rows13184_13248++screenA387000Rows13248_13312
theorem screenA387000Block13184_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13184 screenA387000Boundary13312 screenA387000Rows13184_13312 :=
  screenA387000Block13184_13248.append screenA387000Block13248_13312

def screenA387000Rows13056_13312 : List CellEndpoint := screenA387000Rows13056_13184++screenA387000Rows13184_13312
theorem screenA387000Block13056_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13056 screenA387000Boundary13312 screenA387000Rows13056_13312 :=
  screenA387000Block13056_13184.append screenA387000Block13184_13312

def screenA387000Rows12800_13312 : List CellEndpoint := screenA387000Rows12800_13056++screenA387000Rows13056_13312
theorem screenA387000Block12800_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12800 screenA387000Boundary13312 screenA387000Rows12800_13312 :=
  screenA387000Block12800_13056.append screenA387000Block13056_13312

end V8.RealModel.ScreenGrid
