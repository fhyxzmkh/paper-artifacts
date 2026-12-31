import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows15872_15904 : List CellEndpoint := [
  ⟨3138328,3460225⟩,
  ⟨3138289,3460191⟩,
  ⟨3138250,3460157⟩,
  ⟨3138210,3460124⟩,
  ⟨3138171,3460090⟩,
  ⟨3138132,3460056⟩,
  ⟨3138092,3460022⟩,
  ⟨3138053,3459988⟩,
  ⟨3138014,3459954⟩,
  ⟨3137974,3459920⟩,
  ⟨3137935,3459886⟩,
  ⟨3137896,3459852⟩,
  ⟨3137857,3459818⟩,
  ⟨3137817,3459784⟩,
  ⟨3137778,3459750⟩,
  ⟨3137739,3459717⟩,
  ⟨3137699,3459683⟩,
  ⟨3137660,3459649⟩,
  ⟨3137621,3459615⟩,
  ⟨3137581,3459581⟩,
  ⟨3137542,3459547⟩,
  ⟨3137503,3459513⟩,
  ⟨3137464,3459479⟩,
  ⟨3137424,3459445⟩,
  ⟨3137385,3459412⟩,
  ⟨3137346,3459378⟩,
  ⟨3137306,3459344⟩,
  ⟨3137267,3459310⟩,
  ⟨3137228,3459276⟩,
  ⟨3137189,3459242⟩,
  ⟨3137149,3459208⟩,
  ⟨3137110,3459174⟩
]

theorem screenA165100Block15872_15904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15872 screenA165100Boundary15904 screenA165100Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15872 screenA165100Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15904_15936 : List CellEndpoint := [
  ⟨3137071,3459141⟩,
  ⟨3137032,3459107⟩,
  ⟨3136992,3459073⟩,
  ⟨3136953,3459039⟩,
  ⟨3136914,3459005⟩,
  ⟨3136874,3458971⟩,
  ⟨3136835,3458937⟩,
  ⟨3136796,3458903⟩,
  ⟨3136757,3458870⟩,
  ⟨3136717,3458836⟩,
  ⟨3136678,3458802⟩,
  ⟨3136639,3458768⟩,
  ⟨3136600,3458734⟩,
  ⟨3136560,3458700⟩,
  ⟨3136521,3458667⟩,
  ⟨3136482,3458633⟩,
  ⟨3136443,3458599⟩,
  ⟨3136404,3458565⟩,
  ⟨3136364,3458531⟩,
  ⟨3136325,3458497⟩,
  ⟨3136286,3458464⟩,
  ⟨3136247,3458430⟩,
  ⟨3136207,3458396⟩,
  ⟨3136168,3458362⟩,
  ⟨3136129,3458328⟩,
  ⟨3136090,3458294⟩,
  ⟨3136050,3458261⟩,
  ⟨3136011,3458227⟩,
  ⟨3135972,3458193⟩,
  ⟨3135933,3458159⟩,
  ⟨3135894,3458125⟩,
  ⟨3135854,3458091⟩
]

theorem screenA165100Block15904_15936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15904 screenA165100Boundary15936 screenA165100Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15904 screenA165100Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15936_15968 : List CellEndpoint := [
  ⟨3135815,3458058⟩,
  ⟨3135776,3458024⟩,
  ⟨3135737,3457990⟩,
  ⟨3135697,3457956⟩,
  ⟨3135658,3457922⟩,
  ⟨3135619,3457889⟩,
  ⟨3135580,3457855⟩,
  ⟨3135541,3457821⟩,
  ⟨3135501,3457787⟩,
  ⟨3135462,3457753⟩,
  ⟨3135423,3457720⟩,
  ⟨3135384,3457686⟩,
  ⟨3135345,3457652⟩,
  ⟨3135305,3457618⟩,
  ⟨3135266,3457584⟩,
  ⟨3135227,3457551⟩,
  ⟨3135188,3457517⟩,
  ⟨3135149,3457483⟩,
  ⟨3135110,3457449⟩,
  ⟨3135070,3457416⟩,
  ⟨3135031,3457382⟩,
  ⟨3134992,3457348⟩,
  ⟨3134953,3457314⟩,
  ⟨3134914,3457280⟩,
  ⟨3134874,3457247⟩,
  ⟨3134835,3457213⟩,
  ⟨3134796,3457179⟩,
  ⟨3134757,3457145⟩,
  ⟨3134718,3457112⟩,
  ⟨3134679,3457078⟩,
  ⟨3134639,3457044⟩,
  ⟨3134600,3457010⟩
]

theorem screenA165100Block15936_15968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15936 screenA165100Boundary15968 screenA165100Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15936 screenA165100Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15968_16000 : List CellEndpoint := [
  ⟨3134561,3456977⟩,
  ⟨3134522,3456943⟩,
  ⟨3134483,3456909⟩,
  ⟨3134444,3456875⟩,
  ⟨3134405,3456842⟩,
  ⟨3134365,3456808⟩,
  ⟨3134326,3456774⟩,
  ⟨3134287,3456740⟩,
  ⟨3134248,3456707⟩,
  ⟨3134209,3456673⟩,
  ⟨3134170,3456639⟩,
  ⟨3134131,3456605⟩,
  ⟨3134091,3456572⟩,
  ⟨3134052,3456538⟩,
  ⟨3134013,3456504⟩,
  ⟨3133974,3456471⟩,
  ⟨3133935,3456437⟩,
  ⟨3133896,3456403⟩,
  ⟨3133857,3456369⟩,
  ⟨3133818,3456336⟩,
  ⟨3133778,3456302⟩,
  ⟨3133739,3456268⟩,
  ⟨3133700,3456235⟩,
  ⟨3133661,3456201⟩,
  ⟨3133622,3456167⟩,
  ⟨3133583,3456133⟩,
  ⟨3133544,3456100⟩,
  ⟨3133505,3456066⟩,
  ⟨3133465,3456032⟩,
  ⟨3133426,3455999⟩,
  ⟨3133387,3455965⟩,
  ⟨3133348,3455931⟩
]

theorem screenA165100Block15968_16000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15968 screenA165100Boundary16000 screenA165100Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15968 screenA165100Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16000_16032 : List CellEndpoint := [
  ⟨3133309,3455897⟩,
  ⟨3133270,3455864⟩,
  ⟨3133231,3455830⟩,
  ⟨3133192,3455796⟩,
  ⟨3133153,3455763⟩,
  ⟨3133114,3455729⟩,
  ⟨3133075,3455695⟩,
  ⟨3133035,3455662⟩,
  ⟨3132996,3455628⟩,
  ⟨3132957,3455594⟩,
  ⟨3132918,3455561⟩,
  ⟨3132879,3455527⟩,
  ⟨3132840,3455493⟩,
  ⟨3132801,3455460⟩,
  ⟨3132762,3455426⟩,
  ⟨3132723,3455392⟩,
  ⟨3132684,3455359⟩,
  ⟨3132645,3455325⟩,
  ⟨3132606,3455291⟩,
  ⟨3132567,3455258⟩,
  ⟨3132527,3455224⟩,
  ⟨3132488,3455190⟩,
  ⟨3132449,3455157⟩,
  ⟨3132410,3455123⟩,
  ⟨3132371,3455089⟩,
  ⟨3132332,3455056⟩,
  ⟨3132293,3455022⟩,
  ⟨3132254,3454988⟩,
  ⟨3132215,3454955⟩,
  ⟨3132176,3454921⟩,
  ⟨3132137,3454887⟩,
  ⟨3132098,3454854⟩
]

theorem screenA165100Block16000_16032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16000 screenA165100Boundary16032 screenA165100Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16000 screenA165100Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16032_16064 : List CellEndpoint := [
  ⟨3132059,3454820⟩,
  ⟨3132020,3454787⟩,
  ⟨3131981,3454753⟩,
  ⟨3131942,3454719⟩,
  ⟨3131903,3454686⟩,
  ⟨3131864,3454652⟩,
  ⟨3131825,3454618⟩,
  ⟨3131786,3454585⟩,
  ⟨3131747,3454551⟩,
  ⟨3131708,3454518⟩,
  ⟨3131669,3454484⟩,
  ⟨3131630,3454450⟩,
  ⟨3131591,3454417⟩,
  ⟨3131552,3454383⟩,
  ⟨3131513,3454349⟩,
  ⟨3131474,3454316⟩,
  ⟨3131434,3454282⟩,
  ⟨3131395,3454249⟩,
  ⟨3131356,3454215⟩,
  ⟨3131317,3454181⟩,
  ⟨3131278,3454148⟩,
  ⟨3131239,3454114⟩,
  ⟨3131200,3454081⟩,
  ⟨3131161,3454047⟩,
  ⟨3131122,3454013⟩,
  ⟨3131083,3453980⟩,
  ⟨3131044,3453946⟩,
  ⟨3131005,3453913⟩,
  ⟨3130966,3453879⟩,
  ⟨3130927,3453845⟩,
  ⟨3130888,3453812⟩,
  ⟨3130849,3453778⟩
]

theorem screenA165100Block16032_16064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16032 screenA165100Boundary16064 screenA165100Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16032 screenA165100Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16064_16096 : List CellEndpoint := [
  ⟨3130810,3453745⟩,
  ⟨3130771,3453711⟩,
  ⟨3130732,3453678⟩,
  ⟨3130693,3453644⟩,
  ⟨3130655,3453610⟩,
  ⟨3130616,3453577⟩,
  ⟨3130577,3453543⟩,
  ⟨3130538,3453510⟩,
  ⟨3130499,3453476⟩,
  ⟨3130460,3453443⟩,
  ⟨3130421,3453409⟩,
  ⟨3130382,3453375⟩,
  ⟨3130343,3453342⟩,
  ⟨3130304,3453308⟩,
  ⟨3130265,3453275⟩,
  ⟨3130226,3453241⟩,
  ⟨3130187,3453208⟩,
  ⟨3130148,3453174⟩,
  ⟨3130109,3453141⟩,
  ⟨3130070,3453107⟩,
  ⟨3130031,3453074⟩,
  ⟨3129992,3453040⟩,
  ⟨3129953,3453006⟩,
  ⟨3129914,3452973⟩,
  ⟨3129875,3452939⟩,
  ⟨3129836,3452906⟩,
  ⟨3129797,3452872⟩,
  ⟨3129758,3452839⟩,
  ⟨3129719,3452805⟩,
  ⟨3129680,3452772⟩,
  ⟨3129641,3452738⟩,
  ⟨3129603,3452705⟩
]

theorem screenA165100Block16064_16096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16064 screenA165100Boundary16096 screenA165100Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16064 screenA165100Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16096_16128 : List CellEndpoint := [
  ⟨3129564,3452671⟩,
  ⟨3129525,3452638⟩,
  ⟨3129486,3452604⟩,
  ⟨3129447,3452571⟩,
  ⟨3129408,3452537⟩,
  ⟨3129369,3452504⟩,
  ⟨3129330,3452470⟩,
  ⟨3129291,3452437⟩,
  ⟨3129252,3452403⟩,
  ⟨3129213,3452370⟩,
  ⟨3129174,3452336⟩,
  ⟨3129135,3452303⟩,
  ⟨3129096,3452269⟩,
  ⟨3129058,3452236⟩,
  ⟨3129019,3452202⟩,
  ⟨3128980,3452169⟩,
  ⟨3128941,3452135⟩,
  ⟨3128902,3452102⟩,
  ⟨3128863,3452068⟩,
  ⟨3128824,3452035⟩,
  ⟨3128785,3452001⟩,
  ⟨3128746,3451968⟩,
  ⟨3128707,3451934⟩,
  ⟨3128669,3451901⟩,
  ⟨3128630,3451867⟩,
  ⟨3128591,3451834⟩,
  ⟨3128552,3451800⟩,
  ⟨3128513,3451767⟩,
  ⟨3128474,3451733⟩,
  ⟨3128435,3451700⟩,
  ⟨3128396,3451666⟩,
  ⟨3128357,3451633⟩
]

theorem screenA165100Block16096_16128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16096 screenA165100Boundary16128 screenA165100Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16096 screenA165100Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16128_16160 : List CellEndpoint := [
  ⟨3128319,3451599⟩,
  ⟨3128280,3451566⟩,
  ⟨3128241,3451532⟩,
  ⟨3128202,3451499⟩,
  ⟨3128163,3451466⟩,
  ⟨3128124,3451432⟩,
  ⟨3128085,3451399⟩,
  ⟨3128046,3451365⟩,
  ⟨3128008,3451332⟩,
  ⟨3127969,3451298⟩,
  ⟨3127930,3451265⟩,
  ⟨3127891,3451231⟩,
  ⟨3127852,3451198⟩,
  ⟨3127813,3451165⟩,
  ⟨3127774,3451131⟩,
  ⟨3127736,3451098⟩,
  ⟨3127697,3451064⟩,
  ⟨3127658,3451031⟩,
  ⟨3127619,3450997⟩,
  ⟨3127580,3450964⟩,
  ⟨3127541,3450931⟩,
  ⟨3127503,3450897⟩,
  ⟨3127464,3450864⟩,
  ⟨3127425,3450830⟩,
  ⟨3127386,3450797⟩,
  ⟨3127347,3450763⟩,
  ⟨3127308,3450730⟩,
  ⟨3127270,3450697⟩,
  ⟨3127231,3450663⟩,
  ⟨3127192,3450630⟩,
  ⟨3127153,3450596⟩,
  ⟨3127114,3450563⟩
]

theorem screenA165100Block16128_16160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16128 screenA165100Boundary16160 screenA165100Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16128 screenA165100Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16160_16192 : List CellEndpoint := [
  ⟨3127075,3450530⟩,
  ⟨3127037,3450496⟩,
  ⟨3126998,3450463⟩,
  ⟨3126959,3450429⟩,
  ⟨3126920,3450396⟩,
  ⟨3126881,3450362⟩,
  ⟨3126843,3450329⟩,
  ⟨3126804,3450296⟩,
  ⟨3126765,3450262⟩,
  ⟨3126726,3450229⟩,
  ⟨3126687,3450196⟩,
  ⟨3126648,3450162⟩,
  ⟨3126610,3450129⟩,
  ⟨3126571,3450095⟩,
  ⟨3126532,3450062⟩,
  ⟨3126493,3450029⟩,
  ⟨3126455,3449995⟩,
  ⟨3126416,3449962⟩,
  ⟨3126377,3449928⟩,
  ⟨3126338,3449895⟩,
  ⟨3126299,3449862⟩,
  ⟨3126261,3449828⟩,
  ⟨3126222,3449795⟩,
  ⟨3126183,3449762⟩,
  ⟨3126144,3449728⟩,
  ⟨3126105,3449695⟩,
  ⟨3126067,3449662⟩,
  ⟨3126028,3449628⟩,
  ⟨3125989,3449595⟩,
  ⟨3125950,3449561⟩,
  ⟨3125912,3449528⟩,
  ⟨3125873,3449495⟩
]

theorem screenA165100Block16160_16192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16160 screenA165100Boundary16192 screenA165100Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16160 screenA165100Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16192_16224 : List CellEndpoint := [
  ⟨3125834,3449461⟩,
  ⟨3125795,3449428⟩,
  ⟨3125757,3449395⟩,
  ⟨3125718,3449361⟩,
  ⟨3125679,3449328⟩,
  ⟨3125640,3449295⟩,
  ⟨3125601,3449261⟩,
  ⟨3125563,3449228⟩,
  ⟨3125524,3449195⟩,
  ⟨3125485,3449161⟩,
  ⟨3125446,3449128⟩,
  ⟨3125408,3449095⟩,
  ⟨3125369,3449061⟩,
  ⟨3125330,3449028⟩,
  ⟨3125291,3448995⟩,
  ⟨3125253,3448961⟩,
  ⟨3125214,3448928⟩,
  ⟨3125175,3448895⟩,
  ⟨3125137,3448861⟩,
  ⟨3125098,3448828⟩,
  ⟨3125059,3448795⟩,
  ⟨3125020,3448761⟩,
  ⟨3124982,3448728⟩,
  ⟨3124943,3448695⟩,
  ⟨3124904,3448662⟩,
  ⟨3124865,3448628⟩,
  ⟨3124827,3448595⟩,
  ⟨3124788,3448562⟩,
  ⟨3124749,3448528⟩,
  ⟨3124711,3448495⟩,
  ⟨3124672,3448462⟩,
  ⟨3124633,3448428⟩
]

theorem screenA165100Block16192_16224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16192 screenA165100Boundary16224 screenA165100Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16192 screenA165100Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16224_16256 : List CellEndpoint := [
  ⟨3124594,3448395⟩,
  ⟨3124556,3448362⟩,
  ⟨3124517,3448329⟩,
  ⟨3124478,3448295⟩,
  ⟨3124440,3448262⟩,
  ⟨3124401,3448229⟩,
  ⟨3124362,3448195⟩,
  ⟨3124323,3448162⟩,
  ⟨3124285,3448129⟩,
  ⟨3124246,3448096⟩,
  ⟨3124207,3448062⟩,
  ⟨3124169,3448029⟩,
  ⟨3124130,3447996⟩,
  ⟨3124091,3447962⟩,
  ⟨3124053,3447929⟩,
  ⟨3124014,3447896⟩,
  ⟨3123975,3447863⟩,
  ⟨3123936,3447829⟩,
  ⟨3123898,3447796⟩,
  ⟨3123859,3447763⟩,
  ⟨3123820,3447730⟩,
  ⟨3123782,3447696⟩,
  ⟨3123743,3447663⟩,
  ⟨3123704,3447630⟩,
  ⟨3123666,3447597⟩,
  ⟨3123627,3447563⟩,
  ⟨3123588,3447530⟩,
  ⟨3123550,3447497⟩,
  ⟨3123511,3447464⟩,
  ⟨3123472,3447430⟩,
  ⟨3123434,3447397⟩,
  ⟨3123395,3447364⟩
]

theorem screenA165100Block16224_16256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16224 screenA165100Boundary16256 screenA165100Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16224 screenA165100Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16256_16288 : List CellEndpoint := [
  ⟨3123356,3447331⟩,
  ⟨3123318,3447297⟩,
  ⟨3123279,3447264⟩,
  ⟨3123240,3447231⟩,
  ⟨3123202,3447198⟩,
  ⟨3123163,3447165⟩,
  ⟨3123124,3447131⟩,
  ⟨3123086,3447098⟩,
  ⟨3123047,3447065⟩,
  ⟨3123008,3447032⟩,
  ⟨3122970,3446998⟩,
  ⟨3122931,3446965⟩,
  ⟨3122893,3446932⟩,
  ⟨3122854,3446899⟩,
  ⟨3122815,3446866⟩,
  ⟨3122777,3446832⟩,
  ⟨3122738,3446799⟩,
  ⟨3122699,3446766⟩,
  ⟨3122661,3446733⟩,
  ⟨3122622,3446700⟩,
  ⟨3122583,3446666⟩,
  ⟨3122545,3446633⟩,
  ⟨3122506,3446600⟩,
  ⟨3122468,3446567⟩,
  ⟨3122429,3446534⟩,
  ⟨3122390,3446500⟩,
  ⟨3122352,3446467⟩,
  ⟨3122313,3446434⟩,
  ⟨3122275,3446401⟩,
  ⟨3122236,3446368⟩,
  ⟨3122197,3446334⟩,
  ⟨3122159,3446301⟩
]

theorem screenA165100Block16256_16288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16256 screenA165100Boundary16288 screenA165100Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16256 screenA165100Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16288_16320 : List CellEndpoint := [
  ⟨3122120,3446268⟩,
  ⟨3122081,3446235⟩,
  ⟨3122043,3446202⟩,
  ⟨3122004,3446169⟩,
  ⟨3121966,3446135⟩,
  ⟨3121927,3446102⟩,
  ⟨3121888,3446069⟩,
  ⟨3121850,3446036⟩,
  ⟨3121811,3446003⟩,
  ⟨3121773,3445969⟩,
  ⟨3121734,3445936⟩,
  ⟨3121696,3445903⟩,
  ⟨3121657,3445870⟩,
  ⟨3121618,3445837⟩,
  ⟨3121580,3445804⟩,
  ⟨3121541,3445771⟩,
  ⟨3121503,3445737⟩,
  ⟨3121464,3445704⟩,
  ⟨3121425,3445671⟩,
  ⟨3121387,3445638⟩,
  ⟨3121348,3445605⟩,
  ⟨3121310,3445572⟩,
  ⟨3121271,3445539⟩,
  ⟨3121233,3445505⟩,
  ⟨3121194,3445472⟩,
  ⟨3121155,3445439⟩,
  ⟨3121117,3445406⟩,
  ⟨3121078,3445373⟩,
  ⟨3121040,3445340⟩,
  ⟨3121001,3445307⟩,
  ⟨3120963,3445273⟩,
  ⟨3120924,3445240⟩
]

theorem screenA165100Block16288_16320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16288 screenA165100Boundary16320 screenA165100Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16288 screenA165100Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16320_16352 : List CellEndpoint := [
  ⟨3120886,3445207⟩,
  ⟨3120847,3445174⟩,
  ⟨3120808,3445141⟩,
  ⟨3120770,3445108⟩,
  ⟨3120731,3445075⟩,
  ⟨3120693,3445042⟩,
  ⟨3120654,3445008⟩,
  ⟨3120616,3444975⟩,
  ⟨3120577,3444942⟩,
  ⟨3120539,3444909⟩,
  ⟨3120500,3444876⟩,
  ⟨3120462,3444843⟩,
  ⟨3120423,3444810⟩,
  ⟨3120385,3444777⟩,
  ⟨3120346,3444744⟩,
  ⟨3120308,3444711⟩,
  ⟨3120269,3444677⟩,
  ⟨3120230,3444644⟩,
  ⟨3120192,3444611⟩,
  ⟨3120153,3444578⟩,
  ⟨3120115,3444545⟩,
  ⟨3120076,3444512⟩,
  ⟨3120038,3444479⟩,
  ⟨3119999,3444446⟩,
  ⟨3119961,3444413⟩,
  ⟨3119922,3444380⟩,
  ⟨3119884,3444347⟩,
  ⟨3119845,3444313⟩,
  ⟨3119807,3444280⟩,
  ⟨3119768,3444247⟩,
  ⟨3119730,3444214⟩,
  ⟨3119691,3444181⟩
]

theorem screenA165100Block16320_16352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16320 screenA165100Boundary16352 screenA165100Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16320 screenA165100Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows16352_16384 : List CellEndpoint := [
  ⟨3119653,3444148⟩,
  ⟨3119614,3444115⟩,
  ⟨3119576,3444082⟩,
  ⟨3119537,3444049⟩,
  ⟨3119499,3444016⟩,
  ⟨3119460,3443983⟩,
  ⟨3119422,3443950⟩,
  ⟨3119383,3443917⟩,
  ⟨3119345,3443884⟩,
  ⟨3119306,3443851⟩,
  ⟨3119268,3443818⟩,
  ⟨3119229,3443784⟩,
  ⟨3119191,3443751⟩,
  ⟨3119153,3443718⟩,
  ⟨3119114,3443685⟩,
  ⟨3119076,3443652⟩,
  ⟨3119037,3443619⟩,
  ⟨3118999,3443586⟩,
  ⟨3118960,3443553⟩,
  ⟨3118922,3443520⟩,
  ⟨3118883,3443487⟩,
  ⟨3118845,3443454⟩,
  ⟨3118806,3443421⟩,
  ⟨3118768,3443388⟩,
  ⟨3118729,3443355⟩,
  ⟨3118691,3443322⟩,
  ⟨3118652,3443289⟩,
  ⟨3118614,3443256⟩,
  ⟨3118576,3443223⟩,
  ⟨3118537,3443190⟩,
  ⟨3118499,3443157⟩,
  ⟨3118460,3443124⟩
]

theorem screenA165100Block16352_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16352 screenA165100Boundary16384 screenA165100Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 16352 screenA165100Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15872_15936 : List CellEndpoint := screenA165100Rows15872_15904++screenA165100Rows15904_15936
theorem screenA165100Block15872_15936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15872 screenA165100Boundary15936 screenA165100Rows15872_15936 :=
  screenA165100Block15872_15904.append screenA165100Block15904_15936

def screenA165100Rows15936_16000 : List CellEndpoint := screenA165100Rows15936_15968++screenA165100Rows15968_16000
theorem screenA165100Block15936_16000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15936 screenA165100Boundary16000 screenA165100Rows15936_16000 :=
  screenA165100Block15936_15968.append screenA165100Block15968_16000

def screenA165100Rows15872_16000 : List CellEndpoint := screenA165100Rows15872_15936++screenA165100Rows15936_16000
theorem screenA165100Block15872_16000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15872 screenA165100Boundary16000 screenA165100Rows15872_16000 :=
  screenA165100Block15872_15936.append screenA165100Block15936_16000

def screenA165100Rows16000_16064 : List CellEndpoint := screenA165100Rows16000_16032++screenA165100Rows16032_16064
theorem screenA165100Block16000_16064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16000 screenA165100Boundary16064 screenA165100Rows16000_16064 :=
  screenA165100Block16000_16032.append screenA165100Block16032_16064

def screenA165100Rows16064_16128 : List CellEndpoint := screenA165100Rows16064_16096++screenA165100Rows16096_16128
theorem screenA165100Block16064_16128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16064 screenA165100Boundary16128 screenA165100Rows16064_16128 :=
  screenA165100Block16064_16096.append screenA165100Block16096_16128

def screenA165100Rows16000_16128 : List CellEndpoint := screenA165100Rows16000_16064++screenA165100Rows16064_16128
theorem screenA165100Block16000_16128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16000 screenA165100Boundary16128 screenA165100Rows16000_16128 :=
  screenA165100Block16000_16064.append screenA165100Block16064_16128

def screenA165100Rows15872_16128 : List CellEndpoint := screenA165100Rows15872_16000++screenA165100Rows16000_16128
theorem screenA165100Block15872_16128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15872 screenA165100Boundary16128 screenA165100Rows15872_16128 :=
  screenA165100Block15872_16000.append screenA165100Block16000_16128

def screenA165100Rows16128_16192 : List CellEndpoint := screenA165100Rows16128_16160++screenA165100Rows16160_16192
theorem screenA165100Block16128_16192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16128 screenA165100Boundary16192 screenA165100Rows16128_16192 :=
  screenA165100Block16128_16160.append screenA165100Block16160_16192

def screenA165100Rows16192_16256 : List CellEndpoint := screenA165100Rows16192_16224++screenA165100Rows16224_16256
theorem screenA165100Block16192_16256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16192 screenA165100Boundary16256 screenA165100Rows16192_16256 :=
  screenA165100Block16192_16224.append screenA165100Block16224_16256

def screenA165100Rows16128_16256 : List CellEndpoint := screenA165100Rows16128_16192++screenA165100Rows16192_16256
theorem screenA165100Block16128_16256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16128 screenA165100Boundary16256 screenA165100Rows16128_16256 :=
  screenA165100Block16128_16192.append screenA165100Block16192_16256

def screenA165100Rows16256_16320 : List CellEndpoint := screenA165100Rows16256_16288++screenA165100Rows16288_16320
theorem screenA165100Block16256_16320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16256 screenA165100Boundary16320 screenA165100Rows16256_16320 :=
  screenA165100Block16256_16288.append screenA165100Block16288_16320

def screenA165100Rows16320_16384 : List CellEndpoint := screenA165100Rows16320_16352++screenA165100Rows16352_16384
theorem screenA165100Block16320_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16320 screenA165100Boundary16384 screenA165100Rows16320_16384 :=
  screenA165100Block16320_16352.append screenA165100Block16352_16384

def screenA165100Rows16256_16384 : List CellEndpoint := screenA165100Rows16256_16320++screenA165100Rows16320_16384
theorem screenA165100Block16256_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16256 screenA165100Boundary16384 screenA165100Rows16256_16384 :=
  screenA165100Block16256_16320.append screenA165100Block16320_16384

def screenA165100Rows16128_16384 : List CellEndpoint := screenA165100Rows16128_16256++screenA165100Rows16256_16384
theorem screenA165100Block16128_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary16128 screenA165100Boundary16384 screenA165100Rows16128_16384 :=
  screenA165100Block16128_16256.append screenA165100Block16256_16384

def screenA165100Rows15872_16384 : List CellEndpoint := screenA165100Rows15872_16128++screenA165100Rows16128_16384
theorem screenA165100Block15872_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15872 screenA165100Boundary16384 screenA165100Rows15872_16384 :=
  screenA165100Block15872_16128.append screenA165100Block16128_16384

end V8.RealModel.ScreenGrid
