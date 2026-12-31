import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows12800_12832 : List CellEndpoint := [
  ⟨3323652,3624901⟩,
  ⟨3323607,3624860⟩,
  ⟨3323562,3624820⟩,
  ⟨3323516,3624779⟩,
  ⟨3323471,3624739⟩,
  ⟨3323426,3624699⟩,
  ⟨3323380,3624658⟩,
  ⟨3323335,3624618⟩,
  ⟨3323289,3624578⟩,
  ⟨3323244,3624537⟩,
  ⟨3323199,3624497⟩,
  ⟨3323153,3624457⟩,
  ⟨3323108,3624416⟩,
  ⟨3323063,3624376⟩,
  ⟨3323018,3624335⟩,
  ⟨3322972,3624295⟩,
  ⟨3322927,3624255⟩,
  ⟨3322882,3624214⟩,
  ⟨3322836,3624174⟩,
  ⟨3322791,3624134⟩,
  ⟨3322746,3624093⟩,
  ⟨3322700,3624053⟩,
  ⟨3322655,3624013⟩,
  ⟨3322610,3623973⟩,
  ⟨3322564,3623932⟩,
  ⟨3322519,3623892⟩,
  ⟨3322474,3623852⟩,
  ⟨3322429,3623811⟩,
  ⟨3322383,3623771⟩,
  ⟨3322338,3623731⟩,
  ⟨3322293,3623690⟩,
  ⟨3322247,3623650⟩
]

theorem screenA198400Block12800_12832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12800 screenA198400Boundary12832 screenA198400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12800 screenA198400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12832_12864 : List CellEndpoint := [
  ⟨3322202,3623610⟩,
  ⟨3322157,3623569⟩,
  ⟨3322112,3623529⟩,
  ⟨3322066,3623489⟩,
  ⟨3322021,3623449⟩,
  ⟨3321976,3623408⟩,
  ⟨3321931,3623368⟩,
  ⟨3321885,3623328⟩,
  ⟨3321840,3623288⟩,
  ⟨3321795,3623247⟩,
  ⟨3321750,3623207⟩,
  ⟨3321704,3623167⟩,
  ⟨3321659,3623126⟩,
  ⟨3321614,3623086⟩,
  ⟨3321569,3623046⟩,
  ⟨3321523,3623006⟩,
  ⟨3321478,3622965⟩,
  ⟨3321433,3622925⟩,
  ⟨3321388,3622885⟩,
  ⟨3321342,3622845⟩,
  ⟨3321297,3622804⟩,
  ⟨3321252,3622764⟩,
  ⟨3321207,3622724⟩,
  ⟨3321162,3622684⟩,
  ⟨3321116,3622644⟩,
  ⟨3321071,3622603⟩,
  ⟨3321026,3622563⟩,
  ⟨3320981,3622523⟩,
  ⟨3320935,3622483⟩,
  ⟨3320890,3622442⟩,
  ⟨3320845,3622402⟩,
  ⟨3320800,3622362⟩
]

theorem screenA198400Block12832_12864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12832 screenA198400Boundary12864 screenA198400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12832 screenA198400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12864_12896 : List CellEndpoint := [
  ⟨3320755,3622322⟩,
  ⟨3320709,3622282⟩,
  ⟨3320664,3622241⟩,
  ⟨3320619,3622201⟩,
  ⟨3320574,3622161⟩,
  ⟨3320529,3622121⟩,
  ⟨3320484,3622081⟩,
  ⟨3320438,3622040⟩,
  ⟨3320393,3622000⟩,
  ⟨3320348,3621960⟩,
  ⟨3320303,3621920⟩,
  ⟨3320258,3621880⟩,
  ⟨3320213,3621840⟩,
  ⟨3320167,3621799⟩,
  ⟨3320122,3621759⟩,
  ⟨3320077,3621719⟩,
  ⟨3320032,3621679⟩,
  ⟨3319987,3621639⟩,
  ⟨3319942,3621599⟩,
  ⟨3319897,3621558⟩,
  ⟨3319851,3621518⟩,
  ⟨3319806,3621478⟩,
  ⟨3319761,3621438⟩,
  ⟨3319716,3621398⟩,
  ⟨3319671,3621358⟩,
  ⟨3319626,3621317⟩,
  ⟨3319581,3621277⟩,
  ⟨3319535,3621237⟩,
  ⟨3319490,3621197⟩,
  ⟨3319445,3621157⟩,
  ⟨3319400,3621117⟩,
  ⟨3319355,3621077⟩
]

theorem screenA198400Block12864_12896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12864 screenA198400Boundary12896 screenA198400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12864 screenA198400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12896_12928 : List CellEndpoint := [
  ⟨3319310,3621037⟩,
  ⟨3319265,3620996⟩,
  ⟨3319220,3620956⟩,
  ⟨3319175,3620916⟩,
  ⟨3319130,3620876⟩,
  ⟨3319084,3620836⟩,
  ⟨3319039,3620796⟩,
  ⟨3318994,3620756⟩,
  ⟨3318949,3620716⟩,
  ⟨3318904,3620676⟩,
  ⟨3318859,3620636⟩,
  ⟨3318814,3620595⟩,
  ⟨3318769,3620555⟩,
  ⟨3318724,3620515⟩,
  ⟨3318679,3620475⟩,
  ⟨3318634,3620435⟩,
  ⟨3318589,3620395⟩,
  ⟨3318544,3620355⟩,
  ⟨3318498,3620315⟩,
  ⟨3318453,3620275⟩,
  ⟨3318408,3620235⟩,
  ⟨3318363,3620195⟩,
  ⟨3318318,3620155⟩,
  ⟨3318273,3620115⟩,
  ⟨3318228,3620075⟩,
  ⟨3318183,3620034⟩,
  ⟨3318138,3619994⟩,
  ⟨3318093,3619954⟩,
  ⟨3318048,3619914⟩,
  ⟨3318003,3619874⟩,
  ⟨3317958,3619834⟩,
  ⟨3317913,3619794⟩
]

theorem screenA198400Block12896_12928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12896 screenA198400Boundary12928 screenA198400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12896 screenA198400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12928_12960 : List CellEndpoint := [
  ⟨3317868,3619754⟩,
  ⟨3317823,3619714⟩,
  ⟨3317778,3619674⟩,
  ⟨3317733,3619634⟩,
  ⟨3317688,3619594⟩,
  ⟨3317643,3619554⟩,
  ⟨3317598,3619514⟩,
  ⟨3317553,3619474⟩,
  ⟨3317508,3619434⟩,
  ⟨3317463,3619394⟩,
  ⟨3317418,3619354⟩,
  ⟨3317373,3619314⟩,
  ⟨3317328,3619274⟩,
  ⟨3317283,3619234⟩,
  ⟨3317238,3619194⟩,
  ⟨3317193,3619154⟩,
  ⟨3317148,3619114⟩,
  ⟨3317103,3619074⟩,
  ⟨3317058,3619034⟩,
  ⟨3317013,3618994⟩,
  ⟨3316968,3618954⟩,
  ⟨3316923,3618914⟩,
  ⟨3316878,3618874⟩,
  ⟨3316833,3618834⟩,
  ⟨3316788,3618794⟩,
  ⟨3316743,3618754⟩,
  ⟨3316698,3618714⟩,
  ⟨3316653,3618674⟩,
  ⟨3316608,3618634⟩,
  ⟨3316564,3618594⟩,
  ⟨3316519,3618554⟩,
  ⟨3316474,3618514⟩
]

theorem screenA198400Block12928_12960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12928 screenA198400Boundary12960 screenA198400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12928 screenA198400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12960_12992 : List CellEndpoint := [
  ⟨3316429,3618475⟩,
  ⟨3316384,3618435⟩,
  ⟨3316339,3618395⟩,
  ⟨3316294,3618355⟩,
  ⟨3316249,3618315⟩,
  ⟨3316204,3618275⟩,
  ⟨3316159,3618235⟩,
  ⟨3316114,3618195⟩,
  ⟨3316069,3618155⟩,
  ⟨3316024,3618115⟩,
  ⟨3315979,3618075⟩,
  ⟨3315935,3618035⟩,
  ⟨3315890,3617995⟩,
  ⟨3315845,3617955⟩,
  ⟨3315800,3617916⟩,
  ⟨3315755,3617876⟩,
  ⟨3315710,3617836⟩,
  ⟨3315665,3617796⟩,
  ⟨3315620,3617756⟩,
  ⟨3315575,3617716⟩,
  ⟨3315530,3617676⟩,
  ⟨3315486,3617636⟩,
  ⟨3315441,3617596⟩,
  ⟨3315396,3617557⟩,
  ⟨3315351,3617517⟩,
  ⟨3315306,3617477⟩,
  ⟨3315261,3617437⟩,
  ⟨3315216,3617397⟩,
  ⟨3315171,3617357⟩,
  ⟨3315127,3617317⟩,
  ⟨3315082,3617277⟩,
  ⟨3315037,3617238⟩
]

theorem screenA198400Block12960_12992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12960 screenA198400Boundary12992 screenA198400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12960 screenA198400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12992_13024 : List CellEndpoint := [
  ⟨3314992,3617198⟩,
  ⟨3314947,3617158⟩,
  ⟨3314902,3617118⟩,
  ⟨3314857,3617078⟩,
  ⟨3314813,3617038⟩,
  ⟨3314768,3616998⟩,
  ⟨3314723,3616959⟩,
  ⟨3314678,3616919⟩,
  ⟨3314633,3616879⟩,
  ⟨3314588,3616839⟩,
  ⟨3314544,3616799⟩,
  ⟨3314499,3616759⟩,
  ⟨3314454,3616720⟩,
  ⟨3314409,3616680⟩,
  ⟨3314364,3616640⟩,
  ⟨3314319,3616600⟩,
  ⟨3314275,3616560⟩,
  ⟨3314230,3616520⟩,
  ⟨3314185,3616481⟩,
  ⟨3314140,3616441⟩,
  ⟨3314095,3616401⟩,
  ⟨3314051,3616361⟩,
  ⟨3314006,3616321⟩,
  ⟨3313961,3616282⟩,
  ⟨3313916,3616242⟩,
  ⟨3313871,3616202⟩,
  ⟨3313827,3616162⟩,
  ⟨3313782,3616122⟩,
  ⟨3313737,3616083⟩,
  ⟨3313692,3616043⟩,
  ⟨3313647,3616003⟩,
  ⟨3313603,3615963⟩
]

theorem screenA198400Block12992_13024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12992 screenA198400Boundary13024 screenA198400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12992 screenA198400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13024_13056 : List CellEndpoint := [
  ⟨3313558,3615924⟩,
  ⟨3313513,3615884⟩,
  ⟨3313468,3615844⟩,
  ⟨3313424,3615804⟩,
  ⟨3313379,3615764⟩,
  ⟨3313334,3615725⟩,
  ⟨3313289,3615685⟩,
  ⟨3313245,3615645⟩,
  ⟨3313200,3615605⟩,
  ⟨3313155,3615566⟩,
  ⟨3313110,3615526⟩,
  ⟨3313066,3615486⟩,
  ⟨3313021,3615446⟩,
  ⟨3312976,3615407⟩,
  ⟨3312931,3615367⟩,
  ⟨3312887,3615327⟩,
  ⟨3312842,3615287⟩,
  ⟨3312797,3615248⟩,
  ⟨3312753,3615208⟩,
  ⟨3312708,3615168⟩,
  ⟨3312663,3615129⟩,
  ⟨3312618,3615089⟩,
  ⟨3312574,3615049⟩,
  ⟨3312529,3615009⟩,
  ⟨3312484,3614970⟩,
  ⟨3312440,3614930⟩,
  ⟨3312395,3614890⟩,
  ⟨3312350,3614851⟩,
  ⟨3312305,3614811⟩,
  ⟨3312261,3614771⟩,
  ⟨3312216,3614731⟩,
  ⟨3312171,3614692⟩
]

theorem screenA198400Block13024_13056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13024 screenA198400Boundary13056 screenA198400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13024 screenA198400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13056_13088 : List CellEndpoint := [
  ⟨3312127,3614652⟩,
  ⟨3312082,3614612⟩,
  ⟨3312037,3614573⟩,
  ⟨3311993,3614533⟩,
  ⟨3311948,3614493⟩,
  ⟨3311903,3614454⟩,
  ⟨3311859,3614414⟩,
  ⟨3311814,3614374⟩,
  ⟨3311769,3614335⟩,
  ⟨3311725,3614295⟩,
  ⟨3311680,3614255⟩,
  ⟨3311635,3614216⟩,
  ⟨3311591,3614176⟩,
  ⟨3311546,3614136⟩,
  ⟨3311501,3614097⟩,
  ⟨3311457,3614057⟩,
  ⟨3311412,3614017⟩,
  ⟨3311367,3613978⟩,
  ⟨3311323,3613938⟩,
  ⟨3311278,3613898⟩,
  ⟨3311233,3613859⟩,
  ⟨3311189,3613819⟩,
  ⟨3311144,3613780⟩,
  ⟨3311100,3613740⟩,
  ⟨3311055,3613700⟩,
  ⟨3311010,3613661⟩,
  ⟨3310966,3613621⟩,
  ⟨3310921,3613581⟩,
  ⟨3310876,3613542⟩,
  ⟨3310832,3613502⟩,
  ⟨3310787,3613463⟩,
  ⟨3310743,3613423⟩
]

theorem screenA198400Block13056_13088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13056 screenA198400Boundary13088 screenA198400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13056 screenA198400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13088_13120 : List CellEndpoint := [
  ⟨3310698,3613383⟩,
  ⟨3310653,3613344⟩,
  ⟨3310609,3613304⟩,
  ⟨3310564,3613265⟩,
  ⟨3310520,3613225⟩,
  ⟨3310475,3613185⟩,
  ⟨3310430,3613146⟩,
  ⟨3310386,3613106⟩,
  ⟨3310341,3613067⟩,
  ⟨3310297,3613027⟩,
  ⟨3310252,3612988⟩,
  ⟨3310208,3612948⟩,
  ⟨3310163,3612908⟩,
  ⟨3310118,3612869⟩,
  ⟨3310074,3612829⟩,
  ⟨3310029,3612790⟩,
  ⟨3309985,3612750⟩,
  ⟨3309940,3612711⟩,
  ⟨3309896,3612671⟩,
  ⟨3309851,3612631⟩,
  ⟨3309806,3612592⟩,
  ⟨3309762,3612552⟩,
  ⟨3309717,3612513⟩,
  ⟨3309673,3612473⟩,
  ⟨3309628,3612434⟩,
  ⟨3309584,3612394⟩,
  ⟨3309539,3612355⟩,
  ⟨3309495,3612315⟩,
  ⟨3309450,3612276⟩,
  ⟨3309406,3612236⟩,
  ⟨3309361,3612196⟩,
  ⟨3309317,3612157⟩
]

theorem screenA198400Block13088_13120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13088 screenA198400Boundary13120 screenA198400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13088 screenA198400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13120_13152 : List CellEndpoint := [
  ⟨3309272,3612117⟩,
  ⟨3309228,3612078⟩,
  ⟨3309183,3612038⟩,
  ⟨3309138,3611999⟩,
  ⟨3309094,3611959⟩,
  ⟨3309049,3611920⟩,
  ⟨3309005,3611880⟩,
  ⟨3308960,3611841⟩,
  ⟨3308916,3611801⟩,
  ⟨3308871,3611762⟩,
  ⟨3308827,3611722⟩,
  ⟨3308782,3611683⟩,
  ⟨3308738,3611643⟩,
  ⟨3308693,3611604⟩,
  ⟨3308649,3611564⟩,
  ⟨3308604,3611525⟩,
  ⟨3308560,3611485⟩,
  ⟨3308515,3611446⟩,
  ⟨3308471,3611406⟩,
  ⟨3308427,3611367⟩,
  ⟨3308382,3611328⟩,
  ⟨3308338,3611288⟩,
  ⟨3308293,3611249⟩,
  ⟨3308249,3611209⟩,
  ⟨3308204,3611170⟩,
  ⟨3308160,3611130⟩,
  ⟨3308115,3611091⟩,
  ⟨3308071,3611051⟩,
  ⟨3308026,3611012⟩,
  ⟨3307982,3610972⟩,
  ⟨3307937,3610933⟩,
  ⟨3307893,3610894⟩
]

theorem screenA198400Block13120_13152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13120 screenA198400Boundary13152 screenA198400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13120 screenA198400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13152_13184 : List CellEndpoint := [
  ⟨3307849,3610854⟩,
  ⟨3307804,3610815⟩,
  ⟨3307760,3610775⟩,
  ⟨3307715,3610736⟩,
  ⟨3307671,3610696⟩,
  ⟨3307626,3610657⟩,
  ⟨3307582,3610618⟩,
  ⟨3307538,3610578⟩,
  ⟨3307493,3610539⟩,
  ⟨3307449,3610499⟩,
  ⟨3307404,3610460⟩,
  ⟨3307360,3610420⟩,
  ⟨3307315,3610381⟩,
  ⟨3307271,3610342⟩,
  ⟨3307227,3610302⟩,
  ⟨3307182,3610263⟩,
  ⟨3307138,3610223⟩,
  ⟨3307093,3610184⟩,
  ⟨3307049,3610145⟩,
  ⟨3307005,3610105⟩,
  ⟨3306960,3610066⟩,
  ⟨3306916,3610027⟩,
  ⟨3306871,3609987⟩,
  ⟨3306827,3609948⟩,
  ⟨3306783,3609908⟩,
  ⟨3306738,3609869⟩,
  ⟨3306694,3609830⟩,
  ⟨3306650,3609790⟩,
  ⟨3306605,3609751⟩,
  ⟨3306561,3609712⟩,
  ⟨3306516,3609672⟩,
  ⟨3306472,3609633⟩
]

theorem screenA198400Block13152_13184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13152 screenA198400Boundary13184 screenA198400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13152 screenA198400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13184_13216 : List CellEndpoint := [
  ⟨3306428,3609594⟩,
  ⟨3306383,3609554⟩,
  ⟨3306339,3609515⟩,
  ⟨3306295,3609475⟩,
  ⟨3306250,3609436⟩,
  ⟨3306206,3609397⟩,
  ⟨3306162,3609357⟩,
  ⟨3306117,3609318⟩,
  ⟨3306073,3609279⟩,
  ⟨3306029,3609239⟩,
  ⟨3305984,3609200⟩,
  ⟨3305940,3609161⟩,
  ⟨3305896,3609121⟩,
  ⟨3305851,3609082⟩,
  ⟨3305807,3609043⟩,
  ⟨3305763,3609004⟩,
  ⟨3305718,3608964⟩,
  ⟨3305674,3608925⟩,
  ⟨3305630,3608886⟩,
  ⟨3305585,3608846⟩,
  ⟨3305541,3608807⟩,
  ⟨3305497,3608768⟩,
  ⟨3305452,3608728⟩,
  ⟨3305408,3608689⟩,
  ⟨3305364,3608650⟩,
  ⟨3305319,3608611⟩,
  ⟨3305275,3608571⟩,
  ⟨3305231,3608532⟩,
  ⟨3305187,3608493⟩,
  ⟨3305142,3608453⟩,
  ⟨3305098,3608414⟩,
  ⟨3305054,3608375⟩
]

theorem screenA198400Block13184_13216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13184 screenA198400Boundary13216 screenA198400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13184 screenA198400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13216_13248 : List CellEndpoint := [
  ⟨3305009,3608336⟩,
  ⟨3304965,3608296⟩,
  ⟨3304921,3608257⟩,
  ⟨3304877,3608218⟩,
  ⟨3304832,3608179⟩,
  ⟨3304788,3608139⟩,
  ⟨3304744,3608100⟩,
  ⟨3304700,3608061⟩,
  ⟨3304655,3608022⟩,
  ⟨3304611,3607982⟩,
  ⟨3304567,3607943⟩,
  ⟨3304522,3607904⟩,
  ⟨3304478,3607865⟩,
  ⟨3304434,3607825⟩,
  ⟨3304390,3607786⟩,
  ⟨3304346,3607747⟩,
  ⟨3304301,3607708⟩,
  ⟨3304257,3607668⟩,
  ⟨3304213,3607629⟩,
  ⟨3304169,3607590⟩,
  ⟨3304124,3607551⟩,
  ⟨3304080,3607511⟩,
  ⟨3304036,3607472⟩,
  ⟨3303992,3607433⟩,
  ⟨3303947,3607394⟩,
  ⟨3303903,3607355⟩,
  ⟨3303859,3607315⟩,
  ⟨3303815,3607276⟩,
  ⟨3303771,3607237⟩,
  ⟨3303726,3607198⟩,
  ⟨3303682,3607159⟩,
  ⟨3303638,3607119⟩
]

theorem screenA198400Block13216_13248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13216 screenA198400Boundary13248 screenA198400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13216 screenA198400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13248_13280 : List CellEndpoint := [
  ⟨3303594,3607080⟩,
  ⟨3303550,3607041⟩,
  ⟨3303505,3607002⟩,
  ⟨3303461,3606963⟩,
  ⟨3303417,3606924⟩,
  ⟨3303373,3606884⟩,
  ⟨3303329,3606845⟩,
  ⟨3303285,3606806⟩,
  ⟨3303240,3606767⟩,
  ⟨3303196,3606728⟩,
  ⟨3303152,3606689⟩,
  ⟨3303108,3606649⟩,
  ⟨3303064,3606610⟩,
  ⟨3303019,3606571⟩,
  ⟨3302975,3606532⟩,
  ⟨3302931,3606493⟩,
  ⟨3302887,3606454⟩,
  ⟨3302843,3606414⟩,
  ⟨3302799,3606375⟩,
  ⟨3302755,3606336⟩,
  ⟨3302710,3606297⟩,
  ⟨3302666,3606258⟩,
  ⟨3302622,3606219⟩,
  ⟨3302578,3606180⟩,
  ⟨3302534,3606141⟩,
  ⟨3302490,3606101⟩,
  ⟨3302446,3606062⟩,
  ⟨3302401,3606023⟩,
  ⟨3302357,3605984⟩,
  ⟨3302313,3605945⟩,
  ⟨3302269,3605906⟩,
  ⟨3302225,3605867⟩
]

theorem screenA198400Block13248_13280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13248 screenA198400Boundary13280 screenA198400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13248 screenA198400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13280_13312 : List CellEndpoint := [
  ⟨3302181,3605828⟩,
  ⟨3302137,3605789⟩,
  ⟨3302093,3605749⟩,
  ⟨3302048,3605710⟩,
  ⟨3302004,3605671⟩,
  ⟨3301960,3605632⟩,
  ⟨3301916,3605593⟩,
  ⟨3301872,3605554⟩,
  ⟨3301828,3605515⟩,
  ⟨3301784,3605476⟩,
  ⟨3301740,3605437⟩,
  ⟨3301696,3605398⟩,
  ⟨3301652,3605359⟩,
  ⟨3301607,3605319⟩,
  ⟨3301563,3605280⟩,
  ⟨3301519,3605241⟩,
  ⟨3301475,3605202⟩,
  ⟨3301431,3605163⟩,
  ⟨3301387,3605124⟩,
  ⟨3301343,3605085⟩,
  ⟨3301299,3605046⟩,
  ⟨3301255,3605007⟩,
  ⟨3301211,3604968⟩,
  ⟨3301167,3604929⟩,
  ⟨3301123,3604890⟩,
  ⟨3301079,3604851⟩,
  ⟨3301035,3604812⟩,
  ⟨3300990,3604773⟩,
  ⟨3300946,3604734⟩,
  ⟨3300902,3604695⟩,
  ⟨3300858,3604656⟩,
  ⟨3300814,3604617⟩
]

theorem screenA198400Block13280_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13280 screenA198400Boundary13312 screenA198400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13280 screenA198400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12800_12864 : List CellEndpoint := screenA198400Rows12800_12832++screenA198400Rows12832_12864
theorem screenA198400Block12800_12864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12800 screenA198400Boundary12864 screenA198400Rows12800_12864 :=
  screenA198400Block12800_12832.append screenA198400Block12832_12864

def screenA198400Rows12864_12928 : List CellEndpoint := screenA198400Rows12864_12896++screenA198400Rows12896_12928
theorem screenA198400Block12864_12928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12864 screenA198400Boundary12928 screenA198400Rows12864_12928 :=
  screenA198400Block12864_12896.append screenA198400Block12896_12928

def screenA198400Rows12800_12928 : List CellEndpoint := screenA198400Rows12800_12864++screenA198400Rows12864_12928
theorem screenA198400Block12800_12928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12800 screenA198400Boundary12928 screenA198400Rows12800_12928 :=
  screenA198400Block12800_12864.append screenA198400Block12864_12928

def screenA198400Rows12928_12992 : List CellEndpoint := screenA198400Rows12928_12960++screenA198400Rows12960_12992
theorem screenA198400Block12928_12992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12928 screenA198400Boundary12992 screenA198400Rows12928_12992 :=
  screenA198400Block12928_12960.append screenA198400Block12960_12992

def screenA198400Rows12992_13056 : List CellEndpoint := screenA198400Rows12992_13024++screenA198400Rows13024_13056
theorem screenA198400Block12992_13056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12992 screenA198400Boundary13056 screenA198400Rows12992_13056 :=
  screenA198400Block12992_13024.append screenA198400Block13024_13056

def screenA198400Rows12928_13056 : List CellEndpoint := screenA198400Rows12928_12992++screenA198400Rows12992_13056
theorem screenA198400Block12928_13056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12928 screenA198400Boundary13056 screenA198400Rows12928_13056 :=
  screenA198400Block12928_12992.append screenA198400Block12992_13056

def screenA198400Rows12800_13056 : List CellEndpoint := screenA198400Rows12800_12928++screenA198400Rows12928_13056
theorem screenA198400Block12800_13056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12800 screenA198400Boundary13056 screenA198400Rows12800_13056 :=
  screenA198400Block12800_12928.append screenA198400Block12928_13056

def screenA198400Rows13056_13120 : List CellEndpoint := screenA198400Rows13056_13088++screenA198400Rows13088_13120
theorem screenA198400Block13056_13120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13056 screenA198400Boundary13120 screenA198400Rows13056_13120 :=
  screenA198400Block13056_13088.append screenA198400Block13088_13120

def screenA198400Rows13120_13184 : List CellEndpoint := screenA198400Rows13120_13152++screenA198400Rows13152_13184
theorem screenA198400Block13120_13184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13120 screenA198400Boundary13184 screenA198400Rows13120_13184 :=
  screenA198400Block13120_13152.append screenA198400Block13152_13184

def screenA198400Rows13056_13184 : List CellEndpoint := screenA198400Rows13056_13120++screenA198400Rows13120_13184
theorem screenA198400Block13056_13184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13056 screenA198400Boundary13184 screenA198400Rows13056_13184 :=
  screenA198400Block13056_13120.append screenA198400Block13120_13184

def screenA198400Rows13184_13248 : List CellEndpoint := screenA198400Rows13184_13216++screenA198400Rows13216_13248
theorem screenA198400Block13184_13248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13184 screenA198400Boundary13248 screenA198400Rows13184_13248 :=
  screenA198400Block13184_13216.append screenA198400Block13216_13248

def screenA198400Rows13248_13312 : List CellEndpoint := screenA198400Rows13248_13280++screenA198400Rows13280_13312
theorem screenA198400Block13248_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13248 screenA198400Boundary13312 screenA198400Rows13248_13312 :=
  screenA198400Block13248_13280.append screenA198400Block13280_13312

def screenA198400Rows13184_13312 : List CellEndpoint := screenA198400Rows13184_13248++screenA198400Rows13248_13312
theorem screenA198400Block13184_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13184 screenA198400Boundary13312 screenA198400Rows13184_13312 :=
  screenA198400Block13184_13248.append screenA198400Block13248_13312

def screenA198400Rows13056_13312 : List CellEndpoint := screenA198400Rows13056_13184++screenA198400Rows13184_13312
theorem screenA198400Block13056_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13056 screenA198400Boundary13312 screenA198400Rows13056_13312 :=
  screenA198400Block13056_13184.append screenA198400Block13184_13312

def screenA198400Rows12800_13312 : List CellEndpoint := screenA198400Rows12800_13056++screenA198400Rows13056_13312
theorem screenA198400Block12800_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12800 screenA198400Boundary13312 screenA198400Rows12800_13312 :=
  screenA198400Block12800_13056.append screenA198400Block13056_13312

end V8.RealModel.ScreenGrid
