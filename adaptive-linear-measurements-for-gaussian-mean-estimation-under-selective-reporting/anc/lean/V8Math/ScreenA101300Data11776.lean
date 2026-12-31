import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows11776_11808 : List CellEndpoint := [
  ⟨3167851,3481223⟩,
  ⟨3167800,3481178⟩,
  ⟨3167748,3481132⟩,
  ⟨3167697,3481087⟩,
  ⟨3167645,3481041⟩,
  ⟨3167594,3480996⟩,
  ⟨3167543,3480950⟩,
  ⟨3167491,3480905⟩,
  ⟨3167440,3480860⟩,
  ⟨3167388,3480814⟩,
  ⟨3167337,3480769⟩,
  ⟨3167285,3480723⟩,
  ⟨3167234,3480678⟩,
  ⟨3167183,3480632⟩,
  ⟨3167131,3480587⟩,
  ⟨3167080,3480541⟩,
  ⟨3167028,3480496⟩,
  ⟨3166977,3480451⟩,
  ⟨3166925,3480405⟩,
  ⟨3166874,3480360⟩,
  ⟨3166823,3480314⟩,
  ⟨3166771,3480269⟩,
  ⟨3166720,3480223⟩,
  ⟨3166668,3480178⟩,
  ⟨3166617,3480133⟩,
  ⟨3166566,3480087⟩,
  ⟨3166514,3480042⟩,
  ⟨3166463,3479996⟩,
  ⟨3166412,3479951⟩,
  ⟨3166360,3479906⟩,
  ⟨3166309,3479860⟩,
  ⟨3166257,3479815⟩
]

theorem screenA101300Block11776_11808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11776 screenA101300Boundary11808 screenA101300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11776 screenA101300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11808_11840 : List CellEndpoint := [
  ⟨3166206,3479769⟩,
  ⟨3166155,3479724⟩,
  ⟨3166103,3479679⟩,
  ⟨3166052,3479633⟩,
  ⟨3166001,3479588⟩,
  ⟨3165949,3479543⟩,
  ⟨3165898,3479497⟩,
  ⟨3165847,3479452⟩,
  ⟨3165795,3479406⟩,
  ⟨3165744,3479361⟩,
  ⟨3165693,3479316⟩,
  ⟨3165641,3479270⟩,
  ⟨3165590,3479225⟩,
  ⟨3165539,3479180⟩,
  ⟨3165487,3479134⟩,
  ⟨3165436,3479089⟩,
  ⟨3165385,3479044⟩,
  ⟨3165333,3478998⟩,
  ⟨3165282,3478953⟩,
  ⟨3165231,3478908⟩,
  ⟨3165179,3478862⟩,
  ⟨3165128,3478817⟩,
  ⟨3165077,3478772⟩,
  ⟨3165026,3478727⟩,
  ⟨3164974,3478681⟩,
  ⟨3164923,3478636⟩,
  ⟨3164872,3478591⟩,
  ⟨3164820,3478545⟩,
  ⟨3164769,3478500⟩,
  ⟨3164718,3478455⟩,
  ⟨3164667,3478409⟩,
  ⟨3164615,3478364⟩
]

theorem screenA101300Block11808_11840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11808 screenA101300Boundary11840 screenA101300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11808 screenA101300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11840_11872 : List CellEndpoint := [
  ⟨3164564,3478319⟩,
  ⟨3164513,3478274⟩,
  ⟨3164462,3478228⟩,
  ⟨3164410,3478183⟩,
  ⟨3164359,3478138⟩,
  ⟨3164308,3478093⟩,
  ⟨3164257,3478047⟩,
  ⟨3164205,3478002⟩,
  ⟨3164154,3477957⟩,
  ⟨3164103,3477912⟩,
  ⟨3164052,3477866⟩,
  ⟨3164000,3477821⟩,
  ⟨3163949,3477776⟩,
  ⟨3163898,3477731⟩,
  ⟨3163847,3477685⟩,
  ⟨3163795,3477640⟩,
  ⟨3163744,3477595⟩,
  ⟨3163693,3477550⟩,
  ⟨3163642,3477505⟩,
  ⟨3163591,3477459⟩,
  ⟨3163539,3477414⟩,
  ⟨3163488,3477369⟩,
  ⟨3163437,3477324⟩,
  ⟨3163386,3477278⟩,
  ⟨3163335,3477233⟩,
  ⟨3163284,3477188⟩,
  ⟨3163232,3477143⟩,
  ⟨3163181,3477098⟩,
  ⟨3163130,3477053⟩,
  ⟨3163079,3477007⟩,
  ⟨3163028,3476962⟩,
  ⟨3162977,3476917⟩
]

theorem screenA101300Block11840_11872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11840 screenA101300Boundary11872 screenA101300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11840 screenA101300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11872_11904 : List CellEndpoint := [
  ⟨3162925,3476872⟩,
  ⟨3162874,3476827⟩,
  ⟨3162823,3476781⟩,
  ⟨3162772,3476736⟩,
  ⟨3162721,3476691⟩,
  ⟨3162670,3476646⟩,
  ⟨3162619,3476601⟩,
  ⟨3162567,3476556⟩,
  ⟨3162516,3476511⟩,
  ⟨3162465,3476465⟩,
  ⟨3162414,3476420⟩,
  ⟨3162363,3476375⟩,
  ⟨3162312,3476330⟩,
  ⟨3162261,3476285⟩,
  ⟨3162210,3476240⟩,
  ⟨3162158,3476195⟩,
  ⟨3162107,3476150⟩,
  ⟨3162056,3476104⟩,
  ⟨3162005,3476059⟩,
  ⟨3161954,3476014⟩,
  ⟨3161903,3475969⟩,
  ⟨3161852,3475924⟩,
  ⟨3161801,3475879⟩,
  ⟨3161750,3475834⟩,
  ⟨3161699,3475789⟩,
  ⟨3161648,3475744⟩,
  ⟨3161596,3475699⟩,
  ⟨3161545,3475653⟩,
  ⟨3161494,3475608⟩,
  ⟨3161443,3475563⟩,
  ⟨3161392,3475518⟩,
  ⟨3161341,3475473⟩
]

theorem screenA101300Block11872_11904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11872 screenA101300Boundary11904 screenA101300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11872 screenA101300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11904_11936 : List CellEndpoint := [
  ⟨3161290,3475428⟩,
  ⟨3161239,3475383⟩,
  ⟨3161188,3475338⟩,
  ⟨3161137,3475293⟩,
  ⟨3161086,3475248⟩,
  ⟨3161035,3475203⟩,
  ⟨3160984,3475158⟩,
  ⟨3160933,3475113⟩,
  ⟨3160882,3475068⟩,
  ⟨3160831,3475023⟩,
  ⟨3160780,3474978⟩,
  ⟨3160729,3474933⟩,
  ⟨3160678,3474888⟩,
  ⟨3160627,3474843⟩,
  ⟨3160576,3474797⟩,
  ⟨3160525,3474752⟩,
  ⟨3160474,3474707⟩,
  ⟨3160423,3474662⟩,
  ⟨3160372,3474617⟩,
  ⟨3160321,3474572⟩,
  ⟨3160270,3474527⟩,
  ⟨3160219,3474482⟩,
  ⟨3160168,3474437⟩,
  ⟨3160117,3474392⟩,
  ⟨3160066,3474347⟩,
  ⟨3160015,3474302⟩,
  ⟨3159964,3474257⟩,
  ⟨3159913,3474213⟩,
  ⟨3159862,3474168⟩,
  ⟨3159811,3474123⟩,
  ⟨3159760,3474078⟩,
  ⟨3159709,3474033⟩
]

theorem screenA101300Block11904_11936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11904 screenA101300Boundary11936 screenA101300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11904 screenA101300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11936_11968 : List CellEndpoint := [
  ⟨3159658,3473988⟩,
  ⟨3159607,3473943⟩,
  ⟨3159556,3473898⟩,
  ⟨3159505,3473853⟩,
  ⟨3159454,3473808⟩,
  ⟨3159403,3473763⟩,
  ⟨3159352,3473718⟩,
  ⟨3159301,3473673⟩,
  ⟨3159250,3473628⟩,
  ⟨3159200,3473583⟩,
  ⟨3159149,3473538⟩,
  ⟨3159098,3473493⟩,
  ⟨3159047,3473448⟩,
  ⟨3158996,3473403⟩,
  ⟨3158945,3473359⟩,
  ⟨3158894,3473314⟩,
  ⟨3158843,3473269⟩,
  ⟨3158792,3473224⟩,
  ⟨3158741,3473179⟩,
  ⟨3158690,3473134⟩,
  ⟨3158639,3473089⟩,
  ⟨3158589,3473044⟩,
  ⟨3158538,3472999⟩,
  ⟨3158487,3472954⟩,
  ⟨3158436,3472910⟩,
  ⟨3158385,3472865⟩,
  ⟨3158334,3472820⟩,
  ⟨3158283,3472775⟩,
  ⟨3158232,3472730⟩,
  ⟨3158182,3472685⟩,
  ⟨3158131,3472640⟩,
  ⟨3158080,3472595⟩
]

theorem screenA101300Block11936_11968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11936 screenA101300Boundary11968 screenA101300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11936 screenA101300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11968_12000 : List CellEndpoint := [
  ⟨3158029,3472551⟩,
  ⟨3157978,3472506⟩,
  ⟨3157927,3472461⟩,
  ⟨3157876,3472416⟩,
  ⟨3157826,3472371⟩,
  ⟨3157775,3472326⟩,
  ⟨3157724,3472282⟩,
  ⟨3157673,3472237⟩,
  ⟨3157622,3472192⟩,
  ⟨3157571,3472147⟩,
  ⟨3157521,3472102⟩,
  ⟨3157470,3472057⟩,
  ⟨3157419,3472013⟩,
  ⟨3157368,3471968⟩,
  ⟨3157317,3471923⟩,
  ⟨3157266,3471878⟩,
  ⟨3157216,3471833⟩,
  ⟨3157165,3471789⟩,
  ⟨3157114,3471744⟩,
  ⟨3157063,3471699⟩,
  ⟨3157013,3471654⟩,
  ⟨3156962,3471609⟩,
  ⟨3156911,3471565⟩,
  ⟨3156860,3471520⟩,
  ⟨3156809,3471475⟩,
  ⟨3156759,3471430⟩,
  ⟨3156708,3471385⟩,
  ⟨3156657,3471341⟩,
  ⟨3156606,3471296⟩,
  ⟨3156556,3471251⟩,
  ⟨3156505,3471206⟩,
  ⟨3156454,3471162⟩
]

theorem screenA101300Block11968_12000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11968 screenA101300Boundary12000 screenA101300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11968 screenA101300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12000_12032 : List CellEndpoint := [
  ⟨3156403,3471117⟩,
  ⟨3156352,3471072⟩,
  ⟨3156302,3471027⟩,
  ⟨3156251,3470983⟩,
  ⟨3156200,3470938⟩,
  ⟨3156149,3470893⟩,
  ⟨3156099,3470848⟩,
  ⟨3156048,3470804⟩,
  ⟨3155997,3470759⟩,
  ⟨3155947,3470714⟩,
  ⟨3155896,3470670⟩,
  ⟨3155845,3470625⟩,
  ⟨3155794,3470580⟩,
  ⟨3155744,3470535⟩,
  ⟨3155693,3470491⟩,
  ⟨3155642,3470446⟩,
  ⟨3155591,3470401⟩,
  ⟨3155541,3470357⟩,
  ⟨3155490,3470312⟩,
  ⟨3155439,3470267⟩,
  ⟨3155389,3470222⟩,
  ⟨3155338,3470178⟩,
  ⟨3155287,3470133⟩,
  ⟨3155237,3470088⟩,
  ⟨3155186,3470044⟩,
  ⟨3155135,3469999⟩,
  ⟨3155085,3469954⟩,
  ⟨3155034,3469910⟩,
  ⟨3154983,3469865⟩,
  ⟨3154933,3469820⟩,
  ⟨3154882,3469776⟩,
  ⟨3154831,3469731⟩
]

theorem screenA101300Block12000_12032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12000 screenA101300Boundary12032 screenA101300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12000 screenA101300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12032_12064 : List CellEndpoint := [
  ⟨3154781,3469686⟩,
  ⟨3154730,3469642⟩,
  ⟨3154679,3469597⟩,
  ⟨3154629,3469552⟩,
  ⟨3154578,3469508⟩,
  ⟨3154527,3469463⟩,
  ⟨3154477,3469419⟩,
  ⟨3154426,3469374⟩,
  ⟨3154375,3469329⟩,
  ⟨3154325,3469285⟩,
  ⟨3154274,3469240⟩,
  ⟨3154224,3469195⟩,
  ⟨3154173,3469151⟩,
  ⟨3154122,3469106⟩,
  ⟨3154072,3469062⟩,
  ⟨3154021,3469017⟩,
  ⟨3153971,3468972⟩,
  ⟨3153920,3468928⟩,
  ⟨3153869,3468883⟩,
  ⟨3153819,3468839⟩,
  ⟨3153768,3468794⟩,
  ⟨3153718,3468749⟩,
  ⟨3153667,3468705⟩,
  ⟨3153616,3468660⟩,
  ⟨3153566,3468616⟩,
  ⟨3153515,3468571⟩,
  ⟨3153465,3468527⟩,
  ⟨3153414,3468482⟩,
  ⟨3153364,3468437⟩,
  ⟨3153313,3468393⟩,
  ⟨3153262,3468348⟩,
  ⟨3153212,3468304⟩
]

theorem screenA101300Block12032_12064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12032 screenA101300Boundary12064 screenA101300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12032 screenA101300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12064_12096 : List CellEndpoint := [
  ⟨3153161,3468259⟩,
  ⟨3153111,3468215⟩,
  ⟨3153060,3468170⟩,
  ⟨3153010,3468126⟩,
  ⟨3152959,3468081⟩,
  ⟨3152909,3468037⟩,
  ⟨3152858,3467992⟩,
  ⟨3152807,3467948⟩,
  ⟨3152757,3467903⟩,
  ⟨3152706,3467858⟩,
  ⟨3152656,3467814⟩,
  ⟨3152605,3467769⟩,
  ⟨3152555,3467725⟩,
  ⟨3152504,3467680⟩,
  ⟨3152454,3467636⟩,
  ⟨3152403,3467591⟩,
  ⟨3152353,3467547⟩,
  ⟨3152302,3467502⟩,
  ⟨3152252,3467458⟩,
  ⟨3152201,3467413⟩,
  ⟨3152151,3467369⟩,
  ⟨3152100,3467324⟩,
  ⟨3152050,3467280⟩,
  ⟨3151999,3467236⟩,
  ⟨3151949,3467191⟩,
  ⟨3151898,3467147⟩,
  ⟨3151848,3467102⟩,
  ⟨3151797,3467058⟩,
  ⟨3151747,3467013⟩,
  ⟨3151696,3466969⟩,
  ⟨3151646,3466924⟩,
  ⟨3151596,3466880⟩
]

theorem screenA101300Block12064_12096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12064 screenA101300Boundary12096 screenA101300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12064 screenA101300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12096_12128 : List CellEndpoint := [
  ⟨3151545,3466835⟩,
  ⟨3151495,3466791⟩,
  ⟨3151444,3466746⟩,
  ⟨3151394,3466702⟩,
  ⟨3151343,3466658⟩,
  ⟨3151293,3466613⟩,
  ⟨3151242,3466569⟩,
  ⟨3151192,3466524⟩,
  ⟨3151141,3466480⟩,
  ⟨3151091,3466435⟩,
  ⟨3151041,3466391⟩,
  ⟨3150990,3466347⟩,
  ⟨3150940,3466302⟩,
  ⟨3150889,3466258⟩,
  ⟨3150839,3466213⟩,
  ⟨3150788,3466169⟩,
  ⟨3150738,3466125⟩,
  ⟨3150688,3466080⟩,
  ⟨3150637,3466036⟩,
  ⟨3150587,3465991⟩,
  ⟨3150536,3465947⟩,
  ⟨3150486,3465903⟩,
  ⟨3150436,3465858⟩,
  ⟨3150385,3465814⟩,
  ⟨3150335,3465770⟩,
  ⟨3150284,3465725⟩,
  ⟨3150234,3465681⟩,
  ⟨3150184,3465636⟩,
  ⟨3150133,3465592⟩,
  ⟨3150083,3465548⟩,
  ⟨3150033,3465503⟩,
  ⟨3149982,3465459⟩
]

theorem screenA101300Block12096_12128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12096 screenA101300Boundary12128 screenA101300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12096 screenA101300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12128_12160 : List CellEndpoint := [
  ⟨3149932,3465415⟩,
  ⟨3149881,3465370⟩,
  ⟨3149831,3465326⟩,
  ⟨3149781,3465282⟩,
  ⟨3149730,3465237⟩,
  ⟨3149680,3465193⟩,
  ⟨3149630,3465149⟩,
  ⟨3149579,3465104⟩,
  ⟨3149529,3465060⟩,
  ⟨3149479,3465016⟩,
  ⟨3149428,3464971⟩,
  ⟨3149378,3464927⟩,
  ⟨3149328,3464883⟩,
  ⟨3149277,3464839⟩,
  ⟨3149227,3464794⟩,
  ⟨3149177,3464750⟩,
  ⟨3149126,3464706⟩,
  ⟨3149076,3464661⟩,
  ⟨3149026,3464617⟩,
  ⟨3148975,3464573⟩,
  ⟨3148925,3464528⟩,
  ⟨3148875,3464484⟩,
  ⟨3148825,3464440⟩,
  ⟨3148774,3464396⟩,
  ⟨3148724,3464351⟩,
  ⟨3148674,3464307⟩,
  ⟨3148623,3464263⟩,
  ⟨3148573,3464219⟩,
  ⟨3148523,3464174⟩,
  ⟨3148473,3464130⟩,
  ⟨3148422,3464086⟩,
  ⟨3148372,3464042⟩
]

theorem screenA101300Block12128_12160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12128 screenA101300Boundary12160 screenA101300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12128 screenA101300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12160_12192 : List CellEndpoint := [
  ⟨3148322,3463997⟩,
  ⟨3148272,3463953⟩,
  ⟨3148221,3463909⟩,
  ⟨3148171,3463865⟩,
  ⟨3148121,3463820⟩,
  ⟨3148071,3463776⟩,
  ⟨3148020,3463732⟩,
  ⟨3147970,3463688⟩,
  ⟨3147920,3463643⟩,
  ⟨3147870,3463599⟩,
  ⟨3147819,3463555⟩,
  ⟨3147769,3463511⟩,
  ⟨3147719,3463467⟩,
  ⟨3147669,3463422⟩,
  ⟨3147618,3463378⟩,
  ⟨3147568,3463334⟩,
  ⟨3147518,3463290⟩,
  ⟨3147468,3463246⟩,
  ⟨3147418,3463201⟩,
  ⟨3147367,3463157⟩,
  ⟨3147317,3463113⟩,
  ⟨3147267,3463069⟩,
  ⟨3147217,3463025⟩,
  ⟨3147167,3462981⟩,
  ⟨3147116,3462936⟩,
  ⟨3147066,3462892⟩,
  ⟨3147016,3462848⟩,
  ⟨3146966,3462804⟩,
  ⟨3146916,3462760⟩,
  ⟨3146866,3462716⟩,
  ⟨3146815,3462671⟩,
  ⟨3146765,3462627⟩
]

theorem screenA101300Block12160_12192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12160 screenA101300Boundary12192 screenA101300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12160 screenA101300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12192_12224 : List CellEndpoint := [
  ⟨3146715,3462583⟩,
  ⟨3146665,3462539⟩,
  ⟨3146615,3462495⟩,
  ⟨3146564,3462451⟩,
  ⟨3146514,3462407⟩,
  ⟨3146464,3462362⟩,
  ⟨3146414,3462318⟩,
  ⟨3146364,3462274⟩,
  ⟨3146314,3462230⟩,
  ⟨3146264,3462186⟩,
  ⟨3146213,3462142⟩,
  ⟨3146163,3462098⟩,
  ⟨3146113,3462054⟩,
  ⟨3146063,3462010⟩,
  ⟨3146013,3461965⟩,
  ⟨3145963,3461921⟩,
  ⟨3145913,3461877⟩,
  ⟨3145863,3461833⟩,
  ⟨3145812,3461789⟩,
  ⟨3145762,3461745⟩,
  ⟨3145712,3461701⟩,
  ⟨3145662,3461657⟩,
  ⟨3145612,3461613⟩,
  ⟨3145562,3461569⟩,
  ⟨3145512,3461525⟩,
  ⟨3145462,3461481⟩,
  ⟨3145412,3461436⟩,
  ⟨3145361,3461392⟩,
  ⟨3145311,3461348⟩,
  ⟨3145261,3461304⟩,
  ⟨3145211,3461260⟩,
  ⟨3145161,3461216⟩
]

theorem screenA101300Block12192_12224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12192 screenA101300Boundary12224 screenA101300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12192 screenA101300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12224_12256 : List CellEndpoint := [
  ⟨3145111,3461172⟩,
  ⟨3145061,3461128⟩,
  ⟨3145011,3461084⟩,
  ⟨3144961,3461040⟩,
  ⟨3144911,3460996⟩,
  ⟨3144861,3460952⟩,
  ⟨3144811,3460908⟩,
  ⟨3144761,3460864⟩,
  ⟨3144711,3460820⟩,
  ⟨3144661,3460776⟩,
  ⟨3144610,3460732⟩,
  ⟨3144560,3460688⟩,
  ⟨3144510,3460644⟩,
  ⟨3144460,3460600⟩,
  ⟨3144410,3460556⟩,
  ⟨3144360,3460512⟩,
  ⟨3144310,3460468⟩,
  ⟨3144260,3460424⟩,
  ⟨3144210,3460380⟩,
  ⟨3144160,3460336⟩,
  ⟨3144110,3460292⟩,
  ⟨3144060,3460248⟩,
  ⟨3144010,3460204⟩,
  ⟨3143960,3460160⟩,
  ⟨3143910,3460116⟩,
  ⟨3143860,3460072⟩,
  ⟨3143810,3460028⟩,
  ⟨3143760,3459984⟩,
  ⟨3143710,3459940⟩,
  ⟨3143660,3459896⟩,
  ⟨3143610,3459852⟩,
  ⟨3143560,3459808⟩
]

theorem screenA101300Block12224_12256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12224 screenA101300Boundary12256 screenA101300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12224 screenA101300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12256_12288 : List CellEndpoint := [
  ⟨3143510,3459764⟩,
  ⟨3143460,3459720⟩,
  ⟨3143410,3459676⟩,
  ⟨3143360,3459633⟩,
  ⟨3143310,3459589⟩,
  ⟨3143261,3459545⟩,
  ⟨3143211,3459501⟩,
  ⟨3143161,3459457⟩,
  ⟨3143111,3459413⟩,
  ⟨3143061,3459369⟩,
  ⟨3143011,3459325⟩,
  ⟨3142961,3459281⟩,
  ⟨3142911,3459237⟩,
  ⟨3142861,3459193⟩,
  ⟨3142811,3459149⟩,
  ⟨3142761,3459106⟩,
  ⟨3142711,3459062⟩,
  ⟨3142661,3459018⟩,
  ⟨3142611,3458974⟩,
  ⟨3142561,3458930⟩,
  ⟨3142512,3458886⟩,
  ⟨3142462,3458842⟩,
  ⟨3142412,3458798⟩,
  ⟨3142362,3458754⟩,
  ⟨3142312,3458711⟩,
  ⟨3142262,3458667⟩,
  ⟨3142212,3458623⟩,
  ⟨3142162,3458579⟩,
  ⟨3142112,3458535⟩,
  ⟨3142062,3458491⟩,
  ⟨3142012,3458447⟩,
  ⟨3141963,3458404⟩
]

theorem screenA101300Block12256_12288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12256 screenA101300Boundary12288 screenA101300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12256 screenA101300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11776_11840 : List CellEndpoint := screenA101300Rows11776_11808++screenA101300Rows11808_11840
theorem screenA101300Block11776_11840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11776 screenA101300Boundary11840 screenA101300Rows11776_11840 :=
  screenA101300Block11776_11808.append screenA101300Block11808_11840

def screenA101300Rows11840_11904 : List CellEndpoint := screenA101300Rows11840_11872++screenA101300Rows11872_11904
theorem screenA101300Block11840_11904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11840 screenA101300Boundary11904 screenA101300Rows11840_11904 :=
  screenA101300Block11840_11872.append screenA101300Block11872_11904

def screenA101300Rows11776_11904 : List CellEndpoint := screenA101300Rows11776_11840++screenA101300Rows11840_11904
theorem screenA101300Block11776_11904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11776 screenA101300Boundary11904 screenA101300Rows11776_11904 :=
  screenA101300Block11776_11840.append screenA101300Block11840_11904

def screenA101300Rows11904_11968 : List CellEndpoint := screenA101300Rows11904_11936++screenA101300Rows11936_11968
theorem screenA101300Block11904_11968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11904 screenA101300Boundary11968 screenA101300Rows11904_11968 :=
  screenA101300Block11904_11936.append screenA101300Block11936_11968

def screenA101300Rows11968_12032 : List CellEndpoint := screenA101300Rows11968_12000++screenA101300Rows12000_12032
theorem screenA101300Block11968_12032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11968 screenA101300Boundary12032 screenA101300Rows11968_12032 :=
  screenA101300Block11968_12000.append screenA101300Block12000_12032

def screenA101300Rows11904_12032 : List CellEndpoint := screenA101300Rows11904_11968++screenA101300Rows11968_12032
theorem screenA101300Block11904_12032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11904 screenA101300Boundary12032 screenA101300Rows11904_12032 :=
  screenA101300Block11904_11968.append screenA101300Block11968_12032

def screenA101300Rows11776_12032 : List CellEndpoint := screenA101300Rows11776_11904++screenA101300Rows11904_12032
theorem screenA101300Block11776_12032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11776 screenA101300Boundary12032 screenA101300Rows11776_12032 :=
  screenA101300Block11776_11904.append screenA101300Block11904_12032

def screenA101300Rows12032_12096 : List CellEndpoint := screenA101300Rows12032_12064++screenA101300Rows12064_12096
theorem screenA101300Block12032_12096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12032 screenA101300Boundary12096 screenA101300Rows12032_12096 :=
  screenA101300Block12032_12064.append screenA101300Block12064_12096

def screenA101300Rows12096_12160 : List CellEndpoint := screenA101300Rows12096_12128++screenA101300Rows12128_12160
theorem screenA101300Block12096_12160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12096 screenA101300Boundary12160 screenA101300Rows12096_12160 :=
  screenA101300Block12096_12128.append screenA101300Block12128_12160

def screenA101300Rows12032_12160 : List CellEndpoint := screenA101300Rows12032_12096++screenA101300Rows12096_12160
theorem screenA101300Block12032_12160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12032 screenA101300Boundary12160 screenA101300Rows12032_12160 :=
  screenA101300Block12032_12096.append screenA101300Block12096_12160

def screenA101300Rows12160_12224 : List CellEndpoint := screenA101300Rows12160_12192++screenA101300Rows12192_12224
theorem screenA101300Block12160_12224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12160 screenA101300Boundary12224 screenA101300Rows12160_12224 :=
  screenA101300Block12160_12192.append screenA101300Block12192_12224

def screenA101300Rows12224_12288 : List CellEndpoint := screenA101300Rows12224_12256++screenA101300Rows12256_12288
theorem screenA101300Block12224_12288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12224 screenA101300Boundary12288 screenA101300Rows12224_12288 :=
  screenA101300Block12224_12256.append screenA101300Block12256_12288

def screenA101300Rows12160_12288 : List CellEndpoint := screenA101300Rows12160_12224++screenA101300Rows12224_12288
theorem screenA101300Block12160_12288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12160 screenA101300Boundary12288 screenA101300Rows12160_12288 :=
  screenA101300Block12160_12224.append screenA101300Block12224_12288

def screenA101300Rows12032_12288 : List CellEndpoint := screenA101300Rows12032_12160++screenA101300Rows12160_12288
theorem screenA101300Block12032_12288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12032 screenA101300Boundary12288 screenA101300Rows12032_12288 :=
  screenA101300Block12032_12160.append screenA101300Block12160_12288

def screenA101300Rows11776_12288 : List CellEndpoint := screenA101300Rows11776_12032++screenA101300Rows12032_12288
theorem screenA101300Block11776_12288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11776 screenA101300Boundary12288 screenA101300Rows11776_12288 :=
  screenA101300Block11776_12032.append screenA101300Block12032_12288

end V8.RealModel.ScreenGrid
