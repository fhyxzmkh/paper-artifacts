import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows11776_11808 : List CellEndpoint := [
  ⟨3335108,3633721⟩,
  ⟨3335059,3633677⟩,
  ⟨3335010,3633633⟩,
  ⟨3334962,3633589⟩,
  ⟨3334913,3633546⟩,
  ⟨3334864,3633502⟩,
  ⟨3334816,3633458⟩,
  ⟨3334767,3633414⟩,
  ⟨3334718,3633370⟩,
  ⟨3334670,3633327⟩,
  ⟨3334621,3633283⟩,
  ⟨3334572,3633239⟩,
  ⟨3334524,3633195⟩,
  ⟨3334475,3633152⟩,
  ⟨3334426,3633108⟩,
  ⟨3334378,3633064⟩,
  ⟨3334329,3633020⟩,
  ⟨3334280,3632977⟩,
  ⟨3334232,3632933⟩,
  ⟨3334183,3632889⟩,
  ⟨3334134,3632845⟩,
  ⟨3334086,3632802⟩,
  ⟨3334037,3632758⟩,
  ⟨3333989,3632714⟩,
  ⟨3333940,3632670⟩,
  ⟨3333891,3632627⟩,
  ⟨3333843,3632583⟩,
  ⟨3333794,3632539⟩,
  ⟨3333745,3632496⟩,
  ⟨3333697,3632452⟩,
  ⟨3333648,3632408⟩,
  ⟨3333600,3632365⟩
]

theorem screenA175400Block11776_11808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11776 screenA175400Boundary11808 screenA175400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11776 screenA175400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11808_11840 : List CellEndpoint := [
  ⟨3333551,3632321⟩,
  ⟨3333502,3632277⟩,
  ⟨3333454,3632233⟩,
  ⟨3333405,3632190⟩,
  ⟨3333357,3632146⟩,
  ⟨3333308,3632102⟩,
  ⟨3333260,3632059⟩,
  ⟨3333211,3632015⟩,
  ⟨3333162,3631971⟩,
  ⟨3333114,3631928⟩,
  ⟨3333065,3631884⟩,
  ⟨3333017,3631840⟩,
  ⟨3332968,3631797⟩,
  ⟨3332920,3631753⟩,
  ⟨3332871,3631709⟩,
  ⟨3332823,3631666⟩,
  ⟨3332774,3631622⟩,
  ⟨3332725,3631578⟩,
  ⟨3332677,3631535⟩,
  ⟨3332628,3631491⟩,
  ⟨3332580,3631448⟩,
  ⟨3332531,3631404⟩,
  ⟨3332483,3631360⟩,
  ⟨3332434,3631317⟩,
  ⟨3332386,3631273⟩,
  ⟨3332337,3631229⟩,
  ⟨3332289,3631186⟩,
  ⟨3332240,3631142⟩,
  ⟨3332192,3631099⟩,
  ⟨3332143,3631055⟩,
  ⟨3332095,3631011⟩,
  ⟨3332046,3630968⟩
]

theorem screenA175400Block11808_11840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11808 screenA175400Boundary11840 screenA175400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11808 screenA175400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11840_11872 : List CellEndpoint := [
  ⟨3331998,3630924⟩,
  ⟨3331949,3630881⟩,
  ⟨3331901,3630837⟩,
  ⟨3331852,3630793⟩,
  ⟨3331804,3630750⟩,
  ⟨3331755,3630706⟩,
  ⟨3331707,3630663⟩,
  ⟨3331658,3630619⟩,
  ⟨3331610,3630576⟩,
  ⟨3331561,3630532⟩,
  ⟨3331513,3630488⟩,
  ⟨3331464,3630445⟩,
  ⟨3331416,3630401⟩,
  ⟨3331368,3630358⟩,
  ⟨3331319,3630314⟩,
  ⟨3331271,3630271⟩,
  ⟨3331222,3630227⟩,
  ⟨3331174,3630184⟩,
  ⟨3331125,3630140⟩,
  ⟨3331077,3630097⟩,
  ⟨3331028,3630053⟩,
  ⟨3330980,3630010⟩,
  ⟨3330932,3629966⟩,
  ⟨3330883,3629922⟩,
  ⟨3330835,3629879⟩,
  ⟨3330786,3629835⟩,
  ⟨3330738,3629792⟩,
  ⟨3330689,3629748⟩,
  ⟨3330641,3629705⟩,
  ⟨3330593,3629661⟩,
  ⟨3330544,3629618⟩,
  ⟨3330496,3629574⟩
]

theorem screenA175400Block11840_11872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11840 screenA175400Boundary11872 screenA175400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11840 screenA175400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11872_11904 : List CellEndpoint := [
  ⟨3330447,3629531⟩,
  ⟨3330399,3629487⟩,
  ⟨3330351,3629444⟩,
  ⟨3330302,3629401⟩,
  ⟨3330254,3629357⟩,
  ⟨3330206,3629314⟩,
  ⟨3330157,3629270⟩,
  ⟨3330109,3629227⟩,
  ⟨3330060,3629183⟩,
  ⟨3330012,3629140⟩,
  ⟨3329964,3629096⟩,
  ⟨3329915,3629053⟩,
  ⟨3329867,3629009⟩,
  ⟨3329819,3628966⟩,
  ⟨3329770,3628922⟩,
  ⟨3329722,3628879⟩,
  ⟨3329674,3628836⟩,
  ⟨3329625,3628792⟩,
  ⟨3329577,3628749⟩,
  ⟨3329528,3628705⟩,
  ⟨3329480,3628662⟩,
  ⟨3329432,3628618⟩,
  ⟨3329383,3628575⟩,
  ⟨3329335,3628532⟩,
  ⟨3329287,3628488⟩,
  ⟨3329239,3628445⟩,
  ⟨3329190,3628401⟩,
  ⟨3329142,3628358⟩,
  ⟨3329094,3628315⟩,
  ⟨3329045,3628271⟩,
  ⟨3328997,3628228⟩,
  ⟨3328949,3628184⟩
]

theorem screenA175400Block11872_11904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11872 screenA175400Boundary11904 screenA175400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11872 screenA175400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11904_11936 : List CellEndpoint := [
  ⟨3328900,3628141⟩,
  ⟨3328852,3628098⟩,
  ⟨3328804,3628054⟩,
  ⟨3328755,3628011⟩,
  ⟨3328707,3627967⟩,
  ⟨3328659,3627924⟩,
  ⟨3328611,3627881⟩,
  ⟨3328562,3627837⟩,
  ⟨3328514,3627794⟩,
  ⟨3328466,3627751⟩,
  ⟨3328418,3627707⟩,
  ⟨3328369,3627664⟩,
  ⟨3328321,3627621⟩,
  ⟨3328273,3627577⟩,
  ⟨3328225,3627534⟩,
  ⟨3328176,3627491⟩,
  ⟨3328128,3627447⟩,
  ⟨3328080,3627404⟩,
  ⟨3328032,3627361⟩,
  ⟨3327983,3627317⟩,
  ⟨3327935,3627274⟩,
  ⟨3327887,3627231⟩,
  ⟨3327839,3627187⟩,
  ⟨3327790,3627144⟩,
  ⟨3327742,3627101⟩,
  ⟨3327694,3627057⟩,
  ⟨3327646,3627014⟩,
  ⟨3327598,3626971⟩,
  ⟨3327549,3626927⟩,
  ⟨3327501,3626884⟩,
  ⟨3327453,3626841⟩,
  ⟨3327405,3626798⟩
]

theorem screenA175400Block11904_11936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11904 screenA175400Boundary11936 screenA175400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11904 screenA175400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11936_11968 : List CellEndpoint := [
  ⟨3327356,3626754⟩,
  ⟨3327308,3626711⟩,
  ⟨3327260,3626668⟩,
  ⟨3327212,3626624⟩,
  ⟨3327164,3626581⟩,
  ⟨3327116,3626538⟩,
  ⟨3327067,3626495⟩,
  ⟨3327019,3626451⟩,
  ⟨3326971,3626408⟩,
  ⟨3326923,3626365⟩,
  ⟨3326875,3626322⟩,
  ⟨3326827,3626278⟩,
  ⟨3326778,3626235⟩,
  ⟨3326730,3626192⟩,
  ⟨3326682,3626149⟩,
  ⟨3326634,3626105⟩,
  ⟨3326586,3626062⟩,
  ⟨3326538,3626019⟩,
  ⟨3326489,3625976⟩,
  ⟨3326441,3625932⟩,
  ⟨3326393,3625889⟩,
  ⟨3326345,3625846⟩,
  ⟨3326297,3625803⟩,
  ⟨3326249,3625760⟩,
  ⟨3326201,3625716⟩,
  ⟨3326153,3625673⟩,
  ⟨3326104,3625630⟩,
  ⟨3326056,3625587⟩,
  ⟨3326008,3625543⟩,
  ⟨3325960,3625500⟩,
  ⟨3325912,3625457⟩,
  ⟨3325864,3625414⟩
]

theorem screenA175400Block11936_11968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11936 screenA175400Boundary11968 screenA175400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11936 screenA175400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11968_12000 : List CellEndpoint := [
  ⟨3325816,3625371⟩,
  ⟨3325768,3625328⟩,
  ⟨3325720,3625284⟩,
  ⟨3325672,3625241⟩,
  ⟨3325623,3625198⟩,
  ⟨3325575,3625155⟩,
  ⟨3325527,3625112⟩,
  ⟨3325479,3625069⟩,
  ⟨3325431,3625025⟩,
  ⟨3325383,3624982⟩,
  ⟨3325335,3624939⟩,
  ⟨3325287,3624896⟩,
  ⟨3325239,3624853⟩,
  ⟨3325191,3624810⟩,
  ⟨3325143,3624766⟩,
  ⟨3325095,3624723⟩,
  ⟨3325047,3624680⟩,
  ⟨3324999,3624637⟩,
  ⟨3324951,3624594⟩,
  ⟨3324903,3624551⟩,
  ⟨3324855,3624508⟩,
  ⟨3324807,3624465⟩,
  ⟨3324758,3624421⟩,
  ⟨3324710,3624378⟩,
  ⟨3324662,3624335⟩,
  ⟨3324614,3624292⟩,
  ⟨3324566,3624249⟩,
  ⟨3324518,3624206⟩,
  ⟨3324470,3624163⟩,
  ⟨3324422,3624120⟩,
  ⟨3324374,3624077⟩,
  ⟨3324326,3624034⟩
]

theorem screenA175400Block11968_12000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11968 screenA175400Boundary12000 screenA175400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11968 screenA175400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12000_12032 : List CellEndpoint := [
  ⟨3324278,3623990⟩,
  ⟨3324230,3623947⟩,
  ⟨3324182,3623904⟩,
  ⟨3324134,3623861⟩,
  ⟨3324086,3623818⟩,
  ⟨3324038,3623775⟩,
  ⟨3323990,3623732⟩,
  ⟨3323942,3623689⟩,
  ⟨3323894,3623646⟩,
  ⟨3323846,3623603⟩,
  ⟨3323798,3623560⟩,
  ⟨3323751,3623517⟩,
  ⟨3323703,3623474⟩,
  ⟨3323655,3623431⟩,
  ⟨3323607,3623388⟩,
  ⟨3323559,3623345⟩,
  ⟨3323511,3623302⟩,
  ⟨3323463,3623259⟩,
  ⟨3323415,3623215⟩,
  ⟨3323367,3623172⟩,
  ⟨3323319,3623129⟩,
  ⟨3323271,3623086⟩,
  ⟨3323223,3623043⟩,
  ⟨3323175,3623000⟩,
  ⟨3323127,3622957⟩,
  ⟨3323079,3622914⟩,
  ⟨3323031,3622871⟩,
  ⟨3322983,3622828⟩,
  ⟨3322936,3622785⟩,
  ⟨3322888,3622742⟩,
  ⟨3322840,3622699⟩,
  ⟨3322792,3622656⟩
]

theorem screenA175400Block12000_12032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12000 screenA175400Boundary12032 screenA175400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12000 screenA175400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12032_12064 : List CellEndpoint := [
  ⟨3322744,3622613⟩,
  ⟨3322696,3622570⟩,
  ⟨3322648,3622527⟩,
  ⟨3322600,3622484⟩,
  ⟨3322552,3622442⟩,
  ⟨3322504,3622399⟩,
  ⟨3322457,3622356⟩,
  ⟨3322409,3622313⟩,
  ⟨3322361,3622270⟩,
  ⟨3322313,3622227⟩,
  ⟨3322265,3622184⟩,
  ⟨3322217,3622141⟩,
  ⟨3322169,3622098⟩,
  ⟨3322121,3622055⟩,
  ⟨3322074,3622012⟩,
  ⟨3322026,3621969⟩,
  ⟨3321978,3621926⟩,
  ⟨3321930,3621883⟩,
  ⟨3321882,3621840⟩,
  ⟨3321834,3621797⟩,
  ⟨3321787,3621754⟩,
  ⟨3321739,3621711⟩,
  ⟨3321691,3621669⟩,
  ⟨3321643,3621626⟩,
  ⟨3321595,3621583⟩,
  ⟨3321547,3621540⟩,
  ⟨3321500,3621497⟩,
  ⟨3321452,3621454⟩,
  ⟨3321404,3621411⟩,
  ⟨3321356,3621368⟩,
  ⟨3321308,3621325⟩,
  ⟨3321260,3621282⟩
]

theorem screenA175400Block12032_12064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12032 screenA175400Boundary12064 screenA175400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12032 screenA175400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12064_12096 : List CellEndpoint := [
  ⟨3321213,3621240⟩,
  ⟨3321165,3621197⟩,
  ⟨3321117,3621154⟩,
  ⟨3321069,3621111⟩,
  ⟨3321021,3621068⟩,
  ⟨3320974,3621025⟩,
  ⟨3320926,3620982⟩,
  ⟨3320878,3620939⟩,
  ⟨3320830,3620897⟩,
  ⟨3320782,3620854⟩,
  ⟨3320735,3620811⟩,
  ⟨3320687,3620768⟩,
  ⟨3320639,3620725⟩,
  ⟨3320591,3620682⟩,
  ⟨3320544,3620639⟩,
  ⟨3320496,3620597⟩,
  ⟨3320448,3620554⟩,
  ⟨3320400,3620511⟩,
  ⟨3320353,3620468⟩,
  ⟨3320305,3620425⟩,
  ⟨3320257,3620383⟩,
  ⟨3320209,3620340⟩,
  ⟨3320162,3620297⟩,
  ⟨3320114,3620254⟩,
  ⟨3320066,3620211⟩,
  ⟨3320018,3620168⟩,
  ⟨3319971,3620126⟩,
  ⟨3319923,3620083⟩,
  ⟨3319875,3620040⟩,
  ⟨3319828,3619997⟩,
  ⟨3319780,3619954⟩,
  ⟨3319732,3619912⟩
]

theorem screenA175400Block12064_12096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12064 screenA175400Boundary12096 screenA175400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12064 screenA175400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12096_12128 : List CellEndpoint := [
  ⟨3319684,3619869⟩,
  ⟨3319637,3619826⟩,
  ⟨3319589,3619783⟩,
  ⟨3319541,3619741⟩,
  ⟨3319494,3619698⟩,
  ⟨3319446,3619655⟩,
  ⟨3319398,3619612⟩,
  ⟨3319351,3619569⟩,
  ⟨3319303,3619527⟩,
  ⟨3319255,3619484⟩,
  ⟨3319207,3619441⟩,
  ⟨3319160,3619398⟩,
  ⟨3319112,3619356⟩,
  ⟨3319064,3619313⟩,
  ⟨3319017,3619270⟩,
  ⟨3318969,3619227⟩,
  ⟨3318922,3619185⟩,
  ⟨3318874,3619142⟩,
  ⟨3318826,3619099⟩,
  ⟨3318779,3619057⟩,
  ⟨3318731,3619014⟩,
  ⟨3318683,3618971⟩,
  ⟨3318636,3618928⟩,
  ⟨3318588,3618886⟩,
  ⟨3318540,3618843⟩,
  ⟨3318493,3618800⟩,
  ⟨3318445,3618758⟩,
  ⟨3318397,3618715⟩,
  ⟨3318350,3618672⟩,
  ⟨3318302,3618629⟩,
  ⟨3318255,3618587⟩,
  ⟨3318207,3618544⟩
]

theorem screenA175400Block12096_12128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12096 screenA175400Boundary12128 screenA175400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12096 screenA175400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12128_12160 : List CellEndpoint := [
  ⟨3318159,3618501⟩,
  ⟨3318112,3618459⟩,
  ⟨3318064,3618416⟩,
  ⟨3318017,3618373⟩,
  ⟨3317969,3618331⟩,
  ⟨3317921,3618288⟩,
  ⟨3317874,3618245⟩,
  ⟨3317826,3618203⟩,
  ⟨3317779,3618160⟩,
  ⟨3317731,3618117⟩,
  ⟨3317683,3618075⟩,
  ⟨3317636,3618032⟩,
  ⟨3317588,3617989⟩,
  ⟨3317541,3617947⟩,
  ⟨3317493,3617904⟩,
  ⟨3317446,3617861⟩,
  ⟨3317398,3617819⟩,
  ⟨3317350,3617776⟩,
  ⟨3317303,3617734⟩,
  ⟨3317255,3617691⟩,
  ⟨3317208,3617648⟩,
  ⟨3317160,3617606⟩,
  ⟨3317113,3617563⟩,
  ⟨3317065,3617520⟩,
  ⟨3317018,3617478⟩,
  ⟨3316970,3617435⟩,
  ⟨3316922,3617393⟩,
  ⟨3316875,3617350⟩,
  ⟨3316827,3617307⟩,
  ⟨3316780,3617265⟩,
  ⟨3316732,3617222⟩,
  ⟨3316685,3617180⟩
]

theorem screenA175400Block12128_12160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12128 screenA175400Boundary12160 screenA175400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12128 screenA175400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12160_12192 : List CellEndpoint := [
  ⟨3316637,3617137⟩,
  ⟨3316590,3617094⟩,
  ⟨3316542,3617052⟩,
  ⟨3316495,3617009⟩,
  ⟨3316447,3616967⟩,
  ⟨3316400,3616924⟩,
  ⟨3316352,3616882⟩,
  ⟨3316305,3616839⟩,
  ⟨3316257,3616796⟩,
  ⟨3316210,3616754⟩,
  ⟨3316162,3616711⟩,
  ⟨3316115,3616669⟩,
  ⟨3316067,3616626⟩,
  ⟨3316020,3616584⟩,
  ⟨3315972,3616541⟩,
  ⟨3315925,3616499⟩,
  ⟨3315877,3616456⟩,
  ⟨3315830,3616413⟩,
  ⟨3315782,3616371⟩,
  ⟨3315735,3616328⟩,
  ⟨3315688,3616286⟩,
  ⟨3315640,3616243⟩,
  ⟨3315593,3616201⟩,
  ⟨3315545,3616158⟩,
  ⟨3315498,3616116⟩,
  ⟨3315450,3616073⟩,
  ⟨3315403,3616031⟩,
  ⟨3315355,3615988⟩,
  ⟨3315308,3615946⟩,
  ⟨3315261,3615903⟩,
  ⟨3315213,3615861⟩,
  ⟨3315166,3615818⟩
]

theorem screenA175400Block12160_12192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12160 screenA175400Boundary12192 screenA175400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12160 screenA175400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12192_12224 : List CellEndpoint := [
  ⟨3315118,3615776⟩,
  ⟨3315071,3615733⟩,
  ⟨3315023,3615691⟩,
  ⟨3314976,3615648⟩,
  ⟨3314929,3615606⟩,
  ⟨3314881,3615563⟩,
  ⟨3314834,3615521⟩,
  ⟨3314786,3615478⟩,
  ⟨3314739,3615436⟩,
  ⟨3314692,3615393⟩,
  ⟨3314644,3615351⟩,
  ⟨3314597,3615309⟩,
  ⟨3314549,3615266⟩,
  ⟨3314502,3615224⟩,
  ⟨3314455,3615181⟩,
  ⟨3314407,3615139⟩,
  ⟨3314360,3615096⟩,
  ⟨3314313,3615054⟩,
  ⟨3314265,3615011⟩,
  ⟨3314218,3614969⟩,
  ⟨3314170,3614927⟩,
  ⟨3314123,3614884⟩,
  ⟨3314076,3614842⟩,
  ⟨3314028,3614799⟩,
  ⟨3313981,3614757⟩,
  ⟨3313934,3614714⟩,
  ⟨3313886,3614672⟩,
  ⟨3313839,3614630⟩,
  ⟨3313792,3614587⟩,
  ⟨3313744,3614545⟩,
  ⟨3313697,3614502⟩,
  ⟨3313650,3614460⟩
]

theorem screenA175400Block12192_12224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12192 screenA175400Boundary12224 screenA175400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12192 screenA175400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12224_12256 : List CellEndpoint := [
  ⟨3313602,3614418⟩,
  ⟨3313555,3614375⟩,
  ⟨3313508,3614333⟩,
  ⟨3313460,3614290⟩,
  ⟨3313413,3614248⟩,
  ⟨3313366,3614206⟩,
  ⟨3313318,3614163⟩,
  ⟨3313271,3614121⟩,
  ⟨3313224,3614079⟩,
  ⟨3313177,3614036⟩,
  ⟨3313129,3613994⟩,
  ⟨3313082,3613951⟩,
  ⟨3313035,3613909⟩,
  ⟨3312987,3613867⟩,
  ⟨3312940,3613824⟩,
  ⟨3312893,3613782⟩,
  ⟨3312846,3613740⟩,
  ⟨3312798,3613697⟩,
  ⟨3312751,3613655⟩,
  ⟨3312704,3613613⟩,
  ⟨3312657,3613570⟩,
  ⟨3312609,3613528⟩,
  ⟨3312562,3613486⟩,
  ⟨3312515,3613443⟩,
  ⟨3312468,3613401⟩,
  ⟨3312420,3613359⟩,
  ⟨3312373,3613316⟩,
  ⟨3312326,3613274⟩,
  ⟨3312279,3613232⟩,
  ⟨3312231,3613190⟩,
  ⟨3312184,3613147⟩,
  ⟨3312137,3613105⟩
]

theorem screenA175400Block12224_12256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12224 screenA175400Boundary12256 screenA175400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12224 screenA175400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12256_12288 : List CellEndpoint := [
  ⟨3312090,3613063⟩,
  ⟨3312042,3613020⟩,
  ⟨3311995,3612978⟩,
  ⟨3311948,3612936⟩,
  ⟨3311901,3612893⟩,
  ⟨3311854,3612851⟩,
  ⟨3311806,3612809⟩,
  ⟨3311759,3612767⟩,
  ⟨3311712,3612724⟩,
  ⟨3311665,3612682⟩,
  ⟨3311617,3612640⟩,
  ⟨3311570,3612598⟩,
  ⟨3311523,3612555⟩,
  ⟨3311476,3612513⟩,
  ⟨3311429,3612471⟩,
  ⟨3311382,3612429⟩,
  ⟨3311334,3612386⟩,
  ⟨3311287,3612344⟩,
  ⟨3311240,3612302⟩,
  ⟨3311193,3612260⟩,
  ⟨3311146,3612217⟩,
  ⟨3311098,3612175⟩,
  ⟨3311051,3612133⟩,
  ⟨3311004,3612091⟩,
  ⟨3310957,3612048⟩,
  ⟨3310910,3612006⟩,
  ⟨3310863,3611964⟩,
  ⟨3310815,3611922⟩,
  ⟨3310768,3611879⟩,
  ⟨3310721,3611837⟩,
  ⟨3310674,3611795⟩,
  ⟨3310627,3611753⟩
]

theorem screenA175400Block12256_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12256 screenA175400Boundary12288 screenA175400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12256 screenA175400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11776_11840 : List CellEndpoint := screenA175400Rows11776_11808++screenA175400Rows11808_11840
theorem screenA175400Block11776_11840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11776 screenA175400Boundary11840 screenA175400Rows11776_11840 :=
  screenA175400Block11776_11808.append screenA175400Block11808_11840

def screenA175400Rows11840_11904 : List CellEndpoint := screenA175400Rows11840_11872++screenA175400Rows11872_11904
theorem screenA175400Block11840_11904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11840 screenA175400Boundary11904 screenA175400Rows11840_11904 :=
  screenA175400Block11840_11872.append screenA175400Block11872_11904

def screenA175400Rows11776_11904 : List CellEndpoint := screenA175400Rows11776_11840++screenA175400Rows11840_11904
theorem screenA175400Block11776_11904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11776 screenA175400Boundary11904 screenA175400Rows11776_11904 :=
  screenA175400Block11776_11840.append screenA175400Block11840_11904

def screenA175400Rows11904_11968 : List CellEndpoint := screenA175400Rows11904_11936++screenA175400Rows11936_11968
theorem screenA175400Block11904_11968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11904 screenA175400Boundary11968 screenA175400Rows11904_11968 :=
  screenA175400Block11904_11936.append screenA175400Block11936_11968

def screenA175400Rows11968_12032 : List CellEndpoint := screenA175400Rows11968_12000++screenA175400Rows12000_12032
theorem screenA175400Block11968_12032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11968 screenA175400Boundary12032 screenA175400Rows11968_12032 :=
  screenA175400Block11968_12000.append screenA175400Block12000_12032

def screenA175400Rows11904_12032 : List CellEndpoint := screenA175400Rows11904_11968++screenA175400Rows11968_12032
theorem screenA175400Block11904_12032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11904 screenA175400Boundary12032 screenA175400Rows11904_12032 :=
  screenA175400Block11904_11968.append screenA175400Block11968_12032

def screenA175400Rows11776_12032 : List CellEndpoint := screenA175400Rows11776_11904++screenA175400Rows11904_12032
theorem screenA175400Block11776_12032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11776 screenA175400Boundary12032 screenA175400Rows11776_12032 :=
  screenA175400Block11776_11904.append screenA175400Block11904_12032

def screenA175400Rows12032_12096 : List CellEndpoint := screenA175400Rows12032_12064++screenA175400Rows12064_12096
theorem screenA175400Block12032_12096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12032 screenA175400Boundary12096 screenA175400Rows12032_12096 :=
  screenA175400Block12032_12064.append screenA175400Block12064_12096

def screenA175400Rows12096_12160 : List CellEndpoint := screenA175400Rows12096_12128++screenA175400Rows12128_12160
theorem screenA175400Block12096_12160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12096 screenA175400Boundary12160 screenA175400Rows12096_12160 :=
  screenA175400Block12096_12128.append screenA175400Block12128_12160

def screenA175400Rows12032_12160 : List CellEndpoint := screenA175400Rows12032_12096++screenA175400Rows12096_12160
theorem screenA175400Block12032_12160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12032 screenA175400Boundary12160 screenA175400Rows12032_12160 :=
  screenA175400Block12032_12096.append screenA175400Block12096_12160

def screenA175400Rows12160_12224 : List CellEndpoint := screenA175400Rows12160_12192++screenA175400Rows12192_12224
theorem screenA175400Block12160_12224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12160 screenA175400Boundary12224 screenA175400Rows12160_12224 :=
  screenA175400Block12160_12192.append screenA175400Block12192_12224

def screenA175400Rows12224_12288 : List CellEndpoint := screenA175400Rows12224_12256++screenA175400Rows12256_12288
theorem screenA175400Block12224_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12224 screenA175400Boundary12288 screenA175400Rows12224_12288 :=
  screenA175400Block12224_12256.append screenA175400Block12256_12288

def screenA175400Rows12160_12288 : List CellEndpoint := screenA175400Rows12160_12224++screenA175400Rows12224_12288
theorem screenA175400Block12160_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12160 screenA175400Boundary12288 screenA175400Rows12160_12288 :=
  screenA175400Block12160_12224.append screenA175400Block12224_12288

def screenA175400Rows12032_12288 : List CellEndpoint := screenA175400Rows12032_12160++screenA175400Rows12160_12288
theorem screenA175400Block12032_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12032 screenA175400Boundary12288 screenA175400Rows12032_12288 :=
  screenA175400Block12032_12160.append screenA175400Block12160_12288

def screenA175400Rows11776_12288 : List CellEndpoint := screenA175400Rows11776_12032++screenA175400Rows12032_12288
theorem screenA175400Block11776_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11776 screenA175400Boundary12288 screenA175400Rows11776_12288 :=
  screenA175400Block11776_12032.append screenA175400Block12032_12288

end V8.RealModel.ScreenGrid
