import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows11264_11296 : List CellEndpoint := [
  ⟨3360470,3656584⟩,
  ⟨3360419,3656538⟩,
  ⟨3360369,3656493⟩,
  ⟨3360319,3656447⟩,
  ⟨3360268,3656402⟩,
  ⟨3360218,3656356⟩,
  ⟨3360167,3656311⟩,
  ⟨3360117,3656265⟩,
  ⟨3360067,3656220⟩,
  ⟨3360016,3656174⟩,
  ⟨3359966,3656129⟩,
  ⟨3359916,3656083⟩,
  ⟨3359865,3656038⟩,
  ⟨3359815,3655992⟩,
  ⟨3359765,3655947⟩,
  ⟨3359714,3655901⟩,
  ⟨3359664,3655856⟩,
  ⟨3359614,3655810⟩,
  ⟨3359563,3655765⟩,
  ⟨3359513,3655719⟩,
  ⟨3359462,3655674⟩,
  ⟨3359412,3655628⟩,
  ⟨3359362,3655583⟩,
  ⟨3359312,3655537⟩,
  ⟨3359261,3655492⟩,
  ⟨3359211,3655447⟩,
  ⟨3359161,3655401⟩,
  ⟨3359110,3655356⟩,
  ⟨3359060,3655310⟩,
  ⟨3359010,3655265⟩,
  ⟨3358959,3655219⟩,
  ⟨3358909,3655174⟩
]

theorem screenA175400Block11264_11296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary11296 screenA175400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11264 screenA175400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11296_11328 : List CellEndpoint := [
  ⟨3358859,3655128⟩,
  ⟨3358808,3655083⟩,
  ⟨3358758,3655038⟩,
  ⟨3358708,3654992⟩,
  ⟨3358658,3654947⟩,
  ⟨3358607,3654901⟩,
  ⟨3358557,3654856⟩,
  ⟨3358507,3654811⟩,
  ⟨3358456,3654765⟩,
  ⟨3358406,3654720⟩,
  ⟨3358356,3654674⟩,
  ⟨3358306,3654629⟩,
  ⟨3358255,3654584⟩,
  ⟨3358205,3654538⟩,
  ⟨3358155,3654493⟩,
  ⟨3358105,3654448⟩,
  ⟨3358054,3654402⟩,
  ⟨3358004,3654357⟩,
  ⟨3357954,3654311⟩,
  ⟨3357904,3654266⟩,
  ⟨3357854,3654221⟩,
  ⟨3357803,3654175⟩,
  ⟨3357753,3654130⟩,
  ⟨3357703,3654085⟩,
  ⟨3357653,3654039⟩,
  ⟨3357603,3653994⟩,
  ⟨3357552,3653949⟩,
  ⟨3357502,3653903⟩,
  ⟨3357452,3653858⟩,
  ⟨3357402,3653813⟩,
  ⟨3357352,3653767⟩,
  ⟨3357301,3653722⟩
]

theorem screenA175400Block11296_11328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11296 screenA175400Boundary11328 screenA175400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11296 screenA175400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11328_11360 : List CellEndpoint := [
  ⟨3357251,3653677⟩,
  ⟨3357201,3653631⟩,
  ⟨3357151,3653586⟩,
  ⟨3357101,3653541⟩,
  ⟨3357051,3653496⟩,
  ⟨3357000,3653450⟩,
  ⟨3356950,3653405⟩,
  ⟨3356900,3653360⟩,
  ⟨3356850,3653314⟩,
  ⟨3356800,3653269⟩,
  ⟨3356750,3653224⟩,
  ⟨3356699,3653179⟩,
  ⟨3356649,3653133⟩,
  ⟨3356599,3653088⟩,
  ⟨3356549,3653043⟩,
  ⟨3356499,3652997⟩,
  ⟨3356449,3652952⟩,
  ⟨3356399,3652907⟩,
  ⟨3356349,3652862⟩,
  ⟨3356298,3652816⟩,
  ⟨3356248,3652771⟩,
  ⟨3356198,3652726⟩,
  ⟨3356148,3652681⟩,
  ⟨3356098,3652636⟩,
  ⟨3356048,3652590⟩,
  ⟨3355998,3652545⟩,
  ⟨3355948,3652500⟩,
  ⟨3355898,3652455⟩,
  ⟨3355848,3652409⟩,
  ⟨3355798,3652364⟩,
  ⟨3355747,3652319⟩,
  ⟨3355697,3652274⟩
]

theorem screenA175400Block11328_11360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11328 screenA175400Boundary11360 screenA175400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11328 screenA175400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11360_11392 : List CellEndpoint := [
  ⟨3355647,3652229⟩,
  ⟨3355597,3652183⟩,
  ⟨3355547,3652138⟩,
  ⟨3355497,3652093⟩,
  ⟨3355447,3652048⟩,
  ⟨3355397,3652003⟩,
  ⟨3355347,3651958⟩,
  ⟨3355297,3651912⟩,
  ⟨3355247,3651867⟩,
  ⟨3355197,3651822⟩,
  ⟨3355147,3651777⟩,
  ⟨3355097,3651732⟩,
  ⟨3355047,3651687⟩,
  ⟨3354997,3651641⟩,
  ⟨3354947,3651596⟩,
  ⟨3354897,3651551⟩,
  ⟨3354847,3651506⟩,
  ⟨3354797,3651461⟩,
  ⟨3354747,3651416⟩,
  ⟨3354697,3651370⟩,
  ⟨3354647,3651325⟩,
  ⟨3354597,3651280⟩,
  ⟨3354547,3651235⟩,
  ⟨3354497,3651190⟩,
  ⟨3354447,3651145⟩,
  ⟨3354397,3651100⟩,
  ⟨3354347,3651055⟩,
  ⟨3354297,3651010⟩,
  ⟨3354247,3650964⟩,
  ⟨3354197,3650919⟩,
  ⟨3354147,3650874⟩,
  ⟨3354097,3650829⟩
]

theorem screenA175400Block11360_11392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11360 screenA175400Boundary11392 screenA175400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11360 screenA175400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11392_11424 : List CellEndpoint := [
  ⟨3354047,3650784⟩,
  ⟨3353997,3650739⟩,
  ⟨3353947,3650694⟩,
  ⟨3353897,3650649⟩,
  ⟨3353847,3650604⟩,
  ⟨3353797,3650559⟩,
  ⟨3353747,3650514⟩,
  ⟨3353697,3650469⟩,
  ⟨3353648,3650423⟩,
  ⟨3353598,3650378⟩,
  ⟨3353548,3650333⟩,
  ⟨3353498,3650288⟩,
  ⟨3353448,3650243⟩,
  ⟨3353398,3650198⟩,
  ⟨3353348,3650153⟩,
  ⟨3353298,3650108⟩,
  ⟨3353248,3650063⟩,
  ⟨3353198,3650018⟩,
  ⟨3353148,3649973⟩,
  ⟨3353099,3649928⟩,
  ⟨3353049,3649883⟩,
  ⟨3352999,3649838⟩,
  ⟨3352949,3649793⟩,
  ⟨3352899,3649748⟩,
  ⟨3352849,3649703⟩,
  ⟨3352799,3649658⟩,
  ⟨3352749,3649613⟩,
  ⟨3352699,3649568⟩,
  ⟨3352650,3649523⟩,
  ⟨3352600,3649478⟩,
  ⟨3352550,3649433⟩,
  ⟨3352500,3649388⟩
]

theorem screenA175400Block11392_11424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11392 screenA175400Boundary11424 screenA175400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11392 screenA175400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11424_11456 : List CellEndpoint := [
  ⟨3352450,3649343⟩,
  ⟨3352400,3649298⟩,
  ⟨3352350,3649253⟩,
  ⟨3352301,3649208⟩,
  ⟨3352251,3649163⟩,
  ⟨3352201,3649118⟩,
  ⟨3352151,3649073⟩,
  ⟨3352101,3649028⟩,
  ⟨3352051,3648983⟩,
  ⟨3352002,3648938⟩,
  ⟨3351952,3648893⟩,
  ⟨3351902,3648849⟩,
  ⟨3351852,3648804⟩,
  ⟨3351802,3648759⟩,
  ⟨3351753,3648714⟩,
  ⟨3351703,3648669⟩,
  ⟨3351653,3648624⟩,
  ⟨3351603,3648579⟩,
  ⟨3351553,3648534⟩,
  ⟨3351504,3648489⟩,
  ⟨3351454,3648444⟩,
  ⟨3351404,3648399⟩,
  ⟨3351354,3648354⟩,
  ⟨3351304,3648310⟩,
  ⟨3351255,3648265⟩,
  ⟨3351205,3648220⟩,
  ⟨3351155,3648175⟩,
  ⟨3351105,3648130⟩,
  ⟨3351056,3648085⟩,
  ⟨3351006,3648040⟩,
  ⟨3350956,3647995⟩,
  ⟨3350906,3647950⟩
]

theorem screenA175400Block11424_11456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11424 screenA175400Boundary11456 screenA175400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11424 screenA175400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11456_11488 : List CellEndpoint := [
  ⟨3350857,3647906⟩,
  ⟨3350807,3647861⟩,
  ⟨3350757,3647816⟩,
  ⟨3350707,3647771⟩,
  ⟨3350658,3647726⟩,
  ⟨3350608,3647681⟩,
  ⟨3350558,3647636⟩,
  ⟨3350508,3647592⟩,
  ⟨3350459,3647547⟩,
  ⟨3350409,3647502⟩,
  ⟨3350359,3647457⟩,
  ⟨3350310,3647412⟩,
  ⟨3350260,3647367⟩,
  ⟨3350210,3647323⟩,
  ⟨3350161,3647278⟩,
  ⟨3350111,3647233⟩,
  ⟨3350061,3647188⟩,
  ⟨3350011,3647143⟩,
  ⟨3349962,3647099⟩,
  ⟨3349912,3647054⟩,
  ⟨3349862,3647009⟩,
  ⟨3349813,3646964⟩,
  ⟨3349763,3646919⟩,
  ⟨3349713,3646875⟩,
  ⟨3349664,3646830⟩,
  ⟨3349614,3646785⟩,
  ⟨3349564,3646740⟩,
  ⟨3349515,3646695⟩,
  ⟨3349465,3646651⟩,
  ⟨3349415,3646606⟩,
  ⟨3349366,3646561⟩,
  ⟨3349316,3646516⟩
]

theorem screenA175400Block11456_11488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11456 screenA175400Boundary11488 screenA175400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11456 screenA175400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11488_11520 : List CellEndpoint := [
  ⟨3349267,3646472⟩,
  ⟨3349217,3646427⟩,
  ⟨3349167,3646382⟩,
  ⟨3349118,3646337⟩,
  ⟨3349068,3646293⟩,
  ⟨3349018,3646248⟩,
  ⟨3348969,3646203⟩,
  ⟨3348919,3646158⟩,
  ⟨3348870,3646114⟩,
  ⟨3348820,3646069⟩,
  ⟨3348770,3646024⟩,
  ⟨3348721,3645979⟩,
  ⟨3348671,3645935⟩,
  ⟨3348622,3645890⟩,
  ⟨3348572,3645845⟩,
  ⟨3348522,3645801⟩,
  ⟨3348473,3645756⟩,
  ⟨3348423,3645711⟩,
  ⟨3348374,3645667⟩,
  ⟨3348324,3645622⟩,
  ⟨3348275,3645577⟩,
  ⟨3348225,3645532⟩,
  ⟨3348175,3645488⟩,
  ⟨3348126,3645443⟩,
  ⟨3348076,3645398⟩,
  ⟨3348027,3645354⟩,
  ⟨3347977,3645309⟩,
  ⟨3347928,3645264⟩,
  ⟨3347878,3645220⟩,
  ⟨3347829,3645175⟩,
  ⟨3347779,3645130⟩,
  ⟨3347730,3645086⟩
]

theorem screenA175400Block11488_11520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11488 screenA175400Boundary11520 screenA175400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11488 screenA175400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11520_11552 : List CellEndpoint := [
  ⟨3347680,3645041⟩,
  ⟨3347630,3644996⟩,
  ⟨3347581,3644952⟩,
  ⟨3347531,3644907⟩,
  ⟨3347482,3644863⟩,
  ⟨3347432,3644818⟩,
  ⟨3347383,3644773⟩,
  ⟨3347333,3644729⟩,
  ⟨3347284,3644684⟩,
  ⟨3347234,3644639⟩,
  ⟨3347185,3644595⟩,
  ⟨3347135,3644550⟩,
  ⟨3347086,3644506⟩,
  ⟨3347036,3644461⟩,
  ⟨3346987,3644416⟩,
  ⟨3346937,3644372⟩,
  ⟨3346888,3644327⟩,
  ⟨3346839,3644283⟩,
  ⟨3346789,3644238⟩,
  ⟨3346740,3644193⟩,
  ⟨3346690,3644149⟩,
  ⟨3346641,3644104⟩,
  ⟨3346591,3644060⟩,
  ⟨3346542,3644015⟩,
  ⟨3346492,3643971⟩,
  ⟨3346443,3643926⟩,
  ⟨3346393,3643881⟩,
  ⟨3346344,3643837⟩,
  ⟨3346295,3643792⟩,
  ⟨3346245,3643748⟩,
  ⟨3346196,3643703⟩,
  ⟨3346146,3643659⟩
]

theorem screenA175400Block11520_11552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11520 screenA175400Boundary11552 screenA175400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11520 screenA175400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11552_11584 : List CellEndpoint := [
  ⟨3346097,3643614⟩,
  ⟨3346047,3643570⟩,
  ⟨3345998,3643525⟩,
  ⟨3345949,3643480⟩,
  ⟨3345899,3643436⟩,
  ⟨3345850,3643391⟩,
  ⟨3345800,3643347⟩,
  ⟨3345751,3643302⟩,
  ⟨3345702,3643258⟩,
  ⟨3345652,3643213⟩,
  ⟨3345603,3643169⟩,
  ⟨3345553,3643124⟩,
  ⟨3345504,3643080⟩,
  ⟨3345455,3643035⟩,
  ⟨3345405,3642991⟩,
  ⟨3345356,3642946⟩,
  ⟨3345306,3642902⟩,
  ⟨3345257,3642857⟩,
  ⟨3345208,3642813⟩,
  ⟨3345158,3642768⟩,
  ⟨3345109,3642724⟩,
  ⟨3345060,3642679⟩,
  ⟨3345010,3642635⟩,
  ⟨3344961,3642591⟩,
  ⟨3344912,3642546⟩,
  ⟨3344862,3642502⟩,
  ⟨3344813,3642457⟩,
  ⟨3344763,3642413⟩,
  ⟨3344714,3642368⟩,
  ⟨3344665,3642324⟩,
  ⟨3344615,3642279⟩,
  ⟨3344566,3642235⟩
]

theorem screenA175400Block11552_11584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11552 screenA175400Boundary11584 screenA175400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11552 screenA175400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11584_11616 : List CellEndpoint := [
  ⟨3344517,3642191⟩,
  ⟨3344468,3642146⟩,
  ⟨3344418,3642102⟩,
  ⟨3344369,3642057⟩,
  ⟨3344320,3642013⟩,
  ⟨3344270,3641968⟩,
  ⟨3344221,3641924⟩,
  ⟨3344172,3641880⟩,
  ⟨3344122,3641835⟩,
  ⟨3344073,3641791⟩,
  ⟨3344024,3641746⟩,
  ⟨3343975,3641702⟩,
  ⟨3343925,3641658⟩,
  ⟨3343876,3641613⟩,
  ⟨3343827,3641569⟩,
  ⟨3343777,3641524⟩,
  ⟨3343728,3641480⟩,
  ⟨3343679,3641436⟩,
  ⟨3343630,3641391⟩,
  ⟨3343580,3641347⟩,
  ⟨3343531,3641303⟩,
  ⟨3343482,3641258⟩,
  ⟨3343433,3641214⟩,
  ⟨3343383,3641169⟩,
  ⟨3343334,3641125⟩,
  ⟨3343285,3641081⟩,
  ⟨3343236,3641036⟩,
  ⟨3343186,3640992⟩,
  ⟨3343137,3640948⟩,
  ⟨3343088,3640903⟩,
  ⟨3343039,3640859⟩,
  ⟨3342990,3640815⟩
]

theorem screenA175400Block11584_11616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11584 screenA175400Boundary11616 screenA175400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11584 screenA175400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11616_11648 : List CellEndpoint := [
  ⟨3342940,3640770⟩,
  ⟨3342891,3640726⟩,
  ⟨3342842,3640682⟩,
  ⟨3342793,3640637⟩,
  ⟨3342744,3640593⟩,
  ⟨3342694,3640549⟩,
  ⟨3342645,3640505⟩,
  ⟨3342596,3640460⟩,
  ⟨3342547,3640416⟩,
  ⟨3342498,3640372⟩,
  ⟨3342448,3640327⟩,
  ⟨3342399,3640283⟩,
  ⟨3342350,3640239⟩,
  ⟨3342301,3640194⟩,
  ⟨3342252,3640150⟩,
  ⟨3342203,3640106⟩,
  ⟨3342153,3640062⟩,
  ⟨3342104,3640017⟩,
  ⟨3342055,3639973⟩,
  ⟨3342006,3639929⟩,
  ⟨3341957,3639885⟩,
  ⟨3341908,3639840⟩,
  ⟨3341859,3639796⟩,
  ⟨3341809,3639752⟩,
  ⟨3341760,3639708⟩,
  ⟨3341711,3639663⟩,
  ⟨3341662,3639619⟩,
  ⟨3341613,3639575⟩,
  ⟨3341564,3639531⟩,
  ⟨3341515,3639486⟩,
  ⟨3341466,3639442⟩,
  ⟨3341416,3639398⟩
]

theorem screenA175400Block11616_11648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11616 screenA175400Boundary11648 screenA175400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11616 screenA175400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11648_11680 : List CellEndpoint := [
  ⟨3341367,3639354⟩,
  ⟨3341318,3639309⟩,
  ⟨3341269,3639265⟩,
  ⟨3341220,3639221⟩,
  ⟨3341171,3639177⟩,
  ⟨3341122,3639133⟩,
  ⟨3341073,3639088⟩,
  ⟨3341024,3639044⟩,
  ⟨3340975,3639000⟩,
  ⟨3340926,3638956⟩,
  ⟨3340876,3638912⟩,
  ⟨3340827,3638868⟩,
  ⟨3340778,3638823⟩,
  ⟨3340729,3638779⟩,
  ⟨3340680,3638735⟩,
  ⟨3340631,3638691⟩,
  ⟨3340582,3638647⟩,
  ⟨3340533,3638602⟩,
  ⟨3340484,3638558⟩,
  ⟨3340435,3638514⟩,
  ⟨3340386,3638470⟩,
  ⟨3340337,3638426⟩,
  ⟨3340288,3638382⟩,
  ⟨3340239,3638338⟩,
  ⟨3340190,3638293⟩,
  ⟨3340141,3638249⟩,
  ⟨3340092,3638205⟩,
  ⟨3340043,3638161⟩,
  ⟨3339994,3638117⟩,
  ⟨3339945,3638073⟩,
  ⟨3339896,3638029⟩,
  ⟨3339847,3637985⟩
]

theorem screenA175400Block11648_11680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11648 screenA175400Boundary11680 screenA175400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11648 screenA175400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11680_11712 : List CellEndpoint := [
  ⟨3339797,3637940⟩,
  ⟨3339748,3637896⟩,
  ⟨3339699,3637852⟩,
  ⟨3339650,3637808⟩,
  ⟨3339601,3637764⟩,
  ⟨3339553,3637720⟩,
  ⟨3339504,3637676⟩,
  ⟨3339455,3637632⟩,
  ⟨3339406,3637588⟩,
  ⟨3339357,3637544⟩,
  ⟨3339308,3637499⟩,
  ⟨3339259,3637455⟩,
  ⟨3339210,3637411⟩,
  ⟨3339161,3637367⟩,
  ⟨3339112,3637323⟩,
  ⟨3339063,3637279⟩,
  ⟨3339014,3637235⟩,
  ⟨3338965,3637191⟩,
  ⟨3338916,3637147⟩,
  ⟨3338867,3637103⟩,
  ⟨3338818,3637059⟩,
  ⟨3338769,3637015⟩,
  ⟨3338720,3636971⟩,
  ⟨3338671,3636927⟩,
  ⟨3338622,3636883⟩,
  ⟨3338573,3636839⟩,
  ⟨3338524,3636795⟩,
  ⟨3338476,3636751⟩,
  ⟨3338427,3636707⟩,
  ⟨3338378,3636663⟩,
  ⟨3338329,3636618⟩,
  ⟨3338280,3636574⟩
]

theorem screenA175400Block11680_11712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11680 screenA175400Boundary11712 screenA175400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11680 screenA175400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11712_11744 : List CellEndpoint := [
  ⟨3338231,3636530⟩,
  ⟨3338182,3636486⟩,
  ⟨3338133,3636442⟩,
  ⟨3338084,3636398⟩,
  ⟨3338035,3636354⟩,
  ⟨3337987,3636310⟩,
  ⟨3337938,3636266⟩,
  ⟨3337889,3636223⟩,
  ⟨3337840,3636179⟩,
  ⟨3337791,3636135⟩,
  ⟨3337742,3636091⟩,
  ⟨3337693,3636047⟩,
  ⟨3337644,3636003⟩,
  ⟨3337596,3635959⟩,
  ⟨3337547,3635915⟩,
  ⟨3337498,3635871⟩,
  ⟨3337449,3635827⟩,
  ⟨3337400,3635783⟩,
  ⟨3337351,3635739⟩,
  ⟨3337302,3635695⟩,
  ⟨3337254,3635651⟩,
  ⟨3337205,3635607⟩,
  ⟨3337156,3635563⟩,
  ⟨3337107,3635519⟩,
  ⟨3337058,3635475⟩,
  ⟨3337009,3635431⟩,
  ⟨3336961,3635387⟩,
  ⟨3336912,3635343⟩,
  ⟨3336863,3635300⟩,
  ⟨3336814,3635256⟩,
  ⟨3336765,3635212⟩,
  ⟨3336717,3635168⟩
]

theorem screenA175400Block11712_11744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11712 screenA175400Boundary11744 screenA175400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11712 screenA175400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11744_11776 : List CellEndpoint := [
  ⟨3336668,3635124⟩,
  ⟨3336619,3635080⟩,
  ⟨3336570,3635036⟩,
  ⟨3336521,3634992⟩,
  ⟨3336473,3634948⟩,
  ⟨3336424,3634904⟩,
  ⟨3336375,3634861⟩,
  ⟨3336326,3634817⟩,
  ⟨3336277,3634773⟩,
  ⟨3336229,3634729⟩,
  ⟨3336180,3634685⟩,
  ⟨3336131,3634641⟩,
  ⟨3336082,3634597⟩,
  ⟨3336034,3634553⟩,
  ⟨3335985,3634510⟩,
  ⟨3335936,3634466⟩,
  ⟨3335887,3634422⟩,
  ⟨3335839,3634378⟩,
  ⟨3335790,3634334⟩,
  ⟨3335741,3634290⟩,
  ⟨3335692,3634247⟩,
  ⟨3335644,3634203⟩,
  ⟨3335595,3634159⟩,
  ⟨3335546,3634115⟩,
  ⟨3335497,3634071⟩,
  ⟨3335449,3634027⟩,
  ⟨3335400,3633984⟩,
  ⟨3335351,3633940⟩,
  ⟨3335303,3633896⟩,
  ⟨3335254,3633852⟩,
  ⟨3335205,3633808⟩,
  ⟨3335157,3633765⟩
]

theorem screenA175400Block11744_11776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11744 screenA175400Boundary11776 screenA175400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11744 screenA175400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11264_11328 : List CellEndpoint := screenA175400Rows11264_11296++screenA175400Rows11296_11328
theorem screenA175400Block11264_11328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary11328 screenA175400Rows11264_11328 :=
  screenA175400Block11264_11296.append screenA175400Block11296_11328

def screenA175400Rows11328_11392 : List CellEndpoint := screenA175400Rows11328_11360++screenA175400Rows11360_11392
theorem screenA175400Block11328_11392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11328 screenA175400Boundary11392 screenA175400Rows11328_11392 :=
  screenA175400Block11328_11360.append screenA175400Block11360_11392

def screenA175400Rows11264_11392 : List CellEndpoint := screenA175400Rows11264_11328++screenA175400Rows11328_11392
theorem screenA175400Block11264_11392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary11392 screenA175400Rows11264_11392 :=
  screenA175400Block11264_11328.append screenA175400Block11328_11392

def screenA175400Rows11392_11456 : List CellEndpoint := screenA175400Rows11392_11424++screenA175400Rows11424_11456
theorem screenA175400Block11392_11456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11392 screenA175400Boundary11456 screenA175400Rows11392_11456 :=
  screenA175400Block11392_11424.append screenA175400Block11424_11456

def screenA175400Rows11456_11520 : List CellEndpoint := screenA175400Rows11456_11488++screenA175400Rows11488_11520
theorem screenA175400Block11456_11520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11456 screenA175400Boundary11520 screenA175400Rows11456_11520 :=
  screenA175400Block11456_11488.append screenA175400Block11488_11520

def screenA175400Rows11392_11520 : List CellEndpoint := screenA175400Rows11392_11456++screenA175400Rows11456_11520
theorem screenA175400Block11392_11520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11392 screenA175400Boundary11520 screenA175400Rows11392_11520 :=
  screenA175400Block11392_11456.append screenA175400Block11456_11520

def screenA175400Rows11264_11520 : List CellEndpoint := screenA175400Rows11264_11392++screenA175400Rows11392_11520
theorem screenA175400Block11264_11520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary11520 screenA175400Rows11264_11520 :=
  screenA175400Block11264_11392.append screenA175400Block11392_11520

def screenA175400Rows11520_11584 : List CellEndpoint := screenA175400Rows11520_11552++screenA175400Rows11552_11584
theorem screenA175400Block11520_11584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11520 screenA175400Boundary11584 screenA175400Rows11520_11584 :=
  screenA175400Block11520_11552.append screenA175400Block11552_11584

def screenA175400Rows11584_11648 : List CellEndpoint := screenA175400Rows11584_11616++screenA175400Rows11616_11648
theorem screenA175400Block11584_11648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11584 screenA175400Boundary11648 screenA175400Rows11584_11648 :=
  screenA175400Block11584_11616.append screenA175400Block11616_11648

def screenA175400Rows11520_11648 : List CellEndpoint := screenA175400Rows11520_11584++screenA175400Rows11584_11648
theorem screenA175400Block11520_11648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11520 screenA175400Boundary11648 screenA175400Rows11520_11648 :=
  screenA175400Block11520_11584.append screenA175400Block11584_11648

def screenA175400Rows11648_11712 : List CellEndpoint := screenA175400Rows11648_11680++screenA175400Rows11680_11712
theorem screenA175400Block11648_11712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11648 screenA175400Boundary11712 screenA175400Rows11648_11712 :=
  screenA175400Block11648_11680.append screenA175400Block11680_11712

def screenA175400Rows11712_11776 : List CellEndpoint := screenA175400Rows11712_11744++screenA175400Rows11744_11776
theorem screenA175400Block11712_11776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11712 screenA175400Boundary11776 screenA175400Rows11712_11776 :=
  screenA175400Block11712_11744.append screenA175400Block11744_11776

def screenA175400Rows11648_11776 : List CellEndpoint := screenA175400Rows11648_11712++screenA175400Rows11712_11776
theorem screenA175400Block11648_11776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11648 screenA175400Boundary11776 screenA175400Rows11648_11776 :=
  screenA175400Block11648_11712.append screenA175400Block11712_11776

def screenA175400Rows11520_11776 : List CellEndpoint := screenA175400Rows11520_11648++screenA175400Rows11648_11776
theorem screenA175400Block11520_11776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11520 screenA175400Boundary11776 screenA175400Rows11520_11776 :=
  screenA175400Block11520_11648.append screenA175400Block11648_11776

def screenA175400Rows11264_11776 : List CellEndpoint := screenA175400Rows11264_11520++screenA175400Rows11520_11776
theorem screenA175400Block11264_11776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary11776 screenA175400Rows11264_11776 :=
  screenA175400Block11264_11520.append screenA175400Block11520_11776

end V8.RealModel.ScreenGrid
