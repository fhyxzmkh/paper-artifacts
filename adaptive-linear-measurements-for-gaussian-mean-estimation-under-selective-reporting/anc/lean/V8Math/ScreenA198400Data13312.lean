import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows13312_13344 : List CellEndpoint := [
  ⟨3300770,3604578⟩,
  ⟨3300726,3604539⟩,
  ⟨3300682,3604500⟩,
  ⟨3300638,3604461⟩,
  ⟨3300594,3604422⟩,
  ⟨3300550,3604383⟩,
  ⟨3300506,3604344⟩,
  ⟨3300462,3604305⟩,
  ⟨3300418,3604266⟩,
  ⟨3300374,3604227⟩,
  ⟨3300330,3604188⟩,
  ⟨3300286,3604149⟩,
  ⟨3300242,3604110⟩,
  ⟨3300198,3604071⟩,
  ⟨3300154,3604032⟩,
  ⟨3300110,3603993⟩,
  ⟨3300066,3603954⟩,
  ⟨3300022,3603915⟩,
  ⟨3299978,3603876⟩,
  ⟨3299934,3603837⟩,
  ⟨3299890,3603798⟩,
  ⟨3299846,3603759⟩,
  ⟨3299802,3603720⟩,
  ⟨3299758,3603681⟩,
  ⟨3299714,3603642⟩,
  ⟨3299670,3603603⟩,
  ⟨3299626,3603564⟩,
  ⟨3299582,3603525⟩,
  ⟨3299538,3603486⟩,
  ⟨3299494,3603447⟩,
  ⟨3299450,3603408⟩,
  ⟨3299406,3603369⟩
]

theorem screenA198400Block13312_13344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary13344 screenA198400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13312 screenA198400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13344_13376 : List CellEndpoint := [
  ⟨3299362,3603330⟩,
  ⟨3299318,3603291⟩,
  ⟨3299274,3603252⟩,
  ⟨3299230,3603213⟩,
  ⟨3299186,3603174⟩,
  ⟨3299142,3603136⟩,
  ⟨3299098,3603097⟩,
  ⟨3299054,3603058⟩,
  ⟨3299011,3603019⟩,
  ⟨3298967,3602980⟩,
  ⟨3298923,3602941⟩,
  ⟨3298879,3602902⟩,
  ⟨3298835,3602863⟩,
  ⟨3298791,3602824⟩,
  ⟨3298747,3602785⟩,
  ⟨3298703,3602746⟩,
  ⟨3298659,3602707⟩,
  ⟨3298615,3602669⟩,
  ⟨3298571,3602630⟩,
  ⟨3298527,3602591⟩,
  ⟨3298483,3602552⟩,
  ⟨3298440,3602513⟩,
  ⟨3298396,3602474⟩,
  ⟨3298352,3602435⟩,
  ⟨3298308,3602396⟩,
  ⟨3298264,3602358⟩,
  ⟨3298220,3602319⟩,
  ⟨3298176,3602280⟩,
  ⟨3298132,3602241⟩,
  ⟨3298088,3602202⟩,
  ⟨3298044,3602163⟩,
  ⟨3298001,3602124⟩
]

theorem screenA198400Block13344_13376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13344 screenA198400Boundary13376 screenA198400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13344 screenA198400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13376_13408 : List CellEndpoint := [
  ⟨3297957,3602085⟩,
  ⟨3297913,3602047⟩,
  ⟨3297869,3602008⟩,
  ⟨3297825,3601969⟩,
  ⟨3297781,3601930⟩,
  ⟨3297737,3601891⟩,
  ⟨3297694,3601852⟩,
  ⟨3297650,3601813⟩,
  ⟨3297606,3601775⟩,
  ⟨3297562,3601736⟩,
  ⟨3297518,3601697⟩,
  ⟨3297474,3601658⟩,
  ⟨3297430,3601619⟩,
  ⟨3297387,3601580⟩,
  ⟨3297343,3601542⟩,
  ⟨3297299,3601503⟩,
  ⟨3297255,3601464⟩,
  ⟨3297211,3601425⟩,
  ⟨3297167,3601386⟩,
  ⟨3297124,3601348⟩,
  ⟨3297080,3601309⟩,
  ⟨3297036,3601270⟩,
  ⟨3296992,3601231⟩,
  ⟨3296948,3601192⟩,
  ⟨3296904,3601154⟩,
  ⟨3296861,3601115⟩,
  ⟨3296817,3601076⟩,
  ⟨3296773,3601037⟩,
  ⟨3296729,3600998⟩,
  ⟨3296685,3600960⟩,
  ⟨3296641,3600921⟩,
  ⟨3296598,3600882⟩
]

theorem screenA198400Block13376_13408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13376 screenA198400Boundary13408 screenA198400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13376 screenA198400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13408_13440 : List CellEndpoint := [
  ⟨3296554,3600843⟩,
  ⟨3296510,3600804⟩,
  ⟨3296466,3600766⟩,
  ⟨3296422,3600727⟩,
  ⟨3296379,3600688⟩,
  ⟨3296335,3600649⟩,
  ⟨3296291,3600611⟩,
  ⟨3296247,3600572⟩,
  ⟨3296203,3600533⟩,
  ⟨3296160,3600494⟩,
  ⟨3296116,3600456⟩,
  ⟨3296072,3600417⟩,
  ⟨3296028,3600378⟩,
  ⟨3295985,3600339⟩,
  ⟨3295941,3600301⟩,
  ⟨3295897,3600262⟩,
  ⟨3295853,3600223⟩,
  ⟨3295809,3600184⟩,
  ⟨3295766,3600146⟩,
  ⟨3295722,3600107⟩,
  ⟨3295678,3600068⟩,
  ⟨3295634,3600029⟩,
  ⟨3295591,3599991⟩,
  ⟨3295547,3599952⟩,
  ⟨3295503,3599913⟩,
  ⟨3295459,3599875⟩,
  ⟨3295416,3599836⟩,
  ⟨3295372,3599797⟩,
  ⟨3295328,3599758⟩,
  ⟨3295284,3599720⟩,
  ⟨3295241,3599681⟩,
  ⟨3295197,3599642⟩
]

theorem screenA198400Block13408_13440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13408 screenA198400Boundary13440 screenA198400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13408 screenA198400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13440_13472 : List CellEndpoint := [
  ⟨3295153,3599604⟩,
  ⟨3295110,3599565⟩,
  ⟨3295066,3599526⟩,
  ⟨3295022,3599488⟩,
  ⟨3294978,3599449⟩,
  ⟨3294935,3599410⟩,
  ⟨3294891,3599371⟩,
  ⟨3294847,3599333⟩,
  ⟨3294804,3599294⟩,
  ⟨3294760,3599255⟩,
  ⟨3294716,3599217⟩,
  ⟨3294672,3599178⟩,
  ⟨3294629,3599139⟩,
  ⟨3294585,3599101⟩,
  ⟨3294541,3599062⟩,
  ⟨3294498,3599023⟩,
  ⟨3294454,3598985⟩,
  ⟨3294410,3598946⟩,
  ⟨3294367,3598907⟩,
  ⟨3294323,3598869⟩,
  ⟨3294279,3598830⟩,
  ⟨3294236,3598792⟩,
  ⟨3294192,3598753⟩,
  ⟨3294148,3598714⟩,
  ⟨3294105,3598676⟩,
  ⟨3294061,3598637⟩,
  ⟨3294017,3598598⟩,
  ⟨3293974,3598560⟩,
  ⟨3293930,3598521⟩,
  ⟨3293886,3598482⟩,
  ⟨3293843,3598444⟩,
  ⟨3293799,3598405⟩
]

theorem screenA198400Block13440_13472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13440 screenA198400Boundary13472 screenA198400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13440 screenA198400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13472_13504 : List CellEndpoint := [
  ⟨3293755,3598367⟩,
  ⟨3293712,3598328⟩,
  ⟨3293668,3598289⟩,
  ⟨3293624,3598251⟩,
  ⟨3293581,3598212⟩,
  ⟨3293537,3598174⟩,
  ⟨3293494,3598135⟩,
  ⟨3293450,3598096⟩,
  ⟨3293406,3598058⟩,
  ⟨3293363,3598019⟩,
  ⟨3293319,3597981⟩,
  ⟨3293275,3597942⟩,
  ⟨3293232,3597903⟩,
  ⟨3293188,3597865⟩,
  ⟨3293145,3597826⟩,
  ⟨3293101,3597788⟩,
  ⟨3293057,3597749⟩,
  ⟨3293014,3597710⟩,
  ⟨3292970,3597672⟩,
  ⟨3292927,3597633⟩,
  ⟨3292883,3597595⟩,
  ⟨3292839,3597556⟩,
  ⟨3292796,3597518⟩,
  ⟨3292752,3597479⟩,
  ⟨3292709,3597440⟩,
  ⟨3292665,3597402⟩,
  ⟨3292622,3597363⟩,
  ⟨3292578,3597325⟩,
  ⟨3292534,3597286⟩,
  ⟨3292491,3597248⟩,
  ⟨3292447,3597209⟩,
  ⟨3292404,3597171⟩
]

theorem screenA198400Block13472_13504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13472 screenA198400Boundary13504 screenA198400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13472 screenA198400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13504_13536 : List CellEndpoint := [
  ⟨3292360,3597132⟩,
  ⟨3292316,3597094⟩,
  ⟨3292273,3597055⟩,
  ⟨3292229,3597016⟩,
  ⟨3292186,3596978⟩,
  ⟨3292142,3596939⟩,
  ⟨3292099,3596901⟩,
  ⟨3292055,3596862⟩,
  ⟨3292012,3596824⟩,
  ⟨3291968,3596785⟩,
  ⟨3291924,3596747⟩,
  ⟨3291881,3596708⟩,
  ⟨3291837,3596670⟩,
  ⟨3291794,3596631⟩,
  ⟨3291750,3596593⟩,
  ⟨3291707,3596554⟩,
  ⟨3291663,3596516⟩,
  ⟨3291620,3596477⟩,
  ⟨3291576,3596439⟩,
  ⟨3291533,3596400⟩,
  ⟨3291489,3596362⟩,
  ⟨3291446,3596323⟩,
  ⟨3291402,3596285⟩,
  ⟨3291359,3596246⟩,
  ⟨3291315,3596208⟩,
  ⟨3291272,3596169⟩,
  ⟨3291228,3596131⟩,
  ⟨3291185,3596092⟩,
  ⟨3291141,3596054⟩,
  ⟨3291098,3596016⟩,
  ⟨3291054,3595977⟩,
  ⟨3291011,3595939⟩
]

theorem screenA198400Block13504_13536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13504 screenA198400Boundary13536 screenA198400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13504 screenA198400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13536_13568 : List CellEndpoint := [
  ⟨3290967,3595900⟩,
  ⟨3290924,3595862⟩,
  ⟨3290880,3595823⟩,
  ⟨3290837,3595785⟩,
  ⟨3290793,3595746⟩,
  ⟨3290750,3595708⟩,
  ⟨3290706,3595669⟩,
  ⟨3290663,3595631⟩,
  ⟨3290619,3595593⟩,
  ⟨3290576,3595554⟩,
  ⟨3290532,3595516⟩,
  ⟨3290489,3595477⟩,
  ⟨3290445,3595439⟩,
  ⟨3290402,3595400⟩,
  ⟨3290358,3595362⟩,
  ⟨3290315,3595324⟩,
  ⟨3290271,3595285⟩,
  ⟨3290228,3595247⟩,
  ⟨3290185,3595208⟩,
  ⟨3290141,3595170⟩,
  ⟨3290098,3595131⟩,
  ⟨3290054,3595093⟩,
  ⟨3290011,3595055⟩,
  ⟨3289967,3595016⟩,
  ⟨3289924,3594978⟩,
  ⟨3289880,3594939⟩,
  ⟨3289837,3594901⟩,
  ⟨3289794,3594863⟩,
  ⟨3289750,3594824⟩,
  ⟨3289707,3594786⟩,
  ⟨3289663,3594748⟩,
  ⟨3289620,3594709⟩
]

theorem screenA198400Block13536_13568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13536 screenA198400Boundary13568 screenA198400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13536 screenA198400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13568_13600 : List CellEndpoint := [
  ⟨3289576,3594671⟩,
  ⟨3289533,3594632⟩,
  ⟨3289490,3594594⟩,
  ⟨3289446,3594556⟩,
  ⟨3289403,3594517⟩,
  ⟨3289359,3594479⟩,
  ⟨3289316,3594441⟩,
  ⟨3289273,3594402⟩,
  ⟨3289229,3594364⟩,
  ⟨3289186,3594325⟩,
  ⟨3289142,3594287⟩,
  ⟨3289099,3594249⟩,
  ⟨3289056,3594210⟩,
  ⟨3289012,3594172⟩,
  ⟨3288969,3594134⟩,
  ⟨3288925,3594095⟩,
  ⟨3288882,3594057⟩,
  ⟨3288839,3594019⟩,
  ⟨3288795,3593980⟩,
  ⟨3288752,3593942⟩,
  ⟨3288709,3593904⟩,
  ⟨3288665,3593865⟩,
  ⟨3288622,3593827⟩,
  ⟨3288579,3593789⟩,
  ⟨3288535,3593750⟩,
  ⟨3288492,3593712⟩,
  ⟨3288448,3593674⟩,
  ⟨3288405,3593635⟩,
  ⟨3288362,3593597⟩,
  ⟨3288318,3593559⟩,
  ⟨3288275,3593520⟩,
  ⟨3288232,3593482⟩
]

theorem screenA198400Block13568_13600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13568 screenA198400Boundary13600 screenA198400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13568 screenA198400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13600_13632 : List CellEndpoint := [
  ⟨3288188,3593444⟩,
  ⟨3288145,3593406⟩,
  ⟨3288102,3593367⟩,
  ⟨3288058,3593329⟩,
  ⟨3288015,3593291⟩,
  ⟨3287972,3593252⟩,
  ⟨3287928,3593214⟩,
  ⟨3287885,3593176⟩,
  ⟨3287842,3593138⟩,
  ⟨3287798,3593099⟩,
  ⟨3287755,3593061⟩,
  ⟨3287712,3593023⟩,
  ⟨3287668,3592984⟩,
  ⟨3287625,3592946⟩,
  ⟨3287582,3592908⟩,
  ⟨3287539,3592870⟩,
  ⟨3287495,3592831⟩,
  ⟨3287452,3592793⟩,
  ⟨3287409,3592755⟩,
  ⟨3287365,3592717⟩,
  ⟨3287322,3592678⟩,
  ⟨3287279,3592640⟩,
  ⟨3287236,3592602⟩,
  ⟨3287192,3592564⟩,
  ⟨3287149,3592525⟩,
  ⟨3287106,3592487⟩,
  ⟨3287062,3592449⟩,
  ⟨3287019,3592411⟩,
  ⟨3286976,3592372⟩,
  ⟨3286933,3592334⟩,
  ⟨3286889,3592296⟩,
  ⟨3286846,3592258⟩
]

theorem screenA198400Block13600_13632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13600 screenA198400Boundary13632 screenA198400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13600 screenA198400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13632_13664 : List CellEndpoint := [
  ⟨3286803,3592220⟩,
  ⟨3286760,3592181⟩,
  ⟨3286716,3592143⟩,
  ⟨3286673,3592105⟩,
  ⟨3286630,3592067⟩,
  ⟨3286587,3592028⟩,
  ⟨3286543,3591990⟩,
  ⟨3286500,3591952⟩,
  ⟨3286457,3591914⟩,
  ⟨3286414,3591876⟩,
  ⟨3286370,3591837⟩,
  ⟨3286327,3591799⟩,
  ⟨3286284,3591761⟩,
  ⟨3286241,3591723⟩,
  ⟨3286197,3591685⟩,
  ⟨3286154,3591646⟩,
  ⟨3286111,3591608⟩,
  ⟨3286068,3591570⟩,
  ⟨3286025,3591532⟩,
  ⟨3285981,3591494⟩,
  ⟨3285938,3591456⟩,
  ⟨3285895,3591417⟩,
  ⟨3285852,3591379⟩,
  ⟨3285808,3591341⟩,
  ⟨3285765,3591303⟩,
  ⟨3285722,3591265⟩,
  ⟨3285679,3591227⟩,
  ⟨3285636,3591188⟩,
  ⟨3285592,3591150⟩,
  ⟨3285549,3591112⟩,
  ⟨3285506,3591074⟩,
  ⟨3285463,3591036⟩
]

theorem screenA198400Block13632_13664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13632 screenA198400Boundary13664 screenA198400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13632 screenA198400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13664_13696 : List CellEndpoint := [
  ⟨3285420,3590998⟩,
  ⟨3285377,3590960⟩,
  ⟨3285333,3590921⟩,
  ⟨3285290,3590883⟩,
  ⟨3285247,3590845⟩,
  ⟨3285204,3590807⟩,
  ⟨3285161,3590769⟩,
  ⟨3285118,3590731⟩,
  ⟨3285074,3590693⟩,
  ⟨3285031,3590654⟩,
  ⟨3284988,3590616⟩,
  ⟨3284945,3590578⟩,
  ⟨3284902,3590540⟩,
  ⟨3284859,3590502⟩,
  ⟨3284815,3590464⟩,
  ⟨3284772,3590426⟩,
  ⟨3284729,3590388⟩,
  ⟨3284686,3590350⟩,
  ⟨3284643,3590311⟩,
  ⟨3284600,3590273⟩,
  ⟨3284556,3590235⟩,
  ⟨3284513,3590197⟩,
  ⟨3284470,3590159⟩,
  ⟨3284427,3590121⟩,
  ⟨3284384,3590083⟩,
  ⟨3284341,3590045⟩,
  ⟨3284298,3590007⟩,
  ⟨3284255,3589969⟩,
  ⟨3284211,3589931⟩,
  ⟨3284168,3589893⟩,
  ⟨3284125,3589854⟩,
  ⟨3284082,3589816⟩
]

theorem screenA198400Block13664_13696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13664 screenA198400Boundary13696 screenA198400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13664 screenA198400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13696_13728 : List CellEndpoint := [
  ⟨3284039,3589778⟩,
  ⟨3283996,3589740⟩,
  ⟨3283953,3589702⟩,
  ⟨3283910,3589664⟩,
  ⟨3283866,3589626⟩,
  ⟨3283823,3589588⟩,
  ⟨3283780,3589550⟩,
  ⟨3283737,3589512⟩,
  ⟨3283694,3589474⟩,
  ⟨3283651,3589436⟩,
  ⟨3283608,3589398⟩,
  ⟨3283565,3589360⟩,
  ⟨3283522,3589322⟩,
  ⟨3283479,3589284⟩,
  ⟨3283436,3589246⟩,
  ⟨3283392,3589208⟩,
  ⟨3283349,3589170⟩,
  ⟨3283306,3589132⟩,
  ⟨3283263,3589094⟩,
  ⟨3283220,3589055⟩,
  ⟨3283177,3589017⟩,
  ⟨3283134,3588979⟩,
  ⟨3283091,3588941⟩,
  ⟨3283048,3588903⟩,
  ⟨3283005,3588865⟩,
  ⟨3282962,3588827⟩,
  ⟨3282919,3588789⟩,
  ⟨3282876,3588751⟩,
  ⟨3282833,3588713⟩,
  ⟨3282790,3588675⟩,
  ⟨3282747,3588637⟩,
  ⟨3282704,3588599⟩
]

theorem screenA198400Block13696_13728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13696 screenA198400Boundary13728 screenA198400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13696 screenA198400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13728_13760 : List CellEndpoint := [
  ⟨3282660,3588561⟩,
  ⟨3282617,3588523⟩,
  ⟨3282574,3588485⟩,
  ⟨3282531,3588447⟩,
  ⟨3282488,3588409⟩,
  ⟨3282445,3588372⟩,
  ⟨3282402,3588334⟩,
  ⟨3282359,3588296⟩,
  ⟨3282316,3588258⟩,
  ⟨3282273,3588220⟩,
  ⟨3282230,3588182⟩,
  ⟨3282187,3588144⟩,
  ⟨3282144,3588106⟩,
  ⟨3282101,3588068⟩,
  ⟨3282058,3588030⟩,
  ⟨3282015,3587992⟩,
  ⟨3281972,3587954⟩,
  ⟨3281929,3587916⟩,
  ⟨3281886,3587878⟩,
  ⟨3281843,3587840⟩,
  ⟨3281800,3587802⟩,
  ⟨3281757,3587764⟩,
  ⟨3281714,3587726⟩,
  ⟨3281671,3587688⟩,
  ⟨3281628,3587650⟩,
  ⟨3281585,3587612⟩,
  ⟨3281542,3587575⟩,
  ⟨3281499,3587537⟩,
  ⟨3281456,3587499⟩,
  ⟨3281413,3587461⟩,
  ⟨3281370,3587423⟩,
  ⟨3281327,3587385⟩
]

theorem screenA198400Block13728_13760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13728 screenA198400Boundary13760 screenA198400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13728 screenA198400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13760_13792 : List CellEndpoint := [
  ⟨3281285,3587347⟩,
  ⟨3281242,3587309⟩,
  ⟨3281199,3587271⟩,
  ⟨3281156,3587233⟩,
  ⟨3281113,3587195⟩,
  ⟨3281070,3587157⟩,
  ⟨3281027,3587120⟩,
  ⟨3280984,3587082⟩,
  ⟨3280941,3587044⟩,
  ⟨3280898,3587006⟩,
  ⟨3280855,3586968⟩,
  ⟨3280812,3586930⟩,
  ⟨3280769,3586892⟩,
  ⟨3280726,3586854⟩,
  ⟨3280683,3586816⟩,
  ⟨3280640,3586779⟩,
  ⟨3280597,3586741⟩,
  ⟨3280555,3586703⟩,
  ⟨3280512,3586665⟩,
  ⟨3280469,3586627⟩,
  ⟨3280426,3586589⟩,
  ⟨3280383,3586551⟩,
  ⟨3280340,3586514⟩,
  ⟨3280297,3586476⟩,
  ⟨3280254,3586438⟩,
  ⟨3280211,3586400⟩,
  ⟨3280168,3586362⟩,
  ⟨3280125,3586324⟩,
  ⟨3280083,3586286⟩,
  ⟨3280040,3586249⟩,
  ⟨3279997,3586211⟩,
  ⟨3279954,3586173⟩
]

theorem screenA198400Block13760_13792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13760 screenA198400Boundary13792 screenA198400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13760 screenA198400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13792_13824 : List CellEndpoint := [
  ⟨3279911,3586135⟩,
  ⟨3279868,3586097⟩,
  ⟨3279825,3586059⟩,
  ⟨3279782,3586022⟩,
  ⟨3279739,3585984⟩,
  ⟨3279697,3585946⟩,
  ⟨3279654,3585908⟩,
  ⟨3279611,3585870⟩,
  ⟨3279568,3585832⟩,
  ⟨3279525,3585795⟩,
  ⟨3279482,3585757⟩,
  ⟨3279439,3585719⟩,
  ⟨3279397,3585681⟩,
  ⟨3279354,3585643⟩,
  ⟨3279311,3585606⟩,
  ⟨3279268,3585568⟩,
  ⟨3279225,3585530⟩,
  ⟨3279182,3585492⟩,
  ⟨3279139,3585454⟩,
  ⟨3279097,3585417⟩,
  ⟨3279054,3585379⟩,
  ⟨3279011,3585341⟩,
  ⟨3278968,3585303⟩,
  ⟨3278925,3585265⟩,
  ⟨3278882,3585228⟩,
  ⟨3278840,3585190⟩,
  ⟨3278797,3585152⟩,
  ⟨3278754,3585114⟩,
  ⟨3278711,3585077⟩,
  ⟨3278668,3585039⟩,
  ⟨3278625,3585001⟩,
  ⟨3278583,3584963⟩
]

theorem screenA198400Block13792_13824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13792 screenA198400Boundary13824 screenA198400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13792 screenA198400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13312_13376 : List CellEndpoint := screenA198400Rows13312_13344++screenA198400Rows13344_13376
theorem screenA198400Block13312_13376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary13376 screenA198400Rows13312_13376 :=
  screenA198400Block13312_13344.append screenA198400Block13344_13376

def screenA198400Rows13376_13440 : List CellEndpoint := screenA198400Rows13376_13408++screenA198400Rows13408_13440
theorem screenA198400Block13376_13440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13376 screenA198400Boundary13440 screenA198400Rows13376_13440 :=
  screenA198400Block13376_13408.append screenA198400Block13408_13440

def screenA198400Rows13312_13440 : List CellEndpoint := screenA198400Rows13312_13376++screenA198400Rows13376_13440
theorem screenA198400Block13312_13440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary13440 screenA198400Rows13312_13440 :=
  screenA198400Block13312_13376.append screenA198400Block13376_13440

def screenA198400Rows13440_13504 : List CellEndpoint := screenA198400Rows13440_13472++screenA198400Rows13472_13504
theorem screenA198400Block13440_13504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13440 screenA198400Boundary13504 screenA198400Rows13440_13504 :=
  screenA198400Block13440_13472.append screenA198400Block13472_13504

def screenA198400Rows13504_13568 : List CellEndpoint := screenA198400Rows13504_13536++screenA198400Rows13536_13568
theorem screenA198400Block13504_13568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13504 screenA198400Boundary13568 screenA198400Rows13504_13568 :=
  screenA198400Block13504_13536.append screenA198400Block13536_13568

def screenA198400Rows13440_13568 : List CellEndpoint := screenA198400Rows13440_13504++screenA198400Rows13504_13568
theorem screenA198400Block13440_13568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13440 screenA198400Boundary13568 screenA198400Rows13440_13568 :=
  screenA198400Block13440_13504.append screenA198400Block13504_13568

def screenA198400Rows13312_13568 : List CellEndpoint := screenA198400Rows13312_13440++screenA198400Rows13440_13568
theorem screenA198400Block13312_13568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary13568 screenA198400Rows13312_13568 :=
  screenA198400Block13312_13440.append screenA198400Block13440_13568

def screenA198400Rows13568_13632 : List CellEndpoint := screenA198400Rows13568_13600++screenA198400Rows13600_13632
theorem screenA198400Block13568_13632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13568 screenA198400Boundary13632 screenA198400Rows13568_13632 :=
  screenA198400Block13568_13600.append screenA198400Block13600_13632

def screenA198400Rows13632_13696 : List CellEndpoint := screenA198400Rows13632_13664++screenA198400Rows13664_13696
theorem screenA198400Block13632_13696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13632 screenA198400Boundary13696 screenA198400Rows13632_13696 :=
  screenA198400Block13632_13664.append screenA198400Block13664_13696

def screenA198400Rows13568_13696 : List CellEndpoint := screenA198400Rows13568_13632++screenA198400Rows13632_13696
theorem screenA198400Block13568_13696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13568 screenA198400Boundary13696 screenA198400Rows13568_13696 :=
  screenA198400Block13568_13632.append screenA198400Block13632_13696

def screenA198400Rows13696_13760 : List CellEndpoint := screenA198400Rows13696_13728++screenA198400Rows13728_13760
theorem screenA198400Block13696_13760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13696 screenA198400Boundary13760 screenA198400Rows13696_13760 :=
  screenA198400Block13696_13728.append screenA198400Block13728_13760

def screenA198400Rows13760_13824 : List CellEndpoint := screenA198400Rows13760_13792++screenA198400Rows13792_13824
theorem screenA198400Block13760_13824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13760 screenA198400Boundary13824 screenA198400Rows13760_13824 :=
  screenA198400Block13760_13792.append screenA198400Block13792_13824

def screenA198400Rows13696_13824 : List CellEndpoint := screenA198400Rows13696_13760++screenA198400Rows13760_13824
theorem screenA198400Block13696_13824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13696 screenA198400Boundary13824 screenA198400Rows13696_13824 :=
  screenA198400Block13696_13760.append screenA198400Block13760_13824

def screenA198400Rows13568_13824 : List CellEndpoint := screenA198400Rows13568_13696++screenA198400Rows13696_13824
theorem screenA198400Block13568_13824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13568 screenA198400Boundary13824 screenA198400Rows13568_13824 :=
  screenA198400Block13568_13696.append screenA198400Block13696_13824

def screenA198400Rows13312_13824 : List CellEndpoint := screenA198400Rows13312_13568++screenA198400Rows13568_13824
theorem screenA198400Block13312_13824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary13824 screenA198400Rows13312_13824 :=
  screenA198400Block13312_13568.append screenA198400Block13568_13824

end V8.RealModel.ScreenGrid
