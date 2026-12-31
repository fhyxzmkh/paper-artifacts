import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows08704_08736 : List CellEndpoint := [
  ⟨3366054,3659729⟩,
  ⟨3365990,3659670⟩,
  ⟨3365926,3659611⟩,
  ⟨3365861,3659552⟩,
  ⟨3365797,3659493⟩,
  ⟨3365733,3659434⟩,
  ⟨3365668,3659375⟩,
  ⟨3365604,3659317⟩,
  ⟨3365540,3659258⟩,
  ⟨3365476,3659199⟩,
  ⟨3365411,3659140⟩,
  ⟨3365347,3659081⟩,
  ⟨3365283,3659022⟩,
  ⟨3365219,3658964⟩,
  ⟨3365154,3658905⟩,
  ⟨3365090,3658846⟩,
  ⟨3365026,3658787⟩,
  ⟨3364962,3658728⟩,
  ⟨3364897,3658670⟩,
  ⟨3364833,3658611⟩,
  ⟨3364769,3658552⟩,
  ⟨3364705,3658493⟩,
  ⟨3364641,3658435⟩,
  ⟨3364576,3658376⟩,
  ⟨3364512,3658317⟩,
  ⟨3364448,3658258⟩,
  ⟨3364384,3658200⟩,
  ⟨3364320,3658141⟩,
  ⟨3364255,3658082⟩,
  ⟨3364191,3658024⟩,
  ⟨3364127,3657965⟩,
  ⟨3364063,3657906⟩
]

theorem screenA109300Block08704_08736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08704 screenA109300Boundary08736 screenA109300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8704 screenA109300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08736_08768 : List CellEndpoint := [
  ⟨3363999,3657847⟩,
  ⟨3363935,3657789⟩,
  ⟨3363871,3657730⟩,
  ⟨3363806,3657671⟩,
  ⟨3363742,3657613⟩,
  ⟨3363678,3657554⟩,
  ⟨3363614,3657495⟩,
  ⟨3363550,3657437⟩,
  ⟨3363486,3657378⟩,
  ⟨3363422,3657319⟩,
  ⟨3363358,3657261⟩,
  ⟨3363294,3657202⟩,
  ⟨3363230,3657144⟩,
  ⟨3363166,3657085⟩,
  ⟨3363102,3657026⟩,
  ⟨3363037,3656968⟩,
  ⟨3362973,3656909⟩,
  ⟨3362909,3656850⟩,
  ⟨3362845,3656792⟩,
  ⟨3362781,3656733⟩,
  ⟨3362717,3656675⟩,
  ⟨3362653,3656616⟩,
  ⟨3362589,3656558⟩,
  ⟨3362525,3656499⟩,
  ⟨3362461,3656440⟩,
  ⟨3362397,3656382⟩,
  ⟨3362333,3656323⟩,
  ⟨3362269,3656265⟩,
  ⟨3362205,3656206⟩,
  ⟨3362141,3656148⟩,
  ⟨3362077,3656089⟩,
  ⟨3362014,3656031⟩
]

theorem screenA109300Block08736_08768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08736 screenA109300Boundary08768 screenA109300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8736 screenA109300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08768_08800 : List CellEndpoint := [
  ⟨3361950,3655972⟩,
  ⟨3361886,3655914⟩,
  ⟨3361822,3655855⟩,
  ⟨3361758,3655797⟩,
  ⟨3361694,3655738⟩,
  ⟨3361630,3655680⟩,
  ⟨3361566,3655621⟩,
  ⟨3361502,3655563⟩,
  ⟨3361438,3655504⟩,
  ⟨3361374,3655446⟩,
  ⟨3361310,3655387⟩,
  ⟨3361247,3655329⟩,
  ⟨3361183,3655271⟩,
  ⟨3361119,3655212⟩,
  ⟨3361055,3655154⟩,
  ⟨3360991,3655095⟩,
  ⟨3360927,3655037⟩,
  ⟨3360863,3654978⟩,
  ⟨3360799,3654920⟩,
  ⟨3360736,3654862⟩,
  ⟨3360672,3654803⟩,
  ⟨3360608,3654745⟩,
  ⟨3360544,3654686⟩,
  ⟨3360480,3654628⟩,
  ⟨3360416,3654570⟩,
  ⟨3360353,3654511⟩,
  ⟨3360289,3654453⟩,
  ⟨3360225,3654395⟩,
  ⟨3360161,3654336⟩,
  ⟨3360097,3654278⟩,
  ⟨3360034,3654220⟩,
  ⟨3359970,3654161⟩
]

theorem screenA109300Block08768_08800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08768 screenA109300Boundary08800 screenA109300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8768 screenA109300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08800_08832 : List CellEndpoint := [
  ⟨3359906,3654103⟩,
  ⟨3359842,3654045⟩,
  ⟨3359779,3653986⟩,
  ⟨3359715,3653928⟩,
  ⟨3359651,3653870⟩,
  ⟨3359587,3653811⟩,
  ⟨3359524,3653753⟩,
  ⟨3359460,3653695⟩,
  ⟨3359396,3653637⟩,
  ⟨3359332,3653578⟩,
  ⟨3359269,3653520⟩,
  ⟨3359205,3653462⟩,
  ⟨3359141,3653404⟩,
  ⟨3359078,3653345⟩,
  ⟨3359014,3653287⟩,
  ⟨3358950,3653229⟩,
  ⟨3358886,3653171⟩,
  ⟨3358823,3653112⟩,
  ⟨3358759,3653054⟩,
  ⟨3358695,3652996⟩,
  ⟨3358632,3652938⟩,
  ⟨3358568,3652880⟩,
  ⟨3358505,3652821⟩,
  ⟨3358441,3652763⟩,
  ⟨3358377,3652705⟩,
  ⟨3358314,3652647⟩,
  ⟨3358250,3652589⟩,
  ⟨3358186,3652530⟩,
  ⟨3358123,3652472⟩,
  ⟨3358059,3652414⟩,
  ⟨3357996,3652356⟩,
  ⟨3357932,3652298⟩
]

theorem screenA109300Block08800_08832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08800 screenA109300Boundary08832 screenA109300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8800 screenA109300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08832_08864 : List CellEndpoint := [
  ⟨3357868,3652240⟩,
  ⟨3357805,3652182⟩,
  ⟨3357741,3652123⟩,
  ⟨3357678,3652065⟩,
  ⟨3357614,3652007⟩,
  ⟨3357551,3651949⟩,
  ⟨3357487,3651891⟩,
  ⟨3357424,3651833⟩,
  ⟨3357360,3651775⟩,
  ⟨3357296,3651717⟩,
  ⟨3357233,3651659⟩,
  ⟨3357169,3651601⟩,
  ⟨3357106,3651543⟩,
  ⟨3357042,3651484⟩,
  ⟨3356979,3651426⟩,
  ⟨3356915,3651368⟩,
  ⟨3356852,3651310⟩,
  ⟨3356788,3651252⟩,
  ⟨3356725,3651194⟩,
  ⟨3356661,3651136⟩,
  ⟨3356598,3651078⟩,
  ⟨3356535,3651020⟩,
  ⟨3356471,3650962⟩,
  ⟨3356408,3650904⟩,
  ⟨3356344,3650846⟩,
  ⟨3356281,3650788⟩,
  ⟨3356217,3650730⟩,
  ⟨3356154,3650672⟩,
  ⟨3356091,3650614⟩,
  ⟨3356027,3650556⟩,
  ⟨3355964,3650498⟩,
  ⟨3355900,3650440⟩
]

theorem screenA109300Block08832_08864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08832 screenA109300Boundary08864 screenA109300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8832 screenA109300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08864_08896 : List CellEndpoint := [
  ⟨3355837,3650382⟩,
  ⟨3355774,3650324⟩,
  ⟨3355710,3650266⟩,
  ⟨3355647,3650209⟩,
  ⟨3355583,3650151⟩,
  ⟨3355520,3650093⟩,
  ⟨3355457,3650035⟩,
  ⟨3355393,3649977⟩,
  ⟨3355330,3649919⟩,
  ⟨3355267,3649861⟩,
  ⟨3355203,3649803⟩,
  ⟨3355140,3649745⟩,
  ⟨3355077,3649687⟩,
  ⟨3355013,3649629⟩,
  ⟨3354950,3649572⟩,
  ⟨3354887,3649514⟩,
  ⟨3354823,3649456⟩,
  ⟨3354760,3649398⟩,
  ⟨3354697,3649340⟩,
  ⟨3354633,3649282⟩,
  ⟨3354570,3649224⟩,
  ⟨3354507,3649167⟩,
  ⟨3354444,3649109⟩,
  ⟨3354380,3649051⟩,
  ⟨3354317,3648993⟩,
  ⟨3354254,3648935⟩,
  ⟨3354190,3648878⟩,
  ⟨3354127,3648820⟩,
  ⟨3354064,3648762⟩,
  ⟨3354001,3648704⟩,
  ⟨3353937,3648646⟩,
  ⟨3353874,3648589⟩
]

theorem screenA109300Block08864_08896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08864 screenA109300Boundary08896 screenA109300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8864 screenA109300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08896_08928 : List CellEndpoint := [
  ⟨3353811,3648531⟩,
  ⟨3353748,3648473⟩,
  ⟨3353685,3648415⟩,
  ⟨3353621,3648358⟩,
  ⟨3353558,3648300⟩,
  ⟨3353495,3648242⟩,
  ⟨3353432,3648184⟩,
  ⟨3353369,3648127⟩,
  ⟨3353305,3648069⟩,
  ⟨3353242,3648011⟩,
  ⟨3353179,3647953⟩,
  ⟨3353116,3647896⟩,
  ⟨3353053,3647838⟩,
  ⟨3352990,3647780⟩,
  ⟨3352926,3647723⟩,
  ⟨3352863,3647665⟩,
  ⟨3352800,3647607⟩,
  ⟨3352737,3647550⟩,
  ⟨3352674,3647492⟩,
  ⟨3352611,3647434⟩,
  ⟨3352548,3647377⟩,
  ⟨3352485,3647319⟩,
  ⟨3352422,3647261⟩,
  ⟨3352358,3647204⟩,
  ⟨3352295,3647146⟩,
  ⟨3352232,3647088⟩,
  ⟨3352169,3647031⟩,
  ⟨3352106,3646973⟩,
  ⟨3352043,3646916⟩,
  ⟨3351980,3646858⟩,
  ⟨3351917,3646800⟩,
  ⟨3351854,3646743⟩
]

theorem screenA109300Block08896_08928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08896 screenA109300Boundary08928 screenA109300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8896 screenA109300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08928_08960 : List CellEndpoint := [
  ⟨3351791,3646685⟩,
  ⟨3351728,3646628⟩,
  ⟨3351665,3646570⟩,
  ⟨3351602,3646512⟩,
  ⟨3351539,3646455⟩,
  ⟨3351476,3646397⟩,
  ⟨3351413,3646340⟩,
  ⟨3351350,3646282⟩,
  ⟨3351287,3646225⟩,
  ⟨3351224,3646167⟩,
  ⟨3351161,3646110⟩,
  ⟨3351098,3646052⟩,
  ⟨3351035,3645994⟩,
  ⟨3350972,3645937⟩,
  ⟨3350909,3645879⟩,
  ⟨3350846,3645822⟩,
  ⟨3350783,3645764⟩,
  ⟨3350720,3645707⟩,
  ⟨3350657,3645649⟩,
  ⟨3350594,3645592⟩,
  ⟨3350531,3645534⟩,
  ⟨3350468,3645477⟩,
  ⟨3350405,3645420⟩,
  ⟨3350343,3645362⟩,
  ⟨3350280,3645305⟩,
  ⟨3350217,3645247⟩,
  ⟨3350154,3645190⟩,
  ⟨3350091,3645132⟩,
  ⟨3350028,3645075⟩,
  ⟨3349965,3645017⟩,
  ⟨3349902,3644960⟩,
  ⟨3349839,3644903⟩
]

theorem screenA109300Block08928_08960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08928 screenA109300Boundary08960 screenA109300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8928 screenA109300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08960_08992 : List CellEndpoint := [
  ⟨3349777,3644845⟩,
  ⟨3349714,3644788⟩,
  ⟨3349651,3644730⟩,
  ⟨3349588,3644673⟩,
  ⟨3349525,3644616⟩,
  ⟨3349462,3644558⟩,
  ⟨3349400,3644501⟩,
  ⟨3349337,3644443⟩,
  ⟨3349274,3644386⟩,
  ⟨3349211,3644329⟩,
  ⟨3349148,3644271⟩,
  ⟨3349086,3644214⟩,
  ⟨3349023,3644157⟩,
  ⟨3348960,3644099⟩,
  ⟨3348897,3644042⟩,
  ⟨3348834,3643985⟩,
  ⟨3348772,3643927⟩,
  ⟨3348709,3643870⟩,
  ⟨3348646,3643813⟩,
  ⟨3348583,3643755⟩,
  ⟨3348521,3643698⟩,
  ⟨3348458,3643641⟩,
  ⟨3348395,3643584⟩,
  ⟨3348332,3643526⟩,
  ⟨3348270,3643469⟩,
  ⟨3348207,3643412⟩,
  ⟨3348144,3643354⟩,
  ⟨3348082,3643297⟩,
  ⟨3348019,3643240⟩,
  ⟨3347956,3643183⟩,
  ⟨3347893,3643125⟩,
  ⟨3347831,3643068⟩
]

theorem screenA109300Block08960_08992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08960 screenA109300Boundary08992 screenA109300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8960 screenA109300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08992_09024 : List CellEndpoint := [
  ⟨3347768,3643011⟩,
  ⟨3347705,3642954⟩,
  ⟨3347643,3642897⟩,
  ⟨3347580,3642839⟩,
  ⟨3347517,3642782⟩,
  ⟨3347455,3642725⟩,
  ⟨3347392,3642668⟩,
  ⟨3347329,3642611⟩,
  ⟨3347267,3642553⟩,
  ⟨3347204,3642496⟩,
  ⟨3347141,3642439⟩,
  ⟨3347079,3642382⟩,
  ⟨3347016,3642325⟩,
  ⟨3346954,3642268⟩,
  ⟨3346891,3642210⟩,
  ⟨3346828,3642153⟩,
  ⟨3346766,3642096⟩,
  ⟨3346703,3642039⟩,
  ⟨3346641,3641982⟩,
  ⟨3346578,3641925⟩,
  ⟨3346515,3641868⟩,
  ⟨3346453,3641810⟩,
  ⟨3346390,3641753⟩,
  ⟨3346328,3641696⟩,
  ⟨3346265,3641639⟩,
  ⟨3346203,3641582⟩,
  ⟨3346140,3641525⟩,
  ⟨3346078,3641468⟩,
  ⟨3346015,3641411⟩,
  ⟨3345953,3641354⟩,
  ⟨3345890,3641297⟩,
  ⟨3345828,3641240⟩
]

theorem screenA109300Block08992_09024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08992 screenA109300Boundary09024 screenA109300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8992 screenA109300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09024_09056 : List CellEndpoint := [
  ⟨3345765,3641183⟩,
  ⟨3345703,3641125⟩,
  ⟨3345640,3641068⟩,
  ⟨3345578,3641011⟩,
  ⟨3345515,3640954⟩,
  ⟨3345453,3640897⟩,
  ⟨3345390,3640840⟩,
  ⟨3345328,3640783⟩,
  ⟨3345265,3640726⟩,
  ⟨3345203,3640669⟩,
  ⟨3345140,3640612⟩,
  ⟨3345078,3640555⟩,
  ⟨3345015,3640498⟩,
  ⟨3344953,3640441⟩,
  ⟨3344890,3640384⟩,
  ⟨3344828,3640327⟩,
  ⟨3344766,3640270⟩,
  ⟨3344703,3640213⟩,
  ⟨3344641,3640156⟩,
  ⟨3344578,3640100⟩,
  ⟨3344516,3640043⟩,
  ⟨3344454,3639986⟩,
  ⟨3344391,3639929⟩,
  ⟨3344329,3639872⟩,
  ⟨3344266,3639815⟩,
  ⟨3344204,3639758⟩,
  ⟨3344142,3639701⟩,
  ⟨3344079,3639644⟩,
  ⟨3344017,3639587⟩,
  ⟨3343955,3639530⟩,
  ⟨3343892,3639473⟩,
  ⟨3343830,3639417⟩
]

theorem screenA109300Block09024_09056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09024 screenA109300Boundary09056 screenA109300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9024 screenA109300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09056_09088 : List CellEndpoint := [
  ⟨3343768,3639360⟩,
  ⟨3343705,3639303⟩,
  ⟨3343643,3639246⟩,
  ⟨3343581,3639189⟩,
  ⟨3343518,3639132⟩,
  ⟨3343456,3639075⟩,
  ⟨3343394,3639019⟩,
  ⟨3343332,3638962⟩,
  ⟨3343269,3638905⟩,
  ⟨3343207,3638848⟩,
  ⟨3343145,3638791⟩,
  ⟨3343082,3638734⟩,
  ⟨3343020,3638678⟩,
  ⟨3342958,3638621⟩,
  ⟨3342896,3638564⟩,
  ⟨3342833,3638507⟩,
  ⟨3342771,3638450⟩,
  ⟨3342709,3638394⟩,
  ⟨3342647,3638337⟩,
  ⟨3342584,3638280⟩,
  ⟨3342522,3638223⟩,
  ⟨3342460,3638167⟩,
  ⟨3342398,3638110⟩,
  ⟨3342336,3638053⟩,
  ⟨3342273,3637996⟩,
  ⟨3342211,3637940⟩,
  ⟨3342149,3637883⟩,
  ⟨3342087,3637826⟩,
  ⟨3342025,3637769⟩,
  ⟨3341962,3637713⟩,
  ⟨3341900,3637656⟩,
  ⟨3341838,3637599⟩
]

theorem screenA109300Block09056_09088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09056 screenA109300Boundary09088 screenA109300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9056 screenA109300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09088_09120 : List CellEndpoint := [
  ⟨3341776,3637543⟩,
  ⟨3341714,3637486⟩,
  ⟨3341652,3637429⟩,
  ⟨3341589,3637372⟩,
  ⟨3341527,3637316⟩,
  ⟨3341465,3637259⟩,
  ⟨3341403,3637202⟩,
  ⟨3341341,3637146⟩,
  ⟨3341279,3637089⟩,
  ⟨3341217,3637032⟩,
  ⟨3341155,3636976⟩,
  ⟨3341093,3636919⟩,
  ⟨3341030,3636863⟩,
  ⟨3340968,3636806⟩,
  ⟨3340906,3636749⟩,
  ⟨3340844,3636693⟩,
  ⟨3340782,3636636⟩,
  ⟨3340720,3636579⟩,
  ⟨3340658,3636523⟩,
  ⟨3340596,3636466⟩,
  ⟨3340534,3636410⟩,
  ⟨3340472,3636353⟩,
  ⟨3340410,3636296⟩,
  ⟨3340348,3636240⟩,
  ⟨3340286,3636183⟩,
  ⟨3340224,3636127⟩,
  ⟨3340162,3636070⟩,
  ⟨3340100,3636014⟩,
  ⟨3340038,3635957⟩,
  ⟨3339976,3635901⟩,
  ⟨3339914,3635844⟩,
  ⟨3339852,3635787⟩
]

theorem screenA109300Block09088_09120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09088 screenA109300Boundary09120 screenA109300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9088 screenA109300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09120_09152 : List CellEndpoint := [
  ⟨3339790,3635731⟩,
  ⟨3339728,3635674⟩,
  ⟨3339666,3635618⟩,
  ⟨3339604,3635561⟩,
  ⟨3339542,3635505⟩,
  ⟨3339480,3635448⟩,
  ⟨3339418,3635392⟩,
  ⟨3339356,3635335⟩,
  ⟨3339294,3635279⟩,
  ⟨3339232,3635222⟩,
  ⟨3339170,3635166⟩,
  ⟨3339108,3635109⟩,
  ⟨3339046,3635053⟩,
  ⟨3338984,3634997⟩,
  ⟨3338923,3634940⟩,
  ⟨3338861,3634884⟩,
  ⟨3338799,3634827⟩,
  ⟨3338737,3634771⟩,
  ⟨3338675,3634714⟩,
  ⟨3338613,3634658⟩,
  ⟨3338551,3634601⟩,
  ⟨3338489,3634545⟩,
  ⟨3338427,3634489⟩,
  ⟨3338366,3634432⟩,
  ⟨3338304,3634376⟩,
  ⟨3338242,3634319⟩,
  ⟨3338180,3634263⟩,
  ⟨3338118,3634207⟩,
  ⟨3338056,3634150⟩,
  ⟨3337995,3634094⟩,
  ⟨3337933,3634038⟩,
  ⟨3337871,3633981⟩
]

theorem screenA109300Block09120_09152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09120 screenA109300Boundary09152 screenA109300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9120 screenA109300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09152_09184 : List CellEndpoint := [
  ⟨3337809,3633925⟩,
  ⟨3337747,3633868⟩,
  ⟨3337685,3633812⟩,
  ⟨3337624,3633756⟩,
  ⟨3337562,3633699⟩,
  ⟨3337500,3633643⟩,
  ⟨3337438,3633587⟩,
  ⟨3337377,3633530⟩,
  ⟨3337315,3633474⟩,
  ⟨3337253,3633418⟩,
  ⟨3337191,3633362⟩,
  ⟨3337129,3633305⟩,
  ⟨3337068,3633249⟩,
  ⟨3337006,3633193⟩,
  ⟨3336944,3633136⟩,
  ⟨3336882,3633080⟩,
  ⟨3336821,3633024⟩,
  ⟨3336759,3632968⟩,
  ⟨3336697,3632911⟩,
  ⟨3336636,3632855⟩,
  ⟨3336574,3632799⟩,
  ⟨3336512,3632743⟩,
  ⟨3336450,3632686⟩,
  ⟨3336389,3632630⟩,
  ⟨3336327,3632574⟩,
  ⟨3336265,3632518⟩,
  ⟨3336204,3632461⟩,
  ⟨3336142,3632405⟩,
  ⟨3336080,3632349⟩,
  ⟨3336019,3632293⟩,
  ⟨3335957,3632237⟩,
  ⟨3335895,3632180⟩
]

theorem screenA109300Block09152_09184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09152 screenA109300Boundary09184 screenA109300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9152 screenA109300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09184_09216 : List CellEndpoint := [
  ⟨3335834,3632124⟩,
  ⟨3335772,3632068⟩,
  ⟨3335710,3632012⟩,
  ⟨3335649,3631956⟩,
  ⟨3335587,3631900⟩,
  ⟨3335526,3631843⟩,
  ⟨3335464,3631787⟩,
  ⟨3335402,3631731⟩,
  ⟨3335341,3631675⟩,
  ⟨3335279,3631619⟩,
  ⟨3335218,3631563⟩,
  ⟨3335156,3631507⟩,
  ⟨3335094,3631450⟩,
  ⟨3335033,3631394⟩,
  ⟨3334971,3631338⟩,
  ⟨3334910,3631282⟩,
  ⟨3334848,3631226⟩,
  ⟨3334786,3631170⟩,
  ⟨3334725,3631114⟩,
  ⟨3334663,3631058⟩,
  ⟨3334602,3631002⟩,
  ⟨3334540,3630946⟩,
  ⟨3334479,3630890⟩,
  ⟨3334417,3630834⟩,
  ⟨3334356,3630777⟩,
  ⟨3334294,3630721⟩,
  ⟨3334233,3630665⟩,
  ⟨3334171,3630609⟩,
  ⟨3334110,3630553⟩,
  ⟨3334048,3630497⟩,
  ⟨3333987,3630441⟩,
  ⟨3333925,3630385⟩
]

theorem screenA109300Block09184_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09184 screenA109300Boundary09216 screenA109300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9184 screenA109300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08704_08768 : List CellEndpoint := screenA109300Rows08704_08736++screenA109300Rows08736_08768
theorem screenA109300Block08704_08768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08704 screenA109300Boundary08768 screenA109300Rows08704_08768 :=
  screenA109300Block08704_08736.append screenA109300Block08736_08768

def screenA109300Rows08768_08832 : List CellEndpoint := screenA109300Rows08768_08800++screenA109300Rows08800_08832
theorem screenA109300Block08768_08832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08768 screenA109300Boundary08832 screenA109300Rows08768_08832 :=
  screenA109300Block08768_08800.append screenA109300Block08800_08832

def screenA109300Rows08704_08832 : List CellEndpoint := screenA109300Rows08704_08768++screenA109300Rows08768_08832
theorem screenA109300Block08704_08832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08704 screenA109300Boundary08832 screenA109300Rows08704_08832 :=
  screenA109300Block08704_08768.append screenA109300Block08768_08832

def screenA109300Rows08832_08896 : List CellEndpoint := screenA109300Rows08832_08864++screenA109300Rows08864_08896
theorem screenA109300Block08832_08896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08832 screenA109300Boundary08896 screenA109300Rows08832_08896 :=
  screenA109300Block08832_08864.append screenA109300Block08864_08896

def screenA109300Rows08896_08960 : List CellEndpoint := screenA109300Rows08896_08928++screenA109300Rows08928_08960
theorem screenA109300Block08896_08960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08896 screenA109300Boundary08960 screenA109300Rows08896_08960 :=
  screenA109300Block08896_08928.append screenA109300Block08928_08960

def screenA109300Rows08832_08960 : List CellEndpoint := screenA109300Rows08832_08896++screenA109300Rows08896_08960
theorem screenA109300Block08832_08960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08832 screenA109300Boundary08960 screenA109300Rows08832_08960 :=
  screenA109300Block08832_08896.append screenA109300Block08896_08960

def screenA109300Rows08704_08960 : List CellEndpoint := screenA109300Rows08704_08832++screenA109300Rows08832_08960
theorem screenA109300Block08704_08960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08704 screenA109300Boundary08960 screenA109300Rows08704_08960 :=
  screenA109300Block08704_08832.append screenA109300Block08832_08960

def screenA109300Rows08960_09024 : List CellEndpoint := screenA109300Rows08960_08992++screenA109300Rows08992_09024
theorem screenA109300Block08960_09024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08960 screenA109300Boundary09024 screenA109300Rows08960_09024 :=
  screenA109300Block08960_08992.append screenA109300Block08992_09024

def screenA109300Rows09024_09088 : List CellEndpoint := screenA109300Rows09024_09056++screenA109300Rows09056_09088
theorem screenA109300Block09024_09088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09024 screenA109300Boundary09088 screenA109300Rows09024_09088 :=
  screenA109300Block09024_09056.append screenA109300Block09056_09088

def screenA109300Rows08960_09088 : List CellEndpoint := screenA109300Rows08960_09024++screenA109300Rows09024_09088
theorem screenA109300Block08960_09088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08960 screenA109300Boundary09088 screenA109300Rows08960_09088 :=
  screenA109300Block08960_09024.append screenA109300Block09024_09088

def screenA109300Rows09088_09152 : List CellEndpoint := screenA109300Rows09088_09120++screenA109300Rows09120_09152
theorem screenA109300Block09088_09152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09088 screenA109300Boundary09152 screenA109300Rows09088_09152 :=
  screenA109300Block09088_09120.append screenA109300Block09120_09152

def screenA109300Rows09152_09216 : List CellEndpoint := screenA109300Rows09152_09184++screenA109300Rows09184_09216
theorem screenA109300Block09152_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09152 screenA109300Boundary09216 screenA109300Rows09152_09216 :=
  screenA109300Block09152_09184.append screenA109300Block09184_09216

def screenA109300Rows09088_09216 : List CellEndpoint := screenA109300Rows09088_09152++screenA109300Rows09152_09216
theorem screenA109300Block09088_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09088 screenA109300Boundary09216 screenA109300Rows09088_09216 :=
  screenA109300Block09088_09152.append screenA109300Block09152_09216

def screenA109300Rows08960_09216 : List CellEndpoint := screenA109300Rows08960_09088++screenA109300Rows09088_09216
theorem screenA109300Block08960_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08960 screenA109300Boundary09216 screenA109300Rows08960_09216 :=
  screenA109300Block08960_09088.append screenA109300Block09088_09216

def screenA109300Rows08704_09216 : List CellEndpoint := screenA109300Rows08704_08960++screenA109300Rows08960_09216
theorem screenA109300Block08704_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08704 screenA109300Boundary09216 screenA109300Rows08704_09216 :=
  screenA109300Block08704_08960.append screenA109300Block08960_09216

end V8.RealModel.ScreenGrid
