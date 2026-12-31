import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows11264_11296 : List CellEndpoint := [
  ⟨3535207,3818410⟩,
  ⟨3535159,3818366⟩,
  ⟨3535111,3818322⟩,
  ⟨3535063,3818278⟩,
  ⟨3535015,3818235⟩,
  ⟨3534967,3818191⟩,
  ⟨3534919,3818147⟩,
  ⟨3534871,3818103⟩,
  ⟨3534823,3818059⟩,
  ⟨3534775,3818016⟩,
  ⟨3534727,3817972⟩,
  ⟨3534679,3817928⟩,
  ⟨3534631,3817884⟩,
  ⟨3534583,3817841⟩,
  ⟨3534535,3817797⟩,
  ⟨3534487,3817753⟩,
  ⟨3534439,3817709⟩,
  ⟨3534391,3817665⟩,
  ⟨3534343,3817622⟩,
  ⟨3534295,3817578⟩,
  ⟨3534247,3817534⟩,
  ⟨3534199,3817491⟩,
  ⟨3534151,3817447⟩,
  ⟨3534103,3817403⟩,
  ⟨3534055,3817359⟩,
  ⟨3534007,3817316⟩,
  ⟨3533959,3817272⟩,
  ⟨3533911,3817228⟩,
  ⟨3533863,3817184⟩,
  ⟨3533815,3817141⟩,
  ⟨3533767,3817097⟩,
  ⟨3533719,3817053⟩
]

theorem screenA322300Block11264_11296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary11296 screenA322300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11264 screenA322300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11296_11328 : List CellEndpoint := [
  ⟨3533672,3817010⟩,
  ⟨3533624,3816966⟩,
  ⟨3533576,3816922⟩,
  ⟨3533528,3816879⟩,
  ⟨3533480,3816835⟩,
  ⟨3533432,3816791⟩,
  ⟨3533384,3816747⟩,
  ⟨3533336,3816704⟩,
  ⟨3533288,3816660⟩,
  ⟨3533240,3816616⟩,
  ⟨3533193,3816573⟩,
  ⟨3533145,3816529⟩,
  ⟨3533097,3816485⟩,
  ⟨3533049,3816442⟩,
  ⟨3533001,3816398⟩,
  ⟨3532953,3816354⟩,
  ⟨3532905,3816311⟩,
  ⟨3532857,3816267⟩,
  ⟨3532810,3816224⟩,
  ⟨3532762,3816180⟩,
  ⟨3532714,3816136⟩,
  ⟨3532666,3816093⟩,
  ⟨3532618,3816049⟩,
  ⟨3532570,3816005⟩,
  ⟨3532522,3815962⟩,
  ⟨3532475,3815918⟩,
  ⟨3532427,3815875⟩,
  ⟨3532379,3815831⟩,
  ⟨3532331,3815787⟩,
  ⟨3532283,3815744⟩,
  ⟨3532236,3815700⟩,
  ⟨3532188,3815656⟩
]

theorem screenA322300Block11296_11328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11296 screenA322300Boundary11328 screenA322300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11296 screenA322300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11328_11360 : List CellEndpoint := [
  ⟨3532140,3815613⟩,
  ⟨3532092,3815569⟩,
  ⟨3532044,3815526⟩,
  ⟨3531996,3815482⟩,
  ⟨3531949,3815439⟩,
  ⟨3531901,3815395⟩,
  ⟨3531853,3815351⟩,
  ⟨3531805,3815308⟩,
  ⟨3531758,3815264⟩,
  ⟨3531710,3815221⟩,
  ⟨3531662,3815177⟩,
  ⟨3531614,3815134⟩,
  ⟨3531566,3815090⟩,
  ⟨3531519,3815046⟩,
  ⟨3531471,3815003⟩,
  ⟨3531423,3814959⟩,
  ⟨3531375,3814916⟩,
  ⟨3531328,3814872⟩,
  ⟨3531280,3814829⟩,
  ⟨3531232,3814785⟩,
  ⟨3531184,3814742⟩,
  ⟨3531137,3814698⟩,
  ⟨3531089,3814655⟩,
  ⟨3531041,3814611⟩,
  ⟨3530993,3814568⟩,
  ⟨3530946,3814524⟩,
  ⟨3530898,3814481⟩,
  ⟨3530850,3814437⟩,
  ⟨3530802,3814394⟩,
  ⟨3530755,3814350⟩,
  ⟨3530707,3814307⟩,
  ⟨3530659,3814263⟩
]

theorem screenA322300Block11328_11360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11328 screenA322300Boundary11360 screenA322300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11328 screenA322300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11360_11392 : List CellEndpoint := [
  ⟨3530612,3814220⟩,
  ⟨3530564,3814176⟩,
  ⟨3530516,3814133⟩,
  ⟨3530468,3814089⟩,
  ⟨3530421,3814046⟩,
  ⟨3530373,3814002⟩,
  ⟨3530325,3813959⟩,
  ⟨3530278,3813915⟩,
  ⟨3530230,3813872⟩,
  ⟨3530182,3813828⟩,
  ⟨3530135,3813785⟩,
  ⟨3530087,3813742⟩,
  ⟨3530039,3813698⟩,
  ⟨3529992,3813655⟩,
  ⟨3529944,3813611⟩,
  ⟨3529896,3813568⟩,
  ⟨3529849,3813524⟩,
  ⟨3529801,3813481⟩,
  ⟨3529753,3813438⟩,
  ⟨3529706,3813394⟩,
  ⟨3529658,3813351⟩,
  ⟨3529610,3813307⟩,
  ⟨3529563,3813264⟩,
  ⟨3529515,3813220⟩,
  ⟨3529467,3813177⟩,
  ⟨3529420,3813134⟩,
  ⟨3529372,3813090⟩,
  ⟨3529325,3813047⟩,
  ⟨3529277,3813003⟩,
  ⟨3529229,3812960⟩,
  ⟨3529182,3812917⟩,
  ⟨3529134,3812873⟩
]

theorem screenA322300Block11360_11392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11360 screenA322300Boundary11392 screenA322300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11360 screenA322300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11392_11424 : List CellEndpoint := [
  ⟨3529087,3812830⟩,
  ⟨3529039,3812787⟩,
  ⟨3528991,3812743⟩,
  ⟨3528944,3812700⟩,
  ⟨3528896,3812656⟩,
  ⟨3528849,3812613⟩,
  ⟨3528801,3812570⟩,
  ⟨3528753,3812526⟩,
  ⟨3528706,3812483⟩,
  ⟨3528658,3812440⟩,
  ⟨3528611,3812396⟩,
  ⟨3528563,3812353⟩,
  ⟨3528516,3812310⟩,
  ⟨3528468,3812266⟩,
  ⟨3528421,3812223⟩,
  ⟨3528373,3812180⟩,
  ⟨3528325,3812136⟩,
  ⟨3528278,3812093⟩,
  ⟨3528230,3812050⟩,
  ⟨3528183,3812006⟩,
  ⟨3528135,3811963⟩,
  ⟨3528088,3811920⟩,
  ⟨3528040,3811877⟩,
  ⟨3527993,3811833⟩,
  ⟨3527945,3811790⟩,
  ⟨3527898,3811747⟩,
  ⟨3527850,3811703⟩,
  ⟨3527803,3811660⟩,
  ⟨3527755,3811617⟩,
  ⟨3527708,3811573⟩,
  ⟨3527660,3811530⟩,
  ⟨3527613,3811487⟩
]

theorem screenA322300Block11392_11424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11392 screenA322300Boundary11424 screenA322300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11392 screenA322300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11424_11456 : List CellEndpoint := [
  ⟨3527565,3811444⟩,
  ⟨3527518,3811400⟩,
  ⟨3527470,3811357⟩,
  ⟨3527423,3811314⟩,
  ⟨3527375,3811271⟩,
  ⟨3527328,3811227⟩,
  ⟨3527280,3811184⟩,
  ⟨3527233,3811141⟩,
  ⟨3527185,3811098⟩,
  ⟨3527138,3811054⟩,
  ⟨3527090,3811011⟩,
  ⟨3527043,3810968⟩,
  ⟨3526995,3810925⟩,
  ⟨3526948,3810881⟩,
  ⟨3526901,3810838⟩,
  ⟨3526853,3810795⟩,
  ⟨3526806,3810752⟩,
  ⟨3526758,3810709⟩,
  ⟨3526711,3810665⟩,
  ⟨3526663,3810622⟩,
  ⟨3526616,3810579⟩,
  ⟨3526569,3810536⟩,
  ⟨3526521,3810493⟩,
  ⟨3526474,3810449⟩,
  ⟨3526426,3810406⟩,
  ⟨3526379,3810363⟩,
  ⟨3526331,3810320⟩,
  ⟨3526284,3810277⟩,
  ⟨3526237,3810233⟩,
  ⟨3526189,3810190⟩,
  ⟨3526142,3810147⟩,
  ⟨3526094,3810104⟩
]

theorem screenA322300Block11424_11456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11424 screenA322300Boundary11456 screenA322300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11424 screenA322300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11456_11488 : List CellEndpoint := [
  ⟨3526047,3810061⟩,
  ⟨3526000,3810018⟩,
  ⟨3525952,3809974⟩,
  ⟨3525905,3809931⟩,
  ⟨3525858,3809888⟩,
  ⟨3525810,3809845⟩,
  ⟨3525763,3809802⟩,
  ⟨3525715,3809759⟩,
  ⟨3525668,3809716⟩,
  ⟨3525621,3809672⟩,
  ⟨3525573,3809629⟩,
  ⟨3525526,3809586⟩,
  ⟨3525479,3809543⟩,
  ⟨3525431,3809500⟩,
  ⟨3525384,3809457⟩,
  ⟨3525337,3809414⟩,
  ⟨3525289,3809371⟩,
  ⟨3525242,3809328⟩,
  ⟨3525195,3809284⟩,
  ⟨3525147,3809241⟩,
  ⟨3525100,3809198⟩,
  ⟨3525053,3809155⟩,
  ⟨3525005,3809112⟩,
  ⟨3524958,3809069⟩,
  ⟨3524911,3809026⟩,
  ⟨3524863,3808983⟩,
  ⟨3524816,3808940⟩,
  ⟨3524769,3808897⟩,
  ⟨3524721,3808854⟩,
  ⟨3524674,3808811⟩,
  ⟨3524627,3808767⟩,
  ⟨3524579,3808724⟩
]

theorem screenA322300Block11456_11488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11456 screenA322300Boundary11488 screenA322300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11456 screenA322300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11488_11520 : List CellEndpoint := [
  ⟨3524532,3808681⟩,
  ⟨3524485,3808638⟩,
  ⟨3524438,3808595⟩,
  ⟨3524390,3808552⟩,
  ⟨3524343,3808509⟩,
  ⟨3524296,3808466⟩,
  ⟨3524248,3808423⟩,
  ⟨3524201,3808380⟩,
  ⟨3524154,3808337⟩,
  ⟨3524107,3808294⟩,
  ⟨3524059,3808251⟩,
  ⟨3524012,3808208⟩,
  ⟨3523965,3808165⟩,
  ⟨3523918,3808122⟩,
  ⟨3523870,3808079⟩,
  ⟨3523823,3808036⟩,
  ⟨3523776,3807993⟩,
  ⟨3523729,3807950⟩,
  ⟨3523682,3807907⟩,
  ⟨3523634,3807864⟩,
  ⟨3523587,3807821⟩,
  ⟨3523540,3807778⟩,
  ⟨3523493,3807735⟩,
  ⟨3523445,3807692⟩,
  ⟨3523398,3807649⟩,
  ⟨3523351,3807606⟩,
  ⟨3523304,3807563⟩,
  ⟨3523257,3807520⟩,
  ⟨3523209,3807477⟩,
  ⟨3523162,3807434⟩,
  ⟨3523115,3807391⟩,
  ⟨3523068,3807348⟩
]

theorem screenA322300Block11488_11520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11488 screenA322300Boundary11520 screenA322300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11488 screenA322300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11520_11552 : List CellEndpoint := [
  ⟨3523021,3807305⟩,
  ⟨3522974,3807262⟩,
  ⟨3522926,3807219⟩,
  ⟨3522879,3807176⟩,
  ⟨3522832,3807134⟩,
  ⟨3522785,3807091⟩,
  ⟨3522738,3807048⟩,
  ⟨3522691,3807005⟩,
  ⟨3522643,3806962⟩,
  ⟨3522596,3806919⟩,
  ⟨3522549,3806876⟩,
  ⟨3522502,3806833⟩,
  ⟨3522455,3806790⟩,
  ⟨3522408,3806747⟩,
  ⟨3522361,3806704⟩,
  ⟨3522313,3806661⟩,
  ⟨3522266,3806619⟩,
  ⟨3522219,3806576⟩,
  ⟨3522172,3806533⟩,
  ⟨3522125,3806490⟩,
  ⟨3522078,3806447⟩,
  ⟨3522031,3806404⟩,
  ⟨3521984,3806361⟩,
  ⟨3521936,3806318⟩,
  ⟨3521889,3806275⟩,
  ⟨3521842,3806233⟩,
  ⟨3521795,3806190⟩,
  ⟨3521748,3806147⟩,
  ⟨3521701,3806104⟩,
  ⟨3521654,3806061⟩,
  ⟨3521607,3806018⟩,
  ⟨3521560,3805975⟩
]

theorem screenA322300Block11520_11552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11520 screenA322300Boundary11552 screenA322300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11520 screenA322300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11552_11584 : List CellEndpoint := [
  ⟨3521513,3805933⟩,
  ⟨3521466,3805890⟩,
  ⟨3521418,3805847⟩,
  ⟨3521371,3805804⟩,
  ⟨3521324,3805761⟩,
  ⟨3521277,3805718⟩,
  ⟨3521230,3805676⟩,
  ⟨3521183,3805633⟩,
  ⟨3521136,3805590⟩,
  ⟨3521089,3805547⟩,
  ⟨3521042,3805504⟩,
  ⟨3520995,3805462⟩,
  ⟨3520948,3805419⟩,
  ⟨3520901,3805376⟩,
  ⟨3520854,3805333⟩,
  ⟨3520807,3805290⟩,
  ⟨3520760,3805248⟩,
  ⟨3520713,3805205⟩,
  ⟨3520666,3805162⟩,
  ⟨3520619,3805119⟩,
  ⟨3520572,3805076⟩,
  ⟨3520525,3805034⟩,
  ⟨3520478,3804991⟩,
  ⟨3520431,3804948⟩,
  ⟨3520384,3804905⟩,
  ⟨3520337,3804863⟩,
  ⟨3520290,3804820⟩,
  ⟨3520243,3804777⟩,
  ⟨3520196,3804734⟩,
  ⟨3520149,3804691⟩,
  ⟨3520102,3804649⟩,
  ⟨3520055,3804606⟩
]

theorem screenA322300Block11552_11584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11552 screenA322300Boundary11584 screenA322300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11552 screenA322300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11584_11616 : List CellEndpoint := [
  ⟨3520008,3804563⟩,
  ⟨3519961,3804521⟩,
  ⟨3519914,3804478⟩,
  ⟨3519867,3804435⟩,
  ⟨3519820,3804392⟩,
  ⟨3519773,3804350⟩,
  ⟨3519726,3804307⟩,
  ⟨3519679,3804264⟩,
  ⟨3519632,3804221⟩,
  ⟨3519585,3804179⟩,
  ⟨3519538,3804136⟩,
  ⟨3519491,3804093⟩,
  ⟨3519444,3804051⟩,
  ⟨3519397,3804008⟩,
  ⟨3519350,3803965⟩,
  ⟨3519303,3803923⟩,
  ⟨3519256,3803880⟩,
  ⟨3519210,3803837⟩,
  ⟨3519163,3803794⟩,
  ⟨3519116,3803752⟩,
  ⟨3519069,3803709⟩,
  ⟨3519022,3803666⟩,
  ⟨3518975,3803624⟩,
  ⟨3518928,3803581⟩,
  ⟨3518881,3803538⟩,
  ⟨3518834,3803496⟩,
  ⟨3518787,3803453⟩,
  ⟨3518740,3803410⟩,
  ⟨3518694,3803368⟩,
  ⟨3518647,3803325⟩,
  ⟨3518600,3803283⟩,
  ⟨3518553,3803240⟩
]

theorem screenA322300Block11584_11616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11584 screenA322300Boundary11616 screenA322300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11584 screenA322300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11616_11648 : List CellEndpoint := [
  ⟨3518506,3803197⟩,
  ⟨3518459,3803155⟩,
  ⟨3518412,3803112⟩,
  ⟨3518365,3803069⟩,
  ⟨3518319,3803027⟩,
  ⟨3518272,3802984⟩,
  ⟨3518225,3802942⟩,
  ⟨3518178,3802899⟩,
  ⟨3518131,3802856⟩,
  ⟨3518084,3802814⟩,
  ⟨3518037,3802771⟩,
  ⟨3517991,3802728⟩,
  ⟨3517944,3802686⟩,
  ⟨3517897,3802643⟩,
  ⟨3517850,3802601⟩,
  ⟨3517803,3802558⟩,
  ⟨3517756,3802516⟩,
  ⟨3517710,3802473⟩,
  ⟨3517663,3802430⟩,
  ⟨3517616,3802388⟩,
  ⟨3517569,3802345⟩,
  ⟨3517522,3802303⟩,
  ⟨3517476,3802260⟩,
  ⟨3517429,3802218⟩,
  ⟨3517382,3802175⟩,
  ⟨3517335,3802132⟩,
  ⟨3517288,3802090⟩,
  ⟨3517242,3802047⟩,
  ⟨3517195,3802005⟩,
  ⟨3517148,3801962⟩,
  ⟨3517101,3801920⟩,
  ⟨3517055,3801877⟩
]

theorem screenA322300Block11616_11648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11616 screenA322300Boundary11648 screenA322300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11616 screenA322300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11648_11680 : List CellEndpoint := [
  ⟨3517008,3801835⟩,
  ⟨3516961,3801792⟩,
  ⟨3516914,3801750⟩,
  ⟨3516867,3801707⟩,
  ⟨3516821,3801664⟩,
  ⟨3516774,3801622⟩,
  ⟨3516727,3801579⟩,
  ⟨3516680,3801537⟩,
  ⟨3516634,3801494⟩,
  ⟨3516587,3801452⟩,
  ⟨3516540,3801409⟩,
  ⟨3516493,3801367⟩,
  ⟨3516447,3801324⟩,
  ⟨3516400,3801282⟩,
  ⟨3516353,3801239⟩,
  ⟨3516307,3801197⟩,
  ⟨3516260,3801154⟩,
  ⟨3516213,3801112⟩,
  ⟨3516166,3801070⟩,
  ⟨3516120,3801027⟩,
  ⟨3516073,3800985⟩,
  ⟨3516026,3800942⟩,
  ⟨3515980,3800900⟩,
  ⟨3515933,3800857⟩,
  ⟨3515886,3800815⟩,
  ⟨3515839,3800772⟩,
  ⟨3515793,3800730⟩,
  ⟨3515746,3800687⟩,
  ⟨3515699,3800645⟩,
  ⟨3515653,3800603⟩,
  ⟨3515606,3800560⟩,
  ⟨3515559,3800518⟩
]

theorem screenA322300Block11648_11680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11648 screenA322300Boundary11680 screenA322300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11648 screenA322300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11680_11712 : List CellEndpoint := [
  ⟨3515513,3800475⟩,
  ⟨3515466,3800433⟩,
  ⟨3515419,3800390⟩,
  ⟨3515373,3800348⟩,
  ⟨3515326,3800306⟩,
  ⟨3515279,3800263⟩,
  ⟨3515233,3800221⟩,
  ⟨3515186,3800178⟩,
  ⟨3515139,3800136⟩,
  ⟨3515093,3800093⟩,
  ⟨3515046,3800051⟩,
  ⟨3514999,3800009⟩,
  ⟨3514953,3799966⟩,
  ⟨3514906,3799924⟩,
  ⟨3514860,3799882⟩,
  ⟨3514813,3799839⟩,
  ⟨3514766,3799797⟩,
  ⟨3514720,3799754⟩,
  ⟨3514673,3799712⟩,
  ⟨3514626,3799670⟩,
  ⟨3514580,3799627⟩,
  ⟨3514533,3799585⟩,
  ⟨3514487,3799543⟩,
  ⟨3514440,3799500⟩,
  ⟨3514393,3799458⟩,
  ⟨3514347,3799416⟩,
  ⟨3514300,3799373⟩,
  ⟨3514254,3799331⟩,
  ⟨3514207,3799288⟩,
  ⟨3514160,3799246⟩,
  ⟨3514114,3799204⟩,
  ⟨3514067,3799161⟩
]

theorem screenA322300Block11680_11712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11680 screenA322300Boundary11712 screenA322300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11680 screenA322300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11712_11744 : List CellEndpoint := [
  ⟨3514021,3799119⟩,
  ⟨3513974,3799077⟩,
  ⟨3513927,3799034⟩,
  ⟨3513881,3798992⟩,
  ⟨3513834,3798950⟩,
  ⟨3513788,3798908⟩,
  ⟨3513741,3798865⟩,
  ⟨3513695,3798823⟩,
  ⟨3513648,3798781⟩,
  ⟨3513602,3798738⟩,
  ⟨3513555,3798696⟩,
  ⟨3513509,3798654⟩,
  ⟨3513462,3798611⟩,
  ⟨3513415,3798569⟩,
  ⟨3513369,3798527⟩,
  ⟨3513322,3798485⟩,
  ⟨3513276,3798442⟩,
  ⟨3513229,3798400⟩,
  ⟨3513183,3798358⟩,
  ⟨3513136,3798316⟩,
  ⟨3513090,3798273⟩,
  ⟨3513043,3798231⟩,
  ⟨3512997,3798189⟩,
  ⟨3512950,3798146⟩,
  ⟨3512904,3798104⟩,
  ⟨3512857,3798062⟩,
  ⟨3512811,3798020⟩,
  ⟨3512764,3797977⟩,
  ⟨3512718,3797935⟩,
  ⟨3512671,3797893⟩,
  ⟨3512625,3797851⟩,
  ⟨3512578,3797809⟩
]

theorem screenA322300Block11712_11744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11712 screenA322300Boundary11744 screenA322300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11712 screenA322300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11744_11776 : List CellEndpoint := [
  ⟨3512532,3797766⟩,
  ⟨3512485,3797724⟩,
  ⟨3512439,3797682⟩,
  ⟨3512393,3797640⟩,
  ⟨3512346,3797597⟩,
  ⟨3512300,3797555⟩,
  ⟨3512253,3797513⟩,
  ⟨3512207,3797471⟩,
  ⟨3512160,3797429⟩,
  ⟨3512114,3797386⟩,
  ⟨3512067,3797344⟩,
  ⟨3512021,3797302⟩,
  ⟨3511975,3797260⟩,
  ⟨3511928,3797218⟩,
  ⟨3511882,3797175⟩,
  ⟨3511835,3797133⟩,
  ⟨3511789,3797091⟩,
  ⟨3511742,3797049⟩,
  ⟨3511696,3797007⟩,
  ⟨3511650,3796965⟩,
  ⟨3511603,3796922⟩,
  ⟨3511557,3796880⟩,
  ⟨3511510,3796838⟩,
  ⟨3511464,3796796⟩,
  ⟨3511418,3796754⟩,
  ⟨3511371,3796712⟩,
  ⟨3511325,3796670⟩,
  ⟨3511278,3796627⟩,
  ⟨3511232,3796585⟩,
  ⟨3511186,3796543⟩,
  ⟨3511139,3796501⟩,
  ⟨3511093,3796459⟩
]

theorem screenA322300Block11744_11776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11744 screenA322300Boundary11776 screenA322300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11744 screenA322300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11264_11328 : List CellEndpoint := screenA322300Rows11264_11296++screenA322300Rows11296_11328
theorem screenA322300Block11264_11328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary11328 screenA322300Rows11264_11328 :=
  screenA322300Block11264_11296.append screenA322300Block11296_11328

def screenA322300Rows11328_11392 : List CellEndpoint := screenA322300Rows11328_11360++screenA322300Rows11360_11392
theorem screenA322300Block11328_11392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11328 screenA322300Boundary11392 screenA322300Rows11328_11392 :=
  screenA322300Block11328_11360.append screenA322300Block11360_11392

def screenA322300Rows11264_11392 : List CellEndpoint := screenA322300Rows11264_11328++screenA322300Rows11328_11392
theorem screenA322300Block11264_11392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary11392 screenA322300Rows11264_11392 :=
  screenA322300Block11264_11328.append screenA322300Block11328_11392

def screenA322300Rows11392_11456 : List CellEndpoint := screenA322300Rows11392_11424++screenA322300Rows11424_11456
theorem screenA322300Block11392_11456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11392 screenA322300Boundary11456 screenA322300Rows11392_11456 :=
  screenA322300Block11392_11424.append screenA322300Block11424_11456

def screenA322300Rows11456_11520 : List CellEndpoint := screenA322300Rows11456_11488++screenA322300Rows11488_11520
theorem screenA322300Block11456_11520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11456 screenA322300Boundary11520 screenA322300Rows11456_11520 :=
  screenA322300Block11456_11488.append screenA322300Block11488_11520

def screenA322300Rows11392_11520 : List CellEndpoint := screenA322300Rows11392_11456++screenA322300Rows11456_11520
theorem screenA322300Block11392_11520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11392 screenA322300Boundary11520 screenA322300Rows11392_11520 :=
  screenA322300Block11392_11456.append screenA322300Block11456_11520

def screenA322300Rows11264_11520 : List CellEndpoint := screenA322300Rows11264_11392++screenA322300Rows11392_11520
theorem screenA322300Block11264_11520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary11520 screenA322300Rows11264_11520 :=
  screenA322300Block11264_11392.append screenA322300Block11392_11520

def screenA322300Rows11520_11584 : List CellEndpoint := screenA322300Rows11520_11552++screenA322300Rows11552_11584
theorem screenA322300Block11520_11584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11520 screenA322300Boundary11584 screenA322300Rows11520_11584 :=
  screenA322300Block11520_11552.append screenA322300Block11552_11584

def screenA322300Rows11584_11648 : List CellEndpoint := screenA322300Rows11584_11616++screenA322300Rows11616_11648
theorem screenA322300Block11584_11648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11584 screenA322300Boundary11648 screenA322300Rows11584_11648 :=
  screenA322300Block11584_11616.append screenA322300Block11616_11648

def screenA322300Rows11520_11648 : List CellEndpoint := screenA322300Rows11520_11584++screenA322300Rows11584_11648
theorem screenA322300Block11520_11648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11520 screenA322300Boundary11648 screenA322300Rows11520_11648 :=
  screenA322300Block11520_11584.append screenA322300Block11584_11648

def screenA322300Rows11648_11712 : List CellEndpoint := screenA322300Rows11648_11680++screenA322300Rows11680_11712
theorem screenA322300Block11648_11712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11648 screenA322300Boundary11712 screenA322300Rows11648_11712 :=
  screenA322300Block11648_11680.append screenA322300Block11680_11712

def screenA322300Rows11712_11776 : List CellEndpoint := screenA322300Rows11712_11744++screenA322300Rows11744_11776
theorem screenA322300Block11712_11776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11712 screenA322300Boundary11776 screenA322300Rows11712_11776 :=
  screenA322300Block11712_11744.append screenA322300Block11744_11776

def screenA322300Rows11648_11776 : List CellEndpoint := screenA322300Rows11648_11712++screenA322300Rows11712_11776
theorem screenA322300Block11648_11776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11648 screenA322300Boundary11776 screenA322300Rows11648_11776 :=
  screenA322300Block11648_11712.append screenA322300Block11712_11776

def screenA322300Rows11520_11776 : List CellEndpoint := screenA322300Rows11520_11648++screenA322300Rows11648_11776
theorem screenA322300Block11520_11776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11520 screenA322300Boundary11776 screenA322300Rows11520_11776 :=
  screenA322300Block11520_11648.append screenA322300Block11648_11776

def screenA322300Rows11264_11776 : List CellEndpoint := screenA322300Rows11264_11520++screenA322300Rows11520_11776
theorem screenA322300Block11264_11776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary11776 screenA322300Rows11264_11776 :=
  screenA322300Block11264_11520.append screenA322300Block11520_11776

end V8.RealModel.ScreenGrid
