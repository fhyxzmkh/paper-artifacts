import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows11264_11296 : List CellEndpoint := [
  ⟨3259729,3564634⟩,
  ⟨3259677,3564587⟩,
  ⟨3259625,3564541⟩,
  ⟨3259573,3564494⟩,
  ⟨3259521,3564448⟩,
  ⟨3259469,3564401⟩,
  ⟨3259417,3564355⟩,
  ⟨3259365,3564308⟩,
  ⟨3259312,3564261⟩,
  ⟨3259260,3564215⟩,
  ⟨3259208,3564168⟩,
  ⟨3259156,3564122⟩,
  ⟨3259104,3564075⟩,
  ⟨3259052,3564029⟩,
  ⟨3259000,3563982⟩,
  ⟨3258948,3563936⟩,
  ⟨3258896,3563889⟩,
  ⟨3258844,3563843⟩,
  ⟨3258791,3563796⟩,
  ⟨3258739,3563750⟩,
  ⟨3258687,3563703⟩,
  ⟨3258635,3563657⟩,
  ⟨3258583,3563610⟩,
  ⟨3258531,3563564⟩,
  ⟨3258479,3563517⟩,
  ⟨3258427,3563471⟩,
  ⟨3258375,3563424⟩,
  ⟨3258323,3563378⟩,
  ⟨3258271,3563331⟩,
  ⟨3258219,3563285⟩,
  ⟨3258167,3563238⟩,
  ⟨3258115,3563192⟩
]

theorem screenA125000Block11264_11296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary11296 screenA125000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11264 screenA125000Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11296_11328 : List CellEndpoint := [
  ⟨3258063,3563145⟩,
  ⟨3258011,3563099⟩,
  ⟨3257959,3563052⟩,
  ⟨3257907,3563006⟩,
  ⟨3257855,3562960⟩,
  ⟨3257803,3562913⟩,
  ⟨3257751,3562867⟩,
  ⟨3257699,3562820⟩,
  ⟨3257647,3562774⟩,
  ⟨3257595,3562727⟩,
  ⟨3257543,3562681⟩,
  ⟨3257491,3562635⟩,
  ⟨3257439,3562588⟩,
  ⟨3257387,3562542⟩,
  ⟨3257335,3562495⟩,
  ⟨3257283,3562449⟩,
  ⟨3257231,3562402⟩,
  ⟨3257179,3562356⟩,
  ⟨3257127,3562310⟩,
  ⟨3257075,3562263⟩,
  ⟨3257023,3562217⟩,
  ⟨3256971,3562171⟩,
  ⟨3256919,3562124⟩,
  ⟨3256867,3562078⟩,
  ⟨3256815,3562031⟩,
  ⟨3256763,3561985⟩,
  ⟨3256711,3561939⟩,
  ⟨3256660,3561892⟩,
  ⟨3256608,3561846⟩,
  ⟨3256556,3561800⟩,
  ⟨3256504,3561753⟩,
  ⟨3256452,3561707⟩
]

theorem screenA125000Block11296_11328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11296 screenA125000Boundary11328 screenA125000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11296 screenA125000Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11328_11360 : List CellEndpoint := [
  ⟨3256400,3561661⟩,
  ⟨3256348,3561614⟩,
  ⟨3256296,3561568⟩,
  ⟨3256244,3561521⟩,
  ⟨3256192,3561475⟩,
  ⟨3256140,3561429⟩,
  ⟨3256089,3561383⟩,
  ⟨3256037,3561336⟩,
  ⟨3255985,3561290⟩,
  ⟨3255933,3561244⟩,
  ⟨3255881,3561197⟩,
  ⟨3255829,3561151⟩,
  ⟨3255777,3561105⟩,
  ⟨3255725,3561058⟩,
  ⟨3255674,3561012⟩,
  ⟨3255622,3560966⟩,
  ⟨3255570,3560919⟩,
  ⟨3255518,3560873⟩,
  ⟨3255466,3560827⟩,
  ⟨3255414,3560781⟩,
  ⟨3255362,3560734⟩,
  ⟨3255311,3560688⟩,
  ⟨3255259,3560642⟩,
  ⟨3255207,3560596⟩,
  ⟨3255155,3560549⟩,
  ⟨3255103,3560503⟩,
  ⟨3255051,3560457⟩,
  ⟨3255000,3560410⟩,
  ⟨3254948,3560364⟩,
  ⟨3254896,3560318⟩,
  ⟨3254844,3560272⟩,
  ⟨3254792,3560226⟩
]

theorem screenA125000Block11328_11360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11328 screenA125000Boundary11360 screenA125000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11328 screenA125000Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11360_11392 : List CellEndpoint := [
  ⟨3254741,3560179⟩,
  ⟨3254689,3560133⟩,
  ⟨3254637,3560087⟩,
  ⟨3254585,3560041⟩,
  ⟨3254533,3559994⟩,
  ⟨3254482,3559948⟩,
  ⟨3254430,3559902⟩,
  ⟨3254378,3559856⟩,
  ⟨3254326,3559810⟩,
  ⟨3254274,3559763⟩,
  ⟨3254223,3559717⟩,
  ⟨3254171,3559671⟩,
  ⟨3254119,3559625⟩,
  ⟨3254067,3559579⟩,
  ⟨3254016,3559532⟩,
  ⟨3253964,3559486⟩,
  ⟨3253912,3559440⟩,
  ⟨3253860,3559394⟩,
  ⟨3253809,3559348⟩,
  ⟨3253757,3559302⟩,
  ⟨3253705,3559255⟩,
  ⟨3253653,3559209⟩,
  ⟨3253602,3559163⟩,
  ⟨3253550,3559117⟩,
  ⟨3253498,3559071⟩,
  ⟨3253446,3559025⟩,
  ⟨3253395,3558978⟩,
  ⟨3253343,3558932⟩,
  ⟨3253291,3558886⟩,
  ⟨3253240,3558840⟩,
  ⟨3253188,3558794⟩,
  ⟨3253136,3558748⟩
]

theorem screenA125000Block11360_11392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11360 screenA125000Boundary11392 screenA125000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11360 screenA125000Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11392_11424 : List CellEndpoint := [
  ⟨3253084,3558702⟩,
  ⟨3253033,3558656⟩,
  ⟨3252981,3558609⟩,
  ⟨3252929,3558563⟩,
  ⟨3252878,3558517⟩,
  ⟨3252826,3558471⟩,
  ⟨3252774,3558425⟩,
  ⟨3252723,3558379⟩,
  ⟨3252671,3558333⟩,
  ⟨3252619,3558287⟩,
  ⟨3252568,3558241⟩,
  ⟨3252516,3558195⟩,
  ⟨3252464,3558149⟩,
  ⟨3252413,3558102⟩,
  ⟨3252361,3558056⟩,
  ⟨3252309,3558010⟩,
  ⟨3252258,3557964⟩,
  ⟨3252206,3557918⟩,
  ⟨3252155,3557872⟩,
  ⟨3252103,3557826⟩,
  ⟨3252051,3557780⟩,
  ⟨3252000,3557734⟩,
  ⟨3251948,3557688⟩,
  ⟨3251896,3557642⟩,
  ⟨3251845,3557596⟩,
  ⟨3251793,3557550⟩,
  ⟨3251742,3557504⟩,
  ⟨3251690,3557458⟩,
  ⟨3251638,3557412⟩,
  ⟨3251587,3557366⟩,
  ⟨3251535,3557320⟩,
  ⟨3251484,3557274⟩
]

theorem screenA125000Block11392_11424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11392 screenA125000Boundary11424 screenA125000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11392 screenA125000Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11424_11456 : List CellEndpoint := [
  ⟨3251432,3557228⟩,
  ⟨3251380,3557182⟩,
  ⟨3251329,3557136⟩,
  ⟨3251277,3557090⟩,
  ⟨3251226,3557044⟩,
  ⟨3251174,3556998⟩,
  ⟨3251123,3556952⟩,
  ⟨3251071,3556906⟩,
  ⟨3251020,3556860⟩,
  ⟨3250968,3556814⟩,
  ⟨3250916,3556768⟩,
  ⟨3250865,3556722⟩,
  ⟨3250813,3556676⟩,
  ⟨3250762,3556630⟩,
  ⟨3250710,3556584⟩,
  ⟨3250659,3556538⟩,
  ⟨3250607,3556492⟩,
  ⟨3250556,3556446⟩,
  ⟨3250504,3556400⟩,
  ⟨3250453,3556354⟩,
  ⟨3250401,3556308⟩,
  ⟨3250350,3556262⟩,
  ⟨3250298,3556216⟩,
  ⟨3250247,3556171⟩,
  ⟨3250195,3556125⟩,
  ⟨3250144,3556079⟩,
  ⟨3250092,3556033⟩,
  ⟨3250041,3555987⟩,
  ⟨3249989,3555941⟩,
  ⟨3249938,3555895⟩,
  ⟨3249886,3555849⟩,
  ⟨3249835,3555803⟩
]

theorem screenA125000Block11424_11456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11424 screenA125000Boundary11456 screenA125000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11424 screenA125000Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11456_11488 : List CellEndpoint := [
  ⟨3249783,3555757⟩,
  ⟨3249732,3555711⟩,
  ⟨3249680,3555666⟩,
  ⟨3249629,3555620⟩,
  ⟨3249577,3555574⟩,
  ⟨3249526,3555528⟩,
  ⟨3249474,3555482⟩,
  ⟨3249423,3555436⟩,
  ⟨3249371,3555390⟩,
  ⟨3249320,3555344⟩,
  ⟨3249268,3555299⟩,
  ⟨3249217,3555253⟩,
  ⟨3249166,3555207⟩,
  ⟨3249114,3555161⟩,
  ⟨3249063,3555115⟩,
  ⟨3249011,3555069⟩,
  ⟨3248960,3555023⟩,
  ⟨3248908,3554978⟩,
  ⟨3248857,3554932⟩,
  ⟨3248806,3554886⟩,
  ⟨3248754,3554840⟩,
  ⟨3248703,3554794⟩,
  ⟨3248651,3554749⟩,
  ⟨3248600,3554703⟩,
  ⟨3248549,3554657⟩,
  ⟨3248497,3554611⟩,
  ⟨3248446,3554565⟩,
  ⟨3248394,3554519⟩,
  ⟨3248343,3554474⟩,
  ⟨3248292,3554428⟩,
  ⟨3248240,3554382⟩,
  ⟨3248189,3554336⟩
]

theorem screenA125000Block11456_11488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11456 screenA125000Boundary11488 screenA125000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11456 screenA125000Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11488_11520 : List CellEndpoint := [
  ⟨3248138,3554291⟩,
  ⟨3248086,3554245⟩,
  ⟨3248035,3554199⟩,
  ⟨3247984,3554153⟩,
  ⟨3247932,3554107⟩,
  ⟨3247881,3554062⟩,
  ⟨3247829,3554016⟩,
  ⟨3247778,3553970⟩,
  ⟨3247727,3553924⟩,
  ⟨3247675,3553879⟩,
  ⟨3247624,3553833⟩,
  ⟨3247573,3553787⟩,
  ⟨3247521,3553741⟩,
  ⟨3247470,3553696⟩,
  ⟨3247419,3553650⟩,
  ⟨3247367,3553604⟩,
  ⟨3247316,3553558⟩,
  ⟨3247265,3553513⟩,
  ⟨3247214,3553467⟩,
  ⟨3247162,3553421⟩,
  ⟨3247111,3553376⟩,
  ⟨3247060,3553330⟩,
  ⟨3247008,3553284⟩,
  ⟨3246957,3553238⟩,
  ⟨3246906,3553193⟩,
  ⟨3246854,3553147⟩,
  ⟨3246803,3553101⟩,
  ⟨3246752,3553056⟩,
  ⟨3246701,3553010⟩,
  ⟨3246649,3552964⟩,
  ⟨3246598,3552919⟩,
  ⟨3246547,3552873⟩
]

theorem screenA125000Block11488_11520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11488 screenA125000Boundary11520 screenA125000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11488 screenA125000Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11520_11552 : List CellEndpoint := [
  ⟨3246496,3552827⟩,
  ⟨3246444,3552782⟩,
  ⟨3246393,3552736⟩,
  ⟨3246342,3552690⟩,
  ⟨3246291,3552645⟩,
  ⟨3246239,3552599⟩,
  ⟨3246188,3552553⟩,
  ⟨3246137,3552508⟩,
  ⟨3246086,3552462⟩,
  ⟨3246034,3552416⟩,
  ⟨3245983,3552371⟩,
  ⟨3245932,3552325⟩,
  ⟨3245881,3552279⟩,
  ⟨3245829,3552234⟩,
  ⟨3245778,3552188⟩,
  ⟨3245727,3552143⟩,
  ⟨3245676,3552097⟩,
  ⟨3245625,3552051⟩,
  ⟨3245573,3552006⟩,
  ⟨3245522,3551960⟩,
  ⟨3245471,3551914⟩,
  ⟨3245420,3551869⟩,
  ⟨3245369,3551823⟩,
  ⟨3245317,3551778⟩,
  ⟨3245266,3551732⟩,
  ⟨3245215,3551687⟩,
  ⟨3245164,3551641⟩,
  ⟨3245113,3551595⟩,
  ⟨3245062,3551550⟩,
  ⟨3245010,3551504⟩,
  ⟨3244959,3551459⟩,
  ⟨3244908,3551413⟩
]

theorem screenA125000Block11520_11552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11520 screenA125000Boundary11552 screenA125000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11520 screenA125000Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11552_11584 : List CellEndpoint := [
  ⟨3244857,3551367⟩,
  ⟨3244806,3551322⟩,
  ⟨3244755,3551276⟩,
  ⟨3244704,3551231⟩,
  ⟨3244652,3551185⟩,
  ⟨3244601,3551140⟩,
  ⟨3244550,3551094⟩,
  ⟨3244499,3551049⟩,
  ⟨3244448,3551003⟩,
  ⟨3244397,3550958⟩,
  ⟨3244346,3550912⟩,
  ⟨3244294,3550867⟩,
  ⟨3244243,3550821⟩,
  ⟨3244192,3550775⟩,
  ⟨3244141,3550730⟩,
  ⟨3244090,3550684⟩,
  ⟨3244039,3550639⟩,
  ⟨3243988,3550593⟩,
  ⟨3243937,3550548⟩,
  ⟨3243886,3550502⟩,
  ⟨3243835,3550457⟩,
  ⟨3243783,3550411⟩,
  ⟨3243732,3550366⟩,
  ⟨3243681,3550320⟩,
  ⟨3243630,3550275⟩,
  ⟨3243579,3550230⟩,
  ⟨3243528,3550184⟩,
  ⟨3243477,3550139⟩,
  ⟨3243426,3550093⟩,
  ⟨3243375,3550048⟩,
  ⟨3243324,3550002⟩,
  ⟨3243273,3549957⟩
]

theorem screenA125000Block11552_11584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11552 screenA125000Boundary11584 screenA125000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11552 screenA125000Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11584_11616 : List CellEndpoint := [
  ⟨3243222,3549911⟩,
  ⟨3243171,3549866⟩,
  ⟨3243120,3549820⟩,
  ⟨3243069,3549775⟩,
  ⟨3243018,3549729⟩,
  ⟨3242967,3549684⟩,
  ⟨3242915,3549639⟩,
  ⟨3242864,3549593⟩,
  ⟨3242813,3549548⟩,
  ⟨3242762,3549502⟩,
  ⟨3242711,3549457⟩,
  ⟨3242660,3549411⟩,
  ⟨3242609,3549366⟩,
  ⟨3242558,3549321⟩,
  ⟨3242507,3549275⟩,
  ⟨3242456,3549230⟩,
  ⟨3242405,3549184⟩,
  ⟨3242354,3549139⟩,
  ⟨3242303,3549094⟩,
  ⟨3242252,3549048⟩,
  ⟨3242201,3549003⟩,
  ⟨3242150,3548957⟩,
  ⟨3242099,3548912⟩,
  ⟨3242049,3548867⟩,
  ⟨3241998,3548821⟩,
  ⟨3241947,3548776⟩,
  ⟨3241896,3548731⟩,
  ⟨3241845,3548685⟩,
  ⟨3241794,3548640⟩,
  ⟨3241743,3548595⟩,
  ⟨3241692,3548549⟩,
  ⟨3241641,3548504⟩
]

theorem screenA125000Block11584_11616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11584 screenA125000Boundary11616 screenA125000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11584 screenA125000Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11616_11648 : List CellEndpoint := [
  ⟨3241590,3548459⟩,
  ⟨3241539,3548413⟩,
  ⟨3241488,3548368⟩,
  ⟨3241437,3548322⟩,
  ⟨3241386,3548277⟩,
  ⟨3241335,3548232⟩,
  ⟨3241284,3548187⟩,
  ⟨3241233,3548141⟩,
  ⟨3241183,3548096⟩,
  ⟨3241132,3548051⟩,
  ⟨3241081,3548005⟩,
  ⟨3241030,3547960⟩,
  ⟨3240979,3547915⟩,
  ⟨3240928,3547869⟩,
  ⟨3240877,3547824⟩,
  ⟨3240826,3547779⟩,
  ⟨3240775,3547733⟩,
  ⟨3240724,3547688⟩,
  ⟨3240673,3547643⟩,
  ⟨3240623,3547598⟩,
  ⟨3240572,3547552⟩,
  ⟨3240521,3547507⟩,
  ⟨3240470,3547462⟩,
  ⟨3240419,3547416⟩,
  ⟨3240368,3547371⟩,
  ⟨3240317,3547326⟩,
  ⟨3240267,3547281⟩,
  ⟨3240216,3547235⟩,
  ⟨3240165,3547190⟩,
  ⟨3240114,3547145⟩,
  ⟨3240063,3547100⟩,
  ⟨3240012,3547054⟩
]

theorem screenA125000Block11616_11648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11616 screenA125000Boundary11648 screenA125000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11616 screenA125000Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11648_11680 : List CellEndpoint := [
  ⟨3239961,3547009⟩,
  ⟨3239911,3546964⟩,
  ⟨3239860,3546919⟩,
  ⟨3239809,3546874⟩,
  ⟨3239758,3546828⟩,
  ⟨3239707,3546783⟩,
  ⟨3239656,3546738⟩,
  ⟨3239606,3546693⟩,
  ⟨3239555,3546647⟩,
  ⟨3239504,3546602⟩,
  ⟨3239453,3546557⟩,
  ⟨3239402,3546512⟩,
  ⟨3239352,3546467⟩,
  ⟨3239301,3546421⟩,
  ⟨3239250,3546376⟩,
  ⟨3239199,3546331⟩,
  ⟨3239148,3546286⟩,
  ⟨3239098,3546241⟩,
  ⟨3239047,3546196⟩,
  ⟨3238996,3546150⟩,
  ⟨3238945,3546105⟩,
  ⟨3238895,3546060⟩,
  ⟨3238844,3546015⟩,
  ⟨3238793,3545970⟩,
  ⟨3238742,3545925⟩,
  ⟨3238691,3545879⟩,
  ⟨3238641,3545834⟩,
  ⟨3238590,3545789⟩,
  ⟨3238539,3545744⟩,
  ⟨3238488,3545699⟩,
  ⟨3238438,3545654⟩,
  ⟨3238387,3545609⟩
]

theorem screenA125000Block11648_11680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11648 screenA125000Boundary11680 screenA125000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11648 screenA125000Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11680_11712 : List CellEndpoint := [
  ⟨3238336,3545563⟩,
  ⟨3238286,3545518⟩,
  ⟨3238235,3545473⟩,
  ⟨3238184,3545428⟩,
  ⟨3238133,3545383⟩,
  ⟨3238083,3545338⟩,
  ⟨3238032,3545293⟩,
  ⟨3237981,3545248⟩,
  ⟨3237931,3545202⟩,
  ⟨3237880,3545157⟩,
  ⟨3237829,3545112⟩,
  ⟨3237778,3545067⟩,
  ⟨3237728,3545022⟩,
  ⟨3237677,3544977⟩,
  ⟨3237626,3544932⟩,
  ⟨3237576,3544887⟩,
  ⟨3237525,3544842⟩,
  ⟨3237474,3544797⟩,
  ⟨3237424,3544752⟩,
  ⟨3237373,3544707⟩,
  ⟨3237322,3544662⟩,
  ⟨3237272,3544616⟩,
  ⟨3237221,3544571⟩,
  ⟨3237170,3544526⟩,
  ⟨3237120,3544481⟩,
  ⟨3237069,3544436⟩,
  ⟨3237018,3544391⟩,
  ⟨3236968,3544346⟩,
  ⟨3236917,3544301⟩,
  ⟨3236866,3544256⟩,
  ⟨3236816,3544211⟩,
  ⟨3236765,3544166⟩
]

theorem screenA125000Block11680_11712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11680 screenA125000Boundary11712 screenA125000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11680 screenA125000Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11712_11744 : List CellEndpoint := [
  ⟨3236715,3544121⟩,
  ⟨3236664,3544076⟩,
  ⟨3236613,3544031⟩,
  ⟨3236563,3543986⟩,
  ⟨3236512,3543941⟩,
  ⟨3236461,3543896⟩,
  ⟨3236411,3543851⟩,
  ⟨3236360,3543806⟩,
  ⟨3236310,3543761⟩,
  ⟨3236259,3543716⟩,
  ⟨3236208,3543671⟩,
  ⟨3236158,3543626⟩,
  ⟨3236107,3543581⟩,
  ⟨3236057,3543536⟩,
  ⟨3236006,3543491⟩,
  ⟨3235956,3543446⟩,
  ⟨3235905,3543401⟩,
  ⟨3235854,3543356⟩,
  ⟨3235804,3543311⟩,
  ⟨3235753,3543266⟩,
  ⟨3235703,3543221⟩,
  ⟨3235652,3543176⟩,
  ⟨3235602,3543131⟩,
  ⟨3235551,3543086⟩,
  ⟨3235500,3543041⟩,
  ⟨3235450,3542997⟩,
  ⟨3235399,3542952⟩,
  ⟨3235349,3542907⟩,
  ⟨3235298,3542862⟩,
  ⟨3235248,3542817⟩,
  ⟨3235197,3542772⟩,
  ⟨3235147,3542727⟩
]

theorem screenA125000Block11712_11744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11712 screenA125000Boundary11744 screenA125000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11712 screenA125000Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11744_11776 : List CellEndpoint := [
  ⟨3235096,3542682⟩,
  ⟨3235046,3542637⟩,
  ⟨3234995,3542592⟩,
  ⟨3234945,3542547⟩,
  ⟨3234894,3542502⟩,
  ⟨3234844,3542458⟩,
  ⟨3234793,3542413⟩,
  ⟨3234743,3542368⟩,
  ⟨3234692,3542323⟩,
  ⟨3234642,3542278⟩,
  ⟨3234591,3542233⟩,
  ⟨3234541,3542188⟩,
  ⟨3234490,3542143⟩,
  ⟨3234440,3542098⟩,
  ⟨3234389,3542054⟩,
  ⟨3234339,3542009⟩,
  ⟨3234288,3541964⟩,
  ⟨3234238,3541919⟩,
  ⟨3234187,3541874⟩,
  ⟨3234137,3541829⟩,
  ⟨3234086,3541784⟩,
  ⟨3234036,3541740⟩,
  ⟨3233985,3541695⟩,
  ⟨3233935,3541650⟩,
  ⟨3233884,3541605⟩,
  ⟨3233834,3541560⟩,
  ⟨3233784,3541515⟩,
  ⟨3233733,3541471⟩,
  ⟨3233683,3541426⟩,
  ⟨3233632,3541381⟩,
  ⟨3233582,3541336⟩,
  ⟨3233531,3541291⟩
]

theorem screenA125000Block11744_11776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11744 screenA125000Boundary11776 screenA125000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11744 screenA125000Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11264_11328 : List CellEndpoint := screenA125000Rows11264_11296++screenA125000Rows11296_11328
theorem screenA125000Block11264_11328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary11328 screenA125000Rows11264_11328 :=
  screenA125000Block11264_11296.append screenA125000Block11296_11328

def screenA125000Rows11328_11392 : List CellEndpoint := screenA125000Rows11328_11360++screenA125000Rows11360_11392
theorem screenA125000Block11328_11392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11328 screenA125000Boundary11392 screenA125000Rows11328_11392 :=
  screenA125000Block11328_11360.append screenA125000Block11360_11392

def screenA125000Rows11264_11392 : List CellEndpoint := screenA125000Rows11264_11328++screenA125000Rows11328_11392
theorem screenA125000Block11264_11392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary11392 screenA125000Rows11264_11392 :=
  screenA125000Block11264_11328.append screenA125000Block11328_11392

def screenA125000Rows11392_11456 : List CellEndpoint := screenA125000Rows11392_11424++screenA125000Rows11424_11456
theorem screenA125000Block11392_11456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11392 screenA125000Boundary11456 screenA125000Rows11392_11456 :=
  screenA125000Block11392_11424.append screenA125000Block11424_11456

def screenA125000Rows11456_11520 : List CellEndpoint := screenA125000Rows11456_11488++screenA125000Rows11488_11520
theorem screenA125000Block11456_11520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11456 screenA125000Boundary11520 screenA125000Rows11456_11520 :=
  screenA125000Block11456_11488.append screenA125000Block11488_11520

def screenA125000Rows11392_11520 : List CellEndpoint := screenA125000Rows11392_11456++screenA125000Rows11456_11520
theorem screenA125000Block11392_11520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11392 screenA125000Boundary11520 screenA125000Rows11392_11520 :=
  screenA125000Block11392_11456.append screenA125000Block11456_11520

def screenA125000Rows11264_11520 : List CellEndpoint := screenA125000Rows11264_11392++screenA125000Rows11392_11520
theorem screenA125000Block11264_11520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary11520 screenA125000Rows11264_11520 :=
  screenA125000Block11264_11392.append screenA125000Block11392_11520

def screenA125000Rows11520_11584 : List CellEndpoint := screenA125000Rows11520_11552++screenA125000Rows11552_11584
theorem screenA125000Block11520_11584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11520 screenA125000Boundary11584 screenA125000Rows11520_11584 :=
  screenA125000Block11520_11552.append screenA125000Block11552_11584

def screenA125000Rows11584_11648 : List CellEndpoint := screenA125000Rows11584_11616++screenA125000Rows11616_11648
theorem screenA125000Block11584_11648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11584 screenA125000Boundary11648 screenA125000Rows11584_11648 :=
  screenA125000Block11584_11616.append screenA125000Block11616_11648

def screenA125000Rows11520_11648 : List CellEndpoint := screenA125000Rows11520_11584++screenA125000Rows11584_11648
theorem screenA125000Block11520_11648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11520 screenA125000Boundary11648 screenA125000Rows11520_11648 :=
  screenA125000Block11520_11584.append screenA125000Block11584_11648

def screenA125000Rows11648_11712 : List CellEndpoint := screenA125000Rows11648_11680++screenA125000Rows11680_11712
theorem screenA125000Block11648_11712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11648 screenA125000Boundary11712 screenA125000Rows11648_11712 :=
  screenA125000Block11648_11680.append screenA125000Block11680_11712

def screenA125000Rows11712_11776 : List CellEndpoint := screenA125000Rows11712_11744++screenA125000Rows11744_11776
theorem screenA125000Block11712_11776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11712 screenA125000Boundary11776 screenA125000Rows11712_11776 :=
  screenA125000Block11712_11744.append screenA125000Block11744_11776

def screenA125000Rows11648_11776 : List CellEndpoint := screenA125000Rows11648_11712++screenA125000Rows11712_11776
theorem screenA125000Block11648_11776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11648 screenA125000Boundary11776 screenA125000Rows11648_11776 :=
  screenA125000Block11648_11712.append screenA125000Block11712_11776

def screenA125000Rows11520_11776 : List CellEndpoint := screenA125000Rows11520_11648++screenA125000Rows11648_11776
theorem screenA125000Block11520_11776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11520 screenA125000Boundary11776 screenA125000Rows11520_11776 :=
  screenA125000Block11520_11648.append screenA125000Block11648_11776

def screenA125000Rows11264_11776 : List CellEndpoint := screenA125000Rows11264_11520++screenA125000Rows11520_11776
theorem screenA125000Block11264_11776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary11776 screenA125000Rows11264_11776 :=
  screenA125000Block11264_11520.append screenA125000Block11520_11776

end V8.RealModel.ScreenGrid
