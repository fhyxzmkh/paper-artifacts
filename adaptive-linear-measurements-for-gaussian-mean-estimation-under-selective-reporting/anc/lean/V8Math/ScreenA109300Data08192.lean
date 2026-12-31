import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows08192_08224 : List CellEndpoint := [
  ⟨3399795,3690683⟩,
  ⟨3399728,3690621⟩,
  ⟨3399660,3690559⟩,
  ⟨3399593,3690497⟩,
  ⟨3399525,3690435⟩,
  ⟨3399458,3690373⟩,
  ⟨3399390,3690311⟩,
  ⟨3399323,3690249⟩,
  ⟨3399255,3690187⟩,
  ⟨3399188,3690125⟩,
  ⟨3399120,3690063⟩,
  ⟨3399053,3690001⟩,
  ⟨3398985,3689939⟩,
  ⟨3398918,3689877⟩,
  ⟨3398850,3689815⟩,
  ⟨3398783,3689753⟩,
  ⟨3398716,3689691⟩,
  ⟨3398648,3689629⟩,
  ⟨3398581,3689567⟩,
  ⟨3398513,3689505⟩,
  ⟨3398446,3689443⟩,
  ⟨3398379,3689381⟩,
  ⟨3398311,3689319⟩,
  ⟨3398244,3689257⟩,
  ⟨3398176,3689195⟩,
  ⟨3398109,3689133⟩,
  ⟨3398042,3689071⟩,
  ⟨3397974,3689009⟩,
  ⟨3397907,3688947⟩,
  ⟨3397839,3688885⟩,
  ⟨3397772,3688824⟩,
  ⟨3397705,3688762⟩
]

theorem screenA109300Block08192_08224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary08224 screenA109300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8192 screenA109300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08224_08256 : List CellEndpoint := [
  ⟨3397637,3688700⟩,
  ⟨3397570,3688638⟩,
  ⟨3397503,3688576⟩,
  ⟨3397436,3688514⟩,
  ⟨3397368,3688452⟩,
  ⟨3397301,3688390⟩,
  ⟨3397234,3688329⟩,
  ⟨3397166,3688267⟩,
  ⟨3397099,3688205⟩,
  ⟨3397032,3688143⟩,
  ⟨3396964,3688081⟩,
  ⟨3396897,3688019⟩,
  ⟨3396830,3687958⟩,
  ⟨3396763,3687896⟩,
  ⟨3396695,3687834⟩,
  ⟨3396628,3687772⟩,
  ⟨3396561,3687710⟩,
  ⟨3396494,3687649⟩,
  ⟨3396427,3687587⟩,
  ⟨3396359,3687525⟩,
  ⟨3396292,3687463⟩,
  ⟨3396225,3687402⟩,
  ⟨3396158,3687340⟩,
  ⟨3396091,3687278⟩,
  ⟨3396023,3687216⟩,
  ⟨3395956,3687155⟩,
  ⟨3395889,3687093⟩,
  ⟨3395822,3687031⟩,
  ⟨3395755,3686970⟩,
  ⟨3395688,3686908⟩,
  ⟨3395621,3686846⟩,
  ⟨3395553,3686785⟩
]

theorem screenA109300Block08224_08256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08224 screenA109300Boundary08256 screenA109300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8224 screenA109300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08256_08288 : List CellEndpoint := [
  ⟨3395486,3686723⟩,
  ⟨3395419,3686661⟩,
  ⟨3395352,3686600⟩,
  ⟨3395285,3686538⟩,
  ⟨3395218,3686476⟩,
  ⟨3395151,3686415⟩,
  ⟨3395084,3686353⟩,
  ⟨3395017,3686291⟩,
  ⟨3394950,3686230⟩,
  ⟨3394883,3686168⟩,
  ⟨3394816,3686106⟩,
  ⟨3394748,3686045⟩,
  ⟨3394681,3685983⟩,
  ⟨3394614,3685922⟩,
  ⟨3394547,3685860⟩,
  ⟨3394480,3685798⟩,
  ⟨3394413,3685737⟩,
  ⟨3394346,3685675⟩,
  ⟨3394279,3685614⟩,
  ⟨3394212,3685552⟩,
  ⟨3394145,3685491⟩,
  ⟨3394078,3685429⟩,
  ⟨3394011,3685368⟩,
  ⟨3393944,3685306⟩,
  ⟨3393877,3685245⟩,
  ⟨3393810,3685183⟩,
  ⟨3393744,3685122⟩,
  ⟨3393677,3685060⟩,
  ⟨3393610,3684999⟩,
  ⟨3393543,3684937⟩,
  ⟨3393476,3684876⟩,
  ⟨3393409,3684814⟩
]

theorem screenA109300Block08256_08288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08256 screenA109300Boundary08288 screenA109300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8256 screenA109300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08288_08320 : List CellEndpoint := [
  ⟨3393342,3684753⟩,
  ⟨3393275,3684691⟩,
  ⟨3393208,3684630⟩,
  ⟨3393141,3684568⟩,
  ⟨3393074,3684507⟩,
  ⟨3393008,3684445⟩,
  ⟨3392941,3684384⟩,
  ⟨3392874,3684323⟩,
  ⟨3392807,3684261⟩,
  ⟨3392740,3684200⟩,
  ⟨3392673,3684138⟩,
  ⟨3392606,3684077⟩,
  ⟨3392540,3684016⟩,
  ⟨3392473,3683954⟩,
  ⟨3392406,3683893⟩,
  ⟨3392339,3683831⟩,
  ⟨3392272,3683770⟩,
  ⟨3392206,3683709⟩,
  ⟨3392139,3683647⟩,
  ⟨3392072,3683586⟩,
  ⟨3392005,3683525⟩,
  ⟨3391938,3683463⟩,
  ⟨3391872,3683402⟩,
  ⟨3391805,3683341⟩,
  ⟨3391738,3683279⟩,
  ⟨3391671,3683218⟩,
  ⟨3391605,3683157⟩,
  ⟨3391538,3683095⟩,
  ⟨3391471,3683034⟩,
  ⟨3391404,3682973⟩,
  ⟨3391338,3682912⟩,
  ⟨3391271,3682850⟩
]

theorem screenA109300Block08288_08320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08288 screenA109300Boundary08320 screenA109300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8288 screenA109300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08320_08352 : List CellEndpoint := [
  ⟨3391204,3682789⟩,
  ⟨3391138,3682728⟩,
  ⟨3391071,3682667⟩,
  ⟨3391004,3682605⟩,
  ⟨3390938,3682544⟩,
  ⟨3390871,3682483⟩,
  ⟨3390804,3682422⟩,
  ⟨3390738,3682360⟩,
  ⟨3390671,3682299⟩,
  ⟨3390604,3682238⟩,
  ⟨3390538,3682177⟩,
  ⟨3390471,3682116⟩,
  ⟨3390404,3682054⟩,
  ⟨3390338,3681993⟩,
  ⟨3390271,3681932⟩,
  ⟨3390205,3681871⟩,
  ⟨3390138,3681810⟩,
  ⟨3390071,3681749⟩,
  ⟨3390005,3681687⟩,
  ⟨3389938,3681626⟩,
  ⟨3389872,3681565⟩,
  ⟨3389805,3681504⟩,
  ⟨3389738,3681443⟩,
  ⟨3389672,3681382⟩,
  ⟨3389605,3681321⟩,
  ⟨3389539,3681260⟩,
  ⟨3389472,3681199⟩,
  ⟨3389406,3681137⟩,
  ⟨3389339,3681076⟩,
  ⟨3389273,3681015⟩,
  ⟨3389206,3680954⟩,
  ⟨3389140,3680893⟩
]

theorem screenA109300Block08320_08352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08320 screenA109300Boundary08352 screenA109300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8320 screenA109300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08352_08384 : List CellEndpoint := [
  ⟨3389073,3680832⟩,
  ⟨3389007,3680771⟩,
  ⟨3388940,3680710⟩,
  ⟨3388874,3680649⟩,
  ⟨3388807,3680588⟩,
  ⟨3388741,3680527⟩,
  ⟨3388674,3680466⟩,
  ⟨3388608,3680405⟩,
  ⟨3388541,3680344⟩,
  ⟨3388475,3680283⟩,
  ⟨3388409,3680222⟩,
  ⟨3388342,3680161⟩,
  ⟨3388276,3680100⟩,
  ⟨3388209,3680039⟩,
  ⟨3388143,3679978⟩,
  ⟨3388077,3679917⟩,
  ⟨3388010,3679856⟩,
  ⟨3387944,3679795⟩,
  ⟨3387877,3679734⟩,
  ⟨3387811,3679673⟩,
  ⟨3387745,3679612⟩,
  ⟨3387678,3679551⟩,
  ⟨3387612,3679491⟩,
  ⟨3387546,3679430⟩,
  ⟨3387479,3679369⟩,
  ⟨3387413,3679308⟩,
  ⟨3387346,3679247⟩,
  ⟨3387280,3679186⟩,
  ⟨3387214,3679125⟩,
  ⟨3387148,3679064⟩,
  ⟨3387081,3679003⟩,
  ⟨3387015,3678943⟩
]

theorem screenA109300Block08352_08384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08352 screenA109300Boundary08384 screenA109300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8352 screenA109300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08384_08416 : List CellEndpoint := [
  ⟨3386949,3678882⟩,
  ⟨3386882,3678821⟩,
  ⟨3386816,3678760⟩,
  ⟨3386750,3678699⟩,
  ⟨3386684,3678638⟩,
  ⟨3386617,3678578⟩,
  ⟨3386551,3678517⟩,
  ⟨3386485,3678456⟩,
  ⟨3386419,3678395⟩,
  ⟨3386352,3678334⟩,
  ⟨3386286,3678274⟩,
  ⟨3386220,3678213⟩,
  ⟨3386154,3678152⟩,
  ⟨3386087,3678091⟩,
  ⟨3386021,3678031⟩,
  ⟨3385955,3677970⟩,
  ⟨3385889,3677909⟩,
  ⟨3385823,3677848⟩,
  ⟨3385756,3677788⟩,
  ⟨3385690,3677727⟩,
  ⟨3385624,3677666⟩,
  ⟨3385558,3677605⟩,
  ⟨3385492,3677545⟩,
  ⟨3385426,3677484⟩,
  ⟨3385360,3677423⟩,
  ⟨3385293,3677363⟩,
  ⟨3385227,3677302⟩,
  ⟨3385161,3677241⟩,
  ⟨3385095,3677181⟩,
  ⟨3385029,3677120⟩,
  ⟨3384963,3677059⟩,
  ⟨3384897,3676999⟩
]

theorem screenA109300Block08384_08416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08384 screenA109300Boundary08416 screenA109300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8384 screenA109300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08416_08448 : List CellEndpoint := [
  ⟨3384831,3676938⟩,
  ⟨3384765,3676877⟩,
  ⟨3384699,3676817⟩,
  ⟨3384632,3676756⟩,
  ⟨3384566,3676695⟩,
  ⟨3384500,3676635⟩,
  ⟨3384434,3676574⟩,
  ⟨3384368,3676514⟩,
  ⟨3384302,3676453⟩,
  ⟨3384236,3676392⟩,
  ⟨3384170,3676332⟩,
  ⟨3384104,3676271⟩,
  ⟨3384038,3676211⟩,
  ⟨3383972,3676150⟩,
  ⟨3383906,3676089⟩,
  ⟨3383840,3676029⟩,
  ⟨3383774,3675968⟩,
  ⟨3383708,3675908⟩,
  ⟨3383642,3675847⟩,
  ⟨3383576,3675787⟩,
  ⟨3383510,3675726⟩,
  ⟨3383444,3675666⟩,
  ⟨3383378,3675605⟩,
  ⟨3383312,3675545⟩,
  ⟨3383247,3675484⟩,
  ⟨3383181,3675424⟩,
  ⟨3383115,3675363⟩,
  ⟨3383049,3675303⟩,
  ⟨3382983,3675242⟩,
  ⟨3382917,3675182⟩,
  ⟨3382851,3675121⟩,
  ⟨3382785,3675061⟩
]

theorem screenA109300Block08416_08448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08416 screenA109300Boundary08448 screenA109300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8416 screenA109300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08448_08480 : List CellEndpoint := [
  ⟨3382719,3675000⟩,
  ⟨3382653,3674940⟩,
  ⟨3382588,3674880⟩,
  ⟨3382522,3674819⟩,
  ⟨3382456,3674759⟩,
  ⟨3382390,3674698⟩,
  ⟨3382324,3674638⟩,
  ⟨3382258,3674578⟩,
  ⟨3382192,3674517⟩,
  ⟨3382127,3674457⟩,
  ⟨3382061,3674396⟩,
  ⟨3381995,3674336⟩,
  ⟨3381929,3674276⟩,
  ⟨3381863,3674215⟩,
  ⟨3381797,3674155⟩,
  ⟨3381732,3674095⟩,
  ⟨3381666,3674034⟩,
  ⟨3381600,3673974⟩,
  ⟨3381534,3673914⟩,
  ⟨3381469,3673853⟩,
  ⟨3381403,3673793⟩,
  ⟨3381337,3673733⟩,
  ⟨3381271,3673672⟩,
  ⟨3381206,3673612⟩,
  ⟨3381140,3673552⟩,
  ⟨3381074,3673491⟩,
  ⟨3381008,3673431⟩,
  ⟨3380943,3673371⟩,
  ⟨3380877,3673311⟩,
  ⟨3380811,3673250⟩,
  ⟨3380745,3673190⟩,
  ⟨3380680,3673130⟩
]

theorem screenA109300Block08448_08480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08448 screenA109300Boundary08480 screenA109300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8448 screenA109300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08480_08512 : List CellEndpoint := [
  ⟨3380614,3673069⟩,
  ⟨3380548,3673009⟩,
  ⟨3380483,3672949⟩,
  ⟨3380417,3672889⟩,
  ⟨3380351,3672829⟩,
  ⟨3380286,3672768⟩,
  ⟨3380220,3672708⟩,
  ⟨3380154,3672648⟩,
  ⟨3380089,3672588⟩,
  ⟨3380023,3672528⟩,
  ⟨3379958,3672467⟩,
  ⟨3379892,3672407⟩,
  ⟨3379826,3672347⟩,
  ⟨3379761,3672287⟩,
  ⟨3379695,3672227⟩,
  ⟨3379630,3672167⟩,
  ⟨3379564,3672106⟩,
  ⟨3379498,3672046⟩,
  ⟨3379433,3671986⟩,
  ⟨3379367,3671926⟩,
  ⟨3379302,3671866⟩,
  ⟨3379236,3671806⟩,
  ⟨3379171,3671746⟩,
  ⟨3379105,3671686⟩,
  ⟨3379039,3671625⟩,
  ⟨3378974,3671565⟩,
  ⟨3378908,3671505⟩,
  ⟨3378843,3671445⟩,
  ⟨3378777,3671385⟩,
  ⟨3378712,3671325⟩,
  ⟨3378646,3671265⟩,
  ⟨3378581,3671205⟩
]

theorem screenA109300Block08480_08512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08480 screenA109300Boundary08512 screenA109300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8480 screenA109300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08512_08544 : List CellEndpoint := [
  ⟨3378515,3671145⟩,
  ⟨3378450,3671085⟩,
  ⟨3378384,3671025⟩,
  ⟨3378319,3670965⟩,
  ⟨3378253,3670905⟩,
  ⟨3378188,3670845⟩,
  ⟨3378123,3670785⟩,
  ⟨3378057,3670725⟩,
  ⟨3377992,3670665⟩,
  ⟨3377926,3670605⟩,
  ⟨3377861,3670545⟩,
  ⟨3377795,3670485⟩,
  ⟨3377730,3670425⟩,
  ⟨3377665,3670365⟩,
  ⟨3377599,3670305⟩,
  ⟨3377534,3670245⟩,
  ⟨3377468,3670185⟩,
  ⟨3377403,3670125⟩,
  ⟨3377338,3670065⟩,
  ⟨3377272,3670005⟩,
  ⟨3377207,3669945⟩,
  ⟨3377142,3669885⟩,
  ⟨3377076,3669825⟩,
  ⟨3377011,3669765⟩,
  ⟨3376945,3669706⟩,
  ⟨3376880,3669646⟩,
  ⟨3376815,3669586⟩,
  ⟨3376749,3669526⟩,
  ⟨3376684,3669466⟩,
  ⟨3376619,3669406⟩,
  ⟨3376554,3669346⟩,
  ⟨3376488,3669286⟩
]

theorem screenA109300Block08512_08544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08512 screenA109300Boundary08544 screenA109300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8512 screenA109300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08544_08576 : List CellEndpoint := [
  ⟨3376423,3669227⟩,
  ⟨3376358,3669167⟩,
  ⟨3376292,3669107⟩,
  ⟨3376227,3669047⟩,
  ⟨3376162,3668987⟩,
  ⟨3376097,3668927⟩,
  ⟨3376031,3668868⟩,
  ⟨3375966,3668808⟩,
  ⟨3375901,3668748⟩,
  ⟨3375836,3668688⟩,
  ⟨3375770,3668628⟩,
  ⟨3375705,3668569⟩,
  ⟨3375640,3668509⟩,
  ⟨3375575,3668449⟩,
  ⟨3375510,3668389⟩,
  ⟨3375444,3668330⟩,
  ⟨3375379,3668270⟩,
  ⟨3375314,3668210⟩,
  ⟨3375249,3668150⟩,
  ⟨3375184,3668091⟩,
  ⟨3375119,3668031⟩,
  ⟨3375053,3667971⟩,
  ⟨3374988,3667911⟩,
  ⟨3374923,3667852⟩,
  ⟨3374858,3667792⟩,
  ⟨3374793,3667732⟩,
  ⟨3374728,3667673⟩,
  ⟨3374663,3667613⟩,
  ⟨3374597,3667553⟩,
  ⟨3374532,3667494⟩,
  ⟨3374467,3667434⟩,
  ⟨3374402,3667374⟩
]

theorem screenA109300Block08544_08576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08544 screenA109300Boundary08576 screenA109300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8544 screenA109300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08576_08608 : List CellEndpoint := [
  ⟨3374337,3667315⟩,
  ⟨3374272,3667255⟩,
  ⟨3374207,3667195⟩,
  ⟨3374142,3667136⟩,
  ⟨3374077,3667076⟩,
  ⟨3374012,3667016⟩,
  ⟨3373947,3666957⟩,
  ⟨3373882,3666897⟩,
  ⟨3373816,3666838⟩,
  ⟨3373751,3666778⟩,
  ⟨3373686,3666718⟩,
  ⟨3373621,3666659⟩,
  ⟨3373556,3666599⟩,
  ⟨3373491,3666540⟩,
  ⟨3373426,3666480⟩,
  ⟨3373361,3666421⟩,
  ⟨3373296,3666361⟩,
  ⟨3373231,3666301⟩,
  ⟨3373166,3666242⟩,
  ⟨3373101,3666182⟩,
  ⟨3373036,3666123⟩,
  ⟨3372971,3666063⟩,
  ⟨3372906,3666004⟩,
  ⟨3372841,3665944⟩,
  ⟨3372776,3665885⟩,
  ⟨3372711,3665825⟩,
  ⟨3372647,3665766⟩,
  ⟨3372582,3665706⟩,
  ⟨3372517,3665647⟩,
  ⟨3372452,3665587⟩,
  ⟨3372387,3665528⟩,
  ⟨3372322,3665468⟩
]

theorem screenA109300Block08576_08608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08576 screenA109300Boundary08608 screenA109300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8576 screenA109300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08608_08640 : List CellEndpoint := [
  ⟨3372257,3665409⟩,
  ⟨3372192,3665349⟩,
  ⟨3372127,3665290⟩,
  ⟨3372062,3665231⟩,
  ⟨3371997,3665171⟩,
  ⟨3371933,3665112⟩,
  ⟨3371868,3665052⟩,
  ⟨3371803,3664993⟩,
  ⟨3371738,3664933⟩,
  ⟨3371673,3664874⟩,
  ⟨3371608,3664815⟩,
  ⟨3371543,3664755⟩,
  ⟨3371479,3664696⟩,
  ⟨3371414,3664636⟩,
  ⟨3371349,3664577⟩,
  ⟨3371284,3664518⟩,
  ⟨3371219,3664458⟩,
  ⟨3371155,3664399⟩,
  ⟨3371090,3664340⟩,
  ⟨3371025,3664280⟩,
  ⟨3370960,3664221⟩,
  ⟨3370895,3664162⟩,
  ⟨3370831,3664102⟩,
  ⟨3370766,3664043⟩,
  ⟨3370701,3663984⟩,
  ⟨3370636,3663924⟩,
  ⟨3370572,3663865⟩,
  ⟨3370507,3663806⟩,
  ⟨3370442,3663746⟩,
  ⟨3370377,3663687⟩,
  ⟨3370313,3663628⟩,
  ⟨3370248,3663569⟩
]

theorem screenA109300Block08608_08640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08608 screenA109300Boundary08640 screenA109300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8608 screenA109300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08640_08672 : List CellEndpoint := [
  ⟨3370183,3663509⟩,
  ⟨3370119,3663450⟩,
  ⟨3370054,3663391⟩,
  ⟨3369989,3663332⟩,
  ⟨3369924,3663272⟩,
  ⟨3369860,3663213⟩,
  ⟨3369795,3663154⟩,
  ⟨3369730,3663095⟩,
  ⟨3369666,3663035⟩,
  ⟨3369601,3662976⟩,
  ⟨3369537,3662917⟩,
  ⟨3369472,3662858⟩,
  ⟨3369407,3662799⟩,
  ⟨3369343,3662739⟩,
  ⟨3369278,3662680⟩,
  ⟨3369213,3662621⟩,
  ⟨3369149,3662562⟩,
  ⟨3369084,3662503⟩,
  ⟨3369020,3662444⟩,
  ⟨3368955,3662384⟩,
  ⟨3368890,3662325⟩,
  ⟨3368826,3662266⟩,
  ⟨3368761,3662207⟩,
  ⟨3368697,3662148⟩,
  ⟨3368632,3662089⟩,
  ⟨3368568,3662030⟩,
  ⟨3368503,3661970⟩,
  ⟨3368438,3661911⟩,
  ⟨3368374,3661852⟩,
  ⟨3368309,3661793⟩,
  ⟨3368245,3661734⟩,
  ⟨3368180,3661675⟩
]

theorem screenA109300Block08640_08672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08640 screenA109300Boundary08672 screenA109300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8640 screenA109300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08672_08704 : List CellEndpoint := [
  ⟨3368116,3661616⟩,
  ⟨3368051,3661557⟩,
  ⟨3367987,3661498⟩,
  ⟨3367922,3661439⟩,
  ⟨3367858,3661380⟩,
  ⟨3367793,3661321⟩,
  ⟨3367729,3661262⟩,
  ⟨3367664,3661203⟩,
  ⟨3367600,3661144⟩,
  ⟨3367536,3661085⟩,
  ⟨3367471,3661026⟩,
  ⟨3367407,3660966⟩,
  ⟨3367342,3660907⟩,
  ⟨3367278,3660848⟩,
  ⟨3367213,3660789⟩,
  ⟨3367149,3660731⟩,
  ⟨3367084,3660672⟩,
  ⟨3367020,3660613⟩,
  ⟨3366956,3660554⟩,
  ⟨3366891,3660495⟩,
  ⟨3366827,3660436⟩,
  ⟨3366762,3660377⟩,
  ⟨3366698,3660318⟩,
  ⟨3366634,3660259⟩,
  ⟨3366569,3660200⟩,
  ⟨3366505,3660141⟩,
  ⟨3366440,3660082⟩,
  ⟨3366376,3660023⟩,
  ⟨3366312,3659964⟩,
  ⟨3366247,3659905⟩,
  ⟨3366183,3659846⟩,
  ⟨3366119,3659788⟩
]

theorem screenA109300Block08672_08704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08672 screenA109300Boundary08704 screenA109300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 8672 screenA109300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows08192_08256 : List CellEndpoint := screenA109300Rows08192_08224++screenA109300Rows08224_08256
theorem screenA109300Block08192_08256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary08256 screenA109300Rows08192_08256 :=
  screenA109300Block08192_08224.append screenA109300Block08224_08256

def screenA109300Rows08256_08320 : List CellEndpoint := screenA109300Rows08256_08288++screenA109300Rows08288_08320
theorem screenA109300Block08256_08320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08256 screenA109300Boundary08320 screenA109300Rows08256_08320 :=
  screenA109300Block08256_08288.append screenA109300Block08288_08320

def screenA109300Rows08192_08320 : List CellEndpoint := screenA109300Rows08192_08256++screenA109300Rows08256_08320
theorem screenA109300Block08192_08320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary08320 screenA109300Rows08192_08320 :=
  screenA109300Block08192_08256.append screenA109300Block08256_08320

def screenA109300Rows08320_08384 : List CellEndpoint := screenA109300Rows08320_08352++screenA109300Rows08352_08384
theorem screenA109300Block08320_08384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08320 screenA109300Boundary08384 screenA109300Rows08320_08384 :=
  screenA109300Block08320_08352.append screenA109300Block08352_08384

def screenA109300Rows08384_08448 : List CellEndpoint := screenA109300Rows08384_08416++screenA109300Rows08416_08448
theorem screenA109300Block08384_08448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08384 screenA109300Boundary08448 screenA109300Rows08384_08448 :=
  screenA109300Block08384_08416.append screenA109300Block08416_08448

def screenA109300Rows08320_08448 : List CellEndpoint := screenA109300Rows08320_08384++screenA109300Rows08384_08448
theorem screenA109300Block08320_08448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08320 screenA109300Boundary08448 screenA109300Rows08320_08448 :=
  screenA109300Block08320_08384.append screenA109300Block08384_08448

def screenA109300Rows08192_08448 : List CellEndpoint := screenA109300Rows08192_08320++screenA109300Rows08320_08448
theorem screenA109300Block08192_08448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary08448 screenA109300Rows08192_08448 :=
  screenA109300Block08192_08320.append screenA109300Block08320_08448

def screenA109300Rows08448_08512 : List CellEndpoint := screenA109300Rows08448_08480++screenA109300Rows08480_08512
theorem screenA109300Block08448_08512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08448 screenA109300Boundary08512 screenA109300Rows08448_08512 :=
  screenA109300Block08448_08480.append screenA109300Block08480_08512

def screenA109300Rows08512_08576 : List CellEndpoint := screenA109300Rows08512_08544++screenA109300Rows08544_08576
theorem screenA109300Block08512_08576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08512 screenA109300Boundary08576 screenA109300Rows08512_08576 :=
  screenA109300Block08512_08544.append screenA109300Block08544_08576

def screenA109300Rows08448_08576 : List CellEndpoint := screenA109300Rows08448_08512++screenA109300Rows08512_08576
theorem screenA109300Block08448_08576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08448 screenA109300Boundary08576 screenA109300Rows08448_08576 :=
  screenA109300Block08448_08512.append screenA109300Block08512_08576

def screenA109300Rows08576_08640 : List CellEndpoint := screenA109300Rows08576_08608++screenA109300Rows08608_08640
theorem screenA109300Block08576_08640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08576 screenA109300Boundary08640 screenA109300Rows08576_08640 :=
  screenA109300Block08576_08608.append screenA109300Block08608_08640

def screenA109300Rows08640_08704 : List CellEndpoint := screenA109300Rows08640_08672++screenA109300Rows08672_08704
theorem screenA109300Block08640_08704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08640 screenA109300Boundary08704 screenA109300Rows08640_08704 :=
  screenA109300Block08640_08672.append screenA109300Block08672_08704

def screenA109300Rows08576_08704 : List CellEndpoint := screenA109300Rows08576_08640++screenA109300Rows08640_08704
theorem screenA109300Block08576_08704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08576 screenA109300Boundary08704 screenA109300Rows08576_08704 :=
  screenA109300Block08576_08640.append screenA109300Block08640_08704

def screenA109300Rows08448_08704 : List CellEndpoint := screenA109300Rows08448_08576++screenA109300Rows08576_08704
theorem screenA109300Block08448_08704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08448 screenA109300Boundary08704 screenA109300Rows08448_08704 :=
  screenA109300Block08448_08576.append screenA109300Block08576_08704

def screenA109300Rows08192_08704 : List CellEndpoint := screenA109300Rows08192_08448++screenA109300Rows08448_08704
theorem screenA109300Block08192_08704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary08704 screenA109300Rows08192_08704 :=
  screenA109300Block08192_08448.append screenA109300Block08448_08704

end V8.RealModel.ScreenGrid
