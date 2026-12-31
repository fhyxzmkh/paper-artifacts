import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows11776_11808 : List CellEndpoint := [
  ⟨3257609,3562738⟩,
  ⟨3257559,3562694⟩,
  ⟨3257509,3562649⟩,
  ⟨3257459,3562604⟩,
  ⟨3257409,3562560⟩,
  ⟨3257359,3562515⟩,
  ⟨3257310,3562471⟩,
  ⟨3257260,3562426⟩,
  ⟨3257210,3562382⟩,
  ⟨3257160,3562337⟩,
  ⟨3257110,3562293⟩,
  ⟨3257060,3562248⟩,
  ⟨3257010,3562204⟩,
  ⟨3256960,3562159⟩,
  ⟨3256910,3562115⟩,
  ⟨3256861,3562070⟩,
  ⟨3256811,3562025⟩,
  ⟨3256761,3561981⟩,
  ⟨3256711,3561936⟩,
  ⟨3256661,3561892⟩,
  ⟨3256611,3561847⟩,
  ⟨3256562,3561803⟩,
  ⟨3256512,3561758⟩,
  ⟨3256462,3561714⟩,
  ⟨3256412,3561669⟩,
  ⟨3256362,3561625⟩,
  ⟨3256312,3561580⟩,
  ⟨3256263,3561536⟩,
  ⟨3256213,3561492⟩,
  ⟨3256163,3561447⟩,
  ⟨3256113,3561403⟩,
  ⟨3256063,3561358⟩
]

theorem screenA135500Block11776_11808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11776 screenA135500Boundary11808 screenA135500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11776 screenA135500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11808_11840 : List CellEndpoint := [
  ⟨3256013,3561314⟩,
  ⟨3255964,3561269⟩,
  ⟨3255914,3561225⟩,
  ⟨3255864,3561180⟩,
  ⟨3255814,3561136⟩,
  ⟨3255764,3561091⟩,
  ⟨3255715,3561047⟩,
  ⟨3255665,3561002⟩,
  ⟨3255615,3560958⟩,
  ⟨3255565,3560914⟩,
  ⟨3255516,3560869⟩,
  ⟨3255466,3560825⟩,
  ⟨3255416,3560780⟩,
  ⟨3255366,3560736⟩,
  ⟨3255316,3560691⟩,
  ⟨3255267,3560647⟩,
  ⟨3255217,3560603⟩,
  ⟨3255167,3560558⟩,
  ⟨3255117,3560514⟩,
  ⟨3255068,3560469⟩,
  ⟨3255018,3560425⟩,
  ⟨3254968,3560381⟩,
  ⟨3254918,3560336⟩,
  ⟨3254869,3560292⟩,
  ⟨3254819,3560247⟩,
  ⟨3254769,3560203⟩,
  ⟨3254719,3560159⟩,
  ⟨3254670,3560114⟩,
  ⟨3254620,3560070⟩,
  ⟨3254570,3560026⟩,
  ⟨3254521,3559981⟩,
  ⟨3254471,3559937⟩
]

theorem screenA135500Block11808_11840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11808 screenA135500Boundary11840 screenA135500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11808 screenA135500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11840_11872 : List CellEndpoint := [
  ⟨3254421,3559892⟩,
  ⟨3254371,3559848⟩,
  ⟨3254322,3559804⟩,
  ⟨3254272,3559759⟩,
  ⟨3254222,3559715⟩,
  ⟨3254173,3559671⟩,
  ⟨3254123,3559626⟩,
  ⟨3254073,3559582⟩,
  ⟨3254024,3559538⟩,
  ⟨3253974,3559493⟩,
  ⟨3253924,3559449⟩,
  ⟨3253874,3559405⟩,
  ⟨3253825,3559360⟩,
  ⟨3253775,3559316⟩,
  ⟨3253725,3559272⟩,
  ⟨3253676,3559227⟩,
  ⟨3253626,3559183⟩,
  ⟨3253576,3559139⟩,
  ⟨3253527,3559094⟩,
  ⟨3253477,3559050⟩,
  ⟨3253427,3559006⟩,
  ⟨3253378,3558962⟩,
  ⟨3253328,3558917⟩,
  ⟨3253279,3558873⟩,
  ⟨3253229,3558829⟩,
  ⟨3253179,3558784⟩,
  ⟨3253130,3558740⟩,
  ⟨3253080,3558696⟩,
  ⟨3253030,3558652⟩,
  ⟨3252981,3558607⟩,
  ⟨3252931,3558563⟩,
  ⟨3252882,3558519⟩
]

theorem screenA135500Block11840_11872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11840 screenA135500Boundary11872 screenA135500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11840 screenA135500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11872_11904 : List CellEndpoint := [
  ⟨3252832,3558475⟩,
  ⟨3252782,3558430⟩,
  ⟨3252733,3558386⟩,
  ⟨3252683,3558342⟩,
  ⟨3252634,3558298⟩,
  ⟨3252584,3558253⟩,
  ⟨3252534,3558209⟩,
  ⟨3252485,3558165⟩,
  ⟨3252435,3558121⟩,
  ⟨3252386,3558076⟩,
  ⟨3252336,3558032⟩,
  ⟨3252286,3557988⟩,
  ⟨3252237,3557944⟩,
  ⟨3252187,3557900⟩,
  ⟨3252138,3557855⟩,
  ⟨3252088,3557811⟩,
  ⟨3252039,3557767⟩,
  ⟨3251989,3557723⟩,
  ⟨3251940,3557678⟩,
  ⟨3251890,3557634⟩,
  ⟨3251840,3557590⟩,
  ⟨3251791,3557546⟩,
  ⟨3251741,3557502⟩,
  ⟨3251692,3557458⟩,
  ⟨3251642,3557413⟩,
  ⟨3251593,3557369⟩,
  ⟨3251543,3557325⟩,
  ⟨3251494,3557281⟩,
  ⟨3251444,3557237⟩,
  ⟨3251395,3557193⟩,
  ⟨3251345,3557148⟩,
  ⟨3251296,3557104⟩
]

theorem screenA135500Block11872_11904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11872 screenA135500Boundary11904 screenA135500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11872 screenA135500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11904_11936 : List CellEndpoint := [
  ⟨3251246,3557060⟩,
  ⟨3251197,3557016⟩,
  ⟨3251147,3556972⟩,
  ⟨3251098,3556928⟩,
  ⟨3251048,3556883⟩,
  ⟨3250999,3556839⟩,
  ⟨3250949,3556795⟩,
  ⟨3250900,3556751⟩,
  ⟨3250850,3556707⟩,
  ⟨3250801,3556663⟩,
  ⟨3250751,3556619⟩,
  ⟨3250702,3556575⟩,
  ⟨3250652,3556530⟩,
  ⟨3250603,3556486⟩,
  ⟨3250553,3556442⟩,
  ⟨3250504,3556398⟩,
  ⟨3250454,3556354⟩,
  ⟨3250405,3556310⟩,
  ⟨3250355,3556266⟩,
  ⟨3250306,3556222⟩,
  ⟨3250257,3556178⟩,
  ⟨3250207,3556134⟩,
  ⟨3250158,3556089⟩,
  ⟨3250108,3556045⟩,
  ⟨3250059,3556001⟩,
  ⟨3250009,3555957⟩,
  ⟨3249960,3555913⟩,
  ⟨3249911,3555869⟩,
  ⟨3249861,3555825⟩,
  ⟨3249812,3555781⟩,
  ⟨3249762,3555737⟩,
  ⟨3249713,3555693⟩
]

theorem screenA135500Block11904_11936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11904 screenA135500Boundary11936 screenA135500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11904 screenA135500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11936_11968 : List CellEndpoint := [
  ⟨3249663,3555649⟩,
  ⟨3249614,3555605⟩,
  ⟨3249565,3555561⟩,
  ⟨3249515,3555517⟩,
  ⟨3249466,3555473⟩,
  ⟨3249416,3555429⟩,
  ⟨3249367,3555385⟩,
  ⟨3249318,3555341⟩,
  ⟨3249268,3555297⟩,
  ⟨3249219,3555253⟩,
  ⟨3249169,3555208⟩,
  ⟨3249120,3555164⟩,
  ⟨3249071,3555120⟩,
  ⟨3249021,3555076⟩,
  ⟨3248972,3555032⟩,
  ⟨3248923,3554988⟩,
  ⟨3248873,3554944⟩,
  ⟨3248824,3554900⟩,
  ⟨3248775,3554856⟩,
  ⟨3248725,3554812⟩,
  ⟨3248676,3554768⟩,
  ⟨3248627,3554724⟩,
  ⟨3248577,3554681⟩,
  ⟨3248528,3554637⟩,
  ⟨3248479,3554593⟩,
  ⟨3248429,3554549⟩,
  ⟨3248380,3554505⟩,
  ⟨3248331,3554461⟩,
  ⟨3248281,3554417⟩,
  ⟨3248232,3554373⟩,
  ⟨3248183,3554329⟩,
  ⟨3248133,3554285⟩
]

theorem screenA135500Block11936_11968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11936 screenA135500Boundary11968 screenA135500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11936 screenA135500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11968_12000 : List CellEndpoint := [
  ⟨3248084,3554241⟩,
  ⟨3248035,3554197⟩,
  ⟨3247985,3554153⟩,
  ⟨3247936,3554109⟩,
  ⟨3247887,3554065⟩,
  ⟨3247837,3554021⟩,
  ⟨3247788,3553977⟩,
  ⟨3247739,3553933⟩,
  ⟨3247690,3553889⟩,
  ⟨3247640,3553845⟩,
  ⟨3247591,3553802⟩,
  ⟨3247542,3553758⟩,
  ⟨3247492,3553714⟩,
  ⟨3247443,3553670⟩,
  ⟨3247394,3553626⟩,
  ⟨3247345,3553582⟩,
  ⟨3247295,3553538⟩,
  ⟨3247246,3553494⟩,
  ⟨3247197,3553450⟩,
  ⟨3247148,3553406⟩,
  ⟨3247098,3553363⟩,
  ⟨3247049,3553319⟩,
  ⟨3247000,3553275⟩,
  ⟨3246951,3553231⟩,
  ⟨3246901,3553187⟩,
  ⟨3246852,3553143⟩,
  ⟨3246803,3553099⟩,
  ⟨3246754,3553055⟩,
  ⟨3246705,3553012⟩,
  ⟨3246655,3552968⟩,
  ⟨3246606,3552924⟩,
  ⟨3246557,3552880⟩
]

theorem screenA135500Block11968_12000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11968 screenA135500Boundary12000 screenA135500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11968 screenA135500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12000_12032 : List CellEndpoint := [
  ⟨3246508,3552836⟩,
  ⟨3246458,3552792⟩,
  ⟨3246409,3552749⟩,
  ⟨3246360,3552705⟩,
  ⟨3246311,3552661⟩,
  ⟨3246262,3552617⟩,
  ⟨3246212,3552573⟩,
  ⟨3246163,3552529⟩,
  ⟨3246114,3552486⟩,
  ⟨3246065,3552442⟩,
  ⟨3246016,3552398⟩,
  ⟨3245967,3552354⟩,
  ⟨3245917,3552310⟩,
  ⟨3245868,3552266⟩,
  ⟨3245819,3552223⟩,
  ⟨3245770,3552179⟩,
  ⟨3245721,3552135⟩,
  ⟨3245672,3552091⟩,
  ⟨3245622,3552047⟩,
  ⟨3245573,3552004⟩,
  ⟨3245524,3551960⟩,
  ⟨3245475,3551916⟩,
  ⟨3245426,3551872⟩,
  ⟨3245377,3551829⟩,
  ⟨3245328,3551785⟩,
  ⟨3245278,3551741⟩,
  ⟨3245229,3551697⟩,
  ⟨3245180,3551654⟩,
  ⟨3245131,3551610⟩,
  ⟨3245082,3551566⟩,
  ⟨3245033,3551522⟩,
  ⟨3244984,3551479⟩
]

theorem screenA135500Block12000_12032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12000 screenA135500Boundary12032 screenA135500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12000 screenA135500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12032_12064 : List CellEndpoint := [
  ⟨3244935,3551435⟩,
  ⟨3244885,3551391⟩,
  ⟨3244836,3551347⟩,
  ⟨3244787,3551304⟩,
  ⟨3244738,3551260⟩,
  ⟨3244689,3551216⟩,
  ⟨3244640,3551172⟩,
  ⟨3244591,3551129⟩,
  ⟨3244542,3551085⟩,
  ⟨3244493,3551041⟩,
  ⟨3244444,3550997⟩,
  ⟨3244394,3550954⟩,
  ⟨3244345,3550910⟩,
  ⟨3244296,3550866⟩,
  ⟨3244247,3550823⟩,
  ⟨3244198,3550779⟩,
  ⟨3244149,3550735⟩,
  ⟨3244100,3550692⟩,
  ⟨3244051,3550648⟩,
  ⟨3244002,3550604⟩,
  ⟨3243953,3550561⟩,
  ⟨3243904,3550517⟩,
  ⟨3243855,3550473⟩,
  ⟨3243806,3550429⟩,
  ⟨3243757,3550386⟩,
  ⟨3243708,3550342⟩,
  ⟨3243659,3550298⟩,
  ⟨3243610,3550255⟩,
  ⟨3243561,3550211⟩,
  ⟨3243512,3550168⟩,
  ⟨3243463,3550124⟩,
  ⟨3243414,3550080⟩
]

theorem screenA135500Block12032_12064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12032 screenA135500Boundary12064 screenA135500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12032 screenA135500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12064_12096 : List CellEndpoint := [
  ⟨3243365,3550037⟩,
  ⟨3243315,3549993⟩,
  ⟨3243266,3549949⟩,
  ⟨3243217,3549906⟩,
  ⟨3243168,3549862⟩,
  ⟨3243119,3549818⟩,
  ⟨3243070,3549775⟩,
  ⟨3243021,3549731⟩,
  ⟨3242972,3549688⟩,
  ⟨3242924,3549644⟩,
  ⟨3242875,3549600⟩,
  ⟨3242826,3549557⟩,
  ⟨3242777,3549513⟩,
  ⟨3242728,3549469⟩,
  ⟨3242679,3549426⟩,
  ⟨3242630,3549382⟩,
  ⟨3242581,3549339⟩,
  ⟨3242532,3549295⟩,
  ⟨3242483,3549252⟩,
  ⟨3242434,3549208⟩,
  ⟨3242385,3549164⟩,
  ⟨3242336,3549121⟩,
  ⟨3242287,3549077⟩,
  ⟨3242238,3549034⟩,
  ⟨3242189,3548990⟩,
  ⟨3242140,3548946⟩,
  ⟨3242091,3548903⟩,
  ⟨3242042,3548859⟩,
  ⟨3241993,3548816⟩,
  ⟨3241944,3548772⟩,
  ⟨3241896,3548729⟩,
  ⟨3241847,3548685⟩
]

theorem screenA135500Block12064_12096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12064 screenA135500Boundary12096 screenA135500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12064 screenA135500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12096_12128 : List CellEndpoint := [
  ⟨3241798,3548642⟩,
  ⟨3241749,3548598⟩,
  ⟨3241700,3548555⟩,
  ⟨3241651,3548511⟩,
  ⟨3241602,3548467⟩,
  ⟨3241553,3548424⟩,
  ⟨3241504,3548380⟩,
  ⟨3241455,3548337⟩,
  ⟨3241406,3548293⟩,
  ⟨3241358,3548250⟩,
  ⟨3241309,3548206⟩,
  ⟨3241260,3548163⟩,
  ⟨3241211,3548119⟩,
  ⟨3241162,3548076⟩,
  ⟨3241113,3548032⟩,
  ⟨3241064,3547989⟩,
  ⟨3241015,3547945⟩,
  ⟨3240967,3547902⟩,
  ⟨3240918,3547858⟩,
  ⟨3240869,3547815⟩,
  ⟨3240820,3547771⟩,
  ⟨3240771,3547728⟩,
  ⟨3240722,3547684⟩,
  ⟨3240673,3547641⟩,
  ⟨3240625,3547597⟩,
  ⟨3240576,3547554⟩,
  ⟨3240527,3547511⟩,
  ⟨3240478,3547467⟩,
  ⟨3240429,3547424⟩,
  ⟨3240380,3547380⟩,
  ⟨3240332,3547337⟩,
  ⟨3240283,3547293⟩
]

theorem screenA135500Block12096_12128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12096 screenA135500Boundary12128 screenA135500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12096 screenA135500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12128_12160 : List CellEndpoint := [
  ⟨3240234,3547250⟩,
  ⟨3240185,3547206⟩,
  ⟨3240136,3547163⟩,
  ⟨3240087,3547120⟩,
  ⟨3240039,3547076⟩,
  ⟨3239990,3547033⟩,
  ⟨3239941,3546989⟩,
  ⟨3239892,3546946⟩,
  ⟨3239843,3546902⟩,
  ⟨3239795,3546859⟩,
  ⟨3239746,3546816⟩,
  ⟨3239697,3546772⟩,
  ⟨3239648,3546729⟩,
  ⟨3239599,3546685⟩,
  ⟨3239551,3546642⟩,
  ⟨3239502,3546599⟩,
  ⟨3239453,3546555⟩,
  ⟨3239404,3546512⟩,
  ⟨3239356,3546468⟩,
  ⟨3239307,3546425⟩,
  ⟨3239258,3546382⟩,
  ⟨3239209,3546338⟩,
  ⟨3239161,3546295⟩,
  ⟨3239112,3546251⟩,
  ⟨3239063,3546208⟩,
  ⟨3239014,3546165⟩,
  ⟨3238966,3546121⟩,
  ⟨3238917,3546078⟩,
  ⟨3238868,3546035⟩,
  ⟨3238819,3545991⟩,
  ⟨3238771,3545948⟩,
  ⟨3238722,3545905⟩
]

theorem screenA135500Block12128_12160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12128 screenA135500Boundary12160 screenA135500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12128 screenA135500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12160_12192 : List CellEndpoint := [
  ⟨3238673,3545861⟩,
  ⟨3238624,3545818⟩,
  ⟨3238576,3545775⟩,
  ⟨3238527,3545731⟩,
  ⟨3238478,3545688⟩,
  ⟨3238430,3545645⟩,
  ⟨3238381,3545601⟩,
  ⟨3238332,3545558⟩,
  ⟨3238283,3545515⟩,
  ⟨3238235,3545471⟩,
  ⟨3238186,3545428⟩,
  ⟨3238137,3545385⟩,
  ⟨3238089,3545341⟩,
  ⟨3238040,3545298⟩,
  ⟨3237991,3545255⟩,
  ⟨3237943,3545211⟩,
  ⟨3237894,3545168⟩,
  ⟨3237845,3545125⟩,
  ⟨3237797,3545082⟩,
  ⟨3237748,3545038⟩,
  ⟨3237699,3544995⟩,
  ⟨3237651,3544952⟩,
  ⟨3237602,3544908⟩,
  ⟨3237553,3544865⟩,
  ⟨3237505,3544822⟩,
  ⟨3237456,3544779⟩,
  ⟨3237407,3544735⟩,
  ⟨3237359,3544692⟩,
  ⟨3237310,3544649⟩,
  ⟨3237261,3544606⟩,
  ⟨3237213,3544562⟩,
  ⟨3237164,3544519⟩
]

theorem screenA135500Block12160_12192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12160 screenA135500Boundary12192 screenA135500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12160 screenA135500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12192_12224 : List CellEndpoint := [
  ⟨3237116,3544476⟩,
  ⟨3237067,3544433⟩,
  ⟨3237018,3544389⟩,
  ⟨3236970,3544346⟩,
  ⟨3236921,3544303⟩,
  ⟨3236872,3544260⟩,
  ⟨3236824,3544216⟩,
  ⟨3236775,3544173⟩,
  ⟨3236727,3544130⟩,
  ⟨3236678,3544087⟩,
  ⟨3236629,3544044⟩,
  ⟨3236581,3544000⟩,
  ⟨3236532,3543957⟩,
  ⟨3236484,3543914⟩,
  ⟨3236435,3543871⟩,
  ⟨3236387,3543828⟩,
  ⟨3236338,3543784⟩,
  ⟨3236289,3543741⟩,
  ⟨3236241,3543698⟩,
  ⟨3236192,3543655⟩,
  ⟨3236144,3543612⟩,
  ⟨3236095,3543568⟩,
  ⟨3236047,3543525⟩,
  ⟨3235998,3543482⟩,
  ⟨3235949,3543439⟩,
  ⟨3235901,3543396⟩,
  ⟨3235852,3543353⟩,
  ⟨3235804,3543309⟩,
  ⟨3235755,3543266⟩,
  ⟨3235707,3543223⟩,
  ⟨3235658,3543180⟩,
  ⟨3235610,3543137⟩
]

theorem screenA135500Block12192_12224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12192 screenA135500Boundary12224 screenA135500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12192 screenA135500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12224_12256 : List CellEndpoint := [
  ⟨3235561,3543094⟩,
  ⟨3235513,3543050⟩,
  ⟨3235464,3543007⟩,
  ⟨3235416,3542964⟩,
  ⟨3235367,3542921⟩,
  ⟨3235319,3542878⟩,
  ⟨3235270,3542835⟩,
  ⟨3235221,3542792⟩,
  ⟨3235173,3542749⟩,
  ⟨3235124,3542705⟩,
  ⟨3235076,3542662⟩,
  ⟨3235027,3542619⟩,
  ⟨3234979,3542576⟩,
  ⟨3234931,3542533⟩,
  ⟨3234882,3542490⟩,
  ⟨3234834,3542447⟩,
  ⟨3234785,3542404⟩,
  ⟨3234737,3542361⟩,
  ⟨3234688,3542317⟩,
  ⟨3234640,3542274⟩,
  ⟨3234591,3542231⟩,
  ⟨3234543,3542188⟩,
  ⟨3234494,3542145⟩,
  ⟨3234446,3542102⟩,
  ⟨3234397,3542059⟩,
  ⟨3234349,3542016⟩,
  ⟨3234300,3541973⟩,
  ⟨3234252,3541930⟩,
  ⟨3234203,3541887⟩,
  ⟨3234155,3541844⟩,
  ⟨3234107,3541801⟩,
  ⟨3234058,3541758⟩
]

theorem screenA135500Block12224_12256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12224 screenA135500Boundary12256 screenA135500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12224 screenA135500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12256_12288 : List CellEndpoint := [
  ⟨3234010,3541715⟩,
  ⟨3233961,3541671⟩,
  ⟨3233913,3541628⟩,
  ⟨3233864,3541585⟩,
  ⟨3233816,3541542⟩,
  ⟨3233767,3541499⟩,
  ⟨3233719,3541456⟩,
  ⟨3233671,3541413⟩,
  ⟨3233622,3541370⟩,
  ⟨3233574,3541327⟩,
  ⟨3233525,3541284⟩,
  ⟨3233477,3541241⟩,
  ⟨3233429,3541198⟩,
  ⟨3233380,3541155⟩,
  ⟨3233332,3541112⟩,
  ⟨3233283,3541069⟩,
  ⟨3233235,3541026⟩,
  ⟨3233187,3540983⟩,
  ⟨3233138,3540940⟩,
  ⟨3233090,3540897⟩,
  ⟨3233041,3540854⟩,
  ⟨3232993,3540811⟩,
  ⟨3232945,3540768⟩,
  ⟨3232896,3540725⟩,
  ⟨3232848,3540682⟩,
  ⟨3232800,3540639⟩,
  ⟨3232751,3540596⟩,
  ⟨3232703,3540553⟩,
  ⟨3232654,3540510⟩,
  ⟨3232606,3540467⟩,
  ⟨3232558,3540424⟩,
  ⟨3232509,3540381⟩
]

theorem screenA135500Block12256_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12256 screenA135500Boundary12288 screenA135500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12256 screenA135500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11776_11840 : List CellEndpoint := screenA135500Rows11776_11808++screenA135500Rows11808_11840
theorem screenA135500Block11776_11840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11776 screenA135500Boundary11840 screenA135500Rows11776_11840 :=
  screenA135500Block11776_11808.append screenA135500Block11808_11840

def screenA135500Rows11840_11904 : List CellEndpoint := screenA135500Rows11840_11872++screenA135500Rows11872_11904
theorem screenA135500Block11840_11904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11840 screenA135500Boundary11904 screenA135500Rows11840_11904 :=
  screenA135500Block11840_11872.append screenA135500Block11872_11904

def screenA135500Rows11776_11904 : List CellEndpoint := screenA135500Rows11776_11840++screenA135500Rows11840_11904
theorem screenA135500Block11776_11904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11776 screenA135500Boundary11904 screenA135500Rows11776_11904 :=
  screenA135500Block11776_11840.append screenA135500Block11840_11904

def screenA135500Rows11904_11968 : List CellEndpoint := screenA135500Rows11904_11936++screenA135500Rows11936_11968
theorem screenA135500Block11904_11968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11904 screenA135500Boundary11968 screenA135500Rows11904_11968 :=
  screenA135500Block11904_11936.append screenA135500Block11936_11968

def screenA135500Rows11968_12032 : List CellEndpoint := screenA135500Rows11968_12000++screenA135500Rows12000_12032
theorem screenA135500Block11968_12032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11968 screenA135500Boundary12032 screenA135500Rows11968_12032 :=
  screenA135500Block11968_12000.append screenA135500Block12000_12032

def screenA135500Rows11904_12032 : List CellEndpoint := screenA135500Rows11904_11968++screenA135500Rows11968_12032
theorem screenA135500Block11904_12032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11904 screenA135500Boundary12032 screenA135500Rows11904_12032 :=
  screenA135500Block11904_11968.append screenA135500Block11968_12032

def screenA135500Rows11776_12032 : List CellEndpoint := screenA135500Rows11776_11904++screenA135500Rows11904_12032
theorem screenA135500Block11776_12032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11776 screenA135500Boundary12032 screenA135500Rows11776_12032 :=
  screenA135500Block11776_11904.append screenA135500Block11904_12032

def screenA135500Rows12032_12096 : List CellEndpoint := screenA135500Rows12032_12064++screenA135500Rows12064_12096
theorem screenA135500Block12032_12096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12032 screenA135500Boundary12096 screenA135500Rows12032_12096 :=
  screenA135500Block12032_12064.append screenA135500Block12064_12096

def screenA135500Rows12096_12160 : List CellEndpoint := screenA135500Rows12096_12128++screenA135500Rows12128_12160
theorem screenA135500Block12096_12160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12096 screenA135500Boundary12160 screenA135500Rows12096_12160 :=
  screenA135500Block12096_12128.append screenA135500Block12128_12160

def screenA135500Rows12032_12160 : List CellEndpoint := screenA135500Rows12032_12096++screenA135500Rows12096_12160
theorem screenA135500Block12032_12160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12032 screenA135500Boundary12160 screenA135500Rows12032_12160 :=
  screenA135500Block12032_12096.append screenA135500Block12096_12160

def screenA135500Rows12160_12224 : List CellEndpoint := screenA135500Rows12160_12192++screenA135500Rows12192_12224
theorem screenA135500Block12160_12224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12160 screenA135500Boundary12224 screenA135500Rows12160_12224 :=
  screenA135500Block12160_12192.append screenA135500Block12192_12224

def screenA135500Rows12224_12288 : List CellEndpoint := screenA135500Rows12224_12256++screenA135500Rows12256_12288
theorem screenA135500Block12224_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12224 screenA135500Boundary12288 screenA135500Rows12224_12288 :=
  screenA135500Block12224_12256.append screenA135500Block12256_12288

def screenA135500Rows12160_12288 : List CellEndpoint := screenA135500Rows12160_12224++screenA135500Rows12224_12288
theorem screenA135500Block12160_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12160 screenA135500Boundary12288 screenA135500Rows12160_12288 :=
  screenA135500Block12160_12224.append screenA135500Block12224_12288

def screenA135500Rows12032_12288 : List CellEndpoint := screenA135500Rows12032_12160++screenA135500Rows12160_12288
theorem screenA135500Block12032_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12032 screenA135500Boundary12288 screenA135500Rows12032_12288 :=
  screenA135500Block12032_12160.append screenA135500Block12160_12288

def screenA135500Rows11776_12288 : List CellEndpoint := screenA135500Rows11776_12032++screenA135500Rows12032_12288
theorem screenA135500Block11776_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11776 screenA135500Boundary12288 screenA135500Rows11776_12288 :=
  screenA135500Block11776_12032.append screenA135500Block12032_12288

end V8.RealModel.ScreenGrid
