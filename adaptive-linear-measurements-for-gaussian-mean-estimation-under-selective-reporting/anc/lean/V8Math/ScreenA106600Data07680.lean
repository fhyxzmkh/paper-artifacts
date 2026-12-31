import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows07680_07712 : List CellEndpoint := [
  ⟨3428447,3717071⟩,
  ⟨3428376,3717005⟩,
  ⟨3428305,3716939⟩,
  ⟨3428233,3716874⟩,
  ⟨3428162,3716808⟩,
  ⟨3428091,3716742⟩,
  ⟨3428019,3716676⟩,
  ⟨3427948,3716610⟩,
  ⟨3427877,3716545⟩,
  ⟨3427805,3716479⟩,
  ⟨3427734,3716413⟩,
  ⟨3427663,3716347⟩,
  ⟨3427592,3716282⟩,
  ⟨3427520,3716216⟩,
  ⟨3427449,3716150⟩,
  ⟨3427378,3716085⟩,
  ⟨3427307,3716019⟩,
  ⟨3427235,3715953⟩,
  ⟨3427164,3715887⟩,
  ⟨3427093,3715822⟩,
  ⟨3427022,3715756⟩,
  ⟨3426951,3715690⟩,
  ⟨3426879,3715625⟩,
  ⟨3426808,3715559⟩,
  ⟨3426737,3715494⟩,
  ⟨3426666,3715428⟩,
  ⟨3426595,3715362⟩,
  ⟨3426524,3715297⟩,
  ⟨3426452,3715231⟩,
  ⟨3426381,3715165⟩,
  ⟨3426310,3715100⟩,
  ⟨3426239,3715034⟩
]

theorem screenA106600Block07680_07712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07680 screenA106600Boundary07712 screenA106600Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7680 screenA106600Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07712_07744 : List CellEndpoint := [
  ⟨3426168,3714969⟩,
  ⟨3426097,3714903⟩,
  ⟨3426026,3714838⟩,
  ⟨3425955,3714772⟩,
  ⟨3425884,3714706⟩,
  ⟨3425813,3714641⟩,
  ⟨3425741,3714575⟩,
  ⟨3425670,3714510⟩,
  ⟨3425599,3714444⟩,
  ⟨3425528,3714379⟩,
  ⟨3425457,3714313⟩,
  ⟨3425386,3714248⟩,
  ⟨3425315,3714182⟩,
  ⟨3425244,3714117⟩,
  ⟨3425173,3714051⟩,
  ⟨3425102,3713986⟩,
  ⟨3425031,3713920⟩,
  ⟨3424960,3713855⟩,
  ⟨3424889,3713789⟩,
  ⟨3424818,3713724⟩,
  ⟨3424747,3713659⟩,
  ⟨3424676,3713593⟩,
  ⟨3424605,3713528⟩,
  ⟨3424534,3713462⟩,
  ⟨3424464,3713397⟩,
  ⟨3424393,3713332⟩,
  ⟨3424322,3713266⟩,
  ⟨3424251,3713201⟩,
  ⟨3424180,3713135⟩,
  ⟨3424109,3713070⟩,
  ⟨3424038,3713005⟩,
  ⟨3423967,3712939⟩
]

theorem screenA106600Block07712_07744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07712 screenA106600Boundary07744 screenA106600Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7712 screenA106600Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07744_07776 : List CellEndpoint := [
  ⟨3423896,3712874⟩,
  ⟨3423825,3712809⟩,
  ⟨3423755,3712743⟩,
  ⟨3423684,3712678⟩,
  ⟨3423613,3712613⟩,
  ⟨3423542,3712547⟩,
  ⟨3423471,3712482⟩,
  ⟨3423400,3712417⟩,
  ⟨3423330,3712352⟩,
  ⟨3423259,3712286⟩,
  ⟨3423188,3712221⟩,
  ⟨3423117,3712156⟩,
  ⟨3423046,3712090⟩,
  ⟨3422976,3712025⟩,
  ⟨3422905,3711960⟩,
  ⟨3422834,3711895⟩,
  ⟨3422763,3711830⟩,
  ⟨3422693,3711764⟩,
  ⟨3422622,3711699⟩,
  ⟨3422551,3711634⟩,
  ⟨3422480,3711569⟩,
  ⟨3422410,3711504⟩,
  ⟨3422339,3711438⟩,
  ⟨3422268,3711373⟩,
  ⟨3422198,3711308⟩,
  ⟨3422127,3711243⟩,
  ⟨3422056,3711178⟩,
  ⟨3421986,3711113⟩,
  ⟨3421915,3711047⟩,
  ⟨3421844,3710982⟩,
  ⟨3421774,3710917⟩,
  ⟨3421703,3710852⟩
]

theorem screenA106600Block07744_07776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07744 screenA106600Boundary07776 screenA106600Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7744 screenA106600Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07776_07808 : List CellEndpoint := [
  ⟨3421632,3710787⟩,
  ⟨3421562,3710722⟩,
  ⟨3421491,3710657⟩,
  ⟨3421420,3710592⟩,
  ⟨3421350,3710527⟩,
  ⟨3421279,3710461⟩,
  ⟨3421209,3710396⟩,
  ⟨3421138,3710331⟩,
  ⟨3421067,3710266⟩,
  ⟨3420997,3710201⟩,
  ⟨3420926,3710136⟩,
  ⟨3420856,3710071⟩,
  ⟨3420785,3710006⟩,
  ⟨3420715,3709941⟩,
  ⟨3420644,3709876⟩,
  ⟨3420574,3709811⟩,
  ⟨3420503,3709746⟩,
  ⟨3420433,3709681⟩,
  ⟨3420362,3709616⟩,
  ⟨3420292,3709551⟩,
  ⟨3420221,3709486⟩,
  ⟨3420151,3709421⟩,
  ⟨3420080,3709356⟩,
  ⟨3420010,3709291⟩,
  ⟨3419939,3709227⟩,
  ⟨3419869,3709162⟩,
  ⟨3419798,3709097⟩,
  ⟨3419728,3709032⟩,
  ⟨3419658,3708967⟩,
  ⟨3419587,3708902⟩,
  ⟨3419517,3708837⟩,
  ⟨3419446,3708772⟩
]

theorem screenA106600Block07776_07808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07776 screenA106600Boundary07808 screenA106600Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7776 screenA106600Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07808_07840 : List CellEndpoint := [
  ⟨3419376,3708707⟩,
  ⟨3419306,3708643⟩,
  ⟨3419235,3708578⟩,
  ⟨3419165,3708513⟩,
  ⟨3419094,3708448⟩,
  ⟨3419024,3708383⟩,
  ⟨3418954,3708318⟩,
  ⟨3418883,3708253⟩,
  ⟨3418813,3708189⟩,
  ⟨3418743,3708124⟩,
  ⟨3418672,3708059⟩,
  ⟨3418602,3707994⟩,
  ⟨3418532,3707929⟩,
  ⟨3418461,3707865⟩,
  ⟨3418391,3707800⟩,
  ⟨3418321,3707735⟩,
  ⟨3418251,3707670⟩,
  ⟨3418180,3707606⟩,
  ⟨3418110,3707541⟩,
  ⟨3418040,3707476⟩,
  ⟨3417970,3707411⟩,
  ⟨3417899,3707347⟩,
  ⟨3417829,3707282⟩,
  ⟨3417759,3707217⟩,
  ⟨3417689,3707153⟩,
  ⟨3417618,3707088⟩,
  ⟨3417548,3707023⟩,
  ⟨3417478,3706959⟩,
  ⟨3417408,3706894⟩,
  ⟨3417338,3706829⟩,
  ⟨3417267,3706765⟩,
  ⟨3417197,3706700⟩
]

theorem screenA106600Block07808_07840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07808 screenA106600Boundary07840 screenA106600Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7808 screenA106600Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07840_07872 : List CellEndpoint := [
  ⟨3417127,3706635⟩,
  ⟨3417057,3706571⟩,
  ⟨3416987,3706506⟩,
  ⟨3416917,3706441⟩,
  ⟨3416846,3706377⟩,
  ⟨3416776,3706312⟩,
  ⟨3416706,3706248⟩,
  ⟨3416636,3706183⟩,
  ⟨3416566,3706118⟩,
  ⟨3416496,3706054⟩,
  ⟨3416426,3705989⟩,
  ⟨3416356,3705925⟩,
  ⟨3416286,3705860⟩,
  ⟨3416216,3705796⟩,
  ⟨3416146,3705731⟩,
  ⟨3416075,3705667⟩,
  ⟨3416005,3705602⟩,
  ⟨3415935,3705538⟩,
  ⟨3415865,3705473⟩,
  ⟨3415795,3705409⟩,
  ⟨3415725,3705344⟩,
  ⟨3415655,3705280⟩,
  ⟨3415585,3705215⟩,
  ⟨3415515,3705151⟩,
  ⟨3415445,3705086⟩,
  ⟨3415375,3705022⟩,
  ⟨3415305,3704957⟩,
  ⟨3415235,3704893⟩,
  ⟨3415165,3704828⟩,
  ⟨3415095,3704764⟩,
  ⟨3415026,3704699⟩,
  ⟨3414956,3704635⟩
]

theorem screenA106600Block07840_07872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07840 screenA106600Boundary07872 screenA106600Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7840 screenA106600Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07872_07904 : List CellEndpoint := [
  ⟨3414886,3704571⟩,
  ⟨3414816,3704506⟩,
  ⟨3414746,3704442⟩,
  ⟨3414676,3704377⟩,
  ⟨3414606,3704313⟩,
  ⟨3414536,3704249⟩,
  ⟨3414466,3704184⟩,
  ⟨3414396,3704120⟩,
  ⟨3414327,3704056⟩,
  ⟨3414257,3703991⟩,
  ⟨3414187,3703927⟩,
  ⟨3414117,3703863⟩,
  ⟨3414047,3703798⟩,
  ⟨3413977,3703734⟩,
  ⟨3413907,3703670⟩,
  ⟨3413838,3703605⟩,
  ⟨3413768,3703541⟩,
  ⟨3413698,3703477⟩,
  ⟨3413628,3703413⟩,
  ⟨3413558,3703348⟩,
  ⟨3413489,3703284⟩,
  ⟨3413419,3703220⟩,
  ⟨3413349,3703155⟩,
  ⟨3413279,3703091⟩,
  ⟨3413210,3703027⟩,
  ⟨3413140,3702963⟩,
  ⟨3413070,3702899⟩,
  ⟨3413000,3702834⟩,
  ⟨3412931,3702770⟩,
  ⟨3412861,3702706⟩,
  ⟨3412791,3702642⟩,
  ⟨3412721,3702578⟩
]

theorem screenA106600Block07872_07904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07872 screenA106600Boundary07904 screenA106600Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7872 screenA106600Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07904_07936 : List CellEndpoint := [
  ⟨3412652,3702513⟩,
  ⟨3412582,3702449⟩,
  ⟨3412512,3702385⟩,
  ⟨3412443,3702321⟩,
  ⟨3412373,3702257⟩,
  ⟨3412303,3702193⟩,
  ⟨3412234,3702128⟩,
  ⟨3412164,3702064⟩,
  ⟨3412094,3702000⟩,
  ⟨3412025,3701936⟩,
  ⟨3411955,3701872⟩,
  ⟨3411885,3701808⟩,
  ⟨3411816,3701744⟩,
  ⟨3411746,3701680⟩,
  ⟨3411677,3701616⟩,
  ⟨3411607,3701552⟩,
  ⟨3411538,3701487⟩,
  ⟨3411468,3701423⟩,
  ⟨3411398,3701359⟩,
  ⟨3411329,3701295⟩,
  ⟨3411259,3701231⟩,
  ⟨3411190,3701167⟩,
  ⟨3411120,3701103⟩,
  ⟨3411051,3701039⟩,
  ⟨3410981,3700975⟩,
  ⟨3410912,3700911⟩,
  ⟨3410842,3700847⟩,
  ⟨3410773,3700783⟩,
  ⟨3410703,3700719⟩,
  ⟨3410634,3700655⟩,
  ⟨3410564,3700591⟩,
  ⟨3410495,3700527⟩
]

theorem screenA106600Block07904_07936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07904 screenA106600Boundary07936 screenA106600Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7904 screenA106600Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07936_07968 : List CellEndpoint := [
  ⟨3410425,3700463⟩,
  ⟨3410356,3700399⟩,
  ⟨3410286,3700335⟩,
  ⟨3410217,3700272⟩,
  ⟨3410147,3700208⟩,
  ⟨3410078,3700144⟩,
  ⟨3410008,3700080⟩,
  ⟨3409939,3700016⟩,
  ⟨3409870,3699952⟩,
  ⟨3409800,3699888⟩,
  ⟨3409731,3699824⟩,
  ⟨3409661,3699760⟩,
  ⟨3409592,3699696⟩,
  ⟨3409523,3699633⟩,
  ⟨3409453,3699569⟩,
  ⟨3409384,3699505⟩,
  ⟨3409315,3699441⟩,
  ⟨3409245,3699377⟩,
  ⟨3409176,3699313⟩,
  ⟨3409106,3699250⟩,
  ⟨3409037,3699186⟩,
  ⟨3408968,3699122⟩,
  ⟨3408899,3699058⟩,
  ⟨3408829,3698994⟩,
  ⟨3408760,3698931⟩,
  ⟨3408691,3698867⟩,
  ⟨3408621,3698803⟩,
  ⟨3408552,3698739⟩,
  ⟨3408483,3698676⟩,
  ⟨3408414,3698612⟩,
  ⟨3408344,3698548⟩,
  ⟨3408275,3698484⟩
]

theorem screenA106600Block07936_07968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07936 screenA106600Boundary07968 screenA106600Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7936 screenA106600Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07968_08000 : List CellEndpoint := [
  ⟨3408206,3698421⟩,
  ⟨3408137,3698357⟩,
  ⟨3408067,3698293⟩,
  ⟨3407998,3698229⟩,
  ⟨3407929,3698166⟩,
  ⟨3407860,3698102⟩,
  ⟨3407790,3698038⟩,
  ⟨3407721,3697975⟩,
  ⟨3407652,3697911⟩,
  ⟨3407583,3697847⟩,
  ⟨3407514,3697784⟩,
  ⟨3407445,3697720⟩,
  ⟨3407375,3697656⟩,
  ⟨3407306,3697593⟩,
  ⟨3407237,3697529⟩,
  ⟨3407168,3697466⟩,
  ⟨3407099,3697402⟩,
  ⟨3407030,3697338⟩,
  ⟨3406961,3697275⟩,
  ⟨3406891,3697211⟩,
  ⟨3406822,3697148⟩,
  ⟨3406753,3697084⟩,
  ⟨3406684,3697020⟩,
  ⟨3406615,3696957⟩,
  ⟨3406546,3696893⟩,
  ⟨3406477,3696830⟩,
  ⟨3406408,3696766⟩,
  ⟨3406339,3696703⟩,
  ⟨3406270,3696639⟩,
  ⟨3406201,3696576⟩,
  ⟨3406132,3696512⟩,
  ⟨3406063,3696449⟩
]

theorem screenA106600Block07968_08000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07968 screenA106600Boundary08000 screenA106600Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7968 screenA106600Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08000_08032 : List CellEndpoint := [
  ⟨3405994,3696385⟩,
  ⟨3405925,3696322⟩,
  ⟨3405856,3696258⟩,
  ⟨3405787,3696195⟩,
  ⟨3405718,3696131⟩,
  ⟨3405649,3696068⟩,
  ⟨3405580,3696004⟩,
  ⟨3405511,3695941⟩,
  ⟨3405442,3695877⟩,
  ⟨3405373,3695814⟩,
  ⟨3405304,3695750⟩,
  ⟨3405235,3695687⟩,
  ⟨3405166,3695624⟩,
  ⟨3405097,3695560⟩,
  ⟨3405028,3695497⟩,
  ⟨3404959,3695433⟩,
  ⟨3404890,3695370⟩,
  ⟨3404821,3695307⟩,
  ⟨3404753,3695243⟩,
  ⟨3404684,3695180⟩,
  ⟨3404615,3695116⟩,
  ⟨3404546,3695053⟩,
  ⟨3404477,3694990⟩,
  ⟨3404408,3694926⟩,
  ⟨3404339,3694863⟩,
  ⟨3404270,3694800⟩,
  ⟨3404202,3694736⟩,
  ⟨3404133,3694673⟩,
  ⟨3404064,3694610⟩,
  ⟨3403995,3694546⟩,
  ⟨3403926,3694483⟩,
  ⟨3403857,3694420⟩
]

theorem screenA106600Block08000_08032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08000 screenA106600Boundary08032 screenA106600Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8000 screenA106600Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08032_08064 : List CellEndpoint := [
  ⟨3403789,3694357⟩,
  ⟨3403720,3694293⟩,
  ⟨3403651,3694230⟩,
  ⟨3403582,3694167⟩,
  ⟨3403514,3694104⟩,
  ⟨3403445,3694040⟩,
  ⟨3403376,3693977⟩,
  ⟨3403307,3693914⟩,
  ⟨3403239,3693851⟩,
  ⟨3403170,3693787⟩,
  ⟨3403101,3693724⟩,
  ⟨3403032,3693661⟩,
  ⟨3402964,3693598⟩,
  ⟨3402895,3693535⟩,
  ⟨3402826,3693471⟩,
  ⟨3402758,3693408⟩,
  ⟨3402689,3693345⟩,
  ⟨3402620,3693282⟩,
  ⟨3402552,3693219⟩,
  ⟨3402483,3693156⟩,
  ⟨3402414,3693092⟩,
  ⟨3402346,3693029⟩,
  ⟨3402277,3692966⟩,
  ⟨3402208,3692903⟩,
  ⟨3402140,3692840⟩,
  ⟨3402071,3692777⟩,
  ⟨3402003,3692714⟩,
  ⟨3401934,3692651⟩,
  ⟨3401865,3692588⟩,
  ⟨3401797,3692524⟩,
  ⟨3401728,3692461⟩,
  ⟨3401660,3692398⟩
]

theorem screenA106600Block08032_08064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08032 screenA106600Boundary08064 screenA106600Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8032 screenA106600Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08064_08096 : List CellEndpoint := [
  ⟨3401591,3692335⟩,
  ⟨3401522,3692272⟩,
  ⟨3401454,3692209⟩,
  ⟨3401385,3692146⟩,
  ⟨3401317,3692083⟩,
  ⟨3401248,3692020⟩,
  ⟨3401180,3691957⟩,
  ⟨3401111,3691894⟩,
  ⟨3401043,3691831⟩,
  ⟨3400974,3691768⟩,
  ⟨3400906,3691705⟩,
  ⟨3400837,3691642⟩,
  ⟨3400769,3691579⟩,
  ⟨3400700,3691516⟩,
  ⟨3400632,3691453⟩,
  ⟨3400563,3691390⟩,
  ⟨3400495,3691327⟩,
  ⟨3400426,3691264⟩,
  ⟨3400358,3691201⟩,
  ⟨3400289,3691138⟩,
  ⟨3400221,3691075⟩,
  ⟨3400152,3691013⟩,
  ⟨3400084,3690950⟩,
  ⟨3400016,3690887⟩,
  ⟨3399947,3690824⟩,
  ⟨3399879,3690761⟩,
  ⟨3399810,3690698⟩,
  ⟨3399742,3690635⟩,
  ⟨3399674,3690572⟩,
  ⟨3399605,3690509⟩,
  ⟨3399537,3690447⟩,
  ⟨3399469,3690384⟩
]

theorem screenA106600Block08064_08096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08064 screenA106600Boundary08096 screenA106600Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8064 screenA106600Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08096_08128 : List CellEndpoint := [
  ⟨3399400,3690321⟩,
  ⟨3399332,3690258⟩,
  ⟨3399264,3690195⟩,
  ⟨3399195,3690132⟩,
  ⟨3399127,3690070⟩,
  ⟨3399059,3690007⟩,
  ⟨3398990,3689944⟩,
  ⟨3398922,3689881⟩,
  ⟨3398854,3689818⟩,
  ⟨3398785,3689756⟩,
  ⟨3398717,3689693⟩,
  ⟨3398649,3689630⟩,
  ⟨3398581,3689567⟩,
  ⟨3398512,3689505⟩,
  ⟨3398444,3689442⟩,
  ⟨3398376,3689379⟩,
  ⟨3398307,3689316⟩,
  ⟨3398239,3689254⟩,
  ⟨3398171,3689191⟩,
  ⟨3398103,3689128⟩,
  ⟨3398035,3689066⟩,
  ⟨3397966,3689003⟩,
  ⟨3397898,3688940⟩,
  ⟨3397830,3688877⟩,
  ⟨3397762,3688815⟩,
  ⟨3397694,3688752⟩,
  ⟨3397625,3688689⟩,
  ⟨3397557,3688627⟩,
  ⟨3397489,3688564⟩,
  ⟨3397421,3688501⟩,
  ⟨3397353,3688439⟩,
  ⟨3397285,3688376⟩
]

theorem screenA106600Block08096_08128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08096 screenA106600Boundary08128 screenA106600Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8096 screenA106600Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08128_08160 : List CellEndpoint := [
  ⟨3397216,3688314⟩,
  ⟨3397148,3688251⟩,
  ⟨3397080,3688188⟩,
  ⟨3397012,3688126⟩,
  ⟨3396944,3688063⟩,
  ⟨3396876,3688001⟩,
  ⟨3396808,3687938⟩,
  ⟨3396740,3687875⟩,
  ⟨3396672,3687813⟩,
  ⟨3396603,3687750⟩,
  ⟨3396535,3687688⟩,
  ⟨3396467,3687625⟩,
  ⟨3396399,3687563⟩,
  ⟨3396331,3687500⟩,
  ⟨3396263,3687438⟩,
  ⟨3396195,3687375⟩,
  ⟨3396127,3687313⟩,
  ⟨3396059,3687250⟩,
  ⟨3395991,3687187⟩,
  ⟨3395923,3687125⟩,
  ⟨3395855,3687063⟩,
  ⟨3395787,3687000⟩,
  ⟨3395719,3686938⟩,
  ⟨3395651,3686875⟩,
  ⟨3395583,3686813⟩,
  ⟨3395515,3686750⟩,
  ⟨3395447,3686688⟩,
  ⟨3395379,3686625⟩,
  ⟨3395311,3686563⟩,
  ⟨3395243,3686500⟩,
  ⟨3395176,3686438⟩,
  ⟨3395108,3686376⟩
]

theorem screenA106600Block08128_08160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08128 screenA106600Boundary08160 screenA106600Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8128 screenA106600Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08160_08192 : List CellEndpoint := [
  ⟨3395040,3686313⟩,
  ⟨3394972,3686251⟩,
  ⟨3394904,3686188⟩,
  ⟨3394836,3686126⟩,
  ⟨3394768,3686064⟩,
  ⟨3394700,3686001⟩,
  ⟨3394632,3685939⟩,
  ⟨3394564,3685876⟩,
  ⟨3394497,3685814⟩,
  ⟨3394429,3685752⟩,
  ⟨3394361,3685689⟩,
  ⟨3394293,3685627⟩,
  ⟨3394225,3685565⟩,
  ⟨3394157,3685502⟩,
  ⟨3394089,3685440⟩,
  ⟨3394022,3685378⟩,
  ⟨3393954,3685316⟩,
  ⟨3393886,3685253⟩,
  ⟨3393818,3685191⟩,
  ⟨3393750,3685129⟩,
  ⟨3393683,3685066⟩,
  ⟨3393615,3685004⟩,
  ⟨3393547,3684942⟩,
  ⟨3393479,3684880⟩,
  ⟨3393412,3684817⟩,
  ⟨3393344,3684755⟩,
  ⟨3393276,3684693⟩,
  ⟨3393208,3684631⟩,
  ⟨3393141,3684568⟩,
  ⟨3393073,3684506⟩,
  ⟨3393005,3684444⟩,
  ⟨3392937,3684382⟩
]

theorem screenA106600Block08160_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08160 screenA106600Boundary08192 screenA106600Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8160 screenA106600Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07680_07744 : List CellEndpoint := screenA106600Rows07680_07712++screenA106600Rows07712_07744
theorem screenA106600Block07680_07744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07680 screenA106600Boundary07744 screenA106600Rows07680_07744 :=
  screenA106600Block07680_07712.append screenA106600Block07712_07744

def screenA106600Rows07744_07808 : List CellEndpoint := screenA106600Rows07744_07776++screenA106600Rows07776_07808
theorem screenA106600Block07744_07808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07744 screenA106600Boundary07808 screenA106600Rows07744_07808 :=
  screenA106600Block07744_07776.append screenA106600Block07776_07808

def screenA106600Rows07680_07808 : List CellEndpoint := screenA106600Rows07680_07744++screenA106600Rows07744_07808
theorem screenA106600Block07680_07808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07680 screenA106600Boundary07808 screenA106600Rows07680_07808 :=
  screenA106600Block07680_07744.append screenA106600Block07744_07808

def screenA106600Rows07808_07872 : List CellEndpoint := screenA106600Rows07808_07840++screenA106600Rows07840_07872
theorem screenA106600Block07808_07872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07808 screenA106600Boundary07872 screenA106600Rows07808_07872 :=
  screenA106600Block07808_07840.append screenA106600Block07840_07872

def screenA106600Rows07872_07936 : List CellEndpoint := screenA106600Rows07872_07904++screenA106600Rows07904_07936
theorem screenA106600Block07872_07936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07872 screenA106600Boundary07936 screenA106600Rows07872_07936 :=
  screenA106600Block07872_07904.append screenA106600Block07904_07936

def screenA106600Rows07808_07936 : List CellEndpoint := screenA106600Rows07808_07872++screenA106600Rows07872_07936
theorem screenA106600Block07808_07936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07808 screenA106600Boundary07936 screenA106600Rows07808_07936 :=
  screenA106600Block07808_07872.append screenA106600Block07872_07936

def screenA106600Rows07680_07936 : List CellEndpoint := screenA106600Rows07680_07808++screenA106600Rows07808_07936
theorem screenA106600Block07680_07936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07680 screenA106600Boundary07936 screenA106600Rows07680_07936 :=
  screenA106600Block07680_07808.append screenA106600Block07808_07936

def screenA106600Rows07936_08000 : List CellEndpoint := screenA106600Rows07936_07968++screenA106600Rows07968_08000
theorem screenA106600Block07936_08000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07936 screenA106600Boundary08000 screenA106600Rows07936_08000 :=
  screenA106600Block07936_07968.append screenA106600Block07968_08000

def screenA106600Rows08000_08064 : List CellEndpoint := screenA106600Rows08000_08032++screenA106600Rows08032_08064
theorem screenA106600Block08000_08064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08000 screenA106600Boundary08064 screenA106600Rows08000_08064 :=
  screenA106600Block08000_08032.append screenA106600Block08032_08064

def screenA106600Rows07936_08064 : List CellEndpoint := screenA106600Rows07936_08000++screenA106600Rows08000_08064
theorem screenA106600Block07936_08064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07936 screenA106600Boundary08064 screenA106600Rows07936_08064 :=
  screenA106600Block07936_08000.append screenA106600Block08000_08064

def screenA106600Rows08064_08128 : List CellEndpoint := screenA106600Rows08064_08096++screenA106600Rows08096_08128
theorem screenA106600Block08064_08128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08064 screenA106600Boundary08128 screenA106600Rows08064_08128 :=
  screenA106600Block08064_08096.append screenA106600Block08096_08128

def screenA106600Rows08128_08192 : List CellEndpoint := screenA106600Rows08128_08160++screenA106600Rows08160_08192
theorem screenA106600Block08128_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08128 screenA106600Boundary08192 screenA106600Rows08128_08192 :=
  screenA106600Block08128_08160.append screenA106600Block08160_08192

def screenA106600Rows08064_08192 : List CellEndpoint := screenA106600Rows08064_08128++screenA106600Rows08128_08192
theorem screenA106600Block08064_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08064 screenA106600Boundary08192 screenA106600Rows08064_08192 :=
  screenA106600Block08064_08128.append screenA106600Block08128_08192

def screenA106600Rows07936_08192 : List CellEndpoint := screenA106600Rows07936_08064++screenA106600Rows08064_08192
theorem screenA106600Block07936_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07936 screenA106600Boundary08192 screenA106600Rows07936_08192 :=
  screenA106600Block07936_08064.append screenA106600Block08064_08192

def screenA106600Rows07680_08192 : List CellEndpoint := screenA106600Rows07680_07936++screenA106600Rows07936_08192
theorem screenA106600Block07680_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07680 screenA106600Boundary08192 screenA106600Rows07680_08192 :=
  screenA106600Block07680_07936.append screenA106600Block07936_08192

end V8.RealModel.ScreenGrid
