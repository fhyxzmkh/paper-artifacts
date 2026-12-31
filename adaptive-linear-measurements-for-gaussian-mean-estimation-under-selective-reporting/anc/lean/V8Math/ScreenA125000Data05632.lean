import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows05632_05664 : List CellEndpoint := [
  ⟨3639137,3913173⟩,
  ⟨3639045,3913088⟩,
  ⟨3638953,3913002⟩,
  ⟨3638862,3912916⟩,
  ⟨3638770,3912831⟩,
  ⟨3638679,3912745⟩,
  ⟨3638587,3912659⟩,
  ⟨3638495,3912574⟩,
  ⟨3638404,3912488⟩,
  ⟨3638312,3912403⟩,
  ⟨3638221,3912317⟩,
  ⟨3638129,3912231⟩,
  ⟨3638038,3912146⟩,
  ⟨3637947,3912060⟩,
  ⟨3637855,3911975⟩,
  ⟨3637764,3911889⟩,
  ⟨3637672,3911804⟩,
  ⟨3637581,3911718⟩,
  ⟨3637489,3911633⟩,
  ⟨3637398,3911547⟩,
  ⟨3637307,3911462⟩,
  ⟨3637215,3911376⟩,
  ⟨3637124,3911291⟩,
  ⟨3637033,3911206⟩,
  ⟨3636941,3911120⟩,
  ⟨3636850,3911035⟩,
  ⟨3636759,3910949⟩,
  ⟨3636668,3910864⟩,
  ⟨3636576,3910779⟩,
  ⟨3636485,3910693⟩,
  ⟨3636394,3910608⟩,
  ⟨3636303,3910523⟩
]

theorem screenA125000Block05632_05664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05632 screenA125000Boundary05664 screenA125000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5632 screenA125000Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05664_05696 : List CellEndpoint := [
  ⟨3636212,3910437⟩,
  ⟨3636120,3910352⟩,
  ⟨3636029,3910267⟩,
  ⟨3635938,3910182⟩,
  ⟨3635847,3910096⟩,
  ⟨3635756,3910011⟩,
  ⟨3635665,3909926⟩,
  ⟨3635574,3909841⟩,
  ⟨3635482,3909756⟩,
  ⟨3635391,3909670⟩,
  ⟨3635300,3909585⟩,
  ⟨3635209,3909500⟩,
  ⟨3635118,3909415⟩,
  ⟨3635027,3909330⟩,
  ⟨3634936,3909245⟩,
  ⟨3634845,3909160⟩,
  ⟨3634754,3909075⟩,
  ⟨3634663,3908989⟩,
  ⟨3634572,3908904⟩,
  ⟨3634482,3908819⟩,
  ⟨3634391,3908734⟩,
  ⟨3634300,3908649⟩,
  ⟨3634209,3908564⟩,
  ⟨3634118,3908479⟩,
  ⟨3634027,3908394⟩,
  ⟨3633936,3908309⟩,
  ⟨3633845,3908225⟩,
  ⟨3633755,3908140⟩,
  ⟨3633664,3908055⟩,
  ⟨3633573,3907970⟩,
  ⟨3633482,3907885⟩,
  ⟨3633391,3907800⟩
]

theorem screenA125000Block05664_05696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05664 screenA125000Boundary05696 screenA125000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5664 screenA125000Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05696_05728 : List CellEndpoint := [
  ⟨3633301,3907715⟩,
  ⟨3633210,3907630⟩,
  ⟨3633119,3907545⟩,
  ⟨3633029,3907461⟩,
  ⟨3632938,3907376⟩,
  ⟨3632847,3907291⟩,
  ⟨3632757,3907206⟩,
  ⟨3632666,3907121⟩,
  ⟨3632575,3907037⟩,
  ⟨3632485,3906952⟩,
  ⟨3632394,3906867⟩,
  ⟨3632303,3906782⟩,
  ⟨3632213,3906698⟩,
  ⟨3632122,3906613⟩,
  ⟨3632032,3906528⟩,
  ⟨3631941,3906444⟩,
  ⟨3631851,3906359⟩,
  ⟨3631760,3906274⟩,
  ⟨3631670,3906190⟩,
  ⟨3631579,3906105⟩,
  ⟨3631489,3906021⟩,
  ⟨3631398,3905936⟩,
  ⟨3631308,3905851⟩,
  ⟨3631217,3905767⟩,
  ⟨3631127,3905682⟩,
  ⟨3631036,3905598⟩,
  ⟨3630946,3905513⟩,
  ⟨3630856,3905429⟩,
  ⟨3630765,3905344⟩,
  ⟨3630675,3905260⟩,
  ⟨3630585,3905175⟩,
  ⟨3630494,3905091⟩
]

theorem screenA125000Block05696_05728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05696 screenA125000Boundary05728 screenA125000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5696 screenA125000Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05728_05760 : List CellEndpoint := [
  ⟨3630404,3905006⟩,
  ⟨3630314,3904922⟩,
  ⟨3630223,3904838⟩,
  ⟨3630133,3904753⟩,
  ⟨3630043,3904669⟩,
  ⟨3629953,3904584⟩,
  ⟨3629862,3904500⟩,
  ⟨3629772,3904416⟩,
  ⟨3629682,3904331⟩,
  ⟨3629592,3904247⟩,
  ⟨3629502,3904163⟩,
  ⟨3629411,3904078⟩,
  ⟨3629321,3903994⟩,
  ⟨3629231,3903910⟩,
  ⟨3629141,3903826⟩,
  ⟨3629051,3903741⟩,
  ⟨3628961,3903657⟩,
  ⟨3628871,3903573⟩,
  ⟨3628781,3903489⟩,
  ⟨3628690,3903404⟩,
  ⟨3628600,3903320⟩,
  ⟨3628510,3903236⟩,
  ⟨3628420,3903152⟩,
  ⟨3628330,3903068⟩,
  ⟨3628240,3902984⟩,
  ⟨3628150,3902899⟩,
  ⟨3628060,3902815⟩,
  ⟨3627971,3902731⟩,
  ⟨3627881,3902647⟩,
  ⟨3627791,3902563⟩,
  ⟨3627701,3902479⟩,
  ⟨3627611,3902395⟩
]

theorem screenA125000Block05728_05760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05728 screenA125000Boundary05760 screenA125000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5728 screenA125000Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05760_05792 : List CellEndpoint := [
  ⟨3627521,3902311⟩,
  ⟨3627431,3902227⟩,
  ⟨3627341,3902143⟩,
  ⟨3627251,3902059⟩,
  ⟨3627162,3901975⟩,
  ⟨3627072,3901891⟩,
  ⟨3626982,3901807⟩,
  ⟨3626892,3901723⟩,
  ⟨3626802,3901639⟩,
  ⟨3626713,3901555⟩,
  ⟨3626623,3901471⟩,
  ⟨3626533,3901388⟩,
  ⟨3626443,3901304⟩,
  ⟨3626354,3901220⟩,
  ⟨3626264,3901136⟩,
  ⟨3626174,3901052⟩,
  ⟨3626085,3900968⟩,
  ⟨3625995,3900885⟩,
  ⟨3625905,3900801⟩,
  ⟨3625816,3900717⟩,
  ⟨3625726,3900633⟩,
  ⟨3625637,3900549⟩,
  ⟨3625547,3900466⟩,
  ⟨3625457,3900382⟩,
  ⟨3625368,3900298⟩,
  ⟨3625278,3900215⟩,
  ⟨3625189,3900131⟩,
  ⟨3625099,3900047⟩,
  ⟨3625010,3899963⟩,
  ⟨3624920,3899880⟩,
  ⟨3624831,3899796⟩,
  ⟨3624741,3899713⟩
]

theorem screenA125000Block05760_05792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05760 screenA125000Boundary05792 screenA125000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5760 screenA125000Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05792_05824 : List CellEndpoint := [
  ⟨3624652,3899629⟩,
  ⟨3624562,3899545⟩,
  ⟨3624473,3899462⟩,
  ⟨3624384,3899378⟩,
  ⟨3624294,3899295⟩,
  ⟨3624205,3899211⟩,
  ⟨3624115,3899128⟩,
  ⟨3624026,3899044⟩,
  ⟨3623937,3898961⟩,
  ⟨3623847,3898877⟩,
  ⟨3623758,3898794⟩,
  ⟨3623669,3898710⟩,
  ⟨3623579,3898627⟩,
  ⟨3623490,3898543⟩,
  ⟨3623401,3898460⟩,
  ⟨3623312,3898376⟩,
  ⟨3623222,3898293⟩,
  ⟨3623133,3898209⟩,
  ⟨3623044,3898126⟩,
  ⟨3622955,3898043⟩,
  ⟨3622866,3897959⟩,
  ⟨3622776,3897876⟩,
  ⟨3622687,3897793⟩,
  ⟨3622598,3897709⟩,
  ⟨3622509,3897626⟩,
  ⟨3622420,3897543⟩,
  ⟨3622331,3897459⟩,
  ⟨3622242,3897376⟩,
  ⟨3622153,3897293⟩,
  ⟨3622063,3897210⟩,
  ⟨3621974,3897126⟩,
  ⟨3621885,3897043⟩
]

theorem screenA125000Block05792_05824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05792 screenA125000Boundary05824 screenA125000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5792 screenA125000Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05824_05856 : List CellEndpoint := [
  ⟨3621796,3896960⟩,
  ⟨3621707,3896877⟩,
  ⟨3621618,3896794⟩,
  ⟨3621529,3896710⟩,
  ⟨3621440,3896627⟩,
  ⟨3621351,3896544⟩,
  ⟨3621262,3896461⟩,
  ⟨3621173,3896378⟩,
  ⟨3621085,3896295⟩,
  ⟨3620996,3896212⟩,
  ⟨3620907,3896129⟩,
  ⟨3620818,3896046⟩,
  ⟨3620729,3895963⟩,
  ⟨3620640,3895880⟩,
  ⟨3620551,3895796⟩,
  ⟨3620462,3895713⟩,
  ⟨3620374,3895630⟩,
  ⟨3620285,3895547⟩,
  ⟨3620196,3895464⟩,
  ⟨3620107,3895382⟩,
  ⟨3620018,3895299⟩,
  ⟨3619930,3895216⟩,
  ⟨3619841,3895133⟩,
  ⟨3619752,3895050⟩,
  ⟨3619663,3894967⟩,
  ⟨3619575,3894884⟩,
  ⟨3619486,3894801⟩,
  ⟨3619397,3894718⟩,
  ⟨3619309,3894635⟩,
  ⟨3619220,3894553⟩,
  ⟨3619131,3894470⟩,
  ⟨3619043,3894387⟩
]

theorem screenA125000Block05824_05856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05824 screenA125000Boundary05856 screenA125000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5824 screenA125000Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05856_05888 : List CellEndpoint := [
  ⟨3618954,3894304⟩,
  ⟨3618866,3894221⟩,
  ⟨3618777,3894139⟩,
  ⟨3618688,3894056⟩,
  ⟨3618600,3893973⟩,
  ⟨3618511,3893890⟩,
  ⟨3618423,3893808⟩,
  ⟨3618334,3893725⟩,
  ⟨3618246,3893642⟩,
  ⟨3618157,3893559⟩,
  ⟨3618069,3893477⟩,
  ⟨3617980,3893394⟩,
  ⟨3617892,3893311⟩,
  ⟨3617803,3893229⟩,
  ⟨3617715,3893146⟩,
  ⟨3617627,3893064⟩,
  ⟨3617538,3892981⟩,
  ⟨3617450,3892898⟩,
  ⟨3617361,3892816⟩,
  ⟨3617273,3892733⟩,
  ⟨3617185,3892651⟩,
  ⟨3617096,3892568⟩,
  ⟨3617008,3892486⟩,
  ⟨3616920,3892403⟩,
  ⟨3616831,3892321⟩,
  ⟨3616743,3892238⟩,
  ⟨3616655,3892156⟩,
  ⟨3616567,3892073⟩,
  ⟨3616478,3891991⟩,
  ⟨3616390,3891908⟩,
  ⟨3616302,3891826⟩,
  ⟨3616214,3891743⟩
]

theorem screenA125000Block05856_05888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05856 screenA125000Boundary05888 screenA125000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5856 screenA125000Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05888_05920 : List CellEndpoint := [
  ⟨3616125,3891661⟩,
  ⟨3616037,3891579⟩,
  ⟨3615949,3891496⟩,
  ⟨3615861,3891414⟩,
  ⟨3615773,3891332⟩,
  ⟨3615685,3891249⟩,
  ⟨3615596,3891167⟩,
  ⟨3615508,3891085⟩,
  ⟨3615420,3891002⟩,
  ⟨3615332,3890920⟩,
  ⟨3615244,3890838⟩,
  ⟨3615156,3890755⟩,
  ⟨3615068,3890673⟩,
  ⟨3614980,3890591⟩,
  ⟨3614892,3890509⟩,
  ⟨3614804,3890426⟩,
  ⟨3614716,3890344⟩,
  ⟨3614628,3890262⟩,
  ⟨3614540,3890180⟩,
  ⟨3614452,3890098⟩,
  ⟨3614364,3890016⟩,
  ⟨3614276,3889933⟩,
  ⟨3614188,3889851⟩,
  ⟨3614100,3889769⟩,
  ⟨3614012,3889687⟩,
  ⟨3613925,3889605⟩,
  ⟨3613837,3889523⟩,
  ⟨3613749,3889441⟩,
  ⟨3613661,3889359⟩,
  ⟨3613573,3889277⟩,
  ⟨3613485,3889195⟩,
  ⟨3613398,3889113⟩
]

theorem screenA125000Block05888_05920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05888 screenA125000Boundary05920 screenA125000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5888 screenA125000Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05920_05952 : List CellEndpoint := [
  ⟨3613310,3889031⟩,
  ⟨3613222,3888949⟩,
  ⟨3613134,3888867⟩,
  ⟨3613046,3888785⟩,
  ⟨3612959,3888703⟩,
  ⟨3612871,3888621⟩,
  ⟨3612783,3888539⟩,
  ⟨3612696,3888457⟩,
  ⟨3612608,3888375⟩,
  ⟨3612520,3888293⟩,
  ⟨3612433,3888211⟩,
  ⟨3612345,3888129⟩,
  ⟨3612257,3888048⟩,
  ⟨3612170,3887966⟩,
  ⟨3612082,3887884⟩,
  ⟨3611994,3887802⟩,
  ⟨3611907,3887720⟩,
  ⟨3611819,3887638⟩,
  ⟨3611732,3887557⟩,
  ⟨3611644,3887475⟩,
  ⟨3611557,3887393⟩,
  ⟨3611469,3887311⟩,
  ⟨3611382,3887230⟩,
  ⟨3611294,3887148⟩,
  ⟨3611207,3887066⟩,
  ⟨3611119,3886984⟩,
  ⟨3611032,3886903⟩,
  ⟨3610944,3886821⟩,
  ⟨3610857,3886739⟩,
  ⟨3610769,3886658⟩,
  ⟨3610682,3886576⟩,
  ⟨3610595,3886495⟩
]

theorem screenA125000Block05920_05952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05920 screenA125000Boundary05952 screenA125000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5920 screenA125000Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05952_05984 : List CellEndpoint := [
  ⟨3610507,3886413⟩,
  ⟨3610420,3886331⟩,
  ⟨3610332,3886250⟩,
  ⟨3610245,3886168⟩,
  ⟨3610158,3886087⟩,
  ⟨3610070,3886005⟩,
  ⟨3609983,3885923⟩,
  ⟨3609896,3885842⟩,
  ⟨3609809,3885760⟩,
  ⟨3609721,3885679⟩,
  ⟨3609634,3885597⟩,
  ⟨3609547,3885516⟩,
  ⟨3609460,3885434⟩,
  ⟨3609372,3885353⟩,
  ⟨3609285,3885272⟩,
  ⟨3609198,3885190⟩,
  ⟨3609111,3885109⟩,
  ⟨3609024,3885027⟩,
  ⟨3608936,3884946⟩,
  ⟨3608849,3884865⟩,
  ⟨3608762,3884783⟩,
  ⟨3608675,3884702⟩,
  ⟨3608588,3884620⟩,
  ⟨3608501,3884539⟩,
  ⟨3608414,3884458⟩,
  ⟨3608327,3884376⟩,
  ⟨3608240,3884295⟩,
  ⟨3608153,3884214⟩,
  ⟨3608065,3884133⟩,
  ⟨3607978,3884051⟩,
  ⟨3607891,3883970⟩,
  ⟨3607804,3883889⟩
]

theorem screenA125000Block05952_05984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05952 screenA125000Boundary05984 screenA125000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5952 screenA125000Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05984_06016 : List CellEndpoint := [
  ⟨3607717,3883808⟩,
  ⟨3607630,3883726⟩,
  ⟨3607543,3883645⟩,
  ⟨3607457,3883564⟩,
  ⟨3607370,3883483⟩,
  ⟨3607283,3883402⟩,
  ⟨3607196,3883321⟩,
  ⟨3607109,3883239⟩,
  ⟨3607022,3883158⟩,
  ⟨3606935,3883077⟩,
  ⟨3606848,3882996⟩,
  ⟨3606761,3882915⟩,
  ⟨3606675,3882834⟩,
  ⟨3606588,3882753⟩,
  ⟨3606501,3882672⟩,
  ⟨3606414,3882591⟩,
  ⟨3606327,3882510⟩,
  ⟨3606241,3882429⟩,
  ⟨3606154,3882348⟩,
  ⟨3606067,3882267⟩,
  ⟨3605980,3882186⟩,
  ⟨3605894,3882105⟩,
  ⟨3605807,3882024⟩,
  ⟨3605720,3881943⟩,
  ⟨3605633,3881862⟩,
  ⟨3605547,3881781⟩,
  ⟨3605460,3881700⟩,
  ⟨3605373,3881619⟩,
  ⟨3605287,3881538⟩,
  ⟨3605200,3881457⟩,
  ⟨3605114,3881376⟩,
  ⟨3605027,3881296⟩
]

theorem screenA125000Block05984_06016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05984 screenA125000Boundary06016 screenA125000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5984 screenA125000Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06016_06048 : List CellEndpoint := [
  ⟨3604940,3881215⟩,
  ⟨3604854,3881134⟩,
  ⟨3604767,3881053⟩,
  ⟨3604681,3880972⟩,
  ⟨3604594,3880891⟩,
  ⟨3604508,3880811⟩,
  ⟨3604421,3880730⟩,
  ⟨3604335,3880649⟩,
  ⟨3604248,3880568⟩,
  ⟨3604162,3880488⟩,
  ⟨3604075,3880407⟩,
  ⟨3603989,3880326⟩,
  ⟨3603902,3880245⟩,
  ⟨3603816,3880165⟩,
  ⟨3603729,3880084⟩,
  ⟨3603643,3880003⟩,
  ⟨3603557,3879923⟩,
  ⟨3603470,3879842⟩,
  ⟨3603384,3879762⟩,
  ⟨3603298,3879681⟩,
  ⟨3603211,3879600⟩,
  ⟨3603125,3879520⟩,
  ⟨3603039,3879439⟩,
  ⟨3602952,3879359⟩,
  ⟨3602866,3879278⟩,
  ⟨3602780,3879197⟩,
  ⟨3602693,3879117⟩,
  ⟨3602607,3879036⟩,
  ⟨3602521,3878956⟩,
  ⟨3602435,3878875⟩,
  ⟨3602349,3878795⟩,
  ⟨3602262,3878714⟩
]

theorem screenA125000Block06016_06048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06016 screenA125000Boundary06048 screenA125000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6016 screenA125000Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06048_06080 : List CellEndpoint := [
  ⟨3602176,3878634⟩,
  ⟨3602090,3878553⟩,
  ⟨3602004,3878473⟩,
  ⟨3601918,3878393⟩,
  ⟨3601831,3878312⟩,
  ⟨3601745,3878232⟩,
  ⟨3601659,3878151⟩,
  ⟨3601573,3878071⟩,
  ⟨3601487,3877991⟩,
  ⟨3601401,3877910⟩,
  ⟨3601315,3877830⟩,
  ⟨3601229,3877750⟩,
  ⟨3601143,3877669⟩,
  ⟨3601057,3877589⟩,
  ⟨3600971,3877509⟩,
  ⟨3600885,3877428⟩,
  ⟨3600799,3877348⟩,
  ⟨3600713,3877268⟩,
  ⟨3600627,3877188⟩,
  ⟨3600541,3877107⟩,
  ⟨3600455,3877027⟩,
  ⟨3600369,3876947⟩,
  ⟨3600283,3876867⟩,
  ⟨3600197,3876787⟩,
  ⟨3600111,3876706⟩,
  ⟨3600025,3876626⟩,
  ⟨3599939,3876546⟩,
  ⟨3599853,3876466⟩,
  ⟨3599768,3876386⟩,
  ⟨3599682,3876306⟩,
  ⟨3599596,3876225⟩,
  ⟨3599510,3876145⟩
]

theorem screenA125000Block06048_06080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06048 screenA125000Boundary06080 screenA125000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6048 screenA125000Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06080_06112 : List CellEndpoint := [
  ⟨3599424,3876065⟩,
  ⟨3599338,3875985⟩,
  ⟨3599253,3875905⟩,
  ⟨3599167,3875825⟩,
  ⟨3599081,3875745⟩,
  ⟨3598995,3875665⟩,
  ⟨3598910,3875585⟩,
  ⟨3598824,3875505⟩,
  ⟨3598738,3875425⟩,
  ⟨3598652,3875345⟩,
  ⟨3598567,3875265⟩,
  ⟨3598481,3875185⟩,
  ⟨3598395,3875105⟩,
  ⟨3598310,3875025⟩,
  ⟨3598224,3874945⟩,
  ⟨3598138,3874865⟩,
  ⟨3598053,3874785⟩,
  ⟨3597967,3874706⟩,
  ⟨3597882,3874626⟩,
  ⟨3597796,3874546⟩,
  ⟨3597710,3874466⟩,
  ⟨3597625,3874386⟩,
  ⟨3597539,3874306⟩,
  ⟨3597454,3874226⟩,
  ⟨3597368,3874147⟩,
  ⟨3597283,3874067⟩,
  ⟨3597197,3873987⟩,
  ⟨3597112,3873907⟩,
  ⟨3597026,3873828⟩,
  ⟨3596941,3873748⟩,
  ⟨3596855,3873668⟩,
  ⟨3596770,3873588⟩
]

theorem screenA125000Block06080_06112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06080 screenA125000Boundary06112 screenA125000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6080 screenA125000Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06112_06144 : List CellEndpoint := [
  ⟨3596685,3873509⟩,
  ⟨3596599,3873429⟩,
  ⟨3596514,3873349⟩,
  ⟨3596428,3873270⟩,
  ⟨3596343,3873190⟩,
  ⟨3596258,3873110⟩,
  ⟨3596172,3873031⟩,
  ⟨3596087,3872951⟩,
  ⟨3596002,3872871⟩,
  ⟨3595916,3872792⟩,
  ⟨3595831,3872712⟩,
  ⟨3595746,3872632⟩,
  ⟨3595660,3872553⟩,
  ⟨3595575,3872473⟩,
  ⟨3595490,3872394⟩,
  ⟨3595405,3872314⟩,
  ⟨3595319,3872235⟩,
  ⟨3595234,3872155⟩,
  ⟨3595149,3872076⟩,
  ⟨3595064,3871996⟩,
  ⟨3594979,3871917⟩,
  ⟨3594893,3871837⟩,
  ⟨3594808,3871758⟩,
  ⟨3594723,3871678⟩,
  ⟨3594638,3871599⟩,
  ⟨3594553,3871519⟩,
  ⟨3594468,3871440⟩,
  ⟨3594383,3871361⟩,
  ⟨3594298,3871281⟩,
  ⟨3594213,3871202⟩,
  ⟨3594127,3871122⟩,
  ⟨3594042,3871043⟩
]

theorem screenA125000Block06112_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06112 screenA125000Boundary06144 screenA125000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6112 screenA125000Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05632_05696 : List CellEndpoint := screenA125000Rows05632_05664++screenA125000Rows05664_05696
theorem screenA125000Block05632_05696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05632 screenA125000Boundary05696 screenA125000Rows05632_05696 :=
  screenA125000Block05632_05664.append screenA125000Block05664_05696

def screenA125000Rows05696_05760 : List CellEndpoint := screenA125000Rows05696_05728++screenA125000Rows05728_05760
theorem screenA125000Block05696_05760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05696 screenA125000Boundary05760 screenA125000Rows05696_05760 :=
  screenA125000Block05696_05728.append screenA125000Block05728_05760

def screenA125000Rows05632_05760 : List CellEndpoint := screenA125000Rows05632_05696++screenA125000Rows05696_05760
theorem screenA125000Block05632_05760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05632 screenA125000Boundary05760 screenA125000Rows05632_05760 :=
  screenA125000Block05632_05696.append screenA125000Block05696_05760

def screenA125000Rows05760_05824 : List CellEndpoint := screenA125000Rows05760_05792++screenA125000Rows05792_05824
theorem screenA125000Block05760_05824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05760 screenA125000Boundary05824 screenA125000Rows05760_05824 :=
  screenA125000Block05760_05792.append screenA125000Block05792_05824

def screenA125000Rows05824_05888 : List CellEndpoint := screenA125000Rows05824_05856++screenA125000Rows05856_05888
theorem screenA125000Block05824_05888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05824 screenA125000Boundary05888 screenA125000Rows05824_05888 :=
  screenA125000Block05824_05856.append screenA125000Block05856_05888

def screenA125000Rows05760_05888 : List CellEndpoint := screenA125000Rows05760_05824++screenA125000Rows05824_05888
theorem screenA125000Block05760_05888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05760 screenA125000Boundary05888 screenA125000Rows05760_05888 :=
  screenA125000Block05760_05824.append screenA125000Block05824_05888

def screenA125000Rows05632_05888 : List CellEndpoint := screenA125000Rows05632_05760++screenA125000Rows05760_05888
theorem screenA125000Block05632_05888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05632 screenA125000Boundary05888 screenA125000Rows05632_05888 :=
  screenA125000Block05632_05760.append screenA125000Block05760_05888

def screenA125000Rows05888_05952 : List CellEndpoint := screenA125000Rows05888_05920++screenA125000Rows05920_05952
theorem screenA125000Block05888_05952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05888 screenA125000Boundary05952 screenA125000Rows05888_05952 :=
  screenA125000Block05888_05920.append screenA125000Block05920_05952

def screenA125000Rows05952_06016 : List CellEndpoint := screenA125000Rows05952_05984++screenA125000Rows05984_06016
theorem screenA125000Block05952_06016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05952 screenA125000Boundary06016 screenA125000Rows05952_06016 :=
  screenA125000Block05952_05984.append screenA125000Block05984_06016

def screenA125000Rows05888_06016 : List CellEndpoint := screenA125000Rows05888_05952++screenA125000Rows05952_06016
theorem screenA125000Block05888_06016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05888 screenA125000Boundary06016 screenA125000Rows05888_06016 :=
  screenA125000Block05888_05952.append screenA125000Block05952_06016

def screenA125000Rows06016_06080 : List CellEndpoint := screenA125000Rows06016_06048++screenA125000Rows06048_06080
theorem screenA125000Block06016_06080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06016 screenA125000Boundary06080 screenA125000Rows06016_06080 :=
  screenA125000Block06016_06048.append screenA125000Block06048_06080

def screenA125000Rows06080_06144 : List CellEndpoint := screenA125000Rows06080_06112++screenA125000Rows06112_06144
theorem screenA125000Block06080_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06080 screenA125000Boundary06144 screenA125000Rows06080_06144 :=
  screenA125000Block06080_06112.append screenA125000Block06112_06144

def screenA125000Rows06016_06144 : List CellEndpoint := screenA125000Rows06016_06080++screenA125000Rows06080_06144
theorem screenA125000Block06016_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06016 screenA125000Boundary06144 screenA125000Rows06016_06144 :=
  screenA125000Block06016_06080.append screenA125000Block06080_06144

def screenA125000Rows05888_06144 : List CellEndpoint := screenA125000Rows05888_06016++screenA125000Rows06016_06144
theorem screenA125000Block05888_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05888 screenA125000Boundary06144 screenA125000Rows05888_06144 :=
  screenA125000Block05888_06016.append screenA125000Block06016_06144

def screenA125000Rows05632_06144 : List CellEndpoint := screenA125000Rows05632_05888++screenA125000Rows05888_06144
theorem screenA125000Block05632_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05632 screenA125000Boundary06144 screenA125000Rows05632_06144 :=
  screenA125000Block05632_05888.append screenA125000Block05888_06144

end V8.RealModel.ScreenGrid
