import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows05632_05664 : List CellEndpoint := [
  ⟨3580546,3858323⟩,
  ⟨3580453,3858237⟩,
  ⟨3580360,3858150⟩,
  ⟨3580267,3858063⟩,
  ⟨3580175,3857976⟩,
  ⟨3580082,3857890⟩,
  ⟨3579989,3857803⟩,
  ⟨3579896,3857716⟩,
  ⟨3579803,3857629⟩,
  ⟨3579710,3857543⟩,
  ⟨3579617,3857456⟩,
  ⟨3579524,3857369⟩,
  ⟨3579432,3857283⟩,
  ⟨3579339,3857196⟩,
  ⟨3579246,3857109⟩,
  ⟨3579153,3857023⟩,
  ⟨3579060,3856936⟩,
  ⟨3578968,3856850⟩,
  ⟨3578875,3856763⟩,
  ⟨3578782,3856677⟩,
  ⟨3578690,3856590⟩,
  ⟨3578597,3856503⟩,
  ⟨3578504,3856417⟩,
  ⟨3578412,3856330⟩,
  ⟨3578319,3856244⟩,
  ⟨3578226,3856158⟩,
  ⟨3578134,3856071⟩,
  ⟨3578041,3855985⟩,
  ⟨3577948,3855898⟩,
  ⟨3577856,3855812⟩,
  ⟨3577763,3855725⟩,
  ⟨3577671,3855639⟩
]

theorem screenA101300Block05632_05664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05632 screenA101300Boundary05664 screenA101300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5632 screenA101300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05664_05696 : List CellEndpoint := [
  ⟨3577578,3855553⟩,
  ⟨3577486,3855466⟩,
  ⟨3577393,3855380⟩,
  ⟨3577301,3855293⟩,
  ⟨3577208,3855207⟩,
  ⟨3577116,3855121⟩,
  ⟨3577023,3855035⟩,
  ⟨3576931,3854948⟩,
  ⟨3576838,3854862⟩,
  ⟨3576746,3854776⟩,
  ⟨3576654,3854689⟩,
  ⟨3576561,3854603⟩,
  ⟨3576469,3854517⟩,
  ⟨3576377,3854431⟩,
  ⟨3576284,3854345⟩,
  ⟨3576192,3854258⟩,
  ⟨3576100,3854172⟩,
  ⟨3576007,3854086⟩,
  ⟨3575915,3854000⟩,
  ⟨3575823,3853914⟩,
  ⟨3575731,3853828⟩,
  ⟨3575638,3853742⟩,
  ⟨3575546,3853656⟩,
  ⟨3575454,3853570⟩,
  ⟨3575362,3853483⟩,
  ⟨3575269,3853397⟩,
  ⟨3575177,3853311⟩,
  ⟨3575085,3853225⟩,
  ⟨3574993,3853139⟩,
  ⟨3574901,3853053⟩,
  ⟨3574809,3852967⟩,
  ⟨3574717,3852881⟩
]

theorem screenA101300Block05664_05696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05664 screenA101300Boundary05696 screenA101300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5664 screenA101300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05696_05728 : List CellEndpoint := [
  ⟨3574625,3852795⟩,
  ⟨3574532,3852710⟩,
  ⟨3574440,3852624⟩,
  ⟨3574348,3852538⟩,
  ⟨3574256,3852452⟩,
  ⟨3574164,3852366⟩,
  ⟨3574072,3852280⟩,
  ⟨3573980,3852194⟩,
  ⟨3573888,3852108⟩,
  ⟨3573796,3852023⟩,
  ⟨3573704,3851937⟩,
  ⟨3573613,3851851⟩,
  ⟨3573521,3851765⟩,
  ⟨3573429,3851679⟩,
  ⟨3573337,3851594⟩,
  ⟨3573245,3851508⟩,
  ⟨3573153,3851422⟩,
  ⟨3573061,3851336⟩,
  ⟨3572969,3851251⟩,
  ⟨3572878,3851165⟩,
  ⟨3572786,3851079⟩,
  ⟨3572694,3850994⟩,
  ⟨3572602,3850908⟩,
  ⟨3572510,3850822⟩,
  ⟨3572419,3850737⟩,
  ⟨3572327,3850651⟩,
  ⟨3572235,3850565⟩,
  ⟨3572143,3850480⟩,
  ⟨3572052,3850394⟩,
  ⟨3571960,3850309⟩,
  ⟨3571868,3850223⟩,
  ⟨3571777,3850138⟩
]

theorem screenA101300Block05696_05728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05696 screenA101300Boundary05728 screenA101300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5696 screenA101300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05728_05760 : List CellEndpoint := [
  ⟨3571685,3850052⟩,
  ⟨3571593,3849967⟩,
  ⟨3571502,3849881⟩,
  ⟨3571410,3849796⟩,
  ⟨3571319,3849710⟩,
  ⟨3571227,3849625⟩,
  ⟨3571135,3849539⟩,
  ⟨3571044,3849454⟩,
  ⟨3570952,3849368⟩,
  ⟨3570861,3849283⟩,
  ⟨3570769,3849198⟩,
  ⟨3570678,3849112⟩,
  ⟨3570586,3849027⟩,
  ⟨3570495,3848941⟩,
  ⟨3570403,3848856⟩,
  ⟨3570312,3848771⟩,
  ⟨3570220,3848685⟩,
  ⟨3570129,3848600⟩,
  ⟨3570038,3848515⟩,
  ⟨3569946,3848430⟩,
  ⟨3569855,3848344⟩,
  ⟨3569764,3848259⟩,
  ⟨3569672,3848174⟩,
  ⟨3569581,3848089⟩,
  ⟨3569490,3848003⟩,
  ⟨3569398,3847918⟩,
  ⟨3569307,3847833⟩,
  ⟨3569216,3847748⟩,
  ⟨3569124,3847663⟩,
  ⟨3569033,3847578⟩,
  ⟨3568942,3847492⟩,
  ⟨3568851,3847407⟩
]

theorem screenA101300Block05728_05760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05728 screenA101300Boundary05760 screenA101300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5728 screenA101300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05760_05792 : List CellEndpoint := [
  ⟨3568759,3847322⟩,
  ⟨3568668,3847237⟩,
  ⟨3568577,3847152⟩,
  ⟨3568486,3847067⟩,
  ⟨3568395,3846982⟩,
  ⟨3568304,3846897⟩,
  ⟨3568213,3846812⟩,
  ⟨3568121,3846727⟩,
  ⟨3568030,3846642⟩,
  ⟨3567939,3846557⟩,
  ⟨3567848,3846472⟩,
  ⟨3567757,3846387⟩,
  ⟨3567666,3846302⟩,
  ⟨3567575,3846217⟩,
  ⟨3567484,3846132⟩,
  ⟨3567393,3846047⟩,
  ⟨3567302,3845962⟩,
  ⟨3567211,3845877⟩,
  ⟨3567120,3845793⟩,
  ⟨3567029,3845708⟩,
  ⟨3566938,3845623⟩,
  ⟨3566847,3845538⟩,
  ⟨3566756,3845453⟩,
  ⟨3566665,3845368⟩,
  ⟨3566574,3845284⟩,
  ⟨3566484,3845199⟩,
  ⟨3566393,3845114⟩,
  ⟨3566302,3845029⟩,
  ⟨3566211,3844945⟩,
  ⟨3566120,3844860⟩,
  ⟨3566029,3844775⟩,
  ⟨3565939,3844690⟩
]

theorem screenA101300Block05760_05792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05760 screenA101300Boundary05792 screenA101300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5760 screenA101300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05792_05824 : List CellEndpoint := [
  ⟨3565848,3844606⟩,
  ⟨3565757,3844521⟩,
  ⟨3565666,3844436⟩,
  ⟨3565576,3844352⟩,
  ⟨3565485,3844267⟩,
  ⟨3565394,3844183⟩,
  ⟨3565303,3844098⟩,
  ⟨3565213,3844013⟩,
  ⟨3565122,3843929⟩,
  ⟨3565031,3843844⟩,
  ⟨3564941,3843760⟩,
  ⟨3564850,3843675⟩,
  ⟨3564759,3843591⟩,
  ⟨3564669,3843506⟩,
  ⟨3564578,3843421⟩,
  ⟨3564488,3843337⟩,
  ⟨3564397,3843252⟩,
  ⟨3564307,3843168⟩,
  ⟨3564216,3843084⟩,
  ⟨3564126,3842999⟩,
  ⟨3564035,3842915⟩,
  ⟨3563945,3842830⟩,
  ⟨3563854,3842746⟩,
  ⟨3563764,3842661⟩,
  ⟨3563673,3842577⟩,
  ⟨3563583,3842493⟩,
  ⟨3563492,3842408⟩,
  ⟨3563402,3842324⟩,
  ⟨3563311,3842240⟩,
  ⟨3563221,3842155⟩,
  ⟨3563131,3842071⟩,
  ⟨3563040,3841987⟩
]

theorem screenA101300Block05792_05824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05792 screenA101300Boundary05824 screenA101300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5792 screenA101300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05824_05856 : List CellEndpoint := [
  ⟨3562950,3841903⟩,
  ⟨3562860,3841818⟩,
  ⟨3562769,3841734⟩,
  ⟨3562679,3841650⟩,
  ⟨3562589,3841566⟩,
  ⟨3562498,3841481⟩,
  ⟨3562408,3841397⟩,
  ⟨3562318,3841313⟩,
  ⟨3562228,3841229⟩,
  ⟨3562137,3841145⟩,
  ⟨3562047,3841060⟩,
  ⟨3561957,3840976⟩,
  ⟨3561867,3840892⟩,
  ⟨3561777,3840808⟩,
  ⟨3561686,3840724⟩,
  ⟨3561596,3840640⟩,
  ⟨3561506,3840556⟩,
  ⟨3561416,3840472⟩,
  ⟨3561326,3840388⟩,
  ⟨3561236,3840304⟩,
  ⟨3561146,3840220⟩,
  ⟨3561056,3840136⟩,
  ⟨3560965,3840052⟩,
  ⟨3560875,3839968⟩,
  ⟨3560785,3839884⟩,
  ⟨3560695,3839800⟩,
  ⟨3560605,3839716⟩,
  ⟨3560515,3839632⟩,
  ⟨3560425,3839548⟩,
  ⟨3560335,3839464⟩,
  ⟨3560245,3839380⟩,
  ⟨3560155,3839296⟩
]

theorem screenA101300Block05824_05856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05824 screenA101300Boundary05856 screenA101300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5824 screenA101300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05856_05888 : List CellEndpoint := [
  ⟨3560066,3839212⟩,
  ⟨3559976,3839129⟩,
  ⟨3559886,3839045⟩,
  ⟨3559796,3838961⟩,
  ⟨3559706,3838877⟩,
  ⟨3559616,3838793⟩,
  ⟨3559526,3838710⟩,
  ⟨3559436,3838626⟩,
  ⟨3559347,3838542⟩,
  ⟨3559257,3838458⟩,
  ⟨3559167,3838374⟩,
  ⟨3559077,3838291⟩,
  ⟨3558987,3838207⟩,
  ⟨3558898,3838123⟩,
  ⟨3558808,3838040⟩,
  ⟨3558718,3837956⟩,
  ⟨3558628,3837872⟩,
  ⟨3558539,3837789⟩,
  ⟨3558449,3837705⟩,
  ⟨3558359,3837621⟩,
  ⟨3558270,3837538⟩,
  ⟨3558180,3837454⟩,
  ⟨3558090,3837371⟩,
  ⟨3558001,3837287⟩,
  ⟨3557911,3837203⟩,
  ⟨3557821,3837120⟩,
  ⟨3557732,3837036⟩,
  ⟨3557642,3836953⟩,
  ⟨3557553,3836869⟩,
  ⟨3557463,3836786⟩,
  ⟨3557374,3836702⟩,
  ⟨3557284,3836619⟩
]

theorem screenA101300Block05856_05888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05856 screenA101300Boundary05888 screenA101300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5856 screenA101300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05888_05920 : List CellEndpoint := [
  ⟨3557195,3836535⟩,
  ⟨3557105,3836452⟩,
  ⟨3557016,3836368⟩,
  ⟨3556926,3836285⟩,
  ⟨3556837,3836202⟩,
  ⟨3556747,3836118⟩,
  ⟨3556658,3836035⟩,
  ⟨3556568,3835951⟩,
  ⟨3556479,3835868⟩,
  ⟨3556390,3835785⟩,
  ⟨3556300,3835701⟩,
  ⟨3556211,3835618⟩,
  ⟨3556121,3835535⟩,
  ⟨3556032,3835451⟩,
  ⟨3555943,3835368⟩,
  ⟨3555853,3835285⟩,
  ⟨3555764,3835202⟩,
  ⟨3555675,3835118⟩,
  ⟨3555585,3835035⟩,
  ⟨3555496,3834952⟩,
  ⟨3555407,3834869⟩,
  ⟨3555318,3834786⟩,
  ⟨3555228,3834702⟩,
  ⟨3555139,3834619⟩,
  ⟨3555050,3834536⟩,
  ⟨3554961,3834453⟩,
  ⟨3554872,3834370⟩,
  ⟨3554783,3834287⟩,
  ⟨3554693,3834203⟩,
  ⟨3554604,3834120⟩,
  ⟨3554515,3834037⟩,
  ⟨3554426,3833954⟩
]

theorem screenA101300Block05888_05920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05888 screenA101300Boundary05920 screenA101300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5888 screenA101300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05920_05952 : List CellEndpoint := [
  ⟨3554337,3833871⟩,
  ⟨3554248,3833788⟩,
  ⟨3554159,3833705⟩,
  ⟨3554070,3833622⟩,
  ⟨3553981,3833539⟩,
  ⟨3553892,3833456⟩,
  ⟨3553803,3833373⟩,
  ⟨3553714,3833290⟩,
  ⟨3553625,3833207⟩,
  ⟨3553536,3833124⟩,
  ⟨3553447,3833041⟩,
  ⟨3553358,3832958⟩,
  ⟨3553269,3832875⟩,
  ⟨3553180,3832792⟩,
  ⟨3553091,3832710⟩,
  ⟨3553002,3832627⟩,
  ⟨3552913,3832544⟩,
  ⟨3552824,3832461⟩,
  ⟨3552735,3832378⟩,
  ⟨3552646,3832295⟩,
  ⟨3552558,3832212⟩,
  ⟨3552469,3832130⟩,
  ⟨3552380,3832047⟩,
  ⟨3552291,3831964⟩,
  ⟨3552202,3831881⟩,
  ⟨3552114,3831799⟩,
  ⟨3552025,3831716⟩,
  ⟨3551936,3831633⟩,
  ⟨3551847,3831550⟩,
  ⟨3551759,3831468⟩,
  ⟨3551670,3831385⟩,
  ⟨3551581,3831302⟩
]

theorem screenA101300Block05920_05952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05920 screenA101300Boundary05952 screenA101300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5920 screenA101300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05952_05984 : List CellEndpoint := [
  ⟨3551492,3831220⟩,
  ⟨3551404,3831137⟩,
  ⟨3551315,3831054⟩,
  ⟨3551226,3830972⟩,
  ⟨3551138,3830889⟩,
  ⟨3551049,3830806⟩,
  ⟨3550961,3830724⟩,
  ⟨3550872,3830641⟩,
  ⟨3550783,3830559⟩,
  ⟨3550695,3830476⟩,
  ⟨3550606,3830394⟩,
  ⟨3550518,3830311⟩,
  ⟨3550429,3830229⟩,
  ⟨3550341,3830146⟩,
  ⟨3550252,3830064⟩,
  ⟨3550164,3829981⟩,
  ⟨3550075,3829899⟩,
  ⟨3549987,3829816⟩,
  ⟨3549898,3829734⟩,
  ⟨3549810,3829651⟩,
  ⟨3549721,3829569⟩,
  ⟨3549633,3829486⟩,
  ⟨3549544,3829404⟩,
  ⟨3549456,3829322⟩,
  ⟨3549368,3829239⟩,
  ⟨3549279,3829157⟩,
  ⟨3549191,3829075⟩,
  ⟨3549102,3828992⟩,
  ⟨3549014,3828910⟩,
  ⟨3548926,3828828⟩,
  ⟨3548837,3828745⟩,
  ⟨3548749,3828663⟩
]

theorem screenA101300Block05952_05984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05952 screenA101300Boundary05984 screenA101300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5952 screenA101300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05984_06016 : List CellEndpoint := [
  ⟨3548661,3828581⟩,
  ⟨3548573,3828498⟩,
  ⟨3548484,3828416⟩,
  ⟨3548396,3828334⟩,
  ⟨3548308,3828252⟩,
  ⟨3548220,3828169⟩,
  ⟨3548131,3828087⟩,
  ⟨3548043,3828005⟩,
  ⟨3547955,3827923⟩,
  ⟨3547867,3827841⟩,
  ⟨3547779,3827759⟩,
  ⟨3547690,3827676⟩,
  ⟨3547602,3827594⟩,
  ⟨3547514,3827512⟩,
  ⟨3547426,3827430⟩,
  ⟨3547338,3827348⟩,
  ⟨3547250,3827266⟩,
  ⟨3547162,3827184⟩,
  ⟨3547074,3827102⟩,
  ⟨3546986,3827020⟩,
  ⟨3546898,3826938⟩,
  ⟨3546810,3826856⟩,
  ⟨3546722,3826774⟩,
  ⟨3546634,3826692⟩,
  ⟨3546546,3826610⟩,
  ⟨3546458,3826528⟩,
  ⟨3546370,3826446⟩,
  ⟨3546282,3826364⟩,
  ⟨3546194,3826282⟩,
  ⟨3546106,3826200⟩,
  ⟨3546018,3826118⟩,
  ⟨3545930,3826036⟩
]

theorem screenA101300Block05984_06016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05984 screenA101300Boundary06016 screenA101300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5984 screenA101300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06016_06048 : List CellEndpoint := [
  ⟨3545842,3825954⟩,
  ⟨3545754,3825872⟩,
  ⟨3545666,3825790⟩,
  ⟨3545579,3825709⟩,
  ⟨3545491,3825627⟩,
  ⟨3545403,3825545⟩,
  ⟨3545315,3825463⟩,
  ⟨3545227,3825381⟩,
  ⟨3545140,3825300⟩,
  ⟨3545052,3825218⟩,
  ⟨3544964,3825136⟩,
  ⟨3544876,3825054⟩,
  ⟨3544788,3824972⟩,
  ⟨3544701,3824891⟩,
  ⟨3544613,3824809⟩,
  ⟨3544525,3824727⟩,
  ⟨3544438,3824646⟩,
  ⟨3544350,3824564⟩,
  ⟨3544262,3824482⟩,
  ⟨3544175,3824401⟩,
  ⟨3544087,3824319⟩,
  ⟨3543999,3824237⟩,
  ⟨3543912,3824156⟩,
  ⟨3543824,3824074⟩,
  ⟨3543737,3823992⟩,
  ⟨3543649,3823911⟩,
  ⟨3543561,3823829⟩,
  ⟨3543474,3823748⟩,
  ⟨3543386,3823666⟩,
  ⟨3543299,3823585⟩,
  ⟨3543211,3823503⟩,
  ⟨3543124,3823422⟩
]

theorem screenA101300Block06016_06048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06016 screenA101300Boundary06048 screenA101300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6016 screenA101300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06048_06080 : List CellEndpoint := [
  ⟨3543036,3823340⟩,
  ⟨3542949,3823259⟩,
  ⟨3542861,3823177⟩,
  ⟨3542774,3823096⟩,
  ⟨3542687,3823014⟩,
  ⟨3542599,3822933⟩,
  ⟨3542512,3822851⟩,
  ⟨3542424,3822770⟩,
  ⟨3542337,3822688⟩,
  ⟨3542249,3822607⟩,
  ⟨3542162,3822526⟩,
  ⟨3542075,3822444⟩,
  ⟨3541987,3822363⟩,
  ⟨3541900,3822282⟩,
  ⟨3541813,3822200⟩,
  ⟨3541725,3822119⟩,
  ⟨3541638,3822038⟩,
  ⟨3541551,3821956⟩,
  ⟨3541464,3821875⟩,
  ⟨3541376,3821794⟩,
  ⟨3541289,3821712⟩,
  ⟨3541202,3821631⟩,
  ⟨3541115,3821550⟩,
  ⟨3541027,3821469⟩,
  ⟨3540940,3821387⟩,
  ⟨3540853,3821306⟩,
  ⟨3540766,3821225⟩,
  ⟨3540679,3821144⟩,
  ⟨3540591,3821063⟩,
  ⟨3540504,3820982⟩,
  ⟨3540417,3820900⟩,
  ⟨3540330,3820819⟩
]

theorem screenA101300Block06048_06080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06048 screenA101300Boundary06080 screenA101300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6048 screenA101300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06080_06112 : List CellEndpoint := [
  ⟨3540243,3820738⟩,
  ⟨3540156,3820657⟩,
  ⟨3540069,3820576⟩,
  ⟨3539982,3820495⟩,
  ⟨3539895,3820414⟩,
  ⟨3539808,3820333⟩,
  ⟨3539721,3820252⟩,
  ⟨3539633,3820171⟩,
  ⟨3539546,3820090⟩,
  ⟨3539459,3820008⟩,
  ⟨3539372,3819927⟩,
  ⟨3539286,3819846⟩,
  ⟨3539199,3819765⟩,
  ⟨3539112,3819685⟩,
  ⟨3539025,3819604⟩,
  ⟨3538938,3819523⟩,
  ⟨3538851,3819442⟩,
  ⟨3538764,3819361⟩,
  ⟨3538677,3819280⟩,
  ⟨3538590,3819199⟩,
  ⟨3538503,3819118⟩,
  ⟨3538416,3819037⟩,
  ⟨3538330,3818956⟩,
  ⟨3538243,3818875⟩,
  ⟨3538156,3818795⟩,
  ⟨3538069,3818714⟩,
  ⟨3537982,3818633⟩,
  ⟨3537896,3818552⟩,
  ⟨3537809,3818471⟩,
  ⟨3537722,3818391⟩,
  ⟨3537635,3818310⟩,
  ⟨3537549,3818229⟩
]

theorem screenA101300Block06080_06112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06080 screenA101300Boundary06112 screenA101300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6080 screenA101300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06112_06144 : List CellEndpoint := [
  ⟨3537462,3818148⟩,
  ⟨3537375,3818068⟩,
  ⟨3537289,3817987⟩,
  ⟨3537202,3817906⟩,
  ⟨3537115,3817825⟩,
  ⟨3537029,3817745⟩,
  ⟨3536942,3817664⟩,
  ⟨3536855,3817583⟩,
  ⟨3536769,3817503⟩,
  ⟨3536682,3817422⟩,
  ⟨3536596,3817341⟩,
  ⟨3536509,3817261⟩,
  ⟨3536422,3817180⟩,
  ⟨3536336,3817100⟩,
  ⟨3536249,3817019⟩,
  ⟨3536163,3816938⟩,
  ⟨3536076,3816858⟩,
  ⟨3535990,3816777⟩,
  ⟨3535903,3816697⟩,
  ⟨3535817,3816616⟩,
  ⟨3535730,3816536⟩,
  ⟨3535644,3816455⟩,
  ⟨3535557,3816375⟩,
  ⟨3535471,3816294⟩,
  ⟨3535385,3816214⟩,
  ⟨3535298,3816133⟩,
  ⟨3535212,3816053⟩,
  ⟨3535125,3815972⟩,
  ⟨3535039,3815892⟩,
  ⟨3534953,3815812⟩,
  ⟨3534866,3815731⟩,
  ⟨3534780,3815651⟩
]

theorem screenA101300Block06112_06144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06112 screenA101300Boundary06144 screenA101300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6112 screenA101300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05632_05696 : List CellEndpoint := screenA101300Rows05632_05664++screenA101300Rows05664_05696
theorem screenA101300Block05632_05696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05632 screenA101300Boundary05696 screenA101300Rows05632_05696 :=
  screenA101300Block05632_05664.append screenA101300Block05664_05696

def screenA101300Rows05696_05760 : List CellEndpoint := screenA101300Rows05696_05728++screenA101300Rows05728_05760
theorem screenA101300Block05696_05760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05696 screenA101300Boundary05760 screenA101300Rows05696_05760 :=
  screenA101300Block05696_05728.append screenA101300Block05728_05760

def screenA101300Rows05632_05760 : List CellEndpoint := screenA101300Rows05632_05696++screenA101300Rows05696_05760
theorem screenA101300Block05632_05760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05632 screenA101300Boundary05760 screenA101300Rows05632_05760 :=
  screenA101300Block05632_05696.append screenA101300Block05696_05760

def screenA101300Rows05760_05824 : List CellEndpoint := screenA101300Rows05760_05792++screenA101300Rows05792_05824
theorem screenA101300Block05760_05824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05760 screenA101300Boundary05824 screenA101300Rows05760_05824 :=
  screenA101300Block05760_05792.append screenA101300Block05792_05824

def screenA101300Rows05824_05888 : List CellEndpoint := screenA101300Rows05824_05856++screenA101300Rows05856_05888
theorem screenA101300Block05824_05888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05824 screenA101300Boundary05888 screenA101300Rows05824_05888 :=
  screenA101300Block05824_05856.append screenA101300Block05856_05888

def screenA101300Rows05760_05888 : List CellEndpoint := screenA101300Rows05760_05824++screenA101300Rows05824_05888
theorem screenA101300Block05760_05888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05760 screenA101300Boundary05888 screenA101300Rows05760_05888 :=
  screenA101300Block05760_05824.append screenA101300Block05824_05888

def screenA101300Rows05632_05888 : List CellEndpoint := screenA101300Rows05632_05760++screenA101300Rows05760_05888
theorem screenA101300Block05632_05888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05632 screenA101300Boundary05888 screenA101300Rows05632_05888 :=
  screenA101300Block05632_05760.append screenA101300Block05760_05888

def screenA101300Rows05888_05952 : List CellEndpoint := screenA101300Rows05888_05920++screenA101300Rows05920_05952
theorem screenA101300Block05888_05952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05888 screenA101300Boundary05952 screenA101300Rows05888_05952 :=
  screenA101300Block05888_05920.append screenA101300Block05920_05952

def screenA101300Rows05952_06016 : List CellEndpoint := screenA101300Rows05952_05984++screenA101300Rows05984_06016
theorem screenA101300Block05952_06016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05952 screenA101300Boundary06016 screenA101300Rows05952_06016 :=
  screenA101300Block05952_05984.append screenA101300Block05984_06016

def screenA101300Rows05888_06016 : List CellEndpoint := screenA101300Rows05888_05952++screenA101300Rows05952_06016
theorem screenA101300Block05888_06016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05888 screenA101300Boundary06016 screenA101300Rows05888_06016 :=
  screenA101300Block05888_05952.append screenA101300Block05952_06016

def screenA101300Rows06016_06080 : List CellEndpoint := screenA101300Rows06016_06048++screenA101300Rows06048_06080
theorem screenA101300Block06016_06080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06016 screenA101300Boundary06080 screenA101300Rows06016_06080 :=
  screenA101300Block06016_06048.append screenA101300Block06048_06080

def screenA101300Rows06080_06144 : List CellEndpoint := screenA101300Rows06080_06112++screenA101300Rows06112_06144
theorem screenA101300Block06080_06144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06080 screenA101300Boundary06144 screenA101300Rows06080_06144 :=
  screenA101300Block06080_06112.append screenA101300Block06112_06144

def screenA101300Rows06016_06144 : List CellEndpoint := screenA101300Rows06016_06080++screenA101300Rows06080_06144
theorem screenA101300Block06016_06144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06016 screenA101300Boundary06144 screenA101300Rows06016_06144 :=
  screenA101300Block06016_06080.append screenA101300Block06080_06144

def screenA101300Rows05888_06144 : List CellEndpoint := screenA101300Rows05888_06016++screenA101300Rows06016_06144
theorem screenA101300Block05888_06144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05888 screenA101300Boundary06144 screenA101300Rows05888_06144 :=
  screenA101300Block05888_06016.append screenA101300Block06016_06144

def screenA101300Rows05632_06144 : List CellEndpoint := screenA101300Rows05632_05888++screenA101300Rows05888_06144
theorem screenA101300Block05632_06144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05632 screenA101300Boundary06144 screenA101300Rows05632_06144 :=
  screenA101300Block05632_05888.append screenA101300Block05888_06144

end V8.RealModel.ScreenGrid
