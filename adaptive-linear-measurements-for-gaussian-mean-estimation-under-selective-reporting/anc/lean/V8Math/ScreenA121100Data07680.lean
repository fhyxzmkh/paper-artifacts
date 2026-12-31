import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows07680_07712 : List CellEndpoint := [
  ⟨3466520,3752660⟩,
  ⟨3466450,3752594⟩,
  ⟨3466379,3752529⟩,
  ⟨3466308,3752464⟩,
  ⟨3466238,3752399⟩,
  ⟨3466167,3752333⟩,
  ⟨3466096,3752268⟩,
  ⟨3466026,3752203⟩,
  ⟨3465955,3752138⟩,
  ⟨3465884,3752073⟩,
  ⟨3465814,3752007⟩,
  ⟨3465743,3751942⟩,
  ⟨3465672,3751877⟩,
  ⟨3465602,3751812⟩,
  ⟨3465531,3751747⟩,
  ⟨3465460,3751682⟩,
  ⟨3465390,3751616⟩,
  ⟨3465319,3751551⟩,
  ⟨3465249,3751486⟩,
  ⟨3465178,3751421⟩,
  ⟨3465107,3751356⟩,
  ⟨3465037,3751291⟩,
  ⟨3464966,3751226⟩,
  ⟨3464896,3751161⟩,
  ⟨3464825,3751096⟩,
  ⟨3464755,3751030⟩,
  ⟨3464684,3750965⟩,
  ⟨3464614,3750900⟩,
  ⟨3464543,3750835⟩,
  ⟨3464473,3750770⟩,
  ⟨3464402,3750705⟩,
  ⟨3464332,3750640⟩
]

theorem screenA121100Block07680_07712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07680 screenA121100Boundary07712 screenA121100Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7680 screenA121100Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07712_07744 : List CellEndpoint := [
  ⟨3464261,3750575⟩,
  ⟨3464191,3750510⟩,
  ⟨3464120,3750445⟩,
  ⟨3464050,3750380⟩,
  ⟨3463979,3750315⟩,
  ⟨3463909,3750250⟩,
  ⟨3463838,3750185⟩,
  ⟨3463768,3750120⟩,
  ⟨3463698,3750055⟩,
  ⟨3463627,3749990⟩,
  ⟨3463557,3749925⟩,
  ⟨3463486,3749860⟩,
  ⟨3463416,3749795⟩,
  ⟨3463345,3749730⟩,
  ⟨3463275,3749666⟩,
  ⟨3463205,3749601⟩,
  ⟨3463134,3749536⟩,
  ⟨3463064,3749471⟩,
  ⟨3462994,3749406⟩,
  ⟨3462923,3749341⟩,
  ⟨3462853,3749276⟩,
  ⟨3462783,3749211⟩,
  ⟨3462712,3749146⟩,
  ⟨3462642,3749082⟩,
  ⟨3462572,3749017⟩,
  ⟨3462501,3748952⟩,
  ⟨3462431,3748887⟩,
  ⟨3462361,3748822⟩,
  ⟨3462290,3748757⟩,
  ⟨3462220,3748693⟩,
  ⟨3462150,3748628⟩,
  ⟨3462080,3748563⟩
]

theorem screenA121100Block07712_07744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07712 screenA121100Boundary07744 screenA121100Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7712 screenA121100Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07744_07776 : List CellEndpoint := [
  ⟨3462009,3748498⟩,
  ⟨3461939,3748433⟩,
  ⟨3461869,3748369⟩,
  ⟨3461799,3748304⟩,
  ⟨3461728,3748239⟩,
  ⟨3461658,3748174⟩,
  ⟨3461588,3748110⟩,
  ⟨3461518,3748045⟩,
  ⟨3461448,3747980⟩,
  ⟨3461378,3747915⟩,
  ⟨3461307,3747851⟩,
  ⟨3461237,3747786⟩,
  ⟨3461167,3747721⟩,
  ⟨3461097,3747657⟩,
  ⟨3461027,3747592⟩,
  ⟨3460957,3747527⟩,
  ⟨3460886,3747463⟩,
  ⟨3460816,3747398⟩,
  ⟨3460746,3747333⟩,
  ⟨3460676,3747269⟩,
  ⟨3460606,3747204⟩,
  ⟨3460536,3747139⟩,
  ⟨3460466,3747075⟩,
  ⟨3460396,3747010⟩,
  ⟨3460326,3746945⟩,
  ⟨3460256,3746881⟩,
  ⟨3460185,3746816⟩,
  ⟨3460115,3746752⟩,
  ⟨3460045,3746687⟩,
  ⟨3459975,3746622⟩,
  ⟨3459905,3746558⟩,
  ⟨3459835,3746493⟩
]

theorem screenA121100Block07744_07776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07744 screenA121100Boundary07776 screenA121100Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7744 screenA121100Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07776_07808 : List CellEndpoint := [
  ⟨3459765,3746429⟩,
  ⟨3459695,3746364⟩,
  ⟨3459625,3746300⟩,
  ⟨3459555,3746235⟩,
  ⟨3459485,3746171⟩,
  ⟨3459415,3746106⟩,
  ⟨3459345,3746042⟩,
  ⟨3459275,3745977⟩,
  ⟨3459205,3745913⟩,
  ⟨3459136,3745848⟩,
  ⟨3459066,3745784⟩,
  ⟨3458996,3745719⟩,
  ⟨3458926,3745655⟩,
  ⟨3458856,3745590⟩,
  ⟨3458786,3745526⟩,
  ⟨3458716,3745461⟩,
  ⟨3458646,3745397⟩,
  ⟨3458576,3745332⟩,
  ⟨3458506,3745268⟩,
  ⟨3458436,3745204⟩,
  ⟨3458367,3745139⟩,
  ⟨3458297,3745075⟩,
  ⟨3458227,3745010⟩,
  ⟨3458157,3744946⟩,
  ⟨3458087,3744882⟩,
  ⟨3458017,3744817⟩,
  ⟨3457948,3744753⟩,
  ⟨3457878,3744689⟩,
  ⟨3457808,3744624⟩,
  ⟨3457738,3744560⟩,
  ⟨3457668,3744496⟩,
  ⟨3457599,3744431⟩
]

theorem screenA121100Block07776_07808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07776 screenA121100Boundary07808 screenA121100Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7776 screenA121100Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07808_07840 : List CellEndpoint := [
  ⟨3457529,3744367⟩,
  ⟨3457459,3744303⟩,
  ⟨3457389,3744238⟩,
  ⟨3457319,3744174⟩,
  ⟨3457250,3744110⟩,
  ⟨3457180,3744045⟩,
  ⟨3457110,3743981⟩,
  ⟨3457040,3743917⟩,
  ⟨3456971,3743853⟩,
  ⟨3456901,3743788⟩,
  ⟨3456831,3743724⟩,
  ⟨3456762,3743660⟩,
  ⟨3456692,3743596⟩,
  ⟨3456622,3743531⟩,
  ⟨3456553,3743467⟩,
  ⟨3456483,3743403⟩,
  ⟨3456413,3743339⟩,
  ⟨3456344,3743275⟩,
  ⟨3456274,3743210⟩,
  ⟨3456204,3743146⟩,
  ⟨3456135,3743082⟩,
  ⟨3456065,3743018⟩,
  ⟨3455995,3742954⟩,
  ⟨3455926,3742889⟩,
  ⟨3455856,3742825⟩,
  ⟨3455787,3742761⟩,
  ⟨3455717,3742697⟩,
  ⟨3455647,3742633⟩,
  ⟨3455578,3742569⟩,
  ⟨3455508,3742505⟩,
  ⟨3455439,3742441⟩,
  ⟨3455369,3742377⟩
]

theorem screenA121100Block07808_07840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07808 screenA121100Boundary07840 screenA121100Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7808 screenA121100Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07840_07872 : List CellEndpoint := [
  ⟨3455300,3742312⟩,
  ⟨3455230,3742248⟩,
  ⟨3455161,3742184⟩,
  ⟨3455091,3742120⟩,
  ⟨3455022,3742056⟩,
  ⟨3454952,3741992⟩,
  ⟨3454882,3741928⟩,
  ⟨3454813,3741864⟩,
  ⟨3454744,3741800⟩,
  ⟨3454674,3741736⟩,
  ⟨3454605,3741672⟩,
  ⟨3454535,3741608⟩,
  ⟨3454466,3741544⟩,
  ⟨3454396,3741480⟩,
  ⟨3454327,3741416⟩,
  ⟨3454257,3741352⟩,
  ⟨3454188,3741288⟩,
  ⟨3454118,3741224⟩,
  ⟨3454049,3741160⟩,
  ⟨3453980,3741096⟩,
  ⟨3453910,3741032⟩,
  ⟨3453841,3740968⟩,
  ⟨3453771,3740904⟩,
  ⟨3453702,3740840⟩,
  ⟨3453633,3740776⟩,
  ⟨3453563,3740712⟩,
  ⟨3453494,3740649⟩,
  ⟨3453425,3740585⟩,
  ⟨3453355,3740521⟩,
  ⟨3453286,3740457⟩,
  ⟨3453217,3740393⟩,
  ⟨3453147,3740329⟩
]

theorem screenA121100Block07840_07872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07840 screenA121100Boundary07872 screenA121100Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7840 screenA121100Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07872_07904 : List CellEndpoint := [
  ⟨3453078,3740265⟩,
  ⟨3453009,3740201⟩,
  ⟨3452939,3740138⟩,
  ⟨3452870,3740074⟩,
  ⟨3452801,3740010⟩,
  ⟨3452731,3739946⟩,
  ⟨3452662,3739882⟩,
  ⟨3452593,3739818⟩,
  ⟨3452524,3739755⟩,
  ⟨3452454,3739691⟩,
  ⟨3452385,3739627⟩,
  ⟨3452316,3739563⟩,
  ⟨3452247,3739500⟩,
  ⟨3452178,3739436⟩,
  ⟨3452108,3739372⟩,
  ⟨3452039,3739308⟩,
  ⟨3451970,3739244⟩,
  ⟨3451901,3739181⟩,
  ⟨3451832,3739117⟩,
  ⟨3451762,3739053⟩,
  ⟨3451693,3738990⟩,
  ⟨3451624,3738926⟩,
  ⟨3451555,3738862⟩,
  ⟨3451486,3738798⟩,
  ⟨3451417,3738735⟩,
  ⟨3451347,3738671⟩,
  ⟨3451278,3738607⟩,
  ⟨3451209,3738544⟩,
  ⟨3451140,3738480⟩,
  ⟨3451071,3738416⟩,
  ⟨3451002,3738353⟩,
  ⟨3450933,3738289⟩
]

theorem screenA121100Block07872_07904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07872 screenA121100Boundary07904 screenA121100Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7872 screenA121100Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07904_07936 : List CellEndpoint := [
  ⟨3450864,3738226⟩,
  ⟨3450795,3738162⟩,
  ⟨3450725,3738098⟩,
  ⟨3450656,3738035⟩,
  ⟨3450587,3737971⟩,
  ⟨3450518,3737907⟩,
  ⟨3450449,3737844⟩,
  ⟨3450380,3737780⟩,
  ⟨3450311,3737717⟩,
  ⟨3450242,3737653⟩,
  ⟨3450173,3737590⟩,
  ⟨3450104,3737526⟩,
  ⟨3450035,3737462⟩,
  ⟨3449966,3737399⟩,
  ⟨3449897,3737335⟩,
  ⟨3449828,3737272⟩,
  ⟨3449759,3737208⟩,
  ⟨3449690,3737145⟩,
  ⟨3449621,3737081⟩,
  ⟨3449552,3737018⟩,
  ⟨3449483,3736954⟩,
  ⟨3449414,3736891⟩,
  ⟨3449346,3736827⟩,
  ⟨3449277,3736764⟩,
  ⟨3449208,3736700⟩,
  ⟨3449139,3736637⟩,
  ⟨3449070,3736574⟩,
  ⟨3449001,3736510⟩,
  ⟨3448932,3736447⟩,
  ⟨3448863,3736383⟩,
  ⟨3448794,3736320⟩,
  ⟨3448725,3736256⟩
]

theorem screenA121100Block07904_07936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07904 screenA121100Boundary07936 screenA121100Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7904 screenA121100Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07936_07968 : List CellEndpoint := [
  ⟨3448657,3736193⟩,
  ⟨3448588,3736130⟩,
  ⟨3448519,3736066⟩,
  ⟨3448450,3736003⟩,
  ⟨3448381,3735939⟩,
  ⟨3448312,3735876⟩,
  ⟨3448244,3735813⟩,
  ⟨3448175,3735749⟩,
  ⟨3448106,3735686⟩,
  ⟨3448037,3735623⟩,
  ⟨3447968,3735559⟩,
  ⟨3447900,3735496⟩,
  ⟨3447831,3735433⟩,
  ⟨3447762,3735369⟩,
  ⟨3447693,3735306⟩,
  ⟨3447624,3735243⟩,
  ⟨3447556,3735179⟩,
  ⟨3447487,3735116⟩,
  ⟨3447418,3735053⟩,
  ⟨3447350,3734990⟩,
  ⟨3447281,3734926⟩,
  ⟨3447212,3734863⟩,
  ⟨3447143,3734800⟩,
  ⟨3447075,3734737⟩,
  ⟨3447006,3734673⟩,
  ⟨3446937,3734610⟩,
  ⟨3446869,3734547⟩,
  ⟨3446800,3734484⟩,
  ⟨3446731,3734420⟩,
  ⟨3446663,3734357⟩,
  ⟨3446594,3734294⟩,
  ⟨3446525,3734231⟩
]

theorem screenA121100Block07936_07968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07936 screenA121100Boundary07968 screenA121100Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7936 screenA121100Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07968_08000 : List CellEndpoint := [
  ⟨3446457,3734168⟩,
  ⟨3446388,3734104⟩,
  ⟨3446319,3734041⟩,
  ⟨3446251,3733978⟩,
  ⟨3446182,3733915⟩,
  ⟨3446114,3733852⟩,
  ⟨3446045,3733789⟩,
  ⟨3445976,3733726⟩,
  ⟨3445908,3733662⟩,
  ⟨3445839,3733599⟩,
  ⟨3445771,3733536⟩,
  ⟨3445702,3733473⟩,
  ⟨3445634,3733410⟩,
  ⟨3445565,3733347⟩,
  ⟨3445497,3733284⟩,
  ⟨3445428,3733221⟩,
  ⟨3445360,3733158⟩,
  ⟨3445291,3733095⟩,
  ⟨3445223,3733032⟩,
  ⟨3445154,3732968⟩,
  ⟨3445086,3732905⟩,
  ⟨3445017,3732842⟩,
  ⟨3444949,3732779⟩,
  ⟨3444880,3732716⟩,
  ⟨3444812,3732653⟩,
  ⟨3444743,3732590⟩,
  ⟨3444675,3732527⟩,
  ⟨3444606,3732464⟩,
  ⟨3444538,3732401⟩,
  ⟨3444469,3732338⟩,
  ⟨3444401,3732275⟩,
  ⟨3444333,3732212⟩
]

theorem screenA121100Block07968_08000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07968 screenA121100Boundary08000 screenA121100Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7968 screenA121100Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08000_08032 : List CellEndpoint := [
  ⟨3444264,3732149⟩,
  ⟨3444196,3732086⟩,
  ⟨3444127,3732024⟩,
  ⟨3444059,3731961⟩,
  ⟨3443991,3731898⟩,
  ⟨3443922,3731835⟩,
  ⟨3443854,3731772⟩,
  ⟨3443785,3731709⟩,
  ⟨3443717,3731646⟩,
  ⟨3443649,3731583⟩,
  ⟨3443580,3731520⟩,
  ⟨3443512,3731457⟩,
  ⟨3443444,3731394⟩,
  ⟨3443375,3731332⟩,
  ⟨3443307,3731269⟩,
  ⟨3443239,3731206⟩,
  ⟨3443170,3731143⟩,
  ⟨3443102,3731080⟩,
  ⟨3443034,3731017⟩,
  ⟨3442966,3730954⟩,
  ⟨3442897,3730892⟩,
  ⟨3442829,3730829⟩,
  ⟨3442761,3730766⟩,
  ⟨3442693,3730703⟩,
  ⟨3442624,3730640⟩,
  ⟨3442556,3730578⟩,
  ⟨3442488,3730515⟩,
  ⟨3442420,3730452⟩,
  ⟨3442351,3730389⟩,
  ⟨3442283,3730327⟩,
  ⟨3442215,3730264⟩,
  ⟨3442147,3730201⟩
]

theorem screenA121100Block08000_08032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08000 screenA121100Boundary08032 screenA121100Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8000 screenA121100Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08032_08064 : List CellEndpoint := [
  ⟨3442079,3730138⟩,
  ⟨3442010,3730076⟩,
  ⟨3441942,3730013⟩,
  ⟨3441874,3729950⟩,
  ⟨3441806,3729887⟩,
  ⟨3441738,3729825⟩,
  ⟨3441670,3729762⟩,
  ⟨3441601,3729699⟩,
  ⟨3441533,3729637⟩,
  ⟨3441465,3729574⟩,
  ⟨3441397,3729511⟩,
  ⟨3441329,3729449⟩,
  ⟨3441261,3729386⟩,
  ⟨3441193,3729323⟩,
  ⟨3441125,3729261⟩,
  ⟨3441057,3729198⟩,
  ⟨3440989,3729135⟩,
  ⟨3440920,3729073⟩,
  ⟨3440852,3729010⟩,
  ⟨3440784,3728948⟩,
  ⟨3440716,3728885⟩,
  ⟨3440648,3728822⟩,
  ⟨3440580,3728760⟩,
  ⟨3440512,3728697⟩,
  ⟨3440444,3728635⟩,
  ⟨3440376,3728572⟩,
  ⟨3440308,3728509⟩,
  ⟨3440240,3728447⟩,
  ⟨3440172,3728384⟩,
  ⟨3440104,3728322⟩,
  ⟨3440036,3728259⟩,
  ⟨3439968,3728197⟩
]

theorem screenA121100Block08032_08064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08032 screenA121100Boundary08064 screenA121100Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8032 screenA121100Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08064_08096 : List CellEndpoint := [
  ⟨3439900,3728134⟩,
  ⟨3439832,3728072⟩,
  ⟨3439764,3728009⟩,
  ⟨3439696,3727947⟩,
  ⟨3439628,3727884⟩,
  ⟨3439560,3727822⟩,
  ⟨3439492,3727759⟩,
  ⟨3439425,3727697⟩,
  ⟨3439357,3727634⟩,
  ⟨3439289,3727572⟩,
  ⟨3439221,3727509⟩,
  ⟨3439153,3727447⟩,
  ⟨3439085,3727385⟩,
  ⟨3439017,3727322⟩,
  ⟨3438949,3727260⟩,
  ⟨3438881,3727197⟩,
  ⟨3438814,3727135⟩,
  ⟨3438746,3727072⟩,
  ⟨3438678,3727010⟩,
  ⟨3438610,3726948⟩,
  ⟨3438542,3726885⟩,
  ⟨3438474,3726823⟩,
  ⟨3438407,3726761⟩,
  ⟨3438339,3726698⟩,
  ⟨3438271,3726636⟩,
  ⟨3438203,3726573⟩,
  ⟨3438135,3726511⟩,
  ⟨3438068,3726449⟩,
  ⟨3438000,3726386⟩,
  ⟨3437932,3726324⟩,
  ⟨3437864,3726262⟩,
  ⟨3437796,3726199⟩
]

theorem screenA121100Block08064_08096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08064 screenA121100Boundary08096 screenA121100Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8064 screenA121100Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08096_08128 : List CellEndpoint := [
  ⟨3437729,3726137⟩,
  ⟨3437661,3726075⟩,
  ⟨3437593,3726013⟩,
  ⟨3437525,3725950⟩,
  ⟨3437458,3725888⟩,
  ⟨3437390,3725826⟩,
  ⟨3437322,3725763⟩,
  ⟨3437255,3725701⟩,
  ⟨3437187,3725639⟩,
  ⟨3437119,3725577⟩,
  ⟨3437051,3725515⟩,
  ⟨3436984,3725452⟩,
  ⟨3436916,3725390⟩,
  ⟨3436848,3725328⟩,
  ⟨3436781,3725266⟩,
  ⟨3436713,3725203⟩,
  ⟨3436646,3725141⟩,
  ⟨3436578,3725079⟩,
  ⟨3436510,3725017⟩,
  ⟨3436443,3724955⟩,
  ⟨3436375,3724893⟩,
  ⟨3436307,3724830⟩,
  ⟨3436240,3724768⟩,
  ⟨3436172,3724706⟩,
  ⟨3436105,3724644⟩,
  ⟨3436037,3724582⟩,
  ⟨3435969,3724520⟩,
  ⟨3435902,3724458⟩,
  ⟨3435834,3724395⟩,
  ⟨3435767,3724333⟩,
  ⟨3435699,3724271⟩,
  ⟨3435632,3724209⟩
]

theorem screenA121100Block08096_08128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08096 screenA121100Boundary08128 screenA121100Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8096 screenA121100Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08128_08160 : List CellEndpoint := [
  ⟨3435564,3724147⟩,
  ⟨3435497,3724085⟩,
  ⟨3435429,3724023⟩,
  ⟨3435362,3723961⟩,
  ⟨3435294,3723899⟩,
  ⟨3435227,3723837⟩,
  ⟨3435159,3723775⟩,
  ⟨3435092,3723713⟩,
  ⟨3435024,3723651⟩,
  ⟨3434957,3723589⟩,
  ⟨3434889,3723527⟩,
  ⟨3434822,3723464⟩,
  ⟨3434754,3723402⟩,
  ⟨3434687,3723340⟩,
  ⟨3434619,3723278⟩,
  ⟨3434552,3723216⟩,
  ⟨3434484,3723155⟩,
  ⟨3434417,3723093⟩,
  ⟨3434350,3723031⟩,
  ⟨3434282,3722969⟩,
  ⟨3434215,3722907⟩,
  ⟨3434147,3722845⟩,
  ⟨3434080,3722783⟩,
  ⟨3434013,3722721⟩,
  ⟨3433945,3722659⟩,
  ⟨3433878,3722597⟩,
  ⟨3433811,3722535⟩,
  ⟨3433743,3722473⟩,
  ⟨3433676,3722411⟩,
  ⟨3433609,3722349⟩,
  ⟨3433541,3722287⟩,
  ⟨3433474,3722226⟩
]

theorem screenA121100Block08128_08160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08128 screenA121100Boundary08160 screenA121100Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8128 screenA121100Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08160_08192 : List CellEndpoint := [
  ⟨3433407,3722164⟩,
  ⟨3433339,3722102⟩,
  ⟨3433272,3722040⟩,
  ⟨3433205,3721978⟩,
  ⟨3433137,3721916⟩,
  ⟨3433070,3721854⟩,
  ⟨3433003,3721793⟩,
  ⟨3432936,3721731⟩,
  ⟨3432868,3721669⟩,
  ⟨3432801,3721607⟩,
  ⟨3432734,3721545⟩,
  ⟨3432667,3721484⟩,
  ⟨3432599,3721422⟩,
  ⟨3432532,3721360⟩,
  ⟨3432465,3721298⟩,
  ⟨3432398,3721236⟩,
  ⟨3432330,3721175⟩,
  ⟨3432263,3721113⟩,
  ⟨3432196,3721051⟩,
  ⟨3432129,3720989⟩,
  ⟨3432062,3720928⟩,
  ⟨3431994,3720866⟩,
  ⟨3431927,3720804⟩,
  ⟨3431860,3720742⟩,
  ⟨3431793,3720681⟩,
  ⟨3431726,3720619⟩,
  ⟨3431659,3720557⟩,
  ⟨3431591,3720496⟩,
  ⟨3431524,3720434⟩,
  ⟨3431457,3720372⟩,
  ⟨3431390,3720311⟩,
  ⟨3431323,3720249⟩
]

theorem screenA121100Block08160_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08160 screenA121100Boundary08192 screenA121100Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8160 screenA121100Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07680_07744 : List CellEndpoint := screenA121100Rows07680_07712++screenA121100Rows07712_07744
theorem screenA121100Block07680_07744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07680 screenA121100Boundary07744 screenA121100Rows07680_07744 :=
  screenA121100Block07680_07712.append screenA121100Block07712_07744

def screenA121100Rows07744_07808 : List CellEndpoint := screenA121100Rows07744_07776++screenA121100Rows07776_07808
theorem screenA121100Block07744_07808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07744 screenA121100Boundary07808 screenA121100Rows07744_07808 :=
  screenA121100Block07744_07776.append screenA121100Block07776_07808

def screenA121100Rows07680_07808 : List CellEndpoint := screenA121100Rows07680_07744++screenA121100Rows07744_07808
theorem screenA121100Block07680_07808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07680 screenA121100Boundary07808 screenA121100Rows07680_07808 :=
  screenA121100Block07680_07744.append screenA121100Block07744_07808

def screenA121100Rows07808_07872 : List CellEndpoint := screenA121100Rows07808_07840++screenA121100Rows07840_07872
theorem screenA121100Block07808_07872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07808 screenA121100Boundary07872 screenA121100Rows07808_07872 :=
  screenA121100Block07808_07840.append screenA121100Block07840_07872

def screenA121100Rows07872_07936 : List CellEndpoint := screenA121100Rows07872_07904++screenA121100Rows07904_07936
theorem screenA121100Block07872_07936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07872 screenA121100Boundary07936 screenA121100Rows07872_07936 :=
  screenA121100Block07872_07904.append screenA121100Block07904_07936

def screenA121100Rows07808_07936 : List CellEndpoint := screenA121100Rows07808_07872++screenA121100Rows07872_07936
theorem screenA121100Block07808_07936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07808 screenA121100Boundary07936 screenA121100Rows07808_07936 :=
  screenA121100Block07808_07872.append screenA121100Block07872_07936

def screenA121100Rows07680_07936 : List CellEndpoint := screenA121100Rows07680_07808++screenA121100Rows07808_07936
theorem screenA121100Block07680_07936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07680 screenA121100Boundary07936 screenA121100Rows07680_07936 :=
  screenA121100Block07680_07808.append screenA121100Block07808_07936

def screenA121100Rows07936_08000 : List CellEndpoint := screenA121100Rows07936_07968++screenA121100Rows07968_08000
theorem screenA121100Block07936_08000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07936 screenA121100Boundary08000 screenA121100Rows07936_08000 :=
  screenA121100Block07936_07968.append screenA121100Block07968_08000

def screenA121100Rows08000_08064 : List CellEndpoint := screenA121100Rows08000_08032++screenA121100Rows08032_08064
theorem screenA121100Block08000_08064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08000 screenA121100Boundary08064 screenA121100Rows08000_08064 :=
  screenA121100Block08000_08032.append screenA121100Block08032_08064

def screenA121100Rows07936_08064 : List CellEndpoint := screenA121100Rows07936_08000++screenA121100Rows08000_08064
theorem screenA121100Block07936_08064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07936 screenA121100Boundary08064 screenA121100Rows07936_08064 :=
  screenA121100Block07936_08000.append screenA121100Block08000_08064

def screenA121100Rows08064_08128 : List CellEndpoint := screenA121100Rows08064_08096++screenA121100Rows08096_08128
theorem screenA121100Block08064_08128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08064 screenA121100Boundary08128 screenA121100Rows08064_08128 :=
  screenA121100Block08064_08096.append screenA121100Block08096_08128

def screenA121100Rows08128_08192 : List CellEndpoint := screenA121100Rows08128_08160++screenA121100Rows08160_08192
theorem screenA121100Block08128_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08128 screenA121100Boundary08192 screenA121100Rows08128_08192 :=
  screenA121100Block08128_08160.append screenA121100Block08160_08192

def screenA121100Rows08064_08192 : List CellEndpoint := screenA121100Rows08064_08128++screenA121100Rows08128_08192
theorem screenA121100Block08064_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08064 screenA121100Boundary08192 screenA121100Rows08064_08192 :=
  screenA121100Block08064_08128.append screenA121100Block08128_08192

def screenA121100Rows07936_08192 : List CellEndpoint := screenA121100Rows07936_08064++screenA121100Rows08064_08192
theorem screenA121100Block07936_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07936 screenA121100Boundary08192 screenA121100Rows07936_08192 :=
  screenA121100Block07936_08064.append screenA121100Block08064_08192

def screenA121100Rows07680_08192 : List CellEndpoint := screenA121100Rows07680_07936++screenA121100Rows07936_08192
theorem screenA121100Block07680_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07680 screenA121100Boundary08192 screenA121100Rows07680_08192 :=
  screenA121100Block07680_07936.append screenA121100Block07936_08192

end V8.RealModel.ScreenGrid
