import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows05632_05664 : List CellEndpoint := [
  ⟨3800522,4064652⟩,
  ⟨3800434,4064569⟩,
  ⟨3800346,4064486⟩,
  ⟨3800258,4064403⟩,
  ⟨3800170,4064320⟩,
  ⟨3800082,4064238⟩,
  ⟨3799994,4064155⟩,
  ⟨3799906,4064072⟩,
  ⟨3799818,4063989⟩,
  ⟨3799730,4063907⟩,
  ⟨3799642,4063824⟩,
  ⟨3799554,4063741⟩,
  ⟨3799467,4063659⟩,
  ⟨3799379,4063576⟩,
  ⟨3799291,4063493⟩,
  ⟨3799203,4063411⟩,
  ⟨3799115,4063328⟩,
  ⟨3799027,4063245⟩,
  ⟨3798940,4063163⟩,
  ⟨3798852,4063080⟩,
  ⟨3798764,4062998⟩,
  ⟨3798676,4062915⟩,
  ⟨3798589,4062833⟩,
  ⟨3798501,4062750⟩,
  ⟨3798413,4062667⟩,
  ⟨3798325,4062585⟩,
  ⟨3798238,4062502⟩,
  ⟨3798150,4062420⟩,
  ⟨3798062,4062338⟩,
  ⟨3797975,4062255⟩,
  ⟨3797887,4062173⟩,
  ⟨3797800,4062090⟩
]

theorem screenA230300Block05632_05664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05632 screenA230300Boundary05664 screenA230300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5632 screenA230300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05664_05696 : List CellEndpoint := [
  ⟨3797712,4062008⟩,
  ⟨3797624,4061925⟩,
  ⟨3797537,4061843⟩,
  ⟨3797449,4061761⟩,
  ⟨3797362,4061678⟩,
  ⟨3797274,4061596⟩,
  ⟨3797187,4061514⟩,
  ⟨3797099,4061431⟩,
  ⟨3797012,4061349⟩,
  ⟨3796924,4061267⟩,
  ⟨3796837,4061184⟩,
  ⟨3796749,4061102⟩,
  ⟨3796662,4061020⟩,
  ⟨3796574,4060938⟩,
  ⟨3796487,4060855⟩,
  ⟨3796399,4060773⟩,
  ⟨3796312,4060691⟩,
  ⟨3796225,4060609⟩,
  ⟨3796137,4060527⟩,
  ⟨3796050,4060444⟩,
  ⟨3795963,4060362⟩,
  ⟨3795875,4060280⟩,
  ⟨3795788,4060198⟩,
  ⟨3795701,4060116⟩,
  ⟨3795613,4060034⟩,
  ⟨3795526,4059952⟩,
  ⟨3795439,4059870⟩,
  ⟨3795352,4059787⟩,
  ⟨3795264,4059705⟩,
  ⟨3795177,4059623⟩,
  ⟨3795090,4059541⟩,
  ⟨3795003,4059459⟩
]

theorem screenA230300Block05664_05696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05664 screenA230300Boundary05696 screenA230300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5664 screenA230300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05696_05728 : List CellEndpoint := [
  ⟨3794916,4059377⟩,
  ⟨3794829,4059295⟩,
  ⟨3794741,4059213⟩,
  ⟨3794654,4059131⟩,
  ⟨3794567,4059049⟩,
  ⟨3794480,4058968⟩,
  ⟨3794393,4058886⟩,
  ⟨3794306,4058804⟩,
  ⟨3794219,4058722⟩,
  ⟨3794132,4058640⟩,
  ⟨3794045,4058558⟩,
  ⟨3793958,4058476⟩,
  ⟨3793871,4058394⟩,
  ⟨3793784,4058312⟩,
  ⟨3793697,4058231⟩,
  ⟨3793610,4058149⟩,
  ⟨3793523,4058067⟩,
  ⟨3793436,4057985⟩,
  ⟨3793349,4057903⟩,
  ⟨3793262,4057822⟩,
  ⟨3793175,4057740⟩,
  ⟨3793088,4057658⟩,
  ⟨3793001,4057577⟩,
  ⟨3792915,4057495⟩,
  ⟨3792828,4057413⟩,
  ⟨3792741,4057331⟩,
  ⟨3792654,4057250⟩,
  ⟨3792567,4057168⟩,
  ⟨3792480,4057086⟩,
  ⟨3792394,4057005⟩,
  ⟨3792307,4056923⟩,
  ⟨3792220,4056842⟩
]

theorem screenA230300Block05696_05728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05696 screenA230300Boundary05728 screenA230300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5696 screenA230300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05728_05760 : List CellEndpoint := [
  ⟨3792133,4056760⟩,
  ⟨3792047,4056678⟩,
  ⟨3791960,4056597⟩,
  ⟨3791873,4056515⟩,
  ⟨3791786,4056434⟩,
  ⟨3791700,4056352⟩,
  ⟨3791613,4056271⟩,
  ⟨3791526,4056189⟩,
  ⟨3791440,4056108⟩,
  ⟨3791353,4056026⟩,
  ⟨3791267,4055945⟩,
  ⟨3791180,4055863⟩,
  ⟨3791093,4055782⟩,
  ⟨3791007,4055701⟩,
  ⟨3790920,4055619⟩,
  ⟨3790834,4055538⟩,
  ⟨3790747,4055456⟩,
  ⟨3790661,4055375⟩,
  ⟨3790574,4055294⟩,
  ⟨3790488,4055212⟩,
  ⟨3790401,4055131⟩,
  ⟨3790315,4055050⟩,
  ⟨3790228,4054968⟩,
  ⟨3790142,4054887⟩,
  ⟨3790055,4054806⟩,
  ⟨3789969,4054724⟩,
  ⟨3789883,4054643⟩,
  ⟨3789796,4054562⟩,
  ⟨3789710,4054481⟩,
  ⟨3789623,4054399⟩,
  ⟨3789537,4054318⟩,
  ⟨3789451,4054237⟩
]

theorem screenA230300Block05728_05760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05728 screenA230300Boundary05760 screenA230300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5728 screenA230300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05760_05792 : List CellEndpoint := [
  ⟨3789364,4054156⟩,
  ⟨3789278,4054075⟩,
  ⟨3789192,4053994⟩,
  ⟨3789106,4053912⟩,
  ⟨3789019,4053831⟩,
  ⟨3788933,4053750⟩,
  ⟨3788847,4053669⟩,
  ⟨3788761,4053588⟩,
  ⟨3788674,4053507⟩,
  ⟨3788588,4053426⟩,
  ⟨3788502,4053345⟩,
  ⟨3788416,4053264⟩,
  ⟨3788330,4053183⟩,
  ⟨3788243,4053102⟩,
  ⟨3788157,4053021⟩,
  ⟨3788071,4052940⟩,
  ⟨3787985,4052859⟩,
  ⟨3787899,4052778⟩,
  ⟨3787813,4052697⟩,
  ⟨3787727,4052616⟩,
  ⟨3787641,4052535⟩,
  ⟨3787555,4052454⟩,
  ⟨3787469,4052373⟩,
  ⟨3787383,4052292⟩,
  ⟨3787297,4052211⟩,
  ⟨3787211,4052130⟩,
  ⟨3787125,4052049⟩,
  ⟨3787039,4051969⟩,
  ⟨3786953,4051888⟩,
  ⟨3786867,4051807⟩,
  ⟨3786781,4051726⟩,
  ⟨3786695,4051645⟩
]

theorem screenA230300Block05760_05792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05760 screenA230300Boundary05792 screenA230300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5760 screenA230300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05792_05824 : List CellEndpoint := [
  ⟨3786609,4051565⟩,
  ⟨3786523,4051484⟩,
  ⟨3786437,4051403⟩,
  ⟨3786351,4051322⟩,
  ⟨3786266,4051242⟩,
  ⟨3786180,4051161⟩,
  ⟨3786094,4051080⟩,
  ⟨3786008,4050999⟩,
  ⟨3785922,4050919⟩,
  ⟨3785837,4050838⟩,
  ⟨3785751,4050757⟩,
  ⟨3785665,4050677⟩,
  ⟨3785579,4050596⟩,
  ⟨3785494,4050516⟩,
  ⟨3785408,4050435⟩,
  ⟨3785322,4050354⟩,
  ⟨3785236,4050274⟩,
  ⟨3785151,4050193⟩,
  ⟨3785065,4050113⟩,
  ⟨3784979,4050032⟩,
  ⟨3784894,4049952⟩,
  ⟨3784808,4049871⟩,
  ⟨3784722,4049790⟩,
  ⟨3784637,4049710⟩,
  ⟨3784551,4049630⟩,
  ⟨3784466,4049549⟩,
  ⟨3784380,4049469⟩,
  ⟨3784295,4049388⟩,
  ⟨3784209,4049308⟩,
  ⟨3784124,4049227⟩,
  ⟨3784038,4049147⟩,
  ⟨3783953,4049066⟩
]

theorem screenA230300Block05792_05824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05792 screenA230300Boundary05824 screenA230300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5792 screenA230300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05824_05856 : List CellEndpoint := [
  ⟨3783867,4048986⟩,
  ⟨3783782,4048906⟩,
  ⟨3783696,4048825⟩,
  ⟨3783611,4048745⟩,
  ⟨3783525,4048665⟩,
  ⟨3783440,4048584⟩,
  ⟨3783354,4048504⟩,
  ⟨3783269,4048424⟩,
  ⟨3783184,4048343⟩,
  ⟨3783098,4048263⟩,
  ⟨3783013,4048183⟩,
  ⟨3782928,4048103⟩,
  ⟨3782842,4048022⟩,
  ⟨3782757,4047942⟩,
  ⟨3782672,4047862⟩,
  ⟨3782586,4047782⟩,
  ⟨3782501,4047702⟩,
  ⟨3782416,4047621⟩,
  ⟨3782330,4047541⟩,
  ⟨3782245,4047461⟩,
  ⟨3782160,4047381⟩,
  ⟨3782075,4047301⟩,
  ⟨3781990,4047221⟩,
  ⟨3781904,4047141⟩,
  ⟨3781819,4047061⟩,
  ⟨3781734,4046980⟩,
  ⟨3781649,4046900⟩,
  ⟨3781564,4046820⟩,
  ⟨3781479,4046740⟩,
  ⟨3781393,4046660⟩,
  ⟨3781308,4046580⟩,
  ⟨3781223,4046500⟩
]

theorem screenA230300Block05824_05856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05824 screenA230300Boundary05856 screenA230300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5824 screenA230300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05856_05888 : List CellEndpoint := [
  ⟨3781138,4046420⟩,
  ⟨3781053,4046340⟩,
  ⟨3780968,4046260⟩,
  ⟨3780883,4046180⟩,
  ⟨3780798,4046100⟩,
  ⟨3780713,4046020⟩,
  ⟨3780628,4045941⟩,
  ⟨3780543,4045861⟩,
  ⟨3780458,4045781⟩,
  ⟨3780373,4045701⟩,
  ⟨3780288,4045621⟩,
  ⟨3780203,4045541⟩,
  ⟨3780118,4045461⟩,
  ⟨3780033,4045381⟩,
  ⟨3779948,4045302⟩,
  ⟨3779863,4045222⟩,
  ⟨3779779,4045142⟩,
  ⟨3779694,4045062⟩,
  ⟨3779609,4044982⟩,
  ⟨3779524,4044903⟩,
  ⟨3779439,4044823⟩,
  ⟨3779354,4044743⟩,
  ⟨3779270,4044664⟩,
  ⟨3779185,4044584⟩,
  ⟨3779100,4044504⟩,
  ⟨3779015,4044424⟩,
  ⟨3778930,4044345⟩,
  ⟨3778846,4044265⟩,
  ⟨3778761,4044185⟩,
  ⟨3778676,4044106⟩,
  ⟨3778592,4044026⟩,
  ⟨3778507,4043947⟩
]

theorem screenA230300Block05856_05888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05856 screenA230300Boundary05888 screenA230300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5856 screenA230300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05888_05920 : List CellEndpoint := [
  ⟨3778422,4043867⟩,
  ⟨3778338,4043787⟩,
  ⟨3778253,4043708⟩,
  ⟨3778168,4043628⟩,
  ⟨3778084,4043549⟩,
  ⟨3777999,4043469⟩,
  ⟨3777914,4043390⟩,
  ⟨3777830,4043310⟩,
  ⟨3777745,4043231⟩,
  ⟨3777661,4043151⟩,
  ⟨3777576,4043072⟩,
  ⟨3777492,4042992⟩,
  ⟨3777407,4042913⟩,
  ⟨3777323,4042833⟩,
  ⟨3777238,4042754⟩,
  ⟨3777154,4042674⟩,
  ⟨3777069,4042595⟩,
  ⟨3776985,4042516⟩,
  ⟨3776900,4042436⟩,
  ⟨3776816,4042357⟩,
  ⟨3776731,4042277⟩,
  ⟨3776647,4042198⟩,
  ⟨3776563,4042119⟩,
  ⟨3776478,4042039⟩,
  ⟨3776394,4041960⟩,
  ⟨3776309,4041881⟩,
  ⟨3776225,4041802⟩,
  ⟨3776141,4041722⟩,
  ⟨3776056,4041643⟩,
  ⟨3775972,4041564⟩,
  ⟨3775888,4041484⟩,
  ⟨3775804,4041405⟩
]

theorem screenA230300Block05888_05920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05888 screenA230300Boundary05920 screenA230300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5888 screenA230300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05920_05952 : List CellEndpoint := [
  ⟨3775719,4041326⟩,
  ⟨3775635,4041247⟩,
  ⟨3775551,4041168⟩,
  ⟨3775467,4041088⟩,
  ⟨3775382,4041009⟩,
  ⟨3775298,4040930⟩,
  ⟨3775214,4040851⟩,
  ⟨3775130,4040772⟩,
  ⟨3775046,4040693⟩,
  ⟨3774961,4040614⟩,
  ⟨3774877,4040535⟩,
  ⟨3774793,4040455⟩,
  ⟨3774709,4040376⟩,
  ⟨3774625,4040297⟩,
  ⟨3774541,4040218⟩,
  ⟨3774457,4040139⟩,
  ⟨3774373,4040060⟩,
  ⟨3774289,4039981⟩,
  ⟨3774205,4039902⟩,
  ⟨3774120,4039823⟩,
  ⟨3774036,4039744⟩,
  ⟨3773952,4039665⟩,
  ⟨3773868,4039586⟩,
  ⟨3773784,4039507⟩,
  ⟨3773700,4039428⟩,
  ⟨3773616,4039349⟩,
  ⟨3773533,4039271⟩,
  ⟨3773449,4039192⟩,
  ⟨3773365,4039113⟩,
  ⟨3773281,4039034⟩,
  ⟨3773197,4038955⟩,
  ⟨3773113,4038876⟩
]

theorem screenA230300Block05920_05952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05920 screenA230300Boundary05952 screenA230300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5920 screenA230300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05952_05984 : List CellEndpoint := [
  ⟨3773029,4038797⟩,
  ⟨3772945,4038719⟩,
  ⟨3772861,4038640⟩,
  ⟨3772778,4038561⟩,
  ⟨3772694,4038482⟩,
  ⟨3772610,4038403⟩,
  ⟨3772526,4038325⟩,
  ⟨3772442,4038246⟩,
  ⟨3772359,4038167⟩,
  ⟨3772275,4038088⟩,
  ⟨3772191,4038010⟩,
  ⟨3772107,4037931⟩,
  ⟨3772024,4037852⟩,
  ⟨3771940,4037774⟩,
  ⟨3771856,4037695⟩,
  ⟨3771772,4037616⟩,
  ⟨3771689,4037538⟩,
  ⟨3771605,4037459⟩,
  ⟨3771521,4037380⟩,
  ⟨3771438,4037302⟩,
  ⟨3771354,4037223⟩,
  ⟨3771271,4037145⟩,
  ⟨3771187,4037066⟩,
  ⟨3771103,4036987⟩,
  ⟨3771020,4036909⟩,
  ⟨3770936,4036830⟩,
  ⟨3770853,4036752⟩,
  ⟨3770769,4036673⟩,
  ⟨3770686,4036595⟩,
  ⟨3770602,4036516⟩,
  ⟨3770519,4036438⟩,
  ⟨3770435,4036359⟩
]

theorem screenA230300Block05952_05984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05952 screenA230300Boundary05984 screenA230300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5952 screenA230300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05984_06016 : List CellEndpoint := [
  ⟨3770352,4036281⟩,
  ⟨3770268,4036202⟩,
  ⟨3770185,4036124⟩,
  ⟨3770101,4036046⟩,
  ⟨3770018,4035967⟩,
  ⟨3769934,4035889⟩,
  ⟨3769851,4035810⟩,
  ⟨3769767,4035732⟩,
  ⟨3769684,4035654⟩,
  ⟨3769601,4035575⟩,
  ⟨3769517,4035497⟩,
  ⟨3769434,4035419⟩,
  ⟨3769351,4035340⟩,
  ⟨3769267,4035262⟩,
  ⟨3769184,4035184⟩,
  ⟨3769101,4035105⟩,
  ⟨3769017,4035027⟩,
  ⟨3768934,4034949⟩,
  ⟨3768851,4034871⟩,
  ⟨3768768,4034792⟩,
  ⟨3768684,4034714⟩,
  ⟨3768601,4034636⟩,
  ⟨3768518,4034558⟩,
  ⟨3768435,4034480⟩,
  ⟨3768352,4034401⟩,
  ⟨3768268,4034323⟩,
  ⟨3768185,4034245⟩,
  ⟨3768102,4034167⟩,
  ⟨3768019,4034089⟩,
  ⟨3767936,4034011⟩,
  ⟨3767853,4033933⟩,
  ⟨3767770,4033854⟩
]

theorem screenA230300Block05984_06016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05984 screenA230300Boundary06016 screenA230300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5984 screenA230300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06016_06048 : List CellEndpoint := [
  ⟨3767686,4033776⟩,
  ⟨3767603,4033698⟩,
  ⟨3767520,4033620⟩,
  ⟨3767437,4033542⟩,
  ⟨3767354,4033464⟩,
  ⟨3767271,4033386⟩,
  ⟨3767188,4033308⟩,
  ⟨3767105,4033230⟩,
  ⟨3767022,4033152⟩,
  ⟨3766939,4033074⟩,
  ⟨3766856,4032996⟩,
  ⟨3766773,4032918⟩,
  ⟨3766690,4032840⟩,
  ⟨3766607,4032762⟩,
  ⟨3766524,4032684⟩,
  ⟨3766441,4032606⟩,
  ⟨3766359,4032529⟩,
  ⟨3766276,4032451⟩,
  ⟨3766193,4032373⟩,
  ⟨3766110,4032295⟩,
  ⟨3766027,4032217⟩,
  ⟨3765944,4032139⟩,
  ⟨3765861,4032061⟩,
  ⟨3765779,4031984⟩,
  ⟨3765696,4031906⟩,
  ⟨3765613,4031828⟩,
  ⟨3765530,4031750⟩,
  ⟨3765447,4031672⟩,
  ⟨3765365,4031595⟩,
  ⟨3765282,4031517⟩,
  ⟨3765199,4031439⟩,
  ⟨3765116,4031361⟩
]

theorem screenA230300Block06016_06048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06016 screenA230300Boundary06048 screenA230300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6016 screenA230300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06048_06080 : List CellEndpoint := [
  ⟨3765034,4031284⟩,
  ⟨3764951,4031206⟩,
  ⟨3764868,4031128⟩,
  ⟨3764786,4031051⟩,
  ⟨3764703,4030973⟩,
  ⟨3764620,4030895⟩,
  ⟨3764538,4030818⟩,
  ⟨3764455,4030740⟩,
  ⟨3764372,4030662⟩,
  ⟨3764290,4030585⟩,
  ⟨3764207,4030507⟩,
  ⟨3764125,4030430⟩,
  ⟨3764042,4030352⟩,
  ⟨3763960,4030275⟩,
  ⟨3763877,4030197⟩,
  ⟨3763794,4030119⟩,
  ⟨3763712,4030042⟩,
  ⟨3763629,4029964⟩,
  ⟨3763547,4029887⟩,
  ⟨3763464,4029809⟩,
  ⟨3763382,4029732⟩,
  ⟨3763299,4029654⟩,
  ⟨3763217,4029577⟩,
  ⟨3763135,4029499⟩,
  ⟨3763052,4029422⟩,
  ⟨3762970,4029345⟩,
  ⟨3762887,4029267⟩,
  ⟨3762805,4029190⟩,
  ⟨3762723,4029112⟩,
  ⟨3762640,4029035⟩,
  ⟨3762558,4028958⟩,
  ⟨3762476,4028880⟩
]

theorem screenA230300Block06048_06080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06048 screenA230300Boundary06080 screenA230300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6048 screenA230300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06080_06112 : List CellEndpoint := [
  ⟨3762393,4028803⟩,
  ⟨3762311,4028726⟩,
  ⟨3762229,4028648⟩,
  ⟨3762146,4028571⟩,
  ⟨3762064,4028494⟩,
  ⟨3761982,4028416⟩,
  ⟨3761899,4028339⟩,
  ⟨3761817,4028262⟩,
  ⟨3761735,4028185⟩,
  ⟨3761653,4028107⟩,
  ⟨3761571,4028030⟩,
  ⟨3761488,4027953⟩,
  ⟨3761406,4027876⟩,
  ⟨3761324,4027798⟩,
  ⟨3761242,4027721⟩,
  ⟨3761160,4027644⟩,
  ⟨3761078,4027567⟩,
  ⟨3760995,4027490⟩,
  ⟨3760913,4027413⟩,
  ⟨3760831,4027335⟩,
  ⟨3760749,4027258⟩,
  ⟨3760667,4027181⟩,
  ⟨3760585,4027104⟩,
  ⟨3760503,4027027⟩,
  ⟨3760421,4026950⟩,
  ⟨3760339,4026873⟩,
  ⟨3760257,4026796⟩,
  ⟨3760175,4026719⟩,
  ⟨3760093,4026642⟩,
  ⟨3760011,4026565⟩,
  ⟨3759929,4026488⟩,
  ⟨3759847,4026411⟩
]

theorem screenA230300Block06080_06112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06080 screenA230300Boundary06112 screenA230300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6080 screenA230300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06112_06144 : List CellEndpoint := [
  ⟨3759765,4026334⟩,
  ⟨3759683,4026257⟩,
  ⟨3759601,4026180⟩,
  ⟨3759519,4026103⟩,
  ⟨3759437,4026026⟩,
  ⟨3759355,4025949⟩,
  ⟨3759273,4025872⟩,
  ⟨3759191,4025795⟩,
  ⟨3759110,4025718⟩,
  ⟨3759028,4025641⟩,
  ⟨3758946,4025564⟩,
  ⟨3758864,4025488⟩,
  ⟨3758782,4025411⟩,
  ⟨3758700,4025334⟩,
  ⟨3758619,4025257⟩,
  ⟨3758537,4025180⟩,
  ⟨3758455,4025103⟩,
  ⟨3758373,4025027⟩,
  ⟨3758292,4024950⟩,
  ⟨3758210,4024873⟩,
  ⟨3758128,4024796⟩,
  ⟨3758046,4024720⟩,
  ⟨3757965,4024643⟩,
  ⟨3757883,4024566⟩,
  ⟨3757801,4024489⟩,
  ⟨3757720,4024413⟩,
  ⟨3757638,4024336⟩,
  ⟨3757556,4024259⟩,
  ⟨3757475,4024183⟩,
  ⟨3757393,4024106⟩,
  ⟨3757312,4024029⟩,
  ⟨3757230,4023953⟩
]

theorem screenA230300Block06112_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06112 screenA230300Boundary06144 screenA230300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6112 screenA230300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05632_05696 : List CellEndpoint := screenA230300Rows05632_05664++screenA230300Rows05664_05696
theorem screenA230300Block05632_05696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05632 screenA230300Boundary05696 screenA230300Rows05632_05696 :=
  screenA230300Block05632_05664.append screenA230300Block05664_05696

def screenA230300Rows05696_05760 : List CellEndpoint := screenA230300Rows05696_05728++screenA230300Rows05728_05760
theorem screenA230300Block05696_05760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05696 screenA230300Boundary05760 screenA230300Rows05696_05760 :=
  screenA230300Block05696_05728.append screenA230300Block05728_05760

def screenA230300Rows05632_05760 : List CellEndpoint := screenA230300Rows05632_05696++screenA230300Rows05696_05760
theorem screenA230300Block05632_05760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05632 screenA230300Boundary05760 screenA230300Rows05632_05760 :=
  screenA230300Block05632_05696.append screenA230300Block05696_05760

def screenA230300Rows05760_05824 : List CellEndpoint := screenA230300Rows05760_05792++screenA230300Rows05792_05824
theorem screenA230300Block05760_05824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05760 screenA230300Boundary05824 screenA230300Rows05760_05824 :=
  screenA230300Block05760_05792.append screenA230300Block05792_05824

def screenA230300Rows05824_05888 : List CellEndpoint := screenA230300Rows05824_05856++screenA230300Rows05856_05888
theorem screenA230300Block05824_05888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05824 screenA230300Boundary05888 screenA230300Rows05824_05888 :=
  screenA230300Block05824_05856.append screenA230300Block05856_05888

def screenA230300Rows05760_05888 : List CellEndpoint := screenA230300Rows05760_05824++screenA230300Rows05824_05888
theorem screenA230300Block05760_05888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05760 screenA230300Boundary05888 screenA230300Rows05760_05888 :=
  screenA230300Block05760_05824.append screenA230300Block05824_05888

def screenA230300Rows05632_05888 : List CellEndpoint := screenA230300Rows05632_05760++screenA230300Rows05760_05888
theorem screenA230300Block05632_05888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05632 screenA230300Boundary05888 screenA230300Rows05632_05888 :=
  screenA230300Block05632_05760.append screenA230300Block05760_05888

def screenA230300Rows05888_05952 : List CellEndpoint := screenA230300Rows05888_05920++screenA230300Rows05920_05952
theorem screenA230300Block05888_05952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05888 screenA230300Boundary05952 screenA230300Rows05888_05952 :=
  screenA230300Block05888_05920.append screenA230300Block05920_05952

def screenA230300Rows05952_06016 : List CellEndpoint := screenA230300Rows05952_05984++screenA230300Rows05984_06016
theorem screenA230300Block05952_06016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05952 screenA230300Boundary06016 screenA230300Rows05952_06016 :=
  screenA230300Block05952_05984.append screenA230300Block05984_06016

def screenA230300Rows05888_06016 : List CellEndpoint := screenA230300Rows05888_05952++screenA230300Rows05952_06016
theorem screenA230300Block05888_06016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05888 screenA230300Boundary06016 screenA230300Rows05888_06016 :=
  screenA230300Block05888_05952.append screenA230300Block05952_06016

def screenA230300Rows06016_06080 : List CellEndpoint := screenA230300Rows06016_06048++screenA230300Rows06048_06080
theorem screenA230300Block06016_06080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06016 screenA230300Boundary06080 screenA230300Rows06016_06080 :=
  screenA230300Block06016_06048.append screenA230300Block06048_06080

def screenA230300Rows06080_06144 : List CellEndpoint := screenA230300Rows06080_06112++screenA230300Rows06112_06144
theorem screenA230300Block06080_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06080 screenA230300Boundary06144 screenA230300Rows06080_06144 :=
  screenA230300Block06080_06112.append screenA230300Block06112_06144

def screenA230300Rows06016_06144 : List CellEndpoint := screenA230300Rows06016_06080++screenA230300Rows06080_06144
theorem screenA230300Block06016_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06016 screenA230300Boundary06144 screenA230300Rows06016_06144 :=
  screenA230300Block06016_06080.append screenA230300Block06080_06144

def screenA230300Rows05888_06144 : List CellEndpoint := screenA230300Rows05888_06016++screenA230300Rows06016_06144
theorem screenA230300Block05888_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05888 screenA230300Boundary06144 screenA230300Rows05888_06144 :=
  screenA230300Block05888_06016.append screenA230300Block06016_06144

def screenA230300Rows05632_06144 : List CellEndpoint := screenA230300Rows05632_05888++screenA230300Rows05888_06144
theorem screenA230300Block05632_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05632 screenA230300Boundary06144 screenA230300Rows05632_06144 :=
  screenA230300Block05632_05888.append screenA230300Block05888_06144

end V8.RealModel.ScreenGrid
