import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows05120_05152 : List CellEndpoint := [
  ⟨3734595,4002699⟩,
  ⟨3734496,4002607⟩,
  ⟨3734398,4002515⟩,
  ⟨3734300,4002422⟩,
  ⟨3734201,4002330⟩,
  ⟨3734103,4002238⟩,
  ⟨3734005,4002145⟩,
  ⟨3733906,4002053⟩,
  ⟨3733808,4001961⟩,
  ⟨3733710,4001869⟩,
  ⟨3733611,4001776⟩,
  ⟨3733513,4001684⟩,
  ⟨3733415,4001592⟩,
  ⟨3733317,4001500⟩,
  ⟨3733219,4001408⟩,
  ⟨3733120,4001315⟩,
  ⟨3733022,4001223⟩,
  ⟨3732924,4001131⟩,
  ⟨3732826,4001039⟩,
  ⟨3732728,4000947⟩,
  ⟨3732630,4000855⟩,
  ⟨3732532,4000763⟩,
  ⟨3732434,4000671⟩,
  ⟨3732336,4000579⟩,
  ⟨3732238,4000487⟩,
  ⟨3732140,4000395⟩,
  ⟨3732042,4000303⟩,
  ⟨3731944,4000211⟩,
  ⟨3731846,4000119⟩,
  ⟨3731748,4000027⟩,
  ⟨3731650,3999935⟩,
  ⟨3731552,3999843⟩
]

theorem screenA148300Block05120_05152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary05152 screenA148300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5120 screenA148300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05152_05184 : List CellEndpoint := [
  ⟨3731454,3999751⟩,
  ⟨3731356,3999659⟩,
  ⟨3731258,3999568⟩,
  ⟨3731160,3999476⟩,
  ⟨3731063,3999384⟩,
  ⟨3730965,3999292⟩,
  ⟨3730867,3999200⟩,
  ⟨3730769,3999109⟩,
  ⟨3730672,3999017⟩,
  ⟨3730574,3998925⟩,
  ⟨3730476,3998833⟩,
  ⟨3730378,3998742⟩,
  ⟨3730281,3998650⟩,
  ⟨3730183,3998558⟩,
  ⟨3730085,3998467⟩,
  ⟨3729988,3998375⟩,
  ⟨3729890,3998283⟩,
  ⟨3729792,3998192⟩,
  ⟨3729695,3998100⟩,
  ⟨3729597,3998009⟩,
  ⟨3729500,3997917⟩,
  ⟨3729402,3997825⟩,
  ⟨3729305,3997734⟩,
  ⟨3729207,3997642⟩,
  ⟨3729110,3997551⟩,
  ⟨3729012,3997459⟩,
  ⟨3728915,3997368⟩,
  ⟨3728817,3997276⟩,
  ⟨3728720,3997185⟩,
  ⟨3728622,3997094⟩,
  ⟨3728525,3997002⟩,
  ⟨3728428,3996911⟩
]

theorem screenA148300Block05152_05184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05152 screenA148300Boundary05184 screenA148300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5152 screenA148300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05184_05216 : List CellEndpoint := [
  ⟨3728330,3996819⟩,
  ⟨3728233,3996728⟩,
  ⟨3728136,3996637⟩,
  ⟨3728038,3996545⟩,
  ⟨3727941,3996454⟩,
  ⟨3727844,3996363⟩,
  ⟨3727746,3996272⟩,
  ⟨3727649,3996180⟩,
  ⟨3727552,3996089⟩,
  ⟨3727455,3995998⟩,
  ⟨3727357,3995907⟩,
  ⟨3727260,3995815⟩,
  ⟨3727163,3995724⟩,
  ⟨3727066,3995633⟩,
  ⟨3726969,3995542⟩,
  ⟨3726872,3995451⟩,
  ⟨3726775,3995360⟩,
  ⟨3726678,3995268⟩,
  ⟨3726580,3995177⟩,
  ⟨3726483,3995086⟩,
  ⟨3726386,3994995⟩,
  ⟨3726289,3994904⟩,
  ⟨3726192,3994813⟩,
  ⟨3726095,3994722⟩,
  ⟨3725998,3994631⟩,
  ⟨3725901,3994540⟩,
  ⟨3725805,3994449⟩,
  ⟨3725708,3994358⟩,
  ⟨3725611,3994267⟩,
  ⟨3725514,3994176⟩,
  ⟨3725417,3994085⟩,
  ⟨3725320,3993995⟩
]

theorem screenA148300Block05184_05216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05184 screenA148300Boundary05216 screenA148300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5184 screenA148300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05216_05248 : List CellEndpoint := [
  ⟨3725223,3993904⟩,
  ⟨3725126,3993813⟩,
  ⟨3725030,3993722⟩,
  ⟨3724933,3993631⟩,
  ⟨3724836,3993540⟩,
  ⟨3724739,3993450⟩,
  ⟨3724643,3993359⟩,
  ⟨3724546,3993268⟩,
  ⟨3724449,3993177⟩,
  ⟨3724352,3993087⟩,
  ⟨3724256,3992996⟩,
  ⟨3724159,3992905⟩,
  ⟨3724062,3992814⟩,
  ⟨3723966,3992724⟩,
  ⟨3723869,3992633⟩,
  ⟨3723773,3992542⟩,
  ⟨3723676,3992452⟩,
  ⟨3723579,3992361⟩,
  ⟨3723483,3992271⟩,
  ⟨3723386,3992180⟩,
  ⟨3723290,3992090⟩,
  ⟨3723193,3991999⟩,
  ⟨3723097,3991908⟩,
  ⟨3723000,3991818⟩,
  ⟨3722904,3991727⟩,
  ⟨3722807,3991637⟩,
  ⟨3722711,3991546⟩,
  ⟨3722615,3991456⟩,
  ⟨3722518,3991366⟩,
  ⟨3722422,3991275⟩,
  ⟨3722325,3991185⟩,
  ⟨3722229,3991094⟩
]

theorem screenA148300Block05216_05248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05216 screenA148300Boundary05248 screenA148300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5216 screenA148300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05248_05280 : List CellEndpoint := [
  ⟨3722133,3991004⟩,
  ⟨3722036,3990914⟩,
  ⟨3721940,3990823⟩,
  ⟨3721844,3990733⟩,
  ⟨3721748,3990643⟩,
  ⟨3721651,3990552⟩,
  ⟨3721555,3990462⟩,
  ⟨3721459,3990372⟩,
  ⟨3721363,3990281⟩,
  ⟨3721267,3990191⟩,
  ⟨3721170,3990101⟩,
  ⟨3721074,3990011⟩,
  ⟨3720978,3989921⟩,
  ⟨3720882,3989830⟩,
  ⟨3720786,3989740⟩,
  ⟨3720690,3989650⟩,
  ⟨3720594,3989560⟩,
  ⟨3720498,3989470⟩,
  ⟨3720402,3989380⟩,
  ⟨3720306,3989290⟩,
  ⟨3720210,3989200⟩,
  ⟨3720114,3989110⟩,
  ⟨3720018,3989020⟩,
  ⟨3719922,3988929⟩,
  ⟨3719826,3988839⟩,
  ⟨3719730,3988749⟩,
  ⟨3719634,3988659⟩,
  ⟨3719538,3988570⟩,
  ⟨3719442,3988480⟩,
  ⟨3719346,3988390⟩,
  ⟨3719250,3988300⟩,
  ⟨3719154,3988210⟩
]

theorem screenA148300Block05248_05280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05248 screenA148300Boundary05280 screenA148300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5248 screenA148300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05280_05312 : List CellEndpoint := [
  ⟨3719059,3988120⟩,
  ⟨3718963,3988030⟩,
  ⟨3718867,3987940⟩,
  ⟨3718771,3987850⟩,
  ⟨3718676,3987761⟩,
  ⟨3718580,3987671⟩,
  ⟨3718484,3987581⟩,
  ⟨3718388,3987491⟩,
  ⟨3718293,3987401⟩,
  ⟨3718197,3987312⟩,
  ⟨3718101,3987222⟩,
  ⟨3718006,3987132⟩,
  ⟨3717910,3987042⟩,
  ⟨3717814,3986953⟩,
  ⟨3717719,3986863⟩,
  ⟨3717623,3986773⟩,
  ⟨3717528,3986684⟩,
  ⟨3717432,3986594⟩,
  ⟨3717337,3986505⟩,
  ⟨3717241,3986415⟩,
  ⟨3717146,3986325⟩,
  ⟨3717050,3986236⟩,
  ⟨3716955,3986146⟩,
  ⟨3716859,3986057⟩,
  ⟨3716764,3985967⟩,
  ⟨3716668,3985878⟩,
  ⟨3716573,3985788⟩,
  ⟨3716477,3985699⟩,
  ⟨3716382,3985609⟩,
  ⟨3716287,3985520⟩,
  ⟨3716191,3985430⟩,
  ⟨3716096,3985341⟩
]

theorem screenA148300Block05280_05312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05280 screenA148300Boundary05312 screenA148300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5280 screenA148300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05312_05344 : List CellEndpoint := [
  ⟨3716001,3985251⟩,
  ⟨3715905,3985162⟩,
  ⟨3715810,3985073⟩,
  ⟨3715715,3984983⟩,
  ⟨3715620,3984894⟩,
  ⟨3715524,3984805⟩,
  ⟨3715429,3984715⟩,
  ⟨3715334,3984626⟩,
  ⟨3715239,3984537⟩,
  ⟨3715144,3984447⟩,
  ⟨3715048,3984358⟩,
  ⟨3714953,3984269⟩,
  ⟨3714858,3984180⟩,
  ⟨3714763,3984091⟩,
  ⟨3714668,3984001⟩,
  ⟨3714573,3983912⟩,
  ⟨3714478,3983823⟩,
  ⟨3714383,3983734⟩,
  ⟨3714288,3983645⟩,
  ⟨3714193,3983556⟩,
  ⟨3714098,3983466⟩,
  ⟨3714003,3983377⟩,
  ⟨3713908,3983288⟩,
  ⟨3713813,3983199⟩,
  ⟨3713718,3983110⟩,
  ⟨3713623,3983021⟩,
  ⟨3713528,3982932⟩,
  ⟨3713433,3982843⟩,
  ⟨3713338,3982754⟩,
  ⟨3713243,3982665⟩,
  ⟨3713148,3982576⟩,
  ⟨3713054,3982487⟩
]

theorem screenA148300Block05312_05344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05312 screenA148300Boundary05344 screenA148300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5312 screenA148300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05344_05376 : List CellEndpoint := [
  ⟨3712959,3982398⟩,
  ⟨3712864,3982309⟩,
  ⟨3712769,3982221⟩,
  ⟨3712674,3982132⟩,
  ⟨3712580,3982043⟩,
  ⟨3712485,3981954⟩,
  ⟨3712390,3981865⟩,
  ⟨3712295,3981776⟩,
  ⟨3712201,3981687⟩,
  ⟨3712106,3981599⟩,
  ⟨3712011,3981510⟩,
  ⟨3711917,3981421⟩,
  ⟨3711822,3981332⟩,
  ⟨3711727,3981244⟩,
  ⟨3711633,3981155⟩,
  ⟨3711538,3981066⟩,
  ⟨3711444,3980978⟩,
  ⟨3711349,3980889⟩,
  ⟨3711255,3980800⟩,
  ⟨3711160,3980712⟩,
  ⟨3711066,3980623⟩,
  ⟨3710971,3980534⟩,
  ⟨3710877,3980446⟩,
  ⟨3710782,3980357⟩,
  ⟨3710688,3980269⟩,
  ⟨3710593,3980180⟩,
  ⟨3710499,3980091⟩,
  ⟨3710404,3980003⟩,
  ⟨3710310,3979914⟩,
  ⟨3710216,3979826⟩,
  ⟨3710121,3979737⟩,
  ⟨3710027,3979649⟩
]

theorem screenA148300Block05344_05376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05344 screenA148300Boundary05376 screenA148300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5344 screenA148300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05376_05408 : List CellEndpoint := [
  ⟨3709933,3979560⟩,
  ⟨3709838,3979472⟩,
  ⟨3709744,3979384⟩,
  ⟨3709650,3979295⟩,
  ⟨3709555,3979207⟩,
  ⟨3709461,3979118⟩,
  ⟨3709367,3979030⟩,
  ⟨3709273,3978942⟩,
  ⟨3709178,3978853⟩,
  ⟨3709084,3978765⟩,
  ⟨3708990,3978677⟩,
  ⟨3708896,3978588⟩,
  ⟨3708802,3978500⟩,
  ⟨3708708,3978412⟩,
  ⟨3708614,3978324⟩,
  ⟨3708519,3978235⟩,
  ⟨3708425,3978147⟩,
  ⟨3708331,3978059⟩,
  ⟨3708237,3977971⟩,
  ⟨3708143,3977883⟩,
  ⟨3708049,3977794⟩,
  ⟨3707955,3977706⟩,
  ⟨3707861,3977618⟩,
  ⟨3707767,3977530⟩,
  ⟨3707673,3977442⟩,
  ⟨3707579,3977354⟩,
  ⟨3707485,3977266⟩,
  ⟨3707391,3977178⟩,
  ⟨3707298,3977090⟩,
  ⟨3707204,3977002⟩,
  ⟨3707110,3976914⟩,
  ⟨3707016,3976826⟩
]

theorem screenA148300Block05376_05408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05376 screenA148300Boundary05408 screenA148300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5376 screenA148300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05408_05440 : List CellEndpoint := [
  ⟨3706922,3976738⟩,
  ⟨3706828,3976650⟩,
  ⟨3706734,3976562⟩,
  ⟨3706641,3976474⟩,
  ⟨3706547,3976386⟩,
  ⟨3706453,3976298⟩,
  ⟨3706359,3976210⟩,
  ⟨3706266,3976122⟩,
  ⟨3706172,3976034⟩,
  ⟨3706078,3975946⟩,
  ⟨3705984,3975859⟩,
  ⟨3705891,3975771⟩,
  ⟨3705797,3975683⟩,
  ⟨3705703,3975595⟩,
  ⟨3705610,3975507⟩,
  ⟨3705516,3975420⟩,
  ⟨3705423,3975332⟩,
  ⟨3705329,3975244⟩,
  ⟨3705235,3975156⟩,
  ⟨3705142,3975069⟩,
  ⟨3705048,3974981⟩,
  ⟨3704955,3974893⟩,
  ⟨3704861,3974806⟩,
  ⟨3704768,3974718⟩,
  ⟨3704674,3974630⟩,
  ⟨3704581,3974543⟩,
  ⟨3704487,3974455⟩,
  ⟨3704394,3974367⟩,
  ⟨3704300,3974280⟩,
  ⟨3704207,3974192⟩,
  ⟨3704114,3974105⟩,
  ⟨3704020,3974017⟩
]

theorem screenA148300Block05408_05440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05408 screenA148300Boundary05440 screenA148300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5408 screenA148300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05440_05472 : List CellEndpoint := [
  ⟨3703927,3973930⟩,
  ⟨3703834,3973842⟩,
  ⟨3703740,3973755⟩,
  ⟨3703647,3973667⟩,
  ⟨3703554,3973580⟩,
  ⟨3703460,3973492⟩,
  ⟨3703367,3973405⟩,
  ⟨3703274,3973317⟩,
  ⟨3703181,3973230⟩,
  ⟨3703087,3973143⟩,
  ⟨3702994,3973055⟩,
  ⟨3702901,3972968⟩,
  ⟨3702808,3972880⟩,
  ⟨3702714,3972793⟩,
  ⟨3702621,3972706⟩,
  ⟨3702528,3972618⟩,
  ⟨3702435,3972531⟩,
  ⟨3702342,3972444⟩,
  ⟨3702249,3972357⟩,
  ⟨3702156,3972269⟩,
  ⟨3702063,3972182⟩,
  ⟨3701970,3972095⟩,
  ⟨3701877,3972008⟩,
  ⟨3701784,3971920⟩,
  ⟨3701691,3971833⟩,
  ⟨3701598,3971746⟩,
  ⟨3701505,3971659⟩,
  ⟨3701412,3971572⟩,
  ⟨3701319,3971485⟩,
  ⟨3701226,3971398⟩,
  ⟨3701133,3971310⟩,
  ⟨3701040,3971223⟩
]

theorem screenA148300Block05440_05472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05440 screenA148300Boundary05472 screenA148300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5440 screenA148300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05472_05504 : List CellEndpoint := [
  ⟨3700947,3971136⟩,
  ⟨3700854,3971049⟩,
  ⟨3700761,3970962⟩,
  ⟨3700668,3970875⟩,
  ⟨3700576,3970788⟩,
  ⟨3700483,3970701⟩,
  ⟨3700390,3970614⟩,
  ⟨3700297,3970527⟩,
  ⟨3700204,3970440⟩,
  ⟨3700112,3970353⟩,
  ⟨3700019,3970266⟩,
  ⟨3699926,3970180⟩,
  ⟨3699833,3970093⟩,
  ⟨3699741,3970006⟩,
  ⟨3699648,3969919⟩,
  ⟨3699555,3969832⟩,
  ⟨3699463,3969745⟩,
  ⟨3699370,3969658⟩,
  ⟨3699277,3969572⟩,
  ⟨3699185,3969485⟩,
  ⟨3699092,3969398⟩,
  ⟨3699000,3969311⟩,
  ⟨3698907,3969224⟩,
  ⟨3698815,3969138⟩,
  ⟨3698722,3969051⟩,
  ⟨3698629,3968964⟩,
  ⟨3698537,3968877⟩,
  ⟨3698444,3968791⟩,
  ⟨3698352,3968704⟩,
  ⟨3698259,3968617⟩,
  ⟨3698167,3968531⟩,
  ⟨3698075,3968444⟩
]

theorem screenA148300Block05472_05504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05472 screenA148300Boundary05504 screenA148300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5472 screenA148300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05504_05536 : List CellEndpoint := [
  ⟨3697982,3968358⟩,
  ⟨3697890,3968271⟩,
  ⟨3697797,3968184⟩,
  ⟨3697705,3968098⟩,
  ⟨3697613,3968011⟩,
  ⟨3697520,3967925⟩,
  ⟨3697428,3967838⟩,
  ⟨3697336,3967752⟩,
  ⟨3697243,3967665⟩,
  ⟨3697151,3967579⟩,
  ⟨3697059,3967492⟩,
  ⟨3696966,3967406⟩,
  ⟨3696874,3967319⟩,
  ⟨3696782,3967233⟩,
  ⟨3696690,3967146⟩,
  ⟨3696598,3967060⟩,
  ⟨3696505,3966974⟩,
  ⟨3696413,3966887⟩,
  ⟨3696321,3966801⟩,
  ⟨3696229,3966714⟩,
  ⟨3696137,3966628⟩,
  ⟨3696045,3966542⟩,
  ⟨3695953,3966456⟩,
  ⟨3695860,3966369⟩,
  ⟨3695768,3966283⟩,
  ⟨3695676,3966197⟩,
  ⟨3695584,3966110⟩,
  ⟨3695492,3966024⟩,
  ⟨3695400,3965938⟩,
  ⟨3695308,3965852⟩,
  ⟨3695216,3965766⟩,
  ⟨3695124,3965679⟩
]

theorem screenA148300Block05504_05536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05504 screenA148300Boundary05536 screenA148300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5504 screenA148300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05536_05568 : List CellEndpoint := [
  ⟨3695032,3965593⟩,
  ⟨3694940,3965507⟩,
  ⟨3694848,3965421⟩,
  ⟨3694756,3965335⟩,
  ⟨3694665,3965249⟩,
  ⟨3694573,3965163⟩,
  ⟨3694481,3965076⟩,
  ⟨3694389,3964990⟩,
  ⟨3694297,3964904⟩,
  ⟨3694205,3964818⟩,
  ⟨3694113,3964732⟩,
  ⟨3694022,3964646⟩,
  ⟨3693930,3964560⟩,
  ⟨3693838,3964474⟩,
  ⟨3693746,3964388⟩,
  ⟨3693655,3964302⟩,
  ⟨3693563,3964216⟩,
  ⟨3693471,3964130⟩,
  ⟨3693379,3964044⟩,
  ⟨3693288,3963959⟩,
  ⟨3693196,3963873⟩,
  ⟨3693104,3963787⟩,
  ⟨3693013,3963701⟩,
  ⟨3692921,3963615⟩,
  ⟨3692830,3963529⟩,
  ⟨3692738,3963443⟩,
  ⟨3692646,3963358⟩,
  ⟨3692555,3963272⟩,
  ⟨3692463,3963186⟩,
  ⟨3692372,3963100⟩,
  ⟨3692280,3963014⟩,
  ⟨3692189,3962929⟩
]

theorem screenA148300Block05536_05568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05536 screenA148300Boundary05568 screenA148300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5536 screenA148300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05568_05600 : List CellEndpoint := [
  ⟨3692097,3962843⟩,
  ⟨3692006,3962757⟩,
  ⟨3691914,3962672⟩,
  ⟨3691823,3962586⟩,
  ⟨3691731,3962500⟩,
  ⟨3691640,3962415⟩,
  ⟨3691548,3962329⟩,
  ⟨3691457,3962243⟩,
  ⟨3691366,3962158⟩,
  ⟨3691274,3962072⟩,
  ⟨3691183,3961986⟩,
  ⟨3691092,3961901⟩,
  ⟨3691000,3961815⟩,
  ⟨3690909,3961730⟩,
  ⟨3690818,3961644⟩,
  ⟨3690726,3961559⟩,
  ⟨3690635,3961473⟩,
  ⟨3690544,3961388⟩,
  ⟨3690453,3961302⟩,
  ⟨3690361,3961217⟩,
  ⟨3690270,3961131⟩,
  ⟨3690179,3961046⟩,
  ⟨3690088,3960960⟩,
  ⟨3689996,3960875⟩,
  ⟨3689905,3960790⟩,
  ⟨3689814,3960704⟩,
  ⟨3689723,3960619⟩,
  ⟨3689632,3960533⟩,
  ⟨3689541,3960448⟩,
  ⟨3689450,3960363⟩,
  ⟨3689359,3960277⟩,
  ⟨3689268,3960192⟩
]

theorem screenA148300Block05568_05600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05568 screenA148300Boundary05600 screenA148300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5568 screenA148300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05600_05632 : List CellEndpoint := [
  ⟨3689176,3960107⟩,
  ⟨3689085,3960022⟩,
  ⟨3688994,3959936⟩,
  ⟨3688903,3959851⟩,
  ⟨3688812,3959766⟩,
  ⟨3688721,3959681⟩,
  ⟨3688630,3959595⟩,
  ⟨3688540,3959510⟩,
  ⟨3688449,3959425⟩,
  ⟨3688358,3959340⟩,
  ⟨3688267,3959255⟩,
  ⟨3688176,3959170⟩,
  ⟨3688085,3959084⟩,
  ⟨3687994,3958999⟩,
  ⟨3687903,3958914⟩,
  ⟨3687812,3958829⟩,
  ⟨3687722,3958744⟩,
  ⟨3687631,3958659⟩,
  ⟨3687540,3958574⟩,
  ⟨3687449,3958489⟩,
  ⟨3687358,3958404⟩,
  ⟨3687268,3958319⟩,
  ⟨3687177,3958234⟩,
  ⟨3687086,3958149⟩,
  ⟨3686995,3958064⟩,
  ⟨3686905,3957979⟩,
  ⟨3686814,3957894⟩,
  ⟨3686723,3957809⟩,
  ⟨3686633,3957724⟩,
  ⟨3686542,3957639⟩,
  ⟨3686451,3957554⟩,
  ⟨3686361,3957469⟩
]

theorem screenA148300Block05600_05632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05600 screenA148300Boundary05632 screenA148300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5600 screenA148300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05120_05184 : List CellEndpoint := screenA148300Rows05120_05152++screenA148300Rows05152_05184
theorem screenA148300Block05120_05184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary05184 screenA148300Rows05120_05184 :=
  screenA148300Block05120_05152.append screenA148300Block05152_05184

def screenA148300Rows05184_05248 : List CellEndpoint := screenA148300Rows05184_05216++screenA148300Rows05216_05248
theorem screenA148300Block05184_05248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05184 screenA148300Boundary05248 screenA148300Rows05184_05248 :=
  screenA148300Block05184_05216.append screenA148300Block05216_05248

def screenA148300Rows05120_05248 : List CellEndpoint := screenA148300Rows05120_05184++screenA148300Rows05184_05248
theorem screenA148300Block05120_05248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary05248 screenA148300Rows05120_05248 :=
  screenA148300Block05120_05184.append screenA148300Block05184_05248

def screenA148300Rows05248_05312 : List CellEndpoint := screenA148300Rows05248_05280++screenA148300Rows05280_05312
theorem screenA148300Block05248_05312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05248 screenA148300Boundary05312 screenA148300Rows05248_05312 :=
  screenA148300Block05248_05280.append screenA148300Block05280_05312

def screenA148300Rows05312_05376 : List CellEndpoint := screenA148300Rows05312_05344++screenA148300Rows05344_05376
theorem screenA148300Block05312_05376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05312 screenA148300Boundary05376 screenA148300Rows05312_05376 :=
  screenA148300Block05312_05344.append screenA148300Block05344_05376

def screenA148300Rows05248_05376 : List CellEndpoint := screenA148300Rows05248_05312++screenA148300Rows05312_05376
theorem screenA148300Block05248_05376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05248 screenA148300Boundary05376 screenA148300Rows05248_05376 :=
  screenA148300Block05248_05312.append screenA148300Block05312_05376

def screenA148300Rows05120_05376 : List CellEndpoint := screenA148300Rows05120_05248++screenA148300Rows05248_05376
theorem screenA148300Block05120_05376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary05376 screenA148300Rows05120_05376 :=
  screenA148300Block05120_05248.append screenA148300Block05248_05376

def screenA148300Rows05376_05440 : List CellEndpoint := screenA148300Rows05376_05408++screenA148300Rows05408_05440
theorem screenA148300Block05376_05440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05376 screenA148300Boundary05440 screenA148300Rows05376_05440 :=
  screenA148300Block05376_05408.append screenA148300Block05408_05440

def screenA148300Rows05440_05504 : List CellEndpoint := screenA148300Rows05440_05472++screenA148300Rows05472_05504
theorem screenA148300Block05440_05504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05440 screenA148300Boundary05504 screenA148300Rows05440_05504 :=
  screenA148300Block05440_05472.append screenA148300Block05472_05504

def screenA148300Rows05376_05504 : List CellEndpoint := screenA148300Rows05376_05440++screenA148300Rows05440_05504
theorem screenA148300Block05376_05504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05376 screenA148300Boundary05504 screenA148300Rows05376_05504 :=
  screenA148300Block05376_05440.append screenA148300Block05440_05504

def screenA148300Rows05504_05568 : List CellEndpoint := screenA148300Rows05504_05536++screenA148300Rows05536_05568
theorem screenA148300Block05504_05568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05504 screenA148300Boundary05568 screenA148300Rows05504_05568 :=
  screenA148300Block05504_05536.append screenA148300Block05536_05568

def screenA148300Rows05568_05632 : List CellEndpoint := screenA148300Rows05568_05600++screenA148300Rows05600_05632
theorem screenA148300Block05568_05632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05568 screenA148300Boundary05632 screenA148300Rows05568_05632 :=
  screenA148300Block05568_05600.append screenA148300Block05600_05632

def screenA148300Rows05504_05632 : List CellEndpoint := screenA148300Rows05504_05568++screenA148300Rows05568_05632
theorem screenA148300Block05504_05632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05504 screenA148300Boundary05632 screenA148300Rows05504_05632 :=
  screenA148300Block05504_05568.append screenA148300Block05568_05632

def screenA148300Rows05376_05632 : List CellEndpoint := screenA148300Rows05376_05504++screenA148300Rows05504_05632
theorem screenA148300Block05376_05632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05376 screenA148300Boundary05632 screenA148300Rows05376_05632 :=
  screenA148300Block05376_05504.append screenA148300Block05504_05632

def screenA148300Rows05120_05632 : List CellEndpoint := screenA148300Rows05120_05376++screenA148300Rows05376_05632
theorem screenA148300Block05120_05632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary05632 screenA148300Rows05120_05632 :=
  screenA148300Block05120_05376.append screenA148300Block05376_05632

end V8.RealModel.ScreenGrid
