import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows09728_09760 : List CellEndpoint := [
  ⟨3380859,3674036⟩,
  ⟨3380802,3673983⟩,
  ⟨3380744,3673931⟩,
  ⟨3380687,3673878⟩,
  ⟨3380629,3673826⟩,
  ⟨3380571,3673773⟩,
  ⟨3380514,3673721⟩,
  ⟨3380456,3673669⟩,
  ⟨3380399,3673616⟩,
  ⟨3380341,3673564⟩,
  ⟨3380284,3673511⟩,
  ⟨3380226,3673459⟩,
  ⟨3380169,3673406⟩,
  ⟨3380111,3673354⟩,
  ⟨3380054,3673301⟩,
  ⟨3379996,3673249⟩,
  ⟨3379939,3673196⟩,
  ⟨3379881,3673144⟩,
  ⟨3379824,3673092⟩,
  ⟨3379767,3673039⟩,
  ⟨3379709,3672987⟩,
  ⟨3379652,3672934⟩,
  ⟨3379594,3672882⟩,
  ⟨3379537,3672830⟩,
  ⟨3379479,3672777⟩,
  ⟨3379422,3672725⟩,
  ⟨3379364,3672672⟩,
  ⟨3379307,3672620⟩,
  ⟨3379250,3672568⟩,
  ⟨3379192,3672515⟩,
  ⟨3379135,3672463⟩,
  ⟨3379077,3672411⟩
]

theorem screenA142000Block09728_09760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09728 screenA142000Boundary09760 screenA142000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9728 screenA142000Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09760_09792 : List CellEndpoint := [
  ⟨3379020,3672358⟩,
  ⟨3378963,3672306⟩,
  ⟨3378905,3672254⟩,
  ⟨3378848,3672201⟩,
  ⟨3378790,3672149⟩,
  ⟨3378733,3672097⟩,
  ⟨3378676,3672044⟩,
  ⟨3378618,3671992⟩,
  ⟨3378561,3671940⟩,
  ⟨3378504,3671887⟩,
  ⟨3378446,3671835⟩,
  ⟨3378389,3671783⟩,
  ⟨3378332,3671730⟩,
  ⟨3378274,3671678⟩,
  ⟨3378217,3671626⟩,
  ⟨3378160,3671574⟩,
  ⟨3378102,3671521⟩,
  ⟨3378045,3671469⟩,
  ⟨3377988,3671417⟩,
  ⟨3377930,3671364⟩,
  ⟨3377873,3671312⟩,
  ⟨3377816,3671260⟩,
  ⟨3377758,3671208⟩,
  ⟨3377701,3671155⟩,
  ⟨3377644,3671103⟩,
  ⟨3377587,3671051⟩,
  ⟨3377529,3670999⟩,
  ⟨3377472,3670946⟩,
  ⟨3377415,3670894⟩,
  ⟨3377357,3670842⟩,
  ⟨3377300,3670790⟩,
  ⟨3377243,3670738⟩
]

theorem screenA142000Block09760_09792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09760 screenA142000Boundary09792 screenA142000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9760 screenA142000Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09792_09824 : List CellEndpoint := [
  ⟨3377186,3670685⟩,
  ⟨3377128,3670633⟩,
  ⟨3377071,3670581⟩,
  ⟨3377014,3670529⟩,
  ⟨3376957,3670477⟩,
  ⟨3376899,3670424⟩,
  ⟨3376842,3670372⟩,
  ⟨3376785,3670320⟩,
  ⟨3376728,3670268⟩,
  ⟨3376671,3670216⟩,
  ⟨3376613,3670164⟩,
  ⟨3376556,3670111⟩,
  ⟨3376499,3670059⟩,
  ⟨3376442,3670007⟩,
  ⟨3376385,3669955⟩,
  ⟨3376328,3669903⟩,
  ⟨3376270,3669851⟩,
  ⟨3376213,3669799⟩,
  ⟨3376156,3669747⟩,
  ⟨3376099,3669694⟩,
  ⟨3376042,3669642⟩,
  ⟨3375985,3669590⟩,
  ⟨3375927,3669538⟩,
  ⟨3375870,3669486⟩,
  ⟨3375813,3669434⟩,
  ⟨3375756,3669382⟩,
  ⟨3375699,3669330⟩,
  ⟨3375642,3669278⟩,
  ⟨3375585,3669226⟩,
  ⟨3375527,3669174⟩,
  ⟨3375470,3669121⟩,
  ⟨3375413,3669069⟩
]

theorem screenA142000Block09792_09824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09792 screenA142000Boundary09824 screenA142000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9792 screenA142000Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09824_09856 : List CellEndpoint := [
  ⟨3375356,3669017⟩,
  ⟨3375299,3668965⟩,
  ⟨3375242,3668913⟩,
  ⟨3375185,3668861⟩,
  ⟨3375128,3668809⟩,
  ⟨3375071,3668757⟩,
  ⟨3375014,3668705⟩,
  ⟨3374957,3668653⟩,
  ⟨3374900,3668601⟩,
  ⟨3374842,3668549⟩,
  ⟨3374785,3668497⟩,
  ⟨3374728,3668445⟩,
  ⟨3374671,3668393⟩,
  ⟨3374614,3668341⟩,
  ⟨3374557,3668289⟩,
  ⟨3374500,3668237⟩,
  ⟨3374443,3668185⟩,
  ⟨3374386,3668133⟩,
  ⟨3374329,3668081⟩,
  ⟨3374272,3668029⟩,
  ⟨3374215,3667977⟩,
  ⟨3374158,3667925⟩,
  ⟨3374101,3667873⟩,
  ⟨3374044,3667821⟩,
  ⟨3373987,3667769⟩,
  ⟨3373930,3667717⟩,
  ⟨3373873,3667666⟩,
  ⟨3373816,3667614⟩,
  ⟨3373759,3667562⟩,
  ⟨3373702,3667510⟩,
  ⟨3373645,3667458⟩,
  ⟨3373588,3667406⟩
]

theorem screenA142000Block09824_09856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09824 screenA142000Boundary09856 screenA142000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9824 screenA142000Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09856_09888 : List CellEndpoint := [
  ⟨3373531,3667354⟩,
  ⟨3373474,3667302⟩,
  ⟨3373417,3667250⟩,
  ⟨3373361,3667198⟩,
  ⟨3373304,3667146⟩,
  ⟨3373247,3667095⟩,
  ⟨3373190,3667043⟩,
  ⟨3373133,3666991⟩,
  ⟨3373076,3666939⟩,
  ⟨3373019,3666887⟩,
  ⟨3372962,3666835⟩,
  ⟨3372905,3666783⟩,
  ⟨3372848,3666732⟩,
  ⟨3372791,3666680⟩,
  ⟨3372734,3666628⟩,
  ⟨3372678,3666576⟩,
  ⟨3372621,3666524⟩,
  ⟨3372564,3666472⟩,
  ⟨3372507,3666421⟩,
  ⟨3372450,3666369⟩,
  ⟨3372393,3666317⟩,
  ⟨3372336,3666265⟩,
  ⟨3372279,3666213⟩,
  ⟨3372223,3666161⟩,
  ⟨3372166,3666110⟩,
  ⟨3372109,3666058⟩,
  ⟨3372052,3666006⟩,
  ⟨3371995,3665954⟩,
  ⟨3371938,3665903⟩,
  ⟨3371882,3665851⟩,
  ⟨3371825,3665799⟩,
  ⟨3371768,3665747⟩
]

theorem screenA142000Block09856_09888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09856 screenA142000Boundary09888 screenA142000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9856 screenA142000Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09888_09920 : List CellEndpoint := [
  ⟨3371711,3665695⟩,
  ⟨3371654,3665644⟩,
  ⟨3371597,3665592⟩,
  ⟨3371541,3665540⟩,
  ⟨3371484,3665488⟩,
  ⟨3371427,3665437⟩,
  ⟨3371370,3665385⟩,
  ⟨3371314,3665333⟩,
  ⟨3371257,3665282⟩,
  ⟨3371200,3665230⟩,
  ⟨3371143,3665178⟩,
  ⟨3371086,3665126⟩,
  ⟨3371030,3665075⟩,
  ⟨3370973,3665023⟩,
  ⟨3370916,3664971⟩,
  ⟨3370859,3664920⟩,
  ⟨3370803,3664868⟩,
  ⟨3370746,3664816⟩,
  ⟨3370689,3664765⟩,
  ⟨3370633,3664713⟩,
  ⟨3370576,3664661⟩,
  ⟨3370519,3664610⟩,
  ⟨3370462,3664558⟩,
  ⟨3370406,3664506⟩,
  ⟨3370349,3664455⟩,
  ⟨3370292,3664403⟩,
  ⟨3370236,3664351⟩,
  ⟨3370179,3664300⟩,
  ⟨3370122,3664248⟩,
  ⟨3370066,3664196⟩,
  ⟨3370009,3664145⟩,
  ⟨3369952,3664093⟩
]

theorem screenA142000Block09888_09920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09888 screenA142000Boundary09920 screenA142000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9888 screenA142000Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09920_09952 : List CellEndpoint := [
  ⟨3369895,3664042⟩,
  ⟨3369839,3663990⟩,
  ⟨3369782,3663938⟩,
  ⟨3369726,3663887⟩,
  ⟨3369669,3663835⟩,
  ⟨3369612,3663784⟩,
  ⟨3369556,3663732⟩,
  ⟨3369499,3663680⟩,
  ⟨3369442,3663629⟩,
  ⟨3369386,3663577⟩,
  ⟨3369329,3663526⟩,
  ⟨3369272,3663474⟩,
  ⟨3369216,3663423⟩,
  ⟨3369159,3663371⟩,
  ⟨3369103,3663319⟩,
  ⟨3369046,3663268⟩,
  ⟨3368989,3663216⟩,
  ⟨3368933,3663165⟩,
  ⟨3368876,3663113⟩,
  ⟨3368820,3663062⟩,
  ⟨3368763,3663010⟩,
  ⟨3368707,3662959⟩,
  ⟨3368650,3662907⟩,
  ⟨3368593,3662856⟩,
  ⟨3368537,3662804⟩,
  ⟨3368480,3662753⟩,
  ⟨3368424,3662701⟩,
  ⟨3368367,3662650⟩,
  ⟨3368311,3662598⟩,
  ⟨3368254,3662547⟩,
  ⟨3368198,3662495⟩,
  ⟨3368141,3662444⟩
]

theorem screenA142000Block09920_09952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09920 screenA142000Boundary09952 screenA142000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9920 screenA142000Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09952_09984 : List CellEndpoint := [
  ⟨3368085,3662392⟩,
  ⟨3368028,3662341⟩,
  ⟨3367972,3662289⟩,
  ⟨3367915,3662238⟩,
  ⟨3367859,3662187⟩,
  ⟨3367802,3662135⟩,
  ⟨3367746,3662084⟩,
  ⟨3367689,3662032⟩,
  ⟨3367633,3661981⟩,
  ⟨3367576,3661929⟩,
  ⟨3367520,3661878⟩,
  ⟨3367463,3661827⟩,
  ⟨3367407,3661775⟩,
  ⟨3367350,3661724⟩,
  ⟨3367294,3661672⟩,
  ⟨3367237,3661621⟩,
  ⟨3367181,3661569⟩,
  ⟨3367124,3661518⟩,
  ⟨3367068,3661467⟩,
  ⟨3367012,3661415⟩,
  ⟨3366955,3661364⟩,
  ⟨3366899,3661313⟩,
  ⟨3366842,3661261⟩,
  ⟨3366786,3661210⟩,
  ⟨3366729,3661158⟩,
  ⟨3366673,3661107⟩,
  ⟨3366617,3661056⟩,
  ⟨3366560,3661004⟩,
  ⟨3366504,3660953⟩,
  ⟨3366447,3660902⟩,
  ⟨3366391,3660850⟩,
  ⟨3366335,3660799⟩
]

theorem screenA142000Block09952_09984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09952 screenA142000Boundary09984 screenA142000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9952 screenA142000Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09984_10016 : List CellEndpoint := [
  ⟨3366278,3660748⟩,
  ⟨3366222,3660696⟩,
  ⟨3366166,3660645⟩,
  ⟨3366109,3660594⟩,
  ⟨3366053,3660543⟩,
  ⟨3365996,3660491⟩,
  ⟨3365940,3660440⟩,
  ⟨3365884,3660389⟩,
  ⟨3365827,3660337⟩,
  ⟨3365771,3660286⟩,
  ⟨3365715,3660235⟩,
  ⟨3365658,3660184⟩,
  ⟨3365602,3660132⟩,
  ⟨3365546,3660081⟩,
  ⟨3365489,3660030⟩,
  ⟨3365433,3659978⟩,
  ⟨3365377,3659927⟩,
  ⟨3365321,3659876⟩,
  ⟨3365264,3659825⟩,
  ⟨3365208,3659773⟩,
  ⟨3365152,3659722⟩,
  ⟨3365095,3659671⟩,
  ⟨3365039,3659620⟩,
  ⟨3364983,3659569⟩,
  ⟨3364927,3659517⟩,
  ⟨3364870,3659466⟩,
  ⟨3364814,3659415⟩,
  ⟨3364758,3659364⟩,
  ⟨3364701,3659313⟩,
  ⟨3364645,3659261⟩,
  ⟨3364589,3659210⟩,
  ⟨3364533,3659159⟩
]

theorem screenA142000Block09984_10016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09984 screenA142000Boundary10016 screenA142000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9984 screenA142000Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10016_10048 : List CellEndpoint := [
  ⟨3364477,3659108⟩,
  ⟨3364420,3659057⟩,
  ⟨3364364,3659005⟩,
  ⟨3364308,3658954⟩,
  ⟨3364252,3658903⟩,
  ⟨3364195,3658852⟩,
  ⟨3364139,3658801⟩,
  ⟨3364083,3658750⟩,
  ⟨3364027,3658699⟩,
  ⟨3363971,3658647⟩,
  ⟨3363914,3658596⟩,
  ⟨3363858,3658545⟩,
  ⟨3363802,3658494⟩,
  ⟨3363746,3658443⟩,
  ⟨3363690,3658392⟩,
  ⟨3363633,3658341⟩,
  ⟨3363577,3658290⟩,
  ⟨3363521,3658238⟩,
  ⟨3363465,3658187⟩,
  ⟨3363409,3658136⟩,
  ⟨3363353,3658085⟩,
  ⟨3363296,3658034⟩,
  ⟨3363240,3657983⟩,
  ⟨3363184,3657932⟩,
  ⟨3363128,3657881⟩,
  ⟨3363072,3657830⟩,
  ⟨3363016,3657779⟩,
  ⟨3362960,3657728⟩,
  ⟨3362904,3657677⟩,
  ⟨3362847,3657626⟩,
  ⟨3362791,3657574⟩,
  ⟨3362735,3657523⟩
]

theorem screenA142000Block10016_10048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10016 screenA142000Boundary10048 screenA142000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10016 screenA142000Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10048_10080 : List CellEndpoint := [
  ⟨3362679,3657472⟩,
  ⟨3362623,3657421⟩,
  ⟨3362567,3657370⟩,
  ⟨3362511,3657319⟩,
  ⟨3362455,3657268⟩,
  ⟨3362399,3657217⟩,
  ⟨3362343,3657166⟩,
  ⟨3362287,3657115⟩,
  ⟨3362231,3657064⟩,
  ⟨3362175,3657013⟩,
  ⟨3362119,3656962⟩,
  ⟨3362062,3656911⟩,
  ⟨3362006,3656860⟩,
  ⟨3361950,3656809⟩,
  ⟨3361894,3656758⟩,
  ⟨3361838,3656707⟩,
  ⟨3361782,3656656⟩,
  ⟨3361726,3656605⟩,
  ⟨3361670,3656554⟩,
  ⟨3361614,3656504⟩,
  ⟨3361558,3656453⟩,
  ⟨3361502,3656402⟩,
  ⟨3361446,3656351⟩,
  ⟨3361390,3656300⟩,
  ⟨3361334,3656249⟩,
  ⟨3361278,3656198⟩,
  ⟨3361222,3656147⟩,
  ⟨3361166,3656096⟩,
  ⟨3361110,3656045⟩,
  ⟨3361054,3655994⟩,
  ⟨3360998,3655943⟩,
  ⟨3360942,3655892⟩
]

theorem screenA142000Block10048_10080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10048 screenA142000Boundary10080 screenA142000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10048 screenA142000Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10080_10112 : List CellEndpoint := [
  ⟨3360886,3655842⟩,
  ⟨3360831,3655791⟩,
  ⟨3360775,3655740⟩,
  ⟨3360719,3655689⟩,
  ⟨3360663,3655638⟩,
  ⟨3360607,3655587⟩,
  ⟨3360551,3655536⟩,
  ⟨3360495,3655485⟩,
  ⟨3360439,3655435⟩,
  ⟨3360383,3655384⟩,
  ⟨3360327,3655333⟩,
  ⟨3360271,3655282⟩,
  ⟨3360215,3655231⟩,
  ⟨3360159,3655180⟩,
  ⟨3360103,3655129⟩,
  ⟨3360048,3655079⟩,
  ⟨3359992,3655028⟩,
  ⟨3359936,3654977⟩,
  ⟨3359880,3654926⟩,
  ⟨3359824,3654875⟩,
  ⟨3359768,3654825⟩,
  ⟨3359712,3654774⟩,
  ⟨3359656,3654723⟩,
  ⟨3359601,3654672⟩,
  ⟨3359545,3654621⟩,
  ⟨3359489,3654571⟩,
  ⟨3359433,3654520⟩,
  ⟨3359377,3654469⟩,
  ⟨3359321,3654418⟩,
  ⟨3359266,3654368⟩,
  ⟨3359210,3654317⟩,
  ⟨3359154,3654266⟩
]

theorem screenA142000Block10080_10112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10080 screenA142000Boundary10112 screenA142000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10080 screenA142000Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10112_10144 : List CellEndpoint := [
  ⟨3359098,3654215⟩,
  ⟨3359042,3654164⟩,
  ⟨3358986,3654114⟩,
  ⟨3358931,3654063⟩,
  ⟨3358875,3654012⟩,
  ⟨3358819,3653962⟩,
  ⟨3358763,3653911⟩,
  ⟨3358707,3653860⟩,
  ⟨3358652,3653809⟩,
  ⟨3358596,3653759⟩,
  ⟨3358540,3653708⟩,
  ⟨3358484,3653657⟩,
  ⟨3358429,3653607⟩,
  ⟨3358373,3653556⟩,
  ⟨3358317,3653505⟩,
  ⟨3358261,3653454⟩,
  ⟨3358206,3653404⟩,
  ⟨3358150,3653353⟩,
  ⟨3358094,3653302⟩,
  ⟨3358038,3653252⟩,
  ⟨3357983,3653201⟩,
  ⟨3357927,3653150⟩,
  ⟨3357871,3653100⟩,
  ⟨3357815,3653049⟩,
  ⟨3357760,3652998⟩,
  ⟨3357704,3652948⟩,
  ⟨3357648,3652897⟩,
  ⟨3357593,3652847⟩,
  ⟨3357537,3652796⟩,
  ⟨3357481,3652745⟩,
  ⟨3357426,3652695⟩,
  ⟨3357370,3652644⟩
]

theorem screenA142000Block10112_10144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10112 screenA142000Boundary10144 screenA142000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10112 screenA142000Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10144_10176 : List CellEndpoint := [
  ⟨3357314,3652593⟩,
  ⟨3357259,3652543⟩,
  ⟨3357203,3652492⟩,
  ⟨3357147,3652442⟩,
  ⟨3357092,3652391⟩,
  ⟨3357036,3652340⟩,
  ⟨3356980,3652290⟩,
  ⟨3356925,3652239⟩,
  ⟨3356869,3652189⟩,
  ⟨3356813,3652138⟩,
  ⟨3356758,3652088⟩,
  ⟨3356702,3652037⟩,
  ⟨3356646,3651986⟩,
  ⟨3356591,3651936⟩,
  ⟨3356535,3651885⟩,
  ⟨3356480,3651835⟩,
  ⟨3356424,3651784⟩,
  ⟨3356368,3651734⟩,
  ⟨3356313,3651683⟩,
  ⟨3356257,3651633⟩,
  ⟨3356202,3651582⟩,
  ⟨3356146,3651532⟩,
  ⟨3356090,3651481⟩,
  ⟨3356035,3651431⟩,
  ⟨3355979,3651380⟩,
  ⟨3355924,3651330⟩,
  ⟨3355868,3651279⟩,
  ⟨3355813,3651229⟩,
  ⟨3355757,3651178⟩,
  ⟨3355701,3651128⟩,
  ⟨3355646,3651077⟩,
  ⟨3355590,3651027⟩
]

theorem screenA142000Block10144_10176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10144 screenA142000Boundary10176 screenA142000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10144 screenA142000Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10176_10208 : List CellEndpoint := [
  ⟨3355535,3650976⟩,
  ⟨3355479,3650926⟩,
  ⟨3355424,3650875⟩,
  ⟨3355368,3650825⟩,
  ⟨3355313,3650774⟩,
  ⟨3355257,3650724⟩,
  ⟨3355202,3650673⟩,
  ⟨3355146,3650623⟩,
  ⟨3355091,3650572⟩,
  ⟨3355035,3650522⟩,
  ⟨3354980,3650472⟩,
  ⟨3354924,3650421⟩,
  ⟨3354869,3650371⟩,
  ⟨3354813,3650320⟩,
  ⟨3354758,3650270⟩,
  ⟨3354702,3650219⟩,
  ⟨3354647,3650169⟩,
  ⟨3354591,3650119⟩,
  ⟨3354536,3650068⟩,
  ⟨3354480,3650018⟩,
  ⟨3354425,3649968⟩,
  ⟨3354369,3649917⟩,
  ⟨3354314,3649867⟩,
  ⟨3354259,3649816⟩,
  ⟨3354203,3649766⟩,
  ⟨3354148,3649716⟩,
  ⟨3354092,3649665⟩,
  ⟨3354037,3649615⟩,
  ⟨3353981,3649565⟩,
  ⟨3353926,3649514⟩,
  ⟨3353871,3649464⟩,
  ⟨3353815,3649414⟩
]

theorem screenA142000Block10176_10208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10176 screenA142000Boundary10208 screenA142000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10176 screenA142000Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10208_10240 : List CellEndpoint := [
  ⟨3353760,3649363⟩,
  ⟨3353704,3649313⟩,
  ⟨3353649,3649263⟩,
  ⟨3353594,3649212⟩,
  ⟨3353538,3649162⟩,
  ⟨3353483,3649112⟩,
  ⟨3353427,3649061⟩,
  ⟨3353372,3649011⟩,
  ⟨3353317,3648961⟩,
  ⟨3353261,3648910⟩,
  ⟨3353206,3648860⟩,
  ⟨3353151,3648810⟩,
  ⟨3353095,3648760⟩,
  ⟨3353040,3648709⟩,
  ⟨3352984,3648659⟩,
  ⟨3352929,3648609⟩,
  ⟨3352874,3648558⟩,
  ⟨3352818,3648508⟩,
  ⟨3352763,3648458⟩,
  ⟨3352708,3648408⟩,
  ⟨3352652,3648357⟩,
  ⟨3352597,3648307⟩,
  ⟨3352542,3648257⟩,
  ⟨3352486,3648207⟩,
  ⟨3352431,3648156⟩,
  ⟨3352376,3648106⟩,
  ⟨3352321,3648056⟩,
  ⟨3352265,3648006⟩,
  ⟨3352210,3647956⟩,
  ⟨3352155,3647905⟩,
  ⟨3352099,3647855⟩,
  ⟨3352044,3647805⟩
]

theorem screenA142000Block10208_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10208 screenA142000Boundary10240 screenA142000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10208 screenA142000Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09728_09792 : List CellEndpoint := screenA142000Rows09728_09760++screenA142000Rows09760_09792
theorem screenA142000Block09728_09792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09728 screenA142000Boundary09792 screenA142000Rows09728_09792 :=
  screenA142000Block09728_09760.append screenA142000Block09760_09792

def screenA142000Rows09792_09856 : List CellEndpoint := screenA142000Rows09792_09824++screenA142000Rows09824_09856
theorem screenA142000Block09792_09856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09792 screenA142000Boundary09856 screenA142000Rows09792_09856 :=
  screenA142000Block09792_09824.append screenA142000Block09824_09856

def screenA142000Rows09728_09856 : List CellEndpoint := screenA142000Rows09728_09792++screenA142000Rows09792_09856
theorem screenA142000Block09728_09856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09728 screenA142000Boundary09856 screenA142000Rows09728_09856 :=
  screenA142000Block09728_09792.append screenA142000Block09792_09856

def screenA142000Rows09856_09920 : List CellEndpoint := screenA142000Rows09856_09888++screenA142000Rows09888_09920
theorem screenA142000Block09856_09920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09856 screenA142000Boundary09920 screenA142000Rows09856_09920 :=
  screenA142000Block09856_09888.append screenA142000Block09888_09920

def screenA142000Rows09920_09984 : List CellEndpoint := screenA142000Rows09920_09952++screenA142000Rows09952_09984
theorem screenA142000Block09920_09984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09920 screenA142000Boundary09984 screenA142000Rows09920_09984 :=
  screenA142000Block09920_09952.append screenA142000Block09952_09984

def screenA142000Rows09856_09984 : List CellEndpoint := screenA142000Rows09856_09920++screenA142000Rows09920_09984
theorem screenA142000Block09856_09984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09856 screenA142000Boundary09984 screenA142000Rows09856_09984 :=
  screenA142000Block09856_09920.append screenA142000Block09920_09984

def screenA142000Rows09728_09984 : List CellEndpoint := screenA142000Rows09728_09856++screenA142000Rows09856_09984
theorem screenA142000Block09728_09984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09728 screenA142000Boundary09984 screenA142000Rows09728_09984 :=
  screenA142000Block09728_09856.append screenA142000Block09856_09984

def screenA142000Rows09984_10048 : List CellEndpoint := screenA142000Rows09984_10016++screenA142000Rows10016_10048
theorem screenA142000Block09984_10048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09984 screenA142000Boundary10048 screenA142000Rows09984_10048 :=
  screenA142000Block09984_10016.append screenA142000Block10016_10048

def screenA142000Rows10048_10112 : List CellEndpoint := screenA142000Rows10048_10080++screenA142000Rows10080_10112
theorem screenA142000Block10048_10112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10048 screenA142000Boundary10112 screenA142000Rows10048_10112 :=
  screenA142000Block10048_10080.append screenA142000Block10080_10112

def screenA142000Rows09984_10112 : List CellEndpoint := screenA142000Rows09984_10048++screenA142000Rows10048_10112
theorem screenA142000Block09984_10112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09984 screenA142000Boundary10112 screenA142000Rows09984_10112 :=
  screenA142000Block09984_10048.append screenA142000Block10048_10112

def screenA142000Rows10112_10176 : List CellEndpoint := screenA142000Rows10112_10144++screenA142000Rows10144_10176
theorem screenA142000Block10112_10176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10112 screenA142000Boundary10176 screenA142000Rows10112_10176 :=
  screenA142000Block10112_10144.append screenA142000Block10144_10176

def screenA142000Rows10176_10240 : List CellEndpoint := screenA142000Rows10176_10208++screenA142000Rows10208_10240
theorem screenA142000Block10176_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10176 screenA142000Boundary10240 screenA142000Rows10176_10240 :=
  screenA142000Block10176_10208.append screenA142000Block10208_10240

def screenA142000Rows10112_10240 : List CellEndpoint := screenA142000Rows10112_10176++screenA142000Rows10176_10240
theorem screenA142000Block10112_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10112 screenA142000Boundary10240 screenA142000Rows10112_10240 :=
  screenA142000Block10112_10176.append screenA142000Block10176_10240

def screenA142000Rows09984_10240 : List CellEndpoint := screenA142000Rows09984_10112++screenA142000Rows10112_10240
theorem screenA142000Block09984_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09984 screenA142000Boundary10240 screenA142000Rows09984_10240 :=
  screenA142000Block09984_10112.append screenA142000Block10112_10240

def screenA142000Rows09728_10240 : List CellEndpoint := screenA142000Rows09728_09984++screenA142000Rows09984_10240
theorem screenA142000Block09728_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09728 screenA142000Boundary10240 screenA142000Rows09728_10240 :=
  screenA142000Block09728_09984.append screenA142000Block09984_10240

end V8.RealModel.ScreenGrid
