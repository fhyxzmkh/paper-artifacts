import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows10240_10272 : List CellEndpoint := [
  ⟨3380794,3674983⟩,
  ⟨3380739,3674933⟩,
  ⟨3380684,3674883⟩,
  ⟨3380629,3674833⟩,
  ⟨3380574,3674783⟩,
  ⟨3380519,3674733⟩,
  ⟨3380464,3674684⟩,
  ⟨3380409,3674634⟩,
  ⟨3380354,3674584⟩,
  ⟨3380299,3674534⟩,
  ⟨3380244,3674484⟩,
  ⟨3380189,3674434⟩,
  ⟨3380134,3674385⟩,
  ⟨3380079,3674335⟩,
  ⟨3380024,3674285⟩,
  ⟨3379969,3674235⟩,
  ⟨3379915,3674185⟩,
  ⟨3379860,3674136⟩,
  ⟨3379805,3674086⟩,
  ⟨3379750,3674036⟩,
  ⟨3379695,3673986⟩,
  ⟨3379640,3673937⟩,
  ⟨3379585,3673887⟩,
  ⟨3379530,3673837⟩,
  ⟨3379475,3673787⟩,
  ⟨3379420,3673737⟩,
  ⟨3379365,3673688⟩,
  ⟨3379311,3673638⟩,
  ⟨3379256,3673588⟩,
  ⟨3379201,3673538⟩,
  ⟨3379146,3673489⟩,
  ⟨3379091,3673439⟩
]

theorem screenA156000Block10240_10272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary10272 screenA156000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10240 screenA156000Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10272_10304 : List CellEndpoint := [
  ⟨3379036,3673389⟩,
  ⟨3378981,3673339⟩,
  ⟨3378927,3673290⟩,
  ⟨3378872,3673240⟩,
  ⟨3378817,3673190⟩,
  ⟨3378762,3673141⟩,
  ⟨3378707,3673091⟩,
  ⟨3378652,3673041⟩,
  ⟨3378597,3672992⟩,
  ⟨3378543,3672942⟩,
  ⟨3378488,3672892⟩,
  ⟨3378433,3672842⟩,
  ⟨3378378,3672793⟩,
  ⟨3378323,3672743⟩,
  ⟨3378269,3672693⟩,
  ⟨3378214,3672644⟩,
  ⟨3378159,3672594⟩,
  ⟨3378104,3672544⟩,
  ⟨3378049,3672495⟩,
  ⟨3377995,3672445⟩,
  ⟨3377940,3672395⟩,
  ⟨3377885,3672346⟩,
  ⟨3377830,3672296⟩,
  ⟨3377776,3672247⟩,
  ⟨3377721,3672197⟩,
  ⟨3377666,3672147⟩,
  ⟨3377611,3672098⟩,
  ⟨3377556,3672048⟩,
  ⟨3377502,3671998⟩,
  ⟨3377447,3671949⟩,
  ⟨3377392,3671899⟩,
  ⟨3377338,3671850⟩
]

theorem screenA156000Block10272_10304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10272 screenA156000Boundary10304 screenA156000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10272 screenA156000Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10304_10336 : List CellEndpoint := [
  ⟨3377283,3671800⟩,
  ⟨3377228,3671750⟩,
  ⟨3377173,3671701⟩,
  ⟨3377119,3671651⟩,
  ⟨3377064,3671602⟩,
  ⟨3377009,3671552⟩,
  ⟨3376955,3671503⟩,
  ⟨3376900,3671453⟩,
  ⟨3376845,3671403⟩,
  ⟨3376790,3671354⟩,
  ⟨3376736,3671304⟩,
  ⟨3376681,3671255⟩,
  ⟨3376626,3671205⟩,
  ⟨3376572,3671156⟩,
  ⟨3376517,3671106⟩,
  ⟨3376462,3671057⟩,
  ⟨3376408,3671007⟩,
  ⟨3376353,3670958⟩,
  ⟨3376298,3670908⟩,
  ⟨3376244,3670859⟩,
  ⟨3376189,3670809⟩,
  ⟨3376134,3670759⟩,
  ⟨3376080,3670710⟩,
  ⟨3376025,3670660⟩,
  ⟨3375971,3670611⟩,
  ⟨3375916,3670561⟩,
  ⟨3375861,3670512⟩,
  ⟨3375807,3670463⟩,
  ⟨3375752,3670413⟩,
  ⟨3375697,3670364⟩,
  ⟨3375643,3670314⟩,
  ⟨3375588,3670265⟩
]

theorem screenA156000Block10304_10336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10304 screenA156000Boundary10336 screenA156000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10304 screenA156000Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10336_10368 : List CellEndpoint := [
  ⟨3375534,3670215⟩,
  ⟨3375479,3670166⟩,
  ⟨3375424,3670116⟩,
  ⟨3375370,3670067⟩,
  ⟨3375315,3670017⟩,
  ⟨3375261,3669968⟩,
  ⟨3375206,3669918⟩,
  ⟨3375152,3669869⟩,
  ⟨3375097,3669820⟩,
  ⟨3375042,3669770⟩,
  ⟨3374988,3669721⟩,
  ⟨3374933,3669671⟩,
  ⟨3374879,3669622⟩,
  ⟨3374824,3669573⟩,
  ⟨3374770,3669523⟩,
  ⟨3374715,3669474⟩,
  ⟨3374660,3669424⟩,
  ⟨3374606,3669375⟩,
  ⟨3374551,3669326⟩,
  ⟨3374497,3669276⟩,
  ⟨3374442,3669227⟩,
  ⟨3374388,3669177⟩,
  ⟨3374333,3669128⟩,
  ⟨3374279,3669079⟩,
  ⟨3374224,3669029⟩,
  ⟨3374170,3668980⟩,
  ⟨3374115,3668931⟩,
  ⟨3374061,3668881⟩,
  ⟨3374006,3668832⟩,
  ⟨3373952,3668783⟩,
  ⟨3373897,3668733⟩,
  ⟨3373843,3668684⟩
]

theorem screenA156000Block10336_10368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10336 screenA156000Boundary10368 screenA156000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10336 screenA156000Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10368_10400 : List CellEndpoint := [
  ⟨3373788,3668635⟩,
  ⟨3373734,3668585⟩,
  ⟨3373680,3668536⟩,
  ⟨3373625,3668487⟩,
  ⟨3373571,3668437⟩,
  ⟨3373516,3668388⟩,
  ⟨3373462,3668339⟩,
  ⟨3373407,3668289⟩,
  ⟨3373353,3668240⟩,
  ⟨3373298,3668191⟩,
  ⟨3373244,3668142⟩,
  ⟨3373190,3668092⟩,
  ⟨3373135,3668043⟩,
  ⟨3373081,3667994⟩,
  ⟨3373026,3667944⟩,
  ⟨3372972,3667895⟩,
  ⟨3372918,3667846⟩,
  ⟨3372863,3667797⟩,
  ⟨3372809,3667747⟩,
  ⟨3372754,3667698⟩,
  ⟨3372700,3667649⟩,
  ⟨3372646,3667600⟩,
  ⟨3372591,3667550⟩,
  ⟨3372537,3667501⟩,
  ⟨3372483,3667452⟩,
  ⟨3372428,3667403⟩,
  ⟨3372374,3667354⟩,
  ⟨3372319,3667304⟩,
  ⟨3372265,3667255⟩,
  ⟨3372211,3667206⟩,
  ⟨3372156,3667157⟩,
  ⟨3372102,3667108⟩
]

theorem screenA156000Block10368_10400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10368 screenA156000Boundary10400 screenA156000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10368 screenA156000Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10400_10432 : List CellEndpoint := [
  ⟨3372048,3667058⟩,
  ⟨3371993,3667009⟩,
  ⟨3371939,3666960⟩,
  ⟨3371885,3666911⟩,
  ⟨3371830,3666862⟩,
  ⟨3371776,3666812⟩,
  ⟨3371722,3666763⟩,
  ⟨3371668,3666714⟩,
  ⟨3371613,3666665⟩,
  ⟨3371559,3666616⟩,
  ⟨3371505,3666567⟩,
  ⟨3371450,3666517⟩,
  ⟨3371396,3666468⟩,
  ⟨3371342,3666419⟩,
  ⟨3371287,3666370⟩,
  ⟨3371233,3666321⟩,
  ⟨3371179,3666272⟩,
  ⟨3371125,3666223⟩,
  ⟨3371070,3666174⟩,
  ⟨3371016,3666124⟩,
  ⟨3370962,3666075⟩,
  ⟨3370908,3666026⟩,
  ⟨3370853,3665977⟩,
  ⟨3370799,3665928⟩,
  ⟨3370745,3665879⟩,
  ⟨3370691,3665830⟩,
  ⟨3370636,3665781⟩,
  ⟨3370582,3665732⟩,
  ⟨3370528,3665683⟩,
  ⟨3370474,3665633⟩,
  ⟨3370420,3665584⟩,
  ⟨3370365,3665535⟩
]

theorem screenA156000Block10400_10432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10400 screenA156000Boundary10432 screenA156000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10400 screenA156000Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10432_10464 : List CellEndpoint := [
  ⟨3370311,3665486⟩,
  ⟨3370257,3665437⟩,
  ⟨3370203,3665388⟩,
  ⟨3370148,3665339⟩,
  ⟨3370094,3665290⟩,
  ⟨3370040,3665241⟩,
  ⟨3369986,3665192⟩,
  ⟨3369932,3665143⟩,
  ⟨3369878,3665094⟩,
  ⟨3369823,3665045⟩,
  ⟨3369769,3664996⟩,
  ⟨3369715,3664947⟩,
  ⟨3369661,3664898⟩,
  ⟨3369607,3664849⟩,
  ⟨3369553,3664800⟩,
  ⟨3369498,3664751⟩,
  ⟨3369444,3664702⟩,
  ⟨3369390,3664653⟩,
  ⟨3369336,3664604⟩,
  ⟨3369282,3664555⟩,
  ⟨3369228,3664506⟩,
  ⟨3369174,3664457⟩,
  ⟨3369119,3664408⟩,
  ⟨3369065,3664359⟩,
  ⟨3369011,3664310⟩,
  ⟨3368957,3664261⟩,
  ⟨3368903,3664212⟩,
  ⟨3368849,3664163⟩,
  ⟨3368795,3664114⟩,
  ⟨3368741,3664065⟩,
  ⟨3368687,3664016⟩,
  ⟨3368633,3663967⟩
]

theorem screenA156000Block10432_10464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10432 screenA156000Boundary10464 screenA156000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10432 screenA156000Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10464_10496 : List CellEndpoint := [
  ⟨3368579,3663918⟩,
  ⟨3368524,3663869⟩,
  ⟨3368470,3663821⟩,
  ⟨3368416,3663772⟩,
  ⟨3368362,3663723⟩,
  ⟨3368308,3663674⟩,
  ⟨3368254,3663625⟩,
  ⟨3368200,3663576⟩,
  ⟨3368146,3663527⟩,
  ⟨3368092,3663478⟩,
  ⟨3368038,3663429⟩,
  ⟨3367984,3663380⟩,
  ⟨3367930,3663332⟩,
  ⟨3367876,3663283⟩,
  ⟨3367822,3663234⟩,
  ⟨3367768,3663185⟩,
  ⟨3367714,3663136⟩,
  ⟨3367660,3663087⟩,
  ⟨3367606,3663038⟩,
  ⟨3367552,3662989⟩,
  ⟨3367498,3662941⟩,
  ⟨3367444,3662892⟩,
  ⟨3367390,3662843⟩,
  ⟨3367336,3662794⟩,
  ⟨3367282,3662745⟩,
  ⟨3367228,3662696⟩,
  ⟨3367174,3662648⟩,
  ⟨3367120,3662599⟩,
  ⟨3367066,3662550⟩,
  ⟨3367012,3662501⟩,
  ⟨3366958,3662452⟩,
  ⟨3366904,3662404⟩
]

theorem screenA156000Block10464_10496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10464 screenA156000Boundary10496 screenA156000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10464 screenA156000Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10496_10528 : List CellEndpoint := [
  ⟨3366850,3662355⟩,
  ⟨3366796,3662306⟩,
  ⟨3366742,3662257⟩,
  ⟨3366688,3662208⟩,
  ⟨3366634,3662160⟩,
  ⟨3366580,3662111⟩,
  ⟨3366527,3662062⟩,
  ⟨3366473,3662013⟩,
  ⟨3366419,3661965⟩,
  ⟨3366365,3661916⟩,
  ⟨3366311,3661867⟩,
  ⟨3366257,3661818⟩,
  ⟨3366203,3661769⟩,
  ⟨3366149,3661721⟩,
  ⟨3366095,3661672⟩,
  ⟨3366041,3661623⟩,
  ⟨3365988,3661575⟩,
  ⟨3365934,3661526⟩,
  ⟨3365880,3661477⟩,
  ⟨3365826,3661428⟩,
  ⟨3365772,3661380⟩,
  ⟨3365718,3661331⟩,
  ⟨3365664,3661282⟩,
  ⟨3365610,3661233⟩,
  ⟨3365557,3661185⟩,
  ⟨3365503,3661136⟩,
  ⟨3365449,3661087⟩,
  ⟨3365395,3661039⟩,
  ⟨3365341,3660990⟩,
  ⟨3365287,3660941⟩,
  ⟨3365234,3660893⟩,
  ⟨3365180,3660844⟩
]

theorem screenA156000Block10496_10528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10496 screenA156000Boundary10528 screenA156000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10496 screenA156000Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10528_10560 : List CellEndpoint := [
  ⟨3365126,3660795⟩,
  ⟨3365072,3660747⟩,
  ⟨3365018,3660698⟩,
  ⟨3364964,3660649⟩,
  ⟨3364911,3660601⟩,
  ⟨3364857,3660552⟩,
  ⟨3364803,3660503⟩,
  ⟨3364749,3660455⟩,
  ⟨3364695,3660406⟩,
  ⟨3364642,3660357⟩,
  ⟨3364588,3660309⟩,
  ⟨3364534,3660260⟩,
  ⟨3364480,3660212⟩,
  ⟨3364426,3660163⟩,
  ⟨3364373,3660114⟩,
  ⟨3364319,3660066⟩,
  ⟨3364265,3660017⟩,
  ⟨3364211,3659969⟩,
  ⟨3364158,3659920⟩,
  ⟨3364104,3659871⟩,
  ⟨3364050,3659823⟩,
  ⟨3363996,3659774⟩,
  ⟨3363943,3659726⟩,
  ⟨3363889,3659677⟩,
  ⟨3363835,3659628⟩,
  ⟨3363781,3659580⟩,
  ⟨3363728,3659531⟩,
  ⟨3363674,3659483⟩,
  ⟨3363620,3659434⟩,
  ⟨3363567,3659386⟩,
  ⟨3363513,3659337⟩,
  ⟨3363459,3659289⟩
]

theorem screenA156000Block10528_10560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10528 screenA156000Boundary10560 screenA156000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10528 screenA156000Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10560_10592 : List CellEndpoint := [
  ⟨3363405,3659240⟩,
  ⟨3363352,3659191⟩,
  ⟨3363298,3659143⟩,
  ⟨3363244,3659094⟩,
  ⟨3363191,3659046⟩,
  ⟨3363137,3658997⟩,
  ⟨3363083,3658949⟩,
  ⟨3363030,3658900⟩,
  ⟨3362976,3658852⟩,
  ⟨3362922,3658803⟩,
  ⟨3362869,3658755⟩,
  ⟨3362815,3658706⟩,
  ⟨3362761,3658658⟩,
  ⟨3362708,3658609⟩,
  ⟨3362654,3658561⟩,
  ⟨3362601,3658512⟩,
  ⟨3362547,3658464⟩,
  ⟨3362493,3658415⟩,
  ⟨3362440,3658367⟩,
  ⟨3362386,3658318⟩,
  ⟨3362332,3658270⟩,
  ⟨3362279,3658222⟩,
  ⟨3362225,3658173⟩,
  ⟨3362172,3658125⟩,
  ⟨3362118,3658076⟩,
  ⟨3362064,3658028⟩,
  ⟨3362011,3657979⟩,
  ⟨3361957,3657931⟩,
  ⟨3361904,3657882⟩,
  ⟨3361850,3657834⟩,
  ⟨3361797,3657786⟩,
  ⟨3361743,3657737⟩
]

theorem screenA156000Block10560_10592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10560 screenA156000Boundary10592 screenA156000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10560 screenA156000Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10592_10624 : List CellEndpoint := [
  ⟨3361689,3657689⟩,
  ⟨3361636,3657640⟩,
  ⟨3361582,3657592⟩,
  ⟨3361529,3657544⟩,
  ⟨3361475,3657495⟩,
  ⟨3361422,3657447⟩,
  ⟨3361368,3657398⟩,
  ⟨3361315,3657350⟩,
  ⟨3361261,3657302⟩,
  ⟨3361208,3657253⟩,
  ⟨3361154,3657205⟩,
  ⟨3361100,3657156⟩,
  ⟨3361047,3657108⟩,
  ⟨3360993,3657060⟩,
  ⟨3360940,3657011⟩,
  ⟨3360886,3656963⟩,
  ⟨3360833,3656915⟩,
  ⟨3360779,3656866⟩,
  ⟨3360726,3656818⟩,
  ⟨3360672,3656770⟩,
  ⟨3360619,3656721⟩,
  ⟨3360565,3656673⟩,
  ⟨3360512,3656625⟩,
  ⟨3360458,3656576⟩,
  ⟨3360405,3656528⟩,
  ⟨3360352,3656480⟩,
  ⟨3360298,3656431⟩,
  ⟨3360245,3656383⟩,
  ⟨3360191,3656335⟩,
  ⟨3360138,3656287⟩,
  ⟨3360084,3656238⟩,
  ⟨3360031,3656190⟩
]

theorem screenA156000Block10592_10624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10592 screenA156000Boundary10624 screenA156000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10592 screenA156000Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10624_10656 : List CellEndpoint := [
  ⟨3359977,3656142⟩,
  ⟨3359924,3656093⟩,
  ⟨3359870,3656045⟩,
  ⟨3359817,3655997⟩,
  ⟨3359764,3655949⟩,
  ⟨3359710,3655900⟩,
  ⟨3359657,3655852⟩,
  ⟨3359603,3655804⟩,
  ⟨3359550,3655756⟩,
  ⟨3359496,3655707⟩,
  ⟨3359443,3655659⟩,
  ⟨3359390,3655611⟩,
  ⟨3359336,3655563⟩,
  ⟨3359283,3655514⟩,
  ⟨3359229,3655466⟩,
  ⟨3359176,3655418⟩,
  ⟨3359123,3655370⟩,
  ⟨3359069,3655321⟩,
  ⟨3359016,3655273⟩,
  ⟨3358963,3655225⟩,
  ⟨3358909,3655177⟩,
  ⟨3358856,3655129⟩,
  ⟨3358802,3655080⟩,
  ⟨3358749,3655032⟩,
  ⟨3358696,3654984⟩,
  ⟨3358642,3654936⟩,
  ⟨3358589,3654888⟩,
  ⟨3358536,3654839⟩,
  ⟨3358482,3654791⟩,
  ⟨3358429,3654743⟩,
  ⟨3358376,3654695⟩,
  ⟨3358322,3654647⟩
]

theorem screenA156000Block10624_10656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10624 screenA156000Boundary10656 screenA156000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10624 screenA156000Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10656_10688 : List CellEndpoint := [
  ⟨3358269,3654599⟩,
  ⟨3358216,3654550⟩,
  ⟨3358162,3654502⟩,
  ⟨3358109,3654454⟩,
  ⟨3358056,3654406⟩,
  ⟨3358002,3654358⟩,
  ⟨3357949,3654310⟩,
  ⟨3357896,3654262⟩,
  ⟨3357843,3654213⟩,
  ⟨3357789,3654165⟩,
  ⟨3357736,3654117⟩,
  ⟨3357683,3654069⟩,
  ⟨3357629,3654021⟩,
  ⟨3357576,3653973⟩,
  ⟨3357523,3653925⟩,
  ⟨3357470,3653877⟩,
  ⟨3357416,3653829⟩,
  ⟨3357363,3653781⟩,
  ⟨3357310,3653732⟩,
  ⟨3357257,3653684⟩,
  ⟨3357203,3653636⟩,
  ⟨3357150,3653588⟩,
  ⟨3357097,3653540⟩,
  ⟨3357044,3653492⟩,
  ⟨3356990,3653444⟩,
  ⟨3356937,3653396⟩,
  ⟨3356884,3653348⟩,
  ⟨3356831,3653300⟩,
  ⟨3356778,3653252⟩,
  ⟨3356724,3653204⟩,
  ⟨3356671,3653156⟩,
  ⟨3356618,3653108⟩
]

theorem screenA156000Block10656_10688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10656 screenA156000Boundary10688 screenA156000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10656 screenA156000Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10688_10720 : List CellEndpoint := [
  ⟨3356565,3653060⟩,
  ⟨3356512,3653012⟩,
  ⟨3356458,3652964⟩,
  ⟨3356405,3652916⟩,
  ⟨3356352,3652868⟩,
  ⟨3356299,3652820⟩,
  ⟨3356246,3652772⟩,
  ⟨3356192,3652724⟩,
  ⟨3356139,3652676⟩,
  ⟨3356086,3652628⟩,
  ⟨3356033,3652580⟩,
  ⟨3355980,3652532⟩,
  ⟨3355927,3652484⟩,
  ⟨3355874,3652436⟩,
  ⟨3355820,3652388⟩,
  ⟨3355767,3652340⟩,
  ⟨3355714,3652292⟩,
  ⟨3355661,3652244⟩,
  ⟨3355608,3652196⟩,
  ⟨3355555,3652148⟩,
  ⟨3355502,3652100⟩,
  ⟨3355448,3652052⟩,
  ⟨3355395,3652004⟩,
  ⟨3355342,3651956⟩,
  ⟨3355289,3651908⟩,
  ⟨3355236,3651860⟩,
  ⟨3355183,3651812⟩,
  ⟨3355130,3651764⟩,
  ⟨3355077,3651716⟩,
  ⟨3355024,3651668⟩,
  ⟨3354971,3651620⟩,
  ⟨3354918,3651573⟩
]

theorem screenA156000Block10688_10720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10688 screenA156000Boundary10720 screenA156000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10688 screenA156000Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10720_10752 : List CellEndpoint := [
  ⟨3354864,3651525⟩,
  ⟨3354811,3651477⟩,
  ⟨3354758,3651429⟩,
  ⟨3354705,3651381⟩,
  ⟨3354652,3651333⟩,
  ⟨3354599,3651285⟩,
  ⟨3354546,3651237⟩,
  ⟨3354493,3651189⟩,
  ⟨3354440,3651142⟩,
  ⟨3354387,3651094⟩,
  ⟨3354334,3651046⟩,
  ⟨3354281,3650998⟩,
  ⟨3354228,3650950⟩,
  ⟨3354175,3650902⟩,
  ⟨3354122,3650854⟩,
  ⟨3354069,3650807⟩,
  ⟨3354016,3650759⟩,
  ⟨3353963,3650711⟩,
  ⟨3353910,3650663⟩,
  ⟨3353857,3650615⟩,
  ⟨3353804,3650567⟩,
  ⟨3353751,3650520⟩,
  ⟨3353698,3650472⟩,
  ⟨3353645,3650424⟩,
  ⟨3353592,3650376⟩,
  ⟨3353539,3650328⟩,
  ⟨3353486,3650280⟩,
  ⟨3353433,3650233⟩,
  ⟨3353380,3650185⟩,
  ⟨3353327,3650137⟩,
  ⟨3353274,3650089⟩,
  ⟨3353221,3650042⟩
]

theorem screenA156000Block10720_10752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10720 screenA156000Boundary10752 screenA156000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10720 screenA156000Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10240_10304 : List CellEndpoint := screenA156000Rows10240_10272++screenA156000Rows10272_10304
theorem screenA156000Block10240_10304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary10304 screenA156000Rows10240_10304 :=
  screenA156000Block10240_10272.append screenA156000Block10272_10304

def screenA156000Rows10304_10368 : List CellEndpoint := screenA156000Rows10304_10336++screenA156000Rows10336_10368
theorem screenA156000Block10304_10368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10304 screenA156000Boundary10368 screenA156000Rows10304_10368 :=
  screenA156000Block10304_10336.append screenA156000Block10336_10368

def screenA156000Rows10240_10368 : List CellEndpoint := screenA156000Rows10240_10304++screenA156000Rows10304_10368
theorem screenA156000Block10240_10368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary10368 screenA156000Rows10240_10368 :=
  screenA156000Block10240_10304.append screenA156000Block10304_10368

def screenA156000Rows10368_10432 : List CellEndpoint := screenA156000Rows10368_10400++screenA156000Rows10400_10432
theorem screenA156000Block10368_10432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10368 screenA156000Boundary10432 screenA156000Rows10368_10432 :=
  screenA156000Block10368_10400.append screenA156000Block10400_10432

def screenA156000Rows10432_10496 : List CellEndpoint := screenA156000Rows10432_10464++screenA156000Rows10464_10496
theorem screenA156000Block10432_10496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10432 screenA156000Boundary10496 screenA156000Rows10432_10496 :=
  screenA156000Block10432_10464.append screenA156000Block10464_10496

def screenA156000Rows10368_10496 : List CellEndpoint := screenA156000Rows10368_10432++screenA156000Rows10432_10496
theorem screenA156000Block10368_10496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10368 screenA156000Boundary10496 screenA156000Rows10368_10496 :=
  screenA156000Block10368_10432.append screenA156000Block10432_10496

def screenA156000Rows10240_10496 : List CellEndpoint := screenA156000Rows10240_10368++screenA156000Rows10368_10496
theorem screenA156000Block10240_10496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary10496 screenA156000Rows10240_10496 :=
  screenA156000Block10240_10368.append screenA156000Block10368_10496

def screenA156000Rows10496_10560 : List CellEndpoint := screenA156000Rows10496_10528++screenA156000Rows10528_10560
theorem screenA156000Block10496_10560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10496 screenA156000Boundary10560 screenA156000Rows10496_10560 :=
  screenA156000Block10496_10528.append screenA156000Block10528_10560

def screenA156000Rows10560_10624 : List CellEndpoint := screenA156000Rows10560_10592++screenA156000Rows10592_10624
theorem screenA156000Block10560_10624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10560 screenA156000Boundary10624 screenA156000Rows10560_10624 :=
  screenA156000Block10560_10592.append screenA156000Block10592_10624

def screenA156000Rows10496_10624 : List CellEndpoint := screenA156000Rows10496_10560++screenA156000Rows10560_10624
theorem screenA156000Block10496_10624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10496 screenA156000Boundary10624 screenA156000Rows10496_10624 :=
  screenA156000Block10496_10560.append screenA156000Block10560_10624

def screenA156000Rows10624_10688 : List CellEndpoint := screenA156000Rows10624_10656++screenA156000Rows10656_10688
theorem screenA156000Block10624_10688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10624 screenA156000Boundary10688 screenA156000Rows10624_10688 :=
  screenA156000Block10624_10656.append screenA156000Block10656_10688

def screenA156000Rows10688_10752 : List CellEndpoint := screenA156000Rows10688_10720++screenA156000Rows10720_10752
theorem screenA156000Block10688_10752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10688 screenA156000Boundary10752 screenA156000Rows10688_10752 :=
  screenA156000Block10688_10720.append screenA156000Block10720_10752

def screenA156000Rows10624_10752 : List CellEndpoint := screenA156000Rows10624_10688++screenA156000Rows10688_10752
theorem screenA156000Block10624_10752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10624 screenA156000Boundary10752 screenA156000Rows10624_10752 :=
  screenA156000Block10624_10688.append screenA156000Block10688_10752

def screenA156000Rows10496_10752 : List CellEndpoint := screenA156000Rows10496_10624++screenA156000Rows10624_10752
theorem screenA156000Block10496_10752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10496 screenA156000Boundary10752 screenA156000Rows10496_10752 :=
  screenA156000Block10496_10624.append screenA156000Block10624_10752

def screenA156000Rows10240_10752 : List CellEndpoint := screenA156000Rows10240_10496++screenA156000Rows10496_10752
theorem screenA156000Block10240_10752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary10752 screenA156000Rows10240_10752 :=
  screenA156000Block10240_10496.append screenA156000Block10496_10752

end V8.RealModel.ScreenGrid
