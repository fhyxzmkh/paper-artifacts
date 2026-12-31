import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows12288_12320 : List CellEndpoint := [
  ⟨3275947,3580813⟩,
  ⟨3275899,3580771⟩,
  ⟨3275852,3580728⟩,
  ⟨3275804,3580686⟩,
  ⟨3275756,3580643⟩,
  ⟨3275708,3580601⟩,
  ⟨3275660,3580558⟩,
  ⟨3275612,3580516⟩,
  ⟨3275565,3580473⟩,
  ⟨3275517,3580431⟩,
  ⟨3275469,3580388⟩,
  ⟨3275421,3580346⟩,
  ⟨3275373,3580303⟩,
  ⟨3275326,3580261⟩,
  ⟨3275278,3580218⟩,
  ⟨3275230,3580176⟩,
  ⟨3275182,3580133⟩,
  ⟨3275135,3580091⟩,
  ⟨3275087,3580048⟩,
  ⟨3275039,3580006⟩,
  ⟨3274991,3579963⟩,
  ⟨3274944,3579921⟩,
  ⟨3274896,3579879⟩,
  ⟨3274848,3579836⟩,
  ⟨3274800,3579794⟩,
  ⟨3274752,3579751⟩,
  ⟨3274705,3579709⟩,
  ⟨3274657,3579666⟩,
  ⟨3274609,3579624⟩,
  ⟨3274562,3579581⟩,
  ⟨3274514,3579539⟩,
  ⟨3274466,3579497⟩
]

theorem screenA156000Block12288_12320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary12320 screenA156000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12288 screenA156000Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12320_12352 : List CellEndpoint := [
  ⟨3274418,3579454⟩,
  ⟨3274371,3579412⟩,
  ⟨3274323,3579369⟩,
  ⟨3274275,3579327⟩,
  ⟨3274227,3579284⟩,
  ⟨3274180,3579242⟩,
  ⟨3274132,3579200⟩,
  ⟨3274084,3579157⟩,
  ⟨3274037,3579115⟩,
  ⟨3273989,3579072⟩,
  ⟨3273941,3579030⟩,
  ⟨3273893,3578988⟩,
  ⟨3273846,3578945⟩,
  ⟨3273798,3578903⟩,
  ⟨3273750,3578860⟩,
  ⟨3273703,3578818⟩,
  ⟨3273655,3578776⟩,
  ⟨3273607,3578733⟩,
  ⟨3273560,3578691⟩,
  ⟨3273512,3578649⟩,
  ⟨3273464,3578606⟩,
  ⟨3273417,3578564⟩,
  ⟨3273369,3578521⟩,
  ⟨3273321,3578479⟩,
  ⟨3273274,3578437⟩,
  ⟨3273226,3578394⟩,
  ⟨3273178,3578352⟩,
  ⟨3273131,3578310⟩,
  ⟨3273083,3578267⟩,
  ⟨3273035,3578225⟩,
  ⟨3272988,3578183⟩,
  ⟨3272940,3578140⟩
]

theorem screenA156000Block12320_12352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12320 screenA156000Boundary12352 screenA156000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12320 screenA156000Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12352_12384 : List CellEndpoint := [
  ⟨3272893,3578098⟩,
  ⟨3272845,3578056⟩,
  ⟨3272797,3578013⟩,
  ⟨3272750,3577971⟩,
  ⟨3272702,3577929⟩,
  ⟨3272654,3577886⟩,
  ⟨3272607,3577844⟩,
  ⟨3272559,3577802⟩,
  ⟨3272512,3577760⟩,
  ⟨3272464,3577717⟩,
  ⟨3272416,3577675⟩,
  ⟨3272369,3577633⟩,
  ⟨3272321,3577590⟩,
  ⟨3272274,3577548⟩,
  ⟨3272226,3577506⟩,
  ⟨3272178,3577463⟩,
  ⟨3272131,3577421⟩,
  ⟨3272083,3577379⟩,
  ⟨3272036,3577337⟩,
  ⟨3271988,3577294⟩,
  ⟨3271940,3577252⟩,
  ⟨3271893,3577210⟩,
  ⟨3271845,3577168⟩,
  ⟨3271798,3577125⟩,
  ⟨3271750,3577083⟩,
  ⟨3271703,3577041⟩,
  ⟨3271655,3576998⟩,
  ⟨3271607,3576956⟩,
  ⟨3271560,3576914⟩,
  ⟨3271512,3576872⟩,
  ⟨3271465,3576829⟩,
  ⟨3271417,3576787⟩
]

theorem screenA156000Block12352_12384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12352 screenA156000Boundary12384 screenA156000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12352 screenA156000Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12384_12416 : List CellEndpoint := [
  ⟨3271370,3576745⟩,
  ⟨3271322,3576703⟩,
  ⟨3271275,3576661⟩,
  ⟨3271227,3576618⟩,
  ⟨3271179,3576576⟩,
  ⟨3271132,3576534⟩,
  ⟨3271084,3576492⟩,
  ⟨3271037,3576449⟩,
  ⟨3270989,3576407⟩,
  ⟨3270942,3576365⟩,
  ⟨3270894,3576323⟩,
  ⟨3270847,3576281⟩,
  ⟨3270799,3576238⟩,
  ⟨3270752,3576196⟩,
  ⟨3270704,3576154⟩,
  ⟨3270657,3576112⟩,
  ⟨3270609,3576070⟩,
  ⟨3270562,3576027⟩,
  ⟨3270514,3575985⟩,
  ⟨3270467,3575943⟩,
  ⟨3270419,3575901⟩,
  ⟨3270372,3575859⟩,
  ⟨3270324,3575817⟩,
  ⟨3270277,3575774⟩,
  ⟨3270229,3575732⟩,
  ⟨3270182,3575690⟩,
  ⟨3270134,3575648⟩,
  ⟨3270087,3575606⟩,
  ⟨3270039,3575564⟩,
  ⟨3269992,3575521⟩,
  ⟨3269945,3575479⟩,
  ⟨3269897,3575437⟩
]

theorem screenA156000Block12384_12416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12384 screenA156000Boundary12416 screenA156000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12384 screenA156000Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12416_12448 : List CellEndpoint := [
  ⟨3269850,3575395⟩,
  ⟨3269802,3575353⟩,
  ⟨3269755,3575311⟩,
  ⟨3269707,3575269⟩,
  ⟨3269660,3575226⟩,
  ⟨3269612,3575184⟩,
  ⟨3269565,3575142⟩,
  ⟨3269518,3575100⟩,
  ⟨3269470,3575058⟩,
  ⟨3269423,3575016⟩,
  ⟨3269375,3574974⟩,
  ⟨3269328,3574932⟩,
  ⟨3269280,3574890⟩,
  ⟨3269233,3574847⟩,
  ⟨3269186,3574805⟩,
  ⟨3269138,3574763⟩,
  ⟨3269091,3574721⟩,
  ⟨3269043,3574679⟩,
  ⟨3268996,3574637⟩,
  ⟨3268949,3574595⟩,
  ⟨3268901,3574553⟩,
  ⟨3268854,3574511⟩,
  ⟨3268806,3574469⟩,
  ⟨3268759,3574427⟩,
  ⟨3268712,3574385⟩,
  ⟨3268664,3574342⟩,
  ⟨3268617,3574300⟩,
  ⟨3268570,3574258⟩,
  ⟨3268522,3574216⟩,
  ⟨3268475,3574174⟩,
  ⟨3268427,3574132⟩,
  ⟨3268380,3574090⟩
]

theorem screenA156000Block12416_12448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12416 screenA156000Boundary12448 screenA156000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12416 screenA156000Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12448_12480 : List CellEndpoint := [
  ⟨3268333,3574048⟩,
  ⟨3268285,3574006⟩,
  ⟨3268238,3573964⟩,
  ⟨3268191,3573922⟩,
  ⟨3268143,3573880⟩,
  ⟨3268096,3573838⟩,
  ⟨3268049,3573796⟩,
  ⟨3268001,3573754⟩,
  ⟨3267954,3573712⟩,
  ⟨3267907,3573670⟩,
  ⟨3267859,3573628⟩,
  ⟨3267812,3573586⟩,
  ⟨3267765,3573544⟩,
  ⟨3267717,3573502⟩,
  ⟨3267670,3573460⟩,
  ⟨3267623,3573418⟩,
  ⟨3267575,3573376⟩,
  ⟨3267528,3573334⟩,
  ⟨3267481,3573292⟩,
  ⟨3267433,3573250⟩,
  ⟨3267386,3573208⟩,
  ⟨3267339,3573166⟩,
  ⟨3267292,3573124⟩,
  ⟨3267244,3573082⟩,
  ⟨3267197,3573040⟩,
  ⟨3267150,3572998⟩,
  ⟨3267102,3572956⟩,
  ⟨3267055,3572914⟩,
  ⟨3267008,3572872⟩,
  ⟨3266961,3572830⟩,
  ⟨3266913,3572788⟩,
  ⟨3266866,3572746⟩
]

theorem screenA156000Block12448_12480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12448 screenA156000Boundary12480 screenA156000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12448 screenA156000Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12480_12512 : List CellEndpoint := [
  ⟨3266819,3572704⟩,
  ⟨3266771,3572662⟩,
  ⟨3266724,3572620⟩,
  ⟨3266677,3572578⟩,
  ⟨3266630,3572536⟩,
  ⟨3266582,3572494⟩,
  ⟨3266535,3572452⟩,
  ⟨3266488,3572411⟩,
  ⟨3266441,3572369⟩,
  ⟨3266393,3572327⟩,
  ⟨3266346,3572285⟩,
  ⟨3266299,3572243⟩,
  ⟨3266252,3572201⟩,
  ⟨3266204,3572159⟩,
  ⟨3266157,3572117⟩,
  ⟨3266110,3572075⟩,
  ⟨3266063,3572033⟩,
  ⟨3266016,3571991⟩,
  ⟨3265968,3571949⟩,
  ⟨3265921,3571908⟩,
  ⟨3265874,3571866⟩,
  ⟨3265827,3571824⟩,
  ⟨3265780,3571782⟩,
  ⟨3265732,3571740⟩,
  ⟨3265685,3571698⟩,
  ⟨3265638,3571656⟩,
  ⟨3265591,3571614⟩,
  ⟨3265543,3571572⟩,
  ⟨3265496,3571531⟩,
  ⟨3265449,3571489⟩,
  ⟨3265402,3571447⟩,
  ⟨3265355,3571405⟩
]

theorem screenA156000Block12480_12512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12480 screenA156000Boundary12512 screenA156000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12480 screenA156000Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12512_12544 : List CellEndpoint := [
  ⟨3265308,3571363⟩,
  ⟨3265260,3571321⟩,
  ⟨3265213,3571279⟩,
  ⟨3265166,3571238⟩,
  ⟨3265119,3571196⟩,
  ⟨3265072,3571154⟩,
  ⟨3265024,3571112⟩,
  ⟨3264977,3571070⟩,
  ⟨3264930,3571028⟩,
  ⟨3264883,3570987⟩,
  ⟨3264836,3570945⟩,
  ⟨3264789,3570903⟩,
  ⟨3264742,3570861⟩,
  ⟨3264694,3570819⟩,
  ⟨3264647,3570777⟩,
  ⟨3264600,3570736⟩,
  ⟨3264553,3570694⟩,
  ⟨3264506,3570652⟩,
  ⟨3264459,3570610⟩,
  ⟨3264412,3570568⟩,
  ⟨3264364,3570527⟩,
  ⟨3264317,3570485⟩,
  ⟨3264270,3570443⟩,
  ⟨3264223,3570401⟩,
  ⟨3264176,3570359⟩,
  ⟨3264129,3570318⟩,
  ⟨3264082,3570276⟩,
  ⟨3264035,3570234⟩,
  ⟨3263988,3570192⟩,
  ⟨3263940,3570150⟩,
  ⟨3263893,3570109⟩,
  ⟨3263846,3570067⟩
]

theorem screenA156000Block12512_12544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12512 screenA156000Boundary12544 screenA156000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12512 screenA156000Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12544_12576 : List CellEndpoint := [
  ⟨3263799,3570025⟩,
  ⟨3263752,3569983⟩,
  ⟨3263705,3569942⟩,
  ⟨3263658,3569900⟩,
  ⟨3263611,3569858⟩,
  ⟨3263564,3569816⟩,
  ⟨3263517,3569775⟩,
  ⟨3263470,3569733⟩,
  ⟨3263423,3569691⟩,
  ⟨3263375,3569649⟩,
  ⟨3263328,3569608⟩,
  ⟨3263281,3569566⟩,
  ⟨3263234,3569524⟩,
  ⟨3263187,3569482⟩,
  ⟨3263140,3569441⟩,
  ⟨3263093,3569399⟩,
  ⟨3263046,3569357⟩,
  ⟨3262999,3569316⟩,
  ⟨3262952,3569274⟩,
  ⟨3262905,3569232⟩,
  ⟨3262858,3569190⟩,
  ⟨3262811,3569149⟩,
  ⟨3262764,3569107⟩,
  ⟨3262717,3569065⟩,
  ⟨3262670,3569024⟩,
  ⟨3262623,3568982⟩,
  ⟨3262576,3568940⟩,
  ⟨3262529,3568899⟩,
  ⟨3262482,3568857⟩,
  ⟨3262435,3568815⟩,
  ⟨3262388,3568773⟩,
  ⟨3262341,3568732⟩
]

theorem screenA156000Block12544_12576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12544 screenA156000Boundary12576 screenA156000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12544 screenA156000Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12576_12608 : List CellEndpoint := [
  ⟨3262294,3568690⟩,
  ⟨3262247,3568648⟩,
  ⟨3262200,3568607⟩,
  ⟨3262153,3568565⟩,
  ⟨3262106,3568523⟩,
  ⟨3262059,3568482⟩,
  ⟨3262012,3568440⟩,
  ⟨3261965,3568399⟩,
  ⟨3261918,3568357⟩,
  ⟨3261871,3568315⟩,
  ⟨3261824,3568274⟩,
  ⟨3261777,3568232⟩,
  ⟨3261730,3568190⟩,
  ⟨3261683,3568149⟩,
  ⟨3261636,3568107⟩,
  ⟨3261589,3568065⟩,
  ⟨3261542,3568024⟩,
  ⟨3261495,3567982⟩,
  ⟨3261448,3567940⟩,
  ⟨3261401,3567899⟩,
  ⟨3261354,3567857⟩,
  ⟨3261308,3567816⟩,
  ⟨3261261,3567774⟩,
  ⟨3261214,3567732⟩,
  ⟨3261167,3567691⟩,
  ⟨3261120,3567649⟩,
  ⟨3261073,3567608⟩,
  ⟨3261026,3567566⟩,
  ⟨3260979,3567524⟩,
  ⟨3260932,3567483⟩,
  ⟨3260885,3567441⟩,
  ⟨3260838,3567400⟩
]

theorem screenA156000Block12576_12608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12576 screenA156000Boundary12608 screenA156000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12576 screenA156000Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12608_12640 : List CellEndpoint := [
  ⟨3260791,3567358⟩,
  ⟨3260744,3567317⟩,
  ⟨3260698,3567275⟩,
  ⟨3260651,3567233⟩,
  ⟨3260604,3567192⟩,
  ⟨3260557,3567150⟩,
  ⟨3260510,3567109⟩,
  ⟨3260463,3567067⟩,
  ⟨3260416,3567026⟩,
  ⟨3260369,3566984⟩,
  ⟨3260322,3566942⟩,
  ⟨3260276,3566901⟩,
  ⟨3260229,3566859⟩,
  ⟨3260182,3566818⟩,
  ⟨3260135,3566776⟩,
  ⟨3260088,3566735⟩,
  ⟨3260041,3566693⟩,
  ⟨3259994,3566652⟩,
  ⟨3259947,3566610⟩,
  ⟨3259901,3566569⟩,
  ⟨3259854,3566527⟩,
  ⟨3259807,3566486⟩,
  ⟨3259760,3566444⟩,
  ⟨3259713,3566402⟩,
  ⟨3259666,3566361⟩,
  ⟨3259620,3566319⟩,
  ⟨3259573,3566278⟩,
  ⟨3259526,3566236⟩,
  ⟨3259479,3566195⟩,
  ⟨3259432,3566153⟩,
  ⟨3259385,3566112⟩,
  ⟨3259339,3566070⟩
]

theorem screenA156000Block12608_12640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12608 screenA156000Boundary12640 screenA156000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12608 screenA156000Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12640_12672 : List CellEndpoint := [
  ⟨3259292,3566029⟩,
  ⟨3259245,3565987⟩,
  ⟨3259198,3565946⟩,
  ⟨3259151,3565905⟩,
  ⟨3259104,3565863⟩,
  ⟨3259058,3565822⟩,
  ⟨3259011,3565780⟩,
  ⟨3258964,3565739⟩,
  ⟨3258917,3565697⟩,
  ⟨3258870,3565656⟩,
  ⟨3258824,3565614⟩,
  ⟨3258777,3565573⟩,
  ⟨3258730,3565531⟩,
  ⟨3258683,3565490⟩,
  ⟨3258636,3565448⟩,
  ⟨3258590,3565407⟩,
  ⟨3258543,3565366⟩,
  ⟨3258496,3565324⟩,
  ⟨3258449,3565283⟩,
  ⟨3258403,3565241⟩,
  ⟨3258356,3565200⟩,
  ⟨3258309,3565158⟩,
  ⟨3258262,3565117⟩,
  ⟨3258216,3565075⟩,
  ⟨3258169,3565034⟩,
  ⟨3258122,3564993⟩,
  ⟨3258075,3564951⟩,
  ⟨3258029,3564910⟩,
  ⟨3257982,3564868⟩,
  ⟨3257935,3564827⟩,
  ⟨3257888,3564786⟩,
  ⟨3257842,3564744⟩
]

theorem screenA156000Block12640_12672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12640 screenA156000Boundary12672 screenA156000Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12640 screenA156000Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12672_12704 : List CellEndpoint := [
  ⟨3257795,3564703⟩,
  ⟨3257748,3564661⟩,
  ⟨3257701,3564620⟩,
  ⟨3257655,3564579⟩,
  ⟨3257608,3564537⟩,
  ⟨3257561,3564496⟩,
  ⟨3257515,3564454⟩,
  ⟨3257468,3564413⟩,
  ⟨3257421,3564372⟩,
  ⟨3257374,3564330⟩,
  ⟨3257328,3564289⟩,
  ⟨3257281,3564248⟩,
  ⟨3257234,3564206⟩,
  ⟨3257188,3564165⟩,
  ⟨3257141,3564123⟩,
  ⟨3257094,3564082⟩,
  ⟨3257048,3564041⟩,
  ⟨3257001,3563999⟩,
  ⟨3256954,3563958⟩,
  ⟨3256907,3563917⟩,
  ⟨3256861,3563875⟩,
  ⟨3256814,3563834⟩,
  ⟨3256767,3563793⟩,
  ⟨3256721,3563751⟩,
  ⟨3256674,3563710⟩,
  ⟨3256627,3563669⟩,
  ⟨3256581,3563627⟩,
  ⟨3256534,3563586⟩,
  ⟨3256487,3563545⟩,
  ⟨3256441,3563503⟩,
  ⟨3256394,3563462⟩,
  ⟨3256347,3563421⟩
]

theorem screenA156000Block12672_12704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12672 screenA156000Boundary12704 screenA156000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12672 screenA156000Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12704_12736 : List CellEndpoint := [
  ⟨3256301,3563379⟩,
  ⟨3256254,3563338⟩,
  ⟨3256208,3563297⟩,
  ⟨3256161,3563256⟩,
  ⟨3256114,3563214⟩,
  ⟨3256068,3563173⟩,
  ⟨3256021,3563132⟩,
  ⟨3255974,3563090⟩,
  ⟨3255928,3563049⟩,
  ⟨3255881,3563008⟩,
  ⟨3255835,3562967⟩,
  ⟨3255788,3562925⟩,
  ⟨3255741,3562884⟩,
  ⟨3255695,3562843⟩,
  ⟨3255648,3562801⟩,
  ⟨3255601,3562760⟩,
  ⟨3255555,3562719⟩,
  ⟨3255508,3562678⟩,
  ⟨3255462,3562636⟩,
  ⟨3255415,3562595⟩,
  ⟨3255368,3562554⟩,
  ⟨3255322,3562513⟩,
  ⟨3255275,3562471⟩,
  ⟨3255229,3562430⟩,
  ⟨3255182,3562389⟩,
  ⟨3255136,3562348⟩,
  ⟨3255089,3562306⟩,
  ⟨3255042,3562265⟩,
  ⟨3254996,3562224⟩,
  ⟨3254949,3562183⟩,
  ⟨3254903,3562142⟩,
  ⟨3254856,3562100⟩
]

theorem screenA156000Block12704_12736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12704 screenA156000Boundary12736 screenA156000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12704 screenA156000Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12736_12768 : List CellEndpoint := [
  ⟨3254810,3562059⟩,
  ⟨3254763,3562018⟩,
  ⟨3254716,3561977⟩,
  ⟨3254670,3561935⟩,
  ⟨3254623,3561894⟩,
  ⟨3254577,3561853⟩,
  ⟨3254530,3561812⟩,
  ⟨3254484,3561771⟩,
  ⟨3254437,3561729⟩,
  ⟨3254391,3561688⟩,
  ⟨3254344,3561647⟩,
  ⟨3254298,3561606⟩,
  ⟨3254251,3561565⟩,
  ⟨3254205,3561524⟩,
  ⟨3254158,3561482⟩,
  ⟨3254112,3561441⟩,
  ⟨3254065,3561400⟩,
  ⟨3254019,3561359⟩,
  ⟨3253972,3561318⟩,
  ⟨3253926,3561276⟩,
  ⟨3253879,3561235⟩,
  ⟨3253833,3561194⟩,
  ⟨3253786,3561153⟩,
  ⟨3253740,3561112⟩,
  ⟨3253693,3561071⟩,
  ⟨3253647,3561030⟩,
  ⟨3253600,3560988⟩,
  ⟨3253554,3560947⟩,
  ⟨3253507,3560906⟩,
  ⟨3253461,3560865⟩,
  ⟨3253414,3560824⟩,
  ⟨3253368,3560783⟩
]

theorem screenA156000Block12736_12768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12736 screenA156000Boundary12768 screenA156000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12736 screenA156000Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12768_12800 : List CellEndpoint := [
  ⟨3253321,3560742⟩,
  ⟨3253275,3560700⟩,
  ⟨3253228,3560659⟩,
  ⟨3253182,3560618⟩,
  ⟨3253135,3560577⟩,
  ⟨3253089,3560536⟩,
  ⟨3253043,3560495⟩,
  ⟨3252996,3560454⟩,
  ⟨3252950,3560413⟩,
  ⟨3252903,3560372⟩,
  ⟨3252857,3560330⟩,
  ⟨3252810,3560289⟩,
  ⟨3252764,3560248⟩,
  ⟨3252717,3560207⟩,
  ⟨3252671,3560166⟩,
  ⟨3252625,3560125⟩,
  ⟨3252578,3560084⟩,
  ⟨3252532,3560043⟩,
  ⟨3252485,3560002⟩,
  ⟨3252439,3559961⟩,
  ⟨3252392,3559920⟩,
  ⟨3252346,3559879⟩,
  ⟨3252300,3559837⟩,
  ⟨3252253,3559796⟩,
  ⟨3252207,3559755⟩,
  ⟨3252160,3559714⟩,
  ⟨3252114,3559673⟩,
  ⟨3252068,3559632⟩,
  ⟨3252021,3559591⟩,
  ⟨3251975,3559550⟩,
  ⟨3251928,3559509⟩,
  ⟨3251882,3559468⟩
]

theorem screenA156000Block12768_12800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12768 screenA156000Boundary12800 screenA156000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12768 screenA156000Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12288_12352 : List CellEndpoint := screenA156000Rows12288_12320++screenA156000Rows12320_12352
theorem screenA156000Block12288_12352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary12352 screenA156000Rows12288_12352 :=
  screenA156000Block12288_12320.append screenA156000Block12320_12352

def screenA156000Rows12352_12416 : List CellEndpoint := screenA156000Rows12352_12384++screenA156000Rows12384_12416
theorem screenA156000Block12352_12416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12352 screenA156000Boundary12416 screenA156000Rows12352_12416 :=
  screenA156000Block12352_12384.append screenA156000Block12384_12416

def screenA156000Rows12288_12416 : List CellEndpoint := screenA156000Rows12288_12352++screenA156000Rows12352_12416
theorem screenA156000Block12288_12416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary12416 screenA156000Rows12288_12416 :=
  screenA156000Block12288_12352.append screenA156000Block12352_12416

def screenA156000Rows12416_12480 : List CellEndpoint := screenA156000Rows12416_12448++screenA156000Rows12448_12480
theorem screenA156000Block12416_12480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12416 screenA156000Boundary12480 screenA156000Rows12416_12480 :=
  screenA156000Block12416_12448.append screenA156000Block12448_12480

def screenA156000Rows12480_12544 : List CellEndpoint := screenA156000Rows12480_12512++screenA156000Rows12512_12544
theorem screenA156000Block12480_12544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12480 screenA156000Boundary12544 screenA156000Rows12480_12544 :=
  screenA156000Block12480_12512.append screenA156000Block12512_12544

def screenA156000Rows12416_12544 : List CellEndpoint := screenA156000Rows12416_12480++screenA156000Rows12480_12544
theorem screenA156000Block12416_12544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12416 screenA156000Boundary12544 screenA156000Rows12416_12544 :=
  screenA156000Block12416_12480.append screenA156000Block12480_12544

def screenA156000Rows12288_12544 : List CellEndpoint := screenA156000Rows12288_12416++screenA156000Rows12416_12544
theorem screenA156000Block12288_12544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary12544 screenA156000Rows12288_12544 :=
  screenA156000Block12288_12416.append screenA156000Block12416_12544

def screenA156000Rows12544_12608 : List CellEndpoint := screenA156000Rows12544_12576++screenA156000Rows12576_12608
theorem screenA156000Block12544_12608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12544 screenA156000Boundary12608 screenA156000Rows12544_12608 :=
  screenA156000Block12544_12576.append screenA156000Block12576_12608

def screenA156000Rows12608_12672 : List CellEndpoint := screenA156000Rows12608_12640++screenA156000Rows12640_12672
theorem screenA156000Block12608_12672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12608 screenA156000Boundary12672 screenA156000Rows12608_12672 :=
  screenA156000Block12608_12640.append screenA156000Block12640_12672

def screenA156000Rows12544_12672 : List CellEndpoint := screenA156000Rows12544_12608++screenA156000Rows12608_12672
theorem screenA156000Block12544_12672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12544 screenA156000Boundary12672 screenA156000Rows12544_12672 :=
  screenA156000Block12544_12608.append screenA156000Block12608_12672

def screenA156000Rows12672_12736 : List CellEndpoint := screenA156000Rows12672_12704++screenA156000Rows12704_12736
theorem screenA156000Block12672_12736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12672 screenA156000Boundary12736 screenA156000Rows12672_12736 :=
  screenA156000Block12672_12704.append screenA156000Block12704_12736

def screenA156000Rows12736_12800 : List CellEndpoint := screenA156000Rows12736_12768++screenA156000Rows12768_12800
theorem screenA156000Block12736_12800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12736 screenA156000Boundary12800 screenA156000Rows12736_12800 :=
  screenA156000Block12736_12768.append screenA156000Block12768_12800

def screenA156000Rows12672_12800 : List CellEndpoint := screenA156000Rows12672_12736++screenA156000Rows12736_12800
theorem screenA156000Block12672_12800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12672 screenA156000Boundary12800 screenA156000Rows12672_12800 :=
  screenA156000Block12672_12736.append screenA156000Block12736_12800

def screenA156000Rows12544_12800 : List CellEndpoint := screenA156000Rows12544_12672++screenA156000Rows12672_12800
theorem screenA156000Block12544_12800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12544 screenA156000Boundary12800 screenA156000Rows12544_12800 :=
  screenA156000Block12544_12672.append screenA156000Block12672_12800

def screenA156000Rows12288_12800 : List CellEndpoint := screenA156000Rows12288_12544++screenA156000Rows12544_12800
theorem screenA156000Block12288_12800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary12800 screenA156000Rows12288_12800 :=
  screenA156000Block12288_12544.append screenA156000Block12544_12800

end V8.RealModel.ScreenGrid
