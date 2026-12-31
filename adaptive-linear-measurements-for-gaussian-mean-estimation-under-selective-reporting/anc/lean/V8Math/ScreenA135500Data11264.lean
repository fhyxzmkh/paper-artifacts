import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows11264_11296 : List CellEndpoint := [
  ⟨3283596,3586002⟩,
  ⟨3283545,3585955⟩,
  ⟨3283493,3585909⟩,
  ⟨3283442,3585863⟩,
  ⟨3283390,3585816⟩,
  ⟨3283338,3585770⟩,
  ⟨3283287,3585724⟩,
  ⟨3283235,3585677⟩,
  ⟨3283184,3585631⟩,
  ⟨3283132,3585585⟩,
  ⟨3283080,3585539⟩,
  ⟨3283029,3585492⟩,
  ⟨3282977,3585446⟩,
  ⟨3282926,3585400⟩,
  ⟨3282874,3585353⟩,
  ⟨3282822,3585307⟩,
  ⟨3282771,3585261⟩,
  ⟨3282719,3585215⟩,
  ⟨3282668,3585168⟩,
  ⟨3282616,3585122⟩,
  ⟨3282565,3585076⟩,
  ⟨3282513,3585030⟩,
  ⟨3282462,3584983⟩,
  ⟨3282410,3584937⟩,
  ⟨3282359,3584891⟩,
  ⟨3282307,3584845⟩,
  ⟨3282255,3584798⟩,
  ⟨3282204,3584752⟩,
  ⟨3282152,3584706⟩,
  ⟨3282101,3584660⟩,
  ⟨3282049,3584613⟩,
  ⟨3281998,3584567⟩
]

theorem screenA135500Block11264_11296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary11296 screenA135500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11264 screenA135500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11296_11328 : List CellEndpoint := [
  ⟨3281946,3584521⟩,
  ⟨3281895,3584475⟩,
  ⟨3281843,3584429⟩,
  ⟨3281792,3584382⟩,
  ⟨3281740,3584336⟩,
  ⟨3281689,3584290⟩,
  ⟨3281637,3584244⟩,
  ⟨3281586,3584198⟩,
  ⟨3281534,3584151⟩,
  ⟨3281483,3584105⟩,
  ⟨3281431,3584059⟩,
  ⟨3281380,3584013⟩,
  ⟨3281328,3583967⟩,
  ⟨3281277,3583921⟩,
  ⟨3281225,3583874⟩,
  ⟨3281174,3583828⟩,
  ⟨3281123,3583782⟩,
  ⟨3281071,3583736⟩,
  ⟨3281020,3583690⟩,
  ⟨3280968,3583644⟩,
  ⟨3280917,3583597⟩,
  ⟨3280865,3583551⟩,
  ⟨3280814,3583505⟩,
  ⟨3280762,3583459⟩,
  ⟨3280711,3583413⟩,
  ⟨3280660,3583367⟩,
  ⟨3280608,3583321⟩,
  ⟨3280557,3583275⟩,
  ⟨3280505,3583228⟩,
  ⟨3280454,3583182⟩,
  ⟨3280402,3583136⟩,
  ⟨3280351,3583090⟩
]

theorem screenA135500Block11296_11328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11296 screenA135500Boundary11328 screenA135500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11296 screenA135500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11328_11360 : List CellEndpoint := [
  ⟨3280300,3583044⟩,
  ⟨3280248,3582998⟩,
  ⟨3280197,3582952⟩,
  ⟨3280145,3582906⟩,
  ⟨3280094,3582860⟩,
  ⟨3280043,3582814⟩,
  ⟨3279991,3582767⟩,
  ⟨3279940,3582721⟩,
  ⟨3279888,3582675⟩,
  ⟨3279837,3582629⟩,
  ⟨3279786,3582583⟩,
  ⟨3279734,3582537⟩,
  ⟨3279683,3582491⟩,
  ⟨3279632,3582445⟩,
  ⟨3279580,3582399⟩,
  ⟨3279529,3582353⟩,
  ⟨3279478,3582307⟩,
  ⟨3279426,3582261⟩,
  ⟨3279375,3582215⟩,
  ⟨3279324,3582169⟩,
  ⟨3279272,3582123⟩,
  ⟨3279221,3582077⟩,
  ⟨3279170,3582031⟩,
  ⟨3279118,3581985⟩,
  ⟨3279067,3581939⟩,
  ⟨3279016,3581893⟩,
  ⟨3278964,3581847⟩,
  ⟨3278913,3581801⟩,
  ⟨3278862,3581755⟩,
  ⟨3278810,3581709⟩,
  ⟨3278759,3581663⟩,
  ⟨3278708,3581617⟩
]

theorem screenA135500Block11328_11360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11328 screenA135500Boundary11360 screenA135500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11328 screenA135500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11360_11392 : List CellEndpoint := [
  ⟨3278656,3581571⟩,
  ⟨3278605,3581525⟩,
  ⟨3278554,3581479⟩,
  ⟨3278503,3581433⟩,
  ⟨3278451,3581387⟩,
  ⟨3278400,3581341⟩,
  ⟨3278349,3581295⟩,
  ⟨3278297,3581249⟩,
  ⟨3278246,3581203⟩,
  ⟨3278195,3581157⟩,
  ⟨3278144,3581111⟩,
  ⟨3278092,3581065⟩,
  ⟨3278041,3581019⟩,
  ⟨3277990,3580973⟩,
  ⟨3277939,3580927⟩,
  ⟨3277887,3580881⟩,
  ⟨3277836,3580835⟩,
  ⟨3277785,3580789⟩,
  ⟨3277734,3580743⟩,
  ⟨3277682,3580697⟩,
  ⟨3277631,3580652⟩,
  ⟨3277580,3580606⟩,
  ⟨3277529,3580560⟩,
  ⟨3277478,3580514⟩,
  ⟨3277426,3580468⟩,
  ⟨3277375,3580422⟩,
  ⟨3277324,3580376⟩,
  ⟨3277273,3580330⟩,
  ⟨3277222,3580284⟩,
  ⟨3277170,3580238⟩,
  ⟨3277119,3580193⟩,
  ⟨3277068,3580147⟩
]

theorem screenA135500Block11360_11392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11360 screenA135500Boundary11392 screenA135500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11360 screenA135500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11392_11424 : List CellEndpoint := [
  ⟨3277017,3580101⟩,
  ⟨3276966,3580055⟩,
  ⟨3276914,3580009⟩,
  ⟨3276863,3579963⟩,
  ⟨3276812,3579917⟩,
  ⟨3276761,3579871⟩,
  ⟨3276710,3579826⟩,
  ⟨3276659,3579780⟩,
  ⟨3276607,3579734⟩,
  ⟨3276556,3579688⟩,
  ⟨3276505,3579642⟩,
  ⟨3276454,3579596⟩,
  ⟨3276403,3579551⟩,
  ⟨3276352,3579505⟩,
  ⟨3276301,3579459⟩,
  ⟨3276249,3579413⟩,
  ⟨3276198,3579367⟩,
  ⟨3276147,3579321⟩,
  ⟨3276096,3579276⟩,
  ⟨3276045,3579230⟩,
  ⟨3275994,3579184⟩,
  ⟨3275943,3579138⟩,
  ⟨3275892,3579092⟩,
  ⟨3275841,3579047⟩,
  ⟨3275789,3579001⟩,
  ⟨3275738,3578955⟩,
  ⟨3275687,3578909⟩,
  ⟨3275636,3578863⟩,
  ⟨3275585,3578818⟩,
  ⟨3275534,3578772⟩,
  ⟨3275483,3578726⟩,
  ⟨3275432,3578680⟩
]

theorem screenA135500Block11392_11424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11392 screenA135500Boundary11424 screenA135500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11392 screenA135500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11424_11456 : List CellEndpoint := [
  ⟨3275381,3578635⟩,
  ⟨3275330,3578589⟩,
  ⟨3275279,3578543⟩,
  ⟨3275228,3578497⟩,
  ⟨3275176,3578452⟩,
  ⟨3275125,3578406⟩,
  ⟨3275074,3578360⟩,
  ⟨3275023,3578314⟩,
  ⟨3274972,3578269⟩,
  ⟨3274921,3578223⟩,
  ⟨3274870,3578177⟩,
  ⟨3274819,3578131⟩,
  ⟨3274768,3578086⟩,
  ⟨3274717,3578040⟩,
  ⟨3274666,3577994⟩,
  ⟨3274615,3577949⟩,
  ⟨3274564,3577903⟩,
  ⟨3274513,3577857⟩,
  ⟨3274462,3577811⟩,
  ⟨3274411,3577766⟩,
  ⟨3274360,3577720⟩,
  ⟨3274309,3577674⟩,
  ⟨3274258,3577629⟩,
  ⟨3274207,3577583⟩,
  ⟨3274156,3577537⟩,
  ⟨3274105,3577492⟩,
  ⟨3274054,3577446⟩,
  ⟨3274003,3577400⟩,
  ⟨3273952,3577355⟩,
  ⟨3273901,3577309⟩,
  ⟨3273850,3577263⟩,
  ⟨3273799,3577218⟩
]

theorem screenA135500Block11424_11456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11424 screenA135500Boundary11456 screenA135500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11424 screenA135500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11456_11488 : List CellEndpoint := [
  ⟨3273748,3577172⟩,
  ⟨3273697,3577126⟩,
  ⟨3273646,3577081⟩,
  ⟨3273595,3577035⟩,
  ⟨3273544,3576989⟩,
  ⟨3273493,3576944⟩,
  ⟨3273442,3576898⟩,
  ⟨3273391,3576853⟩,
  ⟨3273341,3576807⟩,
  ⟨3273290,3576761⟩,
  ⟨3273239,3576716⟩,
  ⟨3273188,3576670⟩,
  ⟨3273137,3576624⟩,
  ⟨3273086,3576579⟩,
  ⟨3273035,3576533⟩,
  ⟨3272984,3576488⟩,
  ⟨3272933,3576442⟩,
  ⟨3272882,3576396⟩,
  ⟨3272831,3576351⟩,
  ⟨3272780,3576305⟩,
  ⟨3272729,3576260⟩,
  ⟨3272679,3576214⟩,
  ⟨3272628,3576168⟩,
  ⟨3272577,3576123⟩,
  ⟨3272526,3576077⟩,
  ⟨3272475,3576032⟩,
  ⟨3272424,3575986⟩,
  ⟨3272373,3575941⟩,
  ⟨3272322,3575895⟩,
  ⟨3272272,3575850⟩,
  ⟨3272221,3575804⟩,
  ⟨3272170,3575758⟩
]

theorem screenA135500Block11456_11488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11456 screenA135500Boundary11488 screenA135500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11456 screenA135500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11488_11520 : List CellEndpoint := [
  ⟨3272119,3575713⟩,
  ⟨3272068,3575667⟩,
  ⟨3272017,3575622⟩,
  ⟨3271966,3575576⟩,
  ⟨3271916,3575531⟩,
  ⟨3271865,3575485⟩,
  ⟨3271814,3575440⟩,
  ⟨3271763,3575394⟩,
  ⟨3271712,3575349⟩,
  ⟨3271661,3575303⟩,
  ⟨3271611,3575258⟩,
  ⟨3271560,3575212⟩,
  ⟨3271509,3575167⟩,
  ⟨3271458,3575121⟩,
  ⟨3271407,3575076⟩,
  ⟨3271356,3575030⟩,
  ⟨3271306,3574985⟩,
  ⟨3271255,3574939⟩,
  ⟨3271204,3574894⟩,
  ⟨3271153,3574848⟩,
  ⟨3271102,3574803⟩,
  ⟨3271052,3574757⟩,
  ⟨3271001,3574712⟩,
  ⟨3270950,3574666⟩,
  ⟨3270899,3574621⟩,
  ⟨3270849,3574575⟩,
  ⟨3270798,3574530⟩,
  ⟨3270747,3574485⟩,
  ⟨3270696,3574439⟩,
  ⟨3270645,3574394⟩,
  ⟨3270595,3574348⟩,
  ⟨3270544,3574303⟩
]

theorem screenA135500Block11488_11520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11488 screenA135500Boundary11520 screenA135500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11488 screenA135500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11520_11552 : List CellEndpoint := [
  ⟨3270493,3574257⟩,
  ⟨3270442,3574212⟩,
  ⟨3270392,3574167⟩,
  ⟨3270341,3574121⟩,
  ⟨3270290,3574076⟩,
  ⟨3270239,3574030⟩,
  ⟨3270189,3573985⟩,
  ⟨3270138,3573939⟩,
  ⟨3270087,3573894⟩,
  ⟨3270037,3573849⟩,
  ⟨3269986,3573803⟩,
  ⟨3269935,3573758⟩,
  ⟨3269884,3573712⟩,
  ⟨3269834,3573667⟩,
  ⟨3269783,3573622⟩,
  ⟨3269732,3573576⟩,
  ⟨3269682,3573531⟩,
  ⟨3269631,3573486⟩,
  ⟨3269580,3573440⟩,
  ⟨3269529,3573395⟩,
  ⟨3269479,3573349⟩,
  ⟨3269428,3573304⟩,
  ⟨3269377,3573259⟩,
  ⟨3269327,3573213⟩,
  ⟨3269276,3573168⟩,
  ⟨3269225,3573123⟩,
  ⟨3269175,3573077⟩,
  ⟨3269124,3573032⟩,
  ⟨3269073,3572987⟩,
  ⟨3269023,3572941⟩,
  ⟨3268972,3572896⟩,
  ⟨3268922,3572851⟩
]

theorem screenA135500Block11520_11552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11520 screenA135500Boundary11552 screenA135500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11520 screenA135500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11552_11584 : List CellEndpoint := [
  ⟨3268871,3572805⟩,
  ⟨3268820,3572760⟩,
  ⟨3268770,3572715⟩,
  ⟨3268719,3572669⟩,
  ⟨3268668,3572624⟩,
  ⟨3268618,3572579⟩,
  ⟨3268567,3572534⟩,
  ⟨3268516,3572488⟩,
  ⟨3268466,3572443⟩,
  ⟨3268415,3572398⟩,
  ⟨3268365,3572352⟩,
  ⟨3268314,3572307⟩,
  ⟨3268263,3572262⟩,
  ⟨3268213,3572216⟩,
  ⟨3268162,3572171⟩,
  ⟨3268112,3572126⟩,
  ⟨3268061,3572081⟩,
  ⟨3268010,3572035⟩,
  ⟨3267960,3571990⟩,
  ⟨3267909,3571945⟩,
  ⟨3267859,3571900⟩,
  ⟨3267808,3571854⟩,
  ⟨3267758,3571809⟩,
  ⟨3267707,3571764⟩,
  ⟨3267656,3571719⟩,
  ⟨3267606,3571673⟩,
  ⟨3267555,3571628⟩,
  ⟨3267505,3571583⟩,
  ⟨3267454,3571538⟩,
  ⟨3267404,3571493⟩,
  ⟨3267353,3571447⟩,
  ⟨3267303,3571402⟩
]

theorem screenA135500Block11552_11584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11552 screenA135500Boundary11584 screenA135500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11552 screenA135500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11584_11616 : List CellEndpoint := [
  ⟨3267252,3571357⟩,
  ⟨3267201,3571312⟩,
  ⟨3267151,3571266⟩,
  ⟨3267100,3571221⟩,
  ⟨3267050,3571176⟩,
  ⟨3266999,3571131⟩,
  ⟨3266949,3571086⟩,
  ⟨3266898,3571040⟩,
  ⟨3266848,3570995⟩,
  ⟨3266797,3570950⟩,
  ⟨3266747,3570905⟩,
  ⟨3266696,3570860⟩,
  ⟨3266646,3570815⟩,
  ⟨3266595,3570769⟩,
  ⟨3266545,3570724⟩,
  ⟨3266494,3570679⟩,
  ⟨3266444,3570634⟩,
  ⟨3266393,3570589⟩,
  ⟨3266343,3570544⟩,
  ⟨3266292,3570498⟩,
  ⟨3266242,3570453⟩,
  ⟨3266191,3570408⟩,
  ⟨3266141,3570363⟩,
  ⟨3266090,3570318⟩,
  ⟨3266040,3570273⟩,
  ⟨3265990,3570228⟩,
  ⟨3265939,3570182⟩,
  ⟨3265889,3570137⟩,
  ⟨3265838,3570092⟩,
  ⟨3265788,3570047⟩,
  ⟨3265737,3570002⟩,
  ⟨3265687,3569957⟩
]

theorem screenA135500Block11584_11616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11584 screenA135500Boundary11616 screenA135500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11584 screenA135500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11616_11648 : List CellEndpoint := [
  ⟨3265636,3569912⟩,
  ⟨3265586,3569867⟩,
  ⟨3265536,3569822⟩,
  ⟨3265485,3569777⟩,
  ⟨3265435,3569731⟩,
  ⟨3265384,3569686⟩,
  ⟨3265334,3569641⟩,
  ⟨3265283,3569596⟩,
  ⟨3265233,3569551⟩,
  ⟨3265183,3569506⟩,
  ⟨3265132,3569461⟩,
  ⟨3265082,3569416⟩,
  ⟨3265031,3569371⟩,
  ⟨3264981,3569326⟩,
  ⟨3264931,3569281⟩,
  ⟨3264880,3569236⟩,
  ⟨3264830,3569191⟩,
  ⟨3264779,3569146⟩,
  ⟨3264729,3569101⟩,
  ⟨3264679,3569055⟩,
  ⟨3264628,3569010⟩,
  ⟨3264578,3568965⟩,
  ⟨3264528,3568920⟩,
  ⟨3264477,3568875⟩,
  ⟨3264427,3568830⟩,
  ⟨3264377,3568785⟩,
  ⟨3264326,3568740⟩,
  ⟨3264276,3568695⟩,
  ⟨3264226,3568650⟩,
  ⟨3264175,3568605⟩,
  ⟨3264125,3568560⟩,
  ⟨3264075,3568515⟩
]

theorem screenA135500Block11616_11648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11616 screenA135500Boundary11648 screenA135500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11616 screenA135500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11648_11680 : List CellEndpoint := [
  ⟨3264024,3568470⟩,
  ⟨3263974,3568425⟩,
  ⟨3263924,3568380⟩,
  ⟨3263873,3568335⟩,
  ⟨3263823,3568290⟩,
  ⟨3263773,3568245⟩,
  ⟨3263722,3568200⟩,
  ⟨3263672,3568155⟩,
  ⟨3263622,3568110⟩,
  ⟨3263571,3568065⟩,
  ⟨3263521,3568020⟩,
  ⟨3263471,3567975⟩,
  ⟨3263421,3567931⟩,
  ⟨3263370,3567886⟩,
  ⟨3263320,3567841⟩,
  ⟨3263270,3567796⟩,
  ⟨3263219,3567751⟩,
  ⟨3263169,3567706⟩,
  ⟨3263119,3567661⟩,
  ⟨3263069,3567616⟩,
  ⟨3263018,3567571⟩,
  ⟨3262968,3567526⟩,
  ⟨3262918,3567481⟩,
  ⟨3262868,3567436⟩,
  ⟨3262817,3567391⟩,
  ⟨3262767,3567346⟩,
  ⟨3262717,3567301⟩,
  ⟨3262667,3567257⟩,
  ⟨3262616,3567212⟩,
  ⟨3262566,3567167⟩,
  ⟨3262516,3567122⟩,
  ⟨3262466,3567077⟩
]

theorem screenA135500Block11648_11680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11648 screenA135500Boundary11680 screenA135500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11648 screenA135500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11680_11712 : List CellEndpoint := [
  ⟨3262416,3567032⟩,
  ⟨3262365,3566987⟩,
  ⟨3262315,3566942⟩,
  ⟨3262265,3566897⟩,
  ⟨3262215,3566853⟩,
  ⟨3262165,3566808⟩,
  ⟨3262114,3566763⟩,
  ⟨3262064,3566718⟩,
  ⟨3262014,3566673⟩,
  ⟨3261964,3566628⟩,
  ⟨3261914,3566583⟩,
  ⟨3261863,3566539⟩,
  ⟨3261813,3566494⟩,
  ⟨3261763,3566449⟩,
  ⟨3261713,3566404⟩,
  ⟨3261663,3566359⟩,
  ⟨3261613,3566314⟩,
  ⟨3261562,3566269⟩,
  ⟨3261512,3566225⟩,
  ⟨3261462,3566180⟩,
  ⟨3261412,3566135⟩,
  ⟨3261362,3566090⟩,
  ⟨3261312,3566045⟩,
  ⟨3261261,3566001⟩,
  ⟨3261211,3565956⟩,
  ⟨3261161,3565911⟩,
  ⟨3261111,3565866⟩,
  ⟨3261061,3565821⟩,
  ⟨3261011,3565777⟩,
  ⟨3260961,3565732⟩,
  ⟨3260910,3565687⟩,
  ⟨3260860,3565642⟩
]

theorem screenA135500Block11680_11712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11680 screenA135500Boundary11712 screenA135500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11680 screenA135500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11712_11744 : List CellEndpoint := [
  ⟨3260810,3565597⟩,
  ⟨3260760,3565553⟩,
  ⟨3260710,3565508⟩,
  ⟨3260660,3565463⟩,
  ⟨3260610,3565418⟩,
  ⟨3260560,3565374⟩,
  ⟨3260509,3565329⟩,
  ⟨3260459,3565284⟩,
  ⟨3260409,3565239⟩,
  ⟨3260359,3565194⟩,
  ⟨3260309,3565150⟩,
  ⟨3260259,3565105⟩,
  ⟨3260209,3565060⟩,
  ⟨3260159,3565016⟩,
  ⟨3260109,3564971⟩,
  ⟨3260059,3564926⟩,
  ⟨3260009,3564881⟩,
  ⟨3259958,3564837⟩,
  ⟨3259908,3564792⟩,
  ⟨3259858,3564747⟩,
  ⟨3259808,3564702⟩,
  ⟨3259758,3564658⟩,
  ⟨3259708,3564613⟩,
  ⟨3259658,3564568⟩,
  ⟨3259608,3564524⟩,
  ⟨3259558,3564479⟩,
  ⟨3259508,3564434⟩,
  ⟨3259458,3564390⟩,
  ⟨3259408,3564345⟩,
  ⟨3259358,3564300⟩,
  ⟨3259308,3564255⟩,
  ⟨3259258,3564211⟩
]

theorem screenA135500Block11712_11744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11712 screenA135500Boundary11744 screenA135500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11712 screenA135500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11744_11776 : List CellEndpoint := [
  ⟨3259208,3564166⟩,
  ⟨3259158,3564121⟩,
  ⟨3259108,3564077⟩,
  ⟨3259058,3564032⟩,
  ⟨3259008,3563987⟩,
  ⟨3258958,3563943⟩,
  ⟨3258908,3563898⟩,
  ⟨3258858,3563853⟩,
  ⟨3258808,3563809⟩,
  ⟨3258758,3563764⟩,
  ⟨3258708,3563719⟩,
  ⟨3258658,3563675⟩,
  ⟨3258608,3563630⟩,
  ⟨3258558,3563586⟩,
  ⟨3258508,3563541⟩,
  ⟨3258458,3563496⟩,
  ⟨3258408,3563452⟩,
  ⟨3258358,3563407⟩,
  ⟨3258308,3563362⟩,
  ⟨3258258,3563318⟩,
  ⟨3258208,3563273⟩,
  ⟨3258158,3563229⟩,
  ⟨3258108,3563184⟩,
  ⟨3258058,3563139⟩,
  ⟨3258008,3563095⟩,
  ⟨3257958,3563050⟩,
  ⟨3257908,3563006⟩,
  ⟨3257858,3562961⟩,
  ⟨3257809,3562916⟩,
  ⟨3257759,3562872⟩,
  ⟨3257709,3562827⟩,
  ⟨3257659,3562783⟩
]

theorem screenA135500Block11744_11776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11744 screenA135500Boundary11776 screenA135500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11744 screenA135500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11264_11328 : List CellEndpoint := screenA135500Rows11264_11296++screenA135500Rows11296_11328
theorem screenA135500Block11264_11328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary11328 screenA135500Rows11264_11328 :=
  screenA135500Block11264_11296.append screenA135500Block11296_11328

def screenA135500Rows11328_11392 : List CellEndpoint := screenA135500Rows11328_11360++screenA135500Rows11360_11392
theorem screenA135500Block11328_11392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11328 screenA135500Boundary11392 screenA135500Rows11328_11392 :=
  screenA135500Block11328_11360.append screenA135500Block11360_11392

def screenA135500Rows11264_11392 : List CellEndpoint := screenA135500Rows11264_11328++screenA135500Rows11328_11392
theorem screenA135500Block11264_11392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary11392 screenA135500Rows11264_11392 :=
  screenA135500Block11264_11328.append screenA135500Block11328_11392

def screenA135500Rows11392_11456 : List CellEndpoint := screenA135500Rows11392_11424++screenA135500Rows11424_11456
theorem screenA135500Block11392_11456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11392 screenA135500Boundary11456 screenA135500Rows11392_11456 :=
  screenA135500Block11392_11424.append screenA135500Block11424_11456

def screenA135500Rows11456_11520 : List CellEndpoint := screenA135500Rows11456_11488++screenA135500Rows11488_11520
theorem screenA135500Block11456_11520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11456 screenA135500Boundary11520 screenA135500Rows11456_11520 :=
  screenA135500Block11456_11488.append screenA135500Block11488_11520

def screenA135500Rows11392_11520 : List CellEndpoint := screenA135500Rows11392_11456++screenA135500Rows11456_11520
theorem screenA135500Block11392_11520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11392 screenA135500Boundary11520 screenA135500Rows11392_11520 :=
  screenA135500Block11392_11456.append screenA135500Block11456_11520

def screenA135500Rows11264_11520 : List CellEndpoint := screenA135500Rows11264_11392++screenA135500Rows11392_11520
theorem screenA135500Block11264_11520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary11520 screenA135500Rows11264_11520 :=
  screenA135500Block11264_11392.append screenA135500Block11392_11520

def screenA135500Rows11520_11584 : List CellEndpoint := screenA135500Rows11520_11552++screenA135500Rows11552_11584
theorem screenA135500Block11520_11584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11520 screenA135500Boundary11584 screenA135500Rows11520_11584 :=
  screenA135500Block11520_11552.append screenA135500Block11552_11584

def screenA135500Rows11584_11648 : List CellEndpoint := screenA135500Rows11584_11616++screenA135500Rows11616_11648
theorem screenA135500Block11584_11648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11584 screenA135500Boundary11648 screenA135500Rows11584_11648 :=
  screenA135500Block11584_11616.append screenA135500Block11616_11648

def screenA135500Rows11520_11648 : List CellEndpoint := screenA135500Rows11520_11584++screenA135500Rows11584_11648
theorem screenA135500Block11520_11648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11520 screenA135500Boundary11648 screenA135500Rows11520_11648 :=
  screenA135500Block11520_11584.append screenA135500Block11584_11648

def screenA135500Rows11648_11712 : List CellEndpoint := screenA135500Rows11648_11680++screenA135500Rows11680_11712
theorem screenA135500Block11648_11712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11648 screenA135500Boundary11712 screenA135500Rows11648_11712 :=
  screenA135500Block11648_11680.append screenA135500Block11680_11712

def screenA135500Rows11712_11776 : List CellEndpoint := screenA135500Rows11712_11744++screenA135500Rows11744_11776
theorem screenA135500Block11712_11776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11712 screenA135500Boundary11776 screenA135500Rows11712_11776 :=
  screenA135500Block11712_11744.append screenA135500Block11744_11776

def screenA135500Rows11648_11776 : List CellEndpoint := screenA135500Rows11648_11712++screenA135500Rows11712_11776
theorem screenA135500Block11648_11776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11648 screenA135500Boundary11776 screenA135500Rows11648_11776 :=
  screenA135500Block11648_11712.append screenA135500Block11712_11776

def screenA135500Rows11520_11776 : List CellEndpoint := screenA135500Rows11520_11648++screenA135500Rows11648_11776
theorem screenA135500Block11520_11776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11520 screenA135500Boundary11776 screenA135500Rows11520_11776 :=
  screenA135500Block11520_11648.append screenA135500Block11648_11776

def screenA135500Rows11264_11776 : List CellEndpoint := screenA135500Rows11264_11520++screenA135500Rows11520_11776
theorem screenA135500Block11264_11776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary11776 screenA135500Rows11264_11776 :=
  screenA135500Block11264_11520.append screenA135500Block11520_11776

end V8.RealModel.ScreenGrid
