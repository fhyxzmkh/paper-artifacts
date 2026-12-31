import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows13568_13600 : List CellEndpoint := [
  ⟨3076107,3400938⟩,
  ⟨3076061,3400898⟩,
  ⟨3076014,3400857⟩,
  ⟨3075968,3400817⟩,
  ⟨3075921,3400777⟩,
  ⟨3075874,3400737⟩,
  ⟨3075828,3400696⟩,
  ⟨3075781,3400656⟩,
  ⟨3075735,3400616⟩,
  ⟨3075688,3400576⟩,
  ⟨3075642,3400535⟩,
  ⟨3075595,3400495⟩,
  ⟨3075549,3400455⟩,
  ⟨3075502,3400414⟩,
  ⟨3075456,3400374⟩,
  ⟨3075409,3400334⟩,
  ⟨3075363,3400294⟩,
  ⟨3075316,3400253⟩,
  ⟨3075270,3400213⟩,
  ⟨3075224,3400173⟩,
  ⟨3075177,3400133⟩,
  ⟨3075131,3400092⟩,
  ⟨3075084,3400052⟩,
  ⟨3075038,3400012⟩,
  ⟨3074991,3399972⟩,
  ⟨3074945,3399931⟩,
  ⟨3074898,3399891⟩,
  ⟨3074852,3399851⟩,
  ⟨3074805,3399811⟩,
  ⟨3074759,3399771⟩,
  ⟨3074712,3399730⟩,
  ⟨3074666,3399690⟩
]

theorem screenExample100000Block13568_13600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13568 screenExample100000Boundary13600 screenExample100000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13568 screenExample100000Rows13568_13600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13600_13632 : List CellEndpoint := [
  ⟨3074619,3399650⟩,
  ⟨3074573,3399610⟩,
  ⟨3074527,3399569⟩,
  ⟨3074480,3399529⟩,
  ⟨3074434,3399489⟩,
  ⟨3074387,3399449⟩,
  ⟨3074341,3399409⟩,
  ⟨3074294,3399368⟩,
  ⟨3074248,3399328⟩,
  ⟨3074202,3399288⟩,
  ⟨3074155,3399248⟩,
  ⟨3074109,3399208⟩,
  ⟨3074062,3399168⟩,
  ⟨3074016,3399127⟩,
  ⟨3073969,3399087⟩,
  ⟨3073923,3399047⟩,
  ⟨3073877,3399007⟩,
  ⟨3073830,3398967⟩,
  ⟨3073784,3398926⟩,
  ⟨3073737,3398886⟩,
  ⟨3073691,3398846⟩,
  ⟨3073645,3398806⟩,
  ⟨3073598,3398766⟩,
  ⟨3073552,3398726⟩,
  ⟨3073506,3398685⟩,
  ⟨3073459,3398645⟩,
  ⟨3073413,3398605⟩,
  ⟨3073366,3398565⟩,
  ⟨3073320,3398525⟩,
  ⟨3073274,3398485⟩,
  ⟨3073227,3398445⟩,
  ⟨3073181,3398404⟩
]

theorem screenExample100000Block13600_13632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13600 screenExample100000Boundary13632 screenExample100000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13600 screenExample100000Rows13600_13632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13632_13664 : List CellEndpoint := [
  ⟨3073135,3398364⟩,
  ⟨3073088,3398324⟩,
  ⟨3073042,3398284⟩,
  ⟨3072995,3398244⟩,
  ⟨3072949,3398204⟩,
  ⟨3072903,3398164⟩,
  ⟨3072856,3398124⟩,
  ⟨3072810,3398083⟩,
  ⟨3072764,3398043⟩,
  ⟨3072717,3398003⟩,
  ⟨3072671,3397963⟩,
  ⟨3072625,3397923⟩,
  ⟨3072578,3397883⟩,
  ⟨3072532,3397843⟩,
  ⟨3072486,3397803⟩,
  ⟨3072439,3397763⟩,
  ⟨3072393,3397723⟩,
  ⟨3072347,3397682⟩,
  ⟨3072300,3397642⟩,
  ⟨3072254,3397602⟩,
  ⟨3072208,3397562⟩,
  ⟨3072161,3397522⟩,
  ⟨3072115,3397482⟩,
  ⟨3072069,3397442⟩,
  ⟨3072022,3397402⟩,
  ⟨3071976,3397362⟩,
  ⟨3071930,3397322⟩,
  ⟨3071883,3397282⟩,
  ⟨3071837,3397242⟩,
  ⟨3071791,3397202⟩,
  ⟨3071744,3397161⟩,
  ⟨3071698,3397121⟩
]

theorem screenExample100000Block13632_13664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13632 screenExample100000Boundary13664 screenExample100000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13632 screenExample100000Rows13632_13664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13664_13696 : List CellEndpoint := [
  ⟨3071652,3397081⟩,
  ⟨3071605,3397041⟩,
  ⟨3071559,3397001⟩,
  ⟨3071513,3396961⟩,
  ⟨3071467,3396921⟩,
  ⟨3071420,3396881⟩,
  ⟨3071374,3396841⟩,
  ⟨3071328,3396801⟩,
  ⟨3071281,3396761⟩,
  ⟨3071235,3396721⟩,
  ⟨3071189,3396681⟩,
  ⟨3071143,3396641⟩,
  ⟨3071096,3396601⟩,
  ⟨3071050,3396561⟩,
  ⟨3071004,3396521⟩,
  ⟨3070958,3396481⟩,
  ⟨3070911,3396441⟩,
  ⟨3070865,3396401⟩,
  ⟨3070819,3396361⟩,
  ⟨3070772,3396321⟩,
  ⟨3070726,3396281⟩,
  ⟨3070680,3396241⟩,
  ⟨3070634,3396201⟩,
  ⟨3070588,3396161⟩,
  ⟨3070541,3396121⟩,
  ⟨3070495,3396081⟩,
  ⟨3070449,3396041⟩,
  ⟨3070403,3396001⟩,
  ⟨3070356,3395961⟩,
  ⟨3070310,3395921⟩,
  ⟨3070264,3395881⟩,
  ⟨3070218,3395841⟩
]

theorem screenExample100000Block13664_13696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13664 screenExample100000Boundary13696 screenExample100000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13664 screenExample100000Rows13664_13696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13696_13728 : List CellEndpoint := [
  ⟨3070171,3395801⟩,
  ⟨3070125,3395761⟩,
  ⟨3070079,3395721⟩,
  ⟨3070033,3395681⟩,
  ⟨3069987,3395641⟩,
  ⟨3069940,3395601⟩,
  ⟨3069894,3395561⟩,
  ⟨3069848,3395521⟩,
  ⟨3069802,3395481⟩,
  ⟨3069756,3395441⟩,
  ⟨3069709,3395401⟩,
  ⟨3069663,3395361⟩,
  ⟨3069617,3395322⟩,
  ⟨3069571,3395282⟩,
  ⟨3069525,3395242⟩,
  ⟨3069478,3395202⟩,
  ⟨3069432,3395162⟩,
  ⟨3069386,3395122⟩,
  ⟨3069340,3395082⟩,
  ⟨3069294,3395042⟩,
  ⟨3069248,3395002⟩,
  ⟨3069201,3394962⟩,
  ⟨3069155,3394922⟩,
  ⟨3069109,3394882⟩,
  ⟨3069063,3394842⟩,
  ⟨3069017,3394802⟩,
  ⟨3068971,3394763⟩,
  ⟨3068924,3394723⟩,
  ⟨3068878,3394683⟩,
  ⟨3068832,3394643⟩,
  ⟨3068786,3394603⟩,
  ⟨3068740,3394563⟩
]

theorem screenExample100000Block13696_13728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13696 screenExample100000Boundary13728 screenExample100000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13696 screenExample100000Rows13696_13728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13728_13760 : List CellEndpoint := [
  ⟨3068694,3394523⟩,
  ⟨3068648,3394483⟩,
  ⟨3068601,3394443⟩,
  ⟨3068555,3394404⟩,
  ⟨3068509,3394364⟩,
  ⟨3068463,3394324⟩,
  ⟨3068417,3394284⟩,
  ⟨3068371,3394244⟩,
  ⟨3068325,3394204⟩,
  ⟨3068279,3394164⟩,
  ⟨3068232,3394124⟩,
  ⟨3068186,3394085⟩,
  ⟨3068140,3394045⟩,
  ⟨3068094,3394005⟩,
  ⟨3068048,3393965⟩,
  ⟨3068002,3393925⟩,
  ⟨3067956,3393885⟩,
  ⟨3067910,3393845⟩,
  ⟨3067864,3393806⟩,
  ⟨3067818,3393766⟩,
  ⟨3067771,3393726⟩,
  ⟨3067725,3393686⟩,
  ⟨3067679,3393646⟩,
  ⟨3067633,3393606⟩,
  ⟨3067587,3393566⟩,
  ⟨3067541,3393527⟩,
  ⟨3067495,3393487⟩,
  ⟨3067449,3393447⟩,
  ⟨3067403,3393407⟩,
  ⟨3067357,3393367⟩,
  ⟨3067311,3393328⟩,
  ⟨3067265,3393288⟩
]

theorem screenExample100000Block13728_13760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13728 screenExample100000Boundary13760 screenExample100000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13728 screenExample100000Rows13728_13760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13760_13792 : List CellEndpoint := [
  ⟨3067219,3393248⟩,
  ⟨3067173,3393208⟩,
  ⟨3067126,3393168⟩,
  ⟨3067080,3393128⟩,
  ⟨3067034,3393089⟩,
  ⟨3066988,3393049⟩,
  ⟨3066942,3393009⟩,
  ⟨3066896,3392969⟩,
  ⟨3066850,3392929⟩,
  ⟨3066804,3392890⟩,
  ⟨3066758,3392850⟩,
  ⟨3066712,3392810⟩,
  ⟨3066666,3392770⟩,
  ⟨3066620,3392731⟩,
  ⟨3066574,3392691⟩,
  ⟨3066528,3392651⟩,
  ⟨3066482,3392611⟩,
  ⟨3066436,3392571⟩,
  ⟨3066390,3392532⟩,
  ⟨3066344,3392492⟩,
  ⟨3066298,3392452⟩,
  ⟨3066252,3392412⟩,
  ⟨3066206,3392373⟩,
  ⟨3066160,3392333⟩,
  ⟨3066114,3392293⟩,
  ⟨3066068,3392253⟩,
  ⟨3066022,3392214⟩,
  ⟨3065976,3392174⟩,
  ⟨3065930,3392134⟩,
  ⟨3065884,3392094⟩,
  ⟨3065838,3392055⟩,
  ⟨3065792,3392015⟩
]

theorem screenExample100000Block13760_13792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13760 screenExample100000Boundary13792 screenExample100000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13760 screenExample100000Rows13760_13792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13792_13824 : List CellEndpoint := [
  ⟨3065746,3391975⟩,
  ⟨3065700,3391935⟩,
  ⟨3065654,3391896⟩,
  ⟨3065608,3391856⟩,
  ⟨3065562,3391816⟩,
  ⟨3065516,3391777⟩,
  ⟨3065470,3391737⟩,
  ⟨3065424,3391697⟩,
  ⟨3065378,3391657⟩,
  ⟨3065332,3391618⟩,
  ⟨3065286,3391578⟩,
  ⟨3065240,3391538⟩,
  ⟨3065194,3391499⟩,
  ⟨3065148,3391459⟩,
  ⟨3065102,3391419⟩,
  ⟨3065056,3391379⟩,
  ⟨3065010,3391340⟩,
  ⟨3064964,3391300⟩,
  ⟨3064918,3391260⟩,
  ⟨3064872,3391221⟩,
  ⟨3064826,3391181⟩,
  ⟨3064780,3391141⟩,
  ⟨3064734,3391102⟩,
  ⟨3064688,3391062⟩,
  ⟨3064643,3391022⟩,
  ⟨3064597,3390983⟩,
  ⟨3064551,3390943⟩,
  ⟨3064505,3390903⟩,
  ⟨3064459,3390864⟩,
  ⟨3064413,3390824⟩,
  ⟨3064367,3390784⟩,
  ⟨3064321,3390745⟩
]

theorem screenExample100000Block13792_13824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13792 screenExample100000Boundary13824 screenExample100000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13792 screenExample100000Rows13792_13824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13568_13632 : List CellEndpoint := screenExample100000Rows13568_13600++screenExample100000Rows13600_13632
theorem screenExample100000Block13568_13632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13568 screenExample100000Boundary13632 screenExample100000Rows13568_13632 :=
  screenExample100000Block13568_13600.append screenExample100000Block13600_13632

def screenExample100000Rows13632_13696 : List CellEndpoint := screenExample100000Rows13632_13664++screenExample100000Rows13664_13696
theorem screenExample100000Block13632_13696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13632 screenExample100000Boundary13696 screenExample100000Rows13632_13696 :=
  screenExample100000Block13632_13664.append screenExample100000Block13664_13696

def screenExample100000Rows13568_13696 : List CellEndpoint := screenExample100000Rows13568_13632++screenExample100000Rows13632_13696
theorem screenExample100000Block13568_13696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13568 screenExample100000Boundary13696 screenExample100000Rows13568_13696 :=
  screenExample100000Block13568_13632.append screenExample100000Block13632_13696

def screenExample100000Rows13696_13760 : List CellEndpoint := screenExample100000Rows13696_13728++screenExample100000Rows13728_13760
theorem screenExample100000Block13696_13760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13696 screenExample100000Boundary13760 screenExample100000Rows13696_13760 :=
  screenExample100000Block13696_13728.append screenExample100000Block13728_13760

def screenExample100000Rows13760_13824 : List CellEndpoint := screenExample100000Rows13760_13792++screenExample100000Rows13792_13824
theorem screenExample100000Block13760_13824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13760 screenExample100000Boundary13824 screenExample100000Rows13760_13824 :=
  screenExample100000Block13760_13792.append screenExample100000Block13792_13824

def screenExample100000Rows13696_13824 : List CellEndpoint := screenExample100000Rows13696_13760++screenExample100000Rows13760_13824
theorem screenExample100000Block13696_13824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13696 screenExample100000Boundary13824 screenExample100000Rows13696_13824 :=
  screenExample100000Block13696_13760.append screenExample100000Block13760_13824

def screenExample100000Rows13568_13824 : List CellEndpoint := screenExample100000Rows13568_13696++screenExample100000Rows13696_13824
theorem screenExample100000Block13568_13824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13568 screenExample100000Boundary13824 screenExample100000Rows13568_13824 :=
  screenExample100000Block13568_13696.append screenExample100000Block13696_13824

end V8.RealModel.ScreenGrid
