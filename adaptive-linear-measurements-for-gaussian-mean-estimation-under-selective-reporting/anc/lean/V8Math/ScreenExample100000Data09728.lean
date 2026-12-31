import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows09728_09760 : List CellEndpoint := [
  ⟨3277014,3578767⟩,
  ⟨3276955,3578714⟩,
  ⟨3276895,3578660⟩,
  ⟨3276836,3578606⟩,
  ⟨3276776,3578553⟩,
  ⟨3276717,3578499⟩,
  ⟨3276657,3578445⟩,
  ⟨3276598,3578391⟩,
  ⟨3276538,3578338⟩,
  ⟨3276479,3578284⟩,
  ⟨3276419,3578230⟩,
  ⟨3276360,3578177⟩,
  ⟨3276301,3578123⟩,
  ⟨3276241,3578069⟩,
  ⟨3276182,3578016⟩,
  ⟨3276122,3577962⟩,
  ⟨3276063,3577908⟩,
  ⟨3276003,3577855⟩,
  ⟨3275944,3577801⟩,
  ⟨3275884,3577747⟩,
  ⟨3275825,3577694⟩,
  ⟨3275765,3577640⟩,
  ⟨3275706,3577586⟩,
  ⟨3275647,3577533⟩,
  ⟨3275587,3577479⟩,
  ⟨3275528,3577426⟩,
  ⟨3275468,3577372⟩,
  ⟨3275409,3577318⟩,
  ⟨3275350,3577265⟩,
  ⟨3275290,3577211⟩,
  ⟨3275231,3577157⟩,
  ⟨3275171,3577104⟩
]

theorem screenExample100000Block09728_09760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09728 screenExample100000Boundary09760 screenExample100000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9728 screenExample100000Rows09728_09760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09760_09792 : List CellEndpoint := [
  ⟨3275112,3577050⟩,
  ⟨3275053,3576997⟩,
  ⟨3274993,3576943⟩,
  ⟨3274934,3576890⟩,
  ⟨3274874,3576836⟩,
  ⟨3274815,3576782⟩,
  ⟨3274756,3576729⟩,
  ⟨3274696,3576675⟩,
  ⟨3274637,3576622⟩,
  ⟨3274578,3576568⟩,
  ⟨3274518,3576515⟩,
  ⟨3274459,3576461⟩,
  ⟨3274400,3576408⟩,
  ⟨3274340,3576354⟩,
  ⟨3274281,3576301⟩,
  ⟨3274222,3576247⟩,
  ⟨3274162,3576194⟩,
  ⟨3274103,3576140⟩,
  ⟨3274044,3576087⟩,
  ⟨3273985,3576033⟩,
  ⟨3273925,3575980⟩,
  ⟨3273866,3575926⟩,
  ⟨3273807,3575873⟩,
  ⟨3273747,3575819⟩,
  ⟨3273688,3575766⟩,
  ⟨3273629,3575712⟩,
  ⟨3273570,3575659⟩,
  ⟨3273510,3575605⟩,
  ⟨3273451,3575552⟩,
  ⟨3273392,3575498⟩,
  ⟨3273333,3575445⟩,
  ⟨3273273,3575391⟩
]

theorem screenExample100000Block09760_09792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09760 screenExample100000Boundary09792 screenExample100000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9760 screenExample100000Rows09760_09792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09792_09824 : List CellEndpoint := [
  ⟨3273214,3575338⟩,
  ⟨3273155,3575285⟩,
  ⟨3273096,3575231⟩,
  ⟨3273036,3575178⟩,
  ⟨3272977,3575124⟩,
  ⟨3272918,3575071⟩,
  ⟨3272859,3575017⟩,
  ⟨3272800,3574964⟩,
  ⟨3272740,3574911⟩,
  ⟨3272681,3574857⟩,
  ⟨3272622,3574804⟩,
  ⟨3272563,3574751⟩,
  ⟨3272504,3574697⟩,
  ⟨3272445,3574644⟩,
  ⟨3272385,3574590⟩,
  ⟨3272326,3574537⟩,
  ⟨3272267,3574484⟩,
  ⟨3272208,3574430⟩,
  ⟨3272149,3574377⟩,
  ⟨3272090,3574324⟩,
  ⟨3272031,3574270⟩,
  ⟨3271971,3574217⟩,
  ⟨3271912,3574164⟩,
  ⟨3271853,3574110⟩,
  ⟨3271794,3574057⟩,
  ⟨3271735,3574004⟩,
  ⟨3271676,3573950⟩,
  ⟨3271617,3573897⟩,
  ⟨3271558,3573844⟩,
  ⟨3271499,3573790⟩,
  ⟨3271439,3573737⟩,
  ⟨3271380,3573684⟩
]

theorem screenExample100000Block09792_09824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09792 screenExample100000Boundary09824 screenExample100000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9792 screenExample100000Rows09792_09824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09824_09856 : List CellEndpoint := [
  ⟨3271321,3573631⟩,
  ⟨3271262,3573577⟩,
  ⟨3271203,3573524⟩,
  ⟨3271144,3573471⟩,
  ⟨3271085,3573417⟩,
  ⟨3271026,3573364⟩,
  ⟨3270967,3573311⟩,
  ⟨3270908,3573258⟩,
  ⟨3270849,3573204⟩,
  ⟨3270790,3573151⟩,
  ⟨3270731,3573098⟩,
  ⟨3270672,3573045⟩,
  ⟨3270613,3572992⟩,
  ⟨3270554,3572938⟩,
  ⟨3270495,3572885⟩,
  ⟨3270436,3572832⟩,
  ⟨3270377,3572779⟩,
  ⟨3270318,3572725⟩,
  ⟨3270259,3572672⟩,
  ⟨3270200,3572619⟩,
  ⟨3270141,3572566⟩,
  ⟨3270082,3572513⟩,
  ⟨3270023,3572460⟩,
  ⟨3269964,3572406⟩,
  ⟨3269905,3572353⟩,
  ⟨3269846,3572300⟩,
  ⟨3269787,3572247⟩,
  ⟨3269728,3572194⟩,
  ⟨3269669,3572141⟩,
  ⟨3269610,3572087⟩,
  ⟨3269551,3572034⟩,
  ⟨3269492,3571981⟩
]

theorem screenExample100000Block09824_09856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09824 screenExample100000Boundary09856 screenExample100000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9824 screenExample100000Rows09824_09856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09856_09888 : List CellEndpoint := [
  ⟨3269433,3571928⟩,
  ⟨3269374,3571875⟩,
  ⟨3269315,3571822⟩,
  ⟨3269256,3571769⟩,
  ⟨3269197,3571715⟩,
  ⟨3269138,3571662⟩,
  ⟨3269079,3571609⟩,
  ⟨3269020,3571556⟩,
  ⟨3268962,3571503⟩,
  ⟨3268903,3571450⟩,
  ⟨3268844,3571397⟩,
  ⟨3268785,3571344⟩,
  ⟨3268726,3571291⟩,
  ⟨3268667,3571238⟩,
  ⟨3268608,3571185⟩,
  ⟨3268549,3571132⟩,
  ⟨3268491,3571078⟩,
  ⟨3268432,3571025⟩,
  ⟨3268373,3570972⟩,
  ⟨3268314,3570919⟩,
  ⟨3268255,3570866⟩,
  ⟨3268196,3570813⟩,
  ⟨3268137,3570760⟩,
  ⟨3268079,3570707⟩,
  ⟨3268020,3570654⟩,
  ⟨3267961,3570601⟩,
  ⟨3267902,3570548⟩,
  ⟨3267843,3570495⟩,
  ⟨3267785,3570442⟩,
  ⟨3267726,3570389⟩,
  ⟨3267667,3570336⟩,
  ⟨3267608,3570283⟩
]

theorem screenExample100000Block09856_09888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09856 screenExample100000Boundary09888 screenExample100000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9856 screenExample100000Rows09856_09888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09888_09920 : List CellEndpoint := [
  ⟨3267549,3570230⟩,
  ⟨3267491,3570177⟩,
  ⟨3267432,3570124⟩,
  ⟨3267373,3570071⟩,
  ⟨3267314,3570018⟩,
  ⟨3267255,3569965⟩,
  ⟨3267197,3569912⟩,
  ⟨3267138,3569859⟩,
  ⟨3267079,3569806⟩,
  ⟨3267020,3569754⟩,
  ⟨3266962,3569701⟩,
  ⟨3266903,3569648⟩,
  ⟨3266844,3569595⟩,
  ⟨3266786,3569542⟩,
  ⟨3266727,3569489⟩,
  ⟨3266668,3569436⟩,
  ⟨3266609,3569383⟩,
  ⟨3266551,3569330⟩,
  ⟨3266492,3569277⟩,
  ⟨3266433,3569224⟩,
  ⟨3266375,3569171⟩,
  ⟨3266316,3569119⟩,
  ⟨3266257,3569066⟩,
  ⟨3266199,3569013⟩,
  ⟨3266140,3568960⟩,
  ⟨3266081,3568907⟩,
  ⟨3266023,3568854⟩,
  ⟨3265964,3568801⟩,
  ⟨3265905,3568749⟩,
  ⟨3265847,3568696⟩,
  ⟨3265788,3568643⟩,
  ⟨3265729,3568590⟩
]

theorem screenExample100000Block09888_09920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09888 screenExample100000Boundary09920 screenExample100000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9888 screenExample100000Rows09888_09920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09920_09952 : List CellEndpoint := [
  ⟨3265671,3568537⟩,
  ⟨3265612,3568484⟩,
  ⟨3265553,3568432⟩,
  ⟨3265495,3568379⟩,
  ⟨3265436,3568326⟩,
  ⟨3265377,3568273⟩,
  ⟨3265319,3568220⟩,
  ⟨3265260,3568167⟩,
  ⟨3265202,3568115⟩,
  ⟨3265143,3568062⟩,
  ⟨3265084,3568009⟩,
  ⟨3265026,3567956⟩,
  ⟨3264967,3567904⟩,
  ⟨3264909,3567851⟩,
  ⟨3264850,3567798⟩,
  ⟨3264791,3567745⟩,
  ⟨3264733,3567692⟩,
  ⟨3264674,3567640⟩,
  ⟨3264616,3567587⟩,
  ⟨3264557,3567534⟩,
  ⟨3264499,3567481⟩,
  ⟨3264440,3567429⟩,
  ⟨3264381,3567376⟩,
  ⟨3264323,3567323⟩,
  ⟨3264264,3567271⟩,
  ⟨3264206,3567218⟩,
  ⟨3264147,3567165⟩,
  ⟨3264089,3567112⟩,
  ⟨3264030,3567060⟩,
  ⟨3263972,3567007⟩,
  ⟨3263913,3566954⟩,
  ⟨3263855,3566902⟩
]

theorem screenExample100000Block09920_09952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09920 screenExample100000Boundary09952 screenExample100000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9920 screenExample100000Rows09920_09952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09952_09984 : List CellEndpoint := [
  ⟨3263796,3566849⟩,
  ⟨3263738,3566796⟩,
  ⟨3263679,3566744⟩,
  ⟨3263621,3566691⟩,
  ⟨3263562,3566638⟩,
  ⟨3263504,3566586⟩,
  ⟨3263445,3566533⟩,
  ⟨3263387,3566480⟩,
  ⟨3263328,3566428⟩,
  ⟨3263270,3566375⟩,
  ⟨3263211,3566322⟩,
  ⟨3263153,3566270⟩,
  ⟨3263094,3566217⟩,
  ⟨3263036,3566164⟩,
  ⟨3262978,3566112⟩,
  ⟨3262919,3566059⟩,
  ⟨3262861,3566007⟩,
  ⟨3262802,3565954⟩,
  ⟨3262744,3565901⟩,
  ⟨3262686,3565849⟩,
  ⟨3262627,3565796⟩,
  ⟨3262569,3565744⟩,
  ⟨3262510,3565691⟩,
  ⟨3262452,3565638⟩,
  ⟨3262394,3565586⟩,
  ⟨3262335,3565533⟩,
  ⟨3262277,3565481⟩,
  ⟨3262218,3565428⟩,
  ⟨3262160,3565376⟩,
  ⟨3262102,3565323⟩,
  ⟨3262043,3565270⟩,
  ⟨3261985,3565218⟩
]

theorem screenExample100000Block09952_09984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09952 screenExample100000Boundary09984 screenExample100000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9952 screenExample100000Rows09952_09984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09728_09792 : List CellEndpoint := screenExample100000Rows09728_09760++screenExample100000Rows09760_09792
theorem screenExample100000Block09728_09792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09728 screenExample100000Boundary09792 screenExample100000Rows09728_09792 :=
  screenExample100000Block09728_09760.append screenExample100000Block09760_09792

def screenExample100000Rows09792_09856 : List CellEndpoint := screenExample100000Rows09792_09824++screenExample100000Rows09824_09856
theorem screenExample100000Block09792_09856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09792 screenExample100000Boundary09856 screenExample100000Rows09792_09856 :=
  screenExample100000Block09792_09824.append screenExample100000Block09824_09856

def screenExample100000Rows09728_09856 : List CellEndpoint := screenExample100000Rows09728_09792++screenExample100000Rows09792_09856
theorem screenExample100000Block09728_09856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09728 screenExample100000Boundary09856 screenExample100000Rows09728_09856 :=
  screenExample100000Block09728_09792.append screenExample100000Block09792_09856

def screenExample100000Rows09856_09920 : List CellEndpoint := screenExample100000Rows09856_09888++screenExample100000Rows09888_09920
theorem screenExample100000Block09856_09920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09856 screenExample100000Boundary09920 screenExample100000Rows09856_09920 :=
  screenExample100000Block09856_09888.append screenExample100000Block09888_09920

def screenExample100000Rows09920_09984 : List CellEndpoint := screenExample100000Rows09920_09952++screenExample100000Rows09952_09984
theorem screenExample100000Block09920_09984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09920 screenExample100000Boundary09984 screenExample100000Rows09920_09984 :=
  screenExample100000Block09920_09952.append screenExample100000Block09952_09984

def screenExample100000Rows09856_09984 : List CellEndpoint := screenExample100000Rows09856_09920++screenExample100000Rows09920_09984
theorem screenExample100000Block09856_09984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09856 screenExample100000Boundary09984 screenExample100000Rows09856_09984 :=
  screenExample100000Block09856_09920.append screenExample100000Block09920_09984

def screenExample100000Rows09728_09984 : List CellEndpoint := screenExample100000Rows09728_09856++screenExample100000Rows09856_09984
theorem screenExample100000Block09728_09984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09728 screenExample100000Boundary09984 screenExample100000Rows09728_09984 :=
  screenExample100000Block09728_09856.append screenExample100000Block09856_09984

end V8.RealModel.ScreenGrid
