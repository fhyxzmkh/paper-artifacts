import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows14336_14368 : List CellEndpoint := [
  ⟨3256915,3565898⟩,
  ⟨3256874,3565861⟩,
  ⟨3256832,3565825⟩,
  ⟨3256790,3565788⟩,
  ⟨3256749,3565751⟩,
  ⟨3256707,3565715⟩,
  ⟨3256665,3565678⟩,
  ⟨3256624,3565642⟩,
  ⟨3256582,3565605⟩,
  ⟨3256540,3565569⟩,
  ⟨3256499,3565532⟩,
  ⟨3256457,3565495⟩,
  ⟨3256416,3565459⟩,
  ⟨3256374,3565422⟩,
  ⟨3256332,3565386⟩,
  ⟨3256291,3565349⟩,
  ⟨3256249,3565313⟩,
  ⟨3256207,3565276⟩,
  ⟨3256166,3565240⟩,
  ⟨3256124,3565203⟩,
  ⟨3256082,3565167⟩,
  ⟨3256041,3565130⟩,
  ⟨3255999,3565093⟩,
  ⟨3255958,3565057⟩,
  ⟨3255916,3565020⟩,
  ⟨3255874,3564984⟩,
  ⟨3255833,3564947⟩,
  ⟨3255791,3564911⟩,
  ⟨3255749,3564874⟩,
  ⟨3255708,3564838⟩,
  ⟨3255666,3564801⟩,
  ⟨3255625,3564765⟩
]

theorem screenA198400Block14336_14368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary14368 screenA198400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14336 screenA198400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14368_14400 : List CellEndpoint := [
  ⟨3255583,3564728⟩,
  ⟨3255541,3564692⟩,
  ⟨3255500,3564655⟩,
  ⟨3255458,3564619⟩,
  ⟨3255417,3564582⟩,
  ⟨3255375,3564546⟩,
  ⟨3255333,3564509⟩,
  ⟨3255292,3564473⟩,
  ⟨3255250,3564436⟩,
  ⟨3255209,3564400⟩,
  ⟨3255167,3564363⟩,
  ⟨3255126,3564327⟩,
  ⟨3255084,3564290⟩,
  ⟨3255042,3564254⟩,
  ⟨3255001,3564217⟩,
  ⟨3254959,3564181⟩,
  ⟨3254918,3564144⟩,
  ⟨3254876,3564108⟩,
  ⟨3254835,3564071⟩,
  ⟨3254793,3564035⟩,
  ⟨3254751,3563998⟩,
  ⟨3254710,3563962⟩,
  ⟨3254668,3563926⟩,
  ⟨3254627,3563889⟩,
  ⟨3254585,3563853⟩,
  ⟨3254544,3563816⟩,
  ⟨3254502,3563780⟩,
  ⟨3254461,3563743⟩,
  ⟨3254419,3563707⟩,
  ⟨3254377,3563670⟩,
  ⟨3254336,3563634⟩,
  ⟨3254294,3563597⟩
]

theorem screenA198400Block14368_14400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14368 screenA198400Boundary14400 screenA198400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14368 screenA198400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14400_14432 : List CellEndpoint := [
  ⟨3254253,3563561⟩,
  ⟨3254211,3563525⟩,
  ⟨3254170,3563488⟩,
  ⟨3254128,3563452⟩,
  ⟨3254087,3563415⟩,
  ⟨3254045,3563379⟩,
  ⟨3254004,3563342⟩,
  ⟨3253962,3563306⟩,
  ⟨3253921,3563270⟩,
  ⟨3253879,3563233⟩,
  ⟨3253838,3563197⟩,
  ⟨3253796,3563160⟩,
  ⟨3253755,3563124⟩,
  ⟨3253713,3563087⟩,
  ⟨3253672,3563051⟩,
  ⟨3253630,3563015⟩,
  ⟨3253589,3562978⟩,
  ⟨3253547,3562942⟩,
  ⟨3253506,3562905⟩,
  ⟨3253464,3562869⟩,
  ⟨3253423,3562833⟩,
  ⟨3253381,3562796⟩,
  ⟨3253340,3562760⟩,
  ⟨3253298,3562723⟩,
  ⟨3253257,3562687⟩,
  ⟨3253215,3562651⟩,
  ⟨3253174,3562614⟩,
  ⟨3253132,3562578⟩,
  ⟨3253091,3562542⟩,
  ⟨3253049,3562505⟩,
  ⟨3253008,3562469⟩,
  ⟨3252966,3562432⟩
]

theorem screenA198400Block14400_14432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14400 screenA198400Boundary14432 screenA198400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14400 screenA198400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14432_14464 : List CellEndpoint := [
  ⟨3252925,3562396⟩,
  ⟨3252883,3562360⟩,
  ⟨3252842,3562323⟩,
  ⟨3252800,3562287⟩,
  ⟨3252759,3562251⟩,
  ⟨3252718,3562214⟩,
  ⟨3252676,3562178⟩,
  ⟨3252635,3562141⟩,
  ⟨3252593,3562105⟩,
  ⟨3252552,3562069⟩,
  ⟨3252510,3562032⟩,
  ⟨3252469,3561996⟩,
  ⟨3252427,3561960⟩,
  ⟨3252386,3561923⟩,
  ⟨3252345,3561887⟩,
  ⟨3252303,3561851⟩,
  ⟨3252262,3561814⟩,
  ⟨3252220,3561778⟩,
  ⟨3252179,3561742⟩,
  ⟨3252137,3561705⟩,
  ⟨3252096,3561669⟩,
  ⟨3252055,3561633⟩,
  ⟨3252013,3561596⟩,
  ⟨3251972,3561560⟩,
  ⟨3251930,3561524⟩,
  ⟨3251889,3561487⟩,
  ⟨3251847,3561451⟩,
  ⟨3251806,3561415⟩,
  ⟨3251765,3561379⟩,
  ⟨3251723,3561342⟩,
  ⟨3251682,3561306⟩,
  ⟨3251640,3561270⟩
]

theorem screenA198400Block14432_14464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14432 screenA198400Boundary14464 screenA198400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14432 screenA198400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14464_14496 : List CellEndpoint := [
  ⟨3251599,3561233⟩,
  ⟨3251558,3561197⟩,
  ⟨3251516,3561161⟩,
  ⟨3251475,3561124⟩,
  ⟨3251434,3561088⟩,
  ⟨3251392,3561052⟩,
  ⟨3251351,3561016⟩,
  ⟨3251309,3560979⟩,
  ⟨3251268,3560943⟩,
  ⟨3251227,3560907⟩,
  ⟨3251185,3560870⟩,
  ⟨3251144,3560834⟩,
  ⟨3251102,3560798⟩,
  ⟨3251061,3560762⟩,
  ⟨3251020,3560725⟩,
  ⟨3250978,3560689⟩,
  ⟨3250937,3560653⟩,
  ⟨3250896,3560617⟩,
  ⟨3250854,3560580⟩,
  ⟨3250813,3560544⟩,
  ⟨3250772,3560508⟩,
  ⟨3250730,3560471⟩,
  ⟨3250689,3560435⟩,
  ⟨3250648,3560399⟩,
  ⟨3250606,3560363⟩,
  ⟨3250565,3560326⟩,
  ⟨3250523,3560290⟩,
  ⟨3250482,3560254⟩,
  ⟨3250441,3560218⟩,
  ⟨3250399,3560182⟩,
  ⟨3250358,3560145⟩,
  ⟨3250317,3560109⟩
]

theorem screenA198400Block14464_14496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14464 screenA198400Boundary14496 screenA198400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14464 screenA198400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14496_14528 : List CellEndpoint := [
  ⟨3250275,3560073⟩,
  ⟨3250234,3560037⟩,
  ⟨3250193,3560000⟩,
  ⟨3250151,3559964⟩,
  ⟨3250110,3559928⟩,
  ⟨3250069,3559892⟩,
  ⟨3250027,3559855⟩,
  ⟨3249986,3559819⟩,
  ⟨3249945,3559783⟩,
  ⟨3249904,3559747⟩,
  ⟨3249862,3559711⟩,
  ⟨3249821,3559674⟩,
  ⟨3249780,3559638⟩,
  ⟨3249738,3559602⟩,
  ⟨3249697,3559566⟩,
  ⟨3249656,3559530⟩,
  ⟨3249614,3559493⟩,
  ⟨3249573,3559457⟩,
  ⟨3249532,3559421⟩,
  ⟨3249490,3559385⟩,
  ⟨3249449,3559349⟩,
  ⟨3249408,3559312⟩,
  ⟨3249367,3559276⟩,
  ⟨3249325,3559240⟩,
  ⟨3249284,3559204⟩,
  ⟨3249243,3559168⟩,
  ⟨3249201,3559132⟩,
  ⟨3249160,3559095⟩,
  ⟨3249119,3559059⟩,
  ⟨3249078,3559023⟩,
  ⟨3249036,3558987⟩,
  ⟨3248995,3558951⟩
]

theorem screenA198400Block14496_14528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14496 screenA198400Boundary14528 screenA198400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14496 screenA198400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14528_14560 : List CellEndpoint := [
  ⟨3248954,3558915⟩,
  ⟨3248913,3558878⟩,
  ⟨3248871,3558842⟩,
  ⟨3248830,3558806⟩,
  ⟨3248789,3558770⟩,
  ⟨3248748,3558734⟩,
  ⟨3248706,3558698⟩,
  ⟨3248665,3558661⟩,
  ⟨3248624,3558625⟩,
  ⟨3248583,3558589⟩,
  ⟨3248541,3558553⟩,
  ⟨3248500,3558517⟩,
  ⟨3248459,3558481⟩,
  ⟨3248418,3558445⟩,
  ⟨3248376,3558408⟩,
  ⟨3248335,3558372⟩,
  ⟨3248294,3558336⟩,
  ⟨3248253,3558300⟩,
  ⟨3248211,3558264⟩,
  ⟨3248170,3558228⟩,
  ⟨3248129,3558192⟩,
  ⟨3248088,3558156⟩,
  ⟨3248047,3558120⟩,
  ⟨3248005,3558083⟩,
  ⟨3247964,3558047⟩,
  ⟨3247923,3558011⟩,
  ⟨3247882,3557975⟩,
  ⟨3247841,3557939⟩,
  ⟨3247799,3557903⟩,
  ⟨3247758,3557867⟩,
  ⟨3247717,3557831⟩,
  ⟨3247676,3557795⟩
]

theorem screenA198400Block14528_14560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14528 screenA198400Boundary14560 screenA198400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14528 screenA198400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14560_14592 : List CellEndpoint := [
  ⟨3247635,3557758⟩,
  ⟨3247593,3557722⟩,
  ⟨3247552,3557686⟩,
  ⟨3247511,3557650⟩,
  ⟨3247470,3557614⟩,
  ⟨3247429,3557578⟩,
  ⟨3247387,3557542⟩,
  ⟨3247346,3557506⟩,
  ⟨3247305,3557470⟩,
  ⟨3247264,3557434⟩,
  ⟨3247223,3557398⟩,
  ⟨3247182,3557362⟩,
  ⟨3247140,3557326⟩,
  ⟨3247099,3557289⟩,
  ⟨3247058,3557253⟩,
  ⟨3247017,3557217⟩,
  ⟨3246976,3557181⟩,
  ⟨3246935,3557145⟩,
  ⟨3246893,3557109⟩,
  ⟨3246852,3557073⟩,
  ⟨3246811,3557037⟩,
  ⟨3246770,3557001⟩,
  ⟨3246729,3556965⟩,
  ⟨3246688,3556929⟩,
  ⟨3246647,3556893⟩,
  ⟨3246605,3556857⟩,
  ⟨3246564,3556821⟩,
  ⟨3246523,3556785⟩,
  ⟨3246482,3556749⟩,
  ⟨3246441,3556713⟩,
  ⟨3246400,3556677⟩,
  ⟨3246359,3556641⟩
]

theorem screenA198400Block14560_14592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14560 screenA198400Boundary14592 screenA198400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14560 screenA198400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14592_14624 : List CellEndpoint := [
  ⟨3246317,3556605⟩,
  ⟨3246276,3556569⟩,
  ⟨3246235,3556533⟩,
  ⟨3246194,3556497⟩,
  ⟨3246153,3556461⟩,
  ⟨3246112,3556425⟩,
  ⟨3246071,3556389⟩,
  ⟨3246030,3556353⟩,
  ⟨3245988,3556317⟩,
  ⟨3245947,3556281⟩,
  ⟨3245906,3556245⟩,
  ⟨3245865,3556209⟩,
  ⟨3245824,3556173⟩,
  ⟨3245783,3556137⟩,
  ⟨3245742,3556101⟩,
  ⟨3245701,3556065⟩,
  ⟨3245660,3556029⟩,
  ⟨3245619,3555993⟩,
  ⟨3245578,3555957⟩,
  ⟨3245536,3555921⟩,
  ⟨3245495,3555885⟩,
  ⟨3245454,3555849⟩,
  ⟨3245413,3555813⟩,
  ⟨3245372,3555777⟩,
  ⟨3245331,3555741⟩,
  ⟨3245290,3555705⟩,
  ⟨3245249,3555669⟩,
  ⟨3245208,3555633⟩,
  ⟨3245167,3555597⟩,
  ⟨3245126,3555561⟩,
  ⟨3245085,3555525⟩,
  ⟨3245043,3555489⟩
]

theorem screenA198400Block14592_14624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14592 screenA198400Boundary14624 screenA198400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14592 screenA198400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14624_14656 : List CellEndpoint := [
  ⟨3245002,3555453⟩,
  ⟨3244961,3555417⟩,
  ⟨3244920,3555381⟩,
  ⟨3244879,3555345⟩,
  ⟨3244838,3555309⟩,
  ⟨3244797,3555273⟩,
  ⟨3244756,3555237⟩,
  ⟨3244715,3555201⟩,
  ⟨3244674,3555165⟩,
  ⟨3244633,3555129⟩,
  ⟨3244592,3555094⟩,
  ⟨3244551,3555058⟩,
  ⟨3244510,3555022⟩,
  ⟨3244469,3554986⟩,
  ⟨3244428,3554950⟩,
  ⟨3244387,3554914⟩,
  ⟨3244346,3554878⟩,
  ⟨3244305,3554842⟩,
  ⟨3244264,3554806⟩,
  ⟨3244223,3554770⟩,
  ⟨3244182,3554734⟩,
  ⟨3244141,3554698⟩,
  ⟨3244099,3554663⟩,
  ⟨3244058,3554627⟩,
  ⟨3244017,3554591⟩,
  ⟨3243976,3554555⟩,
  ⟨3243935,3554519⟩,
  ⟨3243894,3554483⟩,
  ⟨3243853,3554447⟩,
  ⟨3243812,3554411⟩,
  ⟨3243771,3554375⟩,
  ⟨3243730,3554339⟩
]

theorem screenA198400Block14624_14656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14624 screenA198400Boundary14656 screenA198400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14624 screenA198400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14656_14688 : List CellEndpoint := [
  ⟨3243689,3554304⟩,
  ⟨3243648,3554268⟩,
  ⟨3243607,3554232⟩,
  ⟨3243566,3554196⟩,
  ⟨3243525,3554160⟩,
  ⟨3243484,3554124⟩,
  ⟨3243443,3554088⟩,
  ⟨3243402,3554052⟩,
  ⟨3243361,3554017⟩,
  ⟨3243320,3553981⟩,
  ⟨3243280,3553945⟩,
  ⟨3243239,3553909⟩,
  ⟨3243198,3553873⟩,
  ⟨3243157,3553837⟩,
  ⟨3243116,3553801⟩,
  ⟨3243075,3553765⟩,
  ⟨3243034,3553730⟩,
  ⟨3242993,3553694⟩,
  ⟨3242952,3553658⟩,
  ⟨3242911,3553622⟩,
  ⟨3242870,3553586⟩,
  ⟨3242829,3553550⟩,
  ⟨3242788,3553515⟩,
  ⟨3242747,3553479⟩,
  ⟨3242706,3553443⟩,
  ⟨3242665,3553407⟩,
  ⟨3242624,3553371⟩,
  ⟨3242583,3553335⟩,
  ⟨3242542,3553300⟩,
  ⟨3242501,3553264⟩,
  ⟨3242460,3553228⟩,
  ⟨3242419,3553192⟩
]

theorem screenA198400Block14656_14688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14656 screenA198400Boundary14688 screenA198400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14656 screenA198400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14688_14720 : List CellEndpoint := [
  ⟨3242379,3553156⟩,
  ⟨3242338,3553120⟩,
  ⟨3242297,3553085⟩,
  ⟨3242256,3553049⟩,
  ⟨3242215,3553013⟩,
  ⟨3242174,3552977⟩,
  ⟨3242133,3552941⟩,
  ⟨3242092,3552906⟩,
  ⟨3242051,3552870⟩,
  ⟨3242010,3552834⟩,
  ⟨3241969,3552798⟩,
  ⟨3241928,3552762⟩,
  ⟨3241887,3552727⟩,
  ⟨3241847,3552691⟩,
  ⟨3241806,3552655⟩,
  ⟨3241765,3552619⟩,
  ⟨3241724,3552583⟩,
  ⟨3241683,3552548⟩,
  ⟨3241642,3552512⟩,
  ⟨3241601,3552476⟩,
  ⟨3241560,3552440⟩,
  ⟨3241519,3552405⟩,
  ⟨3241479,3552369⟩,
  ⟨3241438,3552333⟩,
  ⟨3241397,3552297⟩,
  ⟨3241356,3552261⟩,
  ⟨3241315,3552226⟩,
  ⟨3241274,3552190⟩,
  ⟨3241233,3552154⟩,
  ⟨3241192,3552118⟩,
  ⟨3241152,3552083⟩,
  ⟨3241111,3552047⟩
]

theorem screenA198400Block14688_14720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14688 screenA198400Boundary14720 screenA198400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14688 screenA198400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14720_14752 : List CellEndpoint := [
  ⟨3241070,3552011⟩,
  ⟨3241029,3551975⟩,
  ⟨3240988,3551940⟩,
  ⟨3240947,3551904⟩,
  ⟨3240906,3551868⟩,
  ⟨3240866,3551832⟩,
  ⟨3240825,3551797⟩,
  ⟨3240784,3551761⟩,
  ⟨3240743,3551725⟩,
  ⟨3240702,3551689⟩,
  ⟨3240661,3551654⟩,
  ⟨3240620,3551618⟩,
  ⟨3240580,3551582⟩,
  ⟨3240539,3551547⟩,
  ⟨3240498,3551511⟩,
  ⟨3240457,3551475⟩,
  ⟨3240416,3551439⟩,
  ⟨3240375,3551404⟩,
  ⟨3240335,3551368⟩,
  ⟨3240294,3551332⟩,
  ⟨3240253,3551297⟩,
  ⟨3240212,3551261⟩,
  ⟨3240171,3551225⟩,
  ⟨3240130,3551189⟩,
  ⟨3240090,3551154⟩,
  ⟨3240049,3551118⟩,
  ⟨3240008,3551082⟩,
  ⟨3239967,3551047⟩,
  ⟨3239926,3551011⟩,
  ⟨3239886,3550975⟩,
  ⟨3239845,3550940⟩,
  ⟨3239804,3550904⟩
]

theorem screenA198400Block14720_14752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14720 screenA198400Boundary14752 screenA198400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14720 screenA198400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14752_14784 : List CellEndpoint := [
  ⟨3239763,3550868⟩,
  ⟨3239722,3550833⟩,
  ⟨3239682,3550797⟩,
  ⟨3239641,3550761⟩,
  ⟨3239600,3550726⟩,
  ⟨3239559,3550690⟩,
  ⟨3239519,3550654⟩,
  ⟨3239478,3550618⟩,
  ⟨3239437,3550583⟩,
  ⟨3239396,3550547⟩,
  ⟨3239355,3550511⟩,
  ⟨3239315,3550476⟩,
  ⟨3239274,3550440⟩,
  ⟨3239233,3550405⟩,
  ⟨3239192,3550369⟩,
  ⟨3239152,3550333⟩,
  ⟨3239111,3550298⟩,
  ⟨3239070,3550262⟩,
  ⟨3239029,3550226⟩,
  ⟨3238988,3550191⟩,
  ⟨3238948,3550155⟩,
  ⟨3238907,3550119⟩,
  ⟨3238866,3550084⟩,
  ⟨3238825,3550048⟩,
  ⟨3238785,3550012⟩,
  ⟨3238744,3549977⟩,
  ⟨3238703,3549941⟩,
  ⟨3238662,3549906⟩,
  ⟨3238622,3549870⟩,
  ⟨3238581,3549834⟩,
  ⟨3238540,3549799⟩,
  ⟨3238500,3549763⟩
]

theorem screenA198400Block14752_14784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14752 screenA198400Boundary14784 screenA198400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14752 screenA198400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14784_14816 : List CellEndpoint := [
  ⟨3238459,3549727⟩,
  ⟨3238418,3549692⟩,
  ⟨3238377,3549656⟩,
  ⟨3238337,3549621⟩,
  ⟨3238296,3549585⟩,
  ⟨3238255,3549549⟩,
  ⟨3238214,3549514⟩,
  ⟨3238174,3549478⟩,
  ⟨3238133,3549443⟩,
  ⟨3238092,3549407⟩,
  ⟨3238052,3549371⟩,
  ⟨3238011,3549336⟩,
  ⟨3237970,3549300⟩,
  ⟨3237929,3549265⟩,
  ⟨3237889,3549229⟩,
  ⟨3237848,3549193⟩,
  ⟨3237807,3549158⟩,
  ⟨3237767,3549122⟩,
  ⟨3237726,3549087⟩,
  ⟨3237685,3549051⟩,
  ⟨3237644,3549016⟩,
  ⟨3237604,3548980⟩,
  ⟨3237563,3548944⟩,
  ⟨3237522,3548909⟩,
  ⟨3237482,3548873⟩,
  ⟨3237441,3548838⟩,
  ⟨3237400,3548802⟩,
  ⟨3237360,3548767⟩,
  ⟨3237319,3548731⟩,
  ⟨3237278,3548695⟩,
  ⟨3237238,3548660⟩,
  ⟨3237197,3548624⟩
]

theorem screenA198400Block14784_14816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14784 screenA198400Boundary14816 screenA198400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14784 screenA198400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14816_14848 : List CellEndpoint := [
  ⟨3237156,3548589⟩,
  ⟨3237116,3548553⟩,
  ⟨3237075,3548518⟩,
  ⟨3237034,3548482⟩,
  ⟨3236994,3548447⟩,
  ⟨3236953,3548411⟩,
  ⟨3236912,3548376⟩,
  ⟨3236872,3548340⟩,
  ⟨3236831,3548304⟩,
  ⟨3236790,3548269⟩,
  ⟨3236750,3548233⟩,
  ⟨3236709,3548198⟩,
  ⟨3236668,3548162⟩,
  ⟨3236628,3548127⟩,
  ⟨3236587,3548091⟩,
  ⟨3236546,3548056⟩,
  ⟨3236506,3548020⟩,
  ⟨3236465,3547985⟩,
  ⟨3236424,3547949⟩,
  ⟨3236384,3547914⟩,
  ⟨3236343,3547878⟩,
  ⟨3236303,3547843⟩,
  ⟨3236262,3547807⟩,
  ⟨3236221,3547772⟩,
  ⟨3236181,3547736⟩,
  ⟨3236140,3547701⟩,
  ⟨3236099,3547665⟩,
  ⟨3236059,3547630⟩,
  ⟨3236018,3547594⟩,
  ⟨3235978,3547559⟩,
  ⟨3235937,3547523⟩,
  ⟨3235896,3547488⟩
]

theorem screenA198400Block14816_14848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14816 screenA198400Boundary14848 screenA198400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14816 screenA198400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14336_14400 : List CellEndpoint := screenA198400Rows14336_14368++screenA198400Rows14368_14400
theorem screenA198400Block14336_14400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary14400 screenA198400Rows14336_14400 :=
  screenA198400Block14336_14368.append screenA198400Block14368_14400

def screenA198400Rows14400_14464 : List CellEndpoint := screenA198400Rows14400_14432++screenA198400Rows14432_14464
theorem screenA198400Block14400_14464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14400 screenA198400Boundary14464 screenA198400Rows14400_14464 :=
  screenA198400Block14400_14432.append screenA198400Block14432_14464

def screenA198400Rows14336_14464 : List CellEndpoint := screenA198400Rows14336_14400++screenA198400Rows14400_14464
theorem screenA198400Block14336_14464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary14464 screenA198400Rows14336_14464 :=
  screenA198400Block14336_14400.append screenA198400Block14400_14464

def screenA198400Rows14464_14528 : List CellEndpoint := screenA198400Rows14464_14496++screenA198400Rows14496_14528
theorem screenA198400Block14464_14528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14464 screenA198400Boundary14528 screenA198400Rows14464_14528 :=
  screenA198400Block14464_14496.append screenA198400Block14496_14528

def screenA198400Rows14528_14592 : List CellEndpoint := screenA198400Rows14528_14560++screenA198400Rows14560_14592
theorem screenA198400Block14528_14592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14528 screenA198400Boundary14592 screenA198400Rows14528_14592 :=
  screenA198400Block14528_14560.append screenA198400Block14560_14592

def screenA198400Rows14464_14592 : List CellEndpoint := screenA198400Rows14464_14528++screenA198400Rows14528_14592
theorem screenA198400Block14464_14592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14464 screenA198400Boundary14592 screenA198400Rows14464_14592 :=
  screenA198400Block14464_14528.append screenA198400Block14528_14592

def screenA198400Rows14336_14592 : List CellEndpoint := screenA198400Rows14336_14464++screenA198400Rows14464_14592
theorem screenA198400Block14336_14592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary14592 screenA198400Rows14336_14592 :=
  screenA198400Block14336_14464.append screenA198400Block14464_14592

def screenA198400Rows14592_14656 : List CellEndpoint := screenA198400Rows14592_14624++screenA198400Rows14624_14656
theorem screenA198400Block14592_14656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14592 screenA198400Boundary14656 screenA198400Rows14592_14656 :=
  screenA198400Block14592_14624.append screenA198400Block14624_14656

def screenA198400Rows14656_14720 : List CellEndpoint := screenA198400Rows14656_14688++screenA198400Rows14688_14720
theorem screenA198400Block14656_14720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14656 screenA198400Boundary14720 screenA198400Rows14656_14720 :=
  screenA198400Block14656_14688.append screenA198400Block14688_14720

def screenA198400Rows14592_14720 : List CellEndpoint := screenA198400Rows14592_14656++screenA198400Rows14656_14720
theorem screenA198400Block14592_14720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14592 screenA198400Boundary14720 screenA198400Rows14592_14720 :=
  screenA198400Block14592_14656.append screenA198400Block14656_14720

def screenA198400Rows14720_14784 : List CellEndpoint := screenA198400Rows14720_14752++screenA198400Rows14752_14784
theorem screenA198400Block14720_14784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14720 screenA198400Boundary14784 screenA198400Rows14720_14784 :=
  screenA198400Block14720_14752.append screenA198400Block14752_14784

def screenA198400Rows14784_14848 : List CellEndpoint := screenA198400Rows14784_14816++screenA198400Rows14816_14848
theorem screenA198400Block14784_14848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14784 screenA198400Boundary14848 screenA198400Rows14784_14848 :=
  screenA198400Block14784_14816.append screenA198400Block14816_14848

def screenA198400Rows14720_14848 : List CellEndpoint := screenA198400Rows14720_14784++screenA198400Rows14784_14848
theorem screenA198400Block14720_14848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14720 screenA198400Boundary14848 screenA198400Rows14720_14848 :=
  screenA198400Block14720_14784.append screenA198400Block14784_14848

def screenA198400Rows14592_14848 : List CellEndpoint := screenA198400Rows14592_14720++screenA198400Rows14720_14848
theorem screenA198400Block14592_14848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14592 screenA198400Boundary14848 screenA198400Rows14592_14848 :=
  screenA198400Block14592_14720.append screenA198400Block14720_14848

def screenA198400Rows14336_14848 : List CellEndpoint := screenA198400Rows14336_14592++screenA198400Rows14592_14848
theorem screenA198400Block14336_14848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary14848 screenA198400Rows14336_14848 :=
  screenA198400Block14336_14592.append screenA198400Block14592_14848

end V8.RealModel.ScreenGrid
