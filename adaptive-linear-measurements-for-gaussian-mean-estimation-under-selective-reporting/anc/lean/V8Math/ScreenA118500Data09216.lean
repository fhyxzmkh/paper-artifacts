import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows09216_09248 : List CellEndpoint := [
  ⟨3357244,3651667⟩,
  ⟨3357183,3651611⟩,
  ⟨3357123,3651555⟩,
  ⟨3357062,3651500⟩,
  ⟨3357001,3651444⟩,
  ⟨3356940,3651388⟩,
  ⟨3356879,3651333⟩,
  ⟨3356818,3651277⟩,
  ⟨3356757,3651221⟩,
  ⟨3356696,3651166⟩,
  ⟨3356635,3651110⟩,
  ⟨3356574,3651054⟩,
  ⟨3356513,3650999⟩,
  ⟨3356453,3650943⟩,
  ⟨3356392,3650887⟩,
  ⟨3356331,3650832⟩,
  ⟨3356270,3650776⟩,
  ⟨3356209,3650720⟩,
  ⟨3356148,3650665⟩,
  ⟨3356087,3650609⟩,
  ⟨3356027,3650553⟩,
  ⟨3355966,3650498⟩,
  ⟨3355905,3650442⟩,
  ⟨3355844,3650387⟩,
  ⟨3355783,3650331⟩,
  ⟨3355723,3650275⟩,
  ⟨3355662,3650220⟩,
  ⟨3355601,3650164⟩,
  ⟨3355540,3650109⟩,
  ⟨3355479,3650053⟩,
  ⟨3355419,3649998⟩,
  ⟨3355358,3649942⟩
]

theorem screenA118500Block09216_09248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary09248 screenA118500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9216 screenA118500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09248_09280 : List CellEndpoint := [
  ⟨3355297,3649886⟩,
  ⟨3355236,3649831⟩,
  ⟨3355175,3649775⟩,
  ⟨3355115,3649720⟩,
  ⟨3355054,3649664⟩,
  ⟨3354993,3649609⟩,
  ⟨3354932,3649553⟩,
  ⟨3354872,3649498⟩,
  ⟨3354811,3649442⟩,
  ⟨3354750,3649387⟩,
  ⟨3354689,3649331⟩,
  ⟨3354629,3649276⟩,
  ⟨3354568,3649220⟩,
  ⟨3354507,3649165⟩,
  ⟨3354447,3649109⟩,
  ⟨3354386,3649054⟩,
  ⟨3354325,3648998⟩,
  ⟨3354264,3648943⟩,
  ⟨3354204,3648887⟩,
  ⟨3354143,3648832⟩,
  ⟨3354082,3648776⟩,
  ⟨3354022,3648721⟩,
  ⟨3353961,3648666⟩,
  ⟨3353900,3648610⟩,
  ⟨3353840,3648555⟩,
  ⟨3353779,3648499⟩,
  ⟨3353718,3648444⟩,
  ⟨3353658,3648388⟩,
  ⟨3353597,3648333⟩,
  ⟨3353537,3648278⟩,
  ⟨3353476,3648222⟩,
  ⟨3353415,3648167⟩
]

theorem screenA118500Block09248_09280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09248 screenA118500Boundary09280 screenA118500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9248 screenA118500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09280_09312 : List CellEndpoint := [
  ⟨3353355,3648111⟩,
  ⟨3353294,3648056⟩,
  ⟨3353233,3648001⟩,
  ⟨3353173,3647945⟩,
  ⟨3353112,3647890⟩,
  ⟨3353052,3647835⟩,
  ⟨3352991,3647779⟩,
  ⟨3352930,3647724⟩,
  ⟨3352870,3647669⟩,
  ⟨3352809,3647613⟩,
  ⟨3352749,3647558⟩,
  ⟨3352688,3647503⟩,
  ⟨3352628,3647447⟩,
  ⟨3352567,3647392⟩,
  ⟨3352507,3647337⟩,
  ⟨3352446,3647281⟩,
  ⟨3352385,3647226⟩,
  ⟨3352325,3647171⟩,
  ⟨3352264,3647115⟩,
  ⟨3352204,3647060⟩,
  ⟨3352143,3647005⟩,
  ⟨3352083,3646950⟩,
  ⟨3352022,3646894⟩,
  ⟨3351962,3646839⟩,
  ⟨3351901,3646784⟩,
  ⟨3351841,3646728⟩,
  ⟨3351780,3646673⟩,
  ⟨3351720,3646618⟩,
  ⟨3351659,3646563⟩,
  ⟨3351599,3646508⟩,
  ⟨3351539,3646452⟩,
  ⟨3351478,3646397⟩
]

theorem screenA118500Block09280_09312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09280 screenA118500Boundary09312 screenA118500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9280 screenA118500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09312_09344 : List CellEndpoint := [
  ⟨3351418,3646342⟩,
  ⟨3351357,3646287⟩,
  ⟨3351297,3646231⟩,
  ⟨3351236,3646176⟩,
  ⟨3351176,3646121⟩,
  ⟨3351115,3646066⟩,
  ⟨3351055,3646011⟩,
  ⟨3350995,3645955⟩,
  ⟨3350934,3645900⟩,
  ⟨3350874,3645845⟩,
  ⟨3350813,3645790⟩,
  ⟨3350753,3645735⟩,
  ⟨3350693,3645680⟩,
  ⟨3350632,3645624⟩,
  ⟨3350572,3645569⟩,
  ⟨3350512,3645514⟩,
  ⟨3350451,3645459⟩,
  ⟨3350391,3645404⟩,
  ⟨3350330,3645349⟩,
  ⟨3350270,3645294⟩,
  ⟨3350210,3645239⟩,
  ⟨3350149,3645183⟩,
  ⟨3350089,3645128⟩,
  ⟨3350029,3645073⟩,
  ⟨3349968,3645018⟩,
  ⟨3349908,3644963⟩,
  ⟨3349848,3644908⟩,
  ⟨3349788,3644853⟩,
  ⟨3349727,3644798⟩,
  ⟨3349667,3644743⟩,
  ⟨3349607,3644688⟩,
  ⟨3349546,3644633⟩
]

theorem screenA118500Block09312_09344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09312 screenA118500Boundary09344 screenA118500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9312 screenA118500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09344_09376 : List CellEndpoint := [
  ⟨3349486,3644578⟩,
  ⟨3349426,3644522⟩,
  ⟨3349366,3644467⟩,
  ⟨3349305,3644412⟩,
  ⟨3349245,3644357⟩,
  ⟨3349185,3644302⟩,
  ⟨3349125,3644247⟩,
  ⟨3349064,3644192⟩,
  ⟨3349004,3644137⟩,
  ⟨3348944,3644082⟩,
  ⟨3348884,3644027⟩,
  ⟨3348823,3643972⟩,
  ⟨3348763,3643917⟩,
  ⟨3348703,3643862⟩,
  ⟨3348643,3643807⟩,
  ⟨3348583,3643752⟩,
  ⟨3348522,3643697⟩,
  ⟨3348462,3643642⟩,
  ⟨3348402,3643587⟩,
  ⟨3348342,3643532⟩,
  ⟨3348282,3643478⟩,
  ⟨3348221,3643423⟩,
  ⟨3348161,3643368⟩,
  ⟨3348101,3643313⟩,
  ⟨3348041,3643258⟩,
  ⟨3347981,3643203⟩,
  ⟨3347921,3643148⟩,
  ⟨3347860,3643093⟩,
  ⟨3347800,3643038⟩,
  ⟨3347740,3642983⟩,
  ⟨3347680,3642928⟩,
  ⟨3347620,3642873⟩
]

theorem screenA118500Block09344_09376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09344 screenA118500Boundary09376 screenA118500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9344 screenA118500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09376_09408 : List CellEndpoint := [
  ⟨3347560,3642818⟩,
  ⟨3347500,3642764⟩,
  ⟨3347440,3642709⟩,
  ⟨3347379,3642654⟩,
  ⟨3347319,3642599⟩,
  ⟨3347259,3642544⟩,
  ⟨3347199,3642489⟩,
  ⟨3347139,3642434⟩,
  ⟨3347079,3642380⟩,
  ⟨3347019,3642325⟩,
  ⟨3346959,3642270⟩,
  ⟨3346899,3642215⟩,
  ⟨3346839,3642160⟩,
  ⟨3346779,3642105⟩,
  ⟨3346719,3642051⟩,
  ⟨3346658,3641996⟩,
  ⟨3346598,3641941⟩,
  ⟨3346538,3641886⟩,
  ⟨3346478,3641831⟩,
  ⟨3346418,3641777⟩,
  ⟨3346358,3641722⟩,
  ⟨3346298,3641667⟩,
  ⟨3346238,3641612⟩,
  ⟨3346178,3641557⟩,
  ⟨3346118,3641503⟩,
  ⟨3346058,3641448⟩,
  ⟨3345998,3641393⟩,
  ⟨3345938,3641338⟩,
  ⟨3345878,3641284⟩,
  ⟨3345818,3641229⟩,
  ⟨3345758,3641174⟩,
  ⟨3345698,3641119⟩
]

theorem screenA118500Block09376_09408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09376 screenA118500Boundary09408 screenA118500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9376 screenA118500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09408_09440 : List CellEndpoint := [
  ⟨3345638,3641065⟩,
  ⟨3345579,3641010⟩,
  ⟨3345519,3640955⟩,
  ⟨3345459,3640901⟩,
  ⟨3345399,3640846⟩,
  ⟨3345339,3640791⟩,
  ⟨3345279,3640736⟩,
  ⟨3345219,3640682⟩,
  ⟨3345159,3640627⟩,
  ⟨3345099,3640572⟩,
  ⟨3345039,3640518⟩,
  ⟨3344979,3640463⟩,
  ⟨3344919,3640408⟩,
  ⟨3344859,3640354⟩,
  ⟨3344800,3640299⟩,
  ⟨3344740,3640244⟩,
  ⟨3344680,3640190⟩,
  ⟨3344620,3640135⟩,
  ⟨3344560,3640080⟩,
  ⟨3344500,3640026⟩,
  ⟨3344440,3639971⟩,
  ⟨3344380,3639917⟩,
  ⟨3344321,3639862⟩,
  ⟨3344261,3639807⟩,
  ⟨3344201,3639753⟩,
  ⟨3344141,3639698⟩,
  ⟨3344081,3639644⟩,
  ⟨3344021,3639589⟩,
  ⟨3343962,3639534⟩,
  ⟨3343902,3639480⟩,
  ⟨3343842,3639425⟩,
  ⟨3343782,3639371⟩
]

theorem screenA118500Block09408_09440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09408 screenA118500Boundary09440 screenA118500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9408 screenA118500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09440_09472 : List CellEndpoint := [
  ⟨3343722,3639316⟩,
  ⟨3343663,3639262⟩,
  ⟨3343603,3639207⟩,
  ⟨3343543,3639152⟩,
  ⟨3343483,3639098⟩,
  ⟨3343424,3639043⟩,
  ⟨3343364,3638989⟩,
  ⟨3343304,3638934⟩,
  ⟨3343244,3638880⟩,
  ⟨3343185,3638825⟩,
  ⟨3343125,3638771⟩,
  ⟨3343065,3638716⟩,
  ⟨3343005,3638662⟩,
  ⟨3342946,3638607⟩,
  ⟨3342886,3638553⟩,
  ⟨3342826,3638498⟩,
  ⟨3342766,3638444⟩,
  ⟨3342707,3638389⟩,
  ⟨3342647,3638335⟩,
  ⟨3342587,3638280⟩,
  ⟨3342528,3638226⟩,
  ⟨3342468,3638171⟩,
  ⟨3342408,3638117⟩,
  ⟨3342348,3638063⟩,
  ⟨3342289,3638008⟩,
  ⟨3342229,3637954⟩,
  ⟨3342169,3637899⟩,
  ⟨3342110,3637845⟩,
  ⟨3342050,3637790⟩,
  ⟨3341990,3637736⟩,
  ⟨3341931,3637682⟩,
  ⟨3341871,3637627⟩
]

theorem screenA118500Block09440_09472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09440 screenA118500Boundary09472 screenA118500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9440 screenA118500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09472_09504 : List CellEndpoint := [
  ⟨3341812,3637573⟩,
  ⟨3341752,3637518⟩,
  ⟨3341692,3637464⟩,
  ⟨3341633,3637410⟩,
  ⟨3341573,3637355⟩,
  ⟨3341513,3637301⟩,
  ⟨3341454,3637246⟩,
  ⟨3341394,3637192⟩,
  ⟨3341335,3637138⟩,
  ⟨3341275,3637083⟩,
  ⟨3341215,3637029⟩,
  ⟨3341156,3636975⟩,
  ⟨3341096,3636920⟩,
  ⟨3341037,3636866⟩,
  ⟨3340977,3636812⟩,
  ⟨3340918,3636757⟩,
  ⟨3340858,3636703⟩,
  ⟨3340798,3636649⟩,
  ⟨3340739,3636594⟩,
  ⟨3340679,3636540⟩,
  ⟨3340620,3636486⟩,
  ⟨3340560,3636431⟩,
  ⟨3340501,3636377⟩,
  ⟨3340441,3636323⟩,
  ⟨3340382,3636269⟩,
  ⟨3340322,3636214⟩,
  ⟨3340263,3636160⟩,
  ⟨3340203,3636106⟩,
  ⟨3340144,3636051⟩,
  ⟨3340084,3635997⟩,
  ⟨3340025,3635943⟩,
  ⟨3339965,3635889⟩
]

theorem screenA118500Block09472_09504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09472 screenA118500Boundary09504 screenA118500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9472 screenA118500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09504_09536 : List CellEndpoint := [
  ⟨3339906,3635834⟩,
  ⟨3339846,3635780⟩,
  ⟨3339787,3635726⟩,
  ⟨3339727,3635672⟩,
  ⟨3339668,3635618⟩,
  ⟨3339608,3635563⟩,
  ⟨3339549,3635509⟩,
  ⟨3339490,3635455⟩,
  ⟨3339430,3635401⟩,
  ⟨3339371,3635346⟩,
  ⟨3339311,3635292⟩,
  ⟨3339252,3635238⟩,
  ⟨3339192,3635184⟩,
  ⟨3339133,3635130⟩,
  ⟨3339074,3635076⟩,
  ⟨3339014,3635021⟩,
  ⟨3338955,3634967⟩,
  ⟨3338895,3634913⟩,
  ⟨3338836,3634859⟩,
  ⟨3338777,3634805⟩,
  ⟨3338717,3634751⟩,
  ⟨3338658,3634696⟩,
  ⟨3338599,3634642⟩,
  ⟨3338539,3634588⟩,
  ⟨3338480,3634534⟩,
  ⟨3338421,3634480⟩,
  ⟨3338361,3634426⟩,
  ⟨3338302,3634372⟩,
  ⟨3338242,3634318⟩,
  ⟨3338183,3634264⟩,
  ⟨3338124,3634209⟩,
  ⟨3338064,3634155⟩
]

theorem screenA118500Block09504_09536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09504 screenA118500Boundary09536 screenA118500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9504 screenA118500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09536_09568 : List CellEndpoint := [
  ⟨3338005,3634101⟩,
  ⟨3337946,3634047⟩,
  ⟨3337887,3633993⟩,
  ⟨3337827,3633939⟩,
  ⟨3337768,3633885⟩,
  ⟨3337709,3633831⟩,
  ⟨3337649,3633777⟩,
  ⟨3337590,3633723⟩,
  ⟨3337531,3633669⟩,
  ⟨3337471,3633615⟩,
  ⟨3337412,3633561⟩,
  ⟨3337353,3633507⟩,
  ⟨3337294,3633453⟩,
  ⟨3337234,3633399⟩,
  ⟨3337175,3633345⟩,
  ⟨3337116,3633291⟩,
  ⟨3337057,3633237⟩,
  ⟨3336997,3633183⟩,
  ⟨3336938,3633129⟩,
  ⟨3336879,3633075⟩,
  ⟨3336820,3633021⟩,
  ⟨3336760,3632967⟩,
  ⟨3336701,3632913⟩,
  ⟨3336642,3632859⟩,
  ⟨3336583,3632805⟩,
  ⟨3336524,3632751⟩,
  ⟨3336464,3632697⟩,
  ⟨3336405,3632643⟩,
  ⟨3336346,3632589⟩,
  ⟨3336287,3632535⟩,
  ⟨3336228,3632481⟩,
  ⟨3336169,3632427⟩
]

theorem screenA118500Block09536_09568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09536 screenA118500Boundary09568 screenA118500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9536 screenA118500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09568_09600 : List CellEndpoint := [
  ⟨3336109,3632373⟩,
  ⟨3336050,3632319⟩,
  ⟨3335991,3632265⟩,
  ⟨3335932,3632211⟩,
  ⟨3335873,3632158⟩,
  ⟨3335814,3632104⟩,
  ⟨3335754,3632050⟩,
  ⟨3335695,3631996⟩,
  ⟨3335636,3631942⟩,
  ⟨3335577,3631888⟩,
  ⟨3335518,3631834⟩,
  ⟨3335459,3631780⟩,
  ⟨3335400,3631726⟩,
  ⟨3335341,3631673⟩,
  ⟨3335282,3631619⟩,
  ⟨3335222,3631565⟩,
  ⟨3335163,3631511⟩,
  ⟨3335104,3631457⟩,
  ⟨3335045,3631403⟩,
  ⟨3334986,3631350⟩,
  ⟨3334927,3631296⟩,
  ⟨3334868,3631242⟩,
  ⟨3334809,3631188⟩,
  ⟨3334750,3631134⟩,
  ⟨3334691,3631080⟩,
  ⟨3334632,3631027⟩,
  ⟨3334573,3630973⟩,
  ⟨3334514,3630919⟩,
  ⟨3334455,3630865⟩,
  ⟨3334396,3630812⟩,
  ⟨3334337,3630758⟩,
  ⟨3334278,3630704⟩
]

theorem screenA118500Block09568_09600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09568 screenA118500Boundary09600 screenA118500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9568 screenA118500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09600_09632 : List CellEndpoint := [
  ⟨3334219,3630650⟩,
  ⟨3334160,3630596⟩,
  ⟨3334101,3630543⟩,
  ⟨3334042,3630489⟩,
  ⟨3333983,3630435⟩,
  ⟨3333924,3630381⟩,
  ⟨3333865,3630328⟩,
  ⟨3333806,3630274⟩,
  ⟨3333747,3630220⟩,
  ⟨3333688,3630166⟩,
  ⟨3333629,3630113⟩,
  ⟨3333570,3630059⟩,
  ⟨3333511,3630005⟩,
  ⟨3333452,3629952⟩,
  ⟨3333393,3629898⟩,
  ⟨3333334,3629844⟩,
  ⟨3333275,3629791⟩,
  ⟨3333216,3629737⟩,
  ⟨3333157,3629683⟩,
  ⟨3333098,3629630⟩,
  ⟨3333039,3629576⟩,
  ⟨3332981,3629522⟩,
  ⟨3332922,3629469⟩,
  ⟨3332863,3629415⟩,
  ⟨3332804,3629361⟩,
  ⟨3332745,3629308⟩,
  ⟨3332686,3629254⟩,
  ⟨3332627,3629200⟩,
  ⟨3332568,3629147⟩,
  ⟨3332510,3629093⟩,
  ⟨3332451,3629039⟩,
  ⟨3332392,3628986⟩
]

theorem screenA118500Block09600_09632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09600 screenA118500Boundary09632 screenA118500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9600 screenA118500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09632_09664 : List CellEndpoint := [
  ⟨3332333,3628932⟩,
  ⟨3332274,3628879⟩,
  ⟨3332215,3628825⟩,
  ⟨3332156,3628771⟩,
  ⟨3332098,3628718⟩,
  ⟨3332039,3628664⟩,
  ⟨3331980,3628611⟩,
  ⟨3331921,3628557⟩,
  ⟨3331862,3628503⟩,
  ⟨3331804,3628450⟩,
  ⟨3331745,3628396⟩,
  ⟨3331686,3628343⟩,
  ⟨3331627,3628289⟩,
  ⟨3331568,3628236⟩,
  ⟨3331510,3628182⟩,
  ⟨3331451,3628129⟩,
  ⟨3331392,3628075⟩,
  ⟨3331333,3628022⟩,
  ⟨3331274,3627968⟩,
  ⟨3331216,3627914⟩,
  ⟨3331157,3627861⟩,
  ⟨3331098,3627807⟩,
  ⟨3331039,3627754⟩,
  ⟨3330981,3627700⟩,
  ⟨3330922,3627647⟩,
  ⟨3330863,3627593⟩,
  ⟨3330804,3627540⟩,
  ⟨3330746,3627486⟩,
  ⟨3330687,3627433⟩,
  ⟨3330628,3627380⟩,
  ⟨3330570,3627326⟩,
  ⟨3330511,3627273⟩
]

theorem screenA118500Block09632_09664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09632 screenA118500Boundary09664 screenA118500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9632 screenA118500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09664_09696 : List CellEndpoint := [
  ⟨3330452,3627219⟩,
  ⟨3330393,3627166⟩,
  ⟨3330335,3627112⟩,
  ⟨3330276,3627059⟩,
  ⟨3330217,3627005⟩,
  ⟨3330159,3626952⟩,
  ⟨3330100,3626898⟩,
  ⟨3330041,3626845⟩,
  ⟨3329983,3626792⟩,
  ⟨3329924,3626738⟩,
  ⟨3329865,3626685⟩,
  ⟨3329807,3626631⟩,
  ⟨3329748,3626578⟩,
  ⟨3329689,3626525⟩,
  ⟨3329631,3626471⟩,
  ⟨3329572,3626418⟩,
  ⟨3329514,3626364⟩,
  ⟨3329455,3626311⟩,
  ⟨3329396,3626258⟩,
  ⟨3329338,3626204⟩,
  ⟨3329279,3626151⟩,
  ⟨3329220,3626098⟩,
  ⟨3329162,3626044⟩,
  ⟨3329103,3625991⟩,
  ⟨3329045,3625938⟩,
  ⟨3328986,3625884⟩,
  ⟨3328928,3625831⟩,
  ⟨3328869,3625778⟩,
  ⟨3328810,3625724⟩,
  ⟨3328752,3625671⟩,
  ⟨3328693,3625618⟩,
  ⟨3328635,3625564⟩
]

theorem screenA118500Block09664_09696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09664 screenA118500Boundary09696 screenA118500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9664 screenA118500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09696_09728 : List CellEndpoint := [
  ⟨3328576,3625511⟩,
  ⟨3328518,3625458⟩,
  ⟨3328459,3625404⟩,
  ⟨3328401,3625351⟩,
  ⟨3328342,3625298⟩,
  ⟨3328283,3625245⟩,
  ⟨3328225,3625191⟩,
  ⟨3328166,3625138⟩,
  ⟨3328108,3625085⟩,
  ⟨3328049,3625032⟩,
  ⟨3327991,3624978⟩,
  ⟨3327932,3624925⟩,
  ⟨3327874,3624872⟩,
  ⟨3327815,3624819⟩,
  ⟨3327757,3624765⟩,
  ⟨3327698,3624712⟩,
  ⟨3327640,3624659⟩,
  ⟨3327582,3624606⟩,
  ⟨3327523,3624552⟩,
  ⟨3327465,3624499⟩,
  ⟨3327406,3624446⟩,
  ⟨3327348,3624393⟩,
  ⟨3327289,3624340⟩,
  ⟨3327231,3624286⟩,
  ⟨3327172,3624233⟩,
  ⟨3327114,3624180⟩,
  ⟨3327056,3624127⟩,
  ⟨3326997,3624074⟩,
  ⟨3326939,3624021⟩,
  ⟨3326880,3623967⟩,
  ⟨3326822,3623914⟩,
  ⟨3326764,3623861⟩
]

theorem screenA118500Block09696_09728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09696 screenA118500Boundary09728 screenA118500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9696 screenA118500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09216_09280 : List CellEndpoint := screenA118500Rows09216_09248++screenA118500Rows09248_09280
theorem screenA118500Block09216_09280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary09280 screenA118500Rows09216_09280 :=
  screenA118500Block09216_09248.append screenA118500Block09248_09280

def screenA118500Rows09280_09344 : List CellEndpoint := screenA118500Rows09280_09312++screenA118500Rows09312_09344
theorem screenA118500Block09280_09344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09280 screenA118500Boundary09344 screenA118500Rows09280_09344 :=
  screenA118500Block09280_09312.append screenA118500Block09312_09344

def screenA118500Rows09216_09344 : List CellEndpoint := screenA118500Rows09216_09280++screenA118500Rows09280_09344
theorem screenA118500Block09216_09344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary09344 screenA118500Rows09216_09344 :=
  screenA118500Block09216_09280.append screenA118500Block09280_09344

def screenA118500Rows09344_09408 : List CellEndpoint := screenA118500Rows09344_09376++screenA118500Rows09376_09408
theorem screenA118500Block09344_09408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09344 screenA118500Boundary09408 screenA118500Rows09344_09408 :=
  screenA118500Block09344_09376.append screenA118500Block09376_09408

def screenA118500Rows09408_09472 : List CellEndpoint := screenA118500Rows09408_09440++screenA118500Rows09440_09472
theorem screenA118500Block09408_09472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09408 screenA118500Boundary09472 screenA118500Rows09408_09472 :=
  screenA118500Block09408_09440.append screenA118500Block09440_09472

def screenA118500Rows09344_09472 : List CellEndpoint := screenA118500Rows09344_09408++screenA118500Rows09408_09472
theorem screenA118500Block09344_09472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09344 screenA118500Boundary09472 screenA118500Rows09344_09472 :=
  screenA118500Block09344_09408.append screenA118500Block09408_09472

def screenA118500Rows09216_09472 : List CellEndpoint := screenA118500Rows09216_09344++screenA118500Rows09344_09472
theorem screenA118500Block09216_09472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary09472 screenA118500Rows09216_09472 :=
  screenA118500Block09216_09344.append screenA118500Block09344_09472

def screenA118500Rows09472_09536 : List CellEndpoint := screenA118500Rows09472_09504++screenA118500Rows09504_09536
theorem screenA118500Block09472_09536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09472 screenA118500Boundary09536 screenA118500Rows09472_09536 :=
  screenA118500Block09472_09504.append screenA118500Block09504_09536

def screenA118500Rows09536_09600 : List CellEndpoint := screenA118500Rows09536_09568++screenA118500Rows09568_09600
theorem screenA118500Block09536_09600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09536 screenA118500Boundary09600 screenA118500Rows09536_09600 :=
  screenA118500Block09536_09568.append screenA118500Block09568_09600

def screenA118500Rows09472_09600 : List CellEndpoint := screenA118500Rows09472_09536++screenA118500Rows09536_09600
theorem screenA118500Block09472_09600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09472 screenA118500Boundary09600 screenA118500Rows09472_09600 :=
  screenA118500Block09472_09536.append screenA118500Block09536_09600

def screenA118500Rows09600_09664 : List CellEndpoint := screenA118500Rows09600_09632++screenA118500Rows09632_09664
theorem screenA118500Block09600_09664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09600 screenA118500Boundary09664 screenA118500Rows09600_09664 :=
  screenA118500Block09600_09632.append screenA118500Block09632_09664

def screenA118500Rows09664_09728 : List CellEndpoint := screenA118500Rows09664_09696++screenA118500Rows09696_09728
theorem screenA118500Block09664_09728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09664 screenA118500Boundary09728 screenA118500Rows09664_09728 :=
  screenA118500Block09664_09696.append screenA118500Block09696_09728

def screenA118500Rows09600_09728 : List CellEndpoint := screenA118500Rows09600_09664++screenA118500Rows09664_09728
theorem screenA118500Block09600_09728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09600 screenA118500Boundary09728 screenA118500Rows09600_09728 :=
  screenA118500Block09600_09664.append screenA118500Block09664_09728

def screenA118500Rows09472_09728 : List CellEndpoint := screenA118500Rows09472_09600++screenA118500Rows09600_09728
theorem screenA118500Block09472_09728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09472 screenA118500Boundary09728 screenA118500Rows09472_09728 :=
  screenA118500Block09472_09600.append screenA118500Block09600_09728

def screenA118500Rows09216_09728 : List CellEndpoint := screenA118500Rows09216_09472++screenA118500Rows09472_09728
theorem screenA118500Block09216_09728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary09728 screenA118500Rows09216_09728 :=
  screenA118500Block09216_09472.append screenA118500Block09472_09728

end V8.RealModel.ScreenGrid
