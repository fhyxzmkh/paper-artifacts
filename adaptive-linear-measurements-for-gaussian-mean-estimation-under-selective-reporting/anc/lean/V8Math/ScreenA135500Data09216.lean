import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows09216_09248 : List CellEndpoint := [
  ⟨3397677,3689401⟩,
  ⟨3397617,3689346⟩,
  ⟨3397557,3689290⟩,
  ⟨3397496,3689235⟩,
  ⟨3397436,3689180⟩,
  ⟨3397376,3689125⟩,
  ⟨3397315,3689070⟩,
  ⟨3397255,3689014⟩,
  ⟨3397195,3688959⟩,
  ⟨3397134,3688904⟩,
  ⟨3397074,3688849⟩,
  ⟨3397014,3688794⟩,
  ⟨3396953,3688739⟩,
  ⟨3396893,3688683⟩,
  ⟨3396833,3688628⟩,
  ⟨3396772,3688573⟩,
  ⟨3396712,3688518⟩,
  ⟨3396652,3688463⟩,
  ⟨3396592,3688408⟩,
  ⟨3396531,3688353⟩,
  ⟨3396471,3688298⟩,
  ⟨3396411,3688242⟩,
  ⟨3396351,3688187⟩,
  ⟨3396290,3688132⟩,
  ⟨3396230,3688077⟩,
  ⟨3396170,3688022⟩,
  ⟨3396110,3687967⟩,
  ⟨3396049,3687912⟩,
  ⟨3395989,3687857⟩,
  ⟨3395929,3687802⟩,
  ⟨3395869,3687747⟩,
  ⟨3395808,3687692⟩
]

theorem screenA135500Block09216_09248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary09248 screenA135500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9216 screenA135500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09248_09280 : List CellEndpoint := [
  ⟨3395748,3687637⟩,
  ⟨3395688,3687582⟩,
  ⟨3395628,3687527⟩,
  ⟨3395568,3687471⟩,
  ⟨3395507,3687416⟩,
  ⟨3395447,3687361⟩,
  ⟨3395387,3687306⟩,
  ⟨3395327,3687251⟩,
  ⟨3395267,3687196⟩,
  ⟨3395207,3687141⟩,
  ⟨3395146,3687086⟩,
  ⟨3395086,3687031⟩,
  ⟨3395026,3686976⟩,
  ⟨3394966,3686921⟩,
  ⟨3394906,3686866⟩,
  ⟨3394846,3686811⟩,
  ⟨3394786,3686757⟩,
  ⟨3394726,3686702⟩,
  ⟨3394665,3686647⟩,
  ⟨3394605,3686592⟩,
  ⟨3394545,3686537⟩,
  ⟨3394485,3686482⟩,
  ⟨3394425,3686427⟩,
  ⟨3394365,3686372⟩,
  ⟨3394305,3686317⟩,
  ⟨3394245,3686262⟩,
  ⟨3394185,3686207⟩,
  ⟨3394125,3686152⟩,
  ⟨3394065,3686097⟩,
  ⟨3394005,3686042⟩,
  ⟨3393945,3685988⟩,
  ⟨3393885,3685933⟩
]

theorem screenA135500Block09248_09280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09248 screenA135500Boundary09280 screenA135500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9248 screenA135500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09280_09312 : List CellEndpoint := [
  ⟨3393824,3685878⟩,
  ⟨3393764,3685823⟩,
  ⟨3393704,3685768⟩,
  ⟨3393644,3685713⟩,
  ⟨3393584,3685658⟩,
  ⟨3393524,3685603⟩,
  ⟨3393464,3685549⟩,
  ⟨3393404,3685494⟩,
  ⟨3393344,3685439⟩,
  ⟨3393284,3685384⟩,
  ⟨3393224,3685329⟩,
  ⟨3393164,3685274⟩,
  ⟨3393104,3685220⟩,
  ⟨3393044,3685165⟩,
  ⟨3392984,3685110⟩,
  ⟨3392925,3685055⟩,
  ⟨3392865,3685000⟩,
  ⟨3392805,3684946⟩,
  ⟨3392745,3684891⟩,
  ⟨3392685,3684836⟩,
  ⟨3392625,3684781⟩,
  ⟨3392565,3684726⟩,
  ⟨3392505,3684672⟩,
  ⟨3392445,3684617⟩,
  ⟨3392385,3684562⟩,
  ⟨3392325,3684507⟩,
  ⟨3392265,3684453⟩,
  ⟨3392205,3684398⟩,
  ⟨3392145,3684343⟩,
  ⟨3392086,3684288⟩,
  ⟨3392026,3684234⟩,
  ⟨3391966,3684179⟩
]

theorem screenA135500Block09280_09312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09280 screenA135500Boundary09312 screenA135500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9280 screenA135500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09312_09344 : List CellEndpoint := [
  ⟨3391906,3684124⟩,
  ⟨3391846,3684070⟩,
  ⟨3391786,3684015⟩,
  ⟨3391726,3683960⟩,
  ⟨3391666,3683905⟩,
  ⟨3391607,3683851⟩,
  ⟨3391547,3683796⟩,
  ⟨3391487,3683741⟩,
  ⟨3391427,3683687⟩,
  ⟨3391367,3683632⟩,
  ⟨3391307,3683577⟩,
  ⟨3391248,3683523⟩,
  ⟨3391188,3683468⟩,
  ⟨3391128,3683413⟩,
  ⟨3391068,3683359⟩,
  ⟨3391008,3683304⟩,
  ⟨3390949,3683250⟩,
  ⟨3390889,3683195⟩,
  ⟨3390829,3683140⟩,
  ⟨3390769,3683086⟩,
  ⟨3390710,3683031⟩,
  ⟨3390650,3682976⟩,
  ⟨3390590,3682922⟩,
  ⟨3390530,3682867⟩,
  ⟨3390470,3682813⟩,
  ⟨3390411,3682758⟩,
  ⟨3390351,3682703⟩,
  ⟨3390291,3682649⟩,
  ⟨3390232,3682594⟩,
  ⟨3390172,3682540⟩,
  ⟨3390112,3682485⟩,
  ⟨3390052,3682431⟩
]

theorem screenA135500Block09312_09344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09312 screenA135500Boundary09344 screenA135500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9312 screenA135500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09344_09376 : List CellEndpoint := [
  ⟨3389993,3682376⟩,
  ⟨3389933,3682322⟩,
  ⟨3389873,3682267⟩,
  ⟨3389814,3682212⟩,
  ⟨3389754,3682158⟩,
  ⟨3389694,3682103⟩,
  ⟨3389635,3682049⟩,
  ⟨3389575,3681994⟩,
  ⟨3389515,3681940⟩,
  ⟨3389456,3681885⟩,
  ⟨3389396,3681831⟩,
  ⟨3389336,3681776⟩,
  ⟨3389277,3681722⟩,
  ⟨3389217,3681667⟩,
  ⟨3389157,3681613⟩,
  ⟨3389098,3681558⟩,
  ⟨3389038,3681504⟩,
  ⟨3388978,3681449⟩,
  ⟨3388919,3681395⟩,
  ⟨3388859,3681341⟩,
  ⟨3388800,3681286⟩,
  ⟨3388740,3681232⟩,
  ⟨3388680,3681177⟩,
  ⟨3388621,3681123⟩,
  ⟨3388561,3681068⟩,
  ⟨3388502,3681014⟩,
  ⟨3388442,3680959⟩,
  ⟨3388383,3680905⟩,
  ⟨3388323,3680851⟩,
  ⟨3388263,3680796⟩,
  ⟨3388204,3680742⟩,
  ⟨3388144,3680687⟩
]

theorem screenA135500Block09344_09376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09344 screenA135500Boundary09376 screenA135500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9344 screenA135500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09376_09408 : List CellEndpoint := [
  ⟨3388085,3680633⟩,
  ⟨3388025,3680579⟩,
  ⟨3387966,3680524⟩,
  ⟨3387906,3680470⟩,
  ⟨3387847,3680416⟩,
  ⟨3387787,3680361⟩,
  ⟨3387728,3680307⟩,
  ⟨3387668,3680252⟩,
  ⟨3387608,3680198⟩,
  ⟨3387549,3680144⟩,
  ⟨3387489,3680089⟩,
  ⟨3387430,3680035⟩,
  ⟨3387370,3679981⟩,
  ⟨3387311,3679926⟩,
  ⟨3387251,3679872⟩,
  ⟨3387192,3679818⟩,
  ⟨3387133,3679764⟩,
  ⟨3387073,3679709⟩,
  ⟨3387014,3679655⟩,
  ⟨3386954,3679601⟩,
  ⟨3386895,3679546⟩,
  ⟨3386835,3679492⟩,
  ⟨3386776,3679438⟩,
  ⟨3386716,3679384⟩,
  ⟨3386657,3679329⟩,
  ⟨3386598,3679275⟩,
  ⟨3386538,3679221⟩,
  ⟨3386479,3679166⟩,
  ⟨3386419,3679112⟩,
  ⟨3386360,3679058⟩,
  ⟨3386300,3679004⟩,
  ⟨3386241,3678950⟩
]

theorem screenA135500Block09376_09408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09376 screenA135500Boundary09408 screenA135500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9376 screenA135500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09408_09440 : List CellEndpoint := [
  ⟨3386182,3678895⟩,
  ⟨3386122,3678841⟩,
  ⟨3386063,3678787⟩,
  ⟨3386004,3678733⟩,
  ⟨3385944,3678678⟩,
  ⟨3385885,3678624⟩,
  ⟨3385825,3678570⟩,
  ⟨3385766,3678516⟩,
  ⟨3385707,3678462⟩,
  ⟨3385647,3678407⟩,
  ⟨3385588,3678353⟩,
  ⟨3385529,3678299⟩,
  ⟨3385469,3678245⟩,
  ⟨3385410,3678191⟩,
  ⟨3385351,3678137⟩,
  ⟨3385291,3678083⟩,
  ⟨3385232,3678028⟩,
  ⟨3385173,3677974⟩,
  ⟨3385113,3677920⟩,
  ⟨3385054,3677866⟩,
  ⟨3384995,3677812⟩,
  ⟨3384936,3677758⟩,
  ⟨3384876,3677704⟩,
  ⟨3384817,3677649⟩,
  ⟨3384758,3677595⟩,
  ⟨3384699,3677541⟩,
  ⟨3384639,3677487⟩,
  ⟨3384580,3677433⟩,
  ⟨3384521,3677379⟩,
  ⟨3384462,3677325⟩,
  ⟨3384402,3677271⟩,
  ⟨3384343,3677217⟩
]

theorem screenA135500Block09408_09440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09408 screenA135500Boundary09440 screenA135500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9408 screenA135500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09440_09472 : List CellEndpoint := [
  ⟨3384284,3677163⟩,
  ⟨3384225,3677109⟩,
  ⟨3384165,3677055⟩,
  ⟨3384106,3677001⟩,
  ⟨3384047,3676946⟩,
  ⟨3383988,3676892⟩,
  ⟨3383929,3676838⟩,
  ⟨3383869,3676784⟩,
  ⟨3383810,3676730⟩,
  ⟨3383751,3676676⟩,
  ⟨3383692,3676622⟩,
  ⟨3383633,3676568⟩,
  ⟨3383574,3676514⟩,
  ⟨3383514,3676460⟩,
  ⟨3383455,3676406⟩,
  ⟨3383396,3676352⟩,
  ⟨3383337,3676298⟩,
  ⟨3383278,3676244⟩,
  ⟨3383219,3676190⟩,
  ⟨3383160,3676136⟩,
  ⟨3383100,3676082⟩,
  ⟨3383041,3676028⟩,
  ⟨3382982,3675975⟩,
  ⟨3382923,3675921⟩,
  ⟨3382864,3675867⟩,
  ⟨3382805,3675813⟩,
  ⟨3382746,3675759⟩,
  ⟨3382687,3675705⟩,
  ⟨3382628,3675651⟩,
  ⟨3382568,3675597⟩,
  ⟨3382509,3675543⟩,
  ⟨3382450,3675489⟩
]

theorem screenA135500Block09440_09472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09440 screenA135500Boundary09472 screenA135500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9440 screenA135500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09472_09504 : List CellEndpoint := [
  ⟨3382391,3675435⟩,
  ⟨3382332,3675381⟩,
  ⟨3382273,3675327⟩,
  ⟨3382214,3675274⟩,
  ⟨3382155,3675220⟩,
  ⟨3382096,3675166⟩,
  ⟨3382037,3675112⟩,
  ⟨3381978,3675058⟩,
  ⟨3381919,3675004⟩,
  ⟨3381860,3674950⟩,
  ⟨3381801,3674896⟩,
  ⟨3381742,3674843⟩,
  ⟨3381683,3674789⟩,
  ⟨3381624,3674735⟩,
  ⟨3381565,3674681⟩,
  ⟨3381506,3674627⟩,
  ⟨3381447,3674573⟩,
  ⟨3381388,3674520⟩,
  ⟨3381329,3674466⟩,
  ⟨3381270,3674412⟩,
  ⟨3381211,3674358⟩,
  ⟨3381152,3674304⟩,
  ⟨3381093,3674251⟩,
  ⟨3381034,3674197⟩,
  ⟨3380975,3674143⟩,
  ⟨3380916,3674089⟩,
  ⟨3380857,3674035⟩,
  ⟨3380798,3673982⟩,
  ⟨3380739,3673928⟩,
  ⟨3380680,3673874⟩,
  ⟨3380621,3673820⟩,
  ⟨3380563,3673767⟩
]

theorem screenA135500Block09472_09504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09472 screenA135500Boundary09504 screenA135500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9472 screenA135500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09504_09536 : List CellEndpoint := [
  ⟨3380504,3673713⟩,
  ⟨3380445,3673659⟩,
  ⟨3380386,3673605⟩,
  ⟨3380327,3673552⟩,
  ⟨3380268,3673498⟩,
  ⟨3380209,3673444⟩,
  ⟨3380150,3673391⟩,
  ⟨3380091,3673337⟩,
  ⟨3380033,3673283⟩,
  ⟨3379974,3673229⟩,
  ⟨3379915,3673176⟩,
  ⟨3379856,3673122⟩,
  ⟨3379797,3673068⟩,
  ⟨3379738,3673015⟩,
  ⟨3379679,3672961⟩,
  ⟨3379621,3672907⟩,
  ⟨3379562,3672854⟩,
  ⟨3379503,3672800⟩,
  ⟨3379444,3672746⟩,
  ⟨3379385,3672693⟩,
  ⟨3379326,3672639⟩,
  ⟨3379268,3672585⟩,
  ⟨3379209,3672532⟩,
  ⟨3379150,3672478⟩,
  ⟨3379091,3672424⟩,
  ⟨3379032,3672371⟩,
  ⟨3378974,3672317⟩,
  ⟨3378915,3672264⟩,
  ⟨3378856,3672210⟩,
  ⟨3378797,3672156⟩,
  ⟨3378738,3672103⟩,
  ⟨3378680,3672049⟩
]

theorem screenA135500Block09504_09536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09504 screenA135500Boundary09536 screenA135500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9504 screenA135500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09536_09568 : List CellEndpoint := [
  ⟨3378621,3671996⟩,
  ⟨3378562,3671942⟩,
  ⟨3378503,3671888⟩,
  ⟨3378445,3671835⟩,
  ⟨3378386,3671781⟩,
  ⟨3378327,3671728⟩,
  ⟨3378269,3671674⟩,
  ⟨3378210,3671621⟩,
  ⟨3378151,3671567⟩,
  ⟨3378092,3671514⟩,
  ⟨3378034,3671460⟩,
  ⟨3377975,3671406⟩,
  ⟨3377916,3671353⟩,
  ⟨3377858,3671299⟩,
  ⟨3377799,3671246⟩,
  ⟨3377740,3671192⟩,
  ⟨3377682,3671139⟩,
  ⟨3377623,3671085⟩,
  ⟨3377564,3671032⟩,
  ⟨3377506,3670978⟩,
  ⟨3377447,3670925⟩,
  ⟨3377388,3670871⟩,
  ⟨3377330,3670818⟩,
  ⟨3377271,3670764⟩,
  ⟨3377212,3670711⟩,
  ⟨3377154,3670658⟩,
  ⟨3377095,3670604⟩,
  ⟨3377036,3670551⟩,
  ⟨3376978,3670497⟩,
  ⟨3376919,3670444⟩,
  ⟨3376861,3670390⟩,
  ⟨3376802,3670337⟩
]

theorem screenA135500Block09536_09568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09536 screenA135500Boundary09568 screenA135500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9536 screenA135500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09568_09600 : List CellEndpoint := [
  ⟨3376743,3670283⟩,
  ⟨3376685,3670230⟩,
  ⟨3376626,3670177⟩,
  ⟨3376568,3670123⟩,
  ⟨3376509,3670070⟩,
  ⟨3376450,3670016⟩,
  ⟨3376392,3669963⟩,
  ⟨3376333,3669909⟩,
  ⟨3376275,3669856⟩,
  ⟨3376216,3669803⟩,
  ⟨3376158,3669749⟩,
  ⟨3376099,3669696⟩,
  ⟨3376041,3669643⟩,
  ⟨3375982,3669589⟩,
  ⟨3375924,3669536⟩,
  ⟨3375865,3669482⟩,
  ⟨3375806,3669429⟩,
  ⟨3375748,3669376⟩,
  ⟨3375689,3669322⟩,
  ⟨3375631,3669269⟩,
  ⟨3375572,3669216⟩,
  ⟨3375514,3669162⟩,
  ⟨3375455,3669109⟩,
  ⟨3375397,3669056⟩,
  ⟨3375338,3669002⟩,
  ⟨3375280,3668949⟩,
  ⟨3375222,3668896⟩,
  ⟨3375163,3668843⟩,
  ⟨3375105,3668789⟩,
  ⟨3375046,3668736⟩,
  ⟨3374988,3668683⟩,
  ⟨3374929,3668629⟩
]

theorem screenA135500Block09568_09600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09568 screenA135500Boundary09600 screenA135500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9568 screenA135500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09600_09632 : List CellEndpoint := [
  ⟨3374871,3668576⟩,
  ⟨3374812,3668523⟩,
  ⟨3374754,3668470⟩,
  ⟨3374695,3668416⟩,
  ⟨3374637,3668363⟩,
  ⟨3374579,3668310⟩,
  ⟨3374520,3668257⟩,
  ⟨3374462,3668203⟩,
  ⟨3374403,3668150⟩,
  ⟨3374345,3668097⟩,
  ⟨3374287,3668044⟩,
  ⟨3374228,3667990⟩,
  ⟨3374170,3667937⟩,
  ⟨3374111,3667884⟩,
  ⟨3374053,3667831⟩,
  ⟨3373995,3667778⟩,
  ⟨3373936,3667724⟩,
  ⟨3373878,3667671⟩,
  ⟨3373820,3667618⟩,
  ⟨3373761,3667565⟩,
  ⟨3373703,3667512⟩,
  ⟨3373645,3667458⟩,
  ⟨3373586,3667405⟩,
  ⟨3373528,3667352⟩,
  ⟨3373470,3667299⟩,
  ⟨3373411,3667246⟩,
  ⟨3373353,3667193⟩,
  ⟨3373295,3667140⟩,
  ⟨3373236,3667086⟩,
  ⟨3373178,3667033⟩,
  ⟨3373120,3666980⟩,
  ⟨3373061,3666927⟩
]

theorem screenA135500Block09600_09632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09600 screenA135500Boundary09632 screenA135500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9600 screenA135500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09632_09664 : List CellEndpoint := [
  ⟨3373003,3666874⟩,
  ⟨3372945,3666821⟩,
  ⟨3372887,3666768⟩,
  ⟨3372828,3666715⟩,
  ⟨3372770,3666661⟩,
  ⟨3372712,3666608⟩,
  ⟨3372653,3666555⟩,
  ⟨3372595,3666502⟩,
  ⟨3372537,3666449⟩,
  ⟨3372479,3666396⟩,
  ⟨3372420,3666343⟩,
  ⟨3372362,3666290⟩,
  ⟨3372304,3666237⟩,
  ⟨3372246,3666184⟩,
  ⟨3372187,3666131⟩,
  ⟨3372129,3666078⟩,
  ⟨3372071,3666025⟩,
  ⟨3372013,3665972⟩,
  ⟨3371955,3665919⟩,
  ⟨3371896,3665866⟩,
  ⟨3371838,3665813⟩,
  ⟨3371780,3665760⟩,
  ⟨3371722,3665706⟩,
  ⟨3371664,3665653⟩,
  ⟨3371605,3665600⟩,
  ⟨3371547,3665547⟩,
  ⟨3371489,3665494⟩,
  ⟨3371431,3665441⟩,
  ⟨3371373,3665389⟩,
  ⟨3371315,3665336⟩,
  ⟨3371256,3665283⟩,
  ⟨3371198,3665230⟩
]

theorem screenA135500Block09632_09664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09632 screenA135500Boundary09664 screenA135500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9632 screenA135500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09664_09696 : List CellEndpoint := [
  ⟨3371140,3665177⟩,
  ⟨3371082,3665124⟩,
  ⟨3371024,3665071⟩,
  ⟨3370966,3665018⟩,
  ⟨3370908,3664965⟩,
  ⟨3370850,3664912⟩,
  ⟨3370791,3664859⟩,
  ⟨3370733,3664806⟩,
  ⟨3370675,3664753⟩,
  ⟨3370617,3664700⟩,
  ⟨3370559,3664647⟩,
  ⟨3370501,3664594⟩,
  ⟨3370443,3664541⟩,
  ⟨3370385,3664488⟩,
  ⟨3370327,3664436⟩,
  ⟨3370269,3664383⟩,
  ⟨3370211,3664330⟩,
  ⟨3370153,3664277⟩,
  ⟨3370094,3664224⟩,
  ⟨3370036,3664171⟩,
  ⟨3369978,3664118⟩,
  ⟨3369920,3664065⟩,
  ⟨3369862,3664013⟩,
  ⟨3369804,3663960⟩,
  ⟨3369746,3663907⟩,
  ⟨3369688,3663854⟩,
  ⟨3369630,3663801⟩,
  ⟨3369572,3663748⟩,
  ⟨3369514,3663696⟩,
  ⟨3369456,3663643⟩,
  ⟨3369398,3663590⟩,
  ⟨3369340,3663537⟩
]

theorem screenA135500Block09664_09696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09664 screenA135500Boundary09696 screenA135500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9664 screenA135500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09696_09728 : List CellEndpoint := [
  ⟨3369282,3663484⟩,
  ⟨3369224,3663431⟩,
  ⟨3369166,3663379⟩,
  ⟨3369108,3663326⟩,
  ⟨3369050,3663273⟩,
  ⟨3368992,3663220⟩,
  ⟨3368934,3663167⟩,
  ⟨3368876,3663115⟩,
  ⟨3368818,3663062⟩,
  ⟨3368761,3663009⟩,
  ⟨3368703,3662956⟩,
  ⟨3368645,3662904⟩,
  ⟨3368587,3662851⟩,
  ⟨3368529,3662798⟩,
  ⟨3368471,3662745⟩,
  ⟨3368413,3662693⟩,
  ⟨3368355,3662640⟩,
  ⟨3368297,3662587⟩,
  ⟨3368239,3662534⟩,
  ⟨3368181,3662482⟩,
  ⟨3368123,3662429⟩,
  ⟨3368066,3662376⟩,
  ⟨3368008,3662324⟩,
  ⟨3367950,3662271⟩,
  ⟨3367892,3662218⟩,
  ⟨3367834,3662165⟩,
  ⟨3367776,3662113⟩,
  ⟨3367718,3662060⟩,
  ⟨3367661,3662007⟩,
  ⟨3367603,3661955⟩,
  ⟨3367545,3661902⟩,
  ⟨3367487,3661849⟩
]

theorem screenA135500Block09696_09728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09696 screenA135500Boundary09728 screenA135500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9696 screenA135500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09216_09280 : List CellEndpoint := screenA135500Rows09216_09248++screenA135500Rows09248_09280
theorem screenA135500Block09216_09280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary09280 screenA135500Rows09216_09280 :=
  screenA135500Block09216_09248.append screenA135500Block09248_09280

def screenA135500Rows09280_09344 : List CellEndpoint := screenA135500Rows09280_09312++screenA135500Rows09312_09344
theorem screenA135500Block09280_09344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09280 screenA135500Boundary09344 screenA135500Rows09280_09344 :=
  screenA135500Block09280_09312.append screenA135500Block09312_09344

def screenA135500Rows09216_09344 : List CellEndpoint := screenA135500Rows09216_09280++screenA135500Rows09280_09344
theorem screenA135500Block09216_09344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary09344 screenA135500Rows09216_09344 :=
  screenA135500Block09216_09280.append screenA135500Block09280_09344

def screenA135500Rows09344_09408 : List CellEndpoint := screenA135500Rows09344_09376++screenA135500Rows09376_09408
theorem screenA135500Block09344_09408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09344 screenA135500Boundary09408 screenA135500Rows09344_09408 :=
  screenA135500Block09344_09376.append screenA135500Block09376_09408

def screenA135500Rows09408_09472 : List CellEndpoint := screenA135500Rows09408_09440++screenA135500Rows09440_09472
theorem screenA135500Block09408_09472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09408 screenA135500Boundary09472 screenA135500Rows09408_09472 :=
  screenA135500Block09408_09440.append screenA135500Block09440_09472

def screenA135500Rows09344_09472 : List CellEndpoint := screenA135500Rows09344_09408++screenA135500Rows09408_09472
theorem screenA135500Block09344_09472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09344 screenA135500Boundary09472 screenA135500Rows09344_09472 :=
  screenA135500Block09344_09408.append screenA135500Block09408_09472

def screenA135500Rows09216_09472 : List CellEndpoint := screenA135500Rows09216_09344++screenA135500Rows09344_09472
theorem screenA135500Block09216_09472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary09472 screenA135500Rows09216_09472 :=
  screenA135500Block09216_09344.append screenA135500Block09344_09472

def screenA135500Rows09472_09536 : List CellEndpoint := screenA135500Rows09472_09504++screenA135500Rows09504_09536
theorem screenA135500Block09472_09536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09472 screenA135500Boundary09536 screenA135500Rows09472_09536 :=
  screenA135500Block09472_09504.append screenA135500Block09504_09536

def screenA135500Rows09536_09600 : List CellEndpoint := screenA135500Rows09536_09568++screenA135500Rows09568_09600
theorem screenA135500Block09536_09600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09536 screenA135500Boundary09600 screenA135500Rows09536_09600 :=
  screenA135500Block09536_09568.append screenA135500Block09568_09600

def screenA135500Rows09472_09600 : List CellEndpoint := screenA135500Rows09472_09536++screenA135500Rows09536_09600
theorem screenA135500Block09472_09600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09472 screenA135500Boundary09600 screenA135500Rows09472_09600 :=
  screenA135500Block09472_09536.append screenA135500Block09536_09600

def screenA135500Rows09600_09664 : List CellEndpoint := screenA135500Rows09600_09632++screenA135500Rows09632_09664
theorem screenA135500Block09600_09664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09600 screenA135500Boundary09664 screenA135500Rows09600_09664 :=
  screenA135500Block09600_09632.append screenA135500Block09632_09664

def screenA135500Rows09664_09728 : List CellEndpoint := screenA135500Rows09664_09696++screenA135500Rows09696_09728
theorem screenA135500Block09664_09728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09664 screenA135500Boundary09728 screenA135500Rows09664_09728 :=
  screenA135500Block09664_09696.append screenA135500Block09696_09728

def screenA135500Rows09600_09728 : List CellEndpoint := screenA135500Rows09600_09664++screenA135500Rows09664_09728
theorem screenA135500Block09600_09728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09600 screenA135500Boundary09728 screenA135500Rows09600_09728 :=
  screenA135500Block09600_09664.append screenA135500Block09664_09728

def screenA135500Rows09472_09728 : List CellEndpoint := screenA135500Rows09472_09600++screenA135500Rows09600_09728
theorem screenA135500Block09472_09728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09472 screenA135500Boundary09728 screenA135500Rows09472_09728 :=
  screenA135500Block09472_09600.append screenA135500Block09600_09728

def screenA135500Rows09216_09728 : List CellEndpoint := screenA135500Rows09216_09472++screenA135500Rows09472_09728
theorem screenA135500Block09216_09728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary09728 screenA135500Rows09216_09728 :=
  screenA135500Block09216_09472.append screenA135500Block09472_09728

end V8.RealModel.ScreenGrid
