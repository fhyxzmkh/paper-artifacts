import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows08704_08736 : List CellEndpoint := [
  ⟨3389166,3680915⟩,
  ⟨3389102,3680856⟩,
  ⟨3389038,3680798⟩,
  ⟨3388975,3680739⟩,
  ⟨3388911,3680681⟩,
  ⟨3388847,3680622⟩,
  ⟨3388783,3680563⟩,
  ⟨3388719,3680505⟩,
  ⟨3388656,3680446⟩,
  ⟨3388592,3680388⟩,
  ⟨3388528,3680329⟩,
  ⟨3388464,3680271⟩,
  ⟨3388401,3680212⟩,
  ⟨3388337,3680154⟩,
  ⟨3388273,3680095⟩,
  ⟨3388210,3680037⟩,
  ⟨3388146,3679978⟩,
  ⟨3388082,3679920⟩,
  ⟨3388018,3679861⟩,
  ⟨3387955,3679803⟩,
  ⟨3387891,3679744⟩,
  ⟨3387827,3679686⟩,
  ⟨3387764,3679627⟩,
  ⟨3387700,3679569⟩,
  ⟨3387636,3679511⟩,
  ⟨3387573,3679452⟩,
  ⟨3387509,3679394⟩,
  ⟨3387445,3679335⟩,
  ⟨3387382,3679277⟩,
  ⟨3387318,3679218⟩,
  ⟨3387254,3679160⟩,
  ⟨3387191,3679102⟩
]

theorem screenA118500Block08704_08736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08704 screenA118500Boundary08736 screenA118500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8704 screenA118500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08736_08768 : List CellEndpoint := [
  ⟨3387127,3679043⟩,
  ⟨3387064,3678985⟩,
  ⟨3387000,3678926⟩,
  ⟨3386936,3678868⟩,
  ⟨3386873,3678810⟩,
  ⟨3386809,3678751⟩,
  ⟨3386746,3678693⟩,
  ⟨3386682,3678635⟩,
  ⟨3386619,3678576⟩,
  ⟨3386555,3678518⟩,
  ⟨3386491,3678460⟩,
  ⟨3386428,3678401⟩,
  ⟨3386364,3678343⟩,
  ⟨3386301,3678285⟩,
  ⟨3386237,3678226⟩,
  ⟨3386174,3678168⟩,
  ⟨3386110,3678110⟩,
  ⟨3386047,3678051⟩,
  ⟨3385983,3677993⟩,
  ⟨3385920,3677935⟩,
  ⟨3385856,3677877⟩,
  ⟨3385793,3677818⟩,
  ⟨3385729,3677760⟩,
  ⟨3385666,3677702⟩,
  ⟨3385602,3677643⟩,
  ⟨3385539,3677585⟩,
  ⟨3385475,3677527⟩,
  ⟨3385412,3677469⟩,
  ⟨3385348,3677411⟩,
  ⟨3385285,3677352⟩,
  ⟨3385221,3677294⟩,
  ⟨3385158,3677236⟩
]

theorem screenA118500Block08736_08768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08736 screenA118500Boundary08768 screenA118500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8736 screenA118500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08768_08800 : List CellEndpoint := [
  ⟨3385095,3677178⟩,
  ⟨3385031,3677119⟩,
  ⟨3384968,3677061⟩,
  ⟨3384904,3677003⟩,
  ⟨3384841,3676945⟩,
  ⟨3384778,3676887⟩,
  ⟨3384714,3676828⟩,
  ⟨3384651,3676770⟩,
  ⟨3384587,3676712⟩,
  ⟨3384524,3676654⟩,
  ⟨3384461,3676596⟩,
  ⟨3384397,3676538⟩,
  ⟨3384334,3676480⟩,
  ⟨3384271,3676421⟩,
  ⟨3384207,3676363⟩,
  ⟨3384144,3676305⟩,
  ⟨3384081,3676247⟩,
  ⟨3384017,3676189⟩,
  ⟨3383954,3676131⟩,
  ⟨3383891,3676073⟩,
  ⟨3383827,3676015⟩,
  ⟨3383764,3675957⟩,
  ⟨3383701,3675898⟩,
  ⟨3383637,3675840⟩,
  ⟨3383574,3675782⟩,
  ⟨3383511,3675724⟩,
  ⟨3383448,3675666⟩,
  ⟨3383384,3675608⟩,
  ⟨3383321,3675550⟩,
  ⟨3383258,3675492⟩,
  ⟨3383195,3675434⟩,
  ⟨3383131,3675376⟩
]

theorem screenA118500Block08768_08800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08768 screenA118500Boundary08800 screenA118500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8768 screenA118500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08800_08832 : List CellEndpoint := [
  ⟨3383068,3675318⟩,
  ⟨3383005,3675260⟩,
  ⟨3382942,3675202⟩,
  ⟨3382878,3675144⟩,
  ⟨3382815,3675086⟩,
  ⟨3382752,3675028⟩,
  ⟨3382689,3674970⟩,
  ⟨3382625,3674912⟩,
  ⟨3382562,3674854⟩,
  ⟨3382499,3674796⟩,
  ⟨3382436,3674738⟩,
  ⟨3382373,3674680⟩,
  ⟨3382310,3674622⟩,
  ⟨3382246,3674564⟩,
  ⟨3382183,3674506⟩,
  ⟨3382120,3674448⟩,
  ⟨3382057,3674390⟩,
  ⟨3381994,3674332⟩,
  ⟨3381931,3674275⟩,
  ⟨3381867,3674217⟩,
  ⟨3381804,3674159⟩,
  ⟨3381741,3674101⟩,
  ⟨3381678,3674043⟩,
  ⟨3381615,3673985⟩,
  ⟨3381552,3673927⟩,
  ⟨3381489,3673869⟩,
  ⟨3381426,3673811⟩,
  ⟨3381363,3673754⟩,
  ⟨3381299,3673696⟩,
  ⟨3381236,3673638⟩,
  ⟨3381173,3673580⟩,
  ⟨3381110,3673522⟩
]

theorem screenA118500Block08800_08832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08800 screenA118500Boundary08832 screenA118500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8800 screenA118500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08832_08864 : List CellEndpoint := [
  ⟨3381047,3673464⟩,
  ⟨3380984,3673406⟩,
  ⟨3380921,3673349⟩,
  ⟨3380858,3673291⟩,
  ⟨3380795,3673233⟩,
  ⟨3380732,3673175⟩,
  ⟨3380669,3673117⟩,
  ⟨3380606,3673060⟩,
  ⟨3380543,3673002⟩,
  ⟨3380480,3672944⟩,
  ⟨3380417,3672886⟩,
  ⟨3380354,3672828⟩,
  ⟨3380291,3672771⟩,
  ⟨3380228,3672713⟩,
  ⟨3380165,3672655⟩,
  ⟨3380102,3672597⟩,
  ⟨3380039,3672540⟩,
  ⟨3379976,3672482⟩,
  ⟨3379913,3672424⟩,
  ⟨3379850,3672366⟩,
  ⟨3379787,3672309⟩,
  ⟨3379724,3672251⟩,
  ⟨3379661,3672193⟩,
  ⟨3379598,3672136⟩,
  ⟨3379535,3672078⟩,
  ⟨3379473,3672020⟩,
  ⟨3379410,3671962⟩,
  ⟨3379347,3671905⟩,
  ⟨3379284,3671847⟩,
  ⟨3379221,3671789⟩,
  ⟨3379158,3671732⟩,
  ⟨3379095,3671674⟩
]

theorem screenA118500Block08832_08864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08832 screenA118500Boundary08864 screenA118500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8832 screenA118500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08864_08896 : List CellEndpoint := [
  ⟨3379032,3671616⟩,
  ⟨3378969,3671559⟩,
  ⟨3378907,3671501⟩,
  ⟨3378844,3671443⟩,
  ⟨3378781,3671386⟩,
  ⟨3378718,3671328⟩,
  ⟨3378655,3671271⟩,
  ⟨3378592,3671213⟩,
  ⟨3378529,3671155⟩,
  ⟨3378467,3671098⟩,
  ⟨3378404,3671040⟩,
  ⟨3378341,3670983⟩,
  ⟨3378278,3670925⟩,
  ⟨3378215,3670867⟩,
  ⟨3378153,3670810⟩,
  ⟨3378090,3670752⟩,
  ⟨3378027,3670695⟩,
  ⟨3377964,3670637⟩,
  ⟨3377901,3670580⟩,
  ⟨3377839,3670522⟩,
  ⟨3377776,3670464⟩,
  ⟨3377713,3670407⟩,
  ⟨3377650,3670349⟩,
  ⟨3377588,3670292⟩,
  ⟨3377525,3670234⟩,
  ⟨3377462,3670177⟩,
  ⟨3377399,3670119⟩,
  ⟨3377337,3670062⟩,
  ⟨3377274,3670004⟩,
  ⟨3377211,3669947⟩,
  ⟨3377149,3669889⟩,
  ⟨3377086,3669832⟩
]

theorem screenA118500Block08864_08896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08864 screenA118500Boundary08896 screenA118500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8864 screenA118500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08896_08928 : List CellEndpoint := [
  ⟨3377023,3669774⟩,
  ⟨3376961,3669717⟩,
  ⟨3376898,3669659⟩,
  ⟨3376835,3669602⟩,
  ⟨3376772,3669545⟩,
  ⟨3376710,3669487⟩,
  ⟨3376647,3669430⟩,
  ⟨3376585,3669372⟩,
  ⟨3376522,3669315⟩,
  ⟨3376459,3669257⟩,
  ⟨3376397,3669200⟩,
  ⟨3376334,3669143⟩,
  ⟨3376271,3669085⟩,
  ⟨3376209,3669028⟩,
  ⟨3376146,3668970⟩,
  ⟨3376083,3668913⟩,
  ⟨3376021,3668856⟩,
  ⟨3375958,3668798⟩,
  ⟨3375896,3668741⟩,
  ⟨3375833,3668683⟩,
  ⟨3375771,3668626⟩,
  ⟨3375708,3668569⟩,
  ⟨3375645,3668511⟩,
  ⟨3375583,3668454⟩,
  ⟨3375520,3668397⟩,
  ⟨3375458,3668339⟩,
  ⟨3375395,3668282⟩,
  ⟨3375333,3668225⟩,
  ⟨3375270,3668167⟩,
  ⟨3375208,3668110⟩,
  ⟨3375145,3668053⟩,
  ⟨3375083,3667996⟩
]

theorem screenA118500Block08896_08928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08896 screenA118500Boundary08928 screenA118500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8896 screenA118500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08928_08960 : List CellEndpoint := [
  ⟨3375020,3667938⟩,
  ⟨3374958,3667881⟩,
  ⟨3374895,3667824⟩,
  ⟨3374833,3667766⟩,
  ⟨3374770,3667709⟩,
  ⟨3374708,3667652⟩,
  ⟨3374645,3667595⟩,
  ⟨3374583,3667537⟩,
  ⟨3374520,3667480⟩,
  ⟨3374458,3667423⟩,
  ⟨3374395,3667366⟩,
  ⟨3374333,3667308⟩,
  ⟨3374270,3667251⟩,
  ⟨3374208,3667194⟩,
  ⟨3374145,3667137⟩,
  ⟨3374083,3667079⟩,
  ⟨3374021,3667022⟩,
  ⟨3373958,3666965⟩,
  ⟨3373896,3666908⟩,
  ⟨3373833,3666851⟩,
  ⟨3373771,3666794⟩,
  ⟨3373709,3666736⟩,
  ⟨3373646,3666679⟩,
  ⟨3373584,3666622⟩,
  ⟨3373521,3666565⟩,
  ⟨3373459,3666508⟩,
  ⟨3373397,3666451⟩,
  ⟨3373334,3666393⟩,
  ⟨3373272,3666336⟩,
  ⟨3373210,3666279⟩,
  ⟨3373147,3666222⟩,
  ⟨3373085,3666165⟩
]

theorem screenA118500Block08928_08960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08928 screenA118500Boundary08960 screenA118500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8928 screenA118500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08960_08992 : List CellEndpoint := [
  ⟨3373023,3666108⟩,
  ⟨3372960,3666051⟩,
  ⟨3372898,3665994⟩,
  ⟨3372836,3665936⟩,
  ⟨3372773,3665879⟩,
  ⟨3372711,3665822⟩,
  ⟨3372649,3665765⟩,
  ⟨3372586,3665708⟩,
  ⟨3372524,3665651⟩,
  ⟨3372462,3665594⟩,
  ⟨3372399,3665537⟩,
  ⟨3372337,3665480⟩,
  ⟨3372275,3665423⟩,
  ⟨3372213,3665366⟩,
  ⟨3372150,3665309⟩,
  ⟨3372088,3665252⟩,
  ⟨3372026,3665195⟩,
  ⟨3371964,3665138⟩,
  ⟨3371901,3665081⟩,
  ⟨3371839,3665024⟩,
  ⟨3371777,3664967⟩,
  ⟨3371715,3664910⟩,
  ⟨3371652,3664853⟩,
  ⟨3371590,3664796⟩,
  ⟨3371528,3664739⟩,
  ⟨3371466,3664682⟩,
  ⟨3371404,3664625⟩,
  ⟨3371341,3664568⟩,
  ⟨3371279,3664511⟩,
  ⟨3371217,3664454⟩,
  ⟨3371155,3664397⟩,
  ⟨3371093,3664340⟩
]

theorem screenA118500Block08960_08992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08960 screenA118500Boundary08992 screenA118500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8960 screenA118500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08992_09024 : List CellEndpoint := [
  ⟨3371031,3664283⟩,
  ⟨3370968,3664226⟩,
  ⟨3370906,3664169⟩,
  ⟨3370844,3664112⟩,
  ⟨3370782,3664055⟩,
  ⟨3370720,3663998⟩,
  ⟨3370658,3663942⟩,
  ⟨3370596,3663885⟩,
  ⟨3370534,3663828⟩,
  ⟨3370471,3663771⟩,
  ⟨3370409,3663714⟩,
  ⟨3370347,3663657⟩,
  ⟨3370285,3663600⟩,
  ⟨3370223,3663543⟩,
  ⟨3370161,3663486⟩,
  ⟨3370099,3663430⟩,
  ⟨3370037,3663373⟩,
  ⟨3369975,3663316⟩,
  ⟨3369913,3663259⟩,
  ⟨3369851,3663202⟩,
  ⟨3369789,3663145⟩,
  ⟨3369727,3663089⟩,
  ⟨3369665,3663032⟩,
  ⟨3369602,3662975⟩,
  ⟨3369540,3662918⟩,
  ⟨3369478,3662861⟩,
  ⟨3369416,3662805⟩,
  ⟨3369354,3662748⟩,
  ⟨3369292,3662691⟩,
  ⟨3369230,3662634⟩,
  ⟨3369168,3662577⟩,
  ⟨3369106,3662521⟩
]

theorem screenA118500Block08992_09024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08992 screenA118500Boundary09024 screenA118500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8992 screenA118500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09024_09056 : List CellEndpoint := [
  ⟨3369044,3662464⟩,
  ⟨3368983,3662407⟩,
  ⟨3368921,3662350⟩,
  ⟨3368859,3662294⟩,
  ⟨3368797,3662237⟩,
  ⟨3368735,3662180⟩,
  ⟨3368673,3662124⟩,
  ⟨3368611,3662067⟩,
  ⟨3368549,3662010⟩,
  ⟨3368487,3661953⟩,
  ⟨3368425,3661897⟩,
  ⟨3368363,3661840⟩,
  ⟨3368301,3661783⟩,
  ⟨3368239,3661727⟩,
  ⟨3368177,3661670⟩,
  ⟨3368116,3661613⟩,
  ⟨3368054,3661557⟩,
  ⟨3367992,3661500⟩,
  ⟨3367930,3661443⟩,
  ⟨3367868,3661387⟩,
  ⟨3367806,3661330⟩,
  ⟨3367744,3661273⟩,
  ⟨3367682,3661217⟩,
  ⟨3367621,3661160⟩,
  ⟨3367559,3661103⟩,
  ⟨3367497,3661047⟩,
  ⟨3367435,3660990⟩,
  ⟨3367373,3660934⟩,
  ⟨3367311,3660877⟩,
  ⟨3367250,3660820⟩,
  ⟨3367188,3660764⟩,
  ⟨3367126,3660707⟩
]

theorem screenA118500Block09024_09056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09024 screenA118500Boundary09056 screenA118500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9024 screenA118500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09056_09088 : List CellEndpoint := [
  ⟨3367064,3660651⟩,
  ⟨3367002,3660594⟩,
  ⟨3366941,3660537⟩,
  ⟨3366879,3660481⟩,
  ⟨3366817,3660424⟩,
  ⟨3366755,3660368⟩,
  ⟨3366693,3660311⟩,
  ⟨3366632,3660255⟩,
  ⟨3366570,3660198⟩,
  ⟨3366508,3660142⟩,
  ⟨3366446,3660085⟩,
  ⟨3366385,3660028⟩,
  ⟨3366323,3659972⟩,
  ⟨3366261,3659915⟩,
  ⟨3366199,3659859⟩,
  ⟨3366138,3659802⟩,
  ⟨3366076,3659746⟩,
  ⟨3366014,3659689⟩,
  ⟨3365952,3659633⟩,
  ⟨3365891,3659576⟩,
  ⟨3365829,3659520⟩,
  ⟨3365767,3659464⟩,
  ⟨3365706,3659407⟩,
  ⟨3365644,3659351⟩,
  ⟨3365582,3659294⟩,
  ⟨3365521,3659238⟩,
  ⟨3365459,3659181⟩,
  ⟨3365397,3659125⟩,
  ⟨3365336,3659068⟩,
  ⟨3365274,3659012⟩,
  ⟨3365212,3658956⟩,
  ⟨3365151,3658899⟩
]

theorem screenA118500Block09056_09088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09056 screenA118500Boundary09088 screenA118500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9056 screenA118500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09088_09120 : List CellEndpoint := [
  ⟨3365089,3658843⟩,
  ⟨3365027,3658786⟩,
  ⟨3364966,3658730⟩,
  ⟨3364904,3658674⟩,
  ⟨3364843,3658617⟩,
  ⟨3364781,3658561⟩,
  ⟨3364719,3658504⟩,
  ⟨3364658,3658448⟩,
  ⟨3364596,3658392⟩,
  ⟨3364535,3658335⟩,
  ⟨3364473,3658279⟩,
  ⟨3364411,3658223⟩,
  ⟨3364350,3658166⟩,
  ⟨3364288,3658110⟩,
  ⟨3364227,3658054⟩,
  ⟨3364165,3657997⟩,
  ⟨3364104,3657941⟩,
  ⟨3364042,3657885⟩,
  ⟨3363981,3657828⟩,
  ⟨3363919,3657772⟩,
  ⟨3363858,3657716⟩,
  ⟨3363796,3657659⟩,
  ⟨3363734,3657603⟩,
  ⟨3363673,3657547⟩,
  ⟨3363611,3657491⟩,
  ⟨3363550,3657434⟩,
  ⟨3363488,3657378⟩,
  ⟨3363427,3657322⟩,
  ⟨3363366,3657265⟩,
  ⟨3363304,3657209⟩,
  ⟨3363243,3657153⟩,
  ⟨3363181,3657097⟩
]

theorem screenA118500Block09088_09120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09088 screenA118500Boundary09120 screenA118500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9088 screenA118500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09120_09152 : List CellEndpoint := [
  ⟨3363120,3657040⟩,
  ⟨3363058,3656984⟩,
  ⟨3362997,3656928⟩,
  ⟨3362935,3656872⟩,
  ⟨3362874,3656816⟩,
  ⟨3362812,3656759⟩,
  ⟨3362751,3656703⟩,
  ⟨3362690,3656647⟩,
  ⟨3362628,3656591⟩,
  ⟨3362567,3656535⟩,
  ⟨3362505,3656478⟩,
  ⟨3362444,3656422⟩,
  ⟨3362383,3656366⟩,
  ⟨3362321,3656310⟩,
  ⟨3362260,3656254⟩,
  ⟨3362198,3656198⟩,
  ⟨3362137,3656141⟩,
  ⟨3362076,3656085⟩,
  ⟨3362014,3656029⟩,
  ⟨3361953,3655973⟩,
  ⟨3361892,3655917⟩,
  ⟨3361830,3655861⟩,
  ⟨3361769,3655805⟩,
  ⟨3361708,3655749⟩,
  ⟨3361646,3655692⟩,
  ⟨3361585,3655636⟩,
  ⟨3361524,3655580⟩,
  ⟨3361462,3655524⟩,
  ⟨3361401,3655468⟩,
  ⟨3361340,3655412⟩,
  ⟨3361279,3655356⟩,
  ⟨3361217,3655300⟩
]

theorem screenA118500Block09120_09152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09120 screenA118500Boundary09152 screenA118500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9120 screenA118500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09152_09184 : List CellEndpoint := [
  ⟨3361156,3655244⟩,
  ⟨3361095,3655188⟩,
  ⟨3361033,3655132⟩,
  ⟨3360972,3655076⟩,
  ⟨3360911,3655020⟩,
  ⟨3360850,3654964⟩,
  ⟨3360788,3654908⟩,
  ⟨3360727,3654851⟩,
  ⟨3360666,3654795⟩,
  ⟨3360605,3654739⟩,
  ⟨3360543,3654683⟩,
  ⟨3360482,3654627⟩,
  ⟨3360421,3654571⟩,
  ⟨3360360,3654515⟩,
  ⟨3360298,3654459⟩,
  ⟨3360237,3654403⟩,
  ⟨3360176,3654347⟩,
  ⟨3360115,3654292⟩,
  ⟨3360054,3654236⟩,
  ⟨3359992,3654180⟩,
  ⟨3359931,3654124⟩,
  ⟨3359870,3654068⟩,
  ⟨3359809,3654012⟩,
  ⟨3359748,3653956⟩,
  ⟨3359687,3653900⟩,
  ⟨3359625,3653844⟩,
  ⟨3359564,3653788⟩,
  ⟨3359503,3653732⟩,
  ⟨3359442,3653676⟩,
  ⟨3359381,3653620⟩,
  ⟨3359320,3653564⟩,
  ⟨3359259,3653508⟩
]

theorem screenA118500Block09152_09184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09152 screenA118500Boundary09184 screenA118500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9152 screenA118500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows09184_09216 : List CellEndpoint := [
  ⟨3359197,3653453⟩,
  ⟨3359136,3653397⟩,
  ⟨3359075,3653341⟩,
  ⟨3359014,3653285⟩,
  ⟨3358953,3653229⟩,
  ⟨3358892,3653173⟩,
  ⟨3358831,3653117⟩,
  ⟨3358770,3653061⟩,
  ⟨3358709,3653006⟩,
  ⟨3358648,3652950⟩,
  ⟨3358586,3652894⟩,
  ⟨3358525,3652838⟩,
  ⟨3358464,3652782⟩,
  ⟨3358403,3652726⟩,
  ⟨3358342,3652671⟩,
  ⟨3358281,3652615⟩,
  ⟨3358220,3652559⟩,
  ⟨3358159,3652503⟩,
  ⟨3358098,3652447⟩,
  ⟨3358037,3652392⟩,
  ⟨3357976,3652336⟩,
  ⟨3357915,3652280⟩,
  ⟨3357854,3652224⟩,
  ⟨3357793,3652168⟩,
  ⟨3357732,3652113⟩,
  ⟨3357671,3652057⟩,
  ⟨3357610,3652001⟩,
  ⟨3357549,3651945⟩,
  ⟨3357488,3651890⟩,
  ⟨3357427,3651834⟩,
  ⟨3357366,3651778⟩,
  ⟨3357305,3651723⟩
]

theorem screenA118500Block09184_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09184 screenA118500Boundary09216 screenA118500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 9184 screenA118500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08704_08768 : List CellEndpoint := screenA118500Rows08704_08736++screenA118500Rows08736_08768
theorem screenA118500Block08704_08768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08704 screenA118500Boundary08768 screenA118500Rows08704_08768 :=
  screenA118500Block08704_08736.append screenA118500Block08736_08768

def screenA118500Rows08768_08832 : List CellEndpoint := screenA118500Rows08768_08800++screenA118500Rows08800_08832
theorem screenA118500Block08768_08832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08768 screenA118500Boundary08832 screenA118500Rows08768_08832 :=
  screenA118500Block08768_08800.append screenA118500Block08800_08832

def screenA118500Rows08704_08832 : List CellEndpoint := screenA118500Rows08704_08768++screenA118500Rows08768_08832
theorem screenA118500Block08704_08832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08704 screenA118500Boundary08832 screenA118500Rows08704_08832 :=
  screenA118500Block08704_08768.append screenA118500Block08768_08832

def screenA118500Rows08832_08896 : List CellEndpoint := screenA118500Rows08832_08864++screenA118500Rows08864_08896
theorem screenA118500Block08832_08896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08832 screenA118500Boundary08896 screenA118500Rows08832_08896 :=
  screenA118500Block08832_08864.append screenA118500Block08864_08896

def screenA118500Rows08896_08960 : List CellEndpoint := screenA118500Rows08896_08928++screenA118500Rows08928_08960
theorem screenA118500Block08896_08960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08896 screenA118500Boundary08960 screenA118500Rows08896_08960 :=
  screenA118500Block08896_08928.append screenA118500Block08928_08960

def screenA118500Rows08832_08960 : List CellEndpoint := screenA118500Rows08832_08896++screenA118500Rows08896_08960
theorem screenA118500Block08832_08960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08832 screenA118500Boundary08960 screenA118500Rows08832_08960 :=
  screenA118500Block08832_08896.append screenA118500Block08896_08960

def screenA118500Rows08704_08960 : List CellEndpoint := screenA118500Rows08704_08832++screenA118500Rows08832_08960
theorem screenA118500Block08704_08960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08704 screenA118500Boundary08960 screenA118500Rows08704_08960 :=
  screenA118500Block08704_08832.append screenA118500Block08832_08960

def screenA118500Rows08960_09024 : List CellEndpoint := screenA118500Rows08960_08992++screenA118500Rows08992_09024
theorem screenA118500Block08960_09024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08960 screenA118500Boundary09024 screenA118500Rows08960_09024 :=
  screenA118500Block08960_08992.append screenA118500Block08992_09024

def screenA118500Rows09024_09088 : List CellEndpoint := screenA118500Rows09024_09056++screenA118500Rows09056_09088
theorem screenA118500Block09024_09088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09024 screenA118500Boundary09088 screenA118500Rows09024_09088 :=
  screenA118500Block09024_09056.append screenA118500Block09056_09088

def screenA118500Rows08960_09088 : List CellEndpoint := screenA118500Rows08960_09024++screenA118500Rows09024_09088
theorem screenA118500Block08960_09088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08960 screenA118500Boundary09088 screenA118500Rows08960_09088 :=
  screenA118500Block08960_09024.append screenA118500Block09024_09088

def screenA118500Rows09088_09152 : List CellEndpoint := screenA118500Rows09088_09120++screenA118500Rows09120_09152
theorem screenA118500Block09088_09152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09088 screenA118500Boundary09152 screenA118500Rows09088_09152 :=
  screenA118500Block09088_09120.append screenA118500Block09120_09152

def screenA118500Rows09152_09216 : List CellEndpoint := screenA118500Rows09152_09184++screenA118500Rows09184_09216
theorem screenA118500Block09152_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09152 screenA118500Boundary09216 screenA118500Rows09152_09216 :=
  screenA118500Block09152_09184.append screenA118500Block09184_09216

def screenA118500Rows09088_09216 : List CellEndpoint := screenA118500Rows09088_09152++screenA118500Rows09152_09216
theorem screenA118500Block09088_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09088 screenA118500Boundary09216 screenA118500Rows09088_09216 :=
  screenA118500Block09088_09152.append screenA118500Block09152_09216

def screenA118500Rows08960_09216 : List CellEndpoint := screenA118500Rows08960_09088++screenA118500Rows09088_09216
theorem screenA118500Block08960_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08960 screenA118500Boundary09216 screenA118500Rows08960_09216 :=
  screenA118500Block08960_09088.append screenA118500Block09088_09216

def screenA118500Rows08704_09216 : List CellEndpoint := screenA118500Rows08704_08960++screenA118500Rows08960_09216
theorem screenA118500Block08704_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08704 screenA118500Boundary09216 screenA118500Rows08704_09216 :=
  screenA118500Block08704_08960.append screenA118500Block08960_09216

end V8.RealModel.ScreenGrid
