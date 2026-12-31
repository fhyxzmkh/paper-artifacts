import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows07680_07712 : List CellEndpoint := [
  ⟨3448442,3735532⟩,
  ⟨3448371,3735466⟩,
  ⟨3448300,3735401⟩,
  ⟨3448229,3735335⟩,
  ⟨3448158,3735270⟩,
  ⟨3448087,3735204⟩,
  ⟨3448016,3735139⟩,
  ⟨3447946,3735073⟩,
  ⟨3447875,3735008⟩,
  ⟨3447804,3734942⟩,
  ⟨3447733,3734877⟩,
  ⟨3447662,3734811⟩,
  ⟨3447592,3734746⟩,
  ⟨3447521,3734680⟩,
  ⟨3447450,3734615⟩,
  ⟨3447379,3734550⟩,
  ⟨3447308,3734484⟩,
  ⟨3447238,3734419⟩,
  ⟨3447167,3734353⟩,
  ⟨3447096,3734288⟩,
  ⟨3447025,3734223⟩,
  ⟨3446955,3734157⟩,
  ⟨3446884,3734092⟩,
  ⟨3446813,3734026⟩,
  ⟨3446743,3733961⟩,
  ⟨3446672,3733896⟩,
  ⟨3446601,3733830⟩,
  ⟨3446530,3733765⟩,
  ⟨3446460,3733700⟩,
  ⟨3446389,3733634⟩,
  ⟨3446318,3733569⟩,
  ⟨3446248,3733504⟩
]

theorem screenA114500Block07680_07712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07680 screenA114500Boundary07712 screenA114500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7680 screenA114500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07712_07744 : List CellEndpoint := [
  ⟨3446177,3733439⟩,
  ⟨3446107,3733373⟩,
  ⟨3446036,3733308⟩,
  ⟨3445965,3733243⟩,
  ⟨3445895,3733177⟩,
  ⟨3445824,3733112⟩,
  ⟨3445753,3733047⟩,
  ⟨3445683,3732982⟩,
  ⟨3445612,3732916⟩,
  ⟨3445542,3732851⟩,
  ⟨3445471,3732786⟩,
  ⟨3445401,3732721⟩,
  ⟨3445330,3732656⟩,
  ⟨3445259,3732590⟩,
  ⟨3445189,3732525⟩,
  ⟨3445118,3732460⟩,
  ⟨3445048,3732395⟩,
  ⟨3444977,3732330⟩,
  ⟨3444907,3732265⟩,
  ⟨3444836,3732199⟩,
  ⟨3444766,3732134⟩,
  ⟨3444695,3732069⟩,
  ⟨3444625,3732004⟩,
  ⟨3444554,3731939⟩,
  ⟨3444484,3731874⟩,
  ⟨3444413,3731809⟩,
  ⟨3444343,3731744⟩,
  ⟨3444272,3731678⟩,
  ⟨3444202,3731613⟩,
  ⟨3444132,3731548⟩,
  ⟨3444061,3731483⟩,
  ⟨3443991,3731418⟩
]

theorem screenA114500Block07712_07744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07712 screenA114500Boundary07744 screenA114500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7712 screenA114500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07744_07776 : List CellEndpoint := [
  ⟨3443920,3731353⟩,
  ⟨3443850,3731288⟩,
  ⟨3443779,3731223⟩,
  ⟨3443709,3731158⟩,
  ⟨3443639,3731093⟩,
  ⟨3443568,3731028⟩,
  ⟨3443498,3730963⟩,
  ⟨3443428,3730898⟩,
  ⟨3443357,3730833⟩,
  ⟨3443287,3730768⟩,
  ⟨3443217,3730703⟩,
  ⟨3443146,3730638⟩,
  ⟨3443076,3730573⟩,
  ⟨3443006,3730508⟩,
  ⟨3442935,3730443⟩,
  ⟨3442865,3730378⟩,
  ⟨3442795,3730313⟩,
  ⟨3442724,3730248⟩,
  ⟨3442654,3730183⟩,
  ⟨3442584,3730118⟩,
  ⟨3442514,3730054⟩,
  ⟨3442443,3729989⟩,
  ⟨3442373,3729924⟩,
  ⟨3442303,3729859⟩,
  ⟨3442233,3729794⟩,
  ⟨3442162,3729729⟩,
  ⟨3442092,3729664⟩,
  ⟨3442022,3729599⟩,
  ⟨3441952,3729535⟩,
  ⟨3441882,3729470⟩,
  ⟨3441811,3729405⟩,
  ⟨3441741,3729340⟩
]

theorem screenA114500Block07744_07776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07744 screenA114500Boundary07776 screenA114500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7744 screenA114500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07776_07808 : List CellEndpoint := [
  ⟨3441671,3729275⟩,
  ⟨3441601,3729210⟩,
  ⟨3441531,3729146⟩,
  ⟨3441461,3729081⟩,
  ⟨3441390,3729016⟩,
  ⟨3441320,3728951⟩,
  ⟨3441250,3728886⟩,
  ⟨3441180,3728822⟩,
  ⟨3441110,3728757⟩,
  ⟨3441040,3728692⟩,
  ⟨3440970,3728627⟩,
  ⟨3440900,3728563⟩,
  ⟨3440830,3728498⟩,
  ⟨3440760,3728433⟩,
  ⟨3440689,3728369⟩,
  ⟨3440619,3728304⟩,
  ⟨3440549,3728239⟩,
  ⟨3440479,3728174⟩,
  ⟨3440409,3728110⟩,
  ⟨3440339,3728045⟩,
  ⟨3440269,3727980⟩,
  ⟨3440199,3727916⟩,
  ⟨3440129,3727851⟩,
  ⟨3440059,3727786⟩,
  ⟨3439989,3727722⟩,
  ⟨3439919,3727657⟩,
  ⟨3439849,3727593⟩,
  ⟨3439779,3727528⟩,
  ⟨3439709,3727463⟩,
  ⟨3439639,3727399⟩,
  ⟨3439569,3727334⟩,
  ⟨3439500,3727269⟩
]

theorem screenA114500Block07776_07808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07776 screenA114500Boundary07808 screenA114500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7776 screenA114500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07808_07840 : List CellEndpoint := [
  ⟨3439430,3727205⟩,
  ⟨3439360,3727140⟩,
  ⟨3439290,3727076⟩,
  ⟨3439220,3727011⟩,
  ⟨3439150,3726947⟩,
  ⟨3439080,3726882⟩,
  ⟨3439010,3726818⟩,
  ⟨3438940,3726753⟩,
  ⟨3438870,3726688⟩,
  ⟨3438801,3726624⟩,
  ⟨3438731,3726559⟩,
  ⟨3438661,3726495⟩,
  ⟨3438591,3726430⟩,
  ⟨3438521,3726366⟩,
  ⟨3438451,3726301⟩,
  ⟨3438382,3726237⟩,
  ⟨3438312,3726173⟩,
  ⟨3438242,3726108⟩,
  ⟨3438172,3726044⟩,
  ⟨3438102,3725979⟩,
  ⟨3438033,3725915⟩,
  ⟨3437963,3725850⟩,
  ⟨3437893,3725786⟩,
  ⟨3437823,3725721⟩,
  ⟨3437753,3725657⟩,
  ⟨3437684,3725593⟩,
  ⟨3437614,3725528⟩,
  ⟨3437544,3725464⟩,
  ⟨3437474,3725399⟩,
  ⟨3437405,3725335⟩,
  ⟨3437335,3725271⟩,
  ⟨3437265,3725206⟩
]

theorem screenA114500Block07808_07840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07808 screenA114500Boundary07840 screenA114500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7808 screenA114500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07840_07872 : List CellEndpoint := [
  ⟨3437196,3725142⟩,
  ⟨3437126,3725078⟩,
  ⟨3437056,3725013⟩,
  ⟨3436986,3724949⟩,
  ⟨3436917,3724885⟩,
  ⟨3436847,3724820⟩,
  ⟨3436777,3724756⟩,
  ⟨3436708,3724692⟩,
  ⟨3436638,3724627⟩,
  ⟨3436568,3724563⟩,
  ⟨3436499,3724499⟩,
  ⟨3436429,3724435⟩,
  ⟨3436360,3724370⟩,
  ⟨3436290,3724306⟩,
  ⟨3436220,3724242⟩,
  ⟨3436151,3724178⟩,
  ⟨3436081,3724113⟩,
  ⟨3436012,3724049⟩,
  ⟨3435942,3723985⟩,
  ⟨3435873,3723921⟩,
  ⟨3435803,3723856⟩,
  ⟨3435733,3723792⟩,
  ⟨3435664,3723728⟩,
  ⟨3435594,3723664⟩,
  ⟨3435525,3723600⟩,
  ⟨3435455,3723535⟩,
  ⟨3435386,3723471⟩,
  ⟨3435316,3723407⟩,
  ⟨3435247,3723343⟩,
  ⟨3435177,3723279⟩,
  ⟨3435108,3723215⟩,
  ⟨3435038,3723151⟩
]

theorem screenA114500Block07840_07872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07840 screenA114500Boundary07872 screenA114500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7840 screenA114500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07872_07904 : List CellEndpoint := [
  ⟨3434969,3723086⟩,
  ⟨3434899,3723022⟩,
  ⟨3434830,3722958⟩,
  ⟨3434760,3722894⟩,
  ⟨3434691,3722830⟩,
  ⟨3434622,3722766⟩,
  ⟨3434552,3722702⟩,
  ⟨3434483,3722638⟩,
  ⟨3434413,3722574⟩,
  ⟨3434344,3722510⟩,
  ⟨3434275,3722446⟩,
  ⟨3434205,3722382⟩,
  ⟨3434136,3722318⟩,
  ⟨3434066,3722254⟩,
  ⟨3433997,3722189⟩,
  ⟨3433928,3722125⟩,
  ⟨3433858,3722061⟩,
  ⟨3433789,3721997⟩,
  ⟨3433720,3721933⟩,
  ⟨3433650,3721869⟩,
  ⟨3433581,3721805⟩,
  ⟨3433512,3721742⟩,
  ⟨3433442,3721678⟩,
  ⟨3433373,3721614⟩,
  ⟨3433304,3721550⟩,
  ⟨3433235,3721486⟩,
  ⟨3433165,3721422⟩,
  ⟨3433096,3721358⟩,
  ⟨3433027,3721294⟩,
  ⟨3432958,3721230⟩,
  ⟨3432888,3721166⟩,
  ⟨3432819,3721102⟩
]

theorem screenA114500Block07872_07904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07872 screenA114500Boundary07904 screenA114500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7872 screenA114500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07904_07936 : List CellEndpoint := [
  ⟨3432750,3721038⟩,
  ⟨3432681,3720974⟩,
  ⟨3432611,3720911⟩,
  ⟨3432542,3720847⟩,
  ⟨3432473,3720783⟩,
  ⟨3432404,3720719⟩,
  ⟨3432335,3720655⟩,
  ⟨3432265,3720591⟩,
  ⟨3432196,3720527⟩,
  ⟨3432127,3720464⟩,
  ⟨3432058,3720400⟩,
  ⟨3431989,3720336⟩,
  ⟨3431920,3720272⟩,
  ⟨3431851,3720208⟩,
  ⟨3431781,3720144⟩,
  ⟨3431712,3720081⟩,
  ⟨3431643,3720017⟩,
  ⟨3431574,3719953⟩,
  ⟨3431505,3719889⟩,
  ⟨3431436,3719826⟩,
  ⟨3431367,3719762⟩,
  ⟨3431298,3719698⟩,
  ⟨3431229,3719634⟩,
  ⟨3431160,3719571⟩,
  ⟨3431090,3719507⟩,
  ⟨3431021,3719443⟩,
  ⟨3430952,3719379⟩,
  ⟨3430883,3719316⟩,
  ⟨3430814,3719252⟩,
  ⟨3430745,3719188⟩,
  ⟨3430676,3719125⟩,
  ⟨3430607,3719061⟩
]

theorem screenA114500Block07904_07936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07904 screenA114500Boundary07936 screenA114500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7904 screenA114500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07936_07968 : List CellEndpoint := [
  ⟨3430538,3718997⟩,
  ⟨3430469,3718934⟩,
  ⟨3430400,3718870⟩,
  ⟨3430331,3718806⟩,
  ⟨3430262,3718743⟩,
  ⟨3430193,3718679⟩,
  ⟨3430124,3718616⟩,
  ⟨3430055,3718552⟩,
  ⟨3429986,3718488⟩,
  ⟨3429917,3718425⟩,
  ⟨3429848,3718361⟩,
  ⟨3429780,3718297⟩,
  ⟨3429711,3718234⟩,
  ⟨3429642,3718170⟩,
  ⟨3429573,3718107⟩,
  ⟨3429504,3718043⟩,
  ⟨3429435,3717980⟩,
  ⟨3429366,3717916⟩,
  ⟨3429297,3717853⟩,
  ⟨3429228,3717789⟩,
  ⟨3429159,3717725⟩,
  ⟨3429091,3717662⟩,
  ⟨3429022,3717598⟩,
  ⟨3428953,3717535⟩,
  ⟨3428884,3717471⟩,
  ⟨3428815,3717408⟩,
  ⟨3428746,3717344⟩,
  ⟨3428678,3717281⟩,
  ⟨3428609,3717218⟩,
  ⟨3428540,3717154⟩,
  ⟨3428471,3717091⟩,
  ⟨3428402,3717027⟩
]

theorem screenA114500Block07936_07968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07936 screenA114500Boundary07968 screenA114500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7936 screenA114500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07968_08000 : List CellEndpoint := [
  ⟨3428334,3716964⟩,
  ⟨3428265,3716900⟩,
  ⟨3428196,3716837⟩,
  ⟨3428127,3716773⟩,
  ⟨3428058,3716710⟩,
  ⟨3427990,3716647⟩,
  ⟨3427921,3716583⟩,
  ⟨3427852,3716520⟩,
  ⟨3427784,3716456⟩,
  ⟨3427715,3716393⟩,
  ⟨3427646,3716330⟩,
  ⟨3427577,3716266⟩,
  ⟨3427509,3716203⟩,
  ⟨3427440,3716140⟩,
  ⟨3427371,3716076⟩,
  ⟨3427303,3716013⟩,
  ⟨3427234,3715950⟩,
  ⟨3427165,3715886⟩,
  ⟨3427097,3715823⟩,
  ⟨3427028,3715760⟩,
  ⟨3426959,3715696⟩,
  ⟨3426891,3715633⟩,
  ⟨3426822,3715570⟩,
  ⟨3426754,3715506⟩,
  ⟨3426685,3715443⟩,
  ⟨3426616,3715380⟩,
  ⟨3426548,3715317⟩,
  ⟨3426479,3715253⟩,
  ⟨3426411,3715190⟩,
  ⟨3426342,3715127⟩,
  ⟨3426273,3715064⟩,
  ⟨3426205,3715000⟩
]

theorem screenA114500Block07968_08000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07968 screenA114500Boundary08000 screenA114500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7968 screenA114500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08000_08032 : List CellEndpoint := [
  ⟨3426136,3714937⟩,
  ⟨3426068,3714874⟩,
  ⟨3425999,3714811⟩,
  ⟨3425931,3714748⟩,
  ⟨3425862,3714684⟩,
  ⟨3425794,3714621⟩,
  ⟨3425725,3714558⟩,
  ⟨3425657,3714495⟩,
  ⟨3425588,3714432⟩,
  ⟨3425520,3714368⟩,
  ⟨3425451,3714305⟩,
  ⟨3425383,3714242⟩,
  ⟨3425314,3714179⟩,
  ⟨3425246,3714116⟩,
  ⟨3425177,3714053⟩,
  ⟨3425109,3713990⟩,
  ⟨3425040,3713927⟩,
  ⟨3424972,3713863⟩,
  ⟨3424904,3713800⟩,
  ⟨3424835,3713737⟩,
  ⟨3424767,3713674⟩,
  ⟨3424698,3713611⟩,
  ⟨3424630,3713548⟩,
  ⟨3424562,3713485⟩,
  ⟨3424493,3713422⟩,
  ⟨3424425,3713359⟩,
  ⟨3424356,3713296⟩,
  ⟨3424288,3713233⟩,
  ⟨3424220,3713170⟩,
  ⟨3424151,3713107⟩,
  ⟨3424083,3713044⟩,
  ⟨3424015,3712981⟩
]

theorem screenA114500Block08000_08032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08000 screenA114500Boundary08032 screenA114500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8000 screenA114500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08032_08064 : List CellEndpoint := [
  ⟨3423946,3712918⟩,
  ⟨3423878,3712855⟩,
  ⟨3423810,3712792⟩,
  ⟨3423741,3712729⟩,
  ⟨3423673,3712666⟩,
  ⟨3423605,3712603⟩,
  ⟨3423537,3712540⟩,
  ⟨3423468,3712477⟩,
  ⟨3423400,3712414⟩,
  ⟨3423332,3712351⟩,
  ⟨3423263,3712288⟩,
  ⟨3423195,3712225⟩,
  ⟨3423127,3712162⟩,
  ⟨3423059,3712099⟩,
  ⟨3422990,3712036⟩,
  ⟨3422922,3711974⟩,
  ⟨3422854,3711911⟩,
  ⟨3422786,3711848⟩,
  ⟨3422718,3711785⟩,
  ⟨3422649,3711722⟩,
  ⟨3422581,3711659⟩,
  ⟨3422513,3711596⟩,
  ⟨3422445,3711534⟩,
  ⟨3422377,3711471⟩,
  ⟨3422309,3711408⟩,
  ⟨3422240,3711345⟩,
  ⟨3422172,3711282⟩,
  ⟨3422104,3711219⟩,
  ⟨3422036,3711157⟩,
  ⟨3421968,3711094⟩,
  ⟨3421900,3711031⟩,
  ⟨3421832,3710968⟩
]

theorem screenA114500Block08032_08064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08032 screenA114500Boundary08064 screenA114500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8032 screenA114500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08064_08096 : List CellEndpoint := [
  ⟨3421763,3710905⟩,
  ⟨3421695,3710843⟩,
  ⟨3421627,3710780⟩,
  ⟨3421559,3710717⟩,
  ⟨3421491,3710654⟩,
  ⟨3421423,3710592⟩,
  ⟨3421355,3710529⟩,
  ⟨3421287,3710466⟩,
  ⟨3421219,3710403⟩,
  ⟨3421151,3710341⟩,
  ⟨3421083,3710278⟩,
  ⟨3421015,3710215⟩,
  ⟨3420947,3710153⟩,
  ⟨3420879,3710090⟩,
  ⟨3420811,3710027⟩,
  ⟨3420743,3709965⟩,
  ⟨3420675,3709902⟩,
  ⟨3420607,3709839⟩,
  ⟨3420539,3709777⟩,
  ⟨3420471,3709714⟩,
  ⟨3420403,3709651⟩,
  ⟨3420335,3709589⟩,
  ⟨3420267,3709526⟩,
  ⟨3420199,3709463⟩,
  ⟨3420131,3709401⟩,
  ⟨3420063,3709338⟩,
  ⟨3419995,3709276⟩,
  ⟨3419927,3709213⟩,
  ⟨3419859,3709150⟩,
  ⟨3419791,3709088⟩,
  ⟨3419723,3709025⟩,
  ⟨3419655,3708963⟩
]

theorem screenA114500Block08064_08096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08064 screenA114500Boundary08096 screenA114500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8064 screenA114500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08096_08128 : List CellEndpoint := [
  ⟨3419588,3708900⟩,
  ⟨3419520,3708838⟩,
  ⟨3419452,3708775⟩,
  ⟨3419384,3708712⟩,
  ⟨3419316,3708650⟩,
  ⟨3419248,3708587⟩,
  ⟨3419180,3708525⟩,
  ⟨3419113,3708462⟩,
  ⟨3419045,3708400⟩,
  ⟨3418977,3708337⟩,
  ⟨3418909,3708275⟩,
  ⟨3418841,3708212⟩,
  ⟨3418773,3708150⟩,
  ⟨3418706,3708087⟩,
  ⟨3418638,3708025⟩,
  ⟨3418570,3707962⟩,
  ⟨3418502,3707900⟩,
  ⟨3418434,3707838⟩,
  ⟨3418367,3707775⟩,
  ⟨3418299,3707713⟩,
  ⟨3418231,3707650⟩,
  ⟨3418163,3707588⟩,
  ⟨3418096,3707525⟩,
  ⟨3418028,3707463⟩,
  ⟨3417960,3707401⟩,
  ⟨3417893,3707338⟩,
  ⟨3417825,3707276⟩,
  ⟨3417757,3707213⟩,
  ⟨3417689,3707151⟩,
  ⟨3417622,3707089⟩,
  ⟨3417554,3707026⟩,
  ⟨3417486,3706964⟩
]

theorem screenA114500Block08096_08128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08096 screenA114500Boundary08128 screenA114500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8096 screenA114500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08128_08160 : List CellEndpoint := [
  ⟨3417419,3706902⟩,
  ⟨3417351,3706839⟩,
  ⟨3417283,3706777⟩,
  ⟨3417216,3706715⟩,
  ⟨3417148,3706652⟩,
  ⟨3417080,3706590⟩,
  ⟨3417013,3706528⟩,
  ⟨3416945,3706465⟩,
  ⟨3416878,3706403⟩,
  ⟨3416810,3706341⟩,
  ⟨3416742,3706279⟩,
  ⟨3416675,3706216⟩,
  ⟨3416607,3706154⟩,
  ⟨3416540,3706092⟩,
  ⟨3416472,3706030⟩,
  ⟨3416404,3705967⟩,
  ⟨3416337,3705905⟩,
  ⟨3416269,3705843⟩,
  ⟨3416202,3705781⟩,
  ⟨3416134,3705718⟩,
  ⟨3416067,3705656⟩,
  ⟨3415999,3705594⟩,
  ⟨3415932,3705532⟩,
  ⟨3415864,3705470⟩,
  ⟨3415797,3705407⟩,
  ⟨3415729,3705345⟩,
  ⟨3415662,3705283⟩,
  ⟨3415594,3705221⟩,
  ⟨3415527,3705159⟩,
  ⟨3415459,3705097⟩,
  ⟨3415392,3705034⟩,
  ⟨3415324,3704972⟩
]

theorem screenA114500Block08128_08160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08128 screenA114500Boundary08160 screenA114500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8128 screenA114500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08160_08192 : List CellEndpoint := [
  ⟨3415257,3704910⟩,
  ⟨3415189,3704848⟩,
  ⟨3415122,3704786⟩,
  ⟨3415054,3704724⟩,
  ⟨3414987,3704662⟩,
  ⟨3414920,3704600⟩,
  ⟨3414852,3704538⟩,
  ⟨3414785,3704475⟩,
  ⟨3414717,3704413⟩,
  ⟨3414650,3704351⟩,
  ⟨3414583,3704289⟩,
  ⟨3414515,3704227⟩,
  ⟨3414448,3704165⟩,
  ⟨3414381,3704103⟩,
  ⟨3414313,3704041⟩,
  ⟨3414246,3703979⟩,
  ⟨3414178,3703917⟩,
  ⟨3414111,3703855⟩,
  ⟨3414044,3703793⟩,
  ⟨3413976,3703731⟩,
  ⟨3413909,3703669⟩,
  ⟨3413842,3703607⟩,
  ⟨3413775,3703545⟩,
  ⟨3413707,3703483⟩,
  ⟨3413640,3703421⟩,
  ⟨3413573,3703359⟩,
  ⟨3413505,3703297⟩,
  ⟨3413438,3703235⟩,
  ⟨3413371,3703173⟩,
  ⟨3413304,3703111⟩,
  ⟨3413236,3703049⟩,
  ⟨3413169,3702987⟩
]

theorem screenA114500Block08160_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08160 screenA114500Boundary08192 screenA114500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8160 screenA114500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07680_07744 : List CellEndpoint := screenA114500Rows07680_07712++screenA114500Rows07712_07744
theorem screenA114500Block07680_07744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07680 screenA114500Boundary07744 screenA114500Rows07680_07744 :=
  screenA114500Block07680_07712.append screenA114500Block07712_07744

def screenA114500Rows07744_07808 : List CellEndpoint := screenA114500Rows07744_07776++screenA114500Rows07776_07808
theorem screenA114500Block07744_07808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07744 screenA114500Boundary07808 screenA114500Rows07744_07808 :=
  screenA114500Block07744_07776.append screenA114500Block07776_07808

def screenA114500Rows07680_07808 : List CellEndpoint := screenA114500Rows07680_07744++screenA114500Rows07744_07808
theorem screenA114500Block07680_07808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07680 screenA114500Boundary07808 screenA114500Rows07680_07808 :=
  screenA114500Block07680_07744.append screenA114500Block07744_07808

def screenA114500Rows07808_07872 : List CellEndpoint := screenA114500Rows07808_07840++screenA114500Rows07840_07872
theorem screenA114500Block07808_07872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07808 screenA114500Boundary07872 screenA114500Rows07808_07872 :=
  screenA114500Block07808_07840.append screenA114500Block07840_07872

def screenA114500Rows07872_07936 : List CellEndpoint := screenA114500Rows07872_07904++screenA114500Rows07904_07936
theorem screenA114500Block07872_07936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07872 screenA114500Boundary07936 screenA114500Rows07872_07936 :=
  screenA114500Block07872_07904.append screenA114500Block07904_07936

def screenA114500Rows07808_07936 : List CellEndpoint := screenA114500Rows07808_07872++screenA114500Rows07872_07936
theorem screenA114500Block07808_07936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07808 screenA114500Boundary07936 screenA114500Rows07808_07936 :=
  screenA114500Block07808_07872.append screenA114500Block07872_07936

def screenA114500Rows07680_07936 : List CellEndpoint := screenA114500Rows07680_07808++screenA114500Rows07808_07936
theorem screenA114500Block07680_07936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07680 screenA114500Boundary07936 screenA114500Rows07680_07936 :=
  screenA114500Block07680_07808.append screenA114500Block07808_07936

def screenA114500Rows07936_08000 : List CellEndpoint := screenA114500Rows07936_07968++screenA114500Rows07968_08000
theorem screenA114500Block07936_08000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07936 screenA114500Boundary08000 screenA114500Rows07936_08000 :=
  screenA114500Block07936_07968.append screenA114500Block07968_08000

def screenA114500Rows08000_08064 : List CellEndpoint := screenA114500Rows08000_08032++screenA114500Rows08032_08064
theorem screenA114500Block08000_08064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08000 screenA114500Boundary08064 screenA114500Rows08000_08064 :=
  screenA114500Block08000_08032.append screenA114500Block08032_08064

def screenA114500Rows07936_08064 : List CellEndpoint := screenA114500Rows07936_08000++screenA114500Rows08000_08064
theorem screenA114500Block07936_08064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07936 screenA114500Boundary08064 screenA114500Rows07936_08064 :=
  screenA114500Block07936_08000.append screenA114500Block08000_08064

def screenA114500Rows08064_08128 : List CellEndpoint := screenA114500Rows08064_08096++screenA114500Rows08096_08128
theorem screenA114500Block08064_08128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08064 screenA114500Boundary08128 screenA114500Rows08064_08128 :=
  screenA114500Block08064_08096.append screenA114500Block08096_08128

def screenA114500Rows08128_08192 : List CellEndpoint := screenA114500Rows08128_08160++screenA114500Rows08160_08192
theorem screenA114500Block08128_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08128 screenA114500Boundary08192 screenA114500Rows08128_08192 :=
  screenA114500Block08128_08160.append screenA114500Block08160_08192

def screenA114500Rows08064_08192 : List CellEndpoint := screenA114500Rows08064_08128++screenA114500Rows08128_08192
theorem screenA114500Block08064_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08064 screenA114500Boundary08192 screenA114500Rows08064_08192 :=
  screenA114500Block08064_08128.append screenA114500Block08128_08192

def screenA114500Rows07936_08192 : List CellEndpoint := screenA114500Rows07936_08064++screenA114500Rows08064_08192
theorem screenA114500Block07936_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07936 screenA114500Boundary08192 screenA114500Rows07936_08192 :=
  screenA114500Block07936_08064.append screenA114500Block08064_08192

def screenA114500Rows07680_08192 : List CellEndpoint := screenA114500Rows07680_07936++screenA114500Rows07936_08192
theorem screenA114500Block07680_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07680 screenA114500Boundary08192 screenA114500Rows07680_08192 :=
  screenA114500Block07680_07936.append screenA114500Block07936_08192

end V8.RealModel.ScreenGrid
