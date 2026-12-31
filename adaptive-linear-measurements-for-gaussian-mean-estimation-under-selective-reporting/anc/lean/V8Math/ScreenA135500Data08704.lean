import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows08704_08736 : List CellEndpoint := [
  ⟨3429297,3718385⟩,
  ⟨3429234,3718327⟩,
  ⟨3429171,3718269⟩,
  ⟨3429108,3718211⟩,
  ⟨3429045,3718153⟩,
  ⟨3428981,3718094⟩,
  ⟨3428918,3718036⟩,
  ⟨3428855,3717978⟩,
  ⟨3428792,3717920⟩,
  ⟨3428729,3717862⟩,
  ⟨3428666,3717804⟩,
  ⟨3428602,3717746⟩,
  ⟨3428539,3717688⟩,
  ⟨3428476,3717630⟩,
  ⟨3428413,3717572⟩,
  ⟨3428350,3717515⟩,
  ⟨3428287,3717457⟩,
  ⟨3428224,3717399⟩,
  ⟨3428161,3717341⟩,
  ⟨3428098,3717283⟩,
  ⟨3428034,3717225⟩,
  ⟨3427971,3717167⟩,
  ⟨3427908,3717109⟩,
  ⟨3427845,3717051⟩,
  ⟨3427782,3716993⟩,
  ⟨3427719,3716935⟩,
  ⟨3427656,3716877⟩,
  ⟨3427593,3716819⟩,
  ⟨3427530,3716761⟩,
  ⟨3427467,3716704⟩,
  ⟨3427404,3716646⟩,
  ⟨3427341,3716588⟩
]

theorem screenA135500Block08704_08736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08704 screenA135500Boundary08736 screenA135500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8704 screenA135500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08736_08768 : List CellEndpoint := [
  ⟨3427278,3716530⟩,
  ⟨3427215,3716472⟩,
  ⟨3427152,3716414⟩,
  ⟨3427089,3716356⟩,
  ⟨3427026,3716298⟩,
  ⟨3426963,3716241⟩,
  ⟨3426900,3716183⟩,
  ⟨3426837,3716125⟩,
  ⟨3426774,3716067⟩,
  ⟨3426711,3716009⟩,
  ⟨3426648,3715951⟩,
  ⟨3426585,3715894⟩,
  ⟨3426522,3715836⟩,
  ⟨3426459,3715778⟩,
  ⟨3426396,3715720⟩,
  ⟨3426333,3715663⟩,
  ⟨3426270,3715605⟩,
  ⟨3426207,3715547⟩,
  ⟨3426145,3715489⟩,
  ⟨3426082,3715431⟩,
  ⟨3426019,3715374⟩,
  ⟨3425956,3715316⟩,
  ⟨3425893,3715258⟩,
  ⟨3425830,3715200⟩,
  ⟨3425767,3715143⟩,
  ⟨3425704,3715085⟩,
  ⟨3425641,3715027⟩,
  ⟨3425579,3714970⟩,
  ⟨3425516,3714912⟩,
  ⟨3425453,3714854⟩,
  ⟨3425390,3714796⟩,
  ⟨3425327,3714739⟩
]

theorem screenA135500Block08736_08768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08736 screenA135500Boundary08768 screenA135500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8736 screenA135500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08768_08800 : List CellEndpoint := [
  ⟨3425264,3714681⟩,
  ⟨3425202,3714623⟩,
  ⟨3425139,3714566⟩,
  ⟨3425076,3714508⟩,
  ⟨3425013,3714450⟩,
  ⟨3424950,3714393⟩,
  ⟨3424888,3714335⟩,
  ⟨3424825,3714277⟩,
  ⟨3424762,3714220⟩,
  ⟨3424699,3714162⟩,
  ⟨3424636,3714105⟩,
  ⟨3424574,3714047⟩,
  ⟨3424511,3713989⟩,
  ⟨3424448,3713932⟩,
  ⟨3424385,3713874⟩,
  ⟨3424323,3713816⟩,
  ⟨3424260,3713759⟩,
  ⟨3424197,3713701⟩,
  ⟨3424134,3713644⟩,
  ⟨3424072,3713586⟩,
  ⟨3424009,3713529⟩,
  ⟨3423946,3713471⟩,
  ⟨3423884,3713413⟩,
  ⟨3423821,3713356⟩,
  ⟨3423758,3713298⟩,
  ⟨3423696,3713241⟩,
  ⟨3423633,3713183⟩,
  ⟨3423570,3713126⟩,
  ⟨3423507,3713068⟩,
  ⟨3423445,3713011⟩,
  ⟨3423382,3712953⟩,
  ⟨3423320,3712896⟩
]

theorem screenA135500Block08768_08800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08768 screenA135500Boundary08800 screenA135500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8768 screenA135500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08800_08832 : List CellEndpoint := [
  ⟨3423257,3712838⟩,
  ⟨3423194,3712781⟩,
  ⟨3423132,3712723⟩,
  ⟨3423069,3712666⟩,
  ⟨3423006,3712608⟩,
  ⟨3422944,3712551⟩,
  ⟨3422881,3712493⟩,
  ⟨3422818,3712436⟩,
  ⟨3422756,3712378⟩,
  ⟨3422693,3712321⟩,
  ⟨3422631,3712263⟩,
  ⟨3422568,3712206⟩,
  ⟨3422505,3712149⟩,
  ⟨3422443,3712091⟩,
  ⟨3422380,3712034⟩,
  ⟨3422318,3711976⟩,
  ⟨3422255,3711919⟩,
  ⟨3422193,3711861⟩,
  ⟨3422130,3711804⟩,
  ⟨3422068,3711747⟩,
  ⟨3422005,3711689⟩,
  ⟨3421942,3711632⟩,
  ⟨3421880,3711575⟩,
  ⟨3421817,3711517⟩,
  ⟨3421755,3711460⟩,
  ⟨3421692,3711402⟩,
  ⟨3421630,3711345⟩,
  ⟨3421567,3711288⟩,
  ⟨3421505,3711230⟩,
  ⟨3421442,3711173⟩,
  ⟨3421380,3711116⟩,
  ⟨3421317,3711058⟩
]

theorem screenA135500Block08800_08832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08800 screenA135500Boundary08832 screenA135500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8800 screenA135500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08832_08864 : List CellEndpoint := [
  ⟨3421255,3711001⟩,
  ⟨3421193,3710944⟩,
  ⟨3421130,3710886⟩,
  ⟨3421068,3710829⟩,
  ⟨3421005,3710772⟩,
  ⟨3420943,3710715⟩,
  ⟨3420880,3710657⟩,
  ⟨3420818,3710600⟩,
  ⟨3420755,3710543⟩,
  ⟨3420693,3710485⟩,
  ⟨3420631,3710428⟩,
  ⟨3420568,3710371⟩,
  ⟨3420506,3710314⟩,
  ⟨3420443,3710256⟩,
  ⟨3420381,3710199⟩,
  ⟨3420319,3710142⟩,
  ⟨3420256,3710085⟩,
  ⟨3420194,3710028⟩,
  ⟨3420132,3709970⟩,
  ⟨3420069,3709913⟩,
  ⟨3420007,3709856⟩,
  ⟨3419945,3709799⟩,
  ⟨3419882,3709742⟩,
  ⟨3419820,3709684⟩,
  ⟨3419758,3709627⟩,
  ⟨3419695,3709570⟩,
  ⟨3419633,3709513⟩,
  ⟨3419571,3709456⟩,
  ⟨3419508,3709398⟩,
  ⟨3419446,3709341⟩,
  ⟨3419384,3709284⟩,
  ⟨3419321,3709227⟩
]

theorem screenA135500Block08832_08864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08832 screenA135500Boundary08864 screenA135500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8832 screenA135500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08864_08896 : List CellEndpoint := [
  ⟨3419259,3709170⟩,
  ⟨3419197,3709113⟩,
  ⟨3419135,3709056⟩,
  ⟨3419072,3708999⟩,
  ⟨3419010,3708941⟩,
  ⟨3418948,3708884⟩,
  ⟨3418886,3708827⟩,
  ⟨3418823,3708770⟩,
  ⟨3418761,3708713⟩,
  ⟨3418699,3708656⟩,
  ⟨3418637,3708599⟩,
  ⟨3418574,3708542⟩,
  ⟨3418512,3708485⟩,
  ⟨3418450,3708428⟩,
  ⟨3418388,3708371⟩,
  ⟨3418326,3708314⟩,
  ⟨3418263,3708256⟩,
  ⟨3418201,3708199⟩,
  ⟨3418139,3708142⟩,
  ⟨3418077,3708085⟩,
  ⟨3418015,3708028⟩,
  ⟨3417953,3707971⟩,
  ⟨3417890,3707914⟩,
  ⟨3417828,3707857⟩,
  ⟨3417766,3707800⟩,
  ⟨3417704,3707743⟩,
  ⟨3417642,3707686⟩,
  ⟨3417580,3707629⟩,
  ⟨3417518,3707572⟩,
  ⟨3417455,3707515⟩,
  ⟨3417393,3707458⟩,
  ⟨3417331,3707401⟩
]

theorem screenA135500Block08864_08896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08864 screenA135500Boundary08896 screenA135500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8864 screenA135500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08896_08928 : List CellEndpoint := [
  ⟨3417269,3707344⟩,
  ⟨3417207,3707288⟩,
  ⟨3417145,3707231⟩,
  ⟨3417083,3707174⟩,
  ⟨3417021,3707117⟩,
  ⟨3416959,3707060⟩,
  ⟨3416897,3707003⟩,
  ⟨3416835,3706946⟩,
  ⟨3416773,3706889⟩,
  ⟨3416710,3706832⟩,
  ⟨3416648,3706775⟩,
  ⟨3416586,3706718⟩,
  ⟨3416524,3706661⟩,
  ⟨3416462,3706605⟩,
  ⟨3416400,3706548⟩,
  ⟨3416338,3706491⟩,
  ⟨3416276,3706434⟩,
  ⟨3416214,3706377⟩,
  ⟨3416152,3706320⟩,
  ⟨3416090,3706263⟩,
  ⟨3416028,3706207⟩,
  ⟨3415966,3706150⟩,
  ⟨3415904,3706093⟩,
  ⟨3415842,3706036⟩,
  ⟨3415780,3705979⟩,
  ⟨3415718,3705922⟩,
  ⟨3415656,3705866⟩,
  ⟨3415594,3705809⟩,
  ⟨3415532,3705752⟩,
  ⟨3415470,3705695⟩,
  ⟨3415409,3705638⟩,
  ⟨3415347,3705582⟩
]

theorem screenA135500Block08896_08928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08896 screenA135500Boundary08928 screenA135500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8896 screenA135500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08928_08960 : List CellEndpoint := [
  ⟨3415285,3705525⟩,
  ⟨3415223,3705468⟩,
  ⟨3415161,3705411⟩,
  ⟨3415099,3705355⟩,
  ⟨3415037,3705298⟩,
  ⟨3414975,3705241⟩,
  ⟨3414913,3705184⟩,
  ⟨3414851,3705128⟩,
  ⟨3414789,3705071⟩,
  ⟨3414728,3705014⟩,
  ⟨3414666,3704957⟩,
  ⟨3414604,3704901⟩,
  ⟨3414542,3704844⟩,
  ⟨3414480,3704787⟩,
  ⟨3414418,3704731⟩,
  ⟨3414356,3704674⟩,
  ⟨3414295,3704617⟩,
  ⟨3414233,3704560⟩,
  ⟨3414171,3704504⟩,
  ⟨3414109,3704447⟩,
  ⟨3414047,3704390⟩,
  ⟨3413986,3704334⟩,
  ⟨3413924,3704277⟩,
  ⟨3413862,3704220⟩,
  ⟨3413800,3704164⟩,
  ⟨3413738,3704107⟩,
  ⟨3413677,3704051⟩,
  ⟨3413615,3703994⟩,
  ⟨3413553,3703937⟩,
  ⟨3413491,3703881⟩,
  ⟨3413429,3703824⟩,
  ⟨3413368,3703768⟩
]

theorem screenA135500Block08928_08960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08928 screenA135500Boundary08960 screenA135500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8928 screenA135500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08960_08992 : List CellEndpoint := [
  ⟨3413306,3703711⟩,
  ⟨3413244,3703654⟩,
  ⟨3413183,3703598⟩,
  ⟨3413121,3703541⟩,
  ⟨3413059,3703485⟩,
  ⟨3412997,3703428⟩,
  ⟨3412936,3703371⟩,
  ⟨3412874,3703315⟩,
  ⟨3412812,3703258⟩,
  ⟨3412751,3703202⟩,
  ⟨3412689,3703145⟩,
  ⟨3412627,3703089⟩,
  ⟨3412566,3703032⟩,
  ⟨3412504,3702976⟩,
  ⟨3412442,3702919⟩,
  ⟨3412381,3702863⟩,
  ⟨3412319,3702806⟩,
  ⟨3412257,3702750⟩,
  ⟨3412196,3702693⟩,
  ⟨3412134,3702637⟩,
  ⟨3412072,3702580⟩,
  ⟨3412011,3702524⟩,
  ⟨3411949,3702467⟩,
  ⟨3411887,3702411⟩,
  ⟨3411826,3702354⟩,
  ⟨3411764,3702298⟩,
  ⟨3411703,3702241⟩,
  ⟨3411641,3702185⟩,
  ⟨3411579,3702128⟩,
  ⟨3411518,3702072⟩,
  ⟨3411456,3702016⟩,
  ⟨3411395,3701959⟩
]

theorem screenA135500Block08960_08992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08960 screenA135500Boundary08992 screenA135500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8960 screenA135500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08992_09024 : List CellEndpoint := [
  ⟨3411333,3701903⟩,
  ⟨3411272,3701846⟩,
  ⟨3411210,3701790⟩,
  ⟨3411149,3701733⟩,
  ⟨3411087,3701677⟩,
  ⟨3411025,3701621⟩,
  ⟨3410964,3701564⟩,
  ⟨3410902,3701508⟩,
  ⟨3410841,3701451⟩,
  ⟨3410779,3701395⟩,
  ⟨3410718,3701339⟩,
  ⟨3410656,3701282⟩,
  ⟨3410595,3701226⟩,
  ⟨3410533,3701170⟩,
  ⟨3410472,3701113⟩,
  ⟨3410410,3701057⟩,
  ⟨3410349,3701001⟩,
  ⟨3410287,3700944⟩,
  ⟨3410226,3700888⟩,
  ⟨3410164,3700832⟩,
  ⟨3410103,3700775⟩,
  ⟨3410041,3700719⟩,
  ⟨3409980,3700663⟩,
  ⟨3409919,3700606⟩,
  ⟨3409857,3700550⟩,
  ⟨3409796,3700494⟩,
  ⟨3409734,3700438⟩,
  ⟨3409673,3700381⟩,
  ⟨3409611,3700325⟩,
  ⟨3409550,3700269⟩,
  ⟨3409488,3700213⟩,
  ⟨3409427,3700156⟩
]

theorem screenA135500Block08992_09024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08992 screenA135500Boundary09024 screenA135500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8992 screenA135500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09024_09056 : List CellEndpoint := [
  ⟨3409366,3700100⟩,
  ⟨3409304,3700044⟩,
  ⟨3409243,3699988⟩,
  ⟨3409182,3699931⟩,
  ⟨3409120,3699875⟩,
  ⟨3409059,3699819⟩,
  ⟨3408997,3699763⟩,
  ⟨3408936,3699706⟩,
  ⟨3408875,3699650⟩,
  ⟨3408813,3699594⟩,
  ⟨3408752,3699538⟩,
  ⟨3408691,3699482⟩,
  ⟨3408629,3699426⟩,
  ⟨3408568,3699369⟩,
  ⟨3408507,3699313⟩,
  ⟨3408445,3699257⟩,
  ⟨3408384,3699201⟩,
  ⟨3408323,3699145⟩,
  ⟨3408261,3699089⟩,
  ⟨3408200,3699032⟩,
  ⟨3408139,3698976⟩,
  ⟨3408078,3698920⟩,
  ⟨3408016,3698864⟩,
  ⟨3407955,3698808⟩,
  ⟨3407894,3698752⟩,
  ⟨3407832,3698696⟩,
  ⟨3407771,3698640⟩,
  ⟨3407710,3698583⟩,
  ⟨3407649,3698527⟩,
  ⟨3407588,3698471⟩,
  ⟨3407526,3698415⟩,
  ⟨3407465,3698359⟩
]

theorem screenA135500Block09024_09056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09024 screenA135500Boundary09056 screenA135500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9024 screenA135500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09056_09088 : List CellEndpoint := [
  ⟨3407404,3698303⟩,
  ⟨3407343,3698247⟩,
  ⟨3407281,3698191⟩,
  ⟨3407220,3698135⟩,
  ⟨3407159,3698079⟩,
  ⟨3407098,3698023⟩,
  ⟨3407037,3697967⟩,
  ⟨3406975,3697911⟩,
  ⟨3406914,3697855⟩,
  ⟨3406853,3697799⟩,
  ⟨3406792,3697743⟩,
  ⟨3406731,3697687⟩,
  ⟨3406670,3697631⟩,
  ⟨3406609,3697575⟩,
  ⟨3406547,3697519⟩,
  ⟨3406486,3697463⟩,
  ⟨3406425,3697407⟩,
  ⟨3406364,3697351⟩,
  ⟨3406303,3697295⟩,
  ⟨3406242,3697239⟩,
  ⟨3406181,3697183⟩,
  ⟨3406120,3697127⟩,
  ⟨3406058,3697071⟩,
  ⟨3405997,3697015⟩,
  ⟨3405936,3696959⟩,
  ⟨3405875,3696903⟩,
  ⟨3405814,3696847⟩,
  ⟨3405753,3696791⟩,
  ⟨3405692,3696735⟩,
  ⟨3405631,3696679⟩,
  ⟨3405570,3696623⟩,
  ⟨3405509,3696568⟩
]

theorem screenA135500Block09056_09088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09056 screenA135500Boundary09088 screenA135500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9056 screenA135500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09088_09120 : List CellEndpoint := [
  ⟨3405448,3696512⟩,
  ⟨3405387,3696456⟩,
  ⟨3405326,3696400⟩,
  ⟨3405265,3696344⟩,
  ⟨3405204,3696288⟩,
  ⟨3405143,3696232⟩,
  ⟨3405082,3696176⟩,
  ⟨3405021,3696120⟩,
  ⟨3404960,3696065⟩,
  ⟨3404899,3696009⟩,
  ⟨3404838,3695953⟩,
  ⟨3404777,3695897⟩,
  ⟨3404716,3695841⟩,
  ⟨3404655,3695785⟩,
  ⟨3404594,3695730⟩,
  ⟨3404533,3695674⟩,
  ⟨3404472,3695618⟩,
  ⟨3404411,3695562⟩,
  ⟨3404350,3695506⟩,
  ⟨3404289,3695451⟩,
  ⟨3404228,3695395⟩,
  ⟨3404167,3695339⟩,
  ⟨3404106,3695283⟩,
  ⟨3404045,3695227⟩,
  ⟨3403984,3695172⟩,
  ⟨3403923,3695116⟩,
  ⟨3403862,3695060⟩,
  ⟨3403801,3695004⟩,
  ⟨3403741,3694949⟩,
  ⟨3403680,3694893⟩,
  ⟨3403619,3694837⟩,
  ⟨3403558,3694781⟩
]

theorem screenA135500Block09088_09120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09088 screenA135500Boundary09120 screenA135500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9088 screenA135500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09120_09152 : List CellEndpoint := [
  ⟨3403497,3694726⟩,
  ⟨3403436,3694670⟩,
  ⟨3403375,3694614⟩,
  ⟨3403314,3694559⟩,
  ⟨3403254,3694503⟩,
  ⟨3403193,3694447⟩,
  ⟨3403132,3694391⟩,
  ⟨3403071,3694336⟩,
  ⟨3403010,3694280⟩,
  ⟨3402949,3694224⟩,
  ⟨3402888,3694169⟩,
  ⟨3402828,3694113⟩,
  ⟨3402767,3694057⟩,
  ⟨3402706,3694002⟩,
  ⟨3402645,3693946⟩,
  ⟨3402584,3693890⟩,
  ⟨3402524,3693835⟩,
  ⟨3402463,3693779⟩,
  ⟨3402402,3693724⟩,
  ⟨3402341,3693668⟩,
  ⟨3402280,3693612⟩,
  ⟨3402220,3693557⟩,
  ⟨3402159,3693501⟩,
  ⟨3402098,3693445⟩,
  ⟨3402037,3693390⟩,
  ⟨3401977,3693334⟩,
  ⟨3401916,3693279⟩,
  ⟨3401855,3693223⟩,
  ⟨3401794,3693168⟩,
  ⟨3401734,3693112⟩,
  ⟨3401673,3693056⟩,
  ⟨3401612,3693001⟩
]

theorem screenA135500Block09120_09152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09120 screenA135500Boundary09152 screenA135500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9120 screenA135500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09152_09184 : List CellEndpoint := [
  ⟨3401552,3692945⟩,
  ⟨3401491,3692890⟩,
  ⟨3401430,3692834⟩,
  ⟨3401370,3692779⟩,
  ⟨3401309,3692723⟩,
  ⟨3401248,3692668⟩,
  ⟨3401187,3692612⟩,
  ⟨3401127,3692557⟩,
  ⟨3401066,3692501⟩,
  ⟨3401005,3692446⟩,
  ⟨3400945,3692390⟩,
  ⟨3400884,3692335⟩,
  ⟨3400824,3692279⟩,
  ⟨3400763,3692224⟩,
  ⟨3400702,3692168⟩,
  ⟨3400642,3692113⟩,
  ⟨3400581,3692057⟩,
  ⟨3400520,3692002⟩,
  ⟨3400460,3691946⟩,
  ⟨3400399,3691891⟩,
  ⟨3400339,3691835⟩,
  ⟨3400278,3691780⟩,
  ⟨3400217,3691724⟩,
  ⟨3400157,3691669⟩,
  ⟨3400096,3691614⟩,
  ⟨3400036,3691558⟩,
  ⟨3399975,3691503⟩,
  ⟨3399915,3691447⟩,
  ⟨3399854,3691392⟩,
  ⟨3399793,3691336⟩,
  ⟨3399733,3691281⟩,
  ⟨3399672,3691226⟩
]

theorem screenA135500Block09152_09184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09152 screenA135500Boundary09184 screenA135500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9152 screenA135500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09184_09216 : List CellEndpoint := [
  ⟨3399612,3691170⟩,
  ⟨3399551,3691115⟩,
  ⟨3399491,3691060⟩,
  ⟨3399430,3691004⟩,
  ⟨3399370,3690949⟩,
  ⟨3399309,3690893⟩,
  ⟨3399249,3690838⟩,
  ⟨3399188,3690783⟩,
  ⟨3399128,3690727⟩,
  ⟨3399067,3690672⟩,
  ⟨3399007,3690617⟩,
  ⟨3398946,3690561⟩,
  ⟨3398886,3690506⟩,
  ⟨3398825,3690451⟩,
  ⟨3398765,3690395⟩,
  ⟨3398705,3690340⟩,
  ⟨3398644,3690285⟩,
  ⟨3398584,3690230⟩,
  ⟨3398523,3690174⟩,
  ⟨3398463,3690119⟩,
  ⟨3398402,3690064⟩,
  ⟨3398342,3690008⟩,
  ⟨3398281,3689953⟩,
  ⟨3398221,3689898⟩,
  ⟨3398161,3689843⟩,
  ⟨3398100,3689787⟩,
  ⟨3398040,3689732⟩,
  ⟨3397979,3689677⟩,
  ⟨3397919,3689622⟩,
  ⟨3397859,3689566⟩,
  ⟨3397798,3689511⟩,
  ⟨3397738,3689456⟩
]

theorem screenA135500Block09184_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09184 screenA135500Boundary09216 screenA135500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9184 screenA135500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08704_08768 : List CellEndpoint := screenA135500Rows08704_08736++screenA135500Rows08736_08768
theorem screenA135500Block08704_08768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08704 screenA135500Boundary08768 screenA135500Rows08704_08768 :=
  screenA135500Block08704_08736.append screenA135500Block08736_08768

def screenA135500Rows08768_08832 : List CellEndpoint := screenA135500Rows08768_08800++screenA135500Rows08800_08832
theorem screenA135500Block08768_08832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08768 screenA135500Boundary08832 screenA135500Rows08768_08832 :=
  screenA135500Block08768_08800.append screenA135500Block08800_08832

def screenA135500Rows08704_08832 : List CellEndpoint := screenA135500Rows08704_08768++screenA135500Rows08768_08832
theorem screenA135500Block08704_08832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08704 screenA135500Boundary08832 screenA135500Rows08704_08832 :=
  screenA135500Block08704_08768.append screenA135500Block08768_08832

def screenA135500Rows08832_08896 : List CellEndpoint := screenA135500Rows08832_08864++screenA135500Rows08864_08896
theorem screenA135500Block08832_08896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08832 screenA135500Boundary08896 screenA135500Rows08832_08896 :=
  screenA135500Block08832_08864.append screenA135500Block08864_08896

def screenA135500Rows08896_08960 : List CellEndpoint := screenA135500Rows08896_08928++screenA135500Rows08928_08960
theorem screenA135500Block08896_08960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08896 screenA135500Boundary08960 screenA135500Rows08896_08960 :=
  screenA135500Block08896_08928.append screenA135500Block08928_08960

def screenA135500Rows08832_08960 : List CellEndpoint := screenA135500Rows08832_08896++screenA135500Rows08896_08960
theorem screenA135500Block08832_08960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08832 screenA135500Boundary08960 screenA135500Rows08832_08960 :=
  screenA135500Block08832_08896.append screenA135500Block08896_08960

def screenA135500Rows08704_08960 : List CellEndpoint := screenA135500Rows08704_08832++screenA135500Rows08832_08960
theorem screenA135500Block08704_08960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08704 screenA135500Boundary08960 screenA135500Rows08704_08960 :=
  screenA135500Block08704_08832.append screenA135500Block08832_08960

def screenA135500Rows08960_09024 : List CellEndpoint := screenA135500Rows08960_08992++screenA135500Rows08992_09024
theorem screenA135500Block08960_09024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08960 screenA135500Boundary09024 screenA135500Rows08960_09024 :=
  screenA135500Block08960_08992.append screenA135500Block08992_09024

def screenA135500Rows09024_09088 : List CellEndpoint := screenA135500Rows09024_09056++screenA135500Rows09056_09088
theorem screenA135500Block09024_09088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09024 screenA135500Boundary09088 screenA135500Rows09024_09088 :=
  screenA135500Block09024_09056.append screenA135500Block09056_09088

def screenA135500Rows08960_09088 : List CellEndpoint := screenA135500Rows08960_09024++screenA135500Rows09024_09088
theorem screenA135500Block08960_09088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08960 screenA135500Boundary09088 screenA135500Rows08960_09088 :=
  screenA135500Block08960_09024.append screenA135500Block09024_09088

def screenA135500Rows09088_09152 : List CellEndpoint := screenA135500Rows09088_09120++screenA135500Rows09120_09152
theorem screenA135500Block09088_09152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09088 screenA135500Boundary09152 screenA135500Rows09088_09152 :=
  screenA135500Block09088_09120.append screenA135500Block09120_09152

def screenA135500Rows09152_09216 : List CellEndpoint := screenA135500Rows09152_09184++screenA135500Rows09184_09216
theorem screenA135500Block09152_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09152 screenA135500Boundary09216 screenA135500Rows09152_09216 :=
  screenA135500Block09152_09184.append screenA135500Block09184_09216

def screenA135500Rows09088_09216 : List CellEndpoint := screenA135500Rows09088_09152++screenA135500Rows09152_09216
theorem screenA135500Block09088_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09088 screenA135500Boundary09216 screenA135500Rows09088_09216 :=
  screenA135500Block09088_09152.append screenA135500Block09152_09216

def screenA135500Rows08960_09216 : List CellEndpoint := screenA135500Rows08960_09088++screenA135500Rows09088_09216
theorem screenA135500Block08960_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08960 screenA135500Boundary09216 screenA135500Rows08960_09216 :=
  screenA135500Block08960_09088.append screenA135500Block09088_09216

def screenA135500Rows08704_09216 : List CellEndpoint := screenA135500Rows08704_08960++screenA135500Rows08960_09216
theorem screenA135500Block08704_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08704 screenA135500Boundary09216 screenA135500Rows08704_09216 :=
  screenA135500Block08704_08960.append screenA135500Block08960_09216

end V8.RealModel.ScreenGrid
