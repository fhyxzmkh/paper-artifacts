import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows07680_07712 : List CellEndpoint := [
  ⟨3709168,3978928⟩,
  ⟨3709101,3978866⟩,
  ⟨3709035,3978805⟩,
  ⟨3708969,3978743⟩,
  ⟨3708903,3978681⟩,
  ⟨3708837,3978619⟩,
  ⟨3708771,3978557⟩,
  ⟨3708705,3978495⟩,
  ⟨3708639,3978433⟩,
  ⟨3708572,3978371⟩,
  ⟨3708506,3978310⟩,
  ⟨3708440,3978248⟩,
  ⟨3708374,3978186⟩,
  ⟨3708308,3978124⟩,
  ⟨3708242,3978062⟩,
  ⟨3708176,3978000⟩,
  ⟨3708110,3977939⟩,
  ⟨3708044,3977877⟩,
  ⟨3707978,3977815⟩,
  ⟨3707912,3977753⟩,
  ⟨3707846,3977691⟩,
  ⟨3707780,3977630⟩,
  ⟨3707714,3977568⟩,
  ⟨3707648,3977506⟩,
  ⟨3707582,3977444⟩,
  ⟨3707516,3977383⟩,
  ⟨3707450,3977321⟩,
  ⟨3707384,3977259⟩,
  ⟨3707318,3977197⟩,
  ⟨3707252,3977136⟩,
  ⟨3707186,3977074⟩,
  ⟨3707120,3977012⟩
]

theorem screenA294200Block07680_07712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07680 screenA294200Boundary07712 screenA294200Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7680 screenA294200Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07712_07744 : List CellEndpoint := [
  ⟨3707054,3976951⟩,
  ⟨3706988,3976889⟩,
  ⟨3706922,3976827⟩,
  ⟨3706856,3976766⟩,
  ⟨3706791,3976704⟩,
  ⟨3706725,3976642⟩,
  ⟨3706659,3976581⟩,
  ⟨3706593,3976519⟩,
  ⟨3706527,3976457⟩,
  ⟨3706461,3976396⟩,
  ⟨3706395,3976334⟩,
  ⟨3706330,3976272⟩,
  ⟨3706264,3976211⟩,
  ⟨3706198,3976149⟩,
  ⟨3706132,3976088⟩,
  ⟨3706066,3976026⟩,
  ⟨3706000,3975964⟩,
  ⟨3705935,3975903⟩,
  ⟨3705869,3975841⟩,
  ⟨3705803,3975780⟩,
  ⟨3705737,3975718⟩,
  ⟨3705671,3975657⟩,
  ⟨3705606,3975595⟩,
  ⟨3705540,3975533⟩,
  ⟨3705474,3975472⟩,
  ⟨3705408,3975410⟩,
  ⟨3705343,3975349⟩,
  ⟨3705277,3975287⟩,
  ⟨3705211,3975226⟩,
  ⟨3705145,3975164⟩,
  ⟨3705080,3975103⟩,
  ⟨3705014,3975041⟩
]

theorem screenA294200Block07712_07744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07712 screenA294200Boundary07744 screenA294200Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7712 screenA294200Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07744_07776 : List CellEndpoint := [
  ⟨3704948,3974980⟩,
  ⟨3704883,3974919⟩,
  ⟨3704817,3974857⟩,
  ⟨3704751,3974796⟩,
  ⟨3704686,3974734⟩,
  ⟨3704620,3974673⟩,
  ⟨3704554,3974611⟩,
  ⟨3704489,3974550⟩,
  ⟨3704423,3974489⟩,
  ⟨3704357,3974427⟩,
  ⟨3704292,3974366⟩,
  ⟨3704226,3974304⟩,
  ⟨3704161,3974243⟩,
  ⟨3704095,3974182⟩,
  ⟨3704029,3974120⟩,
  ⟨3703964,3974059⟩,
  ⟨3703898,3973997⟩,
  ⟨3703833,3973936⟩,
  ⟨3703767,3973875⟩,
  ⟨3703702,3973813⟩,
  ⟨3703636,3973752⟩,
  ⟨3703570,3973691⟩,
  ⟨3703505,3973629⟩,
  ⟨3703439,3973568⟩,
  ⟨3703374,3973507⟩,
  ⟨3703308,3973446⟩,
  ⟨3703243,3973384⟩,
  ⟨3703177,3973323⟩,
  ⟨3703112,3973262⟩,
  ⟨3703046,3973200⟩,
  ⟨3702981,3973139⟩,
  ⟨3702915,3973078⟩
]

theorem screenA294200Block07744_07776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07744 screenA294200Boundary07776 screenA294200Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7744 screenA294200Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07776_07808 : List CellEndpoint := [
  ⟨3702850,3973017⟩,
  ⟨3702785,3972955⟩,
  ⟨3702719,3972894⟩,
  ⟨3702654,3972833⟩,
  ⟨3702588,3972772⟩,
  ⟨3702523,3972711⟩,
  ⟨3702457,3972649⟩,
  ⟨3702392,3972588⟩,
  ⟨3702327,3972527⟩,
  ⟨3702261,3972466⟩,
  ⟨3702196,3972405⟩,
  ⟨3702130,3972344⟩,
  ⟨3702065,3972282⟩,
  ⟨3702000,3972221⟩,
  ⟨3701934,3972160⟩,
  ⟨3701869,3972099⟩,
  ⟨3701804,3972038⟩,
  ⟨3701738,3971977⟩,
  ⟨3701673,3971916⟩,
  ⟨3701608,3971854⟩,
  ⟨3701542,3971793⟩,
  ⟨3701477,3971732⟩,
  ⟨3701412,3971671⟩,
  ⟨3701346,3971610⟩,
  ⟨3701281,3971549⟩,
  ⟨3701216,3971488⟩,
  ⟨3701151,3971427⟩,
  ⟨3701085,3971366⟩,
  ⟨3701020,3971305⟩,
  ⟨3700955,3971244⟩,
  ⟨3700889,3971183⟩,
  ⟨3700824,3971122⟩
]

theorem screenA294200Block07776_07808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07776 screenA294200Boundary07808 screenA294200Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7776 screenA294200Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07808_07840 : List CellEndpoint := [
  ⟨3700759,3971061⟩,
  ⟨3700694,3971000⟩,
  ⟨3700629,3970939⟩,
  ⟨3700563,3970878⟩,
  ⟨3700498,3970817⟩,
  ⟨3700433,3970756⟩,
  ⟨3700368,3970695⟩,
  ⟨3700303,3970634⟩,
  ⟨3700237,3970573⟩,
  ⟨3700172,3970512⟩,
  ⟨3700107,3970451⟩,
  ⟨3700042,3970390⟩,
  ⟨3699977,3970329⟩,
  ⟨3699912,3970268⟩,
  ⟨3699846,3970207⟩,
  ⟨3699781,3970146⟩,
  ⟨3699716,3970085⟩,
  ⟨3699651,3970024⟩,
  ⟨3699586,3969963⟩,
  ⟨3699521,3969903⟩,
  ⟨3699456,3969842⟩,
  ⟨3699391,3969781⟩,
  ⟨3699326,3969720⟩,
  ⟨3699261,3969659⟩,
  ⟨3699196,3969598⟩,
  ⟨3699130,3969537⟩,
  ⟨3699065,3969477⟩,
  ⟨3699000,3969416⟩,
  ⟨3698935,3969355⟩,
  ⟨3698870,3969294⟩,
  ⟨3698805,3969233⟩,
  ⟨3698740,3969172⟩
]

theorem screenA294200Block07808_07840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07808 screenA294200Boundary07840 screenA294200Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7808 screenA294200Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07840_07872 : List CellEndpoint := [
  ⟨3698675,3969112⟩,
  ⟨3698610,3969051⟩,
  ⟨3698545,3968990⟩,
  ⟨3698480,3968929⟩,
  ⟨3698415,3968869⟩,
  ⟨3698350,3968808⟩,
  ⟨3698285,3968747⟩,
  ⟨3698220,3968686⟩,
  ⟨3698155,3968626⟩,
  ⟨3698091,3968565⟩,
  ⟨3698026,3968504⟩,
  ⟨3697961,3968443⟩,
  ⟨3697896,3968383⟩,
  ⟨3697831,3968322⟩,
  ⟨3697766,3968261⟩,
  ⟨3697701,3968201⟩,
  ⟨3697636,3968140⟩,
  ⟨3697571,3968079⟩,
  ⟨3697506,3968018⟩,
  ⟨3697441,3967958⟩,
  ⟨3697377,3967897⟩,
  ⟨3697312,3967837⟩,
  ⟨3697247,3967776⟩,
  ⟨3697182,3967715⟩,
  ⟨3697117,3967655⟩,
  ⟨3697052,3967594⟩,
  ⟨3696988,3967533⟩,
  ⟨3696923,3967473⟩,
  ⟨3696858,3967412⟩,
  ⟨3696793,3967352⟩,
  ⟨3696728,3967291⟩,
  ⟨3696664,3967230⟩
]

theorem screenA294200Block07840_07872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07840 screenA294200Boundary07872 screenA294200Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7840 screenA294200Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07872_07904 : List CellEndpoint := [
  ⟨3696599,3967170⟩,
  ⟨3696534,3967109⟩,
  ⟨3696469,3967049⟩,
  ⟨3696404,3966988⟩,
  ⟨3696340,3966928⟩,
  ⟨3696275,3966867⟩,
  ⟨3696210,3966806⟩,
  ⟨3696146,3966746⟩,
  ⟨3696081,3966685⟩,
  ⟨3696016,3966625⟩,
  ⟨3695951,3966564⟩,
  ⟨3695887,3966504⟩,
  ⟨3695822,3966443⟩,
  ⟨3695757,3966383⟩,
  ⟨3695693,3966322⟩,
  ⟨3695628,3966262⟩,
  ⟨3695563,3966201⟩,
  ⟨3695499,3966141⟩,
  ⟨3695434,3966081⟩,
  ⟨3695369,3966020⟩,
  ⟨3695305,3965960⟩,
  ⟨3695240,3965899⟩,
  ⟨3695175,3965839⟩,
  ⟨3695111,3965778⟩,
  ⟨3695046,3965718⟩,
  ⟨3694982,3965658⟩,
  ⟨3694917,3965597⟩,
  ⟨3694852,3965537⟩,
  ⟨3694788,3965476⟩,
  ⟨3694723,3965416⟩,
  ⟨3694659,3965356⟩,
  ⟨3694594,3965295⟩
]

theorem screenA294200Block07872_07904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07872 screenA294200Boundary07904 screenA294200Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7872 screenA294200Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07904_07936 : List CellEndpoint := [
  ⟨3694530,3965235⟩,
  ⟨3694465,3965175⟩,
  ⟨3694400,3965114⟩,
  ⟨3694336,3965054⟩,
  ⟨3694271,3964994⟩,
  ⟨3694207,3964933⟩,
  ⟨3694142,3964873⟩,
  ⟨3694078,3964813⟩,
  ⟨3694013,3964752⟩,
  ⟨3693949,3964692⟩,
  ⟨3693884,3964632⟩,
  ⟨3693820,3964571⟩,
  ⟨3693755,3964511⟩,
  ⟨3693691,3964451⟩,
  ⟨3693627,3964391⟩,
  ⟨3693562,3964330⟩,
  ⟨3693498,3964270⟩,
  ⟨3693433,3964210⟩,
  ⟨3693369,3964150⟩,
  ⟨3693304,3964089⟩,
  ⟨3693240,3964029⟩,
  ⟨3693176,3963969⟩,
  ⟨3693111,3963909⟩,
  ⟨3693047,3963849⟩,
  ⟨3692982,3963788⟩,
  ⟨3692918,3963728⟩,
  ⟨3692854,3963668⟩,
  ⟨3692789,3963608⟩,
  ⟨3692725,3963548⟩,
  ⟨3692661,3963487⟩,
  ⟨3692596,3963427⟩,
  ⟨3692532,3963367⟩
]

theorem screenA294200Block07904_07936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07904 screenA294200Boundary07936 screenA294200Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7904 screenA294200Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07936_07968 : List CellEndpoint := [
  ⟨3692468,3963307⟩,
  ⟨3692403,3963247⟩,
  ⟨3692339,3963187⟩,
  ⟨3692275,3963127⟩,
  ⟨3692210,3963067⟩,
  ⟨3692146,3963006⟩,
  ⟨3692082,3962946⟩,
  ⟨3692017,3962886⟩,
  ⟨3691953,3962826⟩,
  ⟨3691889,3962766⟩,
  ⟨3691825,3962706⟩,
  ⟨3691760,3962646⟩,
  ⟨3691696,3962586⟩,
  ⟨3691632,3962526⟩,
  ⟨3691568,3962466⟩,
  ⟨3691503,3962406⟩,
  ⟨3691439,3962346⟩,
  ⟨3691375,3962286⟩,
  ⟨3691311,3962226⟩,
  ⟨3691246,3962166⟩,
  ⟨3691182,3962106⟩,
  ⟨3691118,3962046⟩,
  ⟨3691054,3961986⟩,
  ⟨3690990,3961926⟩,
  ⟨3690925,3961866⟩,
  ⟨3690861,3961806⟩,
  ⟨3690797,3961746⟩,
  ⟨3690733,3961686⟩,
  ⟨3690669,3961626⟩,
  ⟨3690605,3961566⟩,
  ⟨3690541,3961506⟩,
  ⟨3690476,3961446⟩
]

theorem screenA294200Block07936_07968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07936 screenA294200Boundary07968 screenA294200Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7936 screenA294200Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07968_08000 : List CellEndpoint := [
  ⟨3690412,3961386⟩,
  ⟨3690348,3961326⟩,
  ⟨3690284,3961266⟩,
  ⟨3690220,3961206⟩,
  ⟨3690156,3961146⟩,
  ⟨3690092,3961087⟩,
  ⟨3690028,3961027⟩,
  ⟨3689964,3960967⟩,
  ⟨3689900,3960907⟩,
  ⟨3689836,3960847⟩,
  ⟨3689772,3960787⟩,
  ⟨3689708,3960727⟩,
  ⟨3689644,3960668⟩,
  ⟨3689579,3960608⟩,
  ⟨3689515,3960548⟩,
  ⟨3689451,3960488⟩,
  ⟨3689387,3960428⟩,
  ⟨3689323,3960368⟩,
  ⟨3689259,3960309⟩,
  ⟨3689195,3960249⟩,
  ⟨3689132,3960189⟩,
  ⟨3689068,3960129⟩,
  ⟨3689004,3960069⟩,
  ⟨3688940,3960010⟩,
  ⟨3688876,3959950⟩,
  ⟨3688812,3959890⟩,
  ⟨3688748,3959830⟩,
  ⟨3688684,3959771⟩,
  ⟨3688620,3959711⟩,
  ⟨3688556,3959651⟩,
  ⟨3688492,3959591⟩,
  ⟨3688428,3959532⟩
]

theorem screenA294200Block07968_08000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07968 screenA294200Boundary08000 screenA294200Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7968 screenA294200Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08000_08032 : List CellEndpoint := [
  ⟨3688364,3959472⟩,
  ⟨3688300,3959412⟩,
  ⟨3688237,3959353⟩,
  ⟨3688173,3959293⟩,
  ⟨3688109,3959233⟩,
  ⟨3688045,3959174⟩,
  ⟨3687981,3959114⟩,
  ⟨3687917,3959054⟩,
  ⟨3687853,3958995⟩,
  ⟨3687790,3958935⟩,
  ⟨3687726,3958875⟩,
  ⟨3687662,3958816⟩,
  ⟨3687598,3958756⟩,
  ⟨3687534,3958696⟩,
  ⟨3687471,3958637⟩,
  ⟨3687407,3958577⟩,
  ⟨3687343,3958518⟩,
  ⟨3687279,3958458⟩,
  ⟨3687215,3958398⟩,
  ⟨3687152,3958339⟩,
  ⟨3687088,3958279⟩,
  ⟨3687024,3958220⟩,
  ⟨3686960,3958160⟩,
  ⟨3686897,3958100⟩,
  ⟨3686833,3958041⟩,
  ⟨3686769,3957981⟩,
  ⟨3686705,3957922⟩,
  ⟨3686642,3957862⟩,
  ⟨3686578,3957803⟩,
  ⟨3686514,3957743⟩,
  ⟨3686451,3957684⟩,
  ⟨3686387,3957624⟩
]

theorem screenA294200Block08000_08032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08000 screenA294200Boundary08032 screenA294200Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8000 screenA294200Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08032_08064 : List CellEndpoint := [
  ⟨3686323,3957565⟩,
  ⟨3686260,3957505⟩,
  ⟨3686196,3957446⟩,
  ⟨3686132,3957386⟩,
  ⟨3686069,3957327⟩,
  ⟨3686005,3957267⟩,
  ⟨3685941,3957208⟩,
  ⟨3685878,3957148⟩,
  ⟨3685814,3957089⟩,
  ⟨3685751,3957030⟩,
  ⟨3685687,3956970⟩,
  ⟨3685623,3956911⟩,
  ⟨3685560,3956851⟩,
  ⟨3685496,3956792⟩,
  ⟨3685433,3956732⟩,
  ⟨3685369,3956673⟩,
  ⟨3685305,3956614⟩,
  ⟨3685242,3956554⟩,
  ⟨3685178,3956495⟩,
  ⟨3685115,3956435⟩,
  ⟨3685051,3956376⟩,
  ⟨3684988,3956317⟩,
  ⟨3684924,3956257⟩,
  ⟨3684861,3956198⟩,
  ⟨3684797,3956139⟩,
  ⟨3684734,3956079⟩,
  ⟨3684670,3956020⟩,
  ⟨3684607,3955961⟩,
  ⟨3684543,3955901⟩,
  ⟨3684480,3955842⟩,
  ⟨3684416,3955783⟩,
  ⟨3684353,3955723⟩
]

theorem screenA294200Block08032_08064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08032 screenA294200Boundary08064 screenA294200Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8032 screenA294200Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08064_08096 : List CellEndpoint := [
  ⟨3684289,3955664⟩,
  ⟨3684226,3955605⟩,
  ⟨3684162,3955546⟩,
  ⟨3684099,3955486⟩,
  ⟨3684035,3955427⟩,
  ⟨3683972,3955368⟩,
  ⟨3683909,3955309⟩,
  ⟨3683845,3955249⟩,
  ⟨3683782,3955190⟩,
  ⟨3683718,3955131⟩,
  ⟨3683655,3955072⟩,
  ⟨3683592,3955012⟩,
  ⟨3683528,3954953⟩,
  ⟨3683465,3954894⟩,
  ⟨3683401,3954835⟩,
  ⟨3683338,3954776⟩,
  ⟨3683275,3954716⟩,
  ⟨3683211,3954657⟩,
  ⟨3683148,3954598⟩,
  ⟨3683085,3954539⟩,
  ⟨3683021,3954480⟩,
  ⟨3682958,3954421⟩,
  ⟨3682895,3954361⟩,
  ⟨3682831,3954302⟩,
  ⟨3682768,3954243⟩,
  ⟨3682705,3954184⟩,
  ⟨3682641,3954125⟩,
  ⟨3682578,3954066⟩,
  ⟨3682515,3954007⟩,
  ⟨3682452,3953948⟩,
  ⟨3682388,3953889⟩,
  ⟨3682325,3953829⟩
]

theorem screenA294200Block08064_08096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08064 screenA294200Boundary08096 screenA294200Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8064 screenA294200Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08096_08128 : List CellEndpoint := [
  ⟨3682262,3953770⟩,
  ⟨3682199,3953711⟩,
  ⟨3682135,3953652⟩,
  ⟨3682072,3953593⟩,
  ⟨3682009,3953534⟩,
  ⟨3681946,3953475⟩,
  ⟨3681883,3953416⟩,
  ⟨3681819,3953357⟩,
  ⟨3681756,3953298⟩,
  ⟨3681693,3953239⟩,
  ⟨3681630,3953180⟩,
  ⟨3681567,3953121⟩,
  ⟨3681503,3953062⟩,
  ⟨3681440,3953003⟩,
  ⟨3681377,3952944⟩,
  ⟨3681314,3952885⟩,
  ⟨3681251,3952826⟩,
  ⟨3681188,3952767⟩,
  ⟨3681125,3952708⟩,
  ⟨3681061,3952649⟩,
  ⟨3680998,3952590⟩,
  ⟨3680935,3952531⟩,
  ⟨3680872,3952472⟩,
  ⟨3680809,3952413⟩,
  ⟨3680746,3952354⟩,
  ⟨3680683,3952295⟩,
  ⟨3680620,3952237⟩,
  ⟨3680557,3952178⟩,
  ⟨3680494,3952119⟩,
  ⟨3680431,3952060⟩,
  ⟨3680367,3952001⟩,
  ⟨3680304,3951942⟩
]

theorem screenA294200Block08096_08128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08096 screenA294200Boundary08128 screenA294200Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8096 screenA294200Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08128_08160 : List CellEndpoint := [
  ⟨3680241,3951883⟩,
  ⟨3680178,3951824⟩,
  ⟨3680115,3951765⟩,
  ⟨3680052,3951707⟩,
  ⟨3679989,3951648⟩,
  ⟨3679926,3951589⟩,
  ⟨3679863,3951530⟩,
  ⟨3679800,3951471⟩,
  ⟨3679737,3951412⟩,
  ⟨3679674,3951354⟩,
  ⟨3679611,3951295⟩,
  ⟨3679548,3951236⟩,
  ⟨3679485,3951177⟩,
  ⟨3679422,3951118⟩,
  ⟨3679360,3951060⟩,
  ⟨3679297,3951001⟩,
  ⟨3679234,3950942⟩,
  ⟨3679171,3950883⟩,
  ⟨3679108,3950825⟩,
  ⟨3679045,3950766⟩,
  ⟨3678982,3950707⟩,
  ⟨3678919,3950648⟩,
  ⟨3678856,3950590⟩,
  ⟨3678793,3950531⟩,
  ⟨3678730,3950472⟩,
  ⟨3678668,3950413⟩,
  ⟨3678605,3950355⟩,
  ⟨3678542,3950296⟩,
  ⟨3678479,3950237⟩,
  ⟨3678416,3950179⟩,
  ⟨3678353,3950120⟩,
  ⟨3678290,3950061⟩
]

theorem screenA294200Block08128_08160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08128 screenA294200Boundary08160 screenA294200Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8128 screenA294200Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08160_08192 : List CellEndpoint := [
  ⟨3678228,3950003⟩,
  ⟨3678165,3949944⟩,
  ⟨3678102,3949885⟩,
  ⟨3678039,3949827⟩,
  ⟨3677976,3949768⟩,
  ⟨3677914,3949709⟩,
  ⟨3677851,3949651⟩,
  ⟨3677788,3949592⟩,
  ⟨3677725,3949534⟩,
  ⟨3677662,3949475⟩,
  ⟨3677600,3949416⟩,
  ⟨3677537,3949358⟩,
  ⟨3677474,3949299⟩,
  ⟨3677411,3949241⟩,
  ⟨3677349,3949182⟩,
  ⟨3677286,3949123⟩,
  ⟨3677223,3949065⟩,
  ⟨3677161,3949006⟩,
  ⟨3677098,3948948⟩,
  ⟨3677035,3948889⟩,
  ⟨3676972,3948831⟩,
  ⟨3676910,3948772⟩,
  ⟨3676847,3948714⟩,
  ⟨3676784,3948655⟩,
  ⟨3676722,3948597⟩,
  ⟨3676659,3948538⟩,
  ⟨3676596,3948480⟩,
  ⟨3676534,3948421⟩,
  ⟨3676471,3948363⟩,
  ⟨3676408,3948304⟩,
  ⟨3676346,3948246⟩,
  ⟨3676283,3948187⟩
]

theorem screenA294200Block08160_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08160 screenA294200Boundary08192 screenA294200Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8160 screenA294200Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07680_07744 : List CellEndpoint := screenA294200Rows07680_07712++screenA294200Rows07712_07744
theorem screenA294200Block07680_07744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07680 screenA294200Boundary07744 screenA294200Rows07680_07744 :=
  screenA294200Block07680_07712.append screenA294200Block07712_07744

def screenA294200Rows07744_07808 : List CellEndpoint := screenA294200Rows07744_07776++screenA294200Rows07776_07808
theorem screenA294200Block07744_07808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07744 screenA294200Boundary07808 screenA294200Rows07744_07808 :=
  screenA294200Block07744_07776.append screenA294200Block07776_07808

def screenA294200Rows07680_07808 : List CellEndpoint := screenA294200Rows07680_07744++screenA294200Rows07744_07808
theorem screenA294200Block07680_07808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07680 screenA294200Boundary07808 screenA294200Rows07680_07808 :=
  screenA294200Block07680_07744.append screenA294200Block07744_07808

def screenA294200Rows07808_07872 : List CellEndpoint := screenA294200Rows07808_07840++screenA294200Rows07840_07872
theorem screenA294200Block07808_07872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07808 screenA294200Boundary07872 screenA294200Rows07808_07872 :=
  screenA294200Block07808_07840.append screenA294200Block07840_07872

def screenA294200Rows07872_07936 : List CellEndpoint := screenA294200Rows07872_07904++screenA294200Rows07904_07936
theorem screenA294200Block07872_07936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07872 screenA294200Boundary07936 screenA294200Rows07872_07936 :=
  screenA294200Block07872_07904.append screenA294200Block07904_07936

def screenA294200Rows07808_07936 : List CellEndpoint := screenA294200Rows07808_07872++screenA294200Rows07872_07936
theorem screenA294200Block07808_07936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07808 screenA294200Boundary07936 screenA294200Rows07808_07936 :=
  screenA294200Block07808_07872.append screenA294200Block07872_07936

def screenA294200Rows07680_07936 : List CellEndpoint := screenA294200Rows07680_07808++screenA294200Rows07808_07936
theorem screenA294200Block07680_07936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07680 screenA294200Boundary07936 screenA294200Rows07680_07936 :=
  screenA294200Block07680_07808.append screenA294200Block07808_07936

def screenA294200Rows07936_08000 : List CellEndpoint := screenA294200Rows07936_07968++screenA294200Rows07968_08000
theorem screenA294200Block07936_08000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07936 screenA294200Boundary08000 screenA294200Rows07936_08000 :=
  screenA294200Block07936_07968.append screenA294200Block07968_08000

def screenA294200Rows08000_08064 : List CellEndpoint := screenA294200Rows08000_08032++screenA294200Rows08032_08064
theorem screenA294200Block08000_08064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08000 screenA294200Boundary08064 screenA294200Rows08000_08064 :=
  screenA294200Block08000_08032.append screenA294200Block08032_08064

def screenA294200Rows07936_08064 : List CellEndpoint := screenA294200Rows07936_08000++screenA294200Rows08000_08064
theorem screenA294200Block07936_08064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07936 screenA294200Boundary08064 screenA294200Rows07936_08064 :=
  screenA294200Block07936_08000.append screenA294200Block08000_08064

def screenA294200Rows08064_08128 : List CellEndpoint := screenA294200Rows08064_08096++screenA294200Rows08096_08128
theorem screenA294200Block08064_08128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08064 screenA294200Boundary08128 screenA294200Rows08064_08128 :=
  screenA294200Block08064_08096.append screenA294200Block08096_08128

def screenA294200Rows08128_08192 : List CellEndpoint := screenA294200Rows08128_08160++screenA294200Rows08160_08192
theorem screenA294200Block08128_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08128 screenA294200Boundary08192 screenA294200Rows08128_08192 :=
  screenA294200Block08128_08160.append screenA294200Block08160_08192

def screenA294200Rows08064_08192 : List CellEndpoint := screenA294200Rows08064_08128++screenA294200Rows08128_08192
theorem screenA294200Block08064_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08064 screenA294200Boundary08192 screenA294200Rows08064_08192 :=
  screenA294200Block08064_08128.append screenA294200Block08128_08192

def screenA294200Rows07936_08192 : List CellEndpoint := screenA294200Rows07936_08064++screenA294200Rows08064_08192
theorem screenA294200Block07936_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07936 screenA294200Boundary08192 screenA294200Rows07936_08192 :=
  screenA294200Block07936_08064.append screenA294200Block08064_08192

def screenA294200Rows07680_08192 : List CellEndpoint := screenA294200Rows07680_07936++screenA294200Rows07936_08192
theorem screenA294200Block07680_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07680 screenA294200Boundary08192 screenA294200Rows07680_08192 :=
  screenA294200Block07680_07936.append screenA294200Block07936_08192

end V8.RealModel.ScreenGrid
