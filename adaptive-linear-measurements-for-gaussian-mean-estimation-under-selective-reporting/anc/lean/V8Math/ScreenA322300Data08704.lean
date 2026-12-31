import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows08704_08736 : List CellEndpoint := [
  ⟨3671241,3943801⟩,
  ⟨3671181,3943746⟩,
  ⟨3671122,3943691⟩,
  ⟨3671063,3943636⟩,
  ⟨3671004,3943581⟩,
  ⟨3670945,3943525⟩,
  ⟨3670885,3943470⟩,
  ⟨3670826,3943415⟩,
  ⟨3670767,3943360⟩,
  ⟨3670708,3943305⟩,
  ⟨3670649,3943250⟩,
  ⟨3670589,3943195⟩,
  ⟨3670530,3943140⟩,
  ⟨3670471,3943085⟩,
  ⟨3670412,3943030⟩,
  ⟨3670353,3942975⟩,
  ⟨3670294,3942920⟩,
  ⟨3670235,3942865⟩,
  ⟨3670176,3942810⟩,
  ⟨3670116,3942755⟩,
  ⟨3670057,3942700⟩,
  ⟨3669998,3942645⟩,
  ⟨3669939,3942590⟩,
  ⟨3669880,3942536⟩,
  ⟨3669821,3942481⟩,
  ⟨3669762,3942426⟩,
  ⟨3669703,3942371⟩,
  ⟨3669644,3942316⟩,
  ⟨3669585,3942261⟩,
  ⟨3669526,3942206⟩,
  ⟨3669467,3942151⟩,
  ⟨3669408,3942096⟩
]

theorem screenA322300Block08704_08736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08704 screenA322300Boundary08736 screenA322300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8704 screenA322300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08736_08768 : List CellEndpoint := [
  ⟨3669348,3942041⟩,
  ⟨3669289,3941986⟩,
  ⟨3669230,3941931⟩,
  ⟨3669171,3941877⟩,
  ⟨3669112,3941822⟩,
  ⟨3669053,3941767⟩,
  ⟨3668994,3941712⟩,
  ⟨3668935,3941657⟩,
  ⟨3668876,3941602⟩,
  ⟨3668817,3941547⟩,
  ⟨3668758,3941493⟩,
  ⟨3668699,3941438⟩,
  ⟨3668640,3941383⟩,
  ⟨3668581,3941328⟩,
  ⟨3668522,3941273⟩,
  ⟨3668464,3941218⟩,
  ⟨3668405,3941164⟩,
  ⟨3668346,3941109⟩,
  ⟨3668287,3941054⟩,
  ⟨3668228,3940999⟩,
  ⟨3668169,3940944⟩,
  ⟨3668110,3940890⟩,
  ⟨3668051,3940835⟩,
  ⟨3667992,3940780⟩,
  ⟨3667933,3940725⟩,
  ⟨3667874,3940671⟩,
  ⟨3667815,3940616⟩,
  ⟨3667757,3940561⟩,
  ⟨3667698,3940506⟩,
  ⟨3667639,3940452⟩,
  ⟨3667580,3940397⟩,
  ⟨3667521,3940342⟩
]

theorem screenA322300Block08736_08768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08736 screenA322300Boundary08768 screenA322300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8736 screenA322300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08768_08800 : List CellEndpoint := [
  ⟨3667462,3940287⟩,
  ⟨3667403,3940233⟩,
  ⟨3667344,3940178⟩,
  ⟨3667286,3940123⟩,
  ⟨3667227,3940069⟩,
  ⟨3667168,3940014⟩,
  ⟨3667109,3939959⟩,
  ⟨3667050,3939905⟩,
  ⟨3666991,3939850⟩,
  ⟨3666933,3939795⟩,
  ⟨3666874,3939741⟩,
  ⟨3666815,3939686⟩,
  ⟨3666756,3939631⟩,
  ⟨3666697,3939577⟩,
  ⟨3666639,3939522⟩,
  ⟨3666580,3939467⟩,
  ⟨3666521,3939413⟩,
  ⟨3666462,3939358⟩,
  ⟨3666404,3939303⟩,
  ⟨3666345,3939249⟩,
  ⟨3666286,3939194⟩,
  ⟨3666227,3939140⟩,
  ⟨3666169,3939085⟩,
  ⟨3666110,3939030⟩,
  ⟨3666051,3938976⟩,
  ⟨3665992,3938921⟩,
  ⟨3665934,3938867⟩,
  ⟨3665875,3938812⟩,
  ⟨3665816,3938758⟩,
  ⟨3665758,3938703⟩,
  ⟨3665699,3938648⟩,
  ⟨3665640,3938594⟩
]

theorem screenA322300Block08768_08800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08768 screenA322300Boundary08800 screenA322300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8768 screenA322300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08800_08832 : List CellEndpoint := [
  ⟨3665582,3938539⟩,
  ⟨3665523,3938485⟩,
  ⟨3665464,3938430⟩,
  ⟨3665406,3938376⟩,
  ⟨3665347,3938321⟩,
  ⟨3665288,3938267⟩,
  ⟨3665230,3938212⟩,
  ⟨3665171,3938158⟩,
  ⟨3665112,3938103⟩,
  ⟨3665054,3938049⟩,
  ⟨3664995,3937994⟩,
  ⟨3664936,3937940⟩,
  ⟨3664878,3937885⟩,
  ⟨3664819,3937831⟩,
  ⟨3664761,3937776⟩,
  ⟨3664702,3937722⟩,
  ⟨3664643,3937667⟩,
  ⟨3664585,3937613⟩,
  ⟨3664526,3937558⟩,
  ⟨3664468,3937504⟩,
  ⟨3664409,3937450⟩,
  ⟨3664351,3937395⟩,
  ⟨3664292,3937341⟩,
  ⟨3664233,3937286⟩,
  ⟨3664175,3937232⟩,
  ⟨3664116,3937178⟩,
  ⟨3664058,3937123⟩,
  ⟨3663999,3937069⟩,
  ⟨3663941,3937014⟩,
  ⟨3663882,3936960⟩,
  ⟨3663824,3936906⟩,
  ⟨3663765,3936851⟩
]

theorem screenA322300Block08800_08832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08800 screenA322300Boundary08832 screenA322300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8800 screenA322300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08832_08864 : List CellEndpoint := [
  ⟨3663707,3936797⟩,
  ⟨3663648,3936742⟩,
  ⟨3663590,3936688⟩,
  ⟨3663531,3936634⟩,
  ⟨3663473,3936579⟩,
  ⟨3663414,3936525⟩,
  ⟨3663356,3936471⟩,
  ⟨3663297,3936416⟩,
  ⟨3663239,3936362⟩,
  ⟨3663180,3936308⟩,
  ⟨3663122,3936253⟩,
  ⟨3663063,3936199⟩,
  ⟨3663005,3936145⟩,
  ⟨3662947,3936091⟩,
  ⟨3662888,3936036⟩,
  ⟨3662830,3935982⟩,
  ⟨3662771,3935928⟩,
  ⟨3662713,3935873⟩,
  ⟨3662654,3935819⟩,
  ⟨3662596,3935765⟩,
  ⟨3662538,3935711⟩,
  ⟨3662479,3935656⟩,
  ⟨3662421,3935602⟩,
  ⟨3662363,3935548⟩,
  ⟨3662304,3935494⟩,
  ⟨3662246,3935439⟩,
  ⟨3662187,3935385⟩,
  ⟨3662129,3935331⟩,
  ⟨3662071,3935277⟩,
  ⟨3662012,3935223⟩,
  ⟨3661954,3935168⟩,
  ⟨3661896,3935114⟩
]

theorem screenA322300Block08832_08864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08832 screenA322300Boundary08864 screenA322300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8832 screenA322300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08864_08896 : List CellEndpoint := [
  ⟨3661837,3935060⟩,
  ⟨3661779,3935006⟩,
  ⟨3661721,3934952⟩,
  ⟨3661662,3934897⟩,
  ⟨3661604,3934843⟩,
  ⟨3661546,3934789⟩,
  ⟨3661488,3934735⟩,
  ⟨3661429,3934681⟩,
  ⟨3661371,3934627⟩,
  ⟨3661313,3934572⟩,
  ⟨3661254,3934518⟩,
  ⟨3661196,3934464⟩,
  ⟨3661138,3934410⟩,
  ⟨3661080,3934356⟩,
  ⟨3661021,3934302⟩,
  ⟨3660963,3934248⟩,
  ⟨3660905,3934194⟩,
  ⟨3660847,3934140⟩,
  ⟨3660788,3934085⟩,
  ⟨3660730,3934031⟩,
  ⟨3660672,3933977⟩,
  ⟨3660614,3933923⟩,
  ⟨3660555,3933869⟩,
  ⟨3660497,3933815⟩,
  ⟨3660439,3933761⟩,
  ⟨3660381,3933707⟩,
  ⟨3660323,3933653⟩,
  ⟨3660265,3933599⟩,
  ⟨3660206,3933545⟩,
  ⟨3660148,3933491⟩,
  ⟨3660090,3933437⟩,
  ⟨3660032,3933383⟩
]

theorem screenA322300Block08864_08896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08864 screenA322300Boundary08896 screenA322300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8864 screenA322300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08896_08928 : List CellEndpoint := [
  ⟨3659974,3933329⟩,
  ⟨3659916,3933275⟩,
  ⟨3659857,3933221⟩,
  ⟨3659799,3933167⟩,
  ⟨3659741,3933113⟩,
  ⟨3659683,3933059⟩,
  ⟨3659625,3933005⟩,
  ⟨3659567,3932951⟩,
  ⟨3659509,3932897⟩,
  ⟨3659451,3932843⟩,
  ⟨3659392,3932789⟩,
  ⟨3659334,3932735⟩,
  ⟨3659276,3932681⟩,
  ⟨3659218,3932627⟩,
  ⟨3659160,3932573⟩,
  ⟨3659102,3932519⟩,
  ⟨3659044,3932465⟩,
  ⟨3658986,3932411⟩,
  ⟨3658928,3932357⟩,
  ⟨3658870,3932303⟩,
  ⟨3658812,3932249⟩,
  ⟨3658754,3932196⟩,
  ⟨3658696,3932142⟩,
  ⟨3658638,3932088⟩,
  ⟨3658580,3932034⟩,
  ⟨3658522,3931980⟩,
  ⟨3658464,3931926⟩,
  ⟨3658406,3931872⟩,
  ⟨3658348,3931818⟩,
  ⟨3658290,3931764⟩,
  ⟨3658232,3931711⟩,
  ⟨3658174,3931657⟩
]

theorem screenA322300Block08896_08928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08896 screenA322300Boundary08928 screenA322300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8896 screenA322300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08928_08960 : List CellEndpoint := [
  ⟨3658116,3931603⟩,
  ⟨3658058,3931549⟩,
  ⟨3658000,3931495⟩,
  ⟨3657942,3931441⟩,
  ⟨3657884,3931388⟩,
  ⟨3657826,3931334⟩,
  ⟨3657768,3931280⟩,
  ⟨3657710,3931226⟩,
  ⟨3657652,3931172⟩,
  ⟨3657594,3931119⟩,
  ⟨3657536,3931065⟩,
  ⟨3657478,3931011⟩,
  ⟨3657420,3930957⟩,
  ⟨3657362,3930903⟩,
  ⟨3657304,3930850⟩,
  ⟨3657247,3930796⟩,
  ⟨3657189,3930742⟩,
  ⟨3657131,3930688⟩,
  ⟨3657073,3930635⟩,
  ⟨3657015,3930581⟩,
  ⟨3656957,3930527⟩,
  ⟨3656899,3930473⟩,
  ⟨3656841,3930420⟩,
  ⟨3656784,3930366⟩,
  ⟨3656726,3930312⟩,
  ⟨3656668,3930258⟩,
  ⟨3656610,3930205⟩,
  ⟨3656552,3930151⟩,
  ⟨3656494,3930097⟩,
  ⟨3656436,3930044⟩,
  ⟨3656379,3929990⟩,
  ⟨3656321,3929936⟩
]

theorem screenA322300Block08928_08960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08928 screenA322300Boundary08960 screenA322300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8928 screenA322300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08960_08992 : List CellEndpoint := [
  ⟨3656263,3929883⟩,
  ⟨3656205,3929829⟩,
  ⟨3656147,3929775⟩,
  ⟨3656090,3929722⟩,
  ⟨3656032,3929668⟩,
  ⟨3655974,3929614⟩,
  ⟨3655916,3929561⟩,
  ⟨3655858,3929507⟩,
  ⟨3655801,3929453⟩,
  ⟨3655743,3929400⟩,
  ⟨3655685,3929346⟩,
  ⟨3655627,3929293⟩,
  ⟨3655570,3929239⟩,
  ⟨3655512,3929185⟩,
  ⟨3655454,3929132⟩,
  ⟨3655396,3929078⟩,
  ⟨3655339,3929025⟩,
  ⟨3655281,3928971⟩,
  ⟨3655223,3928917⟩,
  ⟨3655166,3928864⟩,
  ⟨3655108,3928810⟩,
  ⟨3655050,3928757⟩,
  ⟨3654993,3928703⟩,
  ⟨3654935,3928650⟩,
  ⟨3654877,3928596⟩,
  ⟨3654819,3928543⟩,
  ⟨3654762,3928489⟩,
  ⟨3654704,3928435⟩,
  ⟨3654646,3928382⟩,
  ⟨3654589,3928328⟩,
  ⟨3654531,3928275⟩,
  ⟨3654474,3928221⟩
]

theorem screenA322300Block08960_08992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08960 screenA322300Boundary08992 screenA322300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8960 screenA322300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08992_09024 : List CellEndpoint := [
  ⟨3654416,3928168⟩,
  ⟨3654358,3928114⟩,
  ⟨3654301,3928061⟩,
  ⟨3654243,3928007⟩,
  ⟨3654185,3927954⟩,
  ⟨3654128,3927900⟩,
  ⟨3654070,3927847⟩,
  ⟨3654013,3927793⟩,
  ⟨3653955,3927740⟩,
  ⟨3653897,3927687⟩,
  ⟨3653840,3927633⟩,
  ⟨3653782,3927580⟩,
  ⟨3653725,3927526⟩,
  ⟨3653667,3927473⟩,
  ⟨3653609,3927419⟩,
  ⟨3653552,3927366⟩,
  ⟨3653494,3927312⟩,
  ⟨3653437,3927259⟩,
  ⟨3653379,3927206⟩,
  ⟨3653322,3927152⟩,
  ⟨3653264,3927099⟩,
  ⟨3653207,3927045⟩,
  ⟨3653149,3926992⟩,
  ⟨3653092,3926939⟩,
  ⟨3653034,3926885⟩,
  ⟨3652977,3926832⟩,
  ⟨3652919,3926779⟩,
  ⟨3652862,3926725⟩,
  ⟨3652804,3926672⟩,
  ⟨3652747,3926618⟩,
  ⟨3652689,3926565⟩,
  ⟨3652632,3926512⟩
]

theorem screenA322300Block08992_09024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08992 screenA322300Boundary09024 screenA322300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8992 screenA322300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09024_09056 : List CellEndpoint := [
  ⟨3652574,3926458⟩,
  ⟨3652517,3926405⟩,
  ⟨3652459,3926352⟩,
  ⟨3652402,3926298⟩,
  ⟨3652344,3926245⟩,
  ⟨3652287,3926192⟩,
  ⟨3652230,3926139⟩,
  ⟨3652172,3926085⟩,
  ⟨3652115,3926032⟩,
  ⟨3652057,3925979⟩,
  ⟨3652000,3925925⟩,
  ⟨3651942,3925872⟩,
  ⟨3651885,3925819⟩,
  ⟨3651828,3925766⟩,
  ⟨3651770,3925712⟩,
  ⟨3651713,3925659⟩,
  ⟨3651655,3925606⟩,
  ⟨3651598,3925553⟩,
  ⟨3651541,3925499⟩,
  ⟨3651483,3925446⟩,
  ⟨3651426,3925393⟩,
  ⟨3651369,3925340⟩,
  ⟨3651311,3925286⟩,
  ⟨3651254,3925233⟩,
  ⟨3651197,3925180⟩,
  ⟨3651139,3925127⟩,
  ⟨3651082,3925074⟩,
  ⟨3651025,3925020⟩,
  ⟨3650967,3924967⟩,
  ⟨3650910,3924914⟩,
  ⟨3650853,3924861⟩,
  ⟨3650795,3924808⟩
]

theorem screenA322300Block09024_09056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09024 screenA322300Boundary09056 screenA322300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9024 screenA322300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09056_09088 : List CellEndpoint := [
  ⟨3650738,3924754⟩,
  ⟨3650681,3924701⟩,
  ⟨3650623,3924648⟩,
  ⟨3650566,3924595⟩,
  ⟨3650509,3924542⟩,
  ⟨3650452,3924489⟩,
  ⟨3650394,3924436⟩,
  ⟨3650337,3924382⟩,
  ⟨3650280,3924329⟩,
  ⟨3650222,3924276⟩,
  ⟨3650165,3924223⟩,
  ⟨3650108,3924170⟩,
  ⟨3650051,3924117⟩,
  ⟨3649994,3924064⟩,
  ⟨3649936,3924011⟩,
  ⟨3649879,3923958⟩,
  ⟨3649822,3923904⟩,
  ⟨3649765,3923851⟩,
  ⟨3649707,3923798⟩,
  ⟨3649650,3923745⟩,
  ⟨3649593,3923692⟩,
  ⟨3649536,3923639⟩,
  ⟨3649479,3923586⟩,
  ⟨3649421,3923533⟩,
  ⟨3649364,3923480⟩,
  ⟨3649307,3923427⟩,
  ⟨3649250,3923374⟩,
  ⟨3649193,3923321⟩,
  ⟨3649136,3923268⟩,
  ⟨3649078,3923215⟩,
  ⟨3649021,3923162⟩,
  ⟨3648964,3923109⟩
]

theorem screenA322300Block09056_09088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09056 screenA322300Boundary09088 screenA322300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9056 screenA322300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09088_09120 : List CellEndpoint := [
  ⟨3648907,3923056⟩,
  ⟨3648850,3923003⟩,
  ⟨3648793,3922950⟩,
  ⟨3648736,3922897⟩,
  ⟨3648679,3922844⟩,
  ⟨3648622,3922791⟩,
  ⟨3648564,3922738⟩,
  ⟨3648507,3922685⟩,
  ⟨3648450,3922632⟩,
  ⟨3648393,3922579⟩,
  ⟨3648336,3922526⟩,
  ⟨3648279,3922473⟩,
  ⟨3648222,3922420⟩,
  ⟨3648165,3922367⟩,
  ⟨3648108,3922314⟩,
  ⟨3648051,3922261⟩,
  ⟨3647994,3922208⟩,
  ⟨3647937,3922156⟩,
  ⟨3647880,3922103⟩,
  ⟨3647822,3922050⟩,
  ⟨3647765,3921997⟩,
  ⟨3647708,3921944⟩,
  ⟨3647651,3921891⟩,
  ⟨3647594,3921838⟩,
  ⟨3647537,3921785⟩,
  ⟨3647480,3921732⟩,
  ⟨3647423,3921680⟩,
  ⟨3647366,3921627⟩,
  ⟨3647309,3921574⟩,
  ⟨3647252,3921521⟩,
  ⟨3647195,3921468⟩,
  ⟨3647138,3921415⟩
]

theorem screenA322300Block09088_09120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09088 screenA322300Boundary09120 screenA322300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9088 screenA322300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09120_09152 : List CellEndpoint := [
  ⟨3647081,3921362⟩,
  ⟨3647024,3921310⟩,
  ⟨3646968,3921257⟩,
  ⟨3646911,3921204⟩,
  ⟨3646854,3921151⟩,
  ⟨3646797,3921098⟩,
  ⟨3646740,3921046⟩,
  ⟨3646683,3920993⟩,
  ⟨3646626,3920940⟩,
  ⟨3646569,3920887⟩,
  ⟨3646512,3920834⟩,
  ⟨3646455,3920782⟩,
  ⟨3646398,3920729⟩,
  ⟨3646341,3920676⟩,
  ⟨3646284,3920623⟩,
  ⟨3646228,3920571⟩,
  ⟨3646171,3920518⟩,
  ⟨3646114,3920465⟩,
  ⟨3646057,3920412⟩,
  ⟨3646000,3920360⟩,
  ⟨3645943,3920307⟩,
  ⟨3645886,3920254⟩,
  ⟨3645829,3920201⟩,
  ⟨3645773,3920149⟩,
  ⟨3645716,3920096⟩,
  ⟨3645659,3920043⟩,
  ⟨3645602,3919991⟩,
  ⟨3645545,3919938⟩,
  ⟨3645488,3919885⟩,
  ⟨3645432,3919832⟩,
  ⟨3645375,3919780⟩,
  ⟨3645318,3919727⟩
]

theorem screenA322300Block09120_09152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09120 screenA322300Boundary09152 screenA322300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9120 screenA322300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09152_09184 : List CellEndpoint := [
  ⟨3645261,3919674⟩,
  ⟨3645204,3919622⟩,
  ⟨3645148,3919569⟩,
  ⟨3645091,3919516⟩,
  ⟨3645034,3919464⟩,
  ⟨3644977,3919411⟩,
  ⟨3644921,3919359⟩,
  ⟨3644864,3919306⟩,
  ⟨3644807,3919253⟩,
  ⟨3644750,3919201⟩,
  ⟨3644693,3919148⟩,
  ⟨3644637,3919095⟩,
  ⟨3644580,3919043⟩,
  ⟨3644523,3918990⟩,
  ⟨3644466,3918938⟩,
  ⟨3644410,3918885⟩,
  ⟨3644353,3918832⟩,
  ⟨3644296,3918780⟩,
  ⟨3644240,3918727⟩,
  ⟨3644183,3918675⟩,
  ⟨3644126,3918622⟩,
  ⟨3644069,3918569⟩,
  ⟨3644013,3918517⟩,
  ⟨3643956,3918464⟩,
  ⟨3643899,3918412⟩,
  ⟨3643843,3918359⟩,
  ⟨3643786,3918307⟩,
  ⟨3643729,3918254⟩,
  ⟨3643673,3918202⟩,
  ⟨3643616,3918149⟩,
  ⟨3643559,3918097⟩,
  ⟨3643503,3918044⟩
]

theorem screenA322300Block09152_09184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09152 screenA322300Boundary09184 screenA322300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9152 screenA322300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09184_09216 : List CellEndpoint := [
  ⟨3643446,3917992⟩,
  ⟨3643389,3917939⟩,
  ⟨3643333,3917887⟩,
  ⟨3643276,3917834⟩,
  ⟨3643220,3917782⟩,
  ⟨3643163,3917729⟩,
  ⟨3643106,3917677⟩,
  ⟨3643050,3917624⟩,
  ⟨3642993,3917572⟩,
  ⟨3642937,3917519⟩,
  ⟨3642880,3917467⟩,
  ⟨3642823,3917414⟩,
  ⟨3642767,3917362⟩,
  ⟨3642710,3917309⟩,
  ⟨3642654,3917257⟩,
  ⟨3642597,3917205⟩,
  ⟨3642541,3917152⟩,
  ⟨3642484,3917100⟩,
  ⟨3642427,3917047⟩,
  ⟨3642371,3916995⟩,
  ⟨3642314,3916943⟩,
  ⟨3642258,3916890⟩,
  ⟨3642201,3916838⟩,
  ⟨3642145,3916785⟩,
  ⟨3642088,3916733⟩,
  ⟨3642032,3916681⟩,
  ⟨3641975,3916628⟩,
  ⟨3641919,3916576⟩,
  ⟨3641862,3916523⟩,
  ⟨3641806,3916471⟩,
  ⟨3641749,3916419⟩,
  ⟨3641693,3916366⟩
]

theorem screenA322300Block09184_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09184 screenA322300Boundary09216 screenA322300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9184 screenA322300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08704_08768 : List CellEndpoint := screenA322300Rows08704_08736++screenA322300Rows08736_08768
theorem screenA322300Block08704_08768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08704 screenA322300Boundary08768 screenA322300Rows08704_08768 :=
  screenA322300Block08704_08736.append screenA322300Block08736_08768

def screenA322300Rows08768_08832 : List CellEndpoint := screenA322300Rows08768_08800++screenA322300Rows08800_08832
theorem screenA322300Block08768_08832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08768 screenA322300Boundary08832 screenA322300Rows08768_08832 :=
  screenA322300Block08768_08800.append screenA322300Block08800_08832

def screenA322300Rows08704_08832 : List CellEndpoint := screenA322300Rows08704_08768++screenA322300Rows08768_08832
theorem screenA322300Block08704_08832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08704 screenA322300Boundary08832 screenA322300Rows08704_08832 :=
  screenA322300Block08704_08768.append screenA322300Block08768_08832

def screenA322300Rows08832_08896 : List CellEndpoint := screenA322300Rows08832_08864++screenA322300Rows08864_08896
theorem screenA322300Block08832_08896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08832 screenA322300Boundary08896 screenA322300Rows08832_08896 :=
  screenA322300Block08832_08864.append screenA322300Block08864_08896

def screenA322300Rows08896_08960 : List CellEndpoint := screenA322300Rows08896_08928++screenA322300Rows08928_08960
theorem screenA322300Block08896_08960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08896 screenA322300Boundary08960 screenA322300Rows08896_08960 :=
  screenA322300Block08896_08928.append screenA322300Block08928_08960

def screenA322300Rows08832_08960 : List CellEndpoint := screenA322300Rows08832_08896++screenA322300Rows08896_08960
theorem screenA322300Block08832_08960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08832 screenA322300Boundary08960 screenA322300Rows08832_08960 :=
  screenA322300Block08832_08896.append screenA322300Block08896_08960

def screenA322300Rows08704_08960 : List CellEndpoint := screenA322300Rows08704_08832++screenA322300Rows08832_08960
theorem screenA322300Block08704_08960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08704 screenA322300Boundary08960 screenA322300Rows08704_08960 :=
  screenA322300Block08704_08832.append screenA322300Block08832_08960

def screenA322300Rows08960_09024 : List CellEndpoint := screenA322300Rows08960_08992++screenA322300Rows08992_09024
theorem screenA322300Block08960_09024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08960 screenA322300Boundary09024 screenA322300Rows08960_09024 :=
  screenA322300Block08960_08992.append screenA322300Block08992_09024

def screenA322300Rows09024_09088 : List CellEndpoint := screenA322300Rows09024_09056++screenA322300Rows09056_09088
theorem screenA322300Block09024_09088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09024 screenA322300Boundary09088 screenA322300Rows09024_09088 :=
  screenA322300Block09024_09056.append screenA322300Block09056_09088

def screenA322300Rows08960_09088 : List CellEndpoint := screenA322300Rows08960_09024++screenA322300Rows09024_09088
theorem screenA322300Block08960_09088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08960 screenA322300Boundary09088 screenA322300Rows08960_09088 :=
  screenA322300Block08960_09024.append screenA322300Block09024_09088

def screenA322300Rows09088_09152 : List CellEndpoint := screenA322300Rows09088_09120++screenA322300Rows09120_09152
theorem screenA322300Block09088_09152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09088 screenA322300Boundary09152 screenA322300Rows09088_09152 :=
  screenA322300Block09088_09120.append screenA322300Block09120_09152

def screenA322300Rows09152_09216 : List CellEndpoint := screenA322300Rows09152_09184++screenA322300Rows09184_09216
theorem screenA322300Block09152_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09152 screenA322300Boundary09216 screenA322300Rows09152_09216 :=
  screenA322300Block09152_09184.append screenA322300Block09184_09216

def screenA322300Rows09088_09216 : List CellEndpoint := screenA322300Rows09088_09152++screenA322300Rows09152_09216
theorem screenA322300Block09088_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09088 screenA322300Boundary09216 screenA322300Rows09088_09216 :=
  screenA322300Block09088_09152.append screenA322300Block09152_09216

def screenA322300Rows08960_09216 : List CellEndpoint := screenA322300Rows08960_09088++screenA322300Rows09088_09216
theorem screenA322300Block08960_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08960 screenA322300Boundary09216 screenA322300Rows08960_09216 :=
  screenA322300Block08960_09088.append screenA322300Block09088_09216

def screenA322300Rows08704_09216 : List CellEndpoint := screenA322300Rows08704_08960++screenA322300Rows08960_09216
theorem screenA322300Block08704_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08704 screenA322300Boundary09216 screenA322300Rows08704_09216 :=
  screenA322300Block08704_08960.append screenA322300Block08960_09216

end V8.RealModel.ScreenGrid
