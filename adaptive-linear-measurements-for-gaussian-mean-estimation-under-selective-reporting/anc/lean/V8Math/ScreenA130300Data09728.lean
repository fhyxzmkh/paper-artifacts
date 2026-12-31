import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows09728_09760 : List CellEndpoint := [
  ⟨3356150,3651537⟩,
  ⟨3356092,3651485⟩,
  ⟨3356034,3651432⟩,
  ⟨3355976,3651379⟩,
  ⟨3355918,3651326⟩,
  ⟨3355860,3651274⟩,
  ⟨3355802,3651221⟩,
  ⟨3355744,3651168⟩,
  ⟨3355686,3651115⟩,
  ⟨3355627,3651063⟩,
  ⟨3355569,3651010⟩,
  ⟨3355511,3650957⟩,
  ⟨3355453,3650904⟩,
  ⟨3355395,3650852⟩,
  ⟨3355337,3650799⟩,
  ⟨3355279,3650746⟩,
  ⟨3355221,3650693⟩,
  ⟨3355163,3650641⟩,
  ⟨3355105,3650588⟩,
  ⟨3355047,3650535⟩,
  ⟨3354989,3650483⟩,
  ⟨3354931,3650430⟩,
  ⟨3354873,3650377⟩,
  ⟨3354815,3650325⟩,
  ⟨3354757,3650272⟩,
  ⟨3354699,3650219⟩,
  ⟨3354641,3650167⟩,
  ⟨3354584,3650114⟩,
  ⟨3354526,3650061⟩,
  ⟨3354468,3650009⟩,
  ⟨3354410,3649956⟩,
  ⟨3354352,3649903⟩
]

theorem screenA130300Block09728_09760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09728 screenA130300Boundary09760 screenA130300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9728 screenA130300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09760_09792 : List CellEndpoint := [
  ⟨3354294,3649851⟩,
  ⟨3354236,3649798⟩,
  ⟨3354178,3649745⟩,
  ⟨3354120,3649693⟩,
  ⟨3354062,3649640⟩,
  ⟨3354004,3649587⟩,
  ⟨3353946,3649535⟩,
  ⟨3353888,3649482⟩,
  ⟨3353830,3649430⟩,
  ⟨3353772,3649377⟩,
  ⟨3353715,3649324⟩,
  ⟨3353657,3649272⟩,
  ⟨3353599,3649219⟩,
  ⟨3353541,3649167⟩,
  ⟨3353483,3649114⟩,
  ⟨3353425,3649062⟩,
  ⟨3353367,3649009⟩,
  ⟨3353309,3648956⟩,
  ⟨3353252,3648904⟩,
  ⟨3353194,3648851⟩,
  ⟨3353136,3648799⟩,
  ⟨3353078,3648746⟩,
  ⟨3353020,3648694⟩,
  ⟨3352962,3648641⟩,
  ⟨3352905,3648589⟩,
  ⟨3352847,3648536⟩,
  ⟨3352789,3648484⟩,
  ⟨3352731,3648431⟩,
  ⟨3352673,3648379⟩,
  ⟨3352615,3648326⟩,
  ⟨3352558,3648274⟩,
  ⟨3352500,3648221⟩
]

theorem screenA130300Block09760_09792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09760 screenA130300Boundary09792 screenA130300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9760 screenA130300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09792_09824 : List CellEndpoint := [
  ⟨3352442,3648169⟩,
  ⟨3352384,3648116⟩,
  ⟨3352327,3648064⟩,
  ⟨3352269,3648011⟩,
  ⟨3352211,3647959⟩,
  ⟨3352153,3647906⟩,
  ⟨3352095,3647854⟩,
  ⟨3352038,3647801⟩,
  ⟨3351980,3647749⟩,
  ⟨3351922,3647696⟩,
  ⟨3351864,3647644⟩,
  ⟨3351807,3647592⟩,
  ⟨3351749,3647539⟩,
  ⟨3351691,3647487⟩,
  ⟨3351634,3647434⟩,
  ⟨3351576,3647382⟩,
  ⟨3351518,3647329⟩,
  ⟨3351460,3647277⟩,
  ⟨3351403,3647225⟩,
  ⟨3351345,3647172⟩,
  ⟨3351287,3647120⟩,
  ⟨3351230,3647067⟩,
  ⟨3351172,3647015⟩,
  ⟨3351114,3646963⟩,
  ⟨3351057,3646910⟩,
  ⟨3350999,3646858⟩,
  ⟨3350941,3646805⟩,
  ⟨3350884,3646753⟩,
  ⟨3350826,3646701⟩,
  ⟨3350768,3646648⟩,
  ⟨3350711,3646596⟩,
  ⟨3350653,3646544⟩
]

theorem screenA130300Block09792_09824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09792 screenA130300Boundary09824 screenA130300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9792 screenA130300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09824_09856 : List CellEndpoint := [
  ⟨3350595,3646491⟩,
  ⟨3350538,3646439⟩,
  ⟨3350480,3646387⟩,
  ⟨3350422,3646334⟩,
  ⟨3350365,3646282⟩,
  ⟨3350307,3646230⟩,
  ⟨3350250,3646177⟩,
  ⟨3350192,3646125⟩,
  ⟨3350134,3646073⟩,
  ⟨3350077,3646021⟩,
  ⟨3350019,3645968⟩,
  ⟨3349962,3645916⟩,
  ⟨3349904,3645864⟩,
  ⟨3349846,3645811⟩,
  ⟨3349789,3645759⟩,
  ⟨3349731,3645707⟩,
  ⟨3349674,3645655⟩,
  ⟨3349616,3645602⟩,
  ⟨3349559,3645550⟩,
  ⟨3349501,3645498⟩,
  ⟨3349444,3645446⟩,
  ⟨3349386,3645393⟩,
  ⟨3349329,3645341⟩,
  ⟨3349271,3645289⟩,
  ⟨3349213,3645237⟩,
  ⟨3349156,3645184⟩,
  ⟨3349098,3645132⟩,
  ⟨3349041,3645080⟩,
  ⟨3348983,3645028⟩,
  ⟨3348926,3644976⟩,
  ⟨3348868,3644923⟩,
  ⟨3348811,3644871⟩
]

theorem screenA130300Block09824_09856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09824 screenA130300Boundary09856 screenA130300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9824 screenA130300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09856_09888 : List CellEndpoint := [
  ⟨3348753,3644819⟩,
  ⟨3348696,3644767⟩,
  ⟨3348638,3644715⟩,
  ⟨3348581,3644662⟩,
  ⟨3348523,3644610⟩,
  ⟨3348466,3644558⟩,
  ⟨3348409,3644506⟩,
  ⟨3348351,3644454⟩,
  ⟨3348294,3644402⟩,
  ⟨3348236,3644349⟩,
  ⟨3348179,3644297⟩,
  ⟨3348121,3644245⟩,
  ⟨3348064,3644193⟩,
  ⟨3348006,3644141⟩,
  ⟨3347949,3644089⟩,
  ⟨3347892,3644037⟩,
  ⟨3347834,3643985⟩,
  ⟨3347777,3643932⟩,
  ⟨3347719,3643880⟩,
  ⟨3347662,3643828⟩,
  ⟨3347604,3643776⟩,
  ⟨3347547,3643724⟩,
  ⟨3347490,3643672⟩,
  ⟨3347432,3643620⟩,
  ⟨3347375,3643568⟩,
  ⟨3347317,3643516⟩,
  ⟨3347260,3643464⟩,
  ⟨3347203,3643412⟩,
  ⟨3347145,3643359⟩,
  ⟨3347088,3643307⟩,
  ⟨3347031,3643255⟩,
  ⟨3346973,3643203⟩
]

theorem screenA130300Block09856_09888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09856 screenA130300Boundary09888 screenA130300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9856 screenA130300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09888_09920 : List CellEndpoint := [
  ⟨3346916,3643151⟩,
  ⟨3346859,3643099⟩,
  ⟨3346801,3643047⟩,
  ⟨3346744,3642995⟩,
  ⟨3346686,3642943⟩,
  ⟨3346629,3642891⟩,
  ⟨3346572,3642839⟩,
  ⟨3346515,3642787⟩,
  ⟨3346457,3642735⟩,
  ⟨3346400,3642683⟩,
  ⟨3346343,3642631⟩,
  ⟨3346285,3642579⟩,
  ⟨3346228,3642527⟩,
  ⟨3346171,3642475⟩,
  ⟨3346113,3642423⟩,
  ⟨3346056,3642371⟩,
  ⟨3345999,3642319⟩,
  ⟨3345942,3642267⟩,
  ⟨3345884,3642215⟩,
  ⟨3345827,3642163⟩,
  ⟨3345770,3642111⟩,
  ⟨3345713,3642059⟩,
  ⟨3345655,3642007⟩,
  ⟨3345598,3641956⟩,
  ⟨3345541,3641904⟩,
  ⟨3345484,3641852⟩,
  ⟨3345426,3641800⟩,
  ⟨3345369,3641748⟩,
  ⟨3345312,3641696⟩,
  ⟨3345255,3641644⟩,
  ⟨3345197,3641592⟩,
  ⟨3345140,3641540⟩
]

theorem screenA130300Block09888_09920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09888 screenA130300Boundary09920 screenA130300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9888 screenA130300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09920_09952 : List CellEndpoint := [
  ⟨3345083,3641488⟩,
  ⟨3345026,3641436⟩,
  ⟨3344969,3641385⟩,
  ⟨3344911,3641333⟩,
  ⟨3344854,3641281⟩,
  ⟨3344797,3641229⟩,
  ⟨3344740,3641177⟩,
  ⟨3344683,3641125⟩,
  ⟨3344626,3641073⟩,
  ⟨3344568,3641021⟩,
  ⟨3344511,3640970⟩,
  ⟨3344454,3640918⟩,
  ⟨3344397,3640866⟩,
  ⟨3344340,3640814⟩,
  ⟨3344283,3640762⟩,
  ⟨3344226,3640710⟩,
  ⟨3344168,3640659⟩,
  ⟨3344111,3640607⟩,
  ⟨3344054,3640555⟩,
  ⟨3343997,3640503⟩,
  ⟨3343940,3640451⟩,
  ⟨3343883,3640400⟩,
  ⟨3343826,3640348⟩,
  ⟨3343769,3640296⟩,
  ⟨3343712,3640244⟩,
  ⟨3343654,3640192⟩,
  ⟨3343597,3640141⟩,
  ⟨3343540,3640089⟩,
  ⟨3343483,3640037⟩,
  ⟨3343426,3639985⟩,
  ⟨3343369,3639934⟩,
  ⟨3343312,3639882⟩
]

theorem screenA130300Block09920_09952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09920 screenA130300Boundary09952 screenA130300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9920 screenA130300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09952_09984 : List CellEndpoint := [
  ⟨3343255,3639830⟩,
  ⟨3343198,3639778⟩,
  ⟨3343141,3639727⟩,
  ⟨3343084,3639675⟩,
  ⟨3343027,3639623⟩,
  ⟨3342970,3639571⟩,
  ⟨3342913,3639520⟩,
  ⟨3342856,3639468⟩,
  ⟨3342799,3639416⟩,
  ⟨3342742,3639364⟩,
  ⟨3342685,3639313⟩,
  ⟨3342628,3639261⟩,
  ⟨3342571,3639209⟩,
  ⟨3342514,3639158⟩,
  ⟨3342457,3639106⟩,
  ⟨3342400,3639054⟩,
  ⟨3342343,3639003⟩,
  ⟨3342286,3638951⟩,
  ⟨3342229,3638899⟩,
  ⟨3342172,3638848⟩,
  ⟨3342115,3638796⟩,
  ⟨3342058,3638744⟩,
  ⟨3342001,3638693⟩,
  ⟨3341944,3638641⟩,
  ⟨3341887,3638589⟩,
  ⟨3341830,3638538⟩,
  ⟨3341773,3638486⟩,
  ⟨3341716,3638434⟩,
  ⟨3341659,3638383⟩,
  ⟨3341602,3638331⟩,
  ⟨3341545,3638280⟩,
  ⟨3341488,3638228⟩
]

theorem screenA130300Block09952_09984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09952 screenA130300Boundary09984 screenA130300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9952 screenA130300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09984_10016 : List CellEndpoint := [
  ⟨3341431,3638176⟩,
  ⟨3341375,3638125⟩,
  ⟨3341318,3638073⟩,
  ⟨3341261,3638022⟩,
  ⟨3341204,3637970⟩,
  ⟨3341147,3637918⟩,
  ⟨3341090,3637867⟩,
  ⟨3341033,3637815⟩,
  ⟨3340976,3637764⟩,
  ⟨3340919,3637712⟩,
  ⟨3340863,3637661⟩,
  ⟨3340806,3637609⟩,
  ⟨3340749,3637557⟩,
  ⟨3340692,3637506⟩,
  ⟨3340635,3637454⟩,
  ⟨3340578,3637403⟩,
  ⟨3340521,3637351⟩,
  ⟨3340464,3637300⟩,
  ⟨3340408,3637248⟩,
  ⟨3340351,3637197⟩,
  ⟨3340294,3637145⟩,
  ⟨3340237,3637094⟩,
  ⟨3340180,3637042⟩,
  ⟨3340123,3636991⟩,
  ⟨3340067,3636939⟩,
  ⟨3340010,3636888⟩,
  ⟨3339953,3636836⟩,
  ⟨3339896,3636785⟩,
  ⟨3339839,3636733⟩,
  ⟨3339783,3636682⟩,
  ⟨3339726,3636630⟩,
  ⟨3339669,3636579⟩
]

theorem screenA130300Block09984_10016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09984 screenA130300Boundary10016 screenA130300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9984 screenA130300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10016_10048 : List CellEndpoint := [
  ⟨3339612,3636527⟩,
  ⟨3339556,3636476⟩,
  ⟨3339499,3636424⟩,
  ⟨3339442,3636373⟩,
  ⟨3339385,3636322⟩,
  ⟨3339328,3636270⟩,
  ⟨3339272,3636219⟩,
  ⟨3339215,3636167⟩,
  ⟨3339158,3636116⟩,
  ⟨3339101,3636064⟩,
  ⟨3339045,3636013⟩,
  ⟨3338988,3635962⟩,
  ⟨3338931,3635910⟩,
  ⟨3338875,3635859⟩,
  ⟨3338818,3635807⟩,
  ⟨3338761,3635756⟩,
  ⟨3338704,3635705⟩,
  ⟨3338648,3635653⟩,
  ⟨3338591,3635602⟩,
  ⟨3338534,3635550⟩,
  ⟨3338478,3635499⟩,
  ⟨3338421,3635448⟩,
  ⟨3338364,3635396⟩,
  ⟨3338308,3635345⟩,
  ⟨3338251,3635294⟩,
  ⟨3338194,3635242⟩,
  ⟨3338138,3635191⟩,
  ⟨3338081,3635140⟩,
  ⟨3338024,3635088⟩,
  ⟨3337968,3635037⟩,
  ⟨3337911,3634986⟩,
  ⟨3337854,3634934⟩
]

theorem screenA130300Block10016_10048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10016 screenA130300Boundary10048 screenA130300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10016 screenA130300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10048_10080 : List CellEndpoint := [
  ⟨3337798,3634883⟩,
  ⟨3337741,3634832⟩,
  ⟨3337685,3634780⟩,
  ⟨3337628,3634729⟩,
  ⟨3337571,3634678⟩,
  ⟨3337515,3634626⟩,
  ⟨3337458,3634575⟩,
  ⟨3337402,3634524⟩,
  ⟨3337345,3634473⟩,
  ⟨3337288,3634421⟩,
  ⟨3337232,3634370⟩,
  ⟨3337175,3634319⟩,
  ⟨3337119,3634268⟩,
  ⟨3337062,3634216⟩,
  ⟨3337005,3634165⟩,
  ⟨3336949,3634114⟩,
  ⟨3336892,3634062⟩,
  ⟨3336836,3634011⟩,
  ⟨3336779,3633960⟩,
  ⟨3336723,3633909⟩,
  ⟨3336666,3633858⟩,
  ⟨3336609,3633806⟩,
  ⟨3336553,3633755⟩,
  ⟨3336496,3633704⟩,
  ⟨3336440,3633653⟩,
  ⟨3336383,3633601⟩,
  ⟨3336327,3633550⟩,
  ⟨3336270,3633499⟩,
  ⟨3336214,3633448⟩,
  ⟨3336157,3633397⟩,
  ⟨3336101,3633345⟩,
  ⟨3336044,3633294⟩
]

theorem screenA130300Block10048_10080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10048 screenA130300Boundary10080 screenA130300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10048 screenA130300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10080_10112 : List CellEndpoint := [
  ⟨3335988,3633243⟩,
  ⟨3335931,3633192⟩,
  ⟨3335875,3633141⟩,
  ⟨3335818,3633090⟩,
  ⟨3335762,3633038⟩,
  ⟨3335705,3632987⟩,
  ⟨3335649,3632936⟩,
  ⟨3335592,3632885⟩,
  ⟨3335536,3632834⟩,
  ⟨3335480,3632783⟩,
  ⟨3335423,3632732⟩,
  ⟨3335367,3632681⟩,
  ⟨3335310,3632629⟩,
  ⟨3335254,3632578⟩,
  ⟨3335197,3632527⟩,
  ⟨3335141,3632476⟩,
  ⟨3335084,3632425⟩,
  ⟨3335028,3632374⟩,
  ⟨3334972,3632323⟩,
  ⟨3334915,3632272⟩,
  ⟨3334859,3632221⟩,
  ⟨3334802,3632169⟩,
  ⟨3334746,3632118⟩,
  ⟨3334690,3632067⟩,
  ⟨3334633,3632016⟩,
  ⟨3334577,3631965⟩,
  ⟨3334520,3631914⟩,
  ⟨3334464,3631863⟩,
  ⟨3334408,3631812⟩,
  ⟨3334351,3631761⟩,
  ⟨3334295,3631710⟩,
  ⟨3334239,3631659⟩
]

theorem screenA130300Block10080_10112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10080 screenA130300Boundary10112 screenA130300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10080 screenA130300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10112_10144 : List CellEndpoint := [
  ⟨3334182,3631608⟩,
  ⟨3334126,3631557⟩,
  ⟨3334070,3631506⟩,
  ⟨3334013,3631455⟩,
  ⟨3333957,3631404⟩,
  ⟨3333901,3631353⟩,
  ⟨3333844,3631302⟩,
  ⟨3333788,3631251⟩,
  ⟨3333732,3631200⟩,
  ⟨3333675,3631149⟩,
  ⟨3333619,3631098⟩,
  ⟨3333563,3631047⟩,
  ⟨3333506,3630996⟩,
  ⟨3333450,3630945⟩,
  ⟨3333394,3630894⟩,
  ⟨3333337,3630843⟩,
  ⟨3333281,3630792⟩,
  ⟨3333225,3630741⟩,
  ⟨3333169,3630690⟩,
  ⟨3333112,3630639⟩,
  ⟨3333056,3630588⟩,
  ⟨3333000,3630537⟩,
  ⟨3332944,3630486⟩,
  ⟨3332887,3630435⟩,
  ⟨3332831,3630384⟩,
  ⟨3332775,3630333⟩,
  ⟨3332719,3630283⟩,
  ⟨3332662,3630232⟩,
  ⟨3332606,3630181⟩,
  ⟨3332550,3630130⟩,
  ⟨3332494,3630079⟩,
  ⟨3332437,3630028⟩
]

theorem screenA130300Block10112_10144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10112 screenA130300Boundary10144 screenA130300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10112 screenA130300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10144_10176 : List CellEndpoint := [
  ⟨3332381,3629977⟩,
  ⟨3332325,3629926⟩,
  ⟨3332269,3629875⟩,
  ⟨3332213,3629824⟩,
  ⟨3332156,3629774⟩,
  ⟨3332100,3629723⟩,
  ⟨3332044,3629672⟩,
  ⟨3331988,3629621⟩,
  ⟨3331932,3629570⟩,
  ⟨3331875,3629519⟩,
  ⟨3331819,3629468⟩,
  ⟨3331763,3629418⟩,
  ⟨3331707,3629367⟩,
  ⟨3331651,3629316⟩,
  ⟨3331595,3629265⟩,
  ⟨3331538,3629214⟩,
  ⟨3331482,3629163⟩,
  ⟨3331426,3629113⟩,
  ⟨3331370,3629062⟩,
  ⟨3331314,3629011⟩,
  ⟨3331258,3628960⟩,
  ⟨3331202,3628909⟩,
  ⟨3331145,3628859⟩,
  ⟨3331089,3628808⟩,
  ⟨3331033,3628757⟩,
  ⟨3330977,3628706⟩,
  ⟨3330921,3628655⟩,
  ⟨3330865,3628605⟩,
  ⟨3330809,3628554⟩,
  ⟨3330753,3628503⟩,
  ⟨3330697,3628452⟩,
  ⟨3330641,3628402⟩
]

theorem screenA130300Block10144_10176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10144 screenA130300Boundary10176 screenA130300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10144 screenA130300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10176_10208 : List CellEndpoint := [
  ⟨3330584,3628351⟩,
  ⟨3330528,3628300⟩,
  ⟨3330472,3628249⟩,
  ⟨3330416,3628199⟩,
  ⟨3330360,3628148⟩,
  ⟨3330304,3628097⟩,
  ⟨3330248,3628046⟩,
  ⟨3330192,3627996⟩,
  ⟨3330136,3627945⟩,
  ⟨3330080,3627894⟩,
  ⟨3330024,3627844⟩,
  ⟨3329968,3627793⟩,
  ⟨3329912,3627742⟩,
  ⟨3329856,3627691⟩,
  ⟨3329800,3627641⟩,
  ⟨3329744,3627590⟩,
  ⟨3329688,3627539⟩,
  ⟨3329632,3627489⟩,
  ⟨3329576,3627438⟩,
  ⟨3329520,3627387⟩,
  ⟨3329464,3627337⟩,
  ⟨3329408,3627286⟩,
  ⟨3329352,3627235⟩,
  ⟨3329296,3627185⟩,
  ⟨3329240,3627134⟩,
  ⟨3329184,3627083⟩,
  ⟨3329128,3627033⟩,
  ⟨3329072,3626982⟩,
  ⟨3329016,3626931⟩,
  ⟨3328960,3626881⟩,
  ⟨3328904,3626830⟩,
  ⟨3328848,3626780⟩
]

theorem screenA130300Block10176_10208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10176 screenA130300Boundary10208 screenA130300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10176 screenA130300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10208_10240 : List CellEndpoint := [
  ⟨3328792,3626729⟩,
  ⟨3328736,3626678⟩,
  ⟨3328680,3626628⟩,
  ⟨3328624,3626577⟩,
  ⟨3328568,3626527⟩,
  ⟨3328512,3626476⟩,
  ⟨3328457,3626425⟩,
  ⟨3328401,3626375⟩,
  ⟨3328345,3626324⟩,
  ⟨3328289,3626274⟩,
  ⟨3328233,3626223⟩,
  ⟨3328177,3626173⟩,
  ⟨3328121,3626122⟩,
  ⟨3328065,3626071⟩,
  ⟨3328009,3626021⟩,
  ⟨3327953,3625970⟩,
  ⟨3327898,3625920⟩,
  ⟨3327842,3625869⟩,
  ⟨3327786,3625819⟩,
  ⟨3327730,3625768⟩,
  ⟨3327674,3625718⟩,
  ⟨3327618,3625667⟩,
  ⟨3327562,3625617⟩,
  ⟨3327507,3625566⟩,
  ⟨3327451,3625516⟩,
  ⟨3327395,3625465⟩,
  ⟨3327339,3625415⟩,
  ⟨3327283,3625364⟩,
  ⟨3327227,3625314⟩,
  ⟨3327172,3625263⟩,
  ⟨3327116,3625213⟩,
  ⟨3327060,3625162⟩
]

theorem screenA130300Block10208_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10208 screenA130300Boundary10240 screenA130300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10208 screenA130300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09728_09792 : List CellEndpoint := screenA130300Rows09728_09760++screenA130300Rows09760_09792
theorem screenA130300Block09728_09792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09728 screenA130300Boundary09792 screenA130300Rows09728_09792 :=
  screenA130300Block09728_09760.append screenA130300Block09760_09792

def screenA130300Rows09792_09856 : List CellEndpoint := screenA130300Rows09792_09824++screenA130300Rows09824_09856
theorem screenA130300Block09792_09856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09792 screenA130300Boundary09856 screenA130300Rows09792_09856 :=
  screenA130300Block09792_09824.append screenA130300Block09824_09856

def screenA130300Rows09728_09856 : List CellEndpoint := screenA130300Rows09728_09792++screenA130300Rows09792_09856
theorem screenA130300Block09728_09856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09728 screenA130300Boundary09856 screenA130300Rows09728_09856 :=
  screenA130300Block09728_09792.append screenA130300Block09792_09856

def screenA130300Rows09856_09920 : List CellEndpoint := screenA130300Rows09856_09888++screenA130300Rows09888_09920
theorem screenA130300Block09856_09920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09856 screenA130300Boundary09920 screenA130300Rows09856_09920 :=
  screenA130300Block09856_09888.append screenA130300Block09888_09920

def screenA130300Rows09920_09984 : List CellEndpoint := screenA130300Rows09920_09952++screenA130300Rows09952_09984
theorem screenA130300Block09920_09984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09920 screenA130300Boundary09984 screenA130300Rows09920_09984 :=
  screenA130300Block09920_09952.append screenA130300Block09952_09984

def screenA130300Rows09856_09984 : List CellEndpoint := screenA130300Rows09856_09920++screenA130300Rows09920_09984
theorem screenA130300Block09856_09984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09856 screenA130300Boundary09984 screenA130300Rows09856_09984 :=
  screenA130300Block09856_09920.append screenA130300Block09920_09984

def screenA130300Rows09728_09984 : List CellEndpoint := screenA130300Rows09728_09856++screenA130300Rows09856_09984
theorem screenA130300Block09728_09984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09728 screenA130300Boundary09984 screenA130300Rows09728_09984 :=
  screenA130300Block09728_09856.append screenA130300Block09856_09984

def screenA130300Rows09984_10048 : List CellEndpoint := screenA130300Rows09984_10016++screenA130300Rows10016_10048
theorem screenA130300Block09984_10048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09984 screenA130300Boundary10048 screenA130300Rows09984_10048 :=
  screenA130300Block09984_10016.append screenA130300Block10016_10048

def screenA130300Rows10048_10112 : List CellEndpoint := screenA130300Rows10048_10080++screenA130300Rows10080_10112
theorem screenA130300Block10048_10112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10048 screenA130300Boundary10112 screenA130300Rows10048_10112 :=
  screenA130300Block10048_10080.append screenA130300Block10080_10112

def screenA130300Rows09984_10112 : List CellEndpoint := screenA130300Rows09984_10048++screenA130300Rows10048_10112
theorem screenA130300Block09984_10112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09984 screenA130300Boundary10112 screenA130300Rows09984_10112 :=
  screenA130300Block09984_10048.append screenA130300Block10048_10112

def screenA130300Rows10112_10176 : List CellEndpoint := screenA130300Rows10112_10144++screenA130300Rows10144_10176
theorem screenA130300Block10112_10176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10112 screenA130300Boundary10176 screenA130300Rows10112_10176 :=
  screenA130300Block10112_10144.append screenA130300Block10144_10176

def screenA130300Rows10176_10240 : List CellEndpoint := screenA130300Rows10176_10208++screenA130300Rows10208_10240
theorem screenA130300Block10176_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10176 screenA130300Boundary10240 screenA130300Rows10176_10240 :=
  screenA130300Block10176_10208.append screenA130300Block10208_10240

def screenA130300Rows10112_10240 : List CellEndpoint := screenA130300Rows10112_10176++screenA130300Rows10176_10240
theorem screenA130300Block10112_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10112 screenA130300Boundary10240 screenA130300Rows10112_10240 :=
  screenA130300Block10112_10176.append screenA130300Block10176_10240

def screenA130300Rows09984_10240 : List CellEndpoint := screenA130300Rows09984_10112++screenA130300Rows10112_10240
theorem screenA130300Block09984_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09984 screenA130300Boundary10240 screenA130300Rows09984_10240 :=
  screenA130300Block09984_10112.append screenA130300Block10112_10240

def screenA130300Rows09728_10240 : List CellEndpoint := screenA130300Rows09728_09984++screenA130300Rows09984_10240
theorem screenA130300Block09728_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09728 screenA130300Boundary10240 screenA130300Rows09728_10240 :=
  screenA130300Block09728_09984.append screenA130300Block09984_10240

end V8.RealModel.ScreenGrid
