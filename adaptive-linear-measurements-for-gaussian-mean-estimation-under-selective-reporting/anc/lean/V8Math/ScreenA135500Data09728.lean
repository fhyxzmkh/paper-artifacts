import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows09728_09760 : List CellEndpoint := [
  ⟨3367429,3661797⟩,
  ⟨3367371,3661744⟩,
  ⟨3367314,3661691⟩,
  ⟨3367256,3661639⟩,
  ⟨3367198,3661586⟩,
  ⟨3367140,3661534⟩,
  ⟨3367082,3661481⟩,
  ⟨3367024,3661428⟩,
  ⟨3366967,3661376⟩,
  ⟨3366909,3661323⟩,
  ⟨3366851,3661270⟩,
  ⟨3366793,3661218⟩,
  ⟨3366735,3661165⟩,
  ⟨3366678,3661113⟩,
  ⟨3366620,3661060⟩,
  ⟨3366562,3661007⟩,
  ⟨3366504,3660955⟩,
  ⟨3366447,3660902⟩,
  ⟨3366389,3660850⟩,
  ⟨3366331,3660797⟩,
  ⟨3366273,3660745⟩,
  ⟨3366216,3660692⟩,
  ⟨3366158,3660639⟩,
  ⟨3366100,3660587⟩,
  ⟨3366042,3660534⟩,
  ⟨3365985,3660482⟩,
  ⟨3365927,3660429⟩,
  ⟨3365869,3660377⟩,
  ⟨3365812,3660324⟩,
  ⟨3365754,3660272⟩,
  ⟨3365696,3660219⟩,
  ⟨3365638,3660167⟩
]

theorem screenA135500Block09728_09760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09728 screenA135500Boundary09760 screenA135500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9728 screenA135500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09760_09792 : List CellEndpoint := [
  ⟨3365581,3660114⟩,
  ⟨3365523,3660062⟩,
  ⟨3365465,3660009⟩,
  ⟨3365408,3659957⟩,
  ⟨3365350,3659904⟩,
  ⟨3365292,3659852⟩,
  ⟨3365235,3659799⟩,
  ⟨3365177,3659747⟩,
  ⟨3365119,3659694⟩,
  ⟨3365062,3659642⟩,
  ⟨3365004,3659589⟩,
  ⟨3364947,3659537⟩,
  ⟨3364889,3659484⟩,
  ⟨3364831,3659432⟩,
  ⟨3364774,3659379⟩,
  ⟨3364716,3659327⟩,
  ⟨3364658,3659275⟩,
  ⟨3364601,3659222⟩,
  ⟨3364543,3659170⟩,
  ⟨3364486,3659117⟩,
  ⟨3364428,3659065⟩,
  ⟨3364370,3659012⟩,
  ⟨3364313,3658960⟩,
  ⟨3364255,3658908⟩,
  ⟨3364198,3658855⟩,
  ⟨3364140,3658803⟩,
  ⟨3364083,3658751⟩,
  ⟨3364025,3658698⟩,
  ⟨3363967,3658646⟩,
  ⟨3363910,3658593⟩,
  ⟨3363852,3658541⟩,
  ⟨3363795,3658489⟩
]

theorem screenA135500Block09760_09792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09760 screenA135500Boundary09792 screenA135500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9760 screenA135500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09792_09824 : List CellEndpoint := [
  ⟨3363737,3658436⟩,
  ⟨3363680,3658384⟩,
  ⟨3363622,3658332⟩,
  ⟨3363565,3658279⟩,
  ⟨3363507,3658227⟩,
  ⟨3363450,3658175⟩,
  ⟨3363392,3658122⟩,
  ⟨3363335,3658070⟩,
  ⟨3363277,3658018⟩,
  ⟨3363220,3657965⟩,
  ⟨3363162,3657913⟩,
  ⟨3363105,3657861⟩,
  ⟨3363047,3657808⟩,
  ⟨3362990,3657756⟩,
  ⟨3362932,3657704⟩,
  ⟨3362875,3657651⟩,
  ⟨3362817,3657599⟩,
  ⟨3362760,3657547⟩,
  ⟨3362702,3657495⟩,
  ⟨3362645,3657442⟩,
  ⟨3362587,3657390⟩,
  ⟨3362530,3657338⟩,
  ⟨3362472,3657286⟩,
  ⟨3362415,3657233⟩,
  ⟨3362358,3657181⟩,
  ⟨3362300,3657129⟩,
  ⟨3362243,3657077⟩,
  ⟨3362185,3657024⟩,
  ⟨3362128,3656972⟩,
  ⟨3362071,3656920⟩,
  ⟨3362013,3656868⟩,
  ⟨3361956,3656815⟩
]

theorem screenA135500Block09792_09824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09792 screenA135500Boundary09824 screenA135500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9792 screenA135500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09824_09856 : List CellEndpoint := [
  ⟨3361898,3656763⟩,
  ⟨3361841,3656711⟩,
  ⟨3361784,3656659⟩,
  ⟨3361726,3656607⟩,
  ⟨3361669,3656554⟩,
  ⟨3361612,3656502⟩,
  ⟨3361554,3656450⟩,
  ⟨3361497,3656398⟩,
  ⟨3361439,3656346⟩,
  ⟨3361382,3656294⟩,
  ⟨3361325,3656241⟩,
  ⟨3361267,3656189⟩,
  ⟨3361210,3656137⟩,
  ⟨3361153,3656085⟩,
  ⟨3361095,3656033⟩,
  ⟨3361038,3655981⟩,
  ⟨3360981,3655929⟩,
  ⟨3360923,3655876⟩,
  ⟨3360866,3655824⟩,
  ⟨3360809,3655772⟩,
  ⟨3360752,3655720⟩,
  ⟨3360694,3655668⟩,
  ⟨3360637,3655616⟩,
  ⟨3360580,3655564⟩,
  ⟨3360522,3655512⟩,
  ⟨3360465,3655460⟩,
  ⟨3360408,3655407⟩,
  ⟨3360350,3655355⟩,
  ⟨3360293,3655303⟩,
  ⟨3360236,3655251⟩,
  ⟨3360179,3655199⟩,
  ⟨3360121,3655147⟩
]

theorem screenA135500Block09824_09856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09824 screenA135500Boundary09856 screenA135500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9824 screenA135500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09856_09888 : List CellEndpoint := [
  ⟨3360064,3655095⟩,
  ⟨3360007,3655043⟩,
  ⟨3359950,3654991⟩,
  ⟨3359892,3654939⟩,
  ⟨3359835,3654887⟩,
  ⟨3359778,3654835⟩,
  ⟨3359721,3654783⟩,
  ⟨3359664,3654731⟩,
  ⟨3359606,3654679⟩,
  ⟨3359549,3654627⟩,
  ⟨3359492,3654575⟩,
  ⟨3359435,3654523⟩,
  ⟨3359378,3654471⟩,
  ⟨3359320,3654419⟩,
  ⟨3359263,3654367⟩,
  ⟨3359206,3654315⟩,
  ⟨3359149,3654263⟩,
  ⟨3359092,3654211⟩,
  ⟨3359035,3654159⟩,
  ⟨3358977,3654107⟩,
  ⟨3358920,3654055⟩,
  ⟨3358863,3654003⟩,
  ⟨3358806,3653951⟩,
  ⟨3358749,3653899⟩,
  ⟨3358692,3653847⟩,
  ⟨3358634,3653795⟩,
  ⟨3358577,3653743⟩,
  ⟨3358520,3653691⟩,
  ⟨3358463,3653639⟩,
  ⟨3358406,3653587⟩,
  ⟨3358349,3653535⟩,
  ⟨3358292,3653483⟩
]

theorem screenA135500Block09856_09888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09856 screenA135500Boundary09888 screenA135500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9856 screenA135500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09888_09920 : List CellEndpoint := [
  ⟨3358235,3653431⟩,
  ⟨3358178,3653380⟩,
  ⟨3358120,3653328⟩,
  ⟨3358063,3653276⟩,
  ⟨3358006,3653224⟩,
  ⟨3357949,3653172⟩,
  ⟨3357892,3653120⟩,
  ⟨3357835,3653068⟩,
  ⟨3357778,3653016⟩,
  ⟨3357721,3652964⟩,
  ⟨3357664,3652913⟩,
  ⟨3357607,3652861⟩,
  ⟨3357550,3652809⟩,
  ⟨3357493,3652757⟩,
  ⟨3357436,3652705⟩,
  ⟨3357379,3652653⟩,
  ⟨3357322,3652601⟩,
  ⟨3357265,3652550⟩,
  ⟨3357208,3652498⟩,
  ⟨3357151,3652446⟩,
  ⟨3357094,3652394⟩,
  ⟨3357037,3652342⟩,
  ⟨3356980,3652291⟩,
  ⟨3356923,3652239⟩,
  ⟨3356866,3652187⟩,
  ⟨3356809,3652135⟩,
  ⟨3356752,3652083⟩,
  ⟨3356695,3652032⟩,
  ⟨3356638,3651980⟩,
  ⟨3356581,3651928⟩,
  ⟨3356524,3651876⟩,
  ⟨3356467,3651824⟩
]

theorem screenA135500Block09888_09920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09888 screenA135500Boundary09920 screenA135500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9888 screenA135500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09920_09952 : List CellEndpoint := [
  ⟨3356410,3651773⟩,
  ⟨3356353,3651721⟩,
  ⟨3356296,3651669⟩,
  ⟨3356239,3651617⟩,
  ⟨3356182,3651566⟩,
  ⟨3356125,3651514⟩,
  ⟨3356068,3651462⟩,
  ⟨3356011,3651410⟩,
  ⟨3355954,3651359⟩,
  ⟨3355898,3651307⟩,
  ⟨3355841,3651255⟩,
  ⟨3355784,3651204⟩,
  ⟨3355727,3651152⟩,
  ⟨3355670,3651100⟩,
  ⟨3355613,3651048⟩,
  ⟨3355556,3650997⟩,
  ⟨3355499,3650945⟩,
  ⟨3355442,3650893⟩,
  ⟨3355386,3650842⟩,
  ⟨3355329,3650790⟩,
  ⟨3355272,3650738⟩,
  ⟨3355215,3650687⟩,
  ⟨3355158,3650635⟩,
  ⟨3355101,3650583⟩,
  ⟨3355044,3650532⟩,
  ⟨3354988,3650480⟩,
  ⟨3354931,3650428⟩,
  ⟨3354874,3650377⟩,
  ⟨3354817,3650325⟩,
  ⟨3354760,3650273⟩,
  ⟨3354703,3650222⟩,
  ⟨3354647,3650170⟩
]

theorem screenA135500Block09920_09952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09920 screenA135500Boundary09952 screenA135500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9920 screenA135500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09952_09984 : List CellEndpoint := [
  ⟨3354590,3650119⟩,
  ⟨3354533,3650067⟩,
  ⟨3354476,3650015⟩,
  ⟨3354419,3649964⟩,
  ⟨3354363,3649912⟩,
  ⟨3354306,3649860⟩,
  ⟨3354249,3649809⟩,
  ⟨3354192,3649757⟩,
  ⟨3354135,3649706⟩,
  ⟨3354079,3649654⟩,
  ⟨3354022,3649603⟩,
  ⟨3353965,3649551⟩,
  ⟨3353908,3649499⟩,
  ⟨3353852,3649448⟩,
  ⟨3353795,3649396⟩,
  ⟨3353738,3649345⟩,
  ⟨3353681,3649293⟩,
  ⟨3353625,3649242⟩,
  ⟨3353568,3649190⟩,
  ⟨3353511,3649139⟩,
  ⟨3353454,3649087⟩,
  ⟨3353398,3649036⟩,
  ⟨3353341,3648984⟩,
  ⟨3353284,3648932⟩,
  ⟨3353228,3648881⟩,
  ⟨3353171,3648829⟩,
  ⟨3353114,3648778⟩,
  ⟨3353057,3648726⟩,
  ⟨3353001,3648675⟩,
  ⟨3352944,3648623⟩,
  ⟨3352887,3648572⟩,
  ⟨3352831,3648521⟩
]

theorem screenA135500Block09952_09984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09952 screenA135500Boundary09984 screenA135500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9952 screenA135500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09984_10016 : List CellEndpoint := [
  ⟨3352774,3648469⟩,
  ⟨3352717,3648418⟩,
  ⟨3352661,3648366⟩,
  ⟨3352604,3648315⟩,
  ⟨3352547,3648263⟩,
  ⟨3352491,3648212⟩,
  ⟨3352434,3648160⟩,
  ⟨3352377,3648109⟩,
  ⟨3352321,3648057⟩,
  ⟨3352264,3648006⟩,
  ⟨3352208,3647955⟩,
  ⟨3352151,3647903⟩,
  ⟨3352094,3647852⟩,
  ⟨3352038,3647800⟩,
  ⟨3351981,3647749⟩,
  ⟨3351924,3647697⟩,
  ⟨3351868,3647646⟩,
  ⟨3351811,3647595⟩,
  ⟨3351755,3647543⟩,
  ⟨3351698,3647492⟩,
  ⟨3351642,3647440⟩,
  ⟨3351585,3647389⟩,
  ⟨3351528,3647338⟩,
  ⟨3351472,3647286⟩,
  ⟨3351415,3647235⟩,
  ⟨3351359,3647184⟩,
  ⟨3351302,3647132⟩,
  ⟨3351246,3647081⟩,
  ⟨3351189,3647030⟩,
  ⟨3351133,3646978⟩,
  ⟨3351076,3646927⟩,
  ⟨3351019,3646875⟩
]

theorem screenA135500Block09984_10016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09984 screenA135500Boundary10016 screenA135500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 9984 screenA135500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10016_10048 : List CellEndpoint := [
  ⟨3350963,3646824⟩,
  ⟨3350906,3646773⟩,
  ⟨3350850,3646721⟩,
  ⟨3350793,3646670⟩,
  ⟨3350737,3646619⟩,
  ⟨3350680,3646568⟩,
  ⟨3350624,3646516⟩,
  ⟨3350567,3646465⟩,
  ⟨3350511,3646414⟩,
  ⟨3350454,3646362⟩,
  ⟨3350398,3646311⟩,
  ⟨3350341,3646260⟩,
  ⟨3350285,3646209⟩,
  ⟨3350228,3646157⟩,
  ⟨3350172,3646106⟩,
  ⟨3350116,3646055⟩,
  ⟨3350059,3646003⟩,
  ⟨3350003,3645952⟩,
  ⟨3349946,3645901⟩,
  ⟨3349890,3645850⟩,
  ⟨3349833,3645798⟩,
  ⟨3349777,3645747⟩,
  ⟨3349720,3645696⟩,
  ⟨3349664,3645645⟩,
  ⟨3349608,3645594⟩,
  ⟨3349551,3645542⟩,
  ⟨3349495,3645491⟩,
  ⟨3349438,3645440⟩,
  ⟨3349382,3645389⟩,
  ⟨3349326,3645337⟩,
  ⟨3349269,3645286⟩,
  ⟨3349213,3645235⟩
]

theorem screenA135500Block10016_10048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10016 screenA135500Boundary10048 screenA135500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10016 screenA135500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10048_10080 : List CellEndpoint := [
  ⟨3349156,3645184⟩,
  ⟨3349100,3645133⟩,
  ⟨3349044,3645082⟩,
  ⟨3348987,3645030⟩,
  ⟨3348931,3644979⟩,
  ⟨3348875,3644928⟩,
  ⟨3348818,3644877⟩,
  ⟨3348762,3644826⟩,
  ⟨3348706,3644775⟩,
  ⟨3348649,3644723⟩,
  ⟨3348593,3644672⟩,
  ⟨3348537,3644621⟩,
  ⟨3348480,3644570⟩,
  ⟨3348424,3644519⟩,
  ⟨3348368,3644468⟩,
  ⟨3348311,3644417⟩,
  ⟨3348255,3644365⟩,
  ⟨3348199,3644314⟩,
  ⟨3348142,3644263⟩,
  ⟨3348086,3644212⟩,
  ⟨3348030,3644161⟩,
  ⟨3347973,3644110⟩,
  ⟨3347917,3644059⟩,
  ⟨3347861,3644008⟩,
  ⟨3347805,3643957⟩,
  ⟨3347748,3643906⟩,
  ⟨3347692,3643855⟩,
  ⟨3347636,3643803⟩,
  ⟨3347579,3643752⟩,
  ⟨3347523,3643701⟩,
  ⟨3347467,3643650⟩,
  ⟨3347411,3643599⟩
]

theorem screenA135500Block10048_10080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10048 screenA135500Boundary10080 screenA135500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10048 screenA135500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10080_10112 : List CellEndpoint := [
  ⟨3347354,3643548⟩,
  ⟨3347298,3643497⟩,
  ⟨3347242,3643446⟩,
  ⟨3347186,3643395⟩,
  ⟨3347129,3643344⟩,
  ⟨3347073,3643293⟩,
  ⟨3347017,3643242⟩,
  ⟨3346961,3643191⟩,
  ⟨3346905,3643140⟩,
  ⟨3346848,3643089⟩,
  ⟨3346792,3643038⟩,
  ⟨3346736,3642987⟩,
  ⟨3346680,3642936⟩,
  ⟨3346623,3642885⟩,
  ⟨3346567,3642834⟩,
  ⟨3346511,3642783⟩,
  ⟨3346455,3642732⟩,
  ⟨3346399,3642681⟩,
  ⟨3346343,3642630⟩,
  ⟨3346286,3642579⟩,
  ⟨3346230,3642528⟩,
  ⟨3346174,3642477⟩,
  ⟨3346118,3642426⟩,
  ⟨3346062,3642375⟩,
  ⟨3346006,3642324⟩,
  ⟨3345950,3642273⟩,
  ⟨3345893,3642222⟩,
  ⟨3345837,3642172⟩,
  ⟨3345781,3642121⟩,
  ⟨3345725,3642070⟩,
  ⟨3345669,3642019⟩,
  ⟨3345613,3641968⟩
]

theorem screenA135500Block10080_10112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10080 screenA135500Boundary10112 screenA135500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10080 screenA135500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10112_10144 : List CellEndpoint := [
  ⟨3345557,3641917⟩,
  ⟨3345501,3641866⟩,
  ⟨3345444,3641815⟩,
  ⟨3345388,3641764⟩,
  ⟨3345332,3641713⟩,
  ⟨3345276,3641663⟩,
  ⟨3345220,3641612⟩,
  ⟨3345164,3641561⟩,
  ⟨3345108,3641510⟩,
  ⟨3345052,3641459⟩,
  ⟨3344996,3641408⟩,
  ⟨3344940,3641357⟩,
  ⟨3344884,3641306⟩,
  ⟨3344828,3641256⟩,
  ⟨3344772,3641205⟩,
  ⟨3344716,3641154⟩,
  ⟨3344660,3641103⟩,
  ⟨3344603,3641052⟩,
  ⟨3344547,3641001⟩,
  ⟨3344491,3640951⟩,
  ⟨3344435,3640900⟩,
  ⟨3344379,3640849⟩,
  ⟨3344323,3640798⟩,
  ⟨3344267,3640747⟩,
  ⟨3344211,3640697⟩,
  ⟨3344155,3640646⟩,
  ⟨3344099,3640595⟩,
  ⟨3344043,3640544⟩,
  ⟨3343987,3640493⟩,
  ⟨3343931,3640443⟩,
  ⟨3343875,3640392⟩,
  ⟨3343820,3640341⟩
]

theorem screenA135500Block10112_10144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10112 screenA135500Boundary10144 screenA135500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10112 screenA135500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10144_10176 : List CellEndpoint := [
  ⟨3343764,3640290⟩,
  ⟨3343708,3640240⟩,
  ⟨3343652,3640189⟩,
  ⟨3343596,3640138⟩,
  ⟨3343540,3640087⟩,
  ⟨3343484,3640037⟩,
  ⟨3343428,3639986⟩,
  ⟨3343372,3639935⟩,
  ⟨3343316,3639884⟩,
  ⟨3343260,3639834⟩,
  ⟨3343204,3639783⟩,
  ⟨3343148,3639732⟩,
  ⟨3343092,3639681⟩,
  ⟨3343036,3639631⟩,
  ⟨3342980,3639580⟩,
  ⟨3342925,3639529⟩,
  ⟨3342869,3639479⟩,
  ⟨3342813,3639428⟩,
  ⟨3342757,3639377⟩,
  ⟨3342701,3639327⟩,
  ⟨3342645,3639276⟩,
  ⟨3342589,3639225⟩,
  ⟨3342533,3639175⟩,
  ⟨3342478,3639124⟩,
  ⟨3342422,3639073⟩,
  ⟨3342366,3639023⟩,
  ⟨3342310,3638972⟩,
  ⟨3342254,3638921⟩,
  ⟨3342198,3638871⟩,
  ⟨3342142,3638820⟩,
  ⟨3342087,3638769⟩,
  ⟨3342031,3638719⟩
]

theorem screenA135500Block10144_10176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10144 screenA135500Boundary10176 screenA135500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10144 screenA135500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10176_10208 : List CellEndpoint := [
  ⟨3341975,3638668⟩,
  ⟨3341919,3638617⟩,
  ⟨3341863,3638567⟩,
  ⟨3341807,3638516⟩,
  ⟨3341752,3638466⟩,
  ⟨3341696,3638415⟩,
  ⟨3341640,3638364⟩,
  ⟨3341584,3638314⟩,
  ⟨3341528,3638263⟩,
  ⟨3341473,3638213⟩,
  ⟨3341417,3638162⟩,
  ⟨3341361,3638112⟩,
  ⟨3341305,3638061⟩,
  ⟨3341249,3638010⟩,
  ⟨3341194,3637960⟩,
  ⟨3341138,3637909⟩,
  ⟨3341082,3637859⟩,
  ⟨3341026,3637808⟩,
  ⟨3340971,3637758⟩,
  ⟨3340915,3637707⟩,
  ⟨3340859,3637656⟩,
  ⟨3340803,3637606⟩,
  ⟨3340748,3637555⟩,
  ⟨3340692,3637505⟩,
  ⟨3340636,3637454⟩,
  ⟨3340580,3637404⟩,
  ⟨3340525,3637353⟩,
  ⟨3340469,3637303⟩,
  ⟨3340413,3637252⟩,
  ⟨3340358,3637202⟩,
  ⟨3340302,3637151⟩,
  ⟨3340246,3637101⟩
]

theorem screenA135500Block10176_10208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10176 screenA135500Boundary10208 screenA135500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10176 screenA135500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10208_10240 : List CellEndpoint := [
  ⟨3340190,3637050⟩,
  ⟨3340135,3637000⟩,
  ⟨3340079,3636949⟩,
  ⟨3340023,3636899⟩,
  ⟨3339968,3636848⟩,
  ⟨3339912,3636798⟩,
  ⟨3339856,3636748⟩,
  ⟨3339801,3636697⟩,
  ⟨3339745,3636647⟩,
  ⟨3339689,3636596⟩,
  ⟨3339634,3636546⟩,
  ⟨3339578,3636495⟩,
  ⟨3339522,3636445⟩,
  ⟨3339467,3636394⟩,
  ⟨3339411,3636344⟩,
  ⟨3339355,3636294⟩,
  ⟨3339300,3636243⟩,
  ⟨3339244,3636193⟩,
  ⟨3339189,3636142⟩,
  ⟨3339133,3636092⟩,
  ⟨3339077,3636042⟩,
  ⟨3339022,3635991⟩,
  ⟨3338966,3635941⟩,
  ⟨3338911,3635890⟩,
  ⟨3338855,3635840⟩,
  ⟨3338799,3635790⟩,
  ⟨3338744,3635739⟩,
  ⟨3338688,3635689⟩,
  ⟨3338633,3635638⟩,
  ⟨3338577,3635588⟩,
  ⟨3338521,3635538⟩,
  ⟨3338466,3635487⟩
]

theorem screenA135500Block10208_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10208 screenA135500Boundary10240 screenA135500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10208 screenA135500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows09728_09792 : List CellEndpoint := screenA135500Rows09728_09760++screenA135500Rows09760_09792
theorem screenA135500Block09728_09792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09728 screenA135500Boundary09792 screenA135500Rows09728_09792 :=
  screenA135500Block09728_09760.append screenA135500Block09760_09792

def screenA135500Rows09792_09856 : List CellEndpoint := screenA135500Rows09792_09824++screenA135500Rows09824_09856
theorem screenA135500Block09792_09856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09792 screenA135500Boundary09856 screenA135500Rows09792_09856 :=
  screenA135500Block09792_09824.append screenA135500Block09824_09856

def screenA135500Rows09728_09856 : List CellEndpoint := screenA135500Rows09728_09792++screenA135500Rows09792_09856
theorem screenA135500Block09728_09856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09728 screenA135500Boundary09856 screenA135500Rows09728_09856 :=
  screenA135500Block09728_09792.append screenA135500Block09792_09856

def screenA135500Rows09856_09920 : List CellEndpoint := screenA135500Rows09856_09888++screenA135500Rows09888_09920
theorem screenA135500Block09856_09920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09856 screenA135500Boundary09920 screenA135500Rows09856_09920 :=
  screenA135500Block09856_09888.append screenA135500Block09888_09920

def screenA135500Rows09920_09984 : List CellEndpoint := screenA135500Rows09920_09952++screenA135500Rows09952_09984
theorem screenA135500Block09920_09984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09920 screenA135500Boundary09984 screenA135500Rows09920_09984 :=
  screenA135500Block09920_09952.append screenA135500Block09952_09984

def screenA135500Rows09856_09984 : List CellEndpoint := screenA135500Rows09856_09920++screenA135500Rows09920_09984
theorem screenA135500Block09856_09984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09856 screenA135500Boundary09984 screenA135500Rows09856_09984 :=
  screenA135500Block09856_09920.append screenA135500Block09920_09984

def screenA135500Rows09728_09984 : List CellEndpoint := screenA135500Rows09728_09856++screenA135500Rows09856_09984
theorem screenA135500Block09728_09984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09728 screenA135500Boundary09984 screenA135500Rows09728_09984 :=
  screenA135500Block09728_09856.append screenA135500Block09856_09984

def screenA135500Rows09984_10048 : List CellEndpoint := screenA135500Rows09984_10016++screenA135500Rows10016_10048
theorem screenA135500Block09984_10048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09984 screenA135500Boundary10048 screenA135500Rows09984_10048 :=
  screenA135500Block09984_10016.append screenA135500Block10016_10048

def screenA135500Rows10048_10112 : List CellEndpoint := screenA135500Rows10048_10080++screenA135500Rows10080_10112
theorem screenA135500Block10048_10112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10048 screenA135500Boundary10112 screenA135500Rows10048_10112 :=
  screenA135500Block10048_10080.append screenA135500Block10080_10112

def screenA135500Rows09984_10112 : List CellEndpoint := screenA135500Rows09984_10048++screenA135500Rows10048_10112
theorem screenA135500Block09984_10112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09984 screenA135500Boundary10112 screenA135500Rows09984_10112 :=
  screenA135500Block09984_10048.append screenA135500Block10048_10112

def screenA135500Rows10112_10176 : List CellEndpoint := screenA135500Rows10112_10144++screenA135500Rows10144_10176
theorem screenA135500Block10112_10176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10112 screenA135500Boundary10176 screenA135500Rows10112_10176 :=
  screenA135500Block10112_10144.append screenA135500Block10144_10176

def screenA135500Rows10176_10240 : List CellEndpoint := screenA135500Rows10176_10208++screenA135500Rows10208_10240
theorem screenA135500Block10176_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10176 screenA135500Boundary10240 screenA135500Rows10176_10240 :=
  screenA135500Block10176_10208.append screenA135500Block10208_10240

def screenA135500Rows10112_10240 : List CellEndpoint := screenA135500Rows10112_10176++screenA135500Rows10176_10240
theorem screenA135500Block10112_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10112 screenA135500Boundary10240 screenA135500Rows10112_10240 :=
  screenA135500Block10112_10176.append screenA135500Block10176_10240

def screenA135500Rows09984_10240 : List CellEndpoint := screenA135500Rows09984_10112++screenA135500Rows10112_10240
theorem screenA135500Block09984_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09984 screenA135500Boundary10240 screenA135500Rows09984_10240 :=
  screenA135500Block09984_10112.append screenA135500Block10112_10240

def screenA135500Rows09728_10240 : List CellEndpoint := screenA135500Rows09728_09984++screenA135500Rows09984_10240
theorem screenA135500Block09728_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09728 screenA135500Boundary10240 screenA135500Rows09728_10240 :=
  screenA135500Block09728_09984.append screenA135500Block09984_10240

end V8.RealModel.ScreenGrid
