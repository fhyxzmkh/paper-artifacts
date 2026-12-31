import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows09728_09760 : List CellEndpoint := [
  ⟨3586838,3865042⟩,
  ⟨3586784,3864992⟩,
  ⟨3586730,3864941⟩,
  ⟨3586675,3864891⟩,
  ⟨3586621,3864841⟩,
  ⟨3586567,3864791⟩,
  ⟨3586513,3864741⟩,
  ⟨3586459,3864691⟩,
  ⟨3586404,3864640⟩,
  ⟨3586350,3864590⟩,
  ⟨3586296,3864540⟩,
  ⟨3586242,3864490⟩,
  ⟨3586187,3864440⟩,
  ⟨3586133,3864390⟩,
  ⟨3586079,3864340⟩,
  ⟨3586025,3864290⟩,
  ⟨3585971,3864239⟩,
  ⟨3585917,3864189⟩,
  ⟨3585862,3864139⟩,
  ⟨3585808,3864089⟩,
  ⟨3585754,3864039⟩,
  ⟨3585700,3863989⟩,
  ⟨3585646,3863939⟩,
  ⟨3585592,3863889⟩,
  ⟨3585537,3863839⟩,
  ⟨3585483,3863789⟩,
  ⟨3585429,3863739⟩,
  ⟨3585375,3863689⟩,
  ⟨3585321,3863638⟩,
  ⟨3585267,3863588⟩,
  ⟨3585213,3863538⟩,
  ⟨3585159,3863488⟩
]

theorem screenA294200Block09728_09760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09728 screenA294200Boundary09760 screenA294200Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9728 screenA294200Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09760_09792 : List CellEndpoint := [
  ⟨3585104,3863438⟩,
  ⟨3585050,3863388⟩,
  ⟨3584996,3863338⟩,
  ⟨3584942,3863288⟩,
  ⟨3584888,3863238⟩,
  ⟨3584834,3863188⟩,
  ⟨3584780,3863138⟩,
  ⟨3584726,3863088⟩,
  ⟨3584672,3863038⟩,
  ⟨3584618,3862988⟩,
  ⟨3584564,3862938⟩,
  ⟨3584510,3862888⟩,
  ⟨3584455,3862838⟩,
  ⟨3584401,3862788⟩,
  ⟨3584347,3862738⟩,
  ⟨3584293,3862688⟩,
  ⟨3584239,3862638⟩,
  ⟨3584185,3862588⟩,
  ⟨3584131,3862538⟩,
  ⟨3584077,3862488⟩,
  ⟨3584023,3862439⟩,
  ⟨3583969,3862389⟩,
  ⟨3583915,3862339⟩,
  ⟨3583861,3862289⟩,
  ⟨3583807,3862239⟩,
  ⟨3583753,3862189⟩,
  ⟨3583699,3862139⟩,
  ⟨3583645,3862089⟩,
  ⟨3583591,3862039⟩,
  ⟨3583537,3861989⟩,
  ⟨3583483,3861939⟩,
  ⟨3583429,3861889⟩
]

theorem screenA294200Block09760_09792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09760 screenA294200Boundary09792 screenA294200Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9760 screenA294200Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09792_09824 : List CellEndpoint := [
  ⟨3583375,3861840⟩,
  ⟨3583321,3861790⟩,
  ⟨3583267,3861740⟩,
  ⟨3583213,3861690⟩,
  ⟨3583160,3861640⟩,
  ⟨3583106,3861590⟩,
  ⟨3583052,3861540⟩,
  ⟨3582998,3861490⟩,
  ⟨3582944,3861441⟩,
  ⟨3582890,3861391⟩,
  ⟨3582836,3861341⟩,
  ⟨3582782,3861291⟩,
  ⟨3582728,3861241⟩,
  ⟨3582674,3861191⟩,
  ⟨3582620,3861142⟩,
  ⟨3582566,3861092⟩,
  ⟨3582512,3861042⟩,
  ⟨3582459,3860992⟩,
  ⟨3582405,3860942⟩,
  ⟨3582351,3860892⟩,
  ⟨3582297,3860843⟩,
  ⟨3582243,3860793⟩,
  ⟨3582189,3860743⟩,
  ⟨3582135,3860693⟩,
  ⟨3582081,3860643⟩,
  ⟨3582028,3860594⟩,
  ⟨3581974,3860544⟩,
  ⟨3581920,3860494⟩,
  ⟨3581866,3860444⟩,
  ⟨3581812,3860395⟩,
  ⟨3581758,3860345⟩,
  ⟨3581705,3860295⟩
]

theorem screenA294200Block09792_09824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09792 screenA294200Boundary09824 screenA294200Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9792 screenA294200Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09824_09856 : List CellEndpoint := [
  ⟨3581651,3860245⟩,
  ⟨3581597,3860196⟩,
  ⟨3581543,3860146⟩,
  ⟨3581489,3860096⟩,
  ⟨3581436,3860046⟩,
  ⟨3581382,3859997⟩,
  ⟨3581328,3859947⟩,
  ⟨3581274,3859897⟩,
  ⟨3581220,3859848⟩,
  ⟨3581167,3859798⟩,
  ⟨3581113,3859748⟩,
  ⟨3581059,3859698⟩,
  ⟨3581005,3859649⟩,
  ⟨3580951,3859599⟩,
  ⟨3580898,3859549⟩,
  ⟨3580844,3859500⟩,
  ⟨3580790,3859450⟩,
  ⟨3580736,3859400⟩,
  ⟨3580683,3859351⟩,
  ⟨3580629,3859301⟩,
  ⟨3580575,3859251⟩,
  ⟨3580521,3859202⟩,
  ⟨3580468,3859152⟩,
  ⟨3580414,3859102⟩,
  ⟨3580360,3859053⟩,
  ⟨3580307,3859003⟩,
  ⟨3580253,3858954⟩,
  ⟨3580199,3858904⟩,
  ⟨3580145,3858854⟩,
  ⟨3580092,3858805⟩,
  ⟨3580038,3858755⟩,
  ⟨3579984,3858705⟩
]

theorem screenA294200Block09824_09856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09824 screenA294200Boundary09856 screenA294200Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9824 screenA294200Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09856_09888 : List CellEndpoint := [
  ⟨3579931,3858656⟩,
  ⟨3579877,3858606⟩,
  ⟨3579823,3858557⟩,
  ⟨3579770,3858507⟩,
  ⟨3579716,3858457⟩,
  ⟨3579662,3858408⟩,
  ⟨3579609,3858358⟩,
  ⟨3579555,3858309⟩,
  ⟨3579501,3858259⟩,
  ⟨3579448,3858210⟩,
  ⟨3579394,3858160⟩,
  ⟨3579341,3858110⟩,
  ⟨3579287,3858061⟩,
  ⟨3579233,3858011⟩,
  ⟨3579180,3857962⟩,
  ⟨3579126,3857912⟩,
  ⟨3579072,3857863⟩,
  ⟨3579019,3857813⟩,
  ⟨3578965,3857764⟩,
  ⟨3578912,3857714⟩,
  ⟨3578858,3857665⟩,
  ⟨3578804,3857615⟩,
  ⟨3578751,3857566⟩,
  ⟨3578697,3857516⟩,
  ⟨3578644,3857467⟩,
  ⟨3578590,3857417⟩,
  ⟨3578537,3857368⟩,
  ⟨3578483,3857318⟩,
  ⟨3578429,3857269⟩,
  ⟨3578376,3857219⟩,
  ⟨3578322,3857170⟩,
  ⟨3578269,3857120⟩
]

theorem screenA294200Block09856_09888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09856 screenA294200Boundary09888 screenA294200Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9856 screenA294200Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09888_09920 : List CellEndpoint := [
  ⟨3578215,3857071⟩,
  ⟨3578162,3857021⟩,
  ⟨3578108,3856972⟩,
  ⟨3578055,3856923⟩,
  ⟨3578001,3856873⟩,
  ⟨3577948,3856824⟩,
  ⟨3577894,3856774⟩,
  ⟨3577841,3856725⟩,
  ⟨3577787,3856675⟩,
  ⟨3577734,3856626⟩,
  ⟨3577680,3856576⟩,
  ⟨3577627,3856527⟩,
  ⟨3577573,3856478⟩,
  ⟨3577520,3856428⟩,
  ⟨3577466,3856379⟩,
  ⟨3577413,3856329⟩,
  ⟨3577359,3856280⟩,
  ⟨3577306,3856231⟩,
  ⟨3577252,3856181⟩,
  ⟨3577199,3856132⟩,
  ⟨3577145,3856083⟩,
  ⟨3577092,3856033⟩,
  ⟨3577039,3855984⟩,
  ⟨3576985,3855934⟩,
  ⟨3576932,3855885⟩,
  ⟨3576878,3855836⟩,
  ⟨3576825,3855786⟩,
  ⟨3576771,3855737⟩,
  ⟨3576718,3855688⟩,
  ⟨3576665,3855638⟩,
  ⟨3576611,3855589⟩,
  ⟨3576558,3855540⟩
]

theorem screenA294200Block09888_09920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09888 screenA294200Boundary09920 screenA294200Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9888 screenA294200Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09920_09952 : List CellEndpoint := [
  ⟨3576504,3855490⟩,
  ⟨3576451,3855441⟩,
  ⟨3576398,3855392⟩,
  ⟨3576344,3855343⟩,
  ⟨3576291,3855293⟩,
  ⟨3576238,3855244⟩,
  ⟨3576184,3855195⟩,
  ⟨3576131,3855145⟩,
  ⟨3576077,3855096⟩,
  ⟨3576024,3855047⟩,
  ⟨3575971,3854997⟩,
  ⟨3575917,3854948⟩,
  ⟨3575864,3854899⟩,
  ⟨3575811,3854850⟩,
  ⟨3575757,3854800⟩,
  ⟨3575704,3854751⟩,
  ⟨3575651,3854702⟩,
  ⟨3575597,3854653⟩,
  ⟨3575544,3854603⟩,
  ⟨3575491,3854554⟩,
  ⟨3575438,3854505⟩,
  ⟨3575384,3854456⟩,
  ⟨3575331,3854407⟩,
  ⟨3575278,3854357⟩,
  ⟨3575224,3854308⟩,
  ⟨3575171,3854259⟩,
  ⟨3575118,3854210⟩,
  ⟨3575064,3854160⟩,
  ⟨3575011,3854111⟩,
  ⟨3574958,3854062⟩,
  ⟨3574905,3854013⟩,
  ⟨3574851,3853964⟩
]

theorem screenA294200Block09920_09952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09920 screenA294200Boundary09952 screenA294200Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9920 screenA294200Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09952_09984 : List CellEndpoint := [
  ⟨3574798,3853915⟩,
  ⟨3574745,3853865⟩,
  ⟨3574692,3853816⟩,
  ⟨3574638,3853767⟩,
  ⟨3574585,3853718⟩,
  ⟨3574532,3853669⟩,
  ⟨3574479,3853620⟩,
  ⟨3574426,3853570⟩,
  ⟨3574372,3853521⟩,
  ⟨3574319,3853472⟩,
  ⟨3574266,3853423⟩,
  ⟨3574213,3853374⟩,
  ⟨3574159,3853325⟩,
  ⟨3574106,3853276⟩,
  ⟨3574053,3853226⟩,
  ⟨3574000,3853177⟩,
  ⟨3573947,3853128⟩,
  ⟨3573893,3853079⟩,
  ⟨3573840,3853030⟩,
  ⟨3573787,3852981⟩,
  ⟨3573734,3852932⟩,
  ⟨3573681,3852883⟩,
  ⟨3573628,3852834⟩,
  ⟨3573574,3852785⟩,
  ⟨3573521,3852736⟩,
  ⟨3573468,3852686⟩,
  ⟨3573415,3852637⟩,
  ⟨3573362,3852588⟩,
  ⟨3573309,3852539⟩,
  ⟨3573256,3852490⟩,
  ⟨3573202,3852441⟩,
  ⟨3573149,3852392⟩
]

theorem screenA294200Block09952_09984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09952 screenA294200Boundary09984 screenA294200Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9952 screenA294200Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09984_10016 : List CellEndpoint := [
  ⟨3573096,3852343⟩,
  ⟨3573043,3852294⟩,
  ⟨3572990,3852245⟩,
  ⟨3572937,3852196⟩,
  ⟨3572884,3852147⟩,
  ⟨3572831,3852098⟩,
  ⟨3572778,3852049⟩,
  ⟨3572724,3852000⟩,
  ⟨3572671,3851951⟩,
  ⟨3572618,3851902⟩,
  ⟨3572565,3851853⟩,
  ⟨3572512,3851804⟩,
  ⟨3572459,3851755⟩,
  ⟨3572406,3851706⟩,
  ⟨3572353,3851657⟩,
  ⟨3572300,3851608⟩,
  ⟨3572247,3851559⟩,
  ⟨3572194,3851510⟩,
  ⟨3572141,3851461⟩,
  ⟨3572088,3851412⟩,
  ⟨3572035,3851363⟩,
  ⟨3571982,3851314⟩,
  ⟨3571929,3851265⟩,
  ⟨3571876,3851216⟩,
  ⟨3571823,3851167⟩,
  ⟨3571770,3851119⟩,
  ⟨3571717,3851070⟩,
  ⟨3571664,3851021⟩,
  ⟨3571611,3850972⟩,
  ⟨3571558,3850923⟩,
  ⟨3571505,3850874⟩,
  ⟨3571452,3850825⟩
]

theorem screenA294200Block09984_10016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09984 screenA294200Boundary10016 screenA294200Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9984 screenA294200Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10016_10048 : List CellEndpoint := [
  ⟨3571399,3850776⟩,
  ⟨3571346,3850727⟩,
  ⟨3571293,3850678⟩,
  ⟨3571240,3850629⟩,
  ⟨3571187,3850581⟩,
  ⟨3571134,3850532⟩,
  ⟨3571081,3850483⟩,
  ⟨3571028,3850434⟩,
  ⟨3570975,3850385⟩,
  ⟨3570922,3850336⟩,
  ⟨3570869,3850287⟩,
  ⟨3570816,3850238⟩,
  ⟨3570763,3850190⟩,
  ⟨3570710,3850141⟩,
  ⟨3570657,3850092⟩,
  ⟨3570604,3850043⟩,
  ⟨3570551,3849994⟩,
  ⟨3570499,3849945⟩,
  ⟨3570446,3849897⟩,
  ⟨3570393,3849848⟩,
  ⟨3570340,3849799⟩,
  ⟨3570287,3849750⟩,
  ⟨3570234,3849701⟩,
  ⟨3570181,3849653⟩,
  ⟨3570128,3849604⟩,
  ⟨3570075,3849555⟩,
  ⟨3570023,3849506⟩,
  ⟨3569970,3849457⟩,
  ⟨3569917,3849409⟩,
  ⟨3569864,3849360⟩,
  ⟨3569811,3849311⟩,
  ⟨3569758,3849262⟩
]

theorem screenA294200Block10016_10048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10016 screenA294200Boundary10048 screenA294200Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10016 screenA294200Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10048_10080 : List CellEndpoint := [
  ⟨3569706,3849214⟩,
  ⟨3569653,3849165⟩,
  ⟨3569600,3849116⟩,
  ⟨3569547,3849067⟩,
  ⟨3569494,3849019⟩,
  ⟨3569441,3848970⟩,
  ⟨3569389,3848921⟩,
  ⟨3569336,3848872⟩,
  ⟨3569283,3848824⟩,
  ⟨3569230,3848775⟩,
  ⟨3569177,3848726⟩,
  ⟨3569125,3848677⟩,
  ⟨3569072,3848629⟩,
  ⟨3569019,3848580⟩,
  ⟨3568966,3848531⟩,
  ⟨3568913,3848483⟩,
  ⟨3568861,3848434⟩,
  ⟨3568808,3848385⟩,
  ⟨3568755,3848337⟩,
  ⟨3568702,3848288⟩,
  ⟨3568650,3848239⟩,
  ⟨3568597,3848191⟩,
  ⟨3568544,3848142⟩,
  ⟨3568491,3848093⟩,
  ⟨3568439,3848045⟩,
  ⟨3568386,3847996⟩,
  ⟨3568333,3847947⟩,
  ⟨3568281,3847899⟩,
  ⟨3568228,3847850⟩,
  ⟨3568175,3847801⟩,
  ⟨3568122,3847753⟩,
  ⟨3568070,3847704⟩
]

theorem screenA294200Block10048_10080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10048 screenA294200Boundary10080 screenA294200Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10048 screenA294200Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10080_10112 : List CellEndpoint := [
  ⟨3568017,3847655⟩,
  ⟨3567964,3847607⟩,
  ⟨3567912,3847558⟩,
  ⟨3567859,3847510⟩,
  ⟨3567806,3847461⟩,
  ⟨3567754,3847412⟩,
  ⟨3567701,3847364⟩,
  ⟨3567648,3847315⟩,
  ⟨3567596,3847267⟩,
  ⟨3567543,3847218⟩,
  ⟨3567490,3847169⟩,
  ⟨3567438,3847121⟩,
  ⟨3567385,3847072⟩,
  ⟨3567332,3847024⟩,
  ⟨3567280,3846975⟩,
  ⟨3567227,3846927⟩,
  ⟨3567174,3846878⟩,
  ⟨3567122,3846829⟩,
  ⟨3567069,3846781⟩,
  ⟨3567016,3846732⟩,
  ⟨3566964,3846684⟩,
  ⟨3566911,3846635⟩,
  ⟨3566859,3846587⟩,
  ⟨3566806,3846538⟩,
  ⟨3566753,3846490⟩,
  ⟨3566701,3846441⟩,
  ⟨3566648,3846393⟩,
  ⟨3566596,3846344⟩,
  ⟨3566543,3846296⟩,
  ⟨3566490,3846247⟩,
  ⟨3566438,3846199⟩,
  ⟨3566385,3846150⟩
]

theorem screenA294200Block10080_10112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10080 screenA294200Boundary10112 screenA294200Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10080 screenA294200Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10112_10144 : List CellEndpoint := [
  ⟨3566333,3846102⟩,
  ⟨3566280,3846053⟩,
  ⟨3566227,3846005⟩,
  ⟨3566175,3845956⟩,
  ⟨3566122,3845908⟩,
  ⟨3566070,3845859⟩,
  ⟨3566017,3845811⟩,
  ⟨3565965,3845762⟩,
  ⟨3565912,3845714⟩,
  ⟨3565860,3845665⟩,
  ⟨3565807,3845617⟩,
  ⟨3565755,3845569⟩,
  ⟨3565702,3845520⟩,
  ⟨3565650,3845472⟩,
  ⟨3565597,3845423⟩,
  ⟨3565545,3845375⟩,
  ⟨3565492,3845326⟩,
  ⟨3565439,3845278⟩,
  ⟨3565387,3845230⟩,
  ⟨3565335,3845181⟩,
  ⟨3565282,3845133⟩,
  ⟨3565230,3845084⟩,
  ⟨3565177,3845036⟩,
  ⟨3565125,3844988⟩,
  ⟨3565072,3844939⟩,
  ⟨3565020,3844891⟩,
  ⟨3564967,3844842⟩,
  ⟨3564915,3844794⟩,
  ⟨3564862,3844746⟩,
  ⟨3564810,3844697⟩,
  ⟨3564757,3844649⟩,
  ⟨3564705,3844601⟩
]

theorem screenA294200Block10112_10144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10112 screenA294200Boundary10144 screenA294200Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10112 screenA294200Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10144_10176 : List CellEndpoint := [
  ⟨3564652,3844552⟩,
  ⟨3564600,3844504⟩,
  ⟨3564548,3844456⟩,
  ⟨3564495,3844407⟩,
  ⟨3564443,3844359⟩,
  ⟨3564390,3844311⟩,
  ⟨3564338,3844262⟩,
  ⟨3564286,3844214⟩,
  ⟨3564233,3844166⟩,
  ⟨3564181,3844117⟩,
  ⟨3564128,3844069⟩,
  ⟨3564076,3844021⟩,
  ⟨3564024,3843972⟩,
  ⟨3563971,3843924⟩,
  ⟨3563919,3843876⟩,
  ⟨3563866,3843827⟩,
  ⟨3563814,3843779⟩,
  ⟨3563762,3843731⟩,
  ⟨3563709,3843683⟩,
  ⟨3563657,3843634⟩,
  ⟨3563605,3843586⟩,
  ⟨3563552,3843538⟩,
  ⟨3563500,3843489⟩,
  ⟨3563448,3843441⟩,
  ⟨3563395,3843393⟩,
  ⟨3563343,3843345⟩,
  ⟨3563291,3843296⟩,
  ⟨3563238,3843248⟩,
  ⟨3563186,3843200⟩,
  ⟨3563134,3843152⟩,
  ⟨3563081,3843104⟩,
  ⟨3563029,3843055⟩
]

theorem screenA294200Block10144_10176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10144 screenA294200Boundary10176 screenA294200Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10144 screenA294200Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10176_10208 : List CellEndpoint := [
  ⟨3562977,3843007⟩,
  ⟨3562924,3842959⟩,
  ⟨3562872,3842911⟩,
  ⟨3562820,3842862⟩,
  ⟨3562768,3842814⟩,
  ⟨3562715,3842766⟩,
  ⟨3562663,3842718⟩,
  ⟨3562611,3842670⟩,
  ⟨3562559,3842622⟩,
  ⟨3562506,3842573⟩,
  ⟨3562454,3842525⟩,
  ⟨3562402,3842477⟩,
  ⟨3562350,3842429⟩,
  ⟨3562297,3842381⟩,
  ⟨3562245,3842332⟩,
  ⟨3562193,3842284⟩,
  ⟨3562141,3842236⟩,
  ⟨3562088,3842188⟩,
  ⟨3562036,3842140⟩,
  ⟨3561984,3842092⟩,
  ⟨3561932,3842044⟩,
  ⟨3561879,3841995⟩,
  ⟨3561827,3841947⟩,
  ⟨3561775,3841899⟩,
  ⟨3561723,3841851⟩,
  ⟨3561671,3841803⟩,
  ⟨3561619,3841755⟩,
  ⟨3561566,3841707⟩,
  ⟨3561514,3841659⟩,
  ⟨3561462,3841611⟩,
  ⟨3561410,3841562⟩,
  ⟨3561358,3841514⟩
]

theorem screenA294200Block10176_10208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10176 screenA294200Boundary10208 screenA294200Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10176 screenA294200Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10208_10240 : List CellEndpoint := [
  ⟨3561306,3841466⟩,
  ⟨3561253,3841418⟩,
  ⟨3561201,3841370⟩,
  ⟨3561149,3841322⟩,
  ⟨3561097,3841274⟩,
  ⟨3561045,3841226⟩,
  ⟨3560993,3841178⟩,
  ⟨3560940,3841130⟩,
  ⟨3560888,3841082⟩,
  ⟨3560836,3841034⟩,
  ⟨3560784,3840986⟩,
  ⟨3560732,3840938⟩,
  ⟨3560680,3840890⟩,
  ⟨3560628,3840842⟩,
  ⟨3560576,3840794⟩,
  ⟨3560523,3840746⟩,
  ⟨3560471,3840698⟩,
  ⟨3560419,3840649⟩,
  ⟨3560367,3840601⟩,
  ⟨3560315,3840553⟩,
  ⟨3560263,3840505⟩,
  ⟨3560211,3840457⟩,
  ⟨3560159,3840409⟩,
  ⟨3560107,3840361⟩,
  ⟨3560055,3840314⟩,
  ⟨3560003,3840266⟩,
  ⟨3559950,3840218⟩,
  ⟨3559898,3840170⟩,
  ⟨3559846,3840122⟩,
  ⟨3559794,3840074⟩,
  ⟨3559742,3840026⟩,
  ⟨3559690,3839978⟩
]

theorem screenA294200Block10208_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10208 screenA294200Boundary10240 screenA294200Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10208 screenA294200Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09728_09792 : List CellEndpoint := screenA294200Rows09728_09760++screenA294200Rows09760_09792
theorem screenA294200Block09728_09792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09728 screenA294200Boundary09792 screenA294200Rows09728_09792 :=
  screenA294200Block09728_09760.append screenA294200Block09760_09792

def screenA294200Rows09792_09856 : List CellEndpoint := screenA294200Rows09792_09824++screenA294200Rows09824_09856
theorem screenA294200Block09792_09856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09792 screenA294200Boundary09856 screenA294200Rows09792_09856 :=
  screenA294200Block09792_09824.append screenA294200Block09824_09856

def screenA294200Rows09728_09856 : List CellEndpoint := screenA294200Rows09728_09792++screenA294200Rows09792_09856
theorem screenA294200Block09728_09856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09728 screenA294200Boundary09856 screenA294200Rows09728_09856 :=
  screenA294200Block09728_09792.append screenA294200Block09792_09856

def screenA294200Rows09856_09920 : List CellEndpoint := screenA294200Rows09856_09888++screenA294200Rows09888_09920
theorem screenA294200Block09856_09920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09856 screenA294200Boundary09920 screenA294200Rows09856_09920 :=
  screenA294200Block09856_09888.append screenA294200Block09888_09920

def screenA294200Rows09920_09984 : List CellEndpoint := screenA294200Rows09920_09952++screenA294200Rows09952_09984
theorem screenA294200Block09920_09984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09920 screenA294200Boundary09984 screenA294200Rows09920_09984 :=
  screenA294200Block09920_09952.append screenA294200Block09952_09984

def screenA294200Rows09856_09984 : List CellEndpoint := screenA294200Rows09856_09920++screenA294200Rows09920_09984
theorem screenA294200Block09856_09984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09856 screenA294200Boundary09984 screenA294200Rows09856_09984 :=
  screenA294200Block09856_09920.append screenA294200Block09920_09984

def screenA294200Rows09728_09984 : List CellEndpoint := screenA294200Rows09728_09856++screenA294200Rows09856_09984
theorem screenA294200Block09728_09984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09728 screenA294200Boundary09984 screenA294200Rows09728_09984 :=
  screenA294200Block09728_09856.append screenA294200Block09856_09984

def screenA294200Rows09984_10048 : List CellEndpoint := screenA294200Rows09984_10016++screenA294200Rows10016_10048
theorem screenA294200Block09984_10048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09984 screenA294200Boundary10048 screenA294200Rows09984_10048 :=
  screenA294200Block09984_10016.append screenA294200Block10016_10048

def screenA294200Rows10048_10112 : List CellEndpoint := screenA294200Rows10048_10080++screenA294200Rows10080_10112
theorem screenA294200Block10048_10112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10048 screenA294200Boundary10112 screenA294200Rows10048_10112 :=
  screenA294200Block10048_10080.append screenA294200Block10080_10112

def screenA294200Rows09984_10112 : List CellEndpoint := screenA294200Rows09984_10048++screenA294200Rows10048_10112
theorem screenA294200Block09984_10112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09984 screenA294200Boundary10112 screenA294200Rows09984_10112 :=
  screenA294200Block09984_10048.append screenA294200Block10048_10112

def screenA294200Rows10112_10176 : List CellEndpoint := screenA294200Rows10112_10144++screenA294200Rows10144_10176
theorem screenA294200Block10112_10176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10112 screenA294200Boundary10176 screenA294200Rows10112_10176 :=
  screenA294200Block10112_10144.append screenA294200Block10144_10176

def screenA294200Rows10176_10240 : List CellEndpoint := screenA294200Rows10176_10208++screenA294200Rows10208_10240
theorem screenA294200Block10176_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10176 screenA294200Boundary10240 screenA294200Rows10176_10240 :=
  screenA294200Block10176_10208.append screenA294200Block10208_10240

def screenA294200Rows10112_10240 : List CellEndpoint := screenA294200Rows10112_10176++screenA294200Rows10176_10240
theorem screenA294200Block10112_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10112 screenA294200Boundary10240 screenA294200Rows10112_10240 :=
  screenA294200Block10112_10176.append screenA294200Block10176_10240

def screenA294200Rows09984_10240 : List CellEndpoint := screenA294200Rows09984_10112++screenA294200Rows10112_10240
theorem screenA294200Block09984_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09984 screenA294200Boundary10240 screenA294200Rows09984_10240 :=
  screenA294200Block09984_10112.append screenA294200Block10112_10240

def screenA294200Rows09728_10240 : List CellEndpoint := screenA294200Rows09728_09984++screenA294200Rows09984_10240
theorem screenA294200Block09728_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09728 screenA294200Boundary10240 screenA294200Rows09728_10240 :=
  screenA294200Block09728_09984.append screenA294200Block09984_10240

end V8.RealModel.ScreenGrid
