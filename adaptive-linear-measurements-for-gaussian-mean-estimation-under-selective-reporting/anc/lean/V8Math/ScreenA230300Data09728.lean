import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows09728_09760 : List CellEndpoint := [
  ⟨3519057,3802026⟩,
  ⟨3519002,3801975⟩,
  ⟨3518947,3801924⟩,
  ⟨3518892,3801873⟩,
  ⟨3518836,3801822⟩,
  ⟨3518781,3801771⟩,
  ⟨3518726,3801720⟩,
  ⟨3518671,3801670⟩,
  ⟨3518615,3801619⟩,
  ⟨3518560,3801568⟩,
  ⟨3518505,3801517⟩,
  ⟨3518450,3801466⟩,
  ⟨3518394,3801415⟩,
  ⟨3518339,3801364⟩,
  ⟨3518284,3801313⟩,
  ⟨3518229,3801263⟩,
  ⟨3518173,3801212⟩,
  ⟨3518118,3801161⟩,
  ⟨3518063,3801110⟩,
  ⟨3518008,3801059⟩,
  ⟨3517953,3801008⟩,
  ⟨3517897,3800958⟩,
  ⟨3517842,3800907⟩,
  ⟨3517787,3800856⟩,
  ⟨3517732,3800805⟩,
  ⟨3517677,3800754⟩,
  ⟨3517621,3800703⟩,
  ⟨3517566,3800653⟩,
  ⟨3517511,3800602⟩,
  ⟨3517456,3800551⟩,
  ⟨3517401,3800500⟩,
  ⟨3517346,3800449⟩
]

theorem screenA230300Block09728_09760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09728 screenA230300Boundary09760 screenA230300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9728 screenA230300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09760_09792 : List CellEndpoint := [
  ⟨3517290,3800399⟩,
  ⟨3517235,3800348⟩,
  ⟨3517180,3800297⟩,
  ⟨3517125,3800246⟩,
  ⟨3517070,3800196⟩,
  ⟨3517015,3800145⟩,
  ⟨3516960,3800094⟩,
  ⟨3516904,3800043⟩,
  ⟨3516849,3799993⟩,
  ⟨3516794,3799942⟩,
  ⟨3516739,3799891⟩,
  ⟨3516684,3799840⟩,
  ⟨3516629,3799790⟩,
  ⟨3516574,3799739⟩,
  ⟨3516519,3799688⟩,
  ⟨3516464,3799638⟩,
  ⟨3516409,3799587⟩,
  ⟨3516353,3799536⟩,
  ⟨3516298,3799485⟩,
  ⟨3516243,3799435⟩,
  ⟨3516188,3799384⟩,
  ⟨3516133,3799333⟩,
  ⟨3516078,3799283⟩,
  ⟨3516023,3799232⟩,
  ⟨3515968,3799181⟩,
  ⟨3515913,3799131⟩,
  ⟨3515858,3799080⟩,
  ⟨3515803,3799029⟩,
  ⟨3515748,3798979⟩,
  ⟨3515693,3798928⟩,
  ⟨3515638,3798877⟩,
  ⟨3515583,3798827⟩
]

theorem screenA230300Block09760_09792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09760 screenA230300Boundary09792 screenA230300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9760 screenA230300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09792_09824 : List CellEndpoint := [
  ⟨3515528,3798776⟩,
  ⟨3515473,3798726⟩,
  ⟨3515418,3798675⟩,
  ⟨3515363,3798624⟩,
  ⟨3515308,3798574⟩,
  ⟨3515253,3798523⟩,
  ⟨3515198,3798472⟩,
  ⟨3515143,3798422⟩,
  ⟨3515088,3798371⟩,
  ⟨3515033,3798321⟩,
  ⟨3514978,3798270⟩,
  ⟨3514923,3798220⟩,
  ⟨3514868,3798169⟩,
  ⟨3514813,3798118⟩,
  ⟨3514758,3798068⟩,
  ⟨3514703,3798017⟩,
  ⟨3514648,3797967⟩,
  ⟨3514593,3797916⟩,
  ⟨3514538,3797866⟩,
  ⟨3514483,3797815⟩,
  ⟨3514429,3797765⟩,
  ⟨3514374,3797714⟩,
  ⟨3514319,3797663⟩,
  ⟨3514264,3797613⟩,
  ⟨3514209,3797562⟩,
  ⟨3514154,3797512⟩,
  ⟨3514099,3797461⟩,
  ⟨3514044,3797411⟩,
  ⟨3513989,3797360⟩,
  ⟨3513934,3797310⟩,
  ⟨3513880,3797259⟩,
  ⟨3513825,3797209⟩
]

theorem screenA230300Block09792_09824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09792 screenA230300Boundary09824 screenA230300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9792 screenA230300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09824_09856 : List CellEndpoint := [
  ⟨3513770,3797158⟩,
  ⟨3513715,3797108⟩,
  ⟨3513660,3797057⟩,
  ⟨3513605,3797007⟩,
  ⟨3513550,3796956⟩,
  ⟨3513496,3796906⟩,
  ⟨3513441,3796856⟩,
  ⟨3513386,3796805⟩,
  ⟨3513331,3796755⟩,
  ⟨3513276,3796704⟩,
  ⟨3513221,3796654⟩,
  ⟨3513167,3796603⟩,
  ⟨3513112,3796553⟩,
  ⟨3513057,3796502⟩,
  ⟨3513002,3796452⟩,
  ⟨3512947,3796402⟩,
  ⟨3512893,3796351⟩,
  ⟨3512838,3796301⟩,
  ⟨3512783,3796250⟩,
  ⟨3512728,3796200⟩,
  ⟨3512674,3796150⟩,
  ⟨3512619,3796099⟩,
  ⟨3512564,3796049⟩,
  ⟨3512509,3795998⟩,
  ⟨3512455,3795948⟩,
  ⟨3512400,3795898⟩,
  ⟨3512345,3795847⟩,
  ⟨3512290,3795797⟩,
  ⟨3512236,3795747⟩,
  ⟨3512181,3795696⟩,
  ⟨3512126,3795646⟩,
  ⟨3512071,3795596⟩
]

theorem screenA230300Block09824_09856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09824 screenA230300Boundary09856 screenA230300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9824 screenA230300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09856_09888 : List CellEndpoint := [
  ⟨3512017,3795545⟩,
  ⟨3511962,3795495⟩,
  ⟨3511907,3795445⟩,
  ⟨3511853,3795394⟩,
  ⟨3511798,3795344⟩,
  ⟨3511743,3795294⟩,
  ⟨3511689,3795243⟩,
  ⟨3511634,3795193⟩,
  ⟨3511579,3795143⟩,
  ⟨3511525,3795092⟩,
  ⟨3511470,3795042⟩,
  ⟨3511415,3794992⟩,
  ⟨3511361,3794941⟩,
  ⟨3511306,3794891⟩,
  ⟨3511251,3794841⟩,
  ⟨3511197,3794791⟩,
  ⟨3511142,3794740⟩,
  ⟨3511087,3794690⟩,
  ⟨3511033,3794640⟩,
  ⟨3510978,3794590⟩,
  ⟨3510923,3794539⟩,
  ⟨3510869,3794489⟩,
  ⟨3510814,3794439⟩,
  ⟨3510760,3794389⟩,
  ⟨3510705,3794338⟩,
  ⟨3510650,3794288⟩,
  ⟨3510596,3794238⟩,
  ⟨3510541,3794188⟩,
  ⟨3510487,3794137⟩,
  ⟨3510432,3794087⟩,
  ⟨3510377,3794037⟩,
  ⟨3510323,3793987⟩
]

theorem screenA230300Block09856_09888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09856 screenA230300Boundary09888 screenA230300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9856 screenA230300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09888_09920 : List CellEndpoint := [
  ⟨3510268,3793937⟩,
  ⟨3510214,3793886⟩,
  ⟨3510159,3793836⟩,
  ⟨3510104,3793786⟩,
  ⟨3510050,3793736⟩,
  ⟨3509995,3793686⟩,
  ⟨3509941,3793636⟩,
  ⟨3509886,3793585⟩,
  ⟨3509832,3793535⟩,
  ⟨3509777,3793485⟩,
  ⟨3509723,3793435⟩,
  ⟨3509668,3793385⟩,
  ⟨3509614,3793335⟩,
  ⟨3509559,3793284⟩,
  ⟨3509504,3793234⟩,
  ⟨3509450,3793184⟩,
  ⟨3509395,3793134⟩,
  ⟨3509341,3793084⟩,
  ⟨3509286,3793034⟩,
  ⟨3509232,3792984⟩,
  ⟨3509177,3792934⟩,
  ⟨3509123,3792884⟩,
  ⟨3509068,3792833⟩,
  ⟨3509014,3792783⟩,
  ⟨3508960,3792733⟩,
  ⟨3508905,3792683⟩,
  ⟨3508851,3792633⟩,
  ⟨3508796,3792583⟩,
  ⟨3508742,3792533⟩,
  ⟨3508687,3792483⟩,
  ⟨3508633,3792433⟩,
  ⟨3508578,3792383⟩
]

theorem screenA230300Block09888_09920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09888 screenA230300Boundary09920 screenA230300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9888 screenA230300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09920_09952 : List CellEndpoint := [
  ⟨3508524,3792333⟩,
  ⟨3508469,3792283⟩,
  ⟨3508415,3792233⟩,
  ⟨3508361,3792183⟩,
  ⟨3508306,3792133⟩,
  ⟨3508252,3792082⟩,
  ⟨3508197,3792032⟩,
  ⟨3508143,3791982⟩,
  ⟨3508089,3791932⟩,
  ⟨3508034,3791882⟩,
  ⟨3507980,3791832⟩,
  ⟨3507925,3791782⟩,
  ⟨3507871,3791732⟩,
  ⟨3507817,3791682⟩,
  ⟨3507762,3791632⟩,
  ⟨3507708,3791582⟩,
  ⟨3507654,3791532⟩,
  ⟨3507599,3791482⟩,
  ⟨3507545,3791432⟩,
  ⟨3507491,3791382⟩,
  ⟨3507436,3791333⟩,
  ⟨3507382,3791283⟩,
  ⟨3507327,3791233⟩,
  ⟨3507273,3791183⟩,
  ⟨3507219,3791133⟩,
  ⟨3507165,3791083⟩,
  ⟨3507110,3791033⟩,
  ⟨3507056,3790983⟩,
  ⟨3507002,3790933⟩,
  ⟨3506947,3790883⟩,
  ⟨3506893,3790833⟩,
  ⟨3506839,3790783⟩
]

theorem screenA230300Block09920_09952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09920 screenA230300Boundary09952 screenA230300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9920 screenA230300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09952_09984 : List CellEndpoint := [
  ⟨3506784,3790733⟩,
  ⟨3506730,3790683⟩,
  ⟨3506676,3790633⟩,
  ⟨3506622,3790584⟩,
  ⟨3506567,3790534⟩,
  ⟨3506513,3790484⟩,
  ⟨3506459,3790434⟩,
  ⟨3506405,3790384⟩,
  ⟨3506350,3790334⟩,
  ⟨3506296,3790284⟩,
  ⟨3506242,3790234⟩,
  ⟨3506188,3790185⟩,
  ⟨3506133,3790135⟩,
  ⟨3506079,3790085⟩,
  ⟨3506025,3790035⟩,
  ⟨3505971,3789985⟩,
  ⟨3505916,3789935⟩,
  ⟨3505862,3789885⟩,
  ⟨3505808,3789836⟩,
  ⟨3505754,3789786⟩,
  ⟨3505700,3789736⟩,
  ⟨3505645,3789686⟩,
  ⟨3505591,3789636⟩,
  ⟨3505537,3789587⟩,
  ⟨3505483,3789537⟩,
  ⟨3505429,3789487⟩,
  ⟨3505375,3789437⟩,
  ⟨3505320,3789387⟩,
  ⟨3505266,3789338⟩,
  ⟨3505212,3789288⟩,
  ⟨3505158,3789238⟩,
  ⟨3505104,3789188⟩
]

theorem screenA230300Block09952_09984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09952 screenA230300Boundary09984 screenA230300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9952 screenA230300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09984_10016 : List CellEndpoint := [
  ⟨3505050,3789138⟩,
  ⟨3504995,3789089⟩,
  ⟨3504941,3789039⟩,
  ⟨3504887,3788989⟩,
  ⟨3504833,3788939⟩,
  ⟨3504779,3788890⟩,
  ⟨3504725,3788840⟩,
  ⟨3504671,3788790⟩,
  ⟨3504617,3788740⟩,
  ⟨3504562,3788691⟩,
  ⟨3504508,3788641⟩,
  ⟨3504454,3788591⟩,
  ⟨3504400,3788541⟩,
  ⟨3504346,3788492⟩,
  ⟨3504292,3788442⟩,
  ⟨3504238,3788392⟩,
  ⟨3504184,3788343⟩,
  ⟨3504130,3788293⟩,
  ⟨3504076,3788243⟩,
  ⟨3504021,3788194⟩,
  ⟨3503967,3788144⟩,
  ⟨3503913,3788094⟩,
  ⟨3503859,3788045⟩,
  ⟨3503805,3787995⟩,
  ⟨3503751,3787945⟩,
  ⟨3503697,3787896⟩,
  ⟨3503643,3787846⟩,
  ⟨3503589,3787796⟩,
  ⟨3503535,3787747⟩,
  ⟨3503481,3787697⟩,
  ⟨3503427,3787647⟩,
  ⟨3503373,3787598⟩
]

theorem screenA230300Block09984_10016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09984 screenA230300Boundary10016 screenA230300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9984 screenA230300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10016_10048 : List CellEndpoint := [
  ⟨3503319,3787548⟩,
  ⟨3503265,3787498⟩,
  ⟨3503211,3787449⟩,
  ⟨3503157,3787399⟩,
  ⟨3503103,3787350⟩,
  ⟨3503049,3787300⟩,
  ⟨3502995,3787250⟩,
  ⟨3502941,3787201⟩,
  ⟨3502887,3787151⟩,
  ⟨3502833,3787102⟩,
  ⟨3502779,3787052⟩,
  ⟨3502725,3787002⟩,
  ⟨3502671,3786953⟩,
  ⟨3502617,3786903⟩,
  ⟨3502563,3786854⟩,
  ⟨3502509,3786804⟩,
  ⟨3502455,3786755⟩,
  ⟨3502401,3786705⟩,
  ⟨3502347,3786655⟩,
  ⟨3502293,3786606⟩,
  ⟨3502239,3786556⟩,
  ⟨3502186,3786507⟩,
  ⟨3502132,3786457⟩,
  ⟨3502078,3786408⟩,
  ⟨3502024,3786358⟩,
  ⟨3501970,3786309⟩,
  ⟨3501916,3786259⟩,
  ⟨3501862,3786210⟩,
  ⟨3501808,3786160⟩,
  ⟨3501754,3786111⟩,
  ⟨3501700,3786061⟩,
  ⟨3501647,3786012⟩
]

theorem screenA230300Block10016_10048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10016 screenA230300Boundary10048 screenA230300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10016 screenA230300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10048_10080 : List CellEndpoint := [
  ⟨3501593,3785962⟩,
  ⟨3501539,3785913⟩,
  ⟨3501485,3785863⟩,
  ⟨3501431,3785814⟩,
  ⟨3501377,3785764⟩,
  ⟨3501323,3785715⟩,
  ⟨3501270,3785665⟩,
  ⟨3501216,3785616⟩,
  ⟨3501162,3785566⟩,
  ⟨3501108,3785517⟩,
  ⟨3501054,3785467⟩,
  ⟨3501000,3785418⟩,
  ⟨3500947,3785369⟩,
  ⟨3500893,3785319⟩,
  ⟨3500839,3785270⟩,
  ⟨3500785,3785220⟩,
  ⟨3500731,3785171⟩,
  ⟨3500678,3785121⟩,
  ⟨3500624,3785072⟩,
  ⟨3500570,3785023⟩,
  ⟨3500516,3784973⟩,
  ⟨3500462,3784924⟩,
  ⟨3500409,3784874⟩,
  ⟨3500355,3784825⟩,
  ⟨3500301,3784776⟩,
  ⟨3500247,3784726⟩,
  ⟨3500194,3784677⟩,
  ⟨3500140,3784628⟩,
  ⟨3500086,3784578⟩,
  ⟨3500032,3784529⟩,
  ⟨3499979,3784479⟩,
  ⟨3499925,3784430⟩
]

theorem screenA230300Block10048_10080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10048 screenA230300Boundary10080 screenA230300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10048 screenA230300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10080_10112 : List CellEndpoint := [
  ⟨3499871,3784381⟩,
  ⟨3499817,3784331⟩,
  ⟨3499764,3784282⟩,
  ⟨3499710,3784233⟩,
  ⟨3499656,3784183⟩,
  ⟨3499603,3784134⟩,
  ⟨3499549,3784085⟩,
  ⟨3499495,3784035⟩,
  ⟨3499441,3783986⟩,
  ⟨3499388,3783937⟩,
  ⟨3499334,3783887⟩,
  ⟨3499280,3783838⟩,
  ⟨3499227,3783789⟩,
  ⟨3499173,3783740⟩,
  ⟨3499119,3783690⟩,
  ⟨3499066,3783641⟩,
  ⟨3499012,3783592⟩,
  ⟨3498958,3783542⟩,
  ⟨3498905,3783493⟩,
  ⟨3498851,3783444⟩,
  ⟨3498797,3783395⟩,
  ⟨3498744,3783345⟩,
  ⟨3498690,3783296⟩,
  ⟨3498636,3783247⟩,
  ⟨3498583,3783198⟩,
  ⟨3498529,3783148⟩,
  ⟨3498476,3783099⟩,
  ⟨3498422,3783050⟩,
  ⟨3498368,3783001⟩,
  ⟨3498315,3782951⟩,
  ⟨3498261,3782902⟩,
  ⟨3498207,3782853⟩
]

theorem screenA230300Block10080_10112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10080 screenA230300Boundary10112 screenA230300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10080 screenA230300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10112_10144 : List CellEndpoint := [
  ⟨3498154,3782804⟩,
  ⟨3498100,3782755⟩,
  ⟨3498047,3782705⟩,
  ⟨3497993,3782656⟩,
  ⟨3497940,3782607⟩,
  ⟨3497886,3782558⟩,
  ⟨3497832,3782509⟩,
  ⟨3497779,3782459⟩,
  ⟨3497725,3782410⟩,
  ⟨3497672,3782361⟩,
  ⟨3497618,3782312⟩,
  ⟨3497565,3782263⟩,
  ⟨3497511,3782213⟩,
  ⟨3497457,3782164⟩,
  ⟨3497404,3782115⟩,
  ⟨3497350,3782066⟩,
  ⟨3497297,3782017⟩,
  ⟨3497243,3781968⟩,
  ⟨3497190,3781919⟩,
  ⟨3497136,3781869⟩,
  ⟨3497083,3781820⟩,
  ⟨3497029,3781771⟩,
  ⟨3496976,3781722⟩,
  ⟨3496922,3781673⟩,
  ⟨3496869,3781624⟩,
  ⟨3496815,3781575⟩,
  ⟨3496762,3781526⟩,
  ⟨3496708,3781477⟩,
  ⟨3496655,3781427⟩,
  ⟨3496601,3781378⟩,
  ⟨3496548,3781329⟩,
  ⟨3496494,3781280⟩
]

theorem screenA230300Block10112_10144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10112 screenA230300Boundary10144 screenA230300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10112 screenA230300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10144_10176 : List CellEndpoint := [
  ⟨3496441,3781231⟩,
  ⟨3496387,3781182⟩,
  ⟨3496334,3781133⟩,
  ⟨3496281,3781084⟩,
  ⟨3496227,3781035⟩,
  ⟨3496174,3780986⟩,
  ⟨3496120,3780937⟩,
  ⟨3496067,3780888⟩,
  ⟨3496013,3780839⟩,
  ⟨3495960,3780790⟩,
  ⟨3495906,3780741⟩,
  ⟨3495853,3780692⟩,
  ⟨3495800,3780643⟩,
  ⟨3495746,3780593⟩,
  ⟨3495693,3780544⟩,
  ⟨3495639,3780495⟩,
  ⟨3495586,3780446⟩,
  ⟨3495533,3780397⟩,
  ⟨3495479,3780348⟩,
  ⟨3495426,3780299⟩,
  ⟨3495372,3780250⟩,
  ⟨3495319,3780201⟩,
  ⟨3495266,3780152⟩,
  ⟨3495212,3780104⟩,
  ⟨3495159,3780055⟩,
  ⟨3495106,3780006⟩,
  ⟨3495052,3779957⟩,
  ⟨3494999,3779908⟩,
  ⟨3494946,3779859⟩,
  ⟨3494892,3779810⟩,
  ⟨3494839,3779761⟩,
  ⟨3494786,3779712⟩
]

theorem screenA230300Block10144_10176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10144 screenA230300Boundary10176 screenA230300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10144 screenA230300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10176_10208 : List CellEndpoint := [
  ⟨3494732,3779663⟩,
  ⟨3494679,3779614⟩,
  ⟨3494626,3779565⟩,
  ⟨3494572,3779516⟩,
  ⟨3494519,3779467⟩,
  ⟨3494466,3779418⟩,
  ⟨3494412,3779369⟩,
  ⟨3494359,3779320⟩,
  ⟨3494306,3779271⟩,
  ⟨3494253,3779223⟩,
  ⟨3494199,3779174⟩,
  ⟨3494146,3779125⟩,
  ⟨3494093,3779076⟩,
  ⟨3494039,3779027⟩,
  ⟨3493986,3778978⟩,
  ⟨3493933,3778929⟩,
  ⟨3493880,3778880⟩,
  ⟨3493826,3778832⟩,
  ⟨3493773,3778783⟩,
  ⟨3493720,3778734⟩,
  ⟨3493667,3778685⟩,
  ⟨3493613,3778636⟩,
  ⟨3493560,3778587⟩,
  ⟨3493507,3778538⟩,
  ⟨3493454,3778490⟩,
  ⟨3493400,3778441⟩,
  ⟨3493347,3778392⟩,
  ⟨3493294,3778343⟩,
  ⟨3493241,3778294⟩,
  ⟨3493188,3778245⟩,
  ⟨3493134,3778197⟩,
  ⟨3493081,3778148⟩
]

theorem screenA230300Block10176_10208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10176 screenA230300Boundary10208 screenA230300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10176 screenA230300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10208_10240 : List CellEndpoint := [
  ⟨3493028,3778099⟩,
  ⟨3492975,3778050⟩,
  ⟨3492922,3778001⟩,
  ⟨3492868,3777953⟩,
  ⟨3492815,3777904⟩,
  ⟨3492762,3777855⟩,
  ⟨3492709,3777806⟩,
  ⟨3492656,3777757⟩,
  ⟨3492603,3777709⟩,
  ⟨3492549,3777660⟩,
  ⟨3492496,3777611⟩,
  ⟨3492443,3777562⟩,
  ⟨3492390,3777514⟩,
  ⟨3492337,3777465⟩,
  ⟨3492284,3777416⟩,
  ⟨3492231,3777367⟩,
  ⟨3492177,3777319⟩,
  ⟨3492124,3777270⟩,
  ⟨3492071,3777221⟩,
  ⟨3492018,3777172⟩,
  ⟨3491965,3777124⟩,
  ⟨3491912,3777075⟩,
  ⟨3491859,3777026⟩,
  ⟨3491806,3776978⟩,
  ⟨3491753,3776929⟩,
  ⟨3491699,3776880⟩,
  ⟨3491646,3776831⟩,
  ⟨3491593,3776783⟩,
  ⟨3491540,3776734⟩,
  ⟨3491487,3776685⟩,
  ⟨3491434,3776637⟩,
  ⟨3491381,3776588⟩
]

theorem screenA230300Block10208_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10208 screenA230300Boundary10240 screenA230300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10208 screenA230300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09728_09792 : List CellEndpoint := screenA230300Rows09728_09760++screenA230300Rows09760_09792
theorem screenA230300Block09728_09792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09728 screenA230300Boundary09792 screenA230300Rows09728_09792 :=
  screenA230300Block09728_09760.append screenA230300Block09760_09792

def screenA230300Rows09792_09856 : List CellEndpoint := screenA230300Rows09792_09824++screenA230300Rows09824_09856
theorem screenA230300Block09792_09856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09792 screenA230300Boundary09856 screenA230300Rows09792_09856 :=
  screenA230300Block09792_09824.append screenA230300Block09824_09856

def screenA230300Rows09728_09856 : List CellEndpoint := screenA230300Rows09728_09792++screenA230300Rows09792_09856
theorem screenA230300Block09728_09856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09728 screenA230300Boundary09856 screenA230300Rows09728_09856 :=
  screenA230300Block09728_09792.append screenA230300Block09792_09856

def screenA230300Rows09856_09920 : List CellEndpoint := screenA230300Rows09856_09888++screenA230300Rows09888_09920
theorem screenA230300Block09856_09920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09856 screenA230300Boundary09920 screenA230300Rows09856_09920 :=
  screenA230300Block09856_09888.append screenA230300Block09888_09920

def screenA230300Rows09920_09984 : List CellEndpoint := screenA230300Rows09920_09952++screenA230300Rows09952_09984
theorem screenA230300Block09920_09984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09920 screenA230300Boundary09984 screenA230300Rows09920_09984 :=
  screenA230300Block09920_09952.append screenA230300Block09952_09984

def screenA230300Rows09856_09984 : List CellEndpoint := screenA230300Rows09856_09920++screenA230300Rows09920_09984
theorem screenA230300Block09856_09984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09856 screenA230300Boundary09984 screenA230300Rows09856_09984 :=
  screenA230300Block09856_09920.append screenA230300Block09920_09984

def screenA230300Rows09728_09984 : List CellEndpoint := screenA230300Rows09728_09856++screenA230300Rows09856_09984
theorem screenA230300Block09728_09984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09728 screenA230300Boundary09984 screenA230300Rows09728_09984 :=
  screenA230300Block09728_09856.append screenA230300Block09856_09984

def screenA230300Rows09984_10048 : List CellEndpoint := screenA230300Rows09984_10016++screenA230300Rows10016_10048
theorem screenA230300Block09984_10048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09984 screenA230300Boundary10048 screenA230300Rows09984_10048 :=
  screenA230300Block09984_10016.append screenA230300Block10016_10048

def screenA230300Rows10048_10112 : List CellEndpoint := screenA230300Rows10048_10080++screenA230300Rows10080_10112
theorem screenA230300Block10048_10112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10048 screenA230300Boundary10112 screenA230300Rows10048_10112 :=
  screenA230300Block10048_10080.append screenA230300Block10080_10112

def screenA230300Rows09984_10112 : List CellEndpoint := screenA230300Rows09984_10048++screenA230300Rows10048_10112
theorem screenA230300Block09984_10112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09984 screenA230300Boundary10112 screenA230300Rows09984_10112 :=
  screenA230300Block09984_10048.append screenA230300Block10048_10112

def screenA230300Rows10112_10176 : List CellEndpoint := screenA230300Rows10112_10144++screenA230300Rows10144_10176
theorem screenA230300Block10112_10176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10112 screenA230300Boundary10176 screenA230300Rows10112_10176 :=
  screenA230300Block10112_10144.append screenA230300Block10144_10176

def screenA230300Rows10176_10240 : List CellEndpoint := screenA230300Rows10176_10208++screenA230300Rows10208_10240
theorem screenA230300Block10176_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10176 screenA230300Boundary10240 screenA230300Rows10176_10240 :=
  screenA230300Block10176_10208.append screenA230300Block10208_10240

def screenA230300Rows10112_10240 : List CellEndpoint := screenA230300Rows10112_10176++screenA230300Rows10176_10240
theorem screenA230300Block10112_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10112 screenA230300Boundary10240 screenA230300Rows10112_10240 :=
  screenA230300Block10112_10176.append screenA230300Block10176_10240

def screenA230300Rows09984_10240 : List CellEndpoint := screenA230300Rows09984_10112++screenA230300Rows10112_10240
theorem screenA230300Block09984_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09984 screenA230300Boundary10240 screenA230300Rows09984_10240 :=
  screenA230300Block09984_10112.append screenA230300Block10112_10240

def screenA230300Rows09728_10240 : List CellEndpoint := screenA230300Rows09728_09984++screenA230300Rows09984_10240
theorem screenA230300Block09728_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09728 screenA230300Boundary10240 screenA230300Rows09728_10240 :=
  screenA230300Block09728_09984.append screenA230300Block09984_10240

end V8.RealModel.ScreenGrid
