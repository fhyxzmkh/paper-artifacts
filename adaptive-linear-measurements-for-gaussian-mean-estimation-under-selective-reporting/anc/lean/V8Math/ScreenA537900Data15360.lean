import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows15360_15392 : List CellEndpoint := [
  ⟨3509174,3799914⟩,
  ⟨3509137,3799881⟩,
  ⟨3509101,3799849⟩,
  ⟨3509064,3799817⟩,
  ⟨3509028,3799785⟩,
  ⟨3508992,3799752⟩,
  ⟨3508955,3799720⟩,
  ⟨3508919,3799688⟩,
  ⟨3508883,3799656⟩,
  ⟨3508846,3799623⟩,
  ⟨3508810,3799591⟩,
  ⟨3508773,3799559⟩,
  ⟨3508737,3799527⟩,
  ⟨3508701,3799494⟩,
  ⟨3508664,3799462⟩,
  ⟨3508628,3799430⟩,
  ⟨3508592,3799398⟩,
  ⟨3508555,3799365⟩,
  ⟨3508519,3799333⟩,
  ⟨3508482,3799301⟩,
  ⟨3508446,3799269⟩,
  ⟨3508410,3799236⟩,
  ⟨3508373,3799204⟩,
  ⟨3508337,3799172⟩,
  ⟨3508301,3799140⟩,
  ⟨3508264,3799108⟩,
  ⟨3508228,3799075⟩,
  ⟨3508192,3799043⟩,
  ⟨3508155,3799011⟩,
  ⟨3508119,3798979⟩,
  ⟨3508083,3798946⟩,
  ⟨3508046,3798914⟩
]

theorem screenA537900Block15360_15392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary15392 screenA537900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15360 screenA537900Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15392_15424 : List CellEndpoint := [
  ⟨3508010,3798882⟩,
  ⟨3507974,3798850⟩,
  ⟨3507937,3798818⟩,
  ⟨3507901,3798785⟩,
  ⟨3507865,3798753⟩,
  ⟨3507828,3798721⟩,
  ⟨3507792,3798689⟩,
  ⟨3507756,3798657⟩,
  ⟨3507719,3798624⟩,
  ⟨3507683,3798592⟩,
  ⟨3507647,3798560⟩,
  ⟨3507610,3798528⟩,
  ⟨3507574,3798496⟩,
  ⟨3507538,3798463⟩,
  ⟨3507501,3798431⟩,
  ⟨3507465,3798399⟩,
  ⟨3507429,3798367⟩,
  ⟨3507392,3798335⟩,
  ⟨3507356,3798303⟩,
  ⟨3507320,3798270⟩,
  ⟨3507284,3798238⟩,
  ⟨3507247,3798206⟩,
  ⟨3507211,3798174⟩,
  ⟨3507175,3798142⟩,
  ⟨3507138,3798110⟩,
  ⟨3507102,3798077⟩,
  ⟨3507066,3798045⟩,
  ⟨3507030,3798013⟩,
  ⟨3506993,3797981⟩,
  ⟨3506957,3797949⟩,
  ⟨3506921,3797917⟩,
  ⟨3506884,3797884⟩
]

theorem screenA537900Block15392_15424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15392 screenA537900Boundary15424 screenA537900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15392 screenA537900Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15424_15456 : List CellEndpoint := [
  ⟨3506848,3797852⟩,
  ⟨3506812,3797820⟩,
  ⟨3506776,3797788⟩,
  ⟨3506739,3797756⟩,
  ⟨3506703,3797724⟩,
  ⟨3506667,3797692⟩,
  ⟨3506631,3797659⟩,
  ⟨3506594,3797627⟩,
  ⟨3506558,3797595⟩,
  ⟨3506522,3797563⟩,
  ⟨3506485,3797531⟩,
  ⟨3506449,3797499⟩,
  ⟨3506413,3797467⟩,
  ⟨3506377,3797434⟩,
  ⟨3506340,3797402⟩,
  ⟨3506304,3797370⟩,
  ⟨3506268,3797338⟩,
  ⟨3506232,3797306⟩,
  ⟨3506196,3797274⟩,
  ⟨3506159,3797242⟩,
  ⟨3506123,3797210⟩,
  ⟨3506087,3797178⟩,
  ⟨3506051,3797145⟩,
  ⟨3506014,3797113⟩,
  ⟨3505978,3797081⟩,
  ⟨3505942,3797049⟩,
  ⟨3505906,3797017⟩,
  ⟨3505869,3796985⟩,
  ⟨3505833,3796953⟩,
  ⟨3505797,3796921⟩,
  ⟨3505761,3796889⟩,
  ⟨3505724,3796857⟩
]

theorem screenA537900Block15424_15456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15424 screenA537900Boundary15456 screenA537900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15424 screenA537900Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15456_15488 : List CellEndpoint := [
  ⟨3505688,3796824⟩,
  ⟨3505652,3796792⟩,
  ⟨3505616,3796760⟩,
  ⟨3505580,3796728⟩,
  ⟨3505543,3796696⟩,
  ⟨3505507,3796664⟩,
  ⟨3505471,3796632⟩,
  ⟨3505435,3796600⟩,
  ⟨3505399,3796568⟩,
  ⟨3505362,3796536⟩,
  ⟨3505326,3796504⟩,
  ⟨3505290,3796472⟩,
  ⟨3505254,3796439⟩,
  ⟨3505217,3796407⟩,
  ⟨3505181,3796375⟩,
  ⟨3505145,3796343⟩,
  ⟨3505109,3796311⟩,
  ⟨3505073,3796279⟩,
  ⟨3505037,3796247⟩,
  ⟨3505000,3796215⟩,
  ⟨3504964,3796183⟩,
  ⟨3504928,3796151⟩,
  ⟨3504892,3796119⟩,
  ⟨3504856,3796087⟩,
  ⟨3504819,3796055⟩,
  ⟨3504783,3796023⟩,
  ⟨3504747,3795991⟩,
  ⟨3504711,3795959⟩,
  ⟨3504675,3795927⟩,
  ⟨3504639,3795895⟩,
  ⟨3504602,3795863⟩,
  ⟨3504566,3795830⟩
]

theorem screenA537900Block15456_15488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15456 screenA537900Boundary15488 screenA537900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15456 screenA537900Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15488_15520 : List CellEndpoint := [
  ⟨3504530,3795798⟩,
  ⟨3504494,3795766⟩,
  ⟨3504458,3795734⟩,
  ⟨3504422,3795702⟩,
  ⟨3504385,3795670⟩,
  ⟨3504349,3795638⟩,
  ⟨3504313,3795606⟩,
  ⟨3504277,3795574⟩,
  ⟨3504241,3795542⟩,
  ⟨3504205,3795510⟩,
  ⟨3504169,3795478⟩,
  ⟨3504132,3795446⟩,
  ⟨3504096,3795414⟩,
  ⟨3504060,3795382⟩,
  ⟨3504024,3795350⟩,
  ⟨3503988,3795318⟩,
  ⟨3503952,3795286⟩,
  ⟨3503916,3795254⟩,
  ⟨3503879,3795222⟩,
  ⟨3503843,3795190⟩,
  ⟨3503807,3795158⟩,
  ⟨3503771,3795126⟩,
  ⟨3503735,3795094⟩,
  ⟨3503699,3795062⟩,
  ⟨3503663,3795030⟩,
  ⟨3503627,3794998⟩,
  ⟨3503590,3794966⟩,
  ⟨3503554,3794934⟩,
  ⟨3503518,3794902⟩,
  ⟨3503482,3794870⟩,
  ⟨3503446,3794838⟩,
  ⟨3503410,3794806⟩
]

theorem screenA537900Block15488_15520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15488 screenA537900Boundary15520 screenA537900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15488 screenA537900Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15520_15552 : List CellEndpoint := [
  ⟨3503374,3794774⟩,
  ⟨3503338,3794742⟩,
  ⟨3503302,3794710⟩,
  ⟨3503265,3794678⟩,
  ⟨3503229,3794646⟩,
  ⟨3503193,3794615⟩,
  ⟨3503157,3794583⟩,
  ⟨3503121,3794551⟩,
  ⟨3503085,3794519⟩,
  ⟨3503049,3794487⟩,
  ⟨3503013,3794455⟩,
  ⟨3502977,3794423⟩,
  ⟨3502941,3794391⟩,
  ⟨3502905,3794359⟩,
  ⟨3502869,3794327⟩,
  ⟨3502832,3794295⟩,
  ⟨3502796,3794263⟩,
  ⟨3502760,3794231⟩,
  ⟨3502724,3794199⟩,
  ⟨3502688,3794167⟩,
  ⟨3502652,3794135⟩,
  ⟨3502616,3794103⟩,
  ⟨3502580,3794071⟩,
  ⟨3502544,3794039⟩,
  ⟨3502508,3794008⟩,
  ⟨3502472,3793976⟩,
  ⟨3502436,3793944⟩,
  ⟨3502400,3793912⟩,
  ⟨3502364,3793880⟩,
  ⟨3502328,3793848⟩,
  ⟨3502291,3793816⟩,
  ⟨3502255,3793784⟩
]

theorem screenA537900Block15520_15552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15520 screenA537900Boundary15552 screenA537900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15520 screenA537900Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15552_15584 : List CellEndpoint := [
  ⟨3502219,3793752⟩,
  ⟨3502183,3793720⟩,
  ⟨3502147,3793688⟩,
  ⟨3502111,3793656⟩,
  ⟨3502075,3793624⟩,
  ⟨3502039,3793593⟩,
  ⟨3502003,3793561⟩,
  ⟨3501967,3793529⟩,
  ⟨3501931,3793497⟩,
  ⟨3501895,3793465⟩,
  ⟨3501859,3793433⟩,
  ⟨3501823,3793401⟩,
  ⟨3501787,3793369⟩,
  ⟨3501751,3793337⟩,
  ⟨3501715,3793305⟩,
  ⟨3501679,3793274⟩,
  ⟨3501643,3793242⟩,
  ⟨3501607,3793210⟩,
  ⟨3501571,3793178⟩,
  ⟨3501535,3793146⟩,
  ⟨3501499,3793114⟩,
  ⟨3501463,3793082⟩,
  ⟨3501427,3793050⟩,
  ⟨3501391,3793019⟩,
  ⟨3501355,3792987⟩,
  ⟨3501319,3792955⟩,
  ⟨3501283,3792923⟩,
  ⟨3501247,3792891⟩,
  ⟨3501211,3792859⟩,
  ⟨3501175,3792827⟩,
  ⟨3501139,3792795⟩,
  ⟨3501103,3792764⟩
]

theorem screenA537900Block15552_15584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15552 screenA537900Boundary15584 screenA537900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15552 screenA537900Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15584_15616 : List CellEndpoint := [
  ⟨3501067,3792732⟩,
  ⟨3501031,3792700⟩,
  ⟨3500995,3792668⟩,
  ⟨3500959,3792636⟩,
  ⟨3500923,3792604⟩,
  ⟨3500887,3792572⟩,
  ⟨3500851,3792541⟩,
  ⟨3500815,3792509⟩,
  ⟨3500779,3792477⟩,
  ⟨3500743,3792445⟩,
  ⟨3500707,3792413⟩,
  ⟨3500671,3792381⟩,
  ⟨3500635,3792350⟩,
  ⟨3500599,3792318⟩,
  ⟨3500563,3792286⟩,
  ⟨3500527,3792254⟩,
  ⟨3500491,3792222⟩,
  ⟨3500455,3792190⟩,
  ⟨3500419,3792159⟩,
  ⟨3500383,3792127⟩,
  ⟨3500347,3792095⟩,
  ⟨3500311,3792063⟩,
  ⟨3500275,3792031⟩,
  ⟨3500239,3791999⟩,
  ⟨3500204,3791968⟩,
  ⟨3500168,3791936⟩,
  ⟨3500132,3791904⟩,
  ⟨3500096,3791872⟩,
  ⟨3500060,3791840⟩,
  ⟨3500024,3791809⟩,
  ⟨3499988,3791777⟩,
  ⟨3499952,3791745⟩
]

theorem screenA537900Block15584_15616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15584 screenA537900Boundary15616 screenA537900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15584 screenA537900Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15616_15648 : List CellEndpoint := [
  ⟨3499916,3791713⟩,
  ⟨3499880,3791681⟩,
  ⟨3499844,3791650⟩,
  ⟨3499808,3791618⟩,
  ⟨3499772,3791586⟩,
  ⟨3499736,3791554⟩,
  ⟨3499700,3791522⟩,
  ⟨3499664,3791491⟩,
  ⟨3499629,3791459⟩,
  ⟨3499593,3791427⟩,
  ⟨3499557,3791395⟩,
  ⟨3499521,3791364⟩,
  ⟨3499485,3791332⟩,
  ⟨3499449,3791300⟩,
  ⟨3499413,3791268⟩,
  ⟨3499377,3791236⟩,
  ⟨3499341,3791205⟩,
  ⟨3499305,3791173⟩,
  ⟨3499269,3791141⟩,
  ⟨3499234,3791109⟩,
  ⟨3499198,3791078⟩,
  ⟨3499162,3791046⟩,
  ⟨3499126,3791014⟩,
  ⟨3499090,3790982⟩,
  ⟨3499054,3790951⟩,
  ⟨3499018,3790919⟩,
  ⟨3498982,3790887⟩,
  ⟨3498946,3790855⟩,
  ⟨3498910,3790824⟩,
  ⟨3498875,3790792⟩,
  ⟨3498839,3790760⟩,
  ⟨3498803,3790728⟩
]

theorem screenA537900Block15616_15648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15616 screenA537900Boundary15648 screenA537900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15616 screenA537900Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15648_15680 : List CellEndpoint := [
  ⟨3498767,3790697⟩,
  ⟨3498731,3790665⟩,
  ⟨3498695,3790633⟩,
  ⟨3498659,3790601⟩,
  ⟨3498623,3790570⟩,
  ⟨3498588,3790538⟩,
  ⟨3498552,3790506⟩,
  ⟨3498516,3790474⟩,
  ⟨3498480,3790443⟩,
  ⟨3498444,3790411⟩,
  ⟨3498408,3790379⟩,
  ⟨3498372,3790347⟩,
  ⟨3498337,3790316⟩,
  ⟨3498301,3790284⟩,
  ⟨3498265,3790252⟩,
  ⟨3498229,3790221⟩,
  ⟨3498193,3790189⟩,
  ⟨3498157,3790157⟩,
  ⟨3498121,3790125⟩,
  ⟨3498086,3790094⟩,
  ⟨3498050,3790062⟩,
  ⟨3498014,3790030⟩,
  ⟨3497978,3789999⟩,
  ⟨3497942,3789967⟩,
  ⟨3497906,3789935⟩,
  ⟨3497871,3789904⟩,
  ⟨3497835,3789872⟩,
  ⟨3497799,3789840⟩,
  ⟨3497763,3789808⟩,
  ⟨3497727,3789777⟩,
  ⟨3497691,3789745⟩,
  ⟨3497656,3789713⟩
]

theorem screenA537900Block15648_15680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15648 screenA537900Boundary15680 screenA537900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15648 screenA537900Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15680_15712 : List CellEndpoint := [
  ⟨3497620,3789682⟩,
  ⟨3497584,3789650⟩,
  ⟨3497548,3789618⟩,
  ⟨3497512,3789587⟩,
  ⟨3497477,3789555⟩,
  ⟨3497441,3789523⟩,
  ⟨3497405,3789492⟩,
  ⟨3497369,3789460⟩,
  ⟨3497333,3789428⟩,
  ⟨3497297,3789397⟩,
  ⟨3497262,3789365⟩,
  ⟨3497226,3789333⟩,
  ⟨3497190,3789302⟩,
  ⟨3497154,3789270⟩,
  ⟨3497118,3789238⟩,
  ⟨3497083,3789207⟩,
  ⟨3497047,3789175⟩,
  ⟨3497011,3789143⟩,
  ⟨3496975,3789112⟩,
  ⟨3496940,3789080⟩,
  ⟨3496904,3789048⟩,
  ⟨3496868,3789017⟩,
  ⟨3496832,3788985⟩,
  ⟨3496796,3788953⟩,
  ⟨3496761,3788922⟩,
  ⟨3496725,3788890⟩,
  ⟨3496689,3788858⟩,
  ⟨3496653,3788827⟩,
  ⟨3496618,3788795⟩,
  ⟨3496582,3788764⟩,
  ⟨3496546,3788732⟩,
  ⟨3496510,3788700⟩
]

theorem screenA537900Block15680_15712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15680 screenA537900Boundary15712 screenA537900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15680 screenA537900Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15712_15744 : List CellEndpoint := [
  ⟨3496475,3788669⟩,
  ⟨3496439,3788637⟩,
  ⟨3496403,3788605⟩,
  ⟨3496367,3788574⟩,
  ⟨3496331,3788542⟩,
  ⟨3496296,3788511⟩,
  ⟨3496260,3788479⟩,
  ⟨3496224,3788447⟩,
  ⟨3496188,3788416⟩,
  ⟨3496153,3788384⟩,
  ⟨3496117,3788352⟩,
  ⟨3496081,3788321⟩,
  ⟨3496046,3788289⟩,
  ⟨3496010,3788258⟩,
  ⟨3495974,3788226⟩,
  ⟨3495938,3788194⟩,
  ⟨3495903,3788163⟩,
  ⟨3495867,3788131⟩,
  ⟨3495831,3788100⟩,
  ⟨3495795,3788068⟩,
  ⟨3495760,3788036⟩,
  ⟨3495724,3788005⟩,
  ⟨3495688,3787973⟩,
  ⟨3495652,3787942⟩,
  ⟨3495617,3787910⟩,
  ⟨3495581,3787878⟩,
  ⟨3495545,3787847⟩,
  ⟨3495510,3787815⟩,
  ⟨3495474,3787784⟩,
  ⟨3495438,3787752⟩,
  ⟨3495402,3787721⟩,
  ⟨3495367,3787689⟩
]

theorem screenA537900Block15712_15744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15712 screenA537900Boundary15744 screenA537900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15712 screenA537900Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15744_15776 : List CellEndpoint := [
  ⟨3495331,3787657⟩,
  ⟨3495295,3787626⟩,
  ⟨3495260,3787594⟩,
  ⟨3495224,3787563⟩,
  ⟨3495188,3787531⟩,
  ⟨3495153,3787500⟩,
  ⟨3495117,3787468⟩,
  ⟨3495081,3787436⟩,
  ⟨3495045,3787405⟩,
  ⟨3495010,3787373⟩,
  ⟨3494974,3787342⟩,
  ⟨3494938,3787310⟩,
  ⟨3494903,3787279⟩,
  ⟨3494867,3787247⟩,
  ⟨3494831,3787216⟩,
  ⟨3494796,3787184⟩,
  ⟨3494760,3787153⟩,
  ⟨3494724,3787121⟩,
  ⟨3494689,3787089⟩,
  ⟨3494653,3787058⟩,
  ⟨3494617,3787026⟩,
  ⟨3494582,3786995⟩,
  ⟨3494546,3786963⟩,
  ⟨3494510,3786932⟩,
  ⟨3494474,3786900⟩,
  ⟨3494439,3786869⟩,
  ⟨3494403,3786837⟩,
  ⟨3494367,3786806⟩,
  ⟨3494332,3786774⟩,
  ⟨3494296,3786743⟩,
  ⟨3494261,3786711⟩,
  ⟨3494225,3786680⟩
]

theorem screenA537900Block15744_15776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15744 screenA537900Boundary15776 screenA537900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15744 screenA537900Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15776_15808 : List CellEndpoint := [
  ⟨3494189,3786648⟩,
  ⟨3494154,3786617⟩,
  ⟨3494118,3786585⟩,
  ⟨3494082,3786553⟩,
  ⟨3494047,3786522⟩,
  ⟨3494011,3786490⟩,
  ⟨3493975,3786459⟩,
  ⟨3493940,3786427⟩,
  ⟨3493904,3786396⟩,
  ⟨3493868,3786364⟩,
  ⟨3493833,3786333⟩,
  ⟨3493797,3786301⟩,
  ⟨3493761,3786270⟩,
  ⟨3493726,3786238⟩,
  ⟨3493690,3786207⟩,
  ⟨3493655,3786176⟩,
  ⟨3493619,3786144⟩,
  ⟨3493583,3786113⟩,
  ⟨3493548,3786081⟩,
  ⟨3493512,3786050⟩,
  ⟨3493476,3786018⟩,
  ⟨3493441,3785987⟩,
  ⟨3493405,3785955⟩,
  ⟨3493370,3785924⟩,
  ⟨3493334,3785892⟩,
  ⟨3493298,3785861⟩,
  ⟨3493263,3785829⟩,
  ⟨3493227,3785798⟩,
  ⟨3493192,3785766⟩,
  ⟨3493156,3785735⟩,
  ⟨3493120,3785703⟩,
  ⟨3493085,3785672⟩
]

theorem screenA537900Block15776_15808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15776 screenA537900Boundary15808 screenA537900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15776 screenA537900Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15808_15840 : List CellEndpoint := [
  ⟨3493049,3785640⟩,
  ⟨3493014,3785609⟩,
  ⟨3492978,3785578⟩,
  ⟨3492942,3785546⟩,
  ⟨3492907,3785515⟩,
  ⟨3492871,3785483⟩,
  ⟨3492836,3785452⟩,
  ⟨3492800,3785420⟩,
  ⟨3492764,3785389⟩,
  ⟨3492729,3785357⟩,
  ⟨3492693,3785326⟩,
  ⟨3492658,3785295⟩,
  ⟨3492622,3785263⟩,
  ⟨3492586,3785232⟩,
  ⟨3492551,3785200⟩,
  ⟨3492515,3785169⟩,
  ⟨3492480,3785137⟩,
  ⟨3492444,3785106⟩,
  ⟨3492409,3785074⟩,
  ⟨3492373,3785043⟩,
  ⟨3492338,3785012⟩,
  ⟨3492302,3784980⟩,
  ⟨3492266,3784949⟩,
  ⟨3492231,3784917⟩,
  ⟨3492195,3784886⟩,
  ⟨3492160,3784855⟩,
  ⟨3492124,3784823⟩,
  ⟨3492089,3784792⟩,
  ⟨3492053,3784760⟩,
  ⟨3492018,3784729⟩,
  ⟨3491982,3784697⟩,
  ⟨3491946,3784666⟩
]

theorem screenA537900Block15808_15840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15808 screenA537900Boundary15840 screenA537900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15808 screenA537900Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15840_15872 : List CellEndpoint := [
  ⟨3491911,3784635⟩,
  ⟨3491875,3784603⟩,
  ⟨3491840,3784572⟩,
  ⟨3491804,3784540⟩,
  ⟨3491769,3784509⟩,
  ⟨3491733,3784478⟩,
  ⟨3491698,3784446⟩,
  ⟨3491662,3784415⟩,
  ⟨3491627,3784383⟩,
  ⟨3491591,3784352⟩,
  ⟨3491556,3784321⟩,
  ⟨3491520,3784289⟩,
  ⟨3491485,3784258⟩,
  ⟨3491449,3784227⟩,
  ⟨3491413,3784195⟩,
  ⟨3491378,3784164⟩,
  ⟨3491342,3784132⟩,
  ⟨3491307,3784101⟩,
  ⟨3491271,3784070⟩,
  ⟨3491236,3784038⟩,
  ⟨3491200,3784007⟩,
  ⟨3491165,3783976⟩,
  ⟨3491129,3783944⟩,
  ⟨3491094,3783913⟩,
  ⟨3491058,3783881⟩,
  ⟨3491023,3783850⟩,
  ⟨3490987,3783819⟩,
  ⟨3490952,3783787⟩,
  ⟨3490916,3783756⟩,
  ⟨3490881,3783725⟩,
  ⟨3490845,3783693⟩,
  ⟨3490810,3783662⟩
]

theorem screenA537900Block15840_15872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15840 screenA537900Boundary15872 screenA537900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15840 screenA537900Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15360_15424 : List CellEndpoint := screenA537900Rows15360_15392++screenA537900Rows15392_15424
theorem screenA537900Block15360_15424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary15424 screenA537900Rows15360_15424 :=
  screenA537900Block15360_15392.append screenA537900Block15392_15424

def screenA537900Rows15424_15488 : List CellEndpoint := screenA537900Rows15424_15456++screenA537900Rows15456_15488
theorem screenA537900Block15424_15488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15424 screenA537900Boundary15488 screenA537900Rows15424_15488 :=
  screenA537900Block15424_15456.append screenA537900Block15456_15488

def screenA537900Rows15360_15488 : List CellEndpoint := screenA537900Rows15360_15424++screenA537900Rows15424_15488
theorem screenA537900Block15360_15488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary15488 screenA537900Rows15360_15488 :=
  screenA537900Block15360_15424.append screenA537900Block15424_15488

def screenA537900Rows15488_15552 : List CellEndpoint := screenA537900Rows15488_15520++screenA537900Rows15520_15552
theorem screenA537900Block15488_15552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15488 screenA537900Boundary15552 screenA537900Rows15488_15552 :=
  screenA537900Block15488_15520.append screenA537900Block15520_15552

def screenA537900Rows15552_15616 : List CellEndpoint := screenA537900Rows15552_15584++screenA537900Rows15584_15616
theorem screenA537900Block15552_15616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15552 screenA537900Boundary15616 screenA537900Rows15552_15616 :=
  screenA537900Block15552_15584.append screenA537900Block15584_15616

def screenA537900Rows15488_15616 : List CellEndpoint := screenA537900Rows15488_15552++screenA537900Rows15552_15616
theorem screenA537900Block15488_15616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15488 screenA537900Boundary15616 screenA537900Rows15488_15616 :=
  screenA537900Block15488_15552.append screenA537900Block15552_15616

def screenA537900Rows15360_15616 : List CellEndpoint := screenA537900Rows15360_15488++screenA537900Rows15488_15616
theorem screenA537900Block15360_15616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary15616 screenA537900Rows15360_15616 :=
  screenA537900Block15360_15488.append screenA537900Block15488_15616

def screenA537900Rows15616_15680 : List CellEndpoint := screenA537900Rows15616_15648++screenA537900Rows15648_15680
theorem screenA537900Block15616_15680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15616 screenA537900Boundary15680 screenA537900Rows15616_15680 :=
  screenA537900Block15616_15648.append screenA537900Block15648_15680

def screenA537900Rows15680_15744 : List CellEndpoint := screenA537900Rows15680_15712++screenA537900Rows15712_15744
theorem screenA537900Block15680_15744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15680 screenA537900Boundary15744 screenA537900Rows15680_15744 :=
  screenA537900Block15680_15712.append screenA537900Block15712_15744

def screenA537900Rows15616_15744 : List CellEndpoint := screenA537900Rows15616_15680++screenA537900Rows15680_15744
theorem screenA537900Block15616_15744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15616 screenA537900Boundary15744 screenA537900Rows15616_15744 :=
  screenA537900Block15616_15680.append screenA537900Block15680_15744

def screenA537900Rows15744_15808 : List CellEndpoint := screenA537900Rows15744_15776++screenA537900Rows15776_15808
theorem screenA537900Block15744_15808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15744 screenA537900Boundary15808 screenA537900Rows15744_15808 :=
  screenA537900Block15744_15776.append screenA537900Block15776_15808

def screenA537900Rows15808_15872 : List CellEndpoint := screenA537900Rows15808_15840++screenA537900Rows15840_15872
theorem screenA537900Block15808_15872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15808 screenA537900Boundary15872 screenA537900Rows15808_15872 :=
  screenA537900Block15808_15840.append screenA537900Block15840_15872

def screenA537900Rows15744_15872 : List CellEndpoint := screenA537900Rows15744_15808++screenA537900Rows15808_15872
theorem screenA537900Block15744_15872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15744 screenA537900Boundary15872 screenA537900Rows15744_15872 :=
  screenA537900Block15744_15808.append screenA537900Block15808_15872

def screenA537900Rows15616_15872 : List CellEndpoint := screenA537900Rows15616_15744++screenA537900Rows15744_15872
theorem screenA537900Block15616_15872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15616 screenA537900Boundary15872 screenA537900Rows15616_15872 :=
  screenA537900Block15616_15744.append screenA537900Block15744_15872

def screenA537900Rows15360_15872 : List CellEndpoint := screenA537900Rows15360_15616++screenA537900Rows15616_15872
theorem screenA537900Block15360_15872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary15872 screenA537900Rows15360_15872 :=
  screenA537900Block15360_15616.append screenA537900Block15616_15872

end V8.RealModel.ScreenGrid
