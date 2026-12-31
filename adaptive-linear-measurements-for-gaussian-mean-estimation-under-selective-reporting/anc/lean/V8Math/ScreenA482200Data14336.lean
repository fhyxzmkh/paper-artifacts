import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows14336_14368 : List CellEndpoint := [
  ⟨3516384,3804213⟩,
  ⟨3516345,3804178⟩,
  ⟨3516307,3804144⟩,
  ⟨3516268,3804109⟩,
  ⟨3516229,3804075⟩,
  ⟨3516191,3804040⟩,
  ⟨3516152,3804006⟩,
  ⟨3516114,3803971⟩,
  ⟨3516075,3803937⟩,
  ⟨3516037,3803902⟩,
  ⟨3515998,3803868⟩,
  ⟨3515959,3803833⟩,
  ⟨3515921,3803799⟩,
  ⟨3515882,3803764⟩,
  ⟨3515844,3803730⟩,
  ⟨3515805,3803695⟩,
  ⟨3515767,3803661⟩,
  ⟨3515728,3803626⟩,
  ⟨3515689,3803592⟩,
  ⟨3515651,3803557⟩,
  ⟨3515612,3803523⟩,
  ⟨3515574,3803488⟩,
  ⟨3515535,3803454⟩,
  ⟨3515497,3803419⟩,
  ⟨3515458,3803385⟩,
  ⟨3515420,3803350⟩,
  ⟨3515381,3803316⟩,
  ⟨3515343,3803281⟩,
  ⟨3515304,3803247⟩,
  ⟨3515265,3803212⟩,
  ⟨3515227,3803178⟩,
  ⟨3515188,3803143⟩
]

theorem screenA482200Block14336_14368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary14368 screenA482200Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14336 screenA482200Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14368_14400 : List CellEndpoint := [
  ⟨3515150,3803109⟩,
  ⟨3515111,3803074⟩,
  ⟨3515073,3803040⟩,
  ⟨3515034,3803005⟩,
  ⟨3514996,3802971⟩,
  ⟨3514957,3802937⟩,
  ⟨3514919,3802902⟩,
  ⟨3514880,3802868⟩,
  ⟨3514842,3802833⟩,
  ⟨3514803,3802799⟩,
  ⟨3514765,3802764⟩,
  ⟨3514726,3802730⟩,
  ⟨3514688,3802695⟩,
  ⟨3514649,3802661⟩,
  ⟨3514611,3802627⟩,
  ⟨3514572,3802592⟩,
  ⟨3514534,3802558⟩,
  ⟨3514495,3802523⟩,
  ⟨3514457,3802489⟩,
  ⟨3514418,3802454⟩,
  ⟨3514380,3802420⟩,
  ⟨3514341,3802385⟩,
  ⟨3514303,3802351⟩,
  ⟨3514264,3802317⟩,
  ⟨3514226,3802282⟩,
  ⟨3514187,3802248⟩,
  ⟨3514149,3802213⟩,
  ⟨3514110,3802179⟩,
  ⟨3514072,3802145⟩,
  ⟨3514033,3802110⟩,
  ⟨3513995,3802076⟩,
  ⟨3513957,3802041⟩
]

theorem screenA482200Block14368_14400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14368 screenA482200Boundary14400 screenA482200Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14368 screenA482200Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14400_14432 : List CellEndpoint := [
  ⟨3513918,3802007⟩,
  ⟨3513880,3801973⟩,
  ⟨3513841,3801938⟩,
  ⟨3513803,3801904⟩,
  ⟨3513764,3801869⟩,
  ⟨3513726,3801835⟩,
  ⟨3513687,3801801⟩,
  ⟨3513649,3801766⟩,
  ⟨3513611,3801732⟩,
  ⟨3513572,3801697⟩,
  ⟨3513534,3801663⟩,
  ⟨3513495,3801629⟩,
  ⟨3513457,3801594⟩,
  ⟨3513418,3801560⟩,
  ⟨3513380,3801526⟩,
  ⟨3513341,3801491⟩,
  ⟨3513303,3801457⟩,
  ⟨3513265,3801422⟩,
  ⟨3513226,3801388⟩,
  ⟨3513188,3801354⟩,
  ⟨3513149,3801319⟩,
  ⟨3513111,3801285⟩,
  ⟨3513073,3801251⟩,
  ⟨3513034,3801216⟩,
  ⟨3512996,3801182⟩,
  ⟨3512957,3801148⟩,
  ⟨3512919,3801113⟩,
  ⟨3512881,3801079⟩,
  ⟨3512842,3801044⟩,
  ⟨3512804,3801010⟩,
  ⟨3512765,3800976⟩,
  ⟨3512727,3800941⟩
]

theorem screenA482200Block14400_14432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14400 screenA482200Boundary14432 screenA482200Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14400 screenA482200Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14432_14464 : List CellEndpoint := [
  ⟨3512689,3800907⟩,
  ⟨3512650,3800873⟩,
  ⟨3512612,3800838⟩,
  ⟨3512573,3800804⟩,
  ⟨3512535,3800770⟩,
  ⟨3512497,3800735⟩,
  ⟨3512458,3800701⟩,
  ⟨3512420,3800667⟩,
  ⟨3512382,3800633⟩,
  ⟨3512343,3800598⟩,
  ⟨3512305,3800564⟩,
  ⟨3512266,3800530⟩,
  ⟨3512228,3800495⟩,
  ⟨3512190,3800461⟩,
  ⟨3512151,3800427⟩,
  ⟨3512113,3800392⟩,
  ⟨3512075,3800358⟩,
  ⟨3512036,3800324⟩,
  ⟨3511998,3800289⟩,
  ⟨3511960,3800255⟩,
  ⟨3511921,3800221⟩,
  ⟨3511883,3800187⟩,
  ⟨3511845,3800152⟩,
  ⟨3511806,3800118⟩,
  ⟨3511768,3800084⟩,
  ⟨3511730,3800049⟩,
  ⟨3511691,3800015⟩,
  ⟨3511653,3799981⟩,
  ⟨3511614,3799947⟩,
  ⟨3511576,3799912⟩,
  ⟨3511538,3799878⟩,
  ⟨3511500,3799844⟩
]

theorem screenA482200Block14432_14464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14432 screenA482200Boundary14464 screenA482200Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14432 screenA482200Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14464_14496 : List CellEndpoint := [
  ⟨3511461,3799810⟩,
  ⟨3511423,3799775⟩,
  ⟨3511385,3799741⟩,
  ⟨3511346,3799707⟩,
  ⟨3511308,3799672⟩,
  ⟨3511270,3799638⟩,
  ⟨3511231,3799604⟩,
  ⟨3511193,3799570⟩,
  ⟨3511155,3799535⟩,
  ⟨3511116,3799501⟩,
  ⟨3511078,3799467⟩,
  ⟨3511040,3799433⟩,
  ⟨3511001,3799398⟩,
  ⟨3510963,3799364⟩,
  ⟨3510925,3799330⟩,
  ⟨3510887,3799296⟩,
  ⟨3510848,3799261⟩,
  ⟨3510810,3799227⟩,
  ⟨3510772,3799193⟩,
  ⟨3510733,3799159⟩,
  ⟨3510695,3799125⟩,
  ⟨3510657,3799090⟩,
  ⟨3510619,3799056⟩,
  ⟨3510580,3799022⟩,
  ⟨3510542,3798988⟩,
  ⟨3510504,3798953⟩,
  ⟨3510465,3798919⟩,
  ⟨3510427,3798885⟩,
  ⟨3510389,3798851⟩,
  ⟨3510351,3798817⟩,
  ⟨3510312,3798782⟩,
  ⟨3510274,3798748⟩
]

theorem screenA482200Block14464_14496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14464 screenA482200Boundary14496 screenA482200Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14464 screenA482200Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14496_14528 : List CellEndpoint := [
  ⟨3510236,3798714⟩,
  ⟨3510198,3798680⟩,
  ⟨3510159,3798646⟩,
  ⟨3510121,3798611⟩,
  ⟨3510083,3798577⟩,
  ⟨3510045,3798543⟩,
  ⟨3510006,3798509⟩,
  ⟨3509968,3798475⟩,
  ⟨3509930,3798440⟩,
  ⟨3509892,3798406⟩,
  ⟨3509853,3798372⟩,
  ⟨3509815,3798338⟩,
  ⟨3509777,3798304⟩,
  ⟨3509739,3798270⟩,
  ⟨3509700,3798235⟩,
  ⟨3509662,3798201⟩,
  ⟨3509624,3798167⟩,
  ⟨3509586,3798133⟩,
  ⟨3509548,3798099⟩,
  ⟨3509509,3798065⟩,
  ⟨3509471,3798030⟩,
  ⟨3509433,3797996⟩,
  ⟨3509395,3797962⟩,
  ⟨3509356,3797928⟩,
  ⟨3509318,3797894⟩,
  ⟨3509280,3797860⟩,
  ⟨3509242,3797825⟩,
  ⟨3509204,3797791⟩,
  ⟨3509165,3797757⟩,
  ⟨3509127,3797723⟩,
  ⟨3509089,3797689⟩,
  ⟨3509051,3797655⟩
]

theorem screenA482200Block14496_14528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14496 screenA482200Boundary14528 screenA482200Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14496 screenA482200Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14528_14560 : List CellEndpoint := [
  ⟨3509013,3797621⟩,
  ⟨3508974,3797587⟩,
  ⟨3508936,3797552⟩,
  ⟨3508898,3797518⟩,
  ⟨3508860,3797484⟩,
  ⟨3508822,3797450⟩,
  ⟨3508783,3797416⟩,
  ⟨3508745,3797382⟩,
  ⟨3508707,3797348⟩,
  ⟨3508669,3797314⟩,
  ⟨3508631,3797279⟩,
  ⟨3508593,3797245⟩,
  ⟨3508554,3797211⟩,
  ⟨3508516,3797177⟩,
  ⟨3508478,3797143⟩,
  ⟨3508440,3797109⟩,
  ⟨3508402,3797075⟩,
  ⟨3508364,3797041⟩,
  ⟨3508325,3797007⟩,
  ⟨3508287,3796972⟩,
  ⟨3508249,3796938⟩,
  ⟨3508211,3796904⟩,
  ⟨3508173,3796870⟩,
  ⟨3508135,3796836⟩,
  ⟨3508096,3796802⟩,
  ⟨3508058,3796768⟩,
  ⟨3508020,3796734⟩,
  ⟨3507982,3796700⟩,
  ⟨3507944,3796666⟩,
  ⟨3507906,3796632⟩,
  ⟨3507868,3796598⟩,
  ⟨3507830,3796563⟩
]

theorem screenA482200Block14528_14560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14528 screenA482200Boundary14560 screenA482200Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14528 screenA482200Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14560_14592 : List CellEndpoint := [
  ⟨3507791,3796529⟩,
  ⟨3507753,3796495⟩,
  ⟨3507715,3796461⟩,
  ⟨3507677,3796427⟩,
  ⟨3507639,3796393⟩,
  ⟨3507601,3796359⟩,
  ⟨3507563,3796325⟩,
  ⟨3507525,3796291⟩,
  ⟨3507486,3796257⟩,
  ⟨3507448,3796223⟩,
  ⟨3507410,3796189⟩,
  ⟨3507372,3796155⟩,
  ⟨3507334,3796121⟩,
  ⟨3507296,3796087⟩,
  ⟨3507258,3796053⟩,
  ⟨3507220,3796019⟩,
  ⟨3507182,3795985⟩,
  ⟨3507143,3795951⟩,
  ⟨3507105,3795917⟩,
  ⟨3507067,3795882⟩,
  ⟨3507029,3795848⟩,
  ⟨3506991,3795814⟩,
  ⟨3506953,3795780⟩,
  ⟨3506915,3795746⟩,
  ⟨3506877,3795712⟩,
  ⟨3506839,3795678⟩,
  ⟨3506801,3795644⟩,
  ⟨3506763,3795610⟩,
  ⟨3506725,3795576⟩,
  ⟨3506687,3795542⟩,
  ⟨3506648,3795508⟩,
  ⟨3506610,3795474⟩
]

theorem screenA482200Block14560_14592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14560 screenA482200Boundary14592 screenA482200Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14560 screenA482200Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14592_14624 : List CellEndpoint := [
  ⟨3506572,3795440⟩,
  ⟨3506534,3795406⟩,
  ⟨3506496,3795372⟩,
  ⟨3506458,3795338⟩,
  ⟨3506420,3795304⟩,
  ⟨3506382,3795270⟩,
  ⟨3506344,3795236⟩,
  ⟨3506306,3795202⟩,
  ⟨3506268,3795168⟩,
  ⟨3506230,3795134⟩,
  ⟨3506192,3795100⟩,
  ⟨3506154,3795066⟩,
  ⟨3506116,3795032⟩,
  ⟨3506078,3794998⟩,
  ⟨3506040,3794964⟩,
  ⟨3506002,3794930⟩,
  ⟨3505964,3794897⟩,
  ⟨3505925,3794863⟩,
  ⟨3505887,3794829⟩,
  ⟨3505849,3794795⟩,
  ⟨3505811,3794761⟩,
  ⟨3505773,3794727⟩,
  ⟨3505735,3794693⟩,
  ⟨3505697,3794659⟩,
  ⟨3505659,3794625⟩,
  ⟨3505621,3794591⟩,
  ⟨3505583,3794557⟩,
  ⟨3505545,3794523⟩,
  ⟨3505507,3794489⟩,
  ⟨3505469,3794455⟩,
  ⟨3505431,3794421⟩,
  ⟨3505393,3794387⟩
]

theorem screenA482200Block14592_14624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14592 screenA482200Boundary14624 screenA482200Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14592 screenA482200Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14624_14656 : List CellEndpoint := [
  ⟨3505355,3794353⟩,
  ⟨3505317,3794319⟩,
  ⟨3505279,3794285⟩,
  ⟨3505241,3794251⟩,
  ⟨3505203,3794218⟩,
  ⟨3505165,3794184⟩,
  ⟨3505127,3794150⟩,
  ⟨3505089,3794116⟩,
  ⟨3505051,3794082⟩,
  ⟨3505013,3794048⟩,
  ⟨3504975,3794014⟩,
  ⟨3504937,3793980⟩,
  ⟨3504899,3793946⟩,
  ⟨3504861,3793912⟩,
  ⟨3504823,3793878⟩,
  ⟨3504785,3793844⟩,
  ⟨3504747,3793811⟩,
  ⟨3504710,3793777⟩,
  ⟨3504672,3793743⟩,
  ⟨3504634,3793709⟩,
  ⟨3504596,3793675⟩,
  ⟨3504558,3793641⟩,
  ⟨3504520,3793607⟩,
  ⟨3504482,3793573⟩,
  ⟨3504444,3793539⟩,
  ⟨3504406,3793506⟩,
  ⟨3504368,3793472⟩,
  ⟨3504330,3793438⟩,
  ⟨3504292,3793404⟩,
  ⟨3504254,3793370⟩,
  ⟨3504216,3793336⟩,
  ⟨3504178,3793302⟩
]

theorem screenA482200Block14624_14656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14624 screenA482200Boundary14656 screenA482200Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14624 screenA482200Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14656_14688 : List CellEndpoint := [
  ⟨3504140,3793268⟩,
  ⟨3504102,3793235⟩,
  ⟨3504064,3793201⟩,
  ⟨3504027,3793167⟩,
  ⟨3503989,3793133⟩,
  ⟨3503951,3793099⟩,
  ⟨3503913,3793065⟩,
  ⟨3503875,3793031⟩,
  ⟨3503837,3792997⟩,
  ⟨3503799,3792964⟩,
  ⟨3503761,3792930⟩,
  ⟨3503723,3792896⟩,
  ⟨3503685,3792862⟩,
  ⟨3503647,3792828⟩,
  ⟨3503609,3792794⟩,
  ⟨3503572,3792761⟩,
  ⟨3503534,3792727⟩,
  ⟨3503496,3792693⟩,
  ⟨3503458,3792659⟩,
  ⟨3503420,3792625⟩,
  ⟨3503382,3792591⟩,
  ⟨3503344,3792558⟩,
  ⟨3503306,3792524⟩,
  ⟨3503268,3792490⟩,
  ⟨3503231,3792456⟩,
  ⟨3503193,3792422⟩,
  ⟨3503155,3792388⟩,
  ⟨3503117,3792355⟩,
  ⟨3503079,3792321⟩,
  ⟨3503041,3792287⟩,
  ⟨3503003,3792253⟩,
  ⟨3502965,3792219⟩
]

theorem screenA482200Block14656_14688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14656 screenA482200Boundary14688 screenA482200Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14656 screenA482200Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14688_14720 : List CellEndpoint := [
  ⟨3502927,3792186⟩,
  ⟨3502890,3792152⟩,
  ⟨3502852,3792118⟩,
  ⟨3502814,3792084⟩,
  ⟨3502776,3792050⟩,
  ⟨3502738,3792017⟩,
  ⟨3502700,3791983⟩,
  ⟨3502662,3791949⟩,
  ⟨3502625,3791915⟩,
  ⟨3502587,3791881⟩,
  ⟨3502549,3791848⟩,
  ⟨3502511,3791814⟩,
  ⟨3502473,3791780⟩,
  ⟨3502435,3791746⟩,
  ⟨3502397,3791712⟩,
  ⟨3502360,3791679⟩,
  ⟨3502322,3791645⟩,
  ⟨3502284,3791611⟩,
  ⟨3502246,3791577⟩,
  ⟨3502208,3791544⟩,
  ⟨3502170,3791510⟩,
  ⟨3502133,3791476⟩,
  ⟨3502095,3791442⟩,
  ⟨3502057,3791409⟩,
  ⟨3502019,3791375⟩,
  ⟨3501981,3791341⟩,
  ⟨3501943,3791307⟩,
  ⟨3501906,3791274⟩,
  ⟨3501868,3791240⟩,
  ⟨3501830,3791206⟩,
  ⟨3501792,3791172⟩,
  ⟨3501754,3791139⟩
]

theorem screenA482200Block14688_14720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14688 screenA482200Boundary14720 screenA482200Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14688 screenA482200Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14720_14752 : List CellEndpoint := [
  ⟨3501717,3791105⟩,
  ⟨3501679,3791071⟩,
  ⟨3501641,3791037⟩,
  ⟨3501603,3791004⟩,
  ⟨3501565,3790970⟩,
  ⟨3501528,3790936⟩,
  ⟨3501490,3790902⟩,
  ⟨3501452,3790869⟩,
  ⟨3501414,3790835⟩,
  ⟨3501376,3790801⟩,
  ⟨3501339,3790767⟩,
  ⟨3501301,3790734⟩,
  ⟨3501263,3790700⟩,
  ⟨3501225,3790666⟩,
  ⟨3501187,3790633⟩,
  ⟨3501150,3790599⟩,
  ⟨3501112,3790565⟩,
  ⟨3501074,3790532⟩,
  ⟨3501036,3790498⟩,
  ⟨3500999,3790464⟩,
  ⟨3500961,3790430⟩,
  ⟨3500923,3790397⟩,
  ⟨3500885,3790363⟩,
  ⟨3500848,3790329⟩,
  ⟨3500810,3790296⟩,
  ⟨3500772,3790262⟩,
  ⟨3500734,3790228⟩,
  ⟨3500696,3790195⟩,
  ⟨3500659,3790161⟩,
  ⟨3500621,3790127⟩,
  ⟨3500583,3790093⟩,
  ⟨3500545,3790060⟩
]

theorem screenA482200Block14720_14752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14720 screenA482200Boundary14752 screenA482200Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14720 screenA482200Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14752_14784 : List CellEndpoint := [
  ⟨3500508,3790026⟩,
  ⟨3500470,3789992⟩,
  ⟨3500432,3789959⟩,
  ⟨3500394,3789925⟩,
  ⟨3500357,3789891⟩,
  ⟨3500319,3789858⟩,
  ⟨3500281,3789824⟩,
  ⟨3500244,3789790⟩,
  ⟨3500206,3789757⟩,
  ⟨3500168,3789723⟩,
  ⟨3500130,3789689⟩,
  ⟨3500093,3789656⟩,
  ⟨3500055,3789622⟩,
  ⟨3500017,3789589⟩,
  ⟨3499979,3789555⟩,
  ⟨3499942,3789521⟩,
  ⟨3499904,3789488⟩,
  ⟨3499866,3789454⟩,
  ⟨3499829,3789420⟩,
  ⟨3499791,3789387⟩,
  ⟨3499753,3789353⟩,
  ⟨3499715,3789319⟩,
  ⟨3499678,3789286⟩,
  ⟨3499640,3789252⟩,
  ⟨3499602,3789218⟩,
  ⟨3499565,3789185⟩,
  ⟨3499527,3789151⟩,
  ⟨3499489,3789118⟩,
  ⟨3499452,3789084⟩,
  ⟨3499414,3789050⟩,
  ⟨3499376,3789017⟩,
  ⟨3499339,3788983⟩
]

theorem screenA482200Block14752_14784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14752 screenA482200Boundary14784 screenA482200Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14752 screenA482200Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14784_14816 : List CellEndpoint := [
  ⟨3499301,3788950⟩,
  ⟨3499263,3788916⟩,
  ⟨3499225,3788882⟩,
  ⟨3499188,3788849⟩,
  ⟨3499150,3788815⟩,
  ⟨3499112,3788781⟩,
  ⟨3499075,3788748⟩,
  ⟨3499037,3788714⟩,
  ⟨3498999,3788681⟩,
  ⟨3498962,3788647⟩,
  ⟨3498924,3788614⟩,
  ⟨3498886,3788580⟩,
  ⟨3498849,3788546⟩,
  ⟨3498811,3788513⟩,
  ⟨3498774,3788479⟩,
  ⟨3498736,3788446⟩,
  ⟨3498698,3788412⟩,
  ⟨3498661,3788378⟩,
  ⟨3498623,3788345⟩,
  ⟨3498585,3788311⟩,
  ⟨3498548,3788278⟩,
  ⟨3498510,3788244⟩,
  ⟨3498472,3788211⟩,
  ⟨3498435,3788177⟩,
  ⟨3498397,3788143⟩,
  ⟨3498359,3788110⟩,
  ⟨3498322,3788076⟩,
  ⟨3498284,3788043⟩,
  ⟨3498247,3788009⟩,
  ⟨3498209,3787976⟩,
  ⟨3498171,3787942⟩,
  ⟨3498134,3787909⟩
]

theorem screenA482200Block14784_14816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14784 screenA482200Boundary14816 screenA482200Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14784 screenA482200Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14816_14848 : List CellEndpoint := [
  ⟨3498096,3787875⟩,
  ⟨3498058,3787841⟩,
  ⟨3498021,3787808⟩,
  ⟨3497983,3787774⟩,
  ⟨3497946,3787741⟩,
  ⟨3497908,3787707⟩,
  ⟨3497870,3787674⟩,
  ⟨3497833,3787640⟩,
  ⟨3497795,3787607⟩,
  ⟨3497758,3787573⟩,
  ⟨3497720,3787540⟩,
  ⟨3497682,3787506⟩,
  ⟨3497645,3787473⟩,
  ⟨3497607,3787439⟩,
  ⟨3497570,3787406⟩,
  ⟨3497532,3787372⟩,
  ⟨3497495,3787338⟩,
  ⟨3497457,3787305⟩,
  ⟨3497419,3787271⟩,
  ⟨3497382,3787238⟩,
  ⟨3497344,3787204⟩,
  ⟨3497307,3787171⟩,
  ⟨3497269,3787137⟩,
  ⟨3497232,3787104⟩,
  ⟨3497194,3787070⟩,
  ⟨3497156,3787037⟩,
  ⟨3497119,3787003⟩,
  ⟨3497081,3786970⟩,
  ⟨3497044,3786936⟩,
  ⟨3497006,3786903⟩,
  ⟨3496969,3786869⟩,
  ⟨3496931,3786836⟩
]

theorem screenA482200Block14816_14848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14816 screenA482200Boundary14848 screenA482200Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14816 screenA482200Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14336_14400 : List CellEndpoint := screenA482200Rows14336_14368++screenA482200Rows14368_14400
theorem screenA482200Block14336_14400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary14400 screenA482200Rows14336_14400 :=
  screenA482200Block14336_14368.append screenA482200Block14368_14400

def screenA482200Rows14400_14464 : List CellEndpoint := screenA482200Rows14400_14432++screenA482200Rows14432_14464
theorem screenA482200Block14400_14464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14400 screenA482200Boundary14464 screenA482200Rows14400_14464 :=
  screenA482200Block14400_14432.append screenA482200Block14432_14464

def screenA482200Rows14336_14464 : List CellEndpoint := screenA482200Rows14336_14400++screenA482200Rows14400_14464
theorem screenA482200Block14336_14464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary14464 screenA482200Rows14336_14464 :=
  screenA482200Block14336_14400.append screenA482200Block14400_14464

def screenA482200Rows14464_14528 : List CellEndpoint := screenA482200Rows14464_14496++screenA482200Rows14496_14528
theorem screenA482200Block14464_14528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14464 screenA482200Boundary14528 screenA482200Rows14464_14528 :=
  screenA482200Block14464_14496.append screenA482200Block14496_14528

def screenA482200Rows14528_14592 : List CellEndpoint := screenA482200Rows14528_14560++screenA482200Rows14560_14592
theorem screenA482200Block14528_14592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14528 screenA482200Boundary14592 screenA482200Rows14528_14592 :=
  screenA482200Block14528_14560.append screenA482200Block14560_14592

def screenA482200Rows14464_14592 : List CellEndpoint := screenA482200Rows14464_14528++screenA482200Rows14528_14592
theorem screenA482200Block14464_14592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14464 screenA482200Boundary14592 screenA482200Rows14464_14592 :=
  screenA482200Block14464_14528.append screenA482200Block14528_14592

def screenA482200Rows14336_14592 : List CellEndpoint := screenA482200Rows14336_14464++screenA482200Rows14464_14592
theorem screenA482200Block14336_14592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary14592 screenA482200Rows14336_14592 :=
  screenA482200Block14336_14464.append screenA482200Block14464_14592

def screenA482200Rows14592_14656 : List CellEndpoint := screenA482200Rows14592_14624++screenA482200Rows14624_14656
theorem screenA482200Block14592_14656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14592 screenA482200Boundary14656 screenA482200Rows14592_14656 :=
  screenA482200Block14592_14624.append screenA482200Block14624_14656

def screenA482200Rows14656_14720 : List CellEndpoint := screenA482200Rows14656_14688++screenA482200Rows14688_14720
theorem screenA482200Block14656_14720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14656 screenA482200Boundary14720 screenA482200Rows14656_14720 :=
  screenA482200Block14656_14688.append screenA482200Block14688_14720

def screenA482200Rows14592_14720 : List CellEndpoint := screenA482200Rows14592_14656++screenA482200Rows14656_14720
theorem screenA482200Block14592_14720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14592 screenA482200Boundary14720 screenA482200Rows14592_14720 :=
  screenA482200Block14592_14656.append screenA482200Block14656_14720

def screenA482200Rows14720_14784 : List CellEndpoint := screenA482200Rows14720_14752++screenA482200Rows14752_14784
theorem screenA482200Block14720_14784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14720 screenA482200Boundary14784 screenA482200Rows14720_14784 :=
  screenA482200Block14720_14752.append screenA482200Block14752_14784

def screenA482200Rows14784_14848 : List CellEndpoint := screenA482200Rows14784_14816++screenA482200Rows14816_14848
theorem screenA482200Block14784_14848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14784 screenA482200Boundary14848 screenA482200Rows14784_14848 :=
  screenA482200Block14784_14816.append screenA482200Block14816_14848

def screenA482200Rows14720_14848 : List CellEndpoint := screenA482200Rows14720_14784++screenA482200Rows14784_14848
theorem screenA482200Block14720_14848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14720 screenA482200Boundary14848 screenA482200Rows14720_14848 :=
  screenA482200Block14720_14784.append screenA482200Block14784_14848

def screenA482200Rows14592_14848 : List CellEndpoint := screenA482200Rows14592_14720++screenA482200Rows14720_14848
theorem screenA482200Block14592_14848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14592 screenA482200Boundary14848 screenA482200Rows14592_14848 :=
  screenA482200Block14592_14720.append screenA482200Block14720_14848

def screenA482200Rows14336_14848 : List CellEndpoint := screenA482200Rows14336_14592++screenA482200Rows14592_14848
theorem screenA482200Block14336_14848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary14848 screenA482200Rows14336_14848 :=
  screenA482200Block14336_14592.append screenA482200Block14592_14848

end V8.RealModel.ScreenGrid
