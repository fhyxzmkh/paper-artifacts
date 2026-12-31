import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows14336_14368 : List CellEndpoint := [
  ⟨3279362,3585649⟩,
  ⟨3279320,3585613⟩,
  ⟨3279279,3585576⟩,
  ⟨3279238,3585540⟩,
  ⟨3279197,3585503⟩,
  ⟨3279155,3585467⟩,
  ⟨3279114,3585431⟩,
  ⟨3279073,3585394⟩,
  ⟨3279032,3585358⟩,
  ⟨3278990,3585321⟩,
  ⟨3278949,3585285⟩,
  ⟨3278908,3585249⟩,
  ⟨3278867,3585212⟩,
  ⟨3278825,3585176⟩,
  ⟨3278784,3585140⟩,
  ⟨3278743,3585103⟩,
  ⟨3278702,3585067⟩,
  ⟨3278660,3585030⟩,
  ⟨3278619,3584994⟩,
  ⟨3278578,3584958⟩,
  ⟨3278537,3584921⟩,
  ⟨3278495,3584885⟩,
  ⟨3278454,3584849⟩,
  ⟨3278413,3584812⟩,
  ⟨3278372,3584776⟩,
  ⟨3278331,3584740⟩,
  ⟨3278289,3584703⟩,
  ⟨3278248,3584667⟩,
  ⟨3278207,3584631⟩,
  ⟨3278166,3584594⟩,
  ⟨3278124,3584558⟩,
  ⟨3278083,3584522⟩
]

theorem screenA213700Block14336_14368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary14368 screenA213700Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14336 screenA213700Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14368_14400 : List CellEndpoint := [
  ⟨3278042,3584485⟩,
  ⟨3278001,3584449⟩,
  ⟨3277960,3584413⟩,
  ⟨3277918,3584376⟩,
  ⟨3277877,3584340⟩,
  ⟨3277836,3584304⟩,
  ⟨3277795,3584267⟩,
  ⟨3277754,3584231⟩,
  ⟨3277713,3584195⟩,
  ⟨3277671,3584158⟩,
  ⟨3277630,3584122⟩,
  ⟨3277589,3584086⟩,
  ⟨3277548,3584049⟩,
  ⟨3277507,3584013⟩,
  ⟨3277465,3583977⟩,
  ⟨3277424,3583940⟩,
  ⟨3277383,3583904⟩,
  ⟨3277342,3583868⟩,
  ⟨3277301,3583832⟩,
  ⟨3277260,3583795⟩,
  ⟨3277218,3583759⟩,
  ⟨3277177,3583723⟩,
  ⟨3277136,3583686⟩,
  ⟨3277095,3583650⟩,
  ⟨3277054,3583614⟩,
  ⟨3277013,3583578⟩,
  ⟨3276972,3583541⟩,
  ⟨3276930,3583505⟩,
  ⟨3276889,3583469⟩,
  ⟨3276848,3583432⟩,
  ⟨3276807,3583396⟩,
  ⟨3276766,3583360⟩
]

theorem screenA213700Block14368_14400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14368 screenA213700Boundary14400 screenA213700Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14368 screenA213700Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14400_14432 : List CellEndpoint := [
  ⟨3276725,3583324⟩,
  ⟨3276684,3583287⟩,
  ⟨3276643,3583251⟩,
  ⟨3276601,3583215⟩,
  ⟨3276560,3583179⟩,
  ⟨3276519,3583142⟩,
  ⟨3276478,3583106⟩,
  ⟨3276437,3583070⟩,
  ⟨3276396,3583034⟩,
  ⟨3276355,3582997⟩,
  ⟨3276314,3582961⟩,
  ⟨3276272,3582925⟩,
  ⟨3276231,3582889⟩,
  ⟨3276190,3582852⟩,
  ⟨3276149,3582816⟩,
  ⟨3276108,3582780⟩,
  ⟨3276067,3582744⟩,
  ⟨3276026,3582708⟩,
  ⟨3275985,3582671⟩,
  ⟨3275944,3582635⟩,
  ⟨3275903,3582599⟩,
  ⟨3275861,3582563⟩,
  ⟨3275820,3582526⟩,
  ⟨3275779,3582490⟩,
  ⟨3275738,3582454⟩,
  ⟨3275697,3582418⟩,
  ⟨3275656,3582382⟩,
  ⟨3275615,3582345⟩,
  ⟨3275574,3582309⟩,
  ⟨3275533,3582273⟩,
  ⟨3275492,3582237⟩,
  ⟨3275451,3582201⟩
]

theorem screenA213700Block14400_14432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14400 screenA213700Boundary14432 screenA213700Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14400 screenA213700Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14432_14464 : List CellEndpoint := [
  ⟨3275410,3582164⟩,
  ⟨3275369,3582128⟩,
  ⟨3275327,3582092⟩,
  ⟨3275286,3582056⟩,
  ⟨3275245,3582020⟩,
  ⟨3275204,3581983⟩,
  ⟨3275163,3581947⟩,
  ⟨3275122,3581911⟩,
  ⟨3275081,3581875⟩,
  ⟨3275040,3581839⟩,
  ⟨3274999,3581803⟩,
  ⟨3274958,3581766⟩,
  ⟨3274917,3581730⟩,
  ⟨3274876,3581694⟩,
  ⟨3274835,3581658⟩,
  ⟨3274794,3581622⟩,
  ⟨3274753,3581586⟩,
  ⟨3274712,3581549⟩,
  ⟨3274671,3581513⟩,
  ⟨3274630,3581477⟩,
  ⟨3274589,3581441⟩,
  ⟨3274548,3581405⟩,
  ⟨3274507,3581369⟩,
  ⟨3274466,3581333⟩,
  ⟨3274425,3581296⟩,
  ⟨3274384,3581260⟩,
  ⟨3274343,3581224⟩,
  ⟨3274302,3581188⟩,
  ⟨3274261,3581152⟩,
  ⟨3274220,3581116⟩,
  ⟨3274179,3581080⟩,
  ⟨3274138,3581043⟩
]

theorem screenA213700Block14432_14464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14432 screenA213700Boundary14464 screenA213700Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14432 screenA213700Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14464_14496 : List CellEndpoint := [
  ⟨3274097,3581007⟩,
  ⟨3274056,3580971⟩,
  ⟨3274015,3580935⟩,
  ⟨3273974,3580899⟩,
  ⟨3273933,3580863⟩,
  ⟨3273892,3580827⟩,
  ⟨3273851,3580791⟩,
  ⟨3273810,3580755⟩,
  ⟨3273769,3580718⟩,
  ⟨3273728,3580682⟩,
  ⟨3273687,3580646⟩,
  ⟨3273646,3580610⟩,
  ⟨3273605,3580574⟩,
  ⟨3273564,3580538⟩,
  ⟨3273523,3580502⟩,
  ⟨3273482,3580466⟩,
  ⟨3273441,3580430⟩,
  ⟨3273400,3580394⟩,
  ⟨3273359,3580357⟩,
  ⟨3273318,3580321⟩,
  ⟨3273277,3580285⟩,
  ⟨3273236,3580249⟩,
  ⟨3273195,3580213⟩,
  ⟨3273154,3580177⟩,
  ⟨3273113,3580141⟩,
  ⟨3273072,3580105⟩,
  ⟨3273031,3580069⟩,
  ⟨3272990,3580033⟩,
  ⟨3272950,3579997⟩,
  ⟨3272909,3579961⟩,
  ⟨3272868,3579925⟩,
  ⟨3272827,3579889⟩
]

theorem screenA213700Block14464_14496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14464 screenA213700Boundary14496 screenA213700Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14464 screenA213700Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14496_14528 : List CellEndpoint := [
  ⟨3272786,3579853⟩,
  ⟨3272745,3579816⟩,
  ⟨3272704,3579780⟩,
  ⟨3272663,3579744⟩,
  ⟨3272622,3579708⟩,
  ⟨3272581,3579672⟩,
  ⟨3272540,3579636⟩,
  ⟨3272499,3579600⟩,
  ⟨3272458,3579564⟩,
  ⟨3272417,3579528⟩,
  ⟨3272377,3579492⟩,
  ⟨3272336,3579456⟩,
  ⟨3272295,3579420⟩,
  ⟨3272254,3579384⟩,
  ⟨3272213,3579348⟩,
  ⟨3272172,3579312⟩,
  ⟨3272131,3579276⟩,
  ⟨3272090,3579240⟩,
  ⟨3272049,3579204⟩,
  ⟨3272008,3579168⟩,
  ⟨3271968,3579132⟩,
  ⟨3271927,3579096⟩,
  ⟨3271886,3579060⟩,
  ⟨3271845,3579024⟩,
  ⟨3271804,3578988⟩,
  ⟨3271763,3578952⟩,
  ⟨3271722,3578916⟩,
  ⟨3271681,3578880⟩,
  ⟨3271641,3578844⟩,
  ⟨3271600,3578808⟩,
  ⟨3271559,3578772⟩,
  ⟨3271518,3578736⟩
]

theorem screenA213700Block14496_14528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14496 screenA213700Boundary14528 screenA213700Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14496 screenA213700Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14528_14560 : List CellEndpoint := [
  ⟨3271477,3578700⟩,
  ⟨3271436,3578664⟩,
  ⟨3271395,3578628⟩,
  ⟨3271355,3578592⟩,
  ⟨3271314,3578556⟩,
  ⟨3271273,3578520⟩,
  ⟨3271232,3578484⟩,
  ⟨3271191,3578448⟩,
  ⟨3271150,3578412⟩,
  ⟨3271109,3578376⟩,
  ⟨3271069,3578340⟩,
  ⟨3271028,3578304⟩,
  ⟨3270987,3578268⟩,
  ⟨3270946,3578232⟩,
  ⟨3270905,3578196⟩,
  ⟨3270864,3578160⟩,
  ⟨3270824,3578124⟩,
  ⟨3270783,3578088⟩,
  ⟨3270742,3578053⟩,
  ⟨3270701,3578017⟩,
  ⟨3270660,3577981⟩,
  ⟨3270619,3577945⟩,
  ⟨3270579,3577909⟩,
  ⟨3270538,3577873⟩,
  ⟨3270497,3577837⟩,
  ⟨3270456,3577801⟩,
  ⟨3270415,3577765⟩,
  ⟨3270375,3577729⟩,
  ⟨3270334,3577693⟩,
  ⟨3270293,3577657⟩,
  ⟨3270252,3577621⟩,
  ⟨3270211,3577585⟩
]

theorem screenA213700Block14528_14560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14528 screenA213700Boundary14560 screenA213700Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14528 screenA213700Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14560_14592 : List CellEndpoint := [
  ⟨3270171,3577549⟩,
  ⟨3270130,3577514⟩,
  ⟨3270089,3577478⟩,
  ⟨3270048,3577442⟩,
  ⟨3270007,3577406⟩,
  ⟨3269967,3577370⟩,
  ⟨3269926,3577334⟩,
  ⟨3269885,3577298⟩,
  ⟨3269844,3577262⟩,
  ⟨3269804,3577226⟩,
  ⟨3269763,3577190⟩,
  ⟨3269722,3577155⟩,
  ⟨3269681,3577119⟩,
  ⟨3269640,3577083⟩,
  ⟨3269600,3577047⟩,
  ⟨3269559,3577011⟩,
  ⟨3269518,3576975⟩,
  ⟨3269477,3576939⟩,
  ⟨3269437,3576903⟩,
  ⟨3269396,3576867⟩,
  ⟨3269355,3576832⟩,
  ⟨3269314,3576796⟩,
  ⟨3269274,3576760⟩,
  ⟨3269233,3576724⟩,
  ⟨3269192,3576688⟩,
  ⟨3269151,3576652⟩,
  ⟨3269111,3576616⟩,
  ⟨3269070,3576581⟩,
  ⟨3269029,3576545⟩,
  ⟨3268988,3576509⟩,
  ⟨3268948,3576473⟩,
  ⟨3268907,3576437⟩
]

theorem screenA213700Block14560_14592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14560 screenA213700Boundary14592 screenA213700Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14560 screenA213700Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14592_14624 : List CellEndpoint := [
  ⟨3268866,3576401⟩,
  ⟨3268826,3576365⟩,
  ⟨3268785,3576330⟩,
  ⟨3268744,3576294⟩,
  ⟨3268703,3576258⟩,
  ⟨3268663,3576222⟩,
  ⟨3268622,3576186⟩,
  ⟨3268581,3576150⟩,
  ⟨3268541,3576115⟩,
  ⟨3268500,3576079⟩,
  ⟨3268459,3576043⟩,
  ⟨3268418,3576007⟩,
  ⟨3268378,3575971⟩,
  ⟨3268337,3575935⟩,
  ⟨3268296,3575900⟩,
  ⟨3268256,3575864⟩,
  ⟨3268215,3575828⟩,
  ⟨3268174,3575792⟩,
  ⟨3268134,3575756⟩,
  ⟨3268093,3575721⟩,
  ⟨3268052,3575685⟩,
  ⟨3268011,3575649⟩,
  ⟨3267971,3575613⟩,
  ⟨3267930,3575577⟩,
  ⟨3267889,3575542⟩,
  ⟨3267849,3575506⟩,
  ⟨3267808,3575470⟩,
  ⟨3267767,3575434⟩,
  ⟨3267727,3575398⟩,
  ⟨3267686,3575363⟩,
  ⟨3267645,3575327⟩,
  ⟨3267605,3575291⟩
]

theorem screenA213700Block14592_14624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14592 screenA213700Boundary14624 screenA213700Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14592 screenA213700Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14624_14656 : List CellEndpoint := [
  ⟨3267564,3575255⟩,
  ⟨3267523,3575220⟩,
  ⟨3267483,3575184⟩,
  ⟨3267442,3575148⟩,
  ⟨3267401,3575112⟩,
  ⟨3267361,3575076⟩,
  ⟨3267320,3575041⟩,
  ⟨3267279,3575005⟩,
  ⟨3267239,3574969⟩,
  ⟨3267198,3574933⟩,
  ⟨3267157,3574898⟩,
  ⟨3267117,3574862⟩,
  ⟨3267076,3574826⟩,
  ⟨3267036,3574790⟩,
  ⟨3266995,3574755⟩,
  ⟨3266954,3574719⟩,
  ⟨3266914,3574683⟩,
  ⟨3266873,3574647⟩,
  ⟨3266832,3574612⟩,
  ⟨3266792,3574576⟩,
  ⟨3266751,3574540⟩,
  ⟨3266711,3574504⟩,
  ⟨3266670,3574469⟩,
  ⟨3266629,3574433⟩,
  ⟨3266589,3574397⟩,
  ⟨3266548,3574361⟩,
  ⟨3266507,3574326⟩,
  ⟨3266467,3574290⟩,
  ⟨3266426,3574254⟩,
  ⟨3266386,3574219⟩,
  ⟨3266345,3574183⟩,
  ⟨3266304,3574147⟩
]

theorem screenA213700Block14624_14656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14624 screenA213700Boundary14656 screenA213700Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14624 screenA213700Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14656_14688 : List CellEndpoint := [
  ⟨3266264,3574111⟩,
  ⟨3266223,3574076⟩,
  ⟨3266183,3574040⟩,
  ⟨3266142,3574004⟩,
  ⟨3266101,3573969⟩,
  ⟨3266061,3573933⟩,
  ⟨3266020,3573897⟩,
  ⟨3265980,3573862⟩,
  ⟨3265939,3573826⟩,
  ⟨3265899,3573790⟩,
  ⟨3265858,3573754⟩,
  ⟨3265817,3573719⟩,
  ⟨3265777,3573683⟩,
  ⟨3265736,3573647⟩,
  ⟨3265696,3573612⟩,
  ⟨3265655,3573576⟩,
  ⟨3265615,3573540⟩,
  ⟨3265574,3573505⟩,
  ⟨3265533,3573469⟩,
  ⟨3265493,3573433⟩,
  ⟨3265452,3573398⟩,
  ⟨3265412,3573362⟩,
  ⟨3265371,3573326⟩,
  ⟨3265331,3573291⟩,
  ⟨3265290,3573255⟩,
  ⟨3265250,3573219⟩,
  ⟨3265209,3573184⟩,
  ⟨3265168,3573148⟩,
  ⟨3265128,3573112⟩,
  ⟨3265087,3573077⟩,
  ⟨3265047,3573041⟩,
  ⟨3265006,3573005⟩
]

theorem screenA213700Block14656_14688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14656 screenA213700Boundary14688 screenA213700Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14656 screenA213700Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14688_14720 : List CellEndpoint := [
  ⟨3264966,3572970⟩,
  ⟨3264925,3572934⟩,
  ⟨3264885,3572899⟩,
  ⟨3264844,3572863⟩,
  ⟨3264804,3572827⟩,
  ⟨3264763,3572792⟩,
  ⟨3264723,3572756⟩,
  ⟨3264682,3572720⟩,
  ⟨3264642,3572685⟩,
  ⟨3264601,3572649⟩,
  ⟨3264560,3572613⟩,
  ⟨3264520,3572578⟩,
  ⟨3264479,3572542⟩,
  ⟨3264439,3572507⟩,
  ⟨3264398,3572471⟩,
  ⟨3264358,3572435⟩,
  ⟨3264317,3572400⟩,
  ⟨3264277,3572364⟩,
  ⟨3264236,3572329⟩,
  ⟨3264196,3572293⟩,
  ⟨3264155,3572257⟩,
  ⟨3264115,3572222⟩,
  ⟨3264075,3572186⟩,
  ⟨3264034,3572151⟩,
  ⟨3263994,3572115⟩,
  ⟨3263953,3572079⟩,
  ⟨3263913,3572044⟩,
  ⟨3263872,3572008⟩,
  ⟨3263832,3571973⟩,
  ⟨3263791,3571937⟩,
  ⟨3263751,3571901⟩,
  ⟨3263710,3571866⟩
]

theorem screenA213700Block14688_14720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14688 screenA213700Boundary14720 screenA213700Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14688 screenA213700Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14720_14752 : List CellEndpoint := [
  ⟨3263670,3571830⟩,
  ⟨3263629,3571795⟩,
  ⟨3263589,3571759⟩,
  ⟨3263548,3571724⟩,
  ⟨3263508,3571688⟩,
  ⟨3263467,3571652⟩,
  ⟨3263427,3571617⟩,
  ⟨3263387,3571581⟩,
  ⟨3263346,3571546⟩,
  ⟨3263306,3571510⟩,
  ⟨3263265,3571475⟩,
  ⟨3263225,3571439⟩,
  ⟨3263184,3571404⟩,
  ⟨3263144,3571368⟩,
  ⟨3263103,3571332⟩,
  ⟨3263063,3571297⟩,
  ⟨3263023,3571261⟩,
  ⟨3262982,3571226⟩,
  ⟨3262942,3571190⟩,
  ⟨3262901,3571155⟩,
  ⟨3262861,3571119⟩,
  ⟨3262820,3571084⟩,
  ⟨3262780,3571048⟩,
  ⟨3262740,3571013⟩,
  ⟨3262699,3570977⟩,
  ⟨3262659,3570942⟩,
  ⟨3262618,3570906⟩,
  ⟨3262578,3570871⟩,
  ⟨3262538,3570835⟩,
  ⟨3262497,3570799⟩,
  ⟨3262457,3570764⟩,
  ⟨3262416,3570728⟩
]

theorem screenA213700Block14720_14752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14720 screenA213700Boundary14752 screenA213700Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14720 screenA213700Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14752_14784 : List CellEndpoint := [
  ⟨3262376,3570693⟩,
  ⟨3262336,3570657⟩,
  ⟨3262295,3570622⟩,
  ⟨3262255,3570586⟩,
  ⟨3262214,3570551⟩,
  ⟨3262174,3570515⟩,
  ⟨3262134,3570480⟩,
  ⟨3262093,3570444⟩,
  ⟨3262053,3570409⟩,
  ⟨3262013,3570373⟩,
  ⟨3261972,3570338⟩,
  ⟨3261932,3570303⟩,
  ⟨3261891,3570267⟩,
  ⟨3261851,3570232⟩,
  ⟨3261811,3570196⟩,
  ⟨3261770,3570161⟩,
  ⟨3261730,3570125⟩,
  ⟨3261690,3570090⟩,
  ⟨3261649,3570054⟩,
  ⟨3261609,3570019⟩,
  ⟨3261568,3569983⟩,
  ⟨3261528,3569948⟩,
  ⟨3261488,3569912⟩,
  ⟨3261447,3569877⟩,
  ⟨3261407,3569841⟩,
  ⟨3261367,3569806⟩,
  ⟨3261326,3569770⟩,
  ⟨3261286,3569735⟩,
  ⟨3261246,3569700⟩,
  ⟨3261205,3569664⟩,
  ⟨3261165,3569629⟩,
  ⟨3261125,3569593⟩
]

theorem screenA213700Block14752_14784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14752 screenA213700Boundary14784 screenA213700Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14752 screenA213700Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14784_14816 : List CellEndpoint := [
  ⟨3261084,3569558⟩,
  ⟨3261044,3569522⟩,
  ⟨3261004,3569487⟩,
  ⟨3260963,3569451⟩,
  ⟨3260923,3569416⟩,
  ⟨3260883,3569381⟩,
  ⟨3260842,3569345⟩,
  ⟨3260802,3569310⟩,
  ⟨3260762,3569274⟩,
  ⟨3260721,3569239⟩,
  ⟨3260681,3569203⟩,
  ⟨3260641,3569168⟩,
  ⟨3260600,3569133⟩,
  ⟨3260560,3569097⟩,
  ⟨3260520,3569062⟩,
  ⟨3260480,3569026⟩,
  ⟨3260439,3568991⟩,
  ⟨3260399,3568956⟩,
  ⟨3260359,3568920⟩,
  ⟨3260318,3568885⟩,
  ⟨3260278,3568849⟩,
  ⟨3260238,3568814⟩,
  ⟨3260197,3568779⟩,
  ⟨3260157,3568743⟩,
  ⟨3260117,3568708⟩,
  ⟨3260077,3568672⟩,
  ⟨3260036,3568637⟩,
  ⟨3259996,3568602⟩,
  ⟨3259956,3568566⟩,
  ⟨3259915,3568531⟩,
  ⟨3259875,3568495⟩,
  ⟨3259835,3568460⟩
]

theorem screenA213700Block14784_14816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14784 screenA213700Boundary14816 screenA213700Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14784 screenA213700Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14816_14848 : List CellEndpoint := [
  ⟨3259795,3568425⟩,
  ⟨3259754,3568389⟩,
  ⟨3259714,3568354⟩,
  ⟨3259674,3568319⟩,
  ⟨3259633,3568283⟩,
  ⟨3259593,3568248⟩,
  ⟨3259553,3568213⟩,
  ⟨3259513,3568177⟩,
  ⟨3259472,3568142⟩,
  ⟨3259432,3568106⟩,
  ⟨3259392,3568071⟩,
  ⟨3259352,3568036⟩,
  ⟨3259311,3568000⟩,
  ⟨3259271,3567965⟩,
  ⟨3259231,3567930⟩,
  ⟨3259191,3567894⟩,
  ⟨3259150,3567859⟩,
  ⟨3259110,3567824⟩,
  ⟨3259070,3567788⟩,
  ⟨3259030,3567753⟩,
  ⟨3258989,3567718⟩,
  ⟨3258949,3567682⟩,
  ⟨3258909,3567647⟩,
  ⟨3258869,3567612⟩,
  ⟨3258829,3567576⟩,
  ⟨3258788,3567541⟩,
  ⟨3258748,3567506⟩,
  ⟨3258708,3567470⟩,
  ⟨3258668,3567435⟩,
  ⟨3258627,3567400⟩,
  ⟨3258587,3567364⟩,
  ⟨3258547,3567329⟩
]

theorem screenA213700Block14816_14848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14816 screenA213700Boundary14848 screenA213700Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14816 screenA213700Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14336_14400 : List CellEndpoint := screenA213700Rows14336_14368++screenA213700Rows14368_14400
theorem screenA213700Block14336_14400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary14400 screenA213700Rows14336_14400 :=
  screenA213700Block14336_14368.append screenA213700Block14368_14400

def screenA213700Rows14400_14464 : List CellEndpoint := screenA213700Rows14400_14432++screenA213700Rows14432_14464
theorem screenA213700Block14400_14464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14400 screenA213700Boundary14464 screenA213700Rows14400_14464 :=
  screenA213700Block14400_14432.append screenA213700Block14432_14464

def screenA213700Rows14336_14464 : List CellEndpoint := screenA213700Rows14336_14400++screenA213700Rows14400_14464
theorem screenA213700Block14336_14464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary14464 screenA213700Rows14336_14464 :=
  screenA213700Block14336_14400.append screenA213700Block14400_14464

def screenA213700Rows14464_14528 : List CellEndpoint := screenA213700Rows14464_14496++screenA213700Rows14496_14528
theorem screenA213700Block14464_14528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14464 screenA213700Boundary14528 screenA213700Rows14464_14528 :=
  screenA213700Block14464_14496.append screenA213700Block14496_14528

def screenA213700Rows14528_14592 : List CellEndpoint := screenA213700Rows14528_14560++screenA213700Rows14560_14592
theorem screenA213700Block14528_14592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14528 screenA213700Boundary14592 screenA213700Rows14528_14592 :=
  screenA213700Block14528_14560.append screenA213700Block14560_14592

def screenA213700Rows14464_14592 : List CellEndpoint := screenA213700Rows14464_14528++screenA213700Rows14528_14592
theorem screenA213700Block14464_14592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14464 screenA213700Boundary14592 screenA213700Rows14464_14592 :=
  screenA213700Block14464_14528.append screenA213700Block14528_14592

def screenA213700Rows14336_14592 : List CellEndpoint := screenA213700Rows14336_14464++screenA213700Rows14464_14592
theorem screenA213700Block14336_14592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary14592 screenA213700Rows14336_14592 :=
  screenA213700Block14336_14464.append screenA213700Block14464_14592

def screenA213700Rows14592_14656 : List CellEndpoint := screenA213700Rows14592_14624++screenA213700Rows14624_14656
theorem screenA213700Block14592_14656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14592 screenA213700Boundary14656 screenA213700Rows14592_14656 :=
  screenA213700Block14592_14624.append screenA213700Block14624_14656

def screenA213700Rows14656_14720 : List CellEndpoint := screenA213700Rows14656_14688++screenA213700Rows14688_14720
theorem screenA213700Block14656_14720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14656 screenA213700Boundary14720 screenA213700Rows14656_14720 :=
  screenA213700Block14656_14688.append screenA213700Block14688_14720

def screenA213700Rows14592_14720 : List CellEndpoint := screenA213700Rows14592_14656++screenA213700Rows14656_14720
theorem screenA213700Block14592_14720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14592 screenA213700Boundary14720 screenA213700Rows14592_14720 :=
  screenA213700Block14592_14656.append screenA213700Block14656_14720

def screenA213700Rows14720_14784 : List CellEndpoint := screenA213700Rows14720_14752++screenA213700Rows14752_14784
theorem screenA213700Block14720_14784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14720 screenA213700Boundary14784 screenA213700Rows14720_14784 :=
  screenA213700Block14720_14752.append screenA213700Block14752_14784

def screenA213700Rows14784_14848 : List CellEndpoint := screenA213700Rows14784_14816++screenA213700Rows14816_14848
theorem screenA213700Block14784_14848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14784 screenA213700Boundary14848 screenA213700Rows14784_14848 :=
  screenA213700Block14784_14816.append screenA213700Block14816_14848

def screenA213700Rows14720_14848 : List CellEndpoint := screenA213700Rows14720_14784++screenA213700Rows14784_14848
theorem screenA213700Block14720_14848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14720 screenA213700Boundary14848 screenA213700Rows14720_14848 :=
  screenA213700Block14720_14784.append screenA213700Block14784_14848

def screenA213700Rows14592_14848 : List CellEndpoint := screenA213700Rows14592_14720++screenA213700Rows14720_14848
theorem screenA213700Block14592_14848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14592 screenA213700Boundary14848 screenA213700Rows14592_14848 :=
  screenA213700Block14592_14720.append screenA213700Block14720_14848

def screenA213700Rows14336_14848 : List CellEndpoint := screenA213700Rows14336_14592++screenA213700Rows14592_14848
theorem screenA213700Block14336_14848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary14848 screenA213700Rows14336_14848 :=
  screenA213700Block14336_14592.append screenA213700Block14592_14848

end V8.RealModel.ScreenGrid
