import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows06144_06176 : List CellEndpoint := [
  ⟨3593957,3870964⟩,
  ⟨3593872,3870884⟩,
  ⟨3593787,3870805⟩,
  ⟨3593702,3870726⟩,
  ⟨3593617,3870647⟩,
  ⟨3593532,3870567⟩,
  ⟨3593447,3870488⟩,
  ⟨3593362,3870409⟩,
  ⟨3593277,3870329⟩,
  ⟨3593193,3870250⟩,
  ⟨3593108,3870171⟩,
  ⟨3593023,3870092⟩,
  ⟨3592938,3870012⟩,
  ⟨3592853,3869933⟩,
  ⟨3592768,3869854⟩,
  ⟨3592683,3869775⟩,
  ⟨3592598,3869696⟩,
  ⟨3592513,3869617⟩,
  ⟨3592429,3869537⟩,
  ⟨3592344,3869458⟩,
  ⟨3592259,3869379⟩,
  ⟨3592174,3869300⟩,
  ⟨3592089,3869221⟩,
  ⟨3592005,3869142⟩,
  ⟨3591920,3869063⟩,
  ⟨3591835,3868984⟩,
  ⟨3591750,3868905⟩,
  ⟨3591666,3868826⟩,
  ⟨3591581,3868747⟩,
  ⟨3591496,3868668⟩,
  ⟨3591411,3868589⟩,
  ⟨3591327,3868510⟩
]

theorem screenA125000Block06144_06176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary06176 screenA125000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6144 screenA125000Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06176_06208 : List CellEndpoint := [
  ⟨3591242,3868431⟩,
  ⟨3591157,3868352⟩,
  ⟨3591073,3868273⟩,
  ⟨3590988,3868194⟩,
  ⟨3590904,3868115⟩,
  ⟨3590819,3868036⟩,
  ⟨3590734,3867957⟩,
  ⟨3590650,3867878⟩,
  ⟨3590565,3867799⟩,
  ⟨3590481,3867720⟩,
  ⟨3590396,3867641⟩,
  ⟨3590311,3867563⟩,
  ⟨3590227,3867484⟩,
  ⟨3590142,3867405⟩,
  ⟨3590058,3867326⟩,
  ⟨3589973,3867247⟩,
  ⟨3589889,3867168⟩,
  ⟨3589804,3867090⟩,
  ⟨3589720,3867011⟩,
  ⟨3589636,3866932⟩,
  ⟨3589551,3866853⟩,
  ⟨3589467,3866775⟩,
  ⟨3589382,3866696⟩,
  ⟨3589298,3866617⟩,
  ⟨3589213,3866538⟩,
  ⟨3589129,3866460⟩,
  ⟨3589045,3866381⟩,
  ⟨3588960,3866302⟩,
  ⟨3588876,3866224⟩,
  ⟨3588792,3866145⟩,
  ⟨3588707,3866066⟩,
  ⟨3588623,3865988⟩
]

theorem screenA125000Block06176_06208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06176 screenA125000Boundary06208 screenA125000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6176 screenA125000Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06208_06240 : List CellEndpoint := [
  ⟨3588539,3865909⟩,
  ⟨3588454,3865831⟩,
  ⟨3588370,3865752⟩,
  ⟨3588286,3865673⟩,
  ⟨3588202,3865595⟩,
  ⟨3588117,3865516⟩,
  ⟨3588033,3865438⟩,
  ⟨3587949,3865359⟩,
  ⟨3587865,3865281⟩,
  ⟨3587781,3865202⟩,
  ⟨3587696,3865124⟩,
  ⟨3587612,3865045⟩,
  ⟨3587528,3864967⟩,
  ⟨3587444,3864888⟩,
  ⟨3587360,3864810⟩,
  ⟨3587276,3864731⟩,
  ⟨3587192,3864653⟩,
  ⟨3587108,3864574⟩,
  ⟨3587023,3864496⟩,
  ⟨3586939,3864417⟩,
  ⟨3586855,3864339⟩,
  ⟨3586771,3864261⟩,
  ⟨3586687,3864182⟩,
  ⟨3586603,3864104⟩,
  ⟨3586519,3864026⟩,
  ⟨3586435,3863947⟩,
  ⟨3586351,3863869⟩,
  ⟨3586267,3863791⟩,
  ⟨3586183,3863712⟩,
  ⟨3586099,3863634⟩,
  ⟨3586015,3863556⟩,
  ⟨3585931,3863477⟩
]

theorem screenA125000Block06208_06240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06208 screenA125000Boundary06240 screenA125000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6208 screenA125000Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06240_06272 : List CellEndpoint := [
  ⟨3585847,3863399⟩,
  ⟨3585764,3863321⟩,
  ⟨3585680,3863243⟩,
  ⟨3585596,3863164⟩,
  ⟨3585512,3863086⟩,
  ⟨3585428,3863008⟩,
  ⟨3585344,3862930⟩,
  ⟨3585260,3862852⟩,
  ⟨3585176,3862773⟩,
  ⟨3585093,3862695⟩,
  ⟨3585009,3862617⟩,
  ⟨3584925,3862539⟩,
  ⟨3584841,3862461⟩,
  ⟨3584757,3862383⟩,
  ⟨3584674,3862305⟩,
  ⟨3584590,3862227⟩,
  ⟨3584506,3862148⟩,
  ⟨3584422,3862070⟩,
  ⟨3584339,3861992⟩,
  ⟨3584255,3861914⟩,
  ⟨3584171,3861836⟩,
  ⟨3584088,3861758⟩,
  ⟨3584004,3861680⟩,
  ⟨3583920,3861602⟩,
  ⟨3583837,3861524⟩,
  ⟨3583753,3861446⟩,
  ⟨3583669,3861368⟩,
  ⟨3583586,3861290⟩,
  ⟨3583502,3861212⟩,
  ⟨3583418,3861134⟩,
  ⟨3583335,3861056⟩,
  ⟨3583251,3860978⟩
]

theorem screenA125000Block06240_06272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06240 screenA125000Boundary06272 screenA125000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6240 screenA125000Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06272_06304 : List CellEndpoint := [
  ⟨3583168,3860901⟩,
  ⟨3583084,3860823⟩,
  ⟨3583001,3860745⟩,
  ⟨3582917,3860667⟩,
  ⟨3582834,3860589⟩,
  ⟨3582750,3860511⟩,
  ⟨3582667,3860433⟩,
  ⟨3582583,3860356⟩,
  ⟨3582500,3860278⟩,
  ⟨3582416,3860200⟩,
  ⟨3582333,3860122⟩,
  ⟨3582249,3860044⟩,
  ⟨3582166,3859967⟩,
  ⟨3582082,3859889⟩,
  ⟨3581999,3859811⟩,
  ⟨3581916,3859733⟩,
  ⟨3581832,3859656⟩,
  ⟨3581749,3859578⟩,
  ⟨3581666,3859500⟩,
  ⟨3581582,3859422⟩,
  ⟨3581499,3859345⟩,
  ⟨3581416,3859267⟩,
  ⟨3581332,3859189⟩,
  ⟨3581249,3859112⟩,
  ⟨3581166,3859034⟩,
  ⟨3581082,3858956⟩,
  ⟨3580999,3858879⟩,
  ⟨3580916,3858801⟩,
  ⟨3580833,3858724⟩,
  ⟨3580749,3858646⟩,
  ⟨3580666,3858568⟩,
  ⟨3580583,3858491⟩
]

theorem screenA125000Block06272_06304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06272 screenA125000Boundary06304 screenA125000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6272 screenA125000Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06304_06336 : List CellEndpoint := [
  ⟨3580500,3858413⟩,
  ⟨3580416,3858336⟩,
  ⟨3580333,3858258⟩,
  ⟨3580250,3858181⟩,
  ⟨3580167,3858103⟩,
  ⟨3580084,3858026⟩,
  ⟨3580001,3857948⟩,
  ⟨3579918,3857871⟩,
  ⟨3579834,3857793⟩,
  ⟨3579751,3857716⟩,
  ⟨3579668,3857638⟩,
  ⟨3579585,3857561⟩,
  ⟨3579502,3857483⟩,
  ⟨3579419,3857406⟩,
  ⟨3579336,3857329⟩,
  ⟨3579253,3857251⟩,
  ⟨3579170,3857174⟩,
  ⟨3579087,3857096⟩,
  ⟨3579004,3857019⟩,
  ⟨3578921,3856942⟩,
  ⟨3578838,3856864⟩,
  ⟨3578755,3856787⟩,
  ⟨3578672,3856710⟩,
  ⟨3578589,3856632⟩,
  ⟨3578506,3856555⟩,
  ⟨3578423,3856478⟩,
  ⟨3578340,3856401⟩,
  ⟨3578258,3856323⟩,
  ⟨3578175,3856246⟩,
  ⟨3578092,3856169⟩,
  ⟨3578009,3856092⟩,
  ⟨3577926,3856014⟩
]

theorem screenA125000Block06304_06336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06304 screenA125000Boundary06336 screenA125000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6304 screenA125000Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06336_06368 : List CellEndpoint := [
  ⟨3577843,3855937⟩,
  ⟨3577760,3855860⟩,
  ⟨3577678,3855783⟩,
  ⟨3577595,3855706⟩,
  ⟨3577512,3855628⟩,
  ⟨3577429,3855551⟩,
  ⟨3577346,3855474⟩,
  ⟨3577264,3855397⟩,
  ⟨3577181,3855320⟩,
  ⟨3577098,3855243⟩,
  ⟨3577015,3855166⟩,
  ⟨3576933,3855088⟩,
  ⟨3576850,3855011⟩,
  ⟨3576767,3854934⟩,
  ⟨3576685,3854857⟩,
  ⟨3576602,3854780⟩,
  ⟨3576519,3854703⟩,
  ⟨3576437,3854626⟩,
  ⟨3576354,3854549⟩,
  ⟨3576271,3854472⟩,
  ⟨3576189,3854395⟩,
  ⟨3576106,3854318⟩,
  ⟨3576023,3854241⟩,
  ⟨3575941,3854164⟩,
  ⟨3575858,3854087⟩,
  ⟨3575776,3854010⟩,
  ⟨3575693,3853933⟩,
  ⟨3575611,3853856⟩,
  ⟨3575528,3853780⟩,
  ⟨3575445,3853703⟩,
  ⟨3575363,3853626⟩,
  ⟨3575280,3853549⟩
]

theorem screenA125000Block06336_06368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06336 screenA125000Boundary06368 screenA125000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6336 screenA125000Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06368_06400 : List CellEndpoint := [
  ⟨3575198,3853472⟩,
  ⟨3575115,3853395⟩,
  ⟨3575033,3853318⟩,
  ⟨3574951,3853241⟩,
  ⟨3574868,3853165⟩,
  ⟨3574786,3853088⟩,
  ⟨3574703,3853011⟩,
  ⟨3574621,3852934⟩,
  ⟨3574538,3852857⟩,
  ⟨3574456,3852781⟩,
  ⟨3574374,3852704⟩,
  ⟨3574291,3852627⟩,
  ⟨3574209,3852550⟩,
  ⟨3574127,3852474⟩,
  ⟨3574044,3852397⟩,
  ⟨3573962,3852320⟩,
  ⟨3573880,3852244⟩,
  ⟨3573797,3852167⟩,
  ⟨3573715,3852090⟩,
  ⟨3573633,3852014⟩,
  ⟨3573550,3851937⟩,
  ⟨3573468,3851860⟩,
  ⟨3573386,3851784⟩,
  ⟨3573304,3851707⟩,
  ⟨3573221,3851630⟩,
  ⟨3573139,3851554⟩,
  ⟨3573057,3851477⟩,
  ⟨3572975,3851401⟩,
  ⟨3572893,3851324⟩,
  ⟨3572810,3851247⟩,
  ⟨3572728,3851171⟩,
  ⟨3572646,3851094⟩
]

theorem screenA125000Block06368_06400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06368 screenA125000Boundary06400 screenA125000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6368 screenA125000Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06400_06432 : List CellEndpoint := [
  ⟨3572564,3851018⟩,
  ⟨3572482,3850941⟩,
  ⟨3572400,3850865⟩,
  ⟨3572318,3850788⟩,
  ⟨3572236,3850712⟩,
  ⟨3572153,3850635⟩,
  ⟨3572071,3850559⟩,
  ⟨3571989,3850482⟩,
  ⟨3571907,3850406⟩,
  ⟨3571825,3850330⟩,
  ⟨3571743,3850253⟩,
  ⟨3571661,3850177⟩,
  ⟨3571579,3850100⟩,
  ⟨3571497,3850024⟩,
  ⟨3571415,3849948⟩,
  ⟨3571333,3849871⟩,
  ⟨3571251,3849795⟩,
  ⟨3571169,3849718⟩,
  ⟨3571087,3849642⟩,
  ⟨3571005,3849566⟩,
  ⟨3570924,3849489⟩,
  ⟨3570842,3849413⟩,
  ⟨3570760,3849337⟩,
  ⟨3570678,3849261⟩,
  ⟨3570596,3849184⟩,
  ⟨3570514,3849108⟩,
  ⟨3570432,3849032⟩,
  ⟨3570350,3848956⟩,
  ⟨3570269,3848879⟩,
  ⟨3570187,3848803⟩,
  ⟨3570105,3848727⟩,
  ⟨3570023,3848651⟩
]

theorem screenA125000Block06400_06432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06400 screenA125000Boundary06432 screenA125000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6400 screenA125000Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06432_06464 : List CellEndpoint := [
  ⟨3569941,3848575⟩,
  ⟨3569860,3848498⟩,
  ⟨3569778,3848422⟩,
  ⟨3569696,3848346⟩,
  ⟨3569614,3848270⟩,
  ⟨3569533,3848194⟩,
  ⟨3569451,3848118⟩,
  ⟨3569369,3848041⟩,
  ⟨3569287,3847965⟩,
  ⟨3569206,3847889⟩,
  ⟨3569124,3847813⟩,
  ⟨3569042,3847737⟩,
  ⟨3568961,3847661⟩,
  ⟨3568879,3847585⟩,
  ⟨3568797,3847509⟩,
  ⟨3568716,3847433⟩,
  ⟨3568634,3847357⟩,
  ⟨3568552,3847281⟩,
  ⟨3568471,3847205⟩,
  ⟨3568389,3847129⟩,
  ⟨3568308,3847053⟩,
  ⟨3568226,3846977⟩,
  ⟨3568145,3846901⟩,
  ⟨3568063,3846825⟩,
  ⟨3567982,3846749⟩,
  ⟨3567900,3846673⟩,
  ⟨3567818,3846597⟩,
  ⟨3567737,3846521⟩,
  ⟨3567655,3846445⟩,
  ⟨3567574,3846370⟩,
  ⟨3567493,3846294⟩,
  ⟨3567411,3846218⟩
]

theorem screenA125000Block06432_06464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06432 screenA125000Boundary06464 screenA125000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6432 screenA125000Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06464_06496 : List CellEndpoint := [
  ⟨3567330,3846142⟩,
  ⟨3567248,3846066⟩,
  ⟨3567167,3845990⟩,
  ⟨3567085,3845914⟩,
  ⟨3567004,3845839⟩,
  ⟨3566922,3845763⟩,
  ⟨3566841,3845687⟩,
  ⟨3566760,3845611⟩,
  ⟨3566678,3845535⟩,
  ⟨3566597,3845460⟩,
  ⟨3566516,3845384⟩,
  ⟨3566434,3845308⟩,
  ⟨3566353,3845233⟩,
  ⟨3566272,3845157⟩,
  ⟨3566190,3845081⟩,
  ⟨3566109,3845005⟩,
  ⟨3566028,3844930⟩,
  ⟨3565946,3844854⟩,
  ⟨3565865,3844778⟩,
  ⟨3565784,3844703⟩,
  ⟨3565703,3844627⟩,
  ⟨3565622,3844551⟩,
  ⟨3565540,3844476⟩,
  ⟨3565459,3844400⟩,
  ⟨3565378,3844325⟩,
  ⟨3565297,3844249⟩,
  ⟨3565216,3844173⟩,
  ⟨3565134,3844098⟩,
  ⟨3565053,3844022⟩,
  ⟨3564972,3843947⟩,
  ⟨3564891,3843871⟩,
  ⟨3564810,3843796⟩
]

theorem screenA125000Block06464_06496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06464 screenA125000Boundary06496 screenA125000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6464 screenA125000Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06496_06528 : List CellEndpoint := [
  ⟨3564729,3843720⟩,
  ⟨3564648,3843645⟩,
  ⟨3564567,3843569⟩,
  ⟨3564485,3843494⟩,
  ⟨3564404,3843418⟩,
  ⟨3564323,3843343⟩,
  ⟨3564242,3843267⟩,
  ⟨3564161,3843192⟩,
  ⟨3564080,3843116⟩,
  ⟨3563999,3843041⟩,
  ⟨3563918,3842965⟩,
  ⟨3563837,3842890⟩,
  ⟨3563756,3842815⟩,
  ⟨3563675,3842739⟩,
  ⟨3563594,3842664⟩,
  ⟨3563513,3842588⟩,
  ⟨3563432,3842513⟩,
  ⟨3563352,3842438⟩,
  ⟨3563271,3842362⟩,
  ⟨3563190,3842287⟩,
  ⟨3563109,3842212⟩,
  ⟨3563028,3842136⟩,
  ⟨3562947,3842061⟩,
  ⟨3562866,3841986⟩,
  ⟨3562785,3841911⟩,
  ⟨3562704,3841835⟩,
  ⟨3562624,3841760⟩,
  ⟨3562543,3841685⟩,
  ⟨3562462,3841610⟩,
  ⟨3562381,3841534⟩,
  ⟨3562300,3841459⟩,
  ⟨3562220,3841384⟩
]

theorem screenA125000Block06496_06528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06496 screenA125000Boundary06528 screenA125000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6496 screenA125000Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06528_06560 : List CellEndpoint := [
  ⟨3562139,3841309⟩,
  ⟨3562058,3841233⟩,
  ⟨3561977,3841158⟩,
  ⟨3561897,3841083⟩,
  ⟨3561816,3841008⟩,
  ⟨3561735,3840933⟩,
  ⟨3561654,3840858⟩,
  ⟨3561574,3840783⟩,
  ⟨3561493,3840707⟩,
  ⟨3561412,3840632⟩,
  ⟨3561332,3840557⟩,
  ⟨3561251,3840482⟩,
  ⟨3561170,3840407⟩,
  ⟨3561090,3840332⟩,
  ⟨3561009,3840257⟩,
  ⟨3560929,3840182⟩,
  ⟨3560848,3840107⟩,
  ⟨3560767,3840032⟩,
  ⟨3560687,3839957⟩,
  ⟨3560606,3839882⟩,
  ⟨3560526,3839807⟩,
  ⟨3560445,3839732⟩,
  ⟨3560364,3839657⟩,
  ⟨3560284,3839582⟩,
  ⟨3560203,3839507⟩,
  ⟨3560123,3839432⟩,
  ⟨3560042,3839357⟩,
  ⟨3559962,3839282⟩,
  ⟨3559881,3839207⟩,
  ⟨3559801,3839132⟩,
  ⟨3559720,3839058⟩,
  ⟨3559640,3838983⟩
]

theorem screenA125000Block06528_06560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06528 screenA125000Boundary06560 screenA125000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6528 screenA125000Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06560_06592 : List CellEndpoint := [
  ⟨3559560,3838908⟩,
  ⟨3559479,3838833⟩,
  ⟨3559399,3838758⟩,
  ⟨3559318,3838683⟩,
  ⟨3559238,3838608⟩,
  ⟨3559158,3838534⟩,
  ⟨3559077,3838459⟩,
  ⟨3558997,3838384⟩,
  ⟨3558916,3838309⟩,
  ⟨3558836,3838234⟩,
  ⟨3558756,3838160⟩,
  ⟨3558675,3838085⟩,
  ⟨3558595,3838010⟩,
  ⟨3558515,3837935⟩,
  ⟨3558435,3837861⟩,
  ⟨3558354,3837786⟩,
  ⟨3558274,3837711⟩,
  ⟨3558194,3837636⟩,
  ⟨3558113,3837562⟩,
  ⟨3558033,3837487⟩,
  ⟨3557953,3837412⟩,
  ⟨3557873,3837338⟩,
  ⟨3557793,3837263⟩,
  ⟨3557712,3837188⟩,
  ⟨3557632,3837114⟩,
  ⟨3557552,3837039⟩,
  ⟨3557472,3836965⟩,
  ⟨3557392,3836890⟩,
  ⟨3557311,3836815⟩,
  ⟨3557231,3836741⟩,
  ⟨3557151,3836666⟩,
  ⟨3557071,3836592⟩
]

theorem screenA125000Block06560_06592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06560 screenA125000Boundary06592 screenA125000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6560 screenA125000Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06592_06624 : List CellEndpoint := [
  ⟨3556991,3836517⟩,
  ⟨3556911,3836443⟩,
  ⟨3556831,3836368⟩,
  ⟨3556751,3836294⟩,
  ⟨3556671,3836219⟩,
  ⟨3556591,3836145⟩,
  ⟨3556511,3836070⟩,
  ⟨3556430,3835996⟩,
  ⟨3556350,3835921⟩,
  ⟨3556270,3835847⟩,
  ⟨3556190,3835772⟩,
  ⟨3556110,3835698⟩,
  ⟨3556030,3835623⟩,
  ⟨3555950,3835549⟩,
  ⟨3555871,3835475⟩,
  ⟨3555791,3835400⟩,
  ⟨3555711,3835326⟩,
  ⟨3555631,3835251⟩,
  ⟨3555551,3835177⟩,
  ⟨3555471,3835103⟩,
  ⟨3555391,3835028⟩,
  ⟨3555311,3834954⟩,
  ⟨3555231,3834880⟩,
  ⟨3555151,3834805⟩,
  ⟨3555071,3834731⟩,
  ⟨3554992,3834657⟩,
  ⟨3554912,3834582⟩,
  ⟨3554832,3834508⟩,
  ⟨3554752,3834434⟩,
  ⟨3554672,3834360⟩,
  ⟨3554592,3834285⟩,
  ⟨3554513,3834211⟩
]

theorem screenA125000Block06592_06624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06592 screenA125000Boundary06624 screenA125000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6592 screenA125000Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06624_06656 : List CellEndpoint := [
  ⟨3554433,3834137⟩,
  ⟨3554353,3834063⟩,
  ⟨3554273,3833988⟩,
  ⟨3554194,3833914⟩,
  ⟨3554114,3833840⟩,
  ⟨3554034,3833766⟩,
  ⟨3553954,3833692⟩,
  ⟨3553875,3833617⟩,
  ⟨3553795,3833543⟩,
  ⟨3553715,3833469⟩,
  ⟨3553636,3833395⟩,
  ⟨3553556,3833321⟩,
  ⟨3553476,3833247⟩,
  ⟨3553397,3833173⟩,
  ⟨3553317,3833099⟩,
  ⟨3553237,3833025⟩,
  ⟨3553158,3832950⟩,
  ⟨3553078,3832876⟩,
  ⟨3552999,3832802⟩,
  ⟨3552919,3832728⟩,
  ⟨3552839,3832654⟩,
  ⟨3552760,3832580⟩,
  ⟨3552680,3832506⟩,
  ⟨3552601,3832432⟩,
  ⟨3552521,3832358⟩,
  ⟨3552442,3832284⟩,
  ⟨3552362,3832210⟩,
  ⟨3552283,3832136⟩,
  ⟨3552203,3832062⟩,
  ⟨3552124,3831988⟩,
  ⟨3552044,3831915⟩,
  ⟨3551965,3831841⟩
]

theorem screenA125000Block06624_06656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06624 screenA125000Boundary06656 screenA125000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6624 screenA125000Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06144_06208 : List CellEndpoint := screenA125000Rows06144_06176++screenA125000Rows06176_06208
theorem screenA125000Block06144_06208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary06208 screenA125000Rows06144_06208 :=
  screenA125000Block06144_06176.append screenA125000Block06176_06208

def screenA125000Rows06208_06272 : List CellEndpoint := screenA125000Rows06208_06240++screenA125000Rows06240_06272
theorem screenA125000Block06208_06272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06208 screenA125000Boundary06272 screenA125000Rows06208_06272 :=
  screenA125000Block06208_06240.append screenA125000Block06240_06272

def screenA125000Rows06144_06272 : List CellEndpoint := screenA125000Rows06144_06208++screenA125000Rows06208_06272
theorem screenA125000Block06144_06272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary06272 screenA125000Rows06144_06272 :=
  screenA125000Block06144_06208.append screenA125000Block06208_06272

def screenA125000Rows06272_06336 : List CellEndpoint := screenA125000Rows06272_06304++screenA125000Rows06304_06336
theorem screenA125000Block06272_06336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06272 screenA125000Boundary06336 screenA125000Rows06272_06336 :=
  screenA125000Block06272_06304.append screenA125000Block06304_06336

def screenA125000Rows06336_06400 : List CellEndpoint := screenA125000Rows06336_06368++screenA125000Rows06368_06400
theorem screenA125000Block06336_06400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06336 screenA125000Boundary06400 screenA125000Rows06336_06400 :=
  screenA125000Block06336_06368.append screenA125000Block06368_06400

def screenA125000Rows06272_06400 : List CellEndpoint := screenA125000Rows06272_06336++screenA125000Rows06336_06400
theorem screenA125000Block06272_06400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06272 screenA125000Boundary06400 screenA125000Rows06272_06400 :=
  screenA125000Block06272_06336.append screenA125000Block06336_06400

def screenA125000Rows06144_06400 : List CellEndpoint := screenA125000Rows06144_06272++screenA125000Rows06272_06400
theorem screenA125000Block06144_06400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary06400 screenA125000Rows06144_06400 :=
  screenA125000Block06144_06272.append screenA125000Block06272_06400

def screenA125000Rows06400_06464 : List CellEndpoint := screenA125000Rows06400_06432++screenA125000Rows06432_06464
theorem screenA125000Block06400_06464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06400 screenA125000Boundary06464 screenA125000Rows06400_06464 :=
  screenA125000Block06400_06432.append screenA125000Block06432_06464

def screenA125000Rows06464_06528 : List CellEndpoint := screenA125000Rows06464_06496++screenA125000Rows06496_06528
theorem screenA125000Block06464_06528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06464 screenA125000Boundary06528 screenA125000Rows06464_06528 :=
  screenA125000Block06464_06496.append screenA125000Block06496_06528

def screenA125000Rows06400_06528 : List CellEndpoint := screenA125000Rows06400_06464++screenA125000Rows06464_06528
theorem screenA125000Block06400_06528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06400 screenA125000Boundary06528 screenA125000Rows06400_06528 :=
  screenA125000Block06400_06464.append screenA125000Block06464_06528

def screenA125000Rows06528_06592 : List CellEndpoint := screenA125000Rows06528_06560++screenA125000Rows06560_06592
theorem screenA125000Block06528_06592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06528 screenA125000Boundary06592 screenA125000Rows06528_06592 :=
  screenA125000Block06528_06560.append screenA125000Block06560_06592

def screenA125000Rows06592_06656 : List CellEndpoint := screenA125000Rows06592_06624++screenA125000Rows06624_06656
theorem screenA125000Block06592_06656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06592 screenA125000Boundary06656 screenA125000Rows06592_06656 :=
  screenA125000Block06592_06624.append screenA125000Block06624_06656

def screenA125000Rows06528_06656 : List CellEndpoint := screenA125000Rows06528_06592++screenA125000Rows06592_06656
theorem screenA125000Block06528_06656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06528 screenA125000Boundary06656 screenA125000Rows06528_06656 :=
  screenA125000Block06528_06592.append screenA125000Block06592_06656

def screenA125000Rows06400_06656 : List CellEndpoint := screenA125000Rows06400_06528++screenA125000Rows06528_06656
theorem screenA125000Block06400_06656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06400 screenA125000Boundary06656 screenA125000Rows06400_06656 :=
  screenA125000Block06400_06528.append screenA125000Block06528_06656

def screenA125000Rows06144_06656 : List CellEndpoint := screenA125000Rows06144_06400++screenA125000Rows06400_06656
theorem screenA125000Block06144_06656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary06656 screenA125000Rows06144_06656 :=
  screenA125000Block06144_06400.append screenA125000Block06400_06656

end V8.RealModel.ScreenGrid
