import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows06400_06432 : List CellEndpoint := [
  ⟨3509389,3792033⟩,
  ⟨3509306,3791955⟩,
  ⟨3509222,3791877⟩,
  ⟨3509139,3791800⟩,
  ⟨3509055,3791722⟩,
  ⟨3508972,3791645⟩,
  ⟨3508888,3791567⟩,
  ⟨3508805,3791490⟩,
  ⟨3508722,3791412⟩,
  ⟨3508638,3791335⟩,
  ⟨3508555,3791257⟩,
  ⟨3508472,3791180⟩,
  ⟨3508388,3791102⟩,
  ⟨3508305,3791025⟩,
  ⟨3508221,3790947⟩,
  ⟨3508138,3790870⟩,
  ⟨3508055,3790793⟩,
  ⟨3507972,3790715⟩,
  ⟨3507888,3790638⟩,
  ⟨3507805,3790560⟩,
  ⟨3507722,3790483⟩,
  ⟨3507638,3790406⟩,
  ⟨3507555,3790328⟩,
  ⟨3507472,3790251⟩,
  ⟨3507389,3790174⟩,
  ⟨3507305,3790096⟩,
  ⟨3507222,3790019⟩,
  ⟨3507139,3789942⟩,
  ⟨3507056,3789864⟩,
  ⟨3506973,3789787⟩,
  ⟨3506890,3789710⟩,
  ⟨3506806,3789633⟩
]

theorem screenExample100000Block06400_06432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06400 screenExample100000Boundary06432 screenExample100000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6400 screenExample100000Rows06400_06432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06432_06464 : List CellEndpoint := [
  ⟨3506723,3789555⟩,
  ⟨3506640,3789478⟩,
  ⟨3506557,3789401⟩,
  ⟨3506474,3789324⟩,
  ⟨3506391,3789246⟩,
  ⟨3506308,3789169⟩,
  ⟨3506225,3789092⟩,
  ⟨3506142,3789015⟩,
  ⟨3506059,3788938⟩,
  ⟨3505976,3788861⟩,
  ⟨3505892,3788783⟩,
  ⟨3505809,3788706⟩,
  ⟨3505726,3788629⟩,
  ⟨3505643,3788552⟩,
  ⟨3505560,3788475⟩,
  ⟨3505477,3788398⟩,
  ⟨3505394,3788321⟩,
  ⟨3505312,3788244⟩,
  ⟨3505229,3788167⟩,
  ⟨3505146,3788090⟩,
  ⟨3505063,3788013⟩,
  ⟨3504980,3787935⟩,
  ⟨3504897,3787858⟩,
  ⟨3504814,3787781⟩,
  ⟨3504731,3787704⟩,
  ⟨3504648,3787627⟩,
  ⟨3504565,3787550⟩,
  ⟨3504483,3787474⟩,
  ⟨3504400,3787397⟩,
  ⟨3504317,3787320⟩,
  ⟨3504234,3787243⟩,
  ⟨3504151,3787166⟩
]

theorem screenExample100000Block06432_06464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06432 screenExample100000Boundary06464 screenExample100000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6432 screenExample100000Rows06432_06464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06464_06496 : List CellEndpoint := [
  ⟨3504068,3787089⟩,
  ⟨3503986,3787012⟩,
  ⟨3503903,3786935⟩,
  ⟨3503820,3786858⟩,
  ⟨3503737,3786781⟩,
  ⟨3503655,3786704⟩,
  ⟨3503572,3786628⟩,
  ⟨3503489,3786551⟩,
  ⟨3503407,3786474⟩,
  ⟨3503324,3786397⟩,
  ⟨3503241,3786320⟩,
  ⟨3503158,3786243⟩,
  ⟨3503076,3786167⟩,
  ⟨3502993,3786090⟩,
  ⟨3502911,3786013⟩,
  ⟨3502828,3785936⟩,
  ⟨3502745,3785860⟩,
  ⟨3502663,3785783⟩,
  ⟨3502580,3785706⟩,
  ⟨3502497,3785629⟩,
  ⟨3502415,3785553⟩,
  ⟨3502332,3785476⟩,
  ⟨3502250,3785399⟩,
  ⟨3502167,3785323⟩,
  ⟨3502085,3785246⟩,
  ⟨3502002,3785169⟩,
  ⟨3501920,3785093⟩,
  ⟨3501837,3785016⟩,
  ⟨3501755,3784940⟩,
  ⟨3501672,3784863⟩,
  ⟨3501590,3784786⟩,
  ⟨3501507,3784710⟩
]

theorem screenExample100000Block06464_06496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06464 screenExample100000Boundary06496 screenExample100000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6464 screenExample100000Rows06464_06496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06496_06528 : List CellEndpoint := [
  ⟨3501425,3784633⟩,
  ⟨3501342,3784557⟩,
  ⟨3501260,3784480⟩,
  ⟨3501177,3784403⟩,
  ⟨3501095,3784327⟩,
  ⟨3501013,3784250⟩,
  ⟨3500930,3784174⟩,
  ⟨3500848,3784097⟩,
  ⟨3500766,3784021⟩,
  ⟨3500683,3783944⟩,
  ⟨3500601,3783868⟩,
  ⟨3500518,3783791⟩,
  ⟨3500436,3783715⟩,
  ⟨3500354,3783639⟩,
  ⟨3500272,3783562⟩,
  ⟨3500189,3783486⟩,
  ⟨3500107,3783409⟩,
  ⟨3500025,3783333⟩,
  ⟨3499942,3783256⟩,
  ⟨3499860,3783180⟩,
  ⟨3499778,3783104⟩,
  ⟨3499696,3783027⟩,
  ⟨3499613,3782951⟩,
  ⟨3499531,3782875⟩,
  ⟨3499449,3782798⟩,
  ⟨3499367,3782722⟩,
  ⟨3499285,3782646⟩,
  ⟨3499203,3782569⟩,
  ⟨3499120,3782493⟩,
  ⟨3499038,3782417⟩,
  ⟨3498956,3782341⟩,
  ⟨3498874,3782264⟩
]

theorem screenExample100000Block06496_06528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06496 screenExample100000Boundary06528 screenExample100000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6496 screenExample100000Rows06496_06528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06528_06560 : List CellEndpoint := [
  ⟨3498792,3782188⟩,
  ⟨3498710,3782112⟩,
  ⟨3498628,3782036⟩,
  ⟨3498546,3781959⟩,
  ⟨3498463,3781883⟩,
  ⟨3498381,3781807⟩,
  ⟨3498299,3781731⟩,
  ⟨3498217,3781655⟩,
  ⟨3498135,3781578⟩,
  ⟨3498053,3781502⟩,
  ⟨3497971,3781426⟩,
  ⟨3497889,3781350⟩,
  ⟨3497807,3781274⟩,
  ⟨3497725,3781198⟩,
  ⟨3497643,3781122⟩,
  ⟨3497561,3781046⟩,
  ⟨3497479,3780970⟩,
  ⟨3497398,3780893⟩,
  ⟨3497316,3780817⟩,
  ⟨3497234,3780741⟩,
  ⟨3497152,3780665⟩,
  ⟨3497070,3780589⟩,
  ⟨3496988,3780513⟩,
  ⟨3496906,3780437⟩,
  ⟨3496824,3780361⟩,
  ⟨3496742,3780285⟩,
  ⟨3496661,3780209⟩,
  ⟨3496579,3780133⟩,
  ⟨3496497,3780057⟩,
  ⟨3496415,3779981⟩,
  ⟨3496333,3779905⟩,
  ⟨3496252,3779830⟩
]

theorem screenExample100000Block06528_06560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06528 screenExample100000Boundary06560 screenExample100000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6528 screenExample100000Rows06528_06560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06560_06592 : List CellEndpoint := [
  ⟨3496170,3779754⟩,
  ⟨3496088,3779678⟩,
  ⟨3496006,3779602⟩,
  ⟨3495925,3779526⟩,
  ⟨3495843,3779450⟩,
  ⟨3495761,3779374⟩,
  ⟨3495679,3779298⟩,
  ⟨3495598,3779222⟩,
  ⟨3495516,3779147⟩,
  ⟨3495434,3779071⟩,
  ⟨3495353,3778995⟩,
  ⟨3495271,3778919⟩,
  ⟨3495189,3778843⟩,
  ⟨3495108,3778768⟩,
  ⟨3495026,3778692⟩,
  ⟨3494944,3778616⟩,
  ⟨3494863,3778540⟩,
  ⟨3494781,3778465⟩,
  ⟨3494700,3778389⟩,
  ⟨3494618,3778313⟩,
  ⟨3494536,3778237⟩,
  ⟨3494455,3778162⟩,
  ⟨3494373,3778086⟩,
  ⟨3494292,3778010⟩,
  ⟨3494210,3777935⟩,
  ⟨3494129,3777859⟩,
  ⟨3494047,3777783⟩,
  ⟨3493966,3777708⟩,
  ⟨3493884,3777632⟩,
  ⟨3493803,3777556⟩,
  ⟨3493721,3777481⟩,
  ⟨3493640,3777405⟩
]

theorem screenExample100000Block06560_06592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06560 screenExample100000Boundary06592 screenExample100000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6560 screenExample100000Rows06560_06592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06592_06624 : List CellEndpoint := [
  ⟨3493559,3777330⟩,
  ⟨3493477,3777254⟩,
  ⟨3493396,3777178⟩,
  ⟨3493314,3777103⟩,
  ⟨3493233,3777027⟩,
  ⟨3493151,3776952⟩,
  ⟨3493070,3776876⟩,
  ⟨3492989,3776801⟩,
  ⟨3492907,3776725⟩,
  ⟨3492826,3776650⟩,
  ⟨3492745,3776574⟩,
  ⟨3492663,3776499⟩,
  ⟨3492582,3776423⟩,
  ⟨3492501,3776348⟩,
  ⟨3492419,3776272⟩,
  ⟨3492338,3776197⟩,
  ⟨3492257,3776121⟩,
  ⟨3492176,3776046⟩,
  ⟨3492094,3775971⟩,
  ⟨3492013,3775895⟩,
  ⟨3491932,3775820⟩,
  ⟨3491851,3775744⟩,
  ⟨3491769,3775669⟩,
  ⟨3491688,3775594⟩,
  ⟨3491607,3775518⟩,
  ⟨3491526,3775443⟩,
  ⟨3491445,3775368⟩,
  ⟨3491363,3775292⟩,
  ⟨3491282,3775217⟩,
  ⟨3491201,3775142⟩,
  ⟨3491120,3775066⟩,
  ⟨3491039,3774991⟩
]

theorem screenExample100000Block06592_06624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06592 screenExample100000Boundary06624 screenExample100000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6592 screenExample100000Rows06592_06624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06624_06656 : List CellEndpoint := [
  ⟨3490958,3774916⟩,
  ⟨3490877,3774841⟩,
  ⟨3490796,3774765⟩,
  ⟨3490714,3774690⟩,
  ⟨3490633,3774615⟩,
  ⟨3490552,3774540⟩,
  ⟨3490471,3774464⟩,
  ⟨3490390,3774389⟩,
  ⟨3490309,3774314⟩,
  ⟨3490228,3774239⟩,
  ⟨3490147,3774164⟩,
  ⟨3490066,3774089⟩,
  ⟨3489985,3774013⟩,
  ⟨3489904,3773938⟩,
  ⟨3489823,3773863⟩,
  ⟨3489742,3773788⟩,
  ⟨3489661,3773713⟩,
  ⟨3489580,3773638⟩,
  ⟨3489499,3773563⟩,
  ⟨3489418,3773488⟩,
  ⟨3489338,3773413⟩,
  ⟨3489257,3773337⟩,
  ⟨3489176,3773262⟩,
  ⟨3489095,3773187⟩,
  ⟨3489014,3773112⟩,
  ⟨3488933,3773037⟩,
  ⟨3488852,3772962⟩,
  ⟨3488772,3772887⟩,
  ⟨3488691,3772812⟩,
  ⟨3488610,3772737⟩,
  ⟨3488529,3772662⟩,
  ⟨3488448,3772587⟩
]

theorem screenExample100000Block06624_06656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06624 screenExample100000Boundary06656 screenExample100000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6624 screenExample100000Rows06624_06656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06400_06464 : List CellEndpoint := screenExample100000Rows06400_06432++screenExample100000Rows06432_06464
theorem screenExample100000Block06400_06464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06400 screenExample100000Boundary06464 screenExample100000Rows06400_06464 :=
  screenExample100000Block06400_06432.append screenExample100000Block06432_06464

def screenExample100000Rows06464_06528 : List CellEndpoint := screenExample100000Rows06464_06496++screenExample100000Rows06496_06528
theorem screenExample100000Block06464_06528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06464 screenExample100000Boundary06528 screenExample100000Rows06464_06528 :=
  screenExample100000Block06464_06496.append screenExample100000Block06496_06528

def screenExample100000Rows06400_06528 : List CellEndpoint := screenExample100000Rows06400_06464++screenExample100000Rows06464_06528
theorem screenExample100000Block06400_06528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06400 screenExample100000Boundary06528 screenExample100000Rows06400_06528 :=
  screenExample100000Block06400_06464.append screenExample100000Block06464_06528

def screenExample100000Rows06528_06592 : List CellEndpoint := screenExample100000Rows06528_06560++screenExample100000Rows06560_06592
theorem screenExample100000Block06528_06592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06528 screenExample100000Boundary06592 screenExample100000Rows06528_06592 :=
  screenExample100000Block06528_06560.append screenExample100000Block06560_06592

def screenExample100000Rows06592_06656 : List CellEndpoint := screenExample100000Rows06592_06624++screenExample100000Rows06624_06656
theorem screenExample100000Block06592_06656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06592 screenExample100000Boundary06656 screenExample100000Rows06592_06656 :=
  screenExample100000Block06592_06624.append screenExample100000Block06624_06656

def screenExample100000Rows06528_06656 : List CellEndpoint := screenExample100000Rows06528_06592++screenExample100000Rows06592_06656
theorem screenExample100000Block06528_06656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06528 screenExample100000Boundary06656 screenExample100000Rows06528_06656 :=
  screenExample100000Block06528_06592.append screenExample100000Block06592_06656

def screenExample100000Rows06400_06656 : List CellEndpoint := screenExample100000Rows06400_06528++screenExample100000Rows06528_06656
theorem screenExample100000Block06400_06656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06400 screenExample100000Boundary06656 screenExample100000Rows06400_06656 :=
  screenExample100000Block06400_06528.append screenExample100000Block06528_06656

end V8.RealModel.ScreenGrid
