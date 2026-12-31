import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows07168_07200 : List CellEndpoint := [
  ⟨3448273,3735381⟩,
  ⟨3448197,3735310⟩,
  ⟨3448121,3735240⟩,
  ⟨3448045,3735170⟩,
  ⟨3447969,3735100⟩,
  ⟨3447893,3735030⟩,
  ⟨3447818,3734959⟩,
  ⟨3447742,3734889⟩,
  ⟨3447666,3734819⟩,
  ⟨3447590,3734749⟩,
  ⟨3447514,3734679⟩,
  ⟨3447438,3734609⟩,
  ⟨3447362,3734539⟩,
  ⟨3447286,3734468⟩,
  ⟨3447211,3734398⟩,
  ⟨3447135,3734328⟩,
  ⟨3447059,3734258⟩,
  ⟨3446983,3734188⟩,
  ⟨3446907,3734118⟩,
  ⟨3446832,3734048⟩,
  ⟨3446756,3733978⟩,
  ⟨3446680,3733908⟩,
  ⟨3446604,3733838⟩,
  ⟨3446528,3733768⟩,
  ⟨3446453,3733698⟩,
  ⟨3446377,3733628⟩,
  ⟨3446301,3733558⟩,
  ⟨3446226,3733488⟩,
  ⟨3446150,3733418⟩,
  ⟨3446074,3733348⟩,
  ⟨3445998,3733278⟩,
  ⟨3445923,3733208⟩
]

theorem screenExample100000Block07168_07200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07168 screenExample100000Boundary07200 screenExample100000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7168 screenExample100000Rows07168_07200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07200_07232 : List CellEndpoint := [
  ⟨3445847,3733138⟩,
  ⟨3445771,3733068⟩,
  ⟨3445696,3732998⟩,
  ⟨3445620,3732928⟩,
  ⟨3445544,3732858⟩,
  ⟨3445469,3732789⟩,
  ⟨3445393,3732719⟩,
  ⟨3445318,3732649⟩,
  ⟨3445242,3732579⟩,
  ⟨3445166,3732509⟩,
  ⟨3445091,3732439⟩,
  ⟨3445015,3732369⟩,
  ⟨3444940,3732300⟩,
  ⟨3444864,3732230⟩,
  ⟨3444788,3732160⟩,
  ⟨3444713,3732090⟩,
  ⟨3444637,3732020⟩,
  ⟨3444562,3731950⟩,
  ⟨3444486,3731881⟩,
  ⟨3444411,3731811⟩,
  ⟨3444335,3731741⟩,
  ⟨3444260,3731671⟩,
  ⟨3444184,3731602⟩,
  ⟨3444109,3731532⟩,
  ⟨3444033,3731462⟩,
  ⟨3443958,3731392⟩,
  ⟨3443882,3731323⟩,
  ⟨3443807,3731253⟩,
  ⟨3443731,3731183⟩,
  ⟨3443656,3731114⟩,
  ⟨3443581,3731044⟩,
  ⟨3443505,3730974⟩
]

theorem screenExample100000Block07200_07232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07200 screenExample100000Boundary07232 screenExample100000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7200 screenExample100000Rows07200_07232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07232_07264 : List CellEndpoint := [
  ⟨3443430,3730905⟩,
  ⟨3443354,3730835⟩,
  ⟨3443279,3730765⟩,
  ⟨3443204,3730696⟩,
  ⟨3443128,3730626⟩,
  ⟨3443053,3730556⟩,
  ⟨3442977,3730487⟩,
  ⟨3442902,3730417⟩,
  ⟨3442827,3730348⟩,
  ⟨3442751,3730278⟩,
  ⟨3442676,3730208⟩,
  ⟨3442601,3730139⟩,
  ⟨3442525,3730069⟩,
  ⟨3442450,3730000⟩,
  ⟨3442375,3729930⟩,
  ⟨3442300,3729861⟩,
  ⟨3442224,3729791⟩,
  ⟨3442149,3729721⟩,
  ⟨3442074,3729652⟩,
  ⟨3441999,3729582⟩,
  ⟨3441923,3729513⟩,
  ⟨3441848,3729443⟩,
  ⟨3441773,3729374⟩,
  ⟨3441698,3729305⟩,
  ⟨3441622,3729235⟩,
  ⟨3441547,3729166⟩,
  ⟨3441472,3729096⟩,
  ⟨3441397,3729027⟩,
  ⟨3441322,3728957⟩,
  ⟨3441247,3728888⟩,
  ⟨3441171,3728818⟩,
  ⟨3441096,3728749⟩
]

theorem screenExample100000Block07232_07264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07232 screenExample100000Boundary07264 screenExample100000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7232 screenExample100000Rows07232_07264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07264_07296 : List CellEndpoint := [
  ⟨3441021,3728680⟩,
  ⟨3440946,3728610⟩,
  ⟨3440871,3728541⟩,
  ⟨3440796,3728471⟩,
  ⟨3440721,3728402⟩,
  ⟨3440646,3728333⟩,
  ⟨3440571,3728263⟩,
  ⟨3440496,3728194⟩,
  ⟨3440420,3728125⟩,
  ⟨3440345,3728055⟩,
  ⟨3440270,3727986⟩,
  ⟨3440195,3727917⟩,
  ⟨3440120,3727848⟩,
  ⟨3440045,3727778⟩,
  ⟨3439970,3727709⟩,
  ⟨3439895,3727640⟩,
  ⟨3439820,3727570⟩,
  ⟨3439745,3727501⟩,
  ⟨3439670,3727432⟩,
  ⟨3439595,3727363⟩,
  ⟨3439520,3727293⟩,
  ⟨3439446,3727224⟩,
  ⟨3439371,3727155⟩,
  ⟨3439296,3727086⟩,
  ⟨3439221,3727017⟩,
  ⟨3439146,3726947⟩,
  ⟨3439071,3726878⟩,
  ⟨3438996,3726809⟩,
  ⟨3438921,3726740⟩,
  ⟨3438846,3726671⟩,
  ⟨3438771,3726602⟩,
  ⟨3438696,3726532⟩
]

theorem screenExample100000Block07264_07296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07264 screenExample100000Boundary07296 screenExample100000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7264 screenExample100000Rows07264_07296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07296_07328 : List CellEndpoint := [
  ⟨3438622,3726463⟩,
  ⟨3438547,3726394⟩,
  ⟨3438472,3726325⟩,
  ⟨3438397,3726256⟩,
  ⟨3438322,3726187⟩,
  ⟨3438247,3726118⟩,
  ⟨3438173,3726049⟩,
  ⟨3438098,3725980⟩,
  ⟨3438023,3725911⟩,
  ⟨3437948,3725842⟩,
  ⟨3437873,3725772⟩,
  ⟨3437799,3725703⟩,
  ⟨3437724,3725634⟩,
  ⟨3437649,3725565⟩,
  ⟨3437574,3725496⟩,
  ⟨3437500,3725427⟩,
  ⟨3437425,3725358⟩,
  ⟨3437350,3725289⟩,
  ⟨3437275,3725220⟩,
  ⟨3437201,3725151⟩,
  ⟨3437126,3725082⟩,
  ⟨3437051,3725014⟩,
  ⟨3436977,3724945⟩,
  ⟨3436902,3724876⟩,
  ⟨3436827,3724807⟩,
  ⟨3436753,3724738⟩,
  ⟨3436678,3724669⟩,
  ⟨3436603,3724600⟩,
  ⟨3436529,3724531⟩,
  ⟨3436454,3724462⟩,
  ⟨3436380,3724393⟩,
  ⟨3436305,3724324⟩
]

theorem screenExample100000Block07296_07328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07296 screenExample100000Boundary07328 screenExample100000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7296 screenExample100000Rows07296_07328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07328_07360 : List CellEndpoint := [
  ⟨3436230,3724256⟩,
  ⟨3436156,3724187⟩,
  ⟨3436081,3724118⟩,
  ⟨3436007,3724049⟩,
  ⟨3435932,3723980⟩,
  ⟨3435857,3723911⟩,
  ⟨3435783,3723843⟩,
  ⟨3435708,3723774⟩,
  ⟨3435634,3723705⟩,
  ⟨3435559,3723636⟩,
  ⟨3435485,3723567⟩,
  ⟨3435410,3723499⟩,
  ⟨3435336,3723430⟩,
  ⟨3435261,3723361⟩,
  ⟨3435187,3723292⟩,
  ⟨3435112,3723224⟩,
  ⟨3435038,3723155⟩,
  ⟨3434963,3723086⟩,
  ⟨3434889,3723017⟩,
  ⟨3434815,3722949⟩,
  ⟨3434740,3722880⟩,
  ⟨3434666,3722811⟩,
  ⟨3434591,3722743⟩,
  ⟨3434517,3722674⟩,
  ⟨3434443,3722605⟩,
  ⟨3434368,3722537⟩,
  ⟨3434294,3722468⟩,
  ⟨3434219,3722399⟩,
  ⟨3434145,3722331⟩,
  ⟨3434071,3722262⟩,
  ⟨3433996,3722193⟩,
  ⟨3433922,3722125⟩
]

theorem screenExample100000Block07328_07360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07328 screenExample100000Boundary07360 screenExample100000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7328 screenExample100000Rows07328_07360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07360_07392 : List CellEndpoint := [
  ⟨3433848,3722056⟩,
  ⟨3433773,3721988⟩,
  ⟨3433699,3721919⟩,
  ⟨3433625,3721850⟩,
  ⟨3433551,3721782⟩,
  ⟨3433476,3721713⟩,
  ⟨3433402,3721645⟩,
  ⟨3433328,3721576⟩,
  ⟨3433253,3721508⟩,
  ⟨3433179,3721439⟩,
  ⟨3433105,3721371⟩,
  ⟨3433031,3721302⟩,
  ⟨3432957,3721234⟩,
  ⟨3432882,3721165⟩,
  ⟨3432808,3721097⟩,
  ⟨3432734,3721028⟩,
  ⟨3432660,3720960⟩,
  ⟨3432586,3720891⟩,
  ⟨3432511,3720823⟩,
  ⟨3432437,3720754⟩,
  ⟨3432363,3720686⟩,
  ⟨3432289,3720617⟩,
  ⟨3432215,3720549⟩,
  ⟨3432141,3720481⟩,
  ⟨3432067,3720412⟩,
  ⟨3431992,3720344⟩,
  ⟨3431918,3720275⟩,
  ⟨3431844,3720207⟩,
  ⟨3431770,3720139⟩,
  ⟨3431696,3720070⟩,
  ⟨3431622,3720002⟩,
  ⟨3431548,3719934⟩
]

theorem screenExample100000Block07360_07392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07360 screenExample100000Boundary07392 screenExample100000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7360 screenExample100000Rows07360_07392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07392_07424 : List CellEndpoint := [
  ⟨3431474,3719865⟩,
  ⟨3431400,3719797⟩,
  ⟨3431326,3719729⟩,
  ⟨3431252,3719660⟩,
  ⟨3431178,3719592⟩,
  ⟨3431104,3719524⟩,
  ⟨3431030,3719455⟩,
  ⟨3430956,3719387⟩,
  ⟨3430882,3719319⟩,
  ⟨3430808,3719251⟩,
  ⟨3430734,3719182⟩,
  ⟨3430660,3719114⟩,
  ⟨3430586,3719046⟩,
  ⟨3430512,3718978⟩,
  ⟨3430438,3718909⟩,
  ⟨3430364,3718841⟩,
  ⟨3430290,3718773⟩,
  ⟨3430216,3718705⟩,
  ⟨3430142,3718637⟩,
  ⟨3430068,3718568⟩,
  ⟨3429994,3718500⟩,
  ⟨3429920,3718432⟩,
  ⟨3429846,3718364⟩,
  ⟨3429773,3718296⟩,
  ⟨3429699,3718228⟩,
  ⟨3429625,3718159⟩,
  ⟨3429551,3718091⟩,
  ⟨3429477,3718023⟩,
  ⟨3429403,3717955⟩,
  ⟨3429329,3717887⟩,
  ⟨3429256,3717819⟩,
  ⟨3429182,3717751⟩
]

theorem screenExample100000Block07392_07424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07392 screenExample100000Boundary07424 screenExample100000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7392 screenExample100000Rows07392_07424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07168_07232 : List CellEndpoint := screenExample100000Rows07168_07200++screenExample100000Rows07200_07232
theorem screenExample100000Block07168_07232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07168 screenExample100000Boundary07232 screenExample100000Rows07168_07232 :=
  screenExample100000Block07168_07200.append screenExample100000Block07200_07232

def screenExample100000Rows07232_07296 : List CellEndpoint := screenExample100000Rows07232_07264++screenExample100000Rows07264_07296
theorem screenExample100000Block07232_07296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07232 screenExample100000Boundary07296 screenExample100000Rows07232_07296 :=
  screenExample100000Block07232_07264.append screenExample100000Block07264_07296

def screenExample100000Rows07168_07296 : List CellEndpoint := screenExample100000Rows07168_07232++screenExample100000Rows07232_07296
theorem screenExample100000Block07168_07296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07168 screenExample100000Boundary07296 screenExample100000Rows07168_07296 :=
  screenExample100000Block07168_07232.append screenExample100000Block07232_07296

def screenExample100000Rows07296_07360 : List CellEndpoint := screenExample100000Rows07296_07328++screenExample100000Rows07328_07360
theorem screenExample100000Block07296_07360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07296 screenExample100000Boundary07360 screenExample100000Rows07296_07360 :=
  screenExample100000Block07296_07328.append screenExample100000Block07328_07360

def screenExample100000Rows07360_07424 : List CellEndpoint := screenExample100000Rows07360_07392++screenExample100000Rows07392_07424
theorem screenExample100000Block07360_07424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07360 screenExample100000Boundary07424 screenExample100000Rows07360_07424 :=
  screenExample100000Block07360_07392.append screenExample100000Block07392_07424

def screenExample100000Rows07296_07424 : List CellEndpoint := screenExample100000Rows07296_07360++screenExample100000Rows07360_07424
theorem screenExample100000Block07296_07424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07296 screenExample100000Boundary07424 screenExample100000Rows07296_07424 :=
  screenExample100000Block07296_07360.append screenExample100000Block07360_07424

def screenExample100000Rows07168_07424 : List CellEndpoint := screenExample100000Rows07168_07296++screenExample100000Rows07296_07424
theorem screenExample100000Block07168_07424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07168 screenExample100000Boundary07424 screenExample100000Rows07168_07424 :=
  screenExample100000Block07168_07296.append screenExample100000Block07296_07424

end V8.RealModel.ScreenGrid
