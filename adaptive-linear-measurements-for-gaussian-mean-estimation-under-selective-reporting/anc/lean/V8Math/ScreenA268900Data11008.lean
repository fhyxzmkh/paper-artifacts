import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows11008_11040 : List CellEndpoint := [
  ⟨3496131,3781690⟩,
  ⟨3496081,3781645⟩,
  ⟨3496031,3781600⟩,
  ⟨3495982,3781554⟩,
  ⟨3495932,3781509⟩,
  ⟨3495883,3781464⟩,
  ⟨3495833,3781419⟩,
  ⟨3495784,3781374⟩,
  ⟨3495734,3781328⟩,
  ⟨3495685,3781283⟩,
  ⟨3495635,3781238⟩,
  ⟨3495586,3781193⟩,
  ⟨3495536,3781148⟩,
  ⟨3495487,3781103⟩,
  ⟨3495437,3781057⟩,
  ⟨3495388,3781012⟩,
  ⟨3495338,3780967⟩,
  ⟨3495289,3780922⟩,
  ⟨3495239,3780877⟩,
  ⟨3495190,3780832⟩,
  ⟨3495140,3780786⟩,
  ⟨3495091,3780741⟩,
  ⟨3495041,3780696⟩,
  ⟨3494992,3780651⟩,
  ⟨3494942,3780606⟩,
  ⟨3494893,3780561⟩,
  ⟨3494843,3780516⟩,
  ⟨3494794,3780471⟩,
  ⟨3494744,3780425⟩,
  ⟨3494695,3780380⟩,
  ⟨3494645,3780335⟩,
  ⟨3494596,3780290⟩
]

theorem screenA268900Block11008_11040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11008 screenA268900Boundary11040 screenA268900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11008 screenA268900Rows11008_11040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11040_11072 : List CellEndpoint := [
  ⟨3494546,3780245⟩,
  ⟨3494497,3780200⟩,
  ⟨3494448,3780155⟩,
  ⟨3494398,3780110⟩,
  ⟨3494349,3780065⟩,
  ⟨3494299,3780020⟩,
  ⟨3494250,3779974⟩,
  ⟨3494200,3779929⟩,
  ⟨3494151,3779884⟩,
  ⟨3494102,3779839⟩,
  ⟨3494052,3779794⟩,
  ⟨3494003,3779749⟩,
  ⟨3493953,3779704⟩,
  ⟨3493904,3779659⟩,
  ⟨3493855,3779614⟩,
  ⟨3493805,3779569⟩,
  ⟨3493756,3779524⟩,
  ⟨3493706,3779479⟩,
  ⟨3493657,3779434⟩,
  ⟨3493608,3779389⟩,
  ⟨3493558,3779344⟩,
  ⟨3493509,3779299⟩,
  ⟨3493460,3779254⟩,
  ⟨3493410,3779209⟩,
  ⟨3493361,3779164⟩,
  ⟨3493312,3779119⟩,
  ⟨3493262,3779074⟩,
  ⟨3493213,3779029⟩,
  ⟨3493164,3778984⟩,
  ⟨3493114,3778939⟩,
  ⟨3493065,3778894⟩,
  ⟨3493015,3778849⟩
]

theorem screenA268900Block11040_11072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11040 screenA268900Boundary11072 screenA268900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11040 screenA268900Rows11040_11072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11072_11104 : List CellEndpoint := [
  ⟨3492966,3778804⟩,
  ⟨3492917,3778759⟩,
  ⟨3492867,3778714⟩,
  ⟨3492818,3778669⟩,
  ⟨3492769,3778624⟩,
  ⟨3492720,3778579⟩,
  ⟨3492670,3778534⟩,
  ⟨3492621,3778489⟩,
  ⟨3492572,3778444⟩,
  ⟨3492522,3778399⟩,
  ⟨3492473,3778354⟩,
  ⟨3492424,3778309⟩,
  ⟨3492374,3778264⟩,
  ⟨3492325,3778219⟩,
  ⟨3492276,3778174⟩,
  ⟨3492227,3778129⟩,
  ⟨3492177,3778084⟩,
  ⟨3492128,3778039⟩,
  ⟨3492079,3777994⟩,
  ⟨3492029,3777949⟩,
  ⟨3491980,3777904⟩,
  ⟨3491931,3777860⟩,
  ⟨3491882,3777815⟩,
  ⟨3491832,3777770⟩,
  ⟨3491783,3777725⟩,
  ⟨3491734,3777680⟩,
  ⟨3491685,3777635⟩,
  ⟨3491635,3777590⟩,
  ⟨3491586,3777545⟩,
  ⟨3491537,3777500⟩,
  ⟨3491488,3777455⟩,
  ⟨3491439,3777411⟩
]

theorem screenA268900Block11072_11104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11072 screenA268900Boundary11104 screenA268900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11072 screenA268900Rows11072_11104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11104_11136 : List CellEndpoint := [
  ⟨3491389,3777366⟩,
  ⟨3491340,3777321⟩,
  ⟨3491291,3777276⟩,
  ⟨3491242,3777231⟩,
  ⟨3491192,3777186⟩,
  ⟨3491143,3777141⟩,
  ⟨3491094,3777097⟩,
  ⟨3491045,3777052⟩,
  ⟨3490996,3777007⟩,
  ⟨3490946,3776962⟩,
  ⟨3490897,3776917⟩,
  ⟨3490848,3776872⟩,
  ⟨3490799,3776828⟩,
  ⟨3490750,3776783⟩,
  ⟨3490701,3776738⟩,
  ⟨3490651,3776693⟩,
  ⟨3490602,3776648⟩,
  ⟨3490553,3776603⟩,
  ⟨3490504,3776559⟩,
  ⟨3490455,3776514⟩,
  ⟨3490406,3776469⟩,
  ⟨3490356,3776424⟩,
  ⟨3490307,3776379⟩,
  ⟨3490258,3776335⟩,
  ⟨3490209,3776290⟩,
  ⟨3490160,3776245⟩,
  ⟨3490111,3776200⟩,
  ⟨3490062,3776155⟩,
  ⟨3490012,3776111⟩,
  ⟨3489963,3776066⟩,
  ⟨3489914,3776021⟩,
  ⟨3489865,3775976⟩
]

theorem screenA268900Block11104_11136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11104 screenA268900Boundary11136 screenA268900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11104 screenA268900Rows11104_11136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11136_11168 : List CellEndpoint := [
  ⟨3489816,3775932⟩,
  ⟨3489767,3775887⟩,
  ⟨3489718,3775842⟩,
  ⟨3489669,3775797⟩,
  ⟨3489619,3775753⟩,
  ⟨3489570,3775708⟩,
  ⟨3489521,3775663⟩,
  ⟨3489472,3775618⟩,
  ⟨3489423,3775574⟩,
  ⟨3489374,3775529⟩,
  ⟨3489325,3775484⟩,
  ⟨3489276,3775439⟩,
  ⟨3489227,3775395⟩,
  ⟨3489178,3775350⟩,
  ⟨3489129,3775305⟩,
  ⟨3489080,3775261⟩,
  ⟨3489031,3775216⟩,
  ⟨3488982,3775171⟩,
  ⟨3488932,3775126⟩,
  ⟨3488883,3775082⟩,
  ⟨3488834,3775037⟩,
  ⟨3488785,3774992⟩,
  ⟨3488736,3774948⟩,
  ⟨3488687,3774903⟩,
  ⟨3488638,3774858⟩,
  ⟨3488589,3774814⟩,
  ⟨3488540,3774769⟩,
  ⟨3488491,3774724⟩,
  ⟨3488442,3774680⟩,
  ⟨3488393,3774635⟩,
  ⟨3488344,3774590⟩,
  ⟨3488295,3774546⟩
]

theorem screenA268900Block11136_11168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11136 screenA268900Boundary11168 screenA268900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11136 screenA268900Rows11136_11168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11168_11200 : List CellEndpoint := [
  ⟨3488246,3774501⟩,
  ⟨3488197,3774456⟩,
  ⟨3488148,3774412⟩,
  ⟨3488099,3774367⟩,
  ⟨3488050,3774323⟩,
  ⟨3488001,3774278⟩,
  ⟨3487952,3774233⟩,
  ⟨3487903,3774189⟩,
  ⟨3487854,3774144⟩,
  ⟨3487805,3774099⟩,
  ⟨3487756,3774055⟩,
  ⟨3487707,3774010⟩,
  ⟨3487658,3773966⟩,
  ⟨3487610,3773921⟩,
  ⟨3487561,3773876⟩,
  ⟨3487512,3773832⟩,
  ⟨3487463,3773787⟩,
  ⟨3487414,3773743⟩,
  ⟨3487365,3773698⟩,
  ⟨3487316,3773653⟩,
  ⟨3487267,3773609⟩,
  ⟨3487218,3773564⟩,
  ⟨3487169,3773520⟩,
  ⟨3487120,3773475⟩,
  ⟨3487071,3773431⟩,
  ⟨3487022,3773386⟩,
  ⟨3486973,3773341⟩,
  ⟨3486924,3773297⟩,
  ⟨3486876,3773252⟩,
  ⟨3486827,3773208⟩,
  ⟨3486778,3773163⟩,
  ⟨3486729,3773119⟩
]

theorem screenA268900Block11168_11200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11168 screenA268900Boundary11200 screenA268900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11168 screenA268900Rows11168_11200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11200_11232 : List CellEndpoint := [
  ⟨3486680,3773074⟩,
  ⟨3486631,3773030⟩,
  ⟨3486582,3772985⟩,
  ⟨3486533,3772941⟩,
  ⟨3486484,3772896⟩,
  ⟨3486436,3772852⟩,
  ⟨3486387,3772807⟩,
  ⟨3486338,3772763⟩,
  ⟨3486289,3772718⟩,
  ⟨3486240,3772674⟩,
  ⟨3486191,3772629⟩,
  ⟨3486142,3772585⟩,
  ⟨3486094,3772540⟩,
  ⟨3486045,3772496⟩,
  ⟨3485996,3772451⟩,
  ⟨3485947,3772407⟩,
  ⟨3485898,3772362⟩,
  ⟨3485849,3772318⟩,
  ⟨3485801,3772273⟩,
  ⟨3485752,3772229⟩,
  ⟨3485703,3772184⟩,
  ⟨3485654,3772140⟩,
  ⟨3485605,3772095⟩,
  ⟨3485556,3772051⟩,
  ⟨3485508,3772006⟩,
  ⟨3485459,3771962⟩,
  ⟨3485410,3771917⟩,
  ⟨3485361,3771873⟩,
  ⟨3485312,3771829⟩,
  ⟨3485264,3771784⟩,
  ⟨3485215,3771740⟩,
  ⟨3485166,3771695⟩
]

theorem screenA268900Block11200_11232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11200 screenA268900Boundary11232 screenA268900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11200 screenA268900Rows11200_11232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11232_11264 : List CellEndpoint := [
  ⟨3485117,3771651⟩,
  ⟨3485069,3771606⟩,
  ⟨3485020,3771562⟩,
  ⟨3484971,3771518⟩,
  ⟨3484922,3771473⟩,
  ⟨3484873,3771429⟩,
  ⟨3484825,3771384⟩,
  ⟨3484776,3771340⟩,
  ⟨3484727,3771296⟩,
  ⟨3484678,3771251⟩,
  ⟨3484630,3771207⟩,
  ⟨3484581,3771162⟩,
  ⟨3484532,3771118⟩,
  ⟨3484483,3771074⟩,
  ⟨3484435,3771029⟩,
  ⟨3484386,3770985⟩,
  ⟨3484337,3770941⟩,
  ⟨3484289,3770896⟩,
  ⟨3484240,3770852⟩,
  ⟨3484191,3770807⟩,
  ⟨3484142,3770763⟩,
  ⟨3484094,3770719⟩,
  ⟨3484045,3770674⟩,
  ⟨3483996,3770630⟩,
  ⟨3483948,3770586⟩,
  ⟨3483899,3770541⟩,
  ⟨3483850,3770497⟩,
  ⟨3483802,3770453⟩,
  ⟨3483753,3770408⟩,
  ⟨3483704,3770364⟩,
  ⟨3483655,3770320⟩,
  ⟨3483607,3770275⟩
]

theorem screenA268900Block11232_11264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11232 screenA268900Boundary11264 screenA268900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11232 screenA268900Rows11232_11264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11008_11072 : List CellEndpoint := screenA268900Rows11008_11040++screenA268900Rows11040_11072
theorem screenA268900Block11008_11072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11008 screenA268900Boundary11072 screenA268900Rows11008_11072 :=
  screenA268900Block11008_11040.append screenA268900Block11040_11072

def screenA268900Rows11072_11136 : List CellEndpoint := screenA268900Rows11072_11104++screenA268900Rows11104_11136
theorem screenA268900Block11072_11136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11072 screenA268900Boundary11136 screenA268900Rows11072_11136 :=
  screenA268900Block11072_11104.append screenA268900Block11104_11136

def screenA268900Rows11008_11136 : List CellEndpoint := screenA268900Rows11008_11072++screenA268900Rows11072_11136
theorem screenA268900Block11008_11136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11008 screenA268900Boundary11136 screenA268900Rows11008_11136 :=
  screenA268900Block11008_11072.append screenA268900Block11072_11136

def screenA268900Rows11136_11200 : List CellEndpoint := screenA268900Rows11136_11168++screenA268900Rows11168_11200
theorem screenA268900Block11136_11200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11136 screenA268900Boundary11200 screenA268900Rows11136_11200 :=
  screenA268900Block11136_11168.append screenA268900Block11168_11200

def screenA268900Rows11200_11264 : List CellEndpoint := screenA268900Rows11200_11232++screenA268900Rows11232_11264
theorem screenA268900Block11200_11264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11200 screenA268900Boundary11264 screenA268900Rows11200_11264 :=
  screenA268900Block11200_11232.append screenA268900Block11232_11264

def screenA268900Rows11136_11264 : List CellEndpoint := screenA268900Rows11136_11200++screenA268900Rows11200_11264
theorem screenA268900Block11136_11264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11136 screenA268900Boundary11264 screenA268900Rows11136_11264 :=
  screenA268900Block11136_11200.append screenA268900Block11200_11264

def screenA268900Rows11008_11264 : List CellEndpoint := screenA268900Rows11008_11136++screenA268900Rows11136_11264
theorem screenA268900Block11008_11264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11008 screenA268900Boundary11264 screenA268900Rows11008_11264 :=
  screenA268900Block11008_11136.append screenA268900Block11136_11264

end V8.RealModel.ScreenGrid
