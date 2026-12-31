import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows03072_03104 : List CellEndpoint := [
  ⟨3882593,4142019⟩,
  ⟨3882435,4141870⟩,
  ⟨3882277,4141721⟩,
  ⟨3882119,4141571⟩,
  ⟨3881961,4141422⟩,
  ⟨3881803,4141273⟩,
  ⟨3881645,4141124⟩,
  ⟨3881487,4140975⟩,
  ⟨3881329,4140826⟩,
  ⟨3881171,4140677⟩,
  ⟨3881013,4140528⟩,
  ⟨3880856,4140380⟩,
  ⟨3880698,4140231⟩,
  ⟨3880540,4140082⟩,
  ⟨3880383,4139933⟩,
  ⟨3880225,4139785⟩,
  ⟨3880068,4139636⟩,
  ⟨3879910,4139487⟩,
  ⟨3879753,4139339⟩,
  ⟨3879595,4139190⟩,
  ⟨3879438,4139042⟩,
  ⟨3879281,4138894⟩,
  ⟨3879124,4138745⟩,
  ⟨3878966,4138597⟩,
  ⟨3878809,4138449⟩,
  ⟨3878652,4138301⟩,
  ⟨3878495,4138152⟩,
  ⟨3878338,4138004⟩,
  ⟨3878181,4137856⟩,
  ⟨3878024,4137708⟩,
  ⟨3877867,4137560⟩,
  ⟨3877710,4137412⟩
]

theorem screenExample100000Block03072_03104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03072 screenExample100000Boundary03104 screenExample100000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3072 screenExample100000Rows03072_03104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03104_03136 : List CellEndpoint := [
  ⟨3877554,4137264⟩,
  ⟨3877397,4137116⟩,
  ⟨3877240,4136968⟩,
  ⟨3877084,4136821⟩,
  ⟨3876927,4136673⟩,
  ⟨3876770,4136525⟩,
  ⟨3876614,4136378⟩,
  ⟨3876457,4136230⟩,
  ⟨3876301,4136082⟩,
  ⟨3876145,4135935⟩,
  ⟨3875988,4135787⟩,
  ⟨3875832,4135640⟩,
  ⟨3875676,4135493⟩,
  ⟨3875520,4135345⟩,
  ⟨3875363,4135198⟩,
  ⟨3875207,4135051⟩,
  ⟨3875051,4134903⟩,
  ⟨3874895,4134756⟩,
  ⟨3874739,4134609⟩,
  ⟨3874583,4134462⟩,
  ⟨3874427,4134315⟩,
  ⟨3874271,4134168⟩,
  ⟨3874116,4134021⟩,
  ⟨3873960,4133874⟩,
  ⟨3873804,4133727⟩,
  ⟨3873648,4133580⟩,
  ⟨3873493,4133433⟩,
  ⟨3873337,4133287⟩,
  ⟨3873182,4133140⟩,
  ⟨3873026,4132993⟩,
  ⟨3872871,4132846⟩,
  ⟨3872715,4132700⟩
]

theorem screenExample100000Block03104_03136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03104 screenExample100000Boundary03136 screenExample100000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3104 screenExample100000Rows03104_03136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03136_03168 : List CellEndpoint := [
  ⟨3872560,4132553⟩,
  ⟨3872405,4132407⟩,
  ⟨3872249,4132260⟩,
  ⟨3872094,4132114⟩,
  ⟨3871939,4131967⟩,
  ⟨3871784,4131821⟩,
  ⟨3871629,4131675⟩,
  ⟨3871474,4131529⟩,
  ⟨3871319,4131382⟩,
  ⟨3871164,4131236⟩,
  ⟨3871009,4131090⟩,
  ⟨3870854,4130944⟩,
  ⟨3870699,4130798⟩,
  ⟨3870544,4130652⟩,
  ⟨3870389,4130506⟩,
  ⟨3870235,4130360⟩,
  ⟨3870080,4130214⟩,
  ⟨3869925,4130068⟩,
  ⟨3869771,4129922⟩,
  ⟨3869616,4129777⟩,
  ⟨3869462,4129631⟩,
  ⟨3869307,4129485⟩,
  ⟨3869153,4129340⟩,
  ⟨3868999,4129194⟩,
  ⟨3868844,4129048⟩,
  ⟨3868690,4128903⟩,
  ⟨3868536,4128757⟩,
  ⟨3868382,4128612⟩,
  ⟨3868227,4128467⟩,
  ⟨3868073,4128321⟩,
  ⟨3867919,4128176⟩,
  ⟨3867765,4128031⟩
]

theorem screenExample100000Block03136_03168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03136 screenExample100000Boundary03168 screenExample100000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3136 screenExample100000Rows03136_03168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03168_03200 : List CellEndpoint := [
  ⟨3867611,4127885⟩,
  ⟨3867457,4127740⟩,
  ⟨3867303,4127595⟩,
  ⟨3867150,4127450⟩,
  ⟨3866996,4127305⟩,
  ⟨3866842,4127160⟩,
  ⟨3866688,4127015⟩,
  ⟨3866535,4126870⟩,
  ⟨3866381,4126725⟩,
  ⟨3866227,4126580⟩,
  ⟨3866074,4126435⟩,
  ⟨3865920,4126291⟩,
  ⟨3865767,4126146⟩,
  ⟨3865614,4126001⟩,
  ⟨3865460,4125857⟩,
  ⟨3865307,4125712⟩,
  ⟨3865154,4125567⟩,
  ⟨3865000,4125423⟩,
  ⟨3864847,4125278⟩,
  ⟨3864694,4125134⟩,
  ⟨3864541,4124990⟩,
  ⟨3864388,4124845⟩,
  ⟨3864235,4124701⟩,
  ⟨3864082,4124557⟩,
  ⟨3863929,4124412⟩,
  ⟨3863776,4124268⟩,
  ⟨3863623,4124124⟩,
  ⟨3863470,4123980⟩,
  ⟨3863317,4123836⟩,
  ⟨3863165,4123692⟩,
  ⟨3863012,4123548⟩,
  ⟨3862859,4123404⟩
]

theorem screenExample100000Block03168_03200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03168 screenExample100000Boundary03200 screenExample100000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3168 screenExample100000Rows03168_03200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03200_03232 : List CellEndpoint := [
  ⟨3862707,4123260⟩,
  ⟨3862554,4123116⟩,
  ⟨3862402,4122972⟩,
  ⟨3862249,4122828⟩,
  ⟨3862097,4122684⟩,
  ⟨3861944,4122541⟩,
  ⟨3861792,4122397⟩,
  ⟨3861640,4122253⟩,
  ⟨3861487,4122110⟩,
  ⟨3861335,4121966⟩,
  ⟨3861183,4121823⟩,
  ⟨3861031,4121679⟩,
  ⟨3860879,4121536⟩,
  ⟨3860727,4121392⟩,
  ⟨3860575,4121249⟩,
  ⟨3860423,4121106⟩,
  ⟨3860271,4120962⟩,
  ⟨3860119,4120819⟩,
  ⟨3859967,4120676⟩,
  ⟨3859815,4120533⟩,
  ⟨3859663,4120390⟩,
  ⟨3859512,4120247⟩,
  ⟨3859360,4120104⟩,
  ⟨3859208,4119961⟩,
  ⟨3859057,4119818⟩,
  ⟨3858905,4119675⟩,
  ⟨3858754,4119532⟩,
  ⟨3858602,4119389⟩,
  ⟨3858451,4119246⟩,
  ⟨3858299,4119104⟩,
  ⟨3858148,4118961⟩,
  ⟨3857997,4118818⟩
]

theorem screenExample100000Block03200_03232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03200 screenExample100000Boundary03232 screenExample100000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3200 screenExample100000Rows03200_03232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03232_03264 : List CellEndpoint := [
  ⟨3857845,4118675⟩,
  ⟨3857694,4118533⟩,
  ⟨3857543,4118390⟩,
  ⟨3857392,4118248⟩,
  ⟨3857241,4118105⟩,
  ⟨3857090,4117963⟩,
  ⟨3856939,4117820⟩,
  ⟨3856788,4117678⟩,
  ⟨3856637,4117536⟩,
  ⟨3856486,4117393⟩,
  ⟨3856335,4117251⟩,
  ⟨3856184,4117109⟩,
  ⟨3856033,4116967⟩,
  ⟨3855883,4116825⟩,
  ⟨3855732,4116683⟩,
  ⟨3855581,4116541⟩,
  ⟨3855431,4116399⟩,
  ⟨3855280,4116257⟩,
  ⟨3855130,4116115⟩,
  ⟨3854979,4115973⟩,
  ⟨3854829,4115831⟩,
  ⟨3854678,4115689⟩,
  ⟨3854528,4115547⟩,
  ⟨3854378,4115406⟩,
  ⟨3854227,4115264⟩,
  ⟨3854077,4115122⟩,
  ⟨3853927,4114981⟩,
  ⟨3853777,4114839⟩,
  ⟨3853627,4114698⟩,
  ⟨3853476,4114556⟩,
  ⟨3853326,4114415⟩,
  ⟨3853176,4114273⟩
]

theorem screenExample100000Block03232_03264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03232 screenExample100000Boundary03264 screenExample100000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3232 screenExample100000Rows03232_03264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03264_03296 : List CellEndpoint := [
  ⟨3853026,4114132⟩,
  ⟨3852877,4113990⟩,
  ⟨3852727,4113849⟩,
  ⟨3852577,4113708⟩,
  ⟨3852427,4113567⟩,
  ⟨3852277,4113425⟩,
  ⟨3852128,4113284⟩,
  ⟨3851978,4113143⟩,
  ⟨3851828,4113002⟩,
  ⟨3851679,4112861⟩,
  ⟨3851529,4112720⟩,
  ⟨3851380,4112579⟩,
  ⟨3851230,4112438⟩,
  ⟨3851081,4112297⟩,
  ⟨3850931,4112156⟩,
  ⟨3850782,4112016⟩,
  ⟨3850633,4111875⟩,
  ⟨3850483,4111734⟩,
  ⟨3850334,4111594⟩,
  ⟨3850185,4111453⟩,
  ⟨3850036,4111312⟩,
  ⟨3849887,4111172⟩,
  ⟨3849738,4111031⟩,
  ⟨3849589,4110891⟩,
  ⟨3849440,4110750⟩,
  ⟨3849291,4110610⟩,
  ⟨3849142,4110469⟩,
  ⟨3848993,4110329⟩,
  ⟨3848844,4110189⟩,
  ⟨3848695,4110049⟩,
  ⟨3848547,4109908⟩,
  ⟨3848398,4109768⟩
]

theorem screenExample100000Block03264_03296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03264 screenExample100000Boundary03296 screenExample100000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3264 screenExample100000Rows03264_03296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03296_03328 : List CellEndpoint := [
  ⟨3848249,4109628⟩,
  ⟨3848101,4109488⟩,
  ⟨3847952,4109348⟩,
  ⟨3847803,4109208⟩,
  ⟨3847655,4109068⟩,
  ⟨3847506,4108928⟩,
  ⟨3847358,4108788⟩,
  ⟨3847210,4108648⟩,
  ⟨3847061,4108508⟩,
  ⟨3846913,4108368⟩,
  ⟨3846765,4108229⟩,
  ⟨3846616,4108089⟩,
  ⟨3846468,4107949⟩,
  ⟨3846320,4107809⟩,
  ⟨3846172,4107670⟩,
  ⟨3846024,4107530⟩,
  ⟨3845876,4107391⟩,
  ⟨3845728,4107251⟩,
  ⟨3845580,4107112⟩,
  ⟨3845432,4106972⟩,
  ⟨3845284,4106833⟩,
  ⟨3845136,4106694⟩,
  ⟨3844989,4106554⟩,
  ⟨3844841,4106415⟩,
  ⟨3844693,4106276⟩,
  ⟨3844545,4106137⟩,
  ⟨3844398,4105997⟩,
  ⟨3844250,4105858⟩,
  ⟨3844103,4105719⟩,
  ⟨3843955,4105580⟩,
  ⟨3843808,4105441⟩,
  ⟨3843660,4105302⟩
]

theorem screenExample100000Block03296_03328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03296 screenExample100000Boundary03328 screenExample100000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3296 screenExample100000Rows03296_03328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03072_03136 : List CellEndpoint := screenExample100000Rows03072_03104++screenExample100000Rows03104_03136
theorem screenExample100000Block03072_03136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03072 screenExample100000Boundary03136 screenExample100000Rows03072_03136 :=
  screenExample100000Block03072_03104.append screenExample100000Block03104_03136

def screenExample100000Rows03136_03200 : List CellEndpoint := screenExample100000Rows03136_03168++screenExample100000Rows03168_03200
theorem screenExample100000Block03136_03200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03136 screenExample100000Boundary03200 screenExample100000Rows03136_03200 :=
  screenExample100000Block03136_03168.append screenExample100000Block03168_03200

def screenExample100000Rows03072_03200 : List CellEndpoint := screenExample100000Rows03072_03136++screenExample100000Rows03136_03200
theorem screenExample100000Block03072_03200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03072 screenExample100000Boundary03200 screenExample100000Rows03072_03200 :=
  screenExample100000Block03072_03136.append screenExample100000Block03136_03200

def screenExample100000Rows03200_03264 : List CellEndpoint := screenExample100000Rows03200_03232++screenExample100000Rows03232_03264
theorem screenExample100000Block03200_03264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03200 screenExample100000Boundary03264 screenExample100000Rows03200_03264 :=
  screenExample100000Block03200_03232.append screenExample100000Block03232_03264

def screenExample100000Rows03264_03328 : List CellEndpoint := screenExample100000Rows03264_03296++screenExample100000Rows03296_03328
theorem screenExample100000Block03264_03328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03264 screenExample100000Boundary03328 screenExample100000Rows03264_03328 :=
  screenExample100000Block03264_03296.append screenExample100000Block03296_03328

def screenExample100000Rows03200_03328 : List CellEndpoint := screenExample100000Rows03200_03264++screenExample100000Rows03264_03328
theorem screenExample100000Block03200_03328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03200 screenExample100000Boundary03328 screenExample100000Rows03200_03328 :=
  screenExample100000Block03200_03264.append screenExample100000Block03264_03328

def screenExample100000Rows03072_03328 : List CellEndpoint := screenExample100000Rows03072_03200++screenExample100000Rows03200_03328
theorem screenExample100000Block03072_03328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03072 screenExample100000Boundary03328 screenExample100000Rows03072_03328 :=
  screenExample100000Block03072_03200.append screenExample100000Block03200_03328

end V8.RealModel.ScreenGrid
