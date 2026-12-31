import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows03328_03360 : List CellEndpoint := [
  ⟨3843513,4105163⟩,
  ⟨3843365,4105024⟩,
  ⟨3843218,4104885⟩,
  ⟨3843071,4104747⟩,
  ⟨3842924,4104608⟩,
  ⟨3842776,4104469⟩,
  ⟨3842629,4104330⟩,
  ⟨3842482,4104192⟩,
  ⟨3842335,4104053⟩,
  ⟨3842188,4103914⟩,
  ⟨3842041,4103776⟩,
  ⟨3841894,4103637⟩,
  ⟨3841747,4103499⟩,
  ⟨3841600,4103360⟩,
  ⟨3841453,4103222⟩,
  ⟨3841307,4103084⟩,
  ⟨3841160,4102945⟩,
  ⟨3841013,4102807⟩,
  ⟨3840866,4102669⟩,
  ⟨3840720,4102530⟩,
  ⟨3840573,4102392⟩,
  ⟨3840426,4102254⟩,
  ⟨3840280,4102116⟩,
  ⟨3840133,4101978⟩,
  ⟨3839987,4101840⟩,
  ⟨3839840,4101702⟩,
  ⟨3839694,4101564⟩,
  ⟨3839548,4101426⟩,
  ⟨3839401,4101288⟩,
  ⟨3839255,4101150⟩,
  ⟨3839109,4101012⟩,
  ⟨3838963,4100875⟩
]

theorem screenExample100000Block03328_03360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03328 screenExample100000Boundary03360 screenExample100000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3328 screenExample100000Rows03328_03360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03360_03392 : List CellEndpoint := [
  ⟨3838817,4100737⟩,
  ⟨3838670,4100599⟩,
  ⟨3838524,4100461⟩,
  ⟨3838378,4100324⟩,
  ⟨3838232,4100186⟩,
  ⟨3838086,4100049⟩,
  ⟨3837940,4099911⟩,
  ⟨3837795,4099774⟩,
  ⟨3837649,4099636⟩,
  ⟨3837503,4099499⟩,
  ⟨3837357,4099361⟩,
  ⟨3837211,4099224⟩,
  ⟨3837066,4099087⟩,
  ⟨3836920,4098949⟩,
  ⟨3836774,4098812⟩,
  ⟨3836629,4098675⟩,
  ⟨3836483,4098538⟩,
  ⟨3836338,4098401⟩,
  ⟨3836192,4098264⟩,
  ⟨3836047,4098127⟩,
  ⟨3835901,4097990⟩,
  ⟨3835756,4097853⟩,
  ⟨3835611,4097716⟩,
  ⟨3835466,4097579⟩,
  ⟨3835320,4097442⟩,
  ⟨3835175,4097305⟩,
  ⟨3835030,4097168⟩,
  ⟨3834885,4097031⟩,
  ⟨3834740,4096895⟩,
  ⟨3834595,4096758⟩,
  ⟨3834450,4096621⟩,
  ⟨3834305,4096485⟩
]

theorem screenExample100000Block03360_03392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03360 screenExample100000Boundary03392 screenExample100000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3360 screenExample100000Rows03360_03392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03392_03424 : List CellEndpoint := [
  ⟨3834160,4096348⟩,
  ⟨3834015,4096212⟩,
  ⟨3833870,4096075⟩,
  ⟨3833725,4095939⟩,
  ⟨3833580,4095802⟩,
  ⟨3833436,4095666⟩,
  ⟨3833291,4095529⟩,
  ⟨3833146,4095393⟩,
  ⟨3833002,4095257⟩,
  ⟨3832857,4095121⟩,
  ⟨3832712,4094984⟩,
  ⟨3832568,4094848⟩,
  ⟨3832423,4094712⟩,
  ⟨3832279,4094576⟩,
  ⟨3832135,4094440⟩,
  ⟨3831990,4094304⟩,
  ⟨3831846,4094168⟩,
  ⟨3831702,4094032⟩,
  ⟨3831557,4093896⟩,
  ⟨3831413,4093760⟩,
  ⟨3831269,4093624⟩,
  ⟨3831125,4093488⟩,
  ⟨3830981,4093352⟩,
  ⟨3830837,4093217⟩,
  ⟨3830693,4093081⟩,
  ⟨3830549,4092945⟩,
  ⟨3830405,4092810⟩,
  ⟨3830261,4092674⟩,
  ⟨3830117,4092538⟩,
  ⟨3829973,4092403⟩,
  ⟨3829829,4092267⟩,
  ⟨3829685,4092132⟩
]

theorem screenExample100000Block03392_03424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03392 screenExample100000Boundary03424 screenExample100000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3392 screenExample100000Rows03392_03424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03424_03456 : List CellEndpoint := [
  ⟨3829542,4091996⟩,
  ⟨3829398,4091861⟩,
  ⟨3829254,4091726⟩,
  ⟨3829111,4091590⟩,
  ⟨3828967,4091455⟩,
  ⟨3828823,4091320⟩,
  ⟨3828680,4091185⟩,
  ⟨3828536,4091049⟩,
  ⟨3828393,4090914⟩,
  ⟨3828250,4090779⟩,
  ⟨3828106,4090644⟩,
  ⟨3827963,4090509⟩,
  ⟨3827820,4090374⟩,
  ⟨3827676,4090239⟩,
  ⟨3827533,4090104⟩,
  ⟨3827390,4089969⟩,
  ⟨3827247,4089834⟩,
  ⟨3827104,4089699⟩,
  ⟨3826961,4089565⟩,
  ⟨3826818,4089430⟩,
  ⟨3826675,4089295⟩,
  ⟨3826532,4089160⟩,
  ⟨3826389,4089026⟩,
  ⟨3826246,4088891⟩,
  ⟨3826103,4088757⟩,
  ⟨3825960,4088622⟩,
  ⟨3825817,4088488⟩,
  ⟨3825675,4088353⟩,
  ⟨3825532,4088219⟩,
  ⟨3825389,4088084⟩,
  ⟨3825247,4087950⟩,
  ⟨3825104,4087815⟩
]

theorem screenExample100000Block03424_03456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03424 screenExample100000Boundary03456 screenExample100000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3424 screenExample100000Rows03424_03456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03456_03488 : List CellEndpoint := [
  ⟨3824961,4087681⟩,
  ⟨3824819,4087547⟩,
  ⟨3824676,4087413⟩,
  ⟨3824534,4087278⟩,
  ⟨3824392,4087144⟩,
  ⟨3824249,4087010⟩,
  ⟨3824107,4086876⟩,
  ⟨3823964,4086742⟩,
  ⟨3823822,4086608⟩,
  ⟨3823680,4086474⟩,
  ⟨3823538,4086340⟩,
  ⟨3823396,4086206⟩,
  ⟨3823253,4086072⟩,
  ⟨3823111,4085938⟩,
  ⟨3822969,4085804⟩,
  ⟨3822827,4085671⟩,
  ⟨3822685,4085537⟩,
  ⟨3822543,4085403⟩,
  ⟨3822401,4085270⟩,
  ⟨3822260,4085136⟩,
  ⟨3822118,4085002⟩,
  ⟨3821976,4084869⟩,
  ⟨3821834,4084735⟩,
  ⟨3821692,4084602⟩,
  ⟨3821551,4084468⟩,
  ⟨3821409,4084335⟩,
  ⟨3821268,4084201⟩,
  ⟨3821126,4084068⟩,
  ⟨3820984,4083935⟩,
  ⟨3820843,4083801⟩,
  ⟨3820701,4083668⟩,
  ⟨3820560,4083535⟩
]

theorem screenExample100000Block03456_03488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03456 screenExample100000Boundary03488 screenExample100000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3456 screenExample100000Rows03456_03488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03488_03520 : List CellEndpoint := [
  ⟨3820419,4083402⟩,
  ⟨3820277,4083268⟩,
  ⟨3820136,4083135⟩,
  ⟨3819995,4083002⟩,
  ⟨3819853,4082869⟩,
  ⟨3819712,4082736⟩,
  ⟨3819571,4082603⟩,
  ⟨3819430,4082470⟩,
  ⟨3819289,4082337⟩,
  ⟨3819148,4082204⟩,
  ⟨3819006,4082071⟩,
  ⟨3818865,4081939⟩,
  ⟨3818724,4081806⟩,
  ⟨3818584,4081673⟩,
  ⟨3818443,4081540⟩,
  ⟨3818302,4081408⟩,
  ⟨3818161,4081275⟩,
  ⟨3818020,4081142⟩,
  ⟨3817879,4081010⟩,
  ⟨3817739,4080877⟩,
  ⟨3817598,4080745⟩,
  ⟨3817457,4080612⟩,
  ⟨3817317,4080480⟩,
  ⟨3817176,4080347⟩,
  ⟨3817036,4080215⟩,
  ⟨3816895,4080082⟩,
  ⟨3816755,4079950⟩,
  ⟨3816614,4079818⟩,
  ⟨3816474,4079686⟩,
  ⟨3816333,4079553⟩,
  ⟨3816193,4079421⟩,
  ⟨3816053,4079289⟩
]

theorem screenExample100000Block03488_03520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03488 screenExample100000Boundary03520 screenExample100000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3488 screenExample100000Rows03488_03520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03520_03552 : List CellEndpoint := [
  ⟨3815912,4079157⟩,
  ⟨3815772,4079025⟩,
  ⟨3815632,4078893⟩,
  ⟨3815492,4078761⟩,
  ⟨3815352,4078629⟩,
  ⟨3815212,4078497⟩,
  ⟨3815072,4078365⟩,
  ⟨3814931,4078233⟩,
  ⟨3814792,4078101⟩,
  ⟨3814652,4077969⟩,
  ⟨3814512,4077838⟩,
  ⟨3814372,4077706⟩,
  ⟨3814232,4077574⟩,
  ⟨3814092,4077442⟩,
  ⟨3813952,4077311⟩,
  ⟨3813813,4077179⟩,
  ⟨3813673,4077048⟩,
  ⟨3813533,4076916⟩,
  ⟨3813394,4076785⟩,
  ⟨3813254,4076653⟩,
  ⟨3813114,4076522⟩,
  ⟨3812975,4076390⟩,
  ⟨3812835,4076259⟩,
  ⟨3812696,4076128⟩,
  ⟨3812556,4075996⟩,
  ⟨3812417,4075865⟩,
  ⟨3812278,4075734⟩,
  ⟨3812138,4075602⟩,
  ⟨3811999,4075471⟩,
  ⟨3811860,4075340⟩,
  ⟨3811721,4075209⟩,
  ⟨3811581,4075078⟩
]

theorem screenExample100000Block03520_03552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03520 screenExample100000Boundary03552 screenExample100000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3520 screenExample100000Rows03520_03552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03552_03584 : List CellEndpoint := [
  ⟨3811442,4074947⟩,
  ⟨3811303,4074816⟩,
  ⟨3811164,4074685⟩,
  ⟨3811025,4074554⟩,
  ⟨3810886,4074423⟩,
  ⟨3810747,4074292⟩,
  ⟨3810608,4074161⟩,
  ⟨3810469,4074030⟩,
  ⟨3810330,4073900⟩,
  ⟨3810191,4073769⟩,
  ⟨3810053,4073638⟩,
  ⟨3809914,4073507⟩,
  ⟨3809775,4073377⟩,
  ⟨3809636,4073246⟩,
  ⟨3809498,4073116⟩,
  ⟨3809359,4072985⟩,
  ⟨3809221,4072855⟩,
  ⟨3809082,4072724⟩,
  ⟨3808943,4072594⟩,
  ⟨3808805,4072463⟩,
  ⟨3808666,4072333⟩,
  ⟨3808528,4072202⟩,
  ⟨3808390,4072072⟩,
  ⟨3808251,4071942⟩,
  ⟨3808113,4071812⟩,
  ⟨3807975,4071681⟩,
  ⟨3807836,4071551⟩,
  ⟨3807698,4071421⟩,
  ⟨3807560,4071291⟩,
  ⟨3807422,4071161⟩,
  ⟨3807284,4071031⟩,
  ⟨3807146,4070901⟩
]

theorem screenExample100000Block03552_03584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03552 screenExample100000Boundary03584 screenExample100000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3552 screenExample100000Rows03552_03584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03328_03392 : List CellEndpoint := screenExample100000Rows03328_03360++screenExample100000Rows03360_03392
theorem screenExample100000Block03328_03392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03328 screenExample100000Boundary03392 screenExample100000Rows03328_03392 :=
  screenExample100000Block03328_03360.append screenExample100000Block03360_03392

def screenExample100000Rows03392_03456 : List CellEndpoint := screenExample100000Rows03392_03424++screenExample100000Rows03424_03456
theorem screenExample100000Block03392_03456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03392 screenExample100000Boundary03456 screenExample100000Rows03392_03456 :=
  screenExample100000Block03392_03424.append screenExample100000Block03424_03456

def screenExample100000Rows03328_03456 : List CellEndpoint := screenExample100000Rows03328_03392++screenExample100000Rows03392_03456
theorem screenExample100000Block03328_03456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03328 screenExample100000Boundary03456 screenExample100000Rows03328_03456 :=
  screenExample100000Block03328_03392.append screenExample100000Block03392_03456

def screenExample100000Rows03456_03520 : List CellEndpoint := screenExample100000Rows03456_03488++screenExample100000Rows03488_03520
theorem screenExample100000Block03456_03520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03456 screenExample100000Boundary03520 screenExample100000Rows03456_03520 :=
  screenExample100000Block03456_03488.append screenExample100000Block03488_03520

def screenExample100000Rows03520_03584 : List CellEndpoint := screenExample100000Rows03520_03552++screenExample100000Rows03552_03584
theorem screenExample100000Block03520_03584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03520 screenExample100000Boundary03584 screenExample100000Rows03520_03584 :=
  screenExample100000Block03520_03552.append screenExample100000Block03552_03584

def screenExample100000Rows03456_03584 : List CellEndpoint := screenExample100000Rows03456_03520++screenExample100000Rows03520_03584
theorem screenExample100000Block03456_03584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03456 screenExample100000Boundary03584 screenExample100000Rows03456_03584 :=
  screenExample100000Block03456_03520.append screenExample100000Block03520_03584

def screenExample100000Rows03328_03584 : List CellEndpoint := screenExample100000Rows03328_03456++screenExample100000Rows03456_03584
theorem screenExample100000Block03328_03584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03328 screenExample100000Boundary03584 screenExample100000Rows03328_03584 :=
  screenExample100000Block03328_03456.append screenExample100000Block03456_03584

end V8.RealModel.ScreenGrid
