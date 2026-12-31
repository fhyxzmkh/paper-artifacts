import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows05376_05408 : List CellEndpoint := [
  ⟨3864083,4124516⟩,
  ⟨3863992,4124430⟩,
  ⟨3863901,4124344⟩,
  ⟨3863810,4124259⟩,
  ⟨3863720,4124173⟩,
  ⟨3863629,4124088⟩,
  ⟨3863538,4124002⟩,
  ⟨3863447,4123916⟩,
  ⟨3863357,4123831⟩,
  ⟨3863266,4123745⟩,
  ⟨3863175,4123660⟩,
  ⟨3863084,4123574⟩,
  ⟨3862994,4123489⟩,
  ⟨3862903,4123404⟩,
  ⟨3862812,4123318⟩,
  ⟨3862722,4123233⟩,
  ⟨3862631,4123147⟩,
  ⟨3862541,4123062⟩,
  ⟨3862450,4122976⟩,
  ⟨3862360,4122891⟩,
  ⟨3862269,4122806⟩,
  ⟨3862178,4122720⟩,
  ⟨3862088,4122635⟩,
  ⟨3861997,4122550⟩,
  ⟨3861907,4122464⟩,
  ⟨3861816,4122379⟩,
  ⟨3861726,4122294⟩,
  ⟨3861636,4122209⟩,
  ⟨3861545,4122123⟩,
  ⟨3861455,4122038⟩,
  ⟨3861364,4121953⟩,
  ⟨3861274,4121868⟩
]

theorem screenA268900Block05376_05408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05376 screenA268900Boundary05408 screenA268900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5376 screenA268900Rows05376_05408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05408_05440 : List CellEndpoint := [
  ⟨3861184,4121783⟩,
  ⟨3861093,4121697⟩,
  ⟨3861003,4121612⟩,
  ⟨3860913,4121527⟩,
  ⟨3860822,4121442⟩,
  ⟨3860732,4121357⟩,
  ⟨3860642,4121272⟩,
  ⟨3860551,4121187⟩,
  ⟨3860461,4121102⟩,
  ⟨3860371,4121017⟩,
  ⟨3860281,4120932⟩,
  ⟨3860190,4120847⟩,
  ⟨3860100,4120762⟩,
  ⟨3860010,4120677⟩,
  ⟨3859920,4120592⟩,
  ⟨3859830,4120507⟩,
  ⟨3859740,4120422⟩,
  ⟨3859649,4120337⟩,
  ⟨3859559,4120252⟩,
  ⟨3859469,4120167⟩,
  ⟨3859379,4120082⟩,
  ⟨3859289,4119997⟩,
  ⟨3859199,4119912⟩,
  ⟨3859109,4119827⟩,
  ⟨3859019,4119742⟩,
  ⟨3858929,4119658⟩,
  ⟨3858839,4119573⟩,
  ⟨3858749,4119488⟩,
  ⟨3858659,4119403⟩,
  ⟨3858569,4119318⟩,
  ⟨3858479,4119234⟩,
  ⟨3858389,4119149⟩
]

theorem screenA268900Block05408_05440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05408 screenA268900Boundary05440 screenA268900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5408 screenA268900Rows05408_05440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05440_05472 : List CellEndpoint := [
  ⟨3858299,4119064⟩,
  ⟨3858210,4118979⟩,
  ⟨3858120,4118895⟩,
  ⟨3858030,4118810⟩,
  ⟨3857940,4118725⟩,
  ⟨3857850,4118641⟩,
  ⟨3857760,4118556⟩,
  ⟨3857671,4118471⟩,
  ⟨3857581,4118387⟩,
  ⟨3857491,4118302⟩,
  ⟨3857401,4118218⟩,
  ⟨3857311,4118133⟩,
  ⟨3857222,4118048⟩,
  ⟨3857132,4117964⟩,
  ⟨3857042,4117879⟩,
  ⟨3856953,4117795⟩,
  ⟨3856863,4117710⟩,
  ⟨3856773,4117626⟩,
  ⟨3856684,4117541⟩,
  ⟨3856594,4117457⟩,
  ⟨3856504,4117372⟩,
  ⟨3856415,4117288⟩,
  ⟨3856325,4117204⟩,
  ⟨3856236,4117119⟩,
  ⟨3856146,4117035⟩,
  ⟨3856057,4116950⟩,
  ⟨3855967,4116866⟩,
  ⟨3855878,4116782⟩,
  ⟨3855788,4116697⟩,
  ⟨3855699,4116613⟩,
  ⟨3855609,4116529⟩,
  ⟨3855520,4116444⟩
]

theorem screenA268900Block05440_05472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05440 screenA268900Boundary05472 screenA268900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5440 screenA268900Rows05440_05472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05472_05504 : List CellEndpoint := [
  ⟨3855430,4116360⟩,
  ⟨3855341,4116276⟩,
  ⟨3855251,4116192⟩,
  ⟨3855162,4116107⟩,
  ⟨3855073,4116023⟩,
  ⟨3854983,4115939⟩,
  ⟨3854894,4115855⟩,
  ⟨3854805,4115770⟩,
  ⟨3854715,4115686⟩,
  ⟨3854626,4115602⟩,
  ⟨3854537,4115518⟩,
  ⟨3854447,4115434⟩,
  ⟨3854358,4115350⟩,
  ⟨3854269,4115266⟩,
  ⟨3854180,4115181⟩,
  ⟨3854090,4115097⟩,
  ⟨3854001,4115013⟩,
  ⟨3853912,4114929⟩,
  ⟨3853823,4114845⟩,
  ⟨3853734,4114761⟩,
  ⟨3853645,4114677⟩,
  ⟨3853555,4114593⟩,
  ⟨3853466,4114509⟩,
  ⟨3853377,4114425⟩,
  ⟨3853288,4114341⟩,
  ⟨3853199,4114257⟩,
  ⟨3853110,4114173⟩,
  ⟨3853021,4114090⟩,
  ⟨3852932,4114006⟩,
  ⟨3852843,4113922⟩,
  ⟨3852754,4113838⟩,
  ⟨3852665,4113754⟩
]

theorem screenA268900Block05472_05504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05472 screenA268900Boundary05504 screenA268900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5472 screenA268900Rows05472_05504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05504_05536 : List CellEndpoint := [
  ⟨3852576,4113670⟩,
  ⟨3852487,4113586⟩,
  ⟨3852398,4113502⟩,
  ⟨3852309,4113419⟩,
  ⟨3852220,4113335⟩,
  ⟨3852131,4113251⟩,
  ⟨3852042,4113167⟩,
  ⟨3851953,4113084⟩,
  ⟨3851865,4113000⟩,
  ⟨3851776,4112916⟩,
  ⟨3851687,4112832⟩,
  ⟨3851598,4112749⟩,
  ⟨3851509,4112665⟩,
  ⟨3851420,4112581⟩,
  ⟨3851332,4112498⟩,
  ⟨3851243,4112414⟩,
  ⟨3851154,4112330⟩,
  ⟨3851065,4112247⟩,
  ⟨3850977,4112163⟩,
  ⟨3850888,4112080⟩,
  ⟨3850799,4111996⟩,
  ⟨3850711,4111913⟩,
  ⟨3850622,4111829⟩,
  ⟨3850533,4111745⟩,
  ⟨3850445,4111662⟩,
  ⟨3850356,4111578⟩,
  ⟨3850267,4111495⟩,
  ⟨3850179,4111411⟩,
  ⟨3850090,4111328⟩,
  ⟨3850002,4111245⟩,
  ⟨3849913,4111161⟩,
  ⟨3849825,4111078⟩
]

theorem screenA268900Block05504_05536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05504 screenA268900Boundary05536 screenA268900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5504 screenA268900Rows05504_05536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05536_05568 : List CellEndpoint := [
  ⟨3849736,4110994⟩,
  ⟨3849648,4110911⟩,
  ⟨3849559,4110827⟩,
  ⟨3849471,4110744⟩,
  ⟨3849382,4110661⟩,
  ⟨3849294,4110577⟩,
  ⟨3849205,4110494⟩,
  ⟨3849117,4110411⟩,
  ⟨3849028,4110327⟩,
  ⟨3848940,4110244⟩,
  ⟨3848852,4110161⟩,
  ⟨3848763,4110078⟩,
  ⟨3848675,4109994⟩,
  ⟨3848587,4109911⟩,
  ⟨3848498,4109828⟩,
  ⟨3848410,4109745⟩,
  ⟨3848322,4109661⟩,
  ⟨3848233,4109578⟩,
  ⟨3848145,4109495⟩,
  ⟨3848057,4109412⟩,
  ⟨3847969,4109329⟩,
  ⟨3847880,4109246⟩,
  ⟨3847792,4109163⟩,
  ⟨3847704,4109079⟩,
  ⟨3847616,4108996⟩,
  ⟨3847528,4108913⟩,
  ⟨3847439,4108830⟩,
  ⟨3847351,4108747⟩,
  ⟨3847263,4108664⟩,
  ⟨3847175,4108581⟩,
  ⟨3847087,4108498⟩,
  ⟨3846999,4108415⟩
]

theorem screenA268900Block05536_05568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05536 screenA268900Boundary05568 screenA268900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5536 screenA268900Rows05536_05568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05568_05600 : List CellEndpoint := [
  ⟨3846911,4108332⟩,
  ⟨3846823,4108249⟩,
  ⟨3846735,4108166⟩,
  ⟨3846647,4108083⟩,
  ⟨3846559,4108000⟩,
  ⟨3846471,4107917⟩,
  ⟨3846383,4107835⟩,
  ⟨3846295,4107752⟩,
  ⟨3846207,4107669⟩,
  ⟨3846119,4107586⟩,
  ⟨3846031,4107503⟩,
  ⟨3845943,4107420⟩,
  ⟨3845855,4107337⟩,
  ⟨3845767,4107255⟩,
  ⟨3845679,4107172⟩,
  ⟨3845591,4107089⟩,
  ⟨3845503,4107006⟩,
  ⟨3845416,4106924⟩,
  ⟨3845328,4106841⟩,
  ⟨3845240,4106758⟩,
  ⟨3845152,4106675⟩,
  ⟨3845064,4106593⟩,
  ⟨3844977,4106510⟩,
  ⟨3844889,4106427⟩,
  ⟨3844801,4106345⟩,
  ⟨3844713,4106262⟩,
  ⟨3844626,4106179⟩,
  ⟨3844538,4106097⟩,
  ⟨3844450,4106014⟩,
  ⟨3844363,4105932⟩,
  ⟨3844275,4105849⟩,
  ⟨3844187,4105766⟩
]

theorem screenA268900Block05568_05600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05568 screenA268900Boundary05600 screenA268900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5568 screenA268900Rows05568_05600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05600_05632 : List CellEndpoint := [
  ⟨3844100,4105684⟩,
  ⟨3844012,4105601⟩,
  ⟨3843924,4105519⟩,
  ⟨3843837,4105436⟩,
  ⟨3843749,4105354⟩,
  ⟨3843662,4105271⟩,
  ⟨3843574,4105189⟩,
  ⟨3843487,4105106⟩,
  ⟨3843399,4105024⟩,
  ⟨3843312,4104941⟩,
  ⟨3843224,4104859⟩,
  ⟨3843137,4104777⟩,
  ⟨3843049,4104694⟩,
  ⟨3842962,4104612⟩,
  ⟨3842874,4104529⟩,
  ⟨3842787,4104447⟩,
  ⟨3842699,4104365⟩,
  ⟨3842612,4104282⟩,
  ⟨3842525,4104200⟩,
  ⟨3842437,4104118⟩,
  ⟨3842350,4104035⟩,
  ⟨3842263,4103953⟩,
  ⟨3842175,4103871⟩,
  ⟨3842088,4103789⟩,
  ⟨3842001,4103706⟩,
  ⟨3841913,4103624⟩,
  ⟨3841826,4103542⟩,
  ⟨3841739,4103460⟩,
  ⟨3841652,4103378⟩,
  ⟨3841564,4103295⟩,
  ⟨3841477,4103213⟩,
  ⟨3841390,4103131⟩
]

theorem screenA268900Block05600_05632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05600 screenA268900Boundary05632 screenA268900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5600 screenA268900Rows05600_05632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05376_05440 : List CellEndpoint := screenA268900Rows05376_05408++screenA268900Rows05408_05440
theorem screenA268900Block05376_05440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05376 screenA268900Boundary05440 screenA268900Rows05376_05440 :=
  screenA268900Block05376_05408.append screenA268900Block05408_05440

def screenA268900Rows05440_05504 : List CellEndpoint := screenA268900Rows05440_05472++screenA268900Rows05472_05504
theorem screenA268900Block05440_05504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05440 screenA268900Boundary05504 screenA268900Rows05440_05504 :=
  screenA268900Block05440_05472.append screenA268900Block05472_05504

def screenA268900Rows05376_05504 : List CellEndpoint := screenA268900Rows05376_05440++screenA268900Rows05440_05504
theorem screenA268900Block05376_05504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05376 screenA268900Boundary05504 screenA268900Rows05376_05504 :=
  screenA268900Block05376_05440.append screenA268900Block05440_05504

def screenA268900Rows05504_05568 : List CellEndpoint := screenA268900Rows05504_05536++screenA268900Rows05536_05568
theorem screenA268900Block05504_05568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05504 screenA268900Boundary05568 screenA268900Rows05504_05568 :=
  screenA268900Block05504_05536.append screenA268900Block05536_05568

def screenA268900Rows05568_05632 : List CellEndpoint := screenA268900Rows05568_05600++screenA268900Rows05600_05632
theorem screenA268900Block05568_05632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05568 screenA268900Boundary05632 screenA268900Rows05568_05632 :=
  screenA268900Block05568_05600.append screenA268900Block05600_05632

def screenA268900Rows05504_05632 : List CellEndpoint := screenA268900Rows05504_05568++screenA268900Rows05568_05632
theorem screenA268900Block05504_05632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05504 screenA268900Boundary05632 screenA268900Rows05504_05632 :=
  screenA268900Block05504_05568.append screenA268900Block05568_05632

def screenA268900Rows05376_05632 : List CellEndpoint := screenA268900Rows05376_05504++screenA268900Rows05504_05632
theorem screenA268900Block05376_05632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05376 screenA268900Boundary05632 screenA268900Rows05376_05632 :=
  screenA268900Block05376_05504.append screenA268900Block05504_05632

end V8.RealModel.ScreenGrid
