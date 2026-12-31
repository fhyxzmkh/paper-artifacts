import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows03584_03616 : List CellEndpoint := [
  ⟨3849665,4110951⟩,
  ⟨3849529,4110823⟩,
  ⟨3849392,4110694⟩,
  ⟨3849256,4110565⟩,
  ⟨3849119,4110436⟩,
  ⟨3848983,4110308⟩,
  ⟨3848846,4110179⟩,
  ⟨3848710,4110050⟩,
  ⟨3848573,4109922⟩,
  ⟨3848437,4109793⟩,
  ⟨3848301,4109665⟩,
  ⟨3848164,4109536⟩,
  ⟨3848028,4109408⟩,
  ⟨3847892,4109279⟩,
  ⟨3847756,4109151⟩,
  ⟨3847619,4109023⟩,
  ⟨3847483,4108894⟩,
  ⟨3847347,4108766⟩,
  ⟨3847211,4108638⟩,
  ⟨3847075,4108509⟩,
  ⟨3846939,4108381⟩,
  ⟨3846803,4108253⟩,
  ⟨3846667,4108125⟩,
  ⟨3846531,4107997⟩,
  ⟨3846395,4107869⟩,
  ⟨3846259,4107741⟩,
  ⟨3846124,4107613⟩,
  ⟨3845988,4107485⟩,
  ⟨3845852,4107357⟩,
  ⟨3845716,4107229⟩,
  ⟨3845581,4107101⟩,
  ⟨3845445,4106973⟩
]

theorem screenA118500Block03584_03616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03584 screenA118500Boundary03616 screenA118500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3584 screenA118500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03616_03648 : List CellEndpoint := [
  ⟨3845310,4106845⟩,
  ⟨3845174,4106717⟩,
  ⟨3845038,4106590⟩,
  ⟨3844903,4106462⟩,
  ⟨3844767,4106334⟩,
  ⟨3844632,4106207⟩,
  ⟨3844497,4106079⟩,
  ⟨3844361,4105951⟩,
  ⟨3844226,4105824⟩,
  ⟨3844091,4105696⟩,
  ⟨3843955,4105569⟩,
  ⟨3843820,4105441⟩,
  ⟨3843685,4105314⟩,
  ⟨3843550,4105186⟩,
  ⟨3843415,4105059⟩,
  ⟨3843279,4104932⟩,
  ⟨3843144,4104804⟩,
  ⟨3843009,4104677⟩,
  ⟨3842874,4104550⟩,
  ⟨3842739,4104423⟩,
  ⟨3842604,4104295⟩,
  ⟨3842469,4104168⟩,
  ⟨3842335,4104041⟩,
  ⟨3842200,4103914⟩,
  ⟨3842065,4103787⟩,
  ⟨3841930,4103660⟩,
  ⟨3841795,4103533⟩,
  ⟨3841661,4103406⟩,
  ⟨3841526,4103279⟩,
  ⟨3841391,4103152⟩,
  ⟨3841257,4103025⟩,
  ⟨3841122,4102898⟩
]

theorem screenA118500Block03616_03648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03616 screenA118500Boundary03648 screenA118500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3616 screenA118500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03648_03680 : List CellEndpoint := [
  ⟨3840988,4102772⟩,
  ⟨3840853,4102645⟩,
  ⟨3840719,4102518⟩,
  ⟨3840584,4102391⟩,
  ⟨3840450,4102265⟩,
  ⟨3840315,4102138⟩,
  ⟨3840181,4102011⟩,
  ⟨3840047,4101885⟩,
  ⟨3839912,4101758⟩,
  ⟨3839778,4101632⟩,
  ⟨3839644,4101505⟩,
  ⟨3839510,4101379⟩,
  ⟨3839376,4101252⟩,
  ⟨3839241,4101126⟩,
  ⟨3839107,4100999⟩,
  ⟨3838973,4100873⟩,
  ⟨3838839,4100747⟩,
  ⟨3838705,4100620⟩,
  ⟨3838571,4100494⟩,
  ⟨3838437,4100368⟩,
  ⟨3838303,4100242⟩,
  ⟨3838170,4100116⟩,
  ⟨3838036,4099989⟩,
  ⟨3837902,4099863⟩,
  ⟨3837768,4099737⟩,
  ⟨3837634,4099611⟩,
  ⟨3837501,4099485⟩,
  ⟨3837367,4099359⟩,
  ⟨3837233,4099233⟩,
  ⟨3837100,4099107⟩,
  ⟨3836966,4098982⟩,
  ⟨3836833,4098856⟩
]

theorem screenA118500Block03648_03680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03648 screenA118500Boundary03680 screenA118500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3648 screenA118500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03680_03712 : List CellEndpoint := [
  ⟨3836699,4098730⟩,
  ⟨3836566,4098604⟩,
  ⟨3836432,4098478⟩,
  ⟨3836299,4098353⟩,
  ⟨3836165,4098227⟩,
  ⟨3836032,4098101⟩,
  ⟨3835899,4097976⟩,
  ⟨3835765,4097850⟩,
  ⟨3835632,4097724⟩,
  ⟨3835499,4097599⟩,
  ⟨3835366,4097473⟩,
  ⟨3835232,4097348⟩,
  ⟨3835099,4097222⟩,
  ⟨3834966,4097097⟩,
  ⟨3834833,4096971⟩,
  ⟨3834700,4096846⟩,
  ⟨3834567,4096721⟩,
  ⟨3834434,4096595⟩,
  ⟨3834301,4096470⟩,
  ⟨3834168,4096345⟩,
  ⟨3834035,4096220⟩,
  ⟨3833903,4096095⟩,
  ⟨3833770,4095969⟩,
  ⟨3833637,4095844⟩,
  ⟨3833504,4095719⟩,
  ⟨3833372,4095594⟩,
  ⟨3833239,4095469⟩,
  ⟨3833106,4095344⟩,
  ⟨3832974,4095219⟩,
  ⟨3832841,4095094⟩,
  ⟨3832708,4094969⟩,
  ⟨3832576,4094844⟩
]

theorem screenA118500Block03680_03712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03680 screenA118500Boundary03712 screenA118500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3680 screenA118500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03712_03744 : List CellEndpoint := [
  ⟨3832443,4094720⟩,
  ⟨3832311,4094595⟩,
  ⟨3832178,4094470⟩,
  ⟨3832046,4094345⟩,
  ⟨3831914,4094220⟩,
  ⟨3831781,4094096⟩,
  ⟨3831649,4093971⟩,
  ⟨3831517,4093846⟩,
  ⟨3831385,4093722⟩,
  ⟨3831252,4093597⟩,
  ⟨3831120,4093473⟩,
  ⟨3830988,4093348⟩,
  ⟨3830856,4093224⟩,
  ⟨3830724,4093099⟩,
  ⟨3830592,4092975⟩,
  ⟨3830460,4092850⟩,
  ⟨3830328,4092726⟩,
  ⟨3830196,4092602⟩,
  ⟨3830064,4092477⟩,
  ⟨3829932,4092353⟩,
  ⟨3829800,4092229⟩,
  ⟨3829668,4092105⟩,
  ⟨3829536,4091980⟩,
  ⟨3829405,4091856⟩,
  ⟨3829273,4091732⟩,
  ⟨3829141,4091608⟩,
  ⟨3829009,4091484⟩,
  ⟨3828878,4091360⟩,
  ⟨3828746,4091236⟩,
  ⟨3828615,4091112⟩,
  ⟨3828483,4090988⟩,
  ⟨3828352,4090864⟩
]

theorem screenA118500Block03712_03744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03712 screenA118500Boundary03744 screenA118500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3712 screenA118500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03744_03776 : List CellEndpoint := [
  ⟨3828220,4090740⟩,
  ⟨3828089,4090616⟩,
  ⟨3827957,4090492⟩,
  ⟨3827826,4090369⟩,
  ⟨3827694,4090245⟩,
  ⟨3827563,4090121⟩,
  ⟨3827432,4089997⟩,
  ⟨3827300,4089874⟩,
  ⟨3827169,4089750⟩,
  ⟨3827038,4089626⟩,
  ⟨3826907,4089503⟩,
  ⟨3826776,4089379⟩,
  ⟨3826645,4089256⟩,
  ⟨3826513,4089132⟩,
  ⟨3826382,4089009⟩,
  ⟨3826251,4088885⟩,
  ⟨3826120,4088762⟩,
  ⟨3825989,4088638⟩,
  ⟨3825858,4088515⟩,
  ⟨3825727,4088392⟩,
  ⟨3825597,4088268⟩,
  ⟨3825466,4088145⟩,
  ⟨3825335,4088022⟩,
  ⟨3825204,4087899⟩,
  ⟨3825073,4087776⟩,
  ⟨3824943,4087652⟩,
  ⟨3824812,4087529⟩,
  ⟨3824681,4087406⟩,
  ⟨3824551,4087283⟩,
  ⟨3824420,4087160⟩,
  ⟨3824290,4087037⟩,
  ⟨3824159,4086914⟩
]

theorem screenA118500Block03744_03776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03744 screenA118500Boundary03776 screenA118500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3744 screenA118500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03776_03808 : List CellEndpoint := [
  ⟨3824028,4086791⟩,
  ⟨3823898,4086668⟩,
  ⟨3823768,4086545⟩,
  ⟨3823637,4086422⟩,
  ⟨3823507,4086300⟩,
  ⟨3823376,4086177⟩,
  ⟨3823246,4086054⟩,
  ⟨3823116,4085931⟩,
  ⟨3822985,4085809⟩,
  ⟨3822855,4085686⟩,
  ⟨3822725,4085563⟩,
  ⟨3822595,4085441⟩,
  ⟨3822465,4085318⟩,
  ⟨3822335,4085195⟩,
  ⟨3822205,4085073⟩,
  ⟨3822074,4084950⟩,
  ⟨3821944,4084828⟩,
  ⟨3821814,4084705⟩,
  ⟨3821684,4084583⟩,
  ⟨3821555,4084461⟩,
  ⟨3821425,4084338⟩,
  ⟨3821295,4084216⟩,
  ⟨3821165,4084094⟩,
  ⟨3821035,4083971⟩,
  ⟨3820905,4083849⟩,
  ⟨3820776,4083727⟩,
  ⟨3820646,4083605⟩,
  ⟨3820516,4083482⟩,
  ⟨3820386,4083360⟩,
  ⟨3820257,4083238⟩,
  ⟨3820127,4083116⟩,
  ⟨3819998,4082994⟩
]

theorem screenA118500Block03776_03808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03776 screenA118500Boundary03808 screenA118500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3776 screenA118500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03808_03840 : List CellEndpoint := [
  ⟨3819868,4082872⟩,
  ⟨3819739,4082750⟩,
  ⟨3819609,4082628⟩,
  ⟨3819480,4082506⟩,
  ⟨3819350,4082384⟩,
  ⟨3819221,4082262⟩,
  ⟨3819092,4082140⟩,
  ⟨3818962,4082019⟩,
  ⟨3818833,4081897⟩,
  ⟨3818704,4081775⟩,
  ⟨3818574,4081653⟩,
  ⟨3818445,4081532⟩,
  ⟨3818316,4081410⟩,
  ⟨3818187,4081288⟩,
  ⟨3818058,4081167⟩,
  ⟨3817929,4081045⟩,
  ⟨3817800,4080924⟩,
  ⟨3817671,4080802⟩,
  ⟨3817542,4080680⟩,
  ⟨3817413,4080559⟩,
  ⟨3817284,4080438⟩,
  ⟨3817155,4080316⟩,
  ⟨3817026,4080195⟩,
  ⟨3816897,4080073⟩,
  ⟨3816768,4079952⟩,
  ⟨3816639,4079831⟩,
  ⟨3816511,4079709⟩,
  ⟨3816382,4079588⟩,
  ⟨3816253,4079467⟩,
  ⟨3816124,4079346⟩,
  ⟨3815996,4079225⟩,
  ⟨3815867,4079103⟩
]

theorem screenA118500Block03808_03840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03808 screenA118500Boundary03840 screenA118500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3808 screenA118500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03840_03872 : List CellEndpoint := [
  ⟨3815739,4078982⟩,
  ⟨3815610,4078861⟩,
  ⟨3815482,4078740⟩,
  ⟨3815353,4078619⟩,
  ⟨3815225,4078498⟩,
  ⟨3815096,4078377⟩,
  ⟨3814968,4078256⟩,
  ⟨3814839,4078135⟩,
  ⟨3814711,4078014⟩,
  ⟨3814583,4077894⟩,
  ⟨3814454,4077773⟩,
  ⟨3814326,4077652⟩,
  ⟨3814198,4077531⟩,
  ⟨3814070,4077410⟩,
  ⟨3813942,4077290⟩,
  ⟨3813813,4077169⟩,
  ⟨3813685,4077048⟩,
  ⟨3813557,4076928⟩,
  ⟨3813429,4076807⟩,
  ⟨3813301,4076687⟩,
  ⟨3813173,4076566⟩,
  ⟨3813045,4076446⟩,
  ⟨3812917,4076325⟩,
  ⟨3812789,4076205⟩,
  ⟨3812661,4076084⟩,
  ⟨3812534,4075964⟩,
  ⟨3812406,4075843⟩,
  ⟨3812278,4075723⟩,
  ⟨3812150,4075603⟩,
  ⟨3812022,4075482⟩,
  ⟨3811895,4075362⟩,
  ⟨3811767,4075242⟩
]

theorem screenA118500Block03840_03872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03840 screenA118500Boundary03872 screenA118500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3840 screenA118500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03872_03904 : List CellEndpoint := [
  ⟨3811639,4075122⟩,
  ⟨3811512,4075001⟩,
  ⟨3811384,4074881⟩,
  ⟨3811257,4074761⟩,
  ⟨3811129,4074641⟩,
  ⟨3811002,4074521⟩,
  ⟨3810874,4074401⟩,
  ⟨3810747,4074281⟩,
  ⟨3810619,4074161⟩,
  ⟨3810492,4074041⟩,
  ⟨3810364,4073921⟩,
  ⟨3810237,4073801⟩,
  ⟨3810110,4073681⟩,
  ⟨3809983,4073561⟩,
  ⟨3809855,4073442⟩,
  ⟨3809728,4073322⟩,
  ⟨3809601,4073202⟩,
  ⟨3809474,4073082⟩,
  ⟨3809347,4072963⟩,
  ⟨3809220,4072843⟩,
  ⟨3809093,4072723⟩,
  ⟨3808965,4072604⟩,
  ⟨3808838,4072484⟩,
  ⟨3808711,4072364⟩,
  ⟨3808585,4072245⟩,
  ⟨3808458,4072125⟩,
  ⟨3808331,4072006⟩,
  ⟨3808204,4071886⟩,
  ⟨3808077,4071767⟩,
  ⟨3807950,4071648⟩,
  ⟨3807823,4071528⟩,
  ⟨3807697,4071409⟩
]

theorem screenA118500Block03872_03904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03872 screenA118500Boundary03904 screenA118500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3872 screenA118500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03904_03936 : List CellEndpoint := [
  ⟨3807570,4071289⟩,
  ⟨3807443,4071170⟩,
  ⟨3807317,4071051⟩,
  ⟨3807190,4070932⟩,
  ⟨3807063,4070812⟩,
  ⟨3806937,4070693⟩,
  ⟨3806810,4070574⟩,
  ⟨3806684,4070455⟩,
  ⟨3806557,4070336⟩,
  ⟨3806431,4070217⟩,
  ⟨3806304,4070098⟩,
  ⟨3806178,4069979⟩,
  ⟨3806051,4069860⟩,
  ⟨3805925,4069741⟩,
  ⟨3805799,4069622⟩,
  ⟨3805673,4069503⟩,
  ⟨3805546,4069384⟩,
  ⟨3805420,4069265⟩,
  ⟨3805294,4069146⟩,
  ⟨3805168,4069027⟩,
  ⟨3805041,4068909⟩,
  ⟨3804915,4068790⟩,
  ⟨3804789,4068671⟩,
  ⟨3804663,4068552⟩,
  ⟨3804537,4068434⟩,
  ⟨3804411,4068315⟩,
  ⟨3804285,4068196⟩,
  ⟨3804159,4068078⟩,
  ⟨3804033,4067959⟩,
  ⟨3803907,4067841⟩,
  ⟨3803781,4067722⟩,
  ⟨3803656,4067604⟩
]

theorem screenA118500Block03904_03936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03904 screenA118500Boundary03936 screenA118500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3904 screenA118500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03936_03968 : List CellEndpoint := [
  ⟨3803530,4067485⟩,
  ⟨3803404,4067367⟩,
  ⟨3803278,4067248⟩,
  ⟨3803153,4067130⟩,
  ⟨3803027,4067012⟩,
  ⟨3802901,4066893⟩,
  ⟨3802776,4066775⟩,
  ⟨3802650,4066657⟩,
  ⟨3802524,4066539⟩,
  ⟨3802399,4066420⟩,
  ⟨3802273,4066302⟩,
  ⟨3802148,4066184⟩,
  ⟨3802022,4066066⟩,
  ⟨3801897,4065948⟩,
  ⟨3801771,4065830⟩,
  ⟨3801646,4065712⟩,
  ⟨3801521,4065594⟩,
  ⟨3801395,4065476⟩,
  ⟨3801270,4065358⟩,
  ⟨3801145,4065240⟩,
  ⟨3801019,4065122⟩,
  ⟨3800894,4065004⟩,
  ⟨3800769,4064886⟩,
  ⟨3800644,4064768⟩,
  ⟨3800519,4064650⟩,
  ⟨3800394,4064533⟩,
  ⟨3800269,4064415⟩,
  ⟨3800143,4064297⟩,
  ⟨3800018,4064179⟩,
  ⟨3799893,4064062⟩,
  ⟨3799768,4063944⟩,
  ⟨3799644,4063826⟩
]

theorem screenA118500Block03936_03968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03936 screenA118500Boundary03968 screenA118500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3936 screenA118500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03968_04000 : List CellEndpoint := [
  ⟨3799519,4063709⟩,
  ⟨3799394,4063591⟩,
  ⟨3799269,4063474⟩,
  ⟨3799144,4063356⟩,
  ⟨3799019,4063239⟩,
  ⟨3798894,4063121⟩,
  ⟨3798770,4063004⟩,
  ⟨3798645,4062886⟩,
  ⟨3798520,4062769⟩,
  ⟨3798396,4062652⟩,
  ⟨3798271,4062534⟩,
  ⟨3798146,4062417⟩,
  ⟨3798022,4062300⟩,
  ⟨3797897,4062182⟩,
  ⟨3797773,4062065⟩,
  ⟨3797648,4061948⟩,
  ⟨3797524,4061831⟩,
  ⟨3797399,4061714⟩,
  ⟨3797275,4061596⟩,
  ⟨3797150,4061479⟩,
  ⟨3797026,4061362⟩,
  ⟨3796902,4061245⟩,
  ⟨3796777,4061128⟩,
  ⟨3796653,4061011⟩,
  ⟨3796529,4060894⟩,
  ⟨3796405,4060777⟩,
  ⟨3796280,4060660⟩,
  ⟨3796156,4060543⟩,
  ⟨3796032,4060427⟩,
  ⟨3795908,4060310⟩,
  ⟨3795784,4060193⟩,
  ⟨3795660,4060076⟩
]

theorem screenA118500Block03968_04000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03968 screenA118500Boundary04000 screenA118500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3968 screenA118500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04000_04032 : List CellEndpoint := [
  ⟨3795536,4059959⟩,
  ⟨3795412,4059843⟩,
  ⟨3795288,4059726⟩,
  ⟨3795164,4059609⟩,
  ⟨3795040,4059493⟩,
  ⟨3794916,4059376⟩,
  ⟨3794792,4059259⟩,
  ⟨3794668,4059143⟩,
  ⟨3794544,4059026⟩,
  ⟨3794421,4058910⟩,
  ⟨3794297,4058793⟩,
  ⟨3794173,4058677⟩,
  ⟨3794049,4058560⟩,
  ⟨3793926,4058444⟩,
  ⟨3793802,4058328⟩,
  ⟨3793679,4058211⟩,
  ⟨3793555,4058095⟩,
  ⟨3793431,4057979⟩,
  ⟨3793308,4057862⟩,
  ⟨3793184,4057746⟩,
  ⟨3793061,4057630⟩,
  ⟨3792937,4057514⟩,
  ⟨3792814,4057397⟩,
  ⟨3792690,4057281⟩,
  ⟨3792567,4057165⟩,
  ⟨3792444,4057049⟩,
  ⟨3792320,4056933⟩,
  ⟨3792197,4056817⟩,
  ⟨3792074,4056701⟩,
  ⟨3791951,4056585⟩,
  ⟨3791827,4056469⟩,
  ⟨3791704,4056353⟩
]

theorem screenA118500Block04000_04032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04000 screenA118500Boundary04032 screenA118500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4000 screenA118500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04032_04064 : List CellEndpoint := [
  ⟨3791581,4056237⟩,
  ⟨3791458,4056121⟩,
  ⟨3791335,4056005⟩,
  ⟨3791212,4055889⟩,
  ⟨3791089,4055773⟩,
  ⟨3790966,4055658⟩,
  ⟨3790843,4055542⟩,
  ⟨3790720,4055426⟩,
  ⟨3790597,4055310⟩,
  ⟨3790474,4055195⟩,
  ⟨3790351,4055079⟩,
  ⟨3790228,4054963⟩,
  ⟨3790105,4054848⟩,
  ⟨3789982,4054732⟩,
  ⟨3789859,4054617⟩,
  ⟨3789737,4054501⟩,
  ⟨3789614,4054386⟩,
  ⟨3789491,4054270⟩,
  ⟨3789369,4054155⟩,
  ⟨3789246,4054039⟩,
  ⟨3789123,4053924⟩,
  ⟨3789001,4053808⟩,
  ⟨3788878,4053693⟩,
  ⟨3788756,4053578⟩,
  ⟨3788633,4053462⟩,
  ⟨3788511,4053347⟩,
  ⟨3788388,4053232⟩,
  ⟨3788266,4053116⟩,
  ⟨3788143,4053001⟩,
  ⟨3788021,4052886⟩,
  ⟨3787898,4052771⟩,
  ⟨3787776,4052656⟩
]

theorem screenA118500Block04032_04064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04032 screenA118500Boundary04064 screenA118500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4032 screenA118500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04064_04096 : List CellEndpoint := [
  ⟨3787654,4052541⟩,
  ⟨3787532,4052426⟩,
  ⟨3787409,4052311⟩,
  ⟨3787287,4052196⟩,
  ⟨3787165,4052081⟩,
  ⟨3787043,4051966⟩,
  ⟨3786920,4051851⟩,
  ⟨3786798,4051736⟩,
  ⟨3786676,4051621⟩,
  ⟨3786554,4051506⟩,
  ⟨3786432,4051391⟩,
  ⟨3786310,4051276⟩,
  ⟨3786188,4051161⟩,
  ⟨3786066,4051047⟩,
  ⟨3785944,4050932⟩,
  ⟨3785822,4050817⟩,
  ⟨3785700,4050702⟩,
  ⟨3785579,4050588⟩,
  ⟨3785457,4050473⟩,
  ⟨3785335,4050358⟩,
  ⟨3785213,4050244⟩,
  ⟨3785091,4050129⟩,
  ⟨3784970,4050015⟩,
  ⟨3784848,4049900⟩,
  ⟨3784726,4049786⟩,
  ⟨3784605,4049671⟩,
  ⟨3784483,4049557⟩,
  ⟨3784361,4049442⟩,
  ⟨3784240,4049328⟩,
  ⟨3784118,4049213⟩,
  ⟨3783997,4049099⟩,
  ⟨3783875,4048985⟩
]

theorem screenA118500Block04064_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04064 screenA118500Boundary04096 screenA118500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4064 screenA118500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03584_03648 : List CellEndpoint := screenA118500Rows03584_03616++screenA118500Rows03616_03648
theorem screenA118500Block03584_03648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03584 screenA118500Boundary03648 screenA118500Rows03584_03648 :=
  screenA118500Block03584_03616.append screenA118500Block03616_03648

def screenA118500Rows03648_03712 : List CellEndpoint := screenA118500Rows03648_03680++screenA118500Rows03680_03712
theorem screenA118500Block03648_03712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03648 screenA118500Boundary03712 screenA118500Rows03648_03712 :=
  screenA118500Block03648_03680.append screenA118500Block03680_03712

def screenA118500Rows03584_03712 : List CellEndpoint := screenA118500Rows03584_03648++screenA118500Rows03648_03712
theorem screenA118500Block03584_03712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03584 screenA118500Boundary03712 screenA118500Rows03584_03712 :=
  screenA118500Block03584_03648.append screenA118500Block03648_03712

def screenA118500Rows03712_03776 : List CellEndpoint := screenA118500Rows03712_03744++screenA118500Rows03744_03776
theorem screenA118500Block03712_03776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03712 screenA118500Boundary03776 screenA118500Rows03712_03776 :=
  screenA118500Block03712_03744.append screenA118500Block03744_03776

def screenA118500Rows03776_03840 : List CellEndpoint := screenA118500Rows03776_03808++screenA118500Rows03808_03840
theorem screenA118500Block03776_03840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03776 screenA118500Boundary03840 screenA118500Rows03776_03840 :=
  screenA118500Block03776_03808.append screenA118500Block03808_03840

def screenA118500Rows03712_03840 : List CellEndpoint := screenA118500Rows03712_03776++screenA118500Rows03776_03840
theorem screenA118500Block03712_03840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03712 screenA118500Boundary03840 screenA118500Rows03712_03840 :=
  screenA118500Block03712_03776.append screenA118500Block03776_03840

def screenA118500Rows03584_03840 : List CellEndpoint := screenA118500Rows03584_03712++screenA118500Rows03712_03840
theorem screenA118500Block03584_03840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03584 screenA118500Boundary03840 screenA118500Rows03584_03840 :=
  screenA118500Block03584_03712.append screenA118500Block03712_03840

def screenA118500Rows03840_03904 : List CellEndpoint := screenA118500Rows03840_03872++screenA118500Rows03872_03904
theorem screenA118500Block03840_03904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03840 screenA118500Boundary03904 screenA118500Rows03840_03904 :=
  screenA118500Block03840_03872.append screenA118500Block03872_03904

def screenA118500Rows03904_03968 : List CellEndpoint := screenA118500Rows03904_03936++screenA118500Rows03936_03968
theorem screenA118500Block03904_03968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03904 screenA118500Boundary03968 screenA118500Rows03904_03968 :=
  screenA118500Block03904_03936.append screenA118500Block03936_03968

def screenA118500Rows03840_03968 : List CellEndpoint := screenA118500Rows03840_03904++screenA118500Rows03904_03968
theorem screenA118500Block03840_03968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03840 screenA118500Boundary03968 screenA118500Rows03840_03968 :=
  screenA118500Block03840_03904.append screenA118500Block03904_03968

def screenA118500Rows03968_04032 : List CellEndpoint := screenA118500Rows03968_04000++screenA118500Rows04000_04032
theorem screenA118500Block03968_04032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03968 screenA118500Boundary04032 screenA118500Rows03968_04032 :=
  screenA118500Block03968_04000.append screenA118500Block04000_04032

def screenA118500Rows04032_04096 : List CellEndpoint := screenA118500Rows04032_04064++screenA118500Rows04064_04096
theorem screenA118500Block04032_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04032 screenA118500Boundary04096 screenA118500Rows04032_04096 :=
  screenA118500Block04032_04064.append screenA118500Block04064_04096

def screenA118500Rows03968_04096 : List CellEndpoint := screenA118500Rows03968_04032++screenA118500Rows04032_04096
theorem screenA118500Block03968_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03968 screenA118500Boundary04096 screenA118500Rows03968_04096 :=
  screenA118500Block03968_04032.append screenA118500Block04032_04096

def screenA118500Rows03840_04096 : List CellEndpoint := screenA118500Rows03840_03968++screenA118500Rows03968_04096
theorem screenA118500Block03840_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03840 screenA118500Boundary04096 screenA118500Rows03840_04096 :=
  screenA118500Block03840_03968.append screenA118500Block03968_04096

def screenA118500Rows03584_04096 : List CellEndpoint := screenA118500Rows03584_03840++screenA118500Rows03840_04096
theorem screenA118500Block03584_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03584 screenA118500Boundary04096 screenA118500Rows03584_04096 :=
  screenA118500Block03584_03840.append screenA118500Block03840_04096

end V8.RealModel.ScreenGrid
