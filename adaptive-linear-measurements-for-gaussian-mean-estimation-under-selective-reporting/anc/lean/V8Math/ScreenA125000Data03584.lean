import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows03584_03616 : List CellEndpoint := [
  ⟨3865789,4126154⟩,
  ⟨3865653,4126025⟩,
  ⟨3865517,4125897⟩,
  ⟨3865380,4125768⟩,
  ⟨3865244,4125640⟩,
  ⟨3865108,4125512⟩,
  ⟨3864972,4125384⟩,
  ⟨3864837,4125256⟩,
  ⟨3864701,4125127⟩,
  ⟨3864565,4124999⟩,
  ⟨3864429,4124871⟩,
  ⟨3864293,4124743⟩,
  ⟨3864157,4124615⟩,
  ⟨3864022,4124487⟩,
  ⟨3863886,4124359⟩,
  ⟨3863750,4124231⟩,
  ⟨3863615,4124103⟩,
  ⟨3863479,4123975⟩,
  ⟨3863343,4123847⟩,
  ⟨3863208,4123720⟩,
  ⟨3863072,4123592⟩,
  ⟨3862937,4123464⟩,
  ⟨3862802,4123336⟩,
  ⟨3862666,4123209⟩,
  ⟨3862531,4123081⟩,
  ⟨3862395,4122954⟩,
  ⟨3862260,4122826⟩,
  ⟨3862125,4122698⟩,
  ⟨3861990,4122571⟩,
  ⟨3861854,4122443⟩,
  ⟨3861719,4122316⟩,
  ⟨3861584,4122188⟩
]

theorem screenA125000Block03584_03616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03584 screenA125000Boundary03616 screenA125000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3584 screenA125000Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03616_03648 : List CellEndpoint := [
  ⟨3861449,4122061⟩,
  ⟨3861314,4121934⟩,
  ⟨3861179,4121806⟩,
  ⟨3861044,4121679⟩,
  ⟨3860909,4121552⟩,
  ⟨3860774,4121425⟩,
  ⟨3860639,4121297⟩,
  ⟨3860504,4121170⟩,
  ⟨3860369,4121043⟩,
  ⟨3860235,4120916⟩,
  ⟨3860100,4120789⟩,
  ⟨3859965,4120662⟩,
  ⟨3859830,4120535⟩,
  ⟨3859696,4120408⟩,
  ⟨3859561,4120281⟩,
  ⟨3859426,4120154⟩,
  ⟨3859292,4120027⟩,
  ⟨3859157,4119900⟩,
  ⟨3859023,4119773⟩,
  ⟨3858888,4119647⟩,
  ⟨3858754,4119520⟩,
  ⟨3858619,4119393⟩,
  ⟨3858485,4119266⟩,
  ⟨3858351,4119140⟩,
  ⟨3858216,4119013⟩,
  ⟨3858082,4118886⟩,
  ⟨3857948,4118760⟩,
  ⟨3857814,4118633⟩,
  ⟨3857679,4118507⟩,
  ⟨3857545,4118380⟩,
  ⟨3857411,4118254⟩,
  ⟨3857277,4118127⟩
]

theorem screenA125000Block03616_03648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03616 screenA125000Boundary03648 screenA125000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3616 screenA125000Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03648_03680 : List CellEndpoint := [
  ⟨3857143,4118001⟩,
  ⟨3857009,4117875⟩,
  ⟨3856875,4117748⟩,
  ⟨3856741,4117622⟩,
  ⟨3856607,4117496⟩,
  ⟨3856473,4117370⟩,
  ⟨3856339,4117243⟩,
  ⟨3856206,4117117⟩,
  ⟨3856072,4116991⟩,
  ⟨3855938,4116865⟩,
  ⟨3855804,4116739⟩,
  ⟨3855671,4116613⟩,
  ⟨3855537,4116487⟩,
  ⟨3855403,4116361⟩,
  ⟨3855270,4116235⟩,
  ⟨3855136,4116109⟩,
  ⟨3855003,4115983⟩,
  ⟨3854869,4115857⟩,
  ⟨3854736,4115731⟩,
  ⟨3854602,4115605⟩,
  ⟨3854469,4115480⟩,
  ⟨3854335,4115354⟩,
  ⟨3854202,4115228⟩,
  ⟨3854069,4115103⟩,
  ⟨3853935,4114977⟩,
  ⟨3853802,4114851⟩,
  ⟨3853669,4114726⟩,
  ⟨3853536,4114600⟩,
  ⟨3853403,4114475⟩,
  ⟨3853270,4114349⟩,
  ⟨3853136,4114224⟩,
  ⟨3853003,4114098⟩
]

theorem screenA125000Block03648_03680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03648 screenA125000Boundary03680 screenA125000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3648 screenA125000Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03680_03712 : List CellEndpoint := [
  ⟨3852870,4113973⟩,
  ⟨3852737,4113847⟩,
  ⟨3852604,4113722⟩,
  ⟨3852472,4113597⟩,
  ⟨3852339,4113472⟩,
  ⟨3852206,4113346⟩,
  ⟨3852073,4113221⟩,
  ⟨3851940,4113096⟩,
  ⟨3851807,4112971⟩,
  ⟨3851675,4112846⟩,
  ⟨3851542,4112720⟩,
  ⟨3851409,4112595⟩,
  ⟨3851277,4112470⟩,
  ⟨3851144,4112345⟩,
  ⟨3851011,4112220⟩,
  ⟨3850879,4112095⟩,
  ⟨3850746,4111971⟩,
  ⟨3850614,4111846⟩,
  ⟨3850482,4111721⟩,
  ⟨3850349,4111596⟩,
  ⟨3850217,4111471⟩,
  ⟨3850084,4111346⟩,
  ⟨3849952,4111222⟩,
  ⟨3849820,4111097⟩,
  ⟨3849687,4110972⟩,
  ⟨3849555,4110848⟩,
  ⟨3849423,4110723⟩,
  ⟨3849291,4110598⟩,
  ⟨3849159,4110474⟩,
  ⟨3849027,4110349⟩,
  ⟨3848895,4110225⟩,
  ⟨3848763,4110100⟩
]

theorem screenA125000Block03680_03712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03680 screenA125000Boundary03712 screenA125000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3680 screenA125000Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03712_03744 : List CellEndpoint := [
  ⟨3848631,4109976⟩,
  ⟨3848499,4109852⟩,
  ⟨3848367,4109727⟩,
  ⟨3848235,4109603⟩,
  ⟨3848103,4109479⟩,
  ⟨3847971,4109354⟩,
  ⟨3847839,4109230⟩,
  ⟨3847707,4109106⟩,
  ⟨3847576,4108982⟩,
  ⟨3847444,4108857⟩,
  ⟨3847312,4108733⟩,
  ⟨3847181,4108609⟩,
  ⟨3847049,4108485⟩,
  ⟨3846917,4108361⟩,
  ⟨3846786,4108237⟩,
  ⟨3846654,4108113⟩,
  ⟨3846523,4107989⟩,
  ⟨3846391,4107865⟩,
  ⟨3846260,4107741⟩,
  ⟨3846128,4107618⟩,
  ⟨3845997,4107494⟩,
  ⟨3845866,4107370⟩,
  ⟨3845734,4107246⟩,
  ⟨3845603,4107122⟩,
  ⟨3845472,4106999⟩,
  ⟨3845341,4106875⟩,
  ⟨3845209,4106751⟩,
  ⟨3845078,4106628⟩,
  ⟨3844947,4106504⟩,
  ⟨3844816,4106381⟩,
  ⟨3844685,4106257⟩,
  ⟨3844554,4106133⟩
]

theorem screenA125000Block03712_03744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03712 screenA125000Boundary03744 screenA125000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3712 screenA125000Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03744_03776 : List CellEndpoint := [
  ⟨3844423,4106010⟩,
  ⟨3844292,4105887⟩,
  ⟨3844161,4105763⟩,
  ⟨3844030,4105640⟩,
  ⟨3843899,4105516⟩,
  ⟨3843768,4105393⟩,
  ⟨3843637,4105270⟩,
  ⟨3843507,4105147⟩,
  ⟨3843376,4105023⟩,
  ⟨3843245,4104900⟩,
  ⟨3843115,4104777⟩,
  ⟨3842984,4104654⟩,
  ⟨3842853,4104531⟩,
  ⟨3842723,4104408⟩,
  ⟨3842592,4104284⟩,
  ⟨3842461,4104161⟩,
  ⟨3842331,4104038⟩,
  ⟨3842200,4103915⟩,
  ⟨3842070,4103792⟩,
  ⟨3841940,4103670⟩,
  ⟨3841809,4103547⟩,
  ⟨3841679,4103424⟩,
  ⟨3841549,4103301⟩,
  ⟨3841418,4103178⟩,
  ⟨3841288,4103055⟩,
  ⟨3841158,4102933⟩,
  ⟨3841028,4102810⟩,
  ⟨3840897,4102687⟩,
  ⟨3840767,4102565⟩,
  ⟨3840637,4102442⟩,
  ⟨3840507,4102319⟩,
  ⟨3840377,4102197⟩
]

theorem screenA125000Block03744_03776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03744 screenA125000Boundary03776 screenA125000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3744 screenA125000Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03776_03808 : List CellEndpoint := [
  ⟨3840247,4102074⟩,
  ⟨3840117,4101952⟩,
  ⟨3839987,4101829⟩,
  ⟨3839857,4101707⟩,
  ⟨3839727,4101584⟩,
  ⟨3839597,4101462⟩,
  ⟨3839467,4101340⟩,
  ⟨3839338,4101217⟩,
  ⟨3839208,4101095⟩,
  ⟨3839078,4100973⟩,
  ⟨3838948,4100851⟩,
  ⟨3838819,4100728⟩,
  ⟨3838689,4100606⟩,
  ⟨3838559,4100484⟩,
  ⟨3838430,4100362⟩,
  ⟨3838300,4100240⟩,
  ⟨3838171,4100118⟩,
  ⟨3838041,4099996⟩,
  ⟨3837912,4099874⟩,
  ⟨3837782,4099752⟩,
  ⟨3837653,4099630⟩,
  ⟨3837523,4099508⟩,
  ⟨3837394,4099386⟩,
  ⟨3837265,4099264⟩,
  ⟨3837135,4099142⟩,
  ⟨3837006,4099020⟩,
  ⟨3836877,4098899⟩,
  ⟨3836748,4098777⟩,
  ⟨3836619,4098655⟩,
  ⟨3836489,4098533⟩,
  ⟨3836360,4098412⟩,
  ⟨3836231,4098290⟩
]

theorem screenA125000Block03776_03808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03776 screenA125000Boundary03808 screenA125000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3776 screenA125000Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03808_03840 : List CellEndpoint := [
  ⟨3836102,4098168⟩,
  ⟨3835973,4098047⟩,
  ⟨3835844,4097925⟩,
  ⟨3835715,4097804⟩,
  ⟨3835586,4097682⟩,
  ⟨3835457,4097561⟩,
  ⟨3835328,4097439⟩,
  ⟨3835200,4097318⟩,
  ⟨3835071,4097197⟩,
  ⟨3834942,4097075⟩,
  ⟨3834813,4096954⟩,
  ⟨3834684,4096833⟩,
  ⟨3834556,4096711⟩,
  ⟨3834427,4096590⟩,
  ⟨3834298,4096469⟩,
  ⟨3834170,4096348⟩,
  ⟨3834041,4096227⟩,
  ⟨3833913,4096105⟩,
  ⟨3833784,4095984⟩,
  ⟨3833656,4095863⟩,
  ⟨3833527,4095742⟩,
  ⟨3833399,4095621⟩,
  ⟨3833270,4095500⟩,
  ⟨3833142,4095379⟩,
  ⟨3833014,4095258⟩,
  ⟨3832885,4095137⟩,
  ⟨3832757,4095017⟩,
  ⟨3832629,4094896⟩,
  ⟨3832501,4094775⟩,
  ⟨3832372,4094654⟩,
  ⟨3832244,4094533⟩,
  ⟨3832116,4094413⟩
]

theorem screenA125000Block03808_03840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03808 screenA125000Boundary03840 screenA125000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3808 screenA125000Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03840_03872 : List CellEndpoint := [
  ⟨3831988,4094292⟩,
  ⟨3831860,4094171⟩,
  ⟨3831732,4094051⟩,
  ⟨3831604,4093930⟩,
  ⟨3831476,4093809⟩,
  ⟨3831348,4093689⟩,
  ⟨3831220,4093568⟩,
  ⟨3831092,4093448⟩,
  ⟨3830964,4093327⟩,
  ⟨3830836,4093207⟩,
  ⟨3830709,4093087⟩,
  ⟨3830581,4092966⟩,
  ⟨3830453,4092846⟩,
  ⟨3830325,4092725⟩,
  ⟨3830198,4092605⟩,
  ⟨3830070,4092485⟩,
  ⟨3829942,4092365⟩,
  ⟨3829815,4092244⟩,
  ⟨3829687,4092124⟩,
  ⟨3829560,4092004⟩,
  ⟨3829432,4091884⟩,
  ⟨3829305,4091764⟩,
  ⟨3829177,4091644⟩,
  ⟨3829050,4091524⟩,
  ⟨3828922,4091404⟩,
  ⟨3828795,4091284⟩,
  ⟨3828667,4091164⟩,
  ⟨3828540,4091044⟩,
  ⟨3828413,4090924⟩,
  ⟨3828286,4090804⟩,
  ⟨3828158,4090684⟩,
  ⟨3828031,4090564⟩
]

theorem screenA125000Block03840_03872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03840 screenA125000Boundary03872 screenA125000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3840 screenA125000Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03872_03904 : List CellEndpoint := [
  ⟨3827904,4090444⟩,
  ⟨3827777,4090325⟩,
  ⟨3827650,4090205⟩,
  ⟨3827523,4090085⟩,
  ⟨3827396,4089965⟩,
  ⟨3827269,4089846⟩,
  ⟨3827142,4089726⟩,
  ⟨3827015,4089606⟩,
  ⟨3826888,4089487⟩,
  ⟨3826761,4089367⟩,
  ⟨3826634,4089248⟩,
  ⟨3826507,4089128⟩,
  ⟨3826380,4089009⟩,
  ⟨3826253,4088889⟩,
  ⟨3826127,4088770⟩,
  ⟨3826000,4088651⟩,
  ⟨3825873,4088531⟩,
  ⟨3825747,4088412⟩,
  ⟨3825620,4088293⟩,
  ⟨3825493,4088173⟩,
  ⟨3825367,4088054⟩,
  ⟨3825240,4087935⟩,
  ⟨3825114,4087816⟩,
  ⟨3824987,4087696⟩,
  ⟨3824861,4087577⟩,
  ⟨3824734,4087458⟩,
  ⟨3824608,4087339⟩,
  ⟨3824481,4087220⟩,
  ⟨3824355,4087101⟩,
  ⟨3824229,4086982⟩,
  ⟨3824102,4086863⟩,
  ⟨3823976,4086744⟩
]

theorem screenA125000Block03872_03904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03872 screenA125000Boundary03904 screenA125000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3872 screenA125000Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03904_03936 : List CellEndpoint := [
  ⟨3823850,4086625⟩,
  ⟨3823724,4086506⟩,
  ⟨3823597,4086387⟩,
  ⟨3823471,4086269⟩,
  ⟨3823345,4086150⟩,
  ⟨3823219,4086031⟩,
  ⟨3823093,4085912⟩,
  ⟨3822967,4085793⟩,
  ⟨3822841,4085675⟩,
  ⟨3822715,4085556⟩,
  ⟨3822589,4085437⟩,
  ⟨3822463,4085319⟩,
  ⟨3822337,4085200⟩,
  ⟨3822211,4085082⟩,
  ⟨3822085,4084963⟩,
  ⟨3821959,4084845⟩,
  ⟨3821834,4084726⟩,
  ⟨3821708,4084608⟩,
  ⟨3821582,4084489⟩,
  ⟨3821456,4084371⟩,
  ⟨3821331,4084252⟩,
  ⟨3821205,4084134⟩,
  ⟨3821079,4084016⟩,
  ⟨3820954,4083897⟩,
  ⟨3820828,4083779⟩,
  ⟨3820703,4083661⟩,
  ⟨3820577,4083543⟩,
  ⟨3820452,4083425⟩,
  ⟨3820326,4083306⟩,
  ⟨3820201,4083188⟩,
  ⟨3820075,4083070⟩,
  ⟨3819950,4082952⟩
]

theorem screenA125000Block03904_03936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03904 screenA125000Boundary03936 screenA125000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3904 screenA125000Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03936_03968 : List CellEndpoint := [
  ⟨3819825,4082834⟩,
  ⟨3819699,4082716⟩,
  ⟨3819574,4082598⟩,
  ⟨3819449,4082480⟩,
  ⟨3819324,4082362⟩,
  ⟨3819198,4082244⟩,
  ⟨3819073,4082126⟩,
  ⟨3818948,4082008⟩,
  ⟨3818823,4081890⟩,
  ⟨3818698,4081773⟩,
  ⟨3818573,4081655⟩,
  ⟨3818448,4081537⟩,
  ⟨3818323,4081419⟩,
  ⟨3818198,4081302⟩,
  ⟨3818073,4081184⟩,
  ⟨3817948,4081066⟩,
  ⟨3817823,4080949⟩,
  ⟨3817698,4080831⟩,
  ⟨3817573,4080714⟩,
  ⟨3817449,4080596⟩,
  ⟨3817324,4080478⟩,
  ⟨3817199,4080361⟩,
  ⟨3817074,4080244⟩,
  ⟨3816950,4080126⟩,
  ⟨3816825,4080009⟩,
  ⟨3816700,4079891⟩,
  ⟨3816576,4079774⟩,
  ⟨3816451,4079657⟩,
  ⟨3816327,4079539⟩,
  ⟨3816202,4079422⟩,
  ⟨3816077,4079305⟩,
  ⟨3815953,4079188⟩
]

theorem screenA125000Block03936_03968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03936 screenA125000Boundary03968 screenA125000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3936 screenA125000Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03968_04000 : List CellEndpoint := [
  ⟨3815829,4079070⟩,
  ⟨3815704,4078953⟩,
  ⟨3815580,4078836⟩,
  ⟨3815455,4078719⟩,
  ⟨3815331,4078602⟩,
  ⟨3815207,4078485⟩,
  ⟨3815082,4078368⟩,
  ⟨3814958,4078251⟩,
  ⟨3814834,4078134⟩,
  ⟨3814710,4078017⟩,
  ⟨3814586,4077900⟩,
  ⟨3814461,4077783⟩,
  ⟨3814337,4077666⟩,
  ⟨3814213,4077549⟩,
  ⟨3814089,4077432⟩,
  ⟨3813965,4077315⟩,
  ⟨3813841,4077199⟩,
  ⟨3813717,4077082⟩,
  ⟨3813593,4076965⟩,
  ⟨3813469,4076848⟩,
  ⟨3813345,4076732⟩,
  ⟨3813221,4076615⟩,
  ⟨3813098,4076499⟩,
  ⟨3812974,4076382⟩,
  ⟨3812850,4076265⟩,
  ⟨3812726,4076149⟩,
  ⟨3812602,4076032⟩,
  ⟨3812479,4075916⟩,
  ⟨3812355,4075799⟩,
  ⟨3812231,4075683⟩,
  ⟨3812108,4075567⟩,
  ⟨3811984,4075450⟩
]

theorem screenA125000Block03968_04000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03968 screenA125000Boundary04000 screenA125000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3968 screenA125000Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04000_04032 : List CellEndpoint := [
  ⟨3811861,4075334⟩,
  ⟨3811737,4075217⟩,
  ⟨3811614,4075101⟩,
  ⟨3811490,4074985⟩,
  ⟨3811367,4074869⟩,
  ⟨3811243,4074752⟩,
  ⟨3811120,4074636⟩,
  ⟨3810996,4074520⟩,
  ⟨3810873,4074404⟩,
  ⟨3810750,4074288⟩,
  ⟨3810626,4074172⟩,
  ⟨3810503,4074056⟩,
  ⟨3810380,4073939⟩,
  ⟨3810257,4073823⟩,
  ⟨3810133,4073707⟩,
  ⟨3810010,4073591⟩,
  ⟨3809887,4073476⟩,
  ⟨3809764,4073360⟩,
  ⟨3809641,4073244⟩,
  ⟨3809518,4073128⟩,
  ⟨3809395,4073012⟩,
  ⟨3809272,4072896⟩,
  ⟨3809149,4072780⟩,
  ⟨3809026,4072665⟩,
  ⟨3808903,4072549⟩,
  ⟨3808780,4072433⟩,
  ⟨3808657,4072318⟩,
  ⟨3808534,4072202⟩,
  ⟨3808412,4072086⟩,
  ⟨3808289,4071971⟩,
  ⟨3808166,4071855⟩,
  ⟨3808043,4071739⟩
]

theorem screenA125000Block04000_04032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04000 screenA125000Boundary04032 screenA125000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4000 screenA125000Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04032_04064 : List CellEndpoint := [
  ⟨3807921,4071624⟩,
  ⟨3807798,4071508⟩,
  ⟨3807675,4071393⟩,
  ⟨3807553,4071277⟩,
  ⟨3807430,4071162⟩,
  ⟨3807308,4071047⟩,
  ⟨3807185,4070931⟩,
  ⟨3807062,4070816⟩,
  ⟨3806940,4070701⟩,
  ⟨3806817,4070585⟩,
  ⟨3806695,4070470⟩,
  ⟨3806573,4070355⟩,
  ⟨3806450,4070240⟩,
  ⟨3806328,4070124⟩,
  ⟨3806206,4070009⟩,
  ⟨3806083,4069894⟩,
  ⟨3805961,4069779⟩,
  ⟨3805839,4069664⟩,
  ⟨3805716,4069549⟩,
  ⟨3805594,4069434⟩,
  ⟨3805472,4069319⟩,
  ⟨3805350,4069204⟩,
  ⟨3805228,4069089⟩,
  ⟨3805106,4068974⟩,
  ⟨3804984,4068859⟩,
  ⟨3804862,4068744⟩,
  ⟨3804740,4068629⟩,
  ⟨3804618,4068514⟩,
  ⟨3804496,4068399⟩,
  ⟨3804374,4068285⟩,
  ⟨3804252,4068170⟩,
  ⟨3804130,4068055⟩
]

theorem screenA125000Block04032_04064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04032 screenA125000Boundary04064 screenA125000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4032 screenA125000Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04064_04096 : List CellEndpoint := [
  ⟨3804008,4067940⟩,
  ⟨3803886,4067826⟩,
  ⟨3803765,4067711⟩,
  ⟨3803643,4067596⟩,
  ⟨3803521,4067482⟩,
  ⟨3803399,4067367⟩,
  ⟨3803278,4067253⟩,
  ⟨3803156,4067138⟩,
  ⟨3803034,4067024⟩,
  ⟨3802913,4066909⟩,
  ⟨3802791,4066795⟩,
  ⟨3802669,4066680⟩,
  ⟨3802548,4066566⟩,
  ⟨3802426,4066451⟩,
  ⟨3802305,4066337⟩,
  ⟨3802183,4066223⟩,
  ⟨3802062,4066108⟩,
  ⟨3801941,4065994⟩,
  ⟨3801819,4065880⟩,
  ⟨3801698,4065766⟩,
  ⟨3801577,4065651⟩,
  ⟨3801455,4065537⟩,
  ⟨3801334,4065423⟩,
  ⟨3801213,4065309⟩,
  ⟨3801092,4065195⟩,
  ⟨3800970,4065081⟩,
  ⟨3800849,4064967⟩,
  ⟨3800728,4064853⟩,
  ⟨3800607,4064739⟩,
  ⟨3800486,4064625⟩,
  ⟨3800365,4064511⟩,
  ⟨3800244,4064397⟩
]

theorem screenA125000Block04064_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04064 screenA125000Boundary04096 screenA125000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4064 screenA125000Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03584_03648 : List CellEndpoint := screenA125000Rows03584_03616++screenA125000Rows03616_03648
theorem screenA125000Block03584_03648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03584 screenA125000Boundary03648 screenA125000Rows03584_03648 :=
  screenA125000Block03584_03616.append screenA125000Block03616_03648

def screenA125000Rows03648_03712 : List CellEndpoint := screenA125000Rows03648_03680++screenA125000Rows03680_03712
theorem screenA125000Block03648_03712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03648 screenA125000Boundary03712 screenA125000Rows03648_03712 :=
  screenA125000Block03648_03680.append screenA125000Block03680_03712

def screenA125000Rows03584_03712 : List CellEndpoint := screenA125000Rows03584_03648++screenA125000Rows03648_03712
theorem screenA125000Block03584_03712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03584 screenA125000Boundary03712 screenA125000Rows03584_03712 :=
  screenA125000Block03584_03648.append screenA125000Block03648_03712

def screenA125000Rows03712_03776 : List CellEndpoint := screenA125000Rows03712_03744++screenA125000Rows03744_03776
theorem screenA125000Block03712_03776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03712 screenA125000Boundary03776 screenA125000Rows03712_03776 :=
  screenA125000Block03712_03744.append screenA125000Block03744_03776

def screenA125000Rows03776_03840 : List CellEndpoint := screenA125000Rows03776_03808++screenA125000Rows03808_03840
theorem screenA125000Block03776_03840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03776 screenA125000Boundary03840 screenA125000Rows03776_03840 :=
  screenA125000Block03776_03808.append screenA125000Block03808_03840

def screenA125000Rows03712_03840 : List CellEndpoint := screenA125000Rows03712_03776++screenA125000Rows03776_03840
theorem screenA125000Block03712_03840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03712 screenA125000Boundary03840 screenA125000Rows03712_03840 :=
  screenA125000Block03712_03776.append screenA125000Block03776_03840

def screenA125000Rows03584_03840 : List CellEndpoint := screenA125000Rows03584_03712++screenA125000Rows03712_03840
theorem screenA125000Block03584_03840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03584 screenA125000Boundary03840 screenA125000Rows03584_03840 :=
  screenA125000Block03584_03712.append screenA125000Block03712_03840

def screenA125000Rows03840_03904 : List CellEndpoint := screenA125000Rows03840_03872++screenA125000Rows03872_03904
theorem screenA125000Block03840_03904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03840 screenA125000Boundary03904 screenA125000Rows03840_03904 :=
  screenA125000Block03840_03872.append screenA125000Block03872_03904

def screenA125000Rows03904_03968 : List CellEndpoint := screenA125000Rows03904_03936++screenA125000Rows03936_03968
theorem screenA125000Block03904_03968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03904 screenA125000Boundary03968 screenA125000Rows03904_03968 :=
  screenA125000Block03904_03936.append screenA125000Block03936_03968

def screenA125000Rows03840_03968 : List CellEndpoint := screenA125000Rows03840_03904++screenA125000Rows03904_03968
theorem screenA125000Block03840_03968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03840 screenA125000Boundary03968 screenA125000Rows03840_03968 :=
  screenA125000Block03840_03904.append screenA125000Block03904_03968

def screenA125000Rows03968_04032 : List CellEndpoint := screenA125000Rows03968_04000++screenA125000Rows04000_04032
theorem screenA125000Block03968_04032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03968 screenA125000Boundary04032 screenA125000Rows03968_04032 :=
  screenA125000Block03968_04000.append screenA125000Block04000_04032

def screenA125000Rows04032_04096 : List CellEndpoint := screenA125000Rows04032_04064++screenA125000Rows04064_04096
theorem screenA125000Block04032_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04032 screenA125000Boundary04096 screenA125000Rows04032_04096 :=
  screenA125000Block04032_04064.append screenA125000Block04064_04096

def screenA125000Rows03968_04096 : List CellEndpoint := screenA125000Rows03968_04032++screenA125000Rows04032_04096
theorem screenA125000Block03968_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03968 screenA125000Boundary04096 screenA125000Rows03968_04096 :=
  screenA125000Block03968_04032.append screenA125000Block04032_04096

def screenA125000Rows03840_04096 : List CellEndpoint := screenA125000Rows03840_03968++screenA125000Rows03968_04096
theorem screenA125000Block03840_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03840 screenA125000Boundary04096 screenA125000Rows03840_04096 :=
  screenA125000Block03840_03968.append screenA125000Block03968_04096

def screenA125000Rows03584_04096 : List CellEndpoint := screenA125000Rows03584_03840++screenA125000Rows03840_04096
theorem screenA125000Block03584_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03584 screenA125000Boundary04096 screenA125000Rows03584_04096 :=
  screenA125000Block03584_03840.append screenA125000Block03840_04096

end V8.RealModel.ScreenGrid
