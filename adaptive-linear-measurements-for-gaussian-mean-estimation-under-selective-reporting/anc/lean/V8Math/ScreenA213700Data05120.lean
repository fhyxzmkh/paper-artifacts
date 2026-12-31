import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows05120_05152 : List CellEndpoint := [
  ⟨3828875,4091345⟩,
  ⟨3828779,4091254⟩,
  ⟨3828683,4091164⟩,
  ⟨3828587,4091073⟩,
  ⟨3828491,4090983⟩,
  ⟨3828395,4090892⟩,
  ⟨3828299,4090802⟩,
  ⟨3828203,4090711⟩,
  ⟨3828106,4090621⟩,
  ⟨3828010,4090531⟩,
  ⟨3827914,4090440⟩,
  ⟨3827818,4090350⟩,
  ⟨3827722,4090259⟩,
  ⟨3827626,4090169⟩,
  ⟨3827531,4090079⟩,
  ⟨3827435,4089988⟩,
  ⟨3827339,4089898⟩,
  ⟨3827243,4089808⟩,
  ⟨3827147,4089717⟩,
  ⟨3827051,4089627⟩,
  ⟨3826955,4089537⟩,
  ⟨3826859,4089446⟩,
  ⟨3826764,4089356⟩,
  ⟨3826668,4089266⟩,
  ⟨3826572,4089176⟩,
  ⟨3826476,4089086⟩,
  ⟨3826380,4088995⟩,
  ⟨3826285,4088905⟩,
  ⟨3826189,4088815⟩,
  ⟨3826093,4088725⟩,
  ⟨3825998,4088635⟩,
  ⟨3825902,4088545⟩
]

theorem screenA213700Block05120_05152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary05152 screenA213700Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5120 screenA213700Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05152_05184 : List CellEndpoint := [
  ⟨3825806,4088455⟩,
  ⟨3825711,4088365⟩,
  ⟨3825615,4088275⟩,
  ⟨3825519,4088185⟩,
  ⟨3825424,4088095⟩,
  ⟨3825328,4088005⟩,
  ⟨3825233,4087915⟩,
  ⟨3825137,4087825⟩,
  ⟨3825042,4087735⟩,
  ⟨3824946,4087645⟩,
  ⟨3824851,4087555⟩,
  ⟨3824755,4087465⟩,
  ⟨3824660,4087375⟩,
  ⟨3824564,4087285⟩,
  ⟨3824469,4087195⟩,
  ⟨3824373,4087106⟩,
  ⟨3824278,4087016⟩,
  ⟨3824183,4086926⟩,
  ⟨3824087,4086836⟩,
  ⟨3823992,4086746⟩,
  ⟨3823897,4086657⟩,
  ⟨3823801,4086567⟩,
  ⟨3823706,4086477⟩,
  ⟨3823611,4086387⟩,
  ⟨3823515,4086298⟩,
  ⟨3823420,4086208⟩,
  ⟨3823325,4086118⟩,
  ⟨3823230,4086029⟩,
  ⟨3823135,4085939⟩,
  ⟨3823039,4085849⟩,
  ⟨3822944,4085760⟩,
  ⟨3822849,4085670⟩
]

theorem screenA213700Block05152_05184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05152 screenA213700Boundary05184 screenA213700Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5152 screenA213700Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05184_05216 : List CellEndpoint := [
  ⟨3822754,4085581⟩,
  ⟨3822659,4085491⟩,
  ⟨3822564,4085401⟩,
  ⟨3822469,4085312⟩,
  ⟨3822374,4085222⟩,
  ⟨3822279,4085133⟩,
  ⟨3822183,4085043⟩,
  ⟨3822088,4084954⟩,
  ⟨3821993,4084864⟩,
  ⟨3821898,4084775⟩,
  ⟨3821804,4084686⟩,
  ⟨3821709,4084596⟩,
  ⟨3821614,4084507⟩,
  ⟨3821519,4084417⟩,
  ⟨3821424,4084328⟩,
  ⟨3821329,4084239⟩,
  ⟨3821234,4084149⟩,
  ⟨3821139,4084060⟩,
  ⟨3821044,4083971⟩,
  ⟨3820950,4083882⟩,
  ⟨3820855,4083792⟩,
  ⟨3820760,4083703⟩,
  ⟨3820665,4083614⟩,
  ⟨3820570,4083525⟩,
  ⟨3820476,4083435⟩,
  ⟨3820381,4083346⟩,
  ⟨3820286,4083257⟩,
  ⟨3820191,4083168⟩,
  ⟨3820097,4083079⟩,
  ⟨3820002,4082990⟩,
  ⟨3819907,4082900⟩,
  ⟨3819813,4082811⟩
]

theorem screenA213700Block05184_05216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05184 screenA213700Boundary05216 screenA213700Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5184 screenA213700Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05216_05248 : List CellEndpoint := [
  ⟨3819718,4082722⟩,
  ⟨3819624,4082633⟩,
  ⟨3819529,4082544⟩,
  ⟨3819434,4082455⟩,
  ⟨3819340,4082366⟩,
  ⟨3819245,4082277⟩,
  ⟨3819151,4082188⟩,
  ⟨3819056,4082099⟩,
  ⟨3818962,4082010⟩,
  ⟨3818867,4081921⟩,
  ⟨3818773,4081832⟩,
  ⟨3818678,4081743⟩,
  ⟨3818584,4081654⟩,
  ⟨3818490,4081566⟩,
  ⟨3818395,4081477⟩,
  ⟨3818301,4081388⟩,
  ⟨3818206,4081299⟩,
  ⟨3818112,4081210⟩,
  ⟨3818018,4081121⟩,
  ⟨3817923,4081033⟩,
  ⟨3817829,4080944⟩,
  ⟨3817735,4080855⟩,
  ⟨3817641,4080766⟩,
  ⟨3817546,4080677⟩,
  ⟨3817452,4080589⟩,
  ⟨3817358,4080500⟩,
  ⟨3817264,4080411⟩,
  ⟨3817169,4080323⟩,
  ⟨3817075,4080234⟩,
  ⟨3816981,4080145⟩,
  ⟨3816887,4080057⟩,
  ⟨3816793,4079968⟩
]

theorem screenA213700Block05216_05248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05216 screenA213700Boundary05248 screenA213700Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5216 screenA213700Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05248_05280 : List CellEndpoint := [
  ⟨3816699,4079880⟩,
  ⟨3816605,4079791⟩,
  ⟨3816511,4079702⟩,
  ⟨3816417,4079614⟩,
  ⟨3816322,4079525⟩,
  ⟨3816228,4079437⟩,
  ⟨3816134,4079348⟩,
  ⟨3816040,4079260⟩,
  ⟨3815946,4079171⟩,
  ⟨3815852,4079083⟩,
  ⟨3815759,4078994⟩,
  ⟨3815665,4078906⟩,
  ⟨3815571,4078818⟩,
  ⟨3815477,4078729⟩,
  ⟨3815383,4078641⟩,
  ⟨3815289,4078552⟩,
  ⟨3815195,4078464⟩,
  ⟨3815101,4078376⟩,
  ⟨3815007,4078287⟩,
  ⟨3814914,4078199⟩,
  ⟨3814820,4078111⟩,
  ⟨3814726,4078022⟩,
  ⟨3814632,4077934⟩,
  ⟨3814539,4077846⟩,
  ⟨3814445,4077758⟩,
  ⟨3814351,4077670⟩,
  ⟨3814257,4077581⟩,
  ⟨3814164,4077493⟩,
  ⟨3814070,4077405⟩,
  ⟨3813976,4077317⟩,
  ⟨3813883,4077229⟩,
  ⟨3813789,4077141⟩
]

theorem screenA213700Block05248_05280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05248 screenA213700Boundary05280 screenA213700Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5248 screenA213700Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05280_05312 : List CellEndpoint := [
  ⟨3813696,4077052⟩,
  ⟨3813602,4076964⟩,
  ⟨3813508,4076876⟩,
  ⟨3813415,4076788⟩,
  ⟨3813321,4076700⟩,
  ⟨3813228,4076612⟩,
  ⟨3813134,4076524⟩,
  ⟨3813041,4076436⟩,
  ⟨3812947,4076348⟩,
  ⟨3812854,4076260⟩,
  ⟨3812760,4076172⟩,
  ⟨3812667,4076084⟩,
  ⟨3812573,4075996⟩,
  ⟨3812480,4075908⟩,
  ⟨3812387,4075820⟩,
  ⟨3812293,4075732⟩,
  ⟨3812200,4075645⟩,
  ⟨3812107,4075557⟩,
  ⟨3812013,4075469⟩,
  ⟨3811920,4075381⟩,
  ⟨3811827,4075293⟩,
  ⟨3811733,4075205⟩,
  ⟨3811640,4075118⟩,
  ⟨3811547,4075030⟩,
  ⟨3811454,4074942⟩,
  ⟨3811360,4074854⟩,
  ⟨3811267,4074767⟩,
  ⟨3811174,4074679⟩,
  ⟨3811081,4074591⟩,
  ⟨3810988,4074504⟩,
  ⟨3810894,4074416⟩,
  ⟨3810801,4074328⟩
]

theorem screenA213700Block05280_05312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05280 screenA213700Boundary05312 screenA213700Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5280 screenA213700Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05312_05344 : List CellEndpoint := [
  ⟨3810708,4074241⟩,
  ⟨3810615,4074153⟩,
  ⟨3810522,4074065⟩,
  ⟨3810429,4073978⟩,
  ⟨3810336,4073890⟩,
  ⟨3810243,4073803⟩,
  ⟨3810150,4073715⟩,
  ⟨3810057,4073628⟩,
  ⟨3809964,4073540⟩,
  ⟨3809871,4073452⟩,
  ⟨3809778,4073365⟩,
  ⟨3809685,4073278⟩,
  ⟨3809592,4073190⟩,
  ⟨3809499,4073103⟩,
  ⟨3809406,4073015⟩,
  ⟨3809313,4072928⟩,
  ⟨3809221,4072840⟩,
  ⟨3809128,4072753⟩,
  ⟨3809035,4072666⟩,
  ⟨3808942,4072578⟩,
  ⟨3808849,4072491⟩,
  ⟨3808756,4072404⟩,
  ⟨3808664,4072316⟩,
  ⟨3808571,4072229⟩,
  ⟨3808478,4072142⟩,
  ⟨3808385,4072054⟩,
  ⟨3808293,4071967⟩,
  ⟨3808200,4071880⟩,
  ⟨3808107,4071793⟩,
  ⟨3808015,4071705⟩,
  ⟨3807922,4071618⟩,
  ⟨3807829,4071531⟩
]

theorem screenA213700Block05312_05344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05312 screenA213700Boundary05344 screenA213700Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5312 screenA213700Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05344_05376 : List CellEndpoint := [
  ⟨3807737,4071444⟩,
  ⟨3807644,4071357⟩,
  ⟨3807552,4071270⟩,
  ⟨3807459,4071182⟩,
  ⟨3807366,4071095⟩,
  ⟨3807274,4071008⟩,
  ⟨3807181,4070921⟩,
  ⟨3807089,4070834⟩,
  ⟨3806996,4070747⟩,
  ⟨3806904,4070660⟩,
  ⟨3806811,4070573⟩,
  ⟨3806719,4070486⟩,
  ⟨3806626,4070399⟩,
  ⟨3806534,4070312⟩,
  ⟨3806442,4070225⟩,
  ⟨3806349,4070138⟩,
  ⟨3806257,4070051⟩,
  ⟨3806164,4069964⟩,
  ⟨3806072,4069877⟩,
  ⟨3805980,4069790⟩,
  ⟨3805887,4069704⟩,
  ⟨3805795,4069617⟩,
  ⟨3805703,4069530⟩,
  ⟨3805611,4069443⟩,
  ⟨3805518,4069356⟩,
  ⟨3805426,4069269⟩,
  ⟨3805334,4069183⟩,
  ⟨3805242,4069096⟩,
  ⟨3805149,4069009⟩,
  ⟨3805057,4068922⟩,
  ⟨3804965,4068836⟩,
  ⟨3804873,4068749⟩
]

theorem screenA213700Block05344_05376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05344 screenA213700Boundary05376 screenA213700Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5344 screenA213700Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05376_05408 : List CellEndpoint := [
  ⟨3804781,4068662⟩,
  ⟨3804689,4068575⟩,
  ⟨3804597,4068489⟩,
  ⟨3804505,4068402⟩,
  ⟨3804412,4068315⟩,
  ⟨3804320,4068229⟩,
  ⟨3804228,4068142⟩,
  ⟨3804136,4068056⟩,
  ⟨3804044,4067969⟩,
  ⟨3803952,4067882⟩,
  ⟨3803860,4067796⟩,
  ⟨3803768,4067709⟩,
  ⟨3803676,4067623⟩,
  ⟨3803584,4067536⟩,
  ⟨3803493,4067450⟩,
  ⟨3803401,4067363⟩,
  ⟨3803309,4067277⟩,
  ⟨3803217,4067190⟩,
  ⟨3803125,4067104⟩,
  ⟨3803033,4067018⟩,
  ⟨3802941,4066931⟩,
  ⟨3802849,4066845⟩,
  ⟨3802758,4066758⟩,
  ⟨3802666,4066672⟩,
  ⟨3802574,4066586⟩,
  ⟨3802482,4066499⟩,
  ⟨3802391,4066413⟩,
  ⟨3802299,4066327⟩,
  ⟨3802207,4066240⟩,
  ⟨3802115,4066154⟩,
  ⟨3802024,4066068⟩,
  ⟨3801932,4065981⟩
]

theorem screenA213700Block05376_05408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05376 screenA213700Boundary05408 screenA213700Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5376 screenA213700Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05408_05440 : List CellEndpoint := [
  ⟨3801840,4065895⟩,
  ⟨3801749,4065809⟩,
  ⟨3801657,4065723⟩,
  ⟨3801566,4065637⟩,
  ⟨3801474,4065550⟩,
  ⟨3801382,4065464⟩,
  ⟨3801291,4065378⟩,
  ⟨3801199,4065292⟩,
  ⟨3801108,4065206⟩,
  ⟨3801016,4065120⟩,
  ⟨3800925,4065034⟩,
  ⟨3800833,4064948⟩,
  ⟨3800742,4064861⟩,
  ⟨3800650,4064775⟩,
  ⟨3800559,4064689⟩,
  ⟨3800467,4064603⟩,
  ⟨3800376,4064517⟩,
  ⟨3800284,4064431⟩,
  ⟨3800193,4064345⟩,
  ⟨3800102,4064259⟩,
  ⟨3800010,4064173⟩,
  ⟨3799919,4064087⟩,
  ⟨3799828,4064001⟩,
  ⟨3799736,4063916⟩,
  ⟨3799645,4063830⟩,
  ⟨3799554,4063744⟩,
  ⟨3799462,4063658⟩,
  ⟨3799371,4063572⟩,
  ⟨3799280,4063486⟩,
  ⟨3799189,4063400⟩,
  ⟨3799098,4063315⟩,
  ⟨3799006,4063229⟩
]

theorem screenA213700Block05408_05440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05408 screenA213700Boundary05440 screenA213700Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5408 screenA213700Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05440_05472 : List CellEndpoint := [
  ⟨3798915,4063143⟩,
  ⟨3798824,4063057⟩,
  ⟨3798733,4062971⟩,
  ⟨3798642,4062886⟩,
  ⟨3798551,4062800⟩,
  ⟨3798459,4062714⟩,
  ⟨3798368,4062629⟩,
  ⟨3798277,4062543⟩,
  ⟨3798186,4062457⟩,
  ⟨3798095,4062371⟩,
  ⟨3798004,4062286⟩,
  ⟨3797913,4062200⟩,
  ⟨3797822,4062115⟩,
  ⟨3797731,4062029⟩,
  ⟨3797640,4061943⟩,
  ⟨3797549,4061858⟩,
  ⟨3797458,4061772⟩,
  ⟨3797367,4061687⟩,
  ⟨3797276,4061601⟩,
  ⟨3797185,4061516⟩,
  ⟨3797095,4061430⟩,
  ⟨3797004,4061345⟩,
  ⟨3796913,4061259⟩,
  ⟨3796822,4061174⟩,
  ⟨3796731,4061088⟩,
  ⟨3796640,4061003⟩,
  ⟨3796549,4060917⟩,
  ⟨3796459,4060832⟩,
  ⟨3796368,4060747⟩,
  ⟨3796277,4060661⟩,
  ⟨3796186,4060576⟩,
  ⟨3796096,4060490⟩
]

theorem screenA213700Block05440_05472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05440 screenA213700Boundary05472 screenA213700Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5440 screenA213700Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05472_05504 : List CellEndpoint := [
  ⟨3796005,4060405⟩,
  ⟨3795914,4060320⟩,
  ⟨3795824,4060235⟩,
  ⟨3795733,4060149⟩,
  ⟨3795642,4060064⟩,
  ⟨3795552,4059979⟩,
  ⟨3795461,4059893⟩,
  ⟨3795370,4059808⟩,
  ⟨3795280,4059723⟩,
  ⟨3795189,4059638⟩,
  ⟨3795099,4059553⟩,
  ⟨3795008,4059467⟩,
  ⟨3794918,4059382⟩,
  ⟨3794827,4059297⟩,
  ⟨3794736,4059212⟩,
  ⟨3794646,4059127⟩,
  ⟨3794555,4059042⟩,
  ⟨3794465,4058957⟩,
  ⟨3794375,4058871⟩,
  ⟨3794284,4058786⟩,
  ⟨3794194,4058701⟩,
  ⟨3794103,4058616⟩,
  ⟨3794013,4058531⟩,
  ⟨3793923,4058446⟩,
  ⟨3793832,4058361⟩,
  ⟨3793742,4058276⟩,
  ⟨3793651,4058191⟩,
  ⟨3793561,4058106⟩,
  ⟨3793471,4058021⟩,
  ⟨3793381,4057936⟩,
  ⟨3793290,4057851⟩,
  ⟨3793200,4057767⟩
]

theorem screenA213700Block05472_05504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05472 screenA213700Boundary05504 screenA213700Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5472 screenA213700Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05504_05536 : List CellEndpoint := [
  ⟨3793110,4057682⟩,
  ⟨3793020,4057597⟩,
  ⟨3792929,4057512⟩,
  ⟨3792839,4057427⟩,
  ⟨3792749,4057342⟩,
  ⟨3792659,4057257⟩,
  ⟨3792569,4057173⟩,
  ⟨3792478,4057088⟩,
  ⟨3792388,4057003⟩,
  ⟨3792298,4056918⟩,
  ⟨3792208,4056833⟩,
  ⟨3792118,4056749⟩,
  ⟨3792028,4056664⟩,
  ⟨3791938,4056579⟩,
  ⟨3791848,4056495⟩,
  ⟨3791758,4056410⟩,
  ⟨3791668,4056325⟩,
  ⟨3791578,4056241⟩,
  ⟨3791488,4056156⟩,
  ⟨3791398,4056071⟩,
  ⟨3791308,4055987⟩,
  ⟨3791218,4055902⟩,
  ⟨3791128,4055817⟩,
  ⟨3791038,4055733⟩,
  ⟨3790948,4055648⟩,
  ⟨3790858,4055564⟩,
  ⟨3790768,4055479⟩,
  ⟨3790678,4055395⟩,
  ⟨3790588,4055310⟩,
  ⟨3790499,4055226⟩,
  ⟨3790409,4055141⟩,
  ⟨3790319,4055057⟩
]

theorem screenA213700Block05504_05536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05504 screenA213700Boundary05536 screenA213700Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5504 screenA213700Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05536_05568 : List CellEndpoint := [
  ⟨3790229,4054972⟩,
  ⟨3790139,4054888⟩,
  ⟨3790050,4054803⟩,
  ⟨3789960,4054719⟩,
  ⟨3789870,4054635⟩,
  ⟨3789780,4054550⟩,
  ⟨3789691,4054466⟩,
  ⟨3789601,4054381⟩,
  ⟨3789511,4054297⟩,
  ⟨3789422,4054213⟩,
  ⟨3789332,4054128⟩,
  ⟨3789242,4054044⟩,
  ⟨3789153,4053960⟩,
  ⟨3789063,4053876⟩,
  ⟨3788974,4053791⟩,
  ⟨3788884,4053707⟩,
  ⟨3788794,4053623⟩,
  ⟨3788705,4053539⟩,
  ⟨3788615,4053454⟩,
  ⟨3788526,4053370⟩,
  ⟨3788436,4053286⟩,
  ⟨3788347,4053202⟩,
  ⟨3788257,4053118⟩,
  ⟨3788168,4053034⟩,
  ⟨3788078,4052949⟩,
  ⟨3787989,4052865⟩,
  ⟨3787899,4052781⟩,
  ⟨3787810,4052697⟩,
  ⟨3787721,4052613⟩,
  ⟨3787631,4052529⟩,
  ⟨3787542,4052445⟩,
  ⟨3787453,4052361⟩
]

theorem screenA213700Block05536_05568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05536 screenA213700Boundary05568 screenA213700Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5536 screenA213700Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05568_05600 : List CellEndpoint := [
  ⟨3787363,4052277⟩,
  ⟨3787274,4052193⟩,
  ⟨3787185,4052109⟩,
  ⟨3787095,4052025⟩,
  ⟨3787006,4051941⟩,
  ⟨3786917,4051857⟩,
  ⟨3786827,4051773⟩,
  ⟨3786738,4051689⟩,
  ⟨3786649,4051605⟩,
  ⟨3786560,4051521⟩,
  ⟨3786471,4051437⟩,
  ⟨3786381,4051354⟩,
  ⟨3786292,4051270⟩,
  ⟨3786203,4051186⟩,
  ⟨3786114,4051102⟩,
  ⟨3786025,4051018⟩,
  ⟨3785936,4050934⟩,
  ⟨3785847,4050851⟩,
  ⟨3785757,4050767⟩,
  ⟨3785668,4050683⟩,
  ⟨3785579,4050599⟩,
  ⟨3785490,4050516⟩,
  ⟨3785401,4050432⟩,
  ⟨3785312,4050348⟩,
  ⟨3785223,4050264⟩,
  ⟨3785134,4050181⟩,
  ⟨3785045,4050097⟩,
  ⟨3784956,4050013⟩,
  ⟨3784867,4049930⟩,
  ⟨3784778,4049846⟩,
  ⟨3784690,4049763⟩,
  ⟨3784601,4049679⟩
]

theorem screenA213700Block05568_05600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05568 screenA213700Boundary05600 screenA213700Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5568 screenA213700Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05600_05632 : List CellEndpoint := [
  ⟨3784512,4049595⟩,
  ⟨3784423,4049512⟩,
  ⟨3784334,4049428⟩,
  ⟨3784245,4049345⟩,
  ⟨3784156,4049261⟩,
  ⟨3784067,4049178⟩,
  ⟨3783979,4049094⟩,
  ⟨3783890,4049011⟩,
  ⟨3783801,4048927⟩,
  ⟨3783712,4048844⟩,
  ⟨3783624,4048760⟩,
  ⟨3783535,4048677⟩,
  ⟨3783446,4048593⟩,
  ⟨3783357,4048510⟩,
  ⟨3783269,4048427⟩,
  ⟨3783180,4048343⟩,
  ⟨3783091,4048260⟩,
  ⟨3783003,4048176⟩,
  ⟨3782914,4048093⟩,
  ⟨3782825,4048010⟩,
  ⟨3782737,4047926⟩,
  ⟨3782648,4047843⟩,
  ⟨3782560,4047760⟩,
  ⟨3782471,4047677⟩,
  ⟨3782382,4047593⟩,
  ⟨3782294,4047510⟩,
  ⟨3782205,4047427⟩,
  ⟨3782117,4047344⟩,
  ⟨3782028,4047260⟩,
  ⟨3781940,4047177⟩,
  ⟨3781851,4047094⟩,
  ⟨3781763,4047011⟩
]

theorem screenA213700Block05600_05632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05600 screenA213700Boundary05632 screenA213700Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5600 screenA213700Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05120_05184 : List CellEndpoint := screenA213700Rows05120_05152++screenA213700Rows05152_05184
theorem screenA213700Block05120_05184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary05184 screenA213700Rows05120_05184 :=
  screenA213700Block05120_05152.append screenA213700Block05152_05184

def screenA213700Rows05184_05248 : List CellEndpoint := screenA213700Rows05184_05216++screenA213700Rows05216_05248
theorem screenA213700Block05184_05248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05184 screenA213700Boundary05248 screenA213700Rows05184_05248 :=
  screenA213700Block05184_05216.append screenA213700Block05216_05248

def screenA213700Rows05120_05248 : List CellEndpoint := screenA213700Rows05120_05184++screenA213700Rows05184_05248
theorem screenA213700Block05120_05248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary05248 screenA213700Rows05120_05248 :=
  screenA213700Block05120_05184.append screenA213700Block05184_05248

def screenA213700Rows05248_05312 : List CellEndpoint := screenA213700Rows05248_05280++screenA213700Rows05280_05312
theorem screenA213700Block05248_05312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05248 screenA213700Boundary05312 screenA213700Rows05248_05312 :=
  screenA213700Block05248_05280.append screenA213700Block05280_05312

def screenA213700Rows05312_05376 : List CellEndpoint := screenA213700Rows05312_05344++screenA213700Rows05344_05376
theorem screenA213700Block05312_05376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05312 screenA213700Boundary05376 screenA213700Rows05312_05376 :=
  screenA213700Block05312_05344.append screenA213700Block05344_05376

def screenA213700Rows05248_05376 : List CellEndpoint := screenA213700Rows05248_05312++screenA213700Rows05312_05376
theorem screenA213700Block05248_05376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05248 screenA213700Boundary05376 screenA213700Rows05248_05376 :=
  screenA213700Block05248_05312.append screenA213700Block05312_05376

def screenA213700Rows05120_05376 : List CellEndpoint := screenA213700Rows05120_05248++screenA213700Rows05248_05376
theorem screenA213700Block05120_05376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary05376 screenA213700Rows05120_05376 :=
  screenA213700Block05120_05248.append screenA213700Block05248_05376

def screenA213700Rows05376_05440 : List CellEndpoint := screenA213700Rows05376_05408++screenA213700Rows05408_05440
theorem screenA213700Block05376_05440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05376 screenA213700Boundary05440 screenA213700Rows05376_05440 :=
  screenA213700Block05376_05408.append screenA213700Block05408_05440

def screenA213700Rows05440_05504 : List CellEndpoint := screenA213700Rows05440_05472++screenA213700Rows05472_05504
theorem screenA213700Block05440_05504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05440 screenA213700Boundary05504 screenA213700Rows05440_05504 :=
  screenA213700Block05440_05472.append screenA213700Block05472_05504

def screenA213700Rows05376_05504 : List CellEndpoint := screenA213700Rows05376_05440++screenA213700Rows05440_05504
theorem screenA213700Block05376_05504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05376 screenA213700Boundary05504 screenA213700Rows05376_05504 :=
  screenA213700Block05376_05440.append screenA213700Block05440_05504

def screenA213700Rows05504_05568 : List CellEndpoint := screenA213700Rows05504_05536++screenA213700Rows05536_05568
theorem screenA213700Block05504_05568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05504 screenA213700Boundary05568 screenA213700Rows05504_05568 :=
  screenA213700Block05504_05536.append screenA213700Block05536_05568

def screenA213700Rows05568_05632 : List CellEndpoint := screenA213700Rows05568_05600++screenA213700Rows05600_05632
theorem screenA213700Block05568_05632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05568 screenA213700Boundary05632 screenA213700Rows05568_05632 :=
  screenA213700Block05568_05600.append screenA213700Block05600_05632

def screenA213700Rows05504_05632 : List CellEndpoint := screenA213700Rows05504_05568++screenA213700Rows05568_05632
theorem screenA213700Block05504_05632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05504 screenA213700Boundary05632 screenA213700Rows05504_05632 :=
  screenA213700Block05504_05568.append screenA213700Block05568_05632

def screenA213700Rows05376_05632 : List CellEndpoint := screenA213700Rows05376_05504++screenA213700Rows05504_05632
theorem screenA213700Block05376_05632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05376 screenA213700Boundary05632 screenA213700Rows05376_05632 :=
  screenA213700Block05376_05504.append screenA213700Block05504_05632

def screenA213700Rows05120_05632 : List CellEndpoint := screenA213700Rows05120_05376++screenA213700Rows05376_05632
theorem screenA213700Block05120_05632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary05632 screenA213700Rows05120_05632 :=
  screenA213700Block05120_05376.append screenA213700Block05376_05632

end V8.RealModel.ScreenGrid
