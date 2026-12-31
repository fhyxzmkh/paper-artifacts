import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows03584_03616 : List CellEndpoint := [
  ⟨4124383,4370718⟩,
  ⟨4124254,4370596⟩,
  ⟨4124126,4370474⟩,
  ⟨4123998,4370353⟩,
  ⟨4123869,4370231⟩,
  ⟨4123741,4370109⟩,
  ⟨4123613,4369988⟩,
  ⟨4123485,4369866⟩,
  ⟨4123357,4369744⟩,
  ⟨4123228,4369623⟩,
  ⟨4123100,4369501⟩,
  ⟨4122972,4369380⟩,
  ⟨4122844,4369258⟩,
  ⟨4122716,4369137⟩,
  ⟨4122588,4369015⟩,
  ⟨4122460,4368894⟩,
  ⟨4122332,4368773⟩,
  ⟨4122204,4368651⟩,
  ⟨4122077,4368530⟩,
  ⟨4121949,4368409⟩,
  ⟨4121821,4368287⟩,
  ⟨4121693,4368166⟩,
  ⟨4121565,4368045⟩,
  ⟨4121438,4367924⟩,
  ⟨4121310,4367803⟩,
  ⟨4121182,4367682⟩,
  ⟨4121055,4367561⟩,
  ⟨4120927,4367440⟩,
  ⟨4120800,4367319⟩,
  ⟨4120672,4367198⟩,
  ⟨4120545,4367077⟩,
  ⟨4120417,4366956⟩
]

theorem screenA353500Block03584_03616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03584 screenA353500Boundary03616 screenA353500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3584 screenA353500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03616_03648 : List CellEndpoint := [
  ⟨4120290,4366835⟩,
  ⟨4120163,4366714⟩,
  ⟨4120035,4366593⟩,
  ⟨4119908,4366473⟩,
  ⟨4119781,4366352⟩,
  ⟨4119653,4366231⟩,
  ⟨4119526,4366110⟩,
  ⟨4119399,4365990⟩,
  ⟨4119272,4365869⟩,
  ⟨4119145,4365749⟩,
  ⟨4119018,4365628⟩,
  ⟨4118890,4365507⟩,
  ⟨4118763,4365387⟩,
  ⟨4118636,4365266⟩,
  ⟨4118509,4365146⟩,
  ⟨4118383,4365026⟩,
  ⟨4118256,4364905⟩,
  ⟨4118129,4364785⟩,
  ⟨4118002,4364664⟩,
  ⟨4117875,4364544⟩,
  ⟨4117748,4364424⟩,
  ⟨4117622,4364304⟩,
  ⟨4117495,4364183⟩,
  ⟨4117368,4364063⟩,
  ⟨4117242,4363943⟩,
  ⟨4117115,4363823⟩,
  ⟨4116988,4363703⟩,
  ⟨4116862,4363583⟩,
  ⟨4116735,4363463⟩,
  ⟨4116609,4363343⟩,
  ⟨4116482,4363223⟩,
  ⟨4116356,4363103⟩
]

theorem screenA353500Block03616_03648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03616 screenA353500Boundary03648 screenA353500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3616 screenA353500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03648_03680 : List CellEndpoint := [
  ⟨4116229,4362983⟩,
  ⟨4116103,4362863⟩,
  ⟨4115977,4362743⟩,
  ⟨4115850,4362623⟩,
  ⟨4115724,4362504⟩,
  ⟨4115598,4362384⟩,
  ⟨4115472,4362264⟩,
  ⟨4115345,4362145⟩,
  ⟨4115219,4362025⟩,
  ⟨4115093,4361905⟩,
  ⟨4114967,4361786⟩,
  ⟨4114841,4361666⟩,
  ⟨4114715,4361546⟩,
  ⟨4114589,4361427⟩,
  ⟨4114463,4361307⟩,
  ⟨4114337,4361188⟩,
  ⟨4114211,4361069⟩,
  ⟨4114085,4360949⟩,
  ⟨4113959,4360830⟩,
  ⟨4113834,4360710⟩,
  ⟨4113708,4360591⟩,
  ⟨4113582,4360472⟩,
  ⟨4113456,4360353⟩,
  ⟨4113331,4360233⟩,
  ⟨4113205,4360114⟩,
  ⟨4113079,4359995⟩,
  ⟨4112954,4359876⟩,
  ⟨4112828,4359757⟩,
  ⟨4112703,4359638⟩,
  ⟨4112577,4359519⟩,
  ⟨4112452,4359400⟩,
  ⟨4112326,4359281⟩
]

theorem screenA353500Block03648_03680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03648 screenA353500Boundary03680 screenA353500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3648 screenA353500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03680_03712 : List CellEndpoint := [
  ⟨4112201,4359162⟩,
  ⟨4112075,4359043⟩,
  ⟨4111950,4358924⟩,
  ⟨4111825,4358805⟩,
  ⟨4111699,4358686⟩,
  ⟨4111574,4358567⟩,
  ⟨4111449,4358448⟩,
  ⟨4111324,4358330⟩,
  ⟨4111198,4358211⟩,
  ⟨4111073,4358092⟩,
  ⟨4110948,4357974⟩,
  ⟨4110823,4357855⟩,
  ⟨4110698,4357736⟩,
  ⟨4110573,4357618⟩,
  ⟨4110448,4357499⟩,
  ⟨4110323,4357381⟩,
  ⟨4110198,4357262⟩,
  ⟨4110073,4357144⟩,
  ⟨4109948,4357025⟩,
  ⟨4109824,4356907⟩,
  ⟨4109699,4356789⟩,
  ⟨4109574,4356670⟩,
  ⟨4109449,4356552⟩,
  ⟨4109324,4356434⟩,
  ⟨4109200,4356315⟩,
  ⟨4109075,4356197⟩,
  ⟨4108951,4356079⟩,
  ⟨4108826,4355961⟩,
  ⟨4108701,4355843⟩,
  ⟨4108577,4355724⟩,
  ⟨4108452,4355606⟩,
  ⟨4108328,4355488⟩
]

theorem screenA353500Block03680_03712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03680 screenA353500Boundary03712 screenA353500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3680 screenA353500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03712_03744 : List CellEndpoint := [
  ⟨4108203,4355370⟩,
  ⟨4108079,4355252⟩,
  ⟨4107955,4355134⟩,
  ⟨4107830,4355016⟩,
  ⟨4107706,4354898⟩,
  ⟨4107582,4354781⟩,
  ⟨4107457,4354663⟩,
  ⟨4107333,4354545⟩,
  ⟨4107209,4354427⟩,
  ⟨4107085,4354309⟩,
  ⟨4106961,4354192⟩,
  ⟨4106836,4354074⟩,
  ⟨4106712,4353956⟩,
  ⟨4106588,4353839⟩,
  ⟨4106464,4353721⟩,
  ⟨4106340,4353603⟩,
  ⟨4106216,4353486⟩,
  ⟨4106092,4353368⟩,
  ⟨4105968,4353251⟩,
  ⟨4105845,4353133⟩,
  ⟨4105721,4353016⟩,
  ⟨4105597,4352898⟩,
  ⟨4105473,4352781⟩,
  ⟨4105349,4352664⟩,
  ⟨4105226,4352546⟩,
  ⟨4105102,4352429⟩,
  ⟨4104978,4352312⟩,
  ⟨4104855,4352194⟩,
  ⟨4104731,4352077⟩,
  ⟨4104607,4351960⟩,
  ⟨4104484,4351843⟩,
  ⟨4104360,4351726⟩
]

theorem screenA353500Block03712_03744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03712 screenA353500Boundary03744 screenA353500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3712 screenA353500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03744_03776 : List CellEndpoint := [
  ⟨4104237,4351608⟩,
  ⟨4104113,4351491⟩,
  ⟨4103990,4351374⟩,
  ⟨4103867,4351257⟩,
  ⟨4103743,4351140⟩,
  ⟨4103620,4351023⟩,
  ⟨4103497,4350906⟩,
  ⟨4103373,4350789⟩,
  ⟨4103250,4350673⟩,
  ⟨4103127,4350556⟩,
  ⟨4103004,4350439⟩,
  ⟨4102880,4350322⟩,
  ⟨4102757,4350205⟩,
  ⟨4102634,4350089⟩,
  ⟨4102511,4349972⟩,
  ⟨4102388,4349855⟩,
  ⟨4102265,4349739⟩,
  ⟨4102142,4349622⟩,
  ⟨4102019,4349505⟩,
  ⟨4101896,4349389⟩,
  ⟨4101773,4349272⟩,
  ⟨4101650,4349156⟩,
  ⟨4101527,4349039⟩,
  ⟨4101405,4348923⟩,
  ⟨4101282,4348806⟩,
  ⟨4101159,4348690⟩,
  ⟨4101036,4348573⟩,
  ⟨4100914,4348457⟩,
  ⟨4100791,4348341⟩,
  ⟨4100668,4348224⟩,
  ⟨4100546,4348108⟩,
  ⟨4100423,4347992⟩
]

theorem screenA353500Block03744_03776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03744 screenA353500Boundary03776 screenA353500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3744 screenA353500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03776_03808 : List CellEndpoint := [
  ⟨4100301,4347876⟩,
  ⟨4100178,4347760⟩,
  ⟨4100056,4347643⟩,
  ⟨4099933,4347527⟩,
  ⟨4099811,4347411⟩,
  ⟨4099688,4347295⟩,
  ⟨4099566,4347179⟩,
  ⟨4099444,4347063⟩,
  ⟨4099321,4346947⟩,
  ⟨4099199,4346831⟩,
  ⟨4099077,4346715⟩,
  ⟨4098954,4346599⟩,
  ⟨4098832,4346483⟩,
  ⟨4098710,4346368⟩,
  ⟨4098588,4346252⟩,
  ⟨4098466,4346136⟩,
  ⟨4098344,4346020⟩,
  ⟨4098222,4345904⟩,
  ⟨4098100,4345789⟩,
  ⟨4097978,4345673⟩,
  ⟨4097856,4345557⟩,
  ⟨4097734,4345442⟩,
  ⟨4097612,4345326⟩,
  ⟨4097490,4345211⟩,
  ⟨4097368,4345095⟩,
  ⟨4097246,4344980⟩,
  ⟨4097124,4344864⟩,
  ⟨4097003,4344749⟩,
  ⟨4096881,4344633⟩,
  ⟨4096759,4344518⟩,
  ⟨4096638,4344402⟩,
  ⟨4096516,4344287⟩
]

theorem screenA353500Block03776_03808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03776 screenA353500Boundary03808 screenA353500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3776 screenA353500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03808_03840 : List CellEndpoint := [
  ⟨4096394,4344172⟩,
  ⟨4096273,4344056⟩,
  ⟨4096151,4343941⟩,
  ⟨4096030,4343826⟩,
  ⟨4095908,4343711⟩,
  ⟨4095787,4343595⟩,
  ⟨4095665,4343480⟩,
  ⟨4095544,4343365⟩,
  ⟨4095422,4343250⟩,
  ⟨4095301,4343135⟩,
  ⟨4095180,4343020⟩,
  ⟨4095058,4342905⟩,
  ⟨4094937,4342790⟩,
  ⟨4094816,4342675⟩,
  ⟨4094694,4342560⟩,
  ⟨4094573,4342445⟩,
  ⟨4094452,4342330⟩,
  ⟨4094331,4342215⟩,
  ⟨4094210,4342100⟩,
  ⟨4094089,4341986⟩,
  ⟨4093968,4341871⟩,
  ⟨4093847,4341756⟩,
  ⟨4093726,4341641⟩,
  ⟨4093605,4341527⟩,
  ⟨4093484,4341412⟩,
  ⟨4093363,4341297⟩,
  ⟨4093242,4341183⟩,
  ⟨4093121,4341068⟩,
  ⟨4093000,4340954⟩,
  ⟨4092879,4340839⟩,
  ⟨4092759,4340725⟩,
  ⟨4092638,4340610⟩
]

theorem screenA353500Block03808_03840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03808 screenA353500Boundary03840 screenA353500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3808 screenA353500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03840_03872 : List CellEndpoint := [
  ⟨4092517,4340496⟩,
  ⟨4092397,4340381⟩,
  ⟨4092276,4340267⟩,
  ⟨4092155,4340152⟩,
  ⟨4092035,4340038⟩,
  ⟨4091914,4339924⟩,
  ⟨4091794,4339810⟩,
  ⟨4091673,4339695⟩,
  ⟨4091552,4339581⟩,
  ⟨4091432,4339467⟩,
  ⟨4091312,4339353⟩,
  ⟨4091191,4339238⟩,
  ⟨4091071,4339124⟩,
  ⟨4090950,4339010⟩,
  ⟨4090830,4338896⟩,
  ⟨4090710,4338782⟩,
  ⟨4090590,4338668⟩,
  ⟨4090469,4338554⟩,
  ⟨4090349,4338440⟩,
  ⟨4090229,4338326⟩,
  ⟨4090109,4338212⟩,
  ⟨4089989,4338098⟩,
  ⟨4089869,4337985⟩,
  ⟨4089748,4337871⟩,
  ⟨4089628,4337757⟩,
  ⟨4089508,4337643⟩,
  ⟨4089388,4337529⟩,
  ⟨4089268,4337416⟩,
  ⟨4089149,4337302⟩,
  ⟨4089029,4337188⟩,
  ⟨4088909,4337075⟩,
  ⟨4088789,4336961⟩
]

theorem screenA353500Block03840_03872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03840 screenA353500Boundary03872 screenA353500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3840 screenA353500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03872_03904 : List CellEndpoint := [
  ⟨4088669,4336847⟩,
  ⟨4088549,4336734⟩,
  ⟨4088429,4336620⟩,
  ⟨4088310,4336507⟩,
  ⟨4088190,4336393⟩,
  ⟨4088070,4336280⟩,
  ⟨4087951,4336166⟩,
  ⟨4087831,4336053⟩,
  ⟨4087711,4335940⟩,
  ⟨4087592,4335826⟩,
  ⟨4087472,4335713⟩,
  ⟨4087353,4335600⟩,
  ⟨4087233,4335486⟩,
  ⟨4087114,4335373⟩,
  ⟨4086994,4335260⟩,
  ⟨4086875,4335147⟩,
  ⟨4086756,4335034⟩,
  ⟨4086636,4334920⟩,
  ⟨4086517,4334807⟩,
  ⟨4086398,4334694⟩,
  ⟨4086278,4334581⟩,
  ⟨4086159,4334468⟩,
  ⟨4086040,4334355⟩,
  ⟨4085921,4334242⟩,
  ⟨4085802,4334129⟩,
  ⟨4085682,4334016⟩,
  ⟨4085563,4333903⟩,
  ⟨4085444,4333790⟩,
  ⟨4085325,4333678⟩,
  ⟨4085206,4333565⟩,
  ⟨4085087,4333452⟩,
  ⟨4084968,4333339⟩
]

theorem screenA353500Block03872_03904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03872 screenA353500Boundary03904 screenA353500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3872 screenA353500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03904_03936 : List CellEndpoint := [
  ⟨4084849,4333226⟩,
  ⟨4084730,4333114⟩,
  ⟨4084611,4333001⟩,
  ⟨4084493,4332888⟩,
  ⟨4084374,4332776⟩,
  ⟨4084255,4332663⟩,
  ⟨4084136,4332550⟩,
  ⟨4084017,4332438⟩,
  ⟨4083899,4332325⟩,
  ⟨4083780,4332213⟩,
  ⟨4083661,4332100⟩,
  ⟨4083543,4331988⟩,
  ⟨4083424,4331875⟩,
  ⟨4083306,4331763⟩,
  ⟨4083187,4331651⟩,
  ⟨4083068,4331538⟩,
  ⟨4082950,4331426⟩,
  ⟨4082831,4331314⟩,
  ⟨4082713,4331201⟩,
  ⟨4082595,4331089⟩,
  ⟨4082476,4330977⟩,
  ⟨4082358,4330865⟩,
  ⟨4082239,4330753⟩,
  ⟨4082121,4330640⟩,
  ⟨4082003,4330528⟩,
  ⟨4081885,4330416⟩,
  ⟨4081766,4330304⟩,
  ⟨4081648,4330192⟩,
  ⟨4081530,4330080⟩,
  ⟨4081412,4329968⟩,
  ⟨4081294,4329856⟩,
  ⟨4081176,4329744⟩
]

theorem screenA353500Block03904_03936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03904 screenA353500Boundary03936 screenA353500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3904 screenA353500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03936_03968 : List CellEndpoint := [
  ⟨4081058,4329632⟩,
  ⟨4080939,4329520⟩,
  ⟨4080821,4329408⟩,
  ⟨4080703,4329297⟩,
  ⟨4080585,4329185⟩,
  ⟨4080468,4329073⟩,
  ⟨4080350,4328961⟩,
  ⟨4080232,4328849⟩,
  ⟨4080114,4328738⟩,
  ⟨4079996,4328626⟩,
  ⟨4079878,4328514⟩,
  ⟨4079760,4328403⟩,
  ⟨4079643,4328291⟩,
  ⟨4079525,4328180⟩,
  ⟨4079407,4328068⟩,
  ⟨4079290,4327957⟩,
  ⟨4079172,4327845⟩,
  ⟨4079054,4327734⟩,
  ⟨4078937,4327622⟩,
  ⟨4078819,4327511⟩,
  ⟨4078702,4327399⟩,
  ⟨4078584,4327288⟩,
  ⟨4078467,4327177⟩,
  ⟨4078349,4327065⟩,
  ⟨4078232,4326954⟩,
  ⟨4078114,4326843⟩,
  ⟨4077997,4326731⟩,
  ⟨4077880,4326620⟩,
  ⟨4077762,4326509⟩,
  ⟨4077645,4326398⟩,
  ⟨4077528,4326287⟩,
  ⟨4077410,4326175⟩
]

theorem screenA353500Block03936_03968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03936 screenA353500Boundary03968 screenA353500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3936 screenA353500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03968_04000 : List CellEndpoint := [
  ⟨4077293,4326064⟩,
  ⟨4077176,4325953⟩,
  ⟨4077059,4325842⟩,
  ⟨4076942,4325731⟩,
  ⟨4076825,4325620⟩,
  ⟨4076708,4325509⟩,
  ⟨4076591,4325398⟩,
  ⟨4076473,4325287⟩,
  ⟨4076356,4325177⟩,
  ⟨4076239,4325066⟩,
  ⟨4076123,4324955⟩,
  ⟨4076006,4324844⟩,
  ⟨4075889,4324733⟩,
  ⟨4075772,4324622⟩,
  ⟨4075655,4324512⟩,
  ⟨4075538,4324401⟩,
  ⟨4075421,4324290⟩,
  ⟨4075305,4324180⟩,
  ⟨4075188,4324069⟩,
  ⟨4075071,4323958⟩,
  ⟨4074954,4323848⟩,
  ⟨4074838,4323737⟩,
  ⟨4074721,4323627⟩,
  ⟨4074604,4323516⟩,
  ⟨4074488,4323406⟩,
  ⟨4074371,4323295⟩,
  ⟨4074255,4323185⟩,
  ⟨4074138,4323074⟩,
  ⟨4074022,4322964⟩,
  ⟨4073905,4322854⟩,
  ⟨4073789,4322743⟩,
  ⟨4073673,4322633⟩
]

theorem screenA353500Block03968_04000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03968 screenA353500Boundary04000 screenA353500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3968 screenA353500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04000_04032 : List CellEndpoint := [
  ⟨4073556,4322523⟩,
  ⟨4073440,4322412⟩,
  ⟨4073323,4322302⟩,
  ⟨4073207,4322192⟩,
  ⟨4073091,4322082⟩,
  ⟨4072975,4321972⟩,
  ⟨4072858,4321861⟩,
  ⟨4072742,4321751⟩,
  ⟨4072626,4321641⟩,
  ⟨4072510,4321531⟩,
  ⟨4072394,4321421⟩,
  ⟨4072278,4321311⟩,
  ⟨4072162,4321201⟩,
  ⟨4072046,4321091⟩,
  ⟨4071930,4320981⟩,
  ⟨4071814,4320871⟩,
  ⟨4071698,4320761⟩,
  ⟨4071582,4320651⟩,
  ⟨4071466,4320542⟩,
  ⟨4071350,4320432⟩,
  ⟨4071234,4320322⟩,
  ⟨4071118,4320212⟩,
  ⟨4071002,4320102⟩,
  ⟨4070887,4319993⟩,
  ⟨4070771,4319883⟩,
  ⟨4070655,4319773⟩,
  ⟨4070539,4319664⟩,
  ⟨4070424,4319554⟩,
  ⟨4070308,4319445⟩,
  ⟨4070192,4319335⟩,
  ⟨4070077,4319225⟩,
  ⟨4069961,4319116⟩
]

theorem screenA353500Block04000_04032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04000 screenA353500Boundary04032 screenA353500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4000 screenA353500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04032_04064 : List CellEndpoint := [
  ⟨4069846,4319006⟩,
  ⟨4069730,4318897⟩,
  ⟨4069615,4318787⟩,
  ⟨4069499,4318678⟩,
  ⟨4069384,4318569⟩,
  ⟨4069268,4318459⟩,
  ⟨4069153,4318350⟩,
  ⟨4069038,4318241⟩,
  ⟨4068922,4318131⟩,
  ⟨4068807,4318022⟩,
  ⟨4068692,4317913⟩,
  ⟨4068576,4317804⟩,
  ⟨4068461,4317694⟩,
  ⟨4068346,4317585⟩,
  ⟨4068231,4317476⟩,
  ⟨4068115,4317367⟩,
  ⟨4068000,4317258⟩,
  ⟨4067885,4317149⟩,
  ⟨4067770,4317040⟩,
  ⟨4067655,4316931⟩,
  ⟨4067540,4316822⟩,
  ⟨4067425,4316713⟩,
  ⟨4067310,4316604⟩,
  ⟨4067195,4316495⟩,
  ⟨4067080,4316386⟩,
  ⟨4066965,4316277⟩,
  ⟨4066850,4316168⟩,
  ⟨4066735,4316059⟩,
  ⟨4066621,4315950⟩,
  ⟨4066506,4315842⟩,
  ⟨4066391,4315733⟩,
  ⟨4066276,4315624⟩
]

theorem screenA353500Block04032_04064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04032 screenA353500Boundary04064 screenA353500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4032 screenA353500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04064_04096 : List CellEndpoint := [
  ⟨4066162,4315515⟩,
  ⟨4066047,4315407⟩,
  ⟨4065932,4315298⟩,
  ⟨4065817,4315189⟩,
  ⟨4065703,4315081⟩,
  ⟨4065588,4314972⟩,
  ⟨4065474,4314864⟩,
  ⟨4065359,4314755⟩,
  ⟨4065245,4314647⟩,
  ⟨4065130,4314538⟩,
  ⟨4065016,4314430⟩,
  ⟨4064901,4314321⟩,
  ⟨4064787,4314213⟩,
  ⟨4064672,4314104⟩,
  ⟨4064558,4313996⟩,
  ⟨4064444,4313888⟩,
  ⟨4064329,4313779⟩,
  ⟨4064215,4313671⟩,
  ⟨4064101,4313563⟩,
  ⟨4063986,4313454⟩,
  ⟨4063872,4313346⟩,
  ⟨4063758,4313238⟩,
  ⟨4063644,4313130⟩,
  ⟨4063530,4313022⟩,
  ⟨4063415,4312913⟩,
  ⟨4063301,4312805⟩,
  ⟨4063187,4312697⟩,
  ⟨4063073,4312589⟩,
  ⟨4062959,4312481⟩,
  ⟨4062845,4312373⟩,
  ⟨4062731,4312265⟩,
  ⟨4062617,4312157⟩
]

theorem screenA353500Block04064_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04064 screenA353500Boundary04096 screenA353500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4064 screenA353500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03584_03648 : List CellEndpoint := screenA353500Rows03584_03616++screenA353500Rows03616_03648
theorem screenA353500Block03584_03648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03584 screenA353500Boundary03648 screenA353500Rows03584_03648 :=
  screenA353500Block03584_03616.append screenA353500Block03616_03648

def screenA353500Rows03648_03712 : List CellEndpoint := screenA353500Rows03648_03680++screenA353500Rows03680_03712
theorem screenA353500Block03648_03712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03648 screenA353500Boundary03712 screenA353500Rows03648_03712 :=
  screenA353500Block03648_03680.append screenA353500Block03680_03712

def screenA353500Rows03584_03712 : List CellEndpoint := screenA353500Rows03584_03648++screenA353500Rows03648_03712
theorem screenA353500Block03584_03712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03584 screenA353500Boundary03712 screenA353500Rows03584_03712 :=
  screenA353500Block03584_03648.append screenA353500Block03648_03712

def screenA353500Rows03712_03776 : List CellEndpoint := screenA353500Rows03712_03744++screenA353500Rows03744_03776
theorem screenA353500Block03712_03776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03712 screenA353500Boundary03776 screenA353500Rows03712_03776 :=
  screenA353500Block03712_03744.append screenA353500Block03744_03776

def screenA353500Rows03776_03840 : List CellEndpoint := screenA353500Rows03776_03808++screenA353500Rows03808_03840
theorem screenA353500Block03776_03840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03776 screenA353500Boundary03840 screenA353500Rows03776_03840 :=
  screenA353500Block03776_03808.append screenA353500Block03808_03840

def screenA353500Rows03712_03840 : List CellEndpoint := screenA353500Rows03712_03776++screenA353500Rows03776_03840
theorem screenA353500Block03712_03840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03712 screenA353500Boundary03840 screenA353500Rows03712_03840 :=
  screenA353500Block03712_03776.append screenA353500Block03776_03840

def screenA353500Rows03584_03840 : List CellEndpoint := screenA353500Rows03584_03712++screenA353500Rows03712_03840
theorem screenA353500Block03584_03840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03584 screenA353500Boundary03840 screenA353500Rows03584_03840 :=
  screenA353500Block03584_03712.append screenA353500Block03712_03840

def screenA353500Rows03840_03904 : List CellEndpoint := screenA353500Rows03840_03872++screenA353500Rows03872_03904
theorem screenA353500Block03840_03904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03840 screenA353500Boundary03904 screenA353500Rows03840_03904 :=
  screenA353500Block03840_03872.append screenA353500Block03872_03904

def screenA353500Rows03904_03968 : List CellEndpoint := screenA353500Rows03904_03936++screenA353500Rows03936_03968
theorem screenA353500Block03904_03968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03904 screenA353500Boundary03968 screenA353500Rows03904_03968 :=
  screenA353500Block03904_03936.append screenA353500Block03936_03968

def screenA353500Rows03840_03968 : List CellEndpoint := screenA353500Rows03840_03904++screenA353500Rows03904_03968
theorem screenA353500Block03840_03968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03840 screenA353500Boundary03968 screenA353500Rows03840_03968 :=
  screenA353500Block03840_03904.append screenA353500Block03904_03968

def screenA353500Rows03968_04032 : List CellEndpoint := screenA353500Rows03968_04000++screenA353500Rows04000_04032
theorem screenA353500Block03968_04032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03968 screenA353500Boundary04032 screenA353500Rows03968_04032 :=
  screenA353500Block03968_04000.append screenA353500Block04000_04032

def screenA353500Rows04032_04096 : List CellEndpoint := screenA353500Rows04032_04064++screenA353500Rows04064_04096
theorem screenA353500Block04032_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04032 screenA353500Boundary04096 screenA353500Rows04032_04096 :=
  screenA353500Block04032_04064.append screenA353500Block04064_04096

def screenA353500Rows03968_04096 : List CellEndpoint := screenA353500Rows03968_04032++screenA353500Rows04032_04096
theorem screenA353500Block03968_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03968 screenA353500Boundary04096 screenA353500Rows03968_04096 :=
  screenA353500Block03968_04032.append screenA353500Block04032_04096

def screenA353500Rows03840_04096 : List CellEndpoint := screenA353500Rows03840_03968++screenA353500Rows03968_04096
theorem screenA353500Block03840_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03840 screenA353500Boundary04096 screenA353500Rows03840_04096 :=
  screenA353500Block03840_03968.append screenA353500Block03968_04096

def screenA353500Rows03584_04096 : List CellEndpoint := screenA353500Rows03584_03840++screenA353500Rows03840_04096
theorem screenA353500Block03584_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03584 screenA353500Boundary04096 screenA353500Rows03584_04096 :=
  screenA353500Block03584_03840.append screenA353500Block03840_04096

end V8.RealModel.ScreenGrid
