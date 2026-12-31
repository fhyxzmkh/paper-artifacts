import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows02048_02080 : List CellEndpoint := [
  ⟨4123205,4369692⟩,
  ⟨4122980,4369479⟩,
  ⟨4122756,4369266⟩,
  ⟨4122531,4369053⟩,
  ⟨4122307,4368840⟩,
  ⟨4122083,4368627⟩,
  ⟨4121858,4368414⟩,
  ⟨4121634,4368202⟩,
  ⟨4121410,4367989⟩,
  ⟨4121186,4367777⟩,
  ⟨4120963,4367564⟩,
  ⟨4120739,4367352⟩,
  ⟨4120515,4367140⟩,
  ⟨4120292,4366928⟩,
  ⟨4120068,4366716⟩,
  ⟨4119845,4366504⟩,
  ⟨4119622,4366292⟩,
  ⟨4119399,4366080⟩,
  ⟨4119176,4365869⟩,
  ⟨4118953,4365657⟩,
  ⟨4118730,4365446⟩,
  ⟨4118507,4365234⟩,
  ⟨4118284,4365023⟩,
  ⟨4118062,4364812⟩,
  ⟨4117839,4364601⟩,
  ⟨4117617,4364390⟩,
  ⟨4117395,4364179⟩,
  ⟨4117173,4363968⟩,
  ⟨4116951,4363758⟩,
  ⟨4116729,4363547⟩,
  ⟨4116507,4363336⟩,
  ⟨4116285,4363126⟩
]

theorem screenA121100Block02048_02080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary02080 screenA121100Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2048 screenA121100Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02080_02112 : List CellEndpoint := [
  ⟨4116063,4362916⟩,
  ⟨4115842,4362706⟩,
  ⟨4115620,4362495⟩,
  ⟨4115399,4362285⟩,
  ⟨4115178,4362075⟩,
  ⟨4114956,4361865⟩,
  ⟨4114735,4361656⟩,
  ⟨4114514,4361446⟩,
  ⟨4114293,4361236⟩,
  ⟨4114073,4361027⟩,
  ⟨4113852,4360818⟩,
  ⟨4113631,4360608⟩,
  ⟨4113411,4360399⟩,
  ⟨4113190,4360190⟩,
  ⟨4112970,4359981⟩,
  ⟨4112750,4359772⟩,
  ⟨4112529,4359563⟩,
  ⟨4112309,4359354⟩,
  ⟨4112089,4359146⟩,
  ⟨4111870,4358937⟩,
  ⟨4111650,4358728⟩,
  ⟨4111430,4358520⟩,
  ⟨4111210,4358312⟩,
  ⟨4110991,4358103⟩,
  ⟨4110772,4357895⟩,
  ⟨4110552,4357687⟩,
  ⟨4110333,4357479⟩,
  ⟨4110114,4357271⟩,
  ⟨4109895,4357064⟩,
  ⟨4109676,4356856⟩,
  ⟨4109457,4356648⟩,
  ⟨4109238,4356441⟩
]

theorem screenA121100Block02080_02112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02080 screenA121100Boundary02112 screenA121100Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2080 screenA121100Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02112_02144 : List CellEndpoint := [
  ⟨4109020,4356233⟩,
  ⟨4108801,4356026⟩,
  ⟨4108583,4355819⟩,
  ⟨4108364,4355612⟩,
  ⟨4108146,4355405⟩,
  ⟨4107928,4355198⟩,
  ⟨4107710,4354991⟩,
  ⟨4107492,4354784⟩,
  ⟨4107274,4354577⟩,
  ⟨4107056,4354371⟩,
  ⟨4106838,4354164⟩,
  ⟨4106621,4353958⟩,
  ⟨4106403,4353751⟩,
  ⟨4106186,4353545⟩,
  ⟨4105968,4353339⟩,
  ⟨4105751,4353133⟩,
  ⟨4105534,4352927⟩,
  ⟨4105317,4352721⟩,
  ⟨4105100,4352515⟩,
  ⟨4104883,4352309⟩,
  ⟨4104666,4352103⟩,
  ⟨4104449,4351898⟩,
  ⟨4104232,4351692⟩,
  ⟨4104016,4351487⟩,
  ⟨4103799,4351282⟩,
  ⟨4103583,4351076⟩,
  ⟨4103367,4350871⟩,
  ⟨4103151,4350666⟩,
  ⟨4102935,4350461⟩,
  ⟨4102719,4350256⟩,
  ⟨4102503,4350052⟩,
  ⟨4102287,4349847⟩
]

theorem screenA121100Block02112_02144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02112 screenA121100Boundary02144 screenA121100Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2112 screenA121100Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02144_02176 : List CellEndpoint := [
  ⟨4102071,4349642⟩,
  ⟨4101855,4349438⟩,
  ⟨4101640,4349233⟩,
  ⟨4101424,4349029⟩,
  ⟨4101209,4348825⟩,
  ⟨4100994,4348621⟩,
  ⟨4100779,4348416⟩,
  ⟨4100564,4348212⟩,
  ⟨4100349,4348009⟩,
  ⟨4100134,4347805⟩,
  ⟨4099919,4347601⟩,
  ⟨4099704,4347397⟩,
  ⟨4099489,4347194⟩,
  ⟨4099275,4346990⟩,
  ⟨4099060,4346787⟩,
  ⟨4098846,4346583⟩,
  ⟨4098632,4346380⟩,
  ⟨4098417,4346177⟩,
  ⟨4098203,4345974⟩,
  ⟨4097989,4345771⟩,
  ⟨4097775,4345568⟩,
  ⟨4097562,4345365⟩,
  ⟨4097348,4345163⟩,
  ⟨4097134,4344960⟩,
  ⟨4096921,4344757⟩,
  ⟨4096707,4344555⟩,
  ⟨4096494,4344353⟩,
  ⟨4096280,4344150⟩,
  ⟨4096067,4343948⟩,
  ⟨4095854,4343746⟩,
  ⟨4095641,4343544⟩,
  ⟨4095428,4343342⟩
]

theorem screenA121100Block02144_02176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02144 screenA121100Boundary02176 screenA121100Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2144 screenA121100Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02176_02208 : List CellEndpoint := [
  ⟨4095215,4343140⟩,
  ⟨4095002,4342938⟩,
  ⟨4094790,4342736⟩,
  ⟨4094577,4342535⟩,
  ⟨4094364,4342333⟩,
  ⟨4094152,4342132⟩,
  ⟨4093940,4341930⟩,
  ⟨4093727,4341729⟩,
  ⟨4093515,4341528⟩,
  ⟨4093303,4341327⟩,
  ⟨4093091,4341126⟩,
  ⟨4092879,4340925⟩,
  ⟨4092667,4340724⟩,
  ⟨4092456,4340523⟩,
  ⟨4092244,4340322⟩,
  ⟨4092032,4340122⟩,
  ⟨4091821,4339921⟩,
  ⟨4091609,4339721⟩,
  ⟨4091398,4339520⟩,
  ⟨4091187,4339320⟩,
  ⟨4090976,4339120⟩,
  ⟨4090765,4338920⟩,
  ⟨4090554,4338720⟩,
  ⟨4090343,4338520⟩,
  ⟨4090132,4338320⟩,
  ⟨4089921,4338120⟩,
  ⟨4089711,4337920⟩,
  ⟨4089500,4337721⟩,
  ⟨4089290,4337521⟩,
  ⟨4089079,4337322⟩,
  ⟨4088869,4337122⟩,
  ⟨4088659,4336923⟩
]

theorem screenA121100Block02176_02208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02176 screenA121100Boundary02208 screenA121100Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2176 screenA121100Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02208_02240 : List CellEndpoint := [
  ⟨4088449,4336724⟩,
  ⟨4088239,4336525⟩,
  ⟨4088029,4336326⟩,
  ⟨4087819,4336127⟩,
  ⟨4087609,4335928⟩,
  ⟨4087400,4335729⟩,
  ⟨4087190,4335530⟩,
  ⟨4086980,4335332⟩,
  ⟨4086771,4335133⟩,
  ⟨4086562,4334934⟩,
  ⟨4086352,4334736⟩,
  ⟨4086143,4334538⟩,
  ⟨4085934,4334340⟩,
  ⟨4085725,4334141⟩,
  ⟨4085516,4333943⟩,
  ⟨4085307,4333745⟩,
  ⟨4085099,4333547⟩,
  ⟨4084890,4333349⟩,
  ⟨4084681,4333152⟩,
  ⟨4084473,4332954⟩,
  ⟨4084264,4332756⟩,
  ⟨4084056,4332559⟩,
  ⟨4083848,4332361⟩,
  ⟨4083640,4332164⟩,
  ⟨4083432,4331967⟩,
  ⟨4083224,4331770⟩,
  ⟨4083016,4331573⟩,
  ⟨4082808,4331375⟩,
  ⟨4082600,4331179⟩,
  ⟨4082392,4330982⟩,
  ⟨4082185,4330785⟩,
  ⟨4081977,4330588⟩
]

theorem screenA121100Block02208_02240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02208 screenA121100Boundary02240 screenA121100Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2208 screenA121100Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02240_02272 : List CellEndpoint := [
  ⟨4081770,4330391⟩,
  ⟨4081563,4330195⟩,
  ⟨4081355,4329998⟩,
  ⟨4081148,4329802⟩,
  ⟨4080941,4329606⟩,
  ⟨4080734,4329409⟩,
  ⟨4080527,4329213⟩,
  ⟨4080320,4329017⟩,
  ⟨4080114,4328821⟩,
  ⟨4079907,4328625⟩,
  ⟨4079700,4328429⟩,
  ⟨4079494,4328234⟩,
  ⟨4079287,4328038⟩,
  ⟨4079081,4327842⟩,
  ⟨4078875,4327647⟩,
  ⟨4078669,4327451⟩,
  ⟨4078463,4327256⟩,
  ⟨4078257,4327061⟩,
  ⟨4078051,4326866⟩,
  ⟨4077845,4326670⟩,
  ⟨4077639,4326475⟩,
  ⟨4077433,4326280⟩,
  ⟨4077228,4326085⟩,
  ⟨4077022,4325891⟩,
  ⟨4076817,4325696⟩,
  ⟨4076611,4325501⟩,
  ⟨4076406,4325307⟩,
  ⟨4076201,4325112⟩,
  ⟨4075996,4324918⟩,
  ⟨4075791,4324723⟩,
  ⟨4075586,4324529⟩,
  ⟨4075381,4324335⟩
]

theorem screenA121100Block02240_02272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02240 screenA121100Boundary02272 screenA121100Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2240 screenA121100Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02272_02304 : List CellEndpoint := [
  ⟨4075176,4324141⟩,
  ⟨4074971,4323947⟩,
  ⟨4074767,4323753⟩,
  ⟨4074562,4323559⟩,
  ⟨4074358,4323365⟩,
  ⟨4074153,4323171⟩,
  ⟨4073949,4322978⟩,
  ⟨4073745,4322784⟩,
  ⟨4073541,4322590⟩,
  ⟨4073337,4322397⟩,
  ⟨4073133,4322204⟩,
  ⟨4072929,4322010⟩,
  ⟨4072725,4321817⟩,
  ⟨4072521,4321624⟩,
  ⟨4072317,4321431⟩,
  ⟨4072114,4321238⟩,
  ⟨4071910,4321045⟩,
  ⟨4071707,4320852⟩,
  ⟨4071504,4320660⟩,
  ⟨4071300,4320467⟩,
  ⟨4071097,4320274⟩,
  ⟨4070894,4320082⟩,
  ⟨4070691,4319889⟩,
  ⟨4070488,4319697⟩,
  ⟨4070285,4319505⟩,
  ⟨4070082,4319313⟩,
  ⟨4069880,4319120⟩,
  ⟨4069677,4318928⟩,
  ⟨4069474,4318736⟩,
  ⟨4069272,4318544⟩,
  ⟨4069069,4318353⟩,
  ⟨4068867,4318161⟩
]

theorem screenA121100Block02272_02304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02272 screenA121100Boundary02304 screenA121100Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2272 screenA121100Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02304_02336 : List CellEndpoint := [
  ⟨4068665,4317969⟩,
  ⟨4068463,4317778⟩,
  ⟨4068261,4317586⟩,
  ⟨4068059,4317395⟩,
  ⟨4067857,4317203⟩,
  ⟨4067655,4317012⟩,
  ⟨4067453,4316821⟩,
  ⟨4067251,4316630⟩,
  ⟨4067050,4316438⟩,
  ⟨4066848,4316247⟩,
  ⟨4066647,4316057⟩,
  ⟨4066445,4315866⟩,
  ⟨4066244,4315675⟩,
  ⟨4066043,4315484⟩,
  ⟨4065842,4315294⟩,
  ⟨4065641,4315103⟩,
  ⟨4065440,4314913⟩,
  ⟨4065239,4314722⟩,
  ⟨4065038,4314532⟩,
  ⟨4064837,4314342⟩,
  ⟨4064636,4314151⟩,
  ⟨4064436,4313961⟩,
  ⟨4064235,4313771⟩,
  ⟨4064035,4313581⟩,
  ⟨4063834,4313391⟩,
  ⟨4063634,4313202⟩,
  ⟨4063434,4313012⟩,
  ⟨4063234,4312822⟩,
  ⟨4063034,4312633⟩,
  ⟨4062834,4312443⟩,
  ⟨4062634,4312254⟩,
  ⟨4062434,4312064⟩
]

theorem screenA121100Block02304_02336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02304 screenA121100Boundary02336 screenA121100Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2304 screenA121100Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02336_02368 : List CellEndpoint := [
  ⟨4062234,4311875⟩,
  ⟨4062035,4311686⟩,
  ⟨4061835,4311497⟩,
  ⟨4061635,4311308⟩,
  ⟨4061436,4311119⟩,
  ⟨4061237,4310930⟩,
  ⟨4061037,4310741⟩,
  ⟨4060838,4310552⟩,
  ⟨4060639,4310363⟩,
  ⟨4060440,4310175⟩,
  ⟨4060241,4309986⟩,
  ⟨4060042,4309798⟩,
  ⟨4059843,4309609⟩,
  ⟨4059644,4309421⟩,
  ⟨4059446,4309233⟩,
  ⟨4059247,4309044⟩,
  ⟨4059048,4308856⟩,
  ⟨4058850,4308668⟩,
  ⟨4058652,4308480⟩,
  ⟨4058453,4308292⟩,
  ⟨4058255,4308104⟩,
  ⟨4058057,4307917⟩,
  ⟨4057859,4307729⟩,
  ⟨4057661,4307541⟩,
  ⟨4057463,4307354⟩,
  ⟨4057265,4307166⟩,
  ⟨4057067,4306979⟩,
  ⟨4056869,4306792⟩,
  ⟨4056672,4306604⟩,
  ⟨4056474,4306417⟩,
  ⟨4056277,4306230⟩,
  ⟨4056079,4306043⟩
]

theorem screenA121100Block02336_02368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02336 screenA121100Boundary02368 screenA121100Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2336 screenA121100Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02368_02400 : List CellEndpoint := [
  ⟨4055882,4305856⟩,
  ⟨4055685,4305669⟩,
  ⟨4055488,4305482⟩,
  ⟨4055290,4305295⟩,
  ⟨4055093,4305109⟩,
  ⟨4054896,4304922⟩,
  ⟨4054700,4304736⟩,
  ⟨4054503,4304549⟩,
  ⟨4054306,4304363⟩,
  ⟨4054109,4304176⟩,
  ⟨4053913,4303990⟩,
  ⟨4053716,4303804⟩,
  ⟨4053520,4303618⟩,
  ⟨4053323,4303432⟩,
  ⟨4053127,4303246⟩,
  ⟨4052931,4303060⟩,
  ⟨4052735,4302874⟩,
  ⟨4052539,4302688⟩,
  ⟨4052343,4302503⟩,
  ⟨4052147,4302317⟩,
  ⟨4051951,4302131⟩,
  ⟨4051755,4301946⟩,
  ⟨4051559,4301760⟩,
  ⟨4051364,4301575⟩,
  ⟨4051168,4301390⟩,
  ⟨4050973,4301205⟩,
  ⟨4050777,4301019⟩,
  ⟨4050582,4300834⟩,
  ⟨4050387,4300649⟩,
  ⟨4050191,4300464⟩,
  ⟨4049996,4300280⟩,
  ⟨4049801,4300095⟩
]

theorem screenA121100Block02368_02400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02368 screenA121100Boundary02400 screenA121100Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2368 screenA121100Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02400_02432 : List CellEndpoint := [
  ⟨4049606,4299910⟩,
  ⟨4049411,4299725⟩,
  ⟨4049216,4299541⟩,
  ⟨4049022,4299356⟩,
  ⟨4048827,4299172⟩,
  ⟨4048632,4298988⟩,
  ⟨4048438,4298803⟩,
  ⟨4048243,4298619⟩,
  ⟨4048049,4298435⟩,
  ⟨4047855,4298251⟩,
  ⟨4047660,4298067⟩,
  ⟨4047466,4297883⟩,
  ⟨4047272,4297699⟩,
  ⟨4047078,4297515⟩,
  ⟨4046884,4297331⟩,
  ⟨4046690,4297148⟩,
  ⟨4046496,4296964⟩,
  ⟨4046303,4296781⟩,
  ⟨4046109,4296597⟩,
  ⟨4045915,4296414⟩,
  ⟨4045722,4296230⟩,
  ⟨4045528,4296047⟩,
  ⟨4045335,4295864⟩,
  ⟨4045142,4295681⟩,
  ⟨4044948,4295498⟩,
  ⟨4044755,4295315⟩,
  ⟨4044562,4295132⟩,
  ⟨4044369,4294949⟩,
  ⟨4044176,4294766⟩,
  ⟨4043983,4294583⟩,
  ⟨4043790,4294401⟩,
  ⟨4043598,4294218⟩
]

theorem screenA121100Block02400_02432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02400 screenA121100Boundary02432 screenA121100Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2400 screenA121100Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02432_02464 : List CellEndpoint := [
  ⟨4043405,4294036⟩,
  ⟨4043212,4293853⟩,
  ⟨4043020,4293671⟩,
  ⟨4042827,4293489⟩,
  ⟨4042635,4293306⟩,
  ⟨4042442,4293124⟩,
  ⟨4042250,4292942⟩,
  ⟨4042058,4292760⟩,
  ⟨4041866,4292578⟩,
  ⟨4041674,4292396⟩,
  ⟨4041482,4292214⟩,
  ⟨4041290,4292033⟩,
  ⟨4041098,4291851⟩,
  ⟨4040906,4291669⟩,
  ⟨4040715,4291488⟩,
  ⟨4040523,4291306⟩,
  ⟨4040332,4291125⟩,
  ⟨4040140,4290943⟩,
  ⟨4039949,4290762⟩,
  ⟨4039757,4290581⟩,
  ⟨4039566,4290400⟩,
  ⟨4039375,4290219⟩,
  ⟨4039184,4290038⟩,
  ⟨4038993,4289857⟩,
  ⟨4038802,4289676⟩,
  ⟨4038611,4289495⟩,
  ⟨4038420,4289314⟩,
  ⟨4038229,4289133⟩,
  ⟨4038038,4288953⟩,
  ⟨4037848,4288772⟩,
  ⟨4037657,4288592⟩,
  ⟨4037467,4288411⟩
]

theorem screenA121100Block02432_02464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02432 screenA121100Boundary02464 screenA121100Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2432 screenA121100Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02464_02496 : List CellEndpoint := [
  ⟨4037276,4288231⟩,
  ⟨4037086,4288051⟩,
  ⟨4036895,4287870⟩,
  ⟨4036705,4287690⟩,
  ⟨4036515,4287510⟩,
  ⟨4036325,4287330⟩,
  ⟨4036135,4287150⟩,
  ⟨4035945,4286970⟩,
  ⟨4035755,4286790⟩,
  ⟨4035565,4286611⟩,
  ⟨4035375,4286431⟩,
  ⟨4035186,4286251⟩,
  ⟨4034996,4286072⟩,
  ⟨4034807,4285892⟩,
  ⟨4034617,4285713⟩,
  ⟨4034428,4285533⟩,
  ⟨4034238,4285354⟩,
  ⟨4034049,4285175⟩,
  ⟨4033860,4284996⟩,
  ⟨4033671,4284816⟩,
  ⟨4033482,4284637⟩,
  ⟨4033293,4284458⟩,
  ⟨4033104,4284280⟩,
  ⟨4032915,4284101⟩,
  ⟨4032726,4283922⟩,
  ⟨4032537,4283743⟩,
  ⟨4032349,4283565⟩,
  ⟨4032160,4283386⟩,
  ⟨4031972,4283207⟩,
  ⟨4031783,4283029⟩,
  ⟨4031595,4282851⟩,
  ⟨4031406,4282672⟩
]

theorem screenA121100Block02464_02496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02464 screenA121100Boundary02496 screenA121100Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2464 screenA121100Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02496_02528 : List CellEndpoint := [
  ⟨4031218,4282494⟩,
  ⟨4031030,4282316⟩,
  ⟨4030842,4282138⟩,
  ⟨4030654,4281960⟩,
  ⟨4030466,4281781⟩,
  ⟨4030278,4281604⟩,
  ⟨4030090,4281426⟩,
  ⟨4029902,4281248⟩,
  ⟨4029714,4281070⟩,
  ⟨4029527,4280892⟩,
  ⟨4029339,4280715⟩,
  ⟨4029152,4280537⟩,
  ⟨4028964,4280360⟩,
  ⟨4028777,4280182⟩,
  ⟨4028590,4280005⟩,
  ⟨4028402,4279828⟩,
  ⟨4028215,4279650⟩,
  ⟨4028028,4279473⟩,
  ⟨4027841,4279296⟩,
  ⟨4027654,4279119⟩,
  ⟨4027467,4278942⟩,
  ⟨4027280,4278765⟩,
  ⟨4027093,4278588⟩,
  ⟨4026907,4278411⟩,
  ⟨4026720,4278235⟩,
  ⟨4026533,4278058⟩,
  ⟨4026347,4277881⟩,
  ⟨4026160,4277705⟩,
  ⟨4025974,4277528⟩,
  ⟨4025788,4277352⟩,
  ⟨4025601,4277176⟩,
  ⟨4025415,4276999⟩
]

theorem screenA121100Block02496_02528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02496 screenA121100Boundary02528 screenA121100Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2496 screenA121100Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02528_02560 : List CellEndpoint := [
  ⟨4025229,4276823⟩,
  ⟨4025043,4276647⟩,
  ⟨4024857,4276471⟩,
  ⟨4024671,4276295⟩,
  ⟨4024485,4276119⟩,
  ⟨4024300,4275943⟩,
  ⟨4024114,4275767⟩,
  ⟨4023928,4275591⟩,
  ⟨4023743,4275416⟩,
  ⟨4023557,4275240⟩,
  ⟨4023372,4275064⟩,
  ⟨4023186,4274889⟩,
  ⟨4023001,4274713⟩,
  ⟨4022815,4274538⟩,
  ⟨4022630,4274363⟩,
  ⟨4022445,4274187⟩,
  ⟨4022260,4274012⟩,
  ⟨4022075,4273837⟩,
  ⟨4021890,4273662⟩,
  ⟨4021705,4273487⟩,
  ⟨4021520,4273312⟩,
  ⟨4021336,4273137⟩,
  ⟨4021151,4272962⟩,
  ⟨4020966,4272787⟩,
  ⟨4020782,4272613⟩,
  ⟨4020597,4272438⟩,
  ⟨4020413,4272263⟩,
  ⟨4020228,4272089⟩,
  ⟨4020044,4271914⟩,
  ⟨4019860,4271740⟩,
  ⟨4019676,4271566⟩,
  ⟨4019492,4271391⟩
]

theorem screenA121100Block02528_02560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02528 screenA121100Boundary02560 screenA121100Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2528 screenA121100Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02048_02112 : List CellEndpoint := screenA121100Rows02048_02080++screenA121100Rows02080_02112
theorem screenA121100Block02048_02112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary02112 screenA121100Rows02048_02112 :=
  screenA121100Block02048_02080.append screenA121100Block02080_02112

def screenA121100Rows02112_02176 : List CellEndpoint := screenA121100Rows02112_02144++screenA121100Rows02144_02176
theorem screenA121100Block02112_02176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02112 screenA121100Boundary02176 screenA121100Rows02112_02176 :=
  screenA121100Block02112_02144.append screenA121100Block02144_02176

def screenA121100Rows02048_02176 : List CellEndpoint := screenA121100Rows02048_02112++screenA121100Rows02112_02176
theorem screenA121100Block02048_02176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary02176 screenA121100Rows02048_02176 :=
  screenA121100Block02048_02112.append screenA121100Block02112_02176

def screenA121100Rows02176_02240 : List CellEndpoint := screenA121100Rows02176_02208++screenA121100Rows02208_02240
theorem screenA121100Block02176_02240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02176 screenA121100Boundary02240 screenA121100Rows02176_02240 :=
  screenA121100Block02176_02208.append screenA121100Block02208_02240

def screenA121100Rows02240_02304 : List CellEndpoint := screenA121100Rows02240_02272++screenA121100Rows02272_02304
theorem screenA121100Block02240_02304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02240 screenA121100Boundary02304 screenA121100Rows02240_02304 :=
  screenA121100Block02240_02272.append screenA121100Block02272_02304

def screenA121100Rows02176_02304 : List CellEndpoint := screenA121100Rows02176_02240++screenA121100Rows02240_02304
theorem screenA121100Block02176_02304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02176 screenA121100Boundary02304 screenA121100Rows02176_02304 :=
  screenA121100Block02176_02240.append screenA121100Block02240_02304

def screenA121100Rows02048_02304 : List CellEndpoint := screenA121100Rows02048_02176++screenA121100Rows02176_02304
theorem screenA121100Block02048_02304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary02304 screenA121100Rows02048_02304 :=
  screenA121100Block02048_02176.append screenA121100Block02176_02304

def screenA121100Rows02304_02368 : List CellEndpoint := screenA121100Rows02304_02336++screenA121100Rows02336_02368
theorem screenA121100Block02304_02368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02304 screenA121100Boundary02368 screenA121100Rows02304_02368 :=
  screenA121100Block02304_02336.append screenA121100Block02336_02368

def screenA121100Rows02368_02432 : List CellEndpoint := screenA121100Rows02368_02400++screenA121100Rows02400_02432
theorem screenA121100Block02368_02432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02368 screenA121100Boundary02432 screenA121100Rows02368_02432 :=
  screenA121100Block02368_02400.append screenA121100Block02400_02432

def screenA121100Rows02304_02432 : List CellEndpoint := screenA121100Rows02304_02368++screenA121100Rows02368_02432
theorem screenA121100Block02304_02432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02304 screenA121100Boundary02432 screenA121100Rows02304_02432 :=
  screenA121100Block02304_02368.append screenA121100Block02368_02432

def screenA121100Rows02432_02496 : List CellEndpoint := screenA121100Rows02432_02464++screenA121100Rows02464_02496
theorem screenA121100Block02432_02496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02432 screenA121100Boundary02496 screenA121100Rows02432_02496 :=
  screenA121100Block02432_02464.append screenA121100Block02464_02496

def screenA121100Rows02496_02560 : List CellEndpoint := screenA121100Rows02496_02528++screenA121100Rows02528_02560
theorem screenA121100Block02496_02560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02496 screenA121100Boundary02560 screenA121100Rows02496_02560 :=
  screenA121100Block02496_02528.append screenA121100Block02528_02560

def screenA121100Rows02432_02560 : List CellEndpoint := screenA121100Rows02432_02496++screenA121100Rows02496_02560
theorem screenA121100Block02432_02560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02432 screenA121100Boundary02560 screenA121100Rows02432_02560 :=
  screenA121100Block02432_02496.append screenA121100Block02496_02560

def screenA121100Rows02304_02560 : List CellEndpoint := screenA121100Rows02304_02432++screenA121100Rows02432_02560
theorem screenA121100Block02304_02560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02304 screenA121100Boundary02560 screenA121100Rows02304_02560 :=
  screenA121100Block02304_02432.append screenA121100Block02432_02560

def screenA121100Rows02048_02560 : List CellEndpoint := screenA121100Rows02048_02304++screenA121100Rows02304_02560
theorem screenA121100Block02048_02560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary02560 screenA121100Rows02048_02560 :=
  screenA121100Block02048_02304.append screenA121100Block02304_02560

end V8.RealModel.ScreenGrid
