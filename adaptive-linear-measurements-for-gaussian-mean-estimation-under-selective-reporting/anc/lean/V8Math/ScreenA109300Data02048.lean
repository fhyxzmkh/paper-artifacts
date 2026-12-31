import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows02048_02080 : List CellEndpoint := [
  ⟨4096323,4344202⟩,
  ⟨4096097,4343988⟩,
  ⟨4095871,4343774⟩,
  ⟨4095645,4343560⟩,
  ⟨4095419,4343346⟩,
  ⟨4095194,4343132⟩,
  ⟨4094968,4342918⟩,
  ⟨4094743,4342704⟩,
  ⟨4094517,4342490⟩,
  ⟨4094292,4342277⟩,
  ⟨4094067,4342063⟩,
  ⟨4093842,4341850⟩,
  ⟨4093617,4341636⟩,
  ⟨4093392,4341423⟩,
  ⟨4093167,4341210⟩,
  ⟨4092943,4340997⟩,
  ⟨4092718,4340784⟩,
  ⟨4092494,4340571⟩,
  ⟨4092269,4340358⟩,
  ⟨4092045,4340146⟩,
  ⟨4091821,4339933⟩,
  ⟨4091597,4339721⟩,
  ⟨4091373,4339508⟩,
  ⟨4091149,4339296⟩,
  ⟨4090925,4339084⟩,
  ⟨4090701,4338872⟩,
  ⟨4090478,4338660⟩,
  ⟨4090254,4338448⟩,
  ⟨4090031,4338236⟩,
  ⟨4089808,4338024⟩,
  ⟨4089585,4337813⟩,
  ⟨4089361,4337601⟩
]

theorem screenA109300Block02048_02080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary02080 screenA109300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2048 screenA109300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02080_02112 : List CellEndpoint := [
  ⟨4089138,4337390⟩,
  ⟨4088916,4337178⟩,
  ⟨4088693,4336967⟩,
  ⟨4088470,4336756⟩,
  ⟨4088247,4336545⟩,
  ⟨4088025,4336334⟩,
  ⟨4087802,4336123⟩,
  ⟨4087580,4335912⟩,
  ⟨4087358,4335701⟩,
  ⟨4087136,4335491⟩,
  ⟨4086914,4335280⟩,
  ⟨4086692,4335070⟩,
  ⟨4086470,4334859⟩,
  ⟨4086248,4334649⟩,
  ⟨4086026,4334439⟩,
  ⟨4085805,4334229⟩,
  ⟨4085583,4334019⟩,
  ⟨4085362,4333809⟩,
  ⟨4085141,4333599⟩,
  ⟨4084920,4333389⟩,
  ⟨4084698,4333180⟩,
  ⟨4084477,4332970⟩,
  ⟨4084257,4332761⟩,
  ⟨4084036,4332551⟩,
  ⟨4083815,4332342⟩,
  ⟨4083594,4332133⟩,
  ⟨4083374,4331924⟩,
  ⟨4083153,4331715⟩,
  ⟨4082933,4331506⟩,
  ⟨4082713,4331297⟩,
  ⟨4082493,4331088⟩,
  ⟨4082273,4330880⟩
]

theorem screenA109300Block02080_02112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02080 screenA109300Boundary02112 screenA109300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2080 screenA109300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02112_02144 : List CellEndpoint := [
  ⟨4082053,4330671⟩,
  ⟨4081833,4330463⟩,
  ⟨4081613,4330254⟩,
  ⟨4081393,4330046⟩,
  ⟨4081174,4329838⟩,
  ⟨4080954,4329630⟩,
  ⟨4080735,4329422⟩,
  ⟨4080516,4329214⟩,
  ⟨4080296,4329006⟩,
  ⟨4080077,4328798⟩,
  ⟨4079858,4328591⟩,
  ⟨4079639,4328383⟩,
  ⟨4079420,4328176⟩,
  ⟨4079202,4327968⟩,
  ⟨4078983,4327761⟩,
  ⟨4078764,4327554⟩,
  ⟨4078546,4327347⟩,
  ⟨4078327,4327140⟩,
  ⟨4078109,4326933⟩,
  ⟨4077891,4326726⟩,
  ⟨4077673,4326519⟩,
  ⟨4077455,4326312⟩,
  ⟨4077237,4326106⟩,
  ⟨4077019,4325899⟩,
  ⟨4076801,4325693⟩,
  ⟨4076584,4325486⟩,
  ⟨4076366,4325280⟩,
  ⟨4076149,4325074⟩,
  ⟨4075931,4324868⟩,
  ⟨4075714,4324662⟩,
  ⟨4075497,4324456⟩,
  ⟨4075280,4324250⟩
]

theorem screenA109300Block02112_02144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02112 screenA109300Boundary02144 screenA109300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2112 screenA109300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02144_02176 : List CellEndpoint := [
  ⟨4075063,4324045⟩,
  ⟨4074846,4323839⟩,
  ⟨4074629,4323633⟩,
  ⟨4074412,4323428⟩,
  ⟨4074195,4323223⟩,
  ⟨4073979,4323017⟩,
  ⟨4073762,4322812⟩,
  ⟨4073546,4322607⟩,
  ⟨4073330,4322402⟩,
  ⟨4073113,4322197⟩,
  ⟨4072897,4321992⟩,
  ⟨4072681,4321787⟩,
  ⟨4072465,4321583⟩,
  ⟨4072249,4321378⟩,
  ⟨4072034,4321174⟩,
  ⟨4071818,4320969⟩,
  ⟨4071602,4320765⟩,
  ⟨4071387,4320561⟩,
  ⟨4071172,4320356⟩,
  ⟨4070956,4320152⟩,
  ⟨4070741,4319948⟩,
  ⟨4070526,4319744⟩,
  ⟨4070311,4319541⟩,
  ⟨4070096,4319337⟩,
  ⟨4069881,4319133⟩,
  ⟨4069666,4318930⟩,
  ⟨4069451,4318726⟩,
  ⟨4069237,4318523⟩,
  ⟨4069022,4318319⟩,
  ⟨4068808,4318116⟩,
  ⟨4068594,4317913⟩,
  ⟨4068379,4317710⟩
]

theorem screenA109300Block02144_02176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02144 screenA109300Boundary02176 screenA109300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2144 screenA109300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02176_02208 : List CellEndpoint := [
  ⟨4068165,4317507⟩,
  ⟨4067951,4317304⟩,
  ⟨4067737,4317101⟩,
  ⟨4067523,4316899⟩,
  ⟨4067309,4316696⟩,
  ⟨4067096,4316493⟩,
  ⟨4066882,4316291⟩,
  ⟨4066669,4316089⟩,
  ⟨4066455,4315886⟩,
  ⟨4066242,4315684⟩,
  ⟨4066028,4315482⟩,
  ⟨4065815,4315280⟩,
  ⟨4065602,4315078⟩,
  ⟨4065389,4314876⟩,
  ⟨4065176,4314674⟩,
  ⟨4064963,4314472⟩,
  ⟨4064751,4314271⟩,
  ⟨4064538,4314069⟩,
  ⟨4064325,4313868⟩,
  ⟨4064113,4313666⟩,
  ⟨4063900,4313465⟩,
  ⟨4063688,4313264⟩,
  ⟨4063476,4313063⟩,
  ⟨4063264,4312862⟩,
  ⟨4063052,4312661⟩,
  ⟨4062840,4312460⟩,
  ⟨4062628,4312259⟩,
  ⟨4062416,4312058⟩,
  ⟨4062204,4311858⟩,
  ⟨4061993,4311657⟩,
  ⟨4061781,4311457⟩,
  ⟨4061570,4311256⟩
]

theorem screenA109300Block02176_02208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02176 screenA109300Boundary02208 screenA109300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2176 screenA109300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02208_02240 : List CellEndpoint := [
  ⟨4061358,4311056⟩,
  ⟨4061147,4310856⟩,
  ⟨4060936,4310656⟩,
  ⟨4060725,4310456⟩,
  ⟨4060514,4310256⟩,
  ⟨4060303,4310056⟩,
  ⟨4060092,4309856⟩,
  ⟨4059881,4309656⟩,
  ⟨4059670,4309456⟩,
  ⟨4059460,4309257⟩,
  ⟨4059249,4309057⟩,
  ⟨4059039,4308858⟩,
  ⟨4058828,4308659⟩,
  ⟨4058618,4308459⟩,
  ⟨4058408,4308260⟩,
  ⟨4058198,4308061⟩,
  ⟨4057988,4307862⟩,
  ⟨4057778,4307663⟩,
  ⟨4057568,4307464⟩,
  ⟨4057358,4307266⟩,
  ⟨4057149,4307067⟩,
  ⟨4056939,4306868⟩,
  ⟨4056729,4306670⟩,
  ⟨4056520,4306471⟩,
  ⟨4056311,4306273⟩,
  ⟨4056101,4306075⟩,
  ⟨4055892,4305877⟩,
  ⟨4055683,4305679⟩,
  ⟨4055474,4305481⟩,
  ⟨4055265,4305283⟩,
  ⟨4055056,4305085⟩,
  ⟨4054848,4304887⟩
]

theorem screenA109300Block02208_02240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02208 screenA109300Boundary02240 screenA109300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2208 screenA109300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02240_02272 : List CellEndpoint := [
  ⟨4054639,4304689⟩,
  ⟨4054430,4304492⟩,
  ⟨4054222,4304294⟩,
  ⟨4054013,4304097⟩,
  ⟨4053805,4303899⟩,
  ⟨4053597,4303702⟩,
  ⟨4053389,4303505⟩,
  ⟨4053181,4303307⟩,
  ⟨4052973,4303110⟩,
  ⟨4052765,4302913⟩,
  ⟨4052557,4302716⟩,
  ⟨4052349,4302520⟩,
  ⟨4052141,4302323⟩,
  ⟨4051934,4302126⟩,
  ⟨4051726,4301930⟩,
  ⟨4051519,4301733⟩,
  ⟨4051311,4301537⟩,
  ⟨4051104,4301340⟩,
  ⟨4050897,4301144⟩,
  ⟨4050690,4300948⟩,
  ⟨4050483,4300752⟩,
  ⟨4050276,4300556⟩,
  ⟨4050069,4300360⟩,
  ⟨4049862,4300164⟩,
  ⟨4049656,4299968⟩,
  ⟨4049449,4299772⟩,
  ⟨4049243,4299577⟩,
  ⟨4049036,4299381⟩,
  ⟨4048830,4299185⟩,
  ⟨4048623,4298990⟩,
  ⟨4048417,4298795⟩,
  ⟨4048211,4298599⟩
]

theorem screenA109300Block02240_02272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02240 screenA109300Boundary02272 screenA109300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2240 screenA109300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02272_02304 : List CellEndpoint := [
  ⟨4048005,4298404⟩,
  ⟨4047799,4298209⟩,
  ⟨4047593,4298014⟩,
  ⟨4047387,4297819⟩,
  ⟨4047182,4297624⟩,
  ⟨4046976,4297429⟩,
  ⟨4046771,4297235⟩,
  ⟨4046565,4297040⟩,
  ⟨4046360,4296846⟩,
  ⟨4046154,4296651⟩,
  ⟨4045949,4296457⟩,
  ⟨4045744,4296262⟩,
  ⟨4045539,4296068⟩,
  ⟨4045334,4295874⟩,
  ⟨4045129,4295680⟩,
  ⟨4044924,4295486⟩,
  ⟨4044719,4295292⟩,
  ⟨4044515,4295098⟩,
  ⟨4044310,4294904⟩,
  ⟨4044106,4294710⟩,
  ⟨4043901,4294517⟩,
  ⟨4043697,4294323⟩,
  ⟨4043493,4294130⟩,
  ⟨4043288,4293936⟩,
  ⟨4043084,4293743⟩,
  ⟨4042880,4293550⟩,
  ⟨4042676,4293356⟩,
  ⟨4042473,4293163⟩,
  ⟨4042269,4292970⟩,
  ⟨4042065,4292777⟩,
  ⟨4041861,4292585⟩,
  ⟨4041658,4292392⟩
]

theorem screenA109300Block02272_02304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02272 screenA109300Boundary02304 screenA109300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2272 screenA109300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02304_02336 : List CellEndpoint := [
  ⟨4041454,4292199⟩,
  ⟨4041251,4292006⟩,
  ⟨4041048,4291814⟩,
  ⟨4040844,4291621⟩,
  ⟨4040641,4291429⟩,
  ⟨4040438,4291236⟩,
  ⟨4040235,4291044⟩,
  ⟨4040032,4290852⟩,
  ⟨4039829,4290660⟩,
  ⟨4039627,4290468⟩,
  ⟨4039424,4290276⟩,
  ⟨4039221,4290084⟩,
  ⟨4039019,4289892⟩,
  ⟨4038816,4289700⟩,
  ⟨4038614,4289509⟩,
  ⟨4038412,4289317⟩,
  ⟨4038209,4289126⟩,
  ⟨4038007,4288934⟩,
  ⟨4037805,4288743⟩,
  ⟨4037603,4288551⟩,
  ⟨4037401,4288360⟩,
  ⟨4037200,4288169⟩,
  ⟨4036998,4287978⟩,
  ⟨4036796,4287787⟩,
  ⟨4036595,4287596⟩,
  ⟨4036393,4287405⟩,
  ⟨4036192,4287214⟩,
  ⟨4035990,4287024⟩,
  ⟨4035789,4286833⟩,
  ⟨4035588,4286643⟩,
  ⟨4035387,4286452⟩,
  ⟨4035186,4286262⟩
]

theorem screenA109300Block02304_02336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02304 screenA109300Boundary02336 screenA109300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2304 screenA109300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02336_02368 : List CellEndpoint := [
  ⟨4034985,4286071⟩,
  ⟨4034784,4285881⟩,
  ⟨4034583,4285691⟩,
  ⟨4034382,4285501⟩,
  ⟨4034181,4285311⟩,
  ⟨4033981,4285121⟩,
  ⟨4033780,4284931⟩,
  ⟨4033580,4284741⟩,
  ⟨4033379,4284551⟩,
  ⟨4033179,4284362⟩,
  ⟨4032979,4284172⟩,
  ⟨4032779,4283982⟩,
  ⟨4032579,4283793⟩,
  ⟨4032379,4283604⟩,
  ⟨4032179,4283414⟩,
  ⟨4031979,4283225⟩,
  ⟨4031779,4283036⟩,
  ⟨4031580,4282847⟩,
  ⟨4031380,4282658⟩,
  ⟨4031180,4282469⟩,
  ⟨4030981,4282280⟩,
  ⟨4030782,4282091⟩,
  ⟨4030582,4281902⟩,
  ⟨4030383,4281714⟩,
  ⟨4030184,4281525⟩,
  ⟨4029985,4281337⟩,
  ⟨4029786,4281148⟩,
  ⟨4029587,4280960⟩,
  ⟨4029388,4280772⟩,
  ⟨4029189,4280583⟩,
  ⟨4028991,4280395⟩,
  ⟨4028792,4280207⟩
]

theorem screenA109300Block02336_02368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02336 screenA109300Boundary02368 screenA109300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2336 screenA109300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02368_02400 : List CellEndpoint := [
  ⟨4028593,4280019⟩,
  ⟨4028395,4279831⟩,
  ⟨4028197,4279643⟩,
  ⟨4027998,4279456⟩,
  ⟨4027800,4279268⟩,
  ⟨4027602,4279080⟩,
  ⟨4027404,4278893⟩,
  ⟨4027206,4278705⟩,
  ⟨4027008,4278518⟩,
  ⟨4026810,4278330⟩,
  ⟨4026612,4278143⟩,
  ⟨4026414,4277956⟩,
  ⟨4026217,4277769⟩,
  ⟨4026019,4277582⟩,
  ⟨4025822,4277395⟩,
  ⟨4025624,4277208⟩,
  ⟨4025427,4277021⟩,
  ⟨4025230,4276834⟩,
  ⟨4025032,4276647⟩,
  ⟨4024835,4276461⟩,
  ⟨4024638,4276274⟩,
  ⟨4024441,4276087⟩,
  ⟨4024244,4275901⟩,
  ⟨4024047,4275715⟩,
  ⟨4023851,4275528⟩,
  ⟨4023654,4275342⟩,
  ⟨4023457,4275156⟩,
  ⟨4023261,4274970⟩,
  ⟨4023064,4274784⟩,
  ⟨4022868,4274598⟩,
  ⟨4022672,4274412⟩,
  ⟨4022475,4274226⟩
]

theorem screenA109300Block02368_02400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02368 screenA109300Boundary02400 screenA109300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2368 screenA109300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02400_02432 : List CellEndpoint := [
  ⟨4022279,4274041⟩,
  ⟨4022083,4273855⟩,
  ⟨4021887,4273669⟩,
  ⟨4021691,4273484⟩,
  ⟨4021495,4273298⟩,
  ⟨4021299,4273113⟩,
  ⟨4021104,4272928⟩,
  ⟨4020908,4272742⟩,
  ⟨4020712,4272557⟩,
  ⟨4020517,4272372⟩,
  ⟨4020321,4272187⟩,
  ⟨4020126,4272002⟩,
  ⟨4019931,4271817⟩,
  ⟨4019736,4271632⟩,
  ⟨4019540,4271448⟩,
  ⟨4019345,4271263⟩,
  ⟨4019150,4271078⟩,
  ⟨4018955,4270894⟩,
  ⟨4018760,4270709⟩,
  ⟨4018566,4270525⟩,
  ⟨4018371,4270340⟩,
  ⟨4018176,4270156⟩,
  ⟨4017982,4269972⟩,
  ⟨4017787,4269788⟩,
  ⟨4017593,4269604⟩,
  ⟨4017398,4269420⟩,
  ⟨4017204,4269236⟩,
  ⟨4017010,4269052⟩,
  ⟨4016816,4268868⟩,
  ⟨4016622,4268684⟩,
  ⟨4016428,4268501⟩,
  ⟨4016234,4268317⟩
]

theorem screenA109300Block02400_02432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02400 screenA109300Boundary02432 screenA109300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2400 screenA109300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02432_02464 : List CellEndpoint := [
  ⟨4016040,4268134⟩,
  ⟨4015846,4267950⟩,
  ⟨4015652,4267767⟩,
  ⟨4015459,4267583⟩,
  ⟨4015265,4267400⟩,
  ⟨4015071,4267217⟩,
  ⟨4014878,4267034⟩,
  ⟨4014685,4266851⟩,
  ⟨4014491,4266668⟩,
  ⟨4014298,4266485⟩,
  ⟨4014105,4266302⟩,
  ⟨4013912,4266119⟩,
  ⟨4013719,4265937⟩,
  ⟨4013526,4265754⟩,
  ⟨4013333,4265571⟩,
  ⟨4013140,4265389⟩,
  ⟨4012947,4265206⟩,
  ⟨4012755,4265024⟩,
  ⟨4012562,4264842⟩,
  ⟨4012370,4264660⟩,
  ⟨4012177,4264477⟩,
  ⟨4011985,4264295⟩,
  ⟨4011793,4264113⟩,
  ⟨4011600,4263931⟩,
  ⟨4011408,4263749⟩,
  ⟨4011216,4263568⟩,
  ⟨4011024,4263386⟩,
  ⟨4010832,4263204⟩,
  ⟨4010640,4263022⟩,
  ⟨4010448,4262841⟩,
  ⟨4010256,4262659⟩,
  ⟨4010065,4262478⟩
]

theorem screenA109300Block02432_02464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02432 screenA109300Boundary02464 screenA109300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2432 screenA109300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02464_02496 : List CellEndpoint := [
  ⟨4009873,4262297⟩,
  ⟨4009682,4262115⟩,
  ⟨4009490,4261934⟩,
  ⟨4009299,4261753⟩,
  ⟨4009107,4261572⟩,
  ⟨4008916,4261391⟩,
  ⟨4008725,4261210⟩,
  ⟨4008534,4261029⟩,
  ⟨4008343,4260848⟩,
  ⟨4008152,4260667⟩,
  ⟨4007961,4260487⟩,
  ⟨4007770,4260306⟩,
  ⟨4007579,4260125⟩,
  ⟨4007388,4259945⟩,
  ⟨4007198,4259764⟩,
  ⟨4007007,4259584⟩,
  ⟨4006817,4259404⟩,
  ⟨4006626,4259224⟩,
  ⟨4006436,4259043⟩,
  ⟨4006246,4258863⟩,
  ⟨4006055,4258683⟩,
  ⟨4005865,4258503⟩,
  ⟨4005675,4258323⟩,
  ⟨4005485,4258143⟩,
  ⟨4005295,4257964⟩,
  ⟨4005105,4257784⟩,
  ⟨4004915,4257604⟩,
  ⟨4004726,4257425⟩,
  ⟨4004536,4257245⟩,
  ⟨4004346,4257066⟩,
  ⟨4004157,4256886⟩,
  ⟨4003967,4256707⟩
]

theorem screenA109300Block02464_02496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02464 screenA109300Boundary02496 screenA109300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2464 screenA109300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02496_02528 : List CellEndpoint := [
  ⟨4003778,4256528⟩,
  ⟨4003588,4256349⟩,
  ⟨4003399,4256169⟩,
  ⟨4003210,4255990⟩,
  ⟨4003021,4255811⟩,
  ⟨4002832,4255632⟩,
  ⟨4002643,4255454⟩,
  ⟨4002454,4255275⟩,
  ⟨4002265,4255096⟩,
  ⟨4002076,4254917⟩,
  ⟨4001887,4254739⟩,
  ⟨4001699,4254560⟩,
  ⟨4001510,4254382⟩,
  ⟨4001321,4254203⟩,
  ⟨4001133,4254025⟩,
  ⟨4000945,4253847⟩,
  ⟨4000756,4253668⟩,
  ⟨4000568,4253490⟩,
  ⟨4000380,4253312⟩,
  ⟨4000192,4253134⟩,
  ⟨4000003,4252956⟩,
  ⟨3999815,4252778⟩,
  ⟨3999628,4252600⟩,
  ⟨3999440,4252423⟩,
  ⟨3999252,4252245⟩,
  ⟨3999064,4252067⟩,
  ⟨3998876,4251890⟩,
  ⟨3998689,4251712⟩,
  ⟨3998501,4251535⟩,
  ⟨3998314,4251357⟩,
  ⟨3998126,4251180⟩,
  ⟨3997939,4251003⟩
]

theorem screenA109300Block02496_02528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02496 screenA109300Boundary02528 screenA109300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2496 screenA109300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02528_02560 : List CellEndpoint := [
  ⟨3997752,4250825⟩,
  ⟨3997565,4250648⟩,
  ⟨3997377,4250471⟩,
  ⟨3997190,4250294⟩,
  ⟨3997003,4250117⟩,
  ⟨3996816,4249940⟩,
  ⟨3996629,4249764⟩,
  ⟨3996443,4249587⟩,
  ⟨3996256,4249410⟩,
  ⟨3996069,4249233⟩,
  ⟨3995883,4249057⟩,
  ⟨3995696,4248880⟩,
  ⟨3995510,4248704⟩,
  ⟨3995323,4248527⟩,
  ⟨3995137,4248351⟩,
  ⟨3994950,4248175⟩,
  ⟨3994764,4247999⟩,
  ⟨3994578,4247823⟩,
  ⟨3994392,4247646⟩,
  ⟨3994206,4247470⟩,
  ⟨3994020,4247295⟩,
  ⟨3993834,4247119⟩,
  ⟨3993648,4246943⟩,
  ⟨3993462,4246767⟩,
  ⟨3993277,4246591⟩,
  ⟨3993091,4246416⟩,
  ⟨3992906,4246240⟩,
  ⟨3992720,4246065⟩,
  ⟨3992535,4245889⟩,
  ⟨3992349,4245714⟩,
  ⟨3992164,4245538⟩,
  ⟨3991979,4245363⟩
]

theorem screenA109300Block02528_02560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02528 screenA109300Boundary02560 screenA109300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2528 screenA109300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02048_02112 : List CellEndpoint := screenA109300Rows02048_02080++screenA109300Rows02080_02112
theorem screenA109300Block02048_02112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary02112 screenA109300Rows02048_02112 :=
  screenA109300Block02048_02080.append screenA109300Block02080_02112

def screenA109300Rows02112_02176 : List CellEndpoint := screenA109300Rows02112_02144++screenA109300Rows02144_02176
theorem screenA109300Block02112_02176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02112 screenA109300Boundary02176 screenA109300Rows02112_02176 :=
  screenA109300Block02112_02144.append screenA109300Block02144_02176

def screenA109300Rows02048_02176 : List CellEndpoint := screenA109300Rows02048_02112++screenA109300Rows02112_02176
theorem screenA109300Block02048_02176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary02176 screenA109300Rows02048_02176 :=
  screenA109300Block02048_02112.append screenA109300Block02112_02176

def screenA109300Rows02176_02240 : List CellEndpoint := screenA109300Rows02176_02208++screenA109300Rows02208_02240
theorem screenA109300Block02176_02240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02176 screenA109300Boundary02240 screenA109300Rows02176_02240 :=
  screenA109300Block02176_02208.append screenA109300Block02208_02240

def screenA109300Rows02240_02304 : List CellEndpoint := screenA109300Rows02240_02272++screenA109300Rows02272_02304
theorem screenA109300Block02240_02304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02240 screenA109300Boundary02304 screenA109300Rows02240_02304 :=
  screenA109300Block02240_02272.append screenA109300Block02272_02304

def screenA109300Rows02176_02304 : List CellEndpoint := screenA109300Rows02176_02240++screenA109300Rows02240_02304
theorem screenA109300Block02176_02304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02176 screenA109300Boundary02304 screenA109300Rows02176_02304 :=
  screenA109300Block02176_02240.append screenA109300Block02240_02304

def screenA109300Rows02048_02304 : List CellEndpoint := screenA109300Rows02048_02176++screenA109300Rows02176_02304
theorem screenA109300Block02048_02304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary02304 screenA109300Rows02048_02304 :=
  screenA109300Block02048_02176.append screenA109300Block02176_02304

def screenA109300Rows02304_02368 : List CellEndpoint := screenA109300Rows02304_02336++screenA109300Rows02336_02368
theorem screenA109300Block02304_02368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02304 screenA109300Boundary02368 screenA109300Rows02304_02368 :=
  screenA109300Block02304_02336.append screenA109300Block02336_02368

def screenA109300Rows02368_02432 : List CellEndpoint := screenA109300Rows02368_02400++screenA109300Rows02400_02432
theorem screenA109300Block02368_02432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02368 screenA109300Boundary02432 screenA109300Rows02368_02432 :=
  screenA109300Block02368_02400.append screenA109300Block02400_02432

def screenA109300Rows02304_02432 : List CellEndpoint := screenA109300Rows02304_02368++screenA109300Rows02368_02432
theorem screenA109300Block02304_02432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02304 screenA109300Boundary02432 screenA109300Rows02304_02432 :=
  screenA109300Block02304_02368.append screenA109300Block02368_02432

def screenA109300Rows02432_02496 : List CellEndpoint := screenA109300Rows02432_02464++screenA109300Rows02464_02496
theorem screenA109300Block02432_02496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02432 screenA109300Boundary02496 screenA109300Rows02432_02496 :=
  screenA109300Block02432_02464.append screenA109300Block02464_02496

def screenA109300Rows02496_02560 : List CellEndpoint := screenA109300Rows02496_02528++screenA109300Rows02528_02560
theorem screenA109300Block02496_02560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02496 screenA109300Boundary02560 screenA109300Rows02496_02560 :=
  screenA109300Block02496_02528.append screenA109300Block02528_02560

def screenA109300Rows02432_02560 : List CellEndpoint := screenA109300Rows02432_02496++screenA109300Rows02496_02560
theorem screenA109300Block02432_02560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02432 screenA109300Boundary02560 screenA109300Rows02432_02560 :=
  screenA109300Block02432_02496.append screenA109300Block02496_02560

def screenA109300Rows02304_02560 : List CellEndpoint := screenA109300Rows02304_02432++screenA109300Rows02432_02560
theorem screenA109300Block02304_02560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02304 screenA109300Boundary02560 screenA109300Rows02304_02560 :=
  screenA109300Block02304_02432.append screenA109300Block02432_02560

def screenA109300Rows02048_02560 : List CellEndpoint := screenA109300Rows02048_02304++screenA109300Rows02304_02560
theorem screenA109300Block02048_02560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary02560 screenA109300Rows02048_02560 :=
  screenA109300Block02048_02304.append screenA109300Block02304_02560

end V8.RealModel.ScreenGrid
