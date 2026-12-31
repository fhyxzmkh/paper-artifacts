import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows02048_02080 : List CellEndpoint := [
  ⟨4081541,4330193⟩,
  ⟨4081314,4329978⟩,
  ⟨4081088,4329763⟩,
  ⟨4080861,4329548⟩,
  ⟨4080635,4329334⟩,
  ⟨4080408,4329119⟩,
  ⟨4080182,4328904⟩,
  ⟨4079956,4328690⟩,
  ⟨4079730,4328476⟩,
  ⟨4079504,4328261⟩,
  ⟨4079278,4328047⟩,
  ⟨4079052,4327833⟩,
  ⟨4078826,4327619⟩,
  ⟨4078601,4327405⟩,
  ⟨4078375,4327192⟩,
  ⟨4078150,4326978⟩,
  ⟨4077925,4326764⟩,
  ⟨4077699,4326551⟩,
  ⟨4077474,4326338⟩,
  ⟨4077249,4326124⟩,
  ⟨4077024,4325911⟩,
  ⟨4076800,4325698⟩,
  ⟨4076575,4325485⟩,
  ⟨4076350,4325272⟩,
  ⟨4076126,4325059⟩,
  ⟨4075901,4324846⟩,
  ⟨4075677,4324634⟩,
  ⟨4075453,4324421⟩,
  ⟨4075229,4324209⟩,
  ⟨4075005,4323996⟩,
  ⟨4074781,4323784⟩,
  ⟨4074557,4323572⟩
]

theorem screenA102700Block02048_02080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02048 screenA102700Boundary02080 screenA102700Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2048 screenA102700Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02080_02112 : List CellEndpoint := [
  ⟨4074333,4323360⟩,
  ⟨4074110,4323148⟩,
  ⟨4073886,4322936⟩,
  ⟨4073663,4322724⟩,
  ⟨4073439,4322512⟩,
  ⟨4073216,4322301⟩,
  ⟨4072993,4322089⟩,
  ⟨4072770,4321878⟩,
  ⟨4072547,4321667⟩,
  ⟨4072324,4321455⟩,
  ⟨4072101,4321244⟩,
  ⟨4071878,4321033⟩,
  ⟨4071656,4320822⟩,
  ⟨4071433,4320611⟩,
  ⟨4071211,4320400⟩,
  ⟨4070989,4320190⟩,
  ⟨4070766,4319979⟩,
  ⟨4070544,4319769⟩,
  ⟨4070322,4319558⟩,
  ⟨4070100,4319348⟩,
  ⟨4069879,4319138⟩,
  ⟨4069657,4318927⟩,
  ⟨4069435,4318717⟩,
  ⟨4069214,4318507⟩,
  ⟨4068992,4318297⟩,
  ⟨4068771,4318088⟩,
  ⟨4068550,4317878⟩,
  ⟨4068328,4317668⟩,
  ⟨4068107,4317459⟩,
  ⟨4067886,4317249⟩,
  ⟨4067666,4317040⟩,
  ⟨4067445,4316831⟩
]

theorem screenA102700Block02080_02112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02080 screenA102700Boundary02112 screenA102700Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2080 screenA102700Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02112_02144 : List CellEndpoint := [
  ⟨4067224,4316622⟩,
  ⟨4067003,4316412⟩,
  ⟨4066783,4316204⟩,
  ⟨4066563,4315995⟩,
  ⟨4066342,4315786⟩,
  ⟨4066122,4315577⟩,
  ⟨4065902,4315368⟩,
  ⟨4065682,4315160⟩,
  ⟨4065462,4314951⟩,
  ⟨4065242,4314743⟩,
  ⟨4065022,4314535⟩,
  ⟨4064803,4314327⟩,
  ⟨4064583,4314119⟩,
  ⟨4064363,4313911⟩,
  ⟨4064144,4313703⟩,
  ⟨4063925,4313495⟩,
  ⟨4063706,4313287⟩,
  ⟨4063486,4313079⟩,
  ⟨4063267,4312872⟩,
  ⟨4063049,4312664⟩,
  ⟨4062830,4312457⟩,
  ⟨4062611,4312250⟩,
  ⟨4062392,4312042⟩,
  ⟨4062174,4311835⟩,
  ⟨4061955,4311628⟩,
  ⟨4061737,4311421⟩,
  ⟨4061519,4311214⟩,
  ⟨4061300,4311008⟩,
  ⟨4061082,4310801⟩,
  ⟨4060864,4310594⟩,
  ⟨4060646,4310388⟩,
  ⟨4060429,4310181⟩
]

theorem screenA102700Block02112_02144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02112 screenA102700Boundary02144 screenA102700Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2112 screenA102700Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02144_02176 : List CellEndpoint := [
  ⟨4060211,4309975⟩,
  ⟨4059993,4309769⟩,
  ⟨4059776,4309563⟩,
  ⟨4059558,4309357⟩,
  ⟨4059341,4309151⟩,
  ⟨4059123,4308945⟩,
  ⟨4058906,4308739⟩,
  ⟨4058689,4308533⟩,
  ⟨4058472,4308328⟩,
  ⟨4058255,4308122⟩,
  ⟨4058038,4307917⟩,
  ⟨4057822,4307711⟩,
  ⟨4057605,4307506⟩,
  ⟨4057388,4307301⟩,
  ⟨4057172,4307096⟩,
  ⟨4056956,4306891⟩,
  ⟨4056739,4306686⟩,
  ⟨4056523,4306481⟩,
  ⟨4056307,4306276⟩,
  ⟨4056091,4306071⟩,
  ⟨4055875,4305867⟩,
  ⟨4055659,4305662⟩,
  ⟨4055443,4305458⟩,
  ⟨4055228,4305253⟩,
  ⟨4055012,4305049⟩,
  ⟨4054797,4304845⟩,
  ⟨4054581,4304641⟩,
  ⟨4054366,4304437⟩,
  ⟨4054151,4304233⟩,
  ⟨4053935,4304029⟩,
  ⟨4053720,4303825⟩,
  ⟨4053505,4303622⟩
]

theorem screenA102700Block02144_02176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02144 screenA102700Boundary02176 screenA102700Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2144 screenA102700Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02176_02208 : List CellEndpoint := [
  ⟨4053291,4303418⟩,
  ⟨4053076,4303215⟩,
  ⟨4052861,4303011⟩,
  ⟨4052647,4302808⟩,
  ⟨4052432,4302605⟩,
  ⟨4052218,4302401⟩,
  ⟨4052003,4302198⟩,
  ⟨4051789,4301995⟩,
  ⟨4051575,4301792⟩,
  ⟨4051361,4301590⟩,
  ⟨4051147,4301387⟩,
  ⟨4050933,4301184⟩,
  ⟨4050719,4300982⟩,
  ⟨4050505,4300779⟩,
  ⟨4050292,4300577⟩,
  ⟨4050078,4300374⟩,
  ⟨4049865,4300172⟩,
  ⟨4049651,4299970⟩,
  ⟨4049438,4299768⟩,
  ⟨4049225,4299566⟩,
  ⟨4049012,4299364⟩,
  ⟨4048799,4299162⟩,
  ⟨4048586,4298961⟩,
  ⟨4048373,4298759⟩,
  ⟨4048160,4298557⟩,
  ⟨4047947,4298356⟩,
  ⟨4047735,4298154⟩,
  ⟨4047522,4297953⟩,
  ⟨4047310,4297752⟩,
  ⟨4047097,4297551⟩,
  ⟨4046885,4297350⟩,
  ⟨4046673,4297149⟩
]

theorem screenA102700Block02176_02208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02176 screenA102700Boundary02208 screenA102700Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2176 screenA102700Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02208_02240 : List CellEndpoint := [
  ⟨4046461,4296948⟩,
  ⟨4046249,4296747⟩,
  ⟨4046037,4296546⟩,
  ⟨4045825,4296346⟩,
  ⟨4045613,4296145⟩,
  ⟨4045402,4295944⟩,
  ⟨4045190,4295744⟩,
  ⟨4044979,4295544⟩,
  ⟨4044767,4295343⟩,
  ⟨4044556,4295143⟩,
  ⟨4044345,4294943⟩,
  ⟨4044134,4294743⟩,
  ⟨4043923,4294543⟩,
  ⟨4043712,4294343⟩,
  ⟨4043501,4294144⟩,
  ⟨4043290,4293944⟩,
  ⟨4043079,4293744⟩,
  ⟨4042869,4293545⟩,
  ⟨4042658,4293345⟩,
  ⟨4042448,4293146⟩,
  ⟨4042237,4292947⟩,
  ⟨4042027,4292748⟩,
  ⟨4041817,4292548⟩,
  ⟨4041607,4292349⟩,
  ⟨4041397,4292150⟩,
  ⟨4041187,4291952⟩,
  ⟨4040977,4291753⟩,
  ⟨4040767,4291554⟩,
  ⟨4040557,4291355⟩,
  ⟨4040348,4291157⟩,
  ⟨4040138,4290958⟩,
  ⟨4039929,4290760⟩
]

theorem screenA102700Block02208_02240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02208 screenA102700Boundary02240 screenA102700Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2208 screenA102700Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02240_02272 : List CellEndpoint := [
  ⟨4039719,4290562⟩,
  ⟨4039510,4290364⟩,
  ⟨4039301,4290165⟩,
  ⟨4039092,4289967⟩,
  ⟨4038883,4289769⟩,
  ⟨4038674,4289571⟩,
  ⟨4038465,4289374⟩,
  ⟨4038256,4289176⟩,
  ⟨4038047,4288978⟩,
  ⟨4037839,4288781⟩,
  ⟨4037630,4288583⟩,
  ⟨4037422,4288386⟩,
  ⟨4037213,4288188⟩,
  ⟨4037005,4287991⟩,
  ⟨4036797,4287794⟩,
  ⟨4036589,4287597⟩,
  ⟨4036381,4287400⟩,
  ⟨4036173,4287203⟩,
  ⟨4035965,4287006⟩,
  ⟨4035757,4286809⟩,
  ⟨4035549,4286612⟩,
  ⟨4035342,4286416⟩,
  ⟨4035134,4286219⟩,
  ⟨4034927,4286023⟩,
  ⟨4034719,4285826⟩,
  ⟨4034512,4285630⟩,
  ⟨4034305,4285434⟩,
  ⟨4034098,4285238⟩,
  ⟨4033891,4285042⟩,
  ⟨4033684,4284845⟩,
  ⟨4033477,4284650⟩,
  ⟨4033270,4284454⟩
]

theorem screenA102700Block02240_02272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02240 screenA102700Boundary02272 screenA102700Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2240 screenA102700Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02272_02304 : List CellEndpoint := [
  ⟨4033063,4284258⟩,
  ⟨4032857,4284062⟩,
  ⟨4032650,4283867⟩,
  ⟨4032444,4283671⟩,
  ⟨4032237,4283476⟩,
  ⟨4032031,4283280⟩,
  ⟨4031825,4283085⟩,
  ⟨4031618,4282890⟩,
  ⟨4031412,4282695⟩,
  ⟨4031206,4282499⟩,
  ⟨4031000,4282304⟩,
  ⟨4030795,4282110⟩,
  ⟨4030589,4281915⟩,
  ⟨4030383,4281720⟩,
  ⟨4030178,4281525⟩,
  ⟨4029972,4281331⟩,
  ⟨4029767,4281136⟩,
  ⟨4029561,4280942⟩,
  ⟨4029356,4280747⟩,
  ⟨4029151,4280553⟩,
  ⟨4028946,4280359⟩,
  ⟨4028741,4280165⟩,
  ⟨4028536,4279970⟩,
  ⟨4028331,4279776⟩,
  ⟨4028126,4279583⟩,
  ⟨4027921,4279389⟩,
  ⟨4027717,4279195⟩,
  ⟨4027512,4279001⟩,
  ⟨4027308,4278808⟩,
  ⟨4027103,4278614⟩,
  ⟨4026899,4278421⟩,
  ⟨4026695,4278227⟩
]

theorem screenA102700Block02272_02304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02272 screenA102700Boundary02304 screenA102700Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2272 screenA102700Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02304_02336 : List CellEndpoint := [
  ⟨4026491,4278034⟩,
  ⟨4026286,4277841⟩,
  ⟨4026082,4277648⟩,
  ⟨4025879,4277454⟩,
  ⟨4025675,4277261⟩,
  ⟨4025471,4277069⟩,
  ⟨4025267,4276876⟩,
  ⟨4025064,4276683⟩,
  ⟨4024860,4276490⟩,
  ⟨4024657,4276298⟩,
  ⟨4024453,4276105⟩,
  ⟨4024250,4275913⟩,
  ⟨4024047,4275720⟩,
  ⟨4023844,4275528⟩,
  ⟨4023641,4275336⟩,
  ⟨4023438,4275143⟩,
  ⟨4023235,4274951⟩,
  ⟨4023032,4274759⟩,
  ⟨4022829,4274567⟩,
  ⟨4022627,4274375⟩,
  ⟨4022424,4274184⟩,
  ⟨4022221,4273992⟩,
  ⟨4022019,4273800⟩,
  ⟨4021817,4273609⟩,
  ⟨4021614,4273417⟩,
  ⟨4021412,4273226⟩,
  ⟨4021210,4273034⟩,
  ⟨4021008,4272843⟩,
  ⟨4020806,4272652⟩,
  ⟨4020604,4272461⟩,
  ⟨4020402,4272270⟩,
  ⟨4020201,4272079⟩
]

theorem screenA102700Block02304_02336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02304 screenA102700Boundary02336 screenA102700Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2304 screenA102700Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02336_02368 : List CellEndpoint := [
  ⟨4019999,4271888⟩,
  ⟨4019797,4271697⟩,
  ⟨4019596,4271506⟩,
  ⟨4019394,4271315⟩,
  ⟨4019193,4271125⟩,
  ⟨4018992,4270934⟩,
  ⟨4018791,4270744⟩,
  ⟨4018590,4270553⟩,
  ⟨4018389,4270363⟩,
  ⟨4018188,4270173⟩,
  ⟨4017987,4269983⟩,
  ⟨4017786,4269793⟩,
  ⟨4017585,4269602⟩,
  ⟨4017384,4269413⟩,
  ⟨4017184,4269223⟩,
  ⟨4016983,4269033⟩,
  ⟨4016783,4268843⟩,
  ⟨4016583,4268653⟩,
  ⟨4016382,4268464⟩,
  ⟨4016182,4268274⟩,
  ⟨4015982,4268085⟩,
  ⟨4015782,4267896⟩,
  ⟨4015582,4267706⟩,
  ⟨4015382,4267517⟩,
  ⟨4015182,4267328⟩,
  ⟨4014982,4267139⟩,
  ⟨4014783,4266950⟩,
  ⟨4014583,4266761⟩,
  ⟨4014384,4266572⟩,
  ⟨4014184,4266383⟩,
  ⟨4013985,4266194⟩,
  ⟨4013786,4266006⟩
]

theorem screenA102700Block02336_02368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02336 screenA102700Boundary02368 screenA102700Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2336 screenA102700Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02368_02400 : List CellEndpoint := [
  ⟨4013586,4265817⟩,
  ⟨4013387,4265629⟩,
  ⟨4013188,4265440⟩,
  ⟨4012989,4265252⟩,
  ⟨4012790,4265064⟩,
  ⟨4012591,4264875⟩,
  ⟨4012393,4264687⟩,
  ⟨4012194,4264499⟩,
  ⟨4011995,4264311⟩,
  ⟨4011797,4264123⟩,
  ⟨4011598,4263935⟩,
  ⟨4011400,4263748⟩,
  ⟨4011202,4263560⟩,
  ⟨4011003,4263372⟩,
  ⟨4010805,4263185⟩,
  ⟨4010607,4262997⟩,
  ⟨4010409,4262810⟩,
  ⟨4010211,4262622⟩,
  ⟨4010013,4262435⟩,
  ⟨4009815,4262248⟩,
  ⟨4009618,4262061⟩,
  ⟨4009420,4261874⟩,
  ⟨4009222,4261687⟩,
  ⟨4009025,4261500⟩,
  ⟨4008828,4261313⟩,
  ⟨4008630,4261126⟩,
  ⟨4008433,4260939⟩,
  ⟨4008236,4260753⟩,
  ⟨4008039,4260566⟩,
  ⟨4007841,4260380⟩,
  ⟨4007644,4260193⟩,
  ⟨4007448,4260007⟩
]

theorem screenA102700Block02368_02400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02368 screenA102700Boundary02400 screenA102700Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2368 screenA102700Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02400_02432 : List CellEndpoint := [
  ⟨4007251,4259820⟩,
  ⟨4007054,4259634⟩,
  ⟨4006857,4259448⟩,
  ⟨4006661,4259262⟩,
  ⟨4006464,4259076⟩,
  ⟨4006268,4258890⟩,
  ⟨4006071,4258704⟩,
  ⟨4005875,4258518⟩,
  ⟨4005679,4258333⟩,
  ⟨4005482,4258147⟩,
  ⟨4005286,4257961⟩,
  ⟨4005090,4257776⟩,
  ⟨4004894,4257590⟩,
  ⟨4004698,4257405⟩,
  ⟨4004503,4257220⟩,
  ⟨4004307,4257034⟩,
  ⟨4004111,4256849⟩,
  ⟨4003916,4256664⟩,
  ⟨4003720,4256479⟩,
  ⟨4003525,4256294⟩,
  ⟨4003329,4256109⟩,
  ⟨4003134,4255924⟩,
  ⟨4002939,4255739⟩,
  ⟨4002743,4255555⟩,
  ⟨4002548,4255370⟩,
  ⟨4002353,4255186⟩,
  ⟨4002158,4255001⟩,
  ⟨4001963,4254817⟩,
  ⟨4001769,4254632⟩,
  ⟨4001574,4254448⟩,
  ⟨4001379,4254264⟩,
  ⟨4001185,4254080⟩
]

theorem screenA102700Block02400_02432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02400 screenA102700Boundary02432 screenA102700Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2400 screenA102700Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02432_02464 : List CellEndpoint := [
  ⟨4000990,4253896⟩,
  ⟨4000796,4253711⟩,
  ⟨4000601,4253528⟩,
  ⟨4000407,4253344⟩,
  ⟨4000213,4253160⟩,
  ⟨4000019,4252976⟩,
  ⟨3999824,4252792⟩,
  ⟨3999630,4252609⟩,
  ⟨3999436,4252425⟩,
  ⟨3999243,4252242⟩,
  ⟨3999049,4252058⟩,
  ⟨3998855,4251875⟩,
  ⟨3998661,4251692⟩,
  ⟨3998468,4251509⟩,
  ⟨3998274,4251325⟩,
  ⟨3998081,4251142⟩,
  ⟨3997887,4250959⟩,
  ⟨3997694,4250777⟩,
  ⟨3997501,4250594⟩,
  ⟨3997308,4250411⟩,
  ⟨3997114,4250228⟩,
  ⟨3996921,4250045⟩,
  ⟨3996728,4249863⟩,
  ⟨3996536,4249680⟩,
  ⟨3996343,4249498⟩,
  ⟨3996150,4249316⟩,
  ⟨3995957,4249133⟩,
  ⟨3995765,4248951⟩,
  ⟨3995572,4248769⟩,
  ⟨3995380,4248587⟩,
  ⟨3995187,4248405⟩,
  ⟨3994995,4248223⟩
]

theorem screenA102700Block02432_02464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02432 screenA102700Boundary02464 screenA102700Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2432 screenA102700Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02464_02496 : List CellEndpoint := [
  ⟨3994803,4248041⟩,
  ⟨3994610,4247859⟩,
  ⟨3994418,4247677⟩,
  ⟨3994226,4247495⟩,
  ⟨3994034,4247314⟩,
  ⟨3993842,4247132⟩,
  ⟨3993650,4246951⟩,
  ⟨3993459,4246769⟩,
  ⟨3993267,4246588⟩,
  ⟨3993075,4246406⟩,
  ⟨3992884,4246225⟩,
  ⟨3992692,4246044⟩,
  ⟨3992501,4245863⟩,
  ⟨3992309,4245682⟩,
  ⟨3992118,4245501⟩,
  ⟨3991927,4245320⟩,
  ⟨3991736,4245139⟩,
  ⟨3991545,4244958⟩,
  ⟨3991354,4244777⟩,
  ⟨3991163,4244597⟩,
  ⟨3990972,4244416⟩,
  ⟨3990781,4244236⟩,
  ⟨3990590,4244055⟩,
  ⟨3990399,4243875⟩,
  ⟨3990209,4243694⟩,
  ⟨3990018,4243514⟩,
  ⟨3989828,4243334⟩,
  ⟨3989637,4243154⟩,
  ⟨3989447,4242974⟩,
  ⟨3989257,4242794⟩,
  ⟨3989067,4242614⟩,
  ⟨3988876,4242434⟩
]

theorem screenA102700Block02464_02496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02464 screenA102700Boundary02496 screenA102700Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2464 screenA102700Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02496_02528 : List CellEndpoint := [
  ⟨3988686,4242254⟩,
  ⟨3988496,4242074⟩,
  ⟨3988306,4241895⟩,
  ⟨3988117,4241715⟩,
  ⟨3987927,4241536⟩,
  ⟨3987737,4241356⟩,
  ⟨3987547,4241177⟩,
  ⟨3987358,4240997⟩,
  ⟨3987168,4240818⟩,
  ⟨3986979,4240639⟩,
  ⟨3986789,4240460⟩,
  ⟨3986600,4240281⟩,
  ⟨3986411,4240101⟩,
  ⟨3986222,4239923⟩,
  ⟨3986033,4239744⟩,
  ⟨3985843,4239565⟩,
  ⟨3985654,4239386⟩,
  ⟨3985466,4239207⟩,
  ⟨3985277,4239029⟩,
  ⟨3985088,4238850⟩,
  ⟨3984899,4238672⟩,
  ⟨3984711,4238493⟩,
  ⟨3984522,4238315⟩,
  ⟨3984333,4238136⟩,
  ⟨3984145,4237958⟩,
  ⟨3983957,4237780⟩,
  ⟨3983768,4237602⟩,
  ⟨3983580,4237424⟩,
  ⟨3983392,4237246⟩,
  ⟨3983204,4237068⟩,
  ⟨3983016,4236890⟩,
  ⟨3982828,4236712⟩
]

theorem screenA102700Block02496_02528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02496 screenA102700Boundary02528 screenA102700Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2496 screenA102700Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02528_02560 : List CellEndpoint := [
  ⟨3982640,4236534⟩,
  ⟨3982452,4236357⟩,
  ⟨3982264,4236179⟩,
  ⟨3982076,4236001⟩,
  ⟨3981889,4235824⟩,
  ⟨3981701,4235646⟩,
  ⟨3981514,4235469⟩,
  ⟨3981326,4235292⟩,
  ⟨3981139,4235115⟩,
  ⟨3980951,4234937⟩,
  ⟨3980764,4234760⟩,
  ⟨3980577,4234583⟩,
  ⟨3980390,4234406⟩,
  ⟨3980203,4234229⟩,
  ⟨3980016,4234052⟩,
  ⟨3979829,4233876⟩,
  ⟨3979642,4233699⟩,
  ⟨3979455,4233522⟩,
  ⟨3979268,4233346⟩,
  ⟨3979082,4233169⟩,
  ⟨3978895,4232993⟩,
  ⟨3978709,4232816⟩,
  ⟨3978522,4232640⟩,
  ⟨3978336,4232463⟩,
  ⟨3978149,4232287⟩,
  ⟨3977963,4232111⟩,
  ⟨3977777,4231935⟩,
  ⟨3977591,4231759⟩,
  ⟨3977405,4231583⟩,
  ⟨3977219,4231407⟩,
  ⟨3977033,4231231⟩,
  ⟨3976847,4231055⟩
]

theorem screenA102700Block02528_02560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02528 screenA102700Boundary02560 screenA102700Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2528 screenA102700Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02048_02112 : List CellEndpoint := screenA102700Rows02048_02080++screenA102700Rows02080_02112
theorem screenA102700Block02048_02112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02048 screenA102700Boundary02112 screenA102700Rows02048_02112 :=
  screenA102700Block02048_02080.append screenA102700Block02080_02112

def screenA102700Rows02112_02176 : List CellEndpoint := screenA102700Rows02112_02144++screenA102700Rows02144_02176
theorem screenA102700Block02112_02176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02112 screenA102700Boundary02176 screenA102700Rows02112_02176 :=
  screenA102700Block02112_02144.append screenA102700Block02144_02176

def screenA102700Rows02048_02176 : List CellEndpoint := screenA102700Rows02048_02112++screenA102700Rows02112_02176
theorem screenA102700Block02048_02176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02048 screenA102700Boundary02176 screenA102700Rows02048_02176 :=
  screenA102700Block02048_02112.append screenA102700Block02112_02176

def screenA102700Rows02176_02240 : List CellEndpoint := screenA102700Rows02176_02208++screenA102700Rows02208_02240
theorem screenA102700Block02176_02240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02176 screenA102700Boundary02240 screenA102700Rows02176_02240 :=
  screenA102700Block02176_02208.append screenA102700Block02208_02240

def screenA102700Rows02240_02304 : List CellEndpoint := screenA102700Rows02240_02272++screenA102700Rows02272_02304
theorem screenA102700Block02240_02304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02240 screenA102700Boundary02304 screenA102700Rows02240_02304 :=
  screenA102700Block02240_02272.append screenA102700Block02272_02304

def screenA102700Rows02176_02304 : List CellEndpoint := screenA102700Rows02176_02240++screenA102700Rows02240_02304
theorem screenA102700Block02176_02304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02176 screenA102700Boundary02304 screenA102700Rows02176_02304 :=
  screenA102700Block02176_02240.append screenA102700Block02240_02304

def screenA102700Rows02048_02304 : List CellEndpoint := screenA102700Rows02048_02176++screenA102700Rows02176_02304
theorem screenA102700Block02048_02304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02048 screenA102700Boundary02304 screenA102700Rows02048_02304 :=
  screenA102700Block02048_02176.append screenA102700Block02176_02304

def screenA102700Rows02304_02368 : List CellEndpoint := screenA102700Rows02304_02336++screenA102700Rows02336_02368
theorem screenA102700Block02304_02368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02304 screenA102700Boundary02368 screenA102700Rows02304_02368 :=
  screenA102700Block02304_02336.append screenA102700Block02336_02368

def screenA102700Rows02368_02432 : List CellEndpoint := screenA102700Rows02368_02400++screenA102700Rows02400_02432
theorem screenA102700Block02368_02432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02368 screenA102700Boundary02432 screenA102700Rows02368_02432 :=
  screenA102700Block02368_02400.append screenA102700Block02400_02432

def screenA102700Rows02304_02432 : List CellEndpoint := screenA102700Rows02304_02368++screenA102700Rows02368_02432
theorem screenA102700Block02304_02432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02304 screenA102700Boundary02432 screenA102700Rows02304_02432 :=
  screenA102700Block02304_02368.append screenA102700Block02368_02432

def screenA102700Rows02432_02496 : List CellEndpoint := screenA102700Rows02432_02464++screenA102700Rows02464_02496
theorem screenA102700Block02432_02496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02432 screenA102700Boundary02496 screenA102700Rows02432_02496 :=
  screenA102700Block02432_02464.append screenA102700Block02464_02496

def screenA102700Rows02496_02560 : List CellEndpoint := screenA102700Rows02496_02528++screenA102700Rows02528_02560
theorem screenA102700Block02496_02560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02496 screenA102700Boundary02560 screenA102700Rows02496_02560 :=
  screenA102700Block02496_02528.append screenA102700Block02528_02560

def screenA102700Rows02432_02560 : List CellEndpoint := screenA102700Rows02432_02496++screenA102700Rows02496_02560
theorem screenA102700Block02432_02560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02432 screenA102700Boundary02560 screenA102700Rows02432_02560 :=
  screenA102700Block02432_02496.append screenA102700Block02496_02560

def screenA102700Rows02304_02560 : List CellEndpoint := screenA102700Rows02304_02432++screenA102700Rows02432_02560
theorem screenA102700Block02304_02560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02304 screenA102700Boundary02560 screenA102700Rows02304_02560 :=
  screenA102700Block02304_02432.append screenA102700Block02432_02560

def screenA102700Rows02048_02560 : List CellEndpoint := screenA102700Rows02048_02304++screenA102700Rows02304_02560
theorem screenA102700Block02048_02560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02048 screenA102700Boundary02560 screenA102700Rows02048_02560 :=
  screenA102700Block02048_02304.append screenA102700Block02304_02560

end V8.RealModel.ScreenGrid
