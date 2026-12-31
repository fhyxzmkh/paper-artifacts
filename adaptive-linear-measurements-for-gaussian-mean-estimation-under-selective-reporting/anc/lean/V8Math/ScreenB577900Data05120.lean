import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows05120_05152 : List CellEndpoint := [
  ⟨4080691,4329264⟩,
  ⟨4080601,4329178⟩,
  ⟨4080510,4329092⟩,
  ⟨4080419,4329006⟩,
  ⟨4080328,4328920⟩,
  ⟨4080238,4328834⟩,
  ⟨4080147,4328748⟩,
  ⟨4080056,4328662⟩,
  ⟨4079966,4328576⟩,
  ⟨4079875,4328490⟩,
  ⟨4079784,4328404⟩,
  ⟨4079694,4328318⟩,
  ⟨4079603,4328232⟩,
  ⟨4079512,4328147⟩,
  ⟨4079422,4328061⟩,
  ⟨4079331,4327975⟩,
  ⟨4079241,4327889⟩,
  ⟨4079150,4327803⟩,
  ⟨4079060,4327718⟩,
  ⟨4078969,4327632⟩,
  ⟨4078879,4327546⟩,
  ⟨4078788,4327460⟩,
  ⟨4078698,4327375⟩,
  ⟨4078608,4327289⟩,
  ⟨4078517,4327203⟩,
  ⟨4078427,4327118⟩,
  ⟨4078336,4327032⟩,
  ⟨4078246,4326946⟩,
  ⟨4078156,4326861⟩,
  ⟨4078065,4326775⟩,
  ⟨4077975,4326690⟩,
  ⟨4077885,4326604⟩
]

theorem screenB577900Block05120_05152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary05152 screenB577900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5120 screenB577900Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05152_05184 : List CellEndpoint := [
  ⟨4077794,4326518⟩,
  ⟨4077704,4326433⟩,
  ⟨4077614,4326347⟩,
  ⟨4077524,4326262⟩,
  ⟨4077433,4326176⟩,
  ⟨4077343,4326091⟩,
  ⟨4077253,4326005⟩,
  ⟨4077163,4325920⟩,
  ⟨4077073,4325835⟩,
  ⟨4076983,4325749⟩,
  ⟨4076892,4325664⟩,
  ⟨4076802,4325578⟩,
  ⟨4076712,4325493⟩,
  ⟨4076622,4325408⟩,
  ⟨4076532,4325322⟩,
  ⟨4076442,4325237⟩,
  ⟨4076352,4325152⟩,
  ⟨4076262,4325066⟩,
  ⟨4076172,4324981⟩,
  ⟨4076082,4324896⟩,
  ⟨4075992,4324810⟩,
  ⟨4075902,4324725⟩,
  ⟨4075812,4324640⟩,
  ⟨4075722,4324555⟩,
  ⟨4075632,4324470⟩,
  ⟨4075542,4324384⟩,
  ⟨4075452,4324299⟩,
  ⟨4075363,4324214⟩,
  ⟨4075273,4324129⟩,
  ⟨4075183,4324044⟩,
  ⟨4075093,4323959⟩,
  ⟨4075003,4323874⟩
]

theorem screenB577900Block05152_05184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05152 screenB577900Boundary05184 screenB577900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5152 screenB577900Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05184_05216 : List CellEndpoint := [
  ⟨4074914,4323789⟩,
  ⟨4074824,4323704⟩,
  ⟨4074734,4323618⟩,
  ⟨4074644,4323533⟩,
  ⟨4074555,4323448⟩,
  ⟨4074465,4323363⟩,
  ⟨4074375,4323278⟩,
  ⟨4074285,4323193⟩,
  ⟨4074196,4323108⟩,
  ⟨4074106,4323024⟩,
  ⟨4074017,4322939⟩,
  ⟨4073927,4322854⟩,
  ⟨4073837,4322769⟩,
  ⟨4073748,4322684⟩,
  ⟨4073658,4322599⟩,
  ⟨4073569,4322514⟩,
  ⟨4073479,4322429⟩,
  ⟨4073390,4322345⟩,
  ⟨4073300,4322260⟩,
  ⟨4073211,4322175⟩,
  ⟨4073121,4322090⟩,
  ⟨4073032,4322005⟩,
  ⟨4072942,4321921⟩,
  ⟨4072853,4321836⟩,
  ⟨4072763,4321751⟩,
  ⟨4072674,4321666⟩,
  ⟨4072585,4321582⟩,
  ⟨4072495,4321497⟩,
  ⟨4072406,4321412⟩,
  ⟨4072316,4321328⟩,
  ⟨4072227,4321243⟩,
  ⟨4072138,4321159⟩
]

theorem screenB577900Block05184_05216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05184 screenB577900Boundary05216 screenB577900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5184 screenB577900Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05216_05248 : List CellEndpoint := [
  ⟨4072049,4321074⟩,
  ⟨4071959,4320989⟩,
  ⟨4071870,4320905⟩,
  ⟨4071781,4320820⟩,
  ⟨4071692,4320736⟩,
  ⟨4071602,4320651⟩,
  ⟨4071513,4320567⟩,
  ⟨4071424,4320482⟩,
  ⟨4071335,4320398⟩,
  ⟨4071246,4320313⟩,
  ⟨4071156,4320229⟩,
  ⟨4071067,4320144⟩,
  ⟨4070978,4320060⟩,
  ⟨4070889,4319975⟩,
  ⟨4070800,4319891⟩,
  ⟨4070711,4319807⟩,
  ⟨4070622,4319722⟩,
  ⟨4070533,4319638⟩,
  ⟨4070444,4319554⟩,
  ⟨4070355,4319469⟩,
  ⟨4070266,4319385⟩,
  ⟨4070177,4319301⟩,
  ⟨4070088,4319216⟩,
  ⟨4069999,4319132⟩,
  ⟨4069910,4319048⟩,
  ⟨4069821,4318964⟩,
  ⟨4069732,4318879⟩,
  ⟨4069643,4318795⟩,
  ⟨4069555,4318711⟩,
  ⟨4069466,4318627⟩,
  ⟨4069377,4318543⟩,
  ⟨4069288,4318459⟩
]

theorem screenB577900Block05216_05248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05216 screenB577900Boundary05248 screenB577900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5216 screenB577900Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05248_05280 : List CellEndpoint := [
  ⟨4069199,4318374⟩,
  ⟨4069110,4318290⟩,
  ⟨4069022,4318206⟩,
  ⟨4068933,4318122⟩,
  ⟨4068844,4318038⟩,
  ⟨4068755,4317954⟩,
  ⟨4068667,4317870⟩,
  ⟨4068578,4317786⟩,
  ⟨4068489,4317702⟩,
  ⟨4068401,4317618⟩,
  ⟨4068312,4317534⟩,
  ⟨4068223,4317450⟩,
  ⟨4068135,4317366⟩,
  ⟨4068046,4317282⟩,
  ⟨4067958,4317198⟩,
  ⟨4067869,4317114⟩,
  ⟨4067780,4317030⟩,
  ⟨4067692,4316946⟩,
  ⟨4067603,4316862⟩,
  ⟨4067515,4316779⟩,
  ⟨4067426,4316695⟩,
  ⟨4067338,4316611⟩,
  ⟨4067249,4316527⟩,
  ⟨4067161,4316443⟩,
  ⟨4067072,4316359⟩,
  ⟨4066984,4316276⟩,
  ⟨4066896,4316192⟩,
  ⟨4066807,4316108⟩,
  ⟨4066719,4316024⟩,
  ⟨4066630,4315941⟩,
  ⟨4066542,4315857⟩,
  ⟨4066454,4315773⟩
]

theorem screenB577900Block05248_05280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05248 screenB577900Boundary05280 screenB577900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5248 screenB577900Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05280_05312 : List CellEndpoint := [
  ⟨4066365,4315690⟩,
  ⟨4066277,4315606⟩,
  ⟨4066189,4315522⟩,
  ⟨4066101,4315439⟩,
  ⟨4066012,4315355⟩,
  ⟨4065924,4315272⟩,
  ⟨4065836,4315188⟩,
  ⟨4065748,4315104⟩,
  ⟨4065659,4315021⟩,
  ⟨4065571,4314937⟩,
  ⟨4065483,4314854⟩,
  ⟨4065395,4314770⟩,
  ⟨4065307,4314687⟩,
  ⟨4065219,4314603⟩,
  ⟨4065130,4314520⟩,
  ⟨4065042,4314436⟩,
  ⟨4064954,4314353⟩,
  ⟨4064866,4314269⟩,
  ⟨4064778,4314186⟩,
  ⟨4064690,4314103⟩,
  ⟨4064602,4314019⟩,
  ⟨4064514,4313936⟩,
  ⟨4064426,4313853⟩,
  ⟨4064338,4313769⟩,
  ⟨4064250,4313686⟩,
  ⟨4064162,4313603⟩,
  ⟨4064074,4313519⟩,
  ⟨4063986,4313436⟩,
  ⟨4063898,4313353⟩,
  ⟨4063811,4313269⟩,
  ⟨4063723,4313186⟩,
  ⟨4063635,4313103⟩
]

theorem screenB577900Block05280_05312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05280 screenB577900Boundary05312 screenB577900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5280 screenB577900Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05312_05344 : List CellEndpoint := [
  ⟨4063547,4313020⟩,
  ⟨4063459,4312937⟩,
  ⟨4063371,4312853⟩,
  ⟨4063284,4312770⟩,
  ⟨4063196,4312687⟩,
  ⟨4063108,4312604⟩,
  ⟨4063020,4312521⟩,
  ⟨4062932,4312438⟩,
  ⟨4062845,4312355⟩,
  ⟨4062757,4312271⟩,
  ⟨4062669,4312188⟩,
  ⟨4062582,4312105⟩,
  ⟨4062494,4312022⟩,
  ⟨4062406,4311939⟩,
  ⟨4062319,4311856⟩,
  ⟨4062231,4311773⟩,
  ⟨4062143,4311690⟩,
  ⟨4062056,4311607⟩,
  ⟨4061968,4311524⟩,
  ⟨4061881,4311441⟩,
  ⟨4061793,4311358⟩,
  ⟨4061706,4311275⟩,
  ⟨4061618,4311193⟩,
  ⟨4061531,4311110⟩,
  ⟨4061443,4311027⟩,
  ⟨4061356,4310944⟩,
  ⟨4061268,4310861⟩,
  ⟨4061181,4310778⟩,
  ⟨4061093,4310695⟩,
  ⟨4061006,4310613⟩,
  ⟨4060918,4310530⟩,
  ⟨4060831,4310447⟩
]

theorem screenB577900Block05312_05344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05312 screenB577900Boundary05344 screenB577900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5312 screenB577900Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05344_05376 : List CellEndpoint := [
  ⟨4060744,4310364⟩,
  ⟨4060656,4310282⟩,
  ⟨4060569,4310199⟩,
  ⟨4060482,4310116⟩,
  ⟨4060394,4310033⟩,
  ⟨4060307,4309951⟩,
  ⟨4060220,4309868⟩,
  ⟨4060132,4309785⟩,
  ⟨4060045,4309703⟩,
  ⟨4059958,4309620⟩,
  ⟨4059871,4309537⟩,
  ⟨4059783,4309455⟩,
  ⟨4059696,4309372⟩,
  ⟨4059609,4309290⟩,
  ⟨4059522,4309207⟩,
  ⟨4059435,4309125⟩,
  ⟨4059348,4309042⟩,
  ⟨4059260,4308959⟩,
  ⟨4059173,4308877⟩,
  ⟨4059086,4308794⟩,
  ⟨4058999,4308712⟩,
  ⟨4058912,4308629⟩,
  ⟨4058825,4308547⟩,
  ⟨4058738,4308465⟩,
  ⟨4058651,4308382⟩,
  ⟨4058564,4308300⟩,
  ⟨4058477,4308217⟩,
  ⟨4058390,4308135⟩,
  ⟨4058303,4308053⟩,
  ⟨4058216,4307970⟩,
  ⟨4058129,4307888⟩,
  ⟨4058042,4307806⟩
]

theorem screenB577900Block05344_05376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05344 screenB577900Boundary05376 screenB577900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5344 screenB577900Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05376_05408 : List CellEndpoint := [
  ⟨4057955,4307723⟩,
  ⟨4057868,4307641⟩,
  ⟨4057781,4307559⟩,
  ⟨4057695,4307476⟩,
  ⟨4057608,4307394⟩,
  ⟨4057521,4307312⟩,
  ⟨4057434,4307230⟩,
  ⟨4057347,4307147⟩,
  ⟨4057260,4307065⟩,
  ⟨4057174,4306983⟩,
  ⟨4057087,4306901⟩,
  ⟨4057000,4306819⟩,
  ⟨4056913,4306736⟩,
  ⟨4056827,4306654⟩,
  ⟨4056740,4306572⟩,
  ⟨4056653,4306490⟩,
  ⟨4056567,4306408⟩,
  ⟨4056480,4306326⟩,
  ⟨4056393,4306244⟩,
  ⟨4056307,4306162⟩,
  ⟨4056220,4306080⟩,
  ⟨4056133,4305998⟩,
  ⟨4056047,4305916⟩,
  ⟨4055960,4305834⟩,
  ⟨4055874,4305752⟩,
  ⟨4055787,4305670⟩,
  ⟨4055701,4305588⟩,
  ⟨4055614,4305506⟩,
  ⟨4055528,4305424⟩,
  ⟨4055441,4305342⟩,
  ⟨4055355,4305260⟩,
  ⟨4055268,4305178⟩
]

theorem screenB577900Block05376_05408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05376 screenB577900Boundary05408 screenB577900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5376 screenB577900Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05408_05440 : List CellEndpoint := [
  ⟨4055182,4305096⟩,
  ⟨4055095,4305015⟩,
  ⟨4055009,4304933⟩,
  ⟨4054922,4304851⟩,
  ⟨4054836,4304769⟩,
  ⟨4054750,4304687⟩,
  ⟨4054663,4304605⟩,
  ⟨4054577,4304524⟩,
  ⟨4054491,4304442⟩,
  ⟨4054404,4304360⟩,
  ⟨4054318,4304278⟩,
  ⟨4054232,4304197⟩,
  ⟨4054145,4304115⟩,
  ⟨4054059,4304033⟩,
  ⟨4053973,4303952⟩,
  ⟨4053887,4303870⟩,
  ⟨4053800,4303788⟩,
  ⟨4053714,4303707⟩,
  ⟨4053628,4303625⟩,
  ⟨4053542,4303543⟩,
  ⟨4053456,4303462⟩,
  ⟨4053370,4303380⟩,
  ⟨4053283,4303299⟩,
  ⟨4053197,4303217⟩,
  ⟨4053111,4303135⟩,
  ⟨4053025,4303054⟩,
  ⟨4052939,4302972⟩,
  ⟨4052853,4302891⟩,
  ⟨4052767,4302809⟩,
  ⟨4052681,4302728⟩,
  ⟨4052595,4302646⟩,
  ⟨4052509,4302565⟩
]

theorem screenB577900Block05408_05440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05408 screenB577900Boundary05440 screenB577900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5408 screenB577900Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05440_05472 : List CellEndpoint := [
  ⟨4052423,4302484⟩,
  ⟨4052337,4302402⟩,
  ⟨4052251,4302321⟩,
  ⟨4052165,4302239⟩,
  ⟨4052079,4302158⟩,
  ⟨4051993,4302077⟩,
  ⟨4051907,4301995⟩,
  ⟨4051821,4301914⟩,
  ⟨4051735,4301833⟩,
  ⟨4051649,4301751⟩,
  ⟨4051564,4301670⟩,
  ⟨4051478,4301589⟩,
  ⟨4051392,4301507⟩,
  ⟨4051306,4301426⟩,
  ⟨4051220,4301345⟩,
  ⟨4051135,4301264⟩,
  ⟨4051049,4301182⟩,
  ⟨4050963,4301101⟩,
  ⟨4050877,4301020⟩,
  ⟨4050792,4300939⟩,
  ⟨4050706,4300858⟩,
  ⟨4050620,4300776⟩,
  ⟨4050534,4300695⟩,
  ⟨4050449,4300614⟩,
  ⟨4050363,4300533⟩,
  ⟨4050277,4300452⟩,
  ⟨4050192,4300371⟩,
  ⟨4050106,4300290⟩,
  ⟨4050021,4300209⟩,
  ⟨4049935,4300128⟩,
  ⟨4049849,4300047⟩,
  ⟨4049764,4299966⟩
]

theorem screenB577900Block05440_05472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05440 screenB577900Boundary05472 screenB577900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5440 screenB577900Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05472_05504 : List CellEndpoint := [
  ⟨4049678,4299885⟩,
  ⟨4049593,4299804⟩,
  ⟨4049507,4299723⟩,
  ⟨4049422,4299642⟩,
  ⟨4049336,4299561⟩,
  ⟨4049251,4299480⟩,
  ⟨4049165,4299399⟩,
  ⟨4049080,4299318⟩,
  ⟨4048994,4299237⟩,
  ⟨4048909,4299156⟩,
  ⟨4048824,4299075⟩,
  ⟨4048738,4298994⟩,
  ⟨4048653,4298914⟩,
  ⟨4048567,4298833⟩,
  ⟨4048482,4298752⟩,
  ⟨4048397,4298671⟩,
  ⟨4048311,4298590⟩,
  ⟨4048226,4298510⟩,
  ⟨4048141,4298429⟩,
  ⟨4048055,4298348⟩,
  ⟨4047970,4298267⟩,
  ⟨4047885,4298187⟩,
  ⟨4047800,4298106⟩,
  ⟨4047715,4298025⟩,
  ⟨4047629,4297944⟩,
  ⟨4047544,4297864⟩,
  ⟨4047459,4297783⟩,
  ⟨4047374,4297702⟩,
  ⟨4047289,4297622⟩,
  ⟨4047203,4297541⟩,
  ⟨4047118,4297461⟩,
  ⟨4047033,4297380⟩
]

theorem screenB577900Block05472_05504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05472 screenB577900Boundary05504 screenB577900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5472 screenB577900Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05504_05536 : List CellEndpoint := [
  ⟨4046948,4297299⟩,
  ⟨4046863,4297219⟩,
  ⟨4046778,4297138⟩,
  ⟨4046693,4297058⟩,
  ⟨4046608,4296977⟩,
  ⟨4046523,4296897⟩,
  ⟨4046438,4296816⟩,
  ⟨4046353,4296736⟩,
  ⟨4046268,4296655⟩,
  ⟨4046183,4296575⟩,
  ⟨4046098,4296494⟩,
  ⟨4046013,4296414⟩,
  ⟨4045928,4296334⟩,
  ⟨4045843,4296253⟩,
  ⟨4045758,4296173⟩,
  ⟨4045673,4296092⟩,
  ⟨4045588,4296012⟩,
  ⟨4045503,4295932⟩,
  ⟨4045419,4295851⟩,
  ⟨4045334,4295771⟩,
  ⟨4045249,4295691⟩,
  ⟨4045164,4295610⟩,
  ⟨4045079,4295530⟩,
  ⟨4044994,4295450⟩,
  ⟨4044910,4295369⟩,
  ⟨4044825,4295289⟩,
  ⟨4044740,4295209⟩,
  ⟨4044655,4295129⟩,
  ⟨4044571,4295049⟩,
  ⟨4044486,4294968⟩,
  ⟨4044401,4294888⟩,
  ⟨4044317,4294808⟩
]

theorem screenB577900Block05504_05536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05504 screenB577900Boundary05536 screenB577900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5504 screenB577900Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05536_05568 : List CellEndpoint := [
  ⟨4044232,4294728⟩,
  ⟨4044147,4294648⟩,
  ⟨4044063,4294568⟩,
  ⟨4043978,4294487⟩,
  ⟨4043894,4294407⟩,
  ⟨4043809,4294327⟩,
  ⟨4043724,4294247⟩,
  ⟨4043640,4294167⟩,
  ⟨4043555,4294087⟩,
  ⟨4043471,4294007⟩,
  ⟨4043386,4293927⟩,
  ⟨4043302,4293847⟩,
  ⟨4043217,4293767⟩,
  ⟨4043133,4293687⟩,
  ⟨4043048,4293607⟩,
  ⟨4042964,4293527⟩,
  ⟨4042879,4293447⟩,
  ⟨4042795,4293367⟩,
  ⟨4042710,4293287⟩,
  ⟨4042626,4293207⟩,
  ⟨4042542,4293127⟩,
  ⟨4042457,4293048⟩,
  ⟨4042373,4292968⟩,
  ⟨4042289,4292888⟩,
  ⟨4042204,4292808⟩,
  ⟨4042120,4292728⟩,
  ⟨4042036,4292648⟩,
  ⟨4041951,4292568⟩,
  ⟨4041867,4292489⟩,
  ⟨4041783,4292409⟩,
  ⟨4041698,4292329⟩,
  ⟨4041614,4292249⟩
]

theorem screenB577900Block05536_05568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05536 screenB577900Boundary05568 screenB577900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5536 screenB577900Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05568_05600 : List CellEndpoint := [
  ⟨4041530,4292170⟩,
  ⟨4041446,4292090⟩,
  ⟨4041362,4292010⟩,
  ⟨4041277,4291931⟩,
  ⟨4041193,4291851⟩,
  ⟨4041109,4291771⟩,
  ⟨4041025,4291691⟩,
  ⟨4040941,4291612⟩,
  ⟨4040857,4291532⟩,
  ⟨4040772,4291453⟩,
  ⟨4040688,4291373⟩,
  ⟨4040604,4291293⟩,
  ⟨4040520,4291214⟩,
  ⟨4040436,4291134⟩,
  ⟨4040352,4291055⟩,
  ⟨4040268,4290975⟩,
  ⟨4040184,4290896⟩,
  ⟨4040100,4290816⟩,
  ⟨4040016,4290737⟩,
  ⟨4039932,4290657⟩,
  ⟨4039848,4290578⟩,
  ⟨4039764,4290498⟩,
  ⟨4039680,4290419⟩,
  ⟨4039596,4290339⟩,
  ⟨4039512,4290260⟩,
  ⟨4039429,4290180⟩,
  ⟨4039345,4290101⟩,
  ⟨4039261,4290022⟩,
  ⟨4039177,4289942⟩,
  ⟨4039093,4289863⟩,
  ⟨4039009,4289783⟩,
  ⟨4038925,4289704⟩
]

theorem screenB577900Block05568_05600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05568 screenB577900Boundary05600 screenB577900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5568 screenB577900Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05600_05632 : List CellEndpoint := [
  ⟨4038842,4289625⟩,
  ⟨4038758,4289545⟩,
  ⟨4038674,4289466⟩,
  ⟨4038590,4289387⟩,
  ⟨4038507,4289308⟩,
  ⟨4038423,4289228⟩,
  ⟨4038339,4289149⟩,
  ⟨4038255,4289070⟩,
  ⟨4038172,4288991⟩,
  ⟨4038088,4288911⟩,
  ⟨4038004,4288832⟩,
  ⟨4037921,4288753⟩,
  ⟨4037837,4288674⟩,
  ⟨4037753,4288595⟩,
  ⟨4037670,4288515⟩,
  ⟨4037586,4288436⟩,
  ⟨4037503,4288357⟩,
  ⟨4037419,4288278⟩,
  ⟨4037336,4288199⟩,
  ⟨4037252,4288120⟩,
  ⟨4037168,4288041⟩,
  ⟨4037085,4287962⟩,
  ⟨4037001,4287883⟩,
  ⟨4036918,4287804⟩,
  ⟨4036834,4287725⟩,
  ⟨4036751,4287646⟩,
  ⟨4036668,4287567⟩,
  ⟨4036584,4287488⟩,
  ⟨4036501,4287409⟩,
  ⟨4036417,4287330⟩,
  ⟨4036334,4287251⟩,
  ⟨4036250,4287172⟩
]

theorem screenB577900Block05600_05632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05600 screenB577900Boundary05632 screenB577900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5600 screenB577900Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05632_05664 : List CellEndpoint := [
  ⟨4036167,4287093⟩,
  ⟨4036084,4287014⟩,
  ⟨4036000,4286935⟩,
  ⟨4035917,4286856⟩,
  ⟨4035834,4286777⟩,
  ⟨4035750,4286699⟩,
  ⟨4035667,4286620⟩,
  ⟨4035584,4286541⟩,
  ⟨4035501,4286462⟩,
  ⟨4035417,4286383⟩,
  ⟨4035334,4286304⟩,
  ⟨4035251,4286226⟩,
  ⟨4035168,4286147⟩,
  ⟨4035084,4286068⟩,
  ⟨4035001,4285989⟩,
  ⟨4034918,4285911⟩,
  ⟨4034835,4285832⟩,
  ⟨4034752,4285753⟩,
  ⟨4034669,4285675⟩,
  ⟨4034585,4285596⟩,
  ⟨4034502,4285517⟩,
  ⟨4034419,4285439⟩,
  ⟨4034336,4285360⟩,
  ⟨4034253,4285281⟩,
  ⟨4034170,4285203⟩,
  ⟨4034087,4285124⟩,
  ⟨4034004,4285045⟩,
  ⟨4033921,4284967⟩,
  ⟨4033838,4284888⟩,
  ⟨4033755,4284810⟩,
  ⟨4033672,4284731⟩,
  ⟨4033589,4284653⟩
]

theorem screenB577900Block05632_05664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05632 screenB577900Boundary05664 screenB577900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5632 screenB577900Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05664_05696 : List CellEndpoint := [
  ⟨4033506,4284574⟩,
  ⟨4033423,4284496⟩,
  ⟨4033340,4284417⟩,
  ⟨4033257,4284339⟩,
  ⟨4033174,4284260⟩,
  ⟨4033091,4284182⟩,
  ⟨4033009,4284103⟩,
  ⟨4032926,4284025⟩,
  ⟨4032843,4283947⟩,
  ⟨4032760,4283868⟩,
  ⟨4032677,4283790⟩,
  ⟨4032594,4283711⟩,
  ⟨4032512,4283633⟩,
  ⟨4032429,4283555⟩,
  ⟨4032346,4283476⟩,
  ⟨4032263,4283398⟩,
  ⟨4032181,4283320⟩,
  ⟨4032098,4283241⟩,
  ⟨4032015,4283163⟩,
  ⟨4031932,4283085⟩,
  ⟨4031850,4283006⟩,
  ⟨4031767,4282928⟩,
  ⟨4031684,4282850⟩,
  ⟨4031602,4282772⟩,
  ⟨4031519,4282694⟩,
  ⟨4031436,4282615⟩,
  ⟨4031354,4282537⟩,
  ⟨4031271,4282459⟩,
  ⟨4031189,4282381⟩,
  ⟨4031106,4282303⟩,
  ⟨4031023,4282225⟩,
  ⟨4030941,4282146⟩
]

theorem screenB577900Block05664_05696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05664 screenB577900Boundary05696 screenB577900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5664 screenB577900Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05696_05728 : List CellEndpoint := [
  ⟨4030858,4282068⟩,
  ⟨4030776,4281990⟩,
  ⟨4030693,4281912⟩,
  ⟨4030611,4281834⟩,
  ⟨4030528,4281756⟩,
  ⟨4030446,4281678⟩,
  ⟨4030363,4281600⟩,
  ⟨4030281,4281522⟩,
  ⟨4030198,4281444⟩,
  ⟨4030116,4281366⟩,
  ⟨4030034,4281288⟩,
  ⟨4029951,4281210⟩,
  ⟨4029869,4281132⟩,
  ⟨4029786,4281054⟩,
  ⟨4029704,4280976⟩,
  ⟨4029622,4280898⟩,
  ⟨4029539,4280820⟩,
  ⟨4029457,4280742⟩,
  ⟨4029375,4280664⟩,
  ⟨4029293,4280586⟩,
  ⟨4029210,4280509⟩,
  ⟨4029128,4280431⟩,
  ⟨4029046,4280353⟩,
  ⟨4028963,4280275⟩,
  ⟨4028881,4280197⟩,
  ⟨4028799,4280119⟩,
  ⟨4028717,4280042⟩,
  ⟨4028635,4279964⟩,
  ⟨4028552,4279886⟩,
  ⟨4028470,4279808⟩,
  ⟨4028388,4279730⟩,
  ⟨4028306,4279653⟩
]

theorem screenB577900Block05696_05728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05696 screenB577900Boundary05728 screenB577900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5696 screenB577900Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05728_05760 : List CellEndpoint := [
  ⟨4028224,4279575⟩,
  ⟨4028142,4279497⟩,
  ⟨4028060,4279420⟩,
  ⟨4027978,4279342⟩,
  ⟨4027895,4279264⟩,
  ⟨4027813,4279187⟩,
  ⟨4027731,4279109⟩,
  ⟨4027649,4279031⟩,
  ⟨4027567,4278954⟩,
  ⟨4027485,4278876⟩,
  ⟨4027403,4278798⟩,
  ⟨4027321,4278721⟩,
  ⟨4027239,4278643⟩,
  ⟨4027157,4278566⟩,
  ⟨4027075,4278488⟩,
  ⟨4026993,4278411⟩,
  ⟨4026912,4278333⟩,
  ⟨4026830,4278256⟩,
  ⟨4026748,4278178⟩,
  ⟨4026666,4278101⟩,
  ⟨4026584,4278023⟩,
  ⟨4026502,4277946⟩,
  ⟨4026420,4277868⟩,
  ⟨4026338,4277791⟩,
  ⟨4026257,4277713⟩,
  ⟨4026175,4277636⟩,
  ⟨4026093,4277559⟩,
  ⟨4026011,4277481⟩,
  ⟨4025929,4277404⟩,
  ⟨4025848,4277326⟩,
  ⟨4025766,4277249⟩,
  ⟨4025684,4277172⟩
]

theorem screenB577900Block05728_05760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05728 screenB577900Boundary05760 screenB577900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5728 screenB577900Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05760_05792 : List CellEndpoint := [
  ⟨4025602,4277094⟩,
  ⟨4025521,4277017⟩,
  ⟨4025439,4276940⟩,
  ⟨4025357,4276862⟩,
  ⟨4025276,4276785⟩,
  ⟨4025194,4276708⟩,
  ⟨4025112,4276631⟩,
  ⟨4025031,4276553⟩,
  ⟨4024949,4276476⟩,
  ⟨4024868,4276399⟩,
  ⟨4024786,4276322⟩,
  ⟨4024704,4276245⟩,
  ⟨4024623,4276167⟩,
  ⟨4024541,4276090⟩,
  ⟨4024460,4276013⟩,
  ⟨4024378,4275936⟩,
  ⟨4024297,4275859⟩,
  ⟨4024215,4275782⟩,
  ⟨4024134,4275705⟩,
  ⟨4024052,4275627⟩,
  ⟨4023971,4275550⟩,
  ⟨4023889,4275473⟩,
  ⟨4023808,4275396⟩,
  ⟨4023726,4275319⟩,
  ⟨4023645,4275242⟩,
  ⟨4023564,4275165⟩,
  ⟨4023482,4275088⟩,
  ⟨4023401,4275011⟩,
  ⟨4023319,4274934⟩,
  ⟨4023238,4274857⟩,
  ⟨4023157,4274780⟩,
  ⟨4023075,4274703⟩
]

theorem screenB577900Block05760_05792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05760 screenB577900Boundary05792 screenB577900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5760 screenB577900Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05792_05824 : List CellEndpoint := [
  ⟨4022994,4274626⟩,
  ⟨4022913,4274549⟩,
  ⟨4022831,4274472⟩,
  ⟨4022750,4274395⟩,
  ⟨4022669,4274319⟩,
  ⟨4022588,4274242⟩,
  ⟨4022506,4274165⟩,
  ⟨4022425,4274088⟩,
  ⟨4022344,4274011⟩,
  ⟨4022263,4273934⟩,
  ⟨4022182,4273857⟩,
  ⟨4022100,4273781⟩,
  ⟨4022019,4273704⟩,
  ⟨4021938,4273627⟩,
  ⟨4021857,4273550⟩,
  ⟨4021776,4273473⟩,
  ⟨4021695,4273397⟩,
  ⟨4021614,4273320⟩,
  ⟨4021532,4273243⟩,
  ⟨4021451,4273167⟩,
  ⟨4021370,4273090⟩,
  ⟨4021289,4273013⟩,
  ⟨4021208,4272936⟩,
  ⟨4021127,4272860⟩,
  ⟨4021046,4272783⟩,
  ⟨4020965,4272706⟩,
  ⟨4020884,4272630⟩,
  ⟨4020803,4272553⟩,
  ⟨4020722,4272477⟩,
  ⟨4020641,4272400⟩,
  ⟨4020560,4272323⟩,
  ⟨4020479,4272247⟩
]

theorem screenB577900Block05792_05824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05792 screenB577900Boundary05824 screenB577900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5792 screenB577900Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05824_05856 : List CellEndpoint := [
  ⟨4020398,4272170⟩,
  ⟨4020317,4272094⟩,
  ⟨4020237,4272017⟩,
  ⟨4020156,4271941⟩,
  ⟨4020075,4271864⟩,
  ⟨4019994,4271788⟩,
  ⟨4019913,4271711⟩,
  ⟨4019832,4271635⟩,
  ⟨4019751,4271558⟩,
  ⟨4019671,4271482⟩,
  ⟨4019590,4271405⟩,
  ⟨4019509,4271329⟩,
  ⟨4019428,4271252⟩,
  ⟨4019348,4271176⟩,
  ⟨4019267,4271100⟩,
  ⟨4019186,4271023⟩,
  ⟨4019105,4270947⟩,
  ⟨4019025,4270871⟩,
  ⟨4018944,4270794⟩,
  ⟨4018863,4270718⟩,
  ⟨4018783,4270642⟩,
  ⟨4018702,4270565⟩,
  ⟨4018621,4270489⟩,
  ⟨4018541,4270413⟩,
  ⟨4018460,4270336⟩,
  ⟨4018379,4270260⟩,
  ⟨4018299,4270184⟩,
  ⟨4018218,4270108⟩,
  ⟨4018138,4270031⟩,
  ⟨4018057,4269955⟩,
  ⟨4017976,4269879⟩,
  ⟨4017896,4269803⟩
]

theorem screenB577900Block05824_05856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05824 screenB577900Boundary05856 screenB577900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5824 screenB577900Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05856_05888 : List CellEndpoint := [
  ⟨4017815,4269727⟩,
  ⟨4017735,4269650⟩,
  ⟨4017654,4269574⟩,
  ⟨4017574,4269498⟩,
  ⟨4017493,4269422⟩,
  ⟨4017413,4269346⟩,
  ⟨4017332,4269270⟩,
  ⟨4017252,4269194⟩,
  ⟨4017172,4269118⟩,
  ⟨4017091,4269041⟩,
  ⟨4017011,4268965⟩,
  ⟨4016930,4268889⟩,
  ⟨4016850,4268813⟩,
  ⟨4016770,4268737⟩,
  ⟨4016689,4268661⟩,
  ⟨4016609,4268585⟩,
  ⟨4016529,4268509⟩,
  ⟨4016448,4268433⟩,
  ⟨4016368,4268357⟩,
  ⟨4016288,4268281⟩,
  ⟨4016207,4268205⟩,
  ⟨4016127,4268129⟩,
  ⟨4016047,4268054⟩,
  ⟨4015967,4267978⟩,
  ⟨4015886,4267902⟩,
  ⟨4015806,4267826⟩,
  ⟨4015726,4267750⟩,
  ⟨4015646,4267674⟩,
  ⟨4015566,4267598⟩,
  ⟨4015485,4267522⟩,
  ⟨4015405,4267447⟩,
  ⟨4015325,4267371⟩
]

theorem screenB577900Block05856_05888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05856 screenB577900Boundary05888 screenB577900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5856 screenB577900Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05888_05920 : List CellEndpoint := [
  ⟨4015245,4267295⟩,
  ⟨4015165,4267219⟩,
  ⟨4015085,4267143⟩,
  ⟨4015005,4267068⟩,
  ⟨4014924,4266992⟩,
  ⟨4014844,4266916⟩,
  ⟨4014764,4266840⟩,
  ⟨4014684,4266765⟩,
  ⟨4014604,4266689⟩,
  ⟨4014524,4266613⟩,
  ⟨4014444,4266537⟩,
  ⟨4014364,4266462⟩,
  ⟨4014284,4266386⟩,
  ⟨4014204,4266310⟩,
  ⟨4014124,4266235⟩,
  ⟨4014044,4266159⟩,
  ⟨4013964,4266084⟩,
  ⟨4013884,4266008⟩,
  ⟨4013805,4265932⟩,
  ⟨4013725,4265857⟩,
  ⟨4013645,4265781⟩,
  ⟨4013565,4265706⟩,
  ⟨4013485,4265630⟩,
  ⟨4013405,4265555⟩,
  ⟨4013325,4265479⟩,
  ⟨4013245,4265403⟩,
  ⟨4013166,4265328⟩,
  ⟨4013086,4265252⟩,
  ⟨4013006,4265177⟩,
  ⟨4012926,4265102⟩,
  ⟨4012846,4265026⟩,
  ⟨4012767,4264951⟩
]

theorem screenB577900Block05888_05920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05888 screenB577900Boundary05920 screenB577900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5888 screenB577900Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05920_05952 : List CellEndpoint := [
  ⟨4012687,4264875⟩,
  ⟨4012607,4264800⟩,
  ⟨4012527,4264724⟩,
  ⟨4012448,4264649⟩,
  ⟨4012368,4264574⟩,
  ⟨4012288,4264498⟩,
  ⟨4012209,4264423⟩,
  ⟨4012129,4264347⟩,
  ⟨4012049,4264272⟩,
  ⟨4011970,4264197⟩,
  ⟨4011890,4264121⟩,
  ⟨4011810,4264046⟩,
  ⟨4011731,4263971⟩,
  ⟨4011651,4263896⟩,
  ⟨4011572,4263820⟩,
  ⟨4011492,4263745⟩,
  ⟨4011412,4263670⟩,
  ⟨4011333,4263594⟩,
  ⟨4011253,4263519⟩,
  ⟨4011174,4263444⟩,
  ⟨4011094,4263369⟩,
  ⟨4011015,4263294⟩,
  ⟨4010935,4263218⟩,
  ⟨4010856,4263143⟩,
  ⟨4010776,4263068⟩,
  ⟨4010697,4262993⟩,
  ⟨4010617,4262918⟩,
  ⟨4010538,4262843⟩,
  ⟨4010459,4262768⟩,
  ⟨4010379,4262692⟩,
  ⟨4010300,4262617⟩,
  ⟨4010220,4262542⟩
]

theorem screenB577900Block05920_05952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05920 screenB577900Boundary05952 screenB577900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5920 screenB577900Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05952_05984 : List CellEndpoint := [
  ⟨4010141,4262467⟩,
  ⟨4010062,4262392⟩,
  ⟨4009982,4262317⟩,
  ⟨4009903,4262242⟩,
  ⟨4009824,4262167⟩,
  ⟨4009744,4262092⟩,
  ⟨4009665,4262017⟩,
  ⟨4009586,4261942⟩,
  ⟨4009507,4261867⟩,
  ⟨4009427,4261792⟩,
  ⟨4009348,4261717⟩,
  ⟨4009269,4261642⟩,
  ⟨4009190,4261567⟩,
  ⟨4009110,4261492⟩,
  ⟨4009031,4261417⟩,
  ⟨4008952,4261343⟩,
  ⟨4008873,4261268⟩,
  ⟨4008794,4261193⟩,
  ⟨4008714,4261118⟩,
  ⟨4008635,4261043⟩,
  ⟨4008556,4260968⟩,
  ⟨4008477,4260893⟩,
  ⟨4008398,4260819⟩,
  ⟨4008319,4260744⟩,
  ⟨4008240,4260669⟩,
  ⟨4008161,4260594⟩,
  ⟨4008082,4260519⟩,
  ⟨4008003,4260445⟩,
  ⟨4007924,4260370⟩,
  ⟨4007844,4260295⟩,
  ⟨4007765,4260220⟩,
  ⟨4007686,4260146⟩
]

theorem screenB577900Block05952_05984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05952 screenB577900Boundary05984 screenB577900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5952 screenB577900Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05984_06016 : List CellEndpoint := [
  ⟨4007607,4260071⟩,
  ⟨4007528,4259996⟩,
  ⟨4007450,4259922⟩,
  ⟨4007371,4259847⟩,
  ⟨4007292,4259772⟩,
  ⟨4007213,4259698⟩,
  ⟨4007134,4259623⟩,
  ⟨4007055,4259548⟩,
  ⟨4006976,4259474⟩,
  ⟨4006897,4259399⟩,
  ⟨4006818,4259325⟩,
  ⟨4006739,4259250⟩,
  ⟨4006660,4259175⟩,
  ⟨4006582,4259101⟩,
  ⟨4006503,4259026⟩,
  ⟨4006424,4258952⟩,
  ⟨4006345,4258877⟩,
  ⟨4006266,4258803⟩,
  ⟨4006188,4258728⟩,
  ⟨4006109,4258654⟩,
  ⟨4006030,4258579⟩,
  ⟨4005951,4258505⟩,
  ⟨4005873,4258430⟩,
  ⟨4005794,4258356⟩,
  ⟨4005715,4258281⟩,
  ⟨4005636,4258207⟩,
  ⟨4005558,4258133⟩,
  ⟨4005479,4258058⟩,
  ⟨4005400,4257984⟩,
  ⟨4005322,4257909⟩,
  ⟨4005243,4257835⟩,
  ⟨4005164,4257761⟩
]

theorem screenB577900Block05984_06016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05984 screenB577900Boundary06016 screenB577900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5984 screenB577900Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06016_06048 : List CellEndpoint := [
  ⟨4005086,4257686⟩,
  ⟨4005007,4257612⟩,
  ⟨4004929,4257538⟩,
  ⟨4004850,4257463⟩,
  ⟨4004771,4257389⟩,
  ⟨4004693,4257315⟩,
  ⟨4004614,4257240⟩,
  ⟨4004536,4257166⟩,
  ⟨4004457,4257092⟩,
  ⟨4004379,4257018⟩,
  ⟨4004300,4256943⟩,
  ⟨4004222,4256869⟩,
  ⟨4004143,4256795⟩,
  ⟨4004065,4256721⟩,
  ⟨4003986,4256647⟩,
  ⟨4003908,4256572⟩,
  ⟨4003829,4256498⟩,
  ⟨4003751,4256424⟩,
  ⟨4003673,4256350⟩,
  ⟨4003594,4256276⟩,
  ⟨4003516,4256202⟩,
  ⟨4003437,4256128⟩,
  ⟨4003359,4256053⟩,
  ⟨4003281,4255979⟩,
  ⟨4003202,4255905⟩,
  ⟨4003124,4255831⟩,
  ⟨4003046,4255757⟩,
  ⟨4002967,4255683⟩,
  ⟨4002889,4255609⟩,
  ⟨4002811,4255535⟩,
  ⟨4002733,4255461⟩,
  ⟨4002654,4255387⟩
]

theorem screenB577900Block06016_06048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06016 screenB577900Boundary06048 screenB577900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6016 screenB577900Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06048_06080 : List CellEndpoint := [
  ⟨4002576,4255313⟩,
  ⟨4002498,4255239⟩,
  ⟨4002420,4255165⟩,
  ⟨4002341,4255091⟩,
  ⟨4002263,4255017⟩,
  ⟨4002185,4254943⟩,
  ⟨4002107,4254869⟩,
  ⟨4002029,4254795⟩,
  ⟨4001950,4254721⟩,
  ⟨4001872,4254648⟩,
  ⟨4001794,4254574⟩,
  ⟨4001716,4254500⟩,
  ⟨4001638,4254426⟩,
  ⟨4001560,4254352⟩,
  ⟨4001482,4254278⟩,
  ⟨4001404,4254204⟩,
  ⟨4001326,4254131⟩,
  ⟨4001248,4254057⟩,
  ⟨4001170,4253983⟩,
  ⟨4001091,4253909⟩,
  ⟨4001013,4253835⟩,
  ⟨4000935,4253762⟩,
  ⟨4000857,4253688⟩,
  ⟨4000779,4253614⟩,
  ⟨4000701,4253541⟩,
  ⟨4000624,4253467⟩,
  ⟨4000546,4253393⟩,
  ⟨4000468,4253319⟩,
  ⟨4000390,4253246⟩,
  ⟨4000312,4253172⟩,
  ⟨4000234,4253098⟩,
  ⟨4000156,4253025⟩
]

theorem screenB577900Block06048_06080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06048 screenB577900Boundary06080 screenB577900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6048 screenB577900Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06080_06112 : List CellEndpoint := [
  ⟨4000078,4252951⟩,
  ⟨4000000,4252877⟩,
  ⟨3999922,4252804⟩,
  ⟨3999845,4252730⟩,
  ⟨3999767,4252657⟩,
  ⟨3999689,4252583⟩,
  ⟨3999611,4252509⟩,
  ⟨3999533,4252436⟩,
  ⟨3999455,4252362⟩,
  ⟨3999378,4252289⟩,
  ⟨3999300,4252215⟩,
  ⟨3999222,4252142⟩,
  ⟨3999144,4252068⟩,
  ⟨3999067,4251995⟩,
  ⟨3998989,4251921⟩,
  ⟨3998911,4251848⟩,
  ⟨3998833,4251774⟩,
  ⟨3998756,4251701⟩,
  ⟨3998678,4251627⟩,
  ⟨3998600,4251554⟩,
  ⟨3998523,4251481⟩,
  ⟨3998445,4251407⟩,
  ⟨3998367,4251334⟩,
  ⟨3998290,4251260⟩,
  ⟨3998212,4251187⟩,
  ⟨3998135,4251114⟩,
  ⟨3998057,4251040⟩,
  ⟨3997979,4250967⟩,
  ⟨3997902,4250894⟩,
  ⟨3997824,4250820⟩,
  ⟨3997747,4250747⟩,
  ⟨3997669,4250674⟩
]

theorem screenB577900Block06080_06112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06080 screenB577900Boundary06112 screenB577900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6080 screenB577900Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06112_06144 : List CellEndpoint := [
  ⟨3997592,4250600⟩,
  ⟨3997514,4250527⟩,
  ⟨3997437,4250454⟩,
  ⟨3997359,4250381⟩,
  ⟨3997282,4250307⟩,
  ⟨3997204,4250234⟩,
  ⟨3997127,4250161⟩,
  ⟨3997049,4250088⟩,
  ⟨3996972,4250014⟩,
  ⟨3996895,4249941⟩,
  ⟨3996817,4249868⟩,
  ⟨3996740,4249795⟩,
  ⟨3996662,4249722⟩,
  ⟨3996585,4249649⟩,
  ⟨3996508,4249575⟩,
  ⟨3996430,4249502⟩,
  ⟨3996353,4249429⟩,
  ⟨3996276,4249356⟩,
  ⟨3996198,4249283⟩,
  ⟨3996121,4249210⟩,
  ⟨3996044,4249137⟩,
  ⟨3995966,4249064⟩,
  ⟨3995889,4248991⟩,
  ⟨3995812,4248918⟩,
  ⟨3995735,4248845⟩,
  ⟨3995657,4248772⟩,
  ⟨3995580,4248699⟩,
  ⟨3995503,4248626⟩,
  ⟨3995426,4248553⟩,
  ⟨3995348,4248480⟩,
  ⟨3995271,4248407⟩,
  ⟨3995194,4248334⟩
]

theorem screenB577900Block06112_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06112 screenB577900Boundary06144 screenB577900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6112 screenB577900Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05120_05184 : List CellEndpoint := screenB577900Rows05120_05152++screenB577900Rows05152_05184
theorem screenB577900Block05120_05184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary05184 screenB577900Rows05120_05184 :=
  screenB577900Block05120_05152.append screenB577900Block05152_05184

def screenB577900Rows05184_05248 : List CellEndpoint := screenB577900Rows05184_05216++screenB577900Rows05216_05248
theorem screenB577900Block05184_05248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05184 screenB577900Boundary05248 screenB577900Rows05184_05248 :=
  screenB577900Block05184_05216.append screenB577900Block05216_05248

def screenB577900Rows05120_05248 : List CellEndpoint := screenB577900Rows05120_05184++screenB577900Rows05184_05248
theorem screenB577900Block05120_05248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary05248 screenB577900Rows05120_05248 :=
  screenB577900Block05120_05184.append screenB577900Block05184_05248

def screenB577900Rows05248_05312 : List CellEndpoint := screenB577900Rows05248_05280++screenB577900Rows05280_05312
theorem screenB577900Block05248_05312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05248 screenB577900Boundary05312 screenB577900Rows05248_05312 :=
  screenB577900Block05248_05280.append screenB577900Block05280_05312

def screenB577900Rows05312_05376 : List CellEndpoint := screenB577900Rows05312_05344++screenB577900Rows05344_05376
theorem screenB577900Block05312_05376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05312 screenB577900Boundary05376 screenB577900Rows05312_05376 :=
  screenB577900Block05312_05344.append screenB577900Block05344_05376

def screenB577900Rows05248_05376 : List CellEndpoint := screenB577900Rows05248_05312++screenB577900Rows05312_05376
theorem screenB577900Block05248_05376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05248 screenB577900Boundary05376 screenB577900Rows05248_05376 :=
  screenB577900Block05248_05312.append screenB577900Block05312_05376

def screenB577900Rows05120_05376 : List CellEndpoint := screenB577900Rows05120_05248++screenB577900Rows05248_05376
theorem screenB577900Block05120_05376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary05376 screenB577900Rows05120_05376 :=
  screenB577900Block05120_05248.append screenB577900Block05248_05376

def screenB577900Rows05376_05440 : List CellEndpoint := screenB577900Rows05376_05408++screenB577900Rows05408_05440
theorem screenB577900Block05376_05440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05376 screenB577900Boundary05440 screenB577900Rows05376_05440 :=
  screenB577900Block05376_05408.append screenB577900Block05408_05440

def screenB577900Rows05440_05504 : List CellEndpoint := screenB577900Rows05440_05472++screenB577900Rows05472_05504
theorem screenB577900Block05440_05504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05440 screenB577900Boundary05504 screenB577900Rows05440_05504 :=
  screenB577900Block05440_05472.append screenB577900Block05472_05504

def screenB577900Rows05376_05504 : List CellEndpoint := screenB577900Rows05376_05440++screenB577900Rows05440_05504
theorem screenB577900Block05376_05504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05376 screenB577900Boundary05504 screenB577900Rows05376_05504 :=
  screenB577900Block05376_05440.append screenB577900Block05440_05504

def screenB577900Rows05504_05568 : List CellEndpoint := screenB577900Rows05504_05536++screenB577900Rows05536_05568
theorem screenB577900Block05504_05568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05504 screenB577900Boundary05568 screenB577900Rows05504_05568 :=
  screenB577900Block05504_05536.append screenB577900Block05536_05568

def screenB577900Rows05568_05632 : List CellEndpoint := screenB577900Rows05568_05600++screenB577900Rows05600_05632
theorem screenB577900Block05568_05632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05568 screenB577900Boundary05632 screenB577900Rows05568_05632 :=
  screenB577900Block05568_05600.append screenB577900Block05600_05632

def screenB577900Rows05504_05632 : List CellEndpoint := screenB577900Rows05504_05568++screenB577900Rows05568_05632
theorem screenB577900Block05504_05632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05504 screenB577900Boundary05632 screenB577900Rows05504_05632 :=
  screenB577900Block05504_05568.append screenB577900Block05568_05632

def screenB577900Rows05376_05632 : List CellEndpoint := screenB577900Rows05376_05504++screenB577900Rows05504_05632
theorem screenB577900Block05376_05632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05376 screenB577900Boundary05632 screenB577900Rows05376_05632 :=
  screenB577900Block05376_05504.append screenB577900Block05504_05632

def screenB577900Rows05120_05632 : List CellEndpoint := screenB577900Rows05120_05376++screenB577900Rows05376_05632
theorem screenB577900Block05120_05632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary05632 screenB577900Rows05120_05632 :=
  screenB577900Block05120_05376.append screenB577900Block05376_05632

def screenB577900Rows05632_05696 : List CellEndpoint := screenB577900Rows05632_05664++screenB577900Rows05664_05696
theorem screenB577900Block05632_05696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05632 screenB577900Boundary05696 screenB577900Rows05632_05696 :=
  screenB577900Block05632_05664.append screenB577900Block05664_05696

def screenB577900Rows05696_05760 : List CellEndpoint := screenB577900Rows05696_05728++screenB577900Rows05728_05760
theorem screenB577900Block05696_05760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05696 screenB577900Boundary05760 screenB577900Rows05696_05760 :=
  screenB577900Block05696_05728.append screenB577900Block05728_05760

def screenB577900Rows05632_05760 : List CellEndpoint := screenB577900Rows05632_05696++screenB577900Rows05696_05760
theorem screenB577900Block05632_05760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05632 screenB577900Boundary05760 screenB577900Rows05632_05760 :=
  screenB577900Block05632_05696.append screenB577900Block05696_05760

def screenB577900Rows05760_05824 : List CellEndpoint := screenB577900Rows05760_05792++screenB577900Rows05792_05824
theorem screenB577900Block05760_05824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05760 screenB577900Boundary05824 screenB577900Rows05760_05824 :=
  screenB577900Block05760_05792.append screenB577900Block05792_05824

def screenB577900Rows05824_05888 : List CellEndpoint := screenB577900Rows05824_05856++screenB577900Rows05856_05888
theorem screenB577900Block05824_05888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05824 screenB577900Boundary05888 screenB577900Rows05824_05888 :=
  screenB577900Block05824_05856.append screenB577900Block05856_05888

def screenB577900Rows05760_05888 : List CellEndpoint := screenB577900Rows05760_05824++screenB577900Rows05824_05888
theorem screenB577900Block05760_05888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05760 screenB577900Boundary05888 screenB577900Rows05760_05888 :=
  screenB577900Block05760_05824.append screenB577900Block05824_05888

def screenB577900Rows05632_05888 : List CellEndpoint := screenB577900Rows05632_05760++screenB577900Rows05760_05888
theorem screenB577900Block05632_05888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05632 screenB577900Boundary05888 screenB577900Rows05632_05888 :=
  screenB577900Block05632_05760.append screenB577900Block05760_05888

def screenB577900Rows05888_05952 : List CellEndpoint := screenB577900Rows05888_05920++screenB577900Rows05920_05952
theorem screenB577900Block05888_05952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05888 screenB577900Boundary05952 screenB577900Rows05888_05952 :=
  screenB577900Block05888_05920.append screenB577900Block05920_05952

def screenB577900Rows05952_06016 : List CellEndpoint := screenB577900Rows05952_05984++screenB577900Rows05984_06016
theorem screenB577900Block05952_06016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05952 screenB577900Boundary06016 screenB577900Rows05952_06016 :=
  screenB577900Block05952_05984.append screenB577900Block05984_06016

def screenB577900Rows05888_06016 : List CellEndpoint := screenB577900Rows05888_05952++screenB577900Rows05952_06016
theorem screenB577900Block05888_06016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05888 screenB577900Boundary06016 screenB577900Rows05888_06016 :=
  screenB577900Block05888_05952.append screenB577900Block05952_06016

def screenB577900Rows06016_06080 : List CellEndpoint := screenB577900Rows06016_06048++screenB577900Rows06048_06080
theorem screenB577900Block06016_06080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06016 screenB577900Boundary06080 screenB577900Rows06016_06080 :=
  screenB577900Block06016_06048.append screenB577900Block06048_06080

def screenB577900Rows06080_06144 : List CellEndpoint := screenB577900Rows06080_06112++screenB577900Rows06112_06144
theorem screenB577900Block06080_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06080 screenB577900Boundary06144 screenB577900Rows06080_06144 :=
  screenB577900Block06080_06112.append screenB577900Block06112_06144

def screenB577900Rows06016_06144 : List CellEndpoint := screenB577900Rows06016_06080++screenB577900Rows06080_06144
theorem screenB577900Block06016_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06016 screenB577900Boundary06144 screenB577900Rows06016_06144 :=
  screenB577900Block06016_06080.append screenB577900Block06080_06144

def screenB577900Rows05888_06144 : List CellEndpoint := screenB577900Rows05888_06016++screenB577900Rows06016_06144
theorem screenB577900Block05888_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05888 screenB577900Boundary06144 screenB577900Rows05888_06144 :=
  screenB577900Block05888_06016.append screenB577900Block06016_06144

def screenB577900Rows05632_06144 : List CellEndpoint := screenB577900Rows05632_05888++screenB577900Rows05888_06144
theorem screenB577900Block05632_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05632 screenB577900Boundary06144 screenB577900Rows05632_06144 :=
  screenB577900Block05632_05888.append screenB577900Block05888_06144

def screenB577900Rows05120_06144 : List CellEndpoint := screenB577900Rows05120_05632++screenB577900Rows05632_06144
theorem screenB577900Block05120_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05120 screenB577900Boundary06144 screenB577900Rows05120_06144 :=
  screenB577900Block05120_05632.append screenB577900Block05632_06144

end V8.RealModel.ScreenGrid
