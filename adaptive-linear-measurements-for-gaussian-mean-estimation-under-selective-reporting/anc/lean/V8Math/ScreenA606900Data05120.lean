import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows05120_05152 : List CellEndpoint := [
  ⟨4092181,4340152⟩,
  ⟨4092091,4340066⟩,
  ⟨4092000,4339980⟩,
  ⟨4091910,4339895⟩,
  ⟨4091819,4339809⟩,
  ⟨4091729,4339723⟩,
  ⟨4091638,4339637⟩,
  ⟨4091548,4339552⟩,
  ⟨4091457,4339466⟩,
  ⟨4091367,4339380⟩,
  ⟨4091277,4339294⟩,
  ⟨4091186,4339209⟩,
  ⟨4091096,4339123⟩,
  ⟨4091006,4339038⟩,
  ⟨4090915,4338952⟩,
  ⟨4090825,4338866⟩,
  ⟨4090735,4338781⟩,
  ⟨4090644,4338695⟩,
  ⟨4090554,4338610⟩,
  ⟨4090464,4338524⟩,
  ⟨4090374,4338438⟩,
  ⟨4090283,4338353⟩,
  ⟨4090193,4338267⟩,
  ⟨4090103,4338182⟩,
  ⟨4090013,4338096⟩,
  ⟨4089923,4338011⟩,
  ⟨4089832,4337925⟩,
  ⟨4089742,4337840⟩,
  ⟨4089652,4337755⟩,
  ⟨4089562,4337669⟩,
  ⟨4089472,4337584⟩,
  ⟨4089382,4337498⟩
]

theorem screenA606900Block05120_05152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary05152 screenA606900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5120 screenA606900Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05152_05184 : List CellEndpoint := [
  ⟨4089292,4337413⟩,
  ⟨4089202,4337328⟩,
  ⟨4089112,4337242⟩,
  ⟨4089022,4337157⟩,
  ⟨4088932,4337072⟩,
  ⟨4088842,4336987⟩,
  ⟨4088752,4336901⟩,
  ⟨4088662,4336816⟩,
  ⟨4088572,4336731⟩,
  ⟨4088482,4336646⟩,
  ⟨4088392,4336560⟩,
  ⟨4088302,4336475⟩,
  ⟨4088212,4336390⟩,
  ⟨4088123,4336305⟩,
  ⟨4088033,4336220⟩,
  ⟨4087943,4336135⟩,
  ⟨4087853,4336049⟩,
  ⟨4087763,4335964⟩,
  ⟨4087674,4335879⟩,
  ⟨4087584,4335794⟩,
  ⟨4087494,4335709⟩,
  ⟨4087404,4335624⟩,
  ⟨4087315,4335539⟩,
  ⟨4087225,4335454⟩,
  ⟨4087135,4335369⟩,
  ⟨4087046,4335284⟩,
  ⟨4086956,4335199⟩,
  ⟨4086866,4335114⟩,
  ⟨4086777,4335029⟩,
  ⟨4086687,4334944⟩,
  ⟨4086598,4334859⟩,
  ⟨4086508,4334774⟩
]

theorem screenA606900Block05152_05184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05152 screenA606900Boundary05184 screenA606900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5152 screenA606900Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05184_05216 : List CellEndpoint := [
  ⟨4086418,4334690⟩,
  ⟨4086329,4334605⟩,
  ⟨4086239,4334520⟩,
  ⟨4086150,4334435⟩,
  ⟨4086060,4334350⟩,
  ⟨4085971,4334265⟩,
  ⟨4085881,4334181⟩,
  ⟨4085792,4334096⟩,
  ⟨4085703,4334011⟩,
  ⟨4085613,4333926⟩,
  ⟨4085524,4333842⟩,
  ⟨4085434,4333757⟩,
  ⟨4085345,4333672⟩,
  ⟨4085256,4333587⟩,
  ⟨4085166,4333503⟩,
  ⟨4085077,4333418⟩,
  ⟨4084988,4333333⟩,
  ⟨4084898,4333249⟩,
  ⟨4084809,4333164⟩,
  ⟨4084720,4333080⟩,
  ⟨4084631,4332995⟩,
  ⟨4084541,4332910⟩,
  ⟨4084452,4332826⟩,
  ⟨4084363,4332741⟩,
  ⟨4084274,4332657⟩,
  ⟨4084185,4332572⟩,
  ⟨4084095,4332488⟩,
  ⟨4084006,4332403⟩,
  ⟨4083917,4332319⟩,
  ⟨4083828,4332234⟩,
  ⟨4083739,4332150⟩,
  ⟨4083650,4332066⟩
]

theorem screenA606900Block05184_05216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05184 screenA606900Boundary05216 screenA606900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5184 screenA606900Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05216_05248 : List CellEndpoint := [
  ⟨4083561,4331981⟩,
  ⟨4083472,4331897⟩,
  ⟨4083383,4331812⟩,
  ⟨4083294,4331728⟩,
  ⟨4083205,4331644⟩,
  ⟨4083116,4331559⟩,
  ⟨4083027,4331475⟩,
  ⟨4082938,4331391⟩,
  ⟨4082849,4331306⟩,
  ⟨4082760,4331222⟩,
  ⟨4082671,4331138⟩,
  ⟨4082582,4331054⟩,
  ⟨4082493,4330969⟩,
  ⟨4082404,4330885⟩,
  ⟨4082316,4330801⟩,
  ⟨4082227,4330717⟩,
  ⟨4082138,4330633⟩,
  ⟨4082049,4330548⟩,
  ⟨4081960,4330464⟩,
  ⟨4081872,4330380⟩,
  ⟨4081783,4330296⟩,
  ⟨4081694,4330212⟩,
  ⟨4081605,4330128⟩,
  ⟨4081517,4330044⟩,
  ⟨4081428,4329960⟩,
  ⟨4081339,4329876⟩,
  ⟨4081251,4329792⟩,
  ⟨4081162,4329708⟩,
  ⟨4081073,4329624⟩,
  ⟨4080985,4329540⟩,
  ⟨4080896,4329456⟩,
  ⟨4080808,4329372⟩
]

theorem screenA606900Block05216_05248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05216 screenA606900Boundary05248 screenA606900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5216 screenA606900Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05248_05280 : List CellEndpoint := [
  ⟨4080719,4329288⟩,
  ⟨4080630,4329204⟩,
  ⟨4080542,4329120⟩,
  ⟨4080453,4329036⟩,
  ⟨4080365,4328952⟩,
  ⟨4080276,4328868⟩,
  ⟨4080188,4328784⟩,
  ⟨4080099,4328701⟩,
  ⟨4080011,4328617⟩,
  ⟨4079922,4328533⟩,
  ⟨4079834,4328449⟩,
  ⟨4079746,4328365⟩,
  ⟨4079657,4328282⟩,
  ⟨4079569,4328198⟩,
  ⟨4079480,4328114⟩,
  ⟨4079392,4328030⟩,
  ⟨4079304,4327947⟩,
  ⟨4079215,4327863⟩,
  ⟨4079127,4327779⟩,
  ⟨4079039,4327696⟩,
  ⟨4078951,4327612⟩,
  ⟨4078862,4327528⟩,
  ⟨4078774,4327445⟩,
  ⟨4078686,4327361⟩,
  ⟨4078598,4327278⟩,
  ⟨4078509,4327194⟩,
  ⟨4078421,4327110⟩,
  ⟨4078333,4327027⟩,
  ⟨4078245,4326943⟩,
  ⟨4078157,4326860⟩,
  ⟨4078069,4326776⟩,
  ⟨4077981,4326693⟩
]

theorem screenA606900Block05248_05280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05248 screenA606900Boundary05280 screenA606900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5248 screenA606900Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05280_05312 : List CellEndpoint := [
  ⟨4077893,4326609⟩,
  ⟨4077804,4326526⟩,
  ⟨4077716,4326442⟩,
  ⟨4077628,4326359⟩,
  ⟨4077540,4326276⟩,
  ⟨4077452,4326192⟩,
  ⟨4077364,4326109⟩,
  ⟨4077276,4326025⟩,
  ⟨4077188,4325942⟩,
  ⟨4077100,4325859⟩,
  ⟨4077012,4325775⟩,
  ⟨4076924,4325692⟩,
  ⟨4076837,4325609⟩,
  ⟨4076749,4325525⟩,
  ⟨4076661,4325442⟩,
  ⟨4076573,4325359⟩,
  ⟨4076485,4325276⟩,
  ⟨4076397,4325192⟩,
  ⟨4076309,4325109⟩,
  ⟨4076222,4325026⟩,
  ⟨4076134,4324943⟩,
  ⟨4076046,4324860⟩,
  ⟨4075958,4324776⟩,
  ⟨4075870,4324693⟩,
  ⟨4075783,4324610⟩,
  ⟨4075695,4324527⟩,
  ⟨4075607,4324444⟩,
  ⟨4075520,4324361⟩,
  ⟨4075432,4324278⟩,
  ⟨4075344,4324195⟩,
  ⟨4075257,4324112⟩,
  ⟨4075169,4324029⟩
]

theorem screenA606900Block05280_05312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05280 screenA606900Boundary05312 screenA606900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5280 screenA606900Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05312_05344 : List CellEndpoint := [
  ⟨4075081,4323945⟩,
  ⟨4074994,4323862⟩,
  ⟨4074906,4323779⟩,
  ⟨4074819,4323697⟩,
  ⟨4074731,4323614⟩,
  ⟨4074643,4323531⟩,
  ⟨4074556,4323448⟩,
  ⟨4074468,4323365⟩,
  ⟨4074381,4323282⟩,
  ⟨4074293,4323199⟩,
  ⟨4074206,4323116⟩,
  ⟨4074119,4323033⟩,
  ⟨4074031,4322950⟩,
  ⟨4073944,4322867⟩,
  ⟨4073856,4322785⟩,
  ⟨4073769,4322702⟩,
  ⟨4073681,4322619⟩,
  ⟨4073594,4322536⟩,
  ⟨4073507,4322453⟩,
  ⟨4073419,4322371⟩,
  ⟨4073332,4322288⟩,
  ⟨4073245,4322205⟩,
  ⟨4073157,4322123⟩,
  ⟨4073070,4322040⟩,
  ⟨4072983,4321957⟩,
  ⟨4072896,4321874⟩,
  ⟨4072808,4321792⟩,
  ⟨4072721,4321709⟩,
  ⟨4072634,4321627⟩,
  ⟨4072547,4321544⟩,
  ⟨4072460,4321461⟩,
  ⟨4072372,4321379⟩
]

theorem screenA606900Block05312_05344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05312 screenA606900Boundary05344 screenA606900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5312 screenA606900Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05344_05376 : List CellEndpoint := [
  ⟨4072285,4321296⟩,
  ⟨4072198,4321214⟩,
  ⟨4072111,4321131⟩,
  ⟨4072024,4321049⟩,
  ⟨4071937,4320966⟩,
  ⟨4071850,4320884⟩,
  ⟨4071763,4320801⟩,
  ⟨4071676,4320719⟩,
  ⟨4071589,4320636⟩,
  ⟨4071502,4320554⟩,
  ⟨4071415,4320471⟩,
  ⟨4071328,4320389⟩,
  ⟨4071241,4320306⟩,
  ⟨4071154,4320224⟩,
  ⟨4071067,4320142⟩,
  ⟨4070980,4320059⟩,
  ⟨4070893,4319977⟩,
  ⟨4070806,4319895⟩,
  ⟨4070719,4319812⟩,
  ⟨4070632,4319730⟩,
  ⟨4070545,4319648⟩,
  ⟨4070459,4319565⟩,
  ⟨4070372,4319483⟩,
  ⟨4070285,4319401⟩,
  ⟨4070198,4319319⟩,
  ⟨4070111,4319236⟩,
  ⟨4070025,4319154⟩,
  ⟨4069938,4319072⟩,
  ⟨4069851,4318990⟩,
  ⟨4069764,4318908⟩,
  ⟨4069678,4318826⟩,
  ⟨4069591,4318743⟩
]

theorem screenA606900Block05344_05376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05344 screenA606900Boundary05376 screenA606900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5344 screenA606900Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05376_05408 : List CellEndpoint := [
  ⟨4069504,4318661⟩,
  ⟨4069418,4318579⟩,
  ⟨4069331,4318497⟩,
  ⟨4069244,4318415⟩,
  ⟨4069158,4318333⟩,
  ⟨4069071,4318251⟩,
  ⟨4068984,4318169⟩,
  ⟨4068898,4318087⟩,
  ⟨4068811,4318005⟩,
  ⟨4068725,4317923⟩,
  ⟨4068638,4317841⟩,
  ⟨4068552,4317759⟩,
  ⟨4068465,4317677⟩,
  ⟨4068379,4317595⟩,
  ⟨4068292,4317513⟩,
  ⟨4068206,4317431⟩,
  ⟨4068119,4317349⟩,
  ⟨4068033,4317267⟩,
  ⟨4067946,4317185⟩,
  ⟨4067860,4317103⟩,
  ⟨4067774,4317022⟩,
  ⟨4067687,4316940⟩,
  ⟨4067601,4316858⟩,
  ⟨4067514,4316776⟩,
  ⟨4067428,4316694⟩,
  ⟨4067342,4316613⟩,
  ⟨4067255,4316531⟩,
  ⟨4067169,4316449⟩,
  ⟨4067083,4316367⟩,
  ⟨4066997,4316286⟩,
  ⟨4066910,4316204⟩,
  ⟨4066824,4316122⟩
]

theorem screenA606900Block05376_05408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05376 screenA606900Boundary05408 screenA606900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5376 screenA606900Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05408_05440 : List CellEndpoint := [
  ⟨4066738,4316040⟩,
  ⟨4066652,4315959⟩,
  ⟨4066565,4315877⟩,
  ⟨4066479,4315795⟩,
  ⟨4066393,4315714⟩,
  ⟨4066307,4315632⟩,
  ⟨4066221,4315551⟩,
  ⟨4066135,4315469⟩,
  ⟨4066049,4315387⟩,
  ⟨4065962,4315306⟩,
  ⟨4065876,4315224⟩,
  ⟨4065790,4315143⟩,
  ⟨4065704,4315061⟩,
  ⟨4065618,4314980⟩,
  ⟨4065532,4314898⟩,
  ⟨4065446,4314817⟩,
  ⟨4065360,4314735⟩,
  ⟨4065274,4314654⟩,
  ⟨4065188,4314572⟩,
  ⟨4065102,4314491⟩,
  ⟨4065016,4314410⟩,
  ⟨4064930,4314328⟩,
  ⟨4064845,4314247⟩,
  ⟨4064759,4314165⟩,
  ⟨4064673,4314084⟩,
  ⟨4064587,4314003⟩,
  ⟨4064501,4313921⟩,
  ⟨4064415,4313840⟩,
  ⟨4064329,4313759⟩,
  ⟨4064244,4313678⟩,
  ⟨4064158,4313596⟩,
  ⟨4064072,4313515⟩
]

theorem screenA606900Block05408_05440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05408 screenA606900Boundary05440 screenA606900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5408 screenA606900Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05440_05472 : List CellEndpoint := [
  ⟨4063986,4313434⟩,
  ⟨4063900,4313352⟩,
  ⟨4063815,4313271⟩,
  ⟨4063729,4313190⟩,
  ⟨4063643,4313109⟩,
  ⟨4063558,4313028⟩,
  ⟨4063472,4312946⟩,
  ⟨4063386,4312865⟩,
  ⟨4063301,4312784⟩,
  ⟨4063215,4312703⟩,
  ⟨4063129,4312622⟩,
  ⟨4063044,4312541⟩,
  ⟨4062958,4312460⟩,
  ⟨4062872,4312379⟩,
  ⟨4062787,4312298⟩,
  ⟨4062701,4312217⟩,
  ⟨4062616,4312136⟩,
  ⟨4062530,4312055⟩,
  ⟨4062445,4311974⟩,
  ⟨4062359,4311893⟩,
  ⟨4062274,4311812⟩,
  ⟨4062188,4311731⟩,
  ⟨4062103,4311650⟩,
  ⟨4062017,4311569⟩,
  ⟨4061932,4311488⟩,
  ⟨4061846,4311407⟩,
  ⟨4061761,4311326⟩,
  ⟨4061676,4311245⟩,
  ⟨4061590,4311164⟩,
  ⟨4061505,4311083⟩,
  ⟨4061420,4311002⟩,
  ⟨4061334,4310922⟩
]

theorem screenA606900Block05440_05472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05440 screenA606900Boundary05472 screenA606900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5440 screenA606900Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05472_05504 : List CellEndpoint := [
  ⟨4061249,4310841⟩,
  ⟨4061164,4310760⟩,
  ⟨4061078,4310679⟩,
  ⟨4060993,4310598⟩,
  ⟨4060908,4310518⟩,
  ⟨4060822,4310437⟩,
  ⟨4060737,4310356⟩,
  ⟨4060652,4310275⟩,
  ⟨4060567,4310195⟩,
  ⟨4060482,4310114⟩,
  ⟨4060396,4310033⟩,
  ⟨4060311,4309953⟩,
  ⟨4060226,4309872⟩,
  ⟨4060141,4309791⟩,
  ⟨4060056,4309711⟩,
  ⟨4059971,4309630⟩,
  ⟨4059886,4309550⟩,
  ⟨4059801,4309469⟩,
  ⟨4059715,4309388⟩,
  ⟨4059630,4309308⟩,
  ⟨4059545,4309227⟩,
  ⟨4059460,4309147⟩,
  ⟨4059375,4309066⟩,
  ⟨4059290,4308986⟩,
  ⟨4059205,4308905⟩,
  ⟨4059120,4308825⟩,
  ⟨4059035,4308744⟩,
  ⟨4058950,4308664⟩,
  ⟨4058865,4308583⟩,
  ⟨4058781,4308503⟩,
  ⟨4058696,4308422⟩,
  ⟨4058611,4308342⟩
]

theorem screenA606900Block05472_05504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05472 screenA606900Boundary05504 screenA606900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5472 screenA606900Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05504_05536 : List CellEndpoint := [
  ⟨4058526,4308262⟩,
  ⟨4058441,4308181⟩,
  ⟨4058356,4308101⟩,
  ⟨4058271,4308021⟩,
  ⟨4058186,4307940⟩,
  ⟨4058102,4307860⟩,
  ⟨4058017,4307780⟩,
  ⟨4057932,4307699⟩,
  ⟨4057847,4307619⟩,
  ⟨4057763,4307539⟩,
  ⟨4057678,4307458⟩,
  ⟨4057593,4307378⟩,
  ⟨4057508,4307298⟩,
  ⟨4057424,4307218⟩,
  ⟨4057339,4307138⟩,
  ⟨4057254,4307057⟩,
  ⟨4057170,4306977⟩,
  ⟨4057085,4306897⟩,
  ⟨4057000,4306817⟩,
  ⟨4056916,4306737⟩,
  ⟨4056831,4306657⟩,
  ⟨4056747,4306576⟩,
  ⟨4056662,4306496⟩,
  ⟨4056577,4306416⟩,
  ⟨4056493,4306336⟩,
  ⟨4056408,4306256⟩,
  ⟨4056324,4306176⟩,
  ⟨4056239,4306096⟩,
  ⟨4056155,4306016⟩,
  ⟨4056070,4305936⟩,
  ⟨4055986,4305856⟩,
  ⟨4055901,4305776⟩
]

theorem screenA606900Block05504_05536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05504 screenA606900Boundary05536 screenA606900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5504 screenA606900Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05536_05568 : List CellEndpoint := [
  ⟨4055817,4305696⟩,
  ⟨4055733,4305616⟩,
  ⟨4055648,4305536⟩,
  ⟨4055564,4305456⟩,
  ⟨4055479,4305376⟩,
  ⟨4055395,4305296⟩,
  ⟨4055311,4305216⟩,
  ⟨4055226,4305137⟩,
  ⟨4055142,4305057⟩,
  ⟨4055058,4304977⟩,
  ⟨4054973,4304897⟩,
  ⟨4054889,4304817⟩,
  ⟨4054805,4304737⟩,
  ⟨4054720,4304658⟩,
  ⟨4054636,4304578⟩,
  ⟨4054552,4304498⟩,
  ⟨4054468,4304418⟩,
  ⟨4054384,4304338⟩,
  ⟨4054299,4304259⟩,
  ⟨4054215,4304179⟩,
  ⟨4054131,4304099⟩,
  ⟨4054047,4304020⟩,
  ⟨4053963,4303940⟩,
  ⟨4053879,4303860⟩,
  ⟨4053794,4303781⟩,
  ⟨4053710,4303701⟩,
  ⟨4053626,4303621⟩,
  ⟨4053542,4303542⟩,
  ⟨4053458,4303462⟩,
  ⟨4053374,4303382⟩,
  ⟨4053290,4303303⟩,
  ⟨4053206,4303223⟩
]

theorem screenA606900Block05536_05568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05536 screenA606900Boundary05568 screenA606900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5536 screenA606900Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05568_05600 : List CellEndpoint := [
  ⟨4053122,4303144⟩,
  ⟨4053038,4303064⟩,
  ⟨4052954,4302985⟩,
  ⟨4052870,4302905⟩,
  ⟨4052786,4302826⟩,
  ⟨4052702,4302746⟩,
  ⟨4052618,4302667⟩,
  ⟨4052534,4302587⟩,
  ⟨4052450,4302508⟩,
  ⟨4052367,4302428⟩,
  ⟨4052283,4302349⟩,
  ⟨4052199,4302270⟩,
  ⟨4052115,4302190⟩,
  ⟨4052031,4302111⟩,
  ⟨4051947,4302031⟩,
  ⟨4051864,4301952⟩,
  ⟨4051780,4301873⟩,
  ⟨4051696,4301793⟩,
  ⟨4051612,4301714⟩,
  ⟨4051528,4301635⟩,
  ⟨4051445,4301555⟩,
  ⟨4051361,4301476⟩,
  ⟨4051277,4301397⟩,
  ⟨4051194,4301318⟩,
  ⟨4051110,4301238⟩,
  ⟨4051026,4301159⟩,
  ⟨4050943,4301080⟩,
  ⟨4050859,4301001⟩,
  ⟨4050775,4300921⟩,
  ⟨4050692,4300842⟩,
  ⟨4050608,4300763⟩,
  ⟨4050524,4300684⟩
]

theorem screenA606900Block05568_05600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05568 screenA606900Boundary05600 screenA606900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5568 screenA606900Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05600_05632 : List CellEndpoint := [
  ⟨4050441,4300605⟩,
  ⟨4050357,4300526⟩,
  ⟨4050274,4300447⟩,
  ⟨4050190,4300367⟩,
  ⟨4050107,4300288⟩,
  ⟨4050023,4300209⟩,
  ⟨4049940,4300130⟩,
  ⟨4049856,4300051⟩,
  ⟨4049773,4299972⟩,
  ⟨4049689,4299893⟩,
  ⟨4049606,4299814⟩,
  ⟨4049522,4299735⟩,
  ⟨4049439,4299656⟩,
  ⟨4049356,4299577⟩,
  ⟨4049272,4299498⟩,
  ⟨4049189,4299419⟩,
  ⟨4049105,4299340⟩,
  ⟨4049022,4299261⟩,
  ⟨4048939,4299182⟩,
  ⟨4048855,4299103⟩,
  ⟨4048772,4299025⟩,
  ⟨4048689,4298946⟩,
  ⟨4048606,4298867⟩,
  ⟨4048522,4298788⟩,
  ⟨4048439,4298709⟩,
  ⟨4048356,4298630⟩,
  ⟨4048273,4298552⟩,
  ⟨4048189,4298473⟩,
  ⟨4048106,4298394⟩,
  ⟨4048023,4298315⟩,
  ⟨4047940,4298236⟩,
  ⟨4047857,4298158⟩
]

theorem screenA606900Block05600_05632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05600 screenA606900Boundary05632 screenA606900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5600 screenA606900Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05120_05184 : List CellEndpoint := screenA606900Rows05120_05152++screenA606900Rows05152_05184
theorem screenA606900Block05120_05184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary05184 screenA606900Rows05120_05184 :=
  screenA606900Block05120_05152.append screenA606900Block05152_05184

def screenA606900Rows05184_05248 : List CellEndpoint := screenA606900Rows05184_05216++screenA606900Rows05216_05248
theorem screenA606900Block05184_05248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05184 screenA606900Boundary05248 screenA606900Rows05184_05248 :=
  screenA606900Block05184_05216.append screenA606900Block05216_05248

def screenA606900Rows05120_05248 : List CellEndpoint := screenA606900Rows05120_05184++screenA606900Rows05184_05248
theorem screenA606900Block05120_05248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary05248 screenA606900Rows05120_05248 :=
  screenA606900Block05120_05184.append screenA606900Block05184_05248

def screenA606900Rows05248_05312 : List CellEndpoint := screenA606900Rows05248_05280++screenA606900Rows05280_05312
theorem screenA606900Block05248_05312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05248 screenA606900Boundary05312 screenA606900Rows05248_05312 :=
  screenA606900Block05248_05280.append screenA606900Block05280_05312

def screenA606900Rows05312_05376 : List CellEndpoint := screenA606900Rows05312_05344++screenA606900Rows05344_05376
theorem screenA606900Block05312_05376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05312 screenA606900Boundary05376 screenA606900Rows05312_05376 :=
  screenA606900Block05312_05344.append screenA606900Block05344_05376

def screenA606900Rows05248_05376 : List CellEndpoint := screenA606900Rows05248_05312++screenA606900Rows05312_05376
theorem screenA606900Block05248_05376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05248 screenA606900Boundary05376 screenA606900Rows05248_05376 :=
  screenA606900Block05248_05312.append screenA606900Block05312_05376

def screenA606900Rows05120_05376 : List CellEndpoint := screenA606900Rows05120_05248++screenA606900Rows05248_05376
theorem screenA606900Block05120_05376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary05376 screenA606900Rows05120_05376 :=
  screenA606900Block05120_05248.append screenA606900Block05248_05376

def screenA606900Rows05376_05440 : List CellEndpoint := screenA606900Rows05376_05408++screenA606900Rows05408_05440
theorem screenA606900Block05376_05440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05376 screenA606900Boundary05440 screenA606900Rows05376_05440 :=
  screenA606900Block05376_05408.append screenA606900Block05408_05440

def screenA606900Rows05440_05504 : List CellEndpoint := screenA606900Rows05440_05472++screenA606900Rows05472_05504
theorem screenA606900Block05440_05504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05440 screenA606900Boundary05504 screenA606900Rows05440_05504 :=
  screenA606900Block05440_05472.append screenA606900Block05472_05504

def screenA606900Rows05376_05504 : List CellEndpoint := screenA606900Rows05376_05440++screenA606900Rows05440_05504
theorem screenA606900Block05376_05504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05376 screenA606900Boundary05504 screenA606900Rows05376_05504 :=
  screenA606900Block05376_05440.append screenA606900Block05440_05504

def screenA606900Rows05504_05568 : List CellEndpoint := screenA606900Rows05504_05536++screenA606900Rows05536_05568
theorem screenA606900Block05504_05568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05504 screenA606900Boundary05568 screenA606900Rows05504_05568 :=
  screenA606900Block05504_05536.append screenA606900Block05536_05568

def screenA606900Rows05568_05632 : List CellEndpoint := screenA606900Rows05568_05600++screenA606900Rows05600_05632
theorem screenA606900Block05568_05632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05568 screenA606900Boundary05632 screenA606900Rows05568_05632 :=
  screenA606900Block05568_05600.append screenA606900Block05600_05632

def screenA606900Rows05504_05632 : List CellEndpoint := screenA606900Rows05504_05568++screenA606900Rows05568_05632
theorem screenA606900Block05504_05632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05504 screenA606900Boundary05632 screenA606900Rows05504_05632 :=
  screenA606900Block05504_05568.append screenA606900Block05568_05632

def screenA606900Rows05376_05632 : List CellEndpoint := screenA606900Rows05376_05504++screenA606900Rows05504_05632
theorem screenA606900Block05376_05632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05376 screenA606900Boundary05632 screenA606900Rows05376_05632 :=
  screenA606900Block05376_05504.append screenA606900Block05504_05632

def screenA606900Rows05120_05632 : List CellEndpoint := screenA606900Rows05120_05376++screenA606900Rows05376_05632
theorem screenA606900Block05120_05632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary05632 screenA606900Rows05120_05632 :=
  screenA606900Block05120_05376.append screenA606900Block05376_05632

end V8.RealModel.ScreenGrid
