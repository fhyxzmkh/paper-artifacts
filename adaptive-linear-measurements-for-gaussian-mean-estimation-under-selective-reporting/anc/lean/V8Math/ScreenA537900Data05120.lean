import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows05120_05152 : List CellEndpoint := [
  ⟨4063849,4313309⟩,
  ⟨4063758,4313222⟩,
  ⟨4063667,4313136⟩,
  ⟨4063575,4313050⟩,
  ⟨4063484,4312963⟩,
  ⟨4063393,4312877⟩,
  ⟨4063302,4312791⟩,
  ⟨4063211,4312705⟩,
  ⟨4063120,4312619⟩,
  ⟨4063029,4312532⟩,
  ⟨4062938,4312446⟩,
  ⟨4062847,4312360⟩,
  ⟨4062756,4312274⟩,
  ⟨4062665,4312188⟩,
  ⟨4062575,4312102⟩,
  ⟨4062484,4312015⟩,
  ⟨4062393,4311929⟩,
  ⟨4062302,4311843⟩,
  ⟨4062211,4311757⟩,
  ⟨4062120,4311671⟩,
  ⟨4062029,4311585⟩,
  ⟨4061939,4311499⟩,
  ⟨4061848,4311413⟩,
  ⟨4061757,4311327⟩,
  ⟨4061666,4311241⟩,
  ⟨4061576,4311155⟩,
  ⟨4061485,4311069⟩,
  ⟨4061394,4310983⟩,
  ⟨4061303,4310898⟩,
  ⟨4061213,4310812⟩,
  ⟨4061122,4310726⟩,
  ⟨4061031,4310640⟩
]

theorem screenA537900Block05120_05152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary05152 screenA537900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5120 screenA537900Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05152_05184 : List CellEndpoint := [
  ⟨4060941,4310554⟩,
  ⟨4060850,4310468⟩,
  ⟨4060760,4310382⟩,
  ⟨4060669,4310297⟩,
  ⟨4060578,4310211⟩,
  ⟨4060488,4310125⟩,
  ⟨4060397,4310039⟩,
  ⟨4060307,4309954⟩,
  ⟨4060216,4309868⟩,
  ⟨4060126,4309782⟩,
  ⟨4060035,4309696⟩,
  ⟨4059945,4309611⟩,
  ⟨4059854,4309525⟩,
  ⟨4059764,4309439⟩,
  ⟨4059674,4309354⟩,
  ⟨4059583,4309268⟩,
  ⟨4059493,4309183⟩,
  ⟨4059402,4309097⟩,
  ⟨4059312,4309011⟩,
  ⟨4059222,4308926⟩,
  ⟨4059132,4308840⟩,
  ⟨4059041,4308755⟩,
  ⟨4058951,4308669⟩,
  ⟨4058861,4308584⟩,
  ⟨4058770,4308498⟩,
  ⟨4058680,4308413⟩,
  ⟨4058590,4308327⟩,
  ⟨4058500,4308242⟩,
  ⟨4058410,4308157⟩,
  ⟨4058319,4308071⟩,
  ⟨4058229,4307986⟩,
  ⟨4058139,4307900⟩
]

theorem screenA537900Block05152_05184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05152 screenA537900Boundary05184 screenA537900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5152 screenA537900Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05184_05216 : List CellEndpoint := [
  ⟨4058049,4307815⟩,
  ⟨4057959,4307730⟩,
  ⟨4057869,4307644⟩,
  ⟨4057779,4307559⟩,
  ⟨4057689,4307474⟩,
  ⟨4057599,4307388⟩,
  ⟨4057508,4307303⟩,
  ⟨4057418,4307218⟩,
  ⟨4057328,4307133⟩,
  ⟨4057238,4307047⟩,
  ⟨4057148,4306962⟩,
  ⟨4057059,4306877⟩,
  ⟨4056969,4306792⟩,
  ⟨4056879,4306707⟩,
  ⟨4056789,4306621⟩,
  ⟨4056699,4306536⟩,
  ⟨4056609,4306451⟩,
  ⟨4056519,4306366⟩,
  ⟨4056429,4306281⟩,
  ⟨4056339,4306196⟩,
  ⟨4056250,4306111⟩,
  ⟨4056160,4306026⟩,
  ⟨4056070,4305941⟩,
  ⟨4055980,4305856⟩,
  ⟨4055890,4305771⟩,
  ⟨4055801,4305686⟩,
  ⟨4055711,4305601⟩,
  ⟨4055621,4305516⟩,
  ⟨4055532,4305431⟩,
  ⟨4055442,4305346⟩,
  ⟨4055352,4305261⟩,
  ⟨4055263,4305176⟩
]

theorem screenA537900Block05184_05216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05184 screenA537900Boundary05216 screenA537900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5184 screenA537900Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05216_05248 : List CellEndpoint := [
  ⟨4055173,4305091⟩,
  ⟨4055083,4305006⟩,
  ⟨4054994,4304921⟩,
  ⟨4054904,4304837⟩,
  ⟨4054815,4304752⟩,
  ⟨4054725,4304667⟩,
  ⟨4054636,4304582⟩,
  ⟨4054546,4304497⟩,
  ⟨4054456,4304413⟩,
  ⟨4054367,4304328⟩,
  ⟨4054278,4304243⟩,
  ⟨4054188,4304158⟩,
  ⟨4054099,4304074⟩,
  ⟨4054009,4303989⟩,
  ⟨4053920,4303904⟩,
  ⟨4053830,4303820⟩,
  ⟨4053741,4303735⟩,
  ⟨4053652,4303650⟩,
  ⟨4053562,4303566⟩,
  ⟨4053473,4303481⟩,
  ⟨4053384,4303396⟩,
  ⟨4053294,4303312⟩,
  ⟨4053205,4303227⟩,
  ⟨4053116,4303143⟩,
  ⟨4053026,4303058⟩,
  ⟨4052937,4302974⟩,
  ⟨4052848,4302889⟩,
  ⟨4052759,4302805⟩,
  ⟨4052669,4302720⟩,
  ⟨4052580,4302636⟩,
  ⟨4052491,4302551⟩,
  ⟨4052402,4302467⟩
]

theorem screenA537900Block05216_05248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05216 screenA537900Boundary05248 screenA537900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5216 screenA537900Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05248_05280 : List CellEndpoint := [
  ⟨4052313,4302382⟩,
  ⟨4052224,4302298⟩,
  ⟨4052135,4302214⟩,
  ⟨4052045,4302129⟩,
  ⟨4051956,4302045⟩,
  ⟨4051867,4301961⟩,
  ⟨4051778,4301876⟩,
  ⟨4051689,4301792⟩,
  ⟨4051600,4301708⟩,
  ⟨4051511,4301623⟩,
  ⟨4051422,4301539⟩,
  ⟨4051333,4301455⟩,
  ⟨4051244,4301370⟩,
  ⟨4051155,4301286⟩,
  ⟨4051066,4301202⟩,
  ⟨4050977,4301118⟩,
  ⟨4050889,4301034⟩,
  ⟨4050800,4300949⟩,
  ⟨4050711,4300865⟩,
  ⟨4050622,4300781⟩,
  ⟨4050533,4300697⟩,
  ⟨4050444,4300613⟩,
  ⟨4050355,4300529⟩,
  ⟨4050267,4300445⟩,
  ⟨4050178,4300361⟩,
  ⟨4050089,4300277⟩,
  ⟨4050000,4300193⟩,
  ⟨4049912,4300109⟩,
  ⟨4049823,4300025⟩,
  ⟨4049734,4299941⟩,
  ⟨4049645,4299857⟩,
  ⟨4049557,4299773⟩
]

theorem screenA537900Block05248_05280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05248 screenA537900Boundary05280 screenA537900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5248 screenA537900Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05280_05312 : List CellEndpoint := [
  ⟨4049468,4299689⟩,
  ⟨4049379,4299605⟩,
  ⟨4049291,4299521⟩,
  ⟨4049202,4299437⟩,
  ⟨4049114,4299353⟩,
  ⟨4049025,4299269⟩,
  ⟨4048936,4299185⟩,
  ⟨4048848,4299101⟩,
  ⟨4048759,4299017⟩,
  ⟨4048671,4298934⟩,
  ⟨4048582,4298850⟩,
  ⟨4048494,4298766⟩,
  ⟨4048405,4298682⟩,
  ⟨4048317,4298598⟩,
  ⟨4048228,4298515⟩,
  ⟨4048140,4298431⟩,
  ⟨4048052,4298347⟩,
  ⟨4047963,4298264⟩,
  ⟨4047875,4298180⟩,
  ⟨4047786,4298096⟩,
  ⟨4047698,4298012⟩,
  ⟨4047610,4297929⟩,
  ⟨4047521,4297845⟩,
  ⟨4047433,4297762⟩,
  ⟨4047345,4297678⟩,
  ⟨4047256,4297594⟩,
  ⟨4047168,4297511⟩,
  ⟨4047080,4297427⟩,
  ⟨4046992,4297344⟩,
  ⟨4046903,4297260⟩,
  ⟨4046815,4297177⟩,
  ⟨4046727,4297093⟩
]

theorem screenA537900Block05280_05312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05280 screenA537900Boundary05312 screenA537900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5280 screenA537900Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05312_05344 : List CellEndpoint := [
  ⟨4046639,4297010⟩,
  ⟨4046551,4296926⟩,
  ⟨4046462,4296843⟩,
  ⟨4046374,4296759⟩,
  ⟨4046286,4296676⟩,
  ⟨4046198,4296592⟩,
  ⟨4046110,4296509⟩,
  ⟨4046022,4296425⟩,
  ⟨4045934,4296342⟩,
  ⟨4045846,4296259⟩,
  ⟨4045758,4296175⟩,
  ⟨4045670,4296092⟩,
  ⟨4045582,4296009⟩,
  ⟨4045494,4295925⟩,
  ⟨4045406,4295842⟩,
  ⟨4045318,4295759⟩,
  ⟨4045230,4295676⟩,
  ⟨4045142,4295592⟩,
  ⟨4045054,4295509⟩,
  ⟨4044966,4295426⟩,
  ⟨4044878,4295343⟩,
  ⟨4044790,4295259⟩,
  ⟨4044702,4295176⟩,
  ⟨4044615,4295093⟩,
  ⟨4044527,4295010⟩,
  ⟨4044439,4294927⟩,
  ⟨4044351,4294844⟩,
  ⟨4044263,4294760⟩,
  ⟨4044176,4294677⟩,
  ⟨4044088,4294594⟩,
  ⟨4044000,4294511⟩,
  ⟨4043912,4294428⟩
]

theorem screenA537900Block05312_05344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05312 screenA537900Boundary05344 screenA537900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5312 screenA537900Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05344_05376 : List CellEndpoint := [
  ⟨4043825,4294345⟩,
  ⟨4043737,4294262⟩,
  ⟨4043649,4294179⟩,
  ⟨4043562,4294096⟩,
  ⟨4043474,4294013⟩,
  ⟨4043386,4293930⟩,
  ⟨4043299,4293847⟩,
  ⟨4043211,4293764⟩,
  ⟨4043123,4293681⟩,
  ⟨4043036,4293598⟩,
  ⟨4042948,4293515⟩,
  ⟨4042861,4293433⟩,
  ⟨4042773,4293350⟩,
  ⟨4042686,4293267⟩,
  ⟨4042598,4293184⟩,
  ⟨4042511,4293101⟩,
  ⟨4042423,4293018⟩,
  ⟨4042336,4292935⟩,
  ⟨4042248,4292853⟩,
  ⟨4042161,4292770⟩,
  ⟨4042073,4292687⟩,
  ⟨4041986,4292604⟩,
  ⟨4041899,4292522⟩,
  ⟨4041811,4292439⟩,
  ⟨4041724,4292356⟩,
  ⟨4041637,4292274⟩,
  ⟨4041549,4292191⟩,
  ⟨4041462,4292108⟩,
  ⟨4041375,4292025⟩,
  ⟨4041287,4291943⟩,
  ⟨4041200,4291860⟩,
  ⟨4041113,4291778⟩
]

theorem screenA537900Block05344_05376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05344 screenA537900Boundary05376 screenA537900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5344 screenA537900Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05376_05408 : List CellEndpoint := [
  ⟨4041026,4291695⟩,
  ⟨4040938,4291612⟩,
  ⟨4040851,4291530⟩,
  ⟨4040764,4291447⟩,
  ⟨4040677,4291365⟩,
  ⟨4040589,4291282⟩,
  ⟨4040502,4291200⟩,
  ⟨4040415,4291117⟩,
  ⟨4040328,4291035⟩,
  ⟨4040241,4290952⟩,
  ⟨4040154,4290870⟩,
  ⟨4040067,4290787⟩,
  ⟨4039980,4290705⟩,
  ⟨4039893,4290623⟩,
  ⟨4039806,4290540⟩,
  ⟨4039719,4290458⟩,
  ⟨4039631,4290375⟩,
  ⟨4039544,4290293⟩,
  ⟨4039458,4290211⟩,
  ⟨4039371,4290128⟩,
  ⟨4039284,4290046⟩,
  ⟨4039197,4289964⟩,
  ⟨4039110,4289881⟩,
  ⟨4039023,4289799⟩,
  ⟨4038936,4289717⟩,
  ⟨4038849,4289635⟩,
  ⟨4038762,4289552⟩,
  ⟨4038675,4289470⟩,
  ⟨4038588,4289388⟩,
  ⟨4038502,4289306⟩,
  ⟨4038415,4289224⟩,
  ⟨4038328,4289141⟩
]

theorem screenA537900Block05376_05408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05376 screenA537900Boundary05408 screenA537900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5376 screenA537900Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05408_05440 : List CellEndpoint := [
  ⟨4038241,4289059⟩,
  ⟨4038154,4288977⟩,
  ⟨4038068,4288895⟩,
  ⟨4037981,4288813⟩,
  ⟨4037894,4288731⟩,
  ⟨4037807,4288649⟩,
  ⟨4037721,4288567⟩,
  ⟨4037634,4288485⟩,
  ⟨4037547,4288402⟩,
  ⟨4037461,4288320⟩,
  ⟨4037374,4288238⟩,
  ⟨4037287,4288156⟩,
  ⟨4037201,4288074⟩,
  ⟨4037114,4287992⟩,
  ⟨4037028,4287910⟩,
  ⟨4036941,4287829⟩,
  ⟨4036855,4287747⟩,
  ⟨4036768,4287665⟩,
  ⟨4036681,4287583⟩,
  ⟨4036595,4287501⟩,
  ⟨4036508,4287419⟩,
  ⟨4036422,4287337⟩,
  ⟨4036335,4287255⟩,
  ⟨4036249,4287173⟩,
  ⟨4036163,4287092⟩,
  ⟨4036076,4287010⟩,
  ⟨4035990,4286928⟩,
  ⟨4035903,4286846⟩,
  ⟨4035817,4286764⟩,
  ⟨4035731,4286683⟩,
  ⟨4035644,4286601⟩,
  ⟨4035558,4286519⟩
]

theorem screenA537900Block05408_05440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05408 screenA537900Boundary05440 screenA537900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5408 screenA537900Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05440_05472 : List CellEndpoint := [
  ⟨4035472,4286437⟩,
  ⟨4035385,4286356⟩,
  ⟨4035299,4286274⟩,
  ⟨4035213,4286192⟩,
  ⟨4035126,4286111⟩,
  ⟨4035040,4286029⟩,
  ⟨4034954,4285947⟩,
  ⟨4034868,4285866⟩,
  ⟨4034781,4285784⟩,
  ⟨4034695,4285703⟩,
  ⟨4034609,4285621⟩,
  ⟨4034523,4285539⟩,
  ⟨4034437,4285458⟩,
  ⟨4034351,4285376⟩,
  ⟨4034264,4285295⟩,
  ⟨4034178,4285213⟩,
  ⟨4034092,4285132⟩,
  ⟨4034006,4285050⟩,
  ⟨4033920,4284969⟩,
  ⟨4033834,4284887⟩,
  ⟨4033748,4284806⟩,
  ⟨4033662,4284725⟩,
  ⟨4033576,4284643⟩,
  ⟨4033490,4284562⟩,
  ⟨4033404,4284480⟩,
  ⟨4033318,4284399⟩,
  ⟨4033232,4284318⟩,
  ⟨4033146,4284236⟩,
  ⟨4033060,4284155⟩,
  ⟨4032974,4284074⟩,
  ⟨4032888,4283992⟩,
  ⟨4032802,4283911⟩
]

theorem screenA537900Block05440_05472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05440 screenA537900Boundary05472 screenA537900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5440 screenA537900Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05472_05504 : List CellEndpoint := [
  ⟨4032716,4283830⟩,
  ⟨4032631,4283748⟩,
  ⟨4032545,4283667⟩,
  ⟨4032459,4283586⟩,
  ⟨4032373,4283505⟩,
  ⟨4032287,4283423⟩,
  ⟨4032201,4283342⟩,
  ⟨4032116,4283261⟩,
  ⟨4032030,4283180⟩,
  ⟨4031944,4283099⟩,
  ⟨4031858,4283018⟩,
  ⟨4031773,4282936⟩,
  ⟨4031687,4282855⟩,
  ⟨4031601,4282774⟩,
  ⟨4031516,4282693⟩,
  ⟨4031430,4282612⟩,
  ⟨4031344,4282531⟩,
  ⟨4031259,4282450⟩,
  ⟨4031173,4282369⟩,
  ⟨4031087,4282288⟩,
  ⟨4031002,4282207⟩,
  ⟨4030916,4282126⟩,
  ⟨4030831,4282045⟩,
  ⟨4030745,4281964⟩,
  ⟨4030659,4281883⟩,
  ⟨4030574,4281802⟩,
  ⟨4030488,4281721⟩,
  ⟨4030403,4281640⟩,
  ⟨4030317,4281559⟩,
  ⟨4030232,4281478⟩,
  ⟨4030146,4281397⟩,
  ⟨4030061,4281316⟩
]

theorem screenA537900Block05472_05504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05472 screenA537900Boundary05504 screenA537900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5472 screenA537900Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05504_05536 : List CellEndpoint := [
  ⟨4029976,4281236⟩,
  ⟨4029890,4281155⟩,
  ⟨4029805,4281074⟩,
  ⟨4029719,4280993⟩,
  ⟨4029634,4280912⟩,
  ⟨4029549,4280832⟩,
  ⟨4029463,4280751⟩,
  ⟨4029378,4280670⟩,
  ⟨4029293,4280589⟩,
  ⟨4029207,4280509⟩,
  ⟨4029122,4280428⟩,
  ⟨4029037,4280347⟩,
  ⟨4028951,4280266⟩,
  ⟨4028866,4280186⟩,
  ⟨4028781,4280105⟩,
  ⟨4028696,4280024⟩,
  ⟨4028610,4279944⟩,
  ⟨4028525,4279863⟩,
  ⟨4028440,4279782⟩,
  ⟨4028355,4279702⟩,
  ⟨4028270,4279621⟩,
  ⟨4028185,4279541⟩,
  ⟨4028099,4279460⟩,
  ⟨4028014,4279380⟩,
  ⟨4027929,4279299⟩,
  ⟨4027844,4279219⟩,
  ⟨4027759,4279138⟩,
  ⟨4027674,4279058⟩,
  ⟨4027589,4278977⟩,
  ⟨4027504,4278897⟩,
  ⟨4027419,4278816⟩,
  ⟨4027334,4278736⟩
]

theorem screenA537900Block05504_05536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05504 screenA537900Boundary05536 screenA537900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5504 screenA537900Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05536_05568 : List CellEndpoint := [
  ⟨4027249,4278655⟩,
  ⟨4027164,4278575⟩,
  ⟨4027079,4278494⟩,
  ⟨4026994,4278414⟩,
  ⟨4026909,4278334⟩,
  ⟨4026824,4278253⟩,
  ⟨4026739,4278173⟩,
  ⟨4026654,4278093⟩,
  ⟨4026569,4278012⟩,
  ⟨4026484,4277932⟩,
  ⟨4026400,4277852⟩,
  ⟨4026315,4277771⟩,
  ⟨4026230,4277691⟩,
  ⟨4026145,4277611⟩,
  ⟨4026060,4277531⟩,
  ⟨4025976,4277450⟩,
  ⟨4025891,4277370⟩,
  ⟨4025806,4277290⟩,
  ⟨4025721,4277210⟩,
  ⟨4025637,4277129⟩,
  ⟨4025552,4277049⟩,
  ⟨4025467,4276969⟩,
  ⟨4025382,4276889⟩,
  ⟨4025298,4276809⟩,
  ⟨4025213,4276729⟩,
  ⟨4025128,4276649⟩,
  ⟨4025044,4276569⟩,
  ⟨4024959,4276488⟩,
  ⟨4024875,4276408⟩,
  ⟨4024790,4276328⟩,
  ⟨4024705,4276248⟩,
  ⟨4024621,4276168⟩
]

theorem screenA537900Block05536_05568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05536 screenA537900Boundary05568 screenA537900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5536 screenA537900Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05568_05600 : List CellEndpoint := [
  ⟨4024536,4276088⟩,
  ⟨4024452,4276008⟩,
  ⟨4024367,4275928⟩,
  ⟨4024283,4275848⟩,
  ⟨4024198,4275768⟩,
  ⟨4024114,4275688⟩,
  ⟨4024029,4275608⟩,
  ⟨4023945,4275528⟩,
  ⟨4023860,4275449⟩,
  ⟨4023776,4275369⟩,
  ⟨4023691,4275289⟩,
  ⟨4023607,4275209⟩,
  ⟨4023523,4275129⟩,
  ⟨4023438,4275049⟩,
  ⟨4023354,4274969⟩,
  ⟨4023269,4274890⟩,
  ⟨4023185,4274810⟩,
  ⟨4023101,4274730⟩,
  ⟨4023016,4274650⟩,
  ⟨4022932,4274570⟩,
  ⟨4022848,4274491⟩,
  ⟨4022764,4274411⟩,
  ⟨4022679,4274331⟩,
  ⟨4022595,4274251⟩,
  ⟨4022511,4274172⟩,
  ⟨4022427,4274092⟩,
  ⟨4022342,4274012⟩,
  ⟨4022258,4273933⟩,
  ⟨4022174,4273853⟩,
  ⟨4022090,4273773⟩,
  ⟨4022006,4273694⟩,
  ⟨4021921,4273614⟩
]

theorem screenA537900Block05568_05600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05568 screenA537900Boundary05600 screenA537900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5568 screenA537900Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05600_05632 : List CellEndpoint := [
  ⟨4021837,4273535⟩,
  ⟨4021753,4273455⟩,
  ⟨4021669,4273375⟩,
  ⟨4021585,4273296⟩,
  ⟨4021501,4273216⟩,
  ⟨4021417,4273137⟩,
  ⟨4021333,4273057⟩,
  ⟨4021249,4272978⟩,
  ⟨4021165,4272898⟩,
  ⟨4021081,4272819⟩,
  ⟨4020997,4272739⟩,
  ⟨4020913,4272660⟩,
  ⟨4020829,4272580⟩,
  ⟨4020745,4272501⟩,
  ⟨4020661,4272422⟩,
  ⟨4020577,4272342⟩,
  ⟨4020493,4272263⟩,
  ⟨4020409,4272183⟩,
  ⟨4020325,4272104⟩,
  ⟨4020241,4272025⟩,
  ⟨4020158,4271945⟩,
  ⟨4020074,4271866⟩,
  ⟨4019990,4271787⟩,
  ⟨4019906,4271707⟩,
  ⟨4019822,4271628⟩,
  ⟨4019738,4271549⟩,
  ⟨4019655,4271469⟩,
  ⟨4019571,4271390⟩,
  ⟨4019487,4271311⟩,
  ⟨4019403,4271232⟩,
  ⟨4019320,4271153⟩,
  ⟨4019236,4271073⟩
]

theorem screenA537900Block05600_05632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05600 screenA537900Boundary05632 screenA537900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5600 screenA537900Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05120_05184 : List CellEndpoint := screenA537900Rows05120_05152++screenA537900Rows05152_05184
theorem screenA537900Block05120_05184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary05184 screenA537900Rows05120_05184 :=
  screenA537900Block05120_05152.append screenA537900Block05152_05184

def screenA537900Rows05184_05248 : List CellEndpoint := screenA537900Rows05184_05216++screenA537900Rows05216_05248
theorem screenA537900Block05184_05248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05184 screenA537900Boundary05248 screenA537900Rows05184_05248 :=
  screenA537900Block05184_05216.append screenA537900Block05216_05248

def screenA537900Rows05120_05248 : List CellEndpoint := screenA537900Rows05120_05184++screenA537900Rows05184_05248
theorem screenA537900Block05120_05248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary05248 screenA537900Rows05120_05248 :=
  screenA537900Block05120_05184.append screenA537900Block05184_05248

def screenA537900Rows05248_05312 : List CellEndpoint := screenA537900Rows05248_05280++screenA537900Rows05280_05312
theorem screenA537900Block05248_05312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05248 screenA537900Boundary05312 screenA537900Rows05248_05312 :=
  screenA537900Block05248_05280.append screenA537900Block05280_05312

def screenA537900Rows05312_05376 : List CellEndpoint := screenA537900Rows05312_05344++screenA537900Rows05344_05376
theorem screenA537900Block05312_05376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05312 screenA537900Boundary05376 screenA537900Rows05312_05376 :=
  screenA537900Block05312_05344.append screenA537900Block05344_05376

def screenA537900Rows05248_05376 : List CellEndpoint := screenA537900Rows05248_05312++screenA537900Rows05312_05376
theorem screenA537900Block05248_05376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05248 screenA537900Boundary05376 screenA537900Rows05248_05376 :=
  screenA537900Block05248_05312.append screenA537900Block05312_05376

def screenA537900Rows05120_05376 : List CellEndpoint := screenA537900Rows05120_05248++screenA537900Rows05248_05376
theorem screenA537900Block05120_05376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary05376 screenA537900Rows05120_05376 :=
  screenA537900Block05120_05248.append screenA537900Block05248_05376

def screenA537900Rows05376_05440 : List CellEndpoint := screenA537900Rows05376_05408++screenA537900Rows05408_05440
theorem screenA537900Block05376_05440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05376 screenA537900Boundary05440 screenA537900Rows05376_05440 :=
  screenA537900Block05376_05408.append screenA537900Block05408_05440

def screenA537900Rows05440_05504 : List CellEndpoint := screenA537900Rows05440_05472++screenA537900Rows05472_05504
theorem screenA537900Block05440_05504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05440 screenA537900Boundary05504 screenA537900Rows05440_05504 :=
  screenA537900Block05440_05472.append screenA537900Block05472_05504

def screenA537900Rows05376_05504 : List CellEndpoint := screenA537900Rows05376_05440++screenA537900Rows05440_05504
theorem screenA537900Block05376_05504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05376 screenA537900Boundary05504 screenA537900Rows05376_05504 :=
  screenA537900Block05376_05440.append screenA537900Block05440_05504

def screenA537900Rows05504_05568 : List CellEndpoint := screenA537900Rows05504_05536++screenA537900Rows05536_05568
theorem screenA537900Block05504_05568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05504 screenA537900Boundary05568 screenA537900Rows05504_05568 :=
  screenA537900Block05504_05536.append screenA537900Block05536_05568

def screenA537900Rows05568_05632 : List CellEndpoint := screenA537900Rows05568_05600++screenA537900Rows05600_05632
theorem screenA537900Block05568_05632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05568 screenA537900Boundary05632 screenA537900Rows05568_05632 :=
  screenA537900Block05568_05600.append screenA537900Block05600_05632

def screenA537900Rows05504_05632 : List CellEndpoint := screenA537900Rows05504_05568++screenA537900Rows05568_05632
theorem screenA537900Block05504_05632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05504 screenA537900Boundary05632 screenA537900Rows05504_05632 :=
  screenA537900Block05504_05568.append screenA537900Block05568_05632

def screenA537900Rows05376_05632 : List CellEndpoint := screenA537900Rows05376_05504++screenA537900Rows05504_05632
theorem screenA537900Block05376_05632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05376 screenA537900Boundary05632 screenA537900Rows05376_05632 :=
  screenA537900Block05376_05504.append screenA537900Block05504_05632

def screenA537900Rows05120_05632 : List CellEndpoint := screenA537900Rows05120_05376++screenA537900Rows05376_05632
theorem screenA537900Block05120_05632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary05632 screenA537900Rows05120_05632 :=
  screenA537900Block05120_05376.append screenA537900Block05376_05632

end V8.RealModel.ScreenGrid
