import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows06144_06176 : List CellEndpoint := [
  ⟨3981692,4235575⟩,
  ⟨3981615,4235502⟩,
  ⟨3981537,4235429⟩,
  ⟨3981460,4235356⟩,
  ⟨3981383,4235283⟩,
  ⟨3981305,4235209⟩,
  ⟨3981228,4235136⟩,
  ⟨3981151,4235063⟩,
  ⟨3981073,4234990⟩,
  ⟨3980996,4234917⟩,
  ⟨3980919,4234844⟩,
  ⟨3980841,4234771⟩,
  ⟨3980764,4234698⟩,
  ⟨3980687,4234625⟩,
  ⟨3980610,4234552⟩,
  ⟨3980532,4234479⟩,
  ⟨3980455,4234406⟩,
  ⟨3980378,4234333⟩,
  ⟨3980301,4234260⟩,
  ⟨3980223,4234187⟩,
  ⟨3980146,4234114⟩,
  ⟨3980069,4234041⟩,
  ⟨3979992,4233969⟩,
  ⟨3979915,4233896⟩,
  ⟨3979838,4233823⟩,
  ⟨3979761,4233750⟩,
  ⟨3979683,4233677⟩,
  ⟨3979606,4233604⟩,
  ⟨3979529,4233531⟩,
  ⟨3979452,4233458⟩,
  ⟨3979375,4233386⟩,
  ⟨3979298,4233313⟩
]

theorem screenB546400Block06144_06176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary06176 screenB546400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6144 screenB546400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06176_06208 : List CellEndpoint := [
  ⟨3979221,4233240⟩,
  ⟨3979144,4233167⟩,
  ⟨3979067,4233094⟩,
  ⟨3978990,4233022⟩,
  ⟨3978913,4232949⟩,
  ⟨3978836,4232876⟩,
  ⟨3978759,4232803⟩,
  ⟨3978682,4232731⟩,
  ⟨3978605,4232658⟩,
  ⟨3978528,4232585⟩,
  ⟨3978451,4232513⟩,
  ⟨3978374,4232440⟩,
  ⟨3978297,4232367⟩,
  ⟨3978220,4232295⟩,
  ⟨3978143,4232222⟩,
  ⟨3978066,4232149⟩,
  ⟨3977989,4232077⟩,
  ⟨3977913,4232004⟩,
  ⟨3977836,4231931⟩,
  ⟨3977759,4231859⟩,
  ⟨3977682,4231786⟩,
  ⟨3977605,4231714⟩,
  ⟨3977528,4231641⟩,
  ⟨3977452,4231569⟩,
  ⟨3977375,4231496⟩,
  ⟨3977298,4231423⟩,
  ⟨3977221,4231351⟩,
  ⟨3977144,4231278⟩,
  ⟨3977068,4231206⟩,
  ⟨3976991,4231133⟩,
  ⟨3976914,4231061⟩,
  ⟨3976838,4230988⟩
]

theorem screenB546400Block06176_06208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06176 screenB546400Boundary06208 screenB546400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6176 screenB546400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06208_06240 : List CellEndpoint := [
  ⟨3976761,4230916⟩,
  ⟨3976684,4230844⟩,
  ⟨3976607,4230771⟩,
  ⟨3976531,4230699⟩,
  ⟨3976454,4230626⟩,
  ⟨3976377,4230554⟩,
  ⟨3976301,4230481⟩,
  ⟨3976224,4230409⟩,
  ⟨3976148,4230337⟩,
  ⟨3976071,4230264⟩,
  ⟨3975994,4230192⟩,
  ⟨3975918,4230120⟩,
  ⟨3975841,4230047⟩,
  ⟨3975765,4229975⟩,
  ⟨3975688,4229903⟩,
  ⟨3975612,4229830⟩,
  ⟨3975535,4229758⟩,
  ⟨3975459,4229686⟩,
  ⟨3975382,4229613⟩,
  ⟨3975306,4229541⟩,
  ⟨3975229,4229469⟩,
  ⟨3975153,4229397⟩,
  ⟨3975076,4229324⟩,
  ⟨3975000,4229252⟩,
  ⟨3974923,4229180⟩,
  ⟨3974847,4229108⟩,
  ⟨3974770,4229036⟩,
  ⟨3974694,4228963⟩,
  ⟨3974618,4228891⟩,
  ⟨3974541,4228819⟩,
  ⟨3974465,4228747⟩,
  ⟨3974388,4228675⟩
]

theorem screenB546400Block06208_06240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06208 screenB546400Boundary06240 screenB546400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6208 screenB546400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06240_06272 : List CellEndpoint := [
  ⟨3974312,4228603⟩,
  ⟨3974236,4228531⟩,
  ⟨3974159,4228458⟩,
  ⟨3974083,4228386⟩,
  ⟨3974007,4228314⟩,
  ⟨3973930,4228242⟩,
  ⟨3973854,4228170⟩,
  ⟨3973778,4228098⟩,
  ⟨3973702,4228026⟩,
  ⟨3973625,4227954⟩,
  ⟨3973549,4227882⟩,
  ⟨3973473,4227810⟩,
  ⟨3973397,4227738⟩,
  ⟨3973320,4227666⟩,
  ⟨3973244,4227594⟩,
  ⟨3973168,4227522⟩,
  ⟨3973092,4227450⟩,
  ⟨3973016,4227378⟩,
  ⟨3972939,4227306⟩,
  ⟨3972863,4227234⟩,
  ⟨3972787,4227162⟩,
  ⟨3972711,4227090⟩,
  ⟨3972635,4227019⟩,
  ⟨3972559,4226947⟩,
  ⟨3972483,4226875⟩,
  ⟨3972407,4226803⟩,
  ⟨3972330,4226731⟩,
  ⟨3972254,4226659⟩,
  ⟨3972178,4226587⟩,
  ⟨3972102,4226515⟩,
  ⟨3972026,4226444⟩,
  ⟨3971950,4226372⟩
]

theorem screenB546400Block06240_06272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06240 screenB546400Boundary06272 screenB546400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6240 screenB546400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06272_06304 : List CellEndpoint := [
  ⟨3971874,4226300⟩,
  ⟨3971798,4226228⟩,
  ⟨3971722,4226157⟩,
  ⟨3971646,4226085⟩,
  ⟨3971570,4226013⟩,
  ⟨3971494,4225941⟩,
  ⟨3971418,4225870⟩,
  ⟨3971342,4225798⟩,
  ⟨3971266,4225726⟩,
  ⟨3971191,4225654⟩,
  ⟨3971115,4225583⟩,
  ⟨3971039,4225511⟩,
  ⟨3970963,4225439⟩,
  ⟨3970887,4225368⟩,
  ⟨3970811,4225296⟩,
  ⟨3970735,4225224⟩,
  ⟨3970659,4225153⟩,
  ⟨3970584,4225081⟩,
  ⟨3970508,4225010⟩,
  ⟨3970432,4224938⟩,
  ⟨3970356,4224866⟩,
  ⟨3970280,4224795⟩,
  ⟨3970205,4224723⟩,
  ⟨3970129,4224652⟩,
  ⟨3970053,4224580⟩,
  ⟨3969977,4224509⟩,
  ⟨3969902,4224437⟩,
  ⟨3969826,4224365⟩,
  ⟨3969750,4224294⟩,
  ⟨3969674,4224222⟩,
  ⟨3969599,4224151⟩,
  ⟨3969523,4224080⟩
]

theorem screenB546400Block06272_06304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06272 screenB546400Boundary06304 screenB546400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6272 screenB546400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06304_06336 : List CellEndpoint := [
  ⟨3969447,4224008⟩,
  ⟨3969372,4223937⟩,
  ⟨3969296,4223865⟩,
  ⟨3969220,4223794⟩,
  ⟨3969145,4223722⟩,
  ⟨3969069,4223651⟩,
  ⟨3968994,4223579⟩,
  ⟨3968918,4223508⟩,
  ⟨3968842,4223437⟩,
  ⟨3968767,4223365⟩,
  ⟨3968691,4223294⟩,
  ⟨3968616,4223223⟩,
  ⟨3968540,4223151⟩,
  ⟨3968465,4223080⟩,
  ⟨3968389,4223009⟩,
  ⟨3968314,4222937⟩,
  ⟨3968238,4222866⟩,
  ⟨3968163,4222795⟩,
  ⟨3968087,4222723⟩,
  ⟨3968012,4222652⟩,
  ⟨3967936,4222581⟩,
  ⟨3967861,4222510⟩,
  ⟨3967785,4222438⟩,
  ⟨3967710,4222367⟩,
  ⟨3967634,4222296⟩,
  ⟨3967559,4222225⟩,
  ⟨3967484,4222154⟩,
  ⟨3967408,4222082⟩,
  ⟨3967333,4222011⟩,
  ⟨3967258,4221940⟩,
  ⟨3967182,4221869⟩,
  ⟨3967107,4221798⟩
]

theorem screenB546400Block06304_06336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06304 screenB546400Boundary06336 screenB546400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6304 screenB546400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06336_06368 : List CellEndpoint := [
  ⟨3967032,4221727⟩,
  ⟨3966956,4221655⟩,
  ⟨3966881,4221584⟩,
  ⟨3966806,4221513⟩,
  ⟨3966730,4221442⟩,
  ⟨3966655,4221371⟩,
  ⟨3966580,4221300⟩,
  ⟨3966504,4221229⟩,
  ⟨3966429,4221158⟩,
  ⟨3966354,4221087⟩,
  ⟨3966279,4221016⟩,
  ⟨3966204,4220945⟩,
  ⟨3966128,4220874⟩,
  ⟨3966053,4220803⟩,
  ⟨3965978,4220732⟩,
  ⟨3965903,4220661⟩,
  ⟨3965828,4220590⟩,
  ⟨3965752,4220519⟩,
  ⟨3965677,4220448⟩,
  ⟨3965602,4220377⟩,
  ⟨3965527,4220306⟩,
  ⟨3965452,4220235⟩,
  ⟨3965377,4220164⟩,
  ⟨3965302,4220093⟩,
  ⟨3965227,4220022⟩,
  ⟨3965152,4219951⟩,
  ⟨3965076,4219880⟩,
  ⟨3965001,4219810⟩,
  ⟨3964926,4219739⟩,
  ⟨3964851,4219668⟩,
  ⟨3964776,4219597⟩,
  ⟨3964701,4219526⟩
]

theorem screenB546400Block06336_06368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06336 screenB546400Boundary06368 screenB546400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6336 screenB546400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06368_06400 : List CellEndpoint := [
  ⟨3964626,4219455⟩,
  ⟨3964551,4219385⟩,
  ⟨3964476,4219314⟩,
  ⟨3964401,4219243⟩,
  ⟨3964326,4219172⟩,
  ⟨3964251,4219101⟩,
  ⟨3964176,4219031⟩,
  ⟨3964102,4218960⟩,
  ⟨3964027,4218889⟩,
  ⟨3963952,4218818⟩,
  ⟨3963877,4218748⟩,
  ⟨3963802,4218677⟩,
  ⟨3963727,4218606⟩,
  ⟨3963652,4218536⟩,
  ⟨3963577,4218465⟩,
  ⟨3963502,4218394⟩,
  ⟨3963428,4218324⟩,
  ⟨3963353,4218253⟩,
  ⟨3963278,4218182⟩,
  ⟨3963203,4218112⟩,
  ⟨3963128,4218041⟩,
  ⟨3963054,4217971⟩,
  ⟨3962979,4217900⟩,
  ⟨3962904,4217829⟩,
  ⟨3962829,4217759⟩,
  ⟨3962755,4217688⟩,
  ⟨3962680,4217618⟩,
  ⟨3962605,4217547⟩,
  ⟨3962530,4217477⟩,
  ⟨3962456,4217406⟩,
  ⟨3962381,4217335⟩,
  ⟨3962306,4217265⟩
]

theorem screenB546400Block06368_06400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06368 screenB546400Boundary06400 screenB546400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6368 screenB546400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06400_06432 : List CellEndpoint := [
  ⟨3962232,4217194⟩,
  ⟨3962157,4217124⟩,
  ⟨3962082,4217054⟩,
  ⟨3962008,4216983⟩,
  ⟨3961933,4216913⟩,
  ⟨3961859,4216842⟩,
  ⟨3961784,4216772⟩,
  ⟨3961709,4216701⟩,
  ⟨3961635,4216631⟩,
  ⟨3961560,4216560⟩,
  ⟨3961486,4216490⟩,
  ⟨3961411,4216420⟩,
  ⟨3961336,4216349⟩,
  ⟨3961262,4216279⟩,
  ⟨3961187,4216209⟩,
  ⟨3961113,4216138⟩,
  ⟨3961038,4216068⟩,
  ⟨3960964,4215998⟩,
  ⟨3960889,4215927⟩,
  ⟨3960815,4215857⟩,
  ⟨3960740,4215787⟩,
  ⟨3960666,4215716⟩,
  ⟨3960592,4215646⟩,
  ⟨3960517,4215576⟩,
  ⟨3960443,4215506⟩,
  ⟨3960368,4215435⟩,
  ⟨3960294,4215365⟩,
  ⟨3960220,4215295⟩,
  ⟨3960145,4215225⟩,
  ⟨3960071,4215154⟩,
  ⟨3959996,4215084⟩,
  ⟨3959922,4215014⟩
]

theorem screenB546400Block06400_06432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06400 screenB546400Boundary06432 screenB546400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6400 screenB546400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06432_06464 : List CellEndpoint := [
  ⟨3959848,4214944⟩,
  ⟨3959773,4214874⟩,
  ⟨3959699,4214803⟩,
  ⟨3959625,4214733⟩,
  ⟨3959550,4214663⟩,
  ⟨3959476,4214593⟩,
  ⟨3959402,4214523⟩,
  ⟨3959328,4214453⟩,
  ⟨3959253,4214383⟩,
  ⟨3959179,4214313⟩,
  ⟨3959105,4214243⟩,
  ⟨3959031,4214172⟩,
  ⟨3958956,4214102⟩,
  ⟨3958882,4214032⟩,
  ⟨3958808,4213962⟩,
  ⟨3958734,4213892⟩,
  ⟨3958660,4213822⟩,
  ⟨3958586,4213752⟩,
  ⟨3958511,4213682⟩,
  ⟨3958437,4213612⟩,
  ⟨3958363,4213542⟩,
  ⟨3958289,4213472⟩,
  ⟨3958215,4213402⟩,
  ⟨3958141,4213332⟩,
  ⟨3958067,4213262⟩,
  ⟨3957992,4213192⟩,
  ⟨3957918,4213123⟩,
  ⟨3957844,4213053⟩,
  ⟨3957770,4212983⟩,
  ⟨3957696,4212913⟩,
  ⟨3957622,4212843⟩,
  ⟨3957548,4212773⟩
]

theorem screenB546400Block06432_06464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06432 screenB546400Boundary06464 screenB546400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6432 screenB546400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06464_06496 : List CellEndpoint := [
  ⟨3957474,4212703⟩,
  ⟨3957400,4212633⟩,
  ⟨3957326,4212563⟩,
  ⟨3957252,4212494⟩,
  ⟨3957178,4212424⟩,
  ⟨3957104,4212354⟩,
  ⟨3957030,4212284⟩,
  ⟨3956956,4212214⟩,
  ⟨3956882,4212145⟩,
  ⟨3956808,4212075⟩,
  ⟨3956734,4212005⟩,
  ⟨3956661,4211935⟩,
  ⟨3956587,4211866⟩,
  ⟨3956513,4211796⟩,
  ⟨3956439,4211726⟩,
  ⟨3956365,4211656⟩,
  ⟨3956291,4211587⟩,
  ⟨3956217,4211517⟩,
  ⟨3956143,4211447⟩,
  ⟨3956070,4211378⟩,
  ⟨3955996,4211308⟩,
  ⟨3955922,4211238⟩,
  ⟨3955848,4211169⟩,
  ⟨3955774,4211099⟩,
  ⟨3955701,4211029⟩,
  ⟨3955627,4210960⟩,
  ⟨3955553,4210890⟩,
  ⟨3955479,4210820⟩,
  ⟨3955406,4210751⟩,
  ⟨3955332,4210681⟩,
  ⟨3955258,4210612⟩,
  ⟨3955185,4210542⟩
]

theorem screenB546400Block06464_06496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06464 screenB546400Boundary06496 screenB546400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6464 screenB546400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06496_06528 : List CellEndpoint := [
  ⟨3955111,4210473⟩,
  ⟨3955037,4210403⟩,
  ⟨3954963,4210333⟩,
  ⟨3954890,4210264⟩,
  ⟨3954816,4210194⟩,
  ⟨3954743,4210125⟩,
  ⟨3954669,4210055⟩,
  ⟨3954595,4209986⟩,
  ⟨3954522,4209916⟩,
  ⟨3954448,4209847⟩,
  ⟨3954374,4209777⟩,
  ⟨3954301,4209708⟩,
  ⟨3954227,4209639⟩,
  ⟨3954154,4209569⟩,
  ⟨3954080,4209500⟩,
  ⟨3954007,4209430⟩,
  ⟨3953933,4209361⟩,
  ⟨3953860,4209292⟩,
  ⟨3953786,4209222⟩,
  ⟨3953713,4209153⟩,
  ⟨3953639,4209083⟩,
  ⟨3953566,4209014⟩,
  ⟨3953492,4208945⟩,
  ⟨3953419,4208875⟩,
  ⟨3953345,4208806⟩,
  ⟨3953272,4208737⟩,
  ⟨3953198,4208667⟩,
  ⟨3953125,4208598⟩,
  ⟨3953051,4208529⟩,
  ⟨3952978,4208460⟩,
  ⟨3952905,4208390⟩,
  ⟨3952831,4208321⟩
]

theorem screenB546400Block06496_06528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06496 screenB546400Boundary06528 screenB546400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6496 screenB546400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06528_06560 : List CellEndpoint := [
  ⟨3952758,4208252⟩,
  ⟨3952684,4208183⟩,
  ⟨3952611,4208113⟩,
  ⟨3952538,4208044⟩,
  ⟨3952464,4207975⟩,
  ⟨3952391,4207906⟩,
  ⟨3952318,4207837⟩,
  ⟨3952245,4207767⟩,
  ⟨3952171,4207698⟩,
  ⟨3952098,4207629⟩,
  ⟨3952025,4207560⟩,
  ⟨3951951,4207491⟩,
  ⟨3951878,4207422⟩,
  ⟨3951805,4207352⟩,
  ⟨3951732,4207283⟩,
  ⟨3951658,4207214⟩,
  ⟨3951585,4207145⟩,
  ⟨3951512,4207076⟩,
  ⟨3951439,4207007⟩,
  ⟨3951366,4206938⟩,
  ⟨3951292,4206869⟩,
  ⟨3951219,4206800⟩,
  ⟨3951146,4206731⟩,
  ⟨3951073,4206662⟩,
  ⟨3951000,4206593⟩,
  ⟨3950927,4206524⟩,
  ⟨3950854,4206455⟩,
  ⟨3950780,4206386⟩,
  ⟨3950707,4206317⟩,
  ⟨3950634,4206248⟩,
  ⟨3950561,4206179⟩,
  ⟨3950488,4206110⟩
]

theorem screenB546400Block06528_06560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06528 screenB546400Boundary06560 screenB546400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6528 screenB546400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06560_06592 : List CellEndpoint := [
  ⟨3950415,4206041⟩,
  ⟨3950342,4205972⟩,
  ⟨3950269,4205903⟩,
  ⟨3950196,4205834⟩,
  ⟨3950123,4205765⟩,
  ⟨3950050,4205696⟩,
  ⟨3949977,4205627⟩,
  ⟨3949904,4205559⟩,
  ⟨3949831,4205490⟩,
  ⟨3949758,4205421⟩,
  ⟨3949685,4205352⟩,
  ⟨3949612,4205283⟩,
  ⟨3949539,4205214⟩,
  ⟨3949466,4205145⟩,
  ⟨3949393,4205077⟩,
  ⟨3949320,4205008⟩,
  ⟨3949247,4204939⟩,
  ⟨3949174,4204870⟩,
  ⟨3949101,4204801⟩,
  ⟨3949029,4204733⟩,
  ⟨3948956,4204664⟩,
  ⟨3948883,4204595⟩,
  ⟨3948810,4204526⟩,
  ⟨3948737,4204458⟩,
  ⟨3948664,4204389⟩,
  ⟨3948592,4204320⟩,
  ⟨3948519,4204252⟩,
  ⟨3948446,4204183⟩,
  ⟨3948373,4204114⟩,
  ⟨3948300,4204046⟩,
  ⟨3948228,4203977⟩,
  ⟨3948155,4203908⟩
]

theorem screenB546400Block06560_06592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06560 screenB546400Boundary06592 screenB546400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6560 screenB546400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06592_06624 : List CellEndpoint := [
  ⟨3948082,4203840⟩,
  ⟨3948009,4203771⟩,
  ⟨3947937,4203702⟩,
  ⟨3947864,4203634⟩,
  ⟨3947791,4203565⟩,
  ⟨3947718,4203497⟩,
  ⟨3947646,4203428⟩,
  ⟨3947573,4203359⟩,
  ⟨3947500,4203291⟩,
  ⟨3947428,4203222⟩,
  ⟨3947355,4203154⟩,
  ⟨3947282,4203085⟩,
  ⟨3947210,4203017⟩,
  ⟨3947137,4202948⟩,
  ⟨3947065,4202880⟩,
  ⟨3946992,4202811⟩,
  ⟨3946919,4202743⟩,
  ⟨3946847,4202674⟩,
  ⟨3946774,4202606⟩,
  ⟨3946702,4202537⟩,
  ⟨3946629,4202469⟩,
  ⟨3946557,4202400⟩,
  ⟨3946484,4202332⟩,
  ⟨3946411,4202263⟩,
  ⟨3946339,4202195⟩,
  ⟨3946266,4202127⟩,
  ⟨3946194,4202058⟩,
  ⟨3946121,4201990⟩,
  ⟨3946049,4201921⟩,
  ⟨3945976,4201853⟩,
  ⟨3945904,4201785⟩,
  ⟨3945832,4201716⟩
]

theorem screenB546400Block06592_06624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06592 screenB546400Boundary06624 screenB546400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6592 screenB546400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06624_06656 : List CellEndpoint := [
  ⟨3945759,4201648⟩,
  ⟨3945687,4201580⟩,
  ⟨3945614,4201511⟩,
  ⟨3945542,4201443⟩,
  ⟨3945469,4201375⟩,
  ⟨3945397,4201306⟩,
  ⟨3945325,4201238⟩,
  ⟨3945252,4201170⟩,
  ⟨3945180,4201102⟩,
  ⟨3945108,4201033⟩,
  ⟨3945035,4200965⟩,
  ⟨3944963,4200897⟩,
  ⟨3944891,4200829⟩,
  ⟨3944818,4200760⟩,
  ⟨3944746,4200692⟩,
  ⟨3944674,4200624⟩,
  ⟨3944601,4200556⟩,
  ⟨3944529,4200488⟩,
  ⟨3944457,4200419⟩,
  ⟨3944385,4200351⟩,
  ⟨3944312,4200283⟩,
  ⟨3944240,4200215⟩,
  ⟨3944168,4200147⟩,
  ⟨3944096,4200079⟩,
  ⟨3944023,4200011⟩,
  ⟨3943951,4199942⟩,
  ⟨3943879,4199874⟩,
  ⟨3943807,4199806⟩,
  ⟨3943735,4199738⟩,
  ⟨3943663,4199670⟩,
  ⟨3943590,4199602⟩,
  ⟨3943518,4199534⟩
]

theorem screenB546400Block06624_06656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06624 screenB546400Boundary06656 screenB546400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6624 screenB546400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06656_06688 : List CellEndpoint := [
  ⟨3943446,4199466⟩,
  ⟨3943374,4199398⟩,
  ⟨3943302,4199330⟩,
  ⟨3943230,4199262⟩,
  ⟨3943158,4199194⟩,
  ⟨3943086,4199126⟩,
  ⟨3943014,4199058⟩,
  ⟨3942942,4198990⟩,
  ⟨3942869,4198922⟩,
  ⟨3942797,4198854⟩,
  ⟨3942725,4198786⟩,
  ⟨3942653,4198718⟩,
  ⟨3942581,4198650⟩,
  ⟨3942509,4198582⟩,
  ⟨3942437,4198514⟩,
  ⟨3942365,4198446⟩,
  ⟨3942293,4198378⟩,
  ⟨3942221,4198311⟩,
  ⟨3942149,4198243⟩,
  ⟨3942077,4198175⟩,
  ⟨3942005,4198107⟩,
  ⟨3941933,4198039⟩,
  ⟨3941862,4197971⟩,
  ⟨3941790,4197903⟩,
  ⟨3941718,4197836⟩,
  ⟨3941646,4197768⟩,
  ⟨3941574,4197700⟩,
  ⟨3941502,4197632⟩,
  ⟨3941430,4197564⟩,
  ⟨3941358,4197497⟩,
  ⟨3941286,4197429⟩,
  ⟨3941215,4197361⟩
]

theorem screenB546400Block06656_06688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06656 screenB546400Boundary06688 screenB546400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6656 screenB546400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06688_06720 : List CellEndpoint := [
  ⟨3941143,4197293⟩,
  ⟨3941071,4197226⟩,
  ⟨3940999,4197158⟩,
  ⟨3940927,4197090⟩,
  ⟨3940856,4197022⟩,
  ⟨3940784,4196955⟩,
  ⟨3940712,4196887⟩,
  ⟨3940640,4196819⟩,
  ⟨3940568,4196752⟩,
  ⟨3940497,4196684⟩,
  ⟨3940425,4196616⟩,
  ⟨3940353,4196549⟩,
  ⟨3940281,4196481⟩,
  ⟨3940210,4196413⟩,
  ⟨3940138,4196346⟩,
  ⟨3940066,4196278⟩,
  ⟨3939995,4196211⟩,
  ⟨3939923,4196143⟩,
  ⟨3939851,4196075⟩,
  ⟨3939780,4196008⟩,
  ⟨3939708,4195940⟩,
  ⟨3939636,4195873⟩,
  ⟨3939565,4195805⟩,
  ⟨3939493,4195738⟩,
  ⟨3939422,4195670⟩,
  ⟨3939350,4195602⟩,
  ⟨3939278,4195535⟩,
  ⟨3939207,4195467⟩,
  ⟨3939135,4195400⟩,
  ⟨3939064,4195332⟩,
  ⟨3938992,4195265⟩,
  ⟨3938921,4195197⟩
]

theorem screenB546400Block06688_06720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06688 screenB546400Boundary06720 screenB546400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6688 screenB546400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06720_06752 : List CellEndpoint := [
  ⟨3938849,4195130⟩,
  ⟨3938778,4195063⟩,
  ⟨3938706,4194995⟩,
  ⟨3938635,4194928⟩,
  ⟨3938563,4194860⟩,
  ⟨3938492,4194793⟩,
  ⟨3938420,4194725⟩,
  ⟨3938349,4194658⟩,
  ⟨3938277,4194591⟩,
  ⟨3938206,4194523⟩,
  ⟨3938134,4194456⟩,
  ⟨3938063,4194389⟩,
  ⟨3937991,4194321⟩,
  ⟨3937920,4194254⟩,
  ⟨3937849,4194187⟩,
  ⟨3937777,4194119⟩,
  ⟨3937706,4194052⟩,
  ⟨3937634,4193985⟩,
  ⟨3937563,4193917⟩,
  ⟨3937492,4193850⟩,
  ⟨3937420,4193783⟩,
  ⟨3937349,4193715⟩,
  ⟨3937278,4193648⟩,
  ⟨3937206,4193581⟩,
  ⟨3937135,4193514⟩,
  ⟨3937064,4193446⟩,
  ⟨3936993,4193379⟩,
  ⟨3936921,4193312⟩,
  ⟨3936850,4193245⟩,
  ⟨3936779,4193178⟩,
  ⟨3936707,4193110⟩,
  ⟨3936636,4193043⟩
]

theorem screenB546400Block06720_06752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06720 screenB546400Boundary06752 screenB546400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6720 screenB546400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06752_06784 : List CellEndpoint := [
  ⟨3936565,4192976⟩,
  ⟨3936494,4192909⟩,
  ⟨3936423,4192842⟩,
  ⟨3936351,4192775⟩,
  ⟨3936280,4192707⟩,
  ⟨3936209,4192640⟩,
  ⟨3936138,4192573⟩,
  ⟨3936067,4192506⟩,
  ⟨3935995,4192439⟩,
  ⟨3935924,4192372⟩,
  ⟨3935853,4192305⟩,
  ⟨3935782,4192238⟩,
  ⟨3935711,4192171⟩,
  ⟨3935640,4192104⟩,
  ⟨3935569,4192037⟩,
  ⟨3935498,4191969⟩,
  ⟨3935427,4191902⟩,
  ⟨3935355,4191835⟩,
  ⟨3935284,4191768⟩,
  ⟨3935213,4191701⟩,
  ⟨3935142,4191634⟩,
  ⟨3935071,4191567⟩,
  ⟨3935000,4191500⟩,
  ⟨3934929,4191433⟩,
  ⟨3934858,4191367⟩,
  ⟨3934787,4191300⟩,
  ⟨3934716,4191233⟩,
  ⟨3934645,4191166⟩,
  ⟨3934574,4191099⟩,
  ⟨3934503,4191032⟩,
  ⟨3934432,4190965⟩,
  ⟨3934361,4190898⟩
]

theorem screenB546400Block06752_06784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06752 screenB546400Boundary06784 screenB546400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6752 screenB546400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06784_06816 : List CellEndpoint := [
  ⟨3934290,4190831⟩,
  ⟨3934219,4190764⟩,
  ⟨3934149,4190697⟩,
  ⟨3934078,4190631⟩,
  ⟨3934007,4190564⟩,
  ⟨3933936,4190497⟩,
  ⟨3933865,4190430⟩,
  ⟨3933794,4190363⟩,
  ⟨3933723,4190296⟩,
  ⟨3933652,4190230⟩,
  ⟨3933581,4190163⟩,
  ⟨3933511,4190096⟩,
  ⟨3933440,4190029⟩,
  ⟨3933369,4189962⟩,
  ⟨3933298,4189896⟩,
  ⟨3933227,4189829⟩,
  ⟨3933157,4189762⟩,
  ⟨3933086,4189695⟩,
  ⟨3933015,4189629⟩,
  ⟨3932944,4189562⟩,
  ⟨3932873,4189495⟩,
  ⟨3932803,4189429⟩,
  ⟨3932732,4189362⟩,
  ⟨3932661,4189295⟩,
  ⟨3932591,4189229⟩,
  ⟨3932520,4189162⟩,
  ⟨3932449,4189095⟩,
  ⟨3932378,4189029⟩,
  ⟨3932308,4188962⟩,
  ⟨3932237,4188895⟩,
  ⟨3932166,4188829⟩,
  ⟨3932096,4188762⟩
]

theorem screenB546400Block06784_06816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06784 screenB546400Boundary06816 screenB546400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6784 screenB546400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06816_06848 : List CellEndpoint := [
  ⟨3932025,4188695⟩,
  ⟨3931954,4188629⟩,
  ⟨3931884,4188562⟩,
  ⟨3931813,4188496⟩,
  ⟨3931743,4188429⟩,
  ⟨3931672,4188363⟩,
  ⟨3931601,4188296⟩,
  ⟨3931531,4188229⟩,
  ⟨3931460,4188163⟩,
  ⟨3931390,4188096⟩,
  ⟨3931319,4188030⟩,
  ⟨3931249,4187963⟩,
  ⟨3931178,4187897⟩,
  ⟨3931107,4187830⟩,
  ⟨3931037,4187764⟩,
  ⟨3930966,4187697⟩,
  ⟨3930896,4187631⟩,
  ⟨3930825,4187565⟩,
  ⟨3930755,4187498⟩,
  ⟨3930684,4187432⟩,
  ⟨3930614,4187365⟩,
  ⟨3930544,4187299⟩,
  ⟨3930473,4187232⟩,
  ⟨3930403,4187166⟩,
  ⟨3930332,4187100⟩,
  ⟨3930262,4187033⟩,
  ⟨3930191,4186967⟩,
  ⟨3930121,4186900⟩,
  ⟨3930051,4186834⟩,
  ⟨3929980,4186768⟩,
  ⟨3929910,4186701⟩,
  ⟨3929839,4186635⟩
]

theorem screenB546400Block06816_06848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06816 screenB546400Boundary06848 screenB546400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6816 screenB546400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06848_06880 : List CellEndpoint := [
  ⟨3929769,4186569⟩,
  ⟨3929699,4186502⟩,
  ⟨3929628,4186436⟩,
  ⟨3929558,4186370⟩,
  ⟨3929488,4186304⟩,
  ⟨3929417,4186237⟩,
  ⟨3929347,4186171⟩,
  ⟨3929277,4186105⟩,
  ⟨3929207,4186038⟩,
  ⟨3929136,4185972⟩,
  ⟨3929066,4185906⟩,
  ⟨3928996,4185840⟩,
  ⟨3928926,4185774⟩,
  ⟨3928855,4185707⟩,
  ⟨3928785,4185641⟩,
  ⟨3928715,4185575⟩,
  ⟨3928645,4185509⟩,
  ⟨3928574,4185443⟩,
  ⟨3928504,4185376⟩,
  ⟨3928434,4185310⟩,
  ⟨3928364,4185244⟩,
  ⟨3928294,4185178⟩,
  ⟨3928224,4185112⟩,
  ⟨3928153,4185046⟩,
  ⟨3928083,4184980⟩,
  ⟨3928013,4184913⟩,
  ⟨3927943,4184847⟩,
  ⟨3927873,4184781⟩,
  ⟨3927803,4184715⟩,
  ⟨3927733,4184649⟩,
  ⟨3927663,4184583⟩,
  ⟨3927593,4184517⟩
]

theorem screenB546400Block06848_06880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06848 screenB546400Boundary06880 screenB546400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6848 screenB546400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06880_06912 : List CellEndpoint := [
  ⟨3927522,4184451⟩,
  ⟨3927452,4184385⟩,
  ⟨3927382,4184319⟩,
  ⟨3927312,4184253⟩,
  ⟨3927242,4184187⟩,
  ⟨3927172,4184121⟩,
  ⟨3927102,4184055⟩,
  ⟨3927032,4183989⟩,
  ⟨3926962,4183923⟩,
  ⟨3926892,4183857⟩,
  ⟨3926822,4183791⟩,
  ⟨3926752,4183725⟩,
  ⟨3926682,4183659⟩,
  ⟨3926612,4183593⟩,
  ⟨3926542,4183527⟩,
  ⟨3926472,4183461⟩,
  ⟨3926403,4183395⟩,
  ⟨3926333,4183330⟩,
  ⟨3926263,4183264⟩,
  ⟨3926193,4183198⟩,
  ⟨3926123,4183132⟩,
  ⟨3926053,4183066⟩,
  ⟨3925983,4183000⟩,
  ⟨3925913,4182934⟩,
  ⟨3925843,4182868⟩,
  ⟨3925774,4182803⟩,
  ⟨3925704,4182737⟩,
  ⟨3925634,4182671⟩,
  ⟨3925564,4182605⟩,
  ⟨3925494,4182539⟩,
  ⟨3925424,4182474⟩,
  ⟨3925355,4182408⟩
]

theorem screenB546400Block06880_06912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06880 screenB546400Boundary06912 screenB546400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6880 screenB546400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06912_06944 : List CellEndpoint := [
  ⟨3925285,4182342⟩,
  ⟨3925215,4182276⟩,
  ⟨3925145,4182211⟩,
  ⟨3925075,4182145⟩,
  ⟨3925006,4182079⟩,
  ⟨3924936,4182013⟩,
  ⟨3924866,4181948⟩,
  ⟨3924796,4181882⟩,
  ⟨3924727,4181816⟩,
  ⟨3924657,4181751⟩,
  ⟨3924587,4181685⟩,
  ⟨3924518,4181619⟩,
  ⟨3924448,4181553⟩,
  ⟨3924378,4181488⟩,
  ⟨3924309,4181422⟩,
  ⟨3924239,4181357⟩,
  ⟨3924169,4181291⟩,
  ⟨3924100,4181225⟩,
  ⟨3924030,4181160⟩,
  ⟨3923960,4181094⟩,
  ⟨3923891,4181028⟩,
  ⟨3923821,4180963⟩,
  ⟨3923752,4180897⟩,
  ⟨3923682,4180832⟩,
  ⟨3923612,4180766⟩,
  ⟨3923543,4180701⟩,
  ⟨3923473,4180635⟩,
  ⟨3923404,4180569⟩,
  ⟨3923334,4180504⟩,
  ⟨3923265,4180438⟩,
  ⟨3923195,4180373⟩,
  ⟨3923126,4180307⟩
]

theorem screenB546400Block06912_06944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06912 screenB546400Boundary06944 screenB546400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6912 screenB546400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06944_06976 : List CellEndpoint := [
  ⟨3923056,4180242⟩,
  ⟨3922987,4180176⟩,
  ⟨3922917,4180111⟩,
  ⟨3922848,4180045⟩,
  ⟨3922778,4179980⟩,
  ⟨3922709,4179915⟩,
  ⟨3922639,4179849⟩,
  ⟨3922570,4179784⟩,
  ⟨3922500,4179718⟩,
  ⟨3922431,4179653⟩,
  ⟨3922362,4179587⟩,
  ⟨3922292,4179522⟩,
  ⟨3922223,4179457⟩,
  ⟨3922153,4179391⟩,
  ⟨3922084,4179326⟩,
  ⟨3922015,4179260⟩,
  ⟨3921945,4179195⟩,
  ⟨3921876,4179130⟩,
  ⟨3921807,4179064⟩,
  ⟨3921737,4178999⟩,
  ⟨3921668,4178934⟩,
  ⟨3921599,4178868⟩,
  ⟨3921529,4178803⟩,
  ⟨3921460,4178738⟩,
  ⟨3921391,4178673⟩,
  ⟨3921321,4178607⟩,
  ⟨3921252,4178542⟩,
  ⟨3921183,4178477⟩,
  ⟨3921114,4178411⟩,
  ⟨3921044,4178346⟩,
  ⟨3920975,4178281⟩,
  ⟨3920906,4178216⟩
]

theorem screenB546400Block06944_06976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06944 screenB546400Boundary06976 screenB546400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6944 screenB546400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06976_07008 : List CellEndpoint := [
  ⟨3920837,4178150⟩,
  ⟨3920767,4178085⟩,
  ⟨3920698,4178020⟩,
  ⟨3920629,4177955⟩,
  ⟨3920560,4177890⟩,
  ⟨3920491,4177824⟩,
  ⟨3920421,4177759⟩,
  ⟨3920352,4177694⟩,
  ⟨3920283,4177629⟩,
  ⟨3920214,4177564⟩,
  ⟨3920145,4177499⟩,
  ⟨3920076,4177434⟩,
  ⟨3920007,4177368⟩,
  ⟨3919937,4177303⟩,
  ⟨3919868,4177238⟩,
  ⟨3919799,4177173⟩,
  ⟨3919730,4177108⟩,
  ⟨3919661,4177043⟩,
  ⟨3919592,4176978⟩,
  ⟨3919523,4176913⟩,
  ⟨3919454,4176848⟩,
  ⟨3919385,4176783⟩,
  ⟨3919316,4176718⟩,
  ⟨3919247,4176653⟩,
  ⟨3919178,4176588⟩,
  ⟨3919109,4176523⟩,
  ⟨3919040,4176458⟩,
  ⟨3918971,4176393⟩,
  ⟨3918902,4176328⟩,
  ⟨3918833,4176263⟩,
  ⟨3918764,4176198⟩,
  ⟨3918695,4176133⟩
]

theorem screenB546400Block06976_07008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06976 screenB546400Boundary07008 screenB546400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 6976 screenB546400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07008_07040 : List CellEndpoint := [
  ⟨3918626,4176068⟩,
  ⟨3918557,4176003⟩,
  ⟨3918488,4175938⟩,
  ⟨3918419,4175873⟩,
  ⟨3918350,4175808⟩,
  ⟨3918281,4175743⟩,
  ⟨3918212,4175678⟩,
  ⟨3918143,4175613⟩,
  ⟨3918075,4175548⟩,
  ⟨3918006,4175483⟩,
  ⟨3917937,4175419⟩,
  ⟨3917868,4175354⟩,
  ⟨3917799,4175289⟩,
  ⟨3917730,4175224⟩,
  ⟨3917661,4175159⟩,
  ⟨3917593,4175094⟩,
  ⟨3917524,4175030⟩,
  ⟨3917455,4174965⟩,
  ⟨3917386,4174900⟩,
  ⟨3917317,4174835⟩,
  ⟨3917249,4174770⟩,
  ⟨3917180,4174706⟩,
  ⟨3917111,4174641⟩,
  ⟨3917042,4174576⟩,
  ⟨3916974,4174511⟩,
  ⟨3916905,4174446⟩,
  ⟨3916836,4174382⟩,
  ⟨3916767,4174317⟩,
  ⟨3916699,4174252⟩,
  ⟨3916630,4174188⟩,
  ⟨3916561,4174123⟩,
  ⟨3916493,4174058⟩
]

theorem screenB546400Block07008_07040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07008 screenB546400Boundary07040 screenB546400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7008 screenB546400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07040_07072 : List CellEndpoint := [
  ⟨3916424,4173993⟩,
  ⟨3916355,4173929⟩,
  ⟨3916287,4173864⟩,
  ⟨3916218,4173799⟩,
  ⟨3916149,4173735⟩,
  ⟨3916081,4173670⟩,
  ⟨3916012,4173605⟩,
  ⟨3915943,4173541⟩,
  ⟨3915875,4173476⟩,
  ⟨3915806,4173412⟩,
  ⟨3915738,4173347⟩,
  ⟨3915669,4173282⟩,
  ⟨3915600,4173218⟩,
  ⟨3915532,4173153⟩,
  ⟨3915463,4173089⟩,
  ⟨3915395,4173024⟩,
  ⟨3915326,4172959⟩,
  ⟨3915258,4172895⟩,
  ⟨3915189,4172830⟩,
  ⟨3915121,4172766⟩,
  ⟨3915052,4172701⟩,
  ⟨3914984,4172637⟩,
  ⟨3914915,4172572⟩,
  ⟨3914847,4172508⟩,
  ⟨3914778,4172443⟩,
  ⟨3914710,4172379⟩,
  ⟨3914641,4172314⟩,
  ⟨3914573,4172250⟩,
  ⟨3914504,4172185⟩,
  ⟨3914436,4172121⟩,
  ⟨3914367,4172057⟩,
  ⟨3914299,4171992⟩
]

theorem screenB546400Block07040_07072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07040 screenB546400Boundary07072 screenB546400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7040 screenB546400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07072_07104 : List CellEndpoint := [
  ⟨3914231,4171928⟩,
  ⟨3914162,4171863⟩,
  ⟨3914094,4171799⟩,
  ⟨3914025,4171734⟩,
  ⟨3913957,4171670⟩,
  ⟨3913889,4171606⟩,
  ⟨3913820,4171541⟩,
  ⟨3913752,4171477⟩,
  ⟨3913684,4171413⟩,
  ⟨3913615,4171348⟩,
  ⟨3913547,4171284⟩,
  ⟨3913479,4171219⟩,
  ⟨3913410,4171155⟩,
  ⟨3913342,4171091⟩,
  ⟨3913274,4171027⟩,
  ⟨3913206,4170962⟩,
  ⟨3913137,4170898⟩,
  ⟨3913069,4170834⟩,
  ⟨3913001,4170769⟩,
  ⟨3912933,4170705⟩,
  ⟨3912864,4170641⟩,
  ⟨3912796,4170577⟩,
  ⟨3912728,4170512⟩,
  ⟨3912660,4170448⟩,
  ⟨3912591,4170384⟩,
  ⟨3912523,4170320⟩,
  ⟨3912455,4170255⟩,
  ⟨3912387,4170191⟩,
  ⟨3912319,4170127⟩,
  ⟨3912250,4170063⟩,
  ⟨3912182,4169999⟩,
  ⟨3912114,4169934⟩
]

theorem screenB546400Block07072_07104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07072 screenB546400Boundary07104 screenB546400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7072 screenB546400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07104_07136 : List CellEndpoint := [
  ⟨3912046,4169870⟩,
  ⟨3911978,4169806⟩,
  ⟨3911910,4169742⟩,
  ⟨3911842,4169678⟩,
  ⟨3911774,4169614⟩,
  ⟨3911705,4169550⟩,
  ⟨3911637,4169485⟩,
  ⟨3911569,4169421⟩,
  ⟨3911501,4169357⟩,
  ⟨3911433,4169293⟩,
  ⟨3911365,4169229⟩,
  ⟨3911297,4169165⟩,
  ⟨3911229,4169101⟩,
  ⟨3911161,4169037⟩,
  ⟨3911093,4168973⟩,
  ⟨3911025,4168909⟩,
  ⟨3910957,4168845⟩,
  ⟨3910889,4168781⟩,
  ⟨3910821,4168717⟩,
  ⟨3910753,4168653⟩,
  ⟨3910685,4168589⟩,
  ⟨3910617,4168525⟩,
  ⟨3910549,4168461⟩,
  ⟨3910481,4168397⟩,
  ⟨3910413,4168333⟩,
  ⟨3910345,4168269⟩,
  ⟨3910277,4168205⟩,
  ⟨3910209,4168141⟩,
  ⟨3910142,4168077⟩,
  ⟨3910074,4168013⟩,
  ⟨3910006,4167949⟩,
  ⟨3909938,4167885⟩
]

theorem screenB546400Block07104_07136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07104 screenB546400Boundary07136 screenB546400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7104 screenB546400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07136_07168 : List CellEndpoint := [
  ⟨3909870,4167821⟩,
  ⟨3909802,4167757⟩,
  ⟨3909734,4167693⟩,
  ⟨3909666,4167630⟩,
  ⟨3909599,4167566⟩,
  ⟨3909531,4167502⟩,
  ⟨3909463,4167438⟩,
  ⟨3909395,4167374⟩,
  ⟨3909327,4167310⟩,
  ⟨3909260,4167246⟩,
  ⟨3909192,4167183⟩,
  ⟨3909124,4167119⟩,
  ⟨3909056,4167055⟩,
  ⟨3908988,4166991⟩,
  ⟨3908921,4166927⟩,
  ⟨3908853,4166864⟩,
  ⟨3908785,4166800⟩,
  ⟨3908717,4166736⟩,
  ⟨3908650,4166672⟩,
  ⟨3908582,4166609⟩,
  ⟨3908514,4166545⟩,
  ⟨3908447,4166481⟩,
  ⟨3908379,4166417⟩,
  ⟨3908311,4166354⟩,
  ⟨3908244,4166290⟩,
  ⟨3908176,4166226⟩,
  ⟨3908108,4166162⟩,
  ⟨3908041,4166099⟩,
  ⟨3907973,4166035⟩,
  ⟨3907905,4165971⟩,
  ⟨3907838,4165908⟩,
  ⟨3907770,4165844⟩
]

theorem screenB546400Block07136_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07136 screenB546400Boundary07168 screenB546400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7136 screenB546400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows06144_06208 : List CellEndpoint := screenB546400Rows06144_06176++screenB546400Rows06176_06208
theorem screenB546400Block06144_06208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary06208 screenB546400Rows06144_06208 :=
  screenB546400Block06144_06176.append screenB546400Block06176_06208

def screenB546400Rows06208_06272 : List CellEndpoint := screenB546400Rows06208_06240++screenB546400Rows06240_06272
theorem screenB546400Block06208_06272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06208 screenB546400Boundary06272 screenB546400Rows06208_06272 :=
  screenB546400Block06208_06240.append screenB546400Block06240_06272

def screenB546400Rows06144_06272 : List CellEndpoint := screenB546400Rows06144_06208++screenB546400Rows06208_06272
theorem screenB546400Block06144_06272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary06272 screenB546400Rows06144_06272 :=
  screenB546400Block06144_06208.append screenB546400Block06208_06272

def screenB546400Rows06272_06336 : List CellEndpoint := screenB546400Rows06272_06304++screenB546400Rows06304_06336
theorem screenB546400Block06272_06336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06272 screenB546400Boundary06336 screenB546400Rows06272_06336 :=
  screenB546400Block06272_06304.append screenB546400Block06304_06336

def screenB546400Rows06336_06400 : List CellEndpoint := screenB546400Rows06336_06368++screenB546400Rows06368_06400
theorem screenB546400Block06336_06400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06336 screenB546400Boundary06400 screenB546400Rows06336_06400 :=
  screenB546400Block06336_06368.append screenB546400Block06368_06400

def screenB546400Rows06272_06400 : List CellEndpoint := screenB546400Rows06272_06336++screenB546400Rows06336_06400
theorem screenB546400Block06272_06400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06272 screenB546400Boundary06400 screenB546400Rows06272_06400 :=
  screenB546400Block06272_06336.append screenB546400Block06336_06400

def screenB546400Rows06144_06400 : List CellEndpoint := screenB546400Rows06144_06272++screenB546400Rows06272_06400
theorem screenB546400Block06144_06400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary06400 screenB546400Rows06144_06400 :=
  screenB546400Block06144_06272.append screenB546400Block06272_06400

def screenB546400Rows06400_06464 : List CellEndpoint := screenB546400Rows06400_06432++screenB546400Rows06432_06464
theorem screenB546400Block06400_06464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06400 screenB546400Boundary06464 screenB546400Rows06400_06464 :=
  screenB546400Block06400_06432.append screenB546400Block06432_06464

def screenB546400Rows06464_06528 : List CellEndpoint := screenB546400Rows06464_06496++screenB546400Rows06496_06528
theorem screenB546400Block06464_06528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06464 screenB546400Boundary06528 screenB546400Rows06464_06528 :=
  screenB546400Block06464_06496.append screenB546400Block06496_06528

def screenB546400Rows06400_06528 : List CellEndpoint := screenB546400Rows06400_06464++screenB546400Rows06464_06528
theorem screenB546400Block06400_06528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06400 screenB546400Boundary06528 screenB546400Rows06400_06528 :=
  screenB546400Block06400_06464.append screenB546400Block06464_06528

def screenB546400Rows06528_06592 : List CellEndpoint := screenB546400Rows06528_06560++screenB546400Rows06560_06592
theorem screenB546400Block06528_06592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06528 screenB546400Boundary06592 screenB546400Rows06528_06592 :=
  screenB546400Block06528_06560.append screenB546400Block06560_06592

def screenB546400Rows06592_06656 : List CellEndpoint := screenB546400Rows06592_06624++screenB546400Rows06624_06656
theorem screenB546400Block06592_06656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06592 screenB546400Boundary06656 screenB546400Rows06592_06656 :=
  screenB546400Block06592_06624.append screenB546400Block06624_06656

def screenB546400Rows06528_06656 : List CellEndpoint := screenB546400Rows06528_06592++screenB546400Rows06592_06656
theorem screenB546400Block06528_06656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06528 screenB546400Boundary06656 screenB546400Rows06528_06656 :=
  screenB546400Block06528_06592.append screenB546400Block06592_06656

def screenB546400Rows06400_06656 : List CellEndpoint := screenB546400Rows06400_06528++screenB546400Rows06528_06656
theorem screenB546400Block06400_06656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06400 screenB546400Boundary06656 screenB546400Rows06400_06656 :=
  screenB546400Block06400_06528.append screenB546400Block06528_06656

def screenB546400Rows06144_06656 : List CellEndpoint := screenB546400Rows06144_06400++screenB546400Rows06400_06656
theorem screenB546400Block06144_06656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary06656 screenB546400Rows06144_06656 :=
  screenB546400Block06144_06400.append screenB546400Block06400_06656

def screenB546400Rows06656_06720 : List CellEndpoint := screenB546400Rows06656_06688++screenB546400Rows06688_06720
theorem screenB546400Block06656_06720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06656 screenB546400Boundary06720 screenB546400Rows06656_06720 :=
  screenB546400Block06656_06688.append screenB546400Block06688_06720

def screenB546400Rows06720_06784 : List CellEndpoint := screenB546400Rows06720_06752++screenB546400Rows06752_06784
theorem screenB546400Block06720_06784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06720 screenB546400Boundary06784 screenB546400Rows06720_06784 :=
  screenB546400Block06720_06752.append screenB546400Block06752_06784

def screenB546400Rows06656_06784 : List CellEndpoint := screenB546400Rows06656_06720++screenB546400Rows06720_06784
theorem screenB546400Block06656_06784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06656 screenB546400Boundary06784 screenB546400Rows06656_06784 :=
  screenB546400Block06656_06720.append screenB546400Block06720_06784

def screenB546400Rows06784_06848 : List CellEndpoint := screenB546400Rows06784_06816++screenB546400Rows06816_06848
theorem screenB546400Block06784_06848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06784 screenB546400Boundary06848 screenB546400Rows06784_06848 :=
  screenB546400Block06784_06816.append screenB546400Block06816_06848

def screenB546400Rows06848_06912 : List CellEndpoint := screenB546400Rows06848_06880++screenB546400Rows06880_06912
theorem screenB546400Block06848_06912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06848 screenB546400Boundary06912 screenB546400Rows06848_06912 :=
  screenB546400Block06848_06880.append screenB546400Block06880_06912

def screenB546400Rows06784_06912 : List CellEndpoint := screenB546400Rows06784_06848++screenB546400Rows06848_06912
theorem screenB546400Block06784_06912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06784 screenB546400Boundary06912 screenB546400Rows06784_06912 :=
  screenB546400Block06784_06848.append screenB546400Block06848_06912

def screenB546400Rows06656_06912 : List CellEndpoint := screenB546400Rows06656_06784++screenB546400Rows06784_06912
theorem screenB546400Block06656_06912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06656 screenB546400Boundary06912 screenB546400Rows06656_06912 :=
  screenB546400Block06656_06784.append screenB546400Block06784_06912

def screenB546400Rows06912_06976 : List CellEndpoint := screenB546400Rows06912_06944++screenB546400Rows06944_06976
theorem screenB546400Block06912_06976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06912 screenB546400Boundary06976 screenB546400Rows06912_06976 :=
  screenB546400Block06912_06944.append screenB546400Block06944_06976

def screenB546400Rows06976_07040 : List CellEndpoint := screenB546400Rows06976_07008++screenB546400Rows07008_07040
theorem screenB546400Block06976_07040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06976 screenB546400Boundary07040 screenB546400Rows06976_07040 :=
  screenB546400Block06976_07008.append screenB546400Block07008_07040

def screenB546400Rows06912_07040 : List CellEndpoint := screenB546400Rows06912_06976++screenB546400Rows06976_07040
theorem screenB546400Block06912_07040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06912 screenB546400Boundary07040 screenB546400Rows06912_07040 :=
  screenB546400Block06912_06976.append screenB546400Block06976_07040

def screenB546400Rows07040_07104 : List CellEndpoint := screenB546400Rows07040_07072++screenB546400Rows07072_07104
theorem screenB546400Block07040_07104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07040 screenB546400Boundary07104 screenB546400Rows07040_07104 :=
  screenB546400Block07040_07072.append screenB546400Block07072_07104

def screenB546400Rows07104_07168 : List CellEndpoint := screenB546400Rows07104_07136++screenB546400Rows07136_07168
theorem screenB546400Block07104_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07104 screenB546400Boundary07168 screenB546400Rows07104_07168 :=
  screenB546400Block07104_07136.append screenB546400Block07136_07168

def screenB546400Rows07040_07168 : List CellEndpoint := screenB546400Rows07040_07104++screenB546400Rows07104_07168
theorem screenB546400Block07040_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07040 screenB546400Boundary07168 screenB546400Rows07040_07168 :=
  screenB546400Block07040_07104.append screenB546400Block07104_07168

def screenB546400Rows06912_07168 : List CellEndpoint := screenB546400Rows06912_07040++screenB546400Rows07040_07168
theorem screenB546400Block06912_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06912 screenB546400Boundary07168 screenB546400Rows06912_07168 :=
  screenB546400Block06912_07040.append screenB546400Block07040_07168

def screenB546400Rows06656_07168 : List CellEndpoint := screenB546400Rows06656_06912++screenB546400Rows06912_07168
theorem screenB546400Block06656_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06656 screenB546400Boundary07168 screenB546400Rows06656_07168 :=
  screenB546400Block06656_06912.append screenB546400Block06912_07168

def screenB546400Rows06144_07168 : List CellEndpoint := screenB546400Rows06144_06656++screenB546400Rows06656_07168
theorem screenB546400Block06144_07168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary07168 screenB546400Rows06144_07168 :=
  screenB546400Block06144_06656.append screenB546400Block06656_07168

end V8.RealModel.ScreenGrid
