import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows02048_02080 : List CellEndpoint := [
  ⟨4485312,4714379⟩,
  ⟨4485104,4714180⟩,
  ⟨4484896,4713981⟩,
  ⟨4484688,4713783⟩,
  ⟨4484481,4713584⟩,
  ⟨4484273,4713386⟩,
  ⟨4484065,4713187⟩,
  ⟨4483858,4712989⟩,
  ⟨4483650,4712791⟩,
  ⟨4483443,4712593⟩,
  ⟨4483236,4712395⟩,
  ⟨4483029,4712197⟩,
  ⟨4482822,4711999⟩,
  ⟨4482615,4711801⟩,
  ⟨4482408,4711603⟩,
  ⟨4482201,4711406⟩,
  ⟨4481994,4711208⟩,
  ⟨4481788,4711011⟩,
  ⟨4481581,4710814⟩,
  ⟨4481375,4710616⟩,
  ⟨4481168,4710419⟩,
  ⟨4480962,4710222⟩,
  ⟨4480756,4710025⟩,
  ⟨4480550,4709828⟩,
  ⟨4480344,4709632⟩,
  ⟨4480138,4709435⟩,
  ⟨4479932,4709238⟩,
  ⟨4479727,4709042⟩,
  ⟨4479521,4708845⟩,
  ⟨4479316,4708649⟩,
  ⟨4479110,4708453⟩,
  ⟨4478905,4708257⟩
]

theorem screenB570600Block02048_02080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary02080 screenB570600Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2048 screenB570600Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02080_02112 : List CellEndpoint := [
  ⟨4478700,4708060⟩,
  ⟨4478495,4707864⟩,
  ⟨4478290,4707668⟩,
  ⟨4478085,4707473⟩,
  ⟨4477880,4707277⟩,
  ⟨4477675,4707081⟩,
  ⟨4477470,4706886⟩,
  ⟨4477266,4706690⟩,
  ⟨4477061,4706495⟩,
  ⟨4476857,4706299⟩,
  ⟨4476652,4706104⟩,
  ⟨4476448,4705909⟩,
  ⟨4476244,4705714⟩,
  ⟨4476040,4705519⟩,
  ⟨4475836,4705324⟩,
  ⟨4475632,4705129⟩,
  ⟨4475428,4704935⟩,
  ⟨4475224,4704740⟩,
  ⟨4475021,4704546⟩,
  ⟨4474817,4704351⟩,
  ⟨4474614,4704157⟩,
  ⟨4474410,4703962⟩,
  ⟨4474207,4703768⟩,
  ⟨4474004,4703574⟩,
  ⟨4473801,4703380⟩,
  ⟨4473598,4703186⟩,
  ⟨4473395,4702992⟩,
  ⟨4473192,4702798⟩,
  ⟨4472989,4702605⟩,
  ⟨4472787,4702411⟩,
  ⟨4472584,4702218⟩,
  ⟨4472382,4702024⟩
]

theorem screenB570600Block02080_02112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02080 screenB570600Boundary02112 screenB570600Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2080 screenB570600Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02112_02144 : List CellEndpoint := [
  ⟨4472179,4701831⟩,
  ⟨4471977,4701638⟩,
  ⟨4471775,4701444⟩,
  ⟨4471573,4701251⟩,
  ⟨4471371,4701058⟩,
  ⟨4471169,4700865⟩,
  ⟨4470967,4700672⟩,
  ⟨4470765,4700480⟩,
  ⟨4470563,4700287⟩,
  ⟨4470362,4700094⟩,
  ⟨4470160,4699902⟩,
  ⟨4469959,4699709⟩,
  ⟨4469757,4699517⟩,
  ⟨4469556,4699325⟩,
  ⟨4469355,4699133⟩,
  ⟨4469154,4698941⟩,
  ⟨4468953,4698748⟩,
  ⟨4468752,4698557⟩,
  ⟨4468551,4698365⟩,
  ⟨4468350,4698173⟩,
  ⟨4468150,4697981⟩,
  ⟨4467949,4697790⟩,
  ⟨4467749,4697598⟩,
  ⟨4467548,4697407⟩,
  ⟨4467348,4697215⟩,
  ⟨4467148,4697024⟩,
  ⟨4466947,4696833⟩,
  ⟨4466747,4696642⟩,
  ⟨4466547,4696451⟩,
  ⟨4466347,4696260⟩,
  ⟨4466148,4696069⟩,
  ⟨4465948,4695878⟩
]

theorem screenB570600Block02112_02144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02112 screenB570600Boundary02144 screenB570600Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2112 screenB570600Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02144_02176 : List CellEndpoint := [
  ⟨4465748,4695687⟩,
  ⟨4465549,4695497⟩,
  ⟨4465349,4695306⟩,
  ⟨4465150,4695116⟩,
  ⟨4464951,4694925⟩,
  ⟨4464751,4694735⟩,
  ⟨4464552,4694545⟩,
  ⟨4464353,4694355⟩,
  ⟨4464154,4694165⟩,
  ⟨4463955,4693975⟩,
  ⟨4463757,4693785⟩,
  ⟨4463558,4693595⟩,
  ⟨4463359,4693405⟩,
  ⟨4463161,4693216⟩,
  ⟨4462962,4693026⟩,
  ⟨4462764,4692837⟩,
  ⟨4462566,4692647⟩,
  ⟨4462367,4692458⟩,
  ⟨4462169,4692269⟩,
  ⟨4461971,4692080⟩,
  ⟨4461773,4691890⟩,
  ⟨4461575,4691701⟩,
  ⟨4461378,4691513⟩,
  ⟨4461180,4691324⟩,
  ⟨4460982,4691135⟩,
  ⟨4460785,4690946⟩,
  ⟨4460587,4690758⟩,
  ⟨4460390,4690569⟩,
  ⟨4460193,4690381⟩,
  ⟨4459995,4690192⟩,
  ⟨4459798,4690004⟩,
  ⟨4459601,4689816⟩
]

theorem screenB570600Block02144_02176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02144 screenB570600Boundary02176 screenB570600Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2144 screenB570600Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02176_02208 : List CellEndpoint := [
  ⟨4459404,4689628⟩,
  ⟨4459207,4689440⟩,
  ⟨4459011,4689252⟩,
  ⟨4458814,4689064⟩,
  ⟨4458617,4688876⟩,
  ⟨4458421,4688688⟩,
  ⟨4458224,4688501⟩,
  ⟨4458028,4688313⟩,
  ⟨4457831,4688126⟩,
  ⟨4457635,4687938⟩,
  ⟨4457439,4687751⟩,
  ⟨4457243,4687564⟩,
  ⟨4457047,4687376⟩,
  ⟨4456851,4687189⟩,
  ⟨4456655,4687002⟩,
  ⟨4456460,4686815⟩,
  ⟨4456264,4686629⟩,
  ⟨4456068,4686442⟩,
  ⟨4455873,4686255⟩,
  ⟨4455678,4686068⟩,
  ⟨4455482,4685882⟩,
  ⟨4455287,4685695⟩,
  ⟨4455092,4685509⟩,
  ⟨4454897,4685323⟩,
  ⟨4454702,4685137⟩,
  ⟨4454507,4684950⟩,
  ⟨4454312,4684764⟩,
  ⟨4454117,4684578⟩,
  ⟨4453922,4684392⟩,
  ⟨4453728,4684207⟩,
  ⟨4453533,4684021⟩,
  ⟨4453339,4683835⟩
]

theorem screenB570600Block02176_02208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02176 screenB570600Boundary02208 screenB570600Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2176 screenB570600Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02208_02240 : List CellEndpoint := [
  ⟨4453145,4683649⟩,
  ⟨4452950,4683464⟩,
  ⟨4452756,4683278⟩,
  ⟨4452562,4683093⟩,
  ⟨4452368,4682908⟩,
  ⟨4452174,4682723⟩,
  ⟨4451980,4682537⟩,
  ⟨4451786,4682352⟩,
  ⟨4451593,4682167⟩,
  ⟨4451399,4681982⟩,
  ⟨4451205,4681798⟩,
  ⟨4451012,4681613⟩,
  ⟨4450819,4681428⟩,
  ⟨4450625,4681244⟩,
  ⟨4450432,4681059⟩,
  ⟨4450239,4680875⟩,
  ⟨4450046,4680690⟩,
  ⟨4449853,4680506⟩,
  ⟨4449660,4680322⟩,
  ⟨4449467,4680137⟩,
  ⟨4449274,4679953⟩,
  ⟨4449081,4679769⟩,
  ⟨4448889,4679585⟩,
  ⟨4448696,4679402⟩,
  ⟨4448504,4679218⟩,
  ⟨4448312,4679034⟩,
  ⟨4448119,4678850⟩,
  ⟨4447927,4678667⟩,
  ⟨4447735,4678483⟩,
  ⟨4447543,4678300⟩,
  ⟨4447351,4678117⟩,
  ⟨4447159,4677933⟩
]

theorem screenB570600Block02208_02240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02208 screenB570600Boundary02240 screenB570600Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2208 screenB570600Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02240_02272 : List CellEndpoint := [
  ⟨4446967,4677750⟩,
  ⟨4446775,4677567⟩,
  ⟨4446584,4677384⟩,
  ⟨4446392,4677201⟩,
  ⟨4446201,4677018⟩,
  ⟨4446009,4676836⟩,
  ⟨4445818,4676653⟩,
  ⟨4445626,4676470⟩,
  ⟨4445435,4676288⟩,
  ⟨4445244,4676105⟩,
  ⟨4445053,4675923⟩,
  ⟨4444862,4675740⟩,
  ⟨4444671,4675558⟩,
  ⟨4444480,4675376⟩,
  ⟨4444290,4675194⟩,
  ⟨4444099,4675012⟩,
  ⟨4443908,4674830⟩,
  ⟨4443718,4674648⟩,
  ⟨4443527,4674466⟩,
  ⟨4443337,4674284⟩,
  ⟨4443147,4674103⟩,
  ⟨4442957,4673921⟩,
  ⟨4442767,4673739⟩,
  ⟨4442576,4673558⟩,
  ⟨4442386,4673377⟩,
  ⟨4442197,4673195⟩,
  ⟨4442007,4673014⟩,
  ⟨4441817,4672833⟩,
  ⟨4441627,4672652⟩,
  ⟨4441438,4672471⟩,
  ⟨4441248,4672290⟩,
  ⟨4441059,4672109⟩
]

theorem screenB570600Block02240_02272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02240 screenB570600Boundary02272 screenB570600Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2240 screenB570600Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02272_02304 : List CellEndpoint := [
  ⟨4440869,4671928⟩,
  ⟨4440680,4671747⟩,
  ⟨4440491,4671567⟩,
  ⟨4440302,4671386⟩,
  ⟨4440113,4671206⟩,
  ⟨4439924,4671025⟩,
  ⟨4439735,4670845⟩,
  ⟨4439546,4670665⟩,
  ⟨4439357,4670484⟩,
  ⟨4439169,4670304⟩,
  ⟨4438980,4670124⟩,
  ⟨4438791,4669944⟩,
  ⟨4438603,4669764⟩,
  ⟨4438415,4669584⟩,
  ⟨4438226,4669405⟩,
  ⟨4438038,4669225⟩,
  ⟨4437850,4669045⟩,
  ⟨4437662,4668866⟩,
  ⟨4437474,4668686⟩,
  ⟨4437286,4668507⟩,
  ⟨4437098,4668327⟩,
  ⟨4436910,4668148⟩,
  ⟨4436723,4667969⟩,
  ⟨4436535,4667790⟩,
  ⟨4436347,4667611⟩,
  ⟨4436160,4667432⟩,
  ⟨4435972,4667253⟩,
  ⟨4435785,4667074⟩,
  ⟨4435598,4666895⟩,
  ⟨4435411,4666716⟩,
  ⟨4435224,4666538⟩,
  ⟨4435036,4666359⟩
]

theorem screenB570600Block02272_02304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02272 screenB570600Boundary02304 screenB570600Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2272 screenB570600Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02304_02336 : List CellEndpoint := [
  ⟨4434850,4666181⟩,
  ⟨4434663,4666002⟩,
  ⟨4434476,4665824⟩,
  ⟨4434289,4665646⟩,
  ⟨4434102,4665467⟩,
  ⟨4433916,4665289⟩,
  ⟨4433729,4665111⟩,
  ⟨4433543,4664933⟩,
  ⟨4433356,4664755⟩,
  ⟨4433170,4664577⟩,
  ⟨4432984,4664400⟩,
  ⟨4432798,4664222⟩,
  ⟨4432612,4664044⟩,
  ⟨4432426,4663867⟩,
  ⟨4432240,4663689⟩,
  ⟨4432054,4663512⟩,
  ⟨4431868,4663334⟩,
  ⟨4431682,4663157⟩,
  ⟨4431497,4662980⟩,
  ⟨4431311,4662803⟩,
  ⟨4431126,4662626⟩,
  ⟨4430940,4662449⟩,
  ⟨4430755,4662272⟩,
  ⟨4430570,4662095⟩,
  ⟨4430384,4661918⟩,
  ⟨4430199,4661741⟩,
  ⟨4430014,4661565⟩,
  ⟨4429829,4661388⟩,
  ⟨4429644,4661212⟩,
  ⟨4429459,4661035⟩,
  ⟨4429275,4660859⟩,
  ⟨4429090,4660682⟩
]

theorem screenB570600Block02304_02336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02304 screenB570600Boundary02336 screenB570600Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2304 screenB570600Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02336_02368 : List CellEndpoint := [
  ⟨4428905,4660506⟩,
  ⟨4428721,4660330⟩,
  ⟨4428536,4660154⟩,
  ⟨4428352,4659978⟩,
  ⟨4428167,4659802⟩,
  ⟨4427983,4659626⟩,
  ⟨4427799,4659450⟩,
  ⟨4427615,4659274⟩,
  ⟨4427431,4659099⟩,
  ⟨4427247,4658923⟩,
  ⟨4427063,4658748⟩,
  ⟨4426879,4658572⟩,
  ⟨4426695,4658397⟩,
  ⟨4426512,4658221⟩,
  ⟨4426328,4658046⟩,
  ⟨4426144,4657871⟩,
  ⟨4425961,4657696⟩,
  ⟨4425777,4657521⟩,
  ⟨4425594,4657346⟩,
  ⟨4425411,4657171⟩,
  ⟨4425228,4656996⟩,
  ⟨4425044,4656821⟩,
  ⟨4424861,4656646⟩,
  ⟨4424678,4656472⟩,
  ⟨4424495,4656297⟩,
  ⟨4424313,4656122⟩,
  ⟨4424130,4655948⟩,
  ⟨4423947,4655774⟩,
  ⟨4423764,4655599⟩,
  ⟨4423582,4655425⟩,
  ⟨4423399,4655251⟩,
  ⟨4423217,4655077⟩
]

theorem screenB570600Block02336_02368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02336 screenB570600Boundary02368 screenB570600Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2336 screenB570600Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02368_02400 : List CellEndpoint := [
  ⟨4423035,4654903⟩,
  ⟨4422852,4654729⟩,
  ⟨4422670,4654555⟩,
  ⟨4422488,4654381⟩,
  ⟨4422306,4654207⟩,
  ⟨4422124,4654033⟩,
  ⟨4421942,4653860⟩,
  ⟨4421760,4653686⟩,
  ⟨4421578,4653513⟩,
  ⟨4421397,4653339⟩,
  ⟨4421215,4653166⟩,
  ⟨4421033,4652992⟩,
  ⟨4420852,4652819⟩,
  ⟨4420670,4652646⟩,
  ⟨4420489,4652473⟩,
  ⟨4420308,4652300⟩,
  ⟨4420126,4652127⟩,
  ⟨4419945,4651954⟩,
  ⟨4419764,4651781⟩,
  ⟨4419583,4651608⟩,
  ⟨4419402,4651436⟩,
  ⟨4419221,4651263⟩,
  ⟨4419040,4651090⟩,
  ⟨4418860,4650918⟩,
  ⟨4418679,4650745⟩,
  ⟨4418498,4650573⟩,
  ⟨4418318,4650401⟩,
  ⟨4418137,4650228⟩,
  ⟨4417957,4650056⟩,
  ⟨4417776,4649884⟩,
  ⟨4417596,4649712⟩,
  ⟨4417416,4649540⟩
]

theorem screenB570600Block02368_02400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02368 screenB570600Boundary02400 screenB570600Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2368 screenB570600Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02400_02432 : List CellEndpoint := [
  ⟨4417236,4649368⟩,
  ⟨4417056,4649196⟩,
  ⟨4416876,4649025⟩,
  ⟨4416696,4648853⟩,
  ⟨4416516,4648681⟩,
  ⟨4416336,4648510⟩,
  ⟨4416156,4648338⟩,
  ⟨4415977,4648167⟩,
  ⟨4415797,4647995⟩,
  ⟨4415618,4647824⟩,
  ⟨4415438,4647653⟩,
  ⟨4415259,4647481⟩,
  ⟨4415079,4647310⟩,
  ⟨4414900,4647139⟩,
  ⟨4414721,4646968⟩,
  ⟨4414542,4646797⟩,
  ⟨4414363,4646626⟩,
  ⟨4414184,4646455⟩,
  ⟨4414005,4646285⟩,
  ⟨4413826,4646114⟩,
  ⟨4413647,4645943⟩,
  ⟨4413468,4645773⟩,
  ⟨4413290,4645602⟩,
  ⟨4413111,4645432⟩,
  ⟨4412933,4645262⟩,
  ⟨4412754,4645091⟩,
  ⟨4412576,4644921⟩,
  ⟨4412397,4644751⟩,
  ⟨4412219,4644581⟩,
  ⟨4412041,4644411⟩,
  ⟨4411863,4644241⟩,
  ⟨4411685,4644071⟩
]

theorem screenB570600Block02400_02432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02400 screenB570600Boundary02432 screenB570600Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2400 screenB570600Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02432_02464 : List CellEndpoint := [
  ⟨4411507,4643901⟩,
  ⟨4411329,4643731⟩,
  ⟨4411151,4643562⟩,
  ⟨4410973,4643392⟩,
  ⟨4410796,4643222⟩,
  ⟨4410618,4643053⟩,
  ⟨4410440,4642883⟩,
  ⟨4410263,4642714⟩,
  ⟨4410085,4642545⟩,
  ⟨4409908,4642375⟩,
  ⟨4409731,4642206⟩,
  ⟨4409553,4642037⟩,
  ⟨4409376,4641868⟩,
  ⟨4409199,4641699⟩,
  ⟨4409022,4641530⟩,
  ⟨4408845,4641361⟩,
  ⟨4408668,4641192⟩,
  ⟨4408491,4641023⟩,
  ⟨4408314,4640855⟩,
  ⟨4408138,4640686⟩,
  ⟨4407961,4640518⟩,
  ⟨4407784,4640349⟩,
  ⟨4407608,4640181⟩,
  ⟨4407431,4640012⟩,
  ⟨4407255,4639844⟩,
  ⟨4407079,4639676⟩,
  ⟨4406902,4639507⟩,
  ⟨4406726,4639339⟩,
  ⟨4406550,4639171⟩,
  ⟨4406374,4639003⟩,
  ⟨4406198,4638835⟩,
  ⟨4406022,4638667⟩
]

theorem screenB570600Block02432_02464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02432 screenB570600Boundary02464 screenB570600Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2432 screenB570600Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02464_02496 : List CellEndpoint := [
  ⟨4405846,4638500⟩,
  ⟨4405670,4638332⟩,
  ⟨4405495,4638164⟩,
  ⟨4405319,4637996⟩,
  ⟨4405143,4637829⟩,
  ⟨4404968,4637661⟩,
  ⟨4404792,4637494⟩,
  ⟨4404617,4637327⟩,
  ⟨4404441,4637159⟩,
  ⟨4404266,4636992⟩,
  ⟨4404091,4636825⟩,
  ⟨4403916,4636658⟩,
  ⟨4403741,4636491⟩,
  ⟨4403565,4636324⟩,
  ⟨4403390,4636157⟩,
  ⟨4403216,4635990⟩,
  ⟨4403041,4635823⟩,
  ⟨4402866,4635656⟩,
  ⟨4402691,4635489⟩,
  ⟨4402517,4635323⟩,
  ⟨4402342,4635156⟩,
  ⟨4402167,4634990⟩,
  ⟨4401993,4634823⟩,
  ⟨4401819,4634657⟩,
  ⟨4401644,4634491⟩,
  ⟨4401470,4634324⟩,
  ⟨4401296,4634158⟩,
  ⟨4401122,4633992⟩,
  ⟨4400947,4633826⟩,
  ⟨4400773,4633660⟩,
  ⟨4400600,4633494⟩,
  ⟨4400426,4633328⟩
]

theorem screenB570600Block02464_02496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02464 screenB570600Boundary02496 screenB570600Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2464 screenB570600Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02496_02528 : List CellEndpoint := [
  ⟨4400252,4633162⟩,
  ⟨4400078,4632996⟩,
  ⟨4399904,4632831⟩,
  ⟨4399731,4632665⟩,
  ⟨4399557,4632499⟩,
  ⟨4399384,4632334⟩,
  ⟨4399210,4632168⟩,
  ⟨4399037,4632003⟩,
  ⟨4398863,4631837⟩,
  ⟨4398690,4631672⟩,
  ⟨4398517,4631507⟩,
  ⟨4398344,4631342⟩,
  ⟨4398171,4631177⟩,
  ⟨4397998,4631012⟩,
  ⟨4397825,4630847⟩,
  ⟨4397652,4630682⟩,
  ⟨4397479,4630517⟩,
  ⟨4397306,4630352⟩,
  ⟨4397134,4630187⟩,
  ⟨4396961,4630023⟩,
  ⟨4396788,4629858⟩,
  ⟨4396616,4629693⟩,
  ⟨4396443,4629529⟩,
  ⟨4396271,4629364⟩,
  ⟨4396099,4629200⟩,
  ⟨4395926,4629036⟩,
  ⟨4395754,4628871⟩,
  ⟨4395582,4628707⟩,
  ⟨4395410,4628543⟩,
  ⟨4395238,4628379⟩,
  ⟨4395066,4628215⟩,
  ⟨4394894,4628051⟩
]

theorem screenB570600Block02496_02528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02496 screenB570600Boundary02528 screenB570600Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2496 screenB570600Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02528_02560 : List CellEndpoint := [
  ⟨4394722,4627887⟩,
  ⟨4394551,4627723⟩,
  ⟨4394379,4627559⟩,
  ⟨4394207,4627396⟩,
  ⟨4394036,4627232⟩,
  ⟨4393864,4627068⟩,
  ⟨4393693,4626905⟩,
  ⟨4393521,4626741⟩,
  ⟨4393350,4626578⟩,
  ⟨4393179,4626414⟩,
  ⟨4393007,4626251⟩,
  ⟨4392836,4626088⟩,
  ⟨4392665,4625925⟩,
  ⟨4392494,4625761⟩,
  ⟨4392323,4625598⟩,
  ⟨4392152,4625435⟩,
  ⟨4391981,4625272⟩,
  ⟨4391811,4625109⟩,
  ⟨4391640,4624947⟩,
  ⟨4391469,4624784⟩,
  ⟨4391299,4624621⟩,
  ⟨4391128,4624458⟩,
  ⟨4390958,4624296⟩,
  ⟨4390787,4624133⟩,
  ⟨4390617,4623971⟩,
  ⟨4390447,4623808⟩,
  ⟨4390276,4623646⟩,
  ⟨4390106,4623484⟩,
  ⟨4389936,4623321⟩,
  ⟨4389766,4623159⟩,
  ⟨4389596,4622997⟩,
  ⟨4389426,4622835⟩
]

theorem screenB570600Block02528_02560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02528 screenB570600Boundary02560 screenB570600Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2528 screenB570600Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02560_02592 : List CellEndpoint := [
  ⟨4389256,4622673⟩,
  ⟨4389086,4622511⟩,
  ⟨4388917,4622349⟩,
  ⟨4388747,4622187⟩,
  ⟨4388577,4622025⟩,
  ⟨4388408,4621863⟩,
  ⟨4388238,4621702⟩,
  ⟨4388069,4621540⟩,
  ⟨4387899,4621379⟩,
  ⟨4387730,4621217⟩,
  ⟨4387561,4621056⟩,
  ⟨4387391,4620894⟩,
  ⟨4387222,4620733⟩,
  ⟨4387053,4620572⟩,
  ⟨4386884,4620410⟩,
  ⟨4386715,4620249⟩,
  ⟨4386546,4620088⟩,
  ⟨4386377,4619927⟩,
  ⟨4386209,4619766⟩,
  ⟨4386040,4619605⟩,
  ⟨4385871,4619444⟩,
  ⟨4385703,4619283⟩,
  ⟨4385534,4619123⟩,
  ⟨4385366,4618962⟩,
  ⟨4385197,4618801⟩,
  ⟨4385029,4618641⟩,
  ⟨4384860,4618480⟩,
  ⟨4384692,4618320⟩,
  ⟨4384524,4618159⟩,
  ⟨4384356,4617999⟩,
  ⟨4384188,4617839⟩,
  ⟨4384020,4617678⟩
]

theorem screenB570600Block02560_02592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02560 screenB570600Boundary02592 screenB570600Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2560 screenB570600Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02592_02624 : List CellEndpoint := [
  ⟨4383852,4617518⟩,
  ⟨4383684,4617358⟩,
  ⟨4383516,4617198⟩,
  ⟨4383348,4617038⟩,
  ⟨4383180,4616878⟩,
  ⟨4383013,4616718⟩,
  ⟨4382845,4616558⟩,
  ⟨4382678,4616398⟩,
  ⟨4382510,4616239⟩,
  ⟨4382343,4616079⟩,
  ⟨4382175,4615919⟩,
  ⟨4382008,4615760⟩,
  ⟨4381841,4615600⟩,
  ⟨4381673,4615441⟩,
  ⟨4381506,4615281⟩,
  ⟨4381339,4615122⟩,
  ⟨4381172,4614963⟩,
  ⟨4381005,4614803⟩,
  ⟨4380838,4614644⟩,
  ⟨4380671,4614485⟩,
  ⟨4380505,4614326⟩,
  ⟨4380338,4614167⟩,
  ⟨4380171,4614008⟩,
  ⟨4380005,4613849⟩,
  ⟨4379838,4613690⟩,
  ⟨4379672,4613531⟩,
  ⟨4379505,4613373⟩,
  ⟨4379339,4613214⟩,
  ⟨4379172,4613055⟩,
  ⟨4379006,4612897⟩,
  ⟨4378840,4612738⟩,
  ⟨4378674,4612580⟩
]

theorem screenB570600Block02592_02624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02592 screenB570600Boundary02624 screenB570600Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2592 screenB570600Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02624_02656 : List CellEndpoint := [
  ⟨4378508,4612421⟩,
  ⟨4378342,4612263⟩,
  ⟨4378176,4612105⟩,
  ⟨4378010,4611946⟩,
  ⟨4377844,4611788⟩,
  ⟨4377678,4611630⟩,
  ⟨4377512,4611472⟩,
  ⟨4377346,4611314⟩,
  ⟨4377181,4611156⟩,
  ⟨4377015,4610998⟩,
  ⟨4376850,4610840⟩,
  ⟨4376684,4610683⟩,
  ⟨4376519,4610525⟩,
  ⟨4376353,4610367⟩,
  ⟨4376188,4610209⟩,
  ⟨4376023,4610052⟩,
  ⟨4375858,4609894⟩,
  ⟨4375693,4609737⟩,
  ⟨4375527,4609579⟩,
  ⟨4375362,4609422⟩,
  ⟨4375197,4609265⟩,
  ⟨4375033,4609108⟩,
  ⟨4374868,4608950⟩,
  ⟨4374703,4608793⟩,
  ⟨4374538,4608636⟩,
  ⟨4374373,4608479⟩,
  ⟨4374209,4608322⟩,
  ⟨4374044,4608165⟩,
  ⟨4373880,4608008⟩,
  ⟨4373715,4607851⟩,
  ⟨4373551,4607695⟩,
  ⟨4373387,4607538⟩
]

theorem screenB570600Block02624_02656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02624 screenB570600Boundary02656 screenB570600Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2624 screenB570600Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02656_02688 : List CellEndpoint := [
  ⟨4373222,4607381⟩,
  ⟨4373058,4607225⟩,
  ⟨4372894,4607068⟩,
  ⟨4372730,4606912⟩,
  ⟨4372566,4606755⟩,
  ⟨4372402,4606599⟩,
  ⟨4372238,4606443⟩,
  ⟨4372074,4606286⟩,
  ⟨4371910,4606130⟩,
  ⟨4371746,4605974⟩,
  ⟨4371583,4605818⟩,
  ⟨4371419,4605662⟩,
  ⟨4371255,4605506⟩,
  ⟨4371092,4605350⟩,
  ⟨4370928,4605194⟩,
  ⟨4370765,4605038⟩,
  ⟨4370601,4604882⟩,
  ⟨4370438,4604726⟩,
  ⟨4370275,4604571⟩,
  ⟨4370111,4604415⟩,
  ⟨4369948,4604260⟩,
  ⟨4369785,4604104⟩,
  ⟨4369622,4603949⟩,
  ⟨4369459,4603793⟩,
  ⟨4369296,4603638⟩,
  ⟨4369133,4603482⟩,
  ⟨4368970,4603327⟩,
  ⟨4368808,4603172⟩,
  ⟨4368645,4603017⟩,
  ⟨4368482,4602862⟩,
  ⟨4368320,4602707⟩,
  ⟨4368157,4602552⟩
]

theorem screenB570600Block02656_02688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02656 screenB570600Boundary02688 screenB570600Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2656 screenB570600Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02688_02720 : List CellEndpoint := [
  ⟨4367995,4602397⟩,
  ⟨4367832,4602242⟩,
  ⟨4367670,4602087⟩,
  ⟨4367507,4601932⟩,
  ⟨4367345,4601777⟩,
  ⟨4367183,4601623⟩,
  ⟨4367021,4601468⟩,
  ⟨4366859,4601314⟩,
  ⟨4366696,4601159⟩,
  ⟨4366534,4601005⟩,
  ⟨4366372,4600850⟩,
  ⟨4366211,4600696⟩,
  ⟨4366049,4600541⟩,
  ⟨4365887,4600387⟩,
  ⟨4365725,4600233⟩,
  ⟨4365563,4600079⟩,
  ⟨4365402,4599925⟩,
  ⟨4365240,4599771⟩,
  ⟨4365079,4599617⟩,
  ⟨4364917,4599463⟩,
  ⟨4364756,4599309⟩,
  ⟨4364594,4599155⟩,
  ⟨4364433,4599001⟩,
  ⟨4364272,4598847⟩,
  ⟨4364111,4598694⟩,
  ⟨4363950,4598540⟩,
  ⟨4363788,4598387⟩,
  ⟨4363627,4598233⟩,
  ⟨4363466,4598079⟩,
  ⟨4363305,4597926⟩,
  ⟨4363145,4597773⟩,
  ⟨4362984,4597619⟩
]

theorem screenB570600Block02688_02720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02688 screenB570600Boundary02720 screenB570600Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2688 screenB570600Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02720_02752 : List CellEndpoint := [
  ⟨4362823,4597466⟩,
  ⟨4362662,4597313⟩,
  ⟨4362502,4597160⟩,
  ⟨4362341,4597007⟩,
  ⟨4362180,4596854⟩,
  ⟨4362020,4596700⟩,
  ⟨4361860,4596548⟩,
  ⟨4361699,4596395⟩,
  ⟨4361539,4596242⟩,
  ⟨4361378,4596089⟩,
  ⟨4361218,4595936⟩,
  ⟨4361058,4595783⟩,
  ⟨4360898,4595631⟩,
  ⟨4360738,4595478⟩,
  ⟨4360578,4595326⟩,
  ⟨4360418,4595173⟩,
  ⟨4360258,4595021⟩,
  ⟨4360098,4594868⟩,
  ⟨4359938,4594716⟩,
  ⟨4359779,4594564⟩,
  ⟨4359619,4594411⟩,
  ⟨4359459,4594259⟩,
  ⟨4359300,4594107⟩,
  ⟨4359140,4593955⟩,
  ⟨4358981,4593803⟩,
  ⟨4358821,4593651⟩,
  ⟨4358662,4593499⟩,
  ⟨4358502,4593347⟩,
  ⟨4358343,4593195⟩,
  ⟨4358184,4593043⟩,
  ⟨4358025,4592892⟩,
  ⟨4357866,4592740⟩
]

theorem screenB570600Block02720_02752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02720 screenB570600Boundary02752 screenB570600Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2720 screenB570600Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02752_02784 : List CellEndpoint := [
  ⟨4357706,4592588⟩,
  ⟨4357547,4592437⟩,
  ⟨4357388,4592285⟩,
  ⟨4357230,4592134⟩,
  ⟨4357071,4591982⟩,
  ⟨4356912,4591831⟩,
  ⟨4356753,4591680⟩,
  ⟨4356594,4591528⟩,
  ⟨4356436,4591377⟩,
  ⟨4356277,4591226⟩,
  ⟨4356119,4591075⟩,
  ⟨4355960,4590924⟩,
  ⟨4355802,4590773⟩,
  ⟨4355643,4590622⟩,
  ⟨4355485,4590471⟩,
  ⟨4355327,4590320⟩,
  ⟨4355168,4590169⟩,
  ⟨4355010,4590018⟩,
  ⟨4354852,4589867⟩,
  ⟨4354694,4589717⟩,
  ⟨4354536,4589566⟩,
  ⟨4354378,4589416⟩,
  ⟨4354220,4589265⟩,
  ⟨4354062,4589115⟩,
  ⟨4353904,4588964⟩,
  ⟨4353747,4588814⟩,
  ⟨4353589,4588663⟩,
  ⟨4353431,4588513⟩,
  ⟨4353274,4588363⟩,
  ⟨4353116,4588213⟩,
  ⟨4352958,4588063⟩,
  ⟨4352801,4587912⟩
]

theorem screenB570600Block02752_02784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02752 screenB570600Boundary02784 screenB570600Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2752 screenB570600Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02784_02816 : List CellEndpoint := [
  ⟨4352644,4587762⟩,
  ⟨4352486,4587612⟩,
  ⟨4352329,4587462⟩,
  ⟨4352172,4587313⟩,
  ⟨4352014,4587163⟩,
  ⟨4351857,4587013⟩,
  ⟨4351700,4586863⟩,
  ⟨4351543,4586713⟩,
  ⟨4351386,4586564⟩,
  ⟨4351229,4586414⟩,
  ⟨4351072,4586265⟩,
  ⟨4350915,4586115⟩,
  ⟨4350759,4585966⟩,
  ⟨4350602,4585816⟩,
  ⟨4350445,4585667⟩,
  ⟨4350289,4585518⟩,
  ⟨4350132,4585368⟩,
  ⟨4349975,4585219⟩,
  ⟨4349819,4585070⟩,
  ⟨4349662,4584921⟩,
  ⟨4349506,4584772⟩,
  ⟨4349350,4584623⟩,
  ⟨4349193,4584474⟩,
  ⟨4349037,4584325⟩,
  ⟨4348881,4584176⟩,
  ⟨4348725,4584027⟩,
  ⟨4348569,4583879⟩,
  ⟨4348413,4583730⟩,
  ⟨4348257,4583581⟩,
  ⟨4348101,4583433⟩,
  ⟨4347945,4583284⟩,
  ⟨4347789,4583135⟩
]

theorem screenB570600Block02784_02816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02784 screenB570600Boundary02816 screenB570600Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2784 screenB570600Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02816_02848 : List CellEndpoint := [
  ⟨4347633,4582987⟩,
  ⟨4347478,4582838⟩,
  ⟨4347322,4582690⟩,
  ⟨4347166,4582542⟩,
  ⟨4347011,4582393⟩,
  ⟨4346855,4582245⟩,
  ⟨4346700,4582097⟩,
  ⟨4346544,4581949⟩,
  ⟨4346389,4581801⟩,
  ⟨4346233,4581653⟩,
  ⟨4346078,4581505⟩,
  ⟨4345923,4581357⟩,
  ⟨4345768,4581209⟩,
  ⟨4345613,4581061⟩,
  ⟨4345457,4580913⟩,
  ⟨4345302,4580766⟩,
  ⟨4345147,4580618⟩,
  ⟨4344993,4580470⟩,
  ⟨4344838,4580323⟩,
  ⟨4344683,4580175⟩,
  ⟨4344528,4580027⟩,
  ⟨4344373,4579880⟩,
  ⟨4344219,4579733⟩,
  ⟨4344064,4579585⟩,
  ⟨4343909,4579438⟩,
  ⟨4343755,4579291⟩,
  ⟨4343600,4579143⟩,
  ⟨4343446,4578996⟩,
  ⟨4343291,4578849⟩,
  ⟨4343137,4578702⟩,
  ⟨4342983,4578555⟩,
  ⟨4342829,4578408⟩
]

theorem screenB570600Block02816_02848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02816 screenB570600Boundary02848 screenB570600Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2816 screenB570600Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02848_02880 : List CellEndpoint := [
  ⟨4342674,4578261⟩,
  ⟨4342520,4578114⟩,
  ⟨4342366,4577967⟩,
  ⟨4342212,4577820⟩,
  ⟨4342058,4577674⟩,
  ⟨4341904,4577527⟩,
  ⟨4341750,4577380⟩,
  ⟨4341596,4577234⟩,
  ⟨4341443,4577087⟩,
  ⟨4341289,4576940⟩,
  ⟨4341135,4576794⟩,
  ⟨4340981,4576648⟩,
  ⟨4340828,4576501⟩,
  ⟨4340674,4576355⟩,
  ⟨4340521,4576209⟩,
  ⟨4340367,4576062⟩,
  ⟨4340214,4575916⟩,
  ⟨4340060,4575770⟩,
  ⟨4339907,4575624⟩,
  ⟨4339754,4575478⟩,
  ⟨4339601,4575332⟩,
  ⟨4339447,4575186⟩,
  ⟨4339294,4575040⟩,
  ⟨4339141,4574894⟩,
  ⟨4338988,4574748⟩,
  ⟨4338835,4574602⟩,
  ⟨4338682,4574457⟩,
  ⟨4338529,4574311⟩,
  ⟨4338377,4574165⟩,
  ⟨4338224,4574020⟩,
  ⟨4338071,4573874⟩,
  ⟨4337918,4573729⟩
]

theorem screenB570600Block02848_02880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02848 screenB570600Boundary02880 screenB570600Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2848 screenB570600Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02880_02912 : List CellEndpoint := [
  ⟨4337766,4573583⟩,
  ⟨4337613,4573438⟩,
  ⟨4337461,4573293⟩,
  ⟨4337308,4573147⟩,
  ⟨4337156,4573002⟩,
  ⟨4337003,4572857⟩,
  ⟨4336851,4572712⟩,
  ⟨4336699,4572566⟩,
  ⟨4336546,4572421⟩,
  ⟨4336394,4572276⟩,
  ⟨4336242,4572131⟩,
  ⟨4336090,4571986⟩,
  ⟨4335938,4571841⟩,
  ⟨4335786,4571697⟩,
  ⟨4335634,4571552⟩,
  ⟨4335482,4571407⟩,
  ⟨4335330,4571262⟩,
  ⟨4335178,4571118⟩,
  ⟨4335026,4570973⟩,
  ⟨4334875,4570828⟩,
  ⟨4334723,4570684⟩,
  ⟨4334571,4570539⟩,
  ⟨4334420,4570395⟩,
  ⟨4334268,4570251⟩,
  ⟨4334117,4570106⟩,
  ⟨4333965,4569962⟩,
  ⟨4333814,4569818⟩,
  ⟨4333662,4569673⟩,
  ⟨4333511,4569529⟩,
  ⟨4333360,4569385⟩,
  ⟨4333209,4569241⟩,
  ⟨4333057,4569097⟩
]

theorem screenB570600Block02880_02912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02880 screenB570600Boundary02912 screenB570600Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2880 screenB570600Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02912_02944 : List CellEndpoint := [
  ⟨4332906,4568953⟩,
  ⟨4332755,4568809⟩,
  ⟨4332604,4568665⟩,
  ⟨4332453,4568521⟩,
  ⟨4332302,4568377⟩,
  ⟨4332151,4568234⟩,
  ⟨4332001,4568090⟩,
  ⟨4331850,4567946⟩,
  ⟨4331699,4567803⟩,
  ⟨4331548,4567659⟩,
  ⟨4331398,4567516⟩,
  ⟨4331247,4567372⟩,
  ⟨4331097,4567229⟩,
  ⟨4330946,4567085⟩,
  ⟨4330796,4566942⟩,
  ⟨4330645,4566799⟩,
  ⟨4330495,4566655⟩,
  ⟨4330344,4566512⟩,
  ⟨4330194,4566369⟩,
  ⟨4330044,4566226⟩,
  ⟨4329894,4566083⟩,
  ⟨4329744,4565940⟩,
  ⟨4329593,4565797⟩,
  ⟨4329443,4565654⟩,
  ⟨4329293,4565511⟩,
  ⟨4329143,4565368⟩,
  ⟨4328994,4565225⟩,
  ⟨4328844,4565082⟩,
  ⟨4328694,4564940⟩,
  ⟨4328544,4564797⟩,
  ⟨4328394,4564654⟩,
  ⟨4328245,4564512⟩
]

theorem screenB570600Block02912_02944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02912 screenB570600Boundary02944 screenB570600Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2912 screenB570600Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02944_02976 : List CellEndpoint := [
  ⟨4328095,4564369⟩,
  ⟨4327945,4564227⟩,
  ⟨4327796,4564084⟩,
  ⟨4327646,4563942⟩,
  ⟨4327497,4563799⟩,
  ⟨4327348,4563657⟩,
  ⟨4327198,4563515⟩,
  ⟨4327049,4563372⟩,
  ⟨4326900,4563230⟩,
  ⟨4326750,4563088⟩,
  ⟨4326601,4562946⟩,
  ⟨4326452,4562804⟩,
  ⟨4326303,4562662⟩,
  ⟨4326154,4562520⟩,
  ⟨4326005,4562378⟩,
  ⟨4325856,4562236⟩,
  ⟨4325707,4562094⟩,
  ⟨4325558,4561952⟩,
  ⟨4325410,4561811⟩,
  ⟨4325261,4561669⟩,
  ⟨4325112,4561527⟩,
  ⟨4324963,4561386⟩,
  ⟨4324815,4561244⟩,
  ⟨4324666,4561102⟩,
  ⟨4324518,4560961⟩,
  ⟨4324369,4560819⟩,
  ⟨4324221,4560678⟩,
  ⟨4324072,4560537⟩,
  ⟨4323924,4560395⟩,
  ⟨4323776,4560254⟩,
  ⟨4323627,4560113⟩,
  ⟨4323479,4559972⟩
]

theorem screenB570600Block02944_02976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02944 screenB570600Boundary02976 screenB570600Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2944 screenB570600Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02976_03008 : List CellEndpoint := [
  ⟨4323331,4559831⟩,
  ⟨4323183,4559689⟩,
  ⟨4323035,4559548⟩,
  ⟨4322887,4559407⟩,
  ⟨4322739,4559266⟩,
  ⟨4322591,4559125⟩,
  ⟨4322443,4558985⟩,
  ⟨4322295,4558844⟩,
  ⟨4322147,4558703⟩,
  ⟨4322000,4558562⟩,
  ⟨4321852,4558421⟩,
  ⟨4321704,4558281⟩,
  ⟨4321556,4558140⟩,
  ⟨4321409,4557999⟩,
  ⟨4321261,4557859⟩,
  ⟨4321114,4557718⟩,
  ⟨4320966,4557578⟩,
  ⟨4320819,4557438⟩,
  ⟨4320672,4557297⟩,
  ⟨4320524,4557157⟩,
  ⟨4320377,4557017⟩,
  ⟨4320230,4556876⟩,
  ⟨4320083,4556736⟩,
  ⟨4319935,4556596⟩,
  ⟨4319788,4556456⟩,
  ⟨4319641,4556316⟩,
  ⟨4319494,4556176⟩,
  ⟨4319347,4556036⟩,
  ⟨4319200,4555896⟩,
  ⟨4319054,4555756⟩,
  ⟨4318907,4555616⟩,
  ⟨4318760,4555476⟩
]

theorem screenB570600Block02976_03008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02976 screenB570600Boundary03008 screenB570600Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2976 screenB570600Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03008_03040 : List CellEndpoint := [
  ⟨4318613,4555336⟩,
  ⟨4318467,4555197⟩,
  ⟨4318320,4555057⟩,
  ⟨4318173,4554917⟩,
  ⟨4318027,4554778⟩,
  ⟨4317880,4554638⟩,
  ⟨4317734,4554499⟩,
  ⟨4317587,4554359⟩,
  ⟨4317441,4554220⟩,
  ⟨4317295,4554080⟩,
  ⟨4317148,4553941⟩,
  ⟨4317002,4553802⟩,
  ⟨4316856,4553662⟩,
  ⟨4316710,4553523⟩,
  ⟨4316563,4553384⟩,
  ⟨4316417,4553245⟩,
  ⟨4316271,4553106⟩,
  ⟨4316125,4552967⟩,
  ⟨4315979,4552828⟩,
  ⟨4315833,4552689⟩,
  ⟨4315688,4552550⟩,
  ⟨4315542,4552411⟩,
  ⟨4315396,4552272⟩,
  ⟨4315250,4552133⟩,
  ⟨4315105,4551994⟩,
  ⟨4314959,4551856⟩,
  ⟨4314813,4551717⟩,
  ⟨4314668,4551578⟩,
  ⟨4314522,4551440⟩,
  ⟨4314377,4551301⟩,
  ⟨4314231,4551163⟩,
  ⟨4314086,4551024⟩
]

theorem screenB570600Block03008_03040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03008 screenB570600Boundary03040 screenB570600Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3008 screenB570600Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03040_03072 : List CellEndpoint := [
  ⟨4313941,4550886⟩,
  ⟨4313795,4550747⟩,
  ⟨4313650,4550609⟩,
  ⟨4313505,4550471⟩,
  ⟨4313360,4550333⟩,
  ⟨4313215,4550194⟩,
  ⟨4313070,4550056⟩,
  ⟨4312924,4549918⟩,
  ⟨4312779,4549780⟩,
  ⟨4312635,4549642⟩,
  ⟨4312490,4549504⟩,
  ⟨4312345,4549366⟩,
  ⟨4312200,4549228⟩,
  ⟨4312055,4549090⟩,
  ⟨4311910,4548952⟩,
  ⟨4311766,4548814⟩,
  ⟨4311621,4548677⟩,
  ⟨4311476,4548539⟩,
  ⟨4311332,4548401⟩,
  ⟨4311187,4548264⟩,
  ⟨4311043,4548126⟩,
  ⟨4310898,4547988⟩,
  ⟨4310754,4547851⟩,
  ⟨4310610,4547713⟩,
  ⟨4310465,4547576⟩,
  ⟨4310321,4547439⟩,
  ⟨4310177,4547301⟩,
  ⟨4310033,4547164⟩,
  ⟨4309889,4547027⟩,
  ⟨4309744,4546889⟩,
  ⟨4309600,4546752⟩,
  ⟨4309456,4546615⟩
]

theorem screenB570600Block03040_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03040 screenB570600Boundary03072 screenB570600Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3040 screenB570600Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02048_02112 : List CellEndpoint := screenB570600Rows02048_02080++screenB570600Rows02080_02112
theorem screenB570600Block02048_02112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary02112 screenB570600Rows02048_02112 :=
  screenB570600Block02048_02080.append screenB570600Block02080_02112

def screenB570600Rows02112_02176 : List CellEndpoint := screenB570600Rows02112_02144++screenB570600Rows02144_02176
theorem screenB570600Block02112_02176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02112 screenB570600Boundary02176 screenB570600Rows02112_02176 :=
  screenB570600Block02112_02144.append screenB570600Block02144_02176

def screenB570600Rows02048_02176 : List CellEndpoint := screenB570600Rows02048_02112++screenB570600Rows02112_02176
theorem screenB570600Block02048_02176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary02176 screenB570600Rows02048_02176 :=
  screenB570600Block02048_02112.append screenB570600Block02112_02176

def screenB570600Rows02176_02240 : List CellEndpoint := screenB570600Rows02176_02208++screenB570600Rows02208_02240
theorem screenB570600Block02176_02240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02176 screenB570600Boundary02240 screenB570600Rows02176_02240 :=
  screenB570600Block02176_02208.append screenB570600Block02208_02240

def screenB570600Rows02240_02304 : List CellEndpoint := screenB570600Rows02240_02272++screenB570600Rows02272_02304
theorem screenB570600Block02240_02304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02240 screenB570600Boundary02304 screenB570600Rows02240_02304 :=
  screenB570600Block02240_02272.append screenB570600Block02272_02304

def screenB570600Rows02176_02304 : List CellEndpoint := screenB570600Rows02176_02240++screenB570600Rows02240_02304
theorem screenB570600Block02176_02304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02176 screenB570600Boundary02304 screenB570600Rows02176_02304 :=
  screenB570600Block02176_02240.append screenB570600Block02240_02304

def screenB570600Rows02048_02304 : List CellEndpoint := screenB570600Rows02048_02176++screenB570600Rows02176_02304
theorem screenB570600Block02048_02304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary02304 screenB570600Rows02048_02304 :=
  screenB570600Block02048_02176.append screenB570600Block02176_02304

def screenB570600Rows02304_02368 : List CellEndpoint := screenB570600Rows02304_02336++screenB570600Rows02336_02368
theorem screenB570600Block02304_02368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02304 screenB570600Boundary02368 screenB570600Rows02304_02368 :=
  screenB570600Block02304_02336.append screenB570600Block02336_02368

def screenB570600Rows02368_02432 : List CellEndpoint := screenB570600Rows02368_02400++screenB570600Rows02400_02432
theorem screenB570600Block02368_02432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02368 screenB570600Boundary02432 screenB570600Rows02368_02432 :=
  screenB570600Block02368_02400.append screenB570600Block02400_02432

def screenB570600Rows02304_02432 : List CellEndpoint := screenB570600Rows02304_02368++screenB570600Rows02368_02432
theorem screenB570600Block02304_02432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02304 screenB570600Boundary02432 screenB570600Rows02304_02432 :=
  screenB570600Block02304_02368.append screenB570600Block02368_02432

def screenB570600Rows02432_02496 : List CellEndpoint := screenB570600Rows02432_02464++screenB570600Rows02464_02496
theorem screenB570600Block02432_02496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02432 screenB570600Boundary02496 screenB570600Rows02432_02496 :=
  screenB570600Block02432_02464.append screenB570600Block02464_02496

def screenB570600Rows02496_02560 : List CellEndpoint := screenB570600Rows02496_02528++screenB570600Rows02528_02560
theorem screenB570600Block02496_02560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02496 screenB570600Boundary02560 screenB570600Rows02496_02560 :=
  screenB570600Block02496_02528.append screenB570600Block02528_02560

def screenB570600Rows02432_02560 : List CellEndpoint := screenB570600Rows02432_02496++screenB570600Rows02496_02560
theorem screenB570600Block02432_02560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02432 screenB570600Boundary02560 screenB570600Rows02432_02560 :=
  screenB570600Block02432_02496.append screenB570600Block02496_02560

def screenB570600Rows02304_02560 : List CellEndpoint := screenB570600Rows02304_02432++screenB570600Rows02432_02560
theorem screenB570600Block02304_02560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02304 screenB570600Boundary02560 screenB570600Rows02304_02560 :=
  screenB570600Block02304_02432.append screenB570600Block02432_02560

def screenB570600Rows02048_02560 : List CellEndpoint := screenB570600Rows02048_02304++screenB570600Rows02304_02560
theorem screenB570600Block02048_02560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary02560 screenB570600Rows02048_02560 :=
  screenB570600Block02048_02304.append screenB570600Block02304_02560

def screenB570600Rows02560_02624 : List CellEndpoint := screenB570600Rows02560_02592++screenB570600Rows02592_02624
theorem screenB570600Block02560_02624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02560 screenB570600Boundary02624 screenB570600Rows02560_02624 :=
  screenB570600Block02560_02592.append screenB570600Block02592_02624

def screenB570600Rows02624_02688 : List CellEndpoint := screenB570600Rows02624_02656++screenB570600Rows02656_02688
theorem screenB570600Block02624_02688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02624 screenB570600Boundary02688 screenB570600Rows02624_02688 :=
  screenB570600Block02624_02656.append screenB570600Block02656_02688

def screenB570600Rows02560_02688 : List CellEndpoint := screenB570600Rows02560_02624++screenB570600Rows02624_02688
theorem screenB570600Block02560_02688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02560 screenB570600Boundary02688 screenB570600Rows02560_02688 :=
  screenB570600Block02560_02624.append screenB570600Block02624_02688

def screenB570600Rows02688_02752 : List CellEndpoint := screenB570600Rows02688_02720++screenB570600Rows02720_02752
theorem screenB570600Block02688_02752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02688 screenB570600Boundary02752 screenB570600Rows02688_02752 :=
  screenB570600Block02688_02720.append screenB570600Block02720_02752

def screenB570600Rows02752_02816 : List CellEndpoint := screenB570600Rows02752_02784++screenB570600Rows02784_02816
theorem screenB570600Block02752_02816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02752 screenB570600Boundary02816 screenB570600Rows02752_02816 :=
  screenB570600Block02752_02784.append screenB570600Block02784_02816

def screenB570600Rows02688_02816 : List CellEndpoint := screenB570600Rows02688_02752++screenB570600Rows02752_02816
theorem screenB570600Block02688_02816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02688 screenB570600Boundary02816 screenB570600Rows02688_02816 :=
  screenB570600Block02688_02752.append screenB570600Block02752_02816

def screenB570600Rows02560_02816 : List CellEndpoint := screenB570600Rows02560_02688++screenB570600Rows02688_02816
theorem screenB570600Block02560_02816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02560 screenB570600Boundary02816 screenB570600Rows02560_02816 :=
  screenB570600Block02560_02688.append screenB570600Block02688_02816

def screenB570600Rows02816_02880 : List CellEndpoint := screenB570600Rows02816_02848++screenB570600Rows02848_02880
theorem screenB570600Block02816_02880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02816 screenB570600Boundary02880 screenB570600Rows02816_02880 :=
  screenB570600Block02816_02848.append screenB570600Block02848_02880

def screenB570600Rows02880_02944 : List CellEndpoint := screenB570600Rows02880_02912++screenB570600Rows02912_02944
theorem screenB570600Block02880_02944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02880 screenB570600Boundary02944 screenB570600Rows02880_02944 :=
  screenB570600Block02880_02912.append screenB570600Block02912_02944

def screenB570600Rows02816_02944 : List CellEndpoint := screenB570600Rows02816_02880++screenB570600Rows02880_02944
theorem screenB570600Block02816_02944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02816 screenB570600Boundary02944 screenB570600Rows02816_02944 :=
  screenB570600Block02816_02880.append screenB570600Block02880_02944

def screenB570600Rows02944_03008 : List CellEndpoint := screenB570600Rows02944_02976++screenB570600Rows02976_03008
theorem screenB570600Block02944_03008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02944 screenB570600Boundary03008 screenB570600Rows02944_03008 :=
  screenB570600Block02944_02976.append screenB570600Block02976_03008

def screenB570600Rows03008_03072 : List CellEndpoint := screenB570600Rows03008_03040++screenB570600Rows03040_03072
theorem screenB570600Block03008_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03008 screenB570600Boundary03072 screenB570600Rows03008_03072 :=
  screenB570600Block03008_03040.append screenB570600Block03040_03072

def screenB570600Rows02944_03072 : List CellEndpoint := screenB570600Rows02944_03008++screenB570600Rows03008_03072
theorem screenB570600Block02944_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02944 screenB570600Boundary03072 screenB570600Rows02944_03072 :=
  screenB570600Block02944_03008.append screenB570600Block03008_03072

def screenB570600Rows02816_03072 : List CellEndpoint := screenB570600Rows02816_02944++screenB570600Rows02944_03072
theorem screenB570600Block02816_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02816 screenB570600Boundary03072 screenB570600Rows02816_03072 :=
  screenB570600Block02816_02944.append screenB570600Block02944_03072

def screenB570600Rows02560_03072 : List CellEndpoint := screenB570600Rows02560_02816++screenB570600Rows02816_03072
theorem screenB570600Block02560_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02560 screenB570600Boundary03072 screenB570600Rows02560_03072 :=
  screenB570600Block02560_02816.append screenB570600Block02816_03072

def screenB570600Rows02048_03072 : List CellEndpoint := screenB570600Rows02048_02560++screenB570600Rows02560_03072
theorem screenB570600Block02048_03072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary03072 screenB570600Rows02048_03072 :=
  screenB570600Block02048_02560.append screenB570600Block02560_03072

end V8.RealModel.ScreenGrid
