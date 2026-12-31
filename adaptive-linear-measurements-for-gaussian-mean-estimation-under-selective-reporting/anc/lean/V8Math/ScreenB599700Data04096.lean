import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows04096_04128 : List CellEndpoint := [
  ⟨4191711,4434609⟩,
  ⟨4191600,4434504⟩,
  ⟨4191489,4434399⟩,
  ⟨4191379,4434294⟩,
  ⟨4191268,4434189⟩,
  ⟨4191158,4434084⟩,
  ⟨4191047,4433979⟩,
  ⟨4190936,4433874⟩,
  ⟨4190826,4433769⟩,
  ⟨4190715,4433664⟩,
  ⟨4190605,4433559⟩,
  ⟨4190494,4433454⟩,
  ⟨4190384,4433349⟩,
  ⟨4190273,4433244⟩,
  ⟨4190163,4433139⟩,
  ⟨4190053,4433034⟩,
  ⟨4189942,4432929⟩,
  ⟨4189832,4432824⟩,
  ⟨4189722,4432720⟩,
  ⟨4189611,4432615⟩,
  ⟨4189501,4432510⟩,
  ⟨4189391,4432405⟩,
  ⟨4189281,4432301⟩,
  ⟨4189171,4432196⟩,
  ⟨4189060,4432091⟩,
  ⟨4188950,4431987⟩,
  ⟨4188840,4431882⟩,
  ⟨4188730,4431777⟩,
  ⟨4188620,4431673⟩,
  ⟨4188510,4431568⟩,
  ⟨4188400,4431464⟩,
  ⟨4188290,4431359⟩
]

theorem screenB599700Block04096_04128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary04128 screenB599700Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4096 screenB599700Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04128_04160 : List CellEndpoint := [
  ⟨4188180,4431255⟩,
  ⟨4188070,4431150⟩,
  ⟨4187960,4431046⟩,
  ⟨4187850,4430942⟩,
  ⟨4187740,4430837⟩,
  ⟨4187631,4430733⟩,
  ⟨4187521,4430629⟩,
  ⟨4187411,4430524⟩,
  ⟨4187301,4430420⟩,
  ⟨4187191,4430316⟩,
  ⟨4187082,4430211⟩,
  ⟨4186972,4430107⟩,
  ⟨4186862,4430003⟩,
  ⟨4186753,4429899⟩,
  ⟨4186643,4429795⟩,
  ⟨4186533,4429691⟩,
  ⟨4186424,4429587⟩,
  ⟨4186314,4429482⟩,
  ⟨4186205,4429378⟩,
  ⟨4186095,4429274⟩,
  ⟨4185986,4429170⟩,
  ⟨4185876,4429066⟩,
  ⟨4185767,4428962⟩,
  ⟨4185657,4428858⟩,
  ⟨4185548,4428755⟩,
  ⟨4185439,4428651⟩,
  ⟨4185329,4428547⟩,
  ⟨4185220,4428443⟩,
  ⟨4185111,4428339⟩,
  ⟨4185001,4428235⟩,
  ⟨4184892,4428132⟩,
  ⟨4184783,4428028⟩
]

theorem screenB599700Block04128_04160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04128 screenB599700Boundary04160 screenB599700Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4128 screenB599700Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04160_04192 : List CellEndpoint := [
  ⟨4184674,4427924⟩,
  ⟨4184565,4427820⟩,
  ⟨4184455,4427717⟩,
  ⟨4184346,4427613⟩,
  ⟨4184237,4427509⟩,
  ⟨4184128,4427406⟩,
  ⟨4184019,4427302⟩,
  ⟨4183910,4427199⟩,
  ⟨4183801,4427095⟩,
  ⟨4183692,4426991⟩,
  ⟨4183583,4426888⟩,
  ⟨4183474,4426784⟩,
  ⟨4183365,4426681⟩,
  ⟨4183256,4426578⟩,
  ⟨4183147,4426474⟩,
  ⟨4183038,4426371⟩,
  ⟨4182930,4426267⟩,
  ⟨4182821,4426164⟩,
  ⟨4182712,4426061⟩,
  ⟨4182603,4425957⟩,
  ⟨4182495,4425854⟩,
  ⟨4182386,4425751⟩,
  ⟨4182277,4425648⟩,
  ⟨4182169,4425544⟩,
  ⟨4182060,4425441⟩,
  ⟨4181951,4425338⟩,
  ⟨4181843,4425235⟩,
  ⟨4181734,4425132⟩,
  ⟨4181626,4425029⟩,
  ⟨4181517,4424926⟩,
  ⟨4181409,4424822⟩,
  ⟨4181300,4424719⟩
]

theorem screenB599700Block04160_04192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04160 screenB599700Boundary04192 screenB599700Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4160 screenB599700Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04192_04224 : List CellEndpoint := [
  ⟨4181192,4424616⟩,
  ⟨4181083,4424513⟩,
  ⟨4180975,4424410⟩,
  ⟨4180866,4424308⟩,
  ⟨4180758,4424205⟩,
  ⟨4180650,4424102⟩,
  ⟨4180541,4423999⟩,
  ⟨4180433,4423896⟩,
  ⟨4180325,4423793⟩,
  ⟨4180217,4423690⟩,
  ⟨4180108,4423588⟩,
  ⟨4180000,4423485⟩,
  ⟨4179892,4423382⟩,
  ⟨4179784,4423279⟩,
  ⟨4179676,4423177⟩,
  ⟨4179568,4423074⟩,
  ⟨4179460,4422971⟩,
  ⟨4179351,4422869⟩,
  ⟨4179243,4422766⟩,
  ⟨4179135,4422663⟩,
  ⟨4179027,4422561⟩,
  ⟨4178919,4422458⟩,
  ⟨4178812,4422356⟩,
  ⟨4178704,4422253⟩,
  ⟨4178596,4422151⟩,
  ⟨4178488,4422048⟩,
  ⟨4178380,4421946⟩,
  ⟨4178272,4421843⟩,
  ⟨4178164,4421741⟩,
  ⟨4178057,4421639⟩,
  ⟨4177949,4421536⟩,
  ⟨4177841,4421434⟩
]

theorem screenB599700Block04192_04224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04192 screenB599700Boundary04224 screenB599700Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4192 screenB599700Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04224_04256 : List CellEndpoint := [
  ⟨4177733,4421332⟩,
  ⟨4177626,4421229⟩,
  ⟨4177518,4421127⟩,
  ⟨4177410,4421025⟩,
  ⟨4177303,4420923⟩,
  ⟨4177195,4420821⟩,
  ⟨4177088,4420718⟩,
  ⟨4176980,4420616⟩,
  ⟨4176873,4420514⟩,
  ⟨4176765,4420412⟩,
  ⟨4176658,4420310⟩,
  ⟨4176550,4420208⟩,
  ⟨4176443,4420106⟩,
  ⟨4176335,4420004⟩,
  ⟨4176228,4419902⟩,
  ⟨4176120,4419800⟩,
  ⟨4176013,4419698⟩,
  ⟨4175906,4419596⟩,
  ⟨4175798,4419494⟩,
  ⟨4175691,4419392⟩,
  ⟨4175584,4419290⟩,
  ⟨4175477,4419188⟩,
  ⟨4175369,4419087⟩,
  ⟨4175262,4418985⟩,
  ⟨4175155,4418883⟩,
  ⟨4175048,4418781⟩,
  ⟨4174941,4418680⟩,
  ⟨4174834,4418578⟩,
  ⟨4174727,4418476⟩,
  ⟨4174620,4418375⟩,
  ⟨4174513,4418273⟩,
  ⟨4174406,4418171⟩
]

theorem screenB599700Block04224_04256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04224 screenB599700Boundary04256 screenB599700Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4224 screenB599700Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04256_04288 : List CellEndpoint := [
  ⟨4174299,4418070⟩,
  ⟨4174192,4417968⟩,
  ⟨4174085,4417866⟩,
  ⟨4173978,4417765⟩,
  ⟨4173871,4417663⟩,
  ⟨4173764,4417562⟩,
  ⟨4173657,4417460⟩,
  ⟨4173550,4417359⟩,
  ⟨4173444,4417258⟩,
  ⟨4173337,4417156⟩,
  ⟨4173230,4417055⟩,
  ⟨4173123,4416953⟩,
  ⟨4173017,4416852⟩,
  ⟨4172910,4416751⟩,
  ⟨4172803,4416649⟩,
  ⟨4172697,4416548⟩,
  ⟨4172590,4416447⟩,
  ⟨4172483,4416346⟩,
  ⟨4172377,4416244⟩,
  ⟨4172270,4416143⟩,
  ⟨4172164,4416042⟩,
  ⟨4172057,4415941⟩,
  ⟨4171951,4415840⟩,
  ⟨4171844,4415739⟩,
  ⟨4171738,4415638⟩,
  ⟨4171631,4415537⟩,
  ⟨4171525,4415436⟩,
  ⟨4171419,4415335⟩,
  ⟨4171312,4415234⟩,
  ⟨4171206,4415133⟩,
  ⟨4171100,4415032⟩,
  ⟨4170993,4414931⟩
]

theorem screenB599700Block04256_04288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04256 screenB599700Boundary04288 screenB599700Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4256 screenB599700Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04288_04320 : List CellEndpoint := [
  ⟨4170887,4414830⟩,
  ⟨4170781,4414729⟩,
  ⟨4170675,4414628⟩,
  ⟨4170568,4414527⟩,
  ⟨4170462,4414426⟩,
  ⟨4170356,4414326⟩,
  ⟨4170250,4414225⟩,
  ⟨4170144,4414124⟩,
  ⟨4170038,4414023⟩,
  ⟨4169932,4413923⟩,
  ⟨4169826,4413822⟩,
  ⟨4169720,4413721⟩,
  ⟨4169614,4413620⟩,
  ⟨4169508,4413520⟩,
  ⟨4169402,4413419⟩,
  ⟨4169296,4413319⟩,
  ⟨4169190,4413218⟩,
  ⟨4169084,4413118⟩,
  ⟨4168978,4413017⟩,
  ⟨4168872,4412916⟩,
  ⟨4168767,4412816⟩,
  ⟨4168661,4412716⟩,
  ⟨4168555,4412615⟩,
  ⟨4168449,4412515⟩,
  ⟨4168343,4412414⟩,
  ⟨4168238,4412314⟩,
  ⟨4168132,4412214⟩,
  ⟨4168026,4412113⟩,
  ⟨4167921,4412013⟩,
  ⟨4167815,4411913⟩,
  ⟨4167710,4411812⟩,
  ⟨4167604,4411712⟩
]

theorem screenB599700Block04288_04320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04288 screenB599700Boundary04320 screenB599700Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4288 screenB599700Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04320_04352 : List CellEndpoint := [
  ⟨4167498,4411612⟩,
  ⟨4167393,4411512⟩,
  ⟨4167287,4411411⟩,
  ⟨4167182,4411311⟩,
  ⟨4167076,4411211⟩,
  ⟨4166971,4411111⟩,
  ⟨4166866,4411011⟩,
  ⟨4166760,4410911⟩,
  ⟨4166655,4410811⟩,
  ⟨4166549,4410711⟩,
  ⟨4166444,4410611⟩,
  ⟨4166339,4410511⟩,
  ⟨4166233,4410411⟩,
  ⟨4166128,4410311⟩,
  ⟨4166023,4410211⟩,
  ⟨4165918,4410111⟩,
  ⟨4165813,4410011⟩,
  ⟨4165707,4409911⟩,
  ⟨4165602,4409811⟩,
  ⟨4165497,4409711⟩,
  ⟨4165392,4409612⟩,
  ⟨4165287,4409512⟩,
  ⟨4165182,4409412⟩,
  ⟨4165077,4409312⟩,
  ⟨4164972,4409213⟩,
  ⟨4164867,4409113⟩,
  ⟨4164762,4409013⟩,
  ⟨4164657,4408914⟩,
  ⟨4164552,4408814⟩,
  ⟨4164447,4408714⟩,
  ⟨4164342,4408615⟩,
  ⟨4164237,4408515⟩
]

theorem screenB599700Block04320_04352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04320 screenB599700Boundary04352 screenB599700Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4320 screenB599700Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04352_04384 : List CellEndpoint := [
  ⟨4164132,4408416⟩,
  ⟨4164027,4408316⟩,
  ⟨4163923,4408216⟩,
  ⟨4163818,4408117⟩,
  ⟨4163713,4408017⟩,
  ⟨4163608,4407918⟩,
  ⟨4163504,4407819⟩,
  ⟨4163399,4407719⟩,
  ⟨4163294,4407620⟩,
  ⟨4163190,4407520⟩,
  ⟨4163085,4407421⟩,
  ⟨4162980,4407322⟩,
  ⟨4162876,4407222⟩,
  ⟨4162771,4407123⟩,
  ⟨4162667,4407024⟩,
  ⟨4162562,4406925⟩,
  ⟨4162457,4406825⟩,
  ⟨4162353,4406726⟩,
  ⟨4162249,4406627⟩,
  ⟨4162144,4406528⟩,
  ⟨4162040,4406429⟩,
  ⟨4161935,4406330⟩,
  ⟨4161831,4406230⟩,
  ⟨4161727,4406131⟩,
  ⟨4161622,4406032⟩,
  ⟨4161518,4405933⟩,
  ⟨4161414,4405834⟩,
  ⟨4161309,4405735⟩,
  ⟨4161205,4405636⟩,
  ⟨4161101,4405537⟩,
  ⟨4160997,4405438⟩,
  ⟨4160892,4405339⟩
]

theorem screenB599700Block04352_04384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04352 screenB599700Boundary04384 screenB599700Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4352 screenB599700Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04384_04416 : List CellEndpoint := [
  ⟨4160788,4405241⟩,
  ⟨4160684,4405142⟩,
  ⟨4160580,4405043⟩,
  ⟨4160476,4404944⟩,
  ⟨4160372,4404845⟩,
  ⟨4160268,4404746⟩,
  ⟨4160164,4404648⟩,
  ⟨4160060,4404549⟩,
  ⟨4159956,4404450⟩,
  ⟨4159852,4404351⟩,
  ⟨4159748,4404253⟩,
  ⟨4159644,4404154⟩,
  ⟨4159540,4404055⟩,
  ⟨4159436,4403957⟩,
  ⟨4159332,4403858⟩,
  ⟨4159228,4403759⟩,
  ⟨4159125,4403661⟩,
  ⟨4159021,4403562⟩,
  ⟨4158917,4403464⟩,
  ⟨4158813,4403365⟩,
  ⟨4158709,4403267⟩,
  ⟨4158606,4403168⟩,
  ⟨4158502,4403070⟩,
  ⟨4158398,4402971⟩,
  ⟨4158295,4402873⟩,
  ⟨4158191,4402775⟩,
  ⟨4158087,4402676⟩,
  ⟨4157984,4402578⟩,
  ⟨4157880,4402480⟩,
  ⟨4157777,4402381⟩,
  ⟨4157673,4402283⟩,
  ⟨4157570,4402185⟩
]

theorem screenB599700Block04384_04416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04384 screenB599700Boundary04416 screenB599700Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4384 screenB599700Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04416_04448 : List CellEndpoint := [
  ⟨4157466,4402087⟩,
  ⟨4157363,4401988⟩,
  ⟨4157259,4401890⟩,
  ⟨4157156,4401792⟩,
  ⟨4157052,4401694⟩,
  ⟨4156949,4401596⟩,
  ⟨4156846,4401497⟩,
  ⟨4156742,4401399⟩,
  ⟨4156639,4401301⟩,
  ⟨4156536,4401203⟩,
  ⟨4156432,4401105⟩,
  ⟨4156329,4401007⟩,
  ⟨4156226,4400909⟩,
  ⟨4156123,4400811⟩,
  ⟨4156020,4400713⟩,
  ⟨4155916,4400615⟩,
  ⟨4155813,4400517⟩,
  ⟨4155710,4400419⟩,
  ⟨4155607,4400322⟩,
  ⟨4155504,4400224⟩,
  ⟨4155401,4400126⟩,
  ⟨4155298,4400028⟩,
  ⟨4155195,4399930⟩,
  ⟨4155092,4399832⟩,
  ⟨4154989,4399735⟩,
  ⟨4154886,4399637⟩,
  ⟨4154783,4399539⟩,
  ⟨4154680,4399441⟩,
  ⟨4154577,4399344⟩,
  ⟨4154474,4399246⟩,
  ⟨4154371,4399148⟩,
  ⟨4154269,4399051⟩
]

theorem screenB599700Block04416_04448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04416 screenB599700Boundary04448 screenB599700Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4416 screenB599700Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04448_04480 : List CellEndpoint := [
  ⟨4154166,4398953⟩,
  ⟨4154063,4398856⟩,
  ⟨4153960,4398758⟩,
  ⟨4153857,4398661⟩,
  ⟨4153755,4398563⟩,
  ⟨4153652,4398466⟩,
  ⟨4153549,4398368⟩,
  ⟨4153447,4398271⟩,
  ⟨4153344,4398173⟩,
  ⟨4153241,4398076⟩,
  ⟨4153139,4397978⟩,
  ⟨4153036,4397881⟩,
  ⟨4152934,4397784⟩,
  ⟨4152831,4397686⟩,
  ⟨4152728,4397589⟩,
  ⟨4152626,4397492⟩,
  ⟨4152523,4397394⟩,
  ⟨4152421,4397297⟩,
  ⟨4152319,4397200⟩,
  ⟨4152216,4397103⟩,
  ⟨4152114,4397005⟩,
  ⟨4152011,4396908⟩,
  ⟨4151909,4396811⟩,
  ⟨4151807,4396714⟩,
  ⟨4151704,4396617⟩,
  ⟨4151602,4396520⟩,
  ⟨4151500,4396423⟩,
  ⟨4151397,4396325⟩,
  ⟨4151295,4396228⟩,
  ⟨4151193,4396131⟩,
  ⟨4151091,4396034⟩,
  ⟨4150989,4395937⟩
]

theorem screenB599700Block04448_04480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04448 screenB599700Boundary04480 screenB599700Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4448 screenB599700Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04480_04512 : List CellEndpoint := [
  ⟨4150886,4395840⟩,
  ⟨4150784,4395743⟩,
  ⟨4150682,4395647⟩,
  ⟨4150580,4395550⟩,
  ⟨4150478,4395453⟩,
  ⟨4150376,4395356⟩,
  ⟨4150274,4395259⟩,
  ⟨4150172,4395162⟩,
  ⟨4150070,4395065⟩,
  ⟨4149968,4394969⟩,
  ⟨4149866,4394872⟩,
  ⟨4149764,4394775⟩,
  ⟨4149662,4394678⟩,
  ⟨4149560,4394582⟩,
  ⟨4149458,4394485⟩,
  ⟨4149357,4394388⟩,
  ⟨4149255,4394292⟩,
  ⟨4149153,4394195⟩,
  ⟨4149051,4394098⟩,
  ⟨4148949,4394002⟩,
  ⟨4148848,4393905⟩,
  ⟨4148746,4393809⟩,
  ⟨4148644,4393712⟩,
  ⟨4148543,4393616⟩,
  ⟨4148441,4393519⟩,
  ⟨4148339,4393423⟩,
  ⟨4148238,4393326⟩,
  ⟨4148136,4393230⟩,
  ⟨4148034,4393133⟩,
  ⟨4147933,4393037⟩,
  ⟨4147831,4392940⟩,
  ⟨4147730,4392844⟩
]

theorem screenB599700Block04480_04512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04480 screenB599700Boundary04512 screenB599700Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4480 screenB599700Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04512_04544 : List CellEndpoint := [
  ⟨4147628,4392748⟩,
  ⟨4147527,4392651⟩,
  ⟨4147425,4392555⟩,
  ⟨4147324,4392459⟩,
  ⟨4147222,4392363⟩,
  ⟨4147121,4392266⟩,
  ⟨4147020,4392170⟩,
  ⟨4146918,4392074⟩,
  ⟨4146817,4391978⟩,
  ⟨4146716,4391882⟩,
  ⟨4146614,4391785⟩,
  ⟨4146513,4391689⟩,
  ⟨4146412,4391593⟩,
  ⟨4146311,4391497⟩,
  ⟨4146209,4391401⟩,
  ⟨4146108,4391305⟩,
  ⟨4146007,4391209⟩,
  ⟨4145906,4391113⟩,
  ⟨4145805,4391017⟩,
  ⟨4145704,4390921⟩,
  ⟨4145602,4390825⟩,
  ⟨4145501,4390729⟩,
  ⟨4145400,4390633⟩,
  ⟨4145299,4390537⟩,
  ⟨4145198,4390441⟩,
  ⟨4145097,4390345⟩,
  ⟨4144996,4390250⟩,
  ⟨4144895,4390154⟩,
  ⟨4144794,4390058⟩,
  ⟨4144693,4389962⟩,
  ⟨4144593,4389866⟩,
  ⟨4144492,4389771⟩
]

theorem screenB599700Block04512_04544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04512 screenB599700Boundary04544 screenB599700Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4512 screenB599700Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04544_04576 : List CellEndpoint := [
  ⟨4144391,4389675⟩,
  ⟨4144290,4389579⟩,
  ⟨4144189,4389484⟩,
  ⟨4144088,4389388⟩,
  ⟨4143988,4389292⟩,
  ⟨4143887,4389197⟩,
  ⟨4143786,4389101⟩,
  ⟨4143685,4389005⟩,
  ⟨4143585,4388910⟩,
  ⟨4143484,4388814⟩,
  ⟨4143383,4388719⟩,
  ⟨4143283,4388623⟩,
  ⟨4143182,4388528⟩,
  ⟨4143081,4388432⟩,
  ⟨4142981,4388337⟩,
  ⟨4142880,4388241⟩,
  ⟨4142780,4388146⟩,
  ⟨4142679,4388051⟩,
  ⟨4142579,4387955⟩,
  ⟨4142478,4387860⟩,
  ⟨4142378,4387764⟩,
  ⟨4142277,4387669⟩,
  ⟨4142177,4387574⟩,
  ⟨4142077,4387479⟩,
  ⟨4141976,4387383⟩,
  ⟨4141876,4387288⟩,
  ⟨4141775,4387193⟩,
  ⟨4141675,4387098⟩,
  ⟨4141575,4387002⟩,
  ⟨4141474,4386907⟩,
  ⟨4141374,4386812⟩,
  ⟨4141274,4386717⟩
]

theorem screenB599700Block04544_04576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04544 screenB599700Boundary04576 screenB599700Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4544 screenB599700Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04576_04608 : List CellEndpoint := [
  ⟨4141174,4386622⟩,
  ⟨4141074,4386527⟩,
  ⟨4140973,4386432⟩,
  ⟨4140873,4386337⟩,
  ⟨4140773,4386242⟩,
  ⟨4140673,4386146⟩,
  ⟨4140573,4386051⟩,
  ⟨4140473,4385956⟩,
  ⟨4140373,4385862⟩,
  ⟨4140273,4385767⟩,
  ⟨4140173,4385672⟩,
  ⟨4140073,4385577⟩,
  ⟨4139973,4385482⟩,
  ⟨4139873,4385387⟩,
  ⟨4139773,4385292⟩,
  ⟨4139673,4385197⟩,
  ⟨4139573,4385102⟩,
  ⟨4139473,4385008⟩,
  ⟨4139373,4384913⟩,
  ⟨4139273,4384818⟩,
  ⟨4139173,4384723⟩,
  ⟨4139074,4384629⟩,
  ⟨4138974,4384534⟩,
  ⟨4138874,4384439⟩,
  ⟨4138774,4384345⟩,
  ⟨4138674,4384250⟩,
  ⟨4138575,4384155⟩,
  ⟨4138475,4384061⟩,
  ⟨4138375,4383966⟩,
  ⟨4138276,4383872⟩,
  ⟨4138176,4383777⟩,
  ⟨4138076,4383682⟩
]

theorem screenB599700Block04576_04608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04576 screenB599700Boundary04608 screenB599700Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4576 screenB599700Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04608_04640 : List CellEndpoint := [
  ⟨4137977,4383588⟩,
  ⟨4137877,4383493⟩,
  ⟨4137778,4383399⟩,
  ⟨4137678,4383305⟩,
  ⟨4137579,4383210⟩,
  ⟨4137479,4383116⟩,
  ⟨4137380,4383021⟩,
  ⟨4137280,4382927⟩,
  ⟨4137181,4382832⟩,
  ⟨4137081,4382738⟩,
  ⟨4136982,4382644⟩,
  ⟨4136883,4382549⟩,
  ⟨4136783,4382455⟩,
  ⟨4136684,4382361⟩,
  ⟨4136584,4382267⟩,
  ⟨4136485,4382172⟩,
  ⟨4136386,4382078⟩,
  ⟨4136287,4381984⟩,
  ⟨4136187,4381890⟩,
  ⟨4136088,4381796⟩,
  ⟨4135989,4381702⟩,
  ⟨4135890,4381607⟩,
  ⟨4135791,4381513⟩,
  ⟨4135691,4381419⟩,
  ⟨4135592,4381325⟩,
  ⟨4135493,4381231⟩,
  ⟨4135394,4381137⟩,
  ⟨4135295,4381043⟩,
  ⟨4135196,4380949⟩,
  ⟨4135097,4380855⟩,
  ⟨4134998,4380761⟩,
  ⟨4134899,4380667⟩
]

theorem screenB599700Block04608_04640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04608 screenB599700Boundary04640 screenB599700Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4608 screenB599700Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04640_04672 : List CellEndpoint := [
  ⟨4134800,4380573⟩,
  ⟨4134701,4380479⟩,
  ⟨4134602,4380385⟩,
  ⟨4134503,4380292⟩,
  ⟨4134404,4380198⟩,
  ⟨4134305,4380104⟩,
  ⟨4134206,4380010⟩,
  ⟨4134108,4379916⟩,
  ⟨4134009,4379822⟩,
  ⟨4133910,4379729⟩,
  ⟨4133811,4379635⟩,
  ⟨4133712,4379541⟩,
  ⟨4133614,4379448⟩,
  ⟨4133515,4379354⟩,
  ⟨4133416,4379260⟩,
  ⟨4133317,4379167⟩,
  ⟨4133219,4379073⟩,
  ⟨4133120,4378979⟩,
  ⟨4133021,4378886⟩,
  ⟨4132923,4378792⟩,
  ⟨4132824,4378699⟩,
  ⟨4132726,4378605⟩,
  ⟨4132627,4378512⟩,
  ⟨4132529,4378418⟩,
  ⟨4132430,4378325⟩,
  ⟨4132332,4378231⟩,
  ⟨4132233,4378138⟩,
  ⟨4132135,4378044⟩,
  ⟨4132036,4377951⟩,
  ⟨4131938,4377857⟩,
  ⟨4131839,4377764⟩,
  ⟨4131741,4377671⟩
]

theorem screenB599700Block04640_04672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04640 screenB599700Boundary04672 screenB599700Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4640 screenB599700Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04672_04704 : List CellEndpoint := [
  ⟨4131642,4377577⟩,
  ⟨4131544,4377484⟩,
  ⟨4131446,4377391⟩,
  ⟨4131347,4377297⟩,
  ⟨4131249,4377204⟩,
  ⟨4131151,4377111⟩,
  ⟨4131053,4377018⟩,
  ⟨4130954,4376924⟩,
  ⟨4130856,4376831⟩,
  ⟨4130758,4376738⟩,
  ⟨4130660,4376645⟩,
  ⟨4130562,4376552⟩,
  ⟨4130463,4376459⟩,
  ⟨4130365,4376366⟩,
  ⟨4130267,4376272⟩,
  ⟨4130169,4376179⟩,
  ⟨4130071,4376086⟩,
  ⟨4129973,4375993⟩,
  ⟨4129875,4375900⟩,
  ⟨4129777,4375807⟩,
  ⟨4129679,4375714⟩,
  ⟨4129581,4375621⟩,
  ⟨4129483,4375528⟩,
  ⟨4129385,4375436⟩,
  ⟨4129287,4375343⟩,
  ⟨4129189,4375250⟩,
  ⟨4129091,4375157⟩,
  ⟨4128994,4375064⟩,
  ⟨4128896,4374971⟩,
  ⟨4128798,4374878⟩,
  ⟨4128700,4374786⟩,
  ⟨4128602,4374693⟩
]

theorem screenB599700Block04672_04704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04672 screenB599700Boundary04704 screenB599700Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4672 screenB599700Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04704_04736 : List CellEndpoint := [
  ⟨4128504,4374600⟩,
  ⟨4128407,4374507⟩,
  ⟨4128309,4374415⟩,
  ⟨4128211,4374322⟩,
  ⟨4128114,4374229⟩,
  ⟨4128016,4374136⟩,
  ⟨4127918,4374044⟩,
  ⟨4127821,4373951⟩,
  ⟨4127723,4373859⟩,
  ⟨4127625,4373766⟩,
  ⟨4127528,4373673⟩,
  ⟨4127430,4373581⟩,
  ⟨4127333,4373488⟩,
  ⟨4127235,4373396⟩,
  ⟨4127138,4373303⟩,
  ⟨4127040,4373211⟩,
  ⟨4126943,4373118⟩,
  ⟨4126845,4373026⟩,
  ⟨4126748,4372933⟩,
  ⟨4126650,4372841⟩,
  ⟨4126553,4372749⟩,
  ⟨4126456,4372656⟩,
  ⟨4126358,4372564⟩,
  ⟨4126261,4372471⟩,
  ⟨4126164,4372379⟩,
  ⟨4126066,4372287⟩,
  ⟨4125969,4372194⟩,
  ⟨4125872,4372102⟩,
  ⟨4125774,4372010⟩,
  ⟨4125677,4371918⟩,
  ⟨4125580,4371825⟩,
  ⟨4125483,4371733⟩
]

theorem screenB599700Block04704_04736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04704 screenB599700Boundary04736 screenB599700Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4704 screenB599700Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04736_04768 : List CellEndpoint := [
  ⟨4125386,4371641⟩,
  ⟨4125288,4371549⟩,
  ⟨4125191,4371457⟩,
  ⟨4125094,4371365⟩,
  ⟨4124997,4371272⟩,
  ⟨4124900,4371180⟩,
  ⟨4124803,4371088⟩,
  ⟨4124706,4370996⟩,
  ⟨4124609,4370904⟩,
  ⟨4124512,4370812⟩,
  ⟨4124415,4370720⟩,
  ⟨4124318,4370628⟩,
  ⟨4124221,4370536⟩,
  ⟨4124124,4370444⟩,
  ⟨4124027,4370352⟩,
  ⟨4123930,4370260⟩,
  ⟨4123833,4370168⟩,
  ⟨4123736,4370076⟩,
  ⟨4123640,4369985⟩,
  ⟨4123543,4369893⟩,
  ⟨4123446,4369801⟩,
  ⟨4123349,4369709⟩,
  ⟨4123252,4369617⟩,
  ⟨4123156,4369525⟩,
  ⟨4123059,4369434⟩,
  ⟨4122962,4369342⟩,
  ⟨4122865,4369250⟩,
  ⟨4122769,4369159⟩,
  ⟨4122672,4369067⟩,
  ⟨4122575,4368975⟩,
  ⟨4122479,4368883⟩,
  ⟨4122382,4368792⟩
]

theorem screenB599700Block04736_04768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04736 screenB599700Boundary04768 screenB599700Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4736 screenB599700Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04768_04800 : List CellEndpoint := [
  ⟨4122286,4368700⟩,
  ⟨4122189,4368609⟩,
  ⟨4122092,4368517⟩,
  ⟨4121996,4368425⟩,
  ⟨4121899,4368334⟩,
  ⟨4121803,4368242⟩,
  ⟨4121706,4368151⟩,
  ⟨4121610,4368059⟩,
  ⟨4121514,4367968⟩,
  ⟨4121417,4367876⟩,
  ⟨4121321,4367785⟩,
  ⟨4121224,4367693⟩,
  ⟨4121128,4367602⟩,
  ⟨4121032,4367511⟩,
  ⟨4120935,4367419⟩,
  ⟨4120839,4367328⟩,
  ⟨4120743,4367236⟩,
  ⟨4120646,4367145⟩,
  ⟨4120550,4367054⟩,
  ⟨4120454,4366963⟩,
  ⟨4120358,4366871⟩,
  ⟨4120261,4366780⟩,
  ⟨4120165,4366689⟩,
  ⟨4120069,4366598⟩,
  ⟨4119973,4366506⟩,
  ⟨4119877,4366415⟩,
  ⟨4119781,4366324⟩,
  ⟨4119684,4366233⟩,
  ⟨4119588,4366142⟩,
  ⟨4119492,4366050⟩,
  ⟨4119396,4365959⟩,
  ⟨4119300,4365868⟩
]

theorem screenB599700Block04768_04800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04768 screenB599700Boundary04800 screenB599700Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4768 screenB599700Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04800_04832 : List CellEndpoint := [
  ⟨4119204,4365777⟩,
  ⟨4119108,4365686⟩,
  ⟨4119012,4365595⟩,
  ⟨4118916,4365504⟩,
  ⟨4118820,4365413⟩,
  ⟨4118724,4365322⟩,
  ⟨4118628,4365231⟩,
  ⟨4118533,4365140⟩,
  ⟨4118437,4365049⟩,
  ⟨4118341,4364958⟩,
  ⟨4118245,4364867⟩,
  ⟨4118149,4364777⟩,
  ⟨4118053,4364686⟩,
  ⟨4117958,4364595⟩,
  ⟨4117862,4364504⟩,
  ⟨4117766,4364413⟩,
  ⟨4117670,4364322⟩,
  ⟨4117575,4364232⟩,
  ⟨4117479,4364141⟩,
  ⟨4117383,4364050⟩,
  ⟨4117288,4363959⟩,
  ⟨4117192,4363869⟩,
  ⟨4117096,4363778⟩,
  ⟨4117001,4363687⟩,
  ⟨4116905,4363597⟩,
  ⟨4116810,4363506⟩,
  ⟨4116714,4363415⟩,
  ⟨4116619,4363325⟩,
  ⟨4116523,4363234⟩,
  ⟨4116428,4363144⟩,
  ⟨4116332,4363053⟩,
  ⟨4116237,4362962⟩
]

theorem screenB599700Block04800_04832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04800 screenB599700Boundary04832 screenB599700Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4800 screenB599700Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04832_04864 : List CellEndpoint := [
  ⟨4116141,4362872⟩,
  ⟨4116046,4362781⟩,
  ⟨4115950,4362691⟩,
  ⟨4115855,4362600⟩,
  ⟨4115760,4362510⟩,
  ⟨4115664,4362420⟩,
  ⟨4115569,4362329⟩,
  ⟨4115474,4362239⟩,
  ⟨4115378,4362148⟩,
  ⟨4115283,4362058⟩,
  ⟨4115188,4361968⟩,
  ⟨4115092,4361877⟩,
  ⟨4114997,4361787⟩,
  ⟨4114902,4361697⟩,
  ⟨4114807,4361606⟩,
  ⟨4114712,4361516⟩,
  ⟨4114617,4361426⟩,
  ⟨4114521,4361336⟩,
  ⟨4114426,4361245⟩,
  ⟨4114331,4361155⟩,
  ⟨4114236,4361065⟩,
  ⟨4114141,4360975⟩,
  ⟨4114046,4360885⟩,
  ⟨4113951,4360794⟩,
  ⟨4113856,4360704⟩,
  ⟨4113761,4360614⟩,
  ⟨4113666,4360524⟩,
  ⟨4113571,4360434⟩,
  ⟨4113476,4360344⟩,
  ⟨4113381,4360254⟩,
  ⟨4113286,4360164⟩,
  ⟨4113191,4360074⟩
]

theorem screenB599700Block04832_04864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04832 screenB599700Boundary04864 screenB599700Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4832 screenB599700Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04864_04896 : List CellEndpoint := [
  ⟨4113096,4359984⟩,
  ⟨4113001,4359894⟩,
  ⟨4112907,4359804⟩,
  ⟨4112812,4359714⟩,
  ⟨4112717,4359624⟩,
  ⟨4112622,4359534⟩,
  ⟨4112527,4359444⟩,
  ⟨4112433,4359355⟩,
  ⟨4112338,4359265⟩,
  ⟨4112243,4359175⟩,
  ⟨4112149,4359085⟩,
  ⟨4112054,4358995⟩,
  ⟨4111959,4358905⟩,
  ⟨4111865,4358816⟩,
  ⟨4111770,4358726⟩,
  ⟨4111675,4358636⟩,
  ⟨4111581,4358546⟩,
  ⟨4111486,4358457⟩,
  ⟨4111392,4358367⟩,
  ⟨4111297,4358277⟩,
  ⟨4111202,4358188⟩,
  ⟨4111108,4358098⟩,
  ⟨4111013,4358009⟩,
  ⟨4110919,4357919⟩,
  ⟨4110824,4357829⟩,
  ⟨4110730,4357740⟩,
  ⟨4110636,4357650⟩,
  ⟨4110541,4357561⟩,
  ⟨4110447,4357471⟩,
  ⟨4110352,4357382⟩,
  ⟨4110258,4357292⟩,
  ⟨4110164,4357203⟩
]

theorem screenB599700Block04864_04896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04864 screenB599700Boundary04896 screenB599700Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4864 screenB599700Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04896_04928 : List CellEndpoint := [
  ⟨4110069,4357113⟩,
  ⟨4109975,4357024⟩,
  ⟨4109881,4356934⟩,
  ⟨4109787,4356845⟩,
  ⟨4109692,4356756⟩,
  ⟨4109598,4356666⟩,
  ⟨4109504,4356577⟩,
  ⟨4109410,4356488⟩,
  ⟨4109315,4356398⟩,
  ⟨4109221,4356309⟩,
  ⟨4109127,4356220⟩,
  ⟨4109033,4356130⟩,
  ⟨4108939,4356041⟩,
  ⟨4108845,4355952⟩,
  ⟨4108751,4355863⟩,
  ⟨4108657,4355773⟩,
  ⟨4108563,4355684⟩,
  ⟨4108469,4355595⟩,
  ⟨4108375,4355506⟩,
  ⟨4108281,4355417⟩,
  ⟨4108187,4355328⟩,
  ⟨4108093,4355239⟩,
  ⟨4107999,4355150⟩,
  ⟨4107905,4355060⟩,
  ⟨4107811,4354971⟩,
  ⟨4107717,4354882⟩,
  ⟨4107623,4354793⟩,
  ⟨4107529,4354704⟩,
  ⟨4107435,4354615⟩,
  ⟨4107342,4354526⟩,
  ⟨4107248,4354437⟩,
  ⟨4107154,4354348⟩
]

theorem screenB599700Block04896_04928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04896 screenB599700Boundary04928 screenB599700Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4896 screenB599700Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04928_04960 : List CellEndpoint := [
  ⟨4107060,4354260⟩,
  ⟨4106966,4354171⟩,
  ⟨4106873,4354082⟩,
  ⟨4106779,4353993⟩,
  ⟨4106685,4353904⟩,
  ⟨4106592,4353815⟩,
  ⟨4106498,4353726⟩,
  ⟨4106404,4353638⟩,
  ⟨4106311,4353549⟩,
  ⟨4106217,4353460⟩,
  ⟨4106123,4353371⟩,
  ⟨4106030,4353282⟩,
  ⟨4105936,4353194⟩,
  ⟨4105843,4353105⟩,
  ⟨4105749,4353016⟩,
  ⟨4105656,4352928⟩,
  ⟨4105562,4352839⟩,
  ⟨4105469,4352750⟩,
  ⟨4105375,4352662⟩,
  ⟨4105282,4352573⟩,
  ⟨4105188,4352485⟩,
  ⟨4105095,4352396⟩,
  ⟨4105001,4352307⟩,
  ⟨4104908,4352219⟩,
  ⟨4104815,4352130⟩,
  ⟨4104721,4352042⟩,
  ⟨4104628,4351953⟩,
  ⟨4104535,4351865⟩,
  ⟨4104441,4351776⟩,
  ⟨4104348,4351688⟩,
  ⟨4104255,4351599⟩,
  ⟨4104162,4351511⟩
]

theorem screenB599700Block04928_04960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04928 screenB599700Boundary04960 screenB599700Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4928 screenB599700Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04960_04992 : List CellEndpoint := [
  ⟨4104068,4351423⟩,
  ⟨4103975,4351334⟩,
  ⟨4103882,4351246⟩,
  ⟨4103789,4351158⟩,
  ⟨4103696,4351069⟩,
  ⟨4103603,4350981⟩,
  ⟨4103509,4350893⟩,
  ⟨4103416,4350804⟩,
  ⟨4103323,4350716⟩,
  ⟨4103230,4350628⟩,
  ⟨4103137,4350539⟩,
  ⟨4103044,4350451⟩,
  ⟨4102951,4350363⟩,
  ⟨4102858,4350275⟩,
  ⟨4102765,4350187⟩,
  ⟨4102672,4350099⟩,
  ⟨4102579,4350010⟩,
  ⟨4102486,4349922⟩,
  ⟨4102393,4349834⟩,
  ⟨4102300,4349746⟩,
  ⟨4102207,4349658⟩,
  ⟨4102115,4349570⟩,
  ⟨4102022,4349482⟩,
  ⟨4101929,4349394⟩,
  ⟨4101836,4349306⟩,
  ⟨4101743,4349218⟩,
  ⟨4101650,4349130⟩,
  ⟨4101558,4349042⟩,
  ⟨4101465,4348954⟩,
  ⟨4101372,4348866⟩,
  ⟨4101279,4348778⟩,
  ⟨4101187,4348690⟩
]

theorem screenB599700Block04960_04992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04960 screenB599700Boundary04992 screenB599700Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4960 screenB599700Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04992_05024 : List CellEndpoint := [
  ⟨4101094,4348602⟩,
  ⟨4101001,4348514⟩,
  ⟨4100909,4348427⟩,
  ⟨4100816,4348339⟩,
  ⟨4100723,4348251⟩,
  ⟨4100631,4348163⟩,
  ⟨4100538,4348075⟩,
  ⟨4100446,4347987⟩,
  ⟨4100353,4347900⟩,
  ⟨4100260,4347812⟩,
  ⟨4100168,4347724⟩,
  ⟨4100075,4347637⟩,
  ⟨4099983,4347549⟩,
  ⟨4099890,4347461⟩,
  ⟨4099798,4347373⟩,
  ⟨4099706,4347286⟩,
  ⟨4099613,4347198⟩,
  ⟨4099521,4347111⟩,
  ⟨4099428,4347023⟩,
  ⟨4099336,4346935⟩,
  ⟨4099244,4346848⟩,
  ⟨4099151,4346760⟩,
  ⟨4099059,4346673⟩,
  ⟨4098967,4346585⟩,
  ⟨4098874,4346498⟩,
  ⟨4098782,4346410⟩,
  ⟨4098690,4346323⟩,
  ⟨4098598,4346235⟩,
  ⟨4098505,4346148⟩,
  ⟨4098413,4346060⟩,
  ⟨4098321,4345973⟩,
  ⟨4098229,4345886⟩
]

theorem screenB599700Block04992_05024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04992 screenB599700Boundary05024 screenB599700Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4992 screenB599700Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05024_05056 : List CellEndpoint := [
  ⟨4098137,4345798⟩,
  ⟨4098044,4345711⟩,
  ⟨4097952,4345624⟩,
  ⟨4097860,4345536⟩,
  ⟨4097768,4345449⟩,
  ⟨4097676,4345362⟩,
  ⟨4097584,4345274⟩,
  ⟨4097492,4345187⟩,
  ⟨4097400,4345100⟩,
  ⟨4097308,4345013⟩,
  ⟨4097216,4344925⟩,
  ⟨4097124,4344838⟩,
  ⟨4097032,4344751⟩,
  ⟨4096940,4344664⟩,
  ⟨4096848,4344577⟩,
  ⟨4096756,4344489⟩,
  ⟨4096664,4344402⟩,
  ⟨4096572,4344315⟩,
  ⟨4096480,4344228⟩,
  ⟨4096389,4344141⟩,
  ⟨4096297,4344054⟩,
  ⟨4096205,4343967⟩,
  ⟨4096113,4343880⟩,
  ⟨4096021,4343793⟩,
  ⟨4095930,4343706⟩,
  ⟨4095838,4343619⟩,
  ⟨4095746,4343532⟩,
  ⟨4095654,4343445⟩,
  ⟨4095563,4343358⟩,
  ⟨4095471,4343271⟩,
  ⟨4095379,4343184⟩,
  ⟨4095288,4343097⟩
]

theorem screenB599700Block05024_05056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05024 screenB599700Boundary05056 screenB599700Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5024 screenB599700Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05056_05088 : List CellEndpoint := [
  ⟨4095196,4343010⟩,
  ⟨4095104,4342924⟩,
  ⟨4095013,4342837⟩,
  ⟨4094921,4342750⟩,
  ⟨4094830,4342663⟩,
  ⟨4094738,4342576⟩,
  ⟨4094646,4342489⟩,
  ⟨4094555,4342403⟩,
  ⟨4094463,4342316⟩,
  ⟨4094372,4342229⟩,
  ⟨4094280,4342142⟩,
  ⟨4094189,4342056⟩,
  ⟨4094098,4341969⟩,
  ⟨4094006,4341882⟩,
  ⟨4093915,4341796⟩,
  ⟨4093823,4341709⟩,
  ⟨4093732,4341622⟩,
  ⟨4093641,4341536⟩,
  ⟨4093549,4341449⟩,
  ⟨4093458,4341363⟩,
  ⟨4093367,4341276⟩,
  ⟨4093275,4341190⟩,
  ⟨4093184,4341103⟩,
  ⟨4093093,4341017⟩,
  ⟨4093001,4340930⟩,
  ⟨4092910,4340844⟩,
  ⟨4092819,4340757⟩,
  ⟨4092728,4340671⟩,
  ⟨4092637,4340584⟩,
  ⟨4092545,4340498⟩,
  ⟨4092454,4340411⟩,
  ⟨4092363,4340325⟩
]

theorem screenB599700Block05056_05088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05056 screenB599700Boundary05088 screenB599700Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5056 screenB599700Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05088_05120 : List CellEndpoint := [
  ⟨4092272,4340239⟩,
  ⟨4092181,4340152⟩,
  ⟨4092090,4340066⟩,
  ⟨4091999,4339979⟩,
  ⟨4091908,4339893⟩,
  ⟨4091817,4339807⟩,
  ⟨4091726,4339721⟩,
  ⟨4091635,4339634⟩,
  ⟨4091544,4339548⟩,
  ⟨4091453,4339462⟩,
  ⟨4091362,4339376⟩,
  ⟨4091271,4339289⟩,
  ⟨4091180,4339203⟩,
  ⟨4091089,4339117⟩,
  ⟨4090998,4339031⟩,
  ⟨4090907,4338945⟩,
  ⟨4090816,4338859⟩,
  ⟨4090725,4338772⟩,
  ⟨4090634,4338686⟩,
  ⟨4090544,4338600⟩,
  ⟨4090453,4338514⟩,
  ⟨4090362,4338428⟩,
  ⟨4090271,4338342⟩,
  ⟨4090181,4338256⟩,
  ⟨4090090,4338170⟩,
  ⟨4089999,4338084⟩,
  ⟨4089908,4337998⟩,
  ⟨4089818,4337912⟩,
  ⟨4089727,4337826⟩,
  ⟨4089636,4337740⟩,
  ⟨4089546,4337654⟩,
  ⟨4089455,4337568⟩
]

theorem screenB599700Block05088_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05088 screenB599700Boundary05120 screenB599700Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5088 screenB599700Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04096_04160 : List CellEndpoint := screenB599700Rows04096_04128++screenB599700Rows04128_04160
theorem screenB599700Block04096_04160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary04160 screenB599700Rows04096_04160 :=
  screenB599700Block04096_04128.append screenB599700Block04128_04160

def screenB599700Rows04160_04224 : List CellEndpoint := screenB599700Rows04160_04192++screenB599700Rows04192_04224
theorem screenB599700Block04160_04224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04160 screenB599700Boundary04224 screenB599700Rows04160_04224 :=
  screenB599700Block04160_04192.append screenB599700Block04192_04224

def screenB599700Rows04096_04224 : List CellEndpoint := screenB599700Rows04096_04160++screenB599700Rows04160_04224
theorem screenB599700Block04096_04224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary04224 screenB599700Rows04096_04224 :=
  screenB599700Block04096_04160.append screenB599700Block04160_04224

def screenB599700Rows04224_04288 : List CellEndpoint := screenB599700Rows04224_04256++screenB599700Rows04256_04288
theorem screenB599700Block04224_04288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04224 screenB599700Boundary04288 screenB599700Rows04224_04288 :=
  screenB599700Block04224_04256.append screenB599700Block04256_04288

def screenB599700Rows04288_04352 : List CellEndpoint := screenB599700Rows04288_04320++screenB599700Rows04320_04352
theorem screenB599700Block04288_04352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04288 screenB599700Boundary04352 screenB599700Rows04288_04352 :=
  screenB599700Block04288_04320.append screenB599700Block04320_04352

def screenB599700Rows04224_04352 : List CellEndpoint := screenB599700Rows04224_04288++screenB599700Rows04288_04352
theorem screenB599700Block04224_04352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04224 screenB599700Boundary04352 screenB599700Rows04224_04352 :=
  screenB599700Block04224_04288.append screenB599700Block04288_04352

def screenB599700Rows04096_04352 : List CellEndpoint := screenB599700Rows04096_04224++screenB599700Rows04224_04352
theorem screenB599700Block04096_04352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary04352 screenB599700Rows04096_04352 :=
  screenB599700Block04096_04224.append screenB599700Block04224_04352

def screenB599700Rows04352_04416 : List CellEndpoint := screenB599700Rows04352_04384++screenB599700Rows04384_04416
theorem screenB599700Block04352_04416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04352 screenB599700Boundary04416 screenB599700Rows04352_04416 :=
  screenB599700Block04352_04384.append screenB599700Block04384_04416

def screenB599700Rows04416_04480 : List CellEndpoint := screenB599700Rows04416_04448++screenB599700Rows04448_04480
theorem screenB599700Block04416_04480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04416 screenB599700Boundary04480 screenB599700Rows04416_04480 :=
  screenB599700Block04416_04448.append screenB599700Block04448_04480

def screenB599700Rows04352_04480 : List CellEndpoint := screenB599700Rows04352_04416++screenB599700Rows04416_04480
theorem screenB599700Block04352_04480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04352 screenB599700Boundary04480 screenB599700Rows04352_04480 :=
  screenB599700Block04352_04416.append screenB599700Block04416_04480

def screenB599700Rows04480_04544 : List CellEndpoint := screenB599700Rows04480_04512++screenB599700Rows04512_04544
theorem screenB599700Block04480_04544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04480 screenB599700Boundary04544 screenB599700Rows04480_04544 :=
  screenB599700Block04480_04512.append screenB599700Block04512_04544

def screenB599700Rows04544_04608 : List CellEndpoint := screenB599700Rows04544_04576++screenB599700Rows04576_04608
theorem screenB599700Block04544_04608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04544 screenB599700Boundary04608 screenB599700Rows04544_04608 :=
  screenB599700Block04544_04576.append screenB599700Block04576_04608

def screenB599700Rows04480_04608 : List CellEndpoint := screenB599700Rows04480_04544++screenB599700Rows04544_04608
theorem screenB599700Block04480_04608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04480 screenB599700Boundary04608 screenB599700Rows04480_04608 :=
  screenB599700Block04480_04544.append screenB599700Block04544_04608

def screenB599700Rows04352_04608 : List CellEndpoint := screenB599700Rows04352_04480++screenB599700Rows04480_04608
theorem screenB599700Block04352_04608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04352 screenB599700Boundary04608 screenB599700Rows04352_04608 :=
  screenB599700Block04352_04480.append screenB599700Block04480_04608

def screenB599700Rows04096_04608 : List CellEndpoint := screenB599700Rows04096_04352++screenB599700Rows04352_04608
theorem screenB599700Block04096_04608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary04608 screenB599700Rows04096_04608 :=
  screenB599700Block04096_04352.append screenB599700Block04352_04608

def screenB599700Rows04608_04672 : List CellEndpoint := screenB599700Rows04608_04640++screenB599700Rows04640_04672
theorem screenB599700Block04608_04672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04608 screenB599700Boundary04672 screenB599700Rows04608_04672 :=
  screenB599700Block04608_04640.append screenB599700Block04640_04672

def screenB599700Rows04672_04736 : List CellEndpoint := screenB599700Rows04672_04704++screenB599700Rows04704_04736
theorem screenB599700Block04672_04736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04672 screenB599700Boundary04736 screenB599700Rows04672_04736 :=
  screenB599700Block04672_04704.append screenB599700Block04704_04736

def screenB599700Rows04608_04736 : List CellEndpoint := screenB599700Rows04608_04672++screenB599700Rows04672_04736
theorem screenB599700Block04608_04736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04608 screenB599700Boundary04736 screenB599700Rows04608_04736 :=
  screenB599700Block04608_04672.append screenB599700Block04672_04736

def screenB599700Rows04736_04800 : List CellEndpoint := screenB599700Rows04736_04768++screenB599700Rows04768_04800
theorem screenB599700Block04736_04800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04736 screenB599700Boundary04800 screenB599700Rows04736_04800 :=
  screenB599700Block04736_04768.append screenB599700Block04768_04800

def screenB599700Rows04800_04864 : List CellEndpoint := screenB599700Rows04800_04832++screenB599700Rows04832_04864
theorem screenB599700Block04800_04864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04800 screenB599700Boundary04864 screenB599700Rows04800_04864 :=
  screenB599700Block04800_04832.append screenB599700Block04832_04864

def screenB599700Rows04736_04864 : List CellEndpoint := screenB599700Rows04736_04800++screenB599700Rows04800_04864
theorem screenB599700Block04736_04864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04736 screenB599700Boundary04864 screenB599700Rows04736_04864 :=
  screenB599700Block04736_04800.append screenB599700Block04800_04864

def screenB599700Rows04608_04864 : List CellEndpoint := screenB599700Rows04608_04736++screenB599700Rows04736_04864
theorem screenB599700Block04608_04864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04608 screenB599700Boundary04864 screenB599700Rows04608_04864 :=
  screenB599700Block04608_04736.append screenB599700Block04736_04864

def screenB599700Rows04864_04928 : List CellEndpoint := screenB599700Rows04864_04896++screenB599700Rows04896_04928
theorem screenB599700Block04864_04928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04864 screenB599700Boundary04928 screenB599700Rows04864_04928 :=
  screenB599700Block04864_04896.append screenB599700Block04896_04928

def screenB599700Rows04928_04992 : List CellEndpoint := screenB599700Rows04928_04960++screenB599700Rows04960_04992
theorem screenB599700Block04928_04992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04928 screenB599700Boundary04992 screenB599700Rows04928_04992 :=
  screenB599700Block04928_04960.append screenB599700Block04960_04992

def screenB599700Rows04864_04992 : List CellEndpoint := screenB599700Rows04864_04928++screenB599700Rows04928_04992
theorem screenB599700Block04864_04992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04864 screenB599700Boundary04992 screenB599700Rows04864_04992 :=
  screenB599700Block04864_04928.append screenB599700Block04928_04992

def screenB599700Rows04992_05056 : List CellEndpoint := screenB599700Rows04992_05024++screenB599700Rows05024_05056
theorem screenB599700Block04992_05056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04992 screenB599700Boundary05056 screenB599700Rows04992_05056 :=
  screenB599700Block04992_05024.append screenB599700Block05024_05056

def screenB599700Rows05056_05120 : List CellEndpoint := screenB599700Rows05056_05088++screenB599700Rows05088_05120
theorem screenB599700Block05056_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05056 screenB599700Boundary05120 screenB599700Rows05056_05120 :=
  screenB599700Block05056_05088.append screenB599700Block05088_05120

def screenB599700Rows04992_05120 : List CellEndpoint := screenB599700Rows04992_05056++screenB599700Rows05056_05120
theorem screenB599700Block04992_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04992 screenB599700Boundary05120 screenB599700Rows04992_05120 :=
  screenB599700Block04992_05056.append screenB599700Block05056_05120

def screenB599700Rows04864_05120 : List CellEndpoint := screenB599700Rows04864_04992++screenB599700Rows04992_05120
theorem screenB599700Block04864_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04864 screenB599700Boundary05120 screenB599700Rows04864_05120 :=
  screenB599700Block04864_04992.append screenB599700Block04992_05120

def screenB599700Rows04608_05120 : List CellEndpoint := screenB599700Rows04608_04864++screenB599700Rows04864_05120
theorem screenB599700Block04608_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04608 screenB599700Boundary05120 screenB599700Rows04608_05120 :=
  screenB599700Block04608_04864.append screenB599700Block04864_05120

def screenB599700Rows04096_05120 : List CellEndpoint := screenB599700Rows04096_04608++screenB599700Rows04608_05120
theorem screenB599700Block04096_05120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary05120 screenB599700Rows04096_05120 :=
  screenB599700Block04096_04608.append screenB599700Block04608_05120

end V8.RealModel.ScreenGrid
