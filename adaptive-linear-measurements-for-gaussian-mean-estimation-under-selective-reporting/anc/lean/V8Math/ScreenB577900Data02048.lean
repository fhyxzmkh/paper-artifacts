import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows02048_02080 : List CellEndpoint := [
  ⟨4488033,4716978⟩,
  ⟨4487825,4716779⟩,
  ⟨4487618,4716580⟩,
  ⟨4487410,4716382⟩,
  ⟨4487202,4716183⟩,
  ⟨4486995,4715985⟩,
  ⟨4486787,4715787⟩,
  ⟨4486580,4715589⟩,
  ⟨4486372,4715391⟩,
  ⟨4486165,4715193⟩,
  ⟨4485958,4714995⟩,
  ⟨4485751,4714797⟩,
  ⟨4485544,4714599⟩,
  ⟨4485337,4714401⟩,
  ⟨4485131,4714204⟩,
  ⟨4484924,4714006⟩,
  ⟨4484717,4713809⟩,
  ⟨4484511,4713612⟩,
  ⟨4484304,4713414⟩,
  ⟨4484098,4713217⟩,
  ⟨4483892,4713020⟩,
  ⟨4483686,4712823⟩,
  ⟨4483480,4712626⟩,
  ⟨4483274,4712430⟩,
  ⟨4483068,4712233⟩,
  ⟨4482862,4712036⟩,
  ⟨4482657,4711840⟩,
  ⟨4482451,4711643⟩,
  ⟨4482246,4711447⟩,
  ⟨4482040,4711251⟩,
  ⟨4481835,4711055⟩,
  ⟨4481630,4710859⟩
]

theorem screenB577900Block02048_02080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary02080 screenB577900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2048 screenB577900Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02080_02112 : List CellEndpoint := [
  ⟨4481425,4710663⟩,
  ⟨4481219,4710467⟩,
  ⟨4481015,4710271⟩,
  ⟨4480810,4710075⟩,
  ⟨4480605,4709880⟩,
  ⟨4480400,4709684⟩,
  ⟨4480196,4709489⟩,
  ⟨4479991,4709293⟩,
  ⟨4479787,4709098⟩,
  ⟨4479582,4708903⟩,
  ⟨4479378,4708707⟩,
  ⟨4479174,4708512⟩,
  ⟨4478970,4708317⟩,
  ⟨4478766,4708123⟩,
  ⟨4478562,4707928⟩,
  ⟨4478358,4707733⟩,
  ⟨4478155,4707539⟩,
  ⟨4477951,4707344⟩,
  ⟨4477748,4707150⟩,
  ⟨4477544,4706955⟩,
  ⟨4477341,4706761⟩,
  ⟨4477138,4706567⟩,
  ⟨4476934,4706373⟩,
  ⟨4476731,4706179⟩,
  ⟨4476528,4705985⟩,
  ⟨4476326,4705791⟩,
  ⟨4476123,4705597⟩,
  ⟨4475920,4705403⟩,
  ⟨4475717,4705210⟩,
  ⟨4475515,4705016⟩,
  ⟨4475312,4704823⟩,
  ⟨4475110,4704629⟩
]

theorem screenB577900Block02080_02112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02080 screenB577900Boundary02112 screenB577900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2080 screenB577900Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02112_02144 : List CellEndpoint := [
  ⟨4474908,4704436⟩,
  ⟨4474706,4704243⟩,
  ⟨4474503,4704050⟩,
  ⟨4474301,4703857⟩,
  ⟨4474099,4703664⟩,
  ⟨4473898,4703471⟩,
  ⟨4473696,4703278⟩,
  ⟨4473494,4703086⟩,
  ⟨4473293,4702893⟩,
  ⟨4473091,4702701⟩,
  ⟨4472890,4702508⟩,
  ⟨4472688,4702316⟩,
  ⟨4472487,4702124⟩,
  ⟨4472286,4701932⟩,
  ⟨4472085,4701739⟩,
  ⟨4471884,4701547⟩,
  ⟨4471683,4701355⟩,
  ⟨4471482,4701164⟩,
  ⟨4471281,4700972⟩,
  ⟨4471081,4700780⟩,
  ⟨4470880,4700589⟩,
  ⟨4470680,4700397⟩,
  ⟨4470479,4700206⟩,
  ⟨4470279,4700014⟩,
  ⟨4470079,4699823⟩,
  ⟨4469879,4699632⟩,
  ⟨4469679,4699441⟩,
  ⟨4469479,4699250⟩,
  ⟨4469279,4699059⟩,
  ⟨4469079,4698868⟩,
  ⟨4468879,4698677⟩,
  ⟨4468680,4698487⟩
]

theorem screenB577900Block02112_02144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02112 screenB577900Boundary02144 screenB577900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2112 screenB577900Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02144_02176 : List CellEndpoint := [
  ⟨4468480,4698296⟩,
  ⟨4468281,4698105⟩,
  ⟨4468082,4697915⟩,
  ⟨4467882,4697725⟩,
  ⟨4467683,4697534⟩,
  ⟨4467484,4697344⟩,
  ⟨4467285,4697154⟩,
  ⟨4467086,4696964⟩,
  ⟨4466887,4696774⟩,
  ⟨4466688,4696584⟩,
  ⟨4466490,4696394⟩,
  ⟨4466291,4696205⟩,
  ⟨4466093,4696015⟩,
  ⟨4465894,4695826⟩,
  ⟨4465696,4695636⟩,
  ⟨4465498,4695447⟩,
  ⟨4465299,4695257⟩,
  ⟨4465101,4695068⟩,
  ⟨4464903,4694879⟩,
  ⟨4464705,4694690⟩,
  ⟨4464508,4694501⟩,
  ⟨4464310,4694312⟩,
  ⟨4464112,4694123⟩,
  ⟨4463914,4693935⟩,
  ⟨4463717,4693746⟩,
  ⟨4463520,4693557⟩,
  ⟨4463322,4693369⟩,
  ⟨4463125,4693180⟩,
  ⟨4462928,4692992⟩,
  ⟨4462731,4692804⟩,
  ⟨4462534,4692616⟩,
  ⟨4462337,4692427⟩
]

theorem screenB577900Block02144_02176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02144 screenB577900Boundary02176 screenB577900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2144 screenB577900Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02176_02208 : List CellEndpoint := [
  ⟨4462140,4692239⟩,
  ⟨4461943,4692052⟩,
  ⟨4461746,4691864⟩,
  ⟨4461550,4691676⟩,
  ⟨4461353,4691488⟩,
  ⟨4461157,4691301⟩,
  ⟨4460960,4691113⟩,
  ⟨4460764,4690926⟩,
  ⟨4460568,4690738⟩,
  ⟨4460372,4690551⟩,
  ⟨4460176,4690364⟩,
  ⟨4459980,4690176⟩,
  ⟨4459784,4689989⟩,
  ⟨4459588,4689802⟩,
  ⟨4459393,4689615⟩,
  ⟨4459197,4689429⟩,
  ⟨4459001,4689242⟩,
  ⟨4458806,4689055⟩,
  ⟨4458611,4688869⟩,
  ⟨4458415,4688682⟩,
  ⟨4458220,4688496⟩,
  ⟨4458025,4688309⟩,
  ⟨4457830,4688123⟩,
  ⟨4457635,4687937⟩,
  ⟨4457440,4687751⟩,
  ⟨4457245,4687564⟩,
  ⟨4457050,4687379⟩,
  ⟨4456856,4687193⟩,
  ⟨4456661,4687007⟩,
  ⟨4456467,4686821⟩,
  ⟨4456272,4686635⟩,
  ⟨4456078,4686450⟩
]

theorem screenB577900Block02176_02208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02176 screenB577900Boundary02208 screenB577900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2176 screenB577900Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02208_02240 : List CellEndpoint := [
  ⟨4455884,4686264⟩,
  ⟨4455690,4686079⟩,
  ⟨4455495,4685893⟩,
  ⟨4455301,4685708⟩,
  ⟨4455108,4685523⟩,
  ⟨4454914,4685338⟩,
  ⟨4454720,4685153⟩,
  ⟨4454526,4684968⟩,
  ⟨4454333,4684783⟩,
  ⟨4454139,4684598⟩,
  ⟨4453946,4684413⟩,
  ⟨4453752,4684229⟩,
  ⟨4453559,4684044⟩,
  ⟨4453366,4683860⟩,
  ⟨4453173,4683675⟩,
  ⟨4452980,4683491⟩,
  ⟨4452787,4683306⟩,
  ⟨4452594,4683122⟩,
  ⟨4452401,4682938⟩,
  ⟨4452208,4682754⟩,
  ⟨4452016,4682570⟩,
  ⟨4451823,4682386⟩,
  ⟨4451630,4682202⟩,
  ⟨4451438,4682019⟩,
  ⟨4451246,4681835⟩,
  ⟨4451053,4681651⟩,
  ⟨4450861,4681468⟩,
  ⟨4450669,4681284⟩,
  ⟨4450477,4681101⟩,
  ⟨4450285,4680918⟩,
  ⟨4450093,4680734⟩,
  ⟨4449901,4680551⟩
]

theorem screenB577900Block02208_02240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02208 screenB577900Boundary02240 screenB577900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2208 screenB577900Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02240_02272 : List CellEndpoint := [
  ⟨4449710,4680368⟩,
  ⟨4449518,4680185⟩,
  ⟨4449327,4680002⟩,
  ⟨4449135,4679819⟩,
  ⟨4448944,4679637⟩,
  ⟨4448752,4679454⟩,
  ⟨4448561,4679271⟩,
  ⟨4448370,4679089⟩,
  ⟨4448179,4678906⟩,
  ⟨4447988,4678724⟩,
  ⟨4447797,4678541⟩,
  ⟨4447606,4678359⟩,
  ⟨4447415,4678177⟩,
  ⟨4447224,4677995⟩,
  ⟨4447034,4677813⟩,
  ⟨4446843,4677631⟩,
  ⟨4446653,4677449⟩,
  ⟨4446462,4677267⟩,
  ⟨4446272,4677085⟩,
  ⟨4446082,4676904⟩,
  ⟨4445892,4676722⟩,
  ⟨4445702,4676541⟩,
  ⟨4445512,4676359⟩,
  ⟨4445322,4676178⟩,
  ⟨4445132,4675997⟩,
  ⟨4444942,4675815⟩,
  ⟨4444752,4675634⟩,
  ⟨4444563,4675453⟩,
  ⟨4444373,4675272⟩,
  ⟨4444184,4675091⟩,
  ⟨4443994,4674910⟩,
  ⟨4443805,4674730⟩
]

theorem screenB577900Block02240_02272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02240 screenB577900Boundary02272 screenB577900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2240 screenB577900Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02272_02304 : List CellEndpoint := [
  ⟨4443616,4674549⟩,
  ⟨4443426,4674368⟩,
  ⟨4443237,4674188⟩,
  ⟨4443048,4674007⟩,
  ⟨4442859,4673827⟩,
  ⟨4442670,4673646⟩,
  ⟨4442482,4673466⟩,
  ⟨4442293,4673286⟩,
  ⟨4442104,4673106⟩,
  ⟨4441916,4672926⟩,
  ⟨4441727,4672746⟩,
  ⟨4441539,4672566⟩,
  ⟨4441350,4672386⟩,
  ⟨4441162,4672206⟩,
  ⟨4440974,4672027⟩,
  ⟨4440786,4671847⟩,
  ⟨4440598,4671667⟩,
  ⟨4440410,4671488⟩,
  ⟨4440222,4671309⟩,
  ⟨4440034,4671129⟩,
  ⟨4439846,4670950⟩,
  ⟨4439659,4670771⟩,
  ⟨4439471,4670592⟩,
  ⟨4439283,4670413⟩,
  ⟨4439096,4670234⟩,
  ⟨4438909,4670055⟩,
  ⟨4438721,4669876⟩,
  ⟨4438534,4669697⟩,
  ⟨4438347,4669519⟩,
  ⟨4438160,4669340⟩,
  ⟨4437973,4669161⟩,
  ⟨4437786,4668983⟩
]

theorem screenB577900Block02272_02304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02272 screenB577900Boundary02304 screenB577900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2272 screenB577900Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02304_02336 : List CellEndpoint := [
  ⟨4437599,4668805⟩,
  ⟨4437412,4668626⟩,
  ⟨4437226,4668448⟩,
  ⟨4437039,4668270⟩,
  ⟨4436852,4668092⟩,
  ⟨4436666,4667914⟩,
  ⟨4436479,4667736⟩,
  ⟨4436293,4667558⟩,
  ⟨4436107,4667380⟩,
  ⟨4435921,4667202⟩,
  ⟨4435734,4667024⟩,
  ⟨4435548,4666847⟩,
  ⟨4435362,4666669⟩,
  ⟨4435177,4666492⟩,
  ⟨4434991,4666314⟩,
  ⟨4434805,4666137⟩,
  ⟨4434619,4665960⟩,
  ⟨4434434,4665783⟩,
  ⟨4434248,4665605⟩,
  ⟨4434063,4665428⟩,
  ⟨4433877,4665251⟩,
  ⟨4433692,4665074⟩,
  ⟨4433507,4664898⟩,
  ⟨4433321,4664721⟩,
  ⟨4433136,4664544⟩,
  ⟨4432951,4664367⟩,
  ⟨4432766,4664191⟩,
  ⟨4432581,4664014⟩,
  ⟨4432397,4663838⟩,
  ⟨4432212,4663662⟩,
  ⟨4432027,4663485⟩,
  ⟨4431843,4663309⟩
]

theorem screenB577900Block02304_02336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02304 screenB577900Boundary02336 screenB577900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2304 screenB577900Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02336_02368 : List CellEndpoint := [
  ⟨4431658,4663133⟩,
  ⟨4431474,4662957⟩,
  ⟨4431289,4662781⟩,
  ⟨4431105,4662605⟩,
  ⟨4430921,4662429⟩,
  ⟨4430737,4662253⟩,
  ⟨4430552,4662077⟩,
  ⟨4430368,4661902⟩,
  ⟨4430184,4661726⟩,
  ⟨4430001,4661551⟩,
  ⟨4429817,4661375⟩,
  ⟨4429633,4661200⟩,
  ⟨4429449,4661025⟩,
  ⟨4429266,4660849⟩,
  ⟨4429082,4660674⟩,
  ⟨4428899,4660499⟩,
  ⟨4428715,4660324⟩,
  ⟨4428532,4660149⟩,
  ⟨4428349,4659974⟩,
  ⟨4428166,4659799⟩,
  ⟨4427983,4659624⟩,
  ⟨4427800,4659450⟩,
  ⟨4427617,4659275⟩,
  ⟨4427434,4659100⟩,
  ⟨4427251,4658926⟩,
  ⟨4427068,4658751⟩,
  ⟨4426885,4658577⟩,
  ⟨4426703,4658403⟩,
  ⟨4426520,4658229⟩,
  ⟨4426338,4658054⟩,
  ⟨4426155,4657880⟩,
  ⟨4425973,4657706⟩
]

theorem screenB577900Block02336_02368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02336 screenB577900Boundary02368 screenB577900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2336 screenB577900Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02368_02400 : List CellEndpoint := [
  ⟨4425791,4657532⟩,
  ⟨4425609,4657358⟩,
  ⟨4425427,4657185⟩,
  ⟨4425245,4657011⟩,
  ⟨4425063,4656837⟩,
  ⟨4424881,4656663⟩,
  ⟨4424699,4656490⟩,
  ⟨4424517,4656316⟩,
  ⟨4424335,4656143⟩,
  ⟨4424154,4655970⟩,
  ⟨4423972,4655796⟩,
  ⟨4423791,4655623⟩,
  ⟨4423609,4655450⟩,
  ⟨4423428,4655277⟩,
  ⟨4423247,4655104⟩,
  ⟨4423065,4654931⟩,
  ⟨4422884,4654758⟩,
  ⟨4422703,4654585⟩,
  ⟨4422522,4654412⟩,
  ⟨4422341,4654240⟩,
  ⟨4422160,4654067⟩,
  ⟨4421980,4653895⟩,
  ⟨4421799,4653722⟩,
  ⟨4421618,4653550⟩,
  ⟨4421438,4653377⟩,
  ⟨4421257,4653205⟩,
  ⟨4421077,4653033⟩,
  ⟨4420896,4652861⟩,
  ⟨4420716,4652688⟩,
  ⟨4420536,4652516⟩,
  ⟨4420355,4652344⟩,
  ⟨4420175,4652173⟩
]

theorem screenB577900Block02368_02400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02368 screenB577900Boundary02400 screenB577900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2368 screenB577900Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02400_02432 : List CellEndpoint := [
  ⟨4419995,4652001⟩,
  ⟨4419815,4651829⟩,
  ⟨4419635,4651657⟩,
  ⟨4419456,4651486⟩,
  ⟨4419276,4651314⟩,
  ⟨4419096,4651143⟩,
  ⟨4418917,4650971⟩,
  ⟨4418737,4650800⟩,
  ⟨4418557,4650628⟩,
  ⟨4418378,4650457⟩,
  ⟨4418199,4650286⟩,
  ⟨4418019,4650115⟩,
  ⟨4417840,4649944⟩,
  ⟨4417661,4649773⟩,
  ⟨4417482,4649602⟩,
  ⟨4417303,4649431⟩,
  ⟨4417124,4649260⟩,
  ⟨4416945,4649090⟩,
  ⟨4416766,4648919⟩,
  ⟨4416587,4648748⟩,
  ⟨4416409,4648578⟩,
  ⟨4416230,4648407⟩,
  ⟨4416052,4648237⟩,
  ⟨4415873,4648067⟩,
  ⟨4415695,4647896⟩,
  ⟨4415516,4647726⟩,
  ⟨4415338,4647556⟩,
  ⟨4415160,4647386⟩,
  ⟨4414982,4647216⟩,
  ⟨4414804,4647046⟩,
  ⟨4414626,4646876⟩,
  ⟨4414448,4646706⟩
]

theorem screenB577900Block02400_02432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02400 screenB577900Boundary02432 screenB577900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2400 screenB577900Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02432_02464 : List CellEndpoint := [
  ⟨4414270,4646536⟩,
  ⟨4414092,4646367⟩,
  ⟨4413914,4646197⟩,
  ⟨4413736,4646028⟩,
  ⟨4413559,4645858⟩,
  ⟨4413381,4645689⟩,
  ⟨4413204,4645519⟩,
  ⟨4413026,4645350⟩,
  ⟨4412849,4645181⟩,
  ⟨4412672,4645012⟩,
  ⟨4412494,4644842⟩,
  ⟨4412317,4644673⟩,
  ⟨4412140,4644504⟩,
  ⟨4411963,4644335⟩,
  ⟨4411786,4644167⟩,
  ⟨4411609,4643998⟩,
  ⟨4411433,4643829⟩,
  ⟨4411256,4643660⟩,
  ⟨4411079,4643492⟩,
  ⟨4410902,4643323⟩,
  ⟨4410726,4643155⟩,
  ⟨4410549,4642986⟩,
  ⟨4410373,4642818⟩,
  ⟨4410197,4642650⟩,
  ⟨4410020,4642481⟩,
  ⟨4409844,4642313⟩,
  ⟨4409668,4642145⟩,
  ⟨4409492,4641977⟩,
  ⟨4409316,4641809⟩,
  ⟨4409140,4641641⟩,
  ⟨4408964,4641473⟩,
  ⟨4408788,4641306⟩
]

theorem screenB577900Block02432_02464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02432 screenB577900Boundary02464 screenB577900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2432 screenB577900Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02464_02496 : List CellEndpoint := [
  ⟨4408612,4641138⟩,
  ⟨4408436,4640970⟩,
  ⟨4408261,4640803⟩,
  ⟨4408085,4640635⟩,
  ⟨4407910,4640468⟩,
  ⟨4407734,4640300⟩,
  ⟨4407559,4640133⟩,
  ⟨4407384,4639965⟩,
  ⟨4407208,4639798⟩,
  ⟨4407033,4639631⟩,
  ⟨4406858,4639464⟩,
  ⟨4406683,4639297⟩,
  ⟨4406508,4639130⟩,
  ⟨4406333,4638963⟩,
  ⟨4406158,4638796⟩,
  ⟨4405983,4638629⟩,
  ⟨4405808,4638463⟩,
  ⟨4405634,4638296⟩,
  ⟨4405459,4638129⟩,
  ⟨4405285,4637963⟩,
  ⟨4405110,4637796⟩,
  ⟨4404936,4637630⟩,
  ⟨4404761,4637463⟩,
  ⟨4404587,4637297⟩,
  ⟨4404413,4637131⟩,
  ⟨4404239,4636965⟩,
  ⟨4404064,4636799⟩,
  ⟨4403890,4636633⟩,
  ⟨4403716,4636467⟩,
  ⟨4403542,4636301⟩,
  ⟨4403369,4636135⟩,
  ⟨4403195,4635969⟩
]

theorem screenB577900Block02464_02496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02464 screenB577900Boundary02496 screenB577900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2464 screenB577900Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02496_02528 : List CellEndpoint := [
  ⟨4403021,4635803⟩,
  ⟨4402847,4635637⟩,
  ⟨4402674,4635472⟩,
  ⟨4402500,4635306⟩,
  ⟨4402327,4635141⟩,
  ⟨4402153,4634975⟩,
  ⟨4401980,4634810⟩,
  ⟨4401807,4634645⟩,
  ⟨4401634,4634479⟩,
  ⟨4401460,4634314⟩,
  ⟨4401287,4634149⟩,
  ⟨4401114,4633984⟩,
  ⟨4400941,4633819⟩,
  ⟨4400768,4633654⟩,
  ⟨4400595,4633489⟩,
  ⟨4400423,4633324⟩,
  ⟨4400250,4633159⟩,
  ⟨4400077,4632995⟩,
  ⟨4399905,4632830⟩,
  ⟨4399732,4632665⟩,
  ⟨4399560,4632501⟩,
  ⟨4399387,4632336⟩,
  ⟨4399215,4632172⟩,
  ⟨4399043,4632007⟩,
  ⟨4398870,4631843⟩,
  ⟨4398698,4631679⟩,
  ⟨4398526,4631515⟩,
  ⟨4398354,4631351⟩,
  ⟨4398182,4631186⟩,
  ⟨4398010,4631022⟩,
  ⟨4397838,4630859⟩,
  ⟨4397667,4630695⟩
]

theorem screenB577900Block02496_02528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02496 screenB577900Boundary02528 screenB577900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2496 screenB577900Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02528_02560 : List CellEndpoint := [
  ⟨4397495,4630531⟩,
  ⟨4397323,4630367⟩,
  ⟨4397152,4630203⟩,
  ⟨4396980,4630040⟩,
  ⟨4396809,4629876⟩,
  ⟨4396637,4629713⟩,
  ⟨4396466,4629549⟩,
  ⟨4396294,4629386⟩,
  ⟨4396123,4629222⟩,
  ⟨4395952,4629059⟩,
  ⟨4395781,4628896⟩,
  ⟨4395610,4628733⟩,
  ⟨4395439,4628569⟩,
  ⟨4395268,4628406⟩,
  ⟨4395097,4628243⟩,
  ⟨4394926,4628080⟩,
  ⟨4394756,4627918⟩,
  ⟨4394585,4627755⟩,
  ⟨4394414,4627592⟩,
  ⟨4394244,4627429⟩,
  ⟨4394073,4627267⟩,
  ⟨4393903,4627104⟩,
  ⟨4393732,4626942⟩,
  ⟨4393562,4626779⟩,
  ⟨4393392,4626617⟩,
  ⟨4393222,4626454⟩,
  ⟨4393051,4626292⟩,
  ⟨4392881,4626130⟩,
  ⟨4392711,4625968⟩,
  ⟨4392541,4625805⟩,
  ⟨4392371,4625643⟩,
  ⟨4392202,4625481⟩
]

theorem screenB577900Block02528_02560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02528 screenB577900Boundary02560 screenB577900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2528 screenB577900Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02560_02592 : List CellEndpoint := [
  ⟨4392032,4625319⟩,
  ⟨4391862,4625157⟩,
  ⟨4391692,4624996⟩,
  ⟨4391523,4624834⟩,
  ⟨4391353,4624672⟩,
  ⟨4391184,4624511⟩,
  ⟨4391014,4624349⟩,
  ⟨4390845,4624187⟩,
  ⟨4390676,4624026⟩,
  ⟨4390507,4623864⟩,
  ⟨4390337,4623703⟩,
  ⟨4390168,4623542⟩,
  ⟨4389999,4623381⟩,
  ⟨4389830,4623219⟩,
  ⟨4389661,4623058⟩,
  ⟨4389492,4622897⟩,
  ⟨4389324,4622736⟩,
  ⟨4389155,4622575⟩,
  ⟨4388986,4622414⟩,
  ⟨4388817,4622253⟩,
  ⟨4388649,4622093⟩,
  ⟨4388480,4621932⟩,
  ⟨4388312,4621771⟩,
  ⟨4388143,4621610⟩,
  ⟨4387975,4621450⟩,
  ⟨4387807,4621289⟩,
  ⟨4387639,4621129⟩,
  ⟨4387470,4620969⟩,
  ⟨4387302,4620808⟩,
  ⟨4387134,4620648⟩,
  ⟨4386966,4620488⟩,
  ⟨4386798,4620327⟩
]

theorem screenB577900Block02560_02592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02560 screenB577900Boundary02592 screenB577900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2560 screenB577900Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02592_02624 : List CellEndpoint := [
  ⟨4386631,4620167⟩,
  ⟨4386463,4620007⟩,
  ⟨4386295,4619847⟩,
  ⟨4386127,4619687⟩,
  ⟨4385960,4619527⟩,
  ⟨4385792,4619368⟩,
  ⟨4385625,4619208⟩,
  ⟨4385457,4619048⟩,
  ⟨4385290,4618888⟩,
  ⟨4385122,4618729⟩,
  ⟨4384955,4618569⟩,
  ⟨4384788,4618410⟩,
  ⟨4384621,4618250⟩,
  ⟨4384454,4618091⟩,
  ⟨4384286,4617932⟩,
  ⟨4384119,4617772⟩,
  ⟨4383953,4617613⟩,
  ⟨4383786,4617454⟩,
  ⟨4383619,4617295⟩,
  ⟨4383452,4617136⟩,
  ⟨4383285,4616977⟩,
  ⟨4383119,4616818⟩,
  ⟨4382952,4616659⟩,
  ⟨4382786,4616500⟩,
  ⟨4382619,4616342⟩,
  ⟨4382453,4616183⟩,
  ⟨4382286,4616024⟩,
  ⟨4382120,4615866⟩,
  ⟨4381954,4615707⟩,
  ⟨4381788,4615549⟩,
  ⟨4381622,4615390⟩,
  ⟨4381455,4615232⟩
]

theorem screenB577900Block02592_02624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02592 screenB577900Boundary02624 screenB577900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2592 screenB577900Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02624_02656 : List CellEndpoint := [
  ⟨4381289,4615073⟩,
  ⟨4381124,4614915⟩,
  ⟨4380958,4614757⟩,
  ⟨4380792,4614599⟩,
  ⟨4380626,4614441⟩,
  ⟨4380460,4614283⟩,
  ⟨4380295,4614125⟩,
  ⟨4380129,4613967⟩,
  ⟨4379963,4613809⟩,
  ⟨4379798,4613651⟩,
  ⟨4379633,4613493⟩,
  ⟨4379467,4613335⟩,
  ⟨4379302,4613178⟩,
  ⟨4379137,4613020⟩,
  ⟨4378971,4612863⟩,
  ⟨4378806,4612705⟩,
  ⟨4378641,4612548⟩,
  ⟨4378476,4612390⟩,
  ⟨4378311,4612233⟩,
  ⟨4378146,4612076⟩,
  ⟨4377981,4611918⟩,
  ⟨4377816,4611761⟩,
  ⟨4377652,4611604⟩,
  ⟨4377487,4611447⟩,
  ⟨4377322,4611290⟩,
  ⟨4377158,4611133⟩,
  ⟨4376993,4610976⟩,
  ⟨4376829,4610819⟩,
  ⟨4376664,4610663⟩,
  ⟨4376500,4610506⟩,
  ⟨4376336,4610349⟩,
  ⟨4376171,4610193⟩
]

theorem screenB577900Block02624_02656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02624 screenB577900Boundary02656 screenB577900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2624 screenB577900Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02656_02688 : List CellEndpoint := [
  ⟨4376007,4610036⟩,
  ⟨4375843,4609880⟩,
  ⟨4375679,4609723⟩,
  ⟨4375515,4609567⟩,
  ⟨4375351,4609410⟩,
  ⟨4375187,4609254⟩,
  ⟨4375023,4609098⟩,
  ⟨4374860,4608942⟩,
  ⟨4374696,4608785⟩,
  ⟨4374532,4608629⟩,
  ⟨4374368,4608473⟩,
  ⟨4374205,4608317⟩,
  ⟨4374041,4608161⟩,
  ⟨4373878,4608005⟩,
  ⟨4373714,4607850⟩,
  ⟨4373551,4607694⟩,
  ⟨4373388,4607538⟩,
  ⟨4373225,4607383⟩,
  ⟨4373061,4607227⟩,
  ⟨4372898,4607071⟩,
  ⟨4372735,4606916⟩,
  ⟨4372572,4606760⟩,
  ⟨4372409,4606605⟩,
  ⟨4372246,4606450⟩,
  ⟨4372083,4606294⟩,
  ⟨4371921,4606139⟩,
  ⟨4371758,4605984⟩,
  ⟨4371595,4605829⟩,
  ⟨4371433,4605674⟩,
  ⟨4371270,4605519⟩,
  ⟨4371107,4605364⟩,
  ⟨4370945,4605209⟩
]

theorem screenB577900Block02656_02688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02656 screenB577900Boundary02688 screenB577900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2656 screenB577900Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02688_02720 : List CellEndpoint := [
  ⟨4370783,4605054⟩,
  ⟨4370620,4604899⟩,
  ⟨4370458,4604744⟩,
  ⟨4370296,4604590⟩,
  ⟨4370133,4604435⟩,
  ⟨4369971,4604280⟩,
  ⟨4369809,4604126⟩,
  ⟨4369647,4603971⟩,
  ⟨4369485,4603817⟩,
  ⟨4369323,4603663⟩,
  ⟨4369161,4603508⟩,
  ⟨4369000,4603354⟩,
  ⟨4368838,4603200⟩,
  ⟨4368676,4603046⟩,
  ⟨4368515,4602891⟩,
  ⟨4368353,4602737⟩,
  ⟨4368191,4602583⟩,
  ⟨4368030,4602429⟩,
  ⟨4367868,4602275⟩,
  ⟨4367707,4602122⟩,
  ⟨4367546,4601968⟩,
  ⟨4367384,4601814⟩,
  ⟨4367223,4601660⟩,
  ⟨4367062,4601507⟩,
  ⟨4366901,4601353⟩,
  ⟨4366740,4601199⟩,
  ⟨4366579,4601046⟩,
  ⟨4366418,4600893⟩,
  ⟨4366257,4600739⟩,
  ⟨4366096,4600586⟩,
  ⟨4365935,4600432⟩,
  ⟨4365775,4600279⟩
]

theorem screenB577900Block02688_02720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02688 screenB577900Boundary02720 screenB577900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2688 screenB577900Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02720_02752 : List CellEndpoint := [
  ⟨4365614,4600126⟩,
  ⟨4365453,4599973⟩,
  ⟨4365293,4599820⟩,
  ⟨4365132,4599667⟩,
  ⟨4364972,4599514⟩,
  ⟨4364811,4599361⟩,
  ⟨4364651,4599208⟩,
  ⟨4364491,4599055⟩,
  ⟨4364331,4598902⟩,
  ⟨4364170,4598750⟩,
  ⟨4364010,4598597⟩,
  ⟨4363850,4598444⟩,
  ⟨4363690,4598292⟩,
  ⟨4363530,4598139⟩,
  ⟨4363370,4597987⟩,
  ⟨4363210,4597834⟩,
  ⟨4363050,4597682⟩,
  ⟨4362891,4597530⟩,
  ⟨4362731,4597377⟩,
  ⟨4362571,4597225⟩,
  ⟨4362412,4597073⟩,
  ⟨4362252,4596921⟩,
  ⟨4362093,4596769⟩,
  ⟨4361933,4596617⟩,
  ⟨4361774,4596465⟩,
  ⟨4361614,4596313⟩,
  ⟨4361455,4596161⟩,
  ⟨4361296,4596009⟩,
  ⟨4361137,4595858⟩,
  ⟨4360978,4595706⟩,
  ⟨4360819,4595554⟩,
  ⟨4360659,4595403⟩
]

theorem screenB577900Block02720_02752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02720 screenB577900Boundary02752 screenB577900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2720 screenB577900Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02752_02784 : List CellEndpoint := [
  ⟨4360500,4595251⟩,
  ⟨4360342,4595099⟩,
  ⟨4360183,4594948⟩,
  ⟨4360024,4594797⟩,
  ⟨4359865,4594645⟩,
  ⟨4359706,4594494⟩,
  ⟨4359548,4594343⟩,
  ⟨4359389,4594191⟩,
  ⟨4359231,4594040⟩,
  ⟨4359072,4593889⟩,
  ⟨4358914,4593738⟩,
  ⟨4358755,4593587⟩,
  ⟨4358597,4593436⟩,
  ⟨4358439,4593285⟩,
  ⟨4358280,4593134⟩,
  ⟨4358122,4592984⟩,
  ⟨4357964,4592833⟩,
  ⟨4357806,4592682⟩,
  ⟨4357648,4592532⟩,
  ⟨4357490,4592381⟩,
  ⟨4357332,4592230⟩,
  ⟨4357174,4592080⟩,
  ⟨4357016,4591929⟩,
  ⟨4356858,4591779⟩,
  ⟨4356701,4591629⟩,
  ⟨4356543,4591478⟩,
  ⟨4356385,4591328⟩,
  ⟨4356228,4591178⟩,
  ⟨4356070,4591028⟩,
  ⟨4355913,4590878⟩,
  ⟨4355755,4590728⟩,
  ⟨4355598,4590578⟩
]

theorem screenB577900Block02752_02784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02752 screenB577900Boundary02784 screenB577900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2752 screenB577900Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02784_02816 : List CellEndpoint := [
  ⟨4355441,4590428⟩,
  ⟨4355283,4590278⟩,
  ⟨4355126,4590128⟩,
  ⟨4354969,4589978⟩,
  ⟨4354812,4589828⟩,
  ⟨4354655,4589678⟩,
  ⟨4354498,4589529⟩,
  ⟨4354341,4589379⟩,
  ⟨4354184,4589230⟩,
  ⟨4354027,4589080⟩,
  ⟨4353870,4588931⟩,
  ⟨4353713,4588781⟩,
  ⟨4353557,4588632⟩,
  ⟨4353400,4588483⟩,
  ⟨4353243,4588333⟩,
  ⟨4353087,4588184⟩,
  ⟨4352930,4588035⟩,
  ⟨4352774,4587886⟩,
  ⟨4352618,4587737⟩,
  ⟨4352461,4587588⟩,
  ⟨4352305,4587439⟩,
  ⟨4352149,4587290⟩,
  ⟨4351992,4587141⟩,
  ⟨4351836,4586992⟩,
  ⟨4351680,4586843⟩,
  ⟨4351524,4586694⟩,
  ⟨4351368,4586546⟩,
  ⟨4351212,4586397⟩,
  ⟨4351056,4586249⟩,
  ⟨4350900,4586100⟩,
  ⟨4350745,4585951⟩,
  ⟨4350589,4585803⟩
]

theorem screenB577900Block02784_02816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02784 screenB577900Boundary02816 screenB577900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2784 screenB577900Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02816_02848 : List CellEndpoint := [
  ⟨4350433,4585655⟩,
  ⟨4350278,4585506⟩,
  ⟨4350122,4585358⟩,
  ⟨4349966,4585210⟩,
  ⟨4349811,4585062⟩,
  ⟨4349656,4584913⟩,
  ⟨4349500,4584765⟩,
  ⟨4349345,4584617⟩,
  ⟨4349189,4584469⟩,
  ⟨4349034,4584321⟩,
  ⟨4348879,4584173⟩,
  ⟨4348724,4584025⟩,
  ⟨4348569,4583878⟩,
  ⟨4348414,4583730⟩,
  ⟨4348259,4583582⟩,
  ⟨4348104,4583434⟩,
  ⟨4347949,4583287⟩,
  ⟨4347794,4583139⟩,
  ⟨4347639,4582992⟩,
  ⟨4347484,4582844⟩,
  ⟨4347330,4582697⟩,
  ⟨4347175,4582549⟩,
  ⟨4347021,4582402⟩,
  ⟨4346866,4582255⟩,
  ⟨4346711,4582107⟩,
  ⟨4346557,4581960⟩,
  ⟨4346403,4581813⟩,
  ⟨4346248,4581666⟩,
  ⟨4346094,4581519⟩,
  ⟨4345940,4581372⟩,
  ⟨4345786,4581225⟩,
  ⟨4345631,4581078⟩
]

theorem screenB577900Block02816_02848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02816 screenB577900Boundary02848 screenB577900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2816 screenB577900Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02848_02880 : List CellEndpoint := [
  ⟨4345477,4580931⟩,
  ⟨4345323,4580784⟩,
  ⟨4345169,4580638⟩,
  ⟨4345015,4580491⟩,
  ⟨4344861,4580344⟩,
  ⟨4344707,4580198⟩,
  ⟨4344554,4580051⟩,
  ⟨4344400,4579904⟩,
  ⟨4344246,4579758⟩,
  ⟨4344092,4579611⟩,
  ⟨4343939,4579465⟩,
  ⟨4343785,4579319⟩,
  ⟨4343632,4579172⟩,
  ⟨4343478,4579026⟩,
  ⟨4343325,4578880⟩,
  ⟨4343171,4578734⟩,
  ⟨4343018,4578588⟩,
  ⟨4342865,4578442⟩,
  ⟨4342712,4578296⟩,
  ⟨4342558,4578150⟩,
  ⟨4342405,4578004⟩,
  ⟨4342252,4577858⟩,
  ⟨4342099,4577712⟩,
  ⟨4341946,4577566⟩,
  ⟨4341793,4577420⟩,
  ⟨4341640,4577275⟩,
  ⟨4341488,4577129⟩,
  ⟨4341335,4576983⟩,
  ⟨4341182,4576838⟩,
  ⟨4341029,4576692⟩,
  ⟨4340877,4576547⟩,
  ⟨4340724,4576401⟩
]

theorem screenB577900Block02848_02880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02848 screenB577900Boundary02880 screenB577900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2848 screenB577900Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02880_02912 : List CellEndpoint := [
  ⟨4340572,4576256⟩,
  ⟨4340419,4576111⟩,
  ⟨4340267,4575965⟩,
  ⟨4340114,4575820⟩,
  ⟨4339962,4575675⟩,
  ⟨4339809,4575530⟩,
  ⟨4339657,4575385⟩,
  ⟨4339505,4575240⟩,
  ⟨4339353,4575095⟩,
  ⟨4339201,4574950⟩,
  ⟨4339049,4574805⟩,
  ⟨4338897,4574660⟩,
  ⟨4338745,4574515⟩,
  ⟨4338593,4574370⟩,
  ⟨4338441,4574226⟩,
  ⟨4338289,4574081⟩,
  ⟨4338137,4573936⟩,
  ⟨4337985,4573792⟩,
  ⟨4337834,4573647⟩,
  ⟨4337682,4573503⟩,
  ⟨4337530,4573358⟩,
  ⟨4337379,4573214⟩,
  ⟨4337227,4573069⟩,
  ⟨4337076,4572925⟩,
  ⟨4336925,4572781⟩,
  ⟨4336773,4572637⟩,
  ⟨4336622,4572492⟩,
  ⟨4336471,4572348⟩,
  ⟨4336319,4572204⟩,
  ⟨4336168,4572060⟩,
  ⟨4336017,4571916⟩,
  ⟨4335866,4571772⟩
]

theorem screenB577900Block02880_02912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02880 screenB577900Boundary02912 screenB577900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2880 screenB577900Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02912_02944 : List CellEndpoint := [
  ⟨4335715,4571628⟩,
  ⟨4335564,4571484⟩,
  ⟨4335413,4571341⟩,
  ⟨4335262,4571197⟩,
  ⟨4335111,4571053⟩,
  ⟨4334961,4570909⟩,
  ⟨4334810,4570766⟩,
  ⟨4334659,4570622⟩,
  ⟨4334508,4570479⟩,
  ⟨4334358,4570335⟩,
  ⟨4334207,4570192⟩,
  ⟨4334057,4570048⟩,
  ⟨4333906,4569905⟩,
  ⟨4333756,4569762⟩,
  ⟨4333605,4569618⟩,
  ⟨4333455,4569475⟩,
  ⟨4333305,4569332⟩,
  ⟨4333155,4569189⟩,
  ⟨4333004,4569046⟩,
  ⟨4332854,4568902⟩,
  ⟨4332704,4568759⟩,
  ⟨4332554,4568617⟩,
  ⟨4332404,4568474⟩,
  ⟨4332254,4568331⟩,
  ⟨4332104,4568188⟩,
  ⟨4331954,4568045⟩,
  ⟨4331805,4567902⟩,
  ⟨4331655,4567760⟩,
  ⟨4331505,4567617⟩,
  ⟨4331355,4567474⟩,
  ⟨4331206,4567332⟩,
  ⟨4331056,4567189⟩
]

theorem screenB577900Block02912_02944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02912 screenB577900Boundary02944 screenB577900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2912 screenB577900Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02944_02976 : List CellEndpoint := [
  ⟨4330907,4567047⟩,
  ⟨4330757,4566904⟩,
  ⟨4330608,4566762⟩,
  ⟨4330458,4566620⟩,
  ⟨4330309,4566477⟩,
  ⟨4330160,4566335⟩,
  ⟨4330010,4566193⟩,
  ⟨4329861,4566051⟩,
  ⟨4329712,4565909⟩,
  ⟨4329563,4565766⟩,
  ⟨4329414,4565624⟩,
  ⟨4329265,4565482⟩,
  ⟨4329116,4565340⟩,
  ⟨4328967,4565199⟩,
  ⟨4328818,4565057⟩,
  ⟨4328669,4564915⟩,
  ⟨4328520,4564773⟩,
  ⟨4328371,4564631⟩,
  ⟨4328223,4564490⟩,
  ⟨4328074,4564348⟩,
  ⟨4327925,4564206⟩,
  ⟨4327777,4564065⟩,
  ⟨4327628,4563923⟩,
  ⟨4327480,4563782⟩,
  ⟨4327331,4563641⟩,
  ⟨4327183,4563499⟩,
  ⟨4327035,4563358⟩,
  ⟨4326886,4563217⟩,
  ⟨4326738,4563075⟩,
  ⟨4326590,4562934⟩,
  ⟨4326442,4562793⟩,
  ⟨4326293,4562652⟩
]

theorem screenB577900Block02944_02976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02944 screenB577900Boundary02976 screenB577900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2944 screenB577900Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02976_03008 : List CellEndpoint := [
  ⟨4326145,4562511⟩,
  ⟨4325997,4562370⟩,
  ⟨4325849,4562229⟩,
  ⟨4325701,4562088⟩,
  ⟨4325554,4561947⟩,
  ⟨4325406,4561806⟩,
  ⟨4325258,4561665⟩,
  ⟨4325110,4561524⟩,
  ⟨4324962,4561384⟩,
  ⟨4324815,4561243⟩,
  ⟨4324667,4561102⟩,
  ⟨4324519,4560962⟩,
  ⟨4324372,4560821⟩,
  ⟨4324224,4560681⟩,
  ⟨4324077,4560540⟩,
  ⟨4323930,4560400⟩,
  ⟨4323782,4560259⟩,
  ⟨4323635,4560119⟩,
  ⟨4323488,4559979⟩,
  ⟨4323340,4559838⟩,
  ⟨4323193,4559698⟩,
  ⟨4323046,4559558⟩,
  ⟨4322899,4559418⟩,
  ⟨4322752,4559278⟩,
  ⟨4322605,4559138⟩,
  ⟨4322458,4558998⟩,
  ⟨4322311,4558858⟩,
  ⟨4322164,4558718⟩,
  ⟨4322017,4558578⟩,
  ⟨4321870,4558438⟩,
  ⟨4321724,4558298⟩,
  ⟨4321577,4558159⟩
]

theorem screenB577900Block02976_03008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02976 screenB577900Boundary03008 screenB577900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2976 screenB577900Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03008_03040 : List CellEndpoint := [
  ⟨4321430,4558019⟩,
  ⟨4321284,4557879⟩,
  ⟨4321137,4557740⟩,
  ⟨4320991,4557600⟩,
  ⟨4320844,4557461⟩,
  ⟨4320698,4557321⟩,
  ⟨4320551,4557182⟩,
  ⟨4320405,4557042⟩,
  ⟨4320259,4556903⟩,
  ⟨4320112,4556764⟩,
  ⟨4319966,4556624⟩,
  ⟨4319820,4556485⟩,
  ⟨4319674,4556346⟩,
  ⟨4319528,4556207⟩,
  ⟨4319382,4556068⟩,
  ⟨4319236,4555929⟩,
  ⟨4319090,4555790⟩,
  ⟨4318944,4555651⟩,
  ⟨4318798,4555512⟩,
  ⟨4318652,4555373⟩,
  ⟨4318507,4555234⟩,
  ⟨4318361,4555095⟩,
  ⟨4318215,4554956⟩,
  ⟨4318069,4554818⟩,
  ⟨4317924,4554679⟩,
  ⟨4317778,4554540⟩,
  ⟨4317633,4554402⟩,
  ⟨4317487,4554263⟩,
  ⟨4317342,4554125⟩,
  ⟨4317196,4553986⟩,
  ⟨4317051,4553848⟩,
  ⟨4316906,4553709⟩
]

theorem screenB577900Block03008_03040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03008 screenB577900Boundary03040 screenB577900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3008 screenB577900Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03040_03072 : List CellEndpoint := [
  ⟨4316761,4553571⟩,
  ⟨4316615,4553433⟩,
  ⟨4316470,4553294⟩,
  ⟨4316325,4553156⟩,
  ⟨4316180,4553018⟩,
  ⟨4316035,4552880⟩,
  ⟨4315890,4552742⟩,
  ⟨4315745,4552604⟩,
  ⟨4315600,4552466⟩,
  ⟨4315455,4552328⟩,
  ⟨4315310,4552190⟩,
  ⟨4315166,4552052⟩,
  ⟨4315021,4551914⟩,
  ⟨4314876,4551776⟩,
  ⟨4314732,4551638⟩,
  ⟨4314587,4551501⟩,
  ⟨4314442,4551363⟩,
  ⟨4314298,4551225⟩,
  ⟨4314153,4551088⟩,
  ⟨4314009,4550950⟩,
  ⟨4313865,4550812⟩,
  ⟨4313720,4550675⟩,
  ⟨4313576,4550538⟩,
  ⟨4313432,4550400⟩,
  ⟨4313287,4550263⟩,
  ⟨4313143,4550125⟩,
  ⟨4312999,4549988⟩,
  ⟨4312855,4549851⟩,
  ⟨4312711,4549714⟩,
  ⟨4312567,4549577⟩,
  ⟨4312423,4549439⟩,
  ⟨4312279,4549302⟩
]

theorem screenB577900Block03040_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03040 screenB577900Boundary03072 screenB577900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3040 screenB577900Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02048_02112 : List CellEndpoint := screenB577900Rows02048_02080++screenB577900Rows02080_02112
theorem screenB577900Block02048_02112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary02112 screenB577900Rows02048_02112 :=
  screenB577900Block02048_02080.append screenB577900Block02080_02112

def screenB577900Rows02112_02176 : List CellEndpoint := screenB577900Rows02112_02144++screenB577900Rows02144_02176
theorem screenB577900Block02112_02176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02112 screenB577900Boundary02176 screenB577900Rows02112_02176 :=
  screenB577900Block02112_02144.append screenB577900Block02144_02176

def screenB577900Rows02048_02176 : List CellEndpoint := screenB577900Rows02048_02112++screenB577900Rows02112_02176
theorem screenB577900Block02048_02176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary02176 screenB577900Rows02048_02176 :=
  screenB577900Block02048_02112.append screenB577900Block02112_02176

def screenB577900Rows02176_02240 : List CellEndpoint := screenB577900Rows02176_02208++screenB577900Rows02208_02240
theorem screenB577900Block02176_02240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02176 screenB577900Boundary02240 screenB577900Rows02176_02240 :=
  screenB577900Block02176_02208.append screenB577900Block02208_02240

def screenB577900Rows02240_02304 : List CellEndpoint := screenB577900Rows02240_02272++screenB577900Rows02272_02304
theorem screenB577900Block02240_02304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02240 screenB577900Boundary02304 screenB577900Rows02240_02304 :=
  screenB577900Block02240_02272.append screenB577900Block02272_02304

def screenB577900Rows02176_02304 : List CellEndpoint := screenB577900Rows02176_02240++screenB577900Rows02240_02304
theorem screenB577900Block02176_02304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02176 screenB577900Boundary02304 screenB577900Rows02176_02304 :=
  screenB577900Block02176_02240.append screenB577900Block02240_02304

def screenB577900Rows02048_02304 : List CellEndpoint := screenB577900Rows02048_02176++screenB577900Rows02176_02304
theorem screenB577900Block02048_02304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary02304 screenB577900Rows02048_02304 :=
  screenB577900Block02048_02176.append screenB577900Block02176_02304

def screenB577900Rows02304_02368 : List CellEndpoint := screenB577900Rows02304_02336++screenB577900Rows02336_02368
theorem screenB577900Block02304_02368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02304 screenB577900Boundary02368 screenB577900Rows02304_02368 :=
  screenB577900Block02304_02336.append screenB577900Block02336_02368

def screenB577900Rows02368_02432 : List CellEndpoint := screenB577900Rows02368_02400++screenB577900Rows02400_02432
theorem screenB577900Block02368_02432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02368 screenB577900Boundary02432 screenB577900Rows02368_02432 :=
  screenB577900Block02368_02400.append screenB577900Block02400_02432

def screenB577900Rows02304_02432 : List CellEndpoint := screenB577900Rows02304_02368++screenB577900Rows02368_02432
theorem screenB577900Block02304_02432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02304 screenB577900Boundary02432 screenB577900Rows02304_02432 :=
  screenB577900Block02304_02368.append screenB577900Block02368_02432

def screenB577900Rows02432_02496 : List CellEndpoint := screenB577900Rows02432_02464++screenB577900Rows02464_02496
theorem screenB577900Block02432_02496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02432 screenB577900Boundary02496 screenB577900Rows02432_02496 :=
  screenB577900Block02432_02464.append screenB577900Block02464_02496

def screenB577900Rows02496_02560 : List CellEndpoint := screenB577900Rows02496_02528++screenB577900Rows02528_02560
theorem screenB577900Block02496_02560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02496 screenB577900Boundary02560 screenB577900Rows02496_02560 :=
  screenB577900Block02496_02528.append screenB577900Block02528_02560

def screenB577900Rows02432_02560 : List CellEndpoint := screenB577900Rows02432_02496++screenB577900Rows02496_02560
theorem screenB577900Block02432_02560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02432 screenB577900Boundary02560 screenB577900Rows02432_02560 :=
  screenB577900Block02432_02496.append screenB577900Block02496_02560

def screenB577900Rows02304_02560 : List CellEndpoint := screenB577900Rows02304_02432++screenB577900Rows02432_02560
theorem screenB577900Block02304_02560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02304 screenB577900Boundary02560 screenB577900Rows02304_02560 :=
  screenB577900Block02304_02432.append screenB577900Block02432_02560

def screenB577900Rows02048_02560 : List CellEndpoint := screenB577900Rows02048_02304++screenB577900Rows02304_02560
theorem screenB577900Block02048_02560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary02560 screenB577900Rows02048_02560 :=
  screenB577900Block02048_02304.append screenB577900Block02304_02560

def screenB577900Rows02560_02624 : List CellEndpoint := screenB577900Rows02560_02592++screenB577900Rows02592_02624
theorem screenB577900Block02560_02624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02560 screenB577900Boundary02624 screenB577900Rows02560_02624 :=
  screenB577900Block02560_02592.append screenB577900Block02592_02624

def screenB577900Rows02624_02688 : List CellEndpoint := screenB577900Rows02624_02656++screenB577900Rows02656_02688
theorem screenB577900Block02624_02688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02624 screenB577900Boundary02688 screenB577900Rows02624_02688 :=
  screenB577900Block02624_02656.append screenB577900Block02656_02688

def screenB577900Rows02560_02688 : List CellEndpoint := screenB577900Rows02560_02624++screenB577900Rows02624_02688
theorem screenB577900Block02560_02688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02560 screenB577900Boundary02688 screenB577900Rows02560_02688 :=
  screenB577900Block02560_02624.append screenB577900Block02624_02688

def screenB577900Rows02688_02752 : List CellEndpoint := screenB577900Rows02688_02720++screenB577900Rows02720_02752
theorem screenB577900Block02688_02752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02688 screenB577900Boundary02752 screenB577900Rows02688_02752 :=
  screenB577900Block02688_02720.append screenB577900Block02720_02752

def screenB577900Rows02752_02816 : List CellEndpoint := screenB577900Rows02752_02784++screenB577900Rows02784_02816
theorem screenB577900Block02752_02816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02752 screenB577900Boundary02816 screenB577900Rows02752_02816 :=
  screenB577900Block02752_02784.append screenB577900Block02784_02816

def screenB577900Rows02688_02816 : List CellEndpoint := screenB577900Rows02688_02752++screenB577900Rows02752_02816
theorem screenB577900Block02688_02816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02688 screenB577900Boundary02816 screenB577900Rows02688_02816 :=
  screenB577900Block02688_02752.append screenB577900Block02752_02816

def screenB577900Rows02560_02816 : List CellEndpoint := screenB577900Rows02560_02688++screenB577900Rows02688_02816
theorem screenB577900Block02560_02816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02560 screenB577900Boundary02816 screenB577900Rows02560_02816 :=
  screenB577900Block02560_02688.append screenB577900Block02688_02816

def screenB577900Rows02816_02880 : List CellEndpoint := screenB577900Rows02816_02848++screenB577900Rows02848_02880
theorem screenB577900Block02816_02880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02816 screenB577900Boundary02880 screenB577900Rows02816_02880 :=
  screenB577900Block02816_02848.append screenB577900Block02848_02880

def screenB577900Rows02880_02944 : List CellEndpoint := screenB577900Rows02880_02912++screenB577900Rows02912_02944
theorem screenB577900Block02880_02944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02880 screenB577900Boundary02944 screenB577900Rows02880_02944 :=
  screenB577900Block02880_02912.append screenB577900Block02912_02944

def screenB577900Rows02816_02944 : List CellEndpoint := screenB577900Rows02816_02880++screenB577900Rows02880_02944
theorem screenB577900Block02816_02944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02816 screenB577900Boundary02944 screenB577900Rows02816_02944 :=
  screenB577900Block02816_02880.append screenB577900Block02880_02944

def screenB577900Rows02944_03008 : List CellEndpoint := screenB577900Rows02944_02976++screenB577900Rows02976_03008
theorem screenB577900Block02944_03008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02944 screenB577900Boundary03008 screenB577900Rows02944_03008 :=
  screenB577900Block02944_02976.append screenB577900Block02976_03008

def screenB577900Rows03008_03072 : List CellEndpoint := screenB577900Rows03008_03040++screenB577900Rows03040_03072
theorem screenB577900Block03008_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03008 screenB577900Boundary03072 screenB577900Rows03008_03072 :=
  screenB577900Block03008_03040.append screenB577900Block03040_03072

def screenB577900Rows02944_03072 : List CellEndpoint := screenB577900Rows02944_03008++screenB577900Rows03008_03072
theorem screenB577900Block02944_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02944 screenB577900Boundary03072 screenB577900Rows02944_03072 :=
  screenB577900Block02944_03008.append screenB577900Block03008_03072

def screenB577900Rows02816_03072 : List CellEndpoint := screenB577900Rows02816_02944++screenB577900Rows02944_03072
theorem screenB577900Block02816_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02816 screenB577900Boundary03072 screenB577900Rows02816_03072 :=
  screenB577900Block02816_02944.append screenB577900Block02944_03072

def screenB577900Rows02560_03072 : List CellEndpoint := screenB577900Rows02560_02816++screenB577900Rows02816_03072
theorem screenB577900Block02560_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02560 screenB577900Boundary03072 screenB577900Rows02560_03072 :=
  screenB577900Block02560_02816.append screenB577900Block02816_03072

def screenB577900Rows02048_03072 : List CellEndpoint := screenB577900Rows02048_02560++screenB577900Rows02560_03072
theorem screenB577900Block02048_03072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary03072 screenB577900Rows02048_03072 :=
  screenB577900Block02048_02560.append screenB577900Block02560_03072

end V8.RealModel.ScreenGrid
