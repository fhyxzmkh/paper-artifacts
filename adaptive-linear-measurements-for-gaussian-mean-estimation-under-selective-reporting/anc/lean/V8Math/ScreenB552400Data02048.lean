import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows02048_02080 : List CellEndpoint := [
  ⟨4478347,4707726⟩,
  ⟨4478138,4707527⟩,
  ⟨4477930,4707328⟩,
  ⟨4477722,4707129⟩,
  ⟨4477514,4706930⟩,
  ⟨4477306,4706732⟩,
  ⟨4477098,4706533⟩,
  ⟨4476890,4706335⟩,
  ⟨4476682,4706136⟩,
  ⟨4476475,4705938⟩,
  ⟨4476267,4705739⟩,
  ⟨4476060,4705541⟩,
  ⟨4475852,4705343⟩,
  ⟨4475645,4705145⟩,
  ⟨4475438,4704947⟩,
  ⟨4475231,4704749⟩,
  ⟨4475024,4704552⟩,
  ⟨4474817,4704354⟩,
  ⟨4474610,4704156⟩,
  ⟨4474404,4703959⟩,
  ⟨4474197,4703762⟩,
  ⟨4473990,4703564⟩,
  ⟨4473784,4703367⟩,
  ⟨4473578,4703170⟩,
  ⟨4473371,4702973⟩,
  ⟨4473165,4702776⟩,
  ⟨4472959,4702579⟩,
  ⟨4472753,4702382⟩,
  ⟨4472547,4702186⟩,
  ⟨4472341,4701989⟩,
  ⟨4472136,4701792⟩,
  ⟨4471930,4701596⟩
]

theorem screenB552400Block02048_02080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary02080 screenB552400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2048 screenB552400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02080_02112 : List CellEndpoint := [
  ⟨4471725,4701400⟩,
  ⟨4471519,4701203⟩,
  ⟨4471314,4701007⟩,
  ⟨4471109,4700811⟩,
  ⟨4470903,4700615⟩,
  ⟨4470698,4700419⟩,
  ⟨4470493,4700223⟩,
  ⟨4470288,4700028⟩,
  ⟨4470084,4699832⟩,
  ⟨4469879,4699636⟩,
  ⟨4469674,4699441⟩,
  ⟨4469470,4699245⟩,
  ⟨4469265,4699050⟩,
  ⟨4469061,4698855⟩,
  ⟨4468857,4698660⟩,
  ⟨4468652,4698465⟩,
  ⟨4468448,4698270⟩,
  ⟨4468244,4698075⟩,
  ⟨4468040,4697880⟩,
  ⟨4467837,4697685⟩,
  ⟨4467633,4697491⟩,
  ⟨4467429,4697296⟩,
  ⟨4467226,4697102⟩,
  ⟨4467022,4696907⟩,
  ⟨4466819,4696713⟩,
  ⟨4466615,4696519⟩,
  ⟨4466412,4696325⟩,
  ⟨4466209,4696131⟩,
  ⟨4466006,4695937⟩,
  ⟨4465803,4695743⟩,
  ⟨4465600,4695549⟩,
  ⟨4465397,4695355⟩
]

theorem screenB552400Block02080_02112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02080 screenB552400Boundary02112 screenB552400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2080 screenB552400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02112_02144 : List CellEndpoint := [
  ⟨4465195,4695162⟩,
  ⟨4464992,4694968⟩,
  ⟨4464790,4694775⟩,
  ⟨4464587,4694582⟩,
  ⟨4464385,4694388⟩,
  ⟨4464183,4694195⟩,
  ⟨4463981,4694002⟩,
  ⟨4463778,4693809⟩,
  ⟨4463576,4693616⟩,
  ⟨4463375,4693423⟩,
  ⟨4463173,4693230⟩,
  ⟨4462971,4693038⟩,
  ⟨4462769,4692845⟩,
  ⟨4462568,4692653⟩,
  ⟨4462366,4692460⟩,
  ⟨4462165,4692268⟩,
  ⟨4461964,4692075⟩,
  ⟨4461762,4691883⟩,
  ⟨4461561,4691691⟩,
  ⟨4461360,4691499⟩,
  ⟨4461159,4691307⟩,
  ⟨4460958,4691115⟩,
  ⟨4460758,4690924⟩,
  ⟨4460557,4690732⟩,
  ⟨4460356,4690540⟩,
  ⟨4460156,4690349⟩,
  ⟨4459955,4690157⟩,
  ⟨4459755,4689966⟩,
  ⟨4459555,4689775⟩,
  ⟨4459355,4689583⟩,
  ⟨4459154,4689392⟩,
  ⟨4458954,4689201⟩
]

theorem screenB552400Block02112_02144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02112 screenB552400Boundary02144 screenB552400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2112 screenB552400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02144_02176 : List CellEndpoint := [
  ⟨4458755,4689010⟩,
  ⟨4458555,4688820⟩,
  ⟨4458355,4688629⟩,
  ⟨4458155,4688438⟩,
  ⟨4457956,4688247⟩,
  ⟨4457756,4688057⟩,
  ⟨4457557,4687866⟩,
  ⟨4457357,4687676⟩,
  ⟨4457158,4687486⟩,
  ⟨4456959,4687295⟩,
  ⟨4456760,4687105⟩,
  ⟨4456561,4686915⟩,
  ⟨4456362,4686725⟩,
  ⟨4456163,4686535⟩,
  ⟨4455964,4686346⟩,
  ⟨4455766,4686156⟩,
  ⟨4455567,4685966⟩,
  ⟨4455369,4685777⟩,
  ⟨4455170,4685587⟩,
  ⟨4454972,4685398⟩,
  ⟨4454774,4685208⟩,
  ⟨4454576,4685019⟩,
  ⟨4454378,4684830⟩,
  ⟨4454180,4684641⟩,
  ⟨4453982,4684452⟩,
  ⟨4453784,4684263⟩,
  ⟨4453586,4684074⟩,
  ⟨4453388,4683885⟩,
  ⟨4453191,4683697⟩,
  ⟨4452993,4683508⟩,
  ⟨4452796,4683320⟩,
  ⟨4452599,4683131⟩
]

theorem screenB552400Block02144_02176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02144 screenB552400Boundary02176 screenB552400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2144 screenB552400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02176_02208 : List CellEndpoint := [
  ⟨4452401,4682943⟩,
  ⟨4452204,4682754⟩,
  ⟨4452007,4682566⟩,
  ⟨4451810,4682378⟩,
  ⟨4451613,4682190⟩,
  ⟨4451416,4682002⟩,
  ⟨4451220,4681814⟩,
  ⟨4451023,4681626⟩,
  ⟨4450826,4681439⟩,
  ⟨4450630,4681251⟩,
  ⟨4450433,4681063⟩,
  ⟨4450237,4680876⟩,
  ⟨4450041,4680688⟩,
  ⟨4449845,4680501⟩,
  ⟨4449649,4680314⟩,
  ⟨4449453,4680127⟩,
  ⟨4449257,4679940⟩,
  ⟨4449061,4679753⟩,
  ⟨4448865,4679566⟩,
  ⟨4448669,4679379⟩,
  ⟨4448474,4679192⟩,
  ⟨4448278,4679005⟩,
  ⟨4448083,4678819⟩,
  ⟨4447887,4678632⟩,
  ⟨4447692,4678446⟩,
  ⟨4447497,4678259⟩,
  ⟨4447302,4678073⟩,
  ⟨4447107,4677887⟩,
  ⟨4446912,4677700⟩,
  ⟨4446717,4677514⟩,
  ⟨4446522,4677328⟩,
  ⟨4446327,4677142⟩
]

theorem screenB552400Block02176_02208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02176 screenB552400Boundary02208 screenB552400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2176 screenB552400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02208_02240 : List CellEndpoint := [
  ⟨4446133,4676957⟩,
  ⟨4445938,4676771⟩,
  ⟨4445744,4676585⟩,
  ⟨4445549,4676399⟩,
  ⟨4445355,4676214⟩,
  ⟨4445161,4676028⟩,
  ⟨4444966,4675843⟩,
  ⟨4444772,4675658⟩,
  ⟨4444578,4675472⟩,
  ⟨4444385,4675287⟩,
  ⟨4444191,4675102⟩,
  ⟨4443997,4674917⟩,
  ⟨4443803,4674732⟩,
  ⟨4443610,4674547⟩,
  ⟨4443416,4674363⟩,
  ⟨4443223,4674178⟩,
  ⟨4443029,4673993⟩,
  ⟨4442836,4673809⟩,
  ⟨4442643,4673624⟩,
  ⟨4442450,4673440⟩,
  ⟨4442257,4673256⟩,
  ⟨4442064,4673071⟩,
  ⟨4441871,4672887⟩,
  ⟨4441678,4672703⟩,
  ⟨4441485,4672519⟩,
  ⟨4441293,4672335⟩,
  ⟨4441100,4672151⟩,
  ⟨4440908,4671967⟩,
  ⟨4440715,4671784⟩,
  ⟨4440523,4671600⟩,
  ⟨4440330,4671416⟩,
  ⟨4440138,4671233⟩
]

theorem screenB552400Block02208_02240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02208 screenB552400Boundary02240 screenB552400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2208 screenB552400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02240_02272 : List CellEndpoint := [
  ⟨4439946,4671050⟩,
  ⟨4439754,4670866⟩,
  ⟨4439562,4670683⟩,
  ⟨4439370,4670500⟩,
  ⟨4439179,4670317⟩,
  ⟨4438987,4670134⟩,
  ⟨4438795,4669951⟩,
  ⟨4438604,4669768⟩,
  ⟨4438412,4669585⟩,
  ⟨4438221,4669402⟩,
  ⟨4438029,4669220⟩,
  ⟨4437838,4669037⟩,
  ⟨4437647,4668854⟩,
  ⟨4437456,4668672⟩,
  ⟨4437265,4668490⟩,
  ⟨4437074,4668307⟩,
  ⟨4436883,4668125⟩,
  ⟨4436692,4667943⟩,
  ⟨4436502,4667761⟩,
  ⟨4436311,4667579⟩,
  ⟨4436120,4667397⟩,
  ⟨4435930,4667215⟩,
  ⟨4435740,4667033⟩,
  ⟨4435549,4666852⟩,
  ⟨4435359,4666670⟩,
  ⟨4435169,4666488⟩,
  ⟨4434979,4666307⟩,
  ⟨4434789,4666126⟩,
  ⟨4434599,4665944⟩,
  ⟨4434409,4665763⟩,
  ⟨4434219,4665582⟩,
  ⟨4434029,4665401⟩
]

theorem screenB552400Block02240_02272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02240 screenB552400Boundary02272 screenB552400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2240 screenB552400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02272_02304 : List CellEndpoint := [
  ⟨4433840,4665220⟩,
  ⟨4433650,4665039⟩,
  ⟨4433461,4664858⟩,
  ⟨4433271,4664677⟩,
  ⟨4433082,4664496⟩,
  ⟨4432893,4664315⟩,
  ⟨4432703,4664135⟩,
  ⟨4432514,4663954⟩,
  ⟨4432325,4663774⟩,
  ⟨4432136,4663594⟩,
  ⟨4431947,4663413⟩,
  ⟨4431759,4663233⟩,
  ⟨4431570,4663053⟩,
  ⟨4431381,4662873⟩,
  ⟨4431193,4662693⟩,
  ⟨4431004,4662513⟩,
  ⟨4430816,4662333⟩,
  ⟨4430627,4662153⟩,
  ⟨4430439,4661973⟩,
  ⟨4430251,4661794⟩,
  ⟨4430063,4661614⟩,
  ⟨4429875,4661435⟩,
  ⟨4429687,4661255⟩,
  ⟨4429499,4661076⟩,
  ⟨4429311,4660896⟩,
  ⟨4429123,4660717⟩,
  ⟨4428936,4660538⟩,
  ⟨4428748,4660359⟩,
  ⟨4428560,4660180⟩,
  ⟨4428373,4660001⟩,
  ⟨4428186,4659822⟩,
  ⟨4427998,4659643⟩
]

theorem screenB552400Block02272_02304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02272 screenB552400Boundary02304 screenB552400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2272 screenB552400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02304_02336 : List CellEndpoint := [
  ⟨4427811,4659465⟩,
  ⟨4427624,4659286⟩,
  ⟨4427437,4659107⟩,
  ⟨4427250,4658929⟩,
  ⟨4427063,4658750⟩,
  ⟨4426876,4658572⟩,
  ⟨4426689,4658394⟩,
  ⟨4426502,4658215⟩,
  ⟨4426316,4658037⟩,
  ⟨4426129,4657859⟩,
  ⟨4425943,4657681⟩,
  ⟨4425756,4657503⟩,
  ⟨4425570,4657325⟩,
  ⟨4425384,4657148⟩,
  ⟨4425197,4656970⟩,
  ⟨4425011,4656792⟩,
  ⟨4424825,4656615⟩,
  ⟨4424639,4656437⟩,
  ⟨4424453,4656260⟩,
  ⟨4424267,4656082⟩,
  ⟨4424082,4655905⟩,
  ⟨4423896,4655728⟩,
  ⟨4423710,4655550⟩,
  ⟨4423525,4655373⟩,
  ⟨4423339,4655196⟩,
  ⟨4423154,4655019⟩,
  ⟨4422969,4654842⟩,
  ⟨4422783,4654666⟩,
  ⟨4422598,4654489⟩,
  ⟨4422413,4654312⟩,
  ⟨4422228,4654136⟩,
  ⟨4422043,4653959⟩
]

theorem screenB552400Block02304_02336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02304 screenB552400Boundary02336 screenB552400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2304 screenB552400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02336_02368 : List CellEndpoint := [
  ⟨4421858,4653783⟩,
  ⟨4421673,4653606⟩,
  ⟨4421488,4653430⟩,
  ⟨4421304,4653253⟩,
  ⟨4421119,4653077⟩,
  ⟨4420935,4652901⟩,
  ⟨4420750,4652725⟩,
  ⟨4420566,4652549⟩,
  ⟨4420381,4652373⟩,
  ⟨4420197,4652197⟩,
  ⟨4420013,4652022⟩,
  ⟨4419829,4651846⟩,
  ⟨4419645,4651670⟩,
  ⟨4419461,4651495⟩,
  ⟨4419277,4651319⟩,
  ⟨4419093,4651144⟩,
  ⟨4418909,4650968⟩,
  ⟨4418726,4650793⟩,
  ⟨4418542,4650618⟩,
  ⟨4418359,4650442⟩,
  ⟨4418175,4650267⟩,
  ⟨4417992,4650092⟩,
  ⟨4417808,4649917⟩,
  ⟨4417625,4649742⟩,
  ⟨4417442,4649568⟩,
  ⟨4417259,4649393⟩,
  ⟨4417076,4649218⟩,
  ⟨4416893,4649044⟩,
  ⟨4416710,4648869⟩,
  ⟨4416527,4648695⟩,
  ⟨4416344,4648520⟩,
  ⟨4416161,4648346⟩
]

theorem screenB552400Block02336_02368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02336 screenB552400Boundary02368 screenB552400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2336 screenB552400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02368_02400 : List CellEndpoint := [
  ⟨4415979,4648171⟩,
  ⟨4415796,4647997⟩,
  ⟨4415614,4647823⟩,
  ⟨4415431,4647649⟩,
  ⟨4415249,4647475⟩,
  ⟨4415067,4647301⟩,
  ⟨4414885,4647127⟩,
  ⟨4414702,4646953⟩,
  ⟨4414520,4646780⟩,
  ⟨4414338,4646606⟩,
  ⟨4414156,4646432⟩,
  ⟨4413975,4646259⟩,
  ⟨4413793,4646085⟩,
  ⟨4413611,4645912⟩,
  ⟨4413429,4645738⟩,
  ⟨4413248,4645565⟩,
  ⟨4413066,4645392⟩,
  ⟨4412885,4645219⟩,
  ⟨4412703,4645046⟩,
  ⟨4412522,4644873⟩,
  ⟨4412341,4644700⟩,
  ⟨4412160,4644527⟩,
  ⟨4411979,4644354⟩,
  ⟨4411798,4644181⟩,
  ⟨4411617,4644009⟩,
  ⟨4411436,4643836⟩,
  ⟨4411255,4643663⟩,
  ⟨4411074,4643491⟩,
  ⟨4410894,4643319⟩,
  ⟨4410713,4643146⟩,
  ⟨4410532,4642974⟩,
  ⟨4410352,4642802⟩
]

theorem screenB552400Block02368_02400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02368 screenB552400Boundary02400 screenB552400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2368 screenB552400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02400_02432 : List CellEndpoint := [
  ⟨4410171,4642630⟩,
  ⟨4409991,4642457⟩,
  ⟨4409811,4642285⟩,
  ⟨4409631,4642114⟩,
  ⟨4409451,4641942⟩,
  ⟨4409270,4641770⟩,
  ⟨4409090,4641598⟩,
  ⟨4408911,4641426⟩,
  ⟨4408731,4641255⟩,
  ⟨4408551,4641083⟩,
  ⟨4408371,4640912⟩,
  ⟨4408191,4640740⟩,
  ⟨4408012,4640569⟩,
  ⟨4407832,4640398⟩,
  ⟨4407653,4640226⟩,
  ⟨4407473,4640055⟩,
  ⟨4407294,4639884⟩,
  ⟨4407115,4639713⟩,
  ⟨4406936,4639542⟩,
  ⟨4406757,4639371⟩,
  ⟨4406578,4639200⟩,
  ⟨4406399,4639029⟩,
  ⟨4406220,4638859⟩,
  ⟨4406041,4638688⟩,
  ⟨4405862,4638518⟩,
  ⟨4405683,4638347⟩,
  ⟨4405505,4638177⟩,
  ⟨4405326,4638006⟩,
  ⟨4405148,4637836⟩,
  ⟨4404969,4637666⟩,
  ⟨4404791,4637495⟩,
  ⟨4404612,4637325⟩
]

theorem screenB552400Block02400_02432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02400 screenB552400Boundary02432 screenB552400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2400 screenB552400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02432_02464 : List CellEndpoint := [
  ⟨4404434,4637155⟩,
  ⟨4404256,4636985⟩,
  ⟨4404078,4636815⟩,
  ⟨4403900,4636645⟩,
  ⟨4403722,4636475⟩,
  ⟨4403544,4636306⟩,
  ⟨4403366,4636136⟩,
  ⟨4403188,4635966⟩,
  ⟨4403011,4635797⟩,
  ⟨4402833,4635627⟩,
  ⟨4402655,4635458⟩,
  ⟨4402478,4635289⟩,
  ⟨4402300,4635119⟩,
  ⟨4402123,4634950⟩,
  ⟨4401946,4634781⟩,
  ⟨4401768,4634612⟩,
  ⟨4401591,4634443⟩,
  ⟨4401414,4634274⟩,
  ⟨4401237,4634105⟩,
  ⟨4401060,4633936⟩,
  ⟨4400883,4633767⟩,
  ⟨4400706,4633598⟩,
  ⟨4400529,4633430⟩,
  ⟨4400353,4633261⟩,
  ⟨4400176,4633092⟩,
  ⟨4399999,4632924⟩,
  ⟨4399823,4632756⟩,
  ⟨4399646,4632587⟩,
  ⟨4399470,4632419⟩,
  ⟨4399294,4632251⟩,
  ⟨4399117,4632083⟩,
  ⟨4398941,4631914⟩
]

theorem screenB552400Block02432_02464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02432 screenB552400Boundary02464 screenB552400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2432 screenB552400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02464_02496 : List CellEndpoint := [
  ⟨4398765,4631746⟩,
  ⟨4398589,4631578⟩,
  ⟨4398413,4631410⟩,
  ⟨4398237,4631243⟩,
  ⟨4398061,4631075⟩,
  ⟨4397885,4630907⟩,
  ⟨4397710,4630739⟩,
  ⟨4397534,4630572⟩,
  ⟨4397358,4630404⟩,
  ⟨4397183,4630237⟩,
  ⟨4397007,4630069⟩,
  ⟨4396832,4629902⟩,
  ⟨4396656,4629735⟩,
  ⟨4396481,4629567⟩,
  ⟨4396306,4629400⟩,
  ⟨4396131,4629233⟩,
  ⟨4395956,4629066⟩,
  ⟨4395780,4628899⟩,
  ⟨4395606,4628732⟩,
  ⟨4395431,4628565⟩,
  ⟨4395256,4628399⟩,
  ⟨4395081,4628232⟩,
  ⟨4394906,4628065⟩,
  ⟨4394732,4627898⟩,
  ⟨4394557,4627732⟩,
  ⟨4394382,4627565⟩,
  ⟨4394208,4627399⟩,
  ⟨4394034,4627233⟩,
  ⟨4393859,4627066⟩,
  ⟨4393685,4626900⟩,
  ⟨4393511,4626734⟩,
  ⟨4393337,4626568⟩
]

theorem screenB552400Block02464_02496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02464 screenB552400Boundary02496 screenB552400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2464 screenB552400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02496_02528 : List CellEndpoint := [
  ⟨4393162,4626402⟩,
  ⟨4392988,4626236⟩,
  ⟨4392814,4626070⟩,
  ⟨4392641,4625904⟩,
  ⟨4392467,4625738⟩,
  ⟨4392293,4625572⟩,
  ⟨4392119,4625407⟩,
  ⟨4391946,4625241⟩,
  ⟨4391772,4625075⟩,
  ⟨4391599,4624910⟩,
  ⟨4391425,4624744⟩,
  ⟨4391252,4624579⟩,
  ⟨4391078,4624414⟩,
  ⟨4390905,4624248⟩,
  ⟨4390732,4624083⟩,
  ⟨4390559,4623918⟩,
  ⟨4390386,4623753⟩,
  ⟨4390213,4623588⟩,
  ⟨4390040,4623423⟩,
  ⟨4389867,4623258⟩,
  ⟨4389694,4623093⟩,
  ⟨4389521,4622928⟩,
  ⟨4389348,4622764⟩,
  ⟨4389176,4622599⟩,
  ⟨4389003,4622434⟩,
  ⟨4388831,4622270⟩,
  ⟨4388658,4622105⟩,
  ⟨4388486,4621941⟩,
  ⟨4388314,4621776⟩,
  ⟨4388141,4621612⟩,
  ⟨4387969,4621448⟩,
  ⟨4387797,4621284⟩
]

theorem screenB552400Block02496_02528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02496 screenB552400Boundary02528 screenB552400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2496 screenB552400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02528_02560 : List CellEndpoint := [
  ⟨4387625,4621119⟩,
  ⟨4387453,4620955⟩,
  ⟨4387281,4620791⟩,
  ⟨4387109,4620627⟩,
  ⟨4386937,4620464⟩,
  ⟨4386765,4620300⟩,
  ⟨4386594,4620136⟩,
  ⟨4386422,4619972⟩,
  ⟨4386250,4619809⟩,
  ⟨4386079,4619645⟩,
  ⟨4385907,4619481⟩,
  ⟨4385736,4619318⟩,
  ⟨4385565,4619154⟩,
  ⟨4385393,4618991⟩,
  ⟨4385222,4618828⟩,
  ⟨4385051,4618665⟩,
  ⟨4384880,4618501⟩,
  ⟨4384709,4618338⟩,
  ⟨4384538,4618175⟩,
  ⟨4384367,4618012⟩,
  ⟨4384196,4617849⟩,
  ⟨4384025,4617686⟩,
  ⟨4383855,4617523⟩,
  ⟨4383684,4617361⟩,
  ⟨4383513,4617198⟩,
  ⟨4383343,4617035⟩,
  ⟨4383172,4616873⟩,
  ⟨4383002,4616710⟩,
  ⟨4382831,4616548⟩,
  ⟨4382661,4616385⟩,
  ⟨4382491,4616223⟩,
  ⟨4382321,4616060⟩
]

theorem screenB552400Block02528_02560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02528 screenB552400Boundary02560 screenB552400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2528 screenB552400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02560_02592 : List CellEndpoint := [
  ⟨4382151,4615898⟩,
  ⟨4381980,4615736⟩,
  ⟨4381810,4615574⟩,
  ⟨4381641,4615412⟩,
  ⟨4381471,4615250⟩,
  ⟨4381301,4615088⟩,
  ⟨4381131,4614926⟩,
  ⟨4380961,4614764⟩,
  ⟨4380792,4614602⟩,
  ⟨4380622,4614441⟩,
  ⟨4380453,4614279⟩,
  ⟨4380283,4614117⟩,
  ⟨4380114,4613956⟩,
  ⟨4379944,4613794⟩,
  ⟨4379775,4613633⟩,
  ⟨4379606,4613471⟩,
  ⟨4379437,4613310⟩,
  ⟨4379268,4613149⟩,
  ⟨4379099,4612988⟩,
  ⟨4378930,4612826⟩,
  ⟨4378761,4612665⟩,
  ⟨4378592,4612504⟩,
  ⟨4378423,4612343⟩,
  ⟨4378254,4612182⟩,
  ⟨4378085,4612021⟩,
  ⟨4377917,4611861⟩,
  ⟨4377748,4611700⟩,
  ⟨4377580,4611539⟩,
  ⟨4377411,4611379⟩,
  ⟨4377243,4611218⟩,
  ⟨4377075,4611057⟩,
  ⟨4376906,4610897⟩
]

theorem screenB552400Block02560_02592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02560 screenB552400Boundary02592 screenB552400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2560 screenB552400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02592_02624 : List CellEndpoint := [
  ⟨4376738,4610737⟩,
  ⟨4376570,4610576⟩,
  ⟨4376402,4610416⟩,
  ⟨4376234,4610256⟩,
  ⟨4376066,4610095⟩,
  ⟨4375898,4609935⟩,
  ⟨4375730,4609775⟩,
  ⟨4375562,4609615⟩,
  ⟨4375394,4609455⟩,
  ⟨4375227,4609295⟩,
  ⟨4375059,4609135⟩,
  ⟨4374892,4608976⟩,
  ⟨4374724,4608816⟩,
  ⟨4374557,4608656⟩,
  ⟨4374389,4608497⟩,
  ⟨4374222,4608337⟩,
  ⟨4374055,4608178⟩,
  ⟨4373887,4608018⟩,
  ⟨4373720,4607859⟩,
  ⟨4373553,4607699⟩,
  ⟨4373386,4607540⟩,
  ⟨4373219,4607381⟩,
  ⟨4373052,4607222⟩,
  ⟨4372885,4607062⟩,
  ⟨4372718,4606903⟩,
  ⟨4372552,4606744⟩,
  ⟨4372385,4606585⟩,
  ⟨4372218,4606427⟩,
  ⟨4372052,4606268⟩,
  ⟨4371885,4606109⟩,
  ⟨4371719,4605950⟩,
  ⟨4371552,4605792⟩
]

theorem screenB552400Block02592_02624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02592 screenB552400Boundary02624 screenB552400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2592 screenB552400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02624_02656 : List CellEndpoint := [
  ⟨4371386,4605633⟩,
  ⟨4371220,4605474⟩,
  ⟨4371053,4605316⟩,
  ⟨4370887,4605157⟩,
  ⟨4370721,4604999⟩,
  ⟨4370555,4604841⟩,
  ⟨4370389,4604682⟩,
  ⟨4370223,4604524⟩,
  ⟨4370057,4604366⟩,
  ⟨4369891,4604208⟩,
  ⟨4369726,4604050⟩,
  ⟨4369560,4603892⟩,
  ⟨4369394,4603734⟩,
  ⟨4369229,4603576⟩,
  ⟨4369063,4603418⟩,
  ⟨4368898,4603260⟩,
  ⟨4368732,4603102⟩,
  ⟨4368567,4602945⟩,
  ⟨4368401,4602787⟩,
  ⟨4368236,4602630⟩,
  ⟨4368071,4602472⟩,
  ⟨4367906,4602315⟩,
  ⟨4367741,4602157⟩,
  ⟨4367576,4602000⟩,
  ⟨4367411,4601842⟩,
  ⟨4367246,4601685⟩,
  ⟨4367081,4601528⟩,
  ⟨4366916,4601371⟩,
  ⟨4366751,4601214⟩,
  ⟨4366587,4601057⟩,
  ⟨4366422,4600900⟩,
  ⟨4366257,4600743⟩
]

theorem screenB552400Block02624_02656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02624 screenB552400Boundary02656 screenB552400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2624 screenB552400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02656_02688 : List CellEndpoint := [
  ⟨4366093,4600586⟩,
  ⟨4365928,4600429⟩,
  ⟨4365764,4600272⟩,
  ⟨4365600,4600116⟩,
  ⟨4365435,4599959⟩,
  ⟨4365271,4599802⟩,
  ⟨4365107,4599646⟩,
  ⟨4364943,4599489⟩,
  ⟨4364779,4599333⟩,
  ⟨4364615,4599177⟩,
  ⟨4364451,4599020⟩,
  ⟨4364287,4598864⟩,
  ⟨4364123,4598708⟩,
  ⟨4363959,4598552⟩,
  ⟨4363795,4598395⟩,
  ⟨4363632,4598239⟩,
  ⟨4363468,4598083⟩,
  ⟨4363304,4597927⟩,
  ⟨4363141,4597772⟩,
  ⟨4362977,4597616⟩,
  ⟨4362814,4597460⟩,
  ⟨4362651,4597304⟩,
  ⟨4362487,4597148⟩,
  ⟨4362324,4596993⟩,
  ⟨4362161,4596837⟩,
  ⟨4361998,4596682⟩,
  ⟨4361835,4596526⟩,
  ⟨4361672,4596371⟩,
  ⟨4361509,4596215⟩,
  ⟨4361346,4596060⟩,
  ⟨4361183,4595905⟩,
  ⟨4361020,4595750⟩
]

theorem screenB552400Block02656_02688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02656 screenB552400Boundary02688 screenB552400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2656 screenB552400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02688_02720 : List CellEndpoint := [
  ⟨4360857,4595595⟩,
  ⟨4360695,4595439⟩,
  ⟨4360532,4595284⟩,
  ⟨4360369,4595129⟩,
  ⟨4360207,4594974⟩,
  ⟨4360044,4594820⟩,
  ⟨4359882,4594665⟩,
  ⟨4359720,4594510⟩,
  ⟨4359557,4594355⟩,
  ⟨4359395,4594200⟩,
  ⟨4359233,4594046⟩,
  ⟨4359071,4593891⟩,
  ⟨4358908,4593737⟩,
  ⟨4358746,4593582⟩,
  ⟨4358584,4593428⟩,
  ⟨4358423,4593274⟩,
  ⟨4358261,4593119⟩,
  ⟨4358099,4592965⟩,
  ⟨4357937,4592811⟩,
  ⟨4357775,4592657⟩,
  ⟨4357614,4592502⟩,
  ⟨4357452,4592348⟩,
  ⟨4357291,4592194⟩,
  ⟨4357129,4592040⟩,
  ⟨4356968,4591887⟩,
  ⟨4356806,4591733⟩,
  ⟨4356645,4591579⟩,
  ⟨4356484,4591425⟩,
  ⟨4356322,4591271⟩,
  ⟨4356161,4591118⟩,
  ⟨4356000,4590964⟩,
  ⟨4355839,4590811⟩
]

theorem screenB552400Block02688_02720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02688 screenB552400Boundary02720 screenB552400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2688 screenB552400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02720_02752 : List CellEndpoint := [
  ⟨4355678,4590657⟩,
  ⟨4355517,4590504⟩,
  ⟨4355356,4590350⟩,
  ⟨4355195,4590197⟩,
  ⟨4355034,4590044⟩,
  ⟨4354874,4589891⟩,
  ⟨4354713,4589737⟩,
  ⟨4354552,4589584⟩,
  ⟨4354392,4589431⟩,
  ⟨4354231,4589278⟩,
  ⟨4354071,4589125⟩,
  ⟨4353910,4588972⟩,
  ⟨4353750,4588819⟩,
  ⟨4353590,4588667⟩,
  ⟨4353429,4588514⟩,
  ⟨4353269,4588361⟩,
  ⟨4353109,4588208⟩,
  ⟨4352949,4588056⟩,
  ⟨4352789,4587903⟩,
  ⟨4352629,4587751⟩,
  ⟨4352469,4587598⟩,
  ⟨4352309,4587446⟩,
  ⟨4352149,4587294⟩,
  ⟨4351989,4587141⟩,
  ⟨4351830,4586989⟩,
  ⟨4351670,4586837⟩,
  ⟨4351510,4586685⟩,
  ⟨4351351,4586533⟩,
  ⟨4351191,4586381⟩,
  ⟨4351032,4586229⟩,
  ⟨4350872,4586077⟩,
  ⟨4350713,4585925⟩
]

theorem screenB552400Block02720_02752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02720 screenB552400Boundary02752 screenB552400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2720 screenB552400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02752_02784 : List CellEndpoint := [
  ⟨4350554,4585773⟩,
  ⟨4350394,4585621⟩,
  ⟨4350235,4585469⟩,
  ⟨4350076,4585318⟩,
  ⟨4349917,4585166⟩,
  ⟨4349758,4585014⟩,
  ⟨4349599,4584863⟩,
  ⟨4349440,4584711⟩,
  ⟨4349281,4584560⟩,
  ⟨4349122,4584408⟩,
  ⟨4348963,4584257⟩,
  ⟨4348805,4584106⟩,
  ⟨4348646,4583955⟩,
  ⟨4348487,4583803⟩,
  ⟨4348329,4583652⟩,
  ⟨4348170,4583501⟩,
  ⟨4348012,4583350⟩,
  ⟨4347853,4583199⟩,
  ⟨4347695,4583048⟩,
  ⟨4347537,4582897⟩,
  ⟨4347378,4582746⟩,
  ⟨4347220,4582596⟩,
  ⟨4347062,4582445⟩,
  ⟨4346904,4582294⟩,
  ⟨4346746,4582144⟩,
  ⟨4346588,4581993⟩,
  ⟨4346430,4581842⟩,
  ⟨4346272,4581692⟩,
  ⟨4346114,4581542⟩,
  ⟨4345956,4581391⟩,
  ⟨4345799,4581241⟩,
  ⟨4345641,4581090⟩
]

theorem screenB552400Block02752_02784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02752 screenB552400Boundary02784 screenB552400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2752 screenB552400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02784_02816 : List CellEndpoint := [
  ⟨4345483,4580940⟩,
  ⟨4345326,4580790⟩,
  ⟨4345168,4580640⟩,
  ⟨4345011,4580490⟩,
  ⟨4344853,4580340⟩,
  ⟨4344696,4580190⟩,
  ⟨4344538,4580040⟩,
  ⟨4344381,4579890⟩,
  ⟨4344224,4579740⟩,
  ⟨4344067,4579590⟩,
  ⟨4343910,4579440⟩,
  ⟨4343752,4579291⟩,
  ⟨4343595,4579141⟩,
  ⟨4343438,4578991⟩,
  ⟨4343281,4578842⟩,
  ⟨4343125,4578692⟩,
  ⟨4342968,4578543⟩,
  ⟨4342811,4578394⟩,
  ⟨4342654,4578244⟩,
  ⟨4342498,4578095⟩,
  ⟨4342341,4577946⟩,
  ⟨4342184,4577796⟩,
  ⟨4342028,4577647⟩,
  ⟨4341871,4577498⟩,
  ⟨4341715,4577349⟩,
  ⟨4341559,4577200⟩,
  ⟨4341402,4577051⟩,
  ⟨4341246,4576902⟩,
  ⟨4341090,4576753⟩,
  ⟨4340934,4576604⟩,
  ⟨4340777,4576456⟩,
  ⟨4340621,4576307⟩
]

theorem screenB552400Block02784_02816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02784 screenB552400Boundary02816 screenB552400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2784 screenB552400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02816_02848 : List CellEndpoint := [
  ⟨4340465,4576158⟩,
  ⟨4340309,4576010⟩,
  ⟨4340153,4575861⟩,
  ⟨4339998,4575712⟩,
  ⟨4339842,4575564⟩,
  ⟨4339686,4575416⟩,
  ⟨4339530,4575267⟩,
  ⟨4339375,4575119⟩,
  ⟨4339219,4574970⟩,
  ⟨4339063,4574822⟩,
  ⟨4338908,4574674⟩,
  ⟨4338752,4574526⟩,
  ⟨4338597,4574378⟩,
  ⟨4338442,4574230⟩,
  ⟨4338286,4574082⟩,
  ⟨4338131,4573934⟩,
  ⟨4337976,4573786⟩,
  ⟨4337821,4573638⟩,
  ⟨4337665,4573490⟩,
  ⟨4337510,4573342⟩,
  ⟨4337355,4573195⟩,
  ⟨4337200,4573047⟩,
  ⟨4337045,4572899⟩,
  ⟨4336891,4572752⟩,
  ⟨4336736,4572604⟩,
  ⟨4336581,4572457⟩,
  ⟨4336426,4572309⟩,
  ⟨4336272,4572162⟩,
  ⟨4336117,4572015⟩,
  ⟨4335962,4571867⟩,
  ⟨4335808,4571720⟩,
  ⟨4335653,4571573⟩
]

theorem screenB552400Block02816_02848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02816 screenB552400Boundary02848 screenB552400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2816 screenB552400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02848_02880 : List CellEndpoint := [
  ⟨4335499,4571426⟩,
  ⟨4335345,4571279⟩,
  ⟨4335190,4571132⟩,
  ⟨4335036,4570985⟩,
  ⟨4334882,4570838⟩,
  ⟨4334727,4570691⟩,
  ⟨4334573,4570544⟩,
  ⟨4334419,4570397⟩,
  ⟨4334265,4570250⟩,
  ⟨4334111,4570103⟩,
  ⟨4333957,4569957⟩,
  ⟨4333803,4569810⟩,
  ⟨4333650,4569664⟩,
  ⟨4333496,4569517⟩,
  ⟨4333342,4569370⟩,
  ⟨4333188,4569224⟩,
  ⟨4333035,4569078⟩,
  ⟨4332881,4568931⟩,
  ⟨4332727,4568785⟩,
  ⟨4332574,4568639⟩,
  ⟨4332421,4568493⟩,
  ⟨4332267,4568346⟩,
  ⟨4332114,4568200⟩,
  ⟨4331960,4568054⟩,
  ⟨4331807,4567908⟩,
  ⟨4331654,4567762⟩,
  ⟨4331501,4567616⟩,
  ⟨4331348,4567470⟩,
  ⟨4331195,4567324⟩,
  ⟨4331042,4567179⟩,
  ⟨4330889,4567033⟩,
  ⟨4330736,4566887⟩
]

theorem screenB552400Block02848_02880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02848 screenB552400Boundary02880 screenB552400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2848 screenB552400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02880_02912 : List CellEndpoint := [
  ⟨4330583,4566742⟩,
  ⟨4330430,4566596⟩,
  ⟨4330277,4566450⟩,
  ⟨4330125,4566305⟩,
  ⟨4329972,4566159⟩,
  ⟨4329819,4566014⟩,
  ⟨4329667,4565869⟩,
  ⟨4329514,4565723⟩,
  ⟨4329362,4565578⟩,
  ⟨4329209,4565433⟩,
  ⟨4329057,4565288⟩,
  ⟨4328904,4565142⟩,
  ⟨4328752,4564997⟩,
  ⟨4328600,4564852⟩,
  ⟨4328448,4564707⟩,
  ⟨4328295,4564562⟩,
  ⟨4328143,4564417⟩,
  ⟨4327991,4564273⟩,
  ⟨4327839,4564128⟩,
  ⟨4327687,4563983⟩,
  ⟨4327535,4563838⟩,
  ⟨4327384,4563693⟩,
  ⟨4327232,4563549⟩,
  ⟨4327080,4563404⟩,
  ⟨4326928,4563260⟩,
  ⟨4326777,4563115⟩,
  ⟨4326625,4562971⟩,
  ⟨4326473,4562826⟩,
  ⟨4326322,4562682⟩,
  ⟨4326170,4562538⟩,
  ⟨4326019,4562393⟩,
  ⟨4325867,4562249⟩
]

theorem screenB552400Block02880_02912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02880 screenB552400Boundary02912 screenB552400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2880 screenB552400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02912_02944 : List CellEndpoint := [
  ⟨4325716,4562105⟩,
  ⟨4325565,4561961⟩,
  ⟨4325413,4561817⟩,
  ⟨4325262,4561673⟩,
  ⟨4325111,4561529⟩,
  ⟨4324960,4561385⟩,
  ⟨4324809,4561241⟩,
  ⟨4324658,4561097⟩,
  ⟨4324507,4560953⟩,
  ⟨4324356,4560809⟩,
  ⟨4324205,4560666⟩,
  ⟨4324054,4560522⟩,
  ⟨4323904,4560378⟩,
  ⟨4323753,4560235⟩,
  ⟨4323602,4560091⟩,
  ⟨4323451,4559948⟩,
  ⟨4323301,4559804⟩,
  ⟨4323150,4559661⟩,
  ⟨4323000,4559517⟩,
  ⟨4322849,4559374⟩,
  ⟨4322699,4559231⟩,
  ⟨4322549,4559087⟩,
  ⟨4322398,4558944⟩,
  ⟨4322248,4558801⟩,
  ⟨4322098,4558658⟩,
  ⟨4321948,4558515⟩,
  ⟨4321797,4558372⟩,
  ⟨4321647,4558229⟩,
  ⟨4321497,4558086⟩,
  ⟨4321347,4557943⟩,
  ⟨4321197,4557800⟩,
  ⟨4321047,4557657⟩
]

theorem screenB552400Block02912_02944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02912 screenB552400Boundary02944 screenB552400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2912 screenB552400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02944_02976 : List CellEndpoint := [
  ⟨4320898,4557515⟩,
  ⟨4320748,4557372⟩,
  ⟨4320598,4557229⟩,
  ⟨4320448,4557087⟩,
  ⟨4320299,4556944⟩,
  ⟨4320149,4556802⟩,
  ⟨4319999,4556659⟩,
  ⟨4319850,4556517⟩,
  ⟨4319700,4556374⟩,
  ⟨4319551,4556232⟩,
  ⟨4319401,4556090⟩,
  ⟨4319252,4555947⟩,
  ⟨4319103,4555805⟩,
  ⟨4318954,4555663⟩,
  ⟨4318804,4555521⟩,
  ⟨4318655,4555379⟩,
  ⟨4318506,4555237⟩,
  ⟨4318357,4555095⟩,
  ⟨4318208,4554953⟩,
  ⟨4318059,4554811⟩,
  ⟨4317910,4554669⟩,
  ⟨4317761,4554527⟩,
  ⟨4317612,4554385⟩,
  ⟨4317463,4554243⟩,
  ⟨4317315,4554102⟩,
  ⟨4317166,4553960⟩,
  ⟨4317017,4553819⟩,
  ⟨4316869,4553677⟩,
  ⟨4316720,4553535⟩,
  ⟨4316572,4553394⟩,
  ⟨4316423,4553253⟩,
  ⟨4316275,4553111⟩
]

theorem screenB552400Block02944_02976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02944 screenB552400Boundary02976 screenB552400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2944 screenB552400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02976_03008 : List CellEndpoint := [
  ⟨4316126,4552970⟩,
  ⟨4315978,4552828⟩,
  ⟨4315830,4552687⟩,
  ⟨4315681,4552546⟩,
  ⟨4315533,4552405⟩,
  ⟨4315385,4552264⟩,
  ⟨4315237,4552123⟩,
  ⟨4315089,4551982⟩,
  ⟨4314941,4551841⟩,
  ⟨4314793,4551700⟩,
  ⟨4314645,4551559⟩,
  ⟨4314497,4551418⟩,
  ⟨4314349,4551277⟩,
  ⟨4314201,4551136⟩,
  ⟨4314053,4550995⟩,
  ⟨4313906,4550855⟩,
  ⟨4313758,4550714⟩,
  ⟨4313610,4550573⟩,
  ⟨4313463,4550433⟩,
  ⟨4313315,4550292⟩,
  ⟨4313168,4550152⟩,
  ⟨4313020,4550011⟩,
  ⟨4312873,4549871⟩,
  ⟨4312725,4549731⟩,
  ⟨4312578,4549590⟩,
  ⟨4312431,4549450⟩,
  ⟨4312284,4549310⟩,
  ⟨4312136,4549170⟩,
  ⟨4311989,4549030⟩,
  ⟨4311842,4548889⟩,
  ⟨4311695,4548749⟩,
  ⟨4311548,4548609⟩
]

theorem screenB552400Block02976_03008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02976 screenB552400Boundary03008 screenB552400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2976 screenB552400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03008_03040 : List CellEndpoint := [
  ⟨4311401,4548469⟩,
  ⟨4311254,4548330⟩,
  ⟨4311107,4548190⟩,
  ⟨4310961,4548050⟩,
  ⟨4310814,4547910⟩,
  ⟨4310667,4547770⟩,
  ⟨4310520,4547630⟩,
  ⟨4310374,4547491⟩,
  ⟨4310227,4547351⟩,
  ⟨4310080,4547212⟩,
  ⟨4309934,4547072⟩,
  ⟨4309787,4546933⟩,
  ⟨4309641,4546793⟩,
  ⟨4309495,4546654⟩,
  ⟨4309348,4546514⟩,
  ⟨4309202,4546375⟩,
  ⟨4309056,4546236⟩,
  ⟨4308909,4546096⟩,
  ⟨4308763,4545957⟩,
  ⟨4308617,4545818⟩,
  ⟨4308471,4545679⟩,
  ⟨4308325,4545540⟩,
  ⟨4308179,4545401⟩,
  ⟨4308033,4545262⟩,
  ⟨4307887,4545123⟩,
  ⟨4307741,4544984⟩,
  ⟨4307596,4544845⟩,
  ⟨4307450,4544706⟩,
  ⟨4307304,4544567⟩,
  ⟨4307158,4544429⟩,
  ⟨4307013,4544290⟩,
  ⟨4306867,4544151⟩
]

theorem screenB552400Block03008_03040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03008 screenB552400Boundary03040 screenB552400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3008 screenB552400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03040_03072 : List CellEndpoint := [
  ⟨4306721,4544013⟩,
  ⟨4306576,4543874⟩,
  ⟨4306430,4543736⟩,
  ⟨4306285,4543597⟩,
  ⟨4306140,4543459⟩,
  ⟨4305994,4543320⟩,
  ⟨4305849,4543182⟩,
  ⟨4305704,4543043⟩,
  ⟨4305559,4542905⟩,
  ⟨4305413,4542767⟩,
  ⟨4305268,4542629⟩,
  ⟨4305123,4542491⟩,
  ⟨4304978,4542352⟩,
  ⟨4304833,4542214⟩,
  ⟨4304688,4542076⟩,
  ⟨4304543,4541938⟩,
  ⟨4304398,4541800⟩,
  ⟨4304253,4541662⟩,
  ⟨4304109,4541525⟩,
  ⟨4303964,4541387⟩,
  ⟨4303819,4541249⟩,
  ⟨4303675,4541111⟩,
  ⟨4303530,4540973⟩,
  ⟨4303385,4540836⟩,
  ⟨4303241,4540698⟩,
  ⟨4303096,4540561⟩,
  ⟨4302952,4540423⟩,
  ⟨4302808,4540286⟩,
  ⟨4302663,4540148⟩,
  ⟨4302519,4540011⟩,
  ⟨4302375,4539873⟩,
  ⟨4302230,4539736⟩
]

theorem screenB552400Block03040_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03040 screenB552400Boundary03072 screenB552400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3040 screenB552400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02048_02112 : List CellEndpoint := screenB552400Rows02048_02080++screenB552400Rows02080_02112
theorem screenB552400Block02048_02112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary02112 screenB552400Rows02048_02112 :=
  screenB552400Block02048_02080.append screenB552400Block02080_02112

def screenB552400Rows02112_02176 : List CellEndpoint := screenB552400Rows02112_02144++screenB552400Rows02144_02176
theorem screenB552400Block02112_02176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02112 screenB552400Boundary02176 screenB552400Rows02112_02176 :=
  screenB552400Block02112_02144.append screenB552400Block02144_02176

def screenB552400Rows02048_02176 : List CellEndpoint := screenB552400Rows02048_02112++screenB552400Rows02112_02176
theorem screenB552400Block02048_02176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary02176 screenB552400Rows02048_02176 :=
  screenB552400Block02048_02112.append screenB552400Block02112_02176

def screenB552400Rows02176_02240 : List CellEndpoint := screenB552400Rows02176_02208++screenB552400Rows02208_02240
theorem screenB552400Block02176_02240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02176 screenB552400Boundary02240 screenB552400Rows02176_02240 :=
  screenB552400Block02176_02208.append screenB552400Block02208_02240

def screenB552400Rows02240_02304 : List CellEndpoint := screenB552400Rows02240_02272++screenB552400Rows02272_02304
theorem screenB552400Block02240_02304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02240 screenB552400Boundary02304 screenB552400Rows02240_02304 :=
  screenB552400Block02240_02272.append screenB552400Block02272_02304

def screenB552400Rows02176_02304 : List CellEndpoint := screenB552400Rows02176_02240++screenB552400Rows02240_02304
theorem screenB552400Block02176_02304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02176 screenB552400Boundary02304 screenB552400Rows02176_02304 :=
  screenB552400Block02176_02240.append screenB552400Block02240_02304

def screenB552400Rows02048_02304 : List CellEndpoint := screenB552400Rows02048_02176++screenB552400Rows02176_02304
theorem screenB552400Block02048_02304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary02304 screenB552400Rows02048_02304 :=
  screenB552400Block02048_02176.append screenB552400Block02176_02304

def screenB552400Rows02304_02368 : List CellEndpoint := screenB552400Rows02304_02336++screenB552400Rows02336_02368
theorem screenB552400Block02304_02368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02304 screenB552400Boundary02368 screenB552400Rows02304_02368 :=
  screenB552400Block02304_02336.append screenB552400Block02336_02368

def screenB552400Rows02368_02432 : List CellEndpoint := screenB552400Rows02368_02400++screenB552400Rows02400_02432
theorem screenB552400Block02368_02432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02368 screenB552400Boundary02432 screenB552400Rows02368_02432 :=
  screenB552400Block02368_02400.append screenB552400Block02400_02432

def screenB552400Rows02304_02432 : List CellEndpoint := screenB552400Rows02304_02368++screenB552400Rows02368_02432
theorem screenB552400Block02304_02432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02304 screenB552400Boundary02432 screenB552400Rows02304_02432 :=
  screenB552400Block02304_02368.append screenB552400Block02368_02432

def screenB552400Rows02432_02496 : List CellEndpoint := screenB552400Rows02432_02464++screenB552400Rows02464_02496
theorem screenB552400Block02432_02496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02432 screenB552400Boundary02496 screenB552400Rows02432_02496 :=
  screenB552400Block02432_02464.append screenB552400Block02464_02496

def screenB552400Rows02496_02560 : List CellEndpoint := screenB552400Rows02496_02528++screenB552400Rows02528_02560
theorem screenB552400Block02496_02560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02496 screenB552400Boundary02560 screenB552400Rows02496_02560 :=
  screenB552400Block02496_02528.append screenB552400Block02528_02560

def screenB552400Rows02432_02560 : List CellEndpoint := screenB552400Rows02432_02496++screenB552400Rows02496_02560
theorem screenB552400Block02432_02560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02432 screenB552400Boundary02560 screenB552400Rows02432_02560 :=
  screenB552400Block02432_02496.append screenB552400Block02496_02560

def screenB552400Rows02304_02560 : List CellEndpoint := screenB552400Rows02304_02432++screenB552400Rows02432_02560
theorem screenB552400Block02304_02560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02304 screenB552400Boundary02560 screenB552400Rows02304_02560 :=
  screenB552400Block02304_02432.append screenB552400Block02432_02560

def screenB552400Rows02048_02560 : List CellEndpoint := screenB552400Rows02048_02304++screenB552400Rows02304_02560
theorem screenB552400Block02048_02560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary02560 screenB552400Rows02048_02560 :=
  screenB552400Block02048_02304.append screenB552400Block02304_02560

def screenB552400Rows02560_02624 : List CellEndpoint := screenB552400Rows02560_02592++screenB552400Rows02592_02624
theorem screenB552400Block02560_02624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02560 screenB552400Boundary02624 screenB552400Rows02560_02624 :=
  screenB552400Block02560_02592.append screenB552400Block02592_02624

def screenB552400Rows02624_02688 : List CellEndpoint := screenB552400Rows02624_02656++screenB552400Rows02656_02688
theorem screenB552400Block02624_02688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02624 screenB552400Boundary02688 screenB552400Rows02624_02688 :=
  screenB552400Block02624_02656.append screenB552400Block02656_02688

def screenB552400Rows02560_02688 : List CellEndpoint := screenB552400Rows02560_02624++screenB552400Rows02624_02688
theorem screenB552400Block02560_02688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02560 screenB552400Boundary02688 screenB552400Rows02560_02688 :=
  screenB552400Block02560_02624.append screenB552400Block02624_02688

def screenB552400Rows02688_02752 : List CellEndpoint := screenB552400Rows02688_02720++screenB552400Rows02720_02752
theorem screenB552400Block02688_02752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02688 screenB552400Boundary02752 screenB552400Rows02688_02752 :=
  screenB552400Block02688_02720.append screenB552400Block02720_02752

def screenB552400Rows02752_02816 : List CellEndpoint := screenB552400Rows02752_02784++screenB552400Rows02784_02816
theorem screenB552400Block02752_02816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02752 screenB552400Boundary02816 screenB552400Rows02752_02816 :=
  screenB552400Block02752_02784.append screenB552400Block02784_02816

def screenB552400Rows02688_02816 : List CellEndpoint := screenB552400Rows02688_02752++screenB552400Rows02752_02816
theorem screenB552400Block02688_02816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02688 screenB552400Boundary02816 screenB552400Rows02688_02816 :=
  screenB552400Block02688_02752.append screenB552400Block02752_02816

def screenB552400Rows02560_02816 : List CellEndpoint := screenB552400Rows02560_02688++screenB552400Rows02688_02816
theorem screenB552400Block02560_02816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02560 screenB552400Boundary02816 screenB552400Rows02560_02816 :=
  screenB552400Block02560_02688.append screenB552400Block02688_02816

def screenB552400Rows02816_02880 : List CellEndpoint := screenB552400Rows02816_02848++screenB552400Rows02848_02880
theorem screenB552400Block02816_02880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02816 screenB552400Boundary02880 screenB552400Rows02816_02880 :=
  screenB552400Block02816_02848.append screenB552400Block02848_02880

def screenB552400Rows02880_02944 : List CellEndpoint := screenB552400Rows02880_02912++screenB552400Rows02912_02944
theorem screenB552400Block02880_02944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02880 screenB552400Boundary02944 screenB552400Rows02880_02944 :=
  screenB552400Block02880_02912.append screenB552400Block02912_02944

def screenB552400Rows02816_02944 : List CellEndpoint := screenB552400Rows02816_02880++screenB552400Rows02880_02944
theorem screenB552400Block02816_02944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02816 screenB552400Boundary02944 screenB552400Rows02816_02944 :=
  screenB552400Block02816_02880.append screenB552400Block02880_02944

def screenB552400Rows02944_03008 : List CellEndpoint := screenB552400Rows02944_02976++screenB552400Rows02976_03008
theorem screenB552400Block02944_03008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02944 screenB552400Boundary03008 screenB552400Rows02944_03008 :=
  screenB552400Block02944_02976.append screenB552400Block02976_03008

def screenB552400Rows03008_03072 : List CellEndpoint := screenB552400Rows03008_03040++screenB552400Rows03040_03072
theorem screenB552400Block03008_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03008 screenB552400Boundary03072 screenB552400Rows03008_03072 :=
  screenB552400Block03008_03040.append screenB552400Block03040_03072

def screenB552400Rows02944_03072 : List CellEndpoint := screenB552400Rows02944_03008++screenB552400Rows03008_03072
theorem screenB552400Block02944_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02944 screenB552400Boundary03072 screenB552400Rows02944_03072 :=
  screenB552400Block02944_03008.append screenB552400Block03008_03072

def screenB552400Rows02816_03072 : List CellEndpoint := screenB552400Rows02816_02944++screenB552400Rows02944_03072
theorem screenB552400Block02816_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02816 screenB552400Boundary03072 screenB552400Rows02816_03072 :=
  screenB552400Block02816_02944.append screenB552400Block02944_03072

def screenB552400Rows02560_03072 : List CellEndpoint := screenB552400Rows02560_02816++screenB552400Rows02816_03072
theorem screenB552400Block02560_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02560 screenB552400Boundary03072 screenB552400Rows02560_03072 :=
  screenB552400Block02560_02816.append screenB552400Block02816_03072

def screenB552400Rows02048_03072 : List CellEndpoint := screenB552400Rows02048_02560++screenB552400Rows02560_03072
theorem screenB552400Block02048_03072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary03072 screenB552400Rows02048_03072 :=
  screenB552400Block02048_02560.append screenB552400Block02560_03072

end V8.RealModel.ScreenGrid
