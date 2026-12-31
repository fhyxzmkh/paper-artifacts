import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows04096_04128 : List CellEndpoint := [
  ⟨4166767,4410923⟩,
  ⟨4166656,4410818⟩,
  ⟨4166545,4410712⟩,
  ⟨4166433,4410606⟩,
  ⟨4166322,4410501⟩,
  ⟨4166211,4410395⟩,
  ⟨4166100,4410289⟩,
  ⟨4165989,4410184⟩,
  ⟨4165878,4410078⟩,
  ⟨4165766,4409973⟩,
  ⟨4165655,4409867⟩,
  ⟨4165544,4409762⟩,
  ⟨4165433,4409656⟩,
  ⟨4165322,4409551⟩,
  ⟨4165211,4409446⟩,
  ⟨4165100,4409340⟩,
  ⟨4164989,4409235⟩,
  ⟨4164878,4409129⟩,
  ⟨4164767,4409024⟩,
  ⟨4164656,4408919⟩,
  ⟨4164546,4408814⟩,
  ⟨4164435,4408708⟩,
  ⟨4164324,4408603⟩,
  ⟨4164213,4408498⟩,
  ⟨4164102,4408393⟩,
  ⟨4163992,4408288⟩,
  ⟨4163881,4408183⟩,
  ⟨4163770,4408077⟩,
  ⟨4163660,4407972⟩,
  ⟨4163549,4407867⟩,
  ⟨4163438,4407762⟩,
  ⟨4163328,4407657⟩
]

theorem screenA537900Block04096_04128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary04128 screenA537900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4096 screenA537900Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04128_04160 : List CellEndpoint := [
  ⟨4163217,4407552⟩,
  ⟨4163107,4407447⟩,
  ⟨4162996,4407342⟩,
  ⟨4162886,4407238⟩,
  ⟨4162775,4407133⟩,
  ⟨4162665,4407028⟩,
  ⟨4162554,4406923⟩,
  ⟨4162444,4406818⟩,
  ⟨4162334,4406713⟩,
  ⟨4162223,4406609⟩,
  ⟨4162113,4406504⟩,
  ⟨4162003,4406399⟩,
  ⟨4161892,4406294⟩,
  ⟨4161782,4406190⟩,
  ⟨4161672,4406085⟩,
  ⟨4161562,4405980⟩,
  ⟨4161451,4405876⟩,
  ⟨4161341,4405771⟩,
  ⟨4161231,4405667⟩,
  ⟨4161121,4405562⟩,
  ⟨4161011,4405458⟩,
  ⟨4160901,4405353⟩,
  ⟨4160791,4405249⟩,
  ⟨4160681,4405144⟩,
  ⟨4160571,4405040⟩,
  ⟨4160461,4404935⟩,
  ⟨4160351,4404831⟩,
  ⟨4160241,4404726⟩,
  ⟨4160131,4404622⟩,
  ⟨4160021,4404518⟩,
  ⟨4159911,4404414⟩,
  ⟨4159802,4404309⟩
]

theorem screenA537900Block04128_04160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04128 screenA537900Boundary04160 screenA537900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4128 screenA537900Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04160_04192 : List CellEndpoint := [
  ⟨4159692,4404205⟩,
  ⟨4159582,4404101⟩,
  ⟨4159472,4403997⟩,
  ⟨4159363,4403892⟩,
  ⟨4159253,4403788⟩,
  ⟨4159143,4403684⟩,
  ⟨4159033,4403580⟩,
  ⟨4158924,4403476⟩,
  ⟨4158814,4403372⟩,
  ⟨4158705,4403268⟩,
  ⟨4158595,4403164⟩,
  ⟨4158486,4403060⟩,
  ⟨4158376,4402956⟩,
  ⟨4158267,4402852⟩,
  ⟨4158157,4402748⟩,
  ⟨4158048,4402644⟩,
  ⟨4157938,4402540⟩,
  ⟨4157829,4402436⟩,
  ⟨4157719,4402332⟩,
  ⟨4157610,4402229⟩,
  ⟨4157501,4402125⟩,
  ⟨4157391,4402021⟩,
  ⟨4157282,4401917⟩,
  ⟨4157173,4401814⟩,
  ⟨4157064,4401710⟩,
  ⟨4156954,4401606⟩,
  ⟨4156845,4401503⟩,
  ⟨4156736,4401399⟩,
  ⟨4156627,4401295⟩,
  ⟨4156518,4401192⟩,
  ⟨4156409,4401088⟩,
  ⟨4156300,4400985⟩
]

theorem screenA537900Block04160_04192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04160 screenA537900Boundary04192 screenA537900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4160 screenA537900Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04192_04224 : List CellEndpoint := [
  ⟨4156191,4400881⟩,
  ⟨4156082,4400778⟩,
  ⟨4155973,4400674⟩,
  ⟨4155864,4400571⟩,
  ⟨4155755,4400467⟩,
  ⟨4155646,4400364⟩,
  ⟨4155537,4400260⟩,
  ⟨4155428,4400157⟩,
  ⟨4155319,4400054⟩,
  ⟨4155210,4399950⟩,
  ⟨4155101,4399847⟩,
  ⟨4154993,4399744⟩,
  ⟨4154884,4399641⟩,
  ⟨4154775,4399537⟩,
  ⟨4154666,4399434⟩,
  ⟨4154558,4399331⟩,
  ⟨4154449,4399228⟩,
  ⟨4154340,4399125⟩,
  ⟨4154232,4399021⟩,
  ⟨4154123,4398918⟩,
  ⟨4154015,4398815⟩,
  ⟨4153906,4398712⟩,
  ⟨4153798,4398609⟩,
  ⟨4153689,4398506⟩,
  ⟨4153581,4398403⟩,
  ⟨4153472,4398300⟩,
  ⟨4153364,4398197⟩,
  ⟨4153255,4398094⟩,
  ⟨4153147,4397992⟩,
  ⟨4153038,4397889⟩,
  ⟨4152930,4397786⟩,
  ⟨4152822,4397683⟩
]

theorem screenA537900Block04192_04224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04192 screenA537900Boundary04224 screenA537900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4192 screenA537900Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04224_04256 : List CellEndpoint := [
  ⟨4152713,4397580⟩,
  ⟨4152605,4397477⟩,
  ⟨4152497,4397375⟩,
  ⟨4152389,4397272⟩,
  ⟨4152280,4397169⟩,
  ⟨4152172,4397066⟩,
  ⟨4152064,4396964⟩,
  ⟨4151956,4396861⟩,
  ⟨4151848,4396758⟩,
  ⟨4151740,4396656⟩,
  ⟨4151632,4396553⟩,
  ⟨4151524,4396451⟩,
  ⟨4151416,4396348⟩,
  ⟨4151308,4396246⟩,
  ⟨4151200,4396143⟩,
  ⟨4151092,4396041⟩,
  ⟨4150984,4395938⟩,
  ⟨4150876,4395836⟩,
  ⟨4150768,4395733⟩,
  ⟨4150660,4395631⟩,
  ⟨4150552,4395529⟩,
  ⟨4150444,4395426⟩,
  ⟨4150337,4395324⟩,
  ⟨4150229,4395222⟩,
  ⟨4150121,4395119⟩,
  ⟨4150013,4395017⟩,
  ⟨4149906,4394915⟩,
  ⟨4149798,4394813⟩,
  ⟨4149690,4394710⟩,
  ⟨4149583,4394608⟩,
  ⟨4149475,4394506⟩,
  ⟨4149367,4394404⟩
]

theorem screenA537900Block04224_04256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04224 screenA537900Boundary04256 screenA537900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4224 screenA537900Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04256_04288 : List CellEndpoint := [
  ⟨4149260,4394302⟩,
  ⟨4149152,4394200⟩,
  ⟨4149045,4394098⟩,
  ⟨4148937,4393996⟩,
  ⟨4148830,4393894⟩,
  ⟨4148722,4393792⟩,
  ⟨4148615,4393690⟩,
  ⟨4148508,4393588⟩,
  ⟨4148400,4393486⟩,
  ⟨4148293,4393384⟩,
  ⟨4148185,4393282⟩,
  ⟨4148078,4393180⟩,
  ⟨4147971,4393078⟩,
  ⟨4147864,4392976⟩,
  ⟨4147756,4392875⟩,
  ⟨4147649,4392773⟩,
  ⟨4147542,4392671⟩,
  ⟨4147435,4392569⟩,
  ⟨4147327,4392468⟩,
  ⟨4147220,4392366⟩,
  ⟨4147113,4392264⟩,
  ⟨4147006,4392163⟩,
  ⟨4146899,4392061⟩,
  ⟨4146792,4391959⟩,
  ⟨4146685,4391858⟩,
  ⟨4146578,4391756⟩,
  ⟨4146471,4391655⟩,
  ⟨4146364,4391553⟩,
  ⟨4146257,4391452⟩,
  ⟨4146150,4391350⟩,
  ⟨4146043,4391249⟩,
  ⟨4145936,4391147⟩
]

theorem screenA537900Block04256_04288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04256 screenA537900Boundary04288 screenA537900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4256 screenA537900Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04288_04320 : List CellEndpoint := [
  ⟨4145830,4391046⟩,
  ⟨4145723,4390945⟩,
  ⟨4145616,4390843⟩,
  ⟨4145509,4390742⟩,
  ⟨4145402,4390640⟩,
  ⟨4145296,4390539⟩,
  ⟨4145189,4390438⟩,
  ⟨4145082,4390337⟩,
  ⟨4144976,4390235⟩,
  ⟨4144869,4390134⟩,
  ⟨4144762,4390033⟩,
  ⟨4144656,4389932⟩,
  ⟨4144549,4389831⟩,
  ⟨4144443,4389730⟩,
  ⟨4144336,4389628⟩,
  ⟨4144230,4389527⟩,
  ⟨4144123,4389426⟩,
  ⟨4144017,4389325⟩,
  ⟨4143910,4389224⟩,
  ⟨4143804,4389123⟩,
  ⟨4143697,4389022⟩,
  ⟨4143591,4388921⟩,
  ⟨4143485,4388820⟩,
  ⟨4143378,4388719⟩,
  ⟨4143272,4388618⟩,
  ⟨4143166,4388518⟩,
  ⟨4143059,4388417⟩,
  ⟨4142953,4388316⟩,
  ⟨4142847,4388215⟩,
  ⟨4142741,4388114⟩,
  ⟨4142635,4388013⟩,
  ⟨4142528,4387913⟩
]

theorem screenA537900Block04288_04320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04288 screenA537900Boundary04320 screenA537900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4288 screenA537900Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04320_04352 : List CellEndpoint := [
  ⟨4142422,4387812⟩,
  ⟨4142316,4387711⟩,
  ⟨4142210,4387611⟩,
  ⟨4142104,4387510⟩,
  ⟨4141998,4387409⟩,
  ⟨4141892,4387309⟩,
  ⟨4141786,4387208⟩,
  ⟨4141680,4387107⟩,
  ⟨4141574,4387007⟩,
  ⟨4141468,4386906⟩,
  ⟨4141362,4386806⟩,
  ⟨4141256,4386705⟩,
  ⟨4141150,4386605⟩,
  ⟨4141044,4386504⟩,
  ⟨4140939,4386404⟩,
  ⟨4140833,4386304⟩,
  ⟨4140727,4386203⟩,
  ⟨4140621,4386103⟩,
  ⟨4140516,4386002⟩,
  ⟨4140410,4385902⟩,
  ⟨4140304,4385802⟩,
  ⟨4140198,4385702⟩,
  ⟨4140093,4385601⟩,
  ⟨4139987,4385501⟩,
  ⟨4139882,4385401⟩,
  ⟨4139776,4385301⟩,
  ⟨4139670,4385200⟩,
  ⟨4139565,4385100⟩,
  ⟨4139459,4385000⟩,
  ⟨4139354,4384900⟩,
  ⟨4139248,4384800⟩,
  ⟨4139143,4384700⟩
]

theorem screenA537900Block04320_04352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04320 screenA537900Boundary04352 screenA537900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4320 screenA537900Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04352_04384 : List CellEndpoint := [
  ⟨4139037,4384600⟩,
  ⟨4138932,4384500⟩,
  ⟨4138827,4384400⟩,
  ⟨4138721,4384300⟩,
  ⟨4138616,4384200⟩,
  ⟨4138511,4384100⟩,
  ⟨4138405,4384000⟩,
  ⟨4138300,4383900⟩,
  ⟨4138195,4383800⟩,
  ⟨4138090,4383700⟩,
  ⟨4137984,4383600⟩,
  ⟨4137879,4383501⟩,
  ⟨4137774,4383401⟩,
  ⟨4137669,4383301⟩,
  ⟨4137564,4383201⟩,
  ⟨4137459,4383101⟩,
  ⟨4137354,4383002⟩,
  ⟨4137248,4382902⟩,
  ⟨4137143,4382802⟩,
  ⟨4137038,4382703⟩,
  ⟨4136933,4382603⟩,
  ⟨4136828,4382503⟩,
  ⟨4136723,4382404⟩,
  ⟨4136619,4382304⟩,
  ⟨4136514,4382205⟩,
  ⟨4136409,4382105⟩,
  ⟨4136304,4382006⟩,
  ⟨4136199,4381906⟩,
  ⟨4136094,4381807⟩,
  ⟨4135989,4381707⟩,
  ⟨4135885,4381608⟩,
  ⟨4135780,4381508⟩
]

theorem screenA537900Block04352_04384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04352 screenA537900Boundary04384 screenA537900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4352 screenA537900Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04384_04416 : List CellEndpoint := [
  ⟨4135675,4381409⟩,
  ⟨4135570,4381310⟩,
  ⟨4135466,4381210⟩,
  ⟨4135361,4381111⟩,
  ⟨4135256,4381012⟩,
  ⟨4135152,4380912⟩,
  ⟨4135047,4380813⟩,
  ⟨4134942,4380714⟩,
  ⟨4134838,4380615⟩,
  ⟨4134733,4380515⟩,
  ⟨4134629,4380416⟩,
  ⟨4134524,4380317⟩,
  ⟨4134420,4380218⟩,
  ⟨4134315,4380119⟩,
  ⟨4134211,4380020⟩,
  ⟨4134106,4379921⟩,
  ⟨4134002,4379822⟩,
  ⟨4133898,4379722⟩,
  ⟨4133793,4379623⟩,
  ⟨4133689,4379524⟩,
  ⟨4133585,4379425⟩,
  ⟨4133480,4379327⟩,
  ⟨4133376,4379228⟩,
  ⟨4133272,4379129⟩,
  ⟨4133168,4379030⟩,
  ⟨4133063,4378931⟩,
  ⟨4132959,4378832⟩,
  ⟨4132855,4378733⟩,
  ⟨4132751,4378634⟩,
  ⟨4132647,4378536⟩,
  ⟨4132543,4378437⟩,
  ⟨4132439,4378338⟩
]

theorem screenA537900Block04384_04416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04384 screenA537900Boundary04416 screenA537900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4384 screenA537900Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04416_04448 : List CellEndpoint := [
  ⟨4132335,4378239⟩,
  ⟨4132231,4378141⟩,
  ⟨4132127,4378042⟩,
  ⟨4132023,4377943⟩,
  ⟨4131919,4377845⟩,
  ⟨4131815,4377746⟩,
  ⟨4131711,4377647⟩,
  ⟨4131607,4377549⟩,
  ⟨4131503,4377450⟩,
  ⟨4131399,4377352⟩,
  ⟨4131295,4377253⟩,
  ⟨4131191,4377155⟩,
  ⟨4131088,4377056⟩,
  ⟨4130984,4376958⟩,
  ⟨4130880,4376859⟩,
  ⟨4130776,4376761⟩,
  ⟨4130673,4376662⟩,
  ⟨4130569,4376564⟩,
  ⟨4130465,4376465⟩,
  ⟨4130361,4376367⟩,
  ⟨4130258,4376269⟩,
  ⟨4130154,4376170⟩,
  ⟨4130051,4376072⟩,
  ⟨4129947,4375974⟩,
  ⟨4129843,4375876⟩,
  ⟨4129740,4375777⟩,
  ⟨4129636,4375679⟩,
  ⟨4129533,4375581⟩,
  ⟨4129429,4375483⟩,
  ⟨4129326,4375385⟩,
  ⟨4129223,4375287⟩,
  ⟨4129119,4375188⟩
]

theorem screenA537900Block04416_04448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04416 screenA537900Boundary04448 screenA537900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4416 screenA537900Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04448_04480 : List CellEndpoint := [
  ⟨4129016,4375090⟩,
  ⟨4128912,4374992⟩,
  ⟨4128809,4374894⟩,
  ⟨4128706,4374796⟩,
  ⟨4128602,4374698⟩,
  ⟨4128499,4374600⟩,
  ⟨4128396,4374502⟩,
  ⟨4128293,4374404⟩,
  ⟨4128189,4374306⟩,
  ⟨4128086,4374208⟩,
  ⟨4127983,4374111⟩,
  ⟨4127880,4374013⟩,
  ⟨4127777,4373915⟩,
  ⟨4127674,4373817⟩,
  ⟨4127571,4373719⟩,
  ⟨4127468,4373621⟩,
  ⟨4127364,4373524⟩,
  ⟨4127261,4373426⟩,
  ⟨4127158,4373328⟩,
  ⟨4127055,4373230⟩,
  ⟨4126952,4373133⟩,
  ⟨4126850,4373035⟩,
  ⟨4126747,4372937⟩,
  ⟨4126644,4372840⟩,
  ⟨4126541,4372742⟩,
  ⟨4126438,4372645⟩,
  ⟨4126335,4372547⟩,
  ⟨4126232,4372449⟩,
  ⟨4126129,4372352⟩,
  ⟨4126027,4372254⟩,
  ⟨4125924,4372157⟩,
  ⟨4125821,4372059⟩
]

theorem screenA537900Block04448_04480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04448 screenA537900Boundary04480 screenA537900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4448 screenA537900Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04480_04512 : List CellEndpoint := [
  ⟨4125718,4371962⟩,
  ⟨4125616,4371865⟩,
  ⟨4125513,4371767⟩,
  ⟨4125410,4371670⟩,
  ⟨4125308,4371572⟩,
  ⟨4125205,4371475⟩,
  ⟨4125103,4371378⟩,
  ⟨4125000,4371280⟩,
  ⟨4124897,4371183⟩,
  ⟨4124795,4371086⟩,
  ⟨4124692,4370989⟩,
  ⟨4124590,4370891⟩,
  ⟨4124487,4370794⟩,
  ⟨4124385,4370697⟩,
  ⟨4124282,4370600⟩,
  ⟨4124180,4370503⟩,
  ⟨4124078,4370405⟩,
  ⟨4123975,4370308⟩,
  ⟨4123873,4370211⟩,
  ⟨4123771,4370114⟩,
  ⟨4123668,4370017⟩,
  ⟨4123566,4369920⟩,
  ⟨4123464,4369823⟩,
  ⟨4123361,4369726⟩,
  ⟨4123259,4369629⟩,
  ⟨4123157,4369532⟩,
  ⟨4123055,4369435⟩,
  ⟨4122953,4369338⟩,
  ⟨4122850,4369241⟩,
  ⟨4122748,4369144⟩,
  ⟨4122646,4369048⟩,
  ⟨4122544,4368951⟩
]

theorem screenA537900Block04480_04512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04480 screenA537900Boundary04512 screenA537900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4480 screenA537900Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04512_04544 : List CellEndpoint := [
  ⟨4122442,4368854⟩,
  ⟨4122340,4368757⟩,
  ⟨4122238,4368660⟩,
  ⟨4122136,4368563⟩,
  ⟨4122034,4368467⟩,
  ⟨4121932,4368370⟩,
  ⟨4121830,4368273⟩,
  ⟨4121728,4368177⟩,
  ⟨4121626,4368080⟩,
  ⟨4121524,4367983⟩,
  ⟨4121423,4367887⟩,
  ⟨4121321,4367790⟩,
  ⟨4121219,4367693⟩,
  ⟨4121117,4367597⟩,
  ⟨4121015,4367500⟩,
  ⟨4120914,4367404⟩,
  ⟨4120812,4367307⟩,
  ⟨4120710,4367211⟩,
  ⟨4120608,4367114⟩,
  ⟨4120507,4367018⟩,
  ⟨4120405,4366921⟩,
  ⟨4120303,4366825⟩,
  ⟨4120202,4366729⟩,
  ⟨4120100,4366632⟩,
  ⟨4119999,4366536⟩,
  ⟨4119897,4366439⟩,
  ⟨4119795,4366343⟩,
  ⟨4119694,4366247⟩,
  ⟨4119592,4366151⟩,
  ⟨4119491,4366054⟩,
  ⟨4119389,4365958⟩,
  ⟨4119288,4365862⟩
]

theorem screenA537900Block04512_04544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04512 screenA537900Boundary04544 screenA537900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4512 screenA537900Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04544_04576 : List CellEndpoint := [
  ⟨4119187,4365766⟩,
  ⟨4119085,4365669⟩,
  ⟨4118984,4365573⟩,
  ⟨4118882,4365477⟩,
  ⟨4118781,4365381⟩,
  ⟨4118680,4365285⟩,
  ⟨4118578,4365189⟩,
  ⟨4118477,4365093⟩,
  ⟨4118376,4364997⟩,
  ⟨4118275,4364901⟩,
  ⟨4118173,4364805⟩,
  ⟨4118072,4364709⟩,
  ⟨4117971,4364613⟩,
  ⟨4117870,4364517⟩,
  ⟨4117769,4364421⟩,
  ⟨4117668,4364325⟩,
  ⟨4117567,4364229⟩,
  ⟨4117465,4364133⟩,
  ⟨4117364,4364037⟩,
  ⟨4117263,4363941⟩,
  ⟨4117162,4363846⟩,
  ⟨4117061,4363750⟩,
  ⟨4116960,4363654⟩,
  ⟨4116859,4363558⟩,
  ⟨4116758,4363462⟩,
  ⟨4116657,4363367⟩,
  ⟨4116557,4363271⟩,
  ⟨4116456,4363175⟩,
  ⟨4116355,4363080⟩,
  ⟨4116254,4362984⟩,
  ⟨4116153,4362888⟩,
  ⟨4116052,4362793⟩
]

theorem screenA537900Block04544_04576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04544 screenA537900Boundary04576 screenA537900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4544 screenA537900Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04576_04608 : List CellEndpoint := [
  ⟨4115952,4362697⟩,
  ⟨4115851,4362602⟩,
  ⟨4115750,4362506⟩,
  ⟨4115649,4362410⟩,
  ⟨4115549,4362315⟩,
  ⟨4115448,4362219⟩,
  ⟨4115347,4362124⟩,
  ⟨4115247,4362029⟩,
  ⟨4115146,4361933⟩,
  ⟨4115045,4361838⟩,
  ⟨4114945,4361742⟩,
  ⟨4114844,4361647⟩,
  ⟨4114744,4361551⟩,
  ⟨4114643,4361456⟩,
  ⟨4114543,4361361⟩,
  ⟨4114442,4361265⟩,
  ⟨4114342,4361170⟩,
  ⟨4114241,4361075⟩,
  ⟨4114141,4360980⟩,
  ⟨4114040,4360884⟩,
  ⟨4113940,4360789⟩,
  ⟨4113840,4360694⟩,
  ⟨4113739,4360599⟩,
  ⟨4113639,4360504⟩,
  ⟨4113539,4360409⟩,
  ⟨4113438,4360313⟩,
  ⟨4113338,4360218⟩,
  ⟨4113238,4360123⟩,
  ⟨4113138,4360028⟩,
  ⟨4113037,4359933⟩,
  ⟨4112937,4359838⟩,
  ⟨4112837,4359743⟩
]

theorem screenA537900Block04576_04608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04576 screenA537900Boundary04608 screenA537900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4576 screenA537900Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04096_04160 : List CellEndpoint := screenA537900Rows04096_04128++screenA537900Rows04128_04160
theorem screenA537900Block04096_04160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary04160 screenA537900Rows04096_04160 :=
  screenA537900Block04096_04128.append screenA537900Block04128_04160

def screenA537900Rows04160_04224 : List CellEndpoint := screenA537900Rows04160_04192++screenA537900Rows04192_04224
theorem screenA537900Block04160_04224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04160 screenA537900Boundary04224 screenA537900Rows04160_04224 :=
  screenA537900Block04160_04192.append screenA537900Block04192_04224

def screenA537900Rows04096_04224 : List CellEndpoint := screenA537900Rows04096_04160++screenA537900Rows04160_04224
theorem screenA537900Block04096_04224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary04224 screenA537900Rows04096_04224 :=
  screenA537900Block04096_04160.append screenA537900Block04160_04224

def screenA537900Rows04224_04288 : List CellEndpoint := screenA537900Rows04224_04256++screenA537900Rows04256_04288
theorem screenA537900Block04224_04288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04224 screenA537900Boundary04288 screenA537900Rows04224_04288 :=
  screenA537900Block04224_04256.append screenA537900Block04256_04288

def screenA537900Rows04288_04352 : List CellEndpoint := screenA537900Rows04288_04320++screenA537900Rows04320_04352
theorem screenA537900Block04288_04352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04288 screenA537900Boundary04352 screenA537900Rows04288_04352 :=
  screenA537900Block04288_04320.append screenA537900Block04320_04352

def screenA537900Rows04224_04352 : List CellEndpoint := screenA537900Rows04224_04288++screenA537900Rows04288_04352
theorem screenA537900Block04224_04352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04224 screenA537900Boundary04352 screenA537900Rows04224_04352 :=
  screenA537900Block04224_04288.append screenA537900Block04288_04352

def screenA537900Rows04096_04352 : List CellEndpoint := screenA537900Rows04096_04224++screenA537900Rows04224_04352
theorem screenA537900Block04096_04352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary04352 screenA537900Rows04096_04352 :=
  screenA537900Block04096_04224.append screenA537900Block04224_04352

def screenA537900Rows04352_04416 : List CellEndpoint := screenA537900Rows04352_04384++screenA537900Rows04384_04416
theorem screenA537900Block04352_04416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04352 screenA537900Boundary04416 screenA537900Rows04352_04416 :=
  screenA537900Block04352_04384.append screenA537900Block04384_04416

def screenA537900Rows04416_04480 : List CellEndpoint := screenA537900Rows04416_04448++screenA537900Rows04448_04480
theorem screenA537900Block04416_04480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04416 screenA537900Boundary04480 screenA537900Rows04416_04480 :=
  screenA537900Block04416_04448.append screenA537900Block04448_04480

def screenA537900Rows04352_04480 : List CellEndpoint := screenA537900Rows04352_04416++screenA537900Rows04416_04480
theorem screenA537900Block04352_04480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04352 screenA537900Boundary04480 screenA537900Rows04352_04480 :=
  screenA537900Block04352_04416.append screenA537900Block04416_04480

def screenA537900Rows04480_04544 : List CellEndpoint := screenA537900Rows04480_04512++screenA537900Rows04512_04544
theorem screenA537900Block04480_04544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04480 screenA537900Boundary04544 screenA537900Rows04480_04544 :=
  screenA537900Block04480_04512.append screenA537900Block04512_04544

def screenA537900Rows04544_04608 : List CellEndpoint := screenA537900Rows04544_04576++screenA537900Rows04576_04608
theorem screenA537900Block04544_04608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04544 screenA537900Boundary04608 screenA537900Rows04544_04608 :=
  screenA537900Block04544_04576.append screenA537900Block04576_04608

def screenA537900Rows04480_04608 : List CellEndpoint := screenA537900Rows04480_04544++screenA537900Rows04544_04608
theorem screenA537900Block04480_04608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04480 screenA537900Boundary04608 screenA537900Rows04480_04608 :=
  screenA537900Block04480_04544.append screenA537900Block04544_04608

def screenA537900Rows04352_04608 : List CellEndpoint := screenA537900Rows04352_04480++screenA537900Rows04480_04608
theorem screenA537900Block04352_04608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04352 screenA537900Boundary04608 screenA537900Rows04352_04608 :=
  screenA537900Block04352_04480.append screenA537900Block04480_04608

def screenA537900Rows04096_04608 : List CellEndpoint := screenA537900Rows04096_04352++screenA537900Rows04352_04608
theorem screenA537900Block04096_04608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary04608 screenA537900Rows04096_04608 :=
  screenA537900Block04096_04352.append screenA537900Block04352_04608

end V8.RealModel.ScreenGrid
