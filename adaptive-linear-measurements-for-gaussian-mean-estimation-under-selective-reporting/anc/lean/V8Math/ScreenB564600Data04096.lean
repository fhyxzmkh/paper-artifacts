import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows04096_04128 : List CellEndpoint := [
  ⟨4177881,4421475⟩,
  ⟨4177770,4421370⟩,
  ⟨4177659,4421264⟩,
  ⟨4177548,4421159⟩,
  ⟨4177437,4421053⟩,
  ⟨4177326,4420948⟩,
  ⟨4177215,4420843⟩,
  ⟨4177104,4420737⟩,
  ⟨4176993,4420632⟩,
  ⟨4176883,4420527⟩,
  ⟨4176772,4420422⟩,
  ⟨4176661,4420316⟩,
  ⟨4176550,4420211⟩,
  ⟨4176439,4420106⟩,
  ⟨4176329,4420001⟩,
  ⟨4176218,4419896⟩,
  ⟨4176107,4419790⟩,
  ⟨4175997,4419685⟩,
  ⟨4175886,4419580⟩,
  ⟨4175775,4419475⟩,
  ⟨4175665,4419370⟩,
  ⟨4175554,4419265⟩,
  ⟨4175444,4419160⟩,
  ⟨4175333,4419055⟩,
  ⟨4175223,4418950⟩,
  ⟨4175112,4418845⟩,
  ⟨4175002,4418740⟩,
  ⟨4174891,4418636⟩,
  ⟨4174781,4418531⟩,
  ⟨4174671,4418426⟩,
  ⟨4174560,4418321⟩,
  ⟨4174450,4418216⟩
]

theorem screenB564600Block04096_04128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary04128 screenB564600Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4096 screenB564600Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04128_04160 : List CellEndpoint := [
  ⟨4174340,4418112⟩,
  ⟨4174229,4418007⟩,
  ⟨4174119,4417902⟩,
  ⟨4174009,4417798⟩,
  ⟨4173899,4417693⟩,
  ⟨4173788,4417588⟩,
  ⟨4173678,4417484⟩,
  ⟨4173568,4417379⟩,
  ⟨4173458,4417274⟩,
  ⟨4173348,4417170⟩,
  ⟨4173238,4417065⟩,
  ⟨4173128,4416961⟩,
  ⟨4173018,4416856⟩,
  ⟨4172908,4416752⟩,
  ⟨4172798,4416648⟩,
  ⟨4172688,4416543⟩,
  ⟨4172578,4416439⟩,
  ⟨4172468,4416334⟩,
  ⟨4172358,4416230⟩,
  ⟨4172248,4416126⟩,
  ⟨4172139,4416021⟩,
  ⟨4172029,4415917⟩,
  ⟨4171919,4415813⟩,
  ⟨4171809,4415709⟩,
  ⟨4171700,4415604⟩,
  ⟨4171590,4415500⟩,
  ⟨4171480,4415396⟩,
  ⟨4171371,4415292⟩,
  ⟨4171261,4415188⟩,
  ⟨4171151,4415084⟩,
  ⟨4171042,4414980⟩,
  ⟨4170932,4414876⟩
]

theorem screenB564600Block04128_04160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04128 screenB564600Boundary04160 screenB564600Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4128 screenB564600Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04160_04192 : List CellEndpoint := [
  ⟨4170823,4414772⟩,
  ⟨4170713,4414668⟩,
  ⟨4170604,4414564⟩,
  ⟨4170494,4414460⟩,
  ⟨4170385,4414356⟩,
  ⟨4170275,4414252⟩,
  ⟨4170166,4414148⟩,
  ⟨4170057,4414044⟩,
  ⟨4169947,4413940⟩,
  ⟨4169838,4413837⟩,
  ⟨4169729,4413733⟩,
  ⟨4169619,4413629⟩,
  ⟨4169510,4413525⟩,
  ⟨4169401,4413421⟩,
  ⟨4169292,4413318⟩,
  ⟨4169182,4413214⟩,
  ⟨4169073,4413110⟩,
  ⟨4168964,4413007⟩,
  ⟨4168855,4412903⟩,
  ⟨4168746,4412800⟩,
  ⟨4168637,4412696⟩,
  ⟨4168528,4412593⟩,
  ⟨4168419,4412489⟩,
  ⟨4168310,4412385⟩,
  ⟨4168201,4412282⟩,
  ⟨4168092,4412179⟩,
  ⟨4167983,4412075⟩,
  ⟨4167874,4411972⟩,
  ⟨4167765,4411868⟩,
  ⟨4167656,4411765⟩,
  ⟨4167548,4411662⟩,
  ⟨4167439,4411558⟩
]

theorem screenB564600Block04160_04192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04160 screenB564600Boundary04192 screenB564600Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4160 screenB564600Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04192_04224 : List CellEndpoint := [
  ⟨4167330,4411455⟩,
  ⟨4167221,4411352⟩,
  ⟨4167113,4411249⟩,
  ⟨4167004,4411145⟩,
  ⟨4166895,4411042⟩,
  ⟨4166786,4410939⟩,
  ⟨4166678,4410836⟩,
  ⟨4166569,4410733⟩,
  ⟨4166461,4410629⟩,
  ⟨4166352,4410526⟩,
  ⟨4166244,4410423⟩,
  ⟨4166135,4410320⟩,
  ⟨4166026,4410217⟩,
  ⟨4165918,4410114⟩,
  ⟨4165810,4410011⟩,
  ⟨4165701,4409908⟩,
  ⟨4165593,4409805⟩,
  ⟨4165484,4409702⟩,
  ⟨4165376,4409600⟩,
  ⟨4165268,4409497⟩,
  ⟨4165159,4409394⟩,
  ⟨4165051,4409291⟩,
  ⟨4164943,4409188⟩,
  ⟨4164834,4409085⟩,
  ⟨4164726,4408983⟩,
  ⟨4164618,4408880⟩,
  ⟨4164510,4408777⟩,
  ⟨4164402,4408674⟩,
  ⟨4164294,4408572⟩,
  ⟨4164185,4408469⟩,
  ⟨4164077,4408367⟩,
  ⟨4163969,4408264⟩
]

theorem screenB564600Block04192_04224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04192 screenB564600Boundary04224 screenB564600Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4192 screenB564600Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04224_04256 : List CellEndpoint := [
  ⟨4163861,4408161⟩,
  ⟨4163753,4408059⟩,
  ⟨4163645,4407956⟩,
  ⟨4163537,4407854⟩,
  ⟨4163429,4407751⟩,
  ⟨4163321,4407649⟩,
  ⟨4163214,4407546⟩,
  ⟨4163106,4407444⟩,
  ⟨4162998,4407341⟩,
  ⟨4162890,4407239⟩,
  ⟨4162782,4407137⟩,
  ⟨4162674,4407034⟩,
  ⟨4162567,4406932⟩,
  ⟨4162459,4406830⟩,
  ⟨4162351,4406727⟩,
  ⟨4162243,4406625⟩,
  ⟨4162136,4406523⟩,
  ⟨4162028,4406421⟩,
  ⟨4161921,4406319⟩,
  ⟨4161813,4406216⟩,
  ⟨4161705,4406114⟩,
  ⟨4161598,4406012⟩,
  ⟨4161490,4405910⟩,
  ⟨4161383,4405808⟩,
  ⟨4161275,4405706⟩,
  ⟨4161168,4405604⟩,
  ⟨4161060,4405502⟩,
  ⟨4160953,4405400⟩,
  ⟨4160846,4405298⟩,
  ⟨4160738,4405196⟩,
  ⟨4160631,4405094⟩,
  ⟨4160523,4404992⟩
]

theorem screenB564600Block04224_04256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04224 screenB564600Boundary04256 screenB564600Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4224 screenB564600Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04256_04288 : List CellEndpoint := [
  ⟨4160416,4404890⟩,
  ⟨4160309,4404788⟩,
  ⟨4160202,4404687⟩,
  ⟨4160094,4404585⟩,
  ⟨4159987,4404483⟩,
  ⟨4159880,4404381⟩,
  ⟨4159773,4404279⟩,
  ⟨4159666,4404178⟩,
  ⟨4159559,4404076⟩,
  ⟨4159451,4403974⟩,
  ⟨4159344,4403873⟩,
  ⟨4159237,4403771⟩,
  ⟨4159130,4403669⟩,
  ⟨4159023,4403568⟩,
  ⟨4158916,4403466⟩,
  ⟨4158809,4403365⟩,
  ⟨4158702,4403263⟩,
  ⟨4158595,4403162⟩,
  ⟨4158489,4403060⟩,
  ⟨4158382,4402959⟩,
  ⟨4158275,4402857⟩,
  ⟨4158168,4402756⟩,
  ⟨4158061,4402654⟩,
  ⟨4157954,4402553⟩,
  ⟨4157848,4402452⟩,
  ⟨4157741,4402350⟩,
  ⟨4157634,4402249⟩,
  ⟨4157527,4402148⟩,
  ⟨4157421,4402046⟩,
  ⟨4157314,4401945⟩,
  ⟨4157207,4401844⟩,
  ⟨4157101,4401743⟩
]

theorem screenB564600Block04256_04288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04256 screenB564600Boundary04288 screenB564600Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4256 screenB564600Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04288_04320 : List CellEndpoint := [
  ⟨4156994,4401642⟩,
  ⟨4156888,4401540⟩,
  ⟨4156781,4401439⟩,
  ⟨4156675,4401338⟩,
  ⟨4156568,4401237⟩,
  ⟨4156462,4401136⟩,
  ⟨4156355,4401035⟩,
  ⟨4156249,4400934⟩,
  ⟨4156142,4400833⟩,
  ⟨4156036,4400732⟩,
  ⟨4155930,4400631⟩,
  ⟨4155823,4400530⟩,
  ⟨4155717,4400429⟩,
  ⟨4155611,4400328⟩,
  ⟨4155504,4400227⟩,
  ⟨4155398,4400126⟩,
  ⟨4155292,4400025⟩,
  ⟨4155186,4399925⟩,
  ⟨4155080,4399824⟩,
  ⟨4154973,4399723⟩,
  ⟨4154867,4399622⟩,
  ⟨4154761,4399521⟩,
  ⟨4154655,4399421⟩,
  ⟨4154549,4399320⟩,
  ⟨4154443,4399219⟩,
  ⟨4154337,4399119⟩,
  ⟨4154231,4399018⟩,
  ⟨4154125,4398917⟩,
  ⟨4154019,4398817⟩,
  ⟨4153913,4398716⟩,
  ⟨4153807,4398616⟩,
  ⟨4153701,4398515⟩
]

theorem screenB564600Block04288_04320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04288 screenB564600Boundary04320 screenB564600Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4288 screenB564600Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04320_04352 : List CellEndpoint := [
  ⟨4153595,4398415⟩,
  ⟨4153489,4398314⟩,
  ⟨4153384,4398214⟩,
  ⟨4153278,4398113⟩,
  ⟨4153172,4398013⟩,
  ⟨4153066,4397913⟩,
  ⟨4152960,4397812⟩,
  ⟨4152855,4397712⟩,
  ⟨4152749,4397611⟩,
  ⟨4152643,4397511⟩,
  ⟨4152538,4397411⟩,
  ⟨4152432,4397311⟩,
  ⟨4152326,4397210⟩,
  ⟨4152221,4397110⟩,
  ⟨4152115,4397010⟩,
  ⟨4152010,4396910⟩,
  ⟨4151904,4396809⟩,
  ⟨4151799,4396709⟩,
  ⟨4151693,4396609⟩,
  ⟨4151588,4396509⟩,
  ⟨4151482,4396409⟩,
  ⟨4151377,4396309⟩,
  ⟨4151272,4396209⟩,
  ⟨4151166,4396109⟩,
  ⟨4151061,4396009⟩,
  ⟨4150955,4395909⟩,
  ⟨4150850,4395809⟩,
  ⟨4150745,4395709⟩,
  ⟨4150640,4395609⟩,
  ⟨4150534,4395509⟩,
  ⟨4150429,4395409⟩,
  ⟨4150324,4395309⟩
]

theorem screenB564600Block04320_04352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04320 screenB564600Boundary04352 screenB564600Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4320 screenB564600Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04352_04384 : List CellEndpoint := [
  ⟨4150219,4395210⟩,
  ⟨4150114,4395110⟩,
  ⟨4150009,4395010⟩,
  ⟨4149903,4394910⟩,
  ⟨4149798,4394811⟩,
  ⟨4149693,4394711⟩,
  ⟨4149588,4394611⟩,
  ⟨4149483,4394511⟩,
  ⟨4149378,4394412⟩,
  ⟨4149273,4394312⟩,
  ⟨4149168,4394212⟩,
  ⟨4149063,4394113⟩,
  ⟨4148958,4394013⟩,
  ⟨4148854,4393914⟩,
  ⟨4148749,4393814⟩,
  ⟨4148644,4393715⟩,
  ⟨4148539,4393615⟩,
  ⟨4148434,4393516⟩,
  ⟨4148329,4393416⟩,
  ⟨4148225,4393317⟩,
  ⟨4148120,4393217⟩,
  ⟨4148015,4393118⟩,
  ⟨4147910,4393019⟩,
  ⟨4147806,4392919⟩,
  ⟨4147701,4392820⟩,
  ⟨4147596,4392721⟩,
  ⟨4147492,4392621⟩,
  ⟨4147387,4392522⟩,
  ⟨4147283,4392423⟩,
  ⟨4147178,4392323⟩,
  ⟨4147074,4392224⟩,
  ⟨4146969,4392125⟩
]

theorem screenB564600Block04352_04384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04352 screenB564600Boundary04384 screenB564600Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4352 screenB564600Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04384_04416 : List CellEndpoint := [
  ⟨4146865,4392026⟩,
  ⟨4146760,4391927⟩,
  ⟨4146656,4391828⟩,
  ⟨4146551,4391728⟩,
  ⟨4146447,4391629⟩,
  ⟨4146343,4391530⟩,
  ⟨4146238,4391431⟩,
  ⟨4146134,4391332⟩,
  ⟨4146030,4391233⟩,
  ⟨4145925,4391134⟩,
  ⟨4145821,4391035⟩,
  ⟨4145717,4390936⟩,
  ⟨4145612,4390837⟩,
  ⟨4145508,4390739⟩,
  ⟨4145404,4390640⟩,
  ⟨4145300,4390541⟩,
  ⟨4145196,4390442⟩,
  ⟨4145092,4390343⟩,
  ⟨4144988,4390244⟩,
  ⟨4144883,4390146⟩,
  ⟨4144779,4390047⟩,
  ⟨4144675,4389948⟩,
  ⟨4144571,4389849⟩,
  ⟨4144467,4389751⟩,
  ⟨4144363,4389652⟩,
  ⟨4144259,4389553⟩,
  ⟨4144156,4389455⟩,
  ⟨4144052,4389356⟩,
  ⟨4143948,4389257⟩,
  ⟨4143844,4389159⟩,
  ⟨4143740,4389060⟩,
  ⟨4143636,4388962⟩
]

theorem screenB564600Block04384_04416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04384 screenB564600Boundary04416 screenB564600Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4384 screenB564600Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04416_04448 : List CellEndpoint := [
  ⟨4143532,4388863⟩,
  ⟨4143429,4388765⟩,
  ⟨4143325,4388666⟩,
  ⟨4143221,4388568⟩,
  ⟨4143117,4388469⟩,
  ⟨4143014,4388371⟩,
  ⟨4142910,4388273⟩,
  ⟨4142806,4388174⟩,
  ⟨4142703,4388076⟩,
  ⟨4142599,4387977⟩,
  ⟨4142496,4387879⟩,
  ⟨4142392,4387781⟩,
  ⟨4142288,4387683⟩,
  ⟨4142185,4387584⟩,
  ⟨4142081,4387486⟩,
  ⟨4141978,4387388⟩,
  ⟨4141874,4387290⟩,
  ⟨4141771,4387191⟩,
  ⟨4141668,4387093⟩,
  ⟨4141564,4386995⟩,
  ⟨4141461,4386897⟩,
  ⟨4141357,4386799⟩,
  ⟨4141254,4386701⟩,
  ⟨4141151,4386603⟩,
  ⟨4141047,4386505⟩,
  ⟨4140944,4386407⟩,
  ⟨4140841,4386309⟩,
  ⟨4140738,4386211⟩,
  ⟨4140634,4386113⟩,
  ⟨4140531,4386015⟩,
  ⟨4140428,4385917⟩,
  ⟨4140325,4385819⟩
]

theorem screenB564600Block04416_04448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04416 screenB564600Boundary04448 screenB564600Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4416 screenB564600Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04448_04480 : List CellEndpoint := [
  ⟨4140222,4385721⟩,
  ⟨4140119,4385623⟩,
  ⟨4140016,4385526⟩,
  ⟨4139913,4385428⟩,
  ⟨4139809,4385330⟩,
  ⟨4139706,4385232⟩,
  ⟨4139603,4385134⟩,
  ⟨4139500,4385037⟩,
  ⟨4139397,4384939⟩,
  ⟨4139295,4384841⟩,
  ⟨4139192,4384744⟩,
  ⟨4139089,4384646⟩,
  ⟨4138986,4384548⟩,
  ⟨4138883,4384451⟩,
  ⟨4138780,4384353⟩,
  ⟨4138677,4384256⟩,
  ⟨4138574,4384158⟩,
  ⟨4138472,4384060⟩,
  ⟨4138369,4383963⟩,
  ⟨4138266,4383865⟩,
  ⟨4138164,4383768⟩,
  ⟨4138061,4383671⟩,
  ⟨4137958,4383573⟩,
  ⟨4137855,4383476⟩,
  ⟨4137753,4383378⟩,
  ⟨4137650,4383281⟩,
  ⟨4137548,4383184⟩,
  ⟨4137445,4383086⟩,
  ⟨4137343,4382989⟩,
  ⟨4137240,4382892⟩,
  ⟨4137137,4382794⟩,
  ⟨4137035,4382697⟩
]

theorem screenB564600Block04448_04480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04448 screenB564600Boundary04480 screenB564600Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4448 screenB564600Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04480_04512 : List CellEndpoint := [
  ⟨4136933,4382600⟩,
  ⟨4136830,4382503⟩,
  ⟨4136728,4382405⟩,
  ⟨4136625,4382308⟩,
  ⟨4136523,4382211⟩,
  ⟨4136420,4382114⟩,
  ⟨4136318,4382017⟩,
  ⟨4136216,4381920⟩,
  ⟨4136114,4381823⟩,
  ⟨4136011,4381726⟩,
  ⟨4135909,4381629⟩,
  ⟨4135807,4381532⟩,
  ⟨4135704,4381435⟩,
  ⟨4135602,4381338⟩,
  ⟨4135500,4381241⟩,
  ⟨4135398,4381144⟩,
  ⟨4135296,4381047⟩,
  ⟨4135194,4380950⟩,
  ⟨4135092,4380853⟩,
  ⟨4134989,4380756⟩,
  ⟨4134887,4380659⟩,
  ⟨4134785,4380562⟩,
  ⟨4134683,4380466⟩,
  ⟨4134581,4380369⟩,
  ⟨4134479,4380272⟩,
  ⟨4134377,4380175⟩,
  ⟨4134276,4380079⟩,
  ⟨4134174,4379982⟩,
  ⟨4134072,4379885⟩,
  ⟨4133970,4379788⟩,
  ⟨4133868,4379692⟩,
  ⟨4133766,4379595⟩
]

theorem screenB564600Block04480_04512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04480 screenB564600Boundary04512 screenB564600Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4480 screenB564600Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04512_04544 : List CellEndpoint := [
  ⟨4133664,4379499⟩,
  ⟨4133563,4379402⟩,
  ⟨4133461,4379305⟩,
  ⟨4133359,4379209⟩,
  ⟨4133257,4379112⟩,
  ⟨4133156,4379016⟩,
  ⟨4133054,4378919⟩,
  ⟨4132952,4378823⟩,
  ⟨4132851,4378726⟩,
  ⟨4132749,4378630⟩,
  ⟨4132647,4378534⟩,
  ⟨4132546,4378437⟩,
  ⟨4132444,4378341⟩,
  ⟨4132343,4378244⟩,
  ⟨4132241,4378148⟩,
  ⟨4132139,4378052⟩,
  ⟨4132038,4377955⟩,
  ⟨4131937,4377859⟩,
  ⟨4131835,4377763⟩,
  ⟨4131734,4377667⟩,
  ⟨4131632,4377570⟩,
  ⟨4131531,4377474⟩,
  ⟨4131429,4377378⟩,
  ⟨4131328,4377282⟩,
  ⟨4131227,4377186⟩,
  ⟨4131125,4377090⟩,
  ⟨4131024,4376994⟩,
  ⟨4130923,4376897⟩,
  ⟨4130822,4376801⟩,
  ⟨4130720,4376705⟩,
  ⟨4130619,4376609⟩,
  ⟨4130518,4376513⟩
]

theorem screenB564600Block04512_04544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04512 screenB564600Boundary04544 screenB564600Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4512 screenB564600Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04544_04576 : List CellEndpoint := [
  ⟨4130417,4376417⟩,
  ⟨4130316,4376321⟩,
  ⟨4130215,4376225⟩,
  ⟨4130113,4376129⟩,
  ⟨4130012,4376034⟩,
  ⟨4129911,4375938⟩,
  ⟨4129810,4375842⟩,
  ⟨4129709,4375746⟩,
  ⟨4129608,4375650⟩,
  ⟨4129507,4375554⟩,
  ⟨4129406,4375458⟩,
  ⟨4129305,4375363⟩,
  ⟨4129204,4375267⟩,
  ⟨4129103,4375171⟩,
  ⟨4129003,4375075⟩,
  ⟨4128902,4374980⟩,
  ⟨4128801,4374884⟩,
  ⟨4128700,4374788⟩,
  ⟨4128599,4374693⟩,
  ⟨4128498,4374597⟩,
  ⟨4128398,4374501⟩,
  ⟨4128297,4374406⟩,
  ⟨4128196,4374310⟩,
  ⟨4128095,4374215⟩,
  ⟨4127995,4374119⟩,
  ⟨4127894,4374024⟩,
  ⟨4127793,4373928⟩,
  ⟨4127693,4373833⟩,
  ⟨4127592,4373737⟩,
  ⟨4127492,4373642⟩,
  ⟨4127391,4373546⟩,
  ⟨4127290,4373451⟩
]

theorem screenB564600Block04544_04576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04544 screenB564600Boundary04576 screenB564600Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4544 screenB564600Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04576_04608 : List CellEndpoint := [
  ⟨4127190,4373356⟩,
  ⟨4127089,4373260⟩,
  ⟨4126989,4373165⟩,
  ⟨4126888,4373070⟩,
  ⟨4126788,4372974⟩,
  ⟨4126687,4372879⟩,
  ⟨4126587,4372784⟩,
  ⟨4126487,4372688⟩,
  ⟨4126386,4372593⟩,
  ⟨4126286,4372498⟩,
  ⟨4126186,4372403⟩,
  ⟨4126085,4372308⟩,
  ⟨4125985,4372213⟩,
  ⟨4125885,4372117⟩,
  ⟨4125784,4372022⟩,
  ⟨4125684,4371927⟩,
  ⟨4125584,4371832⟩,
  ⟨4125484,4371737⟩,
  ⟨4125384,4371642⟩,
  ⟨4125283,4371547⟩,
  ⟨4125183,4371452⟩,
  ⟨4125083,4371357⟩,
  ⟨4124983,4371262⟩,
  ⟨4124883,4371167⟩,
  ⟨4124783,4371072⟩,
  ⟨4124683,4370977⟩,
  ⟨4124583,4370882⟩,
  ⟨4124483,4370787⟩,
  ⟨4124383,4370693⟩,
  ⟨4124283,4370598⟩,
  ⟨4124183,4370503⟩,
  ⟨4124083,4370408⟩
]

theorem screenB564600Block04576_04608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04576 screenB564600Boundary04608 screenB564600Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4576 screenB564600Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04608_04640 : List CellEndpoint := [
  ⟨4123983,4370313⟩,
  ⟨4123883,4370219⟩,
  ⟨4123783,4370124⟩,
  ⟨4123683,4370029⟩,
  ⟨4123584,4369934⟩,
  ⟨4123484,4369840⟩,
  ⟨4123384,4369745⟩,
  ⟨4123284,4369650⟩,
  ⟨4123185,4369556⟩,
  ⟨4123085,4369461⟩,
  ⟨4122985,4369367⟩,
  ⟨4122885,4369272⟩,
  ⟨4122786,4369177⟩,
  ⟨4122686,4369083⟩,
  ⟨4122586,4368988⟩,
  ⟨4122487,4368894⟩,
  ⟨4122387,4368799⟩,
  ⟨4122288,4368705⟩,
  ⟨4122188,4368611⟩,
  ⟨4122089,4368516⟩,
  ⟨4121989,4368422⟩,
  ⟨4121890,4368327⟩,
  ⟨4121790,4368233⟩,
  ⟨4121691,4368139⟩,
  ⟨4121591,4368044⟩,
  ⟨4121492,4367950⟩,
  ⟨4121392,4367856⟩,
  ⟨4121293,4367761⟩,
  ⟨4121194,4367667⟩,
  ⟨4121094,4367573⟩,
  ⟨4120995,4367479⟩,
  ⟨4120896,4367384⟩
]

theorem screenB564600Block04608_04640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04608 screenB564600Boundary04640 screenB564600Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4608 screenB564600Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04640_04672 : List CellEndpoint := [
  ⟨4120796,4367290⟩,
  ⟨4120697,4367196⟩,
  ⟨4120598,4367102⟩,
  ⟨4120499,4367008⟩,
  ⟨4120399,4366914⟩,
  ⟨4120300,4366820⟩,
  ⟨4120201,4366726⟩,
  ⟨4120102,4366631⟩,
  ⟨4120003,4366537⟩,
  ⟨4119904,4366443⟩,
  ⟨4119804,4366349⟩,
  ⟨4119705,4366255⟩,
  ⟨4119606,4366161⟩,
  ⟨4119507,4366068⟩,
  ⟨4119408,4365974⟩,
  ⟨4119309,4365880⟩,
  ⟨4119210,4365786⟩,
  ⟨4119111,4365692⟩,
  ⟨4119012,4365598⟩,
  ⟨4118913,4365504⟩,
  ⟨4118815,4365410⟩,
  ⟨4118716,4365317⟩,
  ⟨4118617,4365223⟩,
  ⟨4118518,4365129⟩,
  ⟨4118419,4365035⟩,
  ⟨4118320,4364942⟩,
  ⟨4118221,4364848⟩,
  ⟨4118123,4364754⟩,
  ⟨4118024,4364661⟩,
  ⟨4117925,4364567⟩,
  ⟨4117826,4364473⟩,
  ⟨4117728,4364380⟩
]

theorem screenB564600Block04640_04672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04640 screenB564600Boundary04672 screenB564600Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4640 screenB564600Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04672_04704 : List CellEndpoint := [
  ⟨4117629,4364286⟩,
  ⟨4117530,4364192⟩,
  ⟨4117432,4364099⟩,
  ⟨4117333,4364005⟩,
  ⟨4117235,4363912⟩,
  ⟨4117136,4363818⟩,
  ⟨4117037,4363725⟩,
  ⟨4116939,4363631⟩,
  ⟨4116840,4363538⟩,
  ⟨4116742,4363444⟩,
  ⟨4116643,4363351⟩,
  ⟨4116545,4363258⟩,
  ⟨4116446,4363164⟩,
  ⟨4116348,4363071⟩,
  ⟨4116250,4362978⟩,
  ⟨4116151,4362884⟩,
  ⟨4116053,4362791⟩,
  ⟨4115954,4362698⟩,
  ⟨4115856,4362604⟩,
  ⟨4115758,4362511⟩,
  ⟨4115660,4362418⟩,
  ⟨4115561,4362325⟩,
  ⟨4115463,4362231⟩,
  ⟨4115365,4362138⟩,
  ⟨4115266,4362045⟩,
  ⟨4115168,4361952⟩,
  ⟨4115070,4361859⟩,
  ⟨4114972,4361766⟩,
  ⟨4114874,4361673⟩,
  ⟨4114776,4361580⟩,
  ⟨4114678,4361486⟩,
  ⟨4114579,4361393⟩
]

theorem screenB564600Block04672_04704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04672 screenB564600Boundary04704 screenB564600Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4672 screenB564600Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04704_04736 : List CellEndpoint := [
  ⟨4114481,4361300⟩,
  ⟨4114383,4361207⟩,
  ⟨4114285,4361114⟩,
  ⟨4114187,4361021⟩,
  ⟨4114089,4360928⟩,
  ⟨4113991,4360836⟩,
  ⟨4113893,4360743⟩,
  ⟨4113795,4360650⟩,
  ⟨4113697,4360557⟩,
  ⟨4113600,4360464⟩,
  ⟨4113502,4360371⟩,
  ⟨4113404,4360278⟩,
  ⟨4113306,4360186⟩,
  ⟨4113208,4360093⟩,
  ⟨4113110,4360000⟩,
  ⟨4113012,4359907⟩,
  ⟨4112915,4359814⟩,
  ⟨4112817,4359722⟩,
  ⟨4112719,4359629⟩,
  ⟨4112621,4359536⟩,
  ⟨4112524,4359444⟩,
  ⟨4112426,4359351⟩,
  ⟨4112328,4359258⟩,
  ⟨4112231,4359166⟩,
  ⟨4112133,4359073⟩,
  ⟨4112036,4358981⟩,
  ⟨4111938,4358888⟩,
  ⟨4111840,4358796⟩,
  ⟨4111743,4358703⟩,
  ⟨4111645,4358611⟩,
  ⟨4111548,4358518⟩,
  ⟨4111450,4358426⟩
]

theorem screenB564600Block04704_04736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04704 screenB564600Boundary04736 screenB564600Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4704 screenB564600Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04736_04768 : List CellEndpoint := [
  ⟨4111353,4358333⟩,
  ⟨4111255,4358241⟩,
  ⟨4111158,4358148⟩,
  ⟨4111060,4358056⟩,
  ⟨4110963,4357964⟩,
  ⟨4110866,4357871⟩,
  ⟨4110768,4357779⟩,
  ⟨4110671,4357687⟩,
  ⟨4110574,4357594⟩,
  ⟨4110476,4357502⟩,
  ⟨4110379,4357410⟩,
  ⟨4110282,4357317⟩,
  ⟨4110184,4357225⟩,
  ⟨4110087,4357133⟩,
  ⟨4109990,4357041⟩,
  ⟨4109893,4356949⟩,
  ⟨4109796,4356856⟩,
  ⟨4109698,4356764⟩,
  ⟨4109601,4356672⟩,
  ⟨4109504,4356580⟩,
  ⟨4109407,4356488⟩,
  ⟨4109310,4356396⟩,
  ⟨4109213,4356304⟩,
  ⟨4109116,4356212⟩,
  ⟨4109019,4356120⟩,
  ⟨4108922,4356028⟩,
  ⟨4108825,4355936⟩,
  ⟨4108728,4355844⟩,
  ⟨4108631,4355752⟩,
  ⟨4108534,4355660⟩,
  ⟨4108437,4355568⟩,
  ⟨4108340,4355476⟩
]

theorem screenB564600Block04736_04768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04736 screenB564600Boundary04768 screenB564600Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4736 screenB564600Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04768_04800 : List CellEndpoint := [
  ⟨4108243,4355384⟩,
  ⟨4108146,4355292⟩,
  ⟨4108049,4355200⟩,
  ⟨4107953,4355109⟩,
  ⟨4107856,4355017⟩,
  ⟨4107759,4354925⟩,
  ⟨4107662,4354833⟩,
  ⟨4107565,4354741⟩,
  ⟨4107469,4354650⟩,
  ⟨4107372,4354558⟩,
  ⟨4107275,4354466⟩,
  ⟨4107178,4354374⟩,
  ⟨4107082,4354283⟩,
  ⟨4106985,4354191⟩,
  ⟨4106889,4354100⟩,
  ⟨4106792,4354008⟩,
  ⟨4106695,4353916⟩,
  ⟨4106599,4353825⟩,
  ⟨4106502,4353733⟩,
  ⟨4106406,4353642⟩,
  ⟨4106309,4353550⟩,
  ⟨4106213,4353459⟩,
  ⟨4106116,4353367⟩,
  ⟨4106020,4353276⟩,
  ⟨4105923,4353184⟩,
  ⟨4105827,4353093⟩,
  ⟨4105730,4353001⟩,
  ⟨4105634,4352910⟩,
  ⟨4105537,4352818⟩,
  ⟨4105441,4352727⟩,
  ⟨4105345,4352636⟩,
  ⟨4105248,4352544⟩
]

theorem screenB564600Block04768_04800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04768 screenB564600Boundary04800 screenB564600Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4768 screenB564600Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04800_04832 : List CellEndpoint := [
  ⟨4105152,4352453⟩,
  ⟨4105056,4352362⟩,
  ⟨4104960,4352270⟩,
  ⟨4104863,4352179⟩,
  ⟨4104767,4352088⟩,
  ⟨4104671,4351997⟩,
  ⟨4104575,4351905⟩,
  ⟨4104478,4351814⟩,
  ⟨4104382,4351723⟩,
  ⟨4104286,4351632⟩,
  ⟨4104190,4351541⟩,
  ⟨4104094,4351449⟩,
  ⟨4103998,4351358⟩,
  ⟨4103902,4351267⟩,
  ⟨4103806,4351176⟩,
  ⟨4103710,4351085⟩,
  ⟨4103614,4350994⟩,
  ⟨4103518,4350903⟩,
  ⟨4103422,4350812⟩,
  ⟨4103326,4350721⟩,
  ⟨4103230,4350630⟩,
  ⟨4103134,4350539⟩,
  ⟨4103038,4350448⟩,
  ⟨4102942,4350357⟩,
  ⟨4102846,4350266⟩,
  ⟨4102750,4350175⟩,
  ⟨4102654,4350084⟩,
  ⟨4102558,4349994⟩,
  ⟨4102463,4349903⟩,
  ⟨4102367,4349812⟩,
  ⟨4102271,4349721⟩,
  ⟨4102175,4349630⟩
]

theorem screenB564600Block04800_04832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04800 screenB564600Boundary04832 screenB564600Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4800 screenB564600Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04832_04864 : List CellEndpoint := [
  ⟨4102080,4349539⟩,
  ⟨4101984,4349449⟩,
  ⟨4101888,4349358⟩,
  ⟨4101792,4349267⟩,
  ⟨4101697,4349177⟩,
  ⟨4101601,4349086⟩,
  ⟨4101505,4348995⟩,
  ⟨4101410,4348904⟩,
  ⟨4101314,4348814⟩,
  ⟨4101219,4348723⟩,
  ⟨4101123,4348633⟩,
  ⟨4101028,4348542⟩,
  ⟨4100932,4348451⟩,
  ⟨4100837,4348361⟩,
  ⟨4100741,4348270⟩,
  ⟨4100646,4348180⟩,
  ⟨4100550,4348089⟩,
  ⟨4100455,4347999⟩,
  ⟨4100359,4347908⟩,
  ⟨4100264,4347818⟩,
  ⟨4100168,4347727⟩,
  ⟨4100073,4347637⟩,
  ⟨4099978,4347547⟩,
  ⟨4099882,4347456⟩,
  ⟨4099787,4347366⟩,
  ⟨4099692,4347275⟩,
  ⟨4099596,4347185⟩,
  ⟨4099501,4347095⟩,
  ⟨4099406,4347005⟩,
  ⟨4099311,4346914⟩,
  ⟨4099216,4346824⟩,
  ⟨4099120,4346734⟩
]

theorem screenB564600Block04832_04864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04832 screenB564600Boundary04864 screenB564600Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4832 screenB564600Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04864_04896 : List CellEndpoint := [
  ⟨4099025,4346643⟩,
  ⟨4098930,4346553⟩,
  ⟨4098835,4346463⟩,
  ⟨4098740,4346373⟩,
  ⟨4098645,4346283⟩,
  ⟨4098550,4346193⟩,
  ⟨4098454,4346102⟩,
  ⟨4098359,4346012⟩,
  ⟨4098264,4345922⟩,
  ⟨4098169,4345832⟩,
  ⟨4098074,4345742⟩,
  ⟨4097979,4345652⟩,
  ⟨4097884,4345562⟩,
  ⟨4097789,4345472⟩,
  ⟨4097695,4345382⟩,
  ⟨4097600,4345292⟩,
  ⟨4097505,4345202⟩,
  ⟨4097410,4345112⟩,
  ⟨4097315,4345022⟩,
  ⟨4097220,4344932⟩,
  ⟨4097125,4344842⟩,
  ⟨4097030,4344752⟩,
  ⟨4096936,4344662⟩,
  ⟨4096841,4344573⟩,
  ⟨4096746,4344483⟩,
  ⟨4096651,4344393⟩,
  ⟨4096557,4344303⟩,
  ⟨4096462,4344213⟩,
  ⟨4096367,4344124⟩,
  ⟨4096273,4344034⟩,
  ⟨4096178,4343944⟩,
  ⟨4096083,4343854⟩
]

theorem screenB564600Block04864_04896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04864 screenB564600Boundary04896 screenB564600Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4864 screenB564600Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04896_04928 : List CellEndpoint := [
  ⟨4095989,4343765⟩,
  ⟨4095894,4343675⟩,
  ⟨4095800,4343585⟩,
  ⟨4095705,4343496⟩,
  ⟨4095610,4343406⟩,
  ⟨4095516,4343316⟩,
  ⟨4095421,4343227⟩,
  ⟨4095327,4343137⟩,
  ⟨4095232,4343048⟩,
  ⟨4095138,4342958⟩,
  ⟨4095043,4342869⟩,
  ⟨4094949,4342779⟩,
  ⟨4094855,4342690⟩,
  ⟨4094760,4342600⟩,
  ⟨4094666,4342511⟩,
  ⟨4094572,4342421⟩,
  ⟨4094477,4342332⟩,
  ⟨4094383,4342242⟩,
  ⟨4094289,4342153⟩,
  ⟨4094194,4342063⟩,
  ⟨4094100,4341974⟩,
  ⟨4094006,4341885⟩,
  ⟨4093911,4341795⟩,
  ⟨4093817,4341706⟩,
  ⟨4093723,4341617⟩,
  ⟨4093629,4341528⟩,
  ⟨4093535,4341438⟩,
  ⟨4093441,4341349⟩,
  ⟨4093346,4341260⟩,
  ⟨4093252,4341171⟩,
  ⟨4093158,4341081⟩,
  ⟨4093064,4340992⟩
]

theorem screenB564600Block04896_04928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04896 screenB564600Boundary04928 screenB564600Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4896 screenB564600Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04928_04960 : List CellEndpoint := [
  ⟨4092970,4340903⟩,
  ⟨4092876,4340814⟩,
  ⟨4092782,4340725⟩,
  ⟨4092688,4340636⟩,
  ⟨4092594,4340546⟩,
  ⟨4092500,4340457⟩,
  ⟨4092406,4340368⟩,
  ⟨4092312,4340279⟩,
  ⟨4092218,4340190⟩,
  ⟨4092124,4340101⟩,
  ⟨4092030,4340012⟩,
  ⟨4091936,4339923⟩,
  ⟨4091843,4339834⟩,
  ⟨4091749,4339745⟩,
  ⟨4091655,4339656⟩,
  ⟨4091561,4339567⟩,
  ⟨4091467,4339478⟩,
  ⟨4091374,4339389⟩,
  ⟨4091280,4339301⟩,
  ⟨4091186,4339212⟩,
  ⟨4091092,4339123⟩,
  ⟨4090999,4339034⟩,
  ⟨4090905,4338945⟩,
  ⟨4090811,4338856⟩,
  ⟨4090718,4338768⟩,
  ⟨4090624,4338679⟩,
  ⟨4090530,4338590⟩,
  ⟨4090437,4338501⟩,
  ⟨4090343,4338413⟩,
  ⟨4090250,4338324⟩,
  ⟨4090156,4338235⟩,
  ⟨4090062,4338147⟩
]

theorem screenB564600Block04928_04960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04928 screenB564600Boundary04960 screenB564600Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4928 screenB564600Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04960_04992 : List CellEndpoint := [
  ⟨4089969,4338058⟩,
  ⟨4089875,4337969⟩,
  ⟨4089782,4337881⟩,
  ⟨4089688,4337792⟩,
  ⟨4089595,4337704⟩,
  ⟨4089502,4337615⟩,
  ⟨4089408,4337526⟩,
  ⟨4089315,4337438⟩,
  ⟨4089221,4337349⟩,
  ⟨4089128,4337261⟩,
  ⟨4089035,4337172⟩,
  ⟨4088941,4337084⟩,
  ⟨4088848,4336995⟩,
  ⟨4088755,4336907⟩,
  ⟨4088661,4336819⟩,
  ⟨4088568,4336730⟩,
  ⟨4088475,4336642⟩,
  ⟨4088382,4336553⟩,
  ⟨4088288,4336465⟩,
  ⟨4088195,4336377⟩,
  ⟨4088102,4336288⟩,
  ⟨4088009,4336200⟩,
  ⟨4087916,4336112⟩,
  ⟨4087822,4336023⟩,
  ⟨4087729,4335935⟩,
  ⟨4087636,4335847⟩,
  ⟨4087543,4335759⟩,
  ⟨4087450,4335671⟩,
  ⟨4087357,4335582⟩,
  ⟨4087264,4335494⟩,
  ⟨4087171,4335406⟩,
  ⟨4087078,4335318⟩
]

theorem screenB564600Block04960_04992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04960 screenB564600Boundary04992 screenB564600Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4960 screenB564600Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04992_05024 : List CellEndpoint := [
  ⟨4086985,4335230⟩,
  ⟨4086892,4335142⟩,
  ⟨4086799,4335053⟩,
  ⟨4086706,4334965⟩,
  ⟨4086613,4334877⟩,
  ⟨4086520,4334789⟩,
  ⟨4086427,4334701⟩,
  ⟨4086335,4334613⟩,
  ⟨4086242,4334525⟩,
  ⟨4086149,4334437⟩,
  ⟨4086056,4334349⟩,
  ⟨4085963,4334261⟩,
  ⟨4085870,4334173⟩,
  ⟨4085778,4334085⟩,
  ⟨4085685,4333997⟩,
  ⟨4085592,4333910⟩,
  ⟨4085500,4333822⟩,
  ⟨4085407,4333734⟩,
  ⟨4085314,4333646⟩,
  ⟨4085221,4333558⟩,
  ⟨4085129,4333470⟩,
  ⟨4085036,4333383⟩,
  ⟨4084944,4333295⟩,
  ⟨4084851,4333207⟩,
  ⟨4084758,4333119⟩,
  ⟨4084666,4333031⟩,
  ⟨4084573,4332944⟩,
  ⟨4084481,4332856⟩,
  ⟨4084388,4332768⟩,
  ⟨4084296,4332681⟩,
  ⟨4084203,4332593⟩,
  ⟨4084111,4332505⟩
]

theorem screenB564600Block04992_05024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04992 screenB564600Boundary05024 screenB564600Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4992 screenB564600Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05024_05056 : List CellEndpoint := [
  ⟨4084018,4332418⟩,
  ⟨4083926,4332330⟩,
  ⟨4083833,4332243⟩,
  ⟨4083741,4332155⟩,
  ⟨4083649,4332067⟩,
  ⟨4083556,4331980⟩,
  ⟨4083464,4331892⟩,
  ⟨4083372,4331805⟩,
  ⟨4083279,4331717⟩,
  ⟨4083187,4331630⟩,
  ⟨4083095,4331542⟩,
  ⟨4083002,4331455⟩,
  ⟨4082910,4331367⟩,
  ⟨4082818,4331280⟩,
  ⟨4082726,4331193⟩,
  ⟨4082633,4331105⟩,
  ⟨4082541,4331018⟩,
  ⟨4082449,4330931⟩,
  ⟨4082357,4330843⟩,
  ⟨4082265,4330756⟩,
  ⟨4082173,4330669⟩,
  ⟨4082080,4330581⟩,
  ⟨4081988,4330494⟩,
  ⟨4081896,4330407⟩,
  ⟨4081804,4330319⟩,
  ⟨4081712,4330232⟩,
  ⟨4081620,4330145⟩,
  ⟨4081528,4330058⟩,
  ⟨4081436,4329971⟩,
  ⟨4081344,4329883⟩,
  ⟨4081252,4329796⟩,
  ⟨4081160,4329709⟩
]

theorem screenB564600Block05024_05056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05024 screenB564600Boundary05056 screenB564600Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5024 screenB564600Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05056_05088 : List CellEndpoint := [
  ⟨4081068,4329622⟩,
  ⟨4080976,4329535⟩,
  ⟨4080885,4329448⟩,
  ⟨4080793,4329361⟩,
  ⟨4080701,4329274⟩,
  ⟨4080609,4329187⟩,
  ⟨4080517,4329100⟩,
  ⟨4080425,4329013⟩,
  ⟨4080333,4328926⟩,
  ⟨4080242,4328839⟩,
  ⟨4080150,4328752⟩,
  ⟨4080058,4328665⟩,
  ⟨4079966,4328578⟩,
  ⟨4079875,4328491⟩,
  ⟨4079783,4328404⟩,
  ⟨4079691,4328317⟩,
  ⟨4079600,4328230⟩,
  ⟨4079508,4328143⟩,
  ⟨4079416,4328056⟩,
  ⟨4079325,4327970⟩,
  ⟨4079233,4327883⟩,
  ⟨4079142,4327796⟩,
  ⟨4079050,4327709⟩,
  ⟨4078958,4327623⟩,
  ⟨4078867,4327536⟩,
  ⟨4078775,4327449⟩,
  ⟨4078684,4327362⟩,
  ⟨4078592,4327276⟩,
  ⟨4078501,4327189⟩,
  ⟨4078409,4327102⟩,
  ⟨4078318,4327016⟩,
  ⟨4078227,4326929⟩
]

theorem screenB564600Block05056_05088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05056 screenB564600Boundary05088 screenB564600Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5056 screenB564600Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05088_05120 : List CellEndpoint := [
  ⟨4078135,4326842⟩,
  ⟨4078044,4326756⟩,
  ⟨4077952,4326669⟩,
  ⟨4077861,4326583⟩,
  ⟨4077770,4326496⟩,
  ⟨4077678,4326409⟩,
  ⟨4077587,4326323⟩,
  ⟨4077496,4326236⟩,
  ⟨4077404,4326150⟩,
  ⟨4077313,4326063⟩,
  ⟨4077222,4325977⟩,
  ⟨4077131,4325890⟩,
  ⟨4077039,4325804⟩,
  ⟨4076948,4325718⟩,
  ⟨4076857,4325631⟩,
  ⟨4076766,4325545⟩,
  ⟨4076675,4325458⟩,
  ⟨4076584,4325372⟩,
  ⟨4076492,4325286⟩,
  ⟨4076401,4325199⟩,
  ⟨4076310,4325113⟩,
  ⟨4076219,4325027⟩,
  ⟨4076128,4324940⟩,
  ⟨4076037,4324854⟩,
  ⟨4075946,4324768⟩,
  ⟨4075855,4324682⟩,
  ⟨4075764,4324595⟩,
  ⟨4075673,4324509⟩,
  ⟨4075582,4324423⟩,
  ⟨4075491,4324337⟩,
  ⟨4075400,4324251⟩,
  ⟨4075309,4324165⟩
]

theorem screenB564600Block05088_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05088 screenB564600Boundary05120 screenB564600Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5088 screenB564600Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04096_04160 : List CellEndpoint := screenB564600Rows04096_04128++screenB564600Rows04128_04160
theorem screenB564600Block04096_04160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary04160 screenB564600Rows04096_04160 :=
  screenB564600Block04096_04128.append screenB564600Block04128_04160

def screenB564600Rows04160_04224 : List CellEndpoint := screenB564600Rows04160_04192++screenB564600Rows04192_04224
theorem screenB564600Block04160_04224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04160 screenB564600Boundary04224 screenB564600Rows04160_04224 :=
  screenB564600Block04160_04192.append screenB564600Block04192_04224

def screenB564600Rows04096_04224 : List CellEndpoint := screenB564600Rows04096_04160++screenB564600Rows04160_04224
theorem screenB564600Block04096_04224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary04224 screenB564600Rows04096_04224 :=
  screenB564600Block04096_04160.append screenB564600Block04160_04224

def screenB564600Rows04224_04288 : List CellEndpoint := screenB564600Rows04224_04256++screenB564600Rows04256_04288
theorem screenB564600Block04224_04288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04224 screenB564600Boundary04288 screenB564600Rows04224_04288 :=
  screenB564600Block04224_04256.append screenB564600Block04256_04288

def screenB564600Rows04288_04352 : List CellEndpoint := screenB564600Rows04288_04320++screenB564600Rows04320_04352
theorem screenB564600Block04288_04352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04288 screenB564600Boundary04352 screenB564600Rows04288_04352 :=
  screenB564600Block04288_04320.append screenB564600Block04320_04352

def screenB564600Rows04224_04352 : List CellEndpoint := screenB564600Rows04224_04288++screenB564600Rows04288_04352
theorem screenB564600Block04224_04352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04224 screenB564600Boundary04352 screenB564600Rows04224_04352 :=
  screenB564600Block04224_04288.append screenB564600Block04288_04352

def screenB564600Rows04096_04352 : List CellEndpoint := screenB564600Rows04096_04224++screenB564600Rows04224_04352
theorem screenB564600Block04096_04352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary04352 screenB564600Rows04096_04352 :=
  screenB564600Block04096_04224.append screenB564600Block04224_04352

def screenB564600Rows04352_04416 : List CellEndpoint := screenB564600Rows04352_04384++screenB564600Rows04384_04416
theorem screenB564600Block04352_04416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04352 screenB564600Boundary04416 screenB564600Rows04352_04416 :=
  screenB564600Block04352_04384.append screenB564600Block04384_04416

def screenB564600Rows04416_04480 : List CellEndpoint := screenB564600Rows04416_04448++screenB564600Rows04448_04480
theorem screenB564600Block04416_04480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04416 screenB564600Boundary04480 screenB564600Rows04416_04480 :=
  screenB564600Block04416_04448.append screenB564600Block04448_04480

def screenB564600Rows04352_04480 : List CellEndpoint := screenB564600Rows04352_04416++screenB564600Rows04416_04480
theorem screenB564600Block04352_04480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04352 screenB564600Boundary04480 screenB564600Rows04352_04480 :=
  screenB564600Block04352_04416.append screenB564600Block04416_04480

def screenB564600Rows04480_04544 : List CellEndpoint := screenB564600Rows04480_04512++screenB564600Rows04512_04544
theorem screenB564600Block04480_04544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04480 screenB564600Boundary04544 screenB564600Rows04480_04544 :=
  screenB564600Block04480_04512.append screenB564600Block04512_04544

def screenB564600Rows04544_04608 : List CellEndpoint := screenB564600Rows04544_04576++screenB564600Rows04576_04608
theorem screenB564600Block04544_04608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04544 screenB564600Boundary04608 screenB564600Rows04544_04608 :=
  screenB564600Block04544_04576.append screenB564600Block04576_04608

def screenB564600Rows04480_04608 : List CellEndpoint := screenB564600Rows04480_04544++screenB564600Rows04544_04608
theorem screenB564600Block04480_04608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04480 screenB564600Boundary04608 screenB564600Rows04480_04608 :=
  screenB564600Block04480_04544.append screenB564600Block04544_04608

def screenB564600Rows04352_04608 : List CellEndpoint := screenB564600Rows04352_04480++screenB564600Rows04480_04608
theorem screenB564600Block04352_04608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04352 screenB564600Boundary04608 screenB564600Rows04352_04608 :=
  screenB564600Block04352_04480.append screenB564600Block04480_04608

def screenB564600Rows04096_04608 : List CellEndpoint := screenB564600Rows04096_04352++screenB564600Rows04352_04608
theorem screenB564600Block04096_04608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary04608 screenB564600Rows04096_04608 :=
  screenB564600Block04096_04352.append screenB564600Block04352_04608

def screenB564600Rows04608_04672 : List CellEndpoint := screenB564600Rows04608_04640++screenB564600Rows04640_04672
theorem screenB564600Block04608_04672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04608 screenB564600Boundary04672 screenB564600Rows04608_04672 :=
  screenB564600Block04608_04640.append screenB564600Block04640_04672

def screenB564600Rows04672_04736 : List CellEndpoint := screenB564600Rows04672_04704++screenB564600Rows04704_04736
theorem screenB564600Block04672_04736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04672 screenB564600Boundary04736 screenB564600Rows04672_04736 :=
  screenB564600Block04672_04704.append screenB564600Block04704_04736

def screenB564600Rows04608_04736 : List CellEndpoint := screenB564600Rows04608_04672++screenB564600Rows04672_04736
theorem screenB564600Block04608_04736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04608 screenB564600Boundary04736 screenB564600Rows04608_04736 :=
  screenB564600Block04608_04672.append screenB564600Block04672_04736

def screenB564600Rows04736_04800 : List CellEndpoint := screenB564600Rows04736_04768++screenB564600Rows04768_04800
theorem screenB564600Block04736_04800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04736 screenB564600Boundary04800 screenB564600Rows04736_04800 :=
  screenB564600Block04736_04768.append screenB564600Block04768_04800

def screenB564600Rows04800_04864 : List CellEndpoint := screenB564600Rows04800_04832++screenB564600Rows04832_04864
theorem screenB564600Block04800_04864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04800 screenB564600Boundary04864 screenB564600Rows04800_04864 :=
  screenB564600Block04800_04832.append screenB564600Block04832_04864

def screenB564600Rows04736_04864 : List CellEndpoint := screenB564600Rows04736_04800++screenB564600Rows04800_04864
theorem screenB564600Block04736_04864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04736 screenB564600Boundary04864 screenB564600Rows04736_04864 :=
  screenB564600Block04736_04800.append screenB564600Block04800_04864

def screenB564600Rows04608_04864 : List CellEndpoint := screenB564600Rows04608_04736++screenB564600Rows04736_04864
theorem screenB564600Block04608_04864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04608 screenB564600Boundary04864 screenB564600Rows04608_04864 :=
  screenB564600Block04608_04736.append screenB564600Block04736_04864

def screenB564600Rows04864_04928 : List CellEndpoint := screenB564600Rows04864_04896++screenB564600Rows04896_04928
theorem screenB564600Block04864_04928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04864 screenB564600Boundary04928 screenB564600Rows04864_04928 :=
  screenB564600Block04864_04896.append screenB564600Block04896_04928

def screenB564600Rows04928_04992 : List CellEndpoint := screenB564600Rows04928_04960++screenB564600Rows04960_04992
theorem screenB564600Block04928_04992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04928 screenB564600Boundary04992 screenB564600Rows04928_04992 :=
  screenB564600Block04928_04960.append screenB564600Block04960_04992

def screenB564600Rows04864_04992 : List CellEndpoint := screenB564600Rows04864_04928++screenB564600Rows04928_04992
theorem screenB564600Block04864_04992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04864 screenB564600Boundary04992 screenB564600Rows04864_04992 :=
  screenB564600Block04864_04928.append screenB564600Block04928_04992

def screenB564600Rows04992_05056 : List CellEndpoint := screenB564600Rows04992_05024++screenB564600Rows05024_05056
theorem screenB564600Block04992_05056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04992 screenB564600Boundary05056 screenB564600Rows04992_05056 :=
  screenB564600Block04992_05024.append screenB564600Block05024_05056

def screenB564600Rows05056_05120 : List CellEndpoint := screenB564600Rows05056_05088++screenB564600Rows05088_05120
theorem screenB564600Block05056_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05056 screenB564600Boundary05120 screenB564600Rows05056_05120 :=
  screenB564600Block05056_05088.append screenB564600Block05088_05120

def screenB564600Rows04992_05120 : List CellEndpoint := screenB564600Rows04992_05056++screenB564600Rows05056_05120
theorem screenB564600Block04992_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04992 screenB564600Boundary05120 screenB564600Rows04992_05120 :=
  screenB564600Block04992_05056.append screenB564600Block05056_05120

def screenB564600Rows04864_05120 : List CellEndpoint := screenB564600Rows04864_04992++screenB564600Rows04992_05120
theorem screenB564600Block04864_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04864 screenB564600Boundary05120 screenB564600Rows04864_05120 :=
  screenB564600Block04864_04992.append screenB564600Block04992_05120

def screenB564600Rows04608_05120 : List CellEndpoint := screenB564600Rows04608_04864++screenB564600Rows04864_05120
theorem screenB564600Block04608_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04608 screenB564600Boundary05120 screenB564600Rows04608_05120 :=
  screenB564600Block04608_04864.append screenB564600Block04864_05120

def screenB564600Rows04096_05120 : List CellEndpoint := screenB564600Rows04096_04608++screenB564600Rows04608_05120
theorem screenB564600Block04096_05120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary05120 screenB564600Rows04096_05120 :=
  screenB564600Block04096_04608.append screenB564600Block04608_05120

end V8.RealModel.ScreenGrid
