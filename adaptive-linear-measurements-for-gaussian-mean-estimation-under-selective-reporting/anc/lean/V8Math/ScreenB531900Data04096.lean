import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows04096_04128 : List CellEndpoint := [
  ⟨4164160,4408448⟩,
  ⟨4164049,4408342⟩,
  ⟨4163937,4408237⟩,
  ⟨4163826,4408131⟩,
  ⟨4163715,4408025⟩,
  ⟨4163604,4407920⟩,
  ⟨4163492,4407814⟩,
  ⟨4163381,4407708⟩,
  ⟨4163270,4407603⟩,
  ⟨4163159,4407497⟩,
  ⟨4163047,4407392⟩,
  ⟨4162936,4407286⟩,
  ⟨4162825,4407181⟩,
  ⟨4162714,4407075⟩,
  ⟨4162603,4406970⟩,
  ⟨4162492,4406864⟩,
  ⟨4162381,4406759⟩,
  ⟨4162270,4406654⟩,
  ⟨4162159,4406548⟩,
  ⟨4162048,4406443⟩,
  ⟨4161937,4406338⟩,
  ⟨4161826,4406232⟩,
  ⟨4161715,4406127⟩,
  ⟨4161605,4406022⟩,
  ⟨4161494,4405916⟩,
  ⟨4161383,4405811⟩,
  ⟨4161272,4405706⟩,
  ⟨4161161,4405601⟩,
  ⟨4161051,4405496⟩,
  ⟨4160940,4405391⟩,
  ⟨4160829,4405286⟩,
  ⟨4160719,4405181⟩
]

theorem screenB531900Block04096_04128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary04128 screenB531900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4096 screenB531900Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04128_04160 : List CellEndpoint := [
  ⟨4160608,4405076⟩,
  ⟨4160497,4404971⟩,
  ⟨4160387,4404866⟩,
  ⟨4160276,4404761⟩,
  ⟨4160166,4404656⟩,
  ⟨4160055,4404551⟩,
  ⟨4159945,4404446⟩,
  ⟨4159834,4404341⟩,
  ⟨4159724,4404236⟩,
  ⟨4159613,4404131⟩,
  ⟨4159503,4404026⟩,
  ⟨4159393,4403922⟩,
  ⟨4159282,4403817⟩,
  ⟨4159172,4403712⟩,
  ⟨4159062,4403607⟩,
  ⟨4158951,4403503⟩,
  ⟨4158841,4403398⟩,
  ⟨4158731,4403293⟩,
  ⟨4158621,4403189⟩,
  ⟨4158511,4403084⟩,
  ⟨4158400,4402980⟩,
  ⟨4158290,4402875⟩,
  ⟨4158180,4402771⟩,
  ⟨4158070,4402666⟩,
  ⟨4157960,4402562⟩,
  ⟨4157850,4402457⟩,
  ⟨4157740,4402353⟩,
  ⟨4157630,4402248⟩,
  ⟨4157520,4402144⟩,
  ⟨4157410,4402039⟩,
  ⟨4157300,4401935⟩,
  ⟨4157190,4401831⟩
]

theorem screenB531900Block04128_04160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04128 screenB531900Boundary04160 screenB531900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4128 screenB531900Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04160_04192 : List CellEndpoint := [
  ⟨4157081,4401727⟩,
  ⟨4156971,4401622⟩,
  ⟨4156861,4401518⟩,
  ⟨4156751,4401414⟩,
  ⟨4156641,4401310⟩,
  ⟨4156532,4401205⟩,
  ⟨4156422,4401101⟩,
  ⟨4156312,4400997⟩,
  ⟨4156202,4400893⟩,
  ⟨4156093,4400789⟩,
  ⟨4155983,4400685⟩,
  ⟨4155874,4400581⟩,
  ⟨4155764,4400477⟩,
  ⟨4155654,4400373⟩,
  ⟨4155545,4400269⟩,
  ⟨4155435,4400165⟩,
  ⟨4155326,4400061⟩,
  ⟨4155216,4399957⟩,
  ⟨4155107,4399853⟩,
  ⟨4154998,4399749⟩,
  ⟨4154888,4399645⟩,
  ⟨4154779,4399541⟩,
  ⟨4154670,4399438⟩,
  ⟨4154560,4399334⟩,
  ⟨4154451,4399230⟩,
  ⟨4154342,4399126⟩,
  ⟨4154232,4399023⟩,
  ⟨4154123,4398919⟩,
  ⟨4154014,4398815⟩,
  ⟨4153905,4398712⟩,
  ⟨4153796,4398608⟩,
  ⟨4153686,4398504⟩
]

theorem screenB531900Block04160_04192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04160 screenB531900Boundary04192 screenB531900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4160 screenB531900Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04192_04224 : List CellEndpoint := [
  ⟨4153577,4398401⟩,
  ⟨4153468,4398297⟩,
  ⟨4153359,4398194⟩,
  ⟨4153250,4398090⟩,
  ⟨4153141,4397987⟩,
  ⟨4153032,4397883⟩,
  ⟨4152923,4397780⟩,
  ⟨4152814,4397676⟩,
  ⟨4152705,4397573⟩,
  ⟨4152596,4397470⟩,
  ⟨4152488,4397366⟩,
  ⟨4152379,4397263⟩,
  ⟨4152270,4397160⟩,
  ⟨4152161,4397056⟩,
  ⟨4152052,4396953⟩,
  ⟨4151944,4396850⟩,
  ⟨4151835,4396747⟩,
  ⟨4151726,4396643⟩,
  ⟨4151617,4396540⟩,
  ⟨4151509,4396437⟩,
  ⟨4151400,4396334⟩,
  ⟨4151291,4396231⟩,
  ⟨4151183,4396128⟩,
  ⟨4151074,4396025⟩,
  ⟨4150966,4395922⟩,
  ⟨4150857,4395819⟩,
  ⟨4150749,4395716⟩,
  ⟨4150640,4395613⟩,
  ⟨4150532,4395510⟩,
  ⟨4150423,4395407⟩,
  ⟨4150315,4395304⟩,
  ⟨4150207,4395201⟩
]

theorem screenB531900Block04192_04224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04192 screenB531900Boundary04224 screenB531900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4192 screenB531900Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04224_04256 : List CellEndpoint := [
  ⟨4150098,4395098⟩,
  ⟨4149990,4394995⟩,
  ⟨4149882,4394893⟩,
  ⟨4149773,4394790⟩,
  ⟨4149665,4394687⟩,
  ⟨4149557,4394584⟩,
  ⟨4149449,4394481⟩,
  ⟨4149340,4394379⟩,
  ⟨4149232,4394276⟩,
  ⟨4149124,4394173⟩,
  ⟨4149016,4394071⟩,
  ⟨4148908,4393968⟩,
  ⟨4148800,4393866⟩,
  ⟨4148692,4393763⟩,
  ⟨4148584,4393660⟩,
  ⟨4148476,4393558⟩,
  ⟨4148368,4393455⟩,
  ⟨4148260,4393353⟩,
  ⟨4148152,4393250⟩,
  ⟨4148044,4393148⟩,
  ⟨4147936,4393046⟩,
  ⟨4147828,4392943⟩,
  ⟨4147720,4392841⟩,
  ⟨4147612,4392738⟩,
  ⟨4147504,4392636⟩,
  ⟨4147397,4392534⟩,
  ⟨4147289,4392432⟩,
  ⟨4147181,4392329⟩,
  ⟨4147073,4392227⟩,
  ⟨4146966,4392125⟩,
  ⟨4146858,4392023⟩,
  ⟨4146750,4391920⟩
]

theorem screenB531900Block04224_04256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04224 screenB531900Boundary04256 screenB531900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4224 screenB531900Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04256_04288 : List CellEndpoint := [
  ⟨4146643,4391818⟩,
  ⟨4146535,4391716⟩,
  ⟨4146427,4391614⟩,
  ⟨4146320,4391512⟩,
  ⟨4146212,4391410⟩,
  ⟨4146105,4391308⟩,
  ⟨4145997,4391206⟩,
  ⟨4145890,4391104⟩,
  ⟨4145782,4391002⟩,
  ⟨4145675,4390900⟩,
  ⟨4145568,4390798⟩,
  ⟨4145460,4390696⟩,
  ⟨4145353,4390594⟩,
  ⟨4145246,4390492⟩,
  ⟨4145138,4390390⟩,
  ⟨4145031,4390288⟩,
  ⟨4144924,4390187⟩,
  ⟨4144816,4390085⟩,
  ⟨4144709,4389983⟩,
  ⟨4144602,4389881⟩,
  ⟨4144495,4389780⟩,
  ⟨4144388,4389678⟩,
  ⟨4144281,4389576⟩,
  ⟨4144173,4389475⟩,
  ⟨4144066,4389373⟩,
  ⟨4143959,4389271⟩,
  ⟨4143852,4389170⟩,
  ⟨4143745,4389068⟩,
  ⟨4143638,4388967⟩,
  ⟨4143531,4388865⟩,
  ⟨4143424,4388764⟩,
  ⟨4143317,4388662⟩
]

theorem screenB531900Block04256_04288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04256 screenB531900Boundary04288 screenB531900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4256 screenB531900Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04288_04320 : List CellEndpoint := [
  ⟨4143210,4388561⟩,
  ⟨4143104,4388459⟩,
  ⟨4142997,4388358⟩,
  ⟨4142890,4388256⟩,
  ⟨4142783,4388155⟩,
  ⟨4142676,4388054⟩,
  ⟨4142569,4387952⟩,
  ⟨4142463,4387851⟩,
  ⟨4142356,4387750⟩,
  ⟨4142249,4387648⟩,
  ⟨4142143,4387547⟩,
  ⟨4142036,4387446⟩,
  ⟨4141929,4387345⟩,
  ⟨4141823,4387244⟩,
  ⟨4141716,4387142⟩,
  ⟨4141609,4387041⟩,
  ⟨4141503,4386940⟩,
  ⟨4141396,4386839⟩,
  ⟨4141290,4386738⟩,
  ⟨4141183,4386637⟩,
  ⟨4141077,4386536⟩,
  ⟨4140970,4386435⟩,
  ⟨4140864,4386334⟩,
  ⟨4140758,4386233⟩,
  ⟨4140651,4386132⟩,
  ⟨4140545,4386031⟩,
  ⟨4140439,4385930⟩,
  ⟨4140332,4385829⟩,
  ⟨4140226,4385728⟩,
  ⟨4140120,4385627⟩,
  ⟨4140013,4385527⟩,
  ⟨4139907,4385426⟩
]

theorem screenB531900Block04288_04320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04288 screenB531900Boundary04320 screenB531900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4288 screenB531900Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04320_04352 : List CellEndpoint := [
  ⟨4139801,4385325⟩,
  ⟨4139695,4385224⟩,
  ⟨4139589,4385124⟩,
  ⟨4139483,4385023⟩,
  ⟨4139377,4384922⟩,
  ⟨4139270,4384821⟩,
  ⟨4139164,4384721⟩,
  ⟨4139058,4384620⟩,
  ⟨4138952,4384520⟩,
  ⟨4138846,4384419⟩,
  ⟨4138740,4384318⟩,
  ⟨4138634,4384218⟩,
  ⟨4138528,4384117⟩,
  ⟨4138423,4384017⟩,
  ⟨4138317,4383916⟩,
  ⟨4138211,4383816⟩,
  ⟨4138105,4383715⟩,
  ⟨4137999,4383615⟩,
  ⟨4137893,4383515⟩,
  ⟨4137788,4383414⟩,
  ⟨4137682,4383314⟩,
  ⟨4137576,4383213⟩,
  ⟨4137470,4383113⟩,
  ⟨4137365,4383013⟩,
  ⟨4137259,4382913⟩,
  ⟨4137153,4382812⟩,
  ⟨4137048,4382712⟩,
  ⟨4136942,4382612⟩,
  ⟨4136837,4382512⟩,
  ⟨4136731,4382412⟩,
  ⟨4136625,4382311⟩,
  ⟨4136520,4382211⟩
]

theorem screenB531900Block04320_04352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04320 screenB531900Boundary04352 screenB531900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4320 screenB531900Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04352_04384 : List CellEndpoint := [
  ⟨4136414,4382111⟩,
  ⟨4136309,4382011⟩,
  ⟨4136203,4381911⟩,
  ⟨4136098,4381811⟩,
  ⟨4135993,4381711⟩,
  ⟨4135887,4381611⟩,
  ⟨4135782,4381511⟩,
  ⟨4135677,4381411⟩,
  ⟨4135571,4381311⟩,
  ⟨4135466,4381211⟩,
  ⟨4135361,4381111⟩,
  ⟨4135255,4381011⟩,
  ⟨4135150,4380911⟩,
  ⟨4135045,4380812⟩,
  ⟨4134940,4380712⟩,
  ⟨4134835,4380612⟩,
  ⟨4134729,4380512⟩,
  ⟨4134624,4380412⟩,
  ⟨4134519,4380313⟩,
  ⟨4134414,4380213⟩,
  ⟨4134309,4380113⟩,
  ⟨4134204,4380014⟩,
  ⟨4134099,4379914⟩,
  ⟨4133994,4379814⟩,
  ⟨4133889,4379715⟩,
  ⟨4133784,4379615⟩,
  ⟨4133679,4379516⟩,
  ⟨4133574,4379416⟩,
  ⟨4133469,4379317⟩,
  ⟨4133364,4379217⟩,
  ⟨4133260,4379118⟩,
  ⟨4133155,4379018⟩
]

theorem screenB531900Block04352_04384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04352 screenB531900Boundary04384 screenB531900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4352 screenB531900Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04384_04416 : List CellEndpoint := [
  ⟨4133050,4378919⟩,
  ⟨4132945,4378819⟩,
  ⟨4132840,4378720⟩,
  ⟨4132736,4378620⟩,
  ⟨4132631,4378521⟩,
  ⟨4132526,4378422⟩,
  ⟨4132422,4378322⟩,
  ⟨4132317,4378223⟩,
  ⟨4132212,4378124⟩,
  ⟨4132108,4378025⟩,
  ⟨4132003,4377925⟩,
  ⟨4131899,4377826⟩,
  ⟨4131794,4377727⟩,
  ⟨4131690,4377628⟩,
  ⟨4131585,4377529⟩,
  ⟨4131481,4377429⟩,
  ⟨4131376,4377330⟩,
  ⟨4131272,4377231⟩,
  ⟨4131167,4377132⟩,
  ⟨4131063,4377033⟩,
  ⟨4130958,4376934⟩,
  ⟨4130854,4376835⟩,
  ⟨4130750,4376736⟩,
  ⟨4130645,4376637⟩,
  ⟨4130541,4376538⟩,
  ⟨4130437,4376439⟩,
  ⟨4130333,4376340⟩,
  ⟨4130228,4376241⟩,
  ⟨4130124,4376143⟩,
  ⟨4130020,4376044⟩,
  ⟨4129916,4375945⟩,
  ⟨4129812,4375846⟩
]

theorem screenB531900Block04384_04416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04384 screenB531900Boundary04416 screenB531900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4384 screenB531900Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04416_04448 : List CellEndpoint := [
  ⟨4129708,4375747⟩,
  ⟨4129604,4375649⟩,
  ⟨4129499,4375550⟩,
  ⟨4129395,4375451⟩,
  ⟨4129291,4375352⟩,
  ⟨4129187,4375254⟩,
  ⟨4129083,4375155⟩,
  ⟨4128979,4375056⟩,
  ⟨4128875,4374958⟩,
  ⟨4128771,4374859⟩,
  ⟨4128668,4374761⟩,
  ⟨4128564,4374662⟩,
  ⟨4128460,4374563⟩,
  ⟨4128356,4374465⟩,
  ⟨4128252,4374366⟩,
  ⟨4128148,4374268⟩,
  ⟨4128045,4374169⟩,
  ⟨4127941,4374071⟩,
  ⟨4127837,4373973⟩,
  ⟨4127733,4373874⟩,
  ⟨4127630,4373776⟩,
  ⟨4127526,4373677⟩,
  ⟨4127422,4373579⟩,
  ⟨4127319,4373481⟩,
  ⟨4127215,4373382⟩,
  ⟨4127111,4373284⟩,
  ⟨4127008,4373186⟩,
  ⟨4126904,4373088⟩,
  ⟨4126801,4372989⟩,
  ⟨4126697,4372891⟩,
  ⟨4126594,4372793⟩,
  ⟨4126490,4372695⟩
]

theorem screenB531900Block04416_04448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04416 screenB531900Boundary04448 screenB531900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4416 screenB531900Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04448_04480 : List CellEndpoint := [
  ⟨4126387,4372597⟩,
  ⟨4126283,4372499⟩,
  ⟨4126180,4372401⟩,
  ⟨4126077,4372302⟩,
  ⟨4125973,4372204⟩,
  ⟨4125870,4372106⟩,
  ⟨4125767,4372008⟩,
  ⟨4125663,4371910⟩,
  ⟨4125560,4371812⟩,
  ⟨4125457,4371714⟩,
  ⟨4125354,4371616⟩,
  ⟨4125250,4371519⟩,
  ⟨4125147,4371421⟩,
  ⟨4125044,4371323⟩,
  ⟨4124941,4371225⟩,
  ⟨4124838,4371127⟩,
  ⟨4124735,4371029⟩,
  ⟨4124632,4370931⟩,
  ⟨4124528,4370834⟩,
  ⟨4124425,4370736⟩,
  ⟨4124322,4370638⟩,
  ⟨4124219,4370540⟩,
  ⟨4124116,4370443⟩,
  ⟨4124013,4370345⟩,
  ⟨4123910,4370247⟩,
  ⟨4123808,4370150⟩,
  ⟨4123705,4370052⟩,
  ⟨4123602,4369954⟩,
  ⟨4123499,4369857⟩,
  ⟨4123396,4369759⟩,
  ⟨4123293,4369662⟩,
  ⟨4123190,4369564⟩
]

theorem screenB531900Block04448_04480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04448 screenB531900Boundary04480 screenB531900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4448 screenB531900Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04480_04512 : List CellEndpoint := [
  ⟨4123088,4369467⟩,
  ⟨4122985,4369369⟩,
  ⟨4122882,4369272⟩,
  ⟨4122779,4369174⟩,
  ⟨4122677,4369077⟩,
  ⟨4122574,4368980⟩,
  ⟨4122471,4368882⟩,
  ⟨4122369,4368785⟩,
  ⟨4122266,4368687⟩,
  ⟨4122163,4368590⟩,
  ⟨4122061,4368493⟩,
  ⟨4121958,4368395⟩,
  ⟨4121856,4368298⟩,
  ⟨4121753,4368201⟩,
  ⟨4121651,4368104⟩,
  ⟨4121548,4368007⟩,
  ⟨4121446,4367909⟩,
  ⟨4121343,4367812⟩,
  ⟨4121241,4367715⟩,
  ⟨4121139,4367618⟩,
  ⟨4121036,4367521⟩,
  ⟨4120934,4367424⟩,
  ⟨4120832,4367327⟩,
  ⟨4120729,4367230⟩,
  ⟨4120627,4367133⟩,
  ⟨4120525,4367036⟩,
  ⟨4120422,4366939⟩,
  ⟨4120320,4366842⟩,
  ⟨4120218,4366745⟩,
  ⟨4120116,4366648⟩,
  ⟨4120014,4366551⟩,
  ⟨4119911,4366454⟩
]

theorem screenB531900Block04480_04512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04480 screenB531900Boundary04512 screenB531900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4480 screenB531900Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04512_04544 : List CellEndpoint := [
  ⟨4119809,4366357⟩,
  ⟨4119707,4366260⟩,
  ⟨4119605,4366163⟩,
  ⟨4119503,4366066⟩,
  ⟨4119401,4365970⟩,
  ⟨4119299,4365873⟩,
  ⟨4119197,4365776⟩,
  ⟨4119095,4365679⟩,
  ⟨4118993,4365583⟩,
  ⟨4118891,4365486⟩,
  ⟨4118789,4365389⟩,
  ⟨4118687,4365293⟩,
  ⟨4118585,4365196⟩,
  ⟨4118484,4365099⟩,
  ⟨4118382,4365003⟩,
  ⟨4118280,4364906⟩,
  ⟨4118178,4364810⟩,
  ⟨4118076,4364713⟩,
  ⟨4117975,4364616⟩,
  ⟨4117873,4364520⟩,
  ⟨4117771,4364424⟩,
  ⟨4117669,4364327⟩,
  ⟨4117568,4364231⟩,
  ⟨4117466,4364134⟩,
  ⟨4117364,4364038⟩,
  ⟨4117263,4363941⟩,
  ⟨4117161,4363845⟩,
  ⟨4117060,4363749⟩,
  ⟨4116958,4363652⟩,
  ⟨4116856,4363556⟩,
  ⟨4116755,4363460⟩,
  ⟨4116653,4363363⟩
]

theorem screenB531900Block04512_04544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04512 screenB531900Boundary04544 screenB531900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4512 screenB531900Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04544_04576 : List CellEndpoint := [
  ⟨4116552,4363267⟩,
  ⟨4116450,4363171⟩,
  ⟨4116349,4363075⟩,
  ⟨4116248,4362978⟩,
  ⟨4116146,4362882⟩,
  ⟨4116045,4362786⟩,
  ⟨4115943,4362690⟩,
  ⟨4115842,4362594⟩,
  ⟨4115741,4362498⟩,
  ⟨4115640,4362402⟩,
  ⟨4115538,4362306⟩,
  ⟨4115437,4362210⟩,
  ⟨4115336,4362114⟩,
  ⟨4115235,4362018⟩,
  ⟨4115133,4361922⟩,
  ⟨4115032,4361826⟩,
  ⟨4114931,4361730⟩,
  ⟨4114830,4361634⟩,
  ⟨4114729,4361538⟩,
  ⟨4114628,4361442⟩,
  ⟨4114527,4361346⟩,
  ⟨4114425,4361250⟩,
  ⟨4114324,4361154⟩,
  ⟨4114223,4361059⟩,
  ⟨4114122,4360963⟩,
  ⟨4114021,4360867⟩,
  ⟨4113920,4360771⟩,
  ⟨4113819,4360675⟩,
  ⟨4113719,4360580⟩,
  ⟨4113618,4360484⟩,
  ⟨4113517,4360388⟩,
  ⟨4113416,4360293⟩
]

theorem screenB531900Block04544_04576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04544 screenB531900Boundary04576 screenB531900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4544 screenB531900Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04576_04608 : List CellEndpoint := [
  ⟨4113315,4360197⟩,
  ⟨4113214,4360101⟩,
  ⟨4113113,4360006⟩,
  ⟨4113013,4359910⟩,
  ⟨4112912,4359815⟩,
  ⟨4112811,4359719⟩,
  ⟨4112710,4359624⟩,
  ⟨4112610,4359528⟩,
  ⟨4112509,4359433⟩,
  ⟨4112408,4359337⟩,
  ⟨4112308,4359242⟩,
  ⟨4112207,4359146⟩,
  ⟨4112106,4359051⟩,
  ⟨4112006,4358955⟩,
  ⟨4111905,4358860⟩,
  ⟨4111805,4358765⟩,
  ⟨4111704,4358669⟩,
  ⟨4111604,4358574⟩,
  ⟨4111503,4358479⟩,
  ⟨4111403,4358383⟩,
  ⟨4111302,4358288⟩,
  ⟨4111202,4358193⟩,
  ⟨4111101,4358098⟩,
  ⟨4111001,4358002⟩,
  ⟨4110901,4357907⟩,
  ⟨4110800,4357812⟩,
  ⟨4110700,4357717⟩,
  ⟨4110600,4357622⟩,
  ⟨4110499,4357527⟩,
  ⟨4110399,4357432⟩,
  ⟨4110299,4357336⟩,
  ⟨4110199,4357241⟩
]

theorem screenB531900Block04576_04608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04576 screenB531900Boundary04608 screenB531900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4576 screenB531900Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04608_04640 : List CellEndpoint := [
  ⟨4110098,4357146⟩,
  ⟨4109998,4357051⟩,
  ⟨4109898,4356956⟩,
  ⟨4109798,4356861⟩,
  ⟨4109698,4356766⟩,
  ⟨4109598,4356671⟩,
  ⟨4109498,4356577⟩,
  ⟨4109397,4356482⟩,
  ⟨4109297,4356387⟩,
  ⟨4109197,4356292⟩,
  ⟨4109097,4356197⟩,
  ⟨4108997,4356102⟩,
  ⟨4108897,4356007⟩,
  ⟨4108797,4355913⟩,
  ⟨4108697,4355818⟩,
  ⟨4108598,4355723⟩,
  ⟨4108498,4355628⟩,
  ⟨4108398,4355534⟩,
  ⟨4108298,4355439⟩,
  ⟨4108198,4355344⟩,
  ⟨4108098,4355249⟩,
  ⟨4107998,4355155⟩,
  ⟨4107899,4355060⟩,
  ⟨4107799,4354966⟩,
  ⟨4107699,4354871⟩,
  ⟨4107599,4354776⟩,
  ⟨4107500,4354682⟩,
  ⟨4107400,4354587⟩,
  ⟨4107300,4354493⟩,
  ⟨4107201,4354398⟩,
  ⟨4107101,4354304⟩,
  ⟨4107001,4354209⟩
]

theorem screenB531900Block04608_04640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04608 screenB531900Boundary04640 screenB531900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4608 screenB531900Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04640_04672 : List CellEndpoint := [
  ⟨4106902,4354115⟩,
  ⟨4106802,4354020⟩,
  ⟨4106703,4353926⟩,
  ⟨4106603,4353832⟩,
  ⟨4106504,4353737⟩,
  ⟨4106404,4353643⟩,
  ⟨4106305,4353549⟩,
  ⟨4106205,4353454⟩,
  ⟨4106106,4353360⟩,
  ⟨4106006,4353266⟩,
  ⟨4105907,4353171⟩,
  ⟨4105807,4353077⟩,
  ⟨4105708,4352983⟩,
  ⟨4105609,4352889⟩,
  ⟨4105509,4352795⟩,
  ⟨4105410,4352700⟩,
  ⟨4105311,4352606⟩,
  ⟨4105212,4352512⟩,
  ⟨4105112,4352418⟩,
  ⟨4105013,4352324⟩,
  ⟨4104914,4352230⟩,
  ⟨4104815,4352136⟩,
  ⟨4104716,4352042⟩,
  ⟨4104616,4351948⟩,
  ⟨4104517,4351854⟩,
  ⟨4104418,4351760⟩,
  ⟨4104319,4351666⟩,
  ⟨4104220,4351572⟩,
  ⟨4104121,4351478⟩,
  ⟨4104022,4351384⟩,
  ⟨4103923,4351290⟩,
  ⟨4103824,4351196⟩
]

theorem screenB531900Block04640_04672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04640 screenB531900Boundary04672 screenB531900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4640 screenB531900Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04672_04704 : List CellEndpoint := [
  ⟨4103725,4351102⟩,
  ⟨4103626,4351008⟩,
  ⟨4103527,4350915⟩,
  ⟨4103428,4350821⟩,
  ⟨4103329,4350727⟩,
  ⟨4103230,4350633⟩,
  ⟨4103131,4350540⟩,
  ⟨4103032,4350446⟩,
  ⟨4102934,4350352⟩,
  ⟨4102835,4350258⟩,
  ⟨4102736,4350165⟩,
  ⟨4102637,4350071⟩,
  ⟨4102539,4349977⟩,
  ⟨4102440,4349884⟩,
  ⟨4102341,4349790⟩,
  ⟨4102242,4349697⟩,
  ⟨4102144,4349603⟩,
  ⟨4102045,4349509⟩,
  ⟨4101946,4349416⟩,
  ⟨4101848,4349322⟩,
  ⟨4101749,4349229⟩,
  ⟨4101651,4349135⟩,
  ⟨4101552,4349042⟩,
  ⟨4101453,4348949⟩,
  ⟨4101355,4348855⟩,
  ⟨4101256,4348762⟩,
  ⟨4101158,4348668⟩,
  ⟨4101059,4348575⟩,
  ⟨4100961,4348482⟩,
  ⟨4100863,4348388⟩,
  ⟨4100764,4348295⟩,
  ⟨4100666,4348202⟩
]

theorem screenB531900Block04672_04704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04672 screenB531900Boundary04704 screenB531900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4672 screenB531900Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04704_04736 : List CellEndpoint := [
  ⟨4100567,4348108⟩,
  ⟨4100469,4348015⟩,
  ⟨4100371,4347922⟩,
  ⟨4100272,4347829⟩,
  ⟨4100174,4347735⟩,
  ⟨4100076,4347642⟩,
  ⟨4099977,4347549⟩,
  ⟨4099879,4347456⟩,
  ⟨4099781,4347363⟩,
  ⟨4099683,4347270⟩,
  ⟨4099585,4347177⟩,
  ⟨4099486,4347084⟩,
  ⟨4099388,4346990⟩,
  ⟨4099290,4346897⟩,
  ⟨4099192,4346804⟩,
  ⟨4099094,4346711⟩,
  ⟨4098996,4346618⟩,
  ⟨4098898,4346525⟩,
  ⟨4098800,4346432⟩,
  ⟨4098702,4346340⟩,
  ⟨4098604,4346247⟩,
  ⟨4098506,4346154⟩,
  ⟨4098408,4346061⟩,
  ⟨4098310,4345968⟩,
  ⟨4098212,4345875⟩,
  ⟨4098114,4345782⟩,
  ⟨4098016,4345689⟩,
  ⟨4097918,4345597⟩,
  ⟨4097820,4345504⟩,
  ⟨4097722,4345411⟩,
  ⟨4097625,4345318⟩,
  ⟨4097527,4345226⟩
]

theorem screenB531900Block04704_04736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04704 screenB531900Boundary04736 screenB531900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4704 screenB531900Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04736_04768 : List CellEndpoint := [
  ⟨4097429,4345133⟩,
  ⟨4097331,4345040⟩,
  ⟨4097234,4344948⟩,
  ⟨4097136,4344855⟩,
  ⟨4097038,4344762⟩,
  ⟨4096940,4344670⟩,
  ⟨4096843,4344577⟩,
  ⟨4096745,4344485⟩,
  ⟨4096647,4344392⟩,
  ⟨4096550,4344299⟩,
  ⟨4096452,4344207⟩,
  ⟨4096355,4344114⟩,
  ⟨4096257,4344022⟩,
  ⟨4096160,4343929⟩,
  ⟨4096062,4343837⟩,
  ⟨4095965,4343744⟩,
  ⟨4095867,4343652⟩,
  ⟨4095770,4343560⟩,
  ⟨4095672,4343467⟩,
  ⟨4095575,4343375⟩,
  ⟨4095477,4343283⟩,
  ⟨4095380,4343190⟩,
  ⟨4095282,4343098⟩,
  ⟨4095185,4343006⟩,
  ⟨4095088,4342913⟩,
  ⟨4094990,4342821⟩,
  ⟨4094893,4342729⟩,
  ⟨4094796,4342637⟩,
  ⟨4094699,4342544⟩,
  ⟨4094601,4342452⟩,
  ⟨4094504,4342360⟩,
  ⟨4094407,4342268⟩
]

theorem screenB531900Block04736_04768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04736 screenB531900Boundary04768 screenB531900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4736 screenB531900Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04768_04800 : List CellEndpoint := [
  ⟨4094310,4342176⟩,
  ⟨4094213,4342084⟩,
  ⟨4094115,4341991⟩,
  ⟨4094018,4341899⟩,
  ⟨4093921,4341807⟩,
  ⟨4093824,4341715⟩,
  ⟨4093727,4341623⟩,
  ⟨4093630,4341531⟩,
  ⟨4093533,4341439⟩,
  ⟨4093436,4341347⟩,
  ⟨4093339,4341255⟩,
  ⟨4093242,4341163⟩,
  ⟨4093145,4341071⟩,
  ⟨4093048,4340979⟩,
  ⟨4092951,4340888⟩,
  ⟨4092854,4340796⟩,
  ⟨4092757,4340704⟩,
  ⟨4092660,4340612⟩,
  ⟨4092563,4340520⟩,
  ⟨4092466,4340428⟩,
  ⟨4092370,4340337⟩,
  ⟨4092273,4340245⟩,
  ⟨4092176,4340153⟩,
  ⟨4092079,4340061⟩,
  ⟨4091983,4339970⟩,
  ⟨4091886,4339878⟩,
  ⟨4091789,4339786⟩,
  ⟨4091692,4339694⟩,
  ⟨4091596,4339603⟩,
  ⟨4091499,4339511⟩,
  ⟨4091402,4339420⟩,
  ⟨4091306,4339328⟩
]

theorem screenB531900Block04768_04800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04768 screenB531900Boundary04800 screenB531900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4768 screenB531900Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04800_04832 : List CellEndpoint := [
  ⟨4091209,4339236⟩,
  ⟨4091113,4339145⟩,
  ⟨4091016,4339053⟩,
  ⟨4090919,4338962⟩,
  ⟨4090823,4338870⟩,
  ⟨4090726,4338779⟩,
  ⟨4090630,4338687⟩,
  ⟨4090533,4338596⟩,
  ⟨4090437,4338504⟩,
  ⟨4090340,4338413⟩,
  ⟨4090244,4338321⟩,
  ⟨4090148,4338230⟩,
  ⟨4090051,4338139⟩,
  ⟨4089955,4338047⟩,
  ⟨4089858,4337956⟩,
  ⟨4089762,4337865⟩,
  ⟨4089666,4337773⟩,
  ⟨4089569,4337682⟩,
  ⟨4089473,4337591⟩,
  ⟨4089377,4337500⟩,
  ⟨4089281,4337408⟩,
  ⟨4089184,4337317⟩,
  ⟨4089088,4337226⟩,
  ⟨4088992,4337135⟩,
  ⟨4088896,4337044⟩,
  ⟨4088800,4336952⟩,
  ⟨4088703,4336861⟩,
  ⟨4088607,4336770⟩,
  ⟨4088511,4336679⟩,
  ⟨4088415,4336588⟩,
  ⟨4088319,4336497⟩,
  ⟨4088223,4336406⟩
]

theorem screenB531900Block04800_04832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04800 screenB531900Boundary04832 screenB531900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4800 screenB531900Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04832_04864 : List CellEndpoint := [
  ⟨4088127,4336315⟩,
  ⟨4088031,4336224⟩,
  ⟨4087935,4336133⟩,
  ⟨4087839,4336042⟩,
  ⟨4087743,4335951⟩,
  ⟨4087647,4335860⟩,
  ⟨4087551,4335769⟩,
  ⟨4087455,4335678⟩,
  ⟨4087359,4335587⟩,
  ⟨4087263,4335496⟩,
  ⟨4087168,4335405⟩,
  ⟨4087072,4335315⟩,
  ⟨4086976,4335224⟩,
  ⟨4086880,4335133⟩,
  ⟨4086784,4335042⟩,
  ⟨4086688,4334951⟩,
  ⟨4086593,4334861⟩,
  ⟨4086497,4334770⟩,
  ⟨4086401,4334679⟩,
  ⟨4086306,4334588⟩,
  ⟨4086210,4334498⟩,
  ⟨4086114,4334407⟩,
  ⟨4086019,4334316⟩,
  ⟨4085923,4334226⟩,
  ⟨4085827,4334135⟩,
  ⟨4085732,4334044⟩,
  ⟨4085636,4333954⟩,
  ⟨4085541,4333863⟩,
  ⟨4085445,4333773⟩,
  ⟨4085349,4333682⟩,
  ⟨4085254,4333592⟩,
  ⟨4085158,4333501⟩
]

theorem screenB531900Block04832_04864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04832 screenB531900Boundary04864 screenB531900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4832 screenB531900Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04864_04896 : List CellEndpoint := [
  ⟨4085063,4333411⟩,
  ⟨4084968,4333320⟩,
  ⟨4084872,4333230⟩,
  ⟨4084777,4333139⟩,
  ⟨4084681,4333049⟩,
  ⟨4084586,4332958⟩,
  ⟨4084491,4332868⟩,
  ⟨4084395,4332778⟩,
  ⟨4084300,4332687⟩,
  ⟨4084205,4332597⟩,
  ⟨4084109,4332507⟩,
  ⟨4084014,4332416⟩,
  ⟨4083919,4332326⟩,
  ⟨4083823,4332236⟩,
  ⟨4083728,4332146⟩,
  ⟨4083633,4332055⟩,
  ⟨4083538,4331965⟩,
  ⟨4083443,4331875⟩,
  ⟨4083348,4331785⟩,
  ⟨4083252,4331695⟩,
  ⟨4083157,4331604⟩,
  ⟨4083062,4331514⟩,
  ⟨4082967,4331424⟩,
  ⟨4082872,4331334⟩,
  ⟨4082777,4331244⟩,
  ⟨4082682,4331154⟩,
  ⟨4082587,4331064⟩,
  ⟨4082492,4330974⟩,
  ⟨4082397,4330884⟩,
  ⟨4082302,4330794⟩,
  ⟨4082207,4330704⟩,
  ⟨4082112,4330614⟩
]

theorem screenB531900Block04864_04896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04864 screenB531900Boundary04896 screenB531900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4864 screenB531900Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04896_04928 : List CellEndpoint := [
  ⟨4082017,4330524⟩,
  ⟨4081922,4330434⟩,
  ⟨4081827,4330344⟩,
  ⟨4081732,4330254⟩,
  ⟨4081638,4330164⟩,
  ⟨4081543,4330074⟩,
  ⟨4081448,4329984⟩,
  ⟨4081353,4329895⟩,
  ⟨4081258,4329805⟩,
  ⟨4081164,4329715⟩,
  ⟨4081069,4329625⟩,
  ⟨4080974,4329535⟩,
  ⟨4080880,4329446⟩,
  ⟨4080785,4329356⟩,
  ⟨4080690,4329266⟩,
  ⟨4080595,4329177⟩,
  ⟨4080501,4329087⟩,
  ⟨4080406,4328997⟩,
  ⟨4080312,4328908⟩,
  ⟨4080217,4328818⟩,
  ⟨4080122,4328728⟩,
  ⟨4080028,4328639⟩,
  ⟨4079933,4328549⟩,
  ⟨4079839,4328460⟩,
  ⟨4079744,4328370⟩,
  ⟨4079650,4328280⟩,
  ⟨4079555,4328191⟩,
  ⟨4079461,4328101⟩,
  ⟨4079367,4328012⟩,
  ⟨4079272,4327922⟩,
  ⟨4079178,4327833⟩,
  ⟨4079083,4327744⟩
]

theorem screenB531900Block04896_04928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04896 screenB531900Boundary04928 screenB531900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4896 screenB531900Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04928_04960 : List CellEndpoint := [
  ⟨4078989,4327654⟩,
  ⟨4078895,4327565⟩,
  ⟨4078800,4327475⟩,
  ⟨4078706,4327386⟩,
  ⟨4078612,4327297⟩,
  ⟨4078517,4327207⟩,
  ⟨4078423,4327118⟩,
  ⟨4078329,4327029⟩,
  ⟨4078235,4326939⟩,
  ⟨4078140,4326850⟩,
  ⟨4078046,4326761⟩,
  ⟨4077952,4326672⟩,
  ⟨4077858,4326582⟩,
  ⟨4077764,4326493⟩,
  ⟨4077670,4326404⟩,
  ⟨4077576,4326315⟩,
  ⟨4077481,4326226⟩,
  ⟨4077387,4326136⟩,
  ⟨4077293,4326047⟩,
  ⟨4077199,4325958⟩,
  ⟨4077105,4325869⟩,
  ⟨4077011,4325780⟩,
  ⟨4076917,4325691⟩,
  ⟨4076823,4325602⟩,
  ⟨4076729,4325513⟩,
  ⟨4076635,4325424⟩,
  ⟨4076542,4325335⟩,
  ⟨4076448,4325246⟩,
  ⟨4076354,4325157⟩,
  ⟨4076260,4325068⟩,
  ⟨4076166,4324979⟩,
  ⟨4076072,4324890⟩
]

theorem screenB531900Block04928_04960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04928 screenB531900Boundary04960 screenB531900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4928 screenB531900Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04960_04992 : List CellEndpoint := [
  ⟨4075978,4324801⟩,
  ⟨4075885,4324712⟩,
  ⟨4075791,4324623⟩,
  ⟨4075697,4324535⟩,
  ⟨4075603,4324446⟩,
  ⟨4075510,4324357⟩,
  ⟨4075416,4324268⟩,
  ⟨4075322,4324179⟩,
  ⟨4075228,4324091⟩,
  ⟨4075135,4324002⟩,
  ⟨4075041,4323913⟩,
  ⟨4074948,4323824⟩,
  ⟨4074854,4323736⟩,
  ⟨4074760,4323647⟩,
  ⟨4074667,4323558⟩,
  ⟨4074573,4323470⟩,
  ⟨4074480,4323381⟩,
  ⟨4074386,4323292⟩,
  ⟨4074293,4323204⟩,
  ⟨4074199,4323115⟩,
  ⟨4074106,4323027⟩,
  ⟨4074012,4322938⟩,
  ⟨4073919,4322850⟩,
  ⟨4073825,4322761⟩,
  ⟨4073732,4322672⟩,
  ⟨4073638,4322584⟩,
  ⟨4073545,4322496⟩,
  ⟨4073452,4322407⟩,
  ⟨4073358,4322319⟩,
  ⟨4073265,4322230⟩,
  ⟨4073172,4322142⟩,
  ⟨4073078,4322053⟩
]

theorem screenB531900Block04960_04992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04960 screenB531900Boundary04992 screenB531900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4960 screenB531900Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04992_05024 : List CellEndpoint := [
  ⟨4072985,4321965⟩,
  ⟨4072892,4321877⟩,
  ⟨4072799,4321788⟩,
  ⟨4072705,4321700⟩,
  ⟨4072612,4321612⟩,
  ⟨4072519,4321523⟩,
  ⟨4072426,4321435⟩,
  ⟨4072333,4321347⟩,
  ⟨4072240,4321258⟩,
  ⟨4072146,4321170⟩,
  ⟨4072053,4321082⟩,
  ⟨4071960,4320994⟩,
  ⟨4071867,4320906⟩,
  ⟨4071774,4320817⟩,
  ⟨4071681,4320729⟩,
  ⟨4071588,4320641⟩,
  ⟨4071495,4320553⟩,
  ⟨4071402,4320465⟩,
  ⟨4071309,4320377⟩,
  ⟨4071216,4320289⟩,
  ⟨4071123,4320201⟩,
  ⟨4071030,4320113⟩,
  ⟨4070937,4320025⟩,
  ⟨4070844,4319937⟩,
  ⟨4070751,4319849⟩,
  ⟨4070659,4319761⟩,
  ⟨4070566,4319673⟩,
  ⟨4070473,4319585⟩,
  ⟨4070380,4319497⟩,
  ⟨4070287,4319409⟩,
  ⟨4070195,4319321⟩,
  ⟨4070102,4319233⟩
]

theorem screenB531900Block04992_05024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04992 screenB531900Boundary05024 screenB531900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 4992 screenB531900Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05024_05056 : List CellEndpoint := [
  ⟨4070009,4319145⟩,
  ⟨4069916,4319057⟩,
  ⟨4069824,4318969⟩,
  ⟨4069731,4318882⟩,
  ⟨4069638,4318794⟩,
  ⟨4069546,4318706⟩,
  ⟨4069453,4318618⟩,
  ⟨4069360,4318530⟩,
  ⟨4069268,4318443⟩,
  ⟨4069175,4318355⟩,
  ⟨4069082,4318267⟩,
  ⟨4068990,4318180⟩,
  ⟨4068897,4318092⟩,
  ⟨4068805,4318004⟩,
  ⟨4068712,4317917⟩,
  ⟨4068620,4317829⟩,
  ⟨4068527,4317741⟩,
  ⟨4068435,4317654⟩,
  ⟨4068342,4317566⟩,
  ⟨4068250,4317479⟩,
  ⟨4068158,4317391⟩,
  ⟨4068065,4317303⟩,
  ⟨4067973,4317216⟩,
  ⟨4067880,4317128⟩,
  ⟨4067788,4317041⟩,
  ⟨4067696,4316953⟩,
  ⟨4067603,4316866⟩,
  ⟨4067511,4316779⟩,
  ⟨4067419,4316691⟩,
  ⟨4067326,4316604⟩,
  ⟨4067234,4316516⟩,
  ⟨4067142,4316429⟩
]

theorem screenB531900Block05024_05056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05024 screenB531900Boundary05056 screenB531900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5024 screenB531900Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05056_05088 : List CellEndpoint := [
  ⟨4067050,4316342⟩,
  ⟨4066958,4316254⟩,
  ⟨4066865,4316167⟩,
  ⟨4066773,4316080⟩,
  ⟨4066681,4315992⟩,
  ⟨4066589,4315905⟩,
  ⟨4066497,4315818⟩,
  ⟨4066405,4315730⟩,
  ⟨4066313,4315643⟩,
  ⟨4066221,4315556⟩,
  ⟨4066128,4315469⟩,
  ⟨4066036,4315382⟩,
  ⟨4065944,4315294⟩,
  ⟨4065852,4315207⟩,
  ⟨4065760,4315120⟩,
  ⟨4065668,4315033⟩,
  ⟨4065576,4314946⟩,
  ⟨4065485,4314859⟩,
  ⟨4065393,4314772⟩,
  ⟨4065301,4314685⟩,
  ⟨4065209,4314597⟩,
  ⟨4065117,4314510⟩,
  ⟨4065025,4314423⟩,
  ⟨4064933,4314336⟩,
  ⟨4064841,4314249⟩,
  ⟨4064750,4314162⟩,
  ⟨4064658,4314075⟩,
  ⟨4064566,4313989⟩,
  ⟨4064474,4313902⟩,
  ⟨4064382,4313815⟩,
  ⟨4064291,4313728⟩,
  ⟨4064199,4313641⟩
]

theorem screenB531900Block05056_05088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05056 screenB531900Boundary05088 screenB531900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5056 screenB531900Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05088_05120 : List CellEndpoint := [
  ⟨4064107,4313554⟩,
  ⟨4064016,4313467⟩,
  ⟨4063924,4313380⟩,
  ⟨4063832,4313294⟩,
  ⟨4063741,4313207⟩,
  ⟨4063649,4313120⟩,
  ⟨4063557,4313033⟩,
  ⟨4063466,4312946⟩,
  ⟨4063374,4312860⟩,
  ⟨4063283,4312773⟩,
  ⟨4063191,4312686⟩,
  ⟨4063100,4312599⟩,
  ⟨4063008,4312513⟩,
  ⟨4062917,4312426⟩,
  ⟨4062825,4312339⟩,
  ⟨4062734,4312253⟩,
  ⟨4062642,4312166⟩,
  ⟨4062551,4312080⟩,
  ⟨4062459,4311993⟩,
  ⟨4062368,4311906⟩,
  ⟨4062277,4311820⟩,
  ⟨4062185,4311733⟩,
  ⟨4062094,4311647⟩,
  ⟨4062003,4311560⟩,
  ⟨4061911,4311474⟩,
  ⟨4061820,4311387⟩,
  ⟨4061729,4311301⟩,
  ⟨4061637,4311214⟩,
  ⟨4061546,4311128⟩,
  ⟨4061455,4311042⟩,
  ⟨4061364,4310955⟩,
  ⟨4061272,4310869⟩
]

theorem screenB531900Block05088_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05088 screenB531900Boundary05120 screenB531900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5088 screenB531900Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows04096_04160 : List CellEndpoint := screenB531900Rows04096_04128++screenB531900Rows04128_04160
theorem screenB531900Block04096_04160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary04160 screenB531900Rows04096_04160 :=
  screenB531900Block04096_04128.append screenB531900Block04128_04160

def screenB531900Rows04160_04224 : List CellEndpoint := screenB531900Rows04160_04192++screenB531900Rows04192_04224
theorem screenB531900Block04160_04224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04160 screenB531900Boundary04224 screenB531900Rows04160_04224 :=
  screenB531900Block04160_04192.append screenB531900Block04192_04224

def screenB531900Rows04096_04224 : List CellEndpoint := screenB531900Rows04096_04160++screenB531900Rows04160_04224
theorem screenB531900Block04096_04224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary04224 screenB531900Rows04096_04224 :=
  screenB531900Block04096_04160.append screenB531900Block04160_04224

def screenB531900Rows04224_04288 : List CellEndpoint := screenB531900Rows04224_04256++screenB531900Rows04256_04288
theorem screenB531900Block04224_04288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04224 screenB531900Boundary04288 screenB531900Rows04224_04288 :=
  screenB531900Block04224_04256.append screenB531900Block04256_04288

def screenB531900Rows04288_04352 : List CellEndpoint := screenB531900Rows04288_04320++screenB531900Rows04320_04352
theorem screenB531900Block04288_04352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04288 screenB531900Boundary04352 screenB531900Rows04288_04352 :=
  screenB531900Block04288_04320.append screenB531900Block04320_04352

def screenB531900Rows04224_04352 : List CellEndpoint := screenB531900Rows04224_04288++screenB531900Rows04288_04352
theorem screenB531900Block04224_04352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04224 screenB531900Boundary04352 screenB531900Rows04224_04352 :=
  screenB531900Block04224_04288.append screenB531900Block04288_04352

def screenB531900Rows04096_04352 : List CellEndpoint := screenB531900Rows04096_04224++screenB531900Rows04224_04352
theorem screenB531900Block04096_04352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary04352 screenB531900Rows04096_04352 :=
  screenB531900Block04096_04224.append screenB531900Block04224_04352

def screenB531900Rows04352_04416 : List CellEndpoint := screenB531900Rows04352_04384++screenB531900Rows04384_04416
theorem screenB531900Block04352_04416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04352 screenB531900Boundary04416 screenB531900Rows04352_04416 :=
  screenB531900Block04352_04384.append screenB531900Block04384_04416

def screenB531900Rows04416_04480 : List CellEndpoint := screenB531900Rows04416_04448++screenB531900Rows04448_04480
theorem screenB531900Block04416_04480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04416 screenB531900Boundary04480 screenB531900Rows04416_04480 :=
  screenB531900Block04416_04448.append screenB531900Block04448_04480

def screenB531900Rows04352_04480 : List CellEndpoint := screenB531900Rows04352_04416++screenB531900Rows04416_04480
theorem screenB531900Block04352_04480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04352 screenB531900Boundary04480 screenB531900Rows04352_04480 :=
  screenB531900Block04352_04416.append screenB531900Block04416_04480

def screenB531900Rows04480_04544 : List CellEndpoint := screenB531900Rows04480_04512++screenB531900Rows04512_04544
theorem screenB531900Block04480_04544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04480 screenB531900Boundary04544 screenB531900Rows04480_04544 :=
  screenB531900Block04480_04512.append screenB531900Block04512_04544

def screenB531900Rows04544_04608 : List CellEndpoint := screenB531900Rows04544_04576++screenB531900Rows04576_04608
theorem screenB531900Block04544_04608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04544 screenB531900Boundary04608 screenB531900Rows04544_04608 :=
  screenB531900Block04544_04576.append screenB531900Block04576_04608

def screenB531900Rows04480_04608 : List CellEndpoint := screenB531900Rows04480_04544++screenB531900Rows04544_04608
theorem screenB531900Block04480_04608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04480 screenB531900Boundary04608 screenB531900Rows04480_04608 :=
  screenB531900Block04480_04544.append screenB531900Block04544_04608

def screenB531900Rows04352_04608 : List CellEndpoint := screenB531900Rows04352_04480++screenB531900Rows04480_04608
theorem screenB531900Block04352_04608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04352 screenB531900Boundary04608 screenB531900Rows04352_04608 :=
  screenB531900Block04352_04480.append screenB531900Block04480_04608

def screenB531900Rows04096_04608 : List CellEndpoint := screenB531900Rows04096_04352++screenB531900Rows04352_04608
theorem screenB531900Block04096_04608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary04608 screenB531900Rows04096_04608 :=
  screenB531900Block04096_04352.append screenB531900Block04352_04608

def screenB531900Rows04608_04672 : List CellEndpoint := screenB531900Rows04608_04640++screenB531900Rows04640_04672
theorem screenB531900Block04608_04672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04608 screenB531900Boundary04672 screenB531900Rows04608_04672 :=
  screenB531900Block04608_04640.append screenB531900Block04640_04672

def screenB531900Rows04672_04736 : List CellEndpoint := screenB531900Rows04672_04704++screenB531900Rows04704_04736
theorem screenB531900Block04672_04736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04672 screenB531900Boundary04736 screenB531900Rows04672_04736 :=
  screenB531900Block04672_04704.append screenB531900Block04704_04736

def screenB531900Rows04608_04736 : List CellEndpoint := screenB531900Rows04608_04672++screenB531900Rows04672_04736
theorem screenB531900Block04608_04736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04608 screenB531900Boundary04736 screenB531900Rows04608_04736 :=
  screenB531900Block04608_04672.append screenB531900Block04672_04736

def screenB531900Rows04736_04800 : List CellEndpoint := screenB531900Rows04736_04768++screenB531900Rows04768_04800
theorem screenB531900Block04736_04800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04736 screenB531900Boundary04800 screenB531900Rows04736_04800 :=
  screenB531900Block04736_04768.append screenB531900Block04768_04800

def screenB531900Rows04800_04864 : List CellEndpoint := screenB531900Rows04800_04832++screenB531900Rows04832_04864
theorem screenB531900Block04800_04864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04800 screenB531900Boundary04864 screenB531900Rows04800_04864 :=
  screenB531900Block04800_04832.append screenB531900Block04832_04864

def screenB531900Rows04736_04864 : List CellEndpoint := screenB531900Rows04736_04800++screenB531900Rows04800_04864
theorem screenB531900Block04736_04864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04736 screenB531900Boundary04864 screenB531900Rows04736_04864 :=
  screenB531900Block04736_04800.append screenB531900Block04800_04864

def screenB531900Rows04608_04864 : List CellEndpoint := screenB531900Rows04608_04736++screenB531900Rows04736_04864
theorem screenB531900Block04608_04864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04608 screenB531900Boundary04864 screenB531900Rows04608_04864 :=
  screenB531900Block04608_04736.append screenB531900Block04736_04864

def screenB531900Rows04864_04928 : List CellEndpoint := screenB531900Rows04864_04896++screenB531900Rows04896_04928
theorem screenB531900Block04864_04928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04864 screenB531900Boundary04928 screenB531900Rows04864_04928 :=
  screenB531900Block04864_04896.append screenB531900Block04896_04928

def screenB531900Rows04928_04992 : List CellEndpoint := screenB531900Rows04928_04960++screenB531900Rows04960_04992
theorem screenB531900Block04928_04992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04928 screenB531900Boundary04992 screenB531900Rows04928_04992 :=
  screenB531900Block04928_04960.append screenB531900Block04960_04992

def screenB531900Rows04864_04992 : List CellEndpoint := screenB531900Rows04864_04928++screenB531900Rows04928_04992
theorem screenB531900Block04864_04992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04864 screenB531900Boundary04992 screenB531900Rows04864_04992 :=
  screenB531900Block04864_04928.append screenB531900Block04928_04992

def screenB531900Rows04992_05056 : List CellEndpoint := screenB531900Rows04992_05024++screenB531900Rows05024_05056
theorem screenB531900Block04992_05056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04992 screenB531900Boundary05056 screenB531900Rows04992_05056 :=
  screenB531900Block04992_05024.append screenB531900Block05024_05056

def screenB531900Rows05056_05120 : List CellEndpoint := screenB531900Rows05056_05088++screenB531900Rows05088_05120
theorem screenB531900Block05056_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05056 screenB531900Boundary05120 screenB531900Rows05056_05120 :=
  screenB531900Block05056_05088.append screenB531900Block05088_05120

def screenB531900Rows04992_05120 : List CellEndpoint := screenB531900Rows04992_05056++screenB531900Rows05056_05120
theorem screenB531900Block04992_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04992 screenB531900Boundary05120 screenB531900Rows04992_05120 :=
  screenB531900Block04992_05056.append screenB531900Block05056_05120

def screenB531900Rows04864_05120 : List CellEndpoint := screenB531900Rows04864_04992++screenB531900Rows04992_05120
theorem screenB531900Block04864_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04864 screenB531900Boundary05120 screenB531900Rows04864_05120 :=
  screenB531900Block04864_04992.append screenB531900Block04992_05120

def screenB531900Rows04608_05120 : List CellEndpoint := screenB531900Rows04608_04864++screenB531900Rows04864_05120
theorem screenB531900Block04608_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04608 screenB531900Boundary05120 screenB531900Rows04608_05120 :=
  screenB531900Block04608_04864.append screenB531900Block04864_05120

def screenB531900Rows04096_05120 : List CellEndpoint := screenB531900Rows04096_04608++screenB531900Rows04608_05120
theorem screenB531900Block04096_05120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary05120 screenB531900Rows04096_05120 :=
  screenB531900Block04096_04608.append screenB531900Block04608_05120

end V8.RealModel.ScreenGrid
