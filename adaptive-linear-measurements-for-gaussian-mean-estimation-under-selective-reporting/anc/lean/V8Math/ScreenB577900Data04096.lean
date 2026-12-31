import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows04096_04128 : List CellEndpoint := [
  ⟨4183231,4426556⟩,
  ⟨4183120,4426451⟩,
  ⟨4183010,4426345⟩,
  ⟨4182899,4426240⟩,
  ⟨4182788,4426135⟩,
  ⟨4182677,4426029⟩,
  ⟨4182566,4425924⟩,
  ⟨4182455,4425819⟩,
  ⟨4182345,4425714⟩,
  ⟨4182234,4425609⟩,
  ⟨4182123,4425503⟩,
  ⟨4182013,4425398⟩,
  ⟨4181902,4425293⟩,
  ⟨4181791,4425188⟩,
  ⟨4181681,4425083⟩,
  ⟨4181570,4424978⟩,
  ⟨4181460,4424873⟩,
  ⟨4181349,4424768⟩,
  ⟨4181239,4424663⟩,
  ⟨4181128,4424558⟩,
  ⟨4181018,4424453⟩,
  ⟨4180907,4424348⟩,
  ⟨4180797,4424243⟩,
  ⟨4180686,4424139⟩,
  ⟨4180576,4424034⟩,
  ⟨4180466,4423929⟩,
  ⟨4180355,4423824⟩,
  ⟨4180245,4423719⟩,
  ⟨4180135,4423615⟩,
  ⟨4180025,4423510⟩,
  ⟨4179914,4423405⟩,
  ⟨4179804,4423301⟩
]

theorem screenB577900Block04096_04128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary04128 screenB577900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4096 screenB577900Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04128_04160 : List CellEndpoint := [
  ⟨4179694,4423196⟩,
  ⟨4179584,4423091⟩,
  ⟨4179474,4422987⟩,
  ⟨4179364,4422882⟩,
  ⟨4179254,4422778⟩,
  ⟨4179144,4422673⟩,
  ⟨4179033,4422569⟩,
  ⟨4178923,4422464⟩,
  ⟨4178813,4422360⟩,
  ⟨4178704,4422255⟩,
  ⟨4178594,4422151⟩,
  ⟨4178484,4422046⟩,
  ⟨4178374,4421942⟩,
  ⟨4178264,4421838⟩,
  ⟨4178154,4421733⟩,
  ⟨4178044,4421629⟩,
  ⟨4177935,4421525⟩,
  ⟨4177825,4421420⟩,
  ⟨4177715,4421316⟩,
  ⟨4177605,4421212⟩,
  ⟨4177496,4421108⟩,
  ⟨4177386,4421004⟩,
  ⟨4177276,4420900⟩,
  ⟨4177167,4420795⟩,
  ⟨4177057,4420691⟩,
  ⟨4176948,4420587⟩,
  ⟨4176838,4420483⟩,
  ⟨4176728,4420379⟩,
  ⟨4176619,4420275⟩,
  ⟨4176509,4420171⟩,
  ⟨4176400,4420067⟩,
  ⟨4176291,4419963⟩
]

theorem screenB577900Block04128_04160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04128 screenB577900Boundary04160 screenB577900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4128 screenB577900Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04160_04192 : List CellEndpoint := [
  ⟨4176181,4419859⟩,
  ⟨4176072,4419756⟩,
  ⟨4175962,4419652⟩,
  ⟨4175853,4419548⟩,
  ⟨4175744,4419444⟩,
  ⟨4175635,4419340⟩,
  ⟨4175525,4419236⟩,
  ⟨4175416,4419133⟩,
  ⟨4175307,4419029⟩,
  ⟨4175198,4418925⟩,
  ⟨4175088,4418822⟩,
  ⟨4174979,4418718⟩,
  ⟨4174870,4418614⟩,
  ⟨4174761,4418511⟩,
  ⟨4174652,4418407⟩,
  ⟨4174543,4418304⟩,
  ⟨4174434,4418200⟩,
  ⟨4174325,4418096⟩,
  ⟨4174216,4417993⟩,
  ⟨4174107,4417890⟩,
  ⟨4173998,4417786⟩,
  ⟨4173889,4417683⟩,
  ⟨4173780,4417579⟩,
  ⟨4173671,4417476⟩,
  ⟨4173563,4417372⟩,
  ⟨4173454,4417269⟩,
  ⟨4173345,4417166⟩,
  ⟨4173236,4417062⟩,
  ⟨4173127,4416959⟩,
  ⟨4173019,4416856⟩,
  ⟨4172910,4416753⟩,
  ⟨4172801,4416650⟩
]

theorem screenB577900Block04160_04192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04160 screenB577900Boundary04192 screenB577900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4160 screenB577900Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04192_04224 : List CellEndpoint := [
  ⟨4172693,4416546⟩,
  ⟨4172584,4416443⟩,
  ⟨4172475,4416340⟩,
  ⟨4172367,4416237⟩,
  ⟨4172258,4416134⟩,
  ⟨4172150,4416031⟩,
  ⟨4172041,4415928⟩,
  ⟨4171933,4415825⟩,
  ⟨4171824,4415722⟩,
  ⟨4171716,4415619⟩,
  ⟨4171607,4415516⟩,
  ⟨4171499,4415413⟩,
  ⟨4171391,4415310⟩,
  ⟨4171282,4415207⟩,
  ⟨4171174,4415104⟩,
  ⟨4171066,4415001⟩,
  ⟨4170957,4414898⟩,
  ⟨4170849,4414796⟩,
  ⟨4170741,4414693⟩,
  ⟨4170633,4414590⟩,
  ⟨4170524,4414487⟩,
  ⟨4170416,4414385⟩,
  ⟨4170308,4414282⟩,
  ⟨4170200,4414179⟩,
  ⟨4170092,4414077⟩,
  ⟨4169984,4413974⟩,
  ⟨4169876,4413871⟩,
  ⟨4169768,4413769⟩,
  ⟨4169660,4413666⟩,
  ⟨4169552,4413564⟩,
  ⟨4169444,4413461⟩,
  ⟨4169336,4413359⟩
]

theorem screenB577900Block04192_04224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04192 screenB577900Boundary04224 screenB577900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4192 screenB577900Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04224_04256 : List CellEndpoint := [
  ⟨4169228,4413256⟩,
  ⟨4169120,4413154⟩,
  ⟨4169012,4413051⟩,
  ⟨4168904,4412949⟩,
  ⟨4168797,4412846⟩,
  ⟨4168689,4412744⟩,
  ⟨4168581,4412642⟩,
  ⟨4168473,4412539⟩,
  ⟨4168366,4412437⟩,
  ⟨4168258,4412335⟩,
  ⟨4168150,4412233⟩,
  ⟨4168042,4412130⟩,
  ⟨4167935,4412028⟩,
  ⟨4167827,4411926⟩,
  ⟨4167720,4411824⟩,
  ⟨4167612,4411722⟩,
  ⟨4167505,4411620⟩,
  ⟨4167397,4411517⟩,
  ⟨4167290,4411415⟩,
  ⟨4167182,4411313⟩,
  ⟨4167075,4411211⟩,
  ⟨4166967,4411109⟩,
  ⟨4166860,4411007⟩,
  ⟨4166752,4410905⟩,
  ⟨4166645,4410803⟩,
  ⟨4166538,4410701⟩,
  ⟨4166430,4410599⟩,
  ⟨4166323,4410498⟩,
  ⟨4166216,4410396⟩,
  ⟨4166109,4410294⟩,
  ⟨4166001,4410192⟩,
  ⟨4165894,4410090⟩
]

theorem screenB577900Block04224_04256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04224 screenB577900Boundary04256 screenB577900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4224 screenB577900Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04256_04288 : List CellEndpoint := [
  ⟨4165787,4409989⟩,
  ⟨4165680,4409887⟩,
  ⟨4165573,4409785⟩,
  ⟨4165465,4409683⟩,
  ⟨4165358,4409582⟩,
  ⟨4165251,4409480⟩,
  ⟨4165144,4409378⟩,
  ⟨4165037,4409277⟩,
  ⟨4164930,4409175⟩,
  ⟨4164823,4409074⟩,
  ⟨4164716,4408972⟩,
  ⟨4164609,4408870⟩,
  ⟨4164502,4408769⟩,
  ⟨4164396,4408667⟩,
  ⟨4164289,4408566⟩,
  ⟨4164182,4408465⟩,
  ⟨4164075,4408363⟩,
  ⟨4163968,4408262⟩,
  ⟨4163861,4408160⟩,
  ⟨4163755,4408059⟩,
  ⟨4163648,4407958⟩,
  ⟨4163541,4407856⟩,
  ⟨4163435,4407755⟩,
  ⟨4163328,4407654⟩,
  ⟨4163221,4407552⟩,
  ⟨4163115,4407451⟩,
  ⟨4163008,4407350⟩,
  ⟨4162902,4407249⟩,
  ⟨4162795,4407148⟩,
  ⟨4162688,4407047⟩,
  ⟨4162582,4406945⟩,
  ⟨4162475,4406844⟩
]

theorem screenB577900Block04256_04288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04256 screenB577900Boundary04288 screenB577900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4256 screenB577900Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04288_04320 : List CellEndpoint := [
  ⟨4162369,4406743⟩,
  ⟨4162263,4406642⟩,
  ⟨4162156,4406541⟩,
  ⟨4162050,4406440⟩,
  ⟨4161943,4406339⟩,
  ⟨4161837,4406238⟩,
  ⟨4161731,4406137⟩,
  ⟨4161624,4406036⟩,
  ⟨4161518,4405935⟩,
  ⟨4161412,4405834⟩,
  ⟨4161306,4405734⟩,
  ⟨4161199,4405633⟩,
  ⟨4161093,4405532⟩,
  ⟨4160987,4405431⟩,
  ⟨4160881,4405330⟩,
  ⟨4160775,4405230⟩,
  ⟨4160669,4405129⟩,
  ⟨4160563,4405028⟩,
  ⟨4160457,4404927⟩,
  ⟨4160350,4404827⟩,
  ⟨4160244,4404726⟩,
  ⟨4160138,4404625⟩,
  ⟨4160032,4404525⟩,
  ⟨4159927,4404424⟩,
  ⟨4159821,4404324⟩,
  ⟨4159715,4404223⟩,
  ⟨4159609,4404123⟩,
  ⟨4159503,4404022⟩,
  ⟨4159397,4403922⟩,
  ⟨4159291,4403821⟩,
  ⟨4159186,4403721⟩,
  ⟨4159080,4403620⟩
]

theorem screenB577900Block04288_04320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04288 screenB577900Boundary04320 screenB577900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4288 screenB577900Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04320_04352 : List CellEndpoint := [
  ⟨4158974,4403520⟩,
  ⟨4158868,4403419⟩,
  ⟨4158763,4403319⟩,
  ⟨4158657,4403219⟩,
  ⟨4158551,4403118⟩,
  ⟨4158446,4403018⟩,
  ⟨4158340,4402918⟩,
  ⟨4158234,4402818⟩,
  ⟨4158129,4402717⟩,
  ⟨4158023,4402617⟩,
  ⟨4157918,4402517⟩,
  ⟨4157812,4402417⟩,
  ⟨4157707,4402317⟩,
  ⟨4157601,4402217⟩,
  ⟨4157496,4402116⟩,
  ⟨4157390,4402016⟩,
  ⟨4157285,4401916⟩,
  ⟨4157180,4401816⟩,
  ⟨4157074,4401716⟩,
  ⟨4156969,4401616⟩,
  ⟨4156864,4401516⟩,
  ⟨4156758,4401416⟩,
  ⟨4156653,4401316⟩,
  ⟨4156548,4401216⟩,
  ⟨4156443,4401117⟩,
  ⟨4156337,4401017⟩,
  ⟨4156232,4400917⟩,
  ⟨4156127,4400817⟩,
  ⟨4156022,4400717⟩,
  ⟨4155917,4400617⟩,
  ⟨4155812,4400518⟩,
  ⟨4155707,4400418⟩
]

theorem screenB577900Block04320_04352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04320 screenB577900Boundary04352 screenB577900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4320 screenB577900Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04352_04384 : List CellEndpoint := [
  ⟨4155602,4400318⟩,
  ⟨4155497,4400218⟩,
  ⟨4155391,4400119⟩,
  ⟨4155287,4400019⟩,
  ⟨4155182,4399919⟩,
  ⟨4155077,4399820⟩,
  ⟨4154972,4399720⟩,
  ⟨4154867,4399621⟩,
  ⟨4154762,4399521⟩,
  ⟨4154657,4399422⟩,
  ⟨4154552,4399322⟩,
  ⟨4154447,4399223⟩,
  ⟨4154343,4399123⟩,
  ⟨4154238,4399024⟩,
  ⟨4154133,4398924⟩,
  ⟨4154028,4398825⟩,
  ⟨4153924,4398725⟩,
  ⟨4153819,4398626⟩,
  ⟨4153714,4398527⟩,
  ⟨4153610,4398427⟩,
  ⟨4153505,4398328⟩,
  ⟨4153400,4398229⟩,
  ⟨4153296,4398129⟩,
  ⟨4153191,4398030⟩,
  ⟨4153087,4397931⟩,
  ⟨4152982,4397832⟩,
  ⟨4152878,4397733⟩,
  ⟨4152773,4397633⟩,
  ⟨4152669,4397534⟩,
  ⟨4152564,4397435⟩,
  ⟨4152460,4397336⟩,
  ⟨4152356,4397237⟩
]

theorem screenB577900Block04352_04384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04352 screenB577900Boundary04384 screenB577900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4352 screenB577900Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04384_04416 : List CellEndpoint := [
  ⟨4152251,4397138⟩,
  ⟨4152147,4397039⟩,
  ⟨4152043,4396940⟩,
  ⟨4151938,4396841⟩,
  ⟨4151834,4396742⟩,
  ⟨4151730,4396643⟩,
  ⟨4151626,4396544⟩,
  ⟨4151521,4396445⟩,
  ⟨4151417,4396346⟩,
  ⟨4151313,4396247⟩,
  ⟨4151209,4396148⟩,
  ⟨4151105,4396049⟩,
  ⟨4151001,4395951⟩,
  ⟨4150897,4395852⟩,
  ⟨4150792,4395753⟩,
  ⟨4150688,4395654⟩,
  ⟨4150584,4395556⟩,
  ⟨4150480,4395457⟩,
  ⟨4150376,4395358⟩,
  ⟨4150273,4395259⟩,
  ⟨4150169,4395161⟩,
  ⟨4150065,4395062⟩,
  ⟨4149961,4394964⟩,
  ⟨4149857,4394865⟩,
  ⟨4149753,4394766⟩,
  ⟨4149649,4394668⟩,
  ⟨4149545,4394569⟩,
  ⟨4149442,4394471⟩,
  ⟨4149338,4394372⟩,
  ⟨4149234,4394274⟩,
  ⟨4149130,4394175⟩,
  ⟨4149027,4394077⟩
]

theorem screenB577900Block04384_04416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04384 screenB577900Boundary04416 screenB577900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4384 screenB577900Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04416_04448 : List CellEndpoint := [
  ⟨4148923,4393978⟩,
  ⟨4148819,4393880⟩,
  ⟨4148716,4393782⟩,
  ⟨4148612,4393683⟩,
  ⟨4148508,4393585⟩,
  ⟨4148405,4393487⟩,
  ⟨4148301,4393388⟩,
  ⟨4148198,4393290⟩,
  ⟨4148094,4393192⟩,
  ⟨4147991,4393094⟩,
  ⟨4147887,4392995⟩,
  ⟨4147784,4392897⟩,
  ⟨4147680,4392799⟩,
  ⟨4147577,4392701⟩,
  ⟨4147474,4392603⟩,
  ⟨4147370,4392505⟩,
  ⟨4147267,4392407⟩,
  ⟨4147164,4392309⟩,
  ⟨4147060,4392210⟩,
  ⟨4146957,4392112⟩,
  ⟨4146854,4392014⟩,
  ⟨4146751,4391916⟩,
  ⟨4146647,4391819⟩,
  ⟨4146544,4391721⟩,
  ⟨4146441,4391623⟩,
  ⟨4146338,4391525⟩,
  ⟨4146235,4391427⟩,
  ⟨4146132,4391329⟩,
  ⟨4146028,4391231⟩,
  ⟨4145925,4391133⟩,
  ⟨4145822,4391035⟩,
  ⟨4145719,4390938⟩
]

theorem screenB577900Block04416_04448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04416 screenB577900Boundary04448 screenB577900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4416 screenB577900Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04448_04480 : List CellEndpoint := [
  ⟨4145616,4390840⟩,
  ⟨4145513,4390742⟩,
  ⟨4145410,4390644⟩,
  ⟨4145307,4390547⟩,
  ⟨4145204,4390449⟩,
  ⟨4145102,4390351⟩,
  ⟨4144999,4390254⟩,
  ⟨4144896,4390156⟩,
  ⟨4144793,4390058⟩,
  ⟨4144690,4389961⟩,
  ⟨4144587,4389863⟩,
  ⟨4144485,4389766⟩,
  ⟨4144382,4389668⟩,
  ⟨4144279,4389571⟩,
  ⟨4144176,4389473⟩,
  ⟨4144074,4389376⟩,
  ⟨4143971,4389278⟩,
  ⟨4143868,4389181⟩,
  ⟨4143766,4389083⟩,
  ⟨4143663,4388986⟩,
  ⟨4143560,4388889⟩,
  ⟨4143458,4388791⟩,
  ⟨4143355,4388694⟩,
  ⟨4143253,4388597⟩,
  ⟨4143150,4388499⟩,
  ⟨4143048,4388402⟩,
  ⟨4142945,4388305⟩,
  ⟨4142843,4388208⟩,
  ⟨4142740,4388110⟩,
  ⟨4142638,4388013⟩,
  ⟨4142536,4387916⟩,
  ⟨4142433,4387819⟩
]

theorem screenB577900Block04448_04480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04448 screenB577900Boundary04480 screenB577900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4448 screenB577900Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04480_04512 : List CellEndpoint := [
  ⟨4142331,4387722⟩,
  ⟨4142229,4387625⟩,
  ⟨4142126,4387528⟩,
  ⟨4142024,4387431⟩,
  ⟨4141922,4387333⟩,
  ⟨4141820,4387236⟩,
  ⟨4141717,4387139⟩,
  ⟨4141615,4387042⟩,
  ⟨4141513,4386945⟩,
  ⟨4141411,4386848⟩,
  ⟨4141309,4386752⟩,
  ⟨4141206,4386655⟩,
  ⟨4141104,4386558⟩,
  ⟨4141002,4386461⟩,
  ⟨4140900,4386364⟩,
  ⟨4140798,4386267⟩,
  ⟨4140696,4386170⟩,
  ⟨4140594,4386074⟩,
  ⟨4140492,4385977⟩,
  ⟨4140390,4385880⟩,
  ⟨4140288,4385783⟩,
  ⟨4140186,4385687⟩,
  ⟨4140084,4385590⟩,
  ⟨4139983,4385493⟩,
  ⟨4139881,4385396⟩,
  ⟨4139779,4385300⟩,
  ⟨4139677,4385203⟩,
  ⟨4139575,4385107⟩,
  ⟨4139474,4385010⟩,
  ⟨4139372,4384913⟩,
  ⟨4139270,4384817⟩,
  ⟨4139168,4384720⟩
]

theorem screenB577900Block04480_04512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04480 screenB577900Boundary04512 screenB577900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4480 screenB577900Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04512_04544 : List CellEndpoint := [
  ⟨4139067,4384624⟩,
  ⟨4138965,4384527⟩,
  ⟨4138863,4384431⟩,
  ⟨4138762,4384334⟩,
  ⟨4138660,4384238⟩,
  ⟨4138558,4384142⟩,
  ⟨4138457,4384045⟩,
  ⟨4138355,4383949⟩,
  ⟨4138254,4383853⟩,
  ⟨4138152,4383756⟩,
  ⟨4138051,4383660⟩,
  ⟨4137949,4383564⟩,
  ⟨4137848,4383467⟩,
  ⟨4137746,4383371⟩,
  ⟨4137645,4383275⟩,
  ⟨4137544,4383179⟩,
  ⟨4137442,4383082⟩,
  ⟨4137341,4382986⟩,
  ⟨4137240,4382890⟩,
  ⟨4137138,4382794⟩,
  ⟨4137037,4382698⟩,
  ⟨4136936,4382602⟩,
  ⟨4136834,4382506⟩,
  ⟨4136733,4382410⟩,
  ⟨4136632,4382314⟩,
  ⟨4136531,4382218⟩,
  ⟨4136430,4382122⟩,
  ⟨4136328,4382026⟩,
  ⟨4136227,4381930⟩,
  ⟨4136126,4381834⟩,
  ⟨4136025,4381738⟩,
  ⟨4135924,4381642⟩
]

theorem screenB577900Block04512_04544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04512 screenB577900Boundary04544 screenB577900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4512 screenB577900Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04544_04576 : List CellEndpoint := [
  ⟨4135823,4381546⟩,
  ⟨4135722,4381450⟩,
  ⟨4135621,4381354⟩,
  ⟨4135520,4381258⟩,
  ⟨4135419,4381163⟩,
  ⟨4135318,4381067⟩,
  ⟨4135217,4380971⟩,
  ⟨4135116,4380875⟩,
  ⟨4135015,4380779⟩,
  ⟨4134914,4380684⟩,
  ⟨4134814,4380588⟩,
  ⟨4134713,4380492⟩,
  ⟨4134612,4380397⟩,
  ⟨4134511,4380301⟩,
  ⟨4134410,4380205⟩,
  ⟨4134310,4380110⟩,
  ⟨4134209,4380014⟩,
  ⟨4134108,4379919⟩,
  ⟨4134008,4379823⟩,
  ⟨4133907,4379728⟩,
  ⟨4133806,4379632⟩,
  ⟨4133706,4379537⟩,
  ⟨4133605,4379441⟩,
  ⟨4133504,4379346⟩,
  ⟨4133404,4379250⟩,
  ⟨4133303,4379155⟩,
  ⟨4133203,4379059⟩,
  ⟨4133102,4378964⟩,
  ⟨4133002,4378869⟩,
  ⟨4132901,4378773⟩,
  ⟨4132801,4378678⟩,
  ⟨4132700,4378583⟩
]

theorem screenB577900Block04544_04576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04544 screenB577900Boundary04576 screenB577900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4544 screenB577900Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04576_04608 : List CellEndpoint := [
  ⟨4132600,4378488⟩,
  ⟨4132500,4378392⟩,
  ⟨4132399,4378297⟩,
  ⟨4132299,4378202⟩,
  ⟨4132198,4378107⟩,
  ⟨4132098,4378011⟩,
  ⟨4131998,4377916⟩,
  ⟨4131898,4377821⟩,
  ⟨4131797,4377726⟩,
  ⟨4131697,4377631⟩,
  ⟨4131597,4377536⟩,
  ⟨4131497,4377441⟩,
  ⟨4131396,4377346⟩,
  ⟨4131296,4377251⟩,
  ⟨4131196,4377156⟩,
  ⟨4131096,4377061⟩,
  ⟨4130996,4376966⟩,
  ⟨4130896,4376871⟩,
  ⟨4130796,4376776⟩,
  ⟨4130696,4376681⟩,
  ⟨4130596,4376586⟩,
  ⟨4130496,4376491⟩,
  ⟨4130396,4376396⟩,
  ⟨4130296,4376301⟩,
  ⟨4130196,4376206⟩,
  ⟨4130096,4376112⟩,
  ⟨4129996,4376017⟩,
  ⟨4129896,4375922⟩,
  ⟨4129796,4375827⟩,
  ⟨4129696,4375733⟩,
  ⟨4129597,4375638⟩,
  ⟨4129497,4375543⟩
]

theorem screenB577900Block04576_04608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04576 screenB577900Boundary04608 screenB577900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4576 screenB577900Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04608_04640 : List CellEndpoint := [
  ⟨4129397,4375449⟩,
  ⟨4129297,4375354⟩,
  ⟨4129197,4375259⟩,
  ⟨4129098,4375165⟩,
  ⟨4128998,4375070⟩,
  ⟨4128898,4374975⟩,
  ⟨4128799,4374881⟩,
  ⟨4128699,4374786⟩,
  ⟨4128599,4374692⟩,
  ⟨4128500,4374597⟩,
  ⟨4128400,4374503⟩,
  ⟨4128301,4374408⟩,
  ⟨4128201,4374314⟩,
  ⟨4128101,4374219⟩,
  ⟨4128002,4374125⟩,
  ⟨4127902,4374031⟩,
  ⟨4127803,4373936⟩,
  ⟨4127704,4373842⟩,
  ⟨4127604,4373748⟩,
  ⟨4127505,4373653⟩,
  ⟨4127405,4373559⟩,
  ⟨4127306,4373465⟩,
  ⟨4127207,4373370⟩,
  ⟨4127107,4373276⟩,
  ⟨4127008,4373182⟩,
  ⟨4126909,4373088⟩,
  ⟨4126809,4372993⟩,
  ⟨4126710,4372899⟩,
  ⟨4126611,4372805⟩,
  ⟨4126512,4372711⟩,
  ⟨4126412,4372617⟩,
  ⟨4126313,4372523⟩
]

theorem screenB577900Block04608_04640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04608 screenB577900Boundary04640 screenB577900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4608 screenB577900Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04640_04672 : List CellEndpoint := [
  ⟨4126214,4372429⟩,
  ⟨4126115,4372335⟩,
  ⟨4126016,4372241⟩,
  ⟨4125917,4372146⟩,
  ⟨4125817,4372052⟩,
  ⟨4125718,4371958⟩,
  ⟨4125619,4371865⟩,
  ⟨4125520,4371771⟩,
  ⟨4125421,4371677⟩,
  ⟨4125322,4371583⟩,
  ⟨4125223,4371489⟩,
  ⟨4125124,4371395⟩,
  ⟨4125025,4371301⟩,
  ⟨4124926,4371207⟩,
  ⟨4124828,4371113⟩,
  ⟨4124729,4371020⟩,
  ⟨4124630,4370926⟩,
  ⟨4124531,4370832⟩,
  ⟨4124432,4370738⟩,
  ⟨4124333,4370645⟩,
  ⟨4124235,4370551⟩,
  ⟨4124136,4370457⟩,
  ⟨4124037,4370363⟩,
  ⟨4123938,4370270⟩,
  ⟨4123840,4370176⟩,
  ⟨4123741,4370083⟩,
  ⟨4123642,4369989⟩,
  ⟨4123544,4369895⟩,
  ⟨4123445,4369802⟩,
  ⟨4123346,4369708⟩,
  ⟨4123248,4369615⟩,
  ⟨4123149,4369521⟩
]

theorem screenB577900Block04640_04672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04640 screenB577900Boundary04672 screenB577900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4640 screenB577900Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04672_04704 : List CellEndpoint := [
  ⟨4123051,4369428⟩,
  ⟨4122952,4369334⟩,
  ⟨4122854,4369241⟩,
  ⟨4122755,4369147⟩,
  ⟨4122657,4369054⟩,
  ⟨4122558,4368960⟩,
  ⟨4122460,4368867⟩,
  ⟨4122361,4368774⟩,
  ⟨4122263,4368680⟩,
  ⟨4122164,4368587⟩,
  ⟨4122066,4368494⟩,
  ⟨4121968,4368400⟩,
  ⟨4121869,4368307⟩,
  ⟨4121771,4368214⟩,
  ⟨4121673,4368121⟩,
  ⟨4121574,4368027⟩,
  ⟨4121476,4367934⟩,
  ⟨4121378,4367841⟩,
  ⟨4121280,4367748⟩,
  ⟨4121182,4367655⟩,
  ⟨4121083,4367561⟩,
  ⟨4120985,4367468⟩,
  ⟨4120887,4367375⟩,
  ⟨4120789,4367282⟩,
  ⟨4120691,4367189⟩,
  ⟨4120593,4367096⟩,
  ⟨4120495,4367003⟩,
  ⟨4120397,4366910⟩,
  ⟨4120299,4366817⟩,
  ⟨4120201,4366724⟩,
  ⟨4120103,4366631⟩,
  ⟨4120005,4366538⟩
]

theorem screenB577900Block04672_04704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04672 screenB577900Boundary04704 screenB577900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4672 screenB577900Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04704_04736 : List CellEndpoint := [
  ⟨4119907,4366445⟩,
  ⟨4119809,4366352⟩,
  ⟨4119711,4366259⟩,
  ⟨4119613,4366167⟩,
  ⟨4119515,4366074⟩,
  ⟨4119417,4365981⟩,
  ⟨4119319,4365888⟩,
  ⟨4119221,4365795⟩,
  ⟨4119124,4365703⟩,
  ⟨4119026,4365610⟩,
  ⟨4118928,4365517⟩,
  ⟨4118830,4365424⟩,
  ⟨4118733,4365332⟩,
  ⟨4118635,4365239⟩,
  ⟨4118537,4365146⟩,
  ⟨4118439,4365054⟩,
  ⟨4118342,4364961⟩,
  ⟨4118244,4364868⟩,
  ⟨4118147,4364776⟩,
  ⟨4118049,4364683⟩,
  ⟨4117951,4364591⟩,
  ⟨4117854,4364498⟩,
  ⟨4117756,4364406⟩,
  ⟨4117659,4364313⟩,
  ⟨4117561,4364221⟩,
  ⟨4117464,4364128⟩,
  ⟨4117366,4364036⟩,
  ⟨4117269,4363943⟩,
  ⟨4117171,4363851⟩,
  ⟨4117074,4363758⟩,
  ⟨4116977,4363666⟩,
  ⟨4116879,4363574⟩
]

theorem screenB577900Block04704_04736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04704 screenB577900Boundary04736 screenB577900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4704 screenB577900Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04736_04768 : List CellEndpoint := [
  ⟨4116782,4363481⟩,
  ⟨4116684,4363389⟩,
  ⟨4116587,4363297⟩,
  ⟨4116490,4363204⟩,
  ⟨4116393,4363112⟩,
  ⟨4116295,4363020⟩,
  ⟨4116198,4362927⟩,
  ⟨4116101,4362835⟩,
  ⟨4116004,4362743⟩,
  ⟨4115906,4362651⟩,
  ⟨4115809,4362559⟩,
  ⟨4115712,4362467⟩,
  ⟨4115615,4362374⟩,
  ⟨4115518,4362282⟩,
  ⟨4115421,4362190⟩,
  ⟨4115324,4362098⟩,
  ⟨4115226,4362006⟩,
  ⟨4115129,4361914⟩,
  ⟨4115032,4361822⟩,
  ⟨4114935,4361730⟩,
  ⟨4114838,4361638⟩,
  ⟨4114741,4361546⟩,
  ⟨4114644,4361454⟩,
  ⟨4114548,4361362⟩,
  ⟨4114451,4361270⟩,
  ⟨4114354,4361178⟩,
  ⟨4114257,4361086⟩,
  ⟨4114160,4360994⟩,
  ⟨4114063,4360903⟩,
  ⟨4113966,4360811⟩,
  ⟨4113869,4360719⟩,
  ⟨4113773,4360627⟩
]

theorem screenB577900Block04736_04768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04736 screenB577900Boundary04768 screenB577900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4736 screenB577900Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04768_04800 : List CellEndpoint := [
  ⟨4113676,4360535⟩,
  ⟨4113579,4360444⟩,
  ⟨4113482,4360352⟩,
  ⟨4113386,4360260⟩,
  ⟨4113289,4360168⟩,
  ⟨4113192,4360077⟩,
  ⟨4113096,4359985⟩,
  ⟨4112999,4359893⟩,
  ⟨4112902,4359802⟩,
  ⟨4112806,4359710⟩,
  ⟨4112709,4359618⟩,
  ⟨4112613,4359527⟩,
  ⟨4112516,4359435⟩,
  ⟨4112419,4359344⟩,
  ⟨4112323,4359252⟩,
  ⟨4112226,4359161⟩,
  ⟨4112130,4359069⟩,
  ⟨4112033,4358978⟩,
  ⟨4111937,4358886⟩,
  ⟨4111841,4358795⟩,
  ⟨4111744,4358703⟩,
  ⟨4111648,4358612⟩,
  ⟨4111551,4358520⟩,
  ⟨4111455,4358429⟩,
  ⟨4111359,4358338⟩,
  ⟨4111262,4358246⟩,
  ⟨4111166,4358155⟩,
  ⟨4111070,4358064⟩,
  ⟨4110973,4357972⟩,
  ⟨4110877,4357881⟩,
  ⟨4110781,4357790⟩,
  ⟨4110685,4357699⟩
]

theorem screenB577900Block04768_04800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04768 screenB577900Boundary04800 screenB577900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4768 screenB577900Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04800_04832 : List CellEndpoint := [
  ⟨4110589,4357607⟩,
  ⟨4110492,4357516⟩,
  ⟨4110396,4357425⟩,
  ⟨4110300,4357334⟩,
  ⟨4110204,4357243⟩,
  ⟨4110108,4357151⟩,
  ⟨4110012,4357060⟩,
  ⟨4109916,4356969⟩,
  ⟨4109820,4356878⟩,
  ⟨4109724,4356787⟩,
  ⟨4109628,4356696⟩,
  ⟨4109532,4356605⟩,
  ⟨4109436,4356514⟩,
  ⟨4109340,4356423⟩,
  ⟨4109244,4356332⟩,
  ⟨4109148,4356241⟩,
  ⟨4109052,4356150⟩,
  ⟨4108956,4356059⟩,
  ⟨4108860,4355968⟩,
  ⟨4108764,4355877⟩,
  ⟨4108668,4355786⟩,
  ⟨4108573,4355695⟩,
  ⟨4108477,4355605⟩,
  ⟨4108381,4355514⟩,
  ⟨4108285,4355423⟩,
  ⟨4108189,4355332⟩,
  ⟨4108094,4355241⟩,
  ⟨4107998,4355151⟩,
  ⟨4107902,4355060⟩,
  ⟨4107807,4354969⟩,
  ⟨4107711,4354878⟩,
  ⟨4107615,4354788⟩
]

theorem screenB577900Block04800_04832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04800 screenB577900Boundary04832 screenB577900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4800 screenB577900Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04832_04864 : List CellEndpoint := [
  ⟨4107520,4354697⟩,
  ⟨4107424,4354606⟩,
  ⟨4107329,4354516⟩,
  ⟨4107233,4354425⟩,
  ⟨4107137,4354334⟩,
  ⟨4107042,4354244⟩,
  ⟨4106946,4354153⟩,
  ⟨4106851,4354063⟩,
  ⟨4106755,4353972⟩,
  ⟨4106660,4353882⟩,
  ⟨4106564,4353791⟩,
  ⟨4106469,4353701⟩,
  ⟨4106374,4353610⟩,
  ⟨4106278,4353520⟩,
  ⟨4106183,4353429⟩,
  ⟨4106087,4353339⟩,
  ⟨4105992,4353248⟩,
  ⟨4105897,4353158⟩,
  ⟨4105801,4353068⟩,
  ⟨4105706,4352977⟩,
  ⟨4105611,4352887⟩,
  ⟨4105516,4352797⟩,
  ⟨4105420,4352706⟩,
  ⟨4105325,4352616⟩,
  ⟨4105230,4352526⟩,
  ⟨4105135,4352435⟩,
  ⟨4105040,4352345⟩,
  ⟨4104945,4352255⟩,
  ⟨4104849,4352165⟩,
  ⟨4104754,4352075⟩,
  ⟨4104659,4351984⟩,
  ⟨4104564,4351894⟩
]

theorem screenB577900Block04832_04864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04832 screenB577900Boundary04864 screenB577900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4832 screenB577900Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04864_04896 : List CellEndpoint := [
  ⟨4104469,4351804⟩,
  ⟨4104374,4351714⟩,
  ⟨4104279,4351624⟩,
  ⟨4104184,4351534⟩,
  ⟨4104089,4351444⟩,
  ⟨4103994,4351354⟩,
  ⟨4103899,4351264⟩,
  ⟨4103804,4351174⟩,
  ⟨4103709,4351084⟩,
  ⟨4103614,4350994⟩,
  ⟨4103519,4350904⟩,
  ⟨4103425,4350814⟩,
  ⟨4103330,4350724⟩,
  ⟨4103235,4350634⟩,
  ⟨4103140,4350544⟩,
  ⟨4103045,4350454⟩,
  ⟨4102950,4350364⟩,
  ⟨4102856,4350274⟩,
  ⟨4102761,4350184⟩,
  ⟨4102666,4350095⟩,
  ⟨4102571,4350005⟩,
  ⟨4102477,4349915⟩,
  ⟨4102382,4349825⟩,
  ⟨4102287,4349736⟩,
  ⟨4102193,4349646⟩,
  ⟨4102098,4349556⟩,
  ⟨4102004,4349466⟩,
  ⟨4101909,4349377⟩,
  ⟨4101814,4349287⟩,
  ⟨4101720,4349197⟩,
  ⟨4101625,4349108⟩,
  ⟨4101531,4349018⟩
]

theorem screenB577900Block04864_04896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04864 screenB577900Boundary04896 screenB577900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4864 screenB577900Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04896_04928 : List CellEndpoint := [
  ⟨4101436,4348929⟩,
  ⟨4101342,4348839⟩,
  ⟨4101247,4348749⟩,
  ⟨4101153,4348660⟩,
  ⟨4101058,4348570⟩,
  ⟨4100964,4348481⟩,
  ⟨4100870,4348391⟩,
  ⟨4100775,4348302⟩,
  ⟨4100681,4348212⟩,
  ⟨4100587,4348123⟩,
  ⟨4100492,4348033⟩,
  ⟨4100398,4347944⟩,
  ⟨4100304,4347855⟩,
  ⟨4100209,4347765⟩,
  ⟨4100115,4347676⟩,
  ⟨4100021,4347586⟩,
  ⟨4099927,4347497⟩,
  ⟨4099832,4347408⟩,
  ⟨4099738,4347318⟩,
  ⟨4099644,4347229⟩,
  ⟨4099550,4347140⟩,
  ⟨4099456,4347051⟩,
  ⟨4099362,4346961⟩,
  ⟨4099267,4346872⟩,
  ⟨4099173,4346783⟩,
  ⟨4099079,4346694⟩,
  ⟨4098985,4346605⟩,
  ⟨4098891,4346515⟩,
  ⟨4098797,4346426⟩,
  ⟨4098703,4346337⟩,
  ⟨4098609,4346248⟩,
  ⟨4098515,4346159⟩
]

theorem screenB577900Block04896_04928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04896 screenB577900Boundary04928 screenB577900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4896 screenB577900Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04928_04960 : List CellEndpoint := [
  ⟨4098421,4346070⟩,
  ⟨4098327,4345981⟩,
  ⟨4098233,4345892⟩,
  ⟨4098140,4345803⟩,
  ⟨4098046,4345714⟩,
  ⟨4097952,4345625⟩,
  ⟨4097858,4345536⟩,
  ⟨4097764,4345447⟩,
  ⟨4097670,4345358⟩,
  ⟨4097576,4345269⟩,
  ⟨4097483,4345180⟩,
  ⟨4097389,4345091⟩,
  ⟨4097295,4345002⟩,
  ⟨4097201,4344913⟩,
  ⟨4097108,4344825⟩,
  ⟨4097014,4344736⟩,
  ⟨4096920,4344647⟩,
  ⟨4096827,4344558⟩,
  ⟨4096733,4344469⟩,
  ⟨4096639,4344381⟩,
  ⟨4096546,4344292⟩,
  ⟨4096452,4344203⟩,
  ⟨4096359,4344114⟩,
  ⟨4096265,4344026⟩,
  ⟨4096172,4343937⟩,
  ⟨4096078,4343848⟩,
  ⟨4095984,4343760⟩,
  ⟨4095891,4343671⟩,
  ⟨4095798,4343582⟩,
  ⟨4095704,4343494⟩,
  ⟨4095611,4343405⟩,
  ⟨4095517,4343317⟩
]

theorem screenB577900Block04928_04960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04928 screenB577900Boundary04960 screenB577900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4928 screenB577900Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04960_04992 : List CellEndpoint := [
  ⟨4095424,4343228⟩,
  ⟨4095330,4343140⟩,
  ⟨4095237,4343051⟩,
  ⟨4095144,4342962⟩,
  ⟨4095050,4342874⟩,
  ⟨4094957,4342786⟩,
  ⟨4094864,4342697⟩,
  ⟨4094770,4342609⟩,
  ⟨4094677,4342520⟩,
  ⟨4094584,4342432⟩,
  ⟨4094491,4342343⟩,
  ⟨4094397,4342255⟩,
  ⟨4094304,4342167⟩,
  ⟨4094211,4342078⟩,
  ⟨4094118,4341990⟩,
  ⟨4094025,4341902⟩,
  ⟨4093932,4341813⟩,
  ⟨4093838,4341725⟩,
  ⟨4093745,4341637⟩,
  ⟨4093652,4341549⟩,
  ⟨4093559,4341460⟩,
  ⟨4093466,4341372⟩,
  ⟨4093373,4341284⟩,
  ⟨4093280,4341196⟩,
  ⟨4093187,4341108⟩,
  ⟨4093094,4341019⟩,
  ⟨4093001,4340931⟩,
  ⟨4092908,4340843⟩,
  ⟨4092815,4340755⟩,
  ⟨4092722,4340667⟩,
  ⟨4092629,4340579⟩,
  ⟨4092536,4340491⟩
]

theorem screenB577900Block04960_04992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04960 screenB577900Boundary04992 screenB577900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4960 screenB577900Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04992_05024 : List CellEndpoint := [
  ⟨4092444,4340403⟩,
  ⟨4092351,4340315⟩,
  ⟨4092258,4340227⟩,
  ⟨4092165,4340139⟩,
  ⟨4092072,4340051⟩,
  ⟨4091979,4339963⟩,
  ⟨4091887,4339875⟩,
  ⟨4091794,4339787⟩,
  ⟨4091701,4339699⟩,
  ⟨4091608,4339611⟩,
  ⟨4091516,4339523⟩,
  ⟨4091423,4339435⟩,
  ⟨4091330,4339348⟩,
  ⟨4091238,4339260⟩,
  ⟨4091145,4339172⟩,
  ⟨4091052,4339084⟩,
  ⟨4090960,4338996⟩,
  ⟨4090867,4338909⟩,
  ⟨4090775,4338821⟩,
  ⟨4090682,4338733⟩,
  ⟨4090590,4338645⟩,
  ⟨4090497,4338558⟩,
  ⟨4090405,4338470⟩,
  ⟨4090312,4338382⟩,
  ⟨4090220,4338295⟩,
  ⟨4090127,4338207⟩,
  ⟨4090035,4338119⟩,
  ⟨4089942,4338032⟩,
  ⟨4089850,4337944⟩,
  ⟨4089757,4337857⟩,
  ⟨4089665,4337769⟩,
  ⟨4089573,4337681⟩
]

theorem screenB577900Block04992_05024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04992 screenB577900Boundary05024 screenB577900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4992 screenB577900Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05024_05056 : List CellEndpoint := [
  ⟨4089480,4337594⟩,
  ⟨4089388,4337506⟩,
  ⟨4089296,4337419⟩,
  ⟨4089203,4337331⟩,
  ⟨4089111,4337244⟩,
  ⟨4089019,4337157⟩,
  ⟨4088927,4337069⟩,
  ⟨4088834,4336982⟩,
  ⟨4088742,4336894⟩,
  ⟨4088650,4336807⟩,
  ⟨4088558,4336720⟩,
  ⟨4088466,4336632⟩,
  ⟨4088374,4336545⟩,
  ⟨4088281,4336457⟩,
  ⟨4088189,4336370⟩,
  ⟨4088097,4336283⟩,
  ⟨4088005,4336196⟩,
  ⟨4087913,4336108⟩,
  ⟨4087821,4336021⟩,
  ⟨4087729,4335934⟩,
  ⟨4087637,4335847⟩,
  ⟨4087545,4335759⟩,
  ⟨4087453,4335672⟩,
  ⟨4087361,4335585⟩,
  ⟨4087269,4335498⟩,
  ⟨4087177,4335411⟩,
  ⟨4087085,4335324⟩,
  ⟨4086993,4335237⟩,
  ⟨4086901,4335149⟩,
  ⟨4086810,4335062⟩,
  ⟨4086718,4334975⟩,
  ⟨4086626,4334888⟩
]

theorem screenB577900Block05024_05056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05024 screenB577900Boundary05056 screenB577900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5024 screenB577900Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05056_05088 : List CellEndpoint := [
  ⟨4086534,4334801⟩,
  ⟨4086442,4334714⟩,
  ⟨4086351,4334627⟩,
  ⟨4086259,4334540⟩,
  ⟨4086167,4334453⟩,
  ⟨4086075,4334366⟩,
  ⟨4085984,4334279⟩,
  ⟨4085892,4334193⟩,
  ⟨4085800,4334106⟩,
  ⟨4085708,4334019⟩,
  ⟨4085617,4333932⟩,
  ⟨4085525,4333845⟩,
  ⟨4085434,4333758⟩,
  ⟨4085342,4333671⟩,
  ⟨4085250,4333585⟩,
  ⟨4085159,4333498⟩,
  ⟨4085067,4333411⟩,
  ⟨4084976,4333324⟩,
  ⟨4084884,4333237⟩,
  ⟨4084793,4333151⟩,
  ⟨4084701,4333064⟩,
  ⟨4084610,4332977⟩,
  ⟨4084518,4332891⟩,
  ⟨4084427,4332804⟩,
  ⟨4084335,4332717⟩,
  ⟨4084244,4332631⟩,
  ⟨4084153,4332544⟩,
  ⟨4084061,4332457⟩,
  ⟨4083970,4332371⟩,
  ⟨4083878,4332284⟩,
  ⟨4083787,4332198⟩,
  ⟨4083696,4332111⟩
]

theorem screenB577900Block05056_05088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05056 screenB577900Boundary05088 screenB577900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5056 screenB577900Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows05088_05120 : List CellEndpoint := [
  ⟨4083604,4332025⟩,
  ⟨4083513,4331938⟩,
  ⟨4083422,4331852⟩,
  ⟨4083331,4331765⟩,
  ⟨4083239,4331679⟩,
  ⟨4083148,4331592⟩,
  ⟨4083057,4331506⟩,
  ⟨4082966,4331419⟩,
  ⟨4082875,4331333⟩,
  ⟨4082783,4331246⟩,
  ⟨4082692,4331160⟩,
  ⟨4082601,4331074⟩,
  ⟨4082510,4330987⟩,
  ⟨4082419,4330901⟩,
  ⟨4082328,4330815⟩,
  ⟨4082237,4330728⟩,
  ⟨4082146,4330642⟩,
  ⟨4082055,4330556⟩,
  ⟨4081964,4330470⟩,
  ⟨4081873,4330383⟩,
  ⟨4081782,4330297⟩,
  ⟨4081691,4330211⟩,
  ⟨4081600,4330125⟩,
  ⟨4081509,4330039⟩,
  ⟨4081418,4329952⟩,
  ⟨4081327,4329866⟩,
  ⟨4081236,4329780⟩,
  ⟨4081145,4329694⟩,
  ⟨4081055,4329608⟩,
  ⟨4080964,4329522⟩,
  ⟨4080873,4329436⟩,
  ⟨4080782,4329350⟩
]

theorem screenB577900Block05088_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05088 screenB577900Boundary05120 screenB577900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 5088 screenB577900Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04096_04160 : List CellEndpoint := screenB577900Rows04096_04128++screenB577900Rows04128_04160
theorem screenB577900Block04096_04160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary04160 screenB577900Rows04096_04160 :=
  screenB577900Block04096_04128.append screenB577900Block04128_04160

def screenB577900Rows04160_04224 : List CellEndpoint := screenB577900Rows04160_04192++screenB577900Rows04192_04224
theorem screenB577900Block04160_04224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04160 screenB577900Boundary04224 screenB577900Rows04160_04224 :=
  screenB577900Block04160_04192.append screenB577900Block04192_04224

def screenB577900Rows04096_04224 : List CellEndpoint := screenB577900Rows04096_04160++screenB577900Rows04160_04224
theorem screenB577900Block04096_04224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary04224 screenB577900Rows04096_04224 :=
  screenB577900Block04096_04160.append screenB577900Block04160_04224

def screenB577900Rows04224_04288 : List CellEndpoint := screenB577900Rows04224_04256++screenB577900Rows04256_04288
theorem screenB577900Block04224_04288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04224 screenB577900Boundary04288 screenB577900Rows04224_04288 :=
  screenB577900Block04224_04256.append screenB577900Block04256_04288

def screenB577900Rows04288_04352 : List CellEndpoint := screenB577900Rows04288_04320++screenB577900Rows04320_04352
theorem screenB577900Block04288_04352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04288 screenB577900Boundary04352 screenB577900Rows04288_04352 :=
  screenB577900Block04288_04320.append screenB577900Block04320_04352

def screenB577900Rows04224_04352 : List CellEndpoint := screenB577900Rows04224_04288++screenB577900Rows04288_04352
theorem screenB577900Block04224_04352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04224 screenB577900Boundary04352 screenB577900Rows04224_04352 :=
  screenB577900Block04224_04288.append screenB577900Block04288_04352

def screenB577900Rows04096_04352 : List CellEndpoint := screenB577900Rows04096_04224++screenB577900Rows04224_04352
theorem screenB577900Block04096_04352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary04352 screenB577900Rows04096_04352 :=
  screenB577900Block04096_04224.append screenB577900Block04224_04352

def screenB577900Rows04352_04416 : List CellEndpoint := screenB577900Rows04352_04384++screenB577900Rows04384_04416
theorem screenB577900Block04352_04416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04352 screenB577900Boundary04416 screenB577900Rows04352_04416 :=
  screenB577900Block04352_04384.append screenB577900Block04384_04416

def screenB577900Rows04416_04480 : List CellEndpoint := screenB577900Rows04416_04448++screenB577900Rows04448_04480
theorem screenB577900Block04416_04480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04416 screenB577900Boundary04480 screenB577900Rows04416_04480 :=
  screenB577900Block04416_04448.append screenB577900Block04448_04480

def screenB577900Rows04352_04480 : List CellEndpoint := screenB577900Rows04352_04416++screenB577900Rows04416_04480
theorem screenB577900Block04352_04480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04352 screenB577900Boundary04480 screenB577900Rows04352_04480 :=
  screenB577900Block04352_04416.append screenB577900Block04416_04480

def screenB577900Rows04480_04544 : List CellEndpoint := screenB577900Rows04480_04512++screenB577900Rows04512_04544
theorem screenB577900Block04480_04544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04480 screenB577900Boundary04544 screenB577900Rows04480_04544 :=
  screenB577900Block04480_04512.append screenB577900Block04512_04544

def screenB577900Rows04544_04608 : List CellEndpoint := screenB577900Rows04544_04576++screenB577900Rows04576_04608
theorem screenB577900Block04544_04608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04544 screenB577900Boundary04608 screenB577900Rows04544_04608 :=
  screenB577900Block04544_04576.append screenB577900Block04576_04608

def screenB577900Rows04480_04608 : List CellEndpoint := screenB577900Rows04480_04544++screenB577900Rows04544_04608
theorem screenB577900Block04480_04608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04480 screenB577900Boundary04608 screenB577900Rows04480_04608 :=
  screenB577900Block04480_04544.append screenB577900Block04544_04608

def screenB577900Rows04352_04608 : List CellEndpoint := screenB577900Rows04352_04480++screenB577900Rows04480_04608
theorem screenB577900Block04352_04608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04352 screenB577900Boundary04608 screenB577900Rows04352_04608 :=
  screenB577900Block04352_04480.append screenB577900Block04480_04608

def screenB577900Rows04096_04608 : List CellEndpoint := screenB577900Rows04096_04352++screenB577900Rows04352_04608
theorem screenB577900Block04096_04608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary04608 screenB577900Rows04096_04608 :=
  screenB577900Block04096_04352.append screenB577900Block04352_04608

def screenB577900Rows04608_04672 : List CellEndpoint := screenB577900Rows04608_04640++screenB577900Rows04640_04672
theorem screenB577900Block04608_04672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04608 screenB577900Boundary04672 screenB577900Rows04608_04672 :=
  screenB577900Block04608_04640.append screenB577900Block04640_04672

def screenB577900Rows04672_04736 : List CellEndpoint := screenB577900Rows04672_04704++screenB577900Rows04704_04736
theorem screenB577900Block04672_04736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04672 screenB577900Boundary04736 screenB577900Rows04672_04736 :=
  screenB577900Block04672_04704.append screenB577900Block04704_04736

def screenB577900Rows04608_04736 : List CellEndpoint := screenB577900Rows04608_04672++screenB577900Rows04672_04736
theorem screenB577900Block04608_04736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04608 screenB577900Boundary04736 screenB577900Rows04608_04736 :=
  screenB577900Block04608_04672.append screenB577900Block04672_04736

def screenB577900Rows04736_04800 : List CellEndpoint := screenB577900Rows04736_04768++screenB577900Rows04768_04800
theorem screenB577900Block04736_04800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04736 screenB577900Boundary04800 screenB577900Rows04736_04800 :=
  screenB577900Block04736_04768.append screenB577900Block04768_04800

def screenB577900Rows04800_04864 : List CellEndpoint := screenB577900Rows04800_04832++screenB577900Rows04832_04864
theorem screenB577900Block04800_04864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04800 screenB577900Boundary04864 screenB577900Rows04800_04864 :=
  screenB577900Block04800_04832.append screenB577900Block04832_04864

def screenB577900Rows04736_04864 : List CellEndpoint := screenB577900Rows04736_04800++screenB577900Rows04800_04864
theorem screenB577900Block04736_04864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04736 screenB577900Boundary04864 screenB577900Rows04736_04864 :=
  screenB577900Block04736_04800.append screenB577900Block04800_04864

def screenB577900Rows04608_04864 : List CellEndpoint := screenB577900Rows04608_04736++screenB577900Rows04736_04864
theorem screenB577900Block04608_04864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04608 screenB577900Boundary04864 screenB577900Rows04608_04864 :=
  screenB577900Block04608_04736.append screenB577900Block04736_04864

def screenB577900Rows04864_04928 : List CellEndpoint := screenB577900Rows04864_04896++screenB577900Rows04896_04928
theorem screenB577900Block04864_04928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04864 screenB577900Boundary04928 screenB577900Rows04864_04928 :=
  screenB577900Block04864_04896.append screenB577900Block04896_04928

def screenB577900Rows04928_04992 : List CellEndpoint := screenB577900Rows04928_04960++screenB577900Rows04960_04992
theorem screenB577900Block04928_04992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04928 screenB577900Boundary04992 screenB577900Rows04928_04992 :=
  screenB577900Block04928_04960.append screenB577900Block04960_04992

def screenB577900Rows04864_04992 : List CellEndpoint := screenB577900Rows04864_04928++screenB577900Rows04928_04992
theorem screenB577900Block04864_04992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04864 screenB577900Boundary04992 screenB577900Rows04864_04992 :=
  screenB577900Block04864_04928.append screenB577900Block04928_04992

def screenB577900Rows04992_05056 : List CellEndpoint := screenB577900Rows04992_05024++screenB577900Rows05024_05056
theorem screenB577900Block04992_05056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04992 screenB577900Boundary05056 screenB577900Rows04992_05056 :=
  screenB577900Block04992_05024.append screenB577900Block05024_05056

def screenB577900Rows05056_05120 : List CellEndpoint := screenB577900Rows05056_05088++screenB577900Rows05088_05120
theorem screenB577900Block05056_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary05056 screenB577900Boundary05120 screenB577900Rows05056_05120 :=
  screenB577900Block05056_05088.append screenB577900Block05088_05120

def screenB577900Rows04992_05120 : List CellEndpoint := screenB577900Rows04992_05056++screenB577900Rows05056_05120
theorem screenB577900Block04992_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04992 screenB577900Boundary05120 screenB577900Rows04992_05120 :=
  screenB577900Block04992_05056.append screenB577900Block05056_05120

def screenB577900Rows04864_05120 : List CellEndpoint := screenB577900Rows04864_04992++screenB577900Rows04992_05120
theorem screenB577900Block04864_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04864 screenB577900Boundary05120 screenB577900Rows04864_05120 :=
  screenB577900Block04864_04992.append screenB577900Block04992_05120

def screenB577900Rows04608_05120 : List CellEndpoint := screenB577900Rows04608_04864++screenB577900Rows04864_05120
theorem screenB577900Block04608_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04608 screenB577900Boundary05120 screenB577900Rows04608_05120 :=
  screenB577900Block04608_04864.append screenB577900Block04864_05120

def screenB577900Rows04096_05120 : List CellEndpoint := screenB577900Rows04096_04608++screenB577900Rows04608_05120
theorem screenB577900Block04096_05120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary05120 screenB577900Rows04096_05120 :=
  screenB577900Block04096_04608.append screenB577900Block04608_05120

end V8.RealModel.ScreenGrid
