import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows04096_04128 : List CellEndpoint := [
  ⟨4175405,4419124⟩,
  ⟨4175294,4419018⟩,
  ⟨4175183,4418913⟩,
  ⟨4175072,4418807⟩,
  ⟨4174960,4418702⟩,
  ⟨4174849,4418596⟩,
  ⟨4174738,4418491⟩,
  ⟨4174628,4418386⟩,
  ⟨4174517,4418280⟩,
  ⟨4174406,4418175⟩,
  ⟨4174295,4418070⟩,
  ⟨4174184,4417964⟩,
  ⟨4174073,4417859⟩,
  ⟨4173962,4417754⟩,
  ⟨4173851,4417649⟩,
  ⟨4173741,4417543⟩,
  ⟨4173630,4417438⟩,
  ⟨4173519,4417333⟩,
  ⟨4173409,4417228⟩,
  ⟨4173298,4417123⟩,
  ⟨4173187,4417018⟩,
  ⟨4173077,4416913⟩,
  ⟨4172966,4416808⟩,
  ⟨4172855,4416703⟩,
  ⟨4172745,4416598⟩,
  ⟨4172634,4416493⟩,
  ⟨4172524,4416388⟩,
  ⟨4172413,4416283⟩,
  ⟨4172303,4416178⟩,
  ⟨4172192,4416073⟩,
  ⟨4172082,4415968⟩,
  ⟨4171972,4415863⟩
]

theorem screenB558500Block04096_04128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary04128 screenB558500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4096 screenB558500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04128_04160 : List CellEndpoint := [
  ⟨4171861,4415759⟩,
  ⟨4171751,4415654⟩,
  ⟨4171641,4415549⟩,
  ⟨4171530,4415444⟩,
  ⟨4171420,4415340⟩,
  ⟨4171310,4415235⟩,
  ⟨4171200,4415130⟩,
  ⟨4171089,4415026⟩,
  ⟨4170979,4414921⟩,
  ⟨4170869,4414816⟩,
  ⟨4170759,4414712⟩,
  ⟨4170649,4414607⟩,
  ⟨4170539,4414503⟩,
  ⟨4170429,4414398⟩,
  ⟨4170319,4414294⟩,
  ⟨4170209,4414189⟩,
  ⟨4170099,4414085⟩,
  ⟨4169989,4413980⟩,
  ⟨4169879,4413876⟩,
  ⟨4169769,4413772⟩,
  ⟨4169659,4413667⟩,
  ⟨4169549,4413563⟩,
  ⟨4169440,4413459⟩,
  ⟨4169330,4413354⟩,
  ⟨4169220,4413250⟩,
  ⟨4169110,4413146⟩,
  ⟨4169000,4413042⟩,
  ⟨4168891,4412938⟩,
  ⟨4168781,4412833⟩,
  ⟨4168671,4412729⟩,
  ⟨4168562,4412625⟩,
  ⟨4168452,4412521⟩
]

theorem screenB558500Block04128_04160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04128 screenB558500Boundary04160 screenB558500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4128 screenB558500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04160_04192 : List CellEndpoint := [
  ⟨4168343,4412417⟩,
  ⟨4168233,4412313⟩,
  ⟨4168123,4412209⟩,
  ⟨4168014,4412105⟩,
  ⟨4167904,4412001⟩,
  ⟨4167795,4411897⟩,
  ⟨4167685,4411793⟩,
  ⟨4167576,4411689⟩,
  ⟨4167467,4411585⟩,
  ⟨4167357,4411481⟩,
  ⟨4167248,4411378⟩,
  ⟨4167139,4411274⟩,
  ⟨4167029,4411170⟩,
  ⟨4166920,4411066⟩,
  ⟨4166811,4410962⟩,
  ⟨4166701,4410859⟩,
  ⟨4166592,4410755⟩,
  ⟨4166483,4410651⟩,
  ⟨4166374,4410548⟩,
  ⟨4166265,4410444⟩,
  ⟨4166156,4410340⟩,
  ⟨4166047,4410237⟩,
  ⟨4165937,4410133⟩,
  ⟨4165828,4410030⟩,
  ⟨4165719,4409926⟩,
  ⟨4165610,4409823⟩,
  ⟨4165501,4409719⟩,
  ⟨4165392,4409616⟩,
  ⟨4165283,4409512⟩,
  ⟨4165175,4409409⟩,
  ⟨4165066,4409305⟩,
  ⟨4164957,4409202⟩
]

theorem screenB558500Block04160_04192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04160 screenB558500Boundary04192 screenB558500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4160 screenB558500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04192_04224 : List CellEndpoint := [
  ⟨4164848,4409099⟩,
  ⟨4164739,4408995⟩,
  ⟨4164630,4408892⟩,
  ⟨4164522,4408789⟩,
  ⟨4164413,4408686⟩,
  ⟨4164304,4408582⟩,
  ⟨4164195,4408479⟩,
  ⟨4164087,4408376⟩,
  ⟨4163978,4408273⟩,
  ⟨4163869,4408170⟩,
  ⟨4163761,4408067⟩,
  ⟨4163652,4407963⟩,
  ⟨4163544,4407860⟩,
  ⟨4163435,4407757⟩,
  ⟨4163327,4407654⟩,
  ⟨4163218,4407551⟩,
  ⟨4163110,4407448⟩,
  ⟨4163001,4407345⟩,
  ⟨4162893,4407242⟩,
  ⟨4162784,4407139⟩,
  ⟨4162676,4407037⟩,
  ⟨4162568,4406934⟩,
  ⟨4162459,4406831⟩,
  ⟨4162351,4406728⟩,
  ⟨4162243,4406625⟩,
  ⟨4162135,4406522⟩,
  ⟨4162026,4406420⟩,
  ⟨4161918,4406317⟩,
  ⟨4161810,4406214⟩,
  ⟨4161702,4406111⟩,
  ⟨4161594,4406009⟩,
  ⟨4161485,4405906⟩
]

theorem screenB558500Block04192_04224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04192 screenB558500Boundary04224 screenB558500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4192 screenB558500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04224_04256 : List CellEndpoint := [
  ⟨4161377,4405803⟩,
  ⟨4161269,4405701⟩,
  ⟨4161161,4405598⟩,
  ⟨4161053,4405496⟩,
  ⟨4160945,4405393⟩,
  ⟨4160837,4405291⟩,
  ⟨4160729,4405188⟩,
  ⟨4160621,4405086⟩,
  ⟨4160513,4404983⟩,
  ⟨4160406,4404881⟩,
  ⟨4160298,4404778⟩,
  ⟨4160190,4404676⟩,
  ⟨4160082,4404574⟩,
  ⟨4159974,4404471⟩,
  ⟨4159866,4404369⟩,
  ⟨4159759,4404267⟩,
  ⟨4159651,4404164⟩,
  ⟨4159543,4404062⟩,
  ⟨4159436,4403960⟩,
  ⟨4159328,4403858⟩,
  ⟨4159220,4403755⟩,
  ⟨4159113,4403653⟩,
  ⟨4159005,4403551⟩,
  ⟨4158897,4403449⟩,
  ⟨4158790,4403347⟩,
  ⟨4158682,4403245⟩,
  ⟨4158575,4403143⟩,
  ⟨4158467,4403041⟩,
  ⟨4158360,4402939⟩,
  ⟨4158253,4402837⟩,
  ⟨4158145,4402735⟩,
  ⟨4158038,4402633⟩
]

theorem screenB558500Block04224_04256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04224 screenB558500Boundary04256 screenB558500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4224 screenB558500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04256_04288 : List CellEndpoint := [
  ⟨4157930,4402531⟩,
  ⟨4157823,4402429⟩,
  ⟨4157716,4402327⟩,
  ⟨4157608,4402225⟩,
  ⟨4157501,4402123⟩,
  ⟨4157394,4402021⟩,
  ⟨4157287,4401920⟩,
  ⟨4157179,4401818⟩,
  ⟨4157072,4401716⟩,
  ⟨4156965,4401614⟩,
  ⟨4156858,4401513⟩,
  ⟨4156751,4401411⟩,
  ⟨4156644,4401309⟩,
  ⟨4156537,4401208⟩,
  ⟨4156430,4401106⟩,
  ⟨4156323,4401004⟩,
  ⟨4156216,4400903⟩,
  ⟨4156109,4400801⟩,
  ⟨4156002,4400700⟩,
  ⟨4155895,4400598⟩,
  ⟨4155788,4400497⟩,
  ⟨4155681,4400395⟩,
  ⟨4155574,4400294⟩,
  ⟨4155467,4400192⟩,
  ⟨4155360,4400091⟩,
  ⟨4155254,4399990⟩,
  ⟨4155147,4399888⟩,
  ⟨4155040,4399787⟩,
  ⟨4154933,4399686⟩,
  ⟨4154827,4399584⟩,
  ⟨4154720,4399483⟩,
  ⟨4154613,4399382⟩
]

theorem screenB558500Block04256_04288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04256 screenB558500Boundary04288 screenB558500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4256 screenB558500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04288_04320 : List CellEndpoint := [
  ⟨4154507,4399280⟩,
  ⟨4154400,4399179⟩,
  ⟨4154293,4399078⟩,
  ⟨4154187,4398977⟩,
  ⟨4154080,4398876⟩,
  ⟨4153974,4398775⟩,
  ⟨4153867,4398673⟩,
  ⟨4153761,4398572⟩,
  ⟨4153654,4398471⟩,
  ⟨4153548,4398370⟩,
  ⟨4153441,4398269⟩,
  ⟨4153335,4398168⟩,
  ⟨4153229,4398067⟩,
  ⟨4153122,4397966⟩,
  ⟨4153016,4397865⟩,
  ⟨4152910,4397764⟩,
  ⟨4152803,4397664⟩,
  ⟨4152697,4397563⟩,
  ⟨4152591,4397462⟩,
  ⟨4152485,4397361⟩,
  ⟨4152378,4397260⟩,
  ⟨4152272,4397159⟩,
  ⟨4152166,4397059⟩,
  ⟨4152060,4396958⟩,
  ⟨4151954,4396857⟩,
  ⟨4151848,4396756⟩,
  ⟨4151742,4396656⟩,
  ⟨4151636,4396555⟩,
  ⟨4151530,4396454⟩,
  ⟨4151424,4396354⟩,
  ⟨4151318,4396253⟩,
  ⟨4151212,4396153⟩
]

theorem screenB558500Block04288_04320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04288 screenB558500Boundary04320 screenB558500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4288 screenB558500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04320_04352 : List CellEndpoint := [
  ⟨4151106,4396052⟩,
  ⟨4151000,4395952⟩,
  ⟨4150894,4395851⟩,
  ⟨4150788,4395751⟩,
  ⟨4150682,4395650⟩,
  ⟨4150576,4395550⟩,
  ⟨4150471,4395449⟩,
  ⟨4150365,4395349⟩,
  ⟨4150259,4395248⟩,
  ⟨4150153,4395148⟩,
  ⟨4150048,4395048⟩,
  ⟨4149942,4394947⟩,
  ⟨4149836,4394847⟩,
  ⟨4149731,4394747⟩,
  ⟨4149625,4394647⟩,
  ⟨4149519,4394546⟩,
  ⟨4149414,4394446⟩,
  ⟨4149308,4394346⟩,
  ⟨4149203,4394246⟩,
  ⟨4149097,4394146⟩,
  ⟨4148992,4394045⟩,
  ⟨4148886,4393945⟩,
  ⟨4148781,4393845⟩,
  ⟨4148675,4393745⟩,
  ⟨4148570,4393645⟩,
  ⟨4148465,4393545⟩,
  ⟨4148359,4393445⟩,
  ⟨4148254,4393345⟩,
  ⟨4148149,4393245⟩,
  ⟨4148043,4393145⟩,
  ⟨4147938,4393045⟩,
  ⟨4147833,4392945⟩
]

theorem screenB558500Block04320_04352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04320 screenB558500Boundary04352 screenB558500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4320 screenB558500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04352_04384 : List CellEndpoint := [
  ⟨4147727,4392845⟩,
  ⟨4147622,4392746⟩,
  ⟨4147517,4392646⟩,
  ⟨4147412,4392546⟩,
  ⟨4147307,4392446⟩,
  ⟨4147202,4392346⟩,
  ⟨4147097,4392247⟩,
  ⟨4146991,4392147⟩,
  ⟨4146886,4392047⟩,
  ⟨4146781,4391947⟩,
  ⟨4146676,4391848⟩,
  ⟨4146571,4391748⟩,
  ⟨4146466,4391648⟩,
  ⟨4146361,4391549⟩,
  ⟨4146256,4391449⟩,
  ⟨4146152,4391350⟩,
  ⟨4146047,4391250⟩,
  ⟨4145942,4391151⟩,
  ⟨4145837,4391051⟩,
  ⟨4145732,4390952⟩,
  ⟨4145627,4390852⟩,
  ⟨4145523,4390753⟩,
  ⟨4145418,4390653⟩,
  ⟨4145313,4390554⟩,
  ⟨4145208,4390454⟩,
  ⟨4145104,4390355⟩,
  ⟨4144999,4390256⟩,
  ⟨4144894,4390156⟩,
  ⟨4144790,4390057⟩,
  ⟨4144685,4389958⟩,
  ⟨4144581,4389859⟩,
  ⟨4144476,4389759⟩
]

theorem screenB558500Block04352_04384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04352 screenB558500Boundary04384 screenB558500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4352 screenB558500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04384_04416 : List CellEndpoint := [
  ⟨4144371,4389660⟩,
  ⟨4144267,4389561⟩,
  ⟨4144162,4389462⟩,
  ⟨4144058,4389363⟩,
  ⟨4143953,4389263⟩,
  ⟨4143849,4389164⟩,
  ⟨4143745,4389065⟩,
  ⟨4143640,4388966⟩,
  ⟨4143536,4388867⟩,
  ⟨4143432,4388768⟩,
  ⟨4143327,4388669⟩,
  ⟨4143223,4388570⟩,
  ⟨4143119,4388471⟩,
  ⟨4143014,4388372⟩,
  ⟨4142910,4388273⟩,
  ⟨4142806,4388174⟩,
  ⟨4142702,4388075⟩,
  ⟨4142598,4387976⟩,
  ⟨4142493,4387878⟩,
  ⟨4142389,4387779⟩,
  ⟨4142285,4387680⟩,
  ⟨4142181,4387581⟩,
  ⟨4142077,4387482⟩,
  ⟨4141973,4387384⟩,
  ⟨4141869,4387285⟩,
  ⟨4141765,4387186⟩,
  ⟨4141661,4387088⟩,
  ⟨4141557,4386989⟩,
  ⟨4141453,4386890⟩,
  ⟨4141349,4386792⟩,
  ⟨4141245,4386693⟩,
  ⟨4141141,4386594⟩
]

theorem screenB558500Block04384_04416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04384 screenB558500Boundary04416 screenB558500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4384 screenB558500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04416_04448 : List CellEndpoint := [
  ⟨4141037,4386496⟩,
  ⟨4140934,4386397⟩,
  ⟨4140830,4386299⟩,
  ⟨4140726,4386200⟩,
  ⟨4140622,4386102⟩,
  ⟨4140518,4386003⟩,
  ⟨4140415,4385905⟩,
  ⟨4140311,4385806⟩,
  ⟨4140207,4385708⟩,
  ⟨4140104,4385610⟩,
  ⟨4140000,4385511⟩,
  ⟨4139896,4385413⟩,
  ⟨4139793,4385315⟩,
  ⟨4139689,4385216⟩,
  ⟨4139586,4385118⟩,
  ⟨4139482,4385020⟩,
  ⟨4139378,4384922⟩,
  ⟨4139275,4384823⟩,
  ⟨4139171,4384725⟩,
  ⟨4139068,4384627⟩,
  ⟨4138965,4384529⟩,
  ⟨4138861,4384431⟩,
  ⟨4138758,4384332⟩,
  ⟨4138654,4384234⟩,
  ⟨4138551,4384136⟩,
  ⟨4138448,4384038⟩,
  ⟨4138344,4383940⟩,
  ⟨4138241,4383842⟩,
  ⟨4138138,4383744⟩,
  ⟨4138035,4383646⟩,
  ⟨4137931,4383548⟩,
  ⟨4137828,4383450⟩
]

theorem screenB558500Block04416_04448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04416 screenB558500Boundary04448 screenB558500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4416 screenB558500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04448_04480 : List CellEndpoint := [
  ⟨4137725,4383352⟩,
  ⟨4137622,4383254⟩,
  ⟨4137519,4383157⟩,
  ⟨4137416,4383059⟩,
  ⟨4137312,4382961⟩,
  ⟨4137209,4382863⟩,
  ⟨4137106,4382765⟩,
  ⟨4137003,4382667⟩,
  ⟨4136900,4382570⟩,
  ⟨4136797,4382472⟩,
  ⟨4136694,4382374⟩,
  ⟨4136591,4382277⟩,
  ⟨4136488,4382179⟩,
  ⟨4136385,4382081⟩,
  ⟨4136282,4381984⟩,
  ⟨4136180,4381886⟩,
  ⟨4136077,4381788⟩,
  ⟨4135974,4381691⟩,
  ⟨4135871,4381593⟩,
  ⟨4135768,4381496⟩,
  ⟨4135666,4381398⟩,
  ⟨4135563,4381301⟩,
  ⟨4135460,4381203⟩,
  ⟨4135357,4381106⟩,
  ⟨4135255,4381008⟩,
  ⟨4135152,4380911⟩,
  ⟨4135049,4380813⟩,
  ⟨4134947,4380716⟩,
  ⟨4134844,4380619⟩,
  ⟨4134742,4380521⟩,
  ⟨4134639,4380424⟩,
  ⟨4134536,4380327⟩
]

theorem screenB558500Block04448_04480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04448 screenB558500Boundary04480 screenB558500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4448 screenB558500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04480_04512 : List CellEndpoint := [
  ⟨4134434,4380229⟩,
  ⟨4134331,4380132⟩,
  ⟨4134229,4380035⟩,
  ⟨4134126,4379938⟩,
  ⟨4134024,4379840⟩,
  ⟨4133922,4379743⟩,
  ⟨4133819,4379646⟩,
  ⟨4133717,4379549⟩,
  ⟨4133614,4379452⟩,
  ⟨4133512,4379355⟩,
  ⟨4133410,4379258⟩,
  ⟨4133307,4379161⟩,
  ⟨4133205,4379063⟩,
  ⟨4133103,4378966⟩,
  ⟨4133001,4378869⟩,
  ⟨4132898,4378772⟩,
  ⟨4132796,4378675⟩,
  ⟨4132694,4378579⟩,
  ⟨4132592,4378482⟩,
  ⟨4132490,4378385⟩,
  ⟨4132388,4378288⟩,
  ⟨4132286,4378191⟩,
  ⟨4132183,4378094⟩,
  ⟨4132081,4377997⟩,
  ⟨4131979,4377900⟩,
  ⟨4131877,4377804⟩,
  ⟨4131775,4377707⟩,
  ⟨4131673,4377610⟩,
  ⟨4131571,4377513⟩,
  ⟨4131470,4377417⟩,
  ⟨4131368,4377320⟩,
  ⟨4131266,4377223⟩
]

theorem screenB558500Block04480_04512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04480 screenB558500Boundary04512 screenB558500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4480 screenB558500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04512_04544 : List CellEndpoint := [
  ⟨4131164,4377127⟩,
  ⟨4131062,4377030⟩,
  ⟨4130960,4376933⟩,
  ⟨4130858,4376837⟩,
  ⟨4130757,4376740⟩,
  ⟨4130655,4376644⟩,
  ⟨4130553,4376547⟩,
  ⟨4130451,4376451⟩,
  ⟨4130350,4376354⟩,
  ⟨4130248,4376258⟩,
  ⟨4130146,4376161⟩,
  ⟨4130045,4376065⟩,
  ⟨4129943,4375968⟩,
  ⟨4129841,4375872⟩,
  ⟨4129740,4375775⟩,
  ⟨4129638,4375679⟩,
  ⟨4129537,4375583⟩,
  ⟨4129435,4375486⟩,
  ⟨4129334,4375390⟩,
  ⟨4129232,4375294⟩,
  ⟨4129131,4375197⟩,
  ⟨4129029,4375101⟩,
  ⟨4128928,4375005⟩,
  ⟨4128826,4374909⟩,
  ⟨4128725,4374813⟩,
  ⟨4128624,4374716⟩,
  ⟨4128522,4374620⟩,
  ⟨4128421,4374524⟩,
  ⟨4128320,4374428⟩,
  ⟨4128218,4374332⟩,
  ⟨4128117,4374236⟩,
  ⟨4128016,4374140⟩
]

theorem screenB558500Block04512_04544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04512 screenB558500Boundary04544 screenB558500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4512 screenB558500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04544_04576 : List CellEndpoint := [
  ⟨4127915,4374044⟩,
  ⟨4127813,4373948⟩,
  ⟨4127712,4373852⟩,
  ⟨4127611,4373756⟩,
  ⟨4127510,4373660⟩,
  ⟨4127409,4373564⟩,
  ⟨4127308,4373468⟩,
  ⟨4127207,4373372⟩,
  ⟨4127106,4373276⟩,
  ⟨4127004,4373180⟩,
  ⟨4126903,4373084⟩,
  ⟨4126802,4372989⟩,
  ⟨4126701,4372893⟩,
  ⟨4126600,4372797⟩,
  ⟨4126500,4372701⟩,
  ⟨4126399,4372605⟩,
  ⟨4126298,4372510⟩,
  ⟨4126197,4372414⟩,
  ⟨4126096,4372318⟩,
  ⟨4125995,4372223⟩,
  ⟨4125894,4372127⟩,
  ⟨4125793,4372031⟩,
  ⟨4125693,4371936⟩,
  ⟨4125592,4371840⟩,
  ⟨4125491,4371745⟩,
  ⟨4125390,4371649⟩,
  ⟨4125290,4371553⟩,
  ⟨4125189,4371458⟩,
  ⟨4125088,4371362⟩,
  ⟨4124988,4371267⟩,
  ⟨4124887,4371171⟩,
  ⟨4124786,4371076⟩
]

theorem screenB558500Block04544_04576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04544 screenB558500Boundary04576 screenB558500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4544 screenB558500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04576_04608 : List CellEndpoint := [
  ⟨4124686,4370981⟩,
  ⟨4124585,4370885⟩,
  ⟨4124485,4370790⟩,
  ⟨4124384,4370694⟩,
  ⟨4124284,4370599⟩,
  ⟨4124183,4370504⟩,
  ⟨4124083,4370408⟩,
  ⟨4123982,4370313⟩,
  ⟨4123882,4370218⟩,
  ⟨4123781,4370123⟩,
  ⟨4123681,4370027⟩,
  ⟨4123581,4369932⟩,
  ⟨4123480,4369837⟩,
  ⟨4123380,4369742⟩,
  ⟨4123280,4369647⟩,
  ⟨4123179,4369551⟩,
  ⟨4123079,4369456⟩,
  ⟨4122979,4369361⟩,
  ⟨4122879,4369266⟩,
  ⟨4122778,4369171⟩,
  ⟨4122678,4369076⟩,
  ⟨4122578,4368981⟩,
  ⟨4122478,4368886⟩,
  ⟨4122378,4368791⟩,
  ⟨4122278,4368696⟩,
  ⟨4122177,4368601⟩,
  ⟨4122077,4368506⟩,
  ⟨4121977,4368411⟩,
  ⟨4121877,4368316⟩,
  ⟨4121777,4368221⟩,
  ⟨4121677,4368126⟩,
  ⟨4121577,4368032⟩
]

theorem screenB558500Block04576_04608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04576 screenB558500Boundary04608 screenB558500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4576 screenB558500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04608_04640 : List CellEndpoint := [
  ⟨4121477,4367937⟩,
  ⟨4121377,4367842⟩,
  ⟨4121277,4367747⟩,
  ⟨4121178,4367652⟩,
  ⟨4121078,4367558⟩,
  ⟨4120978,4367463⟩,
  ⟨4120878,4367368⟩,
  ⟨4120778,4367274⟩,
  ⟨4120678,4367179⟩,
  ⟨4120579,4367084⟩,
  ⟨4120479,4366990⟩,
  ⟨4120379,4366895⟩,
  ⟨4120279,4366800⟩,
  ⟨4120180,4366706⟩,
  ⟨4120080,4366611⟩,
  ⟨4119980,4366517⟩,
  ⟨4119881,4366422⟩,
  ⟨4119781,4366328⟩,
  ⟨4119681,4366233⟩,
  ⟨4119582,4366139⟩,
  ⟨4119482,4366044⟩,
  ⟨4119383,4365950⟩,
  ⟨4119283,4365855⟩,
  ⟨4119184,4365761⟩,
  ⟨4119084,4365667⟩,
  ⟨4118985,4365572⟩,
  ⟨4118885,4365478⟩,
  ⟨4118786,4365384⟩,
  ⟨4118686,4365289⟩,
  ⟨4118587,4365195⟩,
  ⟨4118487,4365101⟩,
  ⟨4118388,4365006⟩
]

theorem screenB558500Block04608_04640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04608 screenB558500Boundary04640 screenB558500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4608 screenB558500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04640_04672 : List CellEndpoint := [
  ⟨4118289,4364912⟩,
  ⟨4118189,4364818⟩,
  ⟨4118090,4364724⟩,
  ⟨4117991,4364630⟩,
  ⟨4117892,4364535⟩,
  ⟨4117792,4364441⟩,
  ⟨4117693,4364347⟩,
  ⟨4117594,4364253⟩,
  ⟨4117495,4364159⟩,
  ⟨4117395,4364065⟩,
  ⟨4117296,4363971⟩,
  ⟨4117197,4363877⟩,
  ⟨4117098,4363783⟩,
  ⟨4116999,4363689⟩,
  ⟨4116900,4363595⟩,
  ⟨4116801,4363501⟩,
  ⟨4116702,4363407⟩,
  ⟨4116603,4363313⟩,
  ⟨4116504,4363219⟩,
  ⟨4116405,4363125⟩,
  ⟨4116306,4363031⟩,
  ⟨4116207,4362938⟩,
  ⟨4116108,4362844⟩,
  ⟨4116009,4362750⟩,
  ⟨4115910,4362656⟩,
  ⟨4115811,4362562⟩,
  ⟨4115712,4362469⟩,
  ⟨4115614,4362375⟩,
  ⟨4115515,4362281⟩,
  ⟨4115416,4362187⟩,
  ⟨4115317,4362094⟩,
  ⟨4115219,4362000⟩
]

theorem screenB558500Block04640_04672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04640 screenB558500Boundary04672 screenB558500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4640 screenB558500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04672_04704 : List CellEndpoint := [
  ⟨4115120,4361906⟩,
  ⟨4115021,4361813⟩,
  ⟨4114922,4361719⟩,
  ⟨4114824,4361626⟩,
  ⟨4114725,4361532⟩,
  ⟨4114626,4361438⟩,
  ⟨4114528,4361345⟩,
  ⟨4114429,4361251⟩,
  ⟨4114331,4361158⟩,
  ⟨4114232,4361064⟩,
  ⟨4114134,4360971⟩,
  ⟨4114035,4360878⟩,
  ⟨4113936,4360784⟩,
  ⟨4113838,4360691⟩,
  ⟨4113740,4360597⟩,
  ⟨4113641,4360504⟩,
  ⟨4113543,4360411⟩,
  ⟨4113444,4360317⟩,
  ⟨4113346,4360224⟩,
  ⟨4113247,4360131⟩,
  ⟨4113149,4360037⟩,
  ⟨4113051,4359944⟩,
  ⟨4112952,4359851⟩,
  ⟨4112854,4359758⟩,
  ⟨4112756,4359664⟩,
  ⟨4112658,4359571⟩,
  ⟨4112559,4359478⟩,
  ⟨4112461,4359385⟩,
  ⟨4112363,4359292⟩,
  ⟨4112265,4359199⟩,
  ⟨4112167,4359105⟩,
  ⟨4112068,4359012⟩
]

theorem screenB558500Block04672_04704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04672 screenB558500Boundary04704 screenB558500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4672 screenB558500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04704_04736 : List CellEndpoint := [
  ⟨4111970,4358919⟩,
  ⟨4111872,4358826⟩,
  ⟨4111774,4358733⟩,
  ⟨4111676,4358640⟩,
  ⟨4111578,4358547⟩,
  ⟨4111480,4358454⟩,
  ⟨4111382,4358361⟩,
  ⟨4111284,4358268⟩,
  ⟨4111186,4358175⟩,
  ⟨4111088,4358083⟩,
  ⟨4110990,4357990⟩,
  ⟨4110892,4357897⟩,
  ⟨4110794,4357804⟩,
  ⟨4110696,4357711⟩,
  ⟨4110598,4357618⟩,
  ⟨4110501,4357525⟩,
  ⟨4110403,4357433⟩,
  ⟨4110305,4357340⟩,
  ⟨4110207,4357247⟩,
  ⟨4110109,4357154⟩,
  ⟨4110012,4357062⟩,
  ⟨4109914,4356969⟩,
  ⟨4109816,4356876⟩,
  ⟨4109718,4356784⟩,
  ⟨4109621,4356691⟩,
  ⟨4109523,4356598⟩,
  ⟨4109425,4356506⟩,
  ⟨4109328,4356413⟩,
  ⟨4109230,4356321⟩,
  ⟨4109133,4356228⟩,
  ⟨4109035,4356136⟩,
  ⟨4108937,4356043⟩
]

theorem screenB558500Block04704_04736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04704 screenB558500Boundary04736 screenB558500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4704 screenB558500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04736_04768 : List CellEndpoint := [
  ⟨4108840,4355951⟩,
  ⟨4108742,4355858⟩,
  ⟨4108645,4355766⟩,
  ⟨4108547,4355673⟩,
  ⟨4108450,4355581⟩,
  ⟨4108353,4355488⟩,
  ⟨4108255,4355396⟩,
  ⟨4108158,4355304⟩,
  ⟨4108060,4355211⟩,
  ⟨4107963,4355119⟩,
  ⟨4107866,4355027⟩,
  ⟨4107768,4354934⟩,
  ⟨4107671,4354842⟩,
  ⟨4107574,4354750⟩,
  ⟨4107476,4354658⟩,
  ⟨4107379,4354565⟩,
  ⟨4107282,4354473⟩,
  ⟨4107185,4354381⟩,
  ⟨4107087,4354289⟩,
  ⟨4106990,4354197⟩,
  ⟨4106893,4354104⟩,
  ⟨4106796,4354012⟩,
  ⟨4106699,4353920⟩,
  ⟨4106602,4353828⟩,
  ⟨4106505,4353736⟩,
  ⟨4106408,4353644⟩,
  ⟨4106311,4353552⟩,
  ⟨4106213,4353460⟩,
  ⟨4106116,4353368⟩,
  ⟨4106019,4353276⟩,
  ⟨4105922,4353184⟩,
  ⟨4105825,4353092⟩
]

theorem screenB558500Block04736_04768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04736 screenB558500Boundary04768 screenB558500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4736 screenB558500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04768_04800 : List CellEndpoint := [
  ⟨4105729,4353000⟩,
  ⟨4105632,4352908⟩,
  ⟨4105535,4352816⟩,
  ⟨4105438,4352724⟩,
  ⟨4105341,4352632⟩,
  ⟨4105244,4352541⟩,
  ⟨4105147,4352449⟩,
  ⟨4105050,4352357⟩,
  ⟨4104954,4352265⟩,
  ⟨4104857,4352173⟩,
  ⟨4104760,4352082⟩,
  ⟨4104663,4351990⟩,
  ⟨4104567,4351898⟩,
  ⟨4104470,4351807⟩,
  ⟨4104373,4351715⟩,
  ⟨4104277,4351623⟩,
  ⟨4104180,4351532⟩,
  ⟨4104083,4351440⟩,
  ⟨4103987,4351348⟩,
  ⟨4103890,4351257⟩,
  ⟨4103793,4351165⟩,
  ⟨4103697,4351074⟩,
  ⟨4103600,4350982⟩,
  ⟨4103504,4350890⟩,
  ⟨4103407,4350799⟩,
  ⟨4103311,4350707⟩,
  ⟨4103214,4350616⟩,
  ⟨4103118,4350524⟩,
  ⟨4103021,4350433⟩,
  ⟨4102925,4350342⟩,
  ⟨4102829,4350250⟩,
  ⟨4102732,4350159⟩
]

theorem screenB558500Block04768_04800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04768 screenB558500Boundary04800 screenB558500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4768 screenB558500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04800_04832 : List CellEndpoint := [
  ⟨4102636,4350067⟩,
  ⟨4102539,4349976⟩,
  ⟨4102443,4349885⟩,
  ⟨4102347,4349793⟩,
  ⟨4102251,4349702⟩,
  ⟨4102154,4349611⟩,
  ⟨4102058,4349520⟩,
  ⟨4101962,4349428⟩,
  ⟨4101866,4349337⟩,
  ⟨4101769,4349246⟩,
  ⟨4101673,4349155⟩,
  ⟨4101577,4349063⟩,
  ⟨4101481,4348972⟩,
  ⟨4101385,4348881⟩,
  ⟨4101289,4348790⟩,
  ⟨4101192,4348699⟩,
  ⟨4101096,4348608⟩,
  ⟨4101000,4348517⟩,
  ⟨4100904,4348426⟩,
  ⟨4100808,4348335⟩,
  ⟨4100712,4348244⟩,
  ⟨4100616,4348153⟩,
  ⟨4100520,4348062⟩,
  ⟨4100424,4347971⟩,
  ⟨4100328,4347880⟩,
  ⟨4100232,4347789⟩,
  ⟨4100137,4347698⟩,
  ⟨4100041,4347607⟩,
  ⟨4099945,4347516⟩,
  ⟨4099849,4347425⟩,
  ⟨4099753,4347334⟩,
  ⟨4099657,4347243⟩
]

theorem screenB558500Block04800_04832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04800 screenB558500Boundary04832 screenB558500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4800 screenB558500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04832_04864 : List CellEndpoint := [
  ⟨4099562,4347152⟩,
  ⟨4099466,4347062⟩,
  ⟨4099370,4346971⟩,
  ⟨4099274,4346880⟩,
  ⟨4099179,4346789⟩,
  ⟨4099083,4346699⟩,
  ⟨4098987,4346608⟩,
  ⟨4098891,4346517⟩,
  ⟨4098796,4346426⟩,
  ⟨4098700,4346336⟩,
  ⟨4098605,4346245⟩,
  ⟨4098509,4346155⟩,
  ⟨4098413,4346064⟩,
  ⟨4098318,4345973⟩,
  ⟨4098222,4345883⟩,
  ⟨4098127,4345792⟩,
  ⟨4098031,4345702⟩,
  ⟨4097936,4345611⟩,
  ⟨4097840,4345521⟩,
  ⟨4097745,4345430⟩,
  ⟨4097649,4345340⟩,
  ⟨4097554,4345249⟩,
  ⟨4097459,4345159⟩,
  ⟨4097363,4345068⟩,
  ⟨4097268,4344978⟩,
  ⟨4097172,4344887⟩,
  ⟨4097077,4344797⟩,
  ⟨4096982,4344707⟩,
  ⟨4096886,4344616⟩,
  ⟨4096791,4344526⟩,
  ⟨4096696,4344436⟩,
  ⟨4096601,4344345⟩
]

theorem screenB558500Block04832_04864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04832 screenB558500Boundary04864 screenB558500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4832 screenB558500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04864_04896 : List CellEndpoint := [
  ⟨4096505,4344255⟩,
  ⟨4096410,4344165⟩,
  ⟨4096315,4344075⟩,
  ⟨4096220,4343984⟩,
  ⟨4096125,4343894⟩,
  ⟨4096030,4343804⟩,
  ⟨4095934,4343714⟩,
  ⟨4095839,4343624⟩,
  ⟨4095744,4343533⟩,
  ⟨4095649,4343443⟩,
  ⟨4095554,4343353⟩,
  ⟨4095459,4343263⟩,
  ⟨4095364,4343173⟩,
  ⟨4095269,4343083⟩,
  ⟨4095174,4342993⟩,
  ⟨4095079,4342903⟩,
  ⟨4094984,4342813⟩,
  ⟨4094889,4342723⟩,
  ⟨4094794,4342633⟩,
  ⟨4094699,4342543⟩,
  ⟨4094604,4342453⟩,
  ⟨4094510,4342363⟩,
  ⟨4094415,4342273⟩,
  ⟨4094320,4342183⟩,
  ⟨4094225,4342093⟩,
  ⟨4094130,4342003⟩,
  ⟨4094036,4341914⟩,
  ⟨4093941,4341824⟩,
  ⟨4093846,4341734⟩,
  ⟨4093751,4341644⟩,
  ⟨4093657,4341554⟩,
  ⟨4093562,4341465⟩
]

theorem screenB558500Block04864_04896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04864 screenB558500Boundary04896 screenB558500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4864 screenB558500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04896_04928 : List CellEndpoint := [
  ⟨4093467,4341375⟩,
  ⟨4093373,4341285⟩,
  ⟨4093278,4341195⟩,
  ⟨4093183,4341106⟩,
  ⟨4093089,4341016⟩,
  ⟨4092994,4340926⟩,
  ⟨4092900,4340837⟩,
  ⟨4092805,4340747⟩,
  ⟨4092711,4340657⟩,
  ⟨4092616,4340568⟩,
  ⟨4092522,4340478⟩,
  ⟨4092427,4340389⟩,
  ⟨4092333,4340299⟩,
  ⟨4092238,4340210⟩,
  ⟨4092144,4340120⟩,
  ⟨4092049,4340031⟩,
  ⟨4091955,4339941⟩,
  ⟨4091861,4339852⟩,
  ⟨4091766,4339762⟩,
  ⟨4091672,4339673⟩,
  ⟨4091578,4339583⟩,
  ⟨4091483,4339494⟩,
  ⟨4091389,4339405⟩,
  ⟨4091295,4339315⟩,
  ⟨4091200,4339226⟩,
  ⟨4091106,4339137⟩,
  ⟨4091012,4339047⟩,
  ⟨4090918,4338958⟩,
  ⟨4090824,4338869⟩,
  ⟨4090729,4338779⟩,
  ⟨4090635,4338690⟩,
  ⟨4090541,4338601⟩
]

theorem screenB558500Block04896_04928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04896 screenB558500Boundary04928 screenB558500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4896 screenB558500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04928_04960 : List CellEndpoint := [
  ⟨4090447,4338512⟩,
  ⟨4090353,4338422⟩,
  ⟨4090259,4338333⟩,
  ⟨4090165,4338244⟩,
  ⟨4090071,4338155⟩,
  ⟨4089977,4338066⟩,
  ⟨4089883,4337977⟩,
  ⟨4089789,4337888⟩,
  ⟨4089695,4337798⟩,
  ⟨4089601,4337709⟩,
  ⟨4089507,4337620⟩,
  ⟨4089413,4337531⟩,
  ⟨4089319,4337442⟩,
  ⟨4089225,4337353⟩,
  ⟨4089131,4337264⟩,
  ⟨4089037,4337175⟩,
  ⟨4088943,4337086⟩,
  ⟨4088849,4336997⟩,
  ⟨4088756,4336908⟩,
  ⟨4088662,4336820⟩,
  ⟨4088568,4336731⟩,
  ⟨4088474,4336642⟩,
  ⟨4088381,4336553⟩,
  ⟨4088287,4336464⟩,
  ⟨4088193,4336375⟩,
  ⟨4088099,4336286⟩,
  ⟨4088006,4336198⟩,
  ⟨4087912,4336109⟩,
  ⟨4087818,4336020⟩,
  ⟨4087725,4335931⟩,
  ⟨4087631,4335843⟩,
  ⟨4087538,4335754⟩
]

theorem screenB558500Block04928_04960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04928 screenB558500Boundary04960 screenB558500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4928 screenB558500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04960_04992 : List CellEndpoint := [
  ⟨4087444,4335665⟩,
  ⟨4087350,4335577⟩,
  ⟨4087257,4335488⟩,
  ⟨4087163,4335399⟩,
  ⟨4087070,4335311⟩,
  ⟨4086976,4335222⟩,
  ⟨4086883,4335133⟩,
  ⟨4086789,4335045⟩,
  ⟨4086696,4334956⟩,
  ⟨4086603,4334868⟩,
  ⟨4086509,4334779⟩,
  ⟨4086416,4334691⟩,
  ⟨4086322,4334602⟩,
  ⟨4086229,4334514⟩,
  ⟨4086136,4334425⟩,
  ⟨4086042,4334337⟩,
  ⟨4085949,4334248⟩,
  ⟨4085856,4334160⟩,
  ⟨4085763,4334071⟩,
  ⟨4085669,4333983⟩,
  ⟨4085576,4333895⟩,
  ⟨4085483,4333806⟩,
  ⟨4085390,4333718⟩,
  ⟨4085296,4333630⟩,
  ⟨4085203,4333541⟩,
  ⟨4085110,4333453⟩,
  ⟨4085017,4333365⟩,
  ⟨4084924,4333277⟩,
  ⟨4084831,4333188⟩,
  ⟨4084738,4333100⟩,
  ⟨4084645,4333012⟩,
  ⟨4084552,4332924⟩
]

theorem screenB558500Block04960_04992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04960 screenB558500Boundary04992 screenB558500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4960 screenB558500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04992_05024 : List CellEndpoint := [
  ⟨4084459,4332836⟩,
  ⟨4084365,4332747⟩,
  ⟨4084272,4332659⟩,
  ⟨4084179,4332571⟩,
  ⟨4084087,4332483⟩,
  ⟨4083994,4332395⟩,
  ⟨4083901,4332307⟩,
  ⟨4083808,4332219⟩,
  ⟨4083715,4332131⟩,
  ⟨4083622,4332043⟩,
  ⟨4083529,4331955⟩,
  ⟨4083436,4331867⟩,
  ⟨4083343,4331779⟩,
  ⟨4083251,4331691⟩,
  ⟨4083158,4331603⟩,
  ⟨4083065,4331515⟩,
  ⟨4082972,4331427⟩,
  ⟨4082879,4331339⟩,
  ⟨4082787,4331251⟩,
  ⟨4082694,4331163⟩,
  ⟨4082601,4331075⟩,
  ⟨4082509,4330987⟩,
  ⟨4082416,4330900⟩,
  ⟨4082323,4330812⟩,
  ⟨4082231,4330724⟩,
  ⟨4082138,4330636⟩,
  ⟨4082045,4330548⟩,
  ⟨4081953,4330461⟩,
  ⟨4081860,4330373⟩,
  ⟨4081768,4330285⟩,
  ⟨4081675,4330198⟩,
  ⟨4081583,4330110⟩
]

theorem screenB558500Block04992_05024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04992 screenB558500Boundary05024 screenB558500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 4992 screenB558500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05024_05056 : List CellEndpoint := [
  ⟨4081490,4330022⟩,
  ⟨4081398,4329935⟩,
  ⟨4081305,4329847⟩,
  ⟨4081213,4329759⟩,
  ⟨4081120,4329672⟩,
  ⟨4081028,4329584⟩,
  ⟨4080935,4329496⟩,
  ⟨4080843,4329409⟩,
  ⟨4080751,4329321⟩,
  ⟨4080658,4329234⟩,
  ⟨4080566,4329146⟩,
  ⟨4080474,4329059⟩,
  ⟨4080381,4328971⟩,
  ⟨4080289,4328884⟩,
  ⟨4080197,4328796⟩,
  ⟨4080104,4328709⟩,
  ⟨4080012,4328622⟩,
  ⟨4079920,4328534⟩,
  ⟨4079828,4328447⟩,
  ⟨4079736,4328359⟩,
  ⟨4079643,4328272⟩,
  ⟨4079551,4328185⟩,
  ⟨4079459,4328097⟩,
  ⟨4079367,4328010⟩,
  ⟨4079275,4327923⟩,
  ⟨4079183,4327836⟩,
  ⟨4079091,4327748⟩,
  ⟨4078999,4327661⟩,
  ⟨4078907,4327574⟩,
  ⟨4078814,4327487⟩,
  ⟨4078722,4327399⟩,
  ⟨4078630,4327312⟩
]

theorem screenB558500Block05024_05056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05024 screenB558500Boundary05056 screenB558500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5024 screenB558500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05056_05088 : List CellEndpoint := [
  ⟨4078538,4327225⟩,
  ⟨4078447,4327138⟩,
  ⟨4078355,4327051⟩,
  ⟨4078263,4326964⟩,
  ⟨4078171,4326877⟩,
  ⟨4078079,4326789⟩,
  ⟨4077987,4326702⟩,
  ⟨4077895,4326615⟩,
  ⟨4077803,4326528⟩,
  ⟨4077711,4326441⟩,
  ⟨4077620,4326354⟩,
  ⟨4077528,4326267⟩,
  ⟨4077436,4326180⟩,
  ⟨4077344,4326093⟩,
  ⟨4077252,4326006⟩,
  ⟨4077161,4325919⟩,
  ⟨4077069,4325832⟩,
  ⟨4076977,4325746⟩,
  ⟨4076886,4325659⟩,
  ⟨4076794,4325572⟩,
  ⟨4076702,4325485⟩,
  ⟨4076611,4325398⟩,
  ⟨4076519,4325311⟩,
  ⟨4076427,4325224⟩,
  ⟨4076336,4325138⟩,
  ⟨4076244,4325051⟩,
  ⟨4076153,4324964⟩,
  ⟨4076061,4324877⟩,
  ⟨4075970,4324791⟩,
  ⟨4075878,4324704⟩,
  ⟨4075787,4324617⟩,
  ⟨4075695,4324531⟩
]

theorem screenB558500Block05056_05088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05056 screenB558500Boundary05088 screenB558500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5056 screenB558500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows05088_05120 : List CellEndpoint := [
  ⟨4075604,4324444⟩,
  ⟨4075512,4324357⟩,
  ⟨4075421,4324271⟩,
  ⟨4075329,4324184⟩,
  ⟨4075238,4324097⟩,
  ⟨4075146,4324011⟩,
  ⟨4075055,4323924⟩,
  ⟨4074964,4323838⟩,
  ⟨4074872,4323751⟩,
  ⟨4074781,4323665⟩,
  ⟨4074690,4323578⟩,
  ⟨4074599,4323492⟩,
  ⟨4074507,4323405⟩,
  ⟨4074416,4323319⟩,
  ⟨4074325,4323232⟩,
  ⟨4074234,4323146⟩,
  ⟨4074142,4323059⟩,
  ⟨4074051,4322973⟩,
  ⟨4073960,4322886⟩,
  ⟨4073869,4322800⟩,
  ⟨4073778,4322714⟩,
  ⟨4073687,4322627⟩,
  ⟨4073595,4322541⟩,
  ⟨4073504,4322455⟩,
  ⟨4073413,4322368⟩,
  ⟨4073322,4322282⟩,
  ⟨4073231,4322196⟩,
  ⟨4073140,4322110⟩,
  ⟨4073049,4322023⟩,
  ⟨4072958,4321937⟩,
  ⟨4072867,4321851⟩,
  ⟨4072776,4321765⟩
]

theorem screenB558500Block05088_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05088 screenB558500Boundary05120 screenB558500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 5088 screenB558500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows04096_04160 : List CellEndpoint := screenB558500Rows04096_04128++screenB558500Rows04128_04160
theorem screenB558500Block04096_04160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary04160 screenB558500Rows04096_04160 :=
  screenB558500Block04096_04128.append screenB558500Block04128_04160

def screenB558500Rows04160_04224 : List CellEndpoint := screenB558500Rows04160_04192++screenB558500Rows04192_04224
theorem screenB558500Block04160_04224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04160 screenB558500Boundary04224 screenB558500Rows04160_04224 :=
  screenB558500Block04160_04192.append screenB558500Block04192_04224

def screenB558500Rows04096_04224 : List CellEndpoint := screenB558500Rows04096_04160++screenB558500Rows04160_04224
theorem screenB558500Block04096_04224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary04224 screenB558500Rows04096_04224 :=
  screenB558500Block04096_04160.append screenB558500Block04160_04224

def screenB558500Rows04224_04288 : List CellEndpoint := screenB558500Rows04224_04256++screenB558500Rows04256_04288
theorem screenB558500Block04224_04288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04224 screenB558500Boundary04288 screenB558500Rows04224_04288 :=
  screenB558500Block04224_04256.append screenB558500Block04256_04288

def screenB558500Rows04288_04352 : List CellEndpoint := screenB558500Rows04288_04320++screenB558500Rows04320_04352
theorem screenB558500Block04288_04352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04288 screenB558500Boundary04352 screenB558500Rows04288_04352 :=
  screenB558500Block04288_04320.append screenB558500Block04320_04352

def screenB558500Rows04224_04352 : List CellEndpoint := screenB558500Rows04224_04288++screenB558500Rows04288_04352
theorem screenB558500Block04224_04352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04224 screenB558500Boundary04352 screenB558500Rows04224_04352 :=
  screenB558500Block04224_04288.append screenB558500Block04288_04352

def screenB558500Rows04096_04352 : List CellEndpoint := screenB558500Rows04096_04224++screenB558500Rows04224_04352
theorem screenB558500Block04096_04352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary04352 screenB558500Rows04096_04352 :=
  screenB558500Block04096_04224.append screenB558500Block04224_04352

def screenB558500Rows04352_04416 : List CellEndpoint := screenB558500Rows04352_04384++screenB558500Rows04384_04416
theorem screenB558500Block04352_04416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04352 screenB558500Boundary04416 screenB558500Rows04352_04416 :=
  screenB558500Block04352_04384.append screenB558500Block04384_04416

def screenB558500Rows04416_04480 : List CellEndpoint := screenB558500Rows04416_04448++screenB558500Rows04448_04480
theorem screenB558500Block04416_04480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04416 screenB558500Boundary04480 screenB558500Rows04416_04480 :=
  screenB558500Block04416_04448.append screenB558500Block04448_04480

def screenB558500Rows04352_04480 : List CellEndpoint := screenB558500Rows04352_04416++screenB558500Rows04416_04480
theorem screenB558500Block04352_04480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04352 screenB558500Boundary04480 screenB558500Rows04352_04480 :=
  screenB558500Block04352_04416.append screenB558500Block04416_04480

def screenB558500Rows04480_04544 : List CellEndpoint := screenB558500Rows04480_04512++screenB558500Rows04512_04544
theorem screenB558500Block04480_04544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04480 screenB558500Boundary04544 screenB558500Rows04480_04544 :=
  screenB558500Block04480_04512.append screenB558500Block04512_04544

def screenB558500Rows04544_04608 : List CellEndpoint := screenB558500Rows04544_04576++screenB558500Rows04576_04608
theorem screenB558500Block04544_04608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04544 screenB558500Boundary04608 screenB558500Rows04544_04608 :=
  screenB558500Block04544_04576.append screenB558500Block04576_04608

def screenB558500Rows04480_04608 : List CellEndpoint := screenB558500Rows04480_04544++screenB558500Rows04544_04608
theorem screenB558500Block04480_04608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04480 screenB558500Boundary04608 screenB558500Rows04480_04608 :=
  screenB558500Block04480_04544.append screenB558500Block04544_04608

def screenB558500Rows04352_04608 : List CellEndpoint := screenB558500Rows04352_04480++screenB558500Rows04480_04608
theorem screenB558500Block04352_04608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04352 screenB558500Boundary04608 screenB558500Rows04352_04608 :=
  screenB558500Block04352_04480.append screenB558500Block04480_04608

def screenB558500Rows04096_04608 : List CellEndpoint := screenB558500Rows04096_04352++screenB558500Rows04352_04608
theorem screenB558500Block04096_04608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary04608 screenB558500Rows04096_04608 :=
  screenB558500Block04096_04352.append screenB558500Block04352_04608

def screenB558500Rows04608_04672 : List CellEndpoint := screenB558500Rows04608_04640++screenB558500Rows04640_04672
theorem screenB558500Block04608_04672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04608 screenB558500Boundary04672 screenB558500Rows04608_04672 :=
  screenB558500Block04608_04640.append screenB558500Block04640_04672

def screenB558500Rows04672_04736 : List CellEndpoint := screenB558500Rows04672_04704++screenB558500Rows04704_04736
theorem screenB558500Block04672_04736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04672 screenB558500Boundary04736 screenB558500Rows04672_04736 :=
  screenB558500Block04672_04704.append screenB558500Block04704_04736

def screenB558500Rows04608_04736 : List CellEndpoint := screenB558500Rows04608_04672++screenB558500Rows04672_04736
theorem screenB558500Block04608_04736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04608 screenB558500Boundary04736 screenB558500Rows04608_04736 :=
  screenB558500Block04608_04672.append screenB558500Block04672_04736

def screenB558500Rows04736_04800 : List CellEndpoint := screenB558500Rows04736_04768++screenB558500Rows04768_04800
theorem screenB558500Block04736_04800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04736 screenB558500Boundary04800 screenB558500Rows04736_04800 :=
  screenB558500Block04736_04768.append screenB558500Block04768_04800

def screenB558500Rows04800_04864 : List CellEndpoint := screenB558500Rows04800_04832++screenB558500Rows04832_04864
theorem screenB558500Block04800_04864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04800 screenB558500Boundary04864 screenB558500Rows04800_04864 :=
  screenB558500Block04800_04832.append screenB558500Block04832_04864

def screenB558500Rows04736_04864 : List CellEndpoint := screenB558500Rows04736_04800++screenB558500Rows04800_04864
theorem screenB558500Block04736_04864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04736 screenB558500Boundary04864 screenB558500Rows04736_04864 :=
  screenB558500Block04736_04800.append screenB558500Block04800_04864

def screenB558500Rows04608_04864 : List CellEndpoint := screenB558500Rows04608_04736++screenB558500Rows04736_04864
theorem screenB558500Block04608_04864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04608 screenB558500Boundary04864 screenB558500Rows04608_04864 :=
  screenB558500Block04608_04736.append screenB558500Block04736_04864

def screenB558500Rows04864_04928 : List CellEndpoint := screenB558500Rows04864_04896++screenB558500Rows04896_04928
theorem screenB558500Block04864_04928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04864 screenB558500Boundary04928 screenB558500Rows04864_04928 :=
  screenB558500Block04864_04896.append screenB558500Block04896_04928

def screenB558500Rows04928_04992 : List CellEndpoint := screenB558500Rows04928_04960++screenB558500Rows04960_04992
theorem screenB558500Block04928_04992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04928 screenB558500Boundary04992 screenB558500Rows04928_04992 :=
  screenB558500Block04928_04960.append screenB558500Block04960_04992

def screenB558500Rows04864_04992 : List CellEndpoint := screenB558500Rows04864_04928++screenB558500Rows04928_04992
theorem screenB558500Block04864_04992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04864 screenB558500Boundary04992 screenB558500Rows04864_04992 :=
  screenB558500Block04864_04928.append screenB558500Block04928_04992

def screenB558500Rows04992_05056 : List CellEndpoint := screenB558500Rows04992_05024++screenB558500Rows05024_05056
theorem screenB558500Block04992_05056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04992 screenB558500Boundary05056 screenB558500Rows04992_05056 :=
  screenB558500Block04992_05024.append screenB558500Block05024_05056

def screenB558500Rows05056_05120 : List CellEndpoint := screenB558500Rows05056_05088++screenB558500Rows05088_05120
theorem screenB558500Block05056_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary05056 screenB558500Boundary05120 screenB558500Rows05056_05120 :=
  screenB558500Block05056_05088.append screenB558500Block05088_05120

def screenB558500Rows04992_05120 : List CellEndpoint := screenB558500Rows04992_05056++screenB558500Rows05056_05120
theorem screenB558500Block04992_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04992 screenB558500Boundary05120 screenB558500Rows04992_05120 :=
  screenB558500Block04992_05056.append screenB558500Block05056_05120

def screenB558500Rows04864_05120 : List CellEndpoint := screenB558500Rows04864_04992++screenB558500Rows04992_05120
theorem screenB558500Block04864_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04864 screenB558500Boundary05120 screenB558500Rows04864_05120 :=
  screenB558500Block04864_04992.append screenB558500Block04992_05120

def screenB558500Rows04608_05120 : List CellEndpoint := screenB558500Rows04608_04864++screenB558500Rows04864_05120
theorem screenB558500Block04608_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04608 screenB558500Boundary05120 screenB558500Rows04608_05120 :=
  screenB558500Block04608_04864.append screenB558500Block04864_05120

def screenB558500Rows04096_05120 : List CellEndpoint := screenB558500Rows04096_04608++screenB558500Rows04608_05120
theorem screenB558500Block04096_05120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary05120 screenB558500Rows04096_05120 :=
  screenB558500Block04096_04608.append screenB558500Block04608_05120

end V8.RealModel.ScreenGrid
