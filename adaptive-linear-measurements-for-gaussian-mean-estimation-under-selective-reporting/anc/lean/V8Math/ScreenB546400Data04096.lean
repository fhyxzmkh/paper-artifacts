import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows04096_04128 : List CellEndpoint := [
  ⟨4170366,4414339⟩,
  ⟨4170254,4414234⟩,
  ⟨4170143,4414128⟩,
  ⟨4170032,4414023⟩,
  ⟨4169921,4413917⟩,
  ⟨4169810,4413812⟩,
  ⟨4169699,4413706⟩,
  ⟨4169588,4413601⟩,
  ⟨4169476,4413495⟩,
  ⟨4169365,4413390⟩,
  ⟨4169254,4413284⟩,
  ⟨4169143,4413179⟩,
  ⟨4169032,4413073⟩,
  ⟨4168922,4412968⟩,
  ⟨4168811,4412863⟩,
  ⟨4168700,4412757⟩,
  ⟨4168589,4412652⟩,
  ⟨4168478,4412547⟩,
  ⟨4168367,4412442⟩,
  ⟨4168256,4412336⟩,
  ⟨4168146,4412231⟩,
  ⟨4168035,4412126⟩,
  ⟨4167924,4412021⟩,
  ⟨4167814,4411916⟩,
  ⟨4167703,4411811⟩,
  ⟨4167592,4411706⟩,
  ⟨4167482,4411601⟩,
  ⟨4167371,4411496⟩,
  ⟨4167260,4411391⟩,
  ⟨4167150,4411286⟩,
  ⟨4167039,4411181⟩,
  ⟨4166929,4411076⟩
]

theorem screenB546400Block04096_04128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary04128 screenB546400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4096 screenB546400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04128_04160 : List CellEndpoint := [
  ⟨4166818,4410971⟩,
  ⟨4166708,4410866⟩,
  ⟨4166597,4410761⟩,
  ⟨4166487,4410656⟩,
  ⟨4166377,4410551⟩,
  ⟨4166266,4410447⟩,
  ⟨4166156,4410342⟩,
  ⟨4166046,4410237⟩,
  ⟨4165935,4410132⟩,
  ⟨4165825,4410028⟩,
  ⟨4165715,4409923⟩,
  ⟨4165605,4409818⟩,
  ⟨4165494,4409714⟩,
  ⟨4165384,4409609⟩,
  ⟨4165274,4409505⟩,
  ⟨4165164,4409400⟩,
  ⟨4165054,4409295⟩,
  ⟨4164944,4409191⟩,
  ⟨4164834,4409086⟩,
  ⟨4164724,4408982⟩,
  ⟨4164614,4408878⟩,
  ⟨4164504,4408773⟩,
  ⟨4164394,4408669⟩,
  ⟨4164284,4408564⟩,
  ⟨4164174,4408460⟩,
  ⟨4164064,4408356⟩,
  ⟨4163954,4408251⟩,
  ⟨4163844,4408147⟩,
  ⟨4163735,4408043⟩,
  ⟨4163625,4407939⟩,
  ⟨4163515,4407834⟩,
  ⟨4163405,4407730⟩
]

theorem screenB546400Block04128_04160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04128 screenB546400Boundary04160 screenB546400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4128 screenB546400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04160_04192 : List CellEndpoint := [
  ⟨4163296,4407626⟩,
  ⟨4163186,4407522⟩,
  ⟨4163076,4407418⟩,
  ⟨4162967,4407314⟩,
  ⟨4162857,4407209⟩,
  ⟨4162747,4407105⟩,
  ⟨4162638,4407001⟩,
  ⟨4162528,4406897⟩,
  ⟨4162419,4406793⟩,
  ⟨4162309,4406689⟩,
  ⟨4162200,4406585⟩,
  ⟨4162090,4406482⟩,
  ⟨4161981,4406378⟩,
  ⟨4161872,4406274⟩,
  ⟨4161762,4406170⟩,
  ⟨4161653,4406066⟩,
  ⟨4161543,4405962⟩,
  ⟨4161434,4405858⟩,
  ⟨4161325,4405755⟩,
  ⟨4161216,4405651⟩,
  ⟨4161106,4405547⟩,
  ⟨4160997,4405444⟩,
  ⟨4160888,4405340⟩,
  ⟨4160779,4405236⟩,
  ⟨4160670,4405133⟩,
  ⟨4160560,4405029⟩,
  ⟨4160451,4404925⟩,
  ⟨4160342,4404822⟩,
  ⟨4160233,4404718⟩,
  ⟨4160124,4404615⟩,
  ⟨4160015,4404511⟩,
  ⟨4159906,4404408⟩
]

theorem screenB546400Block04160_04192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04160 screenB546400Boundary04192 screenB546400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4160 screenB546400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04192_04224 : List CellEndpoint := [
  ⟨4159797,4404304⟩,
  ⟨4159688,4404201⟩,
  ⟨4159579,4404098⟩,
  ⟨4159471,4403994⟩,
  ⟨4159362,4403891⟩,
  ⟨4159253,4403787⟩,
  ⟨4159144,4403684⟩,
  ⟨4159035,4403581⟩,
  ⟨4158926,4403478⟩,
  ⟨4158818,4403374⟩,
  ⟨4158709,4403271⟩,
  ⟨4158600,4403168⟩,
  ⟨4158492,4403065⟩,
  ⟨4158383,4402962⟩,
  ⟨4158274,4402858⟩,
  ⟨4158166,4402755⟩,
  ⟨4158057,4402652⟩,
  ⟨4157948,4402549⟩,
  ⟨4157840,4402446⟩,
  ⟨4157731,4402343⟩,
  ⟨4157623,4402240⟩,
  ⟨4157514,4402137⟩,
  ⟨4157406,4402034⟩,
  ⟨4157298,4401931⟩,
  ⟨4157189,4401828⟩,
  ⟨4157081,4401725⟩,
  ⟨4156972,4401623⟩,
  ⟨4156864,4401520⟩,
  ⟨4156756,4401417⟩,
  ⟨4156648,4401314⟩,
  ⟨4156539,4401211⟩,
  ⟨4156431,4401109⟩
]

theorem screenB546400Block04192_04224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04192 screenB546400Boundary04224 screenB546400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4192 screenB546400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04224_04256 : List CellEndpoint := [
  ⟨4156323,4401006⟩,
  ⟨4156215,4400903⟩,
  ⟨4156106,4400800⟩,
  ⟨4155998,4400698⟩,
  ⟨4155890,4400595⟩,
  ⟨4155782,4400492⟩,
  ⟨4155674,4400390⟩,
  ⟨4155566,4400287⟩,
  ⟨4155458,4400185⟩,
  ⟨4155350,4400082⟩,
  ⟨4155242,4399980⟩,
  ⟨4155134,4399877⟩,
  ⟨4155026,4399775⟩,
  ⟨4154918,4399672⟩,
  ⟨4154810,4399570⟩,
  ⟨4154702,4399467⟩,
  ⟨4154594,4399365⟩,
  ⟨4154487,4399263⟩,
  ⟨4154379,4399160⟩,
  ⟨4154271,4399058⟩,
  ⟨4154163,4398956⟩,
  ⟨4154056,4398853⟩,
  ⟨4153948,4398751⟩,
  ⟨4153840,4398649⟩,
  ⟨4153733,4398547⟩,
  ⟨4153625,4398445⟩,
  ⟨4153517,4398342⟩,
  ⟨4153410,4398240⟩,
  ⟨4153302,4398138⟩,
  ⟨4153195,4398036⟩,
  ⟨4153087,4397934⟩,
  ⟨4152979,4397832⟩
]

theorem screenB546400Block04224_04256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04224 screenB546400Boundary04256 screenB546400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4224 screenB546400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04256_04288 : List CellEndpoint := [
  ⟨4152872,4397730⟩,
  ⟨4152765,4397628⟩,
  ⟨4152657,4397526⟩,
  ⟨4152550,4397424⟩,
  ⟨4152442,4397322⟩,
  ⟨4152335,4397220⟩,
  ⟨4152228,4397118⟩,
  ⟨4152120,4397016⟩,
  ⟨4152013,4396914⟩,
  ⟨4151906,4396813⟩,
  ⟨4151798,4396711⟩,
  ⟨4151691,4396609⟩,
  ⟨4151584,4396507⟩,
  ⟨4151477,4396405⟩,
  ⟨4151370,4396304⟩,
  ⟨4151262,4396202⟩,
  ⟨4151155,4396100⟩,
  ⟨4151048,4395999⟩,
  ⟨4150941,4395897⟩,
  ⟨4150834,4395795⟩,
  ⟨4150727,4395694⟩,
  ⟨4150620,4395592⟩,
  ⟨4150513,4395491⟩,
  ⟨4150406,4395389⟩,
  ⟨4150299,4395288⟩,
  ⟨4150192,4395186⟩,
  ⟨4150085,4395085⟩,
  ⟨4149978,4394983⟩,
  ⟨4149872,4394882⟩,
  ⟨4149765,4394780⟩,
  ⟨4149658,4394679⟩,
  ⟨4149551,4394578⟩
]

theorem screenB546400Block04256_04288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04256 screenB546400Boundary04288 screenB546400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4256 screenB546400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04288_04320 : List CellEndpoint := [
  ⟨4149444,4394476⟩,
  ⟨4149338,4394375⟩,
  ⟨4149231,4394274⟩,
  ⟨4149124,4394172⟩,
  ⟨4149018,4394071⟩,
  ⟨4148911,4393970⟩,
  ⟨4148804,4393869⟩,
  ⟨4148698,4393767⟩,
  ⟨4148591,4393666⟩,
  ⟨4148485,4393565⟩,
  ⟨4148378,4393464⟩,
  ⟨4148271,4393363⟩,
  ⟨4148165,4393262⟩,
  ⟨4148059,4393161⟩,
  ⟨4147952,4393060⟩,
  ⟨4147846,4392959⟩,
  ⟨4147739,4392858⟩,
  ⟨4147633,4392757⟩,
  ⟨4147526,4392656⟩,
  ⟨4147420,4392555⟩,
  ⟨4147314,4392454⟩,
  ⟨4147208,4392353⟩,
  ⟨4147101,4392252⟩,
  ⟨4146995,4392151⟩,
  ⟨4146889,4392050⟩,
  ⟨4146783,4391950⟩,
  ⟨4146676,4391849⟩,
  ⟨4146570,4391748⟩,
  ⟨4146464,4391647⟩,
  ⟨4146358,4391547⟩,
  ⟨4146252,4391446⟩,
  ⟨4146146,4391345⟩
]

theorem screenB546400Block04288_04320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04288 screenB546400Boundary04320 screenB546400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4288 screenB546400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04320_04352 : List CellEndpoint := [
  ⟨4146040,4391245⟩,
  ⟨4145934,4391144⟩,
  ⟨4145828,4391043⟩,
  ⟨4145722,4390943⟩,
  ⟨4145616,4390842⟩,
  ⟨4145510,4390742⟩,
  ⟨4145404,4390641⟩,
  ⟨4145298,4390541⟩,
  ⟨4145192,4390440⟩,
  ⟨4145086,4390340⟩,
  ⟨4144980,4390239⟩,
  ⟨4144875,4390139⟩,
  ⟨4144769,4390038⟩,
  ⟨4144663,4389938⟩,
  ⟨4144557,4389838⟩,
  ⟨4144452,4389737⟩,
  ⟨4144346,4389637⟩,
  ⟨4144240,4389537⟩,
  ⟨4144135,4389436⟩,
  ⟨4144029,4389336⟩,
  ⟨4143923,4389236⟩,
  ⟨4143818,4389136⟩,
  ⟨4143712,4389035⟩,
  ⟨4143607,4388935⟩,
  ⟨4143501,4388835⟩,
  ⟨4143396,4388735⟩,
  ⟨4143290,4388635⟩,
  ⟨4143185,4388535⟩,
  ⟨4143079,4388435⟩,
  ⟨4142974,4388335⟩,
  ⟨4142868,4388235⟩,
  ⟨4142763,4388135⟩
]

theorem screenB546400Block04320_04352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04320 screenB546400Boundary04352 screenB546400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4320 screenB546400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04352_04384 : List CellEndpoint := [
  ⟨4142658,4388035⟩,
  ⟨4142552,4387935⟩,
  ⟨4142447,4387835⟩,
  ⟨4142342,4387735⟩,
  ⟨4142237,4387635⟩,
  ⟨4142131,4387535⟩,
  ⟨4142026,4387435⟩,
  ⟨4141921,4387335⟩,
  ⟨4141816,4387236⟩,
  ⟨4141711,4387136⟩,
  ⟨4141605,4387036⟩,
  ⟨4141500,4386936⟩,
  ⟨4141395,4386837⟩,
  ⟨4141290,4386737⟩,
  ⟨4141185,4386637⟩,
  ⟨4141080,4386537⟩,
  ⟨4140975,4386438⟩,
  ⟨4140870,4386338⟩,
  ⟨4140765,4386239⟩,
  ⟨4140660,4386139⟩,
  ⟨4140555,4386039⟩,
  ⟨4140450,4385940⟩,
  ⟨4140346,4385840⟩,
  ⟨4140241,4385741⟩,
  ⟨4140136,4385641⟩,
  ⟨4140031,4385542⟩,
  ⟨4139926,4385442⟩,
  ⟨4139821,4385343⟩,
  ⟨4139717,4385244⟩,
  ⟨4139612,4385144⟩,
  ⟨4139507,4385045⟩,
  ⟨4139403,4384946⟩
]

theorem screenB546400Block04352_04384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04352 screenB546400Boundary04384 screenB546400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4352 screenB546400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04384_04416 : List CellEndpoint := [
  ⟨4139298,4384846⟩,
  ⟨4139193,4384747⟩,
  ⟨4139089,4384648⟩,
  ⟨4138984,4384548⟩,
  ⟨4138880,4384449⟩,
  ⟨4138775,4384350⟩,
  ⟨4138670,4384251⟩,
  ⟨4138566,4384152⟩,
  ⟨4138461,4384052⟩,
  ⟨4138357,4383953⟩,
  ⟨4138253,4383854⟩,
  ⟨4138148,4383755⟩,
  ⟨4138044,4383656⟩,
  ⟨4137939,4383557⟩,
  ⟨4137835,4383458⟩,
  ⟨4137731,4383359⟩,
  ⟨4137626,4383260⟩,
  ⟨4137522,4383161⟩,
  ⟨4137418,4383062⟩,
  ⟨4137314,4382963⟩,
  ⟨4137209,4382864⟩,
  ⟨4137105,4382765⟩,
  ⟨4137001,4382666⟩,
  ⟨4136897,4382567⟩,
  ⟨4136793,4382469⟩,
  ⟨4136688,4382370⟩,
  ⟨4136584,4382271⟩,
  ⟨4136480,4382172⟩,
  ⟨4136376,4382074⟩,
  ⟨4136272,4381975⟩,
  ⟨4136168,4381876⟩,
  ⟨4136064,4381777⟩
]

theorem screenB546400Block04384_04416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04384 screenB546400Boundary04416 screenB546400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4384 screenB546400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04416_04448 : List CellEndpoint := [
  ⟨4135960,4381679⟩,
  ⟨4135856,4381580⟩,
  ⟨4135752,4381481⟩,
  ⟨4135648,4381383⟩,
  ⟨4135544,4381284⟩,
  ⟨4135441,4381186⟩,
  ⟨4135337,4381087⟩,
  ⟨4135233,4380989⟩,
  ⟨4135129,4380890⟩,
  ⟨4135025,4380792⟩,
  ⟨4134922,4380693⟩,
  ⟨4134818,4380595⟩,
  ⟨4134714,4380496⟩,
  ⟨4134610,4380398⟩,
  ⟨4134507,4380300⟩,
  ⟨4134403,4380201⟩,
  ⟨4134299,4380103⟩,
  ⟨4134196,4380005⟩,
  ⟨4134092,4379906⟩,
  ⟨4133989,4379808⟩,
  ⟨4133885,4379710⟩,
  ⟨4133782,4379611⟩,
  ⟨4133678,4379513⟩,
  ⟨4133575,4379415⟩,
  ⟨4133471,4379317⟩,
  ⟨4133368,4379219⟩,
  ⟨4133264,4379121⟩,
  ⟨4133161,4379022⟩,
  ⟨4133057,4378924⟩,
  ⟨4132954,4378826⟩,
  ⟨4132851,4378728⟩,
  ⟨4132747,4378630⟩
]

theorem screenB546400Block04416_04448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04416 screenB546400Boundary04448 screenB546400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4416 screenB546400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04448_04480 : List CellEndpoint := [
  ⟨4132644,4378532⟩,
  ⟨4132541,4378434⟩,
  ⟨4132437,4378336⟩,
  ⟨4132334,4378238⟩,
  ⟨4132231,4378140⟩,
  ⟨4132128,4378042⟩,
  ⟨4132025,4377944⟩,
  ⟨4131921,4377847⟩,
  ⟨4131818,4377749⟩,
  ⟨4131715,4377651⟩,
  ⟨4131612,4377553⟩,
  ⟨4131509,4377455⟩,
  ⟨4131406,4377357⟩,
  ⟨4131303,4377260⟩,
  ⟨4131200,4377162⟩,
  ⟨4131097,4377064⟩,
  ⟨4130994,4376966⟩,
  ⟨4130891,4376869⟩,
  ⟨4130788,4376771⟩,
  ⟨4130685,4376674⟩,
  ⟨4130582,4376576⟩,
  ⟨4130479,4376478⟩,
  ⟨4130377,4376381⟩,
  ⟨4130274,4376283⟩,
  ⟨4130171,4376186⟩,
  ⟨4130068,4376088⟩,
  ⟨4129965,4375991⟩,
  ⟨4129863,4375893⟩,
  ⟨4129760,4375796⟩,
  ⟨4129657,4375698⟩,
  ⟨4129555,4375601⟩,
  ⟨4129452,4375503⟩
]

theorem screenB546400Block04448_04480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04448 screenB546400Boundary04480 screenB546400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4448 screenB546400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04480_04512 : List CellEndpoint := [
  ⟨4129349,4375406⟩,
  ⟨4129247,4375309⟩,
  ⟨4129144,4375211⟩,
  ⟨4129041,4375114⟩,
  ⟨4128939,4375017⟩,
  ⟨4128836,4374919⟩,
  ⟨4128734,4374822⟩,
  ⟨4128631,4374725⟩,
  ⟨4128529,4374628⟩,
  ⟨4128426,4374530⟩,
  ⟨4128324,4374433⟩,
  ⟨4128222,4374336⟩,
  ⟨4128119,4374239⟩,
  ⟨4128017,4374142⟩,
  ⟨4127914,4374045⟩,
  ⟨4127812,4373948⟩,
  ⟨4127710,4373851⟩,
  ⟨4127608,4373753⟩,
  ⟨4127505,4373656⟩,
  ⟨4127403,4373559⟩,
  ⟨4127301,4373462⟩,
  ⟨4127199,4373365⟩,
  ⟨4127096,4373269⟩,
  ⟨4126994,4373172⟩,
  ⟨4126892,4373075⟩,
  ⟨4126790,4372978⟩,
  ⟨4126688,4372881⟩,
  ⟨4126586,4372784⟩,
  ⟨4126484,4372687⟩,
  ⟨4126382,4372590⟩,
  ⟨4126280,4372494⟩,
  ⟨4126178,4372397⟩
]

theorem screenB546400Block04480_04512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04480 screenB546400Boundary04512 screenB546400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4480 screenB546400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04512_04544 : List CellEndpoint := [
  ⟨4126076,4372300⟩,
  ⟨4125974,4372203⟩,
  ⟨4125872,4372107⟩,
  ⟨4125770,4372010⟩,
  ⟨4125668,4371913⟩,
  ⟨4125566,4371817⟩,
  ⟨4125464,4371720⟩,
  ⟨4125362,4371623⟩,
  ⟨4125260,4371527⟩,
  ⟨4125159,4371430⟩,
  ⟨4125057,4371334⟩,
  ⟨4124955,4371237⟩,
  ⟨4124853,4371141⟩,
  ⟨4124752,4371044⟩,
  ⟨4124650,4370948⟩,
  ⟨4124548,4370851⟩,
  ⟨4124447,4370755⟩,
  ⟨4124345,4370658⟩,
  ⟨4124243,4370562⟩,
  ⟨4124142,4370465⟩,
  ⟨4124040,4370369⟩,
  ⟨4123939,4370273⟩,
  ⟨4123837,4370176⟩,
  ⟨4123735,4370080⟩,
  ⟨4123634,4369984⟩,
  ⟨4123532,4369887⟩,
  ⟨4123431,4369791⟩,
  ⟨4123330,4369695⟩,
  ⟨4123228,4369599⟩,
  ⟨4123127,4369503⟩,
  ⟨4123025,4369406⟩,
  ⟨4122924,4369310⟩
]

theorem screenB546400Block04512_04544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04512 screenB546400Boundary04544 screenB546400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4512 screenB546400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04544_04576 : List CellEndpoint := [
  ⟨4122823,4369214⟩,
  ⟨4122721,4369118⟩,
  ⟨4122620,4369022⟩,
  ⟨4122519,4368926⟩,
  ⟨4122418,4368830⟩,
  ⟨4122316,4368734⟩,
  ⟨4122215,4368638⟩,
  ⟨4122114,4368542⟩,
  ⟨4122013,4368446⟩,
  ⟨4121912,4368350⟩,
  ⟨4121810,4368254⟩,
  ⟨4121709,4368158⟩,
  ⟨4121608,4368062⟩,
  ⟨4121507,4367966⟩,
  ⟨4121406,4367870⟩,
  ⟨4121305,4367774⟩,
  ⟨4121204,4367679⟩,
  ⟨4121103,4367583⟩,
  ⟨4121002,4367487⟩,
  ⟨4120901,4367391⟩,
  ⟨4120800,4367295⟩,
  ⟨4120699,4367200⟩,
  ⟨4120598,4367104⟩,
  ⟨4120497,4367008⟩,
  ⟨4120396,4366913⟩,
  ⟨4120296,4366817⟩,
  ⟨4120195,4366721⟩,
  ⟨4120094,4366626⟩,
  ⟨4119993,4366530⟩,
  ⟨4119892,4366434⟩,
  ⟨4119792,4366339⟩,
  ⟨4119691,4366243⟩
]

theorem screenB546400Block04544_04576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04544 screenB546400Boundary04576 screenB546400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4544 screenB546400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04576_04608 : List CellEndpoint := [
  ⟨4119590,4366148⟩,
  ⟨4119490,4366052⟩,
  ⟨4119389,4365957⟩,
  ⟨4119288,4365861⟩,
  ⟨4119188,4365766⟩,
  ⟨4119087,4365670⟩,
  ⟨4118986,4365575⟩,
  ⟨4118886,4365480⟩,
  ⟨4118785,4365384⟩,
  ⟨4118685,4365289⟩,
  ⟨4118584,4365194⟩,
  ⟨4118484,4365098⟩,
  ⟨4118383,4365003⟩,
  ⟨4118283,4364908⟩,
  ⟨4118182,4364812⟩,
  ⟨4118082,4364717⟩,
  ⟨4117982,4364622⟩,
  ⟨4117881,4364527⟩,
  ⟨4117781,4364432⟩,
  ⟨4117681,4364336⟩,
  ⟨4117580,4364241⟩,
  ⟨4117480,4364146⟩,
  ⟨4117380,4364051⟩,
  ⟨4117280,4363956⟩,
  ⟨4117179,4363861⟩,
  ⟨4117079,4363766⟩,
  ⟨4116979,4363671⟩,
  ⟨4116879,4363576⟩,
  ⟨4116779,4363481⟩,
  ⟨4116678,4363386⟩,
  ⟨4116578,4363291⟩,
  ⟨4116478,4363196⟩
]

theorem screenB546400Block04576_04608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04576 screenB546400Boundary04608 screenB546400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4576 screenB546400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04608_04640 : List CellEndpoint := [
  ⟨4116378,4363101⟩,
  ⟨4116278,4363006⟩,
  ⟨4116178,4362911⟩,
  ⟨4116078,4362816⟩,
  ⟨4115978,4362721⟩,
  ⟨4115878,4362627⟩,
  ⟨4115778,4362532⟩,
  ⟨4115678,4362437⟩,
  ⟨4115578,4362342⟩,
  ⟨4115478,4362248⟩,
  ⟨4115378,4362153⟩,
  ⟨4115279,4362058⟩,
  ⟨4115179,4361963⟩,
  ⟨4115079,4361869⟩,
  ⟨4114979,4361774⟩,
  ⟨4114879,4361679⟩,
  ⟨4114780,4361585⟩,
  ⟨4114680,4361490⟩,
  ⟨4114580,4361396⟩,
  ⟨4114480,4361301⟩,
  ⟨4114381,4361206⟩,
  ⟨4114281,4361112⟩,
  ⟨4114181,4361017⟩,
  ⟨4114082,4360923⟩,
  ⟨4113982,4360828⟩,
  ⟨4113883,4360734⟩,
  ⟨4113783,4360640⟩,
  ⟨4113683,4360545⟩,
  ⟨4113584,4360451⟩,
  ⟨4113484,4360356⟩,
  ⟨4113385,4360262⟩,
  ⟨4113285,4360168⟩
]

theorem screenB546400Block04608_04640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04608 screenB546400Boundary04640 screenB546400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4608 screenB546400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04640_04672 : List CellEndpoint := [
  ⟨4113186,4360073⟩,
  ⟨4113086,4359979⟩,
  ⟨4112987,4359885⟩,
  ⟨4112888,4359790⟩,
  ⟨4112788,4359696⟩,
  ⟨4112689,4359602⟩,
  ⟨4112590,4359508⟩,
  ⟨4112490,4359413⟩,
  ⟨4112391,4359319⟩,
  ⟨4112292,4359225⟩,
  ⟨4112192,4359131⟩,
  ⟨4112093,4359037⟩,
  ⟨4111994,4358943⟩,
  ⟨4111895,4358849⟩,
  ⟨4111796,4358755⟩,
  ⟨4111696,4358661⟩,
  ⟨4111597,4358567⟩,
  ⟨4111498,4358473⟩,
  ⟨4111399,4358379⟩,
  ⟨4111300,4358285⟩,
  ⟨4111201,4358191⟩,
  ⟨4111102,4358097⟩,
  ⟨4111003,4358003⟩,
  ⟨4110904,4357909⟩,
  ⟨4110805,4357815⟩,
  ⟨4110706,4357721⟩,
  ⟨4110607,4357627⟩,
  ⟨4110508,4357533⟩,
  ⟨4110409,4357440⟩,
  ⟨4110310,4357346⟩,
  ⟨4110211,4357252⟩,
  ⟨4110112,4357158⟩
]

theorem screenB546400Block04640_04672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04640 screenB546400Boundary04672 screenB546400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4640 screenB546400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04672_04704 : List CellEndpoint := [
  ⟨4110013,4357064⟩,
  ⟨4109915,4356971⟩,
  ⟨4109816,4356877⟩,
  ⟨4109717,4356783⟩,
  ⟨4109618,4356690⟩,
  ⟨4109519,4356596⟩,
  ⟨4109421,4356502⟩,
  ⟨4109322,4356409⟩,
  ⟨4109223,4356315⟩,
  ⟨4109125,4356222⟩,
  ⟨4109026,4356128⟩,
  ⟨4108927,4356035⟩,
  ⟨4108829,4355941⟩,
  ⟨4108730,4355847⟩,
  ⟨4108632,4355754⟩,
  ⟨4108533,4355661⟩,
  ⟨4108434,4355567⟩,
  ⟨4108336,4355474⟩,
  ⟨4108237,4355380⟩,
  ⟨4108139,4355287⟩,
  ⟨4108040,4355193⟩,
  ⟨4107942,4355100⟩,
  ⟨4107844,4355007⟩,
  ⟨4107745,4354913⟩,
  ⟨4107647,4354820⟩,
  ⟨4107548,4354727⟩,
  ⟨4107450,4354634⟩,
  ⟨4107352,4354540⟩,
  ⟨4107253,4354447⟩,
  ⟨4107155,4354354⟩,
  ⟨4107057,4354261⟩,
  ⟨4106959,4354167⟩
]

theorem screenB546400Block04672_04704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04672 screenB546400Boundary04704 screenB546400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4672 screenB546400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04704_04736 : List CellEndpoint := [
  ⟨4106860,4354074⟩,
  ⟨4106762,4353981⟩,
  ⟨4106664,4353888⟩,
  ⟨4106566,4353795⟩,
  ⟨4106468,4353702⟩,
  ⟨4106369,4353609⟩,
  ⟨4106271,4353516⟩,
  ⟨4106173,4353423⟩,
  ⟨4106075,4353330⟩,
  ⟨4105977,4353237⟩,
  ⟨4105879,4353144⟩,
  ⟨4105781,4353051⟩,
  ⟨4105683,4352958⟩,
  ⟨4105585,4352865⟩,
  ⟨4105487,4352772⟩,
  ⟨4105389,4352679⟩,
  ⟨4105291,4352586⟩,
  ⟨4105193,4352493⟩,
  ⟨4105095,4352400⟩,
  ⟨4104997,4352308⟩,
  ⟨4104899,4352215⟩,
  ⟨4104802,4352122⟩,
  ⟨4104704,4352029⟩,
  ⟨4104606,4351937⟩,
  ⟨4104508,4351844⟩,
  ⟨4104410,4351751⟩,
  ⟨4104313,4351658⟩,
  ⟨4104215,4351566⟩,
  ⟨4104117,4351473⟩,
  ⟨4104019,4351380⟩,
  ⟨4103922,4351288⟩,
  ⟨4103824,4351195⟩
]

theorem screenB546400Block04704_04736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04704 screenB546400Boundary04736 screenB546400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4704 screenB546400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04736_04768 : List CellEndpoint := [
  ⟨4103726,4351103⟩,
  ⟨4103629,4351010⟩,
  ⟨4103531,4350917⟩,
  ⟨4103434,4350825⟩,
  ⟨4103336,4350732⟩,
  ⟨4103239,4350640⟩,
  ⟨4103141,4350547⟩,
  ⟨4103043,4350455⟩,
  ⟨4102946,4350363⟩,
  ⟨4102848,4350270⟩,
  ⟨4102751,4350178⟩,
  ⟨4102654,4350085⟩,
  ⟨4102556,4349993⟩,
  ⟨4102459,4349901⟩,
  ⟨4102361,4349808⟩,
  ⟨4102264,4349716⟩,
  ⟨4102167,4349624⟩,
  ⟨4102069,4349531⟩,
  ⟨4101972,4349439⟩,
  ⟨4101875,4349347⟩,
  ⟨4101777,4349254⟩,
  ⟨4101680,4349162⟩,
  ⟨4101583,4349070⟩,
  ⟨4101486,4348978⟩,
  ⟨4101388,4348886⟩,
  ⟨4101291,4348794⟩,
  ⟨4101194,4348701⟩,
  ⟨4101097,4348609⟩,
  ⟨4101000,4348517⟩,
  ⟨4100903,4348425⟩,
  ⟨4100806,4348333⟩,
  ⟨4100709,4348241⟩
]

theorem screenB546400Block04736_04768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04736 screenB546400Boundary04768 screenB546400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4736 screenB546400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04768_04800 : List CellEndpoint := [
  ⟨4100612,4348149⟩,
  ⟨4100514,4348057⟩,
  ⟨4100417,4347965⟩,
  ⟨4100320,4347873⟩,
  ⟨4100223,4347781⟩,
  ⟨4100126,4347689⟩,
  ⟨4100030,4347597⟩,
  ⟨4099933,4347505⟩,
  ⟨4099836,4347413⟩,
  ⟨4099739,4347322⟩,
  ⟨4099642,4347230⟩,
  ⟨4099545,4347138⟩,
  ⟨4099448,4347046⟩,
  ⟨4099351,4346954⟩,
  ⟨4099255,4346862⟩,
  ⟨4099158,4346771⟩,
  ⟨4099061,4346679⟩,
  ⟨4098964,4346587⟩,
  ⟨4098868,4346496⟩,
  ⟨4098771,4346404⟩,
  ⟨4098674,4346312⟩,
  ⟨4098577,4346221⟩,
  ⟨4098481,4346129⟩,
  ⟨4098384,4346037⟩,
  ⟨4098288,4345946⟩,
  ⟨4098191,4345854⟩,
  ⟨4098094,4345762⟩,
  ⟨4097998,4345671⟩,
  ⟨4097901,4345579⟩,
  ⟨4097805,4345488⟩,
  ⟨4097708,4345396⟩,
  ⟨4097612,4345305⟩
]

theorem screenB546400Block04768_04800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04768 screenB546400Boundary04800 screenB546400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4768 screenB546400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04800_04832 : List CellEndpoint := [
  ⟨4097515,4345213⟩,
  ⟨4097419,4345122⟩,
  ⟨4097322,4345031⟩,
  ⟨4097226,4344939⟩,
  ⟨4097130,4344848⟩,
  ⟨4097033,4344756⟩,
  ⟨4096937,4344665⟩,
  ⟨4096840,4344574⟩,
  ⟨4096744,4344482⟩,
  ⟨4096648,4344391⟩,
  ⟨4096551,4344300⟩,
  ⟨4096455,4344208⟩,
  ⟨4096359,4344117⟩,
  ⟨4096263,4344026⟩,
  ⟨4096166,4343935⟩,
  ⟨4096070,4343843⟩,
  ⟨4095974,4343752⟩,
  ⟨4095878,4343661⟩,
  ⟨4095782,4343570⟩,
  ⟨4095686,4343479⟩,
  ⟨4095589,4343388⟩,
  ⟨4095493,4343297⟩,
  ⟨4095397,4343205⟩,
  ⟨4095301,4343114⟩,
  ⟨4095205,4343023⟩,
  ⟨4095109,4342932⟩,
  ⟨4095013,4342841⟩,
  ⟨4094917,4342750⟩,
  ⟨4094821,4342659⟩,
  ⟨4094725,4342568⟩,
  ⟨4094629,4342477⟩,
  ⟨4094533,4342386⟩
]

theorem screenB546400Block04800_04832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04800 screenB546400Boundary04832 screenB546400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4800 screenB546400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04832_04864 : List CellEndpoint := [
  ⟨4094437,4342295⟩,
  ⟨4094342,4342205⟩,
  ⟨4094246,4342114⟩,
  ⟨4094150,4342023⟩,
  ⟨4094054,4341932⟩,
  ⟨4093958,4341841⟩,
  ⟨4093862,4341750⟩,
  ⟨4093767,4341660⟩,
  ⟨4093671,4341569⟩,
  ⟨4093575,4341478⟩,
  ⟨4093479,4341387⟩,
  ⟨4093384,4341297⟩,
  ⟨4093288,4341206⟩,
  ⟨4093192,4341115⟩,
  ⟨4093097,4341024⟩,
  ⟨4093001,4340934⟩,
  ⟨4092905,4340843⟩,
  ⟨4092810,4340752⟩,
  ⟨4092714,4340662⟩,
  ⟨4092619,4340571⟩,
  ⟨4092523,4340481⟩,
  ⟨4092428,4340390⟩,
  ⟨4092332,4340300⟩,
  ⟨4092237,4340209⟩,
  ⟨4092141,4340119⟩,
  ⟨4092046,4340028⟩,
  ⟨4091950,4339938⟩,
  ⟨4091855,4339847⟩,
  ⟨4091759,4339757⟩,
  ⟨4091664,4339666⟩,
  ⟨4091569,4339576⟩,
  ⟨4091473,4339485⟩
]

theorem screenB546400Block04832_04864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04832 screenB546400Boundary04864 screenB546400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4832 screenB546400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04864_04896 : List CellEndpoint := [
  ⟨4091378,4339395⟩,
  ⟨4091283,4339305⟩,
  ⟨4091187,4339214⟩,
  ⟨4091092,4339124⟩,
  ⟨4090997,4339034⟩,
  ⟨4090901,4338943⟩,
  ⟨4090806,4338853⟩,
  ⟨4090711,4338763⟩,
  ⟨4090616,4338673⟩,
  ⟨4090521,4338582⟩,
  ⟨4090425,4338492⟩,
  ⟨4090330,4338402⟩,
  ⟨4090235,4338312⟩,
  ⟨4090140,4338222⟩,
  ⟨4090045,4338132⟩,
  ⟨4089950,4338041⟩,
  ⟨4089855,4337951⟩,
  ⟨4089760,4337861⟩,
  ⟨4089665,4337771⟩,
  ⟨4089570,4337681⟩,
  ⟨4089475,4337591⟩,
  ⟨4089380,4337501⟩,
  ⟨4089285,4337411⟩,
  ⟨4089190,4337321⟩,
  ⟨4089095,4337231⟩,
  ⟨4089000,4337141⟩,
  ⟨4088905,4337051⟩,
  ⟨4088810,4336961⟩,
  ⟨4088715,4336871⟩,
  ⟨4088621,4336781⟩,
  ⟨4088526,4336692⟩,
  ⟨4088431,4336602⟩
]

theorem screenB546400Block04864_04896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04864 screenB546400Boundary04896 screenB546400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4864 screenB546400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04896_04928 : List CellEndpoint := [
  ⟨4088336,4336512⟩,
  ⟨4088241,4336422⟩,
  ⟨4088147,4336332⟩,
  ⟨4088052,4336242⟩,
  ⟨4087957,4336153⟩,
  ⟨4087863,4336063⟩,
  ⟨4087768,4335973⟩,
  ⟨4087673,4335883⟩,
  ⟨4087579,4335794⟩,
  ⟨4087484,4335704⟩,
  ⟨4087389,4335614⟩,
  ⟨4087295,4335525⟩,
  ⟨4087200,4335435⟩,
  ⟨4087106,4335345⟩,
  ⟨4087011,4335256⟩,
  ⟨4086917,4335166⟩,
  ⟨4086822,4335077⟩,
  ⟨4086728,4334987⟩,
  ⟨4086633,4334898⟩,
  ⟨4086539,4334808⟩,
  ⟨4086444,4334719⟩,
  ⟨4086350,4334629⟩,
  ⟨4086255,4334540⟩,
  ⟨4086161,4334450⟩,
  ⟨4086067,4334361⟩,
  ⟨4085972,4334271⟩,
  ⟨4085878,4334182⟩,
  ⟨4085784,4334092⟩,
  ⟨4085689,4334003⟩,
  ⟨4085595,4333914⟩,
  ⟨4085501,4333824⟩,
  ⟨4085407,4333735⟩
]

theorem screenB546400Block04896_04928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04896 screenB546400Boundary04928 screenB546400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4896 screenB546400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04928_04960 : List CellEndpoint := [
  ⟨4085312,4333646⟩,
  ⟨4085218,4333556⟩,
  ⟨4085124,4333467⟩,
  ⟨4085030,4333378⟩,
  ⟨4084936,4333289⟩,
  ⟨4084841,4333199⟩,
  ⟨4084747,4333110⟩,
  ⟨4084653,4333021⟩,
  ⟨4084559,4332932⟩,
  ⟨4084465,4332843⟩,
  ⟨4084371,4332754⟩,
  ⟨4084277,4332664⟩,
  ⟨4084183,4332575⟩,
  ⟨4084089,4332486⟩,
  ⟨4083995,4332397⟩,
  ⟨4083901,4332308⟩,
  ⟨4083807,4332219⟩,
  ⟨4083713,4332130⟩,
  ⟨4083619,4332041⟩,
  ⟨4083525,4331952⟩,
  ⟨4083431,4331863⟩,
  ⟨4083338,4331774⟩,
  ⟨4083244,4331685⟩,
  ⟨4083150,4331596⟩,
  ⟨4083056,4331507⟩,
  ⟨4082962,4331418⟩,
  ⟨4082868,4331329⟩,
  ⟨4082775,4331241⟩,
  ⟨4082681,4331152⟩,
  ⟨4082587,4331063⟩,
  ⟨4082493,4330974⟩,
  ⟨4082400,4330885⟩
]

theorem screenB546400Block04928_04960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04928 screenB546400Boundary04960 screenB546400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4928 screenB546400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04960_04992 : List CellEndpoint := [
  ⟨4082306,4330796⟩,
  ⟨4082212,4330708⟩,
  ⟨4082119,4330619⟩,
  ⟨4082025,4330530⟩,
  ⟨4081931,4330441⟩,
  ⟨4081838,4330353⟩,
  ⟨4081744,4330264⟩,
  ⟨4081651,4330175⟩,
  ⟨4081557,4330087⟩,
  ⟨4081464,4329998⟩,
  ⟨4081370,4329910⟩,
  ⟨4081277,4329821⟩,
  ⟨4081183,4329732⟩,
  ⟨4081090,4329644⟩,
  ⟨4080996,4329555⟩,
  ⟨4080903,4329467⟩,
  ⟨4080809,4329378⟩,
  ⟨4080716,4329290⟩,
  ⟨4080623,4329201⟩,
  ⟨4080529,4329113⟩,
  ⟨4080436,4329024⟩,
  ⟨4080343,4328936⟩,
  ⟨4080249,4328847⟩,
  ⟨4080156,4328759⟩,
  ⟨4080063,4328670⟩,
  ⟨4079969,4328582⟩,
  ⟨4079876,4328494⟩,
  ⟨4079783,4328405⟩,
  ⟨4079690,4328317⟩,
  ⟨4079597,4328229⟩,
  ⟨4079503,4328140⟩,
  ⟨4079410,4328052⟩
]

theorem screenB546400Block04960_04992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04960 screenB546400Boundary04992 screenB546400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4960 screenB546400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04992_05024 : List CellEndpoint := [
  ⟨4079317,4327964⟩,
  ⟨4079224,4327876⟩,
  ⟨4079131,4327787⟩,
  ⟨4079038,4327699⟩,
  ⟨4078945,4327611⟩,
  ⟨4078852,4327523⟩,
  ⟨4078759,4327435⟩,
  ⟨4078666,4327346⟩,
  ⟨4078572,4327258⟩,
  ⟨4078479,4327170⟩,
  ⟨4078387,4327082⟩,
  ⟨4078294,4326994⟩,
  ⟨4078201,4326906⟩,
  ⟨4078108,4326818⟩,
  ⟨4078015,4326730⟩,
  ⟨4077922,4326642⟩,
  ⟨4077829,4326554⟩,
  ⟨4077736,4326466⟩,
  ⟨4077643,4326378⟩,
  ⟨4077550,4326290⟩,
  ⟨4077458,4326202⟩,
  ⟨4077365,4326114⟩,
  ⟨4077272,4326026⟩,
  ⟨4077179,4325938⟩,
  ⟨4077087,4325850⟩,
  ⟨4076994,4325762⟩,
  ⟨4076901,4325674⟩,
  ⟨4076808,4325587⟩,
  ⟨4076716,4325499⟩,
  ⟨4076623,4325411⟩,
  ⟨4076530,4325323⟩,
  ⟨4076438,4325235⟩
]

theorem screenB546400Block04992_05024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04992 screenB546400Boundary05024 screenB546400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4992 screenB546400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05024_05056 : List CellEndpoint := [
  ⟨4076345,4325148⟩,
  ⟨4076253,4325060⟩,
  ⟨4076160,4324972⟩,
  ⟨4076067,4324884⟩,
  ⟨4075975,4324797⟩,
  ⟨4075882,4324709⟩,
  ⟨4075790,4324621⟩,
  ⟨4075697,4324534⟩,
  ⟨4075605,4324446⟩,
  ⟨4075512,4324358⟩,
  ⟨4075420,4324271⟩,
  ⟨4075327,4324183⟩,
  ⟨4075235,4324096⟩,
  ⟨4075143,4324008⟩,
  ⟨4075050,4323921⟩,
  ⟨4074958,4323833⟩,
  ⟨4074866,4323746⟩,
  ⟨4074773,4323658⟩,
  ⟨4074681,4323571⟩,
  ⟨4074589,4323483⟩,
  ⟨4074496,4323396⟩,
  ⟨4074404,4323308⟩,
  ⟨4074312,4323221⟩,
  ⟨4074220,4323133⟩,
  ⟨4074127,4323046⟩,
  ⟨4074035,4322959⟩,
  ⟨4073943,4322871⟩,
  ⟨4073851,4322784⟩,
  ⟨4073759,4322697⟩,
  ⟨4073666,4322609⟩,
  ⟨4073574,4322522⟩,
  ⟨4073482,4322435⟩
]

theorem screenB546400Block05024_05056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05024 screenB546400Boundary05056 screenB546400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5024 screenB546400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05056_05088 : List CellEndpoint := [
  ⟨4073390,4322348⟩,
  ⟨4073298,4322260⟩,
  ⟨4073206,4322173⟩,
  ⟨4073114,4322086⟩,
  ⟨4073022,4321999⟩,
  ⟨4072930,4321912⟩,
  ⟨4072838,4321824⟩,
  ⟨4072746,4321737⟩,
  ⟨4072654,4321650⟩,
  ⟨4072562,4321563⟩,
  ⟨4072470,4321476⟩,
  ⟨4072378,4321389⟩,
  ⟨4072286,4321302⟩,
  ⟨4072194,4321215⟩,
  ⟨4072103,4321128⟩,
  ⟨4072011,4321041⟩,
  ⟨4071919,4320954⟩,
  ⟨4071827,4320867⟩,
  ⟨4071735,4320780⟩,
  ⟨4071644,4320693⟩,
  ⟨4071552,4320606⟩,
  ⟨4071460,4320519⟩,
  ⟨4071368,4320432⟩,
  ⟨4071277,4320345⟩,
  ⟨4071185,4320258⟩,
  ⟨4071093,4320171⟩,
  ⟨4071002,4320084⟩,
  ⟨4070910,4319998⟩,
  ⟨4070818,4319911⟩,
  ⟨4070727,4319824⟩,
  ⟨4070635,4319737⟩,
  ⟨4070543,4319650⟩
]

theorem screenB546400Block05056_05088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05056 screenB546400Boundary05088 screenB546400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5056 screenB546400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows05088_05120 : List CellEndpoint := [
  ⟨4070452,4319564⟩,
  ⟨4070360,4319477⟩,
  ⟨4070269,4319390⟩,
  ⟨4070177,4319303⟩,
  ⟨4070086,4319217⟩,
  ⟨4069994,4319130⟩,
  ⟨4069903,4319043⟩,
  ⟨4069811,4318957⟩,
  ⟨4069720,4318870⟩,
  ⟨4069628,4318783⟩,
  ⟨4069537,4318697⟩,
  ⟨4069446,4318610⟩,
  ⟨4069354,4318524⟩,
  ⟨4069263,4318437⟩,
  ⟨4069172,4318351⟩,
  ⟨4069080,4318264⟩,
  ⟨4068989,4318178⟩,
  ⟨4068898,4318091⟩,
  ⟨4068806,4318005⟩,
  ⟨4068715,4317918⟩,
  ⟨4068624,4317832⟩,
  ⟨4068533,4317745⟩,
  ⟨4068441,4317659⟩,
  ⟨4068350,4317572⟩,
  ⟨4068259,4317486⟩,
  ⟨4068168,4317400⟩,
  ⟨4068077,4317313⟩,
  ⟨4067986,4317227⟩,
  ⟨4067894,4317141⟩,
  ⟨4067803,4317054⟩,
  ⟨4067712,4316968⟩,
  ⟨4067621,4316882⟩
]

theorem screenB546400Block05088_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05088 screenB546400Boundary05120 screenB546400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 5088 screenB546400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04096_04160 : List CellEndpoint := screenB546400Rows04096_04128++screenB546400Rows04128_04160
theorem screenB546400Block04096_04160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary04160 screenB546400Rows04096_04160 :=
  screenB546400Block04096_04128.append screenB546400Block04128_04160

def screenB546400Rows04160_04224 : List CellEndpoint := screenB546400Rows04160_04192++screenB546400Rows04192_04224
theorem screenB546400Block04160_04224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04160 screenB546400Boundary04224 screenB546400Rows04160_04224 :=
  screenB546400Block04160_04192.append screenB546400Block04192_04224

def screenB546400Rows04096_04224 : List CellEndpoint := screenB546400Rows04096_04160++screenB546400Rows04160_04224
theorem screenB546400Block04096_04224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary04224 screenB546400Rows04096_04224 :=
  screenB546400Block04096_04160.append screenB546400Block04160_04224

def screenB546400Rows04224_04288 : List CellEndpoint := screenB546400Rows04224_04256++screenB546400Rows04256_04288
theorem screenB546400Block04224_04288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04224 screenB546400Boundary04288 screenB546400Rows04224_04288 :=
  screenB546400Block04224_04256.append screenB546400Block04256_04288

def screenB546400Rows04288_04352 : List CellEndpoint := screenB546400Rows04288_04320++screenB546400Rows04320_04352
theorem screenB546400Block04288_04352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04288 screenB546400Boundary04352 screenB546400Rows04288_04352 :=
  screenB546400Block04288_04320.append screenB546400Block04320_04352

def screenB546400Rows04224_04352 : List CellEndpoint := screenB546400Rows04224_04288++screenB546400Rows04288_04352
theorem screenB546400Block04224_04352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04224 screenB546400Boundary04352 screenB546400Rows04224_04352 :=
  screenB546400Block04224_04288.append screenB546400Block04288_04352

def screenB546400Rows04096_04352 : List CellEndpoint := screenB546400Rows04096_04224++screenB546400Rows04224_04352
theorem screenB546400Block04096_04352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary04352 screenB546400Rows04096_04352 :=
  screenB546400Block04096_04224.append screenB546400Block04224_04352

def screenB546400Rows04352_04416 : List CellEndpoint := screenB546400Rows04352_04384++screenB546400Rows04384_04416
theorem screenB546400Block04352_04416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04352 screenB546400Boundary04416 screenB546400Rows04352_04416 :=
  screenB546400Block04352_04384.append screenB546400Block04384_04416

def screenB546400Rows04416_04480 : List CellEndpoint := screenB546400Rows04416_04448++screenB546400Rows04448_04480
theorem screenB546400Block04416_04480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04416 screenB546400Boundary04480 screenB546400Rows04416_04480 :=
  screenB546400Block04416_04448.append screenB546400Block04448_04480

def screenB546400Rows04352_04480 : List CellEndpoint := screenB546400Rows04352_04416++screenB546400Rows04416_04480
theorem screenB546400Block04352_04480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04352 screenB546400Boundary04480 screenB546400Rows04352_04480 :=
  screenB546400Block04352_04416.append screenB546400Block04416_04480

def screenB546400Rows04480_04544 : List CellEndpoint := screenB546400Rows04480_04512++screenB546400Rows04512_04544
theorem screenB546400Block04480_04544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04480 screenB546400Boundary04544 screenB546400Rows04480_04544 :=
  screenB546400Block04480_04512.append screenB546400Block04512_04544

def screenB546400Rows04544_04608 : List CellEndpoint := screenB546400Rows04544_04576++screenB546400Rows04576_04608
theorem screenB546400Block04544_04608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04544 screenB546400Boundary04608 screenB546400Rows04544_04608 :=
  screenB546400Block04544_04576.append screenB546400Block04576_04608

def screenB546400Rows04480_04608 : List CellEndpoint := screenB546400Rows04480_04544++screenB546400Rows04544_04608
theorem screenB546400Block04480_04608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04480 screenB546400Boundary04608 screenB546400Rows04480_04608 :=
  screenB546400Block04480_04544.append screenB546400Block04544_04608

def screenB546400Rows04352_04608 : List CellEndpoint := screenB546400Rows04352_04480++screenB546400Rows04480_04608
theorem screenB546400Block04352_04608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04352 screenB546400Boundary04608 screenB546400Rows04352_04608 :=
  screenB546400Block04352_04480.append screenB546400Block04480_04608

def screenB546400Rows04096_04608 : List CellEndpoint := screenB546400Rows04096_04352++screenB546400Rows04352_04608
theorem screenB546400Block04096_04608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary04608 screenB546400Rows04096_04608 :=
  screenB546400Block04096_04352.append screenB546400Block04352_04608

def screenB546400Rows04608_04672 : List CellEndpoint := screenB546400Rows04608_04640++screenB546400Rows04640_04672
theorem screenB546400Block04608_04672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04608 screenB546400Boundary04672 screenB546400Rows04608_04672 :=
  screenB546400Block04608_04640.append screenB546400Block04640_04672

def screenB546400Rows04672_04736 : List CellEndpoint := screenB546400Rows04672_04704++screenB546400Rows04704_04736
theorem screenB546400Block04672_04736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04672 screenB546400Boundary04736 screenB546400Rows04672_04736 :=
  screenB546400Block04672_04704.append screenB546400Block04704_04736

def screenB546400Rows04608_04736 : List CellEndpoint := screenB546400Rows04608_04672++screenB546400Rows04672_04736
theorem screenB546400Block04608_04736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04608 screenB546400Boundary04736 screenB546400Rows04608_04736 :=
  screenB546400Block04608_04672.append screenB546400Block04672_04736

def screenB546400Rows04736_04800 : List CellEndpoint := screenB546400Rows04736_04768++screenB546400Rows04768_04800
theorem screenB546400Block04736_04800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04736 screenB546400Boundary04800 screenB546400Rows04736_04800 :=
  screenB546400Block04736_04768.append screenB546400Block04768_04800

def screenB546400Rows04800_04864 : List CellEndpoint := screenB546400Rows04800_04832++screenB546400Rows04832_04864
theorem screenB546400Block04800_04864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04800 screenB546400Boundary04864 screenB546400Rows04800_04864 :=
  screenB546400Block04800_04832.append screenB546400Block04832_04864

def screenB546400Rows04736_04864 : List CellEndpoint := screenB546400Rows04736_04800++screenB546400Rows04800_04864
theorem screenB546400Block04736_04864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04736 screenB546400Boundary04864 screenB546400Rows04736_04864 :=
  screenB546400Block04736_04800.append screenB546400Block04800_04864

def screenB546400Rows04608_04864 : List CellEndpoint := screenB546400Rows04608_04736++screenB546400Rows04736_04864
theorem screenB546400Block04608_04864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04608 screenB546400Boundary04864 screenB546400Rows04608_04864 :=
  screenB546400Block04608_04736.append screenB546400Block04736_04864

def screenB546400Rows04864_04928 : List CellEndpoint := screenB546400Rows04864_04896++screenB546400Rows04896_04928
theorem screenB546400Block04864_04928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04864 screenB546400Boundary04928 screenB546400Rows04864_04928 :=
  screenB546400Block04864_04896.append screenB546400Block04896_04928

def screenB546400Rows04928_04992 : List CellEndpoint := screenB546400Rows04928_04960++screenB546400Rows04960_04992
theorem screenB546400Block04928_04992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04928 screenB546400Boundary04992 screenB546400Rows04928_04992 :=
  screenB546400Block04928_04960.append screenB546400Block04960_04992

def screenB546400Rows04864_04992 : List CellEndpoint := screenB546400Rows04864_04928++screenB546400Rows04928_04992
theorem screenB546400Block04864_04992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04864 screenB546400Boundary04992 screenB546400Rows04864_04992 :=
  screenB546400Block04864_04928.append screenB546400Block04928_04992

def screenB546400Rows04992_05056 : List CellEndpoint := screenB546400Rows04992_05024++screenB546400Rows05024_05056
theorem screenB546400Block04992_05056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04992 screenB546400Boundary05056 screenB546400Rows04992_05056 :=
  screenB546400Block04992_05024.append screenB546400Block05024_05056

def screenB546400Rows05056_05120 : List CellEndpoint := screenB546400Rows05056_05088++screenB546400Rows05088_05120
theorem screenB546400Block05056_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary05056 screenB546400Boundary05120 screenB546400Rows05056_05120 :=
  screenB546400Block05056_05088.append screenB546400Block05088_05120

def screenB546400Rows04992_05120 : List CellEndpoint := screenB546400Rows04992_05056++screenB546400Rows05056_05120
theorem screenB546400Block04992_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04992 screenB546400Boundary05120 screenB546400Rows04992_05120 :=
  screenB546400Block04992_05056.append screenB546400Block05056_05120

def screenB546400Rows04864_05120 : List CellEndpoint := screenB546400Rows04864_04992++screenB546400Rows04992_05120
theorem screenB546400Block04864_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04864 screenB546400Boundary05120 screenB546400Rows04864_05120 :=
  screenB546400Block04864_04992.append screenB546400Block04992_05120

def screenB546400Rows04608_05120 : List CellEndpoint := screenB546400Rows04608_04864++screenB546400Rows04864_05120
theorem screenB546400Block04608_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04608 screenB546400Boundary05120 screenB546400Rows04608_05120 :=
  screenB546400Block04608_04864.append screenB546400Block04864_05120

def screenB546400Rows04096_05120 : List CellEndpoint := screenB546400Rows04096_04608++screenB546400Rows04608_05120
theorem screenB546400Block04096_05120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary05120 screenB546400Rows04096_05120 :=
  screenB546400Block04096_04608.append screenB546400Block04608_05120

end V8.RealModel.ScreenGrid
