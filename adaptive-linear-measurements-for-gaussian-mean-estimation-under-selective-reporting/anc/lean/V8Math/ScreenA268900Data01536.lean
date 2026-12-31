import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows01536_01568 : List CellEndpoint := [
  ⟨4437278,4668587⟩,
  ⟨4436998,4668320⟩,
  ⟨4436718,4668052⟩,
  ⟨4436438,4667785⟩,
  ⟨4436158,4667518⟩,
  ⟨4435879,4667251⟩,
  ⟨4435600,4666985⟩,
  ⟨4435321,4666718⟩,
  ⟨4435042,4666452⟩,
  ⟨4434763,4666186⟩,
  ⟨4434484,4665920⟩,
  ⟨4434206,4665654⟩,
  ⟨4433927,4665388⟩,
  ⟨4433649,4665122⟩,
  ⟨4433371,4664857⟩,
  ⟨4433094,4664592⟩,
  ⟨4432816,4664327⟩,
  ⟨4432538,4664062⟩,
  ⟨4432261,4663797⟩,
  ⟨4431984,4663532⟩,
  ⟨4431707,4663268⟩,
  ⟨4431430,4663003⟩,
  ⟨4431153,4662739⟩,
  ⟨4430877,4662475⟩,
  ⟨4430601,4662211⟩,
  ⟨4430324,4661948⟩,
  ⟨4430048,4661684⟩,
  ⟨4429773,4661421⟩,
  ⟨4429497,4661158⟩,
  ⟨4429221,4660895⟩,
  ⟨4428946,4660632⟩,
  ⟨4428671,4660369⟩
]

theorem screenA268900Block01536_01568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01536 screenA268900Boundary01568 screenA268900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1536 screenA268900Rows01536_01568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01568_01600 : List CellEndpoint := [
  ⟨4428396,4660106⟩,
  ⟨4428121,4659844⟩,
  ⟨4427846,4659581⟩,
  ⟨4427571,4659319⟩,
  ⟨4427297,4659057⟩,
  ⟨4427023,4658795⟩,
  ⟨4426749,4658534⟩,
  ⟨4426475,4658272⟩,
  ⟨4426201,4658011⟩,
  ⟨4425927,4657750⟩,
  ⟨4425654,4657488⟩,
  ⟨4425380,4657228⟩,
  ⟨4425107,4656967⟩,
  ⟨4424834,4656706⟩,
  ⟨4424561,4656446⟩,
  ⟨4424289,4656185⟩,
  ⟨4424016,4655925⟩,
  ⟨4423744,4655665⟩,
  ⟨4423472,4655405⟩,
  ⟨4423199,4655146⟩,
  ⟨4422928,4654886⟩,
  ⟨4422656,4654627⟩,
  ⟨4422384,4654367⟩,
  ⟨4422113,4654108⟩,
  ⟨4421842,4653849⟩,
  ⟨4421570,4653590⟩,
  ⟨4421299,4653332⟩,
  ⟨4421029,4653073⟩,
  ⟨4420758,4652815⟩,
  ⟨4420487,4652556⟩,
  ⟨4420217,4652298⟩,
  ⟨4419947,4652040⟩
]

theorem screenA268900Block01568_01600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01568 screenA268900Boundary01600 screenA268900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1568 screenA268900Rows01568_01600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01600_01632 : List CellEndpoint := [
  ⟨4419677,4651783⟩,
  ⟨4419407,4651525⟩,
  ⟨4419137,4651268⟩,
  ⟨4418868,4651010⟩,
  ⟨4418598,4650753⟩,
  ⟨4418329,4650496⟩,
  ⟨4418060,4650239⟩,
  ⟨4417791,4649982⟩,
  ⟨4417522,4649726⟩,
  ⟨4417253,4649469⟩,
  ⟨4416985,4649213⟩,
  ⟨4416716,4648957⟩,
  ⟨4416448,4648701⟩,
  ⟨4416180,4648445⟩,
  ⟨4415912,4648189⟩,
  ⟨4415644,4647934⟩,
  ⟨4415377,4647678⟩,
  ⟨4415109,4647423⟩,
  ⟨4414842,4647168⟩,
  ⟨4414575,4646913⟩,
  ⟨4414308,4646658⟩,
  ⟨4414041,4646403⟩,
  ⟨4413774,4646148⟩,
  ⟨4413508,4645894⟩,
  ⟨4413241,4645640⟩,
  ⟨4412975,4645386⟩,
  ⟨4412709,4645132⟩,
  ⟨4412443,4644878⟩,
  ⟨4412177,4644624⟩,
  ⟨4411911,4644370⟩,
  ⟨4411646,4644117⟩,
  ⟨4411380,4643864⟩
]

theorem screenA268900Block01600_01632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01600 screenA268900Boundary01632 screenA268900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1600 screenA268900Rows01600_01632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01632_01664 : List CellEndpoint := [
  ⟨4411115,4643611⟩,
  ⟨4410850,4643358⟩,
  ⟨4410585,4643105⟩,
  ⟨4410320,4642852⟩,
  ⟨4410056,4642599⟩,
  ⟨4409791,4642347⟩,
  ⟨4409527,4642095⟩,
  ⟨4409263,4641843⟩,
  ⟨4408999,4641591⟩,
  ⟨4408735,4641339⟩,
  ⟨4408471,4641087⟩,
  ⟨4408207,4640835⟩,
  ⟨4407944,4640584⟩,
  ⟨4407681,4640333⟩,
  ⟨4407417,4640082⟩,
  ⟨4407154,4639831⟩,
  ⟨4406891,4639580⟩,
  ⟨4406629,4639329⟩,
  ⟨4406366,4639078⟩,
  ⟨4406104,4638828⟩,
  ⟨4405841,4638577⟩,
  ⟨4405579,4638327⟩,
  ⟨4405317,4638077⟩,
  ⟨4405055,4637827⟩,
  ⟨4404794,4637578⟩,
  ⟨4404532,4637328⟩,
  ⟨4404271,4637078⟩,
  ⟨4404009,4636829⟩,
  ⟨4403748,4636580⟩,
  ⟨4403487,4636331⟩,
  ⟨4403226,4636082⟩,
  ⟨4402965,4635833⟩
]

theorem screenA268900Block01632_01664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01632 screenA268900Boundary01664 screenA268900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1632 screenA268900Rows01632_01664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01664_01696 : List CellEndpoint := [
  ⟨4402705,4635584⟩,
  ⟨4402444,4635336⟩,
  ⟨4402184,4635087⟩,
  ⟨4401924,4634839⟩,
  ⟨4401664,4634591⟩,
  ⟨4401404,4634343⟩,
  ⟨4401144,4634095⟩,
  ⟨4400885,4633848⟩,
  ⟨4400625,4633600⟩,
  ⟨4400366,4633352⟩,
  ⟨4400107,4633105⟩,
  ⟨4399848,4632858⟩,
  ⟨4399589,4632611⟩,
  ⟨4399330,4632364⟩,
  ⟨4399072,4632117⟩,
  ⟨4398813,4631871⟩,
  ⟨4398555,4631624⟩,
  ⟨4398297,4631378⟩,
  ⟨4398039,4631132⟩,
  ⟨4397781,4630886⟩,
  ⟨4397523,4630640⟩,
  ⟨4397265,4630394⟩,
  ⟨4397008,4630148⟩,
  ⟨4396750,4629902⟩,
  ⟨4396493,4629657⟩,
  ⟨4396236,4629412⟩,
  ⟨4395979,4629167⟩,
  ⟨4395722,4628922⟩,
  ⟨4395466,4628677⟩,
  ⟨4395209,4628432⟩,
  ⟨4394953,4628187⟩,
  ⟨4394697,4627943⟩
]

theorem screenA268900Block01664_01696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01664 screenA268900Boundary01696 screenA268900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1664 screenA268900Rows01664_01696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01696_01728 : List CellEndpoint := [
  ⟨4394440,4627698⟩,
  ⟨4394184,4627454⟩,
  ⟨4393929,4627210⟩,
  ⟨4393673,4626966⟩,
  ⟨4393417,4626722⟩,
  ⟨4393162,4626479⟩,
  ⟨4392907,4626235⟩,
  ⟨4392651,4625992⟩,
  ⟨4392396,4625748⟩,
  ⟨4392142,4625505⟩,
  ⟨4391887,4625262⟩,
  ⟨4391632,4625019⟩,
  ⟨4391378,4624776⟩,
  ⟨4391123,4624534⟩,
  ⟨4390869,4624291⟩,
  ⟨4390615,4624049⟩,
  ⟨4390361,4623807⟩,
  ⟨4390107,4623564⟩,
  ⟨4389854,4623322⟩,
  ⟨4389600,4623081⟩,
  ⟨4389347,4622839⟩,
  ⟨4389094,4622597⟩,
  ⟨4388840,4622356⟩,
  ⟨4388587,4622114⟩,
  ⟨4388335,4621873⟩,
  ⟨4388082,4621632⟩,
  ⟨4387829,4621391⟩,
  ⟨4387577,4621150⟩,
  ⟨4387324,4620910⟩,
  ⟨4387072,4620669⟩,
  ⟨4386820,4620428⟩,
  ⟨4386568,4620188⟩
]

theorem screenA268900Block01696_01728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01696 screenA268900Boundary01728 screenA268900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1696 screenA268900Rows01696_01728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01728_01760 : List CellEndpoint := [
  ⟨4386316,4619948⟩,
  ⟨4386065,4619708⟩,
  ⟨4385813,4619468⟩,
  ⟨4385562,4619228⟩,
  ⟨4385311,4618988⟩,
  ⟨4385059,4618749⟩,
  ⟨4384808,4618509⟩,
  ⟨4384558,4618270⟩,
  ⟨4384307,4618031⟩,
  ⟨4384056,4617792⟩,
  ⟨4383806,4617553⟩,
  ⟨4383555,4617314⟩,
  ⟨4383305,4617075⟩,
  ⟨4383055,4616837⟩,
  ⟨4382805,4616598⟩,
  ⟨4382555,4616360⟩,
  ⟨4382306,4616122⟩,
  ⟨4382056,4615884⟩,
  ⟨4381807,4615646⟩,
  ⟨4381557,4615408⟩,
  ⟨4381308,4615170⟩,
  ⟨4381059,4614933⟩,
  ⟨4380810,4614695⟩,
  ⟨4380561,4614458⟩,
  ⟨4380313,4614221⟩,
  ⟨4380064,4613984⟩,
  ⟨4379816,4613747⟩,
  ⟨4379567,4613510⟩,
  ⟨4379319,4613273⟩,
  ⟨4379071,4613037⟩,
  ⟨4378823,4612800⟩,
  ⟨4378576,4612564⟩
]

theorem screenA268900Block01728_01760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01728 screenA268900Boundary01760 screenA268900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1728 screenA268900Rows01728_01760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01760_01792 : List CellEndpoint := [
  ⟨4378328,4612328⟩,
  ⟨4378081,4612092⟩,
  ⟨4377833,4611856⟩,
  ⟨4377586,4611620⟩,
  ⟨4377339,4611384⟩,
  ⟨4377092,4611149⟩,
  ⟨4376845,4610913⟩,
  ⟨4376598,4610678⟩,
  ⟨4376352,4610443⟩,
  ⟨4376105,4610208⟩,
  ⟨4375859,4609973⟩,
  ⟨4375612,4609738⟩,
  ⟨4375366,4609503⟩,
  ⟨4375120,4609269⟩,
  ⟨4374875,4609034⟩,
  ⟨4374629,4608800⟩,
  ⟨4374383,4608565⟩,
  ⟨4374138,4608331⟩,
  ⟨4373892,4608097⟩,
  ⟨4373647,4607863⟩,
  ⟨4373402,4607630⟩,
  ⟨4373157,4607396⟩,
  ⟨4372912,4607163⟩,
  ⟨4372667,4606929⟩,
  ⟨4372423,4606696⟩,
  ⟨4372178,4606463⟩,
  ⟨4371934,4606230⟩,
  ⟨4371690,4605997⟩,
  ⟨4371446,4605764⟩,
  ⟨4371202,4605531⟩,
  ⟨4370958,4605299⟩,
  ⟨4370714,4605066⟩
]

theorem screenA268900Block01760_01792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01760 screenA268900Boundary01792 screenA268900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1760 screenA268900Rows01760_01792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01536_01600 : List CellEndpoint := screenA268900Rows01536_01568++screenA268900Rows01568_01600
theorem screenA268900Block01536_01600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01536 screenA268900Boundary01600 screenA268900Rows01536_01600 :=
  screenA268900Block01536_01568.append screenA268900Block01568_01600

def screenA268900Rows01600_01664 : List CellEndpoint := screenA268900Rows01600_01632++screenA268900Rows01632_01664
theorem screenA268900Block01600_01664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01600 screenA268900Boundary01664 screenA268900Rows01600_01664 :=
  screenA268900Block01600_01632.append screenA268900Block01632_01664

def screenA268900Rows01536_01664 : List CellEndpoint := screenA268900Rows01536_01600++screenA268900Rows01600_01664
theorem screenA268900Block01536_01664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01536 screenA268900Boundary01664 screenA268900Rows01536_01664 :=
  screenA268900Block01536_01600.append screenA268900Block01600_01664

def screenA268900Rows01664_01728 : List CellEndpoint := screenA268900Rows01664_01696++screenA268900Rows01696_01728
theorem screenA268900Block01664_01728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01664 screenA268900Boundary01728 screenA268900Rows01664_01728 :=
  screenA268900Block01664_01696.append screenA268900Block01696_01728

def screenA268900Rows01728_01792 : List CellEndpoint := screenA268900Rows01728_01760++screenA268900Rows01760_01792
theorem screenA268900Block01728_01792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01728 screenA268900Boundary01792 screenA268900Rows01728_01792 :=
  screenA268900Block01728_01760.append screenA268900Block01760_01792

def screenA268900Rows01664_01792 : List CellEndpoint := screenA268900Rows01664_01728++screenA268900Rows01728_01792
theorem screenA268900Block01664_01792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01664 screenA268900Boundary01792 screenA268900Rows01664_01792 :=
  screenA268900Block01664_01728.append screenA268900Block01728_01792

def screenA268900Rows01536_01792 : List CellEndpoint := screenA268900Rows01536_01664++screenA268900Rows01664_01792
theorem screenA268900Block01536_01792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01536 screenA268900Boundary01792 screenA268900Rows01536_01792 :=
  screenA268900Block01536_01664.append screenA268900Block01664_01792

end V8.RealModel.ScreenGrid
