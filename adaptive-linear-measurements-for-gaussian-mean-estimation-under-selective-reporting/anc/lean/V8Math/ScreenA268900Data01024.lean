import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows01024_01056 : List CellEndpoint := [
  ⟨4608713,4832557⟩,
  ⟨4608308,4832169⟩,
  ⟨4607902,4831781⟩,
  ⟨4607498,4831393⟩,
  ⟨4607093,4831005⟩,
  ⟨4606689,4830618⟩,
  ⟨4606285,4830231⟩,
  ⟨4605882,4829845⟩,
  ⟨4605479,4829459⟩,
  ⟨4605076,4829073⟩,
  ⟨4604674,4828688⟩,
  ⟨4604272,4828303⟩,
  ⟨4603870,4827918⟩,
  ⟨4603469,4827534⟩,
  ⟨4603068,4827150⟩,
  ⟨4602667,4826766⟩,
  ⟨4602267,4826383⟩,
  ⟨4601867,4826000⟩,
  ⟨4601468,4825617⟩,
  ⟨4601069,4825235⟩,
  ⟨4600670,4824853⟩,
  ⟨4600271,4824471⟩,
  ⟨4599873,4824090⟩,
  ⟨4599476,4823709⟩,
  ⟨4599078,4823328⟩,
  ⟨4598681,4822948⟩,
  ⟨4598284,4822568⟩,
  ⟨4597888,4822188⟩,
  ⟨4597492,4821809⟩,
  ⟨4597096,4821430⟩,
  ⟨4596701,4821051⟩,
  ⟨4596306,4820673⟩
]

theorem screenA268900Block01024_01056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01024 screenA268900Boundary01056 screenA268900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1024 screenA268900Rows01024_01056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01056_01088 : List CellEndpoint := [
  ⟨4595911,4820295⟩,
  ⟨4595517,4819917⟩,
  ⟨4595123,4819540⟩,
  ⟨4594729,4819163⟩,
  ⟨4594336,4818786⟩,
  ⟨4593943,4818410⟩,
  ⟨4593551,4818034⟩,
  ⟨4593158,4817658⟩,
  ⟨4592766,4817283⟩,
  ⟨4592375,4816908⟩,
  ⟨4591983,4816533⟩,
  ⟨4591593,4816159⟩,
  ⟨4591202,4815785⟩,
  ⟨4590812,4815411⟩,
  ⟨4590422,4815037⟩,
  ⟨4590032,4814664⟩,
  ⟨4589643,4814292⟩,
  ⟨4589254,4813919⟩,
  ⟨4588865,4813547⟩,
  ⟨4588477,4813175⟩,
  ⟨4588089,4812804⟩,
  ⟨4587702,4812433⟩,
  ⟨4587314,4812062⟩,
  ⟨4586927,4811691⟩,
  ⟨4586541,4811321⟩,
  ⟨4586155,4810951⟩,
  ⟨4585769,4810581⟩,
  ⟨4585383,4810212⟩,
  ⟨4584998,4809843⟩,
  ⟨4584613,4809475⟩,
  ⟨4584228,4809106⟩,
  ⟨4583844,4808738⟩
]

theorem screenA268900Block01056_01088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01056 screenA268900Boundary01088 screenA268900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1056 screenA268900Rows01056_01088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01088_01120 : List CellEndpoint := [
  ⟨4583460,4808371⟩,
  ⟨4583076,4808003⟩,
  ⟨4582693,4807636⟩,
  ⟨4582310,4807269⟩,
  ⟨4581927,4806903⟩,
  ⟨4581545,4806537⟩,
  ⟨4581162,4806171⟩,
  ⟨4580781,4805805⟩,
  ⟨4580399,4805440⟩,
  ⟨4580018,4805075⟩,
  ⟨4579637,4804711⟩,
  ⟨4579257,4804346⟩,
  ⟨4578877,4803982⟩,
  ⟨4578497,4803619⟩,
  ⟨4578117,4803255⟩,
  ⟨4577738,4802892⟩,
  ⟨4577359,4802529⟩,
  ⟨4576981,4802167⟩,
  ⟨4576602,4801805⟩,
  ⟨4576224,4801443⟩,
  ⟨4575847,4801081⟩,
  ⟨4575469,4800720⟩,
  ⟨4575092,4800359⟩,
  ⟨4574716,4799998⟩,
  ⟨4574339,4799638⟩,
  ⟨4573963,4799278⟩,
  ⟨4573587,4798918⟩,
  ⟨4573212,4798559⟩,
  ⟨4572837,4798199⟩,
  ⟨4572462,4797841⟩,
  ⟨4572087,4797482⟩,
  ⟨4571713,4797124⟩
]

theorem screenA268900Block01088_01120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01088 screenA268900Boundary01120 screenA268900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1088 screenA268900Rows01088_01120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01120_01152 : List CellEndpoint := [
  ⟨4571339,4796766⟩,
  ⟨4570965,4796408⟩,
  ⟨4570592,4796051⟩,
  ⟨4570219,4795693⟩,
  ⟨4569846,4795337⟩,
  ⟨4569474,4794980⟩,
  ⟨4569102,4794624⟩,
  ⟨4568730,4794268⟩,
  ⟨4568358,4793912⟩,
  ⟨4567987,4793557⟩,
  ⟨4567616,4793202⟩,
  ⟨4567245,4792847⟩,
  ⟨4566875,4792493⟩,
  ⟨4566505,4792138⟩,
  ⟨4566135,4791784⟩,
  ⟨4565766,4791431⟩,
  ⟨4565397,4791077⟩,
  ⟨4565028,4790724⟩,
  ⟨4564659,4790372⟩,
  ⟨4564291,4790019⟩,
  ⟨4563923,4789667⟩,
  ⟨4563556,4789315⟩,
  ⟨4563188,4788963⟩,
  ⟨4562821,4788612⟩,
  ⟨4562454,4788261⟩,
  ⟨4562088,4787910⟩,
  ⟨4561722,4787560⟩,
  ⟨4561356,4787210⟩,
  ⟨4560990,4786860⟩,
  ⟨4560625,4786510⟩,
  ⟨4560260,4786161⟩,
  ⟨4559895,4785811⟩
]

theorem screenA268900Block01120_01152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01120 screenA268900Boundary01152 screenA268900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1120 screenA268900Rows01120_01152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01152_01184 : List CellEndpoint := [
  ⟨4559531,4785463⟩,
  ⟨4559167,4785114⟩,
  ⟨4558803,4784766⟩,
  ⟨4558439,4784418⟩,
  ⟨4558076,4784070⟩,
  ⟨4557713,4783723⟩,
  ⟨4557350,4783376⟩,
  ⟨4556988,4783029⟩,
  ⟨4556626,4782682⟩,
  ⟨4556264,4782336⟩,
  ⟨4555902,4781990⟩,
  ⟨4555541,4781644⟩,
  ⟨4555180,4781299⟩,
  ⟨4554819,4780953⟩,
  ⟨4554459,4780608⟩,
  ⟨4554099,4780264⟩,
  ⟨4553739,4779919⟩,
  ⟨4553379,4779575⟩,
  ⟨4553020,4779231⟩,
  ⟨4552661,4778888⟩,
  ⟨4552302,4778544⟩,
  ⟨4551944,4778201⟩,
  ⟨4551585,4777859⟩,
  ⟨4551228,4777516⟩,
  ⟨4550870,4777174⟩,
  ⟨4550513,4776832⟩,
  ⟨4550155,4776490⟩,
  ⟨4549799,4776149⟩,
  ⟨4549442,4775808⟩,
  ⟨4549086,4775467⟩,
  ⟨4548730,4775126⟩,
  ⟨4548374,4774786⟩
]

theorem screenA268900Block01152_01184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01152 screenA268900Boundary01184 screenA268900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1152 screenA268900Rows01152_01184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01184_01216 : List CellEndpoint := [
  ⟨4548019,4774446⟩,
  ⟨4547664,4774106⟩,
  ⟨4547309,4773766⟩,
  ⟨4546954,4773427⟩,
  ⟨4546600,4773088⟩,
  ⟨4546246,4772749⟩,
  ⟨4545892,4772411⟩,
  ⟨4545539,4772072⟩,
  ⟨4545185,4771734⟩,
  ⟨4544832,4771397⟩,
  ⟨4544480,4771059⟩,
  ⟨4544127,4770722⟩,
  ⟨4543775,4770385⟩,
  ⟨4543423,4770048⟩,
  ⟨4543072,4769712⟩,
  ⟨4542720,4769376⟩,
  ⟨4542369,4769040⟩,
  ⟨4542018,4768704⟩,
  ⟨4541668,4768369⟩,
  ⟨4541317,4768033⟩,
  ⟨4540967,4767699⟩,
  ⟨4540618,4767364⟩,
  ⟨4540268,4767030⟩,
  ⟨4539919,4766695⟩,
  ⟨4539570,4766362⟩,
  ⟨4539221,4766028⟩,
  ⟨4538873,4765695⟩,
  ⟨4538525,4765361⟩,
  ⟨4538177,4765029⟩,
  ⟨4537829,4764696⟩,
  ⟨4537482,4764364⟩,
  ⟨4537135,4764032⟩
]

theorem screenA268900Block01184_01216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01184 screenA268900Boundary01216 screenA268900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1184 screenA268900Rows01184_01216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01216_01248 : List CellEndpoint := [
  ⟨4536788,4763700⟩,
  ⟨4536441,4763368⟩,
  ⟨4536095,4763037⟩,
  ⟨4535749,4762706⟩,
  ⟨4535403,4762375⟩,
  ⟨4535057,4762044⟩,
  ⟨4534712,4761714⟩,
  ⟨4534367,4761384⟩,
  ⟨4534022,4761054⟩,
  ⟨4533678,4760724⟩,
  ⟨4533334,4760395⟩,
  ⟨4532990,4760066⟩,
  ⟨4532646,4759737⟩,
  ⟨4532302,4759408⟩,
  ⟨4531959,4759080⟩,
  ⟨4531616,4758752⟩,
  ⟨4531273,4758424⟩,
  ⟨4530931,4758097⟩,
  ⟨4530589,4757769⟩,
  ⟨4530247,4757442⟩,
  ⟨4529905,4757115⟩,
  ⟨4529563,4756788⟩,
  ⟨4529222,4756462⟩,
  ⟨4528881,4756136⟩,
  ⟨4528540,4755810⟩,
  ⟨4528200,4755484⟩,
  ⟨4527860,4755159⟩,
  ⟨4527520,4754834⟩,
  ⟨4527180,4754509⟩,
  ⟨4526841,4754184⟩,
  ⟨4526501,4753860⟩,
  ⟨4526162,4753535⟩
]

theorem screenA268900Block01216_01248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01216 screenA268900Boundary01248 screenA268900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1216 screenA268900Rows01216_01248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01248_01280 : List CellEndpoint := [
  ⟨4525824,4753211⟩,
  ⟨4525485,4752888⟩,
  ⟨4525147,4752564⟩,
  ⟨4524809,4752241⟩,
  ⟨4524471,4751918⟩,
  ⟨4524134,4751595⟩,
  ⟨4523797,4751272⟩,
  ⟨4523460,4750950⟩,
  ⟨4523123,4750628⟩,
  ⟨4522786,4750306⟩,
  ⟨4522450,4749984⟩,
  ⟨4522114,4749663⟩,
  ⟨4521778,4749342⟩,
  ⟨4521443,4749021⟩,
  ⟨4521107,4748700⟩,
  ⟨4520772,4748380⟩,
  ⟨4520438,4748060⟩,
  ⟨4520103,4747740⟩,
  ⟨4519769,4747420⟩,
  ⟨4519435,4747100⟩,
  ⟨4519101,4746781⟩,
  ⟨4518767,4746462⟩,
  ⟨4518434,4746143⟩,
  ⟨4518101,4745825⟩,
  ⟨4517768,4745506⟩,
  ⟨4517435,4745188⟩,
  ⟨4517103,4744870⟩,
  ⟨4516771,4744553⟩,
  ⟨4516439,4744235⟩,
  ⟨4516107,4743918⟩,
  ⟨4515776,4743601⟩,
  ⟨4515444,4743284⟩
]

theorem screenA268900Block01248_01280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01248 screenA268900Boundary01280 screenA268900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1248 screenA268900Rows01248_01280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01024_01088 : List CellEndpoint := screenA268900Rows01024_01056++screenA268900Rows01056_01088
theorem screenA268900Block01024_01088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01024 screenA268900Boundary01088 screenA268900Rows01024_01088 :=
  screenA268900Block01024_01056.append screenA268900Block01056_01088

def screenA268900Rows01088_01152 : List CellEndpoint := screenA268900Rows01088_01120++screenA268900Rows01120_01152
theorem screenA268900Block01088_01152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01088 screenA268900Boundary01152 screenA268900Rows01088_01152 :=
  screenA268900Block01088_01120.append screenA268900Block01120_01152

def screenA268900Rows01024_01152 : List CellEndpoint := screenA268900Rows01024_01088++screenA268900Rows01088_01152
theorem screenA268900Block01024_01152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01024 screenA268900Boundary01152 screenA268900Rows01024_01152 :=
  screenA268900Block01024_01088.append screenA268900Block01088_01152

def screenA268900Rows01152_01216 : List CellEndpoint := screenA268900Rows01152_01184++screenA268900Rows01184_01216
theorem screenA268900Block01152_01216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01152 screenA268900Boundary01216 screenA268900Rows01152_01216 :=
  screenA268900Block01152_01184.append screenA268900Block01184_01216

def screenA268900Rows01216_01280 : List CellEndpoint := screenA268900Rows01216_01248++screenA268900Rows01248_01280
theorem screenA268900Block01216_01280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01216 screenA268900Boundary01280 screenA268900Rows01216_01280 :=
  screenA268900Block01216_01248.append screenA268900Block01248_01280

def screenA268900Rows01152_01280 : List CellEndpoint := screenA268900Rows01152_01216++screenA268900Rows01216_01280
theorem screenA268900Block01152_01280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01152 screenA268900Boundary01280 screenA268900Rows01152_01280 :=
  screenA268900Block01152_01216.append screenA268900Block01216_01280

def screenA268900Rows01024_01280 : List CellEndpoint := screenA268900Rows01024_01152++screenA268900Rows01152_01280
theorem screenA268900Block01024_01280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01024 screenA268900Boundary01280 screenA268900Rows01024_01280 :=
  screenA268900Block01024_01152.append screenA268900Block01152_01280

end V8.RealModel.ScreenGrid
