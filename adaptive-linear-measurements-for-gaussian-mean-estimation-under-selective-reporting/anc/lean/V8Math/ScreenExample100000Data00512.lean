import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows00512_00544 : List CellEndpoint := [
  ⟨4679189,4900428⟩,
  ⟨4678390,4899661⟩,
  ⟨4677593,4898896⟩,
  ⟨4676797,4898132⟩,
  ⟨4676003,4897369⟩,
  ⟨4675210,4896608⟩,
  ⟨4674418,4895848⟩,
  ⟨4673628,4895090⟩,
  ⟨4672839,4894333⟩,
  ⟨4672051,4893577⟩,
  ⟨4671265,4892822⟩,
  ⟨4670481,4892069⟩,
  ⟨4669697,4891317⟩,
  ⟨4668915,4890567⟩,
  ⟨4668135,4889818⟩,
  ⟨4667356,4889070⟩,
  ⟨4666578,4888323⟩,
  ⟨4665801,4887578⟩,
  ⟨4665026,4886834⟩,
  ⟨4664252,4886092⟩,
  ⟨4663480,4885350⟩,
  ⟨4662709,4884610⟩,
  ⟨4661939,4883872⟩,
  ⟨4661170,4883134⟩,
  ⟨4660403,4882398⟩,
  ⟨4659637,4881663⟩,
  ⟨4658873,4880929⟩,
  ⟨4658109,4880197⟩,
  ⟨4657347,4879466⟩,
  ⟨4656587,4878736⟩,
  ⟨4655827,4878007⟩,
  ⟨4655069,4877280⟩
]

theorem screenExample100000Block00512_00544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00512 screenExample100000Boundary00544 screenExample100000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 512 screenExample100000Rows00512_00544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00544_00576 : List CellEndpoint := [
  ⟨4654312,4876554⟩,
  ⟨4653557,4875829⟩,
  ⟨4652802,4875105⟩,
  ⟨4652049,4874383⟩,
  ⟨4651298,4873661⟩,
  ⟨4650547,4872941⟩,
  ⟨4649798,4872223⟩,
  ⟨4649050,4871505⟩,
  ⟨4648303,4870789⟩,
  ⟨4647557,4870073⟩,
  ⟨4646813,4869359⟩,
  ⟨4646070,4868646⟩,
  ⟨4645328,4867935⟩,
  ⟨4644588,4867224⟩,
  ⟨4643848,4866515⟩,
  ⟨4643110,4865807⟩,
  ⟨4642373,4865100⟩,
  ⟨4641637,4864394⟩,
  ⟨4640903,4863690⟩,
  ⟨4640169,4862986⟩,
  ⟨4639437,4862284⟩,
  ⟨4638706,4861583⟩,
  ⟨4637976,4860883⟩,
  ⟨4637248,4860184⟩,
  ⟨4636520,4859486⟩,
  ⟨4635794,4858790⟩,
  ⟨4635069,4858094⟩,
  ⟨4634345,4857400⟩,
  ⟨4633622,4856706⟩,
  ⟨4632900,4856014⟩,
  ⟨4632180,4855323⟩,
  ⟨4631460,4854634⟩
]

theorem screenExample100000Block00544_00576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00544 screenExample100000Boundary00576 screenExample100000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 544 screenExample100000Rows00544_00576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00576_00608 : List CellEndpoint := [
  ⟨4630742,4853945⟩,
  ⟨4630025,4853257⟩,
  ⟨4629309,4852571⟩,
  ⟨4628594,4851885⟩,
  ⟨4627881,4851201⟩,
  ⟨4627168,4850518⟩,
  ⟨4626457,4849835⟩,
  ⟨4625747,4849154⟩,
  ⟨4625037,4848474⟩,
  ⟨4624329,4847795⟩,
  ⟨4623622,4847117⟩,
  ⟨4622917,4846441⟩,
  ⟨4622212,4845765⟩,
  ⟨4621508,4845090⟩,
  ⟨4620806,4844416⟩,
  ⟨4620104,4843744⟩,
  ⟨4619404,4843072⟩,
  ⟨4618704,4842402⟩,
  ⟨4618006,4841732⟩,
  ⟨4617309,4841064⟩,
  ⟨4616613,4840397⟩,
  ⟨4615918,4839730⟩,
  ⟨4615224,4839065⟩,
  ⟨4614531,4838401⟩,
  ⟨4613839,4837738⟩,
  ⟨4613149,4837075⟩,
  ⟨4612459,4836414⟩,
  ⟨4611770,4835754⟩,
  ⟨4611083,4835095⟩,
  ⟨4610396,4834437⟩,
  ⟨4609710,4833779⟩,
  ⟨4609026,4833123⟩
]

theorem screenExample100000Block00576_00608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00576 screenExample100000Boundary00608 screenExample100000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 576 screenExample100000Rows00576_00608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00608_00640 : List CellEndpoint := [
  ⟨4608342,4832468⟩,
  ⟨4607660,4831814⟩,
  ⟨4606979,4831161⟩,
  ⟨4606298,4830509⟩,
  ⟨4605619,4829857⟩,
  ⟨4604940,4829207⟩,
  ⟨4604263,4828558⟩,
  ⟨4603587,4827910⟩,
  ⟨4602911,4827262⟩,
  ⟨4602237,4826616⟩,
  ⟨4601564,4825971⟩,
  ⟨4600891,4825326⟩,
  ⟨4600220,4824683⟩,
  ⟨4599550,4824040⟩,
  ⟨4598880,4823399⟩,
  ⟨4598212,4822758⟩,
  ⟨4597544,4822119⟩,
  ⟨4596878,4821480⟩,
  ⟨4596212,4820842⟩,
  ⟨4595548,4820205⟩,
  ⟨4594884,4819569⟩,
  ⟨4594222,4818935⟩,
  ⟨4593560,4818301⟩,
  ⟨4592900,4817667⟩,
  ⟨4592240,4817035⟩,
  ⟨4591581,4816404⟩,
  ⟨4590923,4815774⟩,
  ⟨4590267,4815144⟩,
  ⟨4589611,4814516⟩,
  ⟨4588956,4813888⟩,
  ⟨4588302,4813262⟩,
  ⟨4587649,4812636⟩
]

theorem screenExample100000Block00608_00640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00608 screenExample100000Boundary00640 screenExample100000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 608 screenExample100000Rows00608_00640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00640_00672 : List CellEndpoint := [
  ⟨4586997,4812011⟩,
  ⟨4586345,4811387⟩,
  ⟨4585695,4810764⟩,
  ⟨4585046,4810142⟩,
  ⟨4584397,4809521⟩,
  ⟨4583750,4808900⟩,
  ⟨4583103,4808281⟩,
  ⟨4582458,4807662⟩,
  ⟨4581813,4807045⟩,
  ⟨4581169,4806428⟩,
  ⟨4580526,4805812⟩,
  ⟨4579884,4805197⟩,
  ⟨4579243,4804582⟩,
  ⟨4578603,4803969⟩,
  ⟨4577963,4803357⟩,
  ⟨4577325,4802745⟩,
  ⟨4576688,4802134⟩,
  ⟨4576051,4801524⟩,
  ⟨4575415,4800915⟩,
  ⟨4574780,4800307⟩,
  ⟨4574146,4799700⟩,
  ⟨4573513,4799093⟩,
  ⟨4572881,4798488⟩,
  ⟨4572249,4797883⟩,
  ⟨4571619,4797279⟩,
  ⟨4570989,4796676⟩,
  ⟨4570360,4796073⟩,
  ⟨4569732,4795472⟩,
  ⟨4569105,4794871⟩,
  ⟨4568479,4794272⟩,
  ⟨4567854,4793673⟩,
  ⟨4567229,4793074⟩
]

theorem screenExample100000Block00640_00672 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00640 screenExample100000Boundary00672 screenExample100000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 640 screenExample100000Rows00640_00672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00672_00704 : List CellEndpoint := [
  ⟨4566606,4792477⟩,
  ⟨4565983,4791881⟩,
  ⟨4565361,4791285⟩,
  ⟨4564740,4790690⟩,
  ⟨4564120,4790096⟩,
  ⟨4563500,4789503⟩,
  ⟨4562882,4788910⟩,
  ⟨4562264,4788319⟩,
  ⟨4561647,4787728⟩,
  ⟨4561031,4787138⟩,
  ⟨4560415,4786549⟩,
  ⟨4559801,4785960⟩,
  ⟨4559187,4785373⟩,
  ⟨4558575,4784786⟩,
  ⟨4557963,4784200⟩,
  ⟨4557351,4783614⟩,
  ⟨4556741,4783030⟩,
  ⟨4556131,4782446⟩,
  ⟨4555523,4781863⟩,
  ⟨4554915,4781281⟩,
  ⟨4554308,4780700⟩,
  ⟨4553701,4780119⟩,
  ⟨4553096,4779539⟩,
  ⟨4552491,4778960⟩,
  ⟨4551887,4778382⟩,
  ⟨4551284,4777805⟩,
  ⟨4550681,4777228⟩,
  ⟨4550080,4776652⟩,
  ⟨4549479,4776077⟩,
  ⟨4548879,4775502⟩,
  ⟨4548280,4774928⟩,
  ⟨4547681,4774355⟩
]

theorem screenExample100000Block00672_00704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00672 screenExample100000Boundary00704 screenExample100000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 672 screenExample100000Rows00672_00704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00704_00736 : List CellEndpoint := [
  ⟨4547084,4773783⟩,
  ⟨4546487,4773212⟩,
  ⟨4545891,4772641⟩,
  ⟨4545295,4772071⟩,
  ⟨4544701,4771502⟩,
  ⟨4544107,4770933⟩,
  ⟨4543514,4770365⟩,
  ⟨4542922,4769798⟩,
  ⟨4542330,4769232⟩,
  ⟨4541739,4768667⟩,
  ⟨4541149,4768102⟩,
  ⟨4540560,4767538⟩,
  ⟨4539971,4766974⟩,
  ⟨4539384,4766412⟩,
  ⟨4538797,4765850⟩,
  ⟨4538210,4765289⟩,
  ⟨4537625,4764728⟩,
  ⟨4537040,4764168⟩,
  ⟨4536456,4763609⟩,
  ⟨4535873,4763051⟩,
  ⟨4535290,4762493⟩,
  ⟨4534708,4761936⟩,
  ⟨4534127,4761380⟩,
  ⟨4533547,4760825⟩,
  ⟨4532967,4760270⟩,
  ⟨4532388,4759716⟩,
  ⟨4531810,4759162⟩,
  ⟨4531233,4758610⟩,
  ⟨4530656,4758058⟩,
  ⟨4530080,4757506⟩,
  ⟨4529505,4756956⟩,
  ⟨4528930,4756406⟩
]

theorem screenExample100000Block00704_00736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00704 screenExample100000Boundary00736 screenExample100000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 704 screenExample100000Rows00704_00736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00736_00768 : List CellEndpoint := [
  ⟨4528356,4755857⟩,
  ⟨4527783,4755308⟩,
  ⟨4527210,4754760⟩,
  ⟨4526639,4754213⟩,
  ⟨4526068,4753666⟩,
  ⟨4525497,4753121⟩,
  ⟨4524928,4752576⟩,
  ⟨4524359,4752031⟩,
  ⟨4523790,4751487⟩,
  ⟨4523223,4750944⟩,
  ⟨4522656,4750402⟩,
  ⟨4522090,4749860⟩,
  ⟨4521524,4749319⟩,
  ⟨4520960,4748778⟩,
  ⟨4520395,4748239⟩,
  ⟨4519832,4747699⟩,
  ⟨4519269,4747161⟩,
  ⟨4518707,4746623⟩,
  ⟨4518146,4746086⟩,
  ⟨4517585,4745550⟩,
  ⟨4517025,4745014⟩,
  ⟨4516466,4744479⟩,
  ⟨4515907,4743944⟩,
  ⟨4515349,4743410⟩,
  ⟨4514792,4742877⟩,
  ⟨4514235,4742344⟩,
  ⟨4513679,4741812⟩,
  ⟨4513124,4741281⟩,
  ⟨4512569,4740750⟩,
  ⟨4512015,4740220⟩,
  ⟨4511462,4739691⟩,
  ⟨4510909,4739162⟩
]

theorem screenExample100000Block00736_00768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00736 screenExample100000Boundary00768 screenExample100000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 736 screenExample100000Rows00736_00768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00512_00576 : List CellEndpoint := screenExample100000Rows00512_00544++screenExample100000Rows00544_00576
theorem screenExample100000Block00512_00576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00512 screenExample100000Boundary00576 screenExample100000Rows00512_00576 :=
  screenExample100000Block00512_00544.append screenExample100000Block00544_00576

def screenExample100000Rows00576_00640 : List CellEndpoint := screenExample100000Rows00576_00608++screenExample100000Rows00608_00640
theorem screenExample100000Block00576_00640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00576 screenExample100000Boundary00640 screenExample100000Rows00576_00640 :=
  screenExample100000Block00576_00608.append screenExample100000Block00608_00640

def screenExample100000Rows00512_00640 : List CellEndpoint := screenExample100000Rows00512_00576++screenExample100000Rows00576_00640
theorem screenExample100000Block00512_00640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00512 screenExample100000Boundary00640 screenExample100000Rows00512_00640 :=
  screenExample100000Block00512_00576.append screenExample100000Block00576_00640

def screenExample100000Rows00640_00704 : List CellEndpoint := screenExample100000Rows00640_00672++screenExample100000Rows00672_00704
theorem screenExample100000Block00640_00704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00640 screenExample100000Boundary00704 screenExample100000Rows00640_00704 :=
  screenExample100000Block00640_00672.append screenExample100000Block00672_00704

def screenExample100000Rows00704_00768 : List CellEndpoint := screenExample100000Rows00704_00736++screenExample100000Rows00736_00768
theorem screenExample100000Block00704_00768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00704 screenExample100000Boundary00768 screenExample100000Rows00704_00768 :=
  screenExample100000Block00704_00736.append screenExample100000Block00736_00768

def screenExample100000Rows00640_00768 : List CellEndpoint := screenExample100000Rows00640_00704++screenExample100000Rows00704_00768
theorem screenExample100000Block00640_00768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00640 screenExample100000Boundary00768 screenExample100000Rows00640_00768 :=
  screenExample100000Block00640_00704.append screenExample100000Block00704_00768

def screenExample100000Rows00512_00768 : List CellEndpoint := screenExample100000Rows00512_00640++screenExample100000Rows00640_00768
theorem screenExample100000Block00512_00768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00512 screenExample100000Boundary00768 screenExample100000Rows00512_00768 :=
  screenExample100000Block00512_00640.append screenExample100000Block00640_00768

end V8.RealModel.ScreenGrid
