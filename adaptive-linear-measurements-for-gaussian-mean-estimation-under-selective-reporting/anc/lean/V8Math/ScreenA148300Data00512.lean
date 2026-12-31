import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows00512_00544 : List CellEndpoint := [
  ⟨4765261,4982945⟩,
  ⟨4764475,4982190⟩,
  ⟨4763691,4981437⟩,
  ⟨4762909,4980684⟩,
  ⟨4762128,4979934⟩,
  ⟨4761348,4979184⟩,
  ⟨4760570,4978436⟩,
  ⟨4759793,4977689⟩,
  ⟨4759017,4976944⟩,
  ⟨4758243,4976200⟩,
  ⟨4757470,4975457⟩,
  ⟨4756698,4974716⟩,
  ⟨4755928,4973975⟩,
  ⟨4755159,4973237⟩,
  ⟨4754392,4972499⟩,
  ⟨4753626,4971763⟩,
  ⟨4752861,4971028⟩,
  ⟨4752098,4970294⟩,
  ⟨4751335,4969562⟩,
  ⟨4750575,4968831⟩,
  ⟨4749815,4968101⟩,
  ⟨4749057,4967372⟩,
  ⟨4748300,4966645⟩,
  ⟨4747544,4965919⟩,
  ⟨4746790,4965194⟩,
  ⟨4746037,4964471⟩,
  ⟨4745285,4963748⟩,
  ⟨4744535,4963027⟩,
  ⟨4743786,4962308⟩,
  ⟨4743038,4961589⟩,
  ⟨4742291,4960872⟩,
  ⟨4741546,4960156⟩
]

theorem screenA148300Block00512_00544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00512 screenA148300Boundary00544 screenA148300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 512 screenA148300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00544_00576 : List CellEndpoint := [
  ⟨4740802,4959441⟩,
  ⟨4740059,4958727⟩,
  ⟨4739318,4958015⟩,
  ⟨4738577,4957304⟩,
  ⟨4737838,4956594⟩,
  ⟨4737101,4955885⟩,
  ⟨4736364,4955177⟩,
  ⟨4735629,4954471⟩,
  ⟨4734894,4953765⟩,
  ⟨4734161,4953061⟩,
  ⟨4733430,4952358⟩,
  ⟨4732699,4951657⟩,
  ⟨4731970,4950956⟩,
  ⟨4731242,4950257⟩,
  ⟨4730515,4949559⟩,
  ⟨4729789,4948862⟩,
  ⟨4729065,4948166⟩,
  ⟨4728342,4947471⟩,
  ⟨4727619,4946777⟩,
  ⟨4726899,4946085⟩,
  ⟨4726179,4945394⟩,
  ⟨4725460,4944703⟩,
  ⟨4724743,4944014⟩,
  ⟨4724027,4943326⟩,
  ⟨4723311,4942640⟩,
  ⟨4722597,4941954⟩,
  ⟨4721885,4941269⟩,
  ⟨4721173,4940586⟩,
  ⟨4720463,4939904⟩,
  ⟨4719753,4939222⟩,
  ⟨4719045,4938542⟩,
  ⟨4718338,4937863⟩
]

theorem screenA148300Block00544_00576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00544 screenA148300Boundary00576 screenA148300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 544 screenA148300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00576_00608 : List CellEndpoint := [
  ⟨4717632,4937185⟩,
  ⟨4716927,4936508⟩,
  ⟨4716223,4935833⟩,
  ⟨4715521,4935158⟩,
  ⟨4714819,4934484⟩,
  ⟨4714119,4933812⟩,
  ⟨4713420,4933140⟩,
  ⟨4712721,4932470⟩,
  ⟨4712024,4931800⟩,
  ⟨4711328,4931132⟩,
  ⟨4710634,4930465⟩,
  ⟨4709940,4929799⟩,
  ⟨4709247,4929134⟩,
  ⟨4708555,4928470⟩,
  ⟨4707865,4927807⟩,
  ⟨4707175,4927145⟩,
  ⟨4706487,4926484⟩,
  ⟨4705800,4925824⟩,
  ⟨4705113,4925165⟩,
  ⟨4704428,4924507⟩,
  ⟨4703744,4923850⟩,
  ⟨4703061,4923194⟩,
  ⟨4702379,4922540⟩,
  ⟨4701698,4921886⟩,
  ⟨4701018,4921233⟩,
  ⟨4700339,4920581⟩,
  ⟨4699661,4919930⟩,
  ⟨4698984,4919281⟩,
  ⟨4698308,4918632⟩,
  ⟨4697634,4917984⟩,
  ⟨4696960,4917337⟩,
  ⟨4696287,4916692⟩
]

theorem screenA148300Block00576_00608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00576 screenA148300Boundary00608 screenA148300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 576 screenA148300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00608_00640 : List CellEndpoint := [
  ⟨4695615,4916047⟩,
  ⟨4694945,4915403⟩,
  ⟨4694275,4914760⟩,
  ⟨4693606,4914118⟩,
  ⟨4692938,4913477⟩,
  ⟨4692272,4912837⟩,
  ⟨4691606,4912198⟩,
  ⟨4690941,4911560⟩,
  ⟨4690278,4910923⟩,
  ⟨4689615,4910287⟩,
  ⟨4688953,4909652⟩,
  ⟨4688292,4909018⟩,
  ⟨4687633,4908385⟩,
  ⟨4686974,4907752⟩,
  ⟨4686316,4907121⟩,
  ⟨4685659,4906491⟩,
  ⟨4685003,4905861⟩,
  ⟨4684348,4905233⟩,
  ⟨4683694,4904605⟩,
  ⟨4683041,4903978⟩,
  ⟨4682389,4903353⟩,
  ⟨4681738,4902728⟩,
  ⟨4681088,4902104⟩,
  ⟨4680439,4901481⟩,
  ⟨4679790,4900859⟩,
  ⟨4679143,4900237⟩,
  ⟨4678497,4899617⟩,
  ⟨4677851,4898998⟩,
  ⟨4677207,4898379⟩,
  ⟨4676563,4897762⟩,
  ⟨4675920,4897145⟩,
  ⟨4675279,4896529⟩
]

theorem screenA148300Block00608_00640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00608 screenA148300Boundary00640 screenA148300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 608 screenA148300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00640_00672 : List CellEndpoint := [
  ⟨4674638,4895914⟩,
  ⟨4673998,4895300⟩,
  ⟨4673359,4894687⟩,
  ⟨4672721,4894075⟩,
  ⟨4672084,4893464⟩,
  ⟨4671447,4892853⟩,
  ⟨4670812,4892244⟩,
  ⟨4670178,4891635⟩,
  ⟨4669544,4891027⟩,
  ⟨4668911,4890420⟩,
  ⟨4668280,4889814⟩,
  ⟨4667649,4889209⟩,
  ⟨4667019,4888604⟩,
  ⟨4666390,4888001⟩,
  ⟨4665761,4887398⟩,
  ⟨4665134,4886796⟩,
  ⟨4664508,4886195⟩,
  ⟨4663882,4885595⟩,
  ⟨4663257,4884996⟩,
  ⟨4662633,4884397⟩,
  ⟨4662010,4883800⟩,
  ⟨4661388,4883203⟩,
  ⟨4660767,4882607⟩,
  ⟨4660147,4882012⟩,
  ⟨4659527,4881418⟩,
  ⟨4658908,4880824⟩,
  ⟨4658291,4880231⟩,
  ⟨4657674,4879640⟩,
  ⟨4657058,4879049⟩,
  ⟨4656442,4878458⟩,
  ⟨4655828,4877869⟩,
  ⟨4655214,4877281⟩
]

theorem screenA148300Block00640_00672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00640 screenA148300Boundary00672 screenA148300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 640 screenA148300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00672_00704 : List CellEndpoint := [
  ⟨4654601,4876693⟩,
  ⟨4653989,4876106⟩,
  ⟨4653378,4875520⟩,
  ⟨4652768,4874934⟩,
  ⟨4652159,4874350⟩,
  ⟨4651550,4873766⟩,
  ⟨4650942,4873183⟩,
  ⟨4650335,4872601⟩,
  ⟨4649729,4872020⟩,
  ⟨4649124,4871439⟩,
  ⟨4648519,4870860⟩,
  ⟨4647916,4870281⟩,
  ⟨4647313,4869702⟩,
  ⟨4646711,4869125⟩,
  ⟨4646109,4868548⟩,
  ⟨4645509,4867972⟩,
  ⟨4644909,4867397⟩,
  ⟨4644310,4866823⟩,
  ⟨4643712,4866250⟩,
  ⟨4643115,4865677⟩,
  ⟨4642518,4865105⟩,
  ⟨4641923,4864534⟩,
  ⟨4641328,4863963⟩,
  ⟨4640734,4863393⟩,
  ⟨4640140,4862824⟩,
  ⟨4639548,4862256⟩,
  ⟨4638956,4861689⟩,
  ⟨4638365,4861122⟩,
  ⟨4637775,4860556⟩,
  ⟨4637185,4859991⟩,
  ⟨4636597,4859426⟩,
  ⟨4636009,4858863⟩
]

theorem screenA148300Block00672_00704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00672 screenA148300Boundary00704 screenA148300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 672 screenA148300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00704_00736 : List CellEndpoint := [
  ⟨4635421,4858300⟩,
  ⟨4634835,4857738⟩,
  ⟨4634249,4857176⟩,
  ⟨4633665,4856615⟩,
  ⟨4633080,4856055⟩,
  ⟨4632497,4855496⟩,
  ⟨4631914,4854937⟩,
  ⟨4631333,4854379⟩,
  ⟨4630751,4853822⟩,
  ⟨4630171,4853266⟩,
  ⟨4629591,4852710⟩,
  ⟨4629013,4852155⟩,
  ⟨4628434,4851601⟩,
  ⟨4627857,4851048⟩,
  ⟨4627280,4850495⟩,
  ⟨4626704,4849943⟩,
  ⟨4626129,4849391⟩,
  ⟨4625555,4848841⟩,
  ⟨4624981,4848291⟩,
  ⟨4624408,4847741⟩,
  ⟨4623836,4847193⟩,
  ⟨4623264,4846645⟩,
  ⟨4622693,4846098⟩,
  ⟨4622123,4845551⟩,
  ⟨4621554,4845005⟩,
  ⟨4620985,4844460⟩,
  ⟨4620417,4843916⟩,
  ⟨4619850,4843372⟩,
  ⟨4619283,4842829⟩,
  ⟨4618718,4842287⟩,
  ⟨4618152,4841745⟩,
  ⟨4617588,4841204⟩
]

theorem screenA148300Block00704_00736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00704 screenA148300Boundary00736 screenA148300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 704 screenA148300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00736_00768 : List CellEndpoint := [
  ⟨4617024,4840664⟩,
  ⟨4616461,4840124⟩,
  ⟨4615899,4839585⟩,
  ⟨4615337,4839047⟩,
  ⟨4614776,4838509⟩,
  ⟨4614216,4837972⟩,
  ⟨4613657,4837436⟩,
  ⟨4613098,4836901⟩,
  ⟨4612540,4836366⟩,
  ⟨4611982,4835831⟩,
  ⟨4611425,4835298⟩,
  ⟨4610869,4834765⟩,
  ⟨4610314,4834232⟩,
  ⟨4609759,4833701⟩,
  ⟨4609205,4833170⟩,
  ⟨4608652,4832640⟩,
  ⟨4608099,4832110⟩,
  ⟨4607547,4831581⟩,
  ⟨4606995,4831052⟩,
  ⟨4606445,4830525⟩,
  ⟨4605895,4829998⟩,
  ⟨4605345,4829471⟩,
  ⟨4604797,4828945⟩,
  ⟨4604248,4828420⟩,
  ⟨4603701,4827896⟩,
  ⟨4603154,4827372⟩,
  ⟨4602608,4826849⟩,
  ⟨4602063,4826326⟩,
  ⟨4601518,4825804⟩,
  ⟨4600974,4825283⟩,
  ⟨4600431,4824762⟩,
  ⟨4599888,4824242⟩
]

theorem screenA148300Block00736_00768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00736 screenA148300Boundary00768 screenA148300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 736 screenA148300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00768_00800 : List CellEndpoint := [
  ⟨4599346,4823722⟩,
  ⟨4598804,4823204⟩,
  ⟨4598263,4822685⟩,
  ⟨4597723,4822168⟩,
  ⟨4597183,4821651⟩,
  ⟨4596644,4821134⟩,
  ⟨4596106,4820619⟩,
  ⟨4595568,4820104⟩,
  ⟨4595031,4819589⟩,
  ⟨4594495,4819075⟩,
  ⟨4593959,4818562⟩,
  ⟨4593424,4818049⟩,
  ⟨4592889,4817537⟩,
  ⟨4592356,4817026⟩,
  ⟨4591822,4816515⟩,
  ⟨4591290,4816004⟩,
  ⟨4590758,4815495⟩,
  ⟨4590226,4814986⟩,
  ⟨4589695,4814477⟩,
  ⟨4589165,4813969⟩,
  ⟨4588636,4813462⟩,
  ⟨4588107,4812955⟩,
  ⟨4587578,4812449⟩,
  ⟨4587051,4811944⟩,
  ⟨4586524,4811439⟩,
  ⟨4585997,4810935⟩,
  ⟨4585471,4810431⟩,
  ⟨4584946,4809928⟩,
  ⟨4584421,4809425⟩,
  ⟨4583897,4808923⟩,
  ⟨4583374,4808422⟩,
  ⟨4582851,4807921⟩
]

theorem screenA148300Block00768_00800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00768 screenA148300Boundary00800 screenA148300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 768 screenA148300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00800_00832 : List CellEndpoint := [
  ⟨4582329,4807421⟩,
  ⟨4581807,4806921⟩,
  ⟨4581286,4806422⟩,
  ⟨4580765,4805923⟩,
  ⟨4580245,4805425⟩,
  ⟨4579726,4804928⟩,
  ⟨4579207,4804431⟩,
  ⟨4578689,4803935⟩,
  ⟨4578172,4803439⟩,
  ⟨4577655,4802944⟩,
  ⟨4577138,4802450⟩,
  ⟨4576623,4801956⟩,
  ⟨4576107,4801462⟩,
  ⟨4575593,4800969⟩,
  ⟨4575079,4800477⟩,
  ⟨4574565,4799985⟩,
  ⟨4574052,4799494⟩,
  ⟨4573540,4799004⟩,
  ⟨4573028,4798513⟩,
  ⟨4572517,4798024⟩,
  ⟨4572007,4797535⟩,
  ⟨4571496,4797047⟩,
  ⟨4570987,4796559⟩,
  ⟨4570478,4796071⟩,
  ⟨4569970,4795585⟩,
  ⟨4569462,4795098⟩,
  ⟨4568955,4794613⟩,
  ⟨4568448,4794128⟩,
  ⟨4567942,4793643⟩,
  ⟨4567437,4793159⟩,
  ⟨4566932,4792675⟩,
  ⟨4566427,4792192⟩
]

theorem screenA148300Block00800_00832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00800 screenA148300Boundary00832 screenA148300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 800 screenA148300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00832_00864 : List CellEndpoint := [
  ⟨4565923,4791710⟩,
  ⟨4565420,4791228⟩,
  ⟨4564917,4790747⟩,
  ⟨4564415,4790266⟩,
  ⟨4563913,4789785⟩,
  ⟨4563412,4789306⟩,
  ⟨4562912,4788826⟩,
  ⟨4562412,4788348⟩,
  ⟨4561912,4787869⟩,
  ⟨4561413,4787392⟩,
  ⟨4560915,4786914⟩,
  ⟨4560417,4786438⟩,
  ⟨4559920,4785962⟩,
  ⟨4559423,4785486⟩,
  ⟨4558927,4785011⟩,
  ⟨4558431,4784536⟩,
  ⟨4557936,4784062⟩,
  ⟨4557441,4783589⟩,
  ⟨4556947,4783116⟩,
  ⟨4556454,4782643⟩,
  ⟨4555961,4782171⟩,
  ⟨4555468,4781700⟩,
  ⟨4554976,4781229⟩,
  ⟨4554485,4780758⟩,
  ⟨4553994,4780288⟩,
  ⟨4553503,4779819⟩,
  ⟨4553013,4779350⟩,
  ⟨4552524,4778882⟩,
  ⟨4552035,4778414⟩,
  ⟨4551547,4777946⟩,
  ⟨4551059,4777479⟩,
  ⟨4550572,4777013⟩
]

theorem screenA148300Block00832_00864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00832 screenA148300Boundary00864 screenA148300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 832 screenA148300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00864_00896 : List CellEndpoint := [
  ⟨4550085,4776547⟩,
  ⟨4549599,4776081⟩,
  ⟨4549113,4775616⟩,
  ⟨4548628,4775152⟩,
  ⟨4548143,4774688⟩,
  ⟨4547659,4774225⟩,
  ⟨4547175,4773762⟩,
  ⟨4546692,4773299⟩,
  ⟨4546209,4772837⟩,
  ⟨4545727,4772376⟩,
  ⟨4545245,4771915⟩,
  ⟨4544764,4771454⟩,
  ⟨4544284,4770994⟩,
  ⟨4543803,4770534⟩,
  ⟨4543324,4770075⟩,
  ⟨4542845,4769617⟩,
  ⟨4542366,4769159⟩,
  ⟨4541888,4768701⟩,
  ⟨4541410,4768244⟩,
  ⟨4540933,4767787⟩,
  ⟨4540456,4767331⟩,
  ⟨4539980,4766875⟩,
  ⟨4539504,4766420⟩,
  ⟨4539029,4765965⟩,
  ⟨4538554,4765511⟩,
  ⟨4538080,4765057⟩,
  ⟨4537606,4764603⟩,
  ⟨4537133,4764151⟩,
  ⟨4536660,4763698⟩,
  ⟨4536188,4763246⟩,
  ⟨4535716,4762795⟩,
  ⟨4535245,4762344⟩
]

theorem screenA148300Block00864_00896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00864 screenA148300Boundary00896 screenA148300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 864 screenA148300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00896_00928 : List CellEndpoint := [
  ⟨4534774,4761893⟩,
  ⟨4534304,4761443⟩,
  ⟨4533834,4760993⟩,
  ⟨4533364,4760544⟩,
  ⟨4532895,4760095⟩,
  ⟨4532427,4759647⟩,
  ⟨4531959,4759199⟩,
  ⟨4531491,4758752⟩,
  ⟨4531024,4758305⟩,
  ⟨4530558,4757859⟩,
  ⟨4530092,4757413⟩,
  ⟨4529626,4756967⟩,
  ⟨4529161,4756522⟩,
  ⟨4528696,4756077⟩,
  ⟨4528232,4755633⟩,
  ⟨4527768,4755189⟩,
  ⟨4527305,4754746⟩,
  ⟨4526842,4754303⟩,
  ⟨4526380,4753861⟩,
  ⟨4525918,4753419⟩,
  ⟨4525456,4752977⟩,
  ⟨4524995,4752536⟩,
  ⟨4524535,4752096⟩,
  ⟨4524075,4751656⟩,
  ⟨4523615,4751216⟩,
  ⟨4523156,4750777⟩,
  ⟨4522697,4750338⟩,
  ⟨4522239,4749899⟩,
  ⟨4521781,4749461⟩,
  ⟨4521324,4749024⟩,
  ⟨4520867,4748587⟩,
  ⟨4520410,4748150⟩
]

theorem screenA148300Block00896_00928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00896 screenA148300Boundary00928 screenA148300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 896 screenA148300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00928_00960 : List CellEndpoint := [
  ⟨4519954,4747714⟩,
  ⟨4519499,4747278⟩,
  ⟨4519044,4746843⟩,
  ⟨4518589,4746408⟩,
  ⟨4518135,4745973⟩,
  ⟨4517681,4745539⟩,
  ⟨4517228,4745105⟩,
  ⟨4516775,4744672⟩,
  ⟨4516322,4744239⟩,
  ⟨4515870,4743807⟩,
  ⟨4515419,4743375⟩,
  ⟨4514968,4742944⟩,
  ⟨4514517,4742512⟩,
  ⟨4514067,4742082⟩,
  ⟨4513617,4741651⟩,
  ⟨4513168,4741222⟩,
  ⟨4512719,4740792⟩,
  ⟨4512270,4740363⟩,
  ⟨4511822,4739935⟩,
  ⟨4511375,4739506⟩,
  ⟨4510927,4739079⟩,
  ⟨4510481,4738651⟩,
  ⟨4510034,4738224⟩,
  ⟨4509588,4737798⟩,
  ⟨4509143,4737372⟩,
  ⟨4508698,4736946⟩,
  ⟨4508253,4736521⟩,
  ⟨4507809,4736096⟩,
  ⟨4507365,4735672⟩,
  ⟨4506922,4735248⟩,
  ⟨4506479,4734824⟩,
  ⟨4506036,4734401⟩
]

theorem screenA148300Block00928_00960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00928 screenA148300Boundary00960 screenA148300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 928 screenA148300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00960_00992 : List CellEndpoint := [
  ⟨4505594,4733978⟩,
  ⟨4505153,4733555⟩,
  ⟨4504711,4733133⟩,
  ⟨4504270,4732712⟩,
  ⟨4503830,4732291⟩,
  ⟨4503390,4731870⟩,
  ⟨4502950,4731449⟩,
  ⟨4502511,4731029⟩,
  ⟨4502072,4730610⟩,
  ⟨4501634,4730191⟩,
  ⟨4501196,4729772⟩,
  ⟨4500759,4729353⟩,
  ⟨4500322,4728935⟩,
  ⟨4499885,4728518⟩,
  ⟨4499449,4728101⟩,
  ⟨4499013,4727684⟩,
  ⟨4498577,4727267⟩,
  ⟨4498142,4726851⟩,
  ⟨4497707,4726436⟩,
  ⟨4497273,4726020⟩,
  ⟨4496839,4725605⟩,
  ⟨4496406,4725191⟩,
  ⟨4495973,4724777⟩,
  ⟨4495540,4724363⟩,
  ⟨4495108,4723950⟩,
  ⟨4494676,4723537⟩,
  ⟨4494245,4723124⟩,
  ⟨4493814,4722712⟩,
  ⟨4493383,4722300⟩,
  ⟨4492953,4721889⟩,
  ⟨4492523,4721478⟩,
  ⟨4492093,4721067⟩
]

theorem screenA148300Block00960_00992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00960 screenA148300Boundary00992 screenA148300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 960 screenA148300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00992_01024 : List CellEndpoint := [
  ⟨4491664,4720657⟩,
  ⟨4491236,4720247⟩,
  ⟨4490807,4719838⟩,
  ⟨4490379,4719429⟩,
  ⟨4489952,4719020⟩,
  ⟨4489525,4718612⟩,
  ⟨4489098,4718204⟩,
  ⟨4488672,4717796⟩,
  ⟨4488246,4717389⟩,
  ⟨4487820,4716982⟩,
  ⟨4487395,4716576⟩,
  ⟨4486970,4716169⟩,
  ⟨4486546,4715764⟩,
  ⟨4486122,4715358⟩,
  ⟨4485698,4714953⟩,
  ⟨4485275,4714549⟩,
  ⟨4484852,4714145⟩,
  ⟨4484430,4713741⟩,
  ⟨4484008,4713337⟩,
  ⟨4483586,4712934⟩,
  ⟨4483165,4712531⟩,
  ⟨4482744,4712129⟩,
  ⟨4482323,4711727⟩,
  ⟨4481903,4711325⟩,
  ⟨4481483,4710924⟩,
  ⟨4481064,4710523⟩,
  ⟨4480645,4710122⟩,
  ⟨4480226,4709722⟩,
  ⟨4479808,4709322⟩,
  ⟨4479390,4708923⟩,
  ⟨4478972,4708524⟩,
  ⟨4478555,4708125⟩
]

theorem screenA148300Block00992_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00992 screenA148300Boundary01024 screenA148300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 992 screenA148300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00512_00576 : List CellEndpoint := screenA148300Rows00512_00544++screenA148300Rows00544_00576
theorem screenA148300Block00512_00576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00512 screenA148300Boundary00576 screenA148300Rows00512_00576 :=
  screenA148300Block00512_00544.append screenA148300Block00544_00576

def screenA148300Rows00576_00640 : List CellEndpoint := screenA148300Rows00576_00608++screenA148300Rows00608_00640
theorem screenA148300Block00576_00640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00576 screenA148300Boundary00640 screenA148300Rows00576_00640 :=
  screenA148300Block00576_00608.append screenA148300Block00608_00640

def screenA148300Rows00512_00640 : List CellEndpoint := screenA148300Rows00512_00576++screenA148300Rows00576_00640
theorem screenA148300Block00512_00640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00512 screenA148300Boundary00640 screenA148300Rows00512_00640 :=
  screenA148300Block00512_00576.append screenA148300Block00576_00640

def screenA148300Rows00640_00704 : List CellEndpoint := screenA148300Rows00640_00672++screenA148300Rows00672_00704
theorem screenA148300Block00640_00704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00640 screenA148300Boundary00704 screenA148300Rows00640_00704 :=
  screenA148300Block00640_00672.append screenA148300Block00672_00704

def screenA148300Rows00704_00768 : List CellEndpoint := screenA148300Rows00704_00736++screenA148300Rows00736_00768
theorem screenA148300Block00704_00768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00704 screenA148300Boundary00768 screenA148300Rows00704_00768 :=
  screenA148300Block00704_00736.append screenA148300Block00736_00768

def screenA148300Rows00640_00768 : List CellEndpoint := screenA148300Rows00640_00704++screenA148300Rows00704_00768
theorem screenA148300Block00640_00768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00640 screenA148300Boundary00768 screenA148300Rows00640_00768 :=
  screenA148300Block00640_00704.append screenA148300Block00704_00768

def screenA148300Rows00512_00768 : List CellEndpoint := screenA148300Rows00512_00640++screenA148300Rows00640_00768
theorem screenA148300Block00512_00768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00512 screenA148300Boundary00768 screenA148300Rows00512_00768 :=
  screenA148300Block00512_00640.append screenA148300Block00640_00768

def screenA148300Rows00768_00832 : List CellEndpoint := screenA148300Rows00768_00800++screenA148300Rows00800_00832
theorem screenA148300Block00768_00832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00768 screenA148300Boundary00832 screenA148300Rows00768_00832 :=
  screenA148300Block00768_00800.append screenA148300Block00800_00832

def screenA148300Rows00832_00896 : List CellEndpoint := screenA148300Rows00832_00864++screenA148300Rows00864_00896
theorem screenA148300Block00832_00896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00832 screenA148300Boundary00896 screenA148300Rows00832_00896 :=
  screenA148300Block00832_00864.append screenA148300Block00864_00896

def screenA148300Rows00768_00896 : List CellEndpoint := screenA148300Rows00768_00832++screenA148300Rows00832_00896
theorem screenA148300Block00768_00896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00768 screenA148300Boundary00896 screenA148300Rows00768_00896 :=
  screenA148300Block00768_00832.append screenA148300Block00832_00896

def screenA148300Rows00896_00960 : List CellEndpoint := screenA148300Rows00896_00928++screenA148300Rows00928_00960
theorem screenA148300Block00896_00960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00896 screenA148300Boundary00960 screenA148300Rows00896_00960 :=
  screenA148300Block00896_00928.append screenA148300Block00928_00960

def screenA148300Rows00960_01024 : List CellEndpoint := screenA148300Rows00960_00992++screenA148300Rows00992_01024
theorem screenA148300Block00960_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00960 screenA148300Boundary01024 screenA148300Rows00960_01024 :=
  screenA148300Block00960_00992.append screenA148300Block00992_01024

def screenA148300Rows00896_01024 : List CellEndpoint := screenA148300Rows00896_00960++screenA148300Rows00960_01024
theorem screenA148300Block00896_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00896 screenA148300Boundary01024 screenA148300Rows00896_01024 :=
  screenA148300Block00896_00960.append screenA148300Block00960_01024

def screenA148300Rows00768_01024 : List CellEndpoint := screenA148300Rows00768_00896++screenA148300Rows00896_01024
theorem screenA148300Block00768_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00768 screenA148300Boundary01024 screenA148300Rows00768_01024 :=
  screenA148300Block00768_00896.append screenA148300Block00896_01024

def screenA148300Rows00512_01024 : List CellEndpoint := screenA148300Rows00512_00768++screenA148300Rows00768_01024
theorem screenA148300Block00512_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00512 screenA148300Boundary01024 screenA148300Rows00512_01024 :=
  screenA148300Block00512_00768.append screenA148300Block00768_01024

end V8.RealModel.ScreenGrid
