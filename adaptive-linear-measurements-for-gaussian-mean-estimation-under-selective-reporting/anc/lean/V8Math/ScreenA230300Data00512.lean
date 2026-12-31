import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows00512_00544 : List CellEndpoint := [
  ⟨4856075,5070125⟩,
  ⟨4855303,5069382⟩,
  ⟨4854533,5068640⟩,
  ⟨4853764,5067900⟩,
  ⟨4852996,5067162⟩,
  ⟨4852230,5066424⟩,
  ⟨4851465,5065688⟩,
  ⟨4850702,5064953⟩,
  ⟨4849940,5064220⟩,
  ⟨4849179,5063488⟩,
  ⟨4848420,5062757⟩,
  ⟨4847662,5062027⟩,
  ⟨4846905,5061299⟩,
  ⟨4846149,5060572⟩,
  ⟨4845395,5059847⟩,
  ⟨4844643,5059122⟩,
  ⟨4843891,5058399⟩,
  ⟨4843141,5057677⟩,
  ⟨4842392,5056957⟩,
  ⟨4841645,5056237⟩,
  ⟨4840898,5055519⟩,
  ⟨4840153,5054803⟩,
  ⟨4839410,5054087⟩,
  ⟨4838667,5053373⟩,
  ⟨4837926,5052660⟩,
  ⟨4837187,5051948⟩,
  ⟨4836448,5051237⟩,
  ⟨4835711,5050528⟩,
  ⟨4834975,5049820⟩,
  ⟨4834240,5049113⟩,
  ⟨4833506,5048407⟩,
  ⟨4832774,5047703⟩
]

theorem screenA230300Block00512_00544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00512 screenA230300Boundary00544 screenA230300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 512 screenA230300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00544_00576 : List CellEndpoint := [
  ⟨4832043,5046999⟩,
  ⟨4831313,5046297⟩,
  ⟨4830585,5045596⟩,
  ⟨4829857,5044897⟩,
  ⟨4829131,5044198⟩,
  ⟨4828406,5043501⟩,
  ⟨4827683,5042805⟩,
  ⟨4826960,5042110⟩,
  ⟨4826239,5041416⟩,
  ⟨4825519,5040723⟩,
  ⟨4824800,5040032⟩,
  ⟨4824082,5039342⟩,
  ⟨4823366,5038652⟩,
  ⟨4822651,5037964⟩,
  ⟨4821937,5037277⟩,
  ⟨4821224,5036592⟩,
  ⟨4820512,5035907⟩,
  ⟨4819801,5035224⟩,
  ⟨4819092,5034541⟩,
  ⟨4818384,5033860⟩,
  ⟨4817677,5033180⟩,
  ⟨4816971,5032501⟩,
  ⟨4816266,5031823⟩,
  ⟨4815562,5031147⟩,
  ⟨4814860,5030471⟩,
  ⟨4814159,5029796⟩,
  ⟨4813458,5029123⟩,
  ⟨4812759,5028451⟩,
  ⟨4812061,5027780⟩,
  ⟨4811364,5027109⟩,
  ⟨4810669,5026440⟩,
  ⟨4809974,5025772⟩
]

theorem screenA230300Block00544_00576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00544 screenA230300Boundary00576 screenA230300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 544 screenA230300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00576_00608 : List CellEndpoint := [
  ⟨4809281,5025105⟩,
  ⟨4808588,5024440⟩,
  ⟨4807897,5023775⟩,
  ⟨4807207,5023111⟩,
  ⟨4806518,5022449⟩,
  ⟨4805830,5021787⟩,
  ⟨4805143,5021127⟩,
  ⟨4804457,5020467⟩,
  ⟨4803772,5019809⟩,
  ⟨4803089,5019151⟩,
  ⟨4802406,5018495⟩,
  ⟨4801725,5017840⟩,
  ⟨4801044,5017186⟩,
  ⟨4800365,5016532⟩,
  ⟨4799687,5015880⟩,
  ⟨4799009,5015229⟩,
  ⟨4798333,5014579⟩,
  ⟨4797658,5013930⟩,
  ⟨4796984,5013282⟩,
  ⟨4796311,5012635⟩,
  ⟨4795639,5011989⟩,
  ⟨4794968,5011344⟩,
  ⟨4794298,5010699⟩,
  ⟨4793629,5010056⟩,
  ⟨4792961,5009414⟩,
  ⟨4792294,5008773⟩,
  ⟨4791628,5008133⟩,
  ⟨4790964,5007494⟩,
  ⟨4790300,5006856⟩,
  ⟨4789637,5006219⟩,
  ⟨4788975,5005583⟩,
  ⟨4788314,5004948⟩
]

theorem screenA230300Block00576_00608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00576 screenA230300Boundary00608 screenA230300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 576 screenA230300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00608_00640 : List CellEndpoint := [
  ⟨4787655,5004313⟩,
  ⟨4786996,5003680⟩,
  ⟨4786338,5003048⟩,
  ⟨4785681,5002416⟩,
  ⟨4785026,5001786⟩,
  ⟨4784371,5001157⟩,
  ⟨4783717,5000528⟩,
  ⟨4783064,4999901⟩,
  ⟨4782412,4999274⟩,
  ⟨4781761,4998649⟩,
  ⟨4781111,4998024⟩,
  ⟨4780462,4997400⟩,
  ⟨4779814,4996777⟩,
  ⟨4779167,4996155⟩,
  ⟨4778521,4995535⟩,
  ⟨4777876,4994915⟩,
  ⟨4777232,4994295⟩,
  ⟨4776589,4993677⟩,
  ⟨4775947,4993060⟩,
  ⟨4775305,4992444⟩,
  ⟨4774665,4991828⟩,
  ⟨4774025,4991214⟩,
  ⟨4773387,4990600⟩,
  ⟨4772749,4989987⟩,
  ⟨4772113,4989376⟩,
  ⟨4771477,4988765⟩,
  ⟨4770842,4988155⟩,
  ⟨4770208,4987546⟩,
  ⟨4769575,4986937⟩,
  ⟨4768943,4986330⟩,
  ⟨4768312,4985723⟩,
  ⟨4767682,4985118⟩
]

theorem screenA230300Block00608_00640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00608 screenA230300Boundary00640 screenA230300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 608 screenA230300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00640_00672 : List CellEndpoint := [
  ⟨4767052,4984513⟩,
  ⟨4766424,4983909⟩,
  ⟨4765797,4983306⟩,
  ⟨4765170,4982704⟩,
  ⟨4764544,4982103⟩,
  ⟨4763919,4981503⟩,
  ⟨4763295,4980903⟩,
  ⟨4762672,4980305⟩,
  ⟨4762050,4979707⟩,
  ⟨4761429,4979110⟩,
  ⟨4760809,4978514⟩,
  ⟨4760189,4977919⟩,
  ⟨4759570,4977324⟩,
  ⟨4758953,4976731⟩,
  ⟨4758336,4976138⟩,
  ⟨4757720,4975546⟩,
  ⟨4757104,4974955⟩,
  ⟨4756490,4974365⟩,
  ⟨4755877,4973776⟩,
  ⟨4755264,4973187⟩,
  ⟨4754652,4972599⟩,
  ⟨4754041,4972013⟩,
  ⟨4753431,4971427⟩,
  ⟨4752822,4970841⟩,
  ⟨4752214,4970257⟩,
  ⟨4751606,4969673⟩,
  ⟨4751000,4969091⟩,
  ⟨4750394,4968509⟩,
  ⟨4749789,4967928⟩,
  ⟨4749185,4967347⟩,
  ⟨4748581,4966768⟩,
  ⟨4747979,4966189⟩
]

theorem screenA230300Block00640_00672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00640 screenA230300Boundary00672 screenA230300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 640 screenA230300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00672_00704 : List CellEndpoint := [
  ⟨4747377,4965611⟩,
  ⟨4746776,4965034⟩,
  ⟨4746176,4964457⟩,
  ⟨4745577,4963882⟩,
  ⟨4744979,4963307⟩,
  ⟨4744381,4962733⟩,
  ⟨4743784,4962160⟩,
  ⟨4743188,4961588⟩,
  ⟨4742593,4961016⟩,
  ⟨4741999,4960445⟩,
  ⟨4741405,4959875⟩,
  ⟨4740813,4959306⟩,
  ⟨4740221,4958737⟩,
  ⟨4739629,4958169⟩,
  ⟨4739039,4957603⟩,
  ⟨4738449,4957036⟩,
  ⟨4737861,4956471⟩,
  ⟨4737273,4955906⟩,
  ⟨4736685,4955342⟩,
  ⟨4736099,4954779⟩,
  ⟨4735513,4954217⟩,
  ⟨4734928,4953655⟩,
  ⟨4734344,4953094⟩,
  ⟨4733761,4952534⟩,
  ⟨4733178,4951974⟩,
  ⟨4732597,4951416⟩,
  ⟨4732016,4950858⟩,
  ⟨4731435,4950301⟩,
  ⟨4730856,4949744⟩,
  ⟨4730277,4949188⟩,
  ⟨4729699,4948633⟩,
  ⟨4729122,4948079⟩
]

theorem screenA230300Block00672_00704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00672 screenA230300Boundary00704 screenA230300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 672 screenA230300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00704_00736 : List CellEndpoint := [
  ⟨4728545,4947526⟩,
  ⟨4727970,4946973⟩,
  ⟨4727395,4946421⟩,
  ⟨4726821,4945869⟩,
  ⟨4726247,4945319⟩,
  ⟨4725674,4944769⟩,
  ⟨4725102,4944220⟩,
  ⟨4724531,4943671⟩,
  ⟨4723961,4943123⟩,
  ⟨4723391,4942576⟩,
  ⟨4722822,4942030⟩,
  ⟨4722253,4941484⟩,
  ⟨4721686,4940940⟩,
  ⟨4721119,4940395⟩,
  ⟨4720553,4939852⟩,
  ⟨4719988,4939309⟩,
  ⟨4719423,4938767⟩,
  ⟨4718859,4938225⟩,
  ⟨4718296,4937685⟩,
  ⟨4717733,4937145⟩,
  ⟨4717171,4936605⟩,
  ⟨4716610,4936067⟩,
  ⟨4716050,4935529⟩,
  ⟨4715490,4934992⟩,
  ⟨4714931,4934455⟩,
  ⟨4714373,4933919⟩,
  ⟨4713815,4933384⟩,
  ⟨4713259,4932849⟩,
  ⟨4712702,4932315⟩,
  ⟨4712147,4931782⟩,
  ⟨4711592,4931250⟩,
  ⟨4711038,4930718⟩
]

theorem screenA230300Block00704_00736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00704 screenA230300Boundary00736 screenA230300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 704 screenA230300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00736_00768 : List CellEndpoint := [
  ⟨4710485,4930187⟩,
  ⟨4709932,4929656⟩,
  ⟨4709380,4929126⟩,
  ⟨4708829,4928597⟩,
  ⟨4708278,4928069⟩,
  ⟨4707728,4927541⟩,
  ⟨4707179,4927014⟩,
  ⟨4706630,4926487⟩,
  ⟨4706082,4925961⟩,
  ⟨4705535,4925436⟩,
  ⟨4704989,4924911⟩,
  ⟨4704443,4924387⟩,
  ⟨4703897,4923864⟩,
  ⟨4703353,4923341⟩,
  ⟨4702809,4922820⟩,
  ⟨4702266,4922298⟩,
  ⟨4701723,4921777⟩,
  ⟨4701181,4921257⟩,
  ⟨4700640,4920738⟩,
  ⟨4700100,4920219⟩,
  ⟨4699560,4919701⟩,
  ⟨4699020,4919184⟩,
  ⟨4698482,4918667⟩,
  ⟨4697944,4918150⟩,
  ⟨4697407,4917635⟩,
  ⟨4696870,4917120⟩,
  ⟨4696334,4916605⟩,
  ⟨4695799,4916092⟩,
  ⟨4695264,4915579⟩,
  ⟨4694730,4915066⟩,
  ⟨4694196,4914554⟩,
  ⟨4693664,4914043⟩
]

theorem screenA230300Block00736_00768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00736 screenA230300Boundary00768 screenA230300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 736 screenA230300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00768_00800 : List CellEndpoint := [
  ⟨4693131,4913532⟩,
  ⟨4692600,4913022⟩,
  ⟨4692069,4912513⟩,
  ⟨4691539,4912004⟩,
  ⟨4691009,4911496⟩,
  ⟨4690480,4910988⟩,
  ⟨4689952,4910481⟩,
  ⟨4689424,4909975⟩,
  ⟨4688897,4909469⟩,
  ⟨4688370,4908964⟩,
  ⟨4687845,4908460⟩,
  ⟨4687319,4907956⟩,
  ⟨4686795,4907452⟩,
  ⟨4686271,4906949⟩,
  ⟨4685747,4906447⟩,
  ⟨4685225,4905946⟩,
  ⟨4684702,4905445⟩,
  ⟨4684181,4904944⟩,
  ⟨4683660,4904445⟩,
  ⟨4683140,4903945⟩,
  ⟨4682620,4903447⟩,
  ⟨4682101,4902949⟩,
  ⟨4681582,4902451⟩,
  ⟨4681064,4901954⟩,
  ⟨4680547,4901458⟩,
  ⟨4680030,4900962⟩,
  ⟨4679514,4900467⟩,
  ⟨4678999,4899973⟩,
  ⟨4678484,4899479⟩,
  ⟨4677969,4898985⟩,
  ⟨4677456,4898492⟩,
  ⟨4676942,4898000⟩
]

theorem screenA230300Block00768_00800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00768 screenA230300Boundary00800 screenA230300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 768 screenA230300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00800_00832 : List CellEndpoint := [
  ⟨4676430,4897509⟩,
  ⟨4675918,4897017⟩,
  ⟨4675406,4896527⟩,
  ⟨4674896,4896037⟩,
  ⟨4674385,4895547⟩,
  ⟨4673876,4895059⟩,
  ⟨4673367,4894570⟩,
  ⟨4672858,4894083⟩,
  ⟨4672350,4893595⟩,
  ⟨4671843,4893109⟩,
  ⟨4671336,4892623⟩,
  ⟨4670830,4892137⟩,
  ⟨4670324,4891652⟩,
  ⟨4669819,4891168⟩,
  ⟨4669315,4890684⟩,
  ⟨4668811,4890201⟩,
  ⟨4668308,4889718⟩,
  ⟨4667805,4889236⟩,
  ⟨4667303,4888754⟩,
  ⟨4666801,4888273⟩,
  ⟨4666300,4887792⟩,
  ⟨4665800,4887312⟩,
  ⟨4665300,4886833⟩,
  ⟨4664800,4886354⟩,
  ⟨4664301,4885875⟩,
  ⟨4663803,4885397⟩,
  ⟨4663305,4884920⟩,
  ⟨4662808,4884443⟩,
  ⟨4662311,4883967⟩,
  ⟨4661815,4883491⟩,
  ⟨4661320,4883016⟩,
  ⟨4660825,4882541⟩
]

theorem screenA230300Block00800_00832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00800 screenA230300Boundary00832 screenA230300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 800 screenA230300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00832_00864 : List CellEndpoint := [
  ⟨4660330,4882067⟩,
  ⟨4659837,4881594⟩,
  ⟨4659343,4881120⟩,
  ⟨4658850,4880648⟩,
  ⟨4658358,4880176⟩,
  ⟨4657866,4879704⟩,
  ⟨4657375,4879233⟩,
  ⟨4656885,4878763⟩,
  ⟨4656394,4878293⟩,
  ⟨4655905,4877823⟩,
  ⟨4655416,4877354⟩,
  ⟨4654927,4876886⟩,
  ⟨4654439,4876418⟩,
  ⟨4653952,4875951⟩,
  ⟨4653465,4875484⟩,
  ⟨4652979,4875017⟩,
  ⟨4652493,4874551⟩,
  ⟨4652007,4874086⟩,
  ⟨4651522,4873621⟩,
  ⟨4651038,4873157⟩,
  ⟨4650554,4872693⟩,
  ⟨4650071,4872230⟩,
  ⟨4649588,4871767⟩,
  ⟨4649106,4871304⟩,
  ⟨4648624,4870843⟩,
  ⟨4648143,4870381⟩,
  ⟨4647663,4869920⟩,
  ⟨4647182,4869460⟩,
  ⟨4646703,4869000⟩,
  ⟨4646224,4868541⟩,
  ⟨4645745,4868082⟩,
  ⟨4645267,4867624⟩
]

theorem screenA230300Block00832_00864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00832 screenA230300Boundary00864 screenA230300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 832 screenA230300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00864_00896 : List CellEndpoint := [
  ⟨4644789,4867166⟩,
  ⟨4644312,4866708⟩,
  ⟨4643836,4866251⟩,
  ⟨4643360,4865795⟩,
  ⟨4642884,4865339⟩,
  ⟨4642409,4864884⟩,
  ⟨4641934,4864429⟩,
  ⟨4641460,4863974⟩,
  ⟨4640987,4863520⟩,
  ⟨4640513,4863067⟩,
  ⟨4640041,4862614⟩,
  ⟨4639569,4862161⟩,
  ⟨4639097,4861709⟩,
  ⟨4638626,4861257⟩,
  ⟨4638155,4860806⟩,
  ⟨4637685,4860356⟩,
  ⟨4637216,4859905⟩,
  ⟨4636747,4859456⟩,
  ⟨4636278,4859006⟩,
  ⟨4635810,4858558⟩,
  ⟨4635342,4858109⟩,
  ⟨4634875,4857661⟩,
  ⟨4634408,4857214⟩,
  ⟨4633942,4856767⟩,
  ⟨4633476,4856321⟩,
  ⟨4633011,4855875⟩,
  ⟨4632546,4855429⟩,
  ⟨4632082,4854984⟩,
  ⟨4631618,4854540⟩,
  ⟨4631154,4854096⟩,
  ⟨4630692,4853652⟩,
  ⟨4630229,4853209⟩
]

theorem screenA230300Block00864_00896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00864 screenA230300Boundary00896 screenA230300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 864 screenA230300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00896_00928 : List CellEndpoint := [
  ⟨4629767,4852766⟩,
  ⟨4629306,4852324⟩,
  ⟨4628845,4851882⟩,
  ⟨4628384,4851440⟩,
  ⟨4627924,4851000⟩,
  ⟨4627465,4850559⟩,
  ⟨4627005,4850119⟩,
  ⟨4626547,4849679⟩,
  ⟨4626089,4849240⟩,
  ⟨4625631,4848802⟩,
  ⟨4625174,4848363⟩,
  ⟨4624717,4847926⟩,
  ⟨4624260,4847488⟩,
  ⟨4623805,4847051⟩,
  ⟨4623349,4846615⟩,
  ⟨4622894,4846179⟩,
  ⟨4622440,4845743⟩,
  ⟨4621986,4845308⟩,
  ⟨4621532,4844874⟩,
  ⟨4621079,4844439⟩,
  ⟨4620626,4844006⟩,
  ⟨4620174,4843572⟩,
  ⟨4619722,4843139⟩,
  ⟨4619271,4842707⟩,
  ⟨4618820,4842275⟩,
  ⟨4618370,4841843⟩,
  ⟨4617920,4841412⟩,
  ⟨4617470,4840981⟩,
  ⟨4617021,4840551⟩,
  ⟨4616572,4840121⟩,
  ⟨4616124,4839692⟩,
  ⟨4615676,4839262⟩
]

theorem screenA230300Block00896_00928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00896 screenA230300Boundary00928 screenA230300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 896 screenA230300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00928_00960 : List CellEndpoint := [
  ⟨4615229,4838834⟩,
  ⟨4614782,4838406⟩,
  ⟨4614336,4837978⟩,
  ⟨4613890,4837551⟩,
  ⟨4613444,4837124⟩,
  ⟨4612999,4836697⟩,
  ⟨4612554,4836271⟩,
  ⟨4612110,4835845⟩,
  ⟨4611666,4835420⟩,
  ⟨4611223,4834995⟩,
  ⟨4610780,4834571⟩,
  ⟨4610337,4834147⟩,
  ⟨4609895,4833724⟩,
  ⟨4609454,4833300⟩,
  ⟨4609012,4832878⟩,
  ⟨4608572,4832455⟩,
  ⟨4608131,4832033⟩,
  ⟨4607691,4831612⟩,
  ⟨4607252,4831191⟩,
  ⟨4606813,4830770⟩,
  ⟨4606374,4830350⟩,
  ⟨4605936,4829930⟩,
  ⟨4605498,4829511⟩,
  ⟨4605061,4829092⟩,
  ⟨4604624,4828673⟩,
  ⟨4604187,4828255⟩,
  ⟨4603751,4827837⟩,
  ⟨4603315,4827420⟩,
  ⟨4602880,4827003⟩,
  ⟨4602445,4826586⟩,
  ⟨4602011,4826170⟩,
  ⟨4601577,4825754⟩
]

theorem screenA230300Block00928_00960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00928 screenA230300Boundary00960 screenA230300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 928 screenA230300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00960_00992 : List CellEndpoint := [
  ⟨4601143,4825339⟩,
  ⟨4600710,4824924⟩,
  ⟨4600277,4824509⟩,
  ⟨4599845,4824095⟩,
  ⟨4599413,4823681⟩,
  ⟨4598981,4823268⟩,
  ⟨4598550,4822855⟩,
  ⟨4598119,4822442⟩,
  ⟨4597689,4822030⟩,
  ⟨4597259,4821618⟩,
  ⟨4596829,4821207⟩,
  ⟨4596400,4820795⟩,
  ⟨4595971,4820385⟩,
  ⟨4595543,4819975⟩,
  ⟨4595115,4819565⟩,
  ⟨4594688,4819155⟩,
  ⟨4594260,4818746⟩,
  ⟨4593834,4818337⟩,
  ⟨4593407,4817929⟩,
  ⟨4592981,4817521⟩,
  ⟨4592556,4817114⟩,
  ⟨4592131,4816706⟩,
  ⟨4591706,4816300⟩,
  ⟨4591282,4815893⟩,
  ⟨4590858,4815487⟩,
  ⟨4590434,4815082⟩,
  ⟨4590011,4814676⟩,
  ⟨4589588,4814271⟩,
  ⟨4589166,4813867⟩,
  ⟨4588744,4813463⟩,
  ⟨4588322,4813059⟩,
  ⟨4587901,4812656⟩
]

theorem screenA230300Block00960_00992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00960 screenA230300Boundary00992 screenA230300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 960 screenA230300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00992_01024 : List CellEndpoint := [
  ⟨4587480,4812253⟩,
  ⟨4587060,4811850⟩,
  ⟨4586640,4811448⟩,
  ⟨4586220,4811046⟩,
  ⟨4585801,4810644⟩,
  ⟨4585382,4810243⟩,
  ⟨4584964,4809842⟩,
  ⟨4584546,4809442⟩,
  ⟨4584128,4809042⟩,
  ⟨4583710,4808642⟩,
  ⟨4583293,4808243⟩,
  ⟨4582877,4807844⟩,
  ⟨4582461,4807446⟩,
  ⟨4582045,4807047⟩,
  ⟨4581629,4806650⟩,
  ⟨4581214,4806252⟩,
  ⟨4580800,4805855⟩,
  ⟨4580385,4805458⟩,
  ⟨4579971,4805062⟩,
  ⟨4579558,4804666⟩,
  ⟨4579145,4804270⟩,
  ⟨4578732,4803875⟩,
  ⟨4578319,4803480⟩,
  ⟨4577907,4803085⟩,
  ⟨4577496,4802691⟩,
  ⟨4577084,4802297⟩,
  ⟨4576673,4801904⟩,
  ⟨4576263,4801511⟩,
  ⟨4575853,4801118⟩,
  ⟨4575443,4800726⟩,
  ⟨4575033,4800334⟩,
  ⟨4574624,4799942⟩
]

theorem screenA230300Block00992_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00992 screenA230300Boundary01024 screenA230300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 992 screenA230300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00512_00576 : List CellEndpoint := screenA230300Rows00512_00544++screenA230300Rows00544_00576
theorem screenA230300Block00512_00576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00512 screenA230300Boundary00576 screenA230300Rows00512_00576 :=
  screenA230300Block00512_00544.append screenA230300Block00544_00576

def screenA230300Rows00576_00640 : List CellEndpoint := screenA230300Rows00576_00608++screenA230300Rows00608_00640
theorem screenA230300Block00576_00640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00576 screenA230300Boundary00640 screenA230300Rows00576_00640 :=
  screenA230300Block00576_00608.append screenA230300Block00608_00640

def screenA230300Rows00512_00640 : List CellEndpoint := screenA230300Rows00512_00576++screenA230300Rows00576_00640
theorem screenA230300Block00512_00640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00512 screenA230300Boundary00640 screenA230300Rows00512_00640 :=
  screenA230300Block00512_00576.append screenA230300Block00576_00640

def screenA230300Rows00640_00704 : List CellEndpoint := screenA230300Rows00640_00672++screenA230300Rows00672_00704
theorem screenA230300Block00640_00704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00640 screenA230300Boundary00704 screenA230300Rows00640_00704 :=
  screenA230300Block00640_00672.append screenA230300Block00672_00704

def screenA230300Rows00704_00768 : List CellEndpoint := screenA230300Rows00704_00736++screenA230300Rows00736_00768
theorem screenA230300Block00704_00768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00704 screenA230300Boundary00768 screenA230300Rows00704_00768 :=
  screenA230300Block00704_00736.append screenA230300Block00736_00768

def screenA230300Rows00640_00768 : List CellEndpoint := screenA230300Rows00640_00704++screenA230300Rows00704_00768
theorem screenA230300Block00640_00768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00640 screenA230300Boundary00768 screenA230300Rows00640_00768 :=
  screenA230300Block00640_00704.append screenA230300Block00704_00768

def screenA230300Rows00512_00768 : List CellEndpoint := screenA230300Rows00512_00640++screenA230300Rows00640_00768
theorem screenA230300Block00512_00768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00512 screenA230300Boundary00768 screenA230300Rows00512_00768 :=
  screenA230300Block00512_00640.append screenA230300Block00640_00768

def screenA230300Rows00768_00832 : List CellEndpoint := screenA230300Rows00768_00800++screenA230300Rows00800_00832
theorem screenA230300Block00768_00832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00768 screenA230300Boundary00832 screenA230300Rows00768_00832 :=
  screenA230300Block00768_00800.append screenA230300Block00800_00832

def screenA230300Rows00832_00896 : List CellEndpoint := screenA230300Rows00832_00864++screenA230300Rows00864_00896
theorem screenA230300Block00832_00896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00832 screenA230300Boundary00896 screenA230300Rows00832_00896 :=
  screenA230300Block00832_00864.append screenA230300Block00864_00896

def screenA230300Rows00768_00896 : List CellEndpoint := screenA230300Rows00768_00832++screenA230300Rows00832_00896
theorem screenA230300Block00768_00896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00768 screenA230300Boundary00896 screenA230300Rows00768_00896 :=
  screenA230300Block00768_00832.append screenA230300Block00832_00896

def screenA230300Rows00896_00960 : List CellEndpoint := screenA230300Rows00896_00928++screenA230300Rows00928_00960
theorem screenA230300Block00896_00960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00896 screenA230300Boundary00960 screenA230300Rows00896_00960 :=
  screenA230300Block00896_00928.append screenA230300Block00928_00960

def screenA230300Rows00960_01024 : List CellEndpoint := screenA230300Rows00960_00992++screenA230300Rows00992_01024
theorem screenA230300Block00960_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00960 screenA230300Boundary01024 screenA230300Rows00960_01024 :=
  screenA230300Block00960_00992.append screenA230300Block00992_01024

def screenA230300Rows00896_01024 : List CellEndpoint := screenA230300Rows00896_00960++screenA230300Rows00960_01024
theorem screenA230300Block00896_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00896 screenA230300Boundary01024 screenA230300Rows00896_01024 :=
  screenA230300Block00896_00960.append screenA230300Block00960_01024

def screenA230300Rows00768_01024 : List CellEndpoint := screenA230300Rows00768_00896++screenA230300Rows00896_01024
theorem screenA230300Block00768_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00768 screenA230300Boundary01024 screenA230300Rows00768_01024 :=
  screenA230300Block00768_00896.append screenA230300Block00896_01024

def screenA230300Rows00512_01024 : List CellEndpoint := screenA230300Rows00512_00768++screenA230300Rows00768_01024
theorem screenA230300Block00512_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00512 screenA230300Boundary01024 screenA230300Rows00512_01024 :=
  screenA230300Block00512_00768.append screenA230300Block00768_01024

end V8.RealModel.ScreenGrid
