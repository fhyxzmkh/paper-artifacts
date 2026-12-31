import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows00768_00800 : List CellEndpoint := [
  ⟨4726827,4945832⟩,
  ⟨4726299,4945325⟩,
  ⟨4725771,4944818⟩,
  ⟨4725245,4944313⟩,
  ⟨4724718,4943808⟩,
  ⟨4724193,4943303⟩,
  ⟨4723668,4942799⟩,
  ⟨4723144,4942296⟩,
  ⟨4722620,4941793⟩,
  ⟨4722097,4941291⟩,
  ⟨4721575,4940790⟩,
  ⟨4721053,4940289⟩,
  ⟨4720532,4939788⟩,
  ⟨4720011,4939289⟩,
  ⟨4719491,4938790⟩,
  ⟨4718972,4938291⟩,
  ⟨4718453,4937793⟩,
  ⟨4717935,4937296⟩,
  ⟨4717418,4936799⟩,
  ⟨4716901,4936303⟩,
  ⟨4716385,4935807⟩,
  ⟨4715869,4935312⟩,
  ⟨4715354,4934818⟩,
  ⟨4714839,4934324⟩,
  ⟨4714325,4933831⟩,
  ⟨4713812,4933338⟩,
  ⟨4713299,4932846⟩,
  ⟨4712787,4932355⟩,
  ⟨4712276,4931864⟩,
  ⟨4711765,4931373⟩,
  ⟨4711255,4930883⟩,
  ⟨4710745,4930394⟩
]

theorem screenA268900Block00768_00800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00768 screenA268900Boundary00800 screenA268900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 768 screenA268900Rows00768_00800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00800_00832 : List CellEndpoint := [
  ⟨4710236,4929905⟩,
  ⟨4709727,4929417⟩,
  ⟨4709219,4928930⟩,
  ⟨4708712,4928443⟩,
  ⟨4708205,4927956⟩,
  ⟨4707699,4927471⟩,
  ⟨4707193,4926985⟩,
  ⟨4706688,4926500⟩,
  ⟨4706183,4926016⟩,
  ⟨4705679,4925533⟩,
  ⟨4705176,4925050⟩,
  ⟨4704673,4924567⟩,
  ⟨4704171,4924085⟩,
  ⟨4703669,4923604⟩,
  ⟨4703168,4923123⟩,
  ⟨4702668,4922642⟩,
  ⟨4702168,4922162⟩,
  ⟨4701668,4921683⟩,
  ⟨4701169,4921205⟩,
  ⟨4700671,4920726⟩,
  ⟨4700173,4920249⟩,
  ⟨4699676,4919772⟩,
  ⟨4699179,4919295⟩,
  ⟨4698683,4918819⟩,
  ⟨4698188,4918344⟩,
  ⟨4697693,4917869⟩,
  ⟨4697198,4917394⟩,
  ⟨4696705,4916920⟩,
  ⟨4696211,4916447⟩,
  ⟨4695718,4915974⟩,
  ⟨4695226,4915502⟩,
  ⟨4694735,4915030⟩
]

theorem screenA268900Block00800_00832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00800 screenA268900Boundary00832 screenA268900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 800 screenA268900Rows00800_00832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00832_00864 : List CellEndpoint := [
  ⟨4694243,4914559⟩,
  ⟨4693753,4914088⟩,
  ⟨4693263,4913618⟩,
  ⟨4692773,4913148⟩,
  ⟨4692284,4912679⟩,
  ⟨4691796,4912210⟩,
  ⟨4691308,4911742⟩,
  ⟨4690821,4911275⟩,
  ⟨4690334,4910808⟩,
  ⟨4689847,4910341⟩,
  ⟨4689362,4909875⟩,
  ⟨4688876,4909409⟩,
  ⟨4688392,4908944⟩,
  ⟨4687908,4908480⟩,
  ⟨4687424,4908016⟩,
  ⟨4686941,4907552⟩,
  ⟨4686458,4907089⟩,
  ⟨4685976,4906627⟩,
  ⟨4685494,4906165⟩,
  ⟨4685013,4905703⟩,
  ⟨4684533,4905242⟩,
  ⟨4684053,4904782⟩,
  ⟨4683573,4904322⟩,
  ⟨4683094,4903862⟩,
  ⟨4682616,4903403⟩,
  ⟨4682138,4902945⟩,
  ⟨4681660,4902487⟩,
  ⟨4681184,4902029⟩,
  ⟨4680707,4901572⟩,
  ⟨4680231,4901116⟩,
  ⟨4679756,4900660⟩,
  ⟨4679281,4900204⟩
]

theorem screenA268900Block00832_00864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00832 screenA268900Boundary00864 screenA268900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 832 screenA268900Rows00832_00864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00864_00896 : List CellEndpoint := [
  ⟨4678806,4899749⟩,
  ⟨4678333,4899295⟩,
  ⟨4677859,4898841⟩,
  ⟨4677386,4898387⟩,
  ⟨4676914,4897934⟩,
  ⟨4676442,4897481⟩,
  ⟨4675971,4897029⟩,
  ⟨4675500,4896577⟩,
  ⟨4675029,4896126⟩,
  ⟨4674559,4895676⟩,
  ⟨4674090,4895225⟩,
  ⟨4673621,4894776⟩,
  ⟨4673153,4894326⟩,
  ⟨4672685,4893877⟩,
  ⟨4672217,4893429⟩,
  ⟨4671750,4892981⟩,
  ⟨4671284,4892534⟩,
  ⟨4670818,4892087⟩,
  ⟨4670352,4891640⟩,
  ⟨4669887,4891194⟩,
  ⟨4669423,4890749⟩,
  ⟨4668959,4890304⟩,
  ⟨4668495,4889859⟩,
  ⟨4668032,4889415⟩,
  ⟨4667569,4888972⟩,
  ⟨4667107,4888528⟩,
  ⟨4666646,4888086⟩,
  ⟨4666184,4887643⟩,
  ⟨4665724,4887202⟩,
  ⟨4665264,4886760⟩,
  ⟨4664804,4886319⟩,
  ⟨4664344,4885879⟩
]

theorem screenA268900Block00864_00896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00864 screenA268900Boundary00896 screenA268900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 864 screenA268900Rows00864_00896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00896_00928 : List CellEndpoint := [
  ⟨4663886,4885439⟩,
  ⟨4663427,4884999⟩,
  ⟨4662969,4884560⟩,
  ⟨4662512,4884122⟩,
  ⟨4662055,4883683⟩,
  ⟨4661599,4883246⟩,
  ⟨4661143,4882808⟩,
  ⟨4660687,4882372⟩,
  ⟨4660232,4881935⟩,
  ⟨4659777,4881499⟩,
  ⟨4659323,4881064⟩,
  ⟨4658869,4880629⟩,
  ⟨4658416,4880194⟩,
  ⟨4657963,4879760⟩,
  ⟨4657511,4879326⟩,
  ⟨4657059,4878893⟩,
  ⟨4656608,4878460⟩,
  ⟨4656157,4878028⟩,
  ⟨4655706,4877596⟩,
  ⟨4655256,4877164⟩,
  ⟨4654807,4876733⟩,
  ⟨4654357,4876302⟩,
  ⟨4653909,4875872⟩,
  ⟨4653460,4875442⟩,
  ⟨4653013,4875013⟩,
  ⟨4652565,4874584⟩,
  ⟨4652118,4874156⟩,
  ⟨4651672,4873727⟩,
  ⟨4651226,4873300⟩,
  ⟨4650780,4872873⟩,
  ⟨4650335,4872446⟩,
  ⟨4649890,4872019⟩
]

theorem screenA268900Block00896_00928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00896 screenA268900Boundary00928 screenA268900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 896 screenA268900Rows00896_00928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00928_00960 : List CellEndpoint := [
  ⟨4649446,4871594⟩,
  ⟨4649002,4871168⟩,
  ⟨4648559,4870743⟩,
  ⟨4648116,4870318⟩,
  ⟨4647673,4869894⟩,
  ⟨4647231,4869470⟩,
  ⟨4646789,4869047⟩,
  ⟨4646348,4868624⟩,
  ⟨4645907,4868201⟩,
  ⟨4645467,4867779⟩,
  ⟨4645027,4867357⟩,
  ⟨4644588,4866936⟩,
  ⟨4644149,4866515⟩,
  ⟨4643710,4866095⟩,
  ⟨4643272,4865675⟩,
  ⟨4642834,4865255⟩,
  ⟨4642397,4864836⟩,
  ⟨4641960,4864417⟩,
  ⟨4641523,4863998⟩,
  ⟨4641087,4863580⟩,
  ⟨4640651,4863163⟩,
  ⟨4640216,4862746⟩,
  ⟨4639781,4862329⟩,
  ⟨4639347,4861912⟩,
  ⟨4638913,4861496⟩,
  ⟨4638479,4861081⟩,
  ⟨4638046,4860666⟩,
  ⟨4637613,4860251⟩,
  ⟨4637181,4859836⟩,
  ⟨4636749,4859422⟩,
  ⟨4636318,4859009⟩,
  ⟨4635887,4858596⟩
]

theorem screenA268900Block00928_00960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00928 screenA268900Boundary00960 screenA268900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 928 screenA268900Rows00928_00960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00960_00992 : List CellEndpoint := [
  ⟨4635456,4858183⟩,
  ⟨4635026,4857770⟩,
  ⟨4634596,4857359⟩,
  ⟨4634166,4856947⟩,
  ⟨4633737,4856536⟩,
  ⟨4633309,4856125⟩,
  ⟨4632880,4855714⟩,
  ⟨4632453,4855304⟩,
  ⟨4632025,4854895⟩,
  ⟨4631598,4854486⟩,
  ⟨4631172,4854077⟩,
  ⟨4630745,4853668⟩,
  ⟨4630320,4853260⟩,
  ⟨4629894,4852853⟩,
  ⟨4629469,4852445⟩,
  ⟨4629045,4852038⟩,
  ⟨4628620,4851632⟩,
  ⟨4628197,4851226⟩,
  ⟨4627773,4850820⟩,
  ⟨4627350,4850415⟩,
  ⟨4626928,4850010⟩,
  ⟨4626505,4849605⟩,
  ⟨4626084,4849201⟩,
  ⟨4625662,4848797⟩,
  ⟨4625241,4848393⟩,
  ⟨4624820,4847990⟩,
  ⟨4624400,4847588⟩,
  ⟨4623980,4847185⟩,
  ⟨4623561,4846783⟩,
  ⟨4623142,4846382⟩,
  ⟨4622723,4845980⟩,
  ⟨4622305,4845580⟩
]

theorem screenA268900Block00960_00992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00960 screenA268900Boundary00992 screenA268900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 960 screenA268900Rows00960_00992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00992_01024 : List CellEndpoint := [
  ⟨4621887,4845179⟩,
  ⟨4621469,4844779⟩,
  ⟨4621052,4844379⟩,
  ⟨4620635,4843980⟩,
  ⟨4620219,4843581⟩,
  ⟨4619803,4843182⟩,
  ⟨4619387,4842784⟩,
  ⟨4618972,4842386⟩,
  ⟨4618557,4841989⟩,
  ⟨4618143,4841592⟩,
  ⟨4617729,4841195⟩,
  ⟨4617315,4840799⟩,
  ⟨4616902,4840403⟩,
  ⟨4616489,4840007⟩,
  ⟨4616076,4839612⟩,
  ⟨4615664,4839217⟩,
  ⟨4615252,4838822⟩,
  ⟨4614841,4838428⟩,
  ⟨4614430,4838034⟩,
  ⟨4614019,4837640⟩,
  ⟨4613609,4837247⟩,
  ⟨4613199,4836855⟩,
  ⟨4612789,4836462⟩,
  ⟨4612380,4836070⟩,
  ⟨4611971,4835678⟩,
  ⟨4611562,4835287⟩,
  ⟨4611154,4834896⟩,
  ⟨4610747,4834505⟩,
  ⟨4610339,4834115⟩,
  ⟨4609932,4833725⟩,
  ⟨4609525,4833336⟩,
  ⟨4609119,4832946⟩
]

theorem screenA268900Block00992_01024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00992 screenA268900Boundary01024 screenA268900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 992 screenA268900Rows00992_01024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00768_00832 : List CellEndpoint := screenA268900Rows00768_00800++screenA268900Rows00800_00832
theorem screenA268900Block00768_00832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00768 screenA268900Boundary00832 screenA268900Rows00768_00832 :=
  screenA268900Block00768_00800.append screenA268900Block00800_00832

def screenA268900Rows00832_00896 : List CellEndpoint := screenA268900Rows00832_00864++screenA268900Rows00864_00896
theorem screenA268900Block00832_00896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00832 screenA268900Boundary00896 screenA268900Rows00832_00896 :=
  screenA268900Block00832_00864.append screenA268900Block00864_00896

def screenA268900Rows00768_00896 : List CellEndpoint := screenA268900Rows00768_00832++screenA268900Rows00832_00896
theorem screenA268900Block00768_00896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00768 screenA268900Boundary00896 screenA268900Rows00768_00896 :=
  screenA268900Block00768_00832.append screenA268900Block00832_00896

def screenA268900Rows00896_00960 : List CellEndpoint := screenA268900Rows00896_00928++screenA268900Rows00928_00960
theorem screenA268900Block00896_00960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00896 screenA268900Boundary00960 screenA268900Rows00896_00960 :=
  screenA268900Block00896_00928.append screenA268900Block00928_00960

def screenA268900Rows00960_01024 : List CellEndpoint := screenA268900Rows00960_00992++screenA268900Rows00992_01024
theorem screenA268900Block00960_01024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00960 screenA268900Boundary01024 screenA268900Rows00960_01024 :=
  screenA268900Block00960_00992.append screenA268900Block00992_01024

def screenA268900Rows00896_01024 : List CellEndpoint := screenA268900Rows00896_00960++screenA268900Rows00960_01024
theorem screenA268900Block00896_01024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00896 screenA268900Boundary01024 screenA268900Rows00896_01024 :=
  screenA268900Block00896_00960.append screenA268900Block00960_01024

def screenA268900Rows00768_01024 : List CellEndpoint := screenA268900Rows00768_00896++screenA268900Rows00896_01024
theorem screenA268900Block00768_01024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00768 screenA268900Boundary01024 screenA268900Rows00768_01024 :=
  screenA268900Block00768_00896.append screenA268900Block00896_01024

end V8.RealModel.ScreenGrid
