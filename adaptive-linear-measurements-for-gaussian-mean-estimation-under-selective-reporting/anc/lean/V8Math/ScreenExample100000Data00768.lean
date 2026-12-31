import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows00768_00800 : List CellEndpoint := [
  ⟨4510357,4738634⟩,
  ⟨4509806,4738107⟩,
  ⟨4509255,4737580⟩,
  ⟨4508705,4737054⟩,
  ⟨4508156,4736528⟩,
  ⟨4507607,4736003⟩,
  ⟨4507059,4735479⟩,
  ⟨4506512,4734955⟩,
  ⟨4505965,4734432⟩,
  ⟨4505419,4733910⟩,
  ⟨4504873,4733388⟩,
  ⟨4504328,4732866⟩,
  ⟨4503784,4732346⟩,
  ⟨4503240,4731826⟩,
  ⟨4502697,4731306⟩,
  ⟨4502155,4730788⟩,
  ⟨4501613,4730269⟩,
  ⟨4501072,4729752⟩,
  ⟨4500532,4729235⟩,
  ⟨4499992,4728719⟩,
  ⟨4499453,4728203⟩,
  ⟨4498914,4727688⟩,
  ⟨4498376,4727173⟩,
  ⟨4497839,4726659⟩,
  ⟨4497302,4726146⟩,
  ⟨4496766,4725633⟩,
  ⟨4496231,4725121⟩,
  ⟨4495696,4724609⟩,
  ⟨4495161,4724098⟩,
  ⟨4494628,4723588⟩,
  ⟨4494095,4723078⟩,
  ⟨4493562,4722569⟩
]

theorem screenExample100000Block00768_00800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00768 screenExample100000Boundary00800 screenExample100000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 768 screenExample100000Rows00768_00800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00800_00832 : List CellEndpoint := [
  ⟨4493030,4722060⟩,
  ⟨4492499,4721552⟩,
  ⟨4491969,4721045⟩,
  ⟨4491439,4720538⟩,
  ⟨4490909,4720032⟩,
  ⟨4490380,4719526⟩,
  ⟨4489852,4719021⟩,
  ⟨4489325,4718516⟩,
  ⟨4488798,4718012⟩,
  ⟨4488271,4717509⟩,
  ⟨4487745,4717006⟩,
  ⟨4487220,4716504⟩,
  ⟨4486695,4716002⟩,
  ⟨4486171,4715501⟩,
  ⟨4485648,4715000⟩,
  ⟨4485125,4714500⟩,
  ⟨4484603,4714001⟩,
  ⟨4484081,4713502⟩,
  ⟨4483560,4713004⟩,
  ⟨4483039,4712506⟩,
  ⟨4482519,4712009⟩,
  ⟨4482000,4711512⟩,
  ⟨4481481,4711016⟩,
  ⟨4480963,4710521⟩,
  ⟨4480445,4710026⟩,
  ⟨4479928,4709531⟩,
  ⟨4479411,4709037⟩,
  ⟨4478896,4708544⟩,
  ⟨4478380,4708051⟩,
  ⟨4477865,4707559⟩,
  ⟨4477351,4707068⟩,
  ⟨4476837,4706576⟩
]

theorem screenExample100000Block00800_00832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00800 screenExample100000Boundary00832 screenExample100000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 800 screenExample100000Rows00800_00832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00832_00864 : List CellEndpoint := [
  ⟨4476324,4706086⟩,
  ⟨4475812,4705596⟩,
  ⟨4475300,4705106⟩,
  ⟨4474788,4704617⟩,
  ⟨4474277,4704129⟩,
  ⟨4473767,4703641⟩,
  ⟨4473257,4703154⟩,
  ⟨4472748,4702667⟩,
  ⟨4472239,4702181⟩,
  ⟨4471731,4701695⟩,
  ⟨4471224,4701210⟩,
  ⟨4470717,4700725⟩,
  ⟨4470210,4700241⟩,
  ⟨4469704,4699757⟩,
  ⟨4469199,4699274⟩,
  ⟨4468694,4698791⟩,
  ⟨4468190,4698309⟩,
  ⟨4467686,4697828⟩,
  ⟨4467183,4697347⟩,
  ⟨4466680,4696866⟩,
  ⟨4466178,4696386⟩,
  ⟨4465676,4695907⟩,
  ⟨4465175,4695428⟩,
  ⟨4464675,4694950⟩,
  ⟨4464175,4694472⟩,
  ⟨4463675,4693994⟩,
  ⟨4463176,4693517⟩,
  ⟨4462678,4693041⟩,
  ⟨4462180,4692565⟩,
  ⟨4461682,4692090⟩,
  ⟨4461186,4691615⟩,
  ⟨4460689,4691141⟩
]

theorem screenExample100000Block00832_00864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00832 screenExample100000Boundary00864 screenExample100000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 832 screenExample100000Rows00832_00864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00864_00896 : List CellEndpoint := [
  ⟨4460194,4690667⟩,
  ⟨4459698,4690193⟩,
  ⟨4459204,4689721⟩,
  ⟨4458709,4689248⟩,
  ⟨4458216,4688776⟩,
  ⟨4457722,4688305⟩,
  ⟨4457230,4687834⟩,
  ⟨4456738,4687364⟩,
  ⟨4456246,4686894⟩,
  ⟨4455755,4686425⟩,
  ⟨4455264,4685956⟩,
  ⟨4454774,4685487⟩,
  ⟨4454285,4685020⟩,
  ⟨4453796,4684552⟩,
  ⟨4453307,4684085⟩,
  ⟨4452819,4683619⟩,
  ⟨4452331,4683153⟩,
  ⟨4451844,4682688⟩,
  ⟨4451358,4682223⟩,
  ⟨4450872,4681758⟩,
  ⟨4450386,4681294⟩,
  ⟨4449901,4680831⟩,
  ⟨4449416,4680368⟩,
  ⟨4448932,4679905⟩,
  ⟨4448449,4679443⟩,
  ⟨4447966,4678982⟩,
  ⟨4447483,4678520⟩,
  ⟨4447001,4678060⟩,
  ⟨4446520,4677600⟩,
  ⟨4446038,4677140⟩,
  ⟨4445558,4676681⟩,
  ⟨4445078,4676222⟩
]

theorem screenExample100000Block00864_00896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00864 screenExample100000Boundary00896 screenExample100000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 864 screenExample100000Rows00864_00896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00896_00928 : List CellEndpoint := [
  ⟨4444598,4675764⟩,
  ⟨4444119,4675306⟩,
  ⟨4443640,4674849⟩,
  ⟨4443162,4674392⟩,
  ⟨4442684,4673936⟩,
  ⟨4442207,4673480⟩,
  ⟨4441731,4673024⟩,
  ⟨4441254,4672569⟩,
  ⟨4440779,4672115⟩,
  ⟨4440303,4671661⟩,
  ⟨4439828,4671207⟩,
  ⟨4439354,4670754⟩,
  ⟨4438880,4670301⟩,
  ⟨4438407,4669849⟩,
  ⟨4437934,4669397⟩,
  ⟨4437462,4668946⟩,
  ⟨4436990,4668495⟩,
  ⟨4436518,4668045⟩,
  ⟨4436047,4667595⟩,
  ⟨4435577,4667145⟩,
  ⟨4435106,4666696⟩,
  ⟨4434637,4666248⟩,
  ⟨4434168,4665799⟩,
  ⟨4433699,4665352⟩,
  ⟨4433231,4664904⟩,
  ⟨4432763,4664458⟩,
  ⟨4432296,4664011⟩,
  ⟨4431829,4663565⟩,
  ⟨4431363,4663120⟩,
  ⟨4430897,4662675⟩,
  ⟨4430431,4662230⟩,
  ⟨4429966,4661786⟩
]

theorem screenExample100000Block00896_00928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00896 screenExample100000Boundary00928 screenExample100000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 896 screenExample100000Rows00896_00928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00928_00960 : List CellEndpoint := [
  ⟨4429502,4661342⟩,
  ⟨4429038,4660899⟩,
  ⟨4428574,4660456⟩,
  ⟨4428111,4660014⟩,
  ⟨4427648,4659572⟩,
  ⟨4427186,4659130⟩,
  ⟨4426724,4658689⟩,
  ⟨4426262,4658249⟩,
  ⟨4425802,4657808⟩,
  ⟨4425341,4657369⟩,
  ⟨4424881,4656929⟩,
  ⟨4424421,4656490⟩,
  ⟨4423962,4656052⟩,
  ⟨4423504,4655614⟩,
  ⟨4423045,4655176⟩,
  ⟨4422588,4654739⟩,
  ⟨4422130,4654302⟩,
  ⟨4421673,4653866⟩,
  ⟨4421217,4653430⟩,
  ⟨4420761,4652994⟩,
  ⟨4420305,4652559⟩,
  ⟨4419850,4652124⟩,
  ⟨4419395,4651690⟩,
  ⟨4418941,4651256⟩,
  ⟨4418487,4650823⟩,
  ⟨4418034,4650390⟩,
  ⟨4417580,4649957⟩,
  ⟨4417128,4649525⟩,
  ⟨4416676,4649093⟩,
  ⟨4416224,4648662⟩,
  ⟨4415773,4648231⟩,
  ⟨4415322,4647801⟩
]

theorem screenExample100000Block00928_00960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00928 screenExample100000Boundary00960 screenExample100000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 928 screenExample100000Rows00928_00960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00960_00992 : List CellEndpoint := [
  ⟨4414871,4647371⟩,
  ⟨4414421,4646941⟩,
  ⟨4413972,4646512⟩,
  ⟨4413523,4646083⟩,
  ⟨4413074,4645654⟩,
  ⟨4412626,4645226⟩,
  ⟨4412178,4644799⟩,
  ⟨4411730,4644371⟩,
  ⟨4411283,4643944⟩,
  ⟨4410837,4643518⟩,
  ⟨4410390,4643092⟩,
  ⟨4409945,4642666⟩,
  ⟨4409499,4642241⟩,
  ⟨4409054,4641816⟩,
  ⟨4408610,4641392⟩,
  ⟨4408166,4640968⟩,
  ⟨4407722,4640544⟩,
  ⟨4407279,4640121⟩,
  ⟨4406836,4639698⟩,
  ⟨4406393,4639276⟩,
  ⟨4405951,4638854⟩,
  ⟨4405510,4638432⟩,
  ⟨4405068,4638011⟩,
  ⟨4404627,4637590⟩,
  ⟨4404187,4637170⟩,
  ⟨4403747,4636749⟩,
  ⟨4403307,4636330⟩,
  ⟨4402868,4635910⟩,
  ⟨4402429,4635492⟩,
  ⟨4401991,4635073⟩,
  ⟨4401553,4634655⟩,
  ⟨4401115,4634237⟩
]

theorem screenExample100000Block00960_00992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00960 screenExample100000Boundary00992 screenExample100000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 960 screenExample100000Rows00960_00992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00992_01024 : List CellEndpoint := [
  ⟨4400678,4633820⟩,
  ⟨4400241,4633403⟩,
  ⟨4399805,4632986⟩,
  ⟨4399369,4632570⟩,
  ⟨4398933,4632154⟩,
  ⟨4398498,4631739⟩,
  ⟨4398063,4631324⟩,
  ⟨4397629,4630909⟩,
  ⟨4397195,4630495⟩,
  ⟨4396761,4630081⟩,
  ⟨4396328,4629668⟩,
  ⟨4395895,4629254⟩,
  ⟨4395463,4628842⟩,
  ⟨4395031,4628429⟩,
  ⟨4394599,4628017⟩,
  ⟨4394168,4627606⟩,
  ⟨4393737,4627194⟩,
  ⟨4393306,4626783⟩,
  ⟨4392876,4626373⟩,
  ⟨4392447,4625963⟩,
  ⟨4392017,4625553⟩,
  ⟨4391588,4625144⟩,
  ⟨4391160,4624735⟩,
  ⟨4390732,4624326⟩,
  ⟨4390304,4623918⟩,
  ⟨4389876,4623510⟩,
  ⟨4389449,4623102⟩,
  ⟨4389023,4622695⟩,
  ⟨4388596,4622288⟩,
  ⟨4388170,4621882⟩,
  ⟨4387745,4621476⟩,
  ⟨4387320,4621070⟩
]

theorem screenExample100000Block00992_01024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00992 screenExample100000Boundary01024 screenExample100000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 992 screenExample100000Rows00992_01024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00768_00832 : List CellEndpoint := screenExample100000Rows00768_00800++screenExample100000Rows00800_00832
theorem screenExample100000Block00768_00832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00768 screenExample100000Boundary00832 screenExample100000Rows00768_00832 :=
  screenExample100000Block00768_00800.append screenExample100000Block00800_00832

def screenExample100000Rows00832_00896 : List CellEndpoint := screenExample100000Rows00832_00864++screenExample100000Rows00864_00896
theorem screenExample100000Block00832_00896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00832 screenExample100000Boundary00896 screenExample100000Rows00832_00896 :=
  screenExample100000Block00832_00864.append screenExample100000Block00864_00896

def screenExample100000Rows00768_00896 : List CellEndpoint := screenExample100000Rows00768_00832++screenExample100000Rows00832_00896
theorem screenExample100000Block00768_00896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00768 screenExample100000Boundary00896 screenExample100000Rows00768_00896 :=
  screenExample100000Block00768_00832.append screenExample100000Block00832_00896

def screenExample100000Rows00896_00960 : List CellEndpoint := screenExample100000Rows00896_00928++screenExample100000Rows00928_00960
theorem screenExample100000Block00896_00960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00896 screenExample100000Boundary00960 screenExample100000Rows00896_00960 :=
  screenExample100000Block00896_00928.append screenExample100000Block00928_00960

def screenExample100000Rows00960_01024 : List CellEndpoint := screenExample100000Rows00960_00992++screenExample100000Rows00992_01024
theorem screenExample100000Block00960_01024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00960 screenExample100000Boundary01024 screenExample100000Rows00960_01024 :=
  screenExample100000Block00960_00992.append screenExample100000Block00992_01024

def screenExample100000Rows00896_01024 : List CellEndpoint := screenExample100000Rows00896_00960++screenExample100000Rows00960_01024
theorem screenExample100000Block00896_01024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00896 screenExample100000Boundary01024 screenExample100000Rows00896_01024 :=
  screenExample100000Block00896_00960.append screenExample100000Block00960_01024

def screenExample100000Rows00768_01024 : List CellEndpoint := screenExample100000Rows00768_00896++screenExample100000Rows00896_01024
theorem screenExample100000Block00768_01024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00768 screenExample100000Boundary01024 screenExample100000Rows00768_01024 :=
  screenExample100000Block00768_00896.append screenExample100000Block00896_01024

end V8.RealModel.ScreenGrid
