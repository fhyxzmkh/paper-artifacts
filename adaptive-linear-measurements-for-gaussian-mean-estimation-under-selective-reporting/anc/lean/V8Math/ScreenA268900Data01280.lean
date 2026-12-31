import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows01280_01312 : List CellEndpoint := [
  ⟨4515113,4742968⟩,
  ⟨4514783,4742652⟩,
  ⟨4514452,4742335⟩,
  ⟨4514122,4742020⟩,
  ⟨4513792,4741704⟩,
  ⟨4513462,4741389⟩,
  ⟨4513132,4741073⟩,
  ⟨4512803,4740759⟩,
  ⟨4512474,4740444⟩,
  ⟨4512145,4740129⟩,
  ⟨4511817,4739815⟩,
  ⟨4511488,4739501⟩,
  ⟨4511160,4739187⟩,
  ⟨4510832,4738874⟩,
  ⟨4510504,4738560⟩,
  ⟨4510177,4738247⟩,
  ⟨4509850,4737934⟩,
  ⟨4509523,4737621⟩,
  ⟨4509196,4737309⟩,
  ⟨4508869,4736997⟩,
  ⟨4508543,4736685⟩,
  ⟨4508217,4736373⟩,
  ⟨4507891,4736061⟩,
  ⟨4507565,4735750⟩,
  ⟨4507240,4735439⟩,
  ⟨4506915,4735128⟩,
  ⟨4506590,4734817⟩,
  ⟨4506265,4734507⟩,
  ⟨4505941,4734196⟩,
  ⟨4505616,4733886⟩,
  ⟨4505292,4733576⟩,
  ⟨4504968,4733267⟩
]

theorem screenA268900Block01280_01312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01280 screenA268900Boundary01312 screenA268900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1280 screenA268900Rows01280_01312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01312_01344 : List CellEndpoint := [
  ⟨4504645,4732957⟩,
  ⟨4504321,4732648⟩,
  ⟨4503998,4732339⟩,
  ⟨4503675,4732031⟩,
  ⟨4503353,4731722⟩,
  ⟨4503030,4731414⟩,
  ⟨4502708,4731106⟩,
  ⟨4502386,4730798⟩,
  ⟨4502064,4730490⟩,
  ⟨4501742,4730183⟩,
  ⟨4501421,4729875⟩,
  ⟨4501100,4729568⟩,
  ⟨4500779,4729261⟩,
  ⟨4500458,4728955⟩,
  ⟨4500138,4728648⟩,
  ⟨4499818,4728342⟩,
  ⟨4499498,4728036⟩,
  ⟨4499178,4727731⟩,
  ⟨4498858,4727425⟩,
  ⟨4498539,4727120⟩,
  ⟨4498220,4726815⟩,
  ⟨4497901,4726510⟩,
  ⟨4497582,4726205⟩,
  ⟨4497263,4725900⟩,
  ⟨4496945,4725596⟩,
  ⟨4496627,4725292⟩,
  ⟨4496309,4724988⟩,
  ⟨4495992,4724685⟩,
  ⟨4495674,4724381⟩,
  ⟨4495357,4724078⟩,
  ⟨4495040,4723775⟩,
  ⟨4494723,4723472⟩
]

theorem screenA268900Block01312_01344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01312 screenA268900Boundary01344 screenA268900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1312 screenA268900Rows01312_01344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01344_01376 : List CellEndpoint := [
  ⟨4494407,4723169⟩,
  ⟨4494090,4722867⟩,
  ⟨4493774,4722565⟩,
  ⟨4493458,4722263⟩,
  ⟨4493143,4721961⟩,
  ⟨4492827,4721659⟩,
  ⟨4492512,4721358⟩,
  ⟨4492197,4721057⟩,
  ⟨4491882,4720756⟩,
  ⟨4491567,4720455⟩,
  ⟨4491253,4720155⟩,
  ⟨4490939,4719854⟩,
  ⟨4490625,4719554⟩,
  ⟨4490311,4719254⟩,
  ⟨4489997,4718954⟩,
  ⟨4489684,4718655⟩,
  ⟨4489371,4718356⟩,
  ⟨4489058,4718056⟩,
  ⟨4488745,4717758⟩,
  ⟨4488432,4717459⟩,
  ⟨4488120,4717160⟩,
  ⟨4487808,4716862⟩,
  ⟨4487496,4716564⟩,
  ⟨4487184,4716266⟩,
  ⟨4486873,4715968⟩,
  ⟨4486562,4715671⟩,
  ⟨4486251,4715373⟩,
  ⟨4485940,4715076⟩,
  ⟨4485629,4714779⟩,
  ⟨4485319,4714483⟩,
  ⟨4485008,4714186⟩,
  ⟨4484698,4713890⟩
]

theorem screenA268900Block01344_01376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01344 screenA268900Boundary01376 screenA268900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1344 screenA268900Rows01344_01376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01376_01408 : List CellEndpoint := [
  ⟨4484388,4713594⟩,
  ⟨4484079,4713298⟩,
  ⟨4483769,4713002⟩,
  ⟨4483460,4712706⟩,
  ⟨4483151,4712411⟩,
  ⟨4482842,4712116⟩,
  ⟨4482534,4711821⟩,
  ⟨4482225,4711526⟩,
  ⟨4481917,4711232⟩,
  ⟨4481609,4710937⟩,
  ⟨4481301,4710643⟩,
  ⟨4480994,4710349⟩,
  ⟨4480686,4710055⟩,
  ⟨4480379,4709762⟩,
  ⟨4480072,4709468⟩,
  ⟨4479765,4709175⟩,
  ⟨4479459,4708882⟩,
  ⟨4479152,4708589⟩,
  ⟨4478846,4708297⟩,
  ⟨4478540,4708004⟩,
  ⟨4478235,4707712⟩,
  ⟨4477929,4707420⟩,
  ⟨4477624,4707128⟩,
  ⟨4477318,4706837⟩,
  ⟨4477013,4706545⟩,
  ⟨4476709,4706254⟩,
  ⟨4476404,4705963⟩,
  ⟨4476100,4705672⟩,
  ⟨4475795,4705381⟩,
  ⟨4475491,4705091⟩,
  ⟨4475188,4704800⟩,
  ⟨4474884,4704510⟩
]

theorem screenA268900Block01376_01408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01376 screenA268900Boundary01408 screenA268900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1376 screenA268900Rows01376_01408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01408_01440 : List CellEndpoint := [
  ⟨4474581,4704220⟩,
  ⟨4474277,4703931⟩,
  ⟨4473974,4703641⟩,
  ⟨4473672,4703352⟩,
  ⟨4473369,4703063⟩,
  ⟨4473067,4702774⟩,
  ⟨4472764,4702485⟩,
  ⟨4472462,4702196⟩,
  ⟨4472160,4701908⟩,
  ⟨4471859,4701620⟩,
  ⟨4471557,4701331⟩,
  ⟨4471256,4701044⟩,
  ⟨4470955,4700756⟩,
  ⟨4470654,4700468⟩,
  ⟨4470353,4700181⟩,
  ⟨4470053,4699894⟩,
  ⟨4469753,4699607⟩,
  ⟨4469453,4699320⟩,
  ⟨4469153,4699034⟩,
  ⟨4468853,4698747⟩,
  ⟨4468553,4698461⟩,
  ⟨4468254,4698175⟩,
  ⟨4467955,4697889⟩,
  ⟨4467656,4697604⟩,
  ⟨4467357,4697318⟩,
  ⟨4467059,4697033⟩,
  ⟨4466760,4696748⟩,
  ⟨4466462,4696463⟩,
  ⟨4466164,4696178⟩,
  ⟨4465866,4695894⟩,
  ⟨4465569,4695609⟩,
  ⟨4465271,4695325⟩
]

theorem screenA268900Block01408_01440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01408 screenA268900Boundary01440 screenA268900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1408 screenA268900Rows01408_01440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01440_01472 : List CellEndpoint := [
  ⟨4464974,4695041⟩,
  ⟨4464677,4694757⟩,
  ⟨4464380,4694474⟩,
  ⟨4464083,4694190⟩,
  ⟨4463787,4693907⟩,
  ⟨4463490,4693624⟩,
  ⟨4463194,4693341⟩,
  ⟨4462898,4693058⟩,
  ⟨4462603,4692776⟩,
  ⟨4462307,4692493⟩,
  ⟨4462012,4692211⟩,
  ⟨4461716,4691929⟩,
  ⟨4461421,4691647⟩,
  ⟨4461127,4691366⟩,
  ⟨4460832,4691084⟩,
  ⟨4460538,4690803⟩,
  ⟨4460243,4690522⟩,
  ⟨4459949,4690241⟩,
  ⟨4459655,4689960⟩,
  ⟨4459362,4689679⟩,
  ⟨4459068,4689399⟩,
  ⟨4458775,4689119⟩,
  ⟨4458481,4688839⟩,
  ⟨4458188,4688559⟩,
  ⟨4457896,4688279⟩,
  ⟨4457603,4688000⟩,
  ⟨4457311,4687720⟩,
  ⟨4457018,4687441⟩,
  ⟨4456726,4687162⟩,
  ⟨4456434,4686883⟩,
  ⟨4456143,4686604⟩,
  ⟨4455851,4686326⟩
]

theorem screenA268900Block01440_01472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01440 screenA268900Boundary01472 screenA268900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1440 screenA268900Rows01440_01472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01472_01504 : List CellEndpoint := [
  ⟨4455560,4686048⟩,
  ⟨4455269,4685770⟩,
  ⟨4454978,4685492⟩,
  ⟨4454687,4685214⟩,
  ⟨4454396,4684936⟩,
  ⟨4454106,4684659⟩,
  ⟨4453815,4684381⟩,
  ⟨4453525,4684104⟩,
  ⟨4453235,4683827⟩,
  ⟨4452946,4683551⟩,
  ⟨4452656,4683274⟩,
  ⟨4452367,4682998⟩,
  ⟨4452077,4682721⟩,
  ⟨4451788,4682445⟩,
  ⟨4451500,4682169⟩,
  ⟨4451211,4681894⟩,
  ⟨4450922,4681618⟩,
  ⟨4450634,4681343⟩,
  ⟨4450346,4681067⟩,
  ⟨4450058,4680792⟩,
  ⟨4449770,4680518⟩,
  ⟨4449483,4680243⟩,
  ⟨4449195,4679968⟩,
  ⟨4448908,4679694⟩,
  ⟨4448621,4679420⟩,
  ⟨4448334,4679146⟩,
  ⟨4448047,4678872⟩,
  ⟨4447761,4678598⟩,
  ⟨4447474,4678325⟩,
  ⟨4447188,4678051⟩,
  ⟨4446902,4677778⟩,
  ⟨4446616,4677505⟩
]

theorem screenA268900Block01472_01504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01472 screenA268900Boundary01504 screenA268900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1472 screenA268900Rows01472_01504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01504_01536 : List CellEndpoint := [
  ⟨4446330,4677232⟩,
  ⟨4446045,4676959⟩,
  ⟨4445759,4676687⟩,
  ⟨4445474,4676414⟩,
  ⟨4445189,4676142⟩,
  ⟨4444904,4675870⟩,
  ⟨4444620,4675598⟩,
  ⟨4444335,4675327⟩,
  ⟨4444051,4675055⟩,
  ⟨4443767,4674784⟩,
  ⟨4443483,4674513⟩,
  ⟨4443199,4674241⟩,
  ⟨4442915,4673971⟩,
  ⟨4442632,4673700⟩,
  ⟨4442348,4673429⟩,
  ⟨4442065,4673159⟩,
  ⟨4441782,4672889⟩,
  ⟨4441500,4672619⟩,
  ⟨4441217,4672349⟩,
  ⟨4440935,4672079⟩,
  ⟨4440652,4671809⟩,
  ⟨4440370,4671540⟩,
  ⟨4440088,4671271⟩,
  ⟨4439806,4671002⟩,
  ⟨4439525,4670733⟩,
  ⟨4439243,4670464⟩,
  ⟨4438962,4670195⟩,
  ⟨4438681,4669927⟩,
  ⟨4438400,4669659⟩,
  ⟨4438119,4669391⟩,
  ⟨4437839,4669123⟩,
  ⟨4437558,4668855⟩
]

theorem screenA268900Block01504_01536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01504 screenA268900Boundary01536 screenA268900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1504 screenA268900Rows01504_01536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01280_01344 : List CellEndpoint := screenA268900Rows01280_01312++screenA268900Rows01312_01344
theorem screenA268900Block01280_01344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01280 screenA268900Boundary01344 screenA268900Rows01280_01344 :=
  screenA268900Block01280_01312.append screenA268900Block01312_01344

def screenA268900Rows01344_01408 : List CellEndpoint := screenA268900Rows01344_01376++screenA268900Rows01376_01408
theorem screenA268900Block01344_01408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01344 screenA268900Boundary01408 screenA268900Rows01344_01408 :=
  screenA268900Block01344_01376.append screenA268900Block01376_01408

def screenA268900Rows01280_01408 : List CellEndpoint := screenA268900Rows01280_01344++screenA268900Rows01344_01408
theorem screenA268900Block01280_01408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01280 screenA268900Boundary01408 screenA268900Rows01280_01408 :=
  screenA268900Block01280_01344.append screenA268900Block01344_01408

def screenA268900Rows01408_01472 : List CellEndpoint := screenA268900Rows01408_01440++screenA268900Rows01440_01472
theorem screenA268900Block01408_01472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01408 screenA268900Boundary01472 screenA268900Rows01408_01472 :=
  screenA268900Block01408_01440.append screenA268900Block01440_01472

def screenA268900Rows01472_01536 : List CellEndpoint := screenA268900Rows01472_01504++screenA268900Rows01504_01536
theorem screenA268900Block01472_01536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01472 screenA268900Boundary01536 screenA268900Rows01472_01536 :=
  screenA268900Block01472_01504.append screenA268900Block01504_01536

def screenA268900Rows01408_01536 : List CellEndpoint := screenA268900Rows01408_01472++screenA268900Rows01472_01536
theorem screenA268900Block01408_01536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01408 screenA268900Boundary01536 screenA268900Rows01408_01536 :=
  screenA268900Block01408_01472.append screenA268900Block01472_01536

def screenA268900Rows01280_01536 : List CellEndpoint := screenA268900Rows01280_01408++screenA268900Rows01408_01536
theorem screenA268900Block01280_01536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01280 screenA268900Boundary01536 screenA268900Rows01280_01536 :=
  screenA268900Block01280_01408.append screenA268900Block01408_01536

end V8.RealModel.ScreenGrid
