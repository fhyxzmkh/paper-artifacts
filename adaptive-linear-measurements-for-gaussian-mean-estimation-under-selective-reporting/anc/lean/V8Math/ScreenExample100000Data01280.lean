import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows01280_01312 : List CellEndpoint := [
  ⟨4288867,4527210⟩,
  ⟨4288521,4526879⟩,
  ⟨4288174,4526549⟩,
  ⟨4287828,4526220⟩,
  ⟨4287482,4525890⟩,
  ⟨4287136,4525561⟩,
  ⟨4286791,4525232⟩,
  ⟨4286446,4524903⟩,
  ⟨4286101,4524575⟩,
  ⟨4285756,4524246⟩,
  ⟨4285411,4523918⟩,
  ⟨4285067,4523590⟩,
  ⟨4284723,4523263⟩,
  ⟨4284379,4522935⟩,
  ⟨4284036,4522608⟩,
  ⟨4283693,4522281⟩,
  ⟨4283349,4521955⟩,
  ⟨4283007,4521628⟩,
  ⟨4282664,4521302⟩,
  ⟨4282322,4520976⟩,
  ⟨4281980,4520650⟩,
  ⟨4281638,4520325⟩,
  ⟨4281296,4519999⟩,
  ⟨4280955,4519674⟩,
  ⟨4280614,4519349⟩,
  ⟨4280273,4519025⟩,
  ⟨4279932,4518700⟩,
  ⟨4279591,4518376⟩,
  ⟨4279251,4518052⟩,
  ⟨4278911,4517729⟩,
  ⟨4278572,4517405⟩,
  ⟨4278232,4517082⟩
]

theorem screenExample100000Block01280_01312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01280 screenExample100000Boundary01312 screenExample100000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1280 screenExample100000Rows01280_01312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01312_01344 : List CellEndpoint := [
  ⟨4277893,4516759⟩,
  ⟨4277554,4516436⟩,
  ⟨4277215,4516113⟩,
  ⟨4276876,4515791⟩,
  ⟨4276538,4515469⟩,
  ⟨4276200,4515147⟩,
  ⟨4275862,4514825⟩,
  ⟨4275524,4514504⟩,
  ⟨4275187,4514182⟩,
  ⟨4274850,4513861⟩,
  ⟨4274513,4513541⟩,
  ⟨4274176,4513220⟩,
  ⟨4273840,4512900⟩,
  ⟨4273503,4512579⟩,
  ⟨4273167,4512260⟩,
  ⟨4272831,4511940⟩,
  ⟨4272496,4511620⟩,
  ⟨4272161,4511301⟩,
  ⟨4271825,4510982⟩,
  ⟨4271491,4510663⟩,
  ⟨4271156,4510345⟩,
  ⟨4270821,4510026⟩,
  ⟨4270487,4509708⟩,
  ⟨4270153,4509390⟩,
  ⟨4269819,4509072⟩,
  ⟨4269486,4508755⟩,
  ⟨4269153,4508437⟩,
  ⟨4268820,4508120⟩,
  ⟨4268487,4507804⟩,
  ⟨4268154,4507487⟩,
  ⟨4267822,4507170⟩,
  ⟨4267489,4506854⟩
]

theorem screenExample100000Block01312_01344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01312 screenExample100000Boundary01344 screenExample100000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1312 screenExample100000Rows01312_01344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01344_01376 : List CellEndpoint := [
  ⟨4267157,4506538⟩,
  ⟨4266826,4506222⟩,
  ⟨4266494,4505907⟩,
  ⟨4266163,4505591⟩,
  ⟨4265832,4505276⟩,
  ⟨4265501,4504961⟩,
  ⟨4265170,4504647⟩,
  ⟨4264840,4504332⟩,
  ⟨4264510,4504018⟩,
  ⟨4264180,4503704⟩,
  ⟨4263850,4503390⟩,
  ⟨4263521,4503076⟩,
  ⟨4263191,4502763⟩,
  ⟨4262862,4502449⟩,
  ⟨4262533,4502136⟩,
  ⟨4262205,4501824⟩,
  ⟨4261876,4501511⟩,
  ⟨4261548,4501199⟩,
  ⟨4261220,4500886⟩,
  ⟨4260892,4500574⟩,
  ⟨4260565,4500263⟩,
  ⟨4260237,4499951⟩,
  ⟨4259910,4499640⟩,
  ⟨4259583,4499329⟩,
  ⟨4259257,4499018⟩,
  ⟨4258930,4498707⟩,
  ⟨4258604,4498396⟩,
  ⟨4258278,4498086⟩,
  ⟨4257952,4497776⟩,
  ⟨4257626,4497466⟩,
  ⟨4257301,4497156⟩,
  ⟨4256976,4496847⟩
]

theorem screenExample100000Block01344_01376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01344 screenExample100000Boundary01376 screenExample100000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1344 screenExample100000Rows01344_01376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01376_01408 : List CellEndpoint := [
  ⟨4256651,4496538⟩,
  ⟨4256326,4496228⟩,
  ⟨4256002,4495920⟩,
  ⟨4255677,4495611⟩,
  ⟨4255353,4495302⟩,
  ⟨4255029,4494994⟩,
  ⟨4254705,4494686⟩,
  ⟨4254382,4494378⟩,
  ⟨4254059,4494071⟩,
  ⟨4253736,4493763⟩,
  ⟨4253413,4493456⟩,
  ⟨4253090,4493149⟩,
  ⟨4252768,4492842⟩,
  ⟨4252445,4492535⟩,
  ⟨4252123,4492229⟩,
  ⟨4251802,4491923⟩,
  ⟨4251480,4491617⟩,
  ⟨4251159,4491311⟩,
  ⟨4250837,4491005⟩,
  ⟨4250517,4490700⟩,
  ⟨4250196,4490394⟩,
  ⟨4249875,4490089⟩,
  ⟨4249555,4489785⟩,
  ⟨4249235,4489480⟩,
  ⟨4248915,4489175⟩,
  ⟨4248595,4488871⟩,
  ⟨4248276,4488567⟩,
  ⟨4247956,4488263⟩,
  ⟨4247637,4487960⟩,
  ⟨4247318,4487656⟩,
  ⟨4246999,4487353⟩,
  ⟨4246681,4487050⟩
]

theorem screenExample100000Block01376_01408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01376 screenExample100000Boundary01408 screenExample100000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1376 screenExample100000Rows01376_01408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01408_01440 : List CellEndpoint := [
  ⟨4246363,4486747⟩,
  ⟨4246045,4486444⟩,
  ⟨4245727,4486142⟩,
  ⟨4245409,4485840⟩,
  ⟨4245092,4485538⟩,
  ⟨4244774,4485236⟩,
  ⟨4244457,4484934⟩,
  ⟨4244140,4484632⟩,
  ⟨4243824,4484331⟩,
  ⟨4243507,4484030⟩,
  ⟨4243191,4483729⟩,
  ⟨4242875,4483428⟩,
  ⟨4242559,4483128⟩,
  ⟨4242243,4482828⟩,
  ⟨4241928,4482527⟩,
  ⟨4241613,4482227⟩,
  ⟨4241298,4481928⟩,
  ⟨4240983,4481628⟩,
  ⟨4240668,4481329⟩,
  ⟨4240354,4481030⟩,
  ⟨4240039,4480731⟩,
  ⟨4239725,4480432⟩,
  ⟨4239411,4480133⟩,
  ⟨4239098,4479835⟩,
  ⟨4238784,4479537⟩,
  ⟨4238471,4479238⟩,
  ⟨4238158,4478941⟩,
  ⟨4237845,4478643⟩,
  ⟨4237532,4478346⟩,
  ⟨4237220,4478048⟩,
  ⟨4236908,4477751⟩,
  ⟨4236595,4477454⟩
]

theorem screenExample100000Block01408_01440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01408 screenExample100000Boundary01440 screenExample100000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1408 screenExample100000Rows01408_01440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01440_01472 : List CellEndpoint := [
  ⟨4236284,4477158⟩,
  ⟨4235972,4476861⟩,
  ⟨4235660,4476565⟩,
  ⟨4235349,4476269⟩,
  ⟨4235038,4475973⟩,
  ⟨4234727,4475677⟩,
  ⟨4234416,4475381⟩,
  ⟨4234106,4475086⟩,
  ⟨4233795,4474791⟩,
  ⟨4233485,4474496⟩,
  ⟨4233175,4474201⟩,
  ⟨4232866,4473906⟩,
  ⟨4232556,4473612⟩,
  ⟨4232247,4473317⟩,
  ⟨4231937,4473023⟩,
  ⟨4231628,4472729⟩,
  ⟨4231320,4472435⟩,
  ⟨4231011,4472142⟩,
  ⟨4230703,4471849⟩,
  ⟨4230394,4471555⟩,
  ⟨4230086,4471262⟩,
  ⟨4229779,4470970⟩,
  ⟨4229471,4470677⟩,
  ⟨4229163,4470384⟩,
  ⟨4228856,4470092⟩,
  ⟨4228549,4469800⟩,
  ⟨4228242,4469508⟩,
  ⟨4227935,4469216⟩,
  ⟨4227629,4468925⟩,
  ⟨4227323,4468634⟩,
  ⟨4227016,4468342⟩,
  ⟨4226710,4468051⟩
]

theorem screenExample100000Block01440_01472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01440 screenExample100000Boundary01472 screenExample100000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1440 screenExample100000Rows01440_01472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01472_01504 : List CellEndpoint := [
  ⟨4226405,4467761⟩,
  ⟨4226099,4467470⟩,
  ⟨4225794,4467179⟩,
  ⟨4225489,4466889⟩,
  ⟨4225184,4466599⟩,
  ⟨4224879,4466309⟩,
  ⟨4224574,4466019⟩,
  ⟨4224270,4465730⟩,
  ⟨4223965,4465440⟩,
  ⟨4223661,4465151⟩,
  ⟨4223357,4464862⟩,
  ⟨4223054,4464573⟩,
  ⟨4222750,4464285⟩,
  ⟨4222447,4463996⟩,
  ⟨4222144,4463708⟩,
  ⟨4221841,4463420⟩,
  ⟨4221538,4463132⟩,
  ⟨4221235,4462844⟩,
  ⟨4220933,4462556⟩,
  ⟨4220630,4462269⟩,
  ⟨4220328,4461982⟩,
  ⟨4220026,4461694⟩,
  ⟨4219725,4461408⟩,
  ⟨4219423,4461121⟩,
  ⟨4219122,4460834⟩,
  ⟨4218821,4460548⟩,
  ⟨4218520,4460262⟩,
  ⟨4218219,4459976⟩,
  ⟨4217918,4459690⟩,
  ⟨4217618,4459404⟩,
  ⟨4217318,4459119⟩,
  ⟨4217018,4458833⟩
]

theorem screenExample100000Block01472_01504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01472 screenExample100000Boundary01504 screenExample100000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1472 screenExample100000Rows01472_01504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01504_01536 : List CellEndpoint := [
  ⟨4216718,4458548⟩,
  ⟨4216418,4458263⟩,
  ⟨4216118,4457978⟩,
  ⟨4215819,4457694⟩,
  ⟨4215520,4457409⟩,
  ⟨4215221,4457125⟩,
  ⟨4214922,4456841⟩,
  ⟨4214624,4456557⟩,
  ⟨4214325,4456273⟩,
  ⟨4214027,4455989⟩,
  ⟨4213729,4455706⟩,
  ⟨4213431,4455422⟩,
  ⟨4213133,4455139⟩,
  ⟨4212835,4454856⟩,
  ⟨4212538,4454574⟩,
  ⟨4212241,4454291⟩,
  ⟨4211944,4454009⟩,
  ⟨4211647,4453726⟩,
  ⟨4211350,4453444⟩,
  ⟨4211054,4453162⟩,
  ⟨4210757,4452881⟩,
  ⟨4210461,4452599⟩,
  ⟨4210165,4452318⟩,
  ⟨4209869,4452036⟩,
  ⟨4209574,4451755⟩,
  ⟨4209278,4451474⟩,
  ⟨4208983,4451193⟩,
  ⟨4208688,4450913⟩,
  ⟨4208393,4450632⟩,
  ⟨4208098,4450352⟩,
  ⟨4207804,4450072⟩,
  ⟨4207509,4449792⟩
]

theorem screenExample100000Block01504_01536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01504 screenExample100000Boundary01536 screenExample100000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1504 screenExample100000Rows01504_01536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01280_01344 : List CellEndpoint := screenExample100000Rows01280_01312++screenExample100000Rows01312_01344
theorem screenExample100000Block01280_01344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01280 screenExample100000Boundary01344 screenExample100000Rows01280_01344 :=
  screenExample100000Block01280_01312.append screenExample100000Block01312_01344

def screenExample100000Rows01344_01408 : List CellEndpoint := screenExample100000Rows01344_01376++screenExample100000Rows01376_01408
theorem screenExample100000Block01344_01408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01344 screenExample100000Boundary01408 screenExample100000Rows01344_01408 :=
  screenExample100000Block01344_01376.append screenExample100000Block01376_01408

def screenExample100000Rows01280_01408 : List CellEndpoint := screenExample100000Rows01280_01344++screenExample100000Rows01344_01408
theorem screenExample100000Block01280_01408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01280 screenExample100000Boundary01408 screenExample100000Rows01280_01408 :=
  screenExample100000Block01280_01344.append screenExample100000Block01344_01408

def screenExample100000Rows01408_01472 : List CellEndpoint := screenExample100000Rows01408_01440++screenExample100000Rows01440_01472
theorem screenExample100000Block01408_01472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01408 screenExample100000Boundary01472 screenExample100000Rows01408_01472 :=
  screenExample100000Block01408_01440.append screenExample100000Block01440_01472

def screenExample100000Rows01472_01536 : List CellEndpoint := screenExample100000Rows01472_01504++screenExample100000Rows01504_01536
theorem screenExample100000Block01472_01536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01472 screenExample100000Boundary01536 screenExample100000Rows01472_01536 :=
  screenExample100000Block01472_01504.append screenExample100000Block01504_01536

def screenExample100000Rows01408_01536 : List CellEndpoint := screenExample100000Rows01408_01472++screenExample100000Rows01472_01536
theorem screenExample100000Block01408_01536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01408 screenExample100000Boundary01536 screenExample100000Rows01408_01536 :=
  screenExample100000Block01408_01472.append screenExample100000Block01472_01536

def screenExample100000Rows01280_01536 : List CellEndpoint := screenExample100000Rows01280_01408++screenExample100000Rows01408_01536
theorem screenExample100000Block01280_01536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01280 screenExample100000Boundary01536 screenExample100000Rows01280_01536 :=
  screenExample100000Block01280_01408.append screenExample100000Block01408_01536

end V8.RealModel.ScreenGrid
