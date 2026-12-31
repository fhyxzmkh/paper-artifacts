import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows02560_02592 : List CellEndpoint := [
  ⟨4212166,4454105⟩,
  ⟨4211989,4453937⟩,
  ⟨4211813,4453770⟩,
  ⟨4211637,4453602⟩,
  ⟨4211461,4453435⟩,
  ⟨4211285,4453267⟩,
  ⟨4211109,4453100⟩,
  ⟨4210933,4452933⟩,
  ⟨4210757,4452766⟩,
  ⟨4210581,4452598⟩,
  ⟨4210405,4452431⟩,
  ⟨4210230,4452264⟩,
  ⟨4210054,4452097⟩,
  ⟨4209878,4451931⟩,
  ⟨4209703,4451764⟩,
  ⟨4209527,4451597⟩,
  ⟨4209352,4451430⟩,
  ⟨4209177,4451264⟩,
  ⟨4209001,4451097⟩,
  ⟨4208826,4450930⟩,
  ⟨4208651,4450764⟩,
  ⟨4208476,4450597⟩,
  ⟨4208301,4450431⟩,
  ⟨4208126,4450265⟩,
  ⟨4207951,4450099⟩,
  ⟨4207776,4449932⟩,
  ⟨4207601,4449766⟩,
  ⟨4207427,4449600⟩,
  ⟨4207252,4449434⟩,
  ⟨4207077,4449268⟩,
  ⟨4206903,4449102⟩,
  ⟨4206728,4448936⟩
]

theorem screenA268900Block02560_02592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02560 screenA268900Boundary02592 screenA268900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2560 screenA268900Rows02560_02592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02592_02624 : List CellEndpoint := [
  ⟨4206554,4448771⟩,
  ⟨4206380,4448605⟩,
  ⟨4206205,4448439⟩,
  ⟨4206031,4448274⟩,
  ⟨4205857,4448108⟩,
  ⟨4205683,4447943⟩,
  ⟨4205509,4447777⟩,
  ⟨4205335,4447612⟩,
  ⟨4205161,4447446⟩,
  ⟨4204987,4447281⟩,
  ⟨4204813,4447116⟩,
  ⟨4204639,4446951⟩,
  ⟨4204466,4446786⟩,
  ⟨4204292,4446621⟩,
  ⟨4204118,4446456⟩,
  ⟨4203945,4446291⟩,
  ⟨4203771,4446126⟩,
  ⟨4203598,4445961⟩,
  ⟨4203425,4445796⟩,
  ⟨4203251,4445632⟩,
  ⟨4203078,4445467⟩,
  ⟨4202905,4445303⟩,
  ⟨4202732,4445138⟩,
  ⟨4202559,4444974⟩,
  ⟨4202386,4444809⟩,
  ⟨4202213,4444645⟩,
  ⟨4202040,4444481⟩,
  ⟨4201867,4444316⟩,
  ⟨4201695,4444152⟩,
  ⟨4201522,4443988⟩,
  ⟨4201349,4443824⟩,
  ⟨4201177,4443660⟩
]

theorem screenA268900Block02592_02624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02592 screenA268900Boundary02624 screenA268900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2592 screenA268900Rows02592_02624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02624_02656 : List CellEndpoint := [
  ⟨4201004,4443496⟩,
  ⟨4200832,4443332⟩,
  ⟨4200659,4443168⟩,
  ⟨4200487,4443005⟩,
  ⟨4200315,4442841⟩,
  ⟨4200143,4442677⟩,
  ⟨4199971,4442514⟩,
  ⟨4199798,4442350⟩,
  ⟨4199626,4442187⟩,
  ⟨4199454,4442023⟩,
  ⟨4199283,4441860⟩,
  ⟨4199111,4441696⟩,
  ⟨4198939,4441533⟩,
  ⟨4198767,4441370⟩,
  ⟨4198595,4441207⟩,
  ⟨4198424,4441044⟩,
  ⟨4198252,4440881⟩,
  ⟨4198081,4440718⟩,
  ⟨4197909,4440555⟩,
  ⟨4197738,4440392⟩,
  ⟨4197567,4440229⟩,
  ⟨4197395,4440066⟩,
  ⟨4197224,4439904⟩,
  ⟨4197053,4439741⟩,
  ⟨4196882,4439578⟩,
  ⟨4196711,4439416⟩,
  ⟨4196540,4439253⟩,
  ⟨4196369,4439091⟩,
  ⟨4196198,4438929⟩,
  ⟨4196027,4438766⟩,
  ⟨4195857,4438604⟩,
  ⟨4195686,4438442⟩
]

theorem screenA268900Block02624_02656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02624 screenA268900Boundary02656 screenA268900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2624 screenA268900Rows02624_02656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02656_02688 : List CellEndpoint := [
  ⟨4195515,4438280⟩,
  ⟨4195345,4438118⟩,
  ⟨4195174,4437956⟩,
  ⟨4195004,4437794⟩,
  ⟨4194833,4437632⟩,
  ⟨4194663,4437470⟩,
  ⟨4194493,4437308⟩,
  ⟨4194323,4437146⟩,
  ⟨4194152,4436985⟩,
  ⟨4193982,4436823⟩,
  ⟨4193812,4436661⟩,
  ⟨4193642,4436500⟩,
  ⟨4193472,4436338⟩,
  ⟨4193302,4436177⟩,
  ⟨4193133,4436016⟩,
  ⟨4192963,4435854⟩,
  ⟨4192793,4435693⟩,
  ⟨4192623,4435532⟩,
  ⟨4192454,4435371⟩,
  ⟨4192284,4435210⟩,
  ⟨4192115,4435049⟩,
  ⟨4191945,4434888⟩,
  ⟨4191776,4434727⟩,
  ⟨4191607,4434566⟩,
  ⟨4191438,4434405⟩,
  ⟨4191268,4434244⟩,
  ⟨4191099,4434084⟩,
  ⟨4190930,4433923⟩,
  ⟨4190761,4433762⟩,
  ⟨4190592,4433602⟩,
  ⟨4190423,4433441⟩,
  ⟨4190254,4433281⟩
]

theorem screenA268900Block02656_02688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02656 screenA268900Boundary02688 screenA268900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2656 screenA268900Rows02656_02688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02688_02720 : List CellEndpoint := [
  ⟨4190086,4433120⟩,
  ⟨4189917,4432960⟩,
  ⟨4189748,4432800⟩,
  ⟨4189580,4432640⟩,
  ⟨4189411,4432479⟩,
  ⟨4189243,4432319⟩,
  ⟨4189074,4432159⟩,
  ⟨4188906,4431999⟩,
  ⟨4188737,4431839⟩,
  ⟨4188569,4431679⟩,
  ⟨4188401,4431520⟩,
  ⟨4188233,4431360⟩,
  ⟨4188065,4431200⟩,
  ⟨4187896,4431040⟩,
  ⟨4187728,4430881⟩,
  ⟨4187560,4430721⟩,
  ⟨4187393,4430562⟩,
  ⟨4187225,4430402⟩,
  ⟨4187057,4430243⟩,
  ⟨4186889,4430084⟩,
  ⟨4186722,4429924⟩,
  ⟨4186554,4429765⟩,
  ⟨4186386,4429606⟩,
  ⟨4186219,4429447⟩,
  ⟨4186051,4429288⟩,
  ⟨4185884,4429129⟩,
  ⟨4185717,4428970⟩,
  ⟨4185549,4428811⟩,
  ⟨4185382,4428652⟩,
  ⟨4185215,4428493⟩,
  ⟨4185048,4428334⟩,
  ⟨4184881,4428175⟩
]

theorem screenA268900Block02688_02720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02688 screenA268900Boundary02720 screenA268900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2688 screenA268900Rows02688_02720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02720_02752 : List CellEndpoint := [
  ⟨4184714,4428017⟩,
  ⟨4184547,4427858⟩,
  ⟨4184380,4427700⟩,
  ⟨4184213,4427541⟩,
  ⟨4184046,4427383⟩,
  ⟨4183880,4427224⟩,
  ⟨4183713,4427066⟩,
  ⟨4183546,4426908⟩,
  ⟨4183380,4426749⟩,
  ⟨4183213,4426591⟩,
  ⟨4183047,4426433⟩,
  ⟨4182881,4426275⟩,
  ⟨4182714,4426117⟩,
  ⟨4182548,4425959⟩,
  ⟨4182382,4425801⟩,
  ⟨4182215,4425643⟩,
  ⟨4182049,4425485⟩,
  ⟨4181883,4425328⟩,
  ⟨4181717,4425170⟩,
  ⟨4181551,4425012⟩,
  ⟨4181385,4424855⟩,
  ⟨4181220,4424697⟩,
  ⟨4181054,4424540⟩,
  ⟨4180888,4424382⟩,
  ⟨4180722,4424225⟩,
  ⟨4180557,4424067⟩,
  ⟨4180391,4423910⟩,
  ⟨4180226,4423753⟩,
  ⟨4180060,4423596⟩,
  ⟨4179895,4423439⟩,
  ⟨4179729,4423281⟩,
  ⟨4179564,4423124⟩
]

theorem screenA268900Block02720_02752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02720 screenA268900Boundary02752 screenA268900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2720 screenA268900Rows02720_02752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02752_02784 : List CellEndpoint := [
  ⟨4179399,4422967⟩,
  ⟨4179234,4422811⟩,
  ⟨4179068,4422654⟩,
  ⟨4178903,4422497⟩,
  ⟨4178738,4422340⟩,
  ⟨4178573,4422183⟩,
  ⟨4178408,4422027⟩,
  ⟨4178244,4421870⟩,
  ⟨4178079,4421714⟩,
  ⟨4177914,4421557⟩,
  ⟨4177749,4421401⟩,
  ⟨4177585,4421244⟩,
  ⟨4177420,4421088⟩,
  ⟨4177255,4420931⟩,
  ⟨4177091,4420775⟩,
  ⟨4176926,4420619⟩,
  ⟨4176762,4420463⟩,
  ⟨4176598,4420307⟩,
  ⟨4176433,4420151⟩,
  ⟨4176269,4419995⟩,
  ⟨4176105,4419839⟩,
  ⟨4175941,4419683⟩,
  ⟨4175777,4419527⟩,
  ⟨4175613,4419371⟩,
  ⟨4175449,4419215⟩,
  ⟨4175285,4419060⟩,
  ⟨4175121,4418904⟩,
  ⟨4174957,4418749⟩,
  ⟨4174794,4418593⟩,
  ⟨4174630,4418438⟩,
  ⟨4174466,4418282⟩,
  ⟨4174303,4418127⟩
]

theorem screenA268900Block02752_02784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02752 screenA268900Boundary02784 screenA268900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2752 screenA268900Rows02752_02784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02784_02816 : List CellEndpoint := [
  ⟨4174139,4417971⟩,
  ⟨4173976,4417816⟩,
  ⟨4173812,4417661⟩,
  ⟨4173649,4417506⟩,
  ⟨4173485,4417351⟩,
  ⟨4173322,4417195⟩,
  ⟨4173159,4417040⟩,
  ⟨4172996,4416885⟩,
  ⟨4172833,4416730⟩,
  ⟨4172670,4416576⟩,
  ⟨4172507,4416421⟩,
  ⟨4172344,4416266⟩,
  ⟨4172181,4416111⟩,
  ⟨4172018,4415957⟩,
  ⟨4171855,4415802⟩,
  ⟨4171692,4415647⟩,
  ⟨4171530,4415493⟩,
  ⟨4171367,4415338⟩,
  ⟨4171204,4415184⟩,
  ⟨4171042,4415030⟩,
  ⟨4170879,4414875⟩,
  ⟨4170717,4414721⟩,
  ⟨4170555,4414567⟩,
  ⟨4170392,4414413⟩,
  ⟨4170230,4414258⟩,
  ⟨4170068,4414104⟩,
  ⟨4169905,4413950⟩,
  ⟨4169743,4413796⟩,
  ⟨4169581,4413642⟩,
  ⟨4169419,4413489⟩,
  ⟨4169257,4413335⟩,
  ⟨4169095,4413181⟩
]

theorem screenA268900Block02784_02816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02784 screenA268900Boundary02816 screenA268900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2784 screenA268900Rows02784_02816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02560_02624 : List CellEndpoint := screenA268900Rows02560_02592++screenA268900Rows02592_02624
theorem screenA268900Block02560_02624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02560 screenA268900Boundary02624 screenA268900Rows02560_02624 :=
  screenA268900Block02560_02592.append screenA268900Block02592_02624

def screenA268900Rows02624_02688 : List CellEndpoint := screenA268900Rows02624_02656++screenA268900Rows02656_02688
theorem screenA268900Block02624_02688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02624 screenA268900Boundary02688 screenA268900Rows02624_02688 :=
  screenA268900Block02624_02656.append screenA268900Block02656_02688

def screenA268900Rows02560_02688 : List CellEndpoint := screenA268900Rows02560_02624++screenA268900Rows02624_02688
theorem screenA268900Block02560_02688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02560 screenA268900Boundary02688 screenA268900Rows02560_02688 :=
  screenA268900Block02560_02624.append screenA268900Block02624_02688

def screenA268900Rows02688_02752 : List CellEndpoint := screenA268900Rows02688_02720++screenA268900Rows02720_02752
theorem screenA268900Block02688_02752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02688 screenA268900Boundary02752 screenA268900Rows02688_02752 :=
  screenA268900Block02688_02720.append screenA268900Block02720_02752

def screenA268900Rows02752_02816 : List CellEndpoint := screenA268900Rows02752_02784++screenA268900Rows02784_02816
theorem screenA268900Block02752_02816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02752 screenA268900Boundary02816 screenA268900Rows02752_02816 :=
  screenA268900Block02752_02784.append screenA268900Block02784_02816

def screenA268900Rows02688_02816 : List CellEndpoint := screenA268900Rows02688_02752++screenA268900Rows02752_02816
theorem screenA268900Block02688_02816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02688 screenA268900Boundary02816 screenA268900Rows02688_02816 :=
  screenA268900Block02688_02752.append screenA268900Block02752_02816

def screenA268900Rows02560_02816 : List CellEndpoint := screenA268900Rows02560_02688++screenA268900Rows02688_02816
theorem screenA268900Block02560_02816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02560 screenA268900Boundary02816 screenA268900Rows02560_02816 :=
  screenA268900Block02560_02688.append screenA268900Block02688_02816

end V8.RealModel.ScreenGrid
