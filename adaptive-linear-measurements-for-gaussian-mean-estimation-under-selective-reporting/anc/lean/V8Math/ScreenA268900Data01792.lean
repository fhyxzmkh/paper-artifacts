import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows01792_01824 : List CellEndpoint := [
  ⟨4370470,4604834⟩,
  ⟨4370227,4604602⟩,
  ⟨4369984,4604370⟩,
  ⟨4369740,4604138⟩,
  ⟨4369497,4603906⟩,
  ⟨4369254,4603674⟩,
  ⟨4369011,4603442⟩,
  ⟨4368769,4603211⟩,
  ⟨4368526,4602980⟩,
  ⟨4368283,4602748⟩,
  ⟨4368041,4602517⟩,
  ⟨4367799,4602286⟩,
  ⟨4367557,4602055⟩,
  ⟨4367315,4601824⟩,
  ⟨4367073,4601594⟩,
  ⟨4366831,4601363⟩,
  ⟨4366589,4601133⟩,
  ⟨4366348,4600902⟩,
  ⟨4366106,4600672⟩,
  ⟨4365865,4600442⟩,
  ⟨4365624,4600212⟩,
  ⟨4365383,4599982⟩,
  ⟨4365142,4599753⟩,
  ⟨4364901,4599523⟩,
  ⟨4364660,4599293⟩,
  ⟨4364420,4599064⟩,
  ⟨4364179,4598835⟩,
  ⟨4363939,4598606⟩,
  ⟨4363699,4598377⟩,
  ⟨4363459,4598148⟩,
  ⟨4363219,4597919⟩,
  ⟨4362979,4597690⟩
]

theorem screenA268900Block01792_01824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01792 screenA268900Boundary01824 screenA268900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1792 screenA268900Rows01792_01824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01824_01856 : List CellEndpoint := [
  ⟨4362739,4597462⟩,
  ⟨4362500,4597233⟩,
  ⟨4362260,4597005⟩,
  ⟨4362021,4596776⟩,
  ⟨4361782,4596548⟩,
  ⟨4361542,4596320⟩,
  ⟨4361303,4596092⟩,
  ⟨4361065,4595865⟩,
  ⟨4360826,4595637⟩,
  ⟨4360587,4595409⟩,
  ⟨4360349,4595182⟩,
  ⟨4360110,4594955⟩,
  ⟨4359872,4594727⟩,
  ⟨4359634,4594500⟩,
  ⟨4359396,4594273⟩,
  ⟨4359158,4594046⟩,
  ⟨4358920,4593820⟩,
  ⟨4358682,4593593⟩,
  ⟨4358444,4593367⟩,
  ⟨4358207,4593140⟩,
  ⟨4357970,4592914⟩,
  ⟨4357732,4592688⟩,
  ⟨4357495,4592462⟩,
  ⟨4357258,4592236⟩,
  ⟨4357021,4592010⟩,
  ⟨4356785,4591784⟩,
  ⟨4356548,4591558⟩,
  ⟨4356311,4591333⟩,
  ⟨4356075,4591107⟩,
  ⟨4355839,4590882⟩,
  ⟨4355602,4590657⟩,
  ⟨4355366,4590432⟩
]

theorem screenA268900Block01824_01856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01824 screenA268900Boundary01856 screenA268900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1824 screenA268900Rows01824_01856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01856_01888 : List CellEndpoint := [
  ⟨4355130,4590207⟩,
  ⟨4354894,4589982⟩,
  ⟨4354659,4589757⟩,
  ⟨4354423,4589533⟩,
  ⟨4354188,4589308⟩,
  ⟨4353952,4589084⟩,
  ⟨4353717,4588859⟩,
  ⟨4353482,4588635⟩,
  ⟨4353247,4588411⟩,
  ⟨4353012,4588187⟩,
  ⟨4352777,4587963⟩,
  ⟨4352542,4587739⟩,
  ⟨4352308,4587516⟩,
  ⟨4352073,4587292⟩,
  ⟨4351839,4587069⟩,
  ⟨4351604,4586845⟩,
  ⟨4351370,4586622⟩,
  ⟨4351136,4586399⟩,
  ⟨4350902,4586176⟩,
  ⟨4350669,4585953⟩,
  ⟨4350435,4585731⟩,
  ⟨4350201,4585508⟩,
  ⟨4349968,4585285⟩,
  ⟨4349735,4585063⟩,
  ⟨4349501,4584841⟩,
  ⟨4349268,4584618⟩,
  ⟨4349035,4584396⟩,
  ⟨4348802,4584174⟩,
  ⟨4348569,4583952⟩,
  ⟨4348337,4583730⟩,
  ⟨4348104,4583509⟩,
  ⟨4347872,4583287⟩
]

theorem screenA268900Block01856_01888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01856 screenA268900Boundary01888 screenA268900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1856 screenA268900Rows01856_01888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01888_01920 : List CellEndpoint := [
  ⟨4347639,4583066⟩,
  ⟨4347407,4582844⟩,
  ⟨4347175,4582623⟩,
  ⟨4346943,4582402⟩,
  ⟨4346711,4582181⟩,
  ⟨4346479,4581960⟩,
  ⟨4346248,4581739⟩,
  ⟨4346016,4581518⟩,
  ⟨4345785,4581298⟩,
  ⟨4345553,4581077⟩,
  ⟨4345322,4580857⟩,
  ⟨4345091,4580637⟩,
  ⟨4344860,4580416⟩,
  ⟨4344629,4580196⟩,
  ⟨4344398,4579976⟩,
  ⟨4344168,4579756⟩,
  ⟨4343937,4579537⟩,
  ⟨4343707,4579317⟩,
  ⟨4343476,4579097⟩,
  ⟨4343246,4578878⟩,
  ⟨4343016,4578659⟩,
  ⟨4342786,4578439⟩,
  ⟨4342556,4578220⟩,
  ⟨4342326,4578001⟩,
  ⟨4342096,4577782⟩,
  ⟨4341867,4577563⟩,
  ⟨4341637,4577345⟩,
  ⟨4341408,4577126⟩,
  ⟨4341179,4576908⟩,
  ⟨4340950,4576689⟩,
  ⟨4340721,4576471⟩,
  ⟨4340492,4576253⟩
]

theorem screenA268900Block01888_01920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01888 screenA268900Boundary01920 screenA268900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1888 screenA268900Rows01888_01920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01920_01952 : List CellEndpoint := [
  ⟨4340263,4576035⟩,
  ⟨4340034,4575817⟩,
  ⟨4339806,4575599⟩,
  ⟨4339577,4575381⟩,
  ⟨4339349,4575163⟩,
  ⟨4339120,4574946⟩,
  ⟨4338892,4574728⟩,
  ⟨4338664,4574511⟩,
  ⟨4338436,4574294⟩,
  ⟨4338208,4574077⟩,
  ⟨4337981,4573859⟩,
  ⟨4337753,4573643⟩,
  ⟨4337525,4573426⟩,
  ⟨4337298,4573209⟩,
  ⟨4337071,4572992⟩,
  ⟨4336843,4572776⟩,
  ⟨4336616,4572559⟩,
  ⟨4336389,4572343⟩,
  ⟨4336162,4572127⟩,
  ⟨4335936,4571911⟩,
  ⟨4335709,4571695⟩,
  ⟨4335482,4571479⟩,
  ⟨4335256,4571263⟩,
  ⟨4335030,4571047⟩,
  ⟨4334803,4570831⟩,
  ⟨4334577,4570616⟩,
  ⟨4334351,4570401⟩,
  ⟨4334125,4570185⟩,
  ⟨4333899,4569970⟩,
  ⟨4333674,4569755⟩,
  ⟨4333448,4569540⟩,
  ⟨4333222,4569325⟩
]

theorem screenA268900Block01920_01952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01920 screenA268900Boundary01952 screenA268900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1920 screenA268900Rows01920_01952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01952_01984 : List CellEndpoint := [
  ⟨4332997,4569110⟩,
  ⟨4332772,4568895⟩,
  ⟨4332546,4568681⟩,
  ⟨4332321,4568466⟩,
  ⟨4332096,4568252⟩,
  ⟨4331871,4568038⟩,
  ⟨4331647,4567823⟩,
  ⟨4331422,4567609⟩,
  ⟨4331197,4567395⟩,
  ⟨4330973,4567181⟩,
  ⟨4330749,4566967⟩,
  ⟨4330524,4566754⟩,
  ⟨4330300,4566540⟩,
  ⟨4330076,4566327⟩,
  ⟨4329852,4566113⟩,
  ⟨4329628,4565900⟩,
  ⟨4329404,4565687⟩,
  ⟨4329181,4565474⟩,
  ⟨4328957,4565261⟩,
  ⟨4328734,4565048⟩,
  ⟨4328510,4564835⟩,
  ⟨4328287,4564622⟩,
  ⟨4328064,4564410⟩,
  ⟨4327841,4564197⟩,
  ⟨4327618,4563985⟩,
  ⟨4327395,4563772⟩,
  ⟨4327173,4563560⟩,
  ⟨4326950,4563348⟩,
  ⟨4326727,4563136⟩,
  ⟨4326505,4562924⟩,
  ⟨4326283,4562712⟩,
  ⟨4326060,4562500⟩
]

theorem screenA268900Block01952_01984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01952 screenA268900Boundary01984 screenA268900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1952 screenA268900Rows01952_01984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01984_02016 : List CellEndpoint := [
  ⟨4325838,4562289⟩,
  ⟨4325616,4562077⟩,
  ⟨4325394,4561866⟩,
  ⟨4325173,4561654⟩,
  ⟨4324951,4561443⟩,
  ⟨4324729,4561232⟩,
  ⟨4324508,4561021⟩,
  ⟨4324286,4560810⟩,
  ⟨4324065,4560599⟩,
  ⟨4323844,4560388⟩,
  ⟨4323623,4560178⟩,
  ⟨4323402,4559967⟩,
  ⟨4323181,4559757⟩,
  ⟨4322960,4559546⟩,
  ⟨4322739,4559336⟩,
  ⟨4322519,4559126⟩,
  ⟨4322298,4558916⟩,
  ⟨4322078,4558706⟩,
  ⟨4321857,4558496⟩,
  ⟨4321637,4558286⟩,
  ⟨4321417,4558076⟩,
  ⟨4321197,4557867⟩,
  ⟨4320977,4557657⟩,
  ⟨4320757,4557448⟩,
  ⟨4320538,4557238⟩,
  ⟨4320318,4557029⟩,
  ⟨4320098,4556820⟩,
  ⟨4319879,4556611⟩,
  ⟨4319660,4556402⟩,
  ⟨4319441,4556193⟩,
  ⟨4319221,4555984⟩,
  ⟨4319002,4555776⟩
]

theorem screenA268900Block01984_02016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01984 screenA268900Boundary02016 screenA268900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 1984 screenA268900Rows01984_02016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02016_02048 : List CellEndpoint := [
  ⟨4318783,4555567⟩,
  ⟨4318565,4555359⟩,
  ⟨4318346,4555150⟩,
  ⟨4318127,4554942⟩,
  ⟨4317909,4554734⟩,
  ⟨4317690,4554526⟩,
  ⟨4317472,4554318⟩,
  ⟨4317254,4554110⟩,
  ⟨4317036,4553902⟩,
  ⟨4316818,4553694⟩,
  ⟨4316600,4553487⟩,
  ⟨4316382,4553279⟩,
  ⟨4316164,4553072⟩,
  ⟨4315946,4552865⟩,
  ⟨4315729,4552657⟩,
  ⟨4315511,4552450⟩,
  ⟨4315294,4552243⟩,
  ⟨4315077,4552036⟩,
  ⟨4314860,4551829⟩,
  ⟨4314643,4551622⟩,
  ⟨4314426,4551416⟩,
  ⟨4314209,4551209⟩,
  ⟨4313992,4551003⟩,
  ⟨4313775,4550796⟩,
  ⟨4313559,4550590⟩,
  ⟨4313342,4550384⟩,
  ⟨4313126,4550178⟩,
  ⟨4312909,4549972⟩,
  ⟨4312693,4549766⟩,
  ⟨4312477,4549560⟩,
  ⟨4312261,4549354⟩,
  ⟨4312045,4549148⟩
]

theorem screenA268900Block02016_02048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02016 screenA268900Boundary02048 screenA268900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2016 screenA268900Rows02016_02048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows01792_01856 : List CellEndpoint := screenA268900Rows01792_01824++screenA268900Rows01824_01856
theorem screenA268900Block01792_01856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01792 screenA268900Boundary01856 screenA268900Rows01792_01856 :=
  screenA268900Block01792_01824.append screenA268900Block01824_01856

def screenA268900Rows01856_01920 : List CellEndpoint := screenA268900Rows01856_01888++screenA268900Rows01888_01920
theorem screenA268900Block01856_01920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01856 screenA268900Boundary01920 screenA268900Rows01856_01920 :=
  screenA268900Block01856_01888.append screenA268900Block01888_01920

def screenA268900Rows01792_01920 : List CellEndpoint := screenA268900Rows01792_01856++screenA268900Rows01856_01920
theorem screenA268900Block01792_01920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01792 screenA268900Boundary01920 screenA268900Rows01792_01920 :=
  screenA268900Block01792_01856.append screenA268900Block01856_01920

def screenA268900Rows01920_01984 : List CellEndpoint := screenA268900Rows01920_01952++screenA268900Rows01952_01984
theorem screenA268900Block01920_01984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01920 screenA268900Boundary01984 screenA268900Rows01920_01984 :=
  screenA268900Block01920_01952.append screenA268900Block01952_01984

def screenA268900Rows01984_02048 : List CellEndpoint := screenA268900Rows01984_02016++screenA268900Rows02016_02048
theorem screenA268900Block01984_02048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01984 screenA268900Boundary02048 screenA268900Rows01984_02048 :=
  screenA268900Block01984_02016.append screenA268900Block02016_02048

def screenA268900Rows01920_02048 : List CellEndpoint := screenA268900Rows01920_01984++screenA268900Rows01984_02048
theorem screenA268900Block01920_02048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01920 screenA268900Boundary02048 screenA268900Rows01920_02048 :=
  screenA268900Block01920_01984.append screenA268900Block01984_02048

def screenA268900Rows01792_02048 : List CellEndpoint := screenA268900Rows01792_01920++screenA268900Rows01920_02048
theorem screenA268900Block01792_02048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary01792 screenA268900Boundary02048 screenA268900Rows01792_02048 :=
  screenA268900Block01792_01920.append screenA268900Block01920_02048

end V8.RealModel.ScreenGrid
