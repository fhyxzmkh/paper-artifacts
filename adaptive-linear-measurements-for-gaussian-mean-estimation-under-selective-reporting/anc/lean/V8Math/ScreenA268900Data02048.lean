import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows02048_02080 : List CellEndpoint := [
  ⟨4311829,4548943⟩,
  ⟨4311614,4548737⟩,
  ⟨4311398,4548532⟩,
  ⟨4311183,4548327⟩,
  ⟨4310967,4548121⟩,
  ⟨4310752,4547916⟩,
  ⟨4310537,4547711⟩,
  ⟨4310321,4547506⟩,
  ⟨4310106,4547301⟩,
  ⟨4309891,4547097⟩,
  ⟨4309676,4546892⟩,
  ⟨4309462,4546687⟩,
  ⟨4309247,4546483⟩,
  ⟨4309032,4546279⟩,
  ⟨4308818,4546074⟩,
  ⟨4308604,4545870⟩,
  ⟨4308389,4545666⟩,
  ⟨4308175,4545462⟩,
  ⟨4307961,4545258⟩,
  ⟨4307747,4545054⟩,
  ⟨4307533,4544850⟩,
  ⟨4307319,4544647⟩,
  ⟨4307105,4544443⟩,
  ⟨4306892,4544240⟩,
  ⟨4306678,4544036⟩,
  ⟨4306465,4543833⟩,
  ⟨4306251,4543630⟩,
  ⟨4306038,4543427⟩,
  ⟨4305825,4543224⟩,
  ⟨4305612,4543021⟩,
  ⟨4305399,4542818⟩,
  ⟨4305186,4542615⟩
]

theorem screenA268900Block02048_02080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02048 screenA268900Boundary02080 screenA268900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2048 screenA268900Rows02048_02080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02080_02112 : List CellEndpoint := [
  ⟨4304973,4542412⟩,
  ⟨4304760,4542210⟩,
  ⟨4304548,4542007⟩,
  ⟨4304335,4541805⟩,
  ⟨4304123,4541602⟩,
  ⟨4303910,4541400⟩,
  ⟨4303698,4541198⟩,
  ⟨4303486,4540996⟩,
  ⟨4303274,4540794⟩,
  ⟨4303062,4540592⟩,
  ⟨4302850,4540390⟩,
  ⟨4302638,4540189⟩,
  ⟨4302427,4539987⟩,
  ⟨4302215,4539785⟩,
  ⟨4302004,4539584⟩,
  ⟨4301792,4539383⟩,
  ⟨4301581,4539181⟩,
  ⟨4301370,4538980⟩,
  ⟨4301158,4538779⟩,
  ⟨4300947,4538578⟩,
  ⟨4300736,4538377⟩,
  ⟨4300525,4538176⟩,
  ⟨4300315,4537976⟩,
  ⟨4300104,4537775⟩,
  ⟨4299893,4537574⟩,
  ⟨4299683,4537374⟩,
  ⟨4299472,4537174⟩,
  ⟨4299262,4536973⟩,
  ⟨4299052,4536773⟩,
  ⟨4298842,4536573⟩,
  ⟨4298632,4536373⟩,
  ⟨4298422,4536173⟩
]

theorem screenA268900Block02080_02112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02080 screenA268900Boundary02112 screenA268900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2080 screenA268900Rows02080_02112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02112_02144 : List CellEndpoint := [
  ⟨4298212,4535973⟩,
  ⟨4298002,4535773⟩,
  ⟨4297792,4535573⟩,
  ⟨4297583,4535374⟩,
  ⟨4297373,4535174⟩,
  ⟨4297164,4534975⟩,
  ⟨4296954,4534776⟩,
  ⟨4296745,4534576⟩,
  ⟨4296536,4534377⟩,
  ⟨4296327,4534178⟩,
  ⟨4296118,4533979⟩,
  ⟨4295909,4533780⟩,
  ⟨4295700,4533581⟩,
  ⟨4295491,4533382⟩,
  ⟨4295283,4533184⟩,
  ⟨4295074,4532985⟩,
  ⟨4294866,4532787⟩,
  ⟨4294657,4532588⟩,
  ⟨4294449,4532390⟩,
  ⟨4294241,4532192⟩,
  ⟨4294033,4531994⟩,
  ⟨4293825,4531796⟩,
  ⟨4293617,4531598⟩,
  ⟨4293409,4531400⟩,
  ⟨4293201,4531202⟩,
  ⟨4292994,4531004⟩,
  ⟨4292786,4530806⟩,
  ⟨4292579,4530609⟩,
  ⟨4292371,4530411⟩,
  ⟨4292164,4530214⟩,
  ⟨4291957,4530017⟩,
  ⟨4291749,4529819⟩
]

theorem screenA268900Block02112_02144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02112 screenA268900Boundary02144 screenA268900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2112 screenA268900Rows02112_02144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02144_02176 : List CellEndpoint := [
  ⟨4291542,4529622⟩,
  ⟨4291335,4529425⟩,
  ⟨4291129,4529228⟩,
  ⟨4290922,4529031⟩,
  ⟨4290715,4528835⟩,
  ⟨4290508,4528638⟩,
  ⟨4290302,4528441⟩,
  ⟨4290096,4528245⟩,
  ⟨4289889,4528048⟩,
  ⟨4289683,4527852⟩,
  ⟨4289477,4527656⟩,
  ⟨4289271,4527459⟩,
  ⟨4289065,4527263⟩,
  ⟨4288859,4527067⟩,
  ⟨4288653,4526871⟩,
  ⟨4288447,4526675⟩,
  ⟨4288241,4526479⟩,
  ⟨4288036,4526284⟩,
  ⟨4287830,4526088⟩,
  ⟨4287625,4525893⟩,
  ⟨4287420,4525697⟩,
  ⟨4287214,4525502⟩,
  ⟨4287009,4525306⟩,
  ⟨4286804,4525111⟩,
  ⟨4286599,4524916⟩,
  ⟨4286394,4524721⟩,
  ⟨4286190,4524526⟩,
  ⟨4285985,4524331⟩,
  ⟨4285780,4524136⟩,
  ⟨4285576,4523941⟩,
  ⟨4285371,4523747⟩,
  ⟨4285167,4523552⟩
]

theorem screenA268900Block02144_02176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02144 screenA268900Boundary02176 screenA268900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2144 screenA268900Rows02144_02176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02176_02208 : List CellEndpoint := [
  ⟨4284963,4523358⟩,
  ⟨4284758,4523163⟩,
  ⟨4284554,4522969⟩,
  ⟨4284350,4522775⟩,
  ⟨4284146,4522581⟩,
  ⟨4283942,4522387⟩,
  ⟨4283739,4522193⟩,
  ⟨4283535,4521999⟩,
  ⟨4283331,4521805⟩,
  ⟨4283128,4521611⟩,
  ⟨4282924,4521417⟩,
  ⟨4282721,4521224⟩,
  ⟨4282518,4521030⟩,
  ⟨4282315,4520837⟩,
  ⟨4282111,4520643⟩,
  ⟨4281908,4520450⟩,
  ⟨4281705,4520257⟩,
  ⟨4281503,4520064⟩,
  ⟨4281300,4519871⟩,
  ⟨4281097,4519678⟩,
  ⟨4280895,4519485⟩,
  ⟨4280692,4519292⟩,
  ⟨4280490,4519099⟩,
  ⟨4280287,4518907⟩,
  ⟨4280085,4518714⟩,
  ⟨4279883,4518522⟩,
  ⟨4279681,4518329⟩,
  ⟨4279479,4518137⟩,
  ⟨4279277,4517945⟩,
  ⟨4279075,4517753⟩,
  ⟨4278873,4517561⟩,
  ⟨4278671,4517369⟩
]

theorem screenA268900Block02176_02208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02176 screenA268900Boundary02208 screenA268900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2176 screenA268900Rows02176_02208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02208_02240 : List CellEndpoint := [
  ⟨4278470,4517177⟩,
  ⟨4278268,4516985⟩,
  ⟨4278067,4516793⟩,
  ⟨4277865,4516602⟩,
  ⟨4277664,4516410⟩,
  ⟨4277463,4516218⟩,
  ⟨4277262,4516027⟩,
  ⟨4277061,4515836⟩,
  ⟨4276860,4515644⟩,
  ⟨4276659,4515453⟩,
  ⟨4276458,4515262⟩,
  ⟨4276258,4515071⟩,
  ⟨4276057,4514880⟩,
  ⟨4275856,4514689⟩,
  ⟨4275656,4514498⟩,
  ⟨4275456,4514308⟩,
  ⟨4275255,4514117⟩,
  ⟨4275055,4513926⟩,
  ⟨4274855,4513736⟩,
  ⟨4274655,4513545⟩,
  ⟨4274455,4513355⟩,
  ⟨4274255,4513165⟩,
  ⟨4274055,4512975⟩,
  ⟨4273855,4512785⟩,
  ⟨4273656,4512595⟩,
  ⟨4273456,4512405⟩,
  ⟨4273257,4512215⟩,
  ⟨4273057,4512025⟩,
  ⟨4272858,4511835⟩,
  ⟨4272659,4511646⟩,
  ⟨4272460,4511456⟩,
  ⟨4272261,4511267⟩
]

theorem screenA268900Block02208_02240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02208 screenA268900Boundary02240 screenA268900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2208 screenA268900Rows02208_02240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02240_02272 : List CellEndpoint := [
  ⟨4272062,4511077⟩,
  ⟨4271863,4510888⟩,
  ⟨4271664,4510699⟩,
  ⟨4271465,4510509⟩,
  ⟨4271266,4510320⟩,
  ⟨4271068,4510131⟩,
  ⟨4270869,4509942⟩,
  ⟨4270671,4509753⟩,
  ⟨4270472,4509565⟩,
  ⟨4270274,4509376⟩,
  ⟨4270076,4509187⟩,
  ⟨4269878,4508999⟩,
  ⟨4269680,4508810⟩,
  ⟨4269482,4508622⟩,
  ⟨4269284,4508434⟩,
  ⟨4269086,4508245⟩,
  ⟨4268888,4508057⟩,
  ⟨4268691,4507869⟩,
  ⟨4268493,4507681⟩,
  ⟨4268296,4507493⟩,
  ⟨4268098,4507305⟩,
  ⟨4267901,4507117⟩,
  ⟨4267704,4506930⟩,
  ⟨4267507,4506742⟩,
  ⟨4267309,4506554⟩,
  ⟨4267112,4506367⟩,
  ⟨4266916,4506180⟩,
  ⟨4266719,4505992⟩,
  ⟨4266522,4505805⟩,
  ⟨4266325,4505618⟩,
  ⟨4266129,4505431⟩,
  ⟨4265932,4505244⟩
]

theorem screenA268900Block02240_02272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02240 screenA268900Boundary02272 screenA268900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2240 screenA268900Rows02240_02272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02272_02304 : List CellEndpoint := [
  ⟨4265736,4505057⟩,
  ⟨4265539,4504870⟩,
  ⟨4265343,4504683⟩,
  ⟨4265147,4504496⟩,
  ⟨4264950,4504309⟩,
  ⟨4264754,4504123⟩,
  ⟨4264558,4503936⟩,
  ⟨4264362,4503750⟩,
  ⟨4264167,4503564⟩,
  ⟨4263971,4503377⟩,
  ⟨4263775,4503191⟩,
  ⟨4263580,4503005⟩,
  ⟨4263384,4502819⟩,
  ⟨4263189,4502633⟩,
  ⟨4262993,4502447⟩,
  ⟨4262798,4502261⟩,
  ⟨4262603,4502075⟩,
  ⟨4262408,4501890⟩,
  ⟨4262212,4501704⟩,
  ⟨4262018,4501518⟩,
  ⟨4261823,4501333⟩,
  ⟨4261628,4501148⟩,
  ⟨4261433,4500962⟩,
  ⟨4261238,4500777⟩,
  ⟨4261044,4500592⟩,
  ⟨4260849,4500407⟩,
  ⟨4260655,4500222⟩,
  ⟨4260460,4500037⟩,
  ⟨4260266,4499852⟩,
  ⟨4260072,4499667⟩,
  ⟨4259878,4499482⟩,
  ⟨4259684,4499298⟩
]

theorem screenA268900Block02272_02304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02272 screenA268900Boundary02304 screenA268900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2272 screenA268900Rows02272_02304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02048_02112 : List CellEndpoint := screenA268900Rows02048_02080++screenA268900Rows02080_02112
theorem screenA268900Block02048_02112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02048 screenA268900Boundary02112 screenA268900Rows02048_02112 :=
  screenA268900Block02048_02080.append screenA268900Block02080_02112

def screenA268900Rows02112_02176 : List CellEndpoint := screenA268900Rows02112_02144++screenA268900Rows02144_02176
theorem screenA268900Block02112_02176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02112 screenA268900Boundary02176 screenA268900Rows02112_02176 :=
  screenA268900Block02112_02144.append screenA268900Block02144_02176

def screenA268900Rows02048_02176 : List CellEndpoint := screenA268900Rows02048_02112++screenA268900Rows02112_02176
theorem screenA268900Block02048_02176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02048 screenA268900Boundary02176 screenA268900Rows02048_02176 :=
  screenA268900Block02048_02112.append screenA268900Block02112_02176

def screenA268900Rows02176_02240 : List CellEndpoint := screenA268900Rows02176_02208++screenA268900Rows02208_02240
theorem screenA268900Block02176_02240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02176 screenA268900Boundary02240 screenA268900Rows02176_02240 :=
  screenA268900Block02176_02208.append screenA268900Block02208_02240

def screenA268900Rows02240_02304 : List CellEndpoint := screenA268900Rows02240_02272++screenA268900Rows02272_02304
theorem screenA268900Block02240_02304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02240 screenA268900Boundary02304 screenA268900Rows02240_02304 :=
  screenA268900Block02240_02272.append screenA268900Block02272_02304

def screenA268900Rows02176_02304 : List CellEndpoint := screenA268900Rows02176_02240++screenA268900Rows02240_02304
theorem screenA268900Block02176_02304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02176 screenA268900Boundary02304 screenA268900Rows02176_02304 :=
  screenA268900Block02176_02240.append screenA268900Block02240_02304

def screenA268900Rows02048_02304 : List CellEndpoint := screenA268900Rows02048_02176++screenA268900Rows02176_02304
theorem screenA268900Block02048_02304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02048 screenA268900Boundary02304 screenA268900Rows02048_02304 :=
  screenA268900Block02048_02176.append screenA268900Block02176_02304

end V8.RealModel.ScreenGrid
