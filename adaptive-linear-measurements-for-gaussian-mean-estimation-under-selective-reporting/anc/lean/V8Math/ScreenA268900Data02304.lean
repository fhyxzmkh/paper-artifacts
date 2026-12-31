import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows02304_02336 : List CellEndpoint := [
  ⟨4259490,4499113⟩,
  ⟨4259296,4498928⟩,
  ⟨4259102,4498744⟩,
  ⟨4258908,4498560⟩,
  ⟨4258714,4498375⟩,
  ⟨4258521,4498191⟩,
  ⟨4258327,4498007⟩,
  ⟨4258134,4497823⟩,
  ⟨4257940,4497639⟩,
  ⟨4257747,4497455⟩,
  ⟨4257554,4497271⟩,
  ⟨4257361,4497087⟩,
  ⟨4257168,4496904⟩,
  ⟨4256975,4496720⟩,
  ⟨4256782,4496536⟩,
  ⟨4256589,4496353⟩,
  ⟨4256396,4496169⟩,
  ⟨4256203,4495986⟩,
  ⟨4256011,4495803⟩,
  ⟨4255818,4495620⟩,
  ⟨4255626,4495436⟩,
  ⟨4255433,4495253⟩,
  ⟨4255241,4495070⟩,
  ⟨4255049,4494887⟩,
  ⟨4254856,4494705⟩,
  ⟨4254664,4494522⟩,
  ⟨4254472,4494339⟩,
  ⟨4254280,4494156⟩,
  ⟨4254088,4493974⟩,
  ⟨4253897,4493791⟩,
  ⟨4253705,4493609⟩,
  ⟨4253513,4493427⟩
]

theorem screenA268900Block02304_02336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02304 screenA268900Boundary02336 screenA268900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2304 screenA268900Rows02304_02336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02336_02368 : List CellEndpoint := [
  ⟨4253322,4493244⟩,
  ⟨4253130,4493062⟩,
  ⟨4252939,4492880⟩,
  ⟨4252747,4492698⟩,
  ⟨4252556,4492516⟩,
  ⟨4252365,4492334⟩,
  ⟨4252174,4492152⟩,
  ⟨4251983,4491970⟩,
  ⟨4251792,4491789⟩,
  ⟨4251601,4491607⟩,
  ⟨4251410,4491425⟩,
  ⟨4251219,4491244⟩,
  ⟨4251028,4491062⟩,
  ⟨4250838,4490881⟩,
  ⟨4250647,4490700⟩,
  ⟨4250457,4490519⟩,
  ⟨4250266,4490337⟩,
  ⟨4250076,4490156⟩,
  ⟨4249886,4489975⟩,
  ⟨4249695,4489794⟩,
  ⟨4249505,4489614⟩,
  ⟨4249315,4489433⟩,
  ⟨4249125,4489252⟩,
  ⟨4248935,4489071⟩,
  ⟨4248746,4488891⟩,
  ⟨4248556,4488710⟩,
  ⟨4248366,4488530⟩,
  ⟨4248176,4488349⟩,
  ⟨4247987,4488169⟩,
  ⟨4247797,4487989⟩,
  ⟨4247608,4487809⟩,
  ⟨4247419,4487629⟩
]

theorem screenA268900Block02336_02368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02336 screenA268900Boundary02368 screenA268900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2336 screenA268900Rows02336_02368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02368_02400 : List CellEndpoint := [
  ⟨4247229,4487449⟩,
  ⟨4247040,4487269⟩,
  ⟨4246851,4487089⟩,
  ⟨4246662,4486909⟩,
  ⟨4246473,4486729⟩,
  ⟨4246284,4486549⟩,
  ⟨4246095,4486370⟩,
  ⟨4245907,4486190⟩,
  ⟨4245718,4486011⟩,
  ⟨4245529,4485831⟩,
  ⟨4245341,4485652⟩,
  ⟨4245152,4485473⟩,
  ⟨4244964,4485294⟩,
  ⟨4244776,4485114⟩,
  ⟨4244588,4484935⟩,
  ⟨4244399,4484756⟩,
  ⟨4244211,4484577⟩,
  ⟨4244023,4484399⟩,
  ⟨4243835,4484220⟩,
  ⟨4243647,4484041⟩,
  ⟨4243460,4483862⟩,
  ⟨4243272,4483684⟩,
  ⟨4243084,4483505⟩,
  ⟨4242897,4483327⟩,
  ⟨4242709,4483148⟩,
  ⟨4242522,4482970⟩,
  ⟨4242334,4482792⟩,
  ⟨4242147,4482614⟩,
  ⟨4241960,4482436⟩,
  ⟨4241772,4482258⟩,
  ⟨4241585,4482080⟩,
  ⟨4241398,4481902⟩
]

theorem screenA268900Block02368_02400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02368 screenA268900Boundary02400 screenA268900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2368 screenA268900Rows02368_02400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02400_02432 : List CellEndpoint := [
  ⟨4241211,4481724⟩,
  ⟨4241024,4481546⟩,
  ⟨4240838,4481368⟩,
  ⟨4240651,4481191⟩,
  ⟨4240464,4481013⟩,
  ⟨4240277,4480836⟩,
  ⟨4240091,4480658⟩,
  ⟨4239904,4480481⟩,
  ⟨4239718,4480304⟩,
  ⟨4239532,4480126⟩,
  ⟨4239345,4479949⟩,
  ⟨4239159,4479772⟩,
  ⟨4238973,4479595⟩,
  ⟨4238787,4479418⟩,
  ⟨4238601,4479241⟩,
  ⟨4238415,4479064⟩,
  ⟨4238229,4478888⟩,
  ⟨4238044,4478711⟩,
  ⟨4237858,4478534⟩,
  ⟨4237672,4478358⟩,
  ⟨4237487,4478181⟩,
  ⟨4237301,4478005⟩,
  ⟨4237116,4477828⟩,
  ⟨4236930,4477652⟩,
  ⟨4236745,4477476⟩,
  ⟨4236560,4477300⟩,
  ⟨4236375,4477124⟩,
  ⟨4236190,4476948⟩,
  ⟨4236005,4476772⟩,
  ⟨4235820,4476596⟩,
  ⟨4235635,4476420⟩,
  ⟨4235450,4476244⟩
]

theorem screenA268900Block02400_02432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02400 screenA268900Boundary02432 screenA268900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2400 screenA268900Rows02400_02432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02432_02464 : List CellEndpoint := [
  ⟨4235265,4476068⟩,
  ⟨4235080,4475893⟩,
  ⟨4234896,4475717⟩,
  ⟨4234711,4475542⟩,
  ⟨4234527,4475366⟩,
  ⟨4234342,4475191⟩,
  ⟨4234158,4475016⟩,
  ⟨4233974,4474840⟩,
  ⟨4233790,4474665⟩,
  ⟨4233606,4474490⟩,
  ⟨4233421,4474315⟩,
  ⟨4233237,4474140⟩,
  ⟨4233054,4473965⟩,
  ⟨4232870,4473790⟩,
  ⟨4232686,4473615⟩,
  ⟨4232502,4473441⟩,
  ⟨4232318,4473266⟩,
  ⟨4232135,4473091⟩,
  ⟨4231951,4472917⟩,
  ⟨4231768,4472742⟩,
  ⟨4231585,4472568⟩,
  ⟨4231401,4472394⟩,
  ⟨4231218,4472219⟩,
  ⟨4231035,4472045⟩,
  ⟨4230852,4471871⟩,
  ⟨4230669,4471697⟩,
  ⟨4230486,4471523⟩,
  ⟨4230303,4471349⟩,
  ⟨4230120,4471175⟩,
  ⟨4229937,4471001⟩,
  ⟨4229754,4470828⟩,
  ⟨4229572,4470654⟩
]

theorem screenA268900Block02432_02464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02432 screenA268900Boundary02464 screenA268900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2432 screenA268900Rows02432_02464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02464_02496 : List CellEndpoint := [
  ⟨4229389,4470480⟩,
  ⟨4229207,4470307⟩,
  ⟨4229024,4470133⟩,
  ⟨4228842,4469960⟩,
  ⟨4228660,4469787⟩,
  ⟨4228477,4469613⟩,
  ⟨4228295,4469440⟩,
  ⟨4228113,4469267⟩,
  ⟨4227931,4469094⟩,
  ⟨4227749,4468921⟩,
  ⟨4227567,4468748⟩,
  ⟨4227385,4468575⟩,
  ⟨4227203,4468402⟩,
  ⟨4227022,4468229⟩,
  ⟨4226840,4468056⟩,
  ⟨4226659,4467884⟩,
  ⟨4226477,4467711⟩,
  ⟨4226296,4467539⟩,
  ⟨4226114,4467366⟩,
  ⟨4225933,4467194⟩,
  ⟨4225752,4467021⟩,
  ⟨4225570,4466849⟩,
  ⟨4225389,4466677⟩,
  ⟨4225208,4466505⟩,
  ⟨4225027,4466333⟩,
  ⟨4224846,4466161⟩,
  ⟨4224666,4465989⟩,
  ⟨4224485,4465817⟩,
  ⟨4224304,4465645⟩,
  ⟨4224123,4465473⟩,
  ⟨4223943,4465301⟩,
  ⟨4223762,4465130⟩
]

theorem screenA268900Block02464_02496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02464 screenA268900Boundary02496 screenA268900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2464 screenA268900Rows02464_02496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02496_02528 : List CellEndpoint := [
  ⟨4223582,4464958⟩,
  ⟨4223401,4464787⟩,
  ⟨4223221,4464615⟩,
  ⟨4223041,4464444⟩,
  ⟨4222861,4464272⟩,
  ⟨4222680,4464101⟩,
  ⟨4222500,4463930⟩,
  ⟨4222320,4463759⟩,
  ⟨4222140,4463588⟩,
  ⟨4221961,4463417⟩,
  ⟨4221781,4463246⟩,
  ⟨4221601,4463075⟩,
  ⟨4221421,4462904⟩,
  ⟨4221242,4462733⟩,
  ⟨4221062,4462563⟩,
  ⟨4220883,4462392⟩,
  ⟨4220703,4462221⟩,
  ⟨4220524,4462051⟩,
  ⟨4220345,4461880⟩,
  ⟨4220165,4461710⟩,
  ⟨4219986,4461540⟩,
  ⟨4219807,4461369⟩,
  ⟨4219628,4461199⟩,
  ⟨4219449,4461029⟩,
  ⟨4219270,4460859⟩,
  ⟨4219091,4460689⟩,
  ⟨4218913,4460519⟩,
  ⟨4218734,4460349⟩,
  ⟨4218555,4460179⟩,
  ⟨4218377,4460009⟩,
  ⟨4218198,4459839⟩,
  ⟨4218020,4459670⟩
]

theorem screenA268900Block02496_02528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02496 screenA268900Boundary02528 screenA268900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2496 screenA268900Rows02496_02528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02528_02560 : List CellEndpoint := [
  ⟨4217841,4459500⟩,
  ⟨4217663,4459331⟩,
  ⟨4217485,4459161⟩,
  ⟨4217306,4458992⟩,
  ⟨4217128,4458822⟩,
  ⟨4216950,4458653⟩,
  ⟨4216772,4458484⟩,
  ⟨4216594,4458315⟩,
  ⟨4216416,4458146⟩,
  ⟨4216238,4457976⟩,
  ⟨4216061,4457807⟩,
  ⟨4215883,4457639⟩,
  ⟨4215705,4457470⟩,
  ⟨4215528,4457301⟩,
  ⟨4215350,4457132⟩,
  ⟨4215173,4456963⟩,
  ⟨4214995,4456795⟩,
  ⟨4214818,4456626⟩,
  ⟨4214641,4456458⟩,
  ⟨4214464,4456289⟩,
  ⟨4214286,4456121⟩,
  ⟨4214109,4455953⟩,
  ⟨4213932,4455784⟩,
  ⟨4213755,4455616⟩,
  ⟨4213579,4455448⟩,
  ⟨4213402,4455280⟩,
  ⟨4213225,4455112⟩,
  ⟨4213048,4454944⟩,
  ⟨4212872,4454776⟩,
  ⟨4212695,4454608⟩,
  ⟨4212519,4454440⟩,
  ⟨4212342,4454273⟩
]

theorem screenA268900Block02528_02560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02528 screenA268900Boundary02560 screenA268900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2528 screenA268900Rows02528_02560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02304_02368 : List CellEndpoint := screenA268900Rows02304_02336++screenA268900Rows02336_02368
theorem screenA268900Block02304_02368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02304 screenA268900Boundary02368 screenA268900Rows02304_02368 :=
  screenA268900Block02304_02336.append screenA268900Block02336_02368

def screenA268900Rows02368_02432 : List CellEndpoint := screenA268900Rows02368_02400++screenA268900Rows02400_02432
theorem screenA268900Block02368_02432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02368 screenA268900Boundary02432 screenA268900Rows02368_02432 :=
  screenA268900Block02368_02400.append screenA268900Block02400_02432

def screenA268900Rows02304_02432 : List CellEndpoint := screenA268900Rows02304_02368++screenA268900Rows02368_02432
theorem screenA268900Block02304_02432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02304 screenA268900Boundary02432 screenA268900Rows02304_02432 :=
  screenA268900Block02304_02368.append screenA268900Block02368_02432

def screenA268900Rows02432_02496 : List CellEndpoint := screenA268900Rows02432_02464++screenA268900Rows02464_02496
theorem screenA268900Block02432_02496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02432 screenA268900Boundary02496 screenA268900Rows02432_02496 :=
  screenA268900Block02432_02464.append screenA268900Block02464_02496

def screenA268900Rows02496_02560 : List CellEndpoint := screenA268900Rows02496_02528++screenA268900Rows02528_02560
theorem screenA268900Block02496_02560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02496 screenA268900Boundary02560 screenA268900Rows02496_02560 :=
  screenA268900Block02496_02528.append screenA268900Block02528_02560

def screenA268900Rows02432_02560 : List CellEndpoint := screenA268900Rows02432_02496++screenA268900Rows02496_02560
theorem screenA268900Block02432_02560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02432 screenA268900Boundary02560 screenA268900Rows02432_02560 :=
  screenA268900Block02432_02496.append screenA268900Block02496_02560

def screenA268900Rows02304_02560 : List CellEndpoint := screenA268900Rows02304_02432++screenA268900Rows02432_02560
theorem screenA268900Block02304_02560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02304 screenA268900Boundary02560 screenA268900Rows02304_02560 :=
  screenA268900Block02304_02432.append screenA268900Block02432_02560

end V8.RealModel.ScreenGrid
