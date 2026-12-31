import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows01536_01568 : List CellEndpoint := [
  ⟨4546049,4772485⟩,
  ⟨4545775,4772223⟩,
  ⟨4545502,4771961⟩,
  ⟨4545228,4771699⟩,
  ⟨4544955,4771437⟩,
  ⟨4544681,4771176⟩,
  ⟨4544408,4770915⟩,
  ⟨4544135,4770654⟩,
  ⟨4543862,4770393⟩,
  ⟨4543590,4770132⟩,
  ⟨4543317,4769871⟩,
  ⟨4543045,4769611⟩,
  ⟨4542773,4769350⟩,
  ⟨4542501,4769090⟩,
  ⟨4542229,4768830⟩,
  ⟨4541957,4768570⟩,
  ⟨4541686,4768310⟩,
  ⟨4541414,4768051⟩,
  ⟨4541143,4767791⟩,
  ⟨4540872,4767532⟩,
  ⟨4540601,4767273⟩,
  ⟨4540331,4767014⟩,
  ⟨4540060,4766755⟩,
  ⟨4539790,4766496⟩,
  ⟨4539519,4766238⟩,
  ⟨4539249,4765979⟩,
  ⟨4538979,4765721⟩,
  ⟨4538710,4765463⟩,
  ⟨4538440,4765205⟩,
  ⟨4538170,4764948⟩,
  ⟨4537901,4764690⟩,
  ⟨4537632,4764432⟩
]

theorem screenA433200Block01536_01568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01536 screenA433200Boundary01568 screenA433200Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1536 screenA433200Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01568_01600 : List CellEndpoint := [
  ⟨4537363,4764175⟩,
  ⟨4537094,4763918⟩,
  ⟨4536826,4763661⟩,
  ⟨4536557,4763404⟩,
  ⟨4536289,4763147⟩,
  ⟨4536020,4762891⟩,
  ⟨4535752,4762635⟩,
  ⟨4535484,4762378⟩,
  ⟨4535217,4762122⟩,
  ⟨4534949,4761866⟩,
  ⟨4534682,4761610⟩,
  ⟨4534414,4761355⟩,
  ⟨4534147,4761099⟩,
  ⟨4533880,4760844⟩,
  ⟨4533614,4760589⟩,
  ⟨4533347,4760334⟩,
  ⟨4533080,4760079⟩,
  ⟨4532814,4759824⟩,
  ⟨4532548,4759569⟩,
  ⟨4532282,4759315⟩,
  ⟨4532016,4759061⟩,
  ⟨4531750,4758806⟩,
  ⟨4531485,4758552⟩,
  ⟨4531219,4758299⟩,
  ⟨4530954,4758045⟩,
  ⟨4530689,4757791⟩,
  ⟨4530424,4757538⟩,
  ⟨4530159,4757285⟩,
  ⟨4529894,4757031⟩,
  ⟨4529630,4756778⟩,
  ⟨4529365,4756526⟩,
  ⟨4529101,4756273⟩
]

theorem screenA433200Block01568_01600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01568 screenA433200Boundary01600 screenA433200Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1568 screenA433200Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01600_01632 : List CellEndpoint := [
  ⟨4528837,4756020⟩,
  ⟨4528573,4755768⟩,
  ⟨4528309,4755516⟩,
  ⟨4528046,4755263⟩,
  ⟨4527782,4755012⟩,
  ⟨4527519,4754760⟩,
  ⟨4527256,4754508⟩,
  ⟨4526993,4754256⟩,
  ⟨4526730,4754005⟩,
  ⟨4526467,4753754⟩,
  ⟨4526205,4753503⟩,
  ⟨4525942,4753252⟩,
  ⟨4525680,4753001⟩,
  ⟨4525418,4752750⟩,
  ⟨4525156,4752500⟩,
  ⟨4524894,4752249⟩,
  ⟨4524632,4751999⟩,
  ⟨4524371,4751749⟩,
  ⟨4524110,4751499⟩,
  ⟨4523848,4751249⟩,
  ⟨4523587,4750999⟩,
  ⟨4523326,4750750⟩,
  ⟨4523065,4750501⟩,
  ⟨4522805,4750251⟩,
  ⟨4522544,4750002⟩,
  ⟨4522284,4749753⟩,
  ⟨4522024,4749504⟩,
  ⟨4521764,4749256⟩,
  ⟨4521504,4749007⟩,
  ⟨4521244,4748759⟩,
  ⟨4520984,4748510⟩,
  ⟨4520725,4748262⟩
]

theorem screenA433200Block01600_01632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01600 screenA433200Boundary01632 screenA433200Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1600 screenA433200Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01632_01664 : List CellEndpoint := [
  ⟨4520466,4748014⟩,
  ⟨4520206,4747766⟩,
  ⟨4519947,4747519⟩,
  ⟨4519688,4747271⟩,
  ⟨4519430,4747024⟩,
  ⟨4519171,4746776⟩,
  ⟨4518913,4746529⟩,
  ⟨4518654,4746282⟩,
  ⟨4518396,4746035⟩,
  ⟨4518138,4745789⟩,
  ⟨4517880,4745542⟩,
  ⟨4517622,4745296⟩,
  ⟨4517365,4745049⟩,
  ⟨4517107,4744803⟩,
  ⟨4516850,4744557⟩,
  ⟨4516593,4744311⟩,
  ⟨4516336,4744065⟩,
  ⟨4516079,4743820⟩,
  ⟨4515822,4743574⟩,
  ⟨4515566,4743329⟩,
  ⟨4515309,4743084⟩,
  ⟨4515053,4742839⟩,
  ⟨4514797,4742594⟩,
  ⟨4514541,4742349⟩,
  ⟨4514285,4742104⟩,
  ⟨4514029,4741860⟩,
  ⟨4513773,4741615⟩,
  ⟨4513518,4741371⟩,
  ⟨4513263,4741127⟩,
  ⟨4513007,4740883⟩,
  ⟨4512752,4740639⟩,
  ⟨4512497,4740395⟩
]

theorem screenA433200Block01632_01664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01632 screenA433200Boundary01664 screenA433200Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1632 screenA433200Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01664_01696 : List CellEndpoint := [
  ⟨4512243,4740152⟩,
  ⟨4511988,4739908⟩,
  ⟨4511734,4739665⟩,
  ⟨4511479,4739422⟩,
  ⟨4511225,4739179⟩,
  ⟨4510971,4738936⟩,
  ⟨4510717,4738693⟩,
  ⟨4510463,4738450⟩,
  ⟨4510209,4738208⟩,
  ⟨4509956,4737965⟩,
  ⟨4509703,4737723⟩,
  ⟨4509449,4737481⟩,
  ⟨4509196,4737239⟩,
  ⟨4508943,4736997⟩,
  ⟨4508690,4736755⟩,
  ⟨4508438,4736514⟩,
  ⟨4508185,4736272⟩,
  ⟨4507933,4736031⟩,
  ⟨4507680,4735790⟩,
  ⟨4507428,4735549⟩,
  ⟨4507176,4735308⟩,
  ⟨4506924,4735067⟩,
  ⟨4506673,4734826⟩,
  ⟨4506421,4734586⟩,
  ⟨4506170,4734346⟩,
  ⟨4505918,4734105⟩,
  ⟨4505667,4733865⟩,
  ⟨4505416,4733625⟩,
  ⟨4505165,4733385⟩,
  ⟨4504914,4733146⟩,
  ⟨4504664,4732906⟩,
  ⟨4504413,4732666⟩
]

theorem screenA433200Block01664_01696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01664 screenA433200Boundary01696 screenA433200Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1664 screenA433200Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01696_01728 : List CellEndpoint := [
  ⟨4504163,4732427⟩,
  ⟨4503913,4732188⟩,
  ⟨4503662,4731949⟩,
  ⟨4503413,4731710⟩,
  ⟨4503163,4731471⟩,
  ⟨4502913,4731232⟩,
  ⟨4502663,4730994⟩,
  ⟨4502414,4730755⟩,
  ⟨4502165,4730517⟩,
  ⟨4501915,4730279⟩,
  ⟨4501666,4730041⟩,
  ⟨4501418,4729803⟩,
  ⟨4501169,4729565⟩,
  ⟨4500920,4729327⟩,
  ⟨4500672,4729090⟩,
  ⟨4500423,4728852⟩,
  ⟨4500175,4728615⟩,
  ⟨4499927,4728378⟩,
  ⟨4499679,4728141⟩,
  ⟨4499431,4727904⟩,
  ⟨4499183,4727667⟩,
  ⟨4498936,4727430⟩,
  ⟨4498688,4727194⟩,
  ⟨4498441,4726957⟩,
  ⟨4498194,4726721⟩,
  ⟨4497947,4726485⟩,
  ⟨4497700,4726249⟩,
  ⟨4497453,4726013⟩,
  ⟨4497206,4725777⟩,
  ⟨4496960,4725542⟩,
  ⟨4496713,4725306⟩,
  ⟨4496467,4725071⟩
]

theorem screenA433200Block01696_01728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01696 screenA433200Boundary01728 screenA433200Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1696 screenA433200Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01728_01760 : List CellEndpoint := [
  ⟨4496221,4724835⟩,
  ⟨4495975,4724600⟩,
  ⟨4495729,4724365⟩,
  ⟨4495483,4724130⟩,
  ⟨4495238,4723896⟩,
  ⟨4494992,4723661⟩,
  ⟨4494747,4723426⟩,
  ⟨4494502,4723192⟩,
  ⟨4494257,4722958⟩,
  ⟨4494012,4722724⟩,
  ⟨4493767,4722490⟩,
  ⟨4493522,4722256⟩,
  ⟨4493277,4722022⟩,
  ⟨4493033,4721788⟩,
  ⟨4492789,4721555⟩,
  ⟨4492544,4721321⟩,
  ⟨4492300,4721088⟩,
  ⟨4492056,4720855⟩,
  ⟨4491813,4720622⟩,
  ⟨4491569,4720389⟩,
  ⟨4491325,4720156⟩,
  ⟨4491082,4719923⟩,
  ⟨4490838,4719691⟩,
  ⟨4490595,4719458⟩,
  ⟨4490352,4719226⟩,
  ⟨4490109,4718994⟩,
  ⟨4489866,4718762⟩,
  ⟨4489624,4718530⟩,
  ⟨4489381,4718298⟩,
  ⟨4489139,4718067⟩,
  ⟨4488896,4717835⟩,
  ⟨4488654,4717603⟩
]

theorem screenA433200Block01728_01760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01728 screenA433200Boundary01760 screenA433200Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1728 screenA433200Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01760_01792 : List CellEndpoint := [
  ⟨4488412,4717372⟩,
  ⟨4488170,4717141⟩,
  ⟨4487929,4716910⟩,
  ⟨4487687,4716679⟩,
  ⟨4487445,4716448⟩,
  ⟨4487204,4716217⟩,
  ⟨4486963,4715987⟩,
  ⟨4486721,4715756⟩,
  ⟨4486480,4715526⟩,
  ⟨4486239,4715296⟩,
  ⟨4485999,4715065⟩,
  ⟨4485758,4714835⟩,
  ⟨4485517,4714606⟩,
  ⟨4485277,4714376⟩,
  ⟨4485037,4714146⟩,
  ⟨4484796,4713917⟩,
  ⟨4484556,4713687⟩,
  ⟨4484316,4713458⟩,
  ⟨4484077,4713229⟩,
  ⟨4483837,4713000⟩,
  ⟨4483597,4712771⟩,
  ⟨4483358,4712542⟩,
  ⟨4483119,4712313⟩,
  ⟨4482879,4712085⟩,
  ⟨4482640,4711856⟩,
  ⟨4482401,4711628⟩,
  ⟨4482162,4711400⟩,
  ⟨4481924,4711171⟩,
  ⟨4481685,4710943⟩,
  ⟨4481447,4710716⟩,
  ⟨4481208,4710488⟩,
  ⟨4480970,4710260⟩
]

theorem screenA433200Block01760_01792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01760 screenA433200Boundary01792 screenA433200Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1760 screenA433200Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01792_01824 : List CellEndpoint := [
  ⟨4480732,4710033⟩,
  ⟨4480494,4709805⟩,
  ⟨4480256,4709578⟩,
  ⟨4480018,4709351⟩,
  ⟨4479781,4709124⟩,
  ⟨4479543,4708897⟩,
  ⟨4479306,4708670⟩,
  ⟨4479069,4708443⟩,
  ⟨4478831,4708217⟩,
  ⟨4478594,4707990⟩,
  ⟨4478357,4707764⟩,
  ⟨4478121,4707538⟩,
  ⟨4477884,4707311⟩,
  ⟨4477647,4707085⟩,
  ⟨4477411,4706860⟩,
  ⟨4477175,4706634⟩,
  ⟨4476939,4706408⟩,
  ⟨4476703,4706182⟩,
  ⟨4476467,4705957⟩,
  ⟨4476231,4705732⟩,
  ⟨4475995,4705507⟩,
  ⟨4475759,4705281⟩,
  ⟨4475524,4705056⟩,
  ⟨4475289,4704832⟩,
  ⟨4475053,4704607⟩,
  ⟨4474818,4704382⟩,
  ⟨4474583,4704158⟩,
  ⟨4474348,4703933⟩,
  ⟨4474114,4703709⟩,
  ⟨4473879,4703485⟩,
  ⟨4473644,4703261⟩,
  ⟨4473410,4703037⟩
]

theorem screenA433200Block01792_01824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01792 screenA433200Boundary01824 screenA433200Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1792 screenA433200Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01824_01856 : List CellEndpoint := [
  ⟨4473176,4702813⟩,
  ⟨4472942,4702589⟩,
  ⟨4472707,4702365⟩,
  ⟨4472474,4702142⟩,
  ⟨4472240,4701919⟩,
  ⟨4472006,4701695⟩,
  ⟨4471772,4701472⟩,
  ⟨4471539,4701249⟩,
  ⟨4471306,4701026⟩,
  ⟨4471072,4700803⟩,
  ⟨4470839,4700580⟩,
  ⟨4470606,4700358⟩,
  ⟨4470373,4700135⟩,
  ⟨4470140,4699913⟩,
  ⟨4469908,4699691⟩,
  ⟨4469675,4699469⟩,
  ⟨4469443,4699246⟩,
  ⟨4469210,4699024⟩,
  ⟨4468978,4698803⟩,
  ⟨4468746,4698581⟩,
  ⟨4468514,4698359⟩,
  ⟨4468282,4698138⟩,
  ⟨4468051,4697916⟩,
  ⟨4467819,4697695⟩,
  ⟨4467587,4697474⟩,
  ⟨4467356,4697253⟩,
  ⟨4467125,4697032⟩,
  ⟨4466894,4696811⟩,
  ⟨4466663,4696590⟩,
  ⟨4466432,4696370⟩,
  ⟨4466201,4696149⟩,
  ⟨4465970,4695929⟩
]

theorem screenA433200Block01824_01856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01824 screenA433200Boundary01856 screenA433200Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1824 screenA433200Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01856_01888 : List CellEndpoint := [
  ⟨4465739,4695708⟩,
  ⟨4465509,4695488⟩,
  ⟨4465279,4695268⟩,
  ⟨4465048,4695048⟩,
  ⟨4464818,4694828⟩,
  ⟨4464588,4694609⟩,
  ⟨4464358,4694389⟩,
  ⟨4464128,4694169⟩,
  ⟨4463899,4693950⟩,
  ⟨4463669,4693731⟩,
  ⟨4463440,4693511⟩,
  ⟨4463210,4693292⟩,
  ⟨4462981,4693073⟩,
  ⟨4462752,4692854⟩,
  ⟨4462523,4692636⟩,
  ⟨4462294,4692417⟩,
  ⟨4462065,4692198⟩,
  ⟨4461836,4691980⟩,
  ⟨4461608,4691762⟩,
  ⟨4461379,4691543⟩,
  ⟨4461151,4691325⟩,
  ⟨4460923,4691107⟩,
  ⟨4460694,4690889⟩,
  ⟨4460466,4690672⟩,
  ⟨4460238,4690454⟩,
  ⟨4460011,4690236⟩,
  ⟨4459783,4690019⟩,
  ⟨4459555,4689801⟩,
  ⟨4459328,4689584⟩,
  ⟨4459100,4689367⟩,
  ⟨4458873,4689150⟩,
  ⟨4458646,4688933⟩
]

theorem screenA433200Block01856_01888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01856 screenA433200Boundary01888 screenA433200Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1856 screenA433200Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01888_01920 : List CellEndpoint := [
  ⟨4458419,4688716⟩,
  ⟨4458192,4688499⟩,
  ⟨4457965,4688283⟩,
  ⟨4457739,4688066⟩,
  ⟨4457512,4687850⟩,
  ⟨4457285,4687633⟩,
  ⟨4457059,4687417⟩,
  ⟨4456833,4687201⟩,
  ⟨4456607,4686985⟩,
  ⟨4456381,4686769⟩,
  ⟨4456155,4686553⟩,
  ⟨4455929,4686337⟩,
  ⟨4455703,4686122⟩,
  ⟨4455477,4685906⟩,
  ⟨4455252,4685691⟩,
  ⟨4455026,4685476⟩,
  ⟨4454801,4685260⟩,
  ⟨4454576,4685045⟩,
  ⟨4454351,4684830⟩,
  ⟨4454126,4684615⟩,
  ⟨4453901,4684401⟩,
  ⟨4453676,4684186⟩,
  ⟨4453452,4683971⟩,
  ⟨4453227,4683757⟩,
  ⟨4453003,4683543⟩,
  ⟨4452778,4683328⟩,
  ⟨4452554,4683114⟩,
  ⟨4452330,4682900⟩,
  ⟨4452106,4682686⟩,
  ⟨4451882,4682472⟩,
  ⟨4451658,4682259⟩,
  ⟨4451434,4682045⟩
]

theorem screenA433200Block01888_01920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01888 screenA433200Boundary01920 screenA433200Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1888 screenA433200Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01920_01952 : List CellEndpoint := [
  ⟨4451211,4681831⟩,
  ⟨4450987,4681618⟩,
  ⟨4450764,4681405⟩,
  ⟨4450541,4681191⟩,
  ⟨4450318,4680978⟩,
  ⟨4450094,4680765⟩,
  ⟨4449872,4680552⟩,
  ⟨4449649,4680340⟩,
  ⟨4449426,4680127⟩,
  ⟨4449203,4679914⟩,
  ⟨4448981,4679702⟩,
  ⟨4448758,4679489⟩,
  ⟨4448536,4679277⟩,
  ⟨4448314,4679065⟩,
  ⟨4448092,4678853⟩,
  ⟨4447870,4678641⟩,
  ⟨4447648,4678429⟩,
  ⟨4447426,4678217⟩,
  ⟨4447204,4678005⟩,
  ⟨4446983,4677794⟩,
  ⟨4446761,4677582⟩,
  ⟨4446540,4677371⟩,
  ⟨4446318,4677159⟩,
  ⟨4446097,4676948⟩,
  ⟨4445876,4676737⟩,
  ⟨4445655,4676526⟩,
  ⟨4445434,4676315⟩,
  ⟨4445214,4676104⟩,
  ⟨4444993,4675894⟩,
  ⟨4444772,4675683⟩,
  ⟨4444552,4675472⟩,
  ⟨4444332,4675262⟩
]

theorem screenA433200Block01920_01952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01920 screenA433200Boundary01952 screenA433200Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1920 screenA433200Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01952_01984 : List CellEndpoint := [
  ⟨4444111,4675052⟩,
  ⟨4443891,4674841⟩,
  ⟨4443671,4674631⟩,
  ⟨4443451,4674421⟩,
  ⟨4443231,4674211⟩,
  ⟨4443012,4674002⟩,
  ⟨4442792,4673792⟩,
  ⟨4442572,4673582⟩,
  ⟨4442353,4673373⟩,
  ⟨4442134,4673163⟩,
  ⟨4441914,4672954⟩,
  ⟨4441695,4672745⟩,
  ⟨4441476,4672536⟩,
  ⟨4441257,4672327⟩,
  ⟨4441039,4672118⟩,
  ⟨4440820,4671909⟩,
  ⟨4440601,4671700⟩,
  ⟨4440383,4671491⟩,
  ⟨4440164,4671283⟩,
  ⟨4439946,4671074⟩,
  ⟨4439728,4670866⟩,
  ⟨4439510,4670658⟩,
  ⟨4439292,4670450⟩,
  ⟨4439074,4670241⟩,
  ⟨4438856,4670034⟩,
  ⟨4438638,4669826⟩,
  ⟨4438421,4669618⟩,
  ⟨4438203,4669410⟩,
  ⟨4437986,4669203⟩,
  ⟨4437768,4668995⟩,
  ⟨4437551,4668788⟩,
  ⟨4437334,4668580⟩
]

theorem screenA433200Block01952_01984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01952 screenA433200Boundary01984 screenA433200Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1952 screenA433200Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01984_02016 : List CellEndpoint := [
  ⟨4437117,4668373⟩,
  ⟨4436900,4668166⟩,
  ⟨4436683,4667959⟩,
  ⟨4436467,4667752⟩,
  ⟨4436250,4667545⟩,
  ⟨4436033,4667339⟩,
  ⟨4435817,4667132⟩,
  ⟨4435601,4666926⟩,
  ⟨4435384,4666719⟩,
  ⟨4435168,4666513⟩,
  ⟨4434952,4666307⟩,
  ⟨4434736,4666100⟩,
  ⟨4434521,4665894⟩,
  ⟨4434305,4665688⟩,
  ⟨4434089,4665483⟩,
  ⟨4433874,4665277⟩,
  ⟨4433658,4665071⟩,
  ⟨4433443,4664865⟩,
  ⟨4433228,4664660⟩,
  ⟨4433013,4664455⟩,
  ⟨4432797,4664249⟩,
  ⟨4432583,4664044⟩,
  ⟨4432368,4663839⟩,
  ⟨4432153,4663634⟩,
  ⟨4431938,4663429⟩,
  ⟨4431724,4663224⟩,
  ⟨4431509,4663019⟩,
  ⟨4431295,4662815⟩,
  ⟨4431081,4662610⟩,
  ⟨4430867,4662406⟩,
  ⟨4430652,4662201⟩,
  ⟨4430438,4661997⟩
]

theorem screenA433200Block01984_02016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01984 screenA433200Boundary02016 screenA433200Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1984 screenA433200Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02016_02048 : List CellEndpoint := [
  ⟨4430225,4661793⟩,
  ⟨4430011,4661589⟩,
  ⟨4429797,4661385⟩,
  ⟨4429584,4661181⟩,
  ⟨4429370,4660977⟩,
  ⟨4429157,4660774⟩,
  ⟨4428943,4660570⟩,
  ⟨4428730,4660366⟩,
  ⟨4428517,4660163⟩,
  ⟨4428304,4659960⟩,
  ⟨4428091,4659756⟩,
  ⟨4427878,4659553⟩,
  ⟨4427666,4659350⟩,
  ⟨4427453,4659147⟩,
  ⟨4427240,4658944⟩,
  ⟨4427028,4658742⟩,
  ⟨4426816,4658539⟩,
  ⟨4426603,4658336⟩,
  ⟨4426391,4658134⟩,
  ⟨4426179,4657931⟩,
  ⟨4425967,4657729⟩,
  ⟨4425755,4657527⟩,
  ⟨4425544,4657325⟩,
  ⟨4425332,4657123⟩,
  ⟨4425120,4656921⟩,
  ⟨4424909,4656719⟩,
  ⟨4424698,4656517⟩,
  ⟨4424486,4656315⟩,
  ⟨4424275,4656114⟩,
  ⟨4424064,4655912⟩,
  ⟨4423853,4655711⟩,
  ⟨4423642,4655509⟩
]

theorem screenA433200Block02016_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02016 screenA433200Boundary02048 screenA433200Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2016 screenA433200Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01536_01600 : List CellEndpoint := screenA433200Rows01536_01568++screenA433200Rows01568_01600
theorem screenA433200Block01536_01600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01536 screenA433200Boundary01600 screenA433200Rows01536_01600 :=
  screenA433200Block01536_01568.append screenA433200Block01568_01600

def screenA433200Rows01600_01664 : List CellEndpoint := screenA433200Rows01600_01632++screenA433200Rows01632_01664
theorem screenA433200Block01600_01664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01600 screenA433200Boundary01664 screenA433200Rows01600_01664 :=
  screenA433200Block01600_01632.append screenA433200Block01632_01664

def screenA433200Rows01536_01664 : List CellEndpoint := screenA433200Rows01536_01600++screenA433200Rows01600_01664
theorem screenA433200Block01536_01664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01536 screenA433200Boundary01664 screenA433200Rows01536_01664 :=
  screenA433200Block01536_01600.append screenA433200Block01600_01664

def screenA433200Rows01664_01728 : List CellEndpoint := screenA433200Rows01664_01696++screenA433200Rows01696_01728
theorem screenA433200Block01664_01728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01664 screenA433200Boundary01728 screenA433200Rows01664_01728 :=
  screenA433200Block01664_01696.append screenA433200Block01696_01728

def screenA433200Rows01728_01792 : List CellEndpoint := screenA433200Rows01728_01760++screenA433200Rows01760_01792
theorem screenA433200Block01728_01792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01728 screenA433200Boundary01792 screenA433200Rows01728_01792 :=
  screenA433200Block01728_01760.append screenA433200Block01760_01792

def screenA433200Rows01664_01792 : List CellEndpoint := screenA433200Rows01664_01728++screenA433200Rows01728_01792
theorem screenA433200Block01664_01792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01664 screenA433200Boundary01792 screenA433200Rows01664_01792 :=
  screenA433200Block01664_01728.append screenA433200Block01728_01792

def screenA433200Rows01536_01792 : List CellEndpoint := screenA433200Rows01536_01664++screenA433200Rows01664_01792
theorem screenA433200Block01536_01792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01536 screenA433200Boundary01792 screenA433200Rows01536_01792 :=
  screenA433200Block01536_01664.append screenA433200Block01664_01792

def screenA433200Rows01792_01856 : List CellEndpoint := screenA433200Rows01792_01824++screenA433200Rows01824_01856
theorem screenA433200Block01792_01856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01792 screenA433200Boundary01856 screenA433200Rows01792_01856 :=
  screenA433200Block01792_01824.append screenA433200Block01824_01856

def screenA433200Rows01856_01920 : List CellEndpoint := screenA433200Rows01856_01888++screenA433200Rows01888_01920
theorem screenA433200Block01856_01920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01856 screenA433200Boundary01920 screenA433200Rows01856_01920 :=
  screenA433200Block01856_01888.append screenA433200Block01888_01920

def screenA433200Rows01792_01920 : List CellEndpoint := screenA433200Rows01792_01856++screenA433200Rows01856_01920
theorem screenA433200Block01792_01920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01792 screenA433200Boundary01920 screenA433200Rows01792_01920 :=
  screenA433200Block01792_01856.append screenA433200Block01856_01920

def screenA433200Rows01920_01984 : List CellEndpoint := screenA433200Rows01920_01952++screenA433200Rows01952_01984
theorem screenA433200Block01920_01984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01920 screenA433200Boundary01984 screenA433200Rows01920_01984 :=
  screenA433200Block01920_01952.append screenA433200Block01952_01984

def screenA433200Rows01984_02048 : List CellEndpoint := screenA433200Rows01984_02016++screenA433200Rows02016_02048
theorem screenA433200Block01984_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01984 screenA433200Boundary02048 screenA433200Rows01984_02048 :=
  screenA433200Block01984_02016.append screenA433200Block02016_02048

def screenA433200Rows01920_02048 : List CellEndpoint := screenA433200Rows01920_01984++screenA433200Rows01984_02048
theorem screenA433200Block01920_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01920 screenA433200Boundary02048 screenA433200Rows01920_02048 :=
  screenA433200Block01920_01984.append screenA433200Block01984_02048

def screenA433200Rows01792_02048 : List CellEndpoint := screenA433200Rows01792_01920++screenA433200Rows01920_02048
theorem screenA433200Block01792_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01792 screenA433200Boundary02048 screenA433200Rows01792_02048 :=
  screenA433200Block01792_01920.append screenA433200Block01920_02048

def screenA433200Rows01536_02048 : List CellEndpoint := screenA433200Rows01536_01792++screenA433200Rows01792_02048
theorem screenA433200Block01536_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01536 screenA433200Boundary02048 screenA433200Rows01536_02048 :=
  screenA433200Block01536_01792.append screenA433200Block01792_02048

end V8.RealModel.ScreenGrid
