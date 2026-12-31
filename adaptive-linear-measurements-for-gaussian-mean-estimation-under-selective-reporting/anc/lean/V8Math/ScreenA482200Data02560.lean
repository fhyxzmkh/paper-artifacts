import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows02560_02592 : List CellEndpoint := [
  ⟨4349907,4585168⟩,
  ⟨4349736,4585005⟩,
  ⟨4349565,4584842⟩,
  ⟨4349394,4584679⟩,
  ⟨4349223,4584516⟩,
  ⟨4349052,4584353⟩,
  ⟨4348881,4584190⟩,
  ⟨4348710,4584027⟩,
  ⟨4348539,4583864⟩,
  ⟨4348368,4583702⟩,
  ⟨4348198,4583539⟩,
  ⟨4348027,4583376⟩,
  ⟨4347856,4583214⟩,
  ⟨4347686,4583051⟩,
  ⟨4347516,4582889⟩,
  ⟨4347345,4582726⟩,
  ⟨4347175,4582564⟩,
  ⟨4347005,4582402⟩,
  ⟨4346834,4582240⟩,
  ⟨4346664,4582077⟩,
  ⟨4346494,4581915⟩,
  ⟨4346324,4581753⟩,
  ⟨4346154,4581591⟩,
  ⟨4345984,4581429⟩,
  ⟨4345814,4581267⟩,
  ⟨4345645,4581106⟩,
  ⟨4345475,4580944⟩,
  ⟨4345305,4580782⟩,
  ⟨4345136,4580621⟩,
  ⟨4344966,4580459⟩,
  ⟨4344797,4580297⟩,
  ⟨4344627,4580136⟩
]

theorem screenA482200Block02560_02592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02560 screenA482200Boundary02592 screenA482200Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2560 screenA482200Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02592_02624 : List CellEndpoint := [
  ⟨4344458,4579975⟩,
  ⟨4344289,4579813⟩,
  ⟨4344119,4579652⟩,
  ⟨4343950,4579491⟩,
  ⟨4343781,4579329⟩,
  ⟨4343612,4579168⟩,
  ⟨4343443,4579007⟩,
  ⟨4343274,4578846⟩,
  ⟨4343105,4578685⟩,
  ⟨4342936,4578524⟩,
  ⟨4342768,4578364⟩,
  ⟨4342599,4578203⟩,
  ⟨4342430,4578042⟩,
  ⟨4342262,4577881⟩,
  ⟨4342093,4577721⟩,
  ⟨4341925,4577560⟩,
  ⟨4341756,4577400⟩,
  ⟨4341588,4577239⟩,
  ⟨4341419,4577079⟩,
  ⟨4341251,4576919⟩,
  ⟨4341083,4576758⟩,
  ⟨4340915,4576598⟩,
  ⟨4340747,4576438⟩,
  ⟨4340579,4576278⟩,
  ⟨4340411,4576118⟩,
  ⟨4340243,4575958⟩,
  ⟨4340075,4575798⟩,
  ⟨4339907,4575638⟩,
  ⟨4339740,4575478⟩,
  ⟨4339572,4575318⟩,
  ⟨4339404,4575159⟩,
  ⟨4339237,4574999⟩
]

theorem screenA482200Block02592_02624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02592 screenA482200Boundary02624 screenA482200Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2592 screenA482200Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02624_02656 : List CellEndpoint := [
  ⟨4339069,4574839⟩,
  ⟨4338902,4574680⟩,
  ⟨4338735,4574520⟩,
  ⟨4338567,4574361⟩,
  ⟨4338400,4574201⟩,
  ⟨4338233,4574042⟩,
  ⟨4338066,4573883⟩,
  ⟨4337899,4573724⟩,
  ⟨4337732,4573564⟩,
  ⟨4337565,4573405⟩,
  ⟨4337398,4573246⟩,
  ⟨4337231,4573087⟩,
  ⟨4337064,4572928⟩,
  ⟨4336897,4572769⟩,
  ⟨4336731,4572611⟩,
  ⟨4336564,4572452⟩,
  ⟨4336397,4572293⟩,
  ⟨4336231,4572134⟩,
  ⟨4336064,4571976⟩,
  ⟨4335898,4571817⟩,
  ⟨4335732,4571659⟩,
  ⟨4335565,4571500⟩,
  ⟨4335399,4571342⟩,
  ⟨4335233,4571184⟩,
  ⟨4335067,4571025⟩,
  ⟨4334901,4570867⟩,
  ⟨4334735,4570709⟩,
  ⟨4334569,4570551⟩,
  ⟨4334403,4570393⟩,
  ⟨4334237,4570235⟩,
  ⟨4334071,4570077⟩,
  ⟨4333906,4569919⟩
]

theorem screenA482200Block02624_02656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02624 screenA482200Boundary02656 screenA482200Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2624 screenA482200Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02656_02688 : List CellEndpoint := [
  ⟨4333740,4569761⟩,
  ⟨4333575,4569603⟩,
  ⟨4333409,4569446⟩,
  ⟨4333243,4569288⟩,
  ⟨4333078,4569130⟩,
  ⟨4332913,4568973⟩,
  ⟨4332747,4568815⟩,
  ⟨4332582,4568658⟩,
  ⟨4332417,4568500⟩,
  ⟨4332252,4568343⟩,
  ⟨4332087,4568186⟩,
  ⟨4331922,4568028⟩,
  ⟨4331757,4567871⟩,
  ⟨4331592,4567714⟩,
  ⟨4331427,4567557⟩,
  ⟨4331262,4567400⟩,
  ⟨4331097,4567243⟩,
  ⟨4330933,4567086⟩,
  ⟨4330768,4566929⟩,
  ⟨4330603,4566772⟩,
  ⟨4330439,4566616⟩,
  ⟨4330274,4566459⟩,
  ⟨4330110,4566302⟩,
  ⟨4329946,4566146⟩,
  ⟨4329781,4565989⟩,
  ⟨4329617,4565833⟩,
  ⟨4329453,4565676⟩,
  ⟨4329289,4565520⟩,
  ⟨4329125,4565363⟩,
  ⟨4328961,4565207⟩,
  ⟨4328797,4565051⟩,
  ⟨4328633,4564895⟩
]

theorem screenA482200Block02656_02688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02656 screenA482200Boundary02688 screenA482200Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2656 screenA482200Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02688_02720 : List CellEndpoint := [
  ⟨4328469,4564739⟩,
  ⟨4328305,4564582⟩,
  ⟨4328141,4564426⟩,
  ⟨4327978,4564270⟩,
  ⟨4327814,4564115⟩,
  ⟨4327650,4563959⟩,
  ⟨4327487,4563803⟩,
  ⟨4327323,4563647⟩,
  ⟨4327160,4563491⟩,
  ⟨4326996,4563336⟩,
  ⟨4326833,4563180⟩,
  ⟨4326670,4563025⟩,
  ⟨4326507,4562869⟩,
  ⟨4326344,4562714⟩,
  ⟨4326180,4562558⟩,
  ⟨4326017,4562403⟩,
  ⟨4325854,4562248⟩,
  ⟨4325691,4562093⟩,
  ⟨4325529,4561937⟩,
  ⟨4325366,4561782⟩,
  ⟨4325203,4561627⟩,
  ⟨4325040,4561472⟩,
  ⟨4324878,4561317⟩,
  ⟨4324715,4561162⟩,
  ⟨4324552,4561007⟩,
  ⟨4324390,4560853⟩,
  ⟨4324228,4560698⟩,
  ⟨4324065,4560543⟩,
  ⟨4323903,4560389⟩,
  ⟨4323741,4560234⟩,
  ⟨4323578,4560079⟩,
  ⟨4323416,4559925⟩
]

theorem screenA482200Block02688_02720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02688 screenA482200Boundary02720 screenA482200Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2688 screenA482200Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02720_02752 : List CellEndpoint := [
  ⟨4323254,4559770⟩,
  ⟨4323092,4559616⟩,
  ⟨4322930,4559462⟩,
  ⟨4322768,4559307⟩,
  ⟨4322606,4559153⟩,
  ⟨4322444,4558999⟩,
  ⟨4322282,4558845⟩,
  ⟨4322121,4558691⟩,
  ⟨4321959,4558537⟩,
  ⟨4321797,4558383⟩,
  ⟨4321636,4558229⟩,
  ⟨4321474,4558075⟩,
  ⟨4321313,4557921⟩,
  ⟨4321151,4557767⟩,
  ⟨4320990,4557614⟩,
  ⟨4320829,4557460⟩,
  ⟨4320667,4557306⟩,
  ⟨4320506,4557153⟩,
  ⟨4320345,4556999⟩,
  ⟨4320184,4556846⟩,
  ⟨4320023,4556692⟩,
  ⟨4319862,4556539⟩,
  ⟨4319701,4556386⟩,
  ⟨4319540,4556233⟩,
  ⟨4319379,4556079⟩,
  ⟨4319219,4555926⟩,
  ⟨4319058,4555773⟩,
  ⟨4318897,4555620⟩,
  ⟨4318737,4555467⟩,
  ⟨4318576,4555314⟩,
  ⟨4318415,4555161⟩,
  ⟨4318255,4555008⟩
]

theorem screenA482200Block02720_02752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02720 screenA482200Boundary02752 screenA482200Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2720 screenA482200Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02752_02784 : List CellEndpoint := [
  ⟨4318095,4554856⟩,
  ⟨4317934,4554703⟩,
  ⟨4317774,4554550⟩,
  ⟨4317614,4554397⟩,
  ⟨4317453,4554245⟩,
  ⟨4317293,4554092⟩,
  ⟨4317133,4553940⟩,
  ⟨4316973,4553787⟩,
  ⟨4316813,4553635⟩,
  ⟨4316653,4553483⟩,
  ⟨4316493,4553330⟩,
  ⟨4316334,4553178⟩,
  ⟨4316174,4553026⟩,
  ⟨4316014,4552874⟩,
  ⟨4315854,4552722⟩,
  ⟨4315695,4552570⟩,
  ⟨4315535,4552418⟩,
  ⟨4315376,4552266⟩,
  ⟨4315216,4552114⟩,
  ⟨4315057,4551962⟩,
  ⟨4314897,4551810⟩,
  ⟨4314738,4551658⟩,
  ⟨4314579,4551507⟩,
  ⟨4314420,4551355⟩,
  ⟨4314261,4551204⟩,
  ⟨4314101,4551052⟩,
  ⟨4313942,4550901⟩,
  ⟨4313783,4550749⟩,
  ⟨4313624,4550598⟩,
  ⟨4313466,4550446⟩,
  ⟨4313307,4550295⟩,
  ⟨4313148,4550144⟩
]

theorem screenA482200Block02752_02784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02752 screenA482200Boundary02784 screenA482200Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2752 screenA482200Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02784_02816 : List CellEndpoint := [
  ⟨4312989,4549993⟩,
  ⟨4312831,4549842⟩,
  ⟨4312672,4549690⟩,
  ⟨4312513,4549539⟩,
  ⟨4312355,4549388⟩,
  ⟨4312196,4549237⟩,
  ⟨4312038,4549087⟩,
  ⟨4311880,4548936⟩,
  ⟨4311721,4548785⟩,
  ⟨4311563,4548634⟩,
  ⟨4311405,4548484⟩,
  ⟨4311247,4548333⟩,
  ⟨4311088,4548182⟩,
  ⟨4310930,4548032⟩,
  ⟨4310772,4547881⟩,
  ⟨4310614,4547731⟩,
  ⟨4310456,4547580⟩,
  ⟨4310299,4547430⟩,
  ⟨4310141,4547280⟩,
  ⟨4309983,4547129⟩,
  ⟨4309825,4546979⟩,
  ⟨4309668,4546829⟩,
  ⟨4309510,4546679⟩,
  ⟨4309352,4546529⟩,
  ⟨4309195,4546379⟩,
  ⟨4309038,4546229⟩,
  ⟨4308880,4546079⟩,
  ⟨4308723,4545929⟩,
  ⟨4308565,4545779⟩,
  ⟨4308408,4545630⟩,
  ⟨4308251,4545480⟩,
  ⟨4308094,4545330⟩
]

theorem screenA482200Block02784_02816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02784 screenA482200Boundary02816 screenA482200Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2784 screenA482200Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02816_02848 : List CellEndpoint := [
  ⟨4307937,4545181⟩,
  ⟨4307780,4545031⟩,
  ⟨4307623,4544882⟩,
  ⟨4307466,4544732⟩,
  ⟨4307309,4544583⟩,
  ⟨4307152,4544433⟩,
  ⟨4306995,4544284⟩,
  ⟨4306838,4544135⟩,
  ⟨4306682,4543985⟩,
  ⟨4306525,4543836⟩,
  ⟨4306369,4543687⟩,
  ⟨4306212,4543538⟩,
  ⟨4306055,4543389⟩,
  ⟨4305899,4543240⟩,
  ⟨4305743,4543091⟩,
  ⟨4305586,4542942⟩,
  ⟨4305430,4542793⟩,
  ⟨4305274,4542645⟩,
  ⟨4305118,4542496⟩,
  ⟨4304961,4542347⟩,
  ⟨4304805,4542198⟩,
  ⟨4304649,4542050⟩,
  ⟨4304493,4541901⟩,
  ⟨4304337,4541753⟩,
  ⟨4304181,4541604⟩,
  ⟨4304026,4541456⟩,
  ⟨4303870,4541308⟩,
  ⟨4303714,4541159⟩,
  ⟨4303558,4541011⟩,
  ⟨4303403,4540863⟩,
  ⟨4303247,4540715⟩,
  ⟨4303092,4540566⟩
]

theorem screenA482200Block02816_02848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02816 screenA482200Boundary02848 screenA482200Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2816 screenA482200Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02848_02880 : List CellEndpoint := [
  ⟨4302936,4540418⟩,
  ⟨4302781,4540270⟩,
  ⟨4302625,4540122⟩,
  ⟨4302470,4539974⟩,
  ⟨4302315,4539827⟩,
  ⟨4302159,4539679⟩,
  ⟨4302004,4539531⟩,
  ⟨4301849,4539383⟩,
  ⟨4301694,4539235⟩,
  ⟨4301539,4539088⟩,
  ⟨4301384,4538940⟩,
  ⟨4301229,4538793⟩,
  ⟨4301074,4538645⟩,
  ⟨4300919,4538498⟩,
  ⟨4300764,4538350⟩,
  ⟨4300609,4538203⟩,
  ⟨4300455,4538056⟩,
  ⟨4300300,4537908⟩,
  ⟨4300145,4537761⟩,
  ⟨4299991,4537614⟩,
  ⟨4299836,4537467⟩,
  ⟨4299682,4537320⟩,
  ⟨4299527,4537173⟩,
  ⟨4299373,4537026⟩,
  ⟨4299219,4536879⟩,
  ⟨4299065,4536732⟩,
  ⟨4298910,4536585⟩,
  ⟨4298756,4536438⟩,
  ⟨4298602,4536291⟩,
  ⟨4298448,4536145⟩,
  ⟨4298294,4535998⟩,
  ⟨4298140,4535851⟩
]

theorem screenA482200Block02848_02880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02848 screenA482200Boundary02880 screenA482200Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2848 screenA482200Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02880_02912 : List CellEndpoint := [
  ⟨4297986,4535705⟩,
  ⟨4297832,4535558⟩,
  ⟨4297678,4535412⟩,
  ⟨4297524,4535265⟩,
  ⟨4297371,4535119⟩,
  ⟨4297217,4534973⟩,
  ⟨4297063,4534826⟩,
  ⟨4296910,4534680⟩,
  ⟨4296756,4534534⟩,
  ⟨4296603,4534388⟩,
  ⟨4296449,4534242⟩,
  ⟨4296296,4534096⟩,
  ⟨4296143,4533950⟩,
  ⟨4295989,4533804⟩,
  ⟨4295836,4533658⟩,
  ⟨4295683,4533512⟩,
  ⟨4295530,4533366⟩,
  ⟨4295376,4533220⟩,
  ⟨4295223,4533074⟩,
  ⟨4295070,4532929⟩,
  ⟨4294917,4532783⟩,
  ⟨4294764,4532638⟩,
  ⟨4294612,4532492⟩,
  ⟨4294459,4532346⟩,
  ⟨4294306,4532201⟩,
  ⟨4294153,4532056⟩,
  ⟨4294001,4531910⟩,
  ⟨4293848,4531765⟩,
  ⟨4293695,4531620⟩,
  ⟨4293543,4531474⟩,
  ⟨4293390,4531329⟩,
  ⟨4293238,4531184⟩
]

theorem screenA482200Block02880_02912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02880 screenA482200Boundary02912 screenA482200Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2880 screenA482200Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02912_02944 : List CellEndpoint := [
  ⟨4293085,4531039⟩,
  ⟨4292933,4530894⟩,
  ⟨4292781,4530749⟩,
  ⟨4292629,4530604⟩,
  ⟨4292476,4530459⟩,
  ⟨4292324,4530314⟩,
  ⟨4292172,4530169⟩,
  ⟨4292020,4530025⟩,
  ⟨4291868,4529880⟩,
  ⟨4291716,4529735⟩,
  ⟨4291564,4529590⟩,
  ⟨4291412,4529446⟩,
  ⟨4291260,4529301⟩,
  ⟨4291109,4529157⟩,
  ⟨4290957,4529012⟩,
  ⟨4290805,4528868⟩,
  ⟨4290653,4528724⟩,
  ⟨4290502,4528579⟩,
  ⟨4290350,4528435⟩,
  ⟨4290199,4528291⟩,
  ⟨4290047,4528146⟩,
  ⟨4289896,4528002⟩,
  ⟨4289745,4527858⟩,
  ⟨4289593,4527714⟩,
  ⟨4289442,4527570⟩,
  ⟨4289291,4527426⟩,
  ⟨4289140,4527282⟩,
  ⟨4288988,4527138⟩,
  ⟨4288837,4526995⟩,
  ⟨4288686,4526851⟩,
  ⟨4288535,4526707⟩,
  ⟨4288384,4526563⟩
]

theorem screenA482200Block02912_02944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02912 screenA482200Boundary02944 screenA482200Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2912 screenA482200Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02944_02976 : List CellEndpoint := [
  ⟨4288233,4526420⟩,
  ⟨4288083,4526276⟩,
  ⟨4287932,4526132⟩,
  ⟨4287781,4525989⟩,
  ⟨4287630,4525845⟩,
  ⟨4287480,4525702⟩,
  ⟨4287329,4525559⟩,
  ⟨4287178,4525415⟩,
  ⟨4287028,4525272⟩,
  ⟨4286877,4525129⟩,
  ⟨4286727,4524986⟩,
  ⟨4286577,4524842⟩,
  ⟨4286426,4524699⟩,
  ⟨4286276,4524556⟩,
  ⟨4286126,4524413⟩,
  ⟨4285975,4524270⟩,
  ⟨4285825,4524127⟩,
  ⟨4285675,4523984⟩,
  ⟨4285525,4523841⟩,
  ⟨4285375,4523699⟩,
  ⟨4285225,4523556⟩,
  ⟨4285075,4523413⟩,
  ⟨4284925,4523270⟩,
  ⟨4284775,4523128⟩,
  ⟨4284626,4522985⟩,
  ⟨4284476,4522843⟩,
  ⟨4284326,4522700⟩,
  ⟨4284177,4522558⟩,
  ⟨4284027,4522415⟩,
  ⟨4283877,4522273⟩,
  ⟨4283728,4522131⟩,
  ⟨4283578,4521988⟩
]

theorem screenA482200Block02944_02976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02944 screenA482200Boundary02976 screenA482200Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2944 screenA482200Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02976_03008 : List CellEndpoint := [
  ⟨4283429,4521846⟩,
  ⟨4283280,4521704⟩,
  ⟨4283130,4521562⟩,
  ⟨4282981,4521420⟩,
  ⟨4282832,4521277⟩,
  ⟨4282682,4521135⟩,
  ⟨4282533,4520993⟩,
  ⟨4282384,4520852⟩,
  ⟨4282235,4520710⟩,
  ⟨4282086,4520568⟩,
  ⟨4281937,4520426⟩,
  ⟨4281788,4520284⟩,
  ⟨4281639,4520143⟩,
  ⟨4281490,4520001⟩,
  ⟨4281342,4519859⟩,
  ⟨4281193,4519718⟩,
  ⟨4281044,4519576⟩,
  ⟨4280895,4519435⟩,
  ⟨4280747,4519293⟩,
  ⟨4280598,4519152⟩,
  ⟨4280450,4519010⟩,
  ⟨4280301,4518869⟩,
  ⟨4280153,4518728⟩,
  ⟨4280004,4518586⟩,
  ⟨4279856,4518445⟩,
  ⟨4279708,4518304⟩,
  ⟨4279560,4518163⟩,
  ⟨4279411,4518022⟩,
  ⟨4279263,4517881⟩,
  ⟨4279115,4517740⟩,
  ⟨4278967,4517599⟩,
  ⟨4278819,4517458⟩
]

theorem screenA482200Block02976_03008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02976 screenA482200Boundary03008 screenA482200Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2976 screenA482200Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03008_03040 : List CellEndpoint := [
  ⟨4278671,4517317⟩,
  ⟨4278523,4517176⟩,
  ⟨4278375,4517036⟩,
  ⟨4278227,4516895⟩,
  ⟨4278079,4516754⟩,
  ⟨4277932,4516613⟩,
  ⟨4277784,4516473⟩,
  ⟨4277636,4516332⟩,
  ⟨4277489,4516192⟩,
  ⟨4277341,4516051⟩,
  ⟨4277193,4515911⟩,
  ⟨4277046,4515771⟩,
  ⟨4276898,4515630⟩,
  ⟨4276751,4515490⟩,
  ⟨4276604,4515350⟩,
  ⟨4276456,4515209⟩,
  ⟨4276309,4515069⟩,
  ⟨4276162,4514929⟩,
  ⟨4276015,4514789⟩,
  ⟨4275867,4514649⟩,
  ⟨4275720,4514509⟩,
  ⟨4275573,4514369⟩,
  ⟨4275426,4514229⟩,
  ⟨4275279,4514089⟩,
  ⟨4275132,4513949⟩,
  ⟨4274985,4513809⟩,
  ⟨4274839,4513670⟩,
  ⟨4274692,4513530⟩,
  ⟨4274545,4513390⟩,
  ⟨4274398,4513251⟩,
  ⟨4274252,4513111⟩,
  ⟨4274105,4512972⟩
]

theorem screenA482200Block03008_03040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03008 screenA482200Boundary03040 screenA482200Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3008 screenA482200Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03040_03072 : List CellEndpoint := [
  ⟨4273958,4512832⟩,
  ⟨4273812,4512693⟩,
  ⟨4273665,4512553⟩,
  ⟨4273519,4512414⟩,
  ⟨4273373,4512274⟩,
  ⟨4273226,4512135⟩,
  ⟨4273080,4511996⟩,
  ⟨4272934,4511857⟩,
  ⟨4272787,4511718⟩,
  ⟨4272641,4511578⟩,
  ⟨4272495,4511439⟩,
  ⟨4272349,4511300⟩,
  ⟨4272203,4511161⟩,
  ⟨4272057,4511022⟩,
  ⟨4271911,4510883⟩,
  ⟨4271765,4510745⟩,
  ⟨4271619,4510606⟩,
  ⟨4271473,4510467⟩,
  ⟨4271327,4510328⟩,
  ⟨4271182,4510189⟩,
  ⟨4271036,4510051⟩,
  ⟨4270890,4509912⟩,
  ⟨4270745,4509774⟩,
  ⟨4270599,4509635⟩,
  ⟨4270454,4509496⟩,
  ⟨4270308,4509358⟩,
  ⟨4270163,4509220⟩,
  ⟨4270017,4509081⟩,
  ⟨4269872,4508943⟩,
  ⟨4269726,4508805⟩,
  ⟨4269581,4508666⟩,
  ⟨4269436,4508528⟩
]

theorem screenA482200Block03040_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03040 screenA482200Boundary03072 screenA482200Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3040 screenA482200Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02560_02624 : List CellEndpoint := screenA482200Rows02560_02592++screenA482200Rows02592_02624
theorem screenA482200Block02560_02624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02560 screenA482200Boundary02624 screenA482200Rows02560_02624 :=
  screenA482200Block02560_02592.append screenA482200Block02592_02624

def screenA482200Rows02624_02688 : List CellEndpoint := screenA482200Rows02624_02656++screenA482200Rows02656_02688
theorem screenA482200Block02624_02688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02624 screenA482200Boundary02688 screenA482200Rows02624_02688 :=
  screenA482200Block02624_02656.append screenA482200Block02656_02688

def screenA482200Rows02560_02688 : List CellEndpoint := screenA482200Rows02560_02624++screenA482200Rows02624_02688
theorem screenA482200Block02560_02688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02560 screenA482200Boundary02688 screenA482200Rows02560_02688 :=
  screenA482200Block02560_02624.append screenA482200Block02624_02688

def screenA482200Rows02688_02752 : List CellEndpoint := screenA482200Rows02688_02720++screenA482200Rows02720_02752
theorem screenA482200Block02688_02752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02688 screenA482200Boundary02752 screenA482200Rows02688_02752 :=
  screenA482200Block02688_02720.append screenA482200Block02720_02752

def screenA482200Rows02752_02816 : List CellEndpoint := screenA482200Rows02752_02784++screenA482200Rows02784_02816
theorem screenA482200Block02752_02816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02752 screenA482200Boundary02816 screenA482200Rows02752_02816 :=
  screenA482200Block02752_02784.append screenA482200Block02784_02816

def screenA482200Rows02688_02816 : List CellEndpoint := screenA482200Rows02688_02752++screenA482200Rows02752_02816
theorem screenA482200Block02688_02816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02688 screenA482200Boundary02816 screenA482200Rows02688_02816 :=
  screenA482200Block02688_02752.append screenA482200Block02752_02816

def screenA482200Rows02560_02816 : List CellEndpoint := screenA482200Rows02560_02688++screenA482200Rows02688_02816
theorem screenA482200Block02560_02816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02560 screenA482200Boundary02816 screenA482200Rows02560_02816 :=
  screenA482200Block02560_02688.append screenA482200Block02688_02816

def screenA482200Rows02816_02880 : List CellEndpoint := screenA482200Rows02816_02848++screenA482200Rows02848_02880
theorem screenA482200Block02816_02880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02816 screenA482200Boundary02880 screenA482200Rows02816_02880 :=
  screenA482200Block02816_02848.append screenA482200Block02848_02880

def screenA482200Rows02880_02944 : List CellEndpoint := screenA482200Rows02880_02912++screenA482200Rows02912_02944
theorem screenA482200Block02880_02944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02880 screenA482200Boundary02944 screenA482200Rows02880_02944 :=
  screenA482200Block02880_02912.append screenA482200Block02912_02944

def screenA482200Rows02816_02944 : List CellEndpoint := screenA482200Rows02816_02880++screenA482200Rows02880_02944
theorem screenA482200Block02816_02944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02816 screenA482200Boundary02944 screenA482200Rows02816_02944 :=
  screenA482200Block02816_02880.append screenA482200Block02880_02944

def screenA482200Rows02944_03008 : List CellEndpoint := screenA482200Rows02944_02976++screenA482200Rows02976_03008
theorem screenA482200Block02944_03008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02944 screenA482200Boundary03008 screenA482200Rows02944_03008 :=
  screenA482200Block02944_02976.append screenA482200Block02976_03008

def screenA482200Rows03008_03072 : List CellEndpoint := screenA482200Rows03008_03040++screenA482200Rows03040_03072
theorem screenA482200Block03008_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03008 screenA482200Boundary03072 screenA482200Rows03008_03072 :=
  screenA482200Block03008_03040.append screenA482200Block03040_03072

def screenA482200Rows02944_03072 : List CellEndpoint := screenA482200Rows02944_03008++screenA482200Rows03008_03072
theorem screenA482200Block02944_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02944 screenA482200Boundary03072 screenA482200Rows02944_03072 :=
  screenA482200Block02944_03008.append screenA482200Block03008_03072

def screenA482200Rows02816_03072 : List CellEndpoint := screenA482200Rows02816_02944++screenA482200Rows02944_03072
theorem screenA482200Block02816_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02816 screenA482200Boundary03072 screenA482200Rows02816_03072 :=
  screenA482200Block02816_02944.append screenA482200Block02944_03072

def screenA482200Rows02560_03072 : List CellEndpoint := screenA482200Rows02560_02816++screenA482200Rows02816_03072
theorem screenA482200Block02560_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02560 screenA482200Boundary03072 screenA482200Rows02560_03072 :=
  screenA482200Block02560_02816.append screenA482200Block02816_03072

end V8.RealModel.ScreenGrid
