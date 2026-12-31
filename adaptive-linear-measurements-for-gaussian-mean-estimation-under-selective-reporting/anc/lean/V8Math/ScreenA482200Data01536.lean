import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows01536_01568 : List CellEndpoint := [
  ⟨4568786,4794227⟩,
  ⟨4568513,4793966⟩,
  ⟨4568240,4793705⟩,
  ⟨4567968,4793444⟩,
  ⟨4567696,4793184⟩,
  ⟨4567424,4792923⟩,
  ⟨4567152,4792663⟩,
  ⟨4566880,4792403⟩,
  ⟨4566609,4792143⟩,
  ⟨4566337,4791883⟩,
  ⟨4566066,4791624⟩,
  ⟨4565795,4791364⟩,
  ⟨4565524,4791105⟩,
  ⟨4565253,4790846⟩,
  ⟨4564983,4790587⟩,
  ⟨4564712,4790328⟩,
  ⟨4564442,4790070⟩,
  ⟨4564172,4789811⟩,
  ⟨4563902,4789553⟩,
  ⟨4563632,4789295⟩,
  ⟨4563362,4789037⟩,
  ⟨4563093,4788779⟩,
  ⟨4562824,4788521⟩,
  ⟨4562554,4788263⟩,
  ⟨4562285,4788006⟩,
  ⟨4562017,4787749⟩,
  ⟨4561748,4787492⟩,
  ⟨4561479,4787235⟩,
  ⟨4561211,4786978⟩,
  ⟨4560943,4786721⟩,
  ⟨4560675,4786465⟩,
  ⟨4560407,4786208⟩
]

theorem screenA482200Block01536_01568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01536 screenA482200Boundary01568 screenA482200Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1536 screenA482200Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01568_01600 : List CellEndpoint := [
  ⟨4560139,4785952⟩,
  ⟨4559871,4785696⟩,
  ⟨4559604,4785440⟩,
  ⟨4559337,4785184⟩,
  ⟨4559070,4784929⟩,
  ⟨4558803,4784673⟩,
  ⟨4558536,4784418⟩,
  ⟨4558269,4784163⟩,
  ⟨4558003,4783908⟩,
  ⟨4557736,4783653⟩,
  ⟨4557470,4783398⟩,
  ⟨4557204,4783144⟩,
  ⟨4556938,4782889⟩,
  ⟨4556672,4782635⟩,
  ⟨4556407,4782381⟩,
  ⟨4556141,4782127⟩,
  ⟨4555876,4781873⟩,
  ⟨4555611,4781619⟩,
  ⟨4555346,4781366⟩,
  ⟨4555081,4781112⟩,
  ⟨4554817,4780859⟩,
  ⟨4554552,4780606⟩,
  ⟨4554288,4780353⟩,
  ⟨4554024,4780100⟩,
  ⟨4553759,4779848⟩,
  ⟨4553496,4779595⟩,
  ⟨4553232,4779343⟩,
  ⟨4552968,4779090⟩,
  ⟨4552705,4778838⟩,
  ⟨4552441,4778586⟩,
  ⟨4552178,4778335⟩,
  ⟨4551915,4778083⟩
]

theorem screenA482200Block01568_01600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01568 screenA482200Boundary01600 screenA482200Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1568 screenA482200Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01600_01632 : List CellEndpoint := [
  ⟨4551652,4777832⟩,
  ⟨4551390,4777580⟩,
  ⟨4551127,4777329⟩,
  ⟨4550865,4777078⟩,
  ⟨4550603,4776827⟩,
  ⟨4550340,4776576⟩,
  ⟨4550079,4776326⟩,
  ⟨4549817,4776075⟩,
  ⟨4549555,4775825⟩,
  ⟨4549294,4775575⟩,
  ⟨4549032,4775325⟩,
  ⟨4548771,4775075⟩,
  ⟨4548510,4774825⟩,
  ⟨4548249,4774575⟩,
  ⟨4547988,4774326⟩,
  ⟨4547728,4774077⟩,
  ⟨4547467,4773827⟩,
  ⟨4547207,4773578⟩,
  ⟨4546947,4773329⟩,
  ⟨4546687,4773081⟩,
  ⟨4546427,4772832⟩,
  ⟨4546167,4772584⟩,
  ⟨4545907,4772335⟩,
  ⟨4545648,4772087⟩,
  ⟨4545389,4771839⟩,
  ⟨4545130,4771591⟩,
  ⟨4544871,4771343⟩,
  ⟨4544612,4771096⟩,
  ⟨4544353,4770848⟩,
  ⟨4544094,4770601⟩,
  ⟨4543836,4770354⟩,
  ⟨4543578,4770107⟩
]

theorem screenA482200Block01600_01632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01600 screenA482200Boundary01632 screenA482200Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1600 screenA482200Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01632_01664 : List CellEndpoint := [
  ⟨4543320,4769860⟩,
  ⟨4543062,4769613⟩,
  ⟨4542804,4769366⟩,
  ⟨4542546,4769120⟩,
  ⟨4542289,4768873⟩,
  ⟨4542031,4768627⟩,
  ⟨4541774,4768381⟩,
  ⟨4541517,4768135⟩,
  ⟨4541260,4767889⟩,
  ⟨4541003,4767643⟩,
  ⟨4540746,4767398⟩,
  ⟨4540490,4767152⟩,
  ⟨4540233,4766907⟩,
  ⟨4539977,4766662⟩,
  ⟨4539721,4766417⟩,
  ⟨4539465,4766172⟩,
  ⟨4539209,4765927⟩,
  ⟨4538953,4765683⟩,
  ⟨4538698,4765438⟩,
  ⟨4538442,4765194⟩,
  ⟨4538187,4764950⟩,
  ⟨4537932,4764706⟩,
  ⟨4537677,4764462⟩,
  ⟨4537422,4764218⟩,
  ⟨4537167,4763975⟩,
  ⟨4536913,4763731⟩,
  ⟨4536658,4763488⟩,
  ⟨4536404,4763244⟩,
  ⟨4536150,4763001⟩,
  ⟨4535896,4762758⟩,
  ⟨4535642,4762516⟩,
  ⟨4535388,4762273⟩
]

theorem screenA482200Block01632_01664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01632 screenA482200Boundary01664 screenA482200Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1632 screenA482200Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01664_01696 : List CellEndpoint := [
  ⟨4535135,4762030⟩,
  ⟨4534881,4761788⟩,
  ⟨4534628,4761546⟩,
  ⟨4534375,4761303⟩,
  ⟨4534122,4761061⟩,
  ⟨4533869,4760820⟩,
  ⟨4533616,4760578⟩,
  ⟨4533364,4760336⟩,
  ⟨4533111,4760095⟩,
  ⟨4532859,4759853⟩,
  ⟨4532607,4759612⟩,
  ⟨4532355,4759371⟩,
  ⟨4532103,4759130⟩,
  ⟨4531851,4758889⟩,
  ⟨4531599,4758649⟩,
  ⟨4531348,4758408⟩,
  ⟨4531096,4758168⟩,
  ⟨4530845,4757927⟩,
  ⟨4530594,4757687⟩,
  ⟨4530343,4757447⟩,
  ⟨4530092,4757207⟩,
  ⟨4529841,4756967⟩,
  ⟨4529591,4756728⟩,
  ⟨4529340,4756488⟩,
  ⟨4529090,4756249⟩,
  ⟨4528840,4756010⟩,
  ⟨4528590,4755771⟩,
  ⟨4528340,4755532⟩,
  ⟨4528090,4755293⟩,
  ⟨4527841,4755054⟩,
  ⟨4527591,4754815⟩,
  ⟨4527342,4754577⟩
]

theorem screenA482200Block01664_01696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01664 screenA482200Boundary01696 screenA482200Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1664 screenA482200Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01696_01728 : List CellEndpoint := [
  ⟨4527093,4754339⟩,
  ⟨4526844,4754100⟩,
  ⟨4526595,4753862⟩,
  ⟨4526346,4753624⟩,
  ⟨4526097,4753387⟩,
  ⟨4525849,4753149⟩,
  ⟨4525600,4752911⟩,
  ⟨4525352,4752674⟩,
  ⟨4525104,4752437⟩,
  ⟨4524856,4752199⟩,
  ⟨4524608,4751962⟩,
  ⟨4524360,4751725⟩,
  ⟨4524112,4751489⟩,
  ⟨4523865,4751252⟩,
  ⟨4523618,4751015⟩,
  ⟨4523370,4750779⟩,
  ⟨4523123,4750543⟩,
  ⟨4522876,4750307⟩,
  ⟨4522630,4750071⟩,
  ⟨4522383,4749835⟩,
  ⟨4522136,4749599⟩,
  ⟨4521890,4749363⟩,
  ⟨4521644,4749128⟩,
  ⟨4521397,4748892⟩,
  ⟨4521151,4748657⟩,
  ⟨4520906,4748422⟩,
  ⟨4520660,4748187⟩,
  ⟨4520414,4747952⟩,
  ⟨4520169,4747717⟩,
  ⟨4519923,4747483⟩,
  ⟨4519678,4747248⟩,
  ⟨4519433,4747014⟩
]

theorem screenA482200Block01696_01728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01696 screenA482200Boundary01728 screenA482200Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1696 screenA482200Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01728_01760 : List CellEndpoint := [
  ⟨4519188,4746779⟩,
  ⟨4518943,4746545⟩,
  ⟨4518698,4746311⟩,
  ⟨4518454,4746077⟩,
  ⟨4518209,4745844⟩,
  ⟨4517965,4745610⟩,
  ⟨4517721,4745377⟩,
  ⟨4517477,4745143⟩,
  ⟨4517233,4744910⟩,
  ⟨4516989,4744677⟩,
  ⟨4516745,4744444⟩,
  ⟨4516501,4744211⟩,
  ⟨4516258,4743978⟩,
  ⟨4516015,4743745⟩,
  ⟨4515771,4743513⟩,
  ⟨4515528,4743280⟩,
  ⟨4515285,4743048⟩,
  ⟨4515043,4742816⟩,
  ⟨4514800,4742584⟩,
  ⟨4514557,4742352⟩,
  ⟨4514315,4742120⟩,
  ⟨4514073,4741889⟩,
  ⟨4513831,4741657⟩,
  ⟨4513588,4741426⟩,
  ⟨4513347,4741194⟩,
  ⟨4513105,4740963⟩,
  ⟨4512863,4740732⟩,
  ⟨4512622,4740501⟩,
  ⟨4512380,4740270⟩,
  ⟨4512139,4740040⟩,
  ⟨4511898,4739809⟩,
  ⟨4511657,4739579⟩
]

theorem screenA482200Block01728_01760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01728 screenA482200Boundary01760 screenA482200Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1728 screenA482200Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01760_01792 : List CellEndpoint := [
  ⟨4511416,4739348⟩,
  ⟨4511175,4739118⟩,
  ⟨4510934,4738888⟩,
  ⟨4510694,4738658⟩,
  ⟨4510453,4738428⟩,
  ⟨4510213,4738198⟩,
  ⟨4509973,4737969⟩,
  ⟨4509733,4737739⟩,
  ⟨4509493,4737510⟩,
  ⟨4509253,4737281⟩,
  ⟨4509013,4737051⟩,
  ⟨4508774,4736822⟩,
  ⟨4508534,4736593⟩,
  ⟨4508295,4736365⟩,
  ⟨4508056,4736136⟩,
  ⟨4507817,4735908⟩,
  ⟨4507578,4735679⟩,
  ⟨4507339,4735451⟩,
  ⟨4507100,4735223⟩,
  ⟨4506862,4734995⟩,
  ⟨4506623,4734767⟩,
  ⟨4506385,4734539⟩,
  ⟨4506147,4734311⟩,
  ⟨4505909,4734083⟩,
  ⟨4505671,4733856⟩,
  ⟨4505433,4733629⟩,
  ⟨4505195,4733401⟩,
  ⟨4504958,4733174⟩,
  ⟨4504720,4732947⟩,
  ⟨4504483,4732720⟩,
  ⟨4504246,4732493⟩,
  ⟨4504008,4732267⟩
]

theorem screenA482200Block01760_01792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01760 screenA482200Boundary01792 screenA482200Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1760 screenA482200Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01792_01824 : List CellEndpoint := [
  ⟨4503771,4732040⟩,
  ⟨4503535,4731814⟩,
  ⟨4503298,4731588⟩,
  ⟨4503061,4731361⟩,
  ⟨4502825,4731135⟩,
  ⟨4502588,4730909⟩,
  ⟨4502352,4730683⟩,
  ⟨4502116,4730458⟩,
  ⟨4501880,4730232⟩,
  ⟨4501644,4730007⟩,
  ⟨4501408,4729781⟩,
  ⟨4501172,4729556⟩,
  ⟨4500937,4729331⟩,
  ⟨4500701,4729106⟩,
  ⟨4500466,4728881⟩,
  ⟨4500231,4728656⟩,
  ⟨4499996,4728431⟩,
  ⟨4499761,4728207⟩,
  ⟨4499526,4727982⟩,
  ⟨4499291,4727758⟩,
  ⟨4499057,4727534⟩,
  ⟨4498822,4727309⟩,
  ⟨4498588,4727085⟩,
  ⟨4498354,4726862⟩,
  ⟨4498120,4726638⟩,
  ⟨4497886,4726414⟩,
  ⟨4497652,4726191⟩,
  ⟨4497418,4725967⟩,
  ⟨4497184,4725744⟩,
  ⟨4496951,4725521⟩,
  ⟨4496717,4725297⟩,
  ⟨4496484,4725074⟩
]

theorem screenA482200Block01792_01824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01792 screenA482200Boundary01824 screenA482200Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1792 screenA482200Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01824_01856 : List CellEndpoint := [
  ⟨4496251,4724852⟩,
  ⟨4496018,4724629⟩,
  ⟨4495785,4724406⟩,
  ⟨4495552,4724184⟩,
  ⟨4495319,4723961⟩,
  ⟨4495087,4723739⟩,
  ⟨4494854,4723517⟩,
  ⟨4494622,4723294⟩,
  ⟨4494389,4723072⟩,
  ⟨4494157,4722851⟩,
  ⟨4493925,4722629⟩,
  ⟨4493693,4722407⟩,
  ⟨4493462,4722186⟩,
  ⟨4493230,4721964⟩,
  ⟨4492998,4721743⟩,
  ⟨4492767,4721522⟩,
  ⟨4492536,4721301⟩,
  ⟨4492304,4721080⟩,
  ⟨4492073,4720859⟩,
  ⟨4491842,4720638⟩,
  ⟨4491611,4720417⟩,
  ⟨4491381,4720197⟩,
  ⟨4491150,4719976⟩,
  ⟨4490919,4719756⟩,
  ⟨4490689,4719536⟩,
  ⟨4490459,4719316⟩,
  ⟨4490228,4719096⟩,
  ⟨4489998,4718876⟩,
  ⟨4489768,4718656⟩,
  ⟨4489538,4718436⟩,
  ⟨4489309,4718217⟩,
  ⟨4489079,4717997⟩
]

theorem screenA482200Block01824_01856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01824 screenA482200Boundary01856 screenA482200Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1824 screenA482200Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01856_01888 : List CellEndpoint := [
  ⟨4488850,4717778⟩,
  ⟨4488620,4717559⟩,
  ⟨4488391,4717340⟩,
  ⟨4488162,4717121⟩,
  ⟨4487933,4716902⟩,
  ⟨4487704,4716683⟩,
  ⟨4487475,4716464⟩,
  ⟨4487246,4716246⟩,
  ⟨4487017,4716027⟩,
  ⟨4486789,4715809⟩,
  ⟨4486561,4715590⟩,
  ⟨4486332,4715372⟩,
  ⟨4486104,4715154⟩,
  ⟨4485876,4714936⟩,
  ⟨4485648,4714718⟩,
  ⟨4485420,4714501⟩,
  ⟨4485193,4714283⟩,
  ⟨4484965,4714066⟩,
  ⟨4484737,4713848⟩,
  ⟨4484510,4713631⟩,
  ⟨4484283,4713414⟩,
  ⟨4484056,4713197⟩,
  ⟨4483829,4712980⟩,
  ⟨4483602,4712763⟩,
  ⟨4483375,4712546⟩,
  ⟨4483148,4712329⟩,
  ⟨4482921,4712113⟩,
  ⟨4482695,4711896⟩,
  ⟨4482468,4711680⟩,
  ⟨4482242,4711464⟩,
  ⟨4482016,4711248⟩,
  ⟨4481790,4711032⟩
]

theorem screenA482200Block01856_01888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01856 screenA482200Boundary01888 screenA482200Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1856 screenA482200Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01888_01920 : List CellEndpoint := [
  ⟨4481564,4710816⟩,
  ⟨4481338,4710600⟩,
  ⟨4481112,4710384⟩,
  ⟨4480887,4710169⟩,
  ⟨4480661,4709953⟩,
  ⟨4480436,4709738⟩,
  ⟨4480210,4709522⟩,
  ⟨4479985,4709307⟩,
  ⟨4479760,4709092⟩,
  ⟨4479535,4708877⟩,
  ⟨4479310,4708662⟩,
  ⟨4479085,4708447⟩,
  ⟨4478861,4708233⟩,
  ⟨4478636,4708018⟩,
  ⟨4478412,4707804⟩,
  ⟨4478187,4707589⟩,
  ⟨4477963,4707375⟩,
  ⟨4477739,4707161⟩,
  ⟨4477515,4706947⟩,
  ⟨4477291,4706733⟩,
  ⟨4477067,4706519⟩,
  ⟨4476844,4706305⟩,
  ⟨4476620,4706092⟩,
  ⟨4476397,4705878⟩,
  ⟨4476173,4705665⟩,
  ⟨4475950,4705452⟩,
  ⟨4475727,4705238⟩,
  ⟨4475504,4705025⟩,
  ⟨4475281,4704812⟩,
  ⟨4475058,4704599⟩,
  ⟨4474835,4704386⟩,
  ⟨4474613,4704174⟩
]

theorem screenA482200Block01888_01920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01888 screenA482200Boundary01920 screenA482200Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1888 screenA482200Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01920_01952 : List CellEndpoint := [
  ⟨4474390,4703961⟩,
  ⟨4474168,4703749⟩,
  ⟨4473945,4703536⟩,
  ⟨4473723,4703324⟩,
  ⟨4473501,4703112⟩,
  ⟨4473279,4702900⟩,
  ⟨4473057,4702688⟩,
  ⟨4472835,4702476⟩,
  ⟨4472614,4702264⟩,
  ⟨4472392,4702052⟩,
  ⟨4472170,4701841⟩,
  ⟨4471949,4701629⟩,
  ⟨4471728,4701418⟩,
  ⟨4471507,4701206⟩,
  ⟨4471286,4700995⟩,
  ⟨4471065,4700784⟩,
  ⟨4470844,4700573⟩,
  ⟨4470623,4700362⟩,
  ⟨4470402,4700152⟩,
  ⟨4470182,4699941⟩,
  ⟨4469961,4699730⟩,
  ⟨4469741,4699520⟩,
  ⟨4469521,4699309⟩,
  ⟨4469301,4699099⟩,
  ⟨4469081,4698889⟩,
  ⟨4468861,4698679⟩,
  ⟨4468641,4698469⟩,
  ⟨4468421,4698259⟩,
  ⟨4468202,4698049⟩,
  ⟨4467982,4697839⟩,
  ⟨4467763,4697630⟩,
  ⟨4467543,4697420⟩
]

theorem screenA482200Block01920_01952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01920 screenA482200Boundary01952 screenA482200Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1920 screenA482200Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01952_01984 : List CellEndpoint := [
  ⟨4467324,4697211⟩,
  ⟨4467105,4697002⟩,
  ⟨4466886,4696792⟩,
  ⟨4466667,4696583⟩,
  ⟨4466448,4696374⟩,
  ⟨4466230,4696165⟩,
  ⟨4466011,4695957⟩,
  ⟨4465793,4695748⟩,
  ⟨4465574,4695539⟩,
  ⟨4465356,4695331⟩,
  ⟨4465138,4695122⟩,
  ⟨4464920,4694914⟩,
  ⟨4464702,4694706⟩,
  ⟨4464484,4694498⟩,
  ⟨4464266,4694290⟩,
  ⟨4464049,4694082⟩,
  ⟨4463831,4693874⟩,
  ⟨4463613,4693666⟩,
  ⟨4463396,4693458⟩,
  ⟨4463179,4693251⟩,
  ⟨4462962,4693043⟩,
  ⟨4462745,4692836⟩,
  ⟨4462528,4692629⟩,
  ⟨4462311,4692422⟩,
  ⟨4462094,4692215⟩,
  ⟨4461877,4692008⟩,
  ⟨4461661,4691801⟩,
  ⟨4461444,4691594⟩,
  ⟨4461228,4691387⟩,
  ⟨4461012,4691181⟩,
  ⟨4460795,4690974⟩,
  ⟨4460579,4690768⟩
]

theorem screenA482200Block01952_01984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01952 screenA482200Boundary01984 screenA482200Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1952 screenA482200Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01984_02016 : List CellEndpoint := [
  ⟨4460363,4690562⟩,
  ⟨4460147,4690355⟩,
  ⟨4459932,4690149⟩,
  ⟨4459716,4689943⟩,
  ⟨4459500,4689737⟩,
  ⟨4459285,4689532⟩,
  ⟨4459070,4689326⟩,
  ⟨4458854,4689120⟩,
  ⟨4458639,4688915⟩,
  ⟨4458424,4688709⟩,
  ⟨4458209,4688504⟩,
  ⟨4457994,4688299⟩,
  ⟨4457779,4688094⟩,
  ⟨4457565,4687889⟩,
  ⟨4457350,4687684⟩,
  ⟨4457136,4687479⟩,
  ⟨4456921,4687274⟩,
  ⟨4456707,4687069⟩,
  ⟨4456493,4686865⟩,
  ⟨4456279,4686660⟩,
  ⟨4456065,4686456⟩,
  ⟨4455851,4686251⟩,
  ⟨4455637,4686047⟩,
  ⟨4455423,4685843⟩,
  ⟨4455210,4685639⟩,
  ⟨4454996,4685435⟩,
  ⟨4454783,4685231⟩,
  ⟨4454569,4685028⟩,
  ⟨4454356,4684824⟩,
  ⟨4454143,4684620⟩,
  ⟨4453930,4684417⟩,
  ⟨4453717,4684214⟩
]

theorem screenA482200Block01984_02016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01984 screenA482200Boundary02016 screenA482200Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1984 screenA482200Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02016_02048 : List CellEndpoint := [
  ⟨4453504,4684010⟩,
  ⟨4453291,4683807⟩,
  ⟨4453079,4683604⟩,
  ⟨4452866,4683401⟩,
  ⟨4452654,4683198⟩,
  ⟨4452441,4682995⟩,
  ⟨4452229,4682793⟩,
  ⟨4452017,4682590⟩,
  ⟨4451805,4682387⟩,
  ⟨4451593,4682185⟩,
  ⟨4451381,4681983⟩,
  ⟨4451169,4681780⟩,
  ⟨4450957,4681578⟩,
  ⟨4450746,4681376⟩,
  ⟨4450534,4681174⟩,
  ⟨4450323,4680972⟩,
  ⟨4450111,4680770⟩,
  ⟨4449900,4680569⟩,
  ⟨4449689,4680367⟩,
  ⟨4449478,4680165⟩,
  ⟨4449267,4679964⟩,
  ⟨4449056,4679763⟩,
  ⟨4448846,4679561⟩,
  ⟨4448635,4679360⟩,
  ⟨4448424,4679159⟩,
  ⟨4448214,4678958⟩,
  ⟨4448003,4678757⟩,
  ⟨4447793,4678556⟩,
  ⟨4447583,4678356⟩,
  ⟨4447373,4678155⟩,
  ⟨4447163,4677955⟩,
  ⟨4446953,4677754⟩
]

theorem screenA482200Block02016_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02016 screenA482200Boundary02048 screenA482200Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2016 screenA482200Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01536_01600 : List CellEndpoint := screenA482200Rows01536_01568++screenA482200Rows01568_01600
theorem screenA482200Block01536_01600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01536 screenA482200Boundary01600 screenA482200Rows01536_01600 :=
  screenA482200Block01536_01568.append screenA482200Block01568_01600

def screenA482200Rows01600_01664 : List CellEndpoint := screenA482200Rows01600_01632++screenA482200Rows01632_01664
theorem screenA482200Block01600_01664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01600 screenA482200Boundary01664 screenA482200Rows01600_01664 :=
  screenA482200Block01600_01632.append screenA482200Block01632_01664

def screenA482200Rows01536_01664 : List CellEndpoint := screenA482200Rows01536_01600++screenA482200Rows01600_01664
theorem screenA482200Block01536_01664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01536 screenA482200Boundary01664 screenA482200Rows01536_01664 :=
  screenA482200Block01536_01600.append screenA482200Block01600_01664

def screenA482200Rows01664_01728 : List CellEndpoint := screenA482200Rows01664_01696++screenA482200Rows01696_01728
theorem screenA482200Block01664_01728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01664 screenA482200Boundary01728 screenA482200Rows01664_01728 :=
  screenA482200Block01664_01696.append screenA482200Block01696_01728

def screenA482200Rows01728_01792 : List CellEndpoint := screenA482200Rows01728_01760++screenA482200Rows01760_01792
theorem screenA482200Block01728_01792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01728 screenA482200Boundary01792 screenA482200Rows01728_01792 :=
  screenA482200Block01728_01760.append screenA482200Block01760_01792

def screenA482200Rows01664_01792 : List CellEndpoint := screenA482200Rows01664_01728++screenA482200Rows01728_01792
theorem screenA482200Block01664_01792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01664 screenA482200Boundary01792 screenA482200Rows01664_01792 :=
  screenA482200Block01664_01728.append screenA482200Block01728_01792

def screenA482200Rows01536_01792 : List CellEndpoint := screenA482200Rows01536_01664++screenA482200Rows01664_01792
theorem screenA482200Block01536_01792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01536 screenA482200Boundary01792 screenA482200Rows01536_01792 :=
  screenA482200Block01536_01664.append screenA482200Block01664_01792

def screenA482200Rows01792_01856 : List CellEndpoint := screenA482200Rows01792_01824++screenA482200Rows01824_01856
theorem screenA482200Block01792_01856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01792 screenA482200Boundary01856 screenA482200Rows01792_01856 :=
  screenA482200Block01792_01824.append screenA482200Block01824_01856

def screenA482200Rows01856_01920 : List CellEndpoint := screenA482200Rows01856_01888++screenA482200Rows01888_01920
theorem screenA482200Block01856_01920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01856 screenA482200Boundary01920 screenA482200Rows01856_01920 :=
  screenA482200Block01856_01888.append screenA482200Block01888_01920

def screenA482200Rows01792_01920 : List CellEndpoint := screenA482200Rows01792_01856++screenA482200Rows01856_01920
theorem screenA482200Block01792_01920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01792 screenA482200Boundary01920 screenA482200Rows01792_01920 :=
  screenA482200Block01792_01856.append screenA482200Block01856_01920

def screenA482200Rows01920_01984 : List CellEndpoint := screenA482200Rows01920_01952++screenA482200Rows01952_01984
theorem screenA482200Block01920_01984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01920 screenA482200Boundary01984 screenA482200Rows01920_01984 :=
  screenA482200Block01920_01952.append screenA482200Block01952_01984

def screenA482200Rows01984_02048 : List CellEndpoint := screenA482200Rows01984_02016++screenA482200Rows02016_02048
theorem screenA482200Block01984_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01984 screenA482200Boundary02048 screenA482200Rows01984_02048 :=
  screenA482200Block01984_02016.append screenA482200Block02016_02048

def screenA482200Rows01920_02048 : List CellEndpoint := screenA482200Rows01920_01984++screenA482200Rows01984_02048
theorem screenA482200Block01920_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01920 screenA482200Boundary02048 screenA482200Rows01920_02048 :=
  screenA482200Block01920_01984.append screenA482200Block01984_02048

def screenA482200Rows01792_02048 : List CellEndpoint := screenA482200Rows01792_01920++screenA482200Rows01920_02048
theorem screenA482200Block01792_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01792 screenA482200Boundary02048 screenA482200Rows01792_02048 :=
  screenA482200Block01792_01920.append screenA482200Block01920_02048

def screenA482200Rows01536_02048 : List CellEndpoint := screenA482200Rows01536_01792++screenA482200Rows01792_02048
theorem screenA482200Block01536_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01536 screenA482200Boundary02048 screenA482200Rows01536_02048 :=
  screenA482200Block01536_01792.append screenA482200Block01792_02048

end V8.RealModel.ScreenGrid
