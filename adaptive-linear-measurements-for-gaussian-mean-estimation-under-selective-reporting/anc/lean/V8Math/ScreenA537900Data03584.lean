import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows03584_03616 : List CellEndpoint := [
  ⟨4227259,4468401⟩,
  ⟨4227133,4468282⟩,
  ⟨4227008,4468163⟩,
  ⟨4226882,4468043⟩,
  ⟨4226757,4467924⟩,
  ⟨4226631,4467805⟩,
  ⟨4226506,4467685⟩,
  ⟨4226381,4467566⟩,
  ⟨4226255,4467447⟩,
  ⟨4226130,4467328⟩,
  ⟨4226005,4467209⟩,
  ⟨4225879,4467090⟩,
  ⟨4225754,4466971⟩,
  ⟨4225629,4466852⟩,
  ⟨4225504,4466733⟩,
  ⟨4225379,4466614⟩,
  ⟨4225254,4466495⟩,
  ⟨4225129,4466376⟩,
  ⟨4225004,4466257⟩,
  ⟨4224879,4466138⟩,
  ⟨4224754,4466019⟩,
  ⟨4224629,4465901⟩,
  ⟨4224504,4465782⟩,
  ⟨4224379,4465663⟩,
  ⟨4224254,4465545⟩,
  ⟨4224129,4465426⟩,
  ⟨4224005,4465307⟩,
  ⟨4223880,4465189⟩,
  ⟨4223755,4465070⟩,
  ⟨4223630,4464952⟩,
  ⟨4223506,4464833⟩,
  ⟨4223381,4464715⟩
]

theorem screenA537900Block03584_03616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03584 screenA537900Boundary03616 screenA537900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3584 screenA537900Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03616_03648 : List CellEndpoint := [
  ⟨4223257,4464596⟩,
  ⟨4223132,4464478⟩,
  ⟨4223008,4464359⟩,
  ⟨4222883,4464241⟩,
  ⟨4222759,4464123⟩,
  ⟨4222634,4464004⟩,
  ⟨4222510,4463886⟩,
  ⟨4222385,4463768⟩,
  ⟨4222261,4463650⟩,
  ⟨4222137,4463532⟩,
  ⟨4222013,4463413⟩,
  ⟨4221888,4463295⟩,
  ⟨4221764,4463177⟩,
  ⟨4221640,4463059⟩,
  ⟨4221516,4462941⟩,
  ⟨4221392,4462823⟩,
  ⟨4221268,4462705⟩,
  ⟨4221143,4462587⟩,
  ⟨4221019,4462469⟩,
  ⟨4220895,4462351⟩,
  ⟨4220771,4462234⟩,
  ⟨4220648,4462116⟩,
  ⟨4220524,4461998⟩,
  ⟨4220400,4461880⟩,
  ⟨4220276,4461762⟩,
  ⟨4220152,4461645⟩,
  ⟨4220028,4461527⟩,
  ⟨4219905,4461409⟩,
  ⟨4219781,4461292⟩,
  ⟨4219657,4461174⟩,
  ⟨4219533,4461057⟩,
  ⟨4219410,4460939⟩
]

theorem screenA537900Block03616_03648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03616 screenA537900Boundary03648 screenA537900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3616 screenA537900Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03648_03680 : List CellEndpoint := [
  ⟨4219286,4460822⟩,
  ⟨4219163,4460704⟩,
  ⟨4219039,4460587⟩,
  ⟨4218916,4460469⟩,
  ⟨4218792,4460352⟩,
  ⟨4218669,4460235⟩,
  ⟨4218545,4460117⟩,
  ⟨4218422,4460000⟩,
  ⟨4218299,4459883⟩,
  ⟨4218175,4459766⟩,
  ⟨4218052,4459648⟩,
  ⟨4217929,4459531⟩,
  ⟨4217805,4459414⟩,
  ⟨4217682,4459297⟩,
  ⟨4217559,4459180⟩,
  ⟨4217436,4459063⟩,
  ⟨4217313,4458946⟩,
  ⟨4217190,4458829⟩,
  ⟨4217067,4458712⟩,
  ⟨4216944,4458595⟩,
  ⟨4216821,4458478⟩,
  ⟨4216698,4458361⟩,
  ⟨4216575,4458244⟩,
  ⟨4216452,4458127⟩,
  ⟨4216329,4458011⟩,
  ⟨4216206,4457894⟩,
  ⟨4216083,4457777⟩,
  ⟨4215961,4457660⟩,
  ⟨4215838,4457544⟩,
  ⟨4215715,4457427⟩,
  ⟨4215592,4457310⟩,
  ⟨4215470,4457194⟩
]

theorem screenA537900Block03648_03680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03648 screenA537900Boundary03680 screenA537900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3648 screenA537900Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03680_03712 : List CellEndpoint := [
  ⟨4215347,4457077⟩,
  ⟨4215225,4456961⟩,
  ⟨4215102,4456844⟩,
  ⟨4214979,4456728⟩,
  ⟨4214857,4456611⟩,
  ⟨4214735,4456495⟩,
  ⟨4214612,4456378⟩,
  ⟨4214490,4456262⟩,
  ⟨4214367,4456146⟩,
  ⟨4214245,4456029⟩,
  ⟨4214123,4455913⟩,
  ⟨4214000,4455797⟩,
  ⟨4213878,4455681⟩,
  ⟨4213756,4455565⟩,
  ⟨4213634,4455448⟩,
  ⟨4213511,4455332⟩,
  ⟨4213389,4455216⟩,
  ⟨4213267,4455100⟩,
  ⟨4213145,4454984⟩,
  ⟨4213023,4454868⟩,
  ⟨4212901,4454752⟩,
  ⟨4212779,4454636⟩,
  ⟨4212657,4454520⟩,
  ⟨4212535,4454404⟩,
  ⟨4212413,4454288⟩,
  ⟨4212291,4454172⟩,
  ⟨4212169,4454057⟩,
  ⟨4212048,4453941⟩,
  ⟨4211926,4453825⟩,
  ⟨4211804,4453709⟩,
  ⟨4211682,4453594⟩,
  ⟨4211561,4453478⟩
]

theorem screenA537900Block03680_03712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03680 screenA537900Boundary03712 screenA537900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3680 screenA537900Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03712_03744 : List CellEndpoint := [
  ⟨4211439,4453362⟩,
  ⟨4211317,4453247⟩,
  ⟨4211196,4453131⟩,
  ⟨4211074,4453016⟩,
  ⟨4210953,4452900⟩,
  ⟨4210831,4452785⟩,
  ⟨4210709,4452669⟩,
  ⟨4210588,4452554⟩,
  ⟨4210467,4452438⟩,
  ⟨4210345,4452323⟩,
  ⟨4210224,4452207⟩,
  ⟨4210102,4452092⟩,
  ⟨4209981,4451977⟩,
  ⟨4209860,4451862⟩,
  ⟨4209739,4451746⟩,
  ⟨4209617,4451631⟩,
  ⟨4209496,4451516⟩,
  ⟨4209375,4451401⟩,
  ⟨4209254,4451286⟩,
  ⟨4209133,4451170⟩,
  ⟨4209012,4451055⟩,
  ⟨4208891,4450940⟩,
  ⟨4208770,4450825⟩,
  ⟨4208649,4450710⟩,
  ⟨4208528,4450595⟩,
  ⟨4208407,4450480⟩,
  ⟨4208286,4450365⟩,
  ⟨4208165,4450251⟩,
  ⟨4208044,4450136⟩,
  ⟨4207923,4450021⟩,
  ⟨4207802,4449906⟩,
  ⟨4207682,4449791⟩
]

theorem screenA537900Block03712_03744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03712 screenA537900Boundary03744 screenA537900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3712 screenA537900Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03744_03776 : List CellEndpoint := [
  ⟨4207561,4449677⟩,
  ⟨4207440,4449562⟩,
  ⟨4207320,4449447⟩,
  ⟨4207199,4449332⟩,
  ⟨4207078,4449218⟩,
  ⟨4206958,4449103⟩,
  ⟨4206837,4448989⟩,
  ⟨4206717,4448874⟩,
  ⟨4206596,4448760⟩,
  ⟨4206476,4448645⟩,
  ⟨4206355,4448531⟩,
  ⟨4206235,4448416⟩,
  ⟨4206114,4448302⟩,
  ⟨4205994,4448187⟩,
  ⟨4205874,4448073⟩,
  ⟨4205753,4447959⟩,
  ⟨4205633,4447844⟩,
  ⟨4205513,4447730⟩,
  ⟨4205393,4447616⟩,
  ⟨4205272,4447502⟩,
  ⟨4205152,4447387⟩,
  ⟨4205032,4447273⟩,
  ⟨4204912,4447159⟩,
  ⟨4204792,4447045⟩,
  ⟨4204672,4446931⟩,
  ⟨4204552,4446817⟩,
  ⟨4204432,4446703⟩,
  ⟨4204312,4446589⟩,
  ⟨4204192,4446475⟩,
  ⟨4204072,4446361⟩,
  ⟨4203952,4446247⟩,
  ⟨4203832,4446133⟩
]

theorem screenA537900Block03744_03776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03744 screenA537900Boundary03776 screenA537900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3744 screenA537900Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03776_03808 : List CellEndpoint := [
  ⟨4203713,4446019⟩,
  ⟨4203593,4445906⟩,
  ⟨4203473,4445792⟩,
  ⟨4203353,4445678⟩,
  ⟨4203234,4445564⟩,
  ⟨4203114,4445450⟩,
  ⟨4202994,4445337⟩,
  ⟨4202875,4445223⟩,
  ⟨4202755,4445109⟩,
  ⟨4202636,4444996⟩,
  ⟨4202516,4444882⟩,
  ⟨4202397,4444769⟩,
  ⟨4202277,4444655⟩,
  ⟨4202158,4444542⟩,
  ⟨4202038,4444428⟩,
  ⟨4201919,4444315⟩,
  ⟨4201800,4444201⟩,
  ⟨4201680,4444088⟩,
  ⟨4201561,4443975⟩,
  ⟨4201442,4443861⟩,
  ⟨4201322,4443748⟩,
  ⟨4201203,4443635⟩,
  ⟨4201084,4443521⟩,
  ⟨4200965,4443408⟩,
  ⟨4200846,4443295⟩,
  ⟨4200727,4443182⟩,
  ⟨4200608,4443069⟩,
  ⟨4200489,4442955⟩,
  ⟨4200369,4442842⟩,
  ⟨4200251,4442729⟩,
  ⟨4200132,4442616⟩,
  ⟨4200013,4442503⟩
]

theorem screenA537900Block03776_03808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03776 screenA537900Boundary03808 screenA537900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3776 screenA537900Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03808_03840 : List CellEndpoint := [
  ⟨4199894,4442390⟩,
  ⟨4199775,4442277⟩,
  ⟨4199656,4442164⟩,
  ⟨4199537,4442051⟩,
  ⟨4199418,4441939⟩,
  ⟨4199300,4441826⟩,
  ⟨4199181,4441713⟩,
  ⟨4199062,4441600⟩,
  ⟨4198943,4441487⟩,
  ⟨4198825,4441375⟩,
  ⟨4198706,4441262⟩,
  ⟨4198588,4441149⟩,
  ⟨4198469,4441037⟩,
  ⟨4198351,4440924⟩,
  ⟨4198232,4440811⟩,
  ⟨4198114,4440699⟩,
  ⟨4197995,4440586⟩,
  ⟨4197877,4440474⟩,
  ⟨4197758,4440361⟩,
  ⟨4197640,4440249⟩,
  ⟨4197522,4440136⟩,
  ⟨4197403,4440024⟩,
  ⟨4197285,4439911⟩,
  ⟨4197167,4439799⟩,
  ⟨4197048,4439687⟩,
  ⟨4196930,4439574⟩,
  ⟨4196812,4439462⟩,
  ⟨4196694,4439350⟩,
  ⟨4196576,4439238⟩,
  ⟨4196458,4439125⟩,
  ⟨4196340,4439013⟩,
  ⟨4196222,4438901⟩
]

theorem screenA537900Block03808_03840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03808 screenA537900Boundary03840 screenA537900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3808 screenA537900Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03840_03872 : List CellEndpoint := [
  ⟨4196104,4438789⟩,
  ⟨4195986,4438677⟩,
  ⟨4195868,4438565⟩,
  ⟨4195750,4438453⟩,
  ⟨4195632,4438341⟩,
  ⟨4195514,4438229⟩,
  ⟨4195396,4438117⟩,
  ⟨4195278,4438005⟩,
  ⟨4195161,4437893⟩,
  ⟨4195043,4437781⟩,
  ⟨4194925,4437669⟩,
  ⟨4194807,4437557⟩,
  ⟨4194690,4437445⟩,
  ⟨4194572,4437334⟩,
  ⟨4194454,4437222⟩,
  ⟨4194337,4437110⟩,
  ⟨4194219,4436998⟩,
  ⟨4194102,4436887⟩,
  ⟨4193984,4436775⟩,
  ⟨4193867,4436663⟩,
  ⟨4193749,4436552⟩,
  ⟨4193632,4436440⟩,
  ⟨4193514,4436329⟩,
  ⟨4193397,4436217⟩,
  ⟨4193280,4436106⟩,
  ⟨4193162,4435994⟩,
  ⟨4193045,4435883⟩,
  ⟨4192928,4435771⟩,
  ⟨4192811,4435660⟩,
  ⟨4192693,4435549⟩,
  ⟨4192576,4435437⟩,
  ⟨4192459,4435326⟩
]

theorem screenA537900Block03840_03872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03840 screenA537900Boundary03872 screenA537900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3840 screenA537900Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03872_03904 : List CellEndpoint := [
  ⟨4192342,4435215⟩,
  ⟨4192225,4435103⟩,
  ⟨4192108,4434992⟩,
  ⟨4191991,4434881⟩,
  ⟨4191874,4434770⟩,
  ⟨4191757,4434659⟩,
  ⟨4191640,4434548⟩,
  ⟨4191523,4434436⟩,
  ⟨4191406,4434325⟩,
  ⟨4191289,4434214⟩,
  ⟨4191172,4434103⟩,
  ⟨4191055,4433992⟩,
  ⟨4190938,4433881⟩,
  ⟨4190822,4433770⟩,
  ⟨4190705,4433660⟩,
  ⟨4190588,4433549⟩,
  ⟨4190471,4433438⟩,
  ⟨4190355,4433327⟩,
  ⟨4190238,4433216⟩,
  ⟨4190122,4433105⟩,
  ⟨4190005,4432995⟩,
  ⟨4189888,4432884⟩,
  ⟨4189772,4432773⟩,
  ⟨4189655,4432662⟩,
  ⟨4189539,4432552⟩,
  ⟨4189422,4432441⟩,
  ⟨4189306,4432330⟩,
  ⟨4189190,4432220⟩,
  ⟨4189073,4432109⟩,
  ⟨4188957,4431999⟩,
  ⟨4188841,4431888⟩,
  ⟨4188724,4431778⟩
]

theorem screenA537900Block03872_03904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03872 screenA537900Boundary03904 screenA537900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3872 screenA537900Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03904_03936 : List CellEndpoint := [
  ⟨4188608,4431667⟩,
  ⟨4188492,4431557⟩,
  ⟨4188376,4431447⟩,
  ⟨4188259,4431336⟩,
  ⟨4188143,4431226⟩,
  ⟨4188027,4431116⟩,
  ⟨4187911,4431005⟩,
  ⟨4187795,4430895⟩,
  ⟨4187679,4430785⟩,
  ⟨4187563,4430674⟩,
  ⟨4187447,4430564⟩,
  ⟨4187331,4430454⟩,
  ⟨4187215,4430344⟩,
  ⟨4187099,4430234⟩,
  ⟨4186983,4430124⟩,
  ⟨4186867,4430014⟩,
  ⟨4186751,4429904⟩,
  ⟨4186636,4429794⟩,
  ⟨4186520,4429684⟩,
  ⟨4186404,4429574⟩,
  ⟨4186288,4429464⟩,
  ⟨4186173,4429354⟩,
  ⟨4186057,4429244⟩,
  ⟨4185941,4429134⟩,
  ⟨4185826,4429024⟩,
  ⟨4185710,4428914⟩,
  ⟨4185595,4428805⟩,
  ⟨4185479,4428695⟩,
  ⟨4185363,4428585⟩,
  ⟨4185248,4428475⟩,
  ⟨4185132,4428366⟩,
  ⟨4185017,4428256⟩
]

theorem screenA537900Block03904_03936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03904 screenA537900Boundary03936 screenA537900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3904 screenA537900Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03936_03968 : List CellEndpoint := [
  ⟨4184902,4428146⟩,
  ⟨4184786,4428037⟩,
  ⟨4184671,4427927⟩,
  ⟨4184556,4427818⟩,
  ⟨4184440,4427708⟩,
  ⟨4184325,4427599⟩,
  ⟨4184210,4427489⟩,
  ⟨4184094,4427380⟩,
  ⟨4183979,4427270⟩,
  ⟨4183864,4427161⟩,
  ⟨4183749,4427051⟩,
  ⟨4183634,4426942⟩,
  ⟨4183519,4426833⟩,
  ⟨4183404,4426723⟩,
  ⟨4183289,4426614⟩,
  ⟨4183174,4426505⟩,
  ⟨4183059,4426396⟩,
  ⟨4182944,4426287⟩,
  ⟨4182829,4426177⟩,
  ⟨4182714,4426068⟩,
  ⟨4182599,4425959⟩,
  ⟨4182484,4425850⟩,
  ⟨4182369,4425741⟩,
  ⟨4182254,4425632⟩,
  ⟨4182140,4425523⟩,
  ⟨4182025,4425414⟩,
  ⟨4181910,4425305⟩,
  ⟨4181795,4425196⟩,
  ⟨4181681,4425087⟩,
  ⟨4181566,4424978⟩,
  ⟨4181452,4424869⟩,
  ⟨4181337,4424760⟩
]

theorem screenA537900Block03936_03968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03936 screenA537900Boundary03968 screenA537900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3936 screenA537900Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03968_04000 : List CellEndpoint := [
  ⟨4181222,4424651⟩,
  ⟨4181108,4424543⟩,
  ⟨4180993,4424434⟩,
  ⟨4180879,4424325⟩,
  ⟨4180764,4424216⟩,
  ⟨4180650,4424108⟩,
  ⟨4180535,4423999⟩,
  ⟨4180421,4423890⟩,
  ⟨4180307,4423782⟩,
  ⟨4180192,4423673⟩,
  ⟨4180078,4423565⟩,
  ⟨4179964,4423456⟩,
  ⟨4179849,4423347⟩,
  ⟨4179735,4423239⟩,
  ⟨4179621,4423130⟩,
  ⟨4179507,4423022⟩,
  ⟨4179393,4422914⟩,
  ⟨4179279,4422805⟩,
  ⟨4179164,4422697⟩,
  ⟨4179050,4422588⟩,
  ⟨4178936,4422480⟩,
  ⟨4178822,4422372⟩,
  ⟨4178708,4422263⟩,
  ⟨4178594,4422155⟩,
  ⟨4178480,4422047⟩,
  ⟨4178366,4421939⟩,
  ⟨4178253,4421831⟩,
  ⟨4178139,4421722⟩,
  ⟨4178025,4421614⟩,
  ⟨4177911,4421506⟩,
  ⟨4177797,4421398⟩,
  ⟨4177683,4421290⟩
]

theorem screenA537900Block03968_04000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03968 screenA537900Boundary04000 screenA537900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3968 screenA537900Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04000_04032 : List CellEndpoint := [
  ⟨4177570,4421182⟩,
  ⟨4177456,4421074⟩,
  ⟨4177342,4420966⟩,
  ⟨4177229,4420858⟩,
  ⟨4177115,4420750⟩,
  ⟨4177001,4420642⟩,
  ⟨4176888,4420534⟩,
  ⟨4176774,4420426⟩,
  ⟨4176661,4420319⟩,
  ⟨4176547,4420211⟩,
  ⟨4176434,4420103⟩,
  ⟨4176320,4419995⟩,
  ⟨4176207,4419888⟩,
  ⟨4176093,4419780⟩,
  ⟨4175980,4419672⟩,
  ⟨4175867,4419564⟩,
  ⟨4175753,4419457⟩,
  ⟨4175640,4419349⟩,
  ⟨4175527,4419242⟩,
  ⟨4175413,4419134⟩,
  ⟨4175300,4419026⟩,
  ⟨4175187,4418919⟩,
  ⟨4175074,4418811⟩,
  ⟨4174961,4418704⟩,
  ⟨4174847,4418597⟩,
  ⟨4174734,4418489⟩,
  ⟨4174621,4418382⟩,
  ⟨4174508,4418274⟩,
  ⟨4174395,4418167⟩,
  ⟨4174282,4418060⟩,
  ⟨4174169,4417952⟩,
  ⟨4174056,4417845⟩
]

theorem screenA537900Block04000_04032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04000 screenA537900Boundary04032 screenA537900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4000 screenA537900Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04032_04064 : List CellEndpoint := [
  ⟨4173943,4417738⟩,
  ⟨4173830,4417631⟩,
  ⟨4173717,4417523⟩,
  ⟨4173605,4417416⟩,
  ⟨4173492,4417309⟩,
  ⟨4173379,4417202⟩,
  ⟨4173266,4417095⟩,
  ⟨4173153,4416988⟩,
  ⟨4173041,4416881⟩,
  ⟨4172928,4416774⟩,
  ⟨4172815,4416667⟩,
  ⟨4172703,4416560⟩,
  ⟨4172590,4416453⟩,
  ⟨4172477,4416346⟩,
  ⟨4172365,4416239⟩,
  ⟨4172252,4416132⟩,
  ⟨4172140,4416025⟩,
  ⟨4172027,4415918⟩,
  ⟨4171915,4415811⟩,
  ⟨4171802,4415705⟩,
  ⟨4171690,4415598⟩,
  ⟨4171577,4415491⟩,
  ⟨4171465,4415384⟩,
  ⟨4171353,4415278⟩,
  ⟨4171240,4415171⟩,
  ⟨4171128,4415064⟩,
  ⟨4171016,4414958⟩,
  ⟨4170903,4414851⟩,
  ⟨4170791,4414744⟩,
  ⟨4170679,4414638⟩,
  ⟨4170567,4414531⟩,
  ⟨4170455,4414425⟩
]

theorem screenA537900Block04032_04064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04032 screenA537900Boundary04064 screenA537900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4032 screenA537900Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04064_04096 : List CellEndpoint := [
  ⟨4170343,4414318⟩,
  ⟨4170230,4414212⟩,
  ⟨4170118,4414105⟩,
  ⟨4170006,4413999⟩,
  ⟨4169894,4413893⟩,
  ⟨4169782,4413786⟩,
  ⟨4169670,4413680⟩,
  ⟨4169558,4413574⟩,
  ⟨4169446,4413467⟩,
  ⟨4169334,4413361⟩,
  ⟨4169223,4413255⟩,
  ⟨4169111,4413149⟩,
  ⟨4168999,4413042⟩,
  ⟨4168887,4412936⟩,
  ⟨4168775,4412830⟩,
  ⟨4168664,4412724⟩,
  ⟨4168552,4412618⟩,
  ⟨4168440,4412512⟩,
  ⟨4168328,4412406⟩,
  ⟨4168217,4412300⟩,
  ⟨4168105,4412194⟩,
  ⟨4167994,4412088⟩,
  ⟨4167882,4411982⟩,
  ⟨4167770,4411876⟩,
  ⟨4167659,4411770⟩,
  ⟨4167547,4411664⟩,
  ⟨4167436,4411558⟩,
  ⟨4167324,4411452⟩,
  ⟨4167213,4411346⟩,
  ⟨4167101,4411241⟩,
  ⟨4166990,4411135⟩,
  ⟨4166879,4411029⟩
]

theorem screenA537900Block04064_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04064 screenA537900Boundary04096 screenA537900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4064 screenA537900Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03584_03648 : List CellEndpoint := screenA537900Rows03584_03616++screenA537900Rows03616_03648
theorem screenA537900Block03584_03648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03584 screenA537900Boundary03648 screenA537900Rows03584_03648 :=
  screenA537900Block03584_03616.append screenA537900Block03616_03648

def screenA537900Rows03648_03712 : List CellEndpoint := screenA537900Rows03648_03680++screenA537900Rows03680_03712
theorem screenA537900Block03648_03712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03648 screenA537900Boundary03712 screenA537900Rows03648_03712 :=
  screenA537900Block03648_03680.append screenA537900Block03680_03712

def screenA537900Rows03584_03712 : List CellEndpoint := screenA537900Rows03584_03648++screenA537900Rows03648_03712
theorem screenA537900Block03584_03712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03584 screenA537900Boundary03712 screenA537900Rows03584_03712 :=
  screenA537900Block03584_03648.append screenA537900Block03648_03712

def screenA537900Rows03712_03776 : List CellEndpoint := screenA537900Rows03712_03744++screenA537900Rows03744_03776
theorem screenA537900Block03712_03776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03712 screenA537900Boundary03776 screenA537900Rows03712_03776 :=
  screenA537900Block03712_03744.append screenA537900Block03744_03776

def screenA537900Rows03776_03840 : List CellEndpoint := screenA537900Rows03776_03808++screenA537900Rows03808_03840
theorem screenA537900Block03776_03840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03776 screenA537900Boundary03840 screenA537900Rows03776_03840 :=
  screenA537900Block03776_03808.append screenA537900Block03808_03840

def screenA537900Rows03712_03840 : List CellEndpoint := screenA537900Rows03712_03776++screenA537900Rows03776_03840
theorem screenA537900Block03712_03840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03712 screenA537900Boundary03840 screenA537900Rows03712_03840 :=
  screenA537900Block03712_03776.append screenA537900Block03776_03840

def screenA537900Rows03584_03840 : List CellEndpoint := screenA537900Rows03584_03712++screenA537900Rows03712_03840
theorem screenA537900Block03584_03840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03584 screenA537900Boundary03840 screenA537900Rows03584_03840 :=
  screenA537900Block03584_03712.append screenA537900Block03712_03840

def screenA537900Rows03840_03904 : List CellEndpoint := screenA537900Rows03840_03872++screenA537900Rows03872_03904
theorem screenA537900Block03840_03904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03840 screenA537900Boundary03904 screenA537900Rows03840_03904 :=
  screenA537900Block03840_03872.append screenA537900Block03872_03904

def screenA537900Rows03904_03968 : List CellEndpoint := screenA537900Rows03904_03936++screenA537900Rows03936_03968
theorem screenA537900Block03904_03968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03904 screenA537900Boundary03968 screenA537900Rows03904_03968 :=
  screenA537900Block03904_03936.append screenA537900Block03936_03968

def screenA537900Rows03840_03968 : List CellEndpoint := screenA537900Rows03840_03904++screenA537900Rows03904_03968
theorem screenA537900Block03840_03968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03840 screenA537900Boundary03968 screenA537900Rows03840_03968 :=
  screenA537900Block03840_03904.append screenA537900Block03904_03968

def screenA537900Rows03968_04032 : List CellEndpoint := screenA537900Rows03968_04000++screenA537900Rows04000_04032
theorem screenA537900Block03968_04032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03968 screenA537900Boundary04032 screenA537900Rows03968_04032 :=
  screenA537900Block03968_04000.append screenA537900Block04000_04032

def screenA537900Rows04032_04096 : List CellEndpoint := screenA537900Rows04032_04064++screenA537900Rows04064_04096
theorem screenA537900Block04032_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04032 screenA537900Boundary04096 screenA537900Rows04032_04096 :=
  screenA537900Block04032_04064.append screenA537900Block04064_04096

def screenA537900Rows03968_04096 : List CellEndpoint := screenA537900Rows03968_04032++screenA537900Rows04032_04096
theorem screenA537900Block03968_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03968 screenA537900Boundary04096 screenA537900Rows03968_04096 :=
  screenA537900Block03968_04032.append screenA537900Block04032_04096

def screenA537900Rows03840_04096 : List CellEndpoint := screenA537900Rows03840_03968++screenA537900Rows03968_04096
theorem screenA537900Block03840_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03840 screenA537900Boundary04096 screenA537900Rows03840_04096 :=
  screenA537900Block03840_03968.append screenA537900Block03968_04096

def screenA537900Rows03584_04096 : List CellEndpoint := screenA537900Rows03584_03840++screenA537900Rows03840_04096
theorem screenA537900Block03584_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03584 screenA537900Boundary04096 screenA537900Rows03584_04096 :=
  screenA537900Block03584_03840.append screenA537900Block03840_04096

end V8.RealModel.ScreenGrid
