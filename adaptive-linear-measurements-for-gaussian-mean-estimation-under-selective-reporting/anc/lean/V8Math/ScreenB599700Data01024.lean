import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows01024_01056 : List CellEndpoint := [
  ⟨4782312,4998929⟩,
  ⟨4781920,4998553⟩,
  ⟨4781529,4998177⟩,
  ⟨4781138,4997801⟩,
  ⟨4780747,4997425⟩,
  ⟨4780356,4997050⟩,
  ⟨4779966,4996675⟩,
  ⟨4779576,4996301⟩,
  ⟨4779187,4995927⟩,
  ⟨4778798,4995553⟩,
  ⟨4778409,4995180⟩,
  ⟨4778020,4994806⟩,
  ⟨4777632,4994434⟩,
  ⟨4777244,4994061⟩,
  ⟨4776857,4993689⟩,
  ⟨4776470,4993317⟩,
  ⟨4776083,4992946⟩,
  ⟨4775697,4992575⟩,
  ⟨4775311,4992204⟩,
  ⟨4774925,4991834⟩,
  ⟨4774540,4991464⟩,
  ⟨4774155,4991094⟩,
  ⟨4773770,4990724⟩,
  ⟨4773386,4990355⟩,
  ⟨4773002,4989986⟩,
  ⟨4772618,4989618⟩,
  ⟨4772235,4989250⟩,
  ⟨4771852,4988882⟩,
  ⟨4771469,4988514⟩,
  ⟨4771087,4988147⟩,
  ⟨4770705,4987780⟩,
  ⟨4770323,4987414⟩
]

theorem screenB599700Block01024_01056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary01056 screenB599700Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1024 screenB599700Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01056_01088 : List CellEndpoint := [
  ⟨4769942,4987048⟩,
  ⟨4769561,4986682⟩,
  ⟨4769180,4986316⟩,
  ⟨4768800,4985951⟩,
  ⟨4768420,4985586⟩,
  ⟨4768040,4985221⟩,
  ⟨4767661,4984857⟩,
  ⟨4767282,4984493⟩,
  ⟨4766903,4984129⟩,
  ⟨4766525,4983766⟩,
  ⟨4766147,4983403⟩,
  ⟨4765769,4983040⟩,
  ⟨4765392,4982678⟩,
  ⟨4765015,4982316⟩,
  ⟨4764638,4981954⟩,
  ⟨4764262,4981593⟩,
  ⟨4763885,4981232⟩,
  ⟨4763510,4980871⟩,
  ⟨4763134,4980510⟩,
  ⟨4762759,4980150⟩,
  ⟨4762384,4979790⟩,
  ⟨4762010,4979431⟩,
  ⟨4761636,4979071⟩,
  ⟨4761262,4978712⟩,
  ⟨4760888,4978354⟩,
  ⟨4760515,4977995⟩,
  ⟨4760142,4977637⟩,
  ⟨4759770,4977280⟩,
  ⟨4759398,4976922⟩,
  ⟨4759026,4976565⟩,
  ⟨4758654,4976208⟩,
  ⟨4758283,4975852⟩
]

theorem screenB599700Block01056_01088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01056 screenB599700Boundary01088 screenB599700Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1056 screenB599700Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01088_01120 : List CellEndpoint := [
  ⟨4757912,4975495⟩,
  ⟨4757541,4975140⟩,
  ⟨4757171,4974784⟩,
  ⟨4756801,4974429⟩,
  ⟨4756431,4974074⟩,
  ⟨4756062,4973719⟩,
  ⟨4755693,4973365⟩,
  ⟨4755324,4973010⟩,
  ⟨4754955,4972657⟩,
  ⟨4754587,4972303⟩,
  ⟨4754219,4971950⟩,
  ⟨4753852,4971597⟩,
  ⟨4753484,4971245⟩,
  ⟨4753117,4970892⟩,
  ⟨4752751,4970540⟩,
  ⟨4752385,4970188⟩,
  ⟨4752018,4969837⟩,
  ⟨4751653,4969486⟩,
  ⟨4751287,4969135⟩,
  ⟨4750922,4968785⟩,
  ⟨4750557,4968434⟩,
  ⟨4750193,4968084⟩,
  ⟨4749829,4967735⟩,
  ⟨4749465,4967385⟩,
  ⟨4749101,4967036⟩,
  ⟨4748738,4966688⟩,
  ⟨4748375,4966339⟩,
  ⟨4748012,4965991⟩,
  ⟨4747650,4965643⟩,
  ⟨4747288,4965295⟩,
  ⟨4746926,4964948⟩,
  ⟨4746564,4964601⟩
]

theorem screenB599700Block01088_01120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01088 screenB599700Boundary01120 screenB599700Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1088 screenB599700Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01120_01152 : List CellEndpoint := [
  ⟨4746203,4964254⟩,
  ⟨4745842,4963908⟩,
  ⟨4745482,4963562⟩,
  ⟨4745121,4963216⟩,
  ⟨4744761,4962870⟩,
  ⟨4744402,4962525⟩,
  ⟨4744042,4962180⟩,
  ⟨4743683,4961835⟩,
  ⟨4743324,4961490⟩,
  ⟨4742966,4961146⟩,
  ⟨4742607,4960802⟩,
  ⟨4742249,4960459⟩,
  ⟨4741892,4960115⟩,
  ⟨4741534,4959772⟩,
  ⟨4741177,4959430⟩,
  ⟨4740820,4959087⟩,
  ⟨4740464,4958745⟩,
  ⟨4740108,4958403⟩,
  ⟨4739752,4958061⟩,
  ⟨4739396,4957720⟩,
  ⟨4739041,4957379⟩,
  ⟨4738686,4957038⟩,
  ⟨4738331,4956697⟩,
  ⟨4737976,4956357⟩,
  ⟨4737622,4956017⟩,
  ⟨4737268,4955677⟩,
  ⟨4736915,4955338⟩,
  ⟨4736561,4954999⟩,
  ⟨4736208,4954660⟩,
  ⟨4735855,4954321⟩,
  ⟨4735503,4953983⟩,
  ⟨4735150,4953645⟩
]

theorem screenB599700Block01120_01152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01120 screenB599700Boundary01152 screenB599700Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1120 screenB599700Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01152_01184 : List CellEndpoint := [
  ⟨4734799,4953307⟩,
  ⟨4734447,4952969⟩,
  ⟨4734095,4952632⟩,
  ⟨4733744,4952295⟩,
  ⟨4733393,4951958⟩,
  ⟨4733043,4951622⟩,
  ⟨4732693,4951286⟩,
  ⟨4732343,4950950⟩,
  ⟨4731993,4950614⟩,
  ⟨4731643,4950279⟩,
  ⟨4731294,4949944⟩,
  ⟨4730945,4949609⟩,
  ⟨4730597,4949274⟩,
  ⟨4730248,4948940⟩,
  ⟨4729900,4948606⟩,
  ⟨4729553,4948272⟩,
  ⟨4729205,4947939⟩,
  ⟨4728858,4947605⟩,
  ⟨4728511,4947272⟩,
  ⟨4728164,4946940⟩,
  ⟨4727818,4946607⟩,
  ⟨4727472,4946275⟩,
  ⟨4727126,4945943⟩,
  ⟨4726780,4945611⟩,
  ⟨4726435,4945280⟩,
  ⟨4726090,4944949⟩,
  ⟨4725745,4944618⟩,
  ⟨4725400,4944287⟩,
  ⟨4725056,4943957⟩,
  ⟨4724712,4943627⟩,
  ⟨4724368,4943297⟩,
  ⟨4724025,4942967⟩
]

theorem screenB599700Block01152_01184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01152 screenB599700Boundary01184 screenB599700Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1152 screenB599700Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01184_01216 : List CellEndpoint := [
  ⟨4723682,4942638⟩,
  ⟨4723339,4942309⟩,
  ⟨4722996,4941980⟩,
  ⟨4722654,4941651⟩,
  ⟨4722311,4941323⟩,
  ⟨4721970,4940995⟩,
  ⟨4721628,4940667⟩,
  ⟨4721287,4940340⟩,
  ⟨4720946,4940012⟩,
  ⟨4720605,4939685⟩,
  ⟨4720264,4939359⟩,
  ⟨4719924,4939032⟩,
  ⟨4719584,4938706⟩,
  ⟨4719244,4938380⟩,
  ⟨4718905,4938054⟩,
  ⟨4718565,4937729⟩,
  ⟨4718226,4937403⟩,
  ⟨4717888,4937078⟩,
  ⟨4717549,4936754⟩,
  ⟨4717211,4936429⟩,
  ⟨4716873,4936105⟩,
  ⟨4716535,4935781⟩,
  ⟨4716198,4935457⟩,
  ⟨4715861,4935133⟩,
  ⟨4715524,4934810⟩,
  ⟨4715187,4934487⟩,
  ⟨4714851,4934164⟩,
  ⟨4714515,4933842⟩,
  ⟨4714179,4933520⟩,
  ⟨4713843,4933198⟩,
  ⟨4713508,4932876⟩,
  ⟨4713172,4932554⟩
]

theorem screenB599700Block01184_01216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01184 screenB599700Boundary01216 screenB599700Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1184 screenB599700Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01216_01248 : List CellEndpoint := [
  ⟨4712838,4932233⟩,
  ⟨4712503,4931912⟩,
  ⟨4712169,4931591⟩,
  ⟨4711834,4931270⟩,
  ⟨4711501,4930950⟩,
  ⟨4711167,4930630⟩,
  ⟨4710834,4930310⟩,
  ⟨4710500,4929991⟩,
  ⟨4710168,4929671⟩,
  ⟨4709835,4929352⟩,
  ⟨4709503,4929033⟩,
  ⟨4709170,4928715⟩,
  ⟨4708839,4928396⟩,
  ⟨4708507,4928078⟩,
  ⟨4708176,4927760⟩,
  ⟨4707844,4927443⟩,
  ⟨4707514,4927125⟩,
  ⟨4707183,4926808⟩,
  ⟨4706853,4926491⟩,
  ⟨4706522,4926174⟩,
  ⟨4706193,4925858⟩,
  ⟨4705863,4925542⟩,
  ⟨4705533,4925226⟩,
  ⟨4705204,4924910⟩,
  ⟨4704875,4924594⟩,
  ⟨4704547,4924279⟩,
  ⟨4704218,4923964⟩,
  ⟨4703890,4923649⟩,
  ⟨4703562,4923334⟩,
  ⟨4703234,4923020⟩,
  ⟨4702907,4922706⟩,
  ⟨4702580,4922392⟩
]

theorem screenB599700Block01216_01248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01216 screenB599700Boundary01248 screenB599700Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1216 screenB599700Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01248_01280 : List CellEndpoint := [
  ⟨4702253,4922078⟩,
  ⟨4701926,4921765⟩,
  ⟨4701600,4921452⟩,
  ⟨4701273,4921139⟩,
  ⟨4700947,4920826⟩,
  ⟨4700622,4920514⟩,
  ⟨4700296,4920201⟩,
  ⟨4699971,4919889⟩,
  ⟨4699646,4919577⟩,
  ⟨4699321,4919266⟩,
  ⟨4698996,4918955⟩,
  ⟨4698672,4918643⟩,
  ⟨4698348,4918333⟩,
  ⟨4698024,4918022⟩,
  ⟨4697700,4917711⟩,
  ⟨4697377,4917401⟩,
  ⟨4697054,4917091⟩,
  ⟨4696731,4916782⟩,
  ⟨4696408,4916472⟩,
  ⟨4696086,4916163⟩,
  ⟨4695763,4915854⟩,
  ⟨4695441,4915545⟩,
  ⟨4695119,4915236⟩,
  ⟨4694798,4914928⟩,
  ⟨4694477,4914620⟩,
  ⟨4694156,4914312⟩,
  ⟨4693835,4914004⟩,
  ⟨4693514,4913696⟩,
  ⟨4693194,4913389⟩,
  ⟨4692874,4913082⟩,
  ⟨4692554,4912775⟩,
  ⟨4692234,4912469⟩
]

theorem screenB599700Block01248_01280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01248 screenB599700Boundary01280 screenB599700Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1248 screenB599700Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01280_01312 : List CellEndpoint := [
  ⟨4691915,4912162⟩,
  ⟨4691595,4911856⟩,
  ⟨4691276,4911550⟩,
  ⟨4690958,4911244⟩,
  ⟨4690639,4910939⟩,
  ⟨4690321,4910634⟩,
  ⟨4690003,4910329⟩,
  ⟨4689685,4910024⟩,
  ⟨4689367,4909719⟩,
  ⟨4689050,4909415⟩,
  ⟨4688733,4909110⟩,
  ⟨4688416,4908807⟩,
  ⟨4688099,4908503⟩,
  ⟨4687782,4908199⟩,
  ⟨4687466,4907896⟩,
  ⟨4687150,4907593⟩,
  ⟨4686834,4907290⟩,
  ⟨4686519,4906987⟩,
  ⟨4686203,4906685⟩,
  ⟨4685888,4906383⟩,
  ⟨4685573,4906081⟩,
  ⟨4685258,4905779⟩,
  ⟨4684944,4905477⟩,
  ⟨4684630,4905176⟩,
  ⟨4684316,4904875⟩,
  ⟨4684002,4904574⟩,
  ⟨4683688,4904273⟩,
  ⟨4683375,4903972⟩,
  ⟨4683062,4903672⟩,
  ⟨4682749,4903372⟩,
  ⟨4682436,4903072⟩,
  ⟨4682123,4902772⟩
]

theorem screenB599700Block01280_01312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01280 screenB599700Boundary01312 screenB599700Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1280 screenB599700Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01312_01344 : List CellEndpoint := [
  ⟨4681811,4902473⟩,
  ⟨4681499,4902174⟩,
  ⟨4681187,4901875⟩,
  ⟨4680875,4901576⟩,
  ⟨4680564,4901277⟩,
  ⟨4680253,4900979⟩,
  ⟨4679942,4900681⟩,
  ⟨4679631,4900383⟩,
  ⟨4679321,4900085⟩,
  ⟨4679010,4899787⟩,
  ⟨4678700,4899490⟩,
  ⟨4678390,4899193⟩,
  ⟨4678081,4898896⟩,
  ⟨4677771,4898599⟩,
  ⟨4677462,4898303⟩,
  ⟨4677153,4898006⟩,
  ⟨4676844,4897710⟩,
  ⟨4676535,4897414⟩,
  ⟨4676227,4897118⟩,
  ⟨4675919,4896823⟩,
  ⟨4675611,4896528⟩,
  ⟨4675303,4896233⟩,
  ⟨4674995,4895938⟩,
  ⟨4674688,4895643⟩,
  ⟨4674381,4895349⟩,
  ⟨4674074,4895054⟩,
  ⟨4673767,4894760⟩,
  ⟨4673461,4894466⟩,
  ⟨4673154,4894173⟩,
  ⟨4672848,4893879⟩,
  ⟨4672543,4893586⟩,
  ⟨4672237,4893293⟩
]

theorem screenB599700Block01312_01344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01312 screenB599700Boundary01344 screenB599700Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1312 screenB599700Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01344_01376 : List CellEndpoint := [
  ⟨4671931,4893000⟩,
  ⟨4671626,4892707⟩,
  ⟨4671321,4892415⟩,
  ⟨4671016,4892123⟩,
  ⟨4670712,4891831⟩,
  ⟨4670407,4891539⟩,
  ⟨4670103,4891247⟩,
  ⟨4669799,4890956⟩,
  ⟨4669495,4890664⟩,
  ⟨4669192,4890373⟩,
  ⟨4668888,4890082⟩,
  ⟨4668585,4889792⟩,
  ⟨4668282,4889501⟩,
  ⟨4667979,4889211⟩,
  ⟨4667677,4888921⟩,
  ⟨4667374,4888631⟩,
  ⟨4667072,4888342⟩,
  ⟨4666770,4888052⟩,
  ⟨4666469,4887763⟩,
  ⟨4666167,4887474⟩,
  ⟨4665866,4887185⟩,
  ⟨4665565,4886896⟩,
  ⟨4665264,4886608⟩,
  ⟨4664963,4886319⟩,
  ⟨4664662,4886031⟩,
  ⟨4664362,4885743⟩,
  ⟨4664062,4885456⟩,
  ⟨4663762,4885168⟩,
  ⟨4663462,4884881⟩,
  ⟨4663163,4884594⟩,
  ⟨4662863,4884307⟩,
  ⟨4662564,4884020⟩
]

theorem screenB599700Block01344_01376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01344 screenB599700Boundary01376 screenB599700Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1344 screenB599700Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01376_01408 : List CellEndpoint := [
  ⟨4662265,4883733⟩,
  ⟨4661967,4883447⟩,
  ⟨4661668,4883161⟩,
  ⟨4661370,4882875⟩,
  ⟨4661072,4882589⟩,
  ⟨4660774,4882304⟩,
  ⟨4660476,4882018⟩,
  ⟨4660178,4881733⟩,
  ⟨4659881,4881448⟩,
  ⟨4659584,4881163⟩,
  ⟨4659287,4880879⟩,
  ⟨4658990,4880594⟩,
  ⟨4658694,4880310⟩,
  ⟨4658397,4880026⟩,
  ⟨4658101,4879742⟩,
  ⟨4657805,4879458⟩,
  ⟨4657509,4879175⟩,
  ⟨4657214,4878891⟩,
  ⟨4656919,4878608⟩,
  ⟨4656623,4878325⟩,
  ⟨4656328,4878043⟩,
  ⟨4656034,4877760⟩,
  ⟨4655739,4877478⟩,
  ⟨4655445,4877195⟩,
  ⟨4655150,4876913⟩,
  ⟨4654856,4876632⟩,
  ⟨4654562,4876350⟩,
  ⟨4654269,4876069⟩,
  ⟨4653975,4875787⟩,
  ⟨4653682,4875506⟩,
  ⟨4653389,4875225⟩,
  ⟨4653096,4874945⟩
]

theorem screenB599700Block01376_01408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01376 screenB599700Boundary01408 screenB599700Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1376 screenB599700Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01408_01440 : List CellEndpoint := [
  ⟨4652803,4874664⟩,
  ⟨4652511,4874384⟩,
  ⟨4652219,4874104⟩,
  ⟨4651927,4873824⟩,
  ⟨4651635,4873544⟩,
  ⟨4651343,4873264⟩,
  ⟨4651051,4872985⟩,
  ⟨4650760,4872706⟩,
  ⟨4650469,4872427⟩,
  ⟨4650178,4872148⟩,
  ⟨4649887,4871869⟩,
  ⟨4649596,4871591⟩,
  ⟨4649306,4871312⟩,
  ⟨4649016,4871034⟩,
  ⟨4648726,4870756⟩,
  ⟨4648436,4870478⟩,
  ⟨4648146,4870201⟩,
  ⟨4647857,4869923⟩,
  ⟨4647568,4869646⟩,
  ⟨4647278,4869369⟩,
  ⟨4646990,4869092⟩,
  ⟨4646701,4868815⟩,
  ⟨4646412,4868539⟩,
  ⟨4646124,4868263⟩,
  ⟨4645836,4867986⟩,
  ⟨4645548,4867710⟩,
  ⟨4645260,4867435⟩,
  ⟨4644972,4867159⟩,
  ⟨4644685,4866883⟩,
  ⟨4644398,4866608⟩,
  ⟨4644110,4866333⟩,
  ⟨4643824,4866058⟩
]

theorem screenB599700Block01408_01440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01408 screenB599700Boundary01440 screenB599700Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1408 screenB599700Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01440_01472 : List CellEndpoint := [
  ⟨4643537,4865783⟩,
  ⟨4643250,4865509⟩,
  ⟨4642964,4865234⟩,
  ⟨4642678,4864960⟩,
  ⟨4642392,4864686⟩,
  ⟨4642106,4864412⟩,
  ⟨4641820,4864139⟩,
  ⟨4641535,4863865⟩,
  ⟨4641250,4863592⟩,
  ⟨4640965,4863319⟩,
  ⟨4640680,4863046⟩,
  ⟨4640395,4862773⟩,
  ⟨4640111,4862500⟩,
  ⟨4639826,4862228⟩,
  ⟨4639542,4861955⟩,
  ⟨4639258,4861683⟩,
  ⟨4638974,4861411⟩,
  ⟨4638691,4861140⟩,
  ⟨4638407,4860868⟩,
  ⟨4638124,4860596⟩,
  ⟨4637841,4860325⟩,
  ⟨4637558,4860054⟩,
  ⟨4637275,4859783⟩,
  ⟨4636992,4859512⟩,
  ⟨4636710,4859242⟩,
  ⟨4636428,4858971⟩,
  ⟨4636146,4858701⟩,
  ⟨4635864,4858431⟩,
  ⟨4635582,4858161⟩,
  ⟨4635301,4857892⟩,
  ⟨4635019,4857622⟩,
  ⟨4634738,4857353⟩
]

theorem screenB599700Block01440_01472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01440 screenB599700Boundary01472 screenB599700Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1440 screenB599700Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01472_01504 : List CellEndpoint := [
  ⟨4634457,4857083⟩,
  ⟨4634176,4856814⟩,
  ⟨4633896,4856545⟩,
  ⟨4633615,4856277⟩,
  ⟨4633335,4856008⟩,
  ⟨4633055,4855740⟩,
  ⟨4632775,4855472⟩,
  ⟨4632495,4855204⟩,
  ⟨4632216,4854936⟩,
  ⟨4631936,4854668⟩,
  ⟨4631657,4854400⟩,
  ⟨4631378,4854133⟩,
  ⟨4631099,4853866⟩,
  ⟨4630820,4853599⟩,
  ⟨4630542,4853332⟩,
  ⟨4630263,4853065⟩,
  ⟨4629985,4852799⟩,
  ⟨4629707,4852532⟩,
  ⟨4629429,4852266⟩,
  ⟨4629152,4852000⟩,
  ⟨4628874,4851734⟩,
  ⟨4628597,4851468⟩,
  ⟨4628319,4851203⟩,
  ⟨4628042,4850937⟩,
  ⟨4627766,4850672⟩,
  ⟨4627489,4850407⟩,
  ⟨4627212,4850142⟩,
  ⟨4626936,4849878⟩,
  ⟨4626660,4849613⟩,
  ⟨4626384,4849349⟩,
  ⟨4626108,4849084⟩,
  ⟨4625832,4848820⟩
]

theorem screenB599700Block01472_01504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01472 screenB599700Boundary01504 screenB599700Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1472 screenB599700Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01504_01536 : List CellEndpoint := [
  ⟨4625557,4848556⟩,
  ⟨4625282,4848293⟩,
  ⟨4625006,4848029⟩,
  ⟨4624731,4847766⟩,
  ⟨4624457,4847502⟩,
  ⟨4624182,4847239⟩,
  ⟨4623907,4846976⟩,
  ⟨4623633,4846713⟩,
  ⟨4623359,4846451⟩,
  ⟨4623085,4846188⟩,
  ⟨4622811,4845926⟩,
  ⟨4622537,4845664⟩,
  ⟨4622264,4845402⟩,
  ⟨4621991,4845140⟩,
  ⟨4621717,4844878⟩,
  ⟨4621444,4844617⟩,
  ⟨4621172,4844356⟩,
  ⟨4620899,4844094⟩,
  ⟨4620626,4843833⟩,
  ⟨4620354,4843572⟩,
  ⟨4620082,4843312⟩,
  ⟨4619810,4843051⟩,
  ⟨4619538,4842791⟩,
  ⟨4619266,4842530⟩,
  ⟨4618995,4842270⟩,
  ⟨4618723,4842010⟩,
  ⟨4618452,4841751⟩,
  ⟨4618181,4841491⟩,
  ⟨4617910,4841232⟩,
  ⟨4617640,4840972⟩,
  ⟨4617369,4840713⟩,
  ⟨4617099,4840454⟩
]

theorem screenB599700Block01504_01536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01504 screenB599700Boundary01536 screenB599700Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1504 screenB599700Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01536_01568 : List CellEndpoint := [
  ⟨4616828,4840195⟩,
  ⟨4616558,4839937⟩,
  ⟨4616288,4839678⟩,
  ⟨4616019,4839420⟩,
  ⟨4615749,4839162⟩,
  ⟨4615480,4838903⟩,
  ⟨4615210,4838646⟩,
  ⟨4614941,4838388⟩,
  ⟨4614672,4838130⟩,
  ⟨4614404,4837873⟩,
  ⟨4614135,4837616⟩,
  ⟨4613866,4837358⟩,
  ⟨4613598,4837101⟩,
  ⟨4613330,4836845⟩,
  ⟨4613062,4836588⟩,
  ⟨4612794,4836331⟩,
  ⟨4612527,4836075⟩,
  ⟨4612259,4835819⟩,
  ⟨4611992,4835563⟩,
  ⟨4611724,4835307⟩,
  ⟨4611457,4835051⟩,
  ⟨4611190,4834795⟩,
  ⟨4610924,4834540⟩,
  ⟨4610657,4834285⟩,
  ⟨4610391,4834030⟩,
  ⟨4610125,4833775⟩,
  ⟨4609858,4833520⟩,
  ⟨4609592,4833265⟩,
  ⟨4609327,4833010⟩,
  ⟨4609061,4832756⟩,
  ⟨4608796,4832502⟩,
  ⟨4608530,4832248⟩
]

theorem screenB599700Block01536_01568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01536 screenB599700Boundary01568 screenB599700Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1536 screenB599700Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01568_01600 : List CellEndpoint := [
  ⟨4608265,4831994⟩,
  ⟨4608000,4831740⟩,
  ⟨4607735,4831486⟩,
  ⟨4607470,4831233⟩,
  ⟨4607206,4830979⟩,
  ⟨4606941,4830726⟩,
  ⟨4606677,4830473⟩,
  ⟨4606413,4830220⟩,
  ⟨4606149,4829967⟩,
  ⟨4605885,4829715⟩,
  ⟨4605622,4829462⟩,
  ⟨4605358,4829210⟩,
  ⟨4605095,4828958⟩,
  ⟨4604832,4828706⟩,
  ⟨4604569,4828454⟩,
  ⟨4604306,4828202⟩,
  ⟨4604043,4827951⟩,
  ⟨4603781,4827699⟩,
  ⟨4603518,4827448⟩,
  ⟨4603256,4827197⟩,
  ⟨4602994,4826946⟩,
  ⟨4602732,4826695⟩,
  ⟨4602470,4826444⟩,
  ⟨4602208,4826194⟩,
  ⟨4601947,4825943⟩,
  ⟨4601686,4825693⟩,
  ⟨4601424,4825443⟩,
  ⟨4601163,4825193⟩,
  ⟨4600902,4824943⟩,
  ⟨4600642,4824693⟩,
  ⟨4600381,4824444⟩,
  ⟨4600121,4824195⟩
]

theorem screenB599700Block01568_01600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01568 screenB599700Boundary01600 screenB599700Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1568 screenB599700Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01600_01632 : List CellEndpoint := [
  ⟨4599860,4823945⟩,
  ⟨4599600,4823696⟩,
  ⟨4599340,4823447⟩,
  ⟨4599080,4823198⟩,
  ⟨4598821,4822950⟩,
  ⟨4598561,4822701⟩,
  ⟨4598302,4822453⟩,
  ⟨4598042,4822204⟩,
  ⟨4597783,4821956⟩,
  ⟨4597524,4821708⟩,
  ⟨4597265,4821461⟩,
  ⟨4597007,4821213⟩,
  ⟨4596748,4820965⟩,
  ⟨4596490,4820718⟩,
  ⟨4596232,4820471⟩,
  ⟨4595973,4820224⟩,
  ⟨4595715,4819977⟩,
  ⟨4595458,4819730⟩,
  ⟨4595200,4819483⟩,
  ⟨4594943,4819237⟩,
  ⟨4594685,4818990⟩,
  ⟨4594428,4818744⟩,
  ⟨4594171,4818498⟩,
  ⟨4593914,4818252⟩,
  ⟨4593657,4818006⟩,
  ⟨4593401,4817760⟩,
  ⟨4593144,4817515⟩,
  ⟨4592888,4817269⟩,
  ⟨4592631,4817024⟩,
  ⟨4592375,4816779⟩,
  ⟨4592120,4816534⟩,
  ⟨4591864,4816289⟩
]

theorem screenB599700Block01600_01632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01600 screenB599700Boundary01632 screenB599700Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1600 screenB599700Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01632_01664 : List CellEndpoint := [
  ⟨4591608,4816044⟩,
  ⟨4591353,4815799⟩,
  ⟨4591097,4815555⟩,
  ⟨4590842,4815311⟩,
  ⟨4590587,4815066⟩,
  ⟨4590332,4814822⟩,
  ⟨4590077,4814579⟩,
  ⟨4589823,4814335⟩,
  ⟨4589568,4814091⟩,
  ⟨4589314,4813848⟩,
  ⟨4589060,4813604⟩,
  ⟨4588806,4813361⟩,
  ⟨4588552,4813118⟩,
  ⟨4588298,4812875⟩,
  ⟨4588044,4812632⟩,
  ⟨4587791,4812389⟩,
  ⟨4587537,4812147⟩,
  ⟨4587284,4811905⟩,
  ⟨4587031,4811662⟩,
  ⟨4586778,4811420⟩,
  ⟨4586525,4811178⟩,
  ⟨4586273,4810936⟩,
  ⟨4586020,4810695⟩,
  ⟨4585768,4810453⟩,
  ⟨4585516,4810211⟩,
  ⟨4585264,4809970⟩,
  ⟨4585012,4809729⟩,
  ⟨4584760,4809488⟩,
  ⟨4584508,4809247⟩,
  ⟨4584257,4809006⟩,
  ⟨4584005,4808766⟩,
  ⟨4583754,4808525⟩
]

theorem screenB599700Block01632_01664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01632 screenB599700Boundary01664 screenB599700Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1632 screenB599700Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01664_01696 : List CellEndpoint := [
  ⟨4583503,4808285⟩,
  ⟨4583252,4808044⟩,
  ⟨4583001,4807804⟩,
  ⟨4582750,4807564⟩,
  ⟨4582500,4807324⟩,
  ⟨4582249,4807085⟩,
  ⟨4581999,4806845⟩,
  ⟨4581749,4806606⟩,
  ⟨4581499,4806366⟩,
  ⟨4581249,4806127⟩,
  ⟨4580999,4805888⟩,
  ⟨4580750,4805649⟩,
  ⟨4580500,4805410⟩,
  ⟨4580251,4805172⟩,
  ⟨4580001,4804933⟩,
  ⟨4579752,4804695⟩,
  ⟨4579503,4804456⟩,
  ⟨4579255,4804218⟩,
  ⟨4579006,4803980⟩,
  ⟨4578758,4803742⟩,
  ⟨4578509,4803505⟩,
  ⟨4578261,4803267⟩,
  ⟨4578013,4803029⟩,
  ⟨4577765,4802792⟩,
  ⟨4577517,4802555⟩,
  ⟨4577269,4802318⟩,
  ⟨4577022,4802081⟩,
  ⟨4576774,4801844⟩,
  ⟨4576527,4801607⟩,
  ⟨4576280,4801371⟩,
  ⟨4576033,4801134⟩,
  ⟨4575786,4800898⟩
]

theorem screenB599700Block01664_01696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01664 screenB599700Boundary01696 screenB599700Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1664 screenB599700Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01696_01728 : List CellEndpoint := [
  ⟨4575539,4800662⟩,
  ⟨4575292,4800426⟩,
  ⟨4575046,4800190⟩,
  ⟨4574799,4799954⟩,
  ⟨4574553,4799718⟩,
  ⟨4574307,4799483⟩,
  ⟨4574061,4799247⟩,
  ⟨4573815,4799012⟩,
  ⟨4573569,4798777⟩,
  ⟨4573324,4798542⟩,
  ⟨4573078,4798307⟩,
  ⟨4572833,4798072⟩,
  ⟨4572588,4797837⟩,
  ⟨4572343,4797603⟩,
  ⟨4572098,4797368⟩,
  ⟨4571853,4797134⟩,
  ⟨4571608,4796900⟩,
  ⟨4571364,4796666⟩,
  ⟨4571119,4796432⟩,
  ⟨4570875,4796198⟩,
  ⟨4570631,4795964⟩,
  ⟨4570387,4795731⟩,
  ⟨4570143,4795497⟩,
  ⟨4569899,4795264⟩,
  ⟨4569656,4795031⟩,
  ⟨4569412,4794798⟩,
  ⟨4569169,4794565⟩,
  ⟨4568926,4794332⟩,
  ⟨4568683,4794100⟩,
  ⟨4568440,4793867⟩,
  ⟨4568197,4793635⟩,
  ⟨4567954,4793402⟩
]

theorem screenB599700Block01696_01728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01696 screenB599700Boundary01728 screenB599700Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1696 screenB599700Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01728_01760 : List CellEndpoint := [
  ⟨4567711,4793170⟩,
  ⟨4567469,4792938⟩,
  ⟨4567227,4792706⟩,
  ⟨4566984,4792474⟩,
  ⟨4566742,4792243⟩,
  ⟨4566500,4792011⟩,
  ⟨4566258,4791780⟩,
  ⟨4566017,4791549⟩,
  ⟨4565775,4791317⟩,
  ⟨4565534,4791086⟩,
  ⟨4565292,4790855⟩,
  ⟨4565051,4790625⟩,
  ⟨4564810,4790394⟩,
  ⟨4564569,4790163⟩,
  ⟨4564328,4789933⟩,
  ⟨4564088,4789703⟩,
  ⟨4563847,4789472⟩,
  ⟨4563607,4789242⟩,
  ⟨4563366,4789012⟩,
  ⟨4563126,4788783⟩,
  ⟨4562886,4788553⟩,
  ⟨4562646,4788323⟩,
  ⟨4562406,4788094⟩,
  ⟨4562167,4787864⟩,
  ⟨4561927,4787635⟩,
  ⟨4561688,4787406⟩,
  ⟨4561449,4787177⟩,
  ⟨4561209,4786948⟩,
  ⟨4560970,4786719⟩,
  ⟨4560731,4786491⟩,
  ⟨4560493,4786262⟩,
  ⟨4560254,4786034⟩
]

theorem screenB599700Block01728_01760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01728 screenB599700Boundary01760 screenB599700Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1728 screenB599700Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01760_01792 : List CellEndpoint := [
  ⟨4560015,4785806⟩,
  ⟨4559777,4785578⟩,
  ⟨4559539,4785350⟩,
  ⟨4559300,4785122⟩,
  ⟨4559062,4784894⟩,
  ⟨4558824,4784666⟩,
  ⟨4558587,4784439⟩,
  ⟨4558349,4784211⟩,
  ⟨4558111,4783984⟩,
  ⟨4557874,4783757⟩,
  ⟨4557637,4783530⟩,
  ⟨4557399,4783303⟩,
  ⟨4557162,4783076⟩,
  ⟨4556925,4782849⟩,
  ⟨4556688,4782622⟩,
  ⟨4556452,4782396⟩,
  ⟨4556215,4782170⟩,
  ⟨4555979,4781943⟩,
  ⟨4555742,4781717⟩,
  ⟨4555506,4781491⟩,
  ⟨4555270,4781265⟩,
  ⟨4555034,4781040⟩,
  ⟨4554798,4780814⟩,
  ⟨4554562,4780588⟩,
  ⟨4554327,4780363⟩,
  ⟨4554091,4780138⟩,
  ⟨4553856,4779912⟩,
  ⟨4553621,4779687⟩,
  ⟨4553386,4779462⟩,
  ⟨4553151,4779238⟩,
  ⟨4552916,4779013⟩,
  ⟨4552681,4778788⟩
]

theorem screenB599700Block01760_01792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01760 screenB599700Boundary01792 screenB599700Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1760 screenB599700Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01792_01824 : List CellEndpoint := [
  ⟨4552446,4778564⟩,
  ⟨4552212,4778339⟩,
  ⟨4551977,4778115⟩,
  ⟨4551743,4777891⟩,
  ⟨4551509,4777667⟩,
  ⟨4551275,4777443⟩,
  ⟨4551041,4777219⟩,
  ⟨4550807,4776995⟩,
  ⟨4550573,4776772⟩,
  ⟨4550340,4776548⟩,
  ⟨4550106,4776325⟩,
  ⟨4549873,4776102⟩,
  ⟨4549640,4775879⟩,
  ⟨4549407,4775656⟩,
  ⟨4549174,4775433⟩,
  ⟨4548941,4775210⟩,
  ⟨4548708,4774987⟩,
  ⟨4548475,4774765⟩,
  ⟨4548243,4774542⟩,
  ⟨4548010,4774320⟩,
  ⟨4547778,4774098⟩,
  ⟨4547546,4773876⟩,
  ⟨4547314,4773654⟩,
  ⟨4547082,4773432⟩,
  ⟨4546850,4773210⟩,
  ⟨4546618,4772988⟩,
  ⟨4546387,4772767⟩,
  ⟨4546155,4772545⟩,
  ⟨4545924,4772324⟩,
  ⟨4545693,4772103⟩,
  ⟨4545462,4771882⟩,
  ⟨4545231,4771661⟩
]

theorem screenB599700Block01792_01824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01792 screenB599700Boundary01824 screenB599700Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1792 screenB599700Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01824_01856 : List CellEndpoint := [
  ⟨4545000,4771440⟩,
  ⟨4544769,4771219⟩,
  ⟨4544538,4770998⟩,
  ⟨4544308,4770778⟩,
  ⟨4544077,4770558⟩,
  ⟨4543847,4770337⟩,
  ⟨4543617,4770117⟩,
  ⟨4543387,4769897⟩,
  ⟨4543157,4769677⟩,
  ⟨4542927,4769457⟩,
  ⟨4542697,4769237⟩,
  ⟨4542468,4769018⟩,
  ⟨4542238,4768798⟩,
  ⟨4542009,4768579⟩,
  ⟨4541779,4768359⟩,
  ⟨4541550,4768140⟩,
  ⟨4541321,4767921⟩,
  ⟨4541092,4767702⟩,
  ⟨4540863,4767483⟩,
  ⟨4540635,4767264⟩,
  ⟨4540406,4767046⟩,
  ⟨4540178,4766827⟩,
  ⟨4539949,4766609⟩,
  ⟨4539721,4766390⟩,
  ⟨4539493,4766172⟩,
  ⟨4539265,4765954⟩,
  ⟨4539037,4765736⟩,
  ⟨4538809,4765518⟩,
  ⟨4538581,4765300⟩,
  ⟨4538354,4765083⟩,
  ⟨4538126,4764865⟩,
  ⟨4537899,4764648⟩
]

theorem screenB599700Block01824_01856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01824 screenB599700Boundary01856 screenB599700Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1824 screenB599700Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01856_01888 : List CellEndpoint := [
  ⟨4537672,4764430⟩,
  ⟨4537445,4764213⟩,
  ⟨4537218,4763996⟩,
  ⟨4536991,4763779⟩,
  ⟨4536764,4763562⟩,
  ⟨4536537,4763345⟩,
  ⟨4536311,4763128⟩,
  ⟨4536084,4762912⟩,
  ⟨4535858,4762695⟩,
  ⟨4535632,4762479⟩,
  ⟨4535405,4762263⟩,
  ⟨4535179,4762047⟩,
  ⟨4534953,4761830⟩,
  ⟨4534728,4761615⟩,
  ⟨4534502,4761399⟩,
  ⟨4534276,4761183⟩,
  ⟨4534051,4760967⟩,
  ⟨4533826,4760752⟩,
  ⟨4533600,4760536⟩,
  ⟨4533375,4760321⟩,
  ⟨4533150,4760106⟩,
  ⟨4532925,4759891⟩,
  ⟨4532700,4759676⟩,
  ⟨4532476,4759461⟩,
  ⟨4532251,4759246⟩,
  ⟨4532027,4759031⟩,
  ⟨4531802,4758817⟩,
  ⟨4531578,4758602⟩,
  ⟨4531354,4758388⟩,
  ⟨4531130,4758174⟩,
  ⟨4530906,4757959⟩,
  ⟨4530682,4757745⟩
]

theorem screenB599700Block01856_01888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01856 screenB599700Boundary01888 screenB599700Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1856 screenB599700Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01888_01920 : List CellEndpoint := [
  ⟨4530458,4757531⟩,
  ⟨4530235,4757317⟩,
  ⟨4530011,4757104⟩,
  ⟨4529788,4756890⟩,
  ⟨4529564,4756677⟩,
  ⟨4529341,4756463⟩,
  ⟨4529118,4756250⟩,
  ⟨4528895,4756037⟩,
  ⟨4528672,4755823⟩,
  ⟨4528450,4755610⟩,
  ⟨4528227,4755397⟩,
  ⟨4528004,4755185⟩,
  ⟨4527782,4754972⟩,
  ⟨4527560,4754759⟩,
  ⟨4527337,4754547⟩,
  ⟨4527115,4754334⟩,
  ⟨4526893,4754122⟩,
  ⟨4526671,4753910⟩,
  ⟨4526450,4753698⟩,
  ⟨4526228,4753486⟩,
  ⟨4526006,4753274⟩,
  ⟨4525785,4753062⟩,
  ⟨4525564,4752851⟩,
  ⟨4525342,4752639⟩,
  ⟨4525121,4752427⟩,
  ⟨4524900,4752216⟩,
  ⟨4524679,4752005⟩,
  ⟨4524458,4751794⟩,
  ⟨4524238,4751583⟩,
  ⟨4524017,4751372⟩,
  ⟨4523796,4751161⟩,
  ⟨4523576,4750950⟩
]

theorem screenB599700Block01888_01920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01888 screenB599700Boundary01920 screenB599700Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1888 screenB599700Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01920_01952 : List CellEndpoint := [
  ⟨4523356,4750739⟩,
  ⟨4523135,4750529⟩,
  ⟨4522915,4750318⟩,
  ⟨4522695,4750108⟩,
  ⟨4522475,4749898⟩,
  ⟨4522256,4749687⟩,
  ⟨4522036,4749477⟩,
  ⟨4521816,4749267⟩,
  ⟨4521597,4749058⟩,
  ⟨4521378,4748848⟩,
  ⟨4521158,4748638⟩,
  ⟨4520939,4748429⟩,
  ⟨4520720,4748219⟩,
  ⟨4520501,4748010⟩,
  ⟨4520282,4747800⟩,
  ⟨4520063,4747591⟩,
  ⟨4519845,4747382⟩,
  ⟨4519626,4747173⟩,
  ⟨4519408,4746964⟩,
  ⟨4519190,4746756⟩,
  ⟨4518971,4746547⟩,
  ⟨4518753,4746338⟩,
  ⟨4518535,4746130⟩,
  ⟨4518317,4745922⟩,
  ⟨4518099,4745713⟩,
  ⟨4517882,4745505⟩,
  ⟨4517664,4745297⟩,
  ⟨4517446,4745089⟩,
  ⟨4517229,4744881⟩,
  ⟨4517012,4744673⟩,
  ⟨4516795,4744466⟩,
  ⟨4516577,4744258⟩
]

theorem screenB599700Block01920_01952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01920 screenB599700Boundary01952 screenB599700Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1920 screenB599700Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01952_01984 : List CellEndpoint := [
  ⟨4516360,4744051⟩,
  ⟨4516144,4743843⟩,
  ⟨4515927,4743636⟩,
  ⟨4515710,4743429⟩,
  ⟨4515493,4743222⟩,
  ⟨4515277,4743015⟩,
  ⟨4515060,4742808⟩,
  ⟨4514844,4742601⟩,
  ⟨4514628,4742394⟩,
  ⟨4514412,4742188⟩,
  ⟨4514196,4741981⟩,
  ⟨4513980,4741775⟩,
  ⟨4513764,4741568⟩,
  ⟨4513548,4741362⟩,
  ⟨4513333,4741156⟩,
  ⟨4513117,4740950⟩,
  ⟨4512902,4740744⟩,
  ⟨4512687,4740538⟩,
  ⟨4512471,4740333⟩,
  ⟨4512256,4740127⟩,
  ⟨4512041,4739921⟩,
  ⟨4511826,4739716⟩,
  ⟨4511612,4739511⟩,
  ⟨4511397,4739305⟩,
  ⟨4511182,4739100⟩,
  ⟨4510968,4738895⟩,
  ⟨4510753,4738690⟩,
  ⟨4510539,4738485⟩,
  ⟨4510325,4738280⟩,
  ⟨4510111,4738076⟩,
  ⟨4509897,4737871⟩,
  ⟨4509683,4737667⟩
]

theorem screenB599700Block01952_01984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01952 screenB599700Boundary01984 screenB599700Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1952 screenB599700Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01984_02016 : List CellEndpoint := [
  ⟨4509469,4737462⟩,
  ⟨4509255,4737258⟩,
  ⟨4509042,4737054⟩,
  ⟨4508828,4736850⟩,
  ⟨4508615,4736646⟩,
  ⟨4508402,4736442⟩,
  ⟨4508188,4736238⟩,
  ⟨4507975,4736034⟩,
  ⟨4507762,4735830⟩,
  ⟨4507549,4735627⟩,
  ⟨4507336,4735423⟩,
  ⟨4507124,4735220⟩,
  ⟨4506911,4735017⟩,
  ⟨4506698,4734814⟩,
  ⟨4506486,4734611⟩,
  ⟨4506274,4734408⟩,
  ⟨4506061,4734205⟩,
  ⟨4505849,4734002⟩,
  ⟨4505637,4733799⟩,
  ⟨4505425,4733597⟩,
  ⟨4505213,4733394⟩,
  ⟨4505002,4733192⟩,
  ⟨4504790,4732989⟩,
  ⟨4504578,4732787⟩,
  ⟨4504367,4732585⟩,
  ⟨4504156,4732383⟩,
  ⟨4503944,4732181⟩,
  ⟨4503733,4731979⟩,
  ⟨4503522,4731777⟩,
  ⟨4503311,4731575⟩,
  ⟨4503100,4731374⟩,
  ⟨4502889,4731172⟩
]

theorem screenB599700Block01984_02016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01984 screenB599700Boundary02016 screenB599700Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 1984 screenB599700Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02016_02048 : List CellEndpoint := [
  ⟨4502679,4730971⟩,
  ⟨4502468,4730770⟩,
  ⟨4502257,4730568⟩,
  ⟨4502047,4730367⟩,
  ⟨4501837,4730166⟩,
  ⟨4501626,4729965⟩,
  ⟨4501416,4729764⟩,
  ⟨4501206,4729564⟩,
  ⟨4500996,4729363⟩,
  ⟨4500786,4729162⟩,
  ⟨4500577,4728962⟩,
  ⟨4500367,4728761⟩,
  ⟨4500157,4728561⟩,
  ⟨4499948,4728361⟩,
  ⟨4499739,4728161⟩,
  ⟨4499529,4727961⟩,
  ⟨4499320,4727761⟩,
  ⟨4499111,4727561⟩,
  ⟨4498902,4727361⟩,
  ⟨4498693,4727162⟩,
  ⟨4498484,4726962⟩,
  ⟨4498275,4726762⟩,
  ⟨4498067,4726563⟩,
  ⟨4497858,4726364⟩,
  ⟨4497650,4726164⟩,
  ⟨4497442,4725965⟩,
  ⟨4497233,4725766⟩,
  ⟨4497025,4725567⟩,
  ⟨4496817,4725368⟩,
  ⟨4496609,4725170⟩,
  ⟨4496401,4724971⟩,
  ⟨4496193,4724772⟩
]

theorem screenB599700Block02016_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02016 screenB599700Boundary02048 screenB599700Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2016 screenB599700Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows01024_01088 : List CellEndpoint := screenB599700Rows01024_01056++screenB599700Rows01056_01088
theorem screenB599700Block01024_01088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary01088 screenB599700Rows01024_01088 :=
  screenB599700Block01024_01056.append screenB599700Block01056_01088

def screenB599700Rows01088_01152 : List CellEndpoint := screenB599700Rows01088_01120++screenB599700Rows01120_01152
theorem screenB599700Block01088_01152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01088 screenB599700Boundary01152 screenB599700Rows01088_01152 :=
  screenB599700Block01088_01120.append screenB599700Block01120_01152

def screenB599700Rows01024_01152 : List CellEndpoint := screenB599700Rows01024_01088++screenB599700Rows01088_01152
theorem screenB599700Block01024_01152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary01152 screenB599700Rows01024_01152 :=
  screenB599700Block01024_01088.append screenB599700Block01088_01152

def screenB599700Rows01152_01216 : List CellEndpoint := screenB599700Rows01152_01184++screenB599700Rows01184_01216
theorem screenB599700Block01152_01216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01152 screenB599700Boundary01216 screenB599700Rows01152_01216 :=
  screenB599700Block01152_01184.append screenB599700Block01184_01216

def screenB599700Rows01216_01280 : List CellEndpoint := screenB599700Rows01216_01248++screenB599700Rows01248_01280
theorem screenB599700Block01216_01280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01216 screenB599700Boundary01280 screenB599700Rows01216_01280 :=
  screenB599700Block01216_01248.append screenB599700Block01248_01280

def screenB599700Rows01152_01280 : List CellEndpoint := screenB599700Rows01152_01216++screenB599700Rows01216_01280
theorem screenB599700Block01152_01280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01152 screenB599700Boundary01280 screenB599700Rows01152_01280 :=
  screenB599700Block01152_01216.append screenB599700Block01216_01280

def screenB599700Rows01024_01280 : List CellEndpoint := screenB599700Rows01024_01152++screenB599700Rows01152_01280
theorem screenB599700Block01024_01280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary01280 screenB599700Rows01024_01280 :=
  screenB599700Block01024_01152.append screenB599700Block01152_01280

def screenB599700Rows01280_01344 : List CellEndpoint := screenB599700Rows01280_01312++screenB599700Rows01312_01344
theorem screenB599700Block01280_01344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01280 screenB599700Boundary01344 screenB599700Rows01280_01344 :=
  screenB599700Block01280_01312.append screenB599700Block01312_01344

def screenB599700Rows01344_01408 : List CellEndpoint := screenB599700Rows01344_01376++screenB599700Rows01376_01408
theorem screenB599700Block01344_01408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01344 screenB599700Boundary01408 screenB599700Rows01344_01408 :=
  screenB599700Block01344_01376.append screenB599700Block01376_01408

def screenB599700Rows01280_01408 : List CellEndpoint := screenB599700Rows01280_01344++screenB599700Rows01344_01408
theorem screenB599700Block01280_01408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01280 screenB599700Boundary01408 screenB599700Rows01280_01408 :=
  screenB599700Block01280_01344.append screenB599700Block01344_01408

def screenB599700Rows01408_01472 : List CellEndpoint := screenB599700Rows01408_01440++screenB599700Rows01440_01472
theorem screenB599700Block01408_01472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01408 screenB599700Boundary01472 screenB599700Rows01408_01472 :=
  screenB599700Block01408_01440.append screenB599700Block01440_01472

def screenB599700Rows01472_01536 : List CellEndpoint := screenB599700Rows01472_01504++screenB599700Rows01504_01536
theorem screenB599700Block01472_01536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01472 screenB599700Boundary01536 screenB599700Rows01472_01536 :=
  screenB599700Block01472_01504.append screenB599700Block01504_01536

def screenB599700Rows01408_01536 : List CellEndpoint := screenB599700Rows01408_01472++screenB599700Rows01472_01536
theorem screenB599700Block01408_01536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01408 screenB599700Boundary01536 screenB599700Rows01408_01536 :=
  screenB599700Block01408_01472.append screenB599700Block01472_01536

def screenB599700Rows01280_01536 : List CellEndpoint := screenB599700Rows01280_01408++screenB599700Rows01408_01536
theorem screenB599700Block01280_01536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01280 screenB599700Boundary01536 screenB599700Rows01280_01536 :=
  screenB599700Block01280_01408.append screenB599700Block01408_01536

def screenB599700Rows01024_01536 : List CellEndpoint := screenB599700Rows01024_01280++screenB599700Rows01280_01536
theorem screenB599700Block01024_01536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary01536 screenB599700Rows01024_01536 :=
  screenB599700Block01024_01280.append screenB599700Block01280_01536

def screenB599700Rows01536_01600 : List CellEndpoint := screenB599700Rows01536_01568++screenB599700Rows01568_01600
theorem screenB599700Block01536_01600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01536 screenB599700Boundary01600 screenB599700Rows01536_01600 :=
  screenB599700Block01536_01568.append screenB599700Block01568_01600

def screenB599700Rows01600_01664 : List CellEndpoint := screenB599700Rows01600_01632++screenB599700Rows01632_01664
theorem screenB599700Block01600_01664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01600 screenB599700Boundary01664 screenB599700Rows01600_01664 :=
  screenB599700Block01600_01632.append screenB599700Block01632_01664

def screenB599700Rows01536_01664 : List CellEndpoint := screenB599700Rows01536_01600++screenB599700Rows01600_01664
theorem screenB599700Block01536_01664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01536 screenB599700Boundary01664 screenB599700Rows01536_01664 :=
  screenB599700Block01536_01600.append screenB599700Block01600_01664

def screenB599700Rows01664_01728 : List CellEndpoint := screenB599700Rows01664_01696++screenB599700Rows01696_01728
theorem screenB599700Block01664_01728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01664 screenB599700Boundary01728 screenB599700Rows01664_01728 :=
  screenB599700Block01664_01696.append screenB599700Block01696_01728

def screenB599700Rows01728_01792 : List CellEndpoint := screenB599700Rows01728_01760++screenB599700Rows01760_01792
theorem screenB599700Block01728_01792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01728 screenB599700Boundary01792 screenB599700Rows01728_01792 :=
  screenB599700Block01728_01760.append screenB599700Block01760_01792

def screenB599700Rows01664_01792 : List CellEndpoint := screenB599700Rows01664_01728++screenB599700Rows01728_01792
theorem screenB599700Block01664_01792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01664 screenB599700Boundary01792 screenB599700Rows01664_01792 :=
  screenB599700Block01664_01728.append screenB599700Block01728_01792

def screenB599700Rows01536_01792 : List CellEndpoint := screenB599700Rows01536_01664++screenB599700Rows01664_01792
theorem screenB599700Block01536_01792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01536 screenB599700Boundary01792 screenB599700Rows01536_01792 :=
  screenB599700Block01536_01664.append screenB599700Block01664_01792

def screenB599700Rows01792_01856 : List CellEndpoint := screenB599700Rows01792_01824++screenB599700Rows01824_01856
theorem screenB599700Block01792_01856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01792 screenB599700Boundary01856 screenB599700Rows01792_01856 :=
  screenB599700Block01792_01824.append screenB599700Block01824_01856

def screenB599700Rows01856_01920 : List CellEndpoint := screenB599700Rows01856_01888++screenB599700Rows01888_01920
theorem screenB599700Block01856_01920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01856 screenB599700Boundary01920 screenB599700Rows01856_01920 :=
  screenB599700Block01856_01888.append screenB599700Block01888_01920

def screenB599700Rows01792_01920 : List CellEndpoint := screenB599700Rows01792_01856++screenB599700Rows01856_01920
theorem screenB599700Block01792_01920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01792 screenB599700Boundary01920 screenB599700Rows01792_01920 :=
  screenB599700Block01792_01856.append screenB599700Block01856_01920

def screenB599700Rows01920_01984 : List CellEndpoint := screenB599700Rows01920_01952++screenB599700Rows01952_01984
theorem screenB599700Block01920_01984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01920 screenB599700Boundary01984 screenB599700Rows01920_01984 :=
  screenB599700Block01920_01952.append screenB599700Block01952_01984

def screenB599700Rows01984_02048 : List CellEndpoint := screenB599700Rows01984_02016++screenB599700Rows02016_02048
theorem screenB599700Block01984_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01984 screenB599700Boundary02048 screenB599700Rows01984_02048 :=
  screenB599700Block01984_02016.append screenB599700Block02016_02048

def screenB599700Rows01920_02048 : List CellEndpoint := screenB599700Rows01920_01984++screenB599700Rows01984_02048
theorem screenB599700Block01920_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01920 screenB599700Boundary02048 screenB599700Rows01920_02048 :=
  screenB599700Block01920_01984.append screenB599700Block01984_02048

def screenB599700Rows01792_02048 : List CellEndpoint := screenB599700Rows01792_01920++screenB599700Rows01920_02048
theorem screenB599700Block01792_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01792 screenB599700Boundary02048 screenB599700Rows01792_02048 :=
  screenB599700Block01792_01920.append screenB599700Block01920_02048

def screenB599700Rows01536_02048 : List CellEndpoint := screenB599700Rows01536_01792++screenB599700Rows01792_02048
theorem screenB599700Block01536_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01536 screenB599700Boundary02048 screenB599700Rows01536_02048 :=
  screenB599700Block01536_01792.append screenB599700Block01792_02048

def screenB599700Rows01024_02048 : List CellEndpoint := screenB599700Rows01024_01536++screenB599700Rows01536_02048
theorem screenB599700Block01024_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary01024 screenB599700Boundary02048 screenB599700Rows01024_02048 :=
  screenB599700Block01024_01536.append screenB599700Block01536_02048

end V8.RealModel.ScreenGrid
