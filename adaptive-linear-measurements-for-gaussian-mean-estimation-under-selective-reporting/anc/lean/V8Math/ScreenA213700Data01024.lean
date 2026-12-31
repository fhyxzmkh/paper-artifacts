import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows01024_01056 : List CellEndpoint := [
  ⟨4558310,4784339⟩,
  ⟨4557900,4783947⟩,
  ⟨4557491,4783555⟩,
  ⟨4557082,4783163⟩,
  ⟨4556673,4782772⟩,
  ⟨4556265,4782381⟩,
  ⟨4555857,4781991⟩,
  ⟨4555450,4781601⟩,
  ⟨4555042,4781211⟩,
  ⟨4554636,4780822⟩,
  ⟨4554229,4780433⟩,
  ⟨4553823,4780044⟩,
  ⟨4553417,4779656⟩,
  ⟨4553012,4779268⟩,
  ⟨4552607,4778880⟩,
  ⟨4552202,4778493⟩,
  ⟨4551798,4778106⟩,
  ⟨4551394,4777719⟩,
  ⟨4550991,4777333⟩,
  ⟨4550587,4776947⟩,
  ⟨4550184,4776562⟩,
  ⟨4549782,4776176⟩,
  ⟨4549380,4775792⟩,
  ⟨4548978,4775407⟩,
  ⟨4548576,4775023⟩,
  ⟨4548175,4774639⟩,
  ⟨4547774,4774255⟩,
  ⟨4547374,4773872⟩,
  ⟨4546974,4773489⟩,
  ⟨4546574,4773107⟩,
  ⟨4546175,4772725⟩,
  ⟨4545776,4772343⟩
]

theorem screenA213700Block01024_01056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary01056 screenA213700Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1024 screenA213700Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01056_01088 : List CellEndpoint := [
  ⟨4545377,4771961⟩,
  ⟨4544979,4771580⟩,
  ⟨4544581,4771199⟩,
  ⟨4544183,4770819⟩,
  ⟨4543786,4770438⟩,
  ⟨4543389,4770058⟩,
  ⟨4542992,4769679⟩,
  ⟨4542596,4769300⟩,
  ⟨4542200,4768921⟩,
  ⟨4541804,4768542⟩,
  ⟨4541409,4768164⟩,
  ⟨4541014,4767786⟩,
  ⟨4540620,4767409⟩,
  ⟨4540225,4767031⟩,
  ⟨4539831,4766654⟩,
  ⟨4539438,4766278⟩,
  ⟨4539045,4765902⟩,
  ⟨4538652,4765526⟩,
  ⟨4538259,4765150⟩,
  ⟨4537867,4764775⟩,
  ⟨4537475,4764400⟩,
  ⟨4537083,4764025⟩,
  ⟨4536692,4763651⟩,
  ⟨4536301,4763277⟩,
  ⟨4535911,4762903⟩,
  ⟨4535520,4762530⟩,
  ⟨4535130,4762156⟩,
  ⟨4534741,4761784⟩,
  ⟨4534352,4761411⟩,
  ⟨4533963,4761039⟩,
  ⟨4533574,4760667⟩,
  ⟨4533186,4760296⟩
]

theorem screenA213700Block01056_01088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01056 screenA213700Boundary01088 screenA213700Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1056 screenA213700Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01088_01120 : List CellEndpoint := [
  ⟨4532798,4759925⟩,
  ⟨4532410,4759554⟩,
  ⟨4532023,4759183⟩,
  ⟨4531636,4758813⟩,
  ⟨4531249,4758443⟩,
  ⟨4530863,4758074⟩,
  ⟨4530477,4757704⟩,
  ⟨4530091,4757335⟩,
  ⟨4529706,4756967⟩,
  ⟨4529321,4756598⟩,
  ⟨4528936,4756230⟩,
  ⟨4528552,4755862⟩,
  ⟨4528167,4755495⟩,
  ⟨4527784,4755128⟩,
  ⟨4527400,4754761⟩,
  ⟨4527017,4754394⟩,
  ⟨4526634,4754028⟩,
  ⟨4526252,4753662⟩,
  ⟨4525870,4753297⟩,
  ⟨4525488,4752931⟩,
  ⟨4525106,4752566⟩,
  ⟨4524725,4752202⟩,
  ⟨4524344,4751837⟩,
  ⟨4523963,4751473⟩,
  ⟨4523583,4751110⟩,
  ⟨4523203,4750746⟩,
  ⟨4522823,4750383⟩,
  ⟨4522444,4750020⟩,
  ⟨4522065,4749657⟩,
  ⟨4521686,4749295⟩,
  ⟨4521308,4748933⟩,
  ⟨4520930,4748571⟩
]

theorem screenA213700Block01088_01120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01088 screenA213700Boundary01120 screenA213700Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1088 screenA213700Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01120_01152 : List CellEndpoint := [
  ⟨4520552,4748210⟩,
  ⟨4520174,4747849⟩,
  ⟨4519797,4747488⟩,
  ⟨4519420,4747128⟩,
  ⟨4519044,4746767⟩,
  ⟨4518667,4746408⟩,
  ⟨4518291,4746048⟩,
  ⟨4517916,4745689⟩,
  ⟨4517540,4745330⟩,
  ⟨4517165,4744971⟩,
  ⟨4516791,4744612⟩,
  ⟨4516416,4744254⟩,
  ⟨4516042,4743896⟩,
  ⟨4515668,4743539⟩,
  ⟨4515294,4743182⟩,
  ⟨4514921,4742825⟩,
  ⟨4514548,4742468⟩,
  ⟨4514176,4742111⟩,
  ⟨4513803,4741755⟩,
  ⟨4513431,4741400⟩,
  ⟨4513059,4741044⟩,
  ⟨4512688,4740689⟩,
  ⟨4512317,4740334⟩,
  ⟨4511946,4739979⟩,
  ⟨4511575,4739625⟩,
  ⟨4511205,4739271⟩,
  ⟨4510835,4738917⟩,
  ⟨4510465,4738563⟩,
  ⟨4510096,4738210⟩,
  ⟨4509727,4737857⟩,
  ⟨4509358,4737504⟩,
  ⟨4508990,4737152⟩
]

theorem screenA213700Block01120_01152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01120 screenA213700Boundary01152 screenA213700Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1120 screenA213700Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01152_01184 : List CellEndpoint := [
  ⟨4508621,4736800⟩,
  ⟨4508253,4736448⟩,
  ⟨4507886,4736096⟩,
  ⟨4507518,4735745⟩,
  ⟨4507151,4735394⟩,
  ⟨4506785,4735043⟩,
  ⟨4506418,4734693⟩,
  ⟨4506052,4734343⟩,
  ⟨4505686,4733993⟩,
  ⟨4505320,4733643⟩,
  ⟨4504955,4733294⟩,
  ⟨4504590,4732945⟩,
  ⟨4504225,4732596⟩,
  ⟨4503861,4732248⟩,
  ⟨4503497,4731899⟩,
  ⟨4503133,4731551⟩,
  ⟨4502769,4731204⟩,
  ⟨4502406,4730856⟩,
  ⟨4502043,4730509⟩,
  ⟨4501680,4730162⟩,
  ⟨4501318,4729816⟩,
  ⟨4500955,4729469⟩,
  ⟨4500593,4729123⟩,
  ⟨4500232,4728777⟩,
  ⟨4499870,4728432⟩,
  ⟨4499509,4728087⟩,
  ⟨4499149,4727742⟩,
  ⟨4498788,4727397⟩,
  ⟨4498428,4727053⟩,
  ⟨4498068,4726709⟩,
  ⟨4497708,4726365⟩,
  ⟨4497349,4726021⟩
]

theorem screenA213700Block01152_01184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01152 screenA213700Boundary01184 screenA213700Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1152 screenA213700Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01184_01216 : List CellEndpoint := [
  ⟨4496990,4725678⟩,
  ⟨4496631,4725335⟩,
  ⟨4496272,4724992⟩,
  ⟨4495914,4724649⟩,
  ⟨4495556,4724307⟩,
  ⟨4495198,4723965⟩,
  ⟨4494841,4723623⟩,
  ⟨4494483,4723282⟩,
  ⟨4494126,4722940⟩,
  ⟨4493770,4722599⟩,
  ⟨4493413,4722259⟩,
  ⟨4493057,4721918⟩,
  ⟨4492702,4721578⟩,
  ⟨4492346,4721238⟩,
  ⟨4491991,4720898⟩,
  ⟨4491636,4720559⟩,
  ⟨4491281,4720220⟩,
  ⟨4490926,4719881⟩,
  ⟨4490572,4719542⟩,
  ⟨4490218,4719204⟩,
  ⟨4489865,4718866⟩,
  ⟨4489511,4718528⟩,
  ⟨4489158,4718191⟩,
  ⟨4488805,4717853⟩,
  ⟨4488452,4717516⟩,
  ⟨4488100,4717179⟩,
  ⟨4487748,4716843⟩,
  ⟨4487396,4716507⟩,
  ⟨4487045,4716170⟩,
  ⟨4486693,4715835⟩,
  ⟨4486342,4715499⟩,
  ⟨4485992,4715164⟩
]

theorem screenA213700Block01184_01216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01184 screenA213700Boundary01216 screenA213700Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1184 screenA213700Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01216_01248 : List CellEndpoint := [
  ⟨4485641,4714829⟩,
  ⟨4485291,4714494⟩,
  ⟨4484941,4714160⟩,
  ⟨4484591,4713825⟩,
  ⟨4484242,4713491⟩,
  ⟨4483893,4713157⟩,
  ⟨4483544,4712824⟩,
  ⟨4483195,4712491⟩,
  ⟨4482847,4712158⟩,
  ⟨4482498,4711825⟩,
  ⟨4482151,4711492⟩,
  ⟨4481803,4711160⟩,
  ⟨4481456,4710828⟩,
  ⟨4481108,4710496⟩,
  ⟨4480762,4710165⟩,
  ⟨4480415,4709834⟩,
  ⟨4480069,4709503⟩,
  ⟨4479723,4709172⟩,
  ⟨4479377,4708841⟩,
  ⟨4479031,4708511⟩,
  ⟨4478686,4708181⟩,
  ⟨4478341,4707851⟩,
  ⟨4477996,4707522⟩,
  ⟨4477651,4707192⟩,
  ⟨4477307,4706863⟩,
  ⟨4476963,4706534⟩,
  ⟨4476619,4706206⟩,
  ⟨4476276,4705878⟩,
  ⟨4475932,4705549⟩,
  ⟨4475589,4705222⟩,
  ⟨4475247,4704894⟩,
  ⟨4474904,4704567⟩
]

theorem screenA213700Block01216_01248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01216 screenA213700Boundary01248 screenA213700Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1216 screenA213700Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01248_01280 : List CellEndpoint := [
  ⟨4474562,4704240⟩,
  ⟨4474220,4703913⟩,
  ⟨4473878,4703586⟩,
  ⟨4473536,4703260⟩,
  ⟨4473195,4702934⟩,
  ⟨4472854,4702608⟩,
  ⟨4472513,4702282⟩,
  ⟨4472173,4701957⟩,
  ⟨4471832,4701631⟩,
  ⟨4471492,4701306⟩,
  ⟨4471153,4700982⟩,
  ⟨4470813,4700657⟩,
  ⟨4470474,4700333⟩,
  ⟨4470135,4700009⟩,
  ⟨4469796,4699685⟩,
  ⟨4469457,4699362⟩,
  ⟨4469119,4699038⟩,
  ⟨4468781,4698715⟩,
  ⟨4468443,4698392⟩,
  ⟨4468105,4698070⟩,
  ⟨4467768,4697747⟩,
  ⟨4467431,4697425⟩,
  ⟨4467094,4697103⟩,
  ⟨4466757,4696782⟩,
  ⟨4466421,4696460⟩,
  ⟨4466085,4696139⟩,
  ⟨4465749,4695818⟩,
  ⟨4465413,4695497⟩,
  ⟨4465078,4695177⟩,
  ⟨4464743,4694857⟩,
  ⟨4464408,4694537⟩,
  ⟨4464073,4694217⟩
]

theorem screenA213700Block01248_01280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01248 screenA213700Boundary01280 screenA213700Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1248 screenA213700Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01280_01312 : List CellEndpoint := [
  ⟨4463738,4693897⟩,
  ⟨4463404,4693578⟩,
  ⟨4463070,4693259⟩,
  ⟨4462736,4692940⟩,
  ⟨4462403,4692621⟩,
  ⟨4462070,4692303⟩,
  ⟨4461737,4691984⟩,
  ⟨4461404,4691667⟩,
  ⟨4461071,4691349⟩,
  ⟨4460739,4691031⟩,
  ⟨4460407,4690714⟩,
  ⟨4460075,4690397⟩,
  ⟨4459743,4690080⟩,
  ⟨4459412,4689763⟩,
  ⟨4459081,4689447⟩,
  ⟨4458750,4689131⟩,
  ⟨4458419,4688815⟩,
  ⟨4458088,4688499⟩,
  ⟨4457758,4688184⟩,
  ⟨4457428,4687868⟩,
  ⟨4457098,4687553⟩,
  ⟨4456769,4687238⟩,
  ⟨4456440,4686924⟩,
  ⟨4456110,4686609⟩,
  ⟨4455782,4686295⟩,
  ⟨4455453,4685981⟩,
  ⟨4455125,4685668⟩,
  ⟨4454796,4685354⟩,
  ⟨4454468,4685041⟩,
  ⟨4454141,4684728⟩,
  ⟨4453813,4684415⟩,
  ⟨4453486,4684102⟩
]

theorem screenA213700Block01280_01312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01280 screenA213700Boundary01312 screenA213700Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1280 screenA213700Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01312_01344 : List CellEndpoint := [
  ⟨4453159,4683790⟩,
  ⟨4452832,4683478⟩,
  ⟨4452506,4683166⟩,
  ⟨4452179,4682854⟩,
  ⟨4451853,4682542⟩,
  ⟨4451527,4682231⟩,
  ⟨4451201,4681920⟩,
  ⟨4450876,4681609⟩,
  ⟨4450551,4681298⟩,
  ⟨4450226,4680988⟩,
  ⟨4449901,4680678⟩,
  ⟨4449576,4680368⟩,
  ⟨4449252,4680058⟩,
  ⟨4448928,4679748⟩,
  ⟨4448604,4679439⟩,
  ⟨4448280,4679130⟩,
  ⟨4447957,4678821⟩,
  ⟨4447634,4678512⟩,
  ⟨4447311,4678204⟩,
  ⟨4446988,4677895⟩,
  ⟨4446665,4677587⟩,
  ⟨4446343,4677279⟩,
  ⟨4446021,4676972⟩,
  ⟨4445699,4676664⟩,
  ⟨4445377,4676357⟩,
  ⟨4445056,4676050⟩,
  ⟨4444735,4675743⟩,
  ⟨4444414,4675436⟩,
  ⟨4444093,4675130⟩,
  ⟨4443772,4674824⟩,
  ⟨4443452,4674518⟩,
  ⟨4443132,4674212⟩
]

theorem screenA213700Block01312_01344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01312 screenA213700Boundary01344 screenA213700Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1312 screenA213700Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01344_01376 : List CellEndpoint := [
  ⟨4442812,4673907⟩,
  ⟨4442492,4673601⟩,
  ⟨4442173,4673296⟩,
  ⟨4441853,4672991⟩,
  ⟨4441534,4672686⟩,
  ⟨4441215,4672382⟩,
  ⟨4440897,4672078⟩,
  ⟨4440578,4671773⟩,
  ⟨4440260,4671470⟩,
  ⟨4439942,4671166⟩,
  ⟨4439624,4670862⟩,
  ⟨4439307,4670559⟩,
  ⟨4438989,4670256⟩,
  ⟨4438672,4669953⟩,
  ⟨4438355,4669650⟩,
  ⟨4438039,4669348⟩,
  ⟨4437722,4669046⟩,
  ⟨4437406,4668744⟩,
  ⟨4437090,4668442⟩,
  ⟨4436774,4668140⟩,
  ⟨4436458,4667839⟩,
  ⟨4436143,4667538⟩,
  ⟨4435828,4667237⟩,
  ⟨4435513,4666936⟩,
  ⟨4435198,4666635⟩,
  ⟨4434883,4666335⟩,
  ⟨4434569,4666034⟩,
  ⟨4434255,4665734⟩,
  ⟨4433941,4665435⟩,
  ⟨4433627,4665135⟩,
  ⟨4433313,4664835⟩,
  ⟨4433000,4664536⟩
]

theorem screenA213700Block01344_01376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01344 screenA213700Boundary01376 screenA213700Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1344 screenA213700Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01376_01408 : List CellEndpoint := [
  ⟨4432687,4664237⟩,
  ⟨4432374,4663938⟩,
  ⟨4432061,4663640⟩,
  ⟨4431749,4663341⟩,
  ⟨4431436,4663043⟩,
  ⟨4431124,4662745⟩,
  ⟨4430812,4662447⟩,
  ⟨4430500,4662150⟩,
  ⟨4430189,4661852⟩,
  ⟨4429878,4661555⟩,
  ⟨4429567,4661258⟩,
  ⟨4429256,4660961⟩,
  ⟨4428945,4660664⟩,
  ⟨4428634,4660368⟩,
  ⟨4428324,4660072⟩,
  ⟨4428014,4659776⟩,
  ⟨4427704,4659480⟩,
  ⟨4427395,4659184⟩,
  ⟨4427085,4658889⟩,
  ⟨4426776,4658593⟩,
  ⟨4426467,4658298⟩,
  ⟨4426158,4658003⟩,
  ⟨4425849,4657709⟩,
  ⟨4425541,4657414⟩,
  ⟨4425233,4657120⟩,
  ⟨4424924,4656826⟩,
  ⟨4424617,4656532⟩,
  ⟨4424309,4656238⟩,
  ⟨4424002,4655944⟩,
  ⟨4423694,4655651⟩,
  ⟨4423387,4655358⟩,
  ⟨4423080,4655065⟩
]

theorem screenA213700Block01376_01408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01376 screenA213700Boundary01408 screenA213700Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1376 screenA213700Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01408_01440 : List CellEndpoint := [
  ⟨4422774,4654772⟩,
  ⟨4422467,4654480⟩,
  ⟨4422161,4654187⟩,
  ⟨4421855,4653895⟩,
  ⟨4421549,4653603⟩,
  ⟨4421243,4653311⟩,
  ⟨4420938,4653020⟩,
  ⟨4420633,4652728⟩,
  ⟨4420327,4652437⟩,
  ⟨4420023,4652146⟩,
  ⟨4419718,4651855⟩,
  ⟨4419413,4651564⟩,
  ⟨4419109,4651274⟩,
  ⟨4418805,4650983⟩,
  ⟨4418501,4650693⟩,
  ⟨4418197,4650403⟩,
  ⟨4417894,4650114⟩,
  ⟨4417590,4649824⟩,
  ⟨4417287,4649535⟩,
  ⟨4416984,4649245⟩,
  ⟨4416682,4648956⟩,
  ⟨4416379,4648668⟩,
  ⟨4416077,4648379⟩,
  ⟨4415774,4648091⟩,
  ⟨4415472,4647802⟩,
  ⟨4415171,4647514⟩,
  ⟨4414869,4647226⟩,
  ⟨4414568,4646939⟩,
  ⟨4414266,4646651⟩,
  ⟨4413965,4646364⟩,
  ⟨4413665,4646077⟩,
  ⟨4413364,4645790⟩
]

theorem screenA213700Block01408_01440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01408 screenA213700Boundary01440 screenA213700Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1408 screenA213700Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01440_01472 : List CellEndpoint := [
  ⟨4413063,4645503⟩,
  ⟨4412763,4645216⟩,
  ⟨4412463,4644930⟩,
  ⟨4412163,4644643⟩,
  ⟨4411864,4644357⟩,
  ⟨4411564,4644071⟩,
  ⟨4411265,4643786⟩,
  ⟨4410966,4643500⟩,
  ⟨4410667,4643215⟩,
  ⟨4410368,4642930⟩,
  ⟨4410069,4642645⟩,
  ⟨4409771,4642360⟩,
  ⟨4409473,4642075⟩,
  ⟨4409175,4641791⟩,
  ⟨4408877,4641507⟩,
  ⟨4408579,4641223⟩,
  ⟨4408282,4640939⟩,
  ⟨4407984,4640655⟩,
  ⟨4407687,4640371⟩,
  ⟨4407391,4640088⟩,
  ⟨4407094,4639805⟩,
  ⟨4406797,4639522⟩,
  ⟨4406501,4639239⟩,
  ⟨4406205,4638956⟩,
  ⟨4405909,4638674⟩,
  ⟨4405613,4638392⟩,
  ⟨4405317,4638109⟩,
  ⟨4405022,4637828⟩,
  ⟨4404727,4637546⟩,
  ⟨4404432,4637264⟩,
  ⟨4404137,4636983⟩,
  ⟨4403842,4636702⟩
]

theorem screenA213700Block01440_01472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01440 screenA213700Boundary01472 screenA213700Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1440 screenA213700Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01472_01504 : List CellEndpoint := [
  ⟨4403548,4636420⟩,
  ⟨4403253,4636140⟩,
  ⟨4402959,4635859⟩,
  ⟨4402665,4635578⟩,
  ⟨4402371,4635298⟩,
  ⟨4402078,4635018⟩,
  ⟨4401784,4634738⟩,
  ⟨4401491,4634458⟩,
  ⟨4401198,4634178⟩,
  ⟨4400905,4633899⟩,
  ⟨4400612,4633619⟩,
  ⟨4400320,4633340⟩,
  ⟨4400028,4633061⟩,
  ⟨4399735,4632782⟩,
  ⟨4399443,4632504⟩,
  ⟨4399152,4632225⟩,
  ⟨4398860,4631947⟩,
  ⟨4398569,4631669⟩,
  ⟨4398277,4631391⟩,
  ⟨4397986,4631113⟩,
  ⟨4397695,4630836⟩,
  ⟨4397404,4630558⟩,
  ⟨4397114,4630281⟩,
  ⟨4396824,4630004⟩,
  ⟨4396533,4629727⟩,
  ⟨4396243,4629450⟩,
  ⟨4395953,4629174⟩,
  ⟨4395664,4628897⟩,
  ⟨4395374,4628621⟩,
  ⟨4395085,4628345⟩,
  ⟨4394796,4628069⟩,
  ⟨4394507,4627793⟩
]

theorem screenA213700Block01472_01504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01472 screenA213700Boundary01504 screenA213700Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1472 screenA213700Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01504_01536 : List CellEndpoint := [
  ⟨4394218,4627518⟩,
  ⟨4393929,4627242⟩,
  ⟨4393641,4626967⟩,
  ⟨4393353,4626692⟩,
  ⟨4393064,4626417⟩,
  ⟨4392777,4626142⟩,
  ⟨4392489,4625868⟩,
  ⟨4392201,4625593⟩,
  ⟨4391914,4625319⟩,
  ⟨4391627,4625045⟩,
  ⟨4391339,4624771⟩,
  ⟨4391053,4624497⟩,
  ⟨4390766,4624224⟩,
  ⟨4390479,4623950⟩,
  ⟨4390193,4623677⟩,
  ⟨4389907,4623404⟩,
  ⟨4389621,4623131⟩,
  ⟨4389335,4622858⟩,
  ⟨4389049,4622586⟩,
  ⟨4388763,4622313⟩,
  ⟨4388478,4622041⟩,
  ⟨4388193,4621769⟩,
  ⟨4387908,4621497⟩,
  ⟨4387623,4621225⟩,
  ⟨4387338,4620954⟩,
  ⟨4387054,4620682⟩,
  ⟨4386770,4620411⟩,
  ⟨4386485,4620140⟩,
  ⟨4386201,4619869⟩,
  ⟨4385918,4619598⟩,
  ⟨4385634,4619328⟩,
  ⟨4385350,4619057⟩
]

theorem screenA213700Block01504_01536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01504 screenA213700Boundary01536 screenA213700Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1504 screenA213700Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01024_01088 : List CellEndpoint := screenA213700Rows01024_01056++screenA213700Rows01056_01088
theorem screenA213700Block01024_01088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary01088 screenA213700Rows01024_01088 :=
  screenA213700Block01024_01056.append screenA213700Block01056_01088

def screenA213700Rows01088_01152 : List CellEndpoint := screenA213700Rows01088_01120++screenA213700Rows01120_01152
theorem screenA213700Block01088_01152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01088 screenA213700Boundary01152 screenA213700Rows01088_01152 :=
  screenA213700Block01088_01120.append screenA213700Block01120_01152

def screenA213700Rows01024_01152 : List CellEndpoint := screenA213700Rows01024_01088++screenA213700Rows01088_01152
theorem screenA213700Block01024_01152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary01152 screenA213700Rows01024_01152 :=
  screenA213700Block01024_01088.append screenA213700Block01088_01152

def screenA213700Rows01152_01216 : List CellEndpoint := screenA213700Rows01152_01184++screenA213700Rows01184_01216
theorem screenA213700Block01152_01216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01152 screenA213700Boundary01216 screenA213700Rows01152_01216 :=
  screenA213700Block01152_01184.append screenA213700Block01184_01216

def screenA213700Rows01216_01280 : List CellEndpoint := screenA213700Rows01216_01248++screenA213700Rows01248_01280
theorem screenA213700Block01216_01280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01216 screenA213700Boundary01280 screenA213700Rows01216_01280 :=
  screenA213700Block01216_01248.append screenA213700Block01248_01280

def screenA213700Rows01152_01280 : List CellEndpoint := screenA213700Rows01152_01216++screenA213700Rows01216_01280
theorem screenA213700Block01152_01280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01152 screenA213700Boundary01280 screenA213700Rows01152_01280 :=
  screenA213700Block01152_01216.append screenA213700Block01216_01280

def screenA213700Rows01024_01280 : List CellEndpoint := screenA213700Rows01024_01152++screenA213700Rows01152_01280
theorem screenA213700Block01024_01280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary01280 screenA213700Rows01024_01280 :=
  screenA213700Block01024_01152.append screenA213700Block01152_01280

def screenA213700Rows01280_01344 : List CellEndpoint := screenA213700Rows01280_01312++screenA213700Rows01312_01344
theorem screenA213700Block01280_01344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01280 screenA213700Boundary01344 screenA213700Rows01280_01344 :=
  screenA213700Block01280_01312.append screenA213700Block01312_01344

def screenA213700Rows01344_01408 : List CellEndpoint := screenA213700Rows01344_01376++screenA213700Rows01376_01408
theorem screenA213700Block01344_01408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01344 screenA213700Boundary01408 screenA213700Rows01344_01408 :=
  screenA213700Block01344_01376.append screenA213700Block01376_01408

def screenA213700Rows01280_01408 : List CellEndpoint := screenA213700Rows01280_01344++screenA213700Rows01344_01408
theorem screenA213700Block01280_01408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01280 screenA213700Boundary01408 screenA213700Rows01280_01408 :=
  screenA213700Block01280_01344.append screenA213700Block01344_01408

def screenA213700Rows01408_01472 : List CellEndpoint := screenA213700Rows01408_01440++screenA213700Rows01440_01472
theorem screenA213700Block01408_01472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01408 screenA213700Boundary01472 screenA213700Rows01408_01472 :=
  screenA213700Block01408_01440.append screenA213700Block01440_01472

def screenA213700Rows01472_01536 : List CellEndpoint := screenA213700Rows01472_01504++screenA213700Rows01504_01536
theorem screenA213700Block01472_01536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01472 screenA213700Boundary01536 screenA213700Rows01472_01536 :=
  screenA213700Block01472_01504.append screenA213700Block01504_01536

def screenA213700Rows01408_01536 : List CellEndpoint := screenA213700Rows01408_01472++screenA213700Rows01472_01536
theorem screenA213700Block01408_01536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01408 screenA213700Boundary01536 screenA213700Rows01408_01536 :=
  screenA213700Block01408_01472.append screenA213700Block01472_01536

def screenA213700Rows01280_01536 : List CellEndpoint := screenA213700Rows01280_01408++screenA213700Rows01408_01536
theorem screenA213700Block01280_01536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01280 screenA213700Boundary01536 screenA213700Rows01280_01536 :=
  screenA213700Block01280_01408.append screenA213700Block01408_01536

def screenA213700Rows01024_01536 : List CellEndpoint := screenA213700Rows01024_01280++screenA213700Rows01280_01536
theorem screenA213700Block01024_01536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary01536 screenA213700Rows01024_01536 :=
  screenA213700Block01024_01280.append screenA213700Block01280_01536

end V8.RealModel.ScreenGrid
