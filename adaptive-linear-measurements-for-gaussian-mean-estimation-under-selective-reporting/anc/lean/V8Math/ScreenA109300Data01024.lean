import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows01024_01056 : List CellEndpoint := [
  ⟨4406522,4639380⟩,
  ⟨4406099,4638976⟩,
  ⟨4405677,4638573⟩,
  ⟨4405255,4638170⟩,
  ⟨4404834,4637768⟩,
  ⟨4404412,4637366⟩,
  ⟨4403992,4636964⟩,
  ⟨4403571,4636563⟩,
  ⟨4403151,4636162⟩,
  ⟨4402731,4635761⟩,
  ⟨4402312,4635361⟩,
  ⟨4401893,4634961⟩,
  ⟨4401475,4634562⟩,
  ⟨4401056,4634162⟩,
  ⟨4400639,4633764⟩,
  ⟨4400221,4633365⟩,
  ⟨4399804,4632967⟩,
  ⟨4399387,4632569⟩,
  ⟨4398971,4632172⟩,
  ⟨4398555,4631775⟩,
  ⟨4398139,4631378⟩,
  ⟨4397724,4630982⟩,
  ⟨4397309,4630585⟩,
  ⟨4396894,4630190⟩,
  ⟨4396480,4629794⟩,
  ⟨4396066,4629399⟩,
  ⟨4395653,4629005⟩,
  ⟨4395240,4628610⟩,
  ⟨4394827,4628216⟩,
  ⟨4394414,4627823⟩,
  ⟨4394002,4627430⟩,
  ⟨4393591,4627037⟩
]

theorem screenA109300Block01024_01056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary01056 screenA109300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1024 screenA109300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01056_01088 : List CellEndpoint := [
  ⟨4393179,4626644⟩,
  ⟨4392768,4626252⟩,
  ⟨4392358,4625860⟩,
  ⟨4391947,4625468⟩,
  ⟨4391537,4625077⟩,
  ⟨4391128,4624686⟩,
  ⟨4390719,4624296⟩,
  ⟨4390310,4623905⟩,
  ⟨4389901,4623515⟩,
  ⟨4389493,4623126⟩,
  ⟨4389085,4622737⟩,
  ⟨4388678,4622348⟩,
  ⟨4388270,4621959⟩,
  ⟨4387864,4621571⟩,
  ⟨4387457,4621183⟩,
  ⟨4387051,4620796⟩,
  ⟨4386645,4620408⟩,
  ⟨4386240,4620021⟩,
  ⟨4385835,4619635⟩,
  ⟨4385430,4619249⟩,
  ⟨4385026,4618863⟩,
  ⟨4384622,4618477⟩,
  ⟨4384218,4618092⟩,
  ⟨4383814,4617707⟩,
  ⟨4383411,4617322⟩,
  ⟨4383009,4616938⟩,
  ⟨4382606,4616554⟩,
  ⟨4382204,4616171⟩,
  ⟨4381803,4615787⟩,
  ⟨4381401,4615404⟩,
  ⟨4381000,4615022⟩,
  ⟨4380600,4614639⟩
]

theorem screenA109300Block01056_01088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01056 screenA109300Boundary01088 screenA109300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1056 screenA109300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01088_01120 : List CellEndpoint := [
  ⟨4380199,4614257⟩,
  ⟨4379799,4613876⟩,
  ⟨4379399,4613494⟩,
  ⟨4379000,4613113⟩,
  ⟨4378601,4612733⟩,
  ⟨4378202,4612352⟩,
  ⟨4377804,4611972⟩,
  ⟨4377406,4611592⟩,
  ⟨4377008,4611213⟩,
  ⟨4376611,4610834⟩,
  ⟨4376214,4610455⟩,
  ⟨4375817,4610077⟩,
  ⟨4375421,4609698⟩,
  ⟨4375025,4609321⟩,
  ⟨4374629,4608943⟩,
  ⟨4374234,4608566⟩,
  ⟨4373839,4608189⟩,
  ⟨4373444,4607812⟩,
  ⟨4373049,4607436⟩,
  ⟨4372655,4607060⟩,
  ⟨4372262,4606684⟩,
  ⟨4371868,4606309⟩,
  ⟨4371475,4605934⟩,
  ⟨4371082,4605559⟩,
  ⟨4370690,4605185⟩,
  ⟨4370297,4604811⟩,
  ⟨4369906,4604437⟩,
  ⟨4369514,4604063⟩,
  ⟨4369123,4603690⟩,
  ⟨4368732,4603317⟩,
  ⟨4368341,4602945⟩,
  ⟨4367951,4602572⟩
]

theorem screenA109300Block01088_01120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01088 screenA109300Boundary01120 screenA109300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1088 screenA109300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01120_01152 : List CellEndpoint := [
  ⟨4367561,4602200⟩,
  ⟨4367172,4601829⟩,
  ⟨4366782,4601457⟩,
  ⟨4366393,4601086⟩,
  ⟨4366005,4600716⟩,
  ⟨4365616,4600345⟩,
  ⟨4365228,4599975⟩,
  ⟨4364840,4599605⟩,
  ⟨4364453,4599236⟩,
  ⟨4364066,4598866⟩,
  ⟨4363679,4598497⟩,
  ⟨4363293,4598129⟩,
  ⟨4362906,4597760⟩,
  ⟨4362520,4597392⟩,
  ⟨4362135,4597024⟩,
  ⟨4361750,4596657⟩,
  ⟨4361365,4596290⟩,
  ⟨4360980,4595923⟩,
  ⟨4360596,4595556⟩,
  ⟨4360212,4595190⟩,
  ⟨4359828,4594824⟩,
  ⟨4359444,4594458⟩,
  ⟨4359061,4594093⟩,
  ⟨4358679,4593728⟩,
  ⟨4358296,4593363⟩,
  ⟨4357914,4592999⟩,
  ⟨4357532,4592634⟩,
  ⟨4357150,4592270⟩,
  ⟨4356769,4591907⟩,
  ⟨4356388,4591543⟩,
  ⟨4356007,4591180⟩,
  ⟨4355627,4590818⟩
]

theorem screenA109300Block01120_01152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01120 screenA109300Boundary01152 screenA109300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1120 screenA109300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01152_01184 : List CellEndpoint := [
  ⟨4355247,4590455⟩,
  ⟨4354867,4590093⟩,
  ⟨4354487,4589731⟩,
  ⟨4354108,4589369⟩,
  ⟨4353729,4589008⟩,
  ⟨4353351,4588647⟩,
  ⟨4352972,4588286⟩,
  ⟨4352594,4587926⟩,
  ⟨4352217,4587566⟩,
  ⟨4351839,4587206⟩,
  ⟨4351462,4586846⟩,
  ⟨4351085,4586487⟩,
  ⟨4350709,4586128⟩,
  ⟨4350333,4585769⟩,
  ⟨4349957,4585410⟩,
  ⟨4349581,4585052⟩,
  ⟨4349206,4584694⟩,
  ⟨4348830,4584336⟩,
  ⟨4348456,4583979⟩,
  ⟨4348081,4583622⟩,
  ⟨4347707,4583265⟩,
  ⟨4347333,4582909⟩,
  ⟨4346959,4582552⟩,
  ⟨4346586,4582196⟩,
  ⟨4346213,4581841⟩,
  ⟨4345840,4581485⟩,
  ⟨4345468,4581130⟩,
  ⟨4345096,4580775⟩,
  ⟨4344724,4580421⟩,
  ⟨4344352,4580066⟩,
  ⟨4343981,4579712⟩,
  ⟨4343610,4579359⟩
]

theorem screenA109300Block01152_01184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01152 screenA109300Boundary01184 screenA109300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1152 screenA109300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01184_01216 : List CellEndpoint := [
  ⟨4343239,4579005⟩,
  ⟨4342868,4578652⟩,
  ⟨4342498,4578299⟩,
  ⟨4342128,4577946⟩,
  ⟨4341759,4577594⟩,
  ⟨4341389,4577242⟩,
  ⟨4341020,4576890⟩,
  ⟨4340651,4576538⟩,
  ⟨4340283,4576187⟩,
  ⟨4339915,4575836⟩,
  ⟨4339547,4575485⟩,
  ⟨4339179,4575134⟩,
  ⟨4338812,4574784⟩,
  ⟨4338445,4574434⟩,
  ⟨4338078,4574085⟩,
  ⟨4337711,4573735⟩,
  ⟨4337345,4573386⟩,
  ⟨4336979,4573037⟩,
  ⟨4336613,4572688⟩,
  ⟨4336248,4572340⟩,
  ⟨4335882,4571992⟩,
  ⟨4335518,4571644⟩,
  ⟨4335153,4571296⟩,
  ⟨4334789,4570949⟩,
  ⟨4334425,4570602⟩,
  ⟨4334061,4570255⟩,
  ⟨4333697,4569909⟩,
  ⟨4333334,4569562⟩,
  ⟨4332971,4569216⟩,
  ⟨4332608,4568871⟩,
  ⟨4332246,4568525⟩,
  ⟨4331884,4568180⟩
]

theorem screenA109300Block01184_01216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01184 screenA109300Boundary01216 screenA109300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1184 screenA109300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01216_01248 : List CellEndpoint := [
  ⟨4331522,4567835⟩,
  ⟨4331160,4567490⟩,
  ⟨4330799,4567146⟩,
  ⟨4330438,4566802⟩,
  ⟨4330077,4566458⟩,
  ⟨4329716,4566114⟩,
  ⟨4329356,4565771⟩,
  ⟨4328996,4565427⟩,
  ⟨4328636,4565084⟩,
  ⟨4328277,4564742⟩,
  ⟨4327917,4564399⟩,
  ⟨4327558,4564057⟩,
  ⟨4327200,4563715⟩,
  ⟨4326841,4563374⟩,
  ⟨4326483,4563032⟩,
  ⟨4326125,4562691⟩,
  ⟨4325768,4562350⟩,
  ⟨4325410,4562010⟩,
  ⟨4325053,4561669⟩,
  ⟨4324696,4561329⟩,
  ⟨4324340,4560989⟩,
  ⟨4323983,4560650⟩,
  ⟨4323627,4560311⟩,
  ⟨4323271,4559971⟩,
  ⟨4322916,4559633⟩,
  ⟨4322561,4559294⟩,
  ⟨4322205,4558956⟩,
  ⟨4321851,4558617⟩,
  ⟨4321496,4558280⟩,
  ⟨4321142,4557942⟩,
  ⟨4320788,4557605⟩,
  ⟨4320434,4557268⟩
]

theorem screenA109300Block01216_01248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01216 screenA109300Boundary01248 screenA109300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1216 screenA109300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01248_01280 : List CellEndpoint := [
  ⟨4320081,4556931⟩,
  ⟨4319727,4556594⟩,
  ⟨4319374,4556258⟩,
  ⟨4319022,4555922⟩,
  ⟨4318669,4555586⟩,
  ⟨4318317,4555250⟩,
  ⟨4317965,4554915⟩,
  ⟨4317613,4554580⟩,
  ⟨4317262,4554245⟩,
  ⟨4316911,4553910⟩,
  ⟨4316560,4553576⟩,
  ⟨4316209,4553241⟩,
  ⟨4315859,4552907⟩,
  ⟨4315509,4552574⟩,
  ⟨4315159,4552240⟩,
  ⟨4314809,4551907⟩,
  ⟨4314460,4551574⟩,
  ⟨4314110,4551241⟩,
  ⟨4313761,4550909⟩,
  ⟨4313413,4550577⟩,
  ⟨4313064,4550245⟩,
  ⟨4312716,4549913⟩,
  ⟨4312368,4549582⟩,
  ⟨4312021,4549250⟩,
  ⟨4311673,4548919⟩,
  ⟨4311326,4548588⟩,
  ⟨4310979,4548258⟩,
  ⟨4310632,4547927⟩,
  ⟨4310286,4547597⟩,
  ⟨4309940,4547268⟩,
  ⟨4309594,4546938⟩,
  ⟨4309248,4546609⟩
]

theorem screenA109300Block01248_01280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01248 screenA109300Boundary01280 screenA109300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1248 screenA109300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01280_01312 : List CellEndpoint := [
  ⟨4308902,4546279⟩,
  ⟨4308557,4545950⟩,
  ⟨4308212,4545622⟩,
  ⟨4307868,4545293⟩,
  ⟨4307523,4544965⟩,
  ⟨4307179,4544637⟩,
  ⟨4306835,4544309⟩,
  ⟨4306491,4543982⟩,
  ⟨4306147,4543655⟩,
  ⟨4305804,4543328⟩,
  ⟨4305461,4543001⟩,
  ⟨4305118,4542674⟩,
  ⟨4304776,4542348⟩,
  ⟨4304433,4542022⟩,
  ⟨4304091,4541696⟩,
  ⟨4303750,4541370⟩,
  ⟨4303408,4541045⟩,
  ⟨4303067,4540720⟩,
  ⟨4302725,4540395⟩,
  ⟨4302385,4540070⟩,
  ⟨4302044,4539745⟩,
  ⟨4301703,4539421⟩,
  ⟨4301363,4539097⟩,
  ⟨4301023,4538773⟩,
  ⟨4300684,4538450⟩,
  ⟨4300344,4538126⟩,
  ⟨4300005,4537803⟩,
  ⟨4299666,4537480⟩,
  ⟨4299327,4537157⟩,
  ⟨4298989,4536835⟩,
  ⟨4298650,4536513⟩,
  ⟨4298312,4536191⟩
]

theorem screenA109300Block01280_01312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01280 screenA109300Boundary01312 screenA109300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1280 screenA109300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01312_01344 : List CellEndpoint := [
  ⟨4297974,4535869⟩,
  ⟨4297637,4535547⟩,
  ⟨4297300,4535226⟩,
  ⟨4296962,4534905⟩,
  ⟨4296625,4534584⟩,
  ⟨4296289,4534263⟩,
  ⟨4295952,4533943⟩,
  ⟨4295616,4533623⟩,
  ⟨4295280,4533303⟩,
  ⟨4294944,4532983⟩,
  ⟨4294609,4532663⟩,
  ⟨4294274,4532344⟩,
  ⟨4293939,4532025⟩,
  ⟨4293604,4531706⟩,
  ⟨4293269,4531387⟩,
  ⟨4292935,4531069⟩,
  ⟨4292601,4530750⟩,
  ⟨4292267,4530432⟩,
  ⟨4291933,4530115⟩,
  ⟨4291600,4529797⟩,
  ⟨4291266,4529480⟩,
  ⟨4290933,4529163⟩,
  ⟨4290601,4528846⟩,
  ⟨4290268,4528529⟩,
  ⟨4289936,4528212⟩,
  ⟨4289604,4527896⟩,
  ⟨4289272,4527580⟩,
  ⟨4288940,4527264⟩,
  ⟨4288609,4526949⟩,
  ⟨4288277,4526633⟩,
  ⟨4287946,4526318⟩,
  ⟨4287616,4526003⟩
]

theorem screenA109300Block01312_01344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01312 screenA109300Boundary01344 screenA109300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1312 screenA109300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01344_01376 : List CellEndpoint := [
  ⟨4287285,4525688⟩,
  ⟨4286955,4525374⟩,
  ⟨4286625,4525059⟩,
  ⟨4286295,4524745⟩,
  ⟨4285965,4524431⟩,
  ⟨4285636,4524117⟩,
  ⟨4285307,4523804⟩,
  ⟨4284978,4523491⟩,
  ⟨4284649,4523178⟩,
  ⟨4284320,4522865⟩,
  ⟨4283992,4522552⟩,
  ⟨4283664,4522240⟩,
  ⟨4283336,4521927⟩,
  ⟨4283008,4521615⟩,
  ⟨4282681,4521304⟩,
  ⟨4282354,4520992⟩,
  ⟨4282027,4520681⟩,
  ⟨4281700,4520369⟩,
  ⟨4281373,4520058⟩,
  ⟨4281047,4519748⟩,
  ⟨4280721,4519437⟩,
  ⟨4280395,4519127⟩,
  ⟨4280069,4518817⟩,
  ⟨4279743,4518507⟩,
  ⟨4279418,4518197⟩,
  ⟨4279093,4517887⟩,
  ⟨4278768,4517578⟩,
  ⟨4278444,4517269⟩,
  ⟨4278119,4516960⟩,
  ⟨4277795,4516651⟩,
  ⟨4277471,4516343⟩,
  ⟨4277147,4516035⟩
]

theorem screenA109300Block01344_01376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01344 screenA109300Boundary01376 screenA109300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1344 screenA109300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01376_01408 : List CellEndpoint := [
  ⟨4276824,4515726⟩,
  ⟨4276500,4515419⟩,
  ⟨4276177,4515111⟩,
  ⟨4275854,4514803⟩,
  ⟨4275531,4514496⟩,
  ⟨4275209,4514189⟩,
  ⟨4274887,4513882⟩,
  ⟨4274564,4513576⟩,
  ⟨4274243,4513269⟩,
  ⟨4273921,4512963⟩,
  ⟨4273599,4512657⟩,
  ⟨4273278,4512351⟩,
  ⟨4272957,4512045⟩,
  ⟨4272636,4511740⟩,
  ⟨4272316,4511435⟩,
  ⟨4271995,4511130⟩,
  ⟨4271675,4510825⟩,
  ⟨4271355,4510520⟩,
  ⟨4271035,4510216⟩,
  ⟨4270716,4509911⟩,
  ⟨4270396,4509607⟩,
  ⟨4270077,4509304⟩,
  ⟨4269758,4509000⟩,
  ⟨4269439,4508696⟩,
  ⟨4269121,4508393⟩,
  ⟨4268803,4508090⟩,
  ⟨4268484,4507787⟩,
  ⟨4268166,4507485⟩,
  ⟨4267849,4507182⟩,
  ⟨4267531,4506880⟩,
  ⟨4267214,4506578⟩,
  ⟨4266897,4506276⟩
]

theorem screenA109300Block01376_01408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01376 screenA109300Boundary01408 screenA109300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1376 screenA109300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01408_01440 : List CellEndpoint := [
  ⟨4266580,4505974⟩,
  ⟨4266263,4505673⟩,
  ⟨4265947,4505372⟩,
  ⟨4265630,4505070⟩,
  ⟨4265314,4504770⟩,
  ⟨4264998,4504469⟩,
  ⟨4264683,4504168⟩,
  ⟨4264367,4503868⟩,
  ⟨4264052,4503568⟩,
  ⟨4263737,4503268⟩,
  ⟨4263422,4502968⟩,
  ⟨4263107,4502669⟩,
  ⟨4262793,4502369⟩,
  ⟨4262478,4502070⟩,
  ⟨4262164,4501771⟩,
  ⟨4261850,4501472⟩,
  ⟨4261537,4501174⟩,
  ⟨4261223,4500876⟩,
  ⟨4260910,4500577⟩,
  ⟨4260597,4500279⟩,
  ⟨4260284,4499982⟩,
  ⟨4259971,4499684⟩,
  ⟨4259659,4499386⟩,
  ⟨4259346,4499089⟩,
  ⟨4259034,4498792⟩,
  ⟨4258722,4498495⟩,
  ⟨4258411,4498199⟩,
  ⟨4258099,4497902⟩,
  ⟨4257788,4497606⟩,
  ⟨4257477,4497310⟩,
  ⟨4257166,4497014⟩,
  ⟨4256855,4496718⟩
]

theorem screenA109300Block01408_01440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01408 screenA109300Boundary01440 screenA109300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1408 screenA109300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01440_01472 : List CellEndpoint := [
  ⟨4256544,4496423⟩,
  ⟨4256234,4496127⟩,
  ⟨4255924,4495832⟩,
  ⟨4255614,4495537⟩,
  ⟨4255304,4495242⟩,
  ⟨4254995,4494948⟩,
  ⟨4254685,4494653⟩,
  ⟨4254376,4494359⟩,
  ⟨4254067,4494065⟩,
  ⟨4253758,4493771⟩,
  ⟨4253450,4493477⟩,
  ⟨4253141,4493184⟩,
  ⟨4252833,4492890⟩,
  ⟨4252525,4492597⟩,
  ⟨4252217,4492304⟩,
  ⟨4251909,4492012⟩,
  ⟨4251602,4491719⟩,
  ⟨4251295,4491427⟩,
  ⟨4250988,4491134⟩,
  ⟨4250681,4490842⟩,
  ⟨4250374,4490551⟩,
  ⟨4250068,4490259⟩,
  ⟨4249761,4489967⟩,
  ⟨4249455,4489676⟩,
  ⟨4249149,4489385⟩,
  ⟨4248843,4489094⟩,
  ⟨4248538,4488803⟩,
  ⟨4248232,4488513⟩,
  ⟨4247927,4488222⟩,
  ⟨4247622,4487932⟩,
  ⟨4247317,4487642⟩,
  ⟨4247013,4487352⟩
]

theorem screenA109300Block01440_01472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01440 screenA109300Boundary01472 screenA109300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1440 screenA109300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01472_01504 : List CellEndpoint := [
  ⟨4246708,4487063⟩,
  ⟨4246404,4486773⟩,
  ⟨4246100,4486484⟩,
  ⟨4245796,4486195⟩,
  ⟨4245493,4485906⟩,
  ⟨4245189,4485617⟩,
  ⟨4244886,4485328⟩,
  ⟨4244583,4485040⟩,
  ⟨4244280,4484752⟩,
  ⟨4243977,4484464⟩,
  ⟨4243674,4484176⟩,
  ⟨4243372,4483888⟩,
  ⟨4243070,4483600⟩,
  ⟨4242768,4483313⟩,
  ⟨4242466,4483026⟩,
  ⟨4242164,4482739⟩,
  ⟨4241863,4482452⟩,
  ⟨4241561,4482165⟩,
  ⟨4241260,4481879⟩,
  ⟨4240959,4481593⟩,
  ⟨4240659,4481306⟩,
  ⟨4240358,4481021⟩,
  ⟨4240058,4480735⟩,
  ⟨4239757,4480449⟩,
  ⟨4239457,4480164⟩,
  ⟨4239158,4479878⟩,
  ⟨4238858,4479593⟩,
  ⟨4238558,4479308⟩,
  ⟨4238259,4479024⟩,
  ⟨4237960,4478739⟩,
  ⟨4237661,4478455⟩,
  ⟨4237362,4478171⟩
]

theorem screenA109300Block01472_01504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01472 screenA109300Boundary01504 screenA109300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1472 screenA109300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01504_01536 : List CellEndpoint := [
  ⟨4237064,4477887⟩,
  ⟨4236765,4477603⟩,
  ⟨4236467,4477319⟩,
  ⟨4236169,4477035⟩,
  ⟨4235871,4476752⟩,
  ⟨4235574,4476469⟩,
  ⟨4235276,4476186⟩,
  ⟨4234979,4475903⟩,
  ⟨4234682,4475620⟩,
  ⟨4234385,4475338⟩,
  ⟨4234088,4475056⟩,
  ⟨4233791,4474773⟩,
  ⟨4233495,4474491⟩,
  ⟨4233198,4474210⟩,
  ⟨4232902,4473928⟩,
  ⟨4232606,4473646⟩,
  ⟨4232311,4473365⟩,
  ⟨4232015,4473084⟩,
  ⟨4231720,4472803⟩,
  ⟨4231424,4472522⟩,
  ⟨4231129,4472242⟩,
  ⟨4230835,4471961⟩,
  ⟨4230540,4471681⟩,
  ⟨4230245,4471401⟩,
  ⟨4229951,4471121⟩,
  ⟨4229657,4470841⟩,
  ⟨4229363,4470561⟩,
  ⟨4229069,4470282⟩,
  ⟨4228775,4470002⟩,
  ⟨4228482,4469723⟩,
  ⟨4228189,4469444⟩,
  ⟨4227896,4469166⟩
]

theorem screenA109300Block01504_01536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01504 screenA109300Boundary01536 screenA109300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 1504 screenA109300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows01024_01088 : List CellEndpoint := screenA109300Rows01024_01056++screenA109300Rows01056_01088
theorem screenA109300Block01024_01088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary01088 screenA109300Rows01024_01088 :=
  screenA109300Block01024_01056.append screenA109300Block01056_01088

def screenA109300Rows01088_01152 : List CellEndpoint := screenA109300Rows01088_01120++screenA109300Rows01120_01152
theorem screenA109300Block01088_01152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01088 screenA109300Boundary01152 screenA109300Rows01088_01152 :=
  screenA109300Block01088_01120.append screenA109300Block01120_01152

def screenA109300Rows01024_01152 : List CellEndpoint := screenA109300Rows01024_01088++screenA109300Rows01088_01152
theorem screenA109300Block01024_01152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary01152 screenA109300Rows01024_01152 :=
  screenA109300Block01024_01088.append screenA109300Block01088_01152

def screenA109300Rows01152_01216 : List CellEndpoint := screenA109300Rows01152_01184++screenA109300Rows01184_01216
theorem screenA109300Block01152_01216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01152 screenA109300Boundary01216 screenA109300Rows01152_01216 :=
  screenA109300Block01152_01184.append screenA109300Block01184_01216

def screenA109300Rows01216_01280 : List CellEndpoint := screenA109300Rows01216_01248++screenA109300Rows01248_01280
theorem screenA109300Block01216_01280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01216 screenA109300Boundary01280 screenA109300Rows01216_01280 :=
  screenA109300Block01216_01248.append screenA109300Block01248_01280

def screenA109300Rows01152_01280 : List CellEndpoint := screenA109300Rows01152_01216++screenA109300Rows01216_01280
theorem screenA109300Block01152_01280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01152 screenA109300Boundary01280 screenA109300Rows01152_01280 :=
  screenA109300Block01152_01216.append screenA109300Block01216_01280

def screenA109300Rows01024_01280 : List CellEndpoint := screenA109300Rows01024_01152++screenA109300Rows01152_01280
theorem screenA109300Block01024_01280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary01280 screenA109300Rows01024_01280 :=
  screenA109300Block01024_01152.append screenA109300Block01152_01280

def screenA109300Rows01280_01344 : List CellEndpoint := screenA109300Rows01280_01312++screenA109300Rows01312_01344
theorem screenA109300Block01280_01344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01280 screenA109300Boundary01344 screenA109300Rows01280_01344 :=
  screenA109300Block01280_01312.append screenA109300Block01312_01344

def screenA109300Rows01344_01408 : List CellEndpoint := screenA109300Rows01344_01376++screenA109300Rows01376_01408
theorem screenA109300Block01344_01408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01344 screenA109300Boundary01408 screenA109300Rows01344_01408 :=
  screenA109300Block01344_01376.append screenA109300Block01376_01408

def screenA109300Rows01280_01408 : List CellEndpoint := screenA109300Rows01280_01344++screenA109300Rows01344_01408
theorem screenA109300Block01280_01408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01280 screenA109300Boundary01408 screenA109300Rows01280_01408 :=
  screenA109300Block01280_01344.append screenA109300Block01344_01408

def screenA109300Rows01408_01472 : List CellEndpoint := screenA109300Rows01408_01440++screenA109300Rows01440_01472
theorem screenA109300Block01408_01472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01408 screenA109300Boundary01472 screenA109300Rows01408_01472 :=
  screenA109300Block01408_01440.append screenA109300Block01440_01472

def screenA109300Rows01472_01536 : List CellEndpoint := screenA109300Rows01472_01504++screenA109300Rows01504_01536
theorem screenA109300Block01472_01536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01472 screenA109300Boundary01536 screenA109300Rows01472_01536 :=
  screenA109300Block01472_01504.append screenA109300Block01504_01536

def screenA109300Rows01408_01536 : List CellEndpoint := screenA109300Rows01408_01472++screenA109300Rows01472_01536
theorem screenA109300Block01408_01536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01408 screenA109300Boundary01536 screenA109300Rows01408_01536 :=
  screenA109300Block01408_01472.append screenA109300Block01472_01536

def screenA109300Rows01280_01536 : List CellEndpoint := screenA109300Rows01280_01408++screenA109300Rows01408_01536
theorem screenA109300Block01280_01536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01280 screenA109300Boundary01536 screenA109300Rows01280_01536 :=
  screenA109300Block01280_01408.append screenA109300Block01408_01536

def screenA109300Rows01024_01536 : List CellEndpoint := screenA109300Rows01024_01280++screenA109300Rows01280_01536
theorem screenA109300Block01024_01536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary01536 screenA109300Rows01024_01536 :=
  screenA109300Block01024_01280.append screenA109300Block01280_01536

end V8.RealModel.ScreenGrid
