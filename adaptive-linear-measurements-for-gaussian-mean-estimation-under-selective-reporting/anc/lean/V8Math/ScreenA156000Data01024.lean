import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows01024_01056 : List CellEndpoint := [
  ⟨4489173,4718264⟩,
  ⟨4488757,4717867⟩,
  ⟨4488342,4717470⟩,
  ⟨4487927,4717074⟩,
  ⟨4487513,4716678⟩,
  ⟨4487099,4716282⟩,
  ⟨4486685,4715886⟩,
  ⟨4486272,4715491⟩,
  ⟨4485859,4715096⟩,
  ⟨4485446,4714702⟩,
  ⟨4485034,4714308⟩,
  ⟨4484622,4713914⟩,
  ⟨4484211,4713521⟩,
  ⟨4483800,4713128⟩,
  ⟨4483389,4712735⟩,
  ⟨4482978,4712343⟩,
  ⟨4482568,4711951⟩,
  ⟨4482159,4711559⟩,
  ⟨4481749,4711168⟩,
  ⟨4481340,4710777⟩,
  ⟨4480932,4710386⟩,
  ⟨4480524,4709996⟩,
  ⟨4480116,4709606⟩,
  ⟨4479708,4709217⟩,
  ⟨4479301,4708828⟩,
  ⟨4478894,4708439⟩,
  ⟨4478488,4708050⟩,
  ⟨4478082,4707662⟩,
  ⟨4477676,4707274⟩,
  ⟨4477270,4706887⟩,
  ⟨4476865,4706499⟩,
  ⟨4476461,4706113⟩
]

theorem screenA156000Block01024_01056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary01056 screenA156000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1024 screenA156000Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01056_01088 : List CellEndpoint := [
  ⟨4476056,4705726⟩,
  ⟨4475652,4705340⟩,
  ⟨4475249,4704954⟩,
  ⟨4474845,4704569⟩,
  ⟨4474442,4704183⟩,
  ⟨4474040,4703799⟩,
  ⟨4473637,4703414⟩,
  ⟨4473235,4703030⟩,
  ⟨4472834,4702646⟩,
  ⟨4472433,4702263⟩,
  ⟨4472032,4701879⟩,
  ⟨4471631,4701497⟩,
  ⟨4471231,4701114⟩,
  ⟨4470831,4700732⟩,
  ⟨4470432,4700350⟩,
  ⟨4470032,4699969⟩,
  ⟨4469633,4699587⟩,
  ⟨4469235,4699207⟩,
  ⟨4468837,4698826⟩,
  ⟨4468439,4698446⟩,
  ⟨4468041,4698066⟩,
  ⟨4467644,4697686⟩,
  ⟨4467247,4697307⟩,
  ⟨4466851,4696928⟩,
  ⟨4466455,4696550⟩,
  ⟨4466059,4696171⟩,
  ⟨4465663,4695793⟩,
  ⟨4465268,4695416⟩,
  ⟨4464873,4695038⟩,
  ⟨4464479,4694661⟩,
  ⟨4464085,4694285⟩,
  ⟨4463691,4693908⟩
]

theorem screenA156000Block01056_01088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01056 screenA156000Boundary01088 screenA156000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1056 screenA156000Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01088_01120 : List CellEndpoint := [
  ⟨4463297,4693532⟩,
  ⟨4462904,4693157⟩,
  ⟨4462511,4692781⟩,
  ⟨4462119,4692406⟩,
  ⟨4461727,4692031⟩,
  ⟨4461335,4691657⟩,
  ⟨4460943,4691283⟩,
  ⟨4460552,4690909⟩,
  ⟨4460161,4690536⟩,
  ⟨4459771,4690162⟩,
  ⟨4459380,4689789⟩,
  ⟨4458990,4689417⟩,
  ⟨4458601,4689045⟩,
  ⟨4458212,4688673⟩,
  ⟨4457823,4688301⟩,
  ⟨4457434,4687930⟩,
  ⟨4457046,4687559⟩,
  ⟨4456658,4687188⟩,
  ⟨4456270,4686818⟩,
  ⟨4455883,4686448⟩,
  ⟨4455496,4686078⟩,
  ⟨4455109,4685708⟩,
  ⟨4454722,4685339⟩,
  ⟨4454336,4684970⟩,
  ⟨4453951,4684602⟩,
  ⟨4453565,4684233⟩,
  ⟨4453180,4683865⟩,
  ⟨4452795,4683498⟩,
  ⟨4452411,4683130⟩,
  ⟨4452027,4682763⟩,
  ⟨4451643,4682397⟩,
  ⟨4451259,4682030⟩
]

theorem screenA156000Block01088_01120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01088 screenA156000Boundary01120 screenA156000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1088 screenA156000Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01120_01152 : List CellEndpoint := [
  ⟨4450876,4681664⟩,
  ⟨4450493,4681298⟩,
  ⟨4450110,4680933⟩,
  ⟨4449728,4680567⟩,
  ⟨4449346,4680203⟩,
  ⟨4448964,4679838⟩,
  ⟨4448583,4679474⟩,
  ⟨4448202,4679110⟩,
  ⟨4447821,4678746⟩,
  ⟨4447441,4678382⟩,
  ⟨4447060,4678019⟩,
  ⟨4446681,4677656⟩,
  ⟨4446301,4677294⟩,
  ⟨4445922,4676931⟩,
  ⟨4445543,4676569⟩,
  ⟨4445164,4676208⟩,
  ⟨4444786,4675846⟩,
  ⟨4444408,4675485⟩,
  ⟨4444030,4675124⟩,
  ⟨4443653,4674764⟩,
  ⟨4443276,4674404⟩,
  ⟨4442899,4674044⟩,
  ⟨4442522,4673684⟩,
  ⟨4442146,4673325⟩,
  ⟨4441770,4672966⟩,
  ⟨4441394,4672607⟩,
  ⟨4441019,4672248⟩,
  ⟨4440644,4671890⟩,
  ⟨4440269,4671532⟩,
  ⟨4439895,4671175⟩,
  ⟨4439521,4670817⟩,
  ⟨4439147,4670460⟩
]

theorem screenA156000Block01120_01152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01120 screenA156000Boundary01152 screenA156000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1120 screenA156000Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01152_01184 : List CellEndpoint := [
  ⟨4438773,4670103⟩,
  ⟨4438400,4669747⟩,
  ⟨4438027,4669391⟩,
  ⟨4437655,4669035⟩,
  ⟨4437282,4668679⟩,
  ⟨4436910,4668324⟩,
  ⟨4436538,4667969⟩,
  ⟨4436167,4667614⟩,
  ⟨4435796,4667259⟩,
  ⟨4435425,4666905⟩,
  ⟨4435054,4666551⟩,
  ⟨4434684,4666198⟩,
  ⟨4434314,4665844⟩,
  ⟨4433944,4665491⟩,
  ⟨4433575,4665138⟩,
  ⟨4433205,4664786⟩,
  ⟨4432837,4664433⟩,
  ⟨4432468,4664081⟩,
  ⟨4432100,4663730⟩,
  ⟨4431732,4663378⟩,
  ⟨4431364,4663027⟩,
  ⟨4430996,4662676⟩,
  ⟨4430629,4662325⟩,
  ⟨4430262,4661975⟩,
  ⟨4429896,4661625⟩,
  ⟨4429529,4661275⟩,
  ⟨4429163,4660926⟩,
  ⟨4428798,4660576⟩,
  ⟨4428432,4660227⟩,
  ⟨4428067,4659879⟩,
  ⟨4427702,4659530⟩,
  ⟨4427338,4659182⟩
]

theorem screenA156000Block01152_01184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01152 screenA156000Boundary01184 screenA156000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1152 screenA156000Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01184_01216 : List CellEndpoint := [
  ⟨4426973,4658834⟩,
  ⟨4426609,4658487⟩,
  ⟨4426245,4658139⟩,
  ⟨4425882,4657792⟩,
  ⟨4425519,4657445⟩,
  ⟨4425156,4657099⟩,
  ⟨4424793,4656752⟩,
  ⟨4424431,4656406⟩,
  ⟨4424069,4656061⟩,
  ⟨4423707,4655715⟩,
  ⟨4423345,4655370⟩,
  ⟨4422984,4655025⟩,
  ⟨4422623,4654680⟩,
  ⟨4422262,4654336⟩,
  ⟨4421902,4653992⟩,
  ⟨4421541,4653648⟩,
  ⟨4421182,4653304⟩,
  ⟨4420822,4652961⟩,
  ⟨4420462,4652618⟩,
  ⟨4420103,4652275⟩,
  ⟨4419745,4651932⟩,
  ⟨4419386,4651590⟩,
  ⟨4419028,4651248⟩,
  ⟨4418670,4650906⟩,
  ⟨4418312,4650564⟩,
  ⟨4417954,4650223⟩,
  ⟨4417597,4649882⟩,
  ⟨4417240,4649541⟩,
  ⟨4416884,4649201⟩,
  ⟨4416527,4648860⟩,
  ⟨4416171,4648520⟩,
  ⟨4415815,4648181⟩
]

theorem screenA156000Block01184_01216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01184 screenA156000Boundary01216 screenA156000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1184 screenA156000Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01216_01248 : List CellEndpoint := [
  ⟨4415460,4647841⟩,
  ⟨4415104,4647502⟩,
  ⟨4414749,4647163⟩,
  ⟨4414394,4646824⟩,
  ⟨4414040,4646486⟩,
  ⟨4413686,4646148⟩,
  ⟨4413332,4645810⟩,
  ⟨4412978,4645472⟩,
  ⟨4412624,4645134⟩,
  ⟨4412271,4644797⟩,
  ⟨4411918,4644460⟩,
  ⟨4411565,4644124⟩,
  ⟨4411213,4643787⟩,
  ⟨4410861,4643451⟩,
  ⟨4410509,4643115⟩,
  ⟨4410157,4642779⟩,
  ⟨4409806,4642444⟩,
  ⟨4409455,4642109⟩,
  ⟨4409104,4641774⟩,
  ⟨4408753,4641439⟩,
  ⟨4408403,4641105⟩,
  ⟨4408053,4640770⟩,
  ⟨4407703,4640437⟩,
  ⟨4407353,4640103⟩,
  ⟨4407004,4639769⟩,
  ⟨4406655,4639436⟩,
  ⟨4406306,4639103⟩,
  ⟨4405957,4638770⟩,
  ⟨4405609,4638438⟩,
  ⟨4405261,4638106⟩,
  ⟨4404913,4637774⟩,
  ⟨4404566,4637442⟩
]

theorem screenA156000Block01216_01248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01216 screenA156000Boundary01248 screenA156000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1216 screenA156000Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01248_01280 : List CellEndpoint := [
  ⟨4404218,4637111⟩,
  ⟨4403871,4636779⟩,
  ⟨4403525,4636448⟩,
  ⟨4403178,4636118⟩,
  ⟨4402832,4635787⟩,
  ⟨4402486,4635457⟩,
  ⟨4402140,4635127⟩,
  ⟨4401794,4634797⟩,
  ⟨4401449,4634467⟩,
  ⟨4401104,4634138⟩,
  ⟨4400759,4633809⟩,
  ⟨4400415,4633480⟩,
  ⟨4400070,4633152⟩,
  ⟨4399726,4632823⟩,
  ⟨4399383,4632495⟩,
  ⟨4399039,4632167⟩,
  ⟨4398696,4631840⟩,
  ⟨4398353,4631512⟩,
  ⟨4398010,4631185⟩,
  ⟨4397667,4630858⟩,
  ⟨4397325,4630532⟩,
  ⟨4396983,4630205⟩,
  ⟨4396641,4629879⟩,
  ⟨4396300,4629553⟩,
  ⟨4395958,4629227⟩,
  ⟨4395617,4628902⟩,
  ⟨4395276,4628576⟩,
  ⟨4394936,4628251⟩,
  ⟨4394595,4627926⟩,
  ⟨4394255,4627602⟩,
  ⟨4393915,4627278⟩,
  ⟨4393576,4626953⟩
]

theorem screenA156000Block01248_01280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01248 screenA156000Boundary01280 screenA156000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1248 screenA156000Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01280_01312 : List CellEndpoint := [
  ⟨4393236,4626630⟩,
  ⟨4392897,4626306⟩,
  ⟨4392558,4625983⟩,
  ⟨4392219,4625659⟩,
  ⟨4391881,4625336⟩,
  ⟨4391543,4625014⟩,
  ⟨4391205,4624691⟩,
  ⟨4390867,4624369⟩,
  ⟨4390530,4624047⟩,
  ⟨4390192,4623725⟩,
  ⟨4389855,4623404⟩,
  ⟨4389519,4623082⟩,
  ⟨4389182,4622761⟩,
  ⟨4388846,4622440⟩,
  ⟨4388510,4622120⟩,
  ⟨4388174,4621799⟩,
  ⟨4387838,4621479⟩,
  ⟨4387503,4621159⟩,
  ⟨4387168,4620839⟩,
  ⟨4386833,4620520⟩,
  ⟨4386498,4620200⟩,
  ⟨4386164,4619881⟩,
  ⟨4385830,4619562⟩,
  ⟨4385496,4619244⟩,
  ⟨4385162,4618925⟩,
  ⟨4384829,4618607⟩,
  ⟨4384495,4618289⟩,
  ⟨4384162,4617972⟩,
  ⟨4383830,4617654⟩,
  ⟨4383497,4617337⟩,
  ⟨4383165,4617020⟩,
  ⟨4382833,4616703⟩
]

theorem screenA156000Block01280_01312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01280 screenA156000Boundary01312 screenA156000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1280 screenA156000Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01312_01344 : List CellEndpoint := [
  ⟨4382501,4616386⟩,
  ⟨4382169,4616070⟩,
  ⟨4381838,4615754⟩,
  ⟨4381506,4615438⟩,
  ⟨4381176,4615122⟩,
  ⟨4380845,4614807⟩,
  ⟨4380514,4614491⟩,
  ⟨4380184,4614176⟩,
  ⟨4379854,4613861⟩,
  ⟨4379524,4613547⟩,
  ⟨4379195,4613232⟩,
  ⟨4378865,4612918⟩,
  ⟨4378536,4612604⟩,
  ⟨4378207,4612290⟩,
  ⟨4377879,4611977⟩,
  ⟨4377550,4611663⟩,
  ⟨4377222,4611350⟩,
  ⟨4376894,4611037⟩,
  ⟨4376566,4610725⟩,
  ⟨4376239,4610412⟩,
  ⟨4375911,4610100⟩,
  ⟨4375584,4609788⟩,
  ⟨4375257,4609476⟩,
  ⟨4374931,4609164⟩,
  ⟨4374604,4608853⟩,
  ⟨4374278,4608542⟩,
  ⟨4373952,4608231⟩,
  ⟨4373626,4607920⟩,
  ⟨4373300,4607610⟩,
  ⟨4372975,4607299⟩,
  ⟨4372650,4606989⟩,
  ⟨4372325,4606679⟩
]

theorem screenA156000Block01312_01344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01312 screenA156000Boundary01344 screenA156000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1312 screenA156000Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01344_01376 : List CellEndpoint := [
  ⟨4372000,4606370⟩,
  ⟨4371676,4606060⟩,
  ⟨4371352,4605751⟩,
  ⟨4371028,4605442⟩,
  ⟨4370704,4605133⟩,
  ⟨4370380,4604824⟩,
  ⟨4370057,4604516⟩,
  ⟨4369734,4604208⟩,
  ⟨4369411,4603900⟩,
  ⟨4369088,4603592⟩,
  ⟨4368766,4603284⟩,
  ⟨4368443,4602977⟩,
  ⟨4368121,4602670⟩,
  ⟨4367799,4602363⟩,
  ⟨4367478,4602056⟩,
  ⟨4367156,4601749⟩,
  ⟨4366835,4601443⟩,
  ⟨4366514,4601137⟩,
  ⟨4366193,4600831⟩,
  ⟨4365873,4600525⟩,
  ⟨4365552,4600220⟩,
  ⟨4365232,4599914⟩,
  ⟨4364912,4599609⟩,
  ⟨4364593,4599304⟩,
  ⟨4364273,4598999⟩,
  ⟨4363954,4598695⟩,
  ⟨4363635,4598391⟩,
  ⟨4363316,4598087⟩,
  ⟨4362997,4597783⟩,
  ⟨4362679,4597479⟩,
  ⟨4362361,4597175⟩,
  ⟨4362043,4596872⟩
]

theorem screenA156000Block01344_01376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01344 screenA156000Boundary01376 screenA156000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1344 screenA156000Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01376_01408 : List CellEndpoint := [
  ⟨4361725,4596569⟩,
  ⟨4361407,4596266⟩,
  ⟨4361090,4595964⟩,
  ⟨4360773,4595661⟩,
  ⟨4360456,4595359⟩,
  ⟨4360139,4595057⟩,
  ⟨4359822,4594755⟩,
  ⟨4359506,4594453⟩,
  ⟨4359190,4594152⟩,
  ⟨4358874,4593850⟩,
  ⟨4358558,4593549⟩,
  ⟨4358243,4593248⟩,
  ⟨4357927,4592948⟩,
  ⟨4357612,4592647⟩,
  ⟨4357297,4592347⟩,
  ⟨4356983,4592047⟩,
  ⟨4356668,4591747⟩,
  ⟨4356354,4591447⟩,
  ⟨4356040,4591148⟩,
  ⟨4355726,4590848⟩,
  ⟨4355412,4590549⟩,
  ⟨4355099,4590250⟩,
  ⟨4354785,4589952⟩,
  ⟨4354472,4589653⟩,
  ⟨4354159,4589355⟩,
  ⟨4353847,4589057⟩,
  ⟨4353534,4588759⟩,
  ⟨4353222,4588461⟩,
  ⟨4352910,4588164⟩,
  ⟨4352598,4587866⟩,
  ⟨4352286,4587569⟩,
  ⟨4351975,4587272⟩
]

theorem screenA156000Block01376_01408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01376 screenA156000Boundary01408 screenA156000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1376 screenA156000Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01408_01440 : List CellEndpoint := [
  ⟨4351664,4586975⟩,
  ⟨4351353,4586679⟩,
  ⟨4351042,4586382⟩,
  ⟨4350731,4586086⟩,
  ⟨4350421,4585790⟩,
  ⟨4350110,4585494⟩,
  ⟨4349800,4585199⟩,
  ⟨4349491,4584903⟩,
  ⟨4349181,4584608⟩,
  ⟨4348871,4584313⟩,
  ⟨4348562,4584018⟩,
  ⟨4348253,4583724⟩,
  ⟨4347944,4583429⟩,
  ⟨4347636,4583135⟩,
  ⟨4347327,4582841⟩,
  ⟨4347019,4582547⟩,
  ⟨4346711,4582253⟩,
  ⟨4346403,4581960⟩,
  ⟨4346095,4581666⟩,
  ⟨4345788,4581373⟩,
  ⟨4345480,4581080⟩,
  ⟨4345173,4580787⟩,
  ⟨4344866,4580495⟩,
  ⟨4344560,4580202⟩,
  ⟨4344253,4579910⟩,
  ⟨4343947,4579618⟩,
  ⟨4343641,4579326⟩,
  ⟨4343335,4579035⟩,
  ⟨4343029,4578743⟩,
  ⟨4342724,4578452⟩,
  ⟨4342418,4578161⟩,
  ⟨4342113,4577870⟩
]

theorem screenA156000Block01408_01440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01408 screenA156000Boundary01440 screenA156000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1408 screenA156000Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01440_01472 : List CellEndpoint := [
  ⟨4341808,4577579⟩,
  ⟨4341503,4577289⟩,
  ⟨4341199,4576998⟩,
  ⟨4340894,4576708⟩,
  ⟨4340590,4576418⟩,
  ⟨4340286,4576128⟩,
  ⟨4339982,4575839⟩,
  ⟨4339679,4575549⟩,
  ⟨4339375,4575260⟩,
  ⟨4339072,4574971⟩,
  ⟨4338769,4574682⟩,
  ⟨4338466,4574393⟩,
  ⟨4338163,4574105⟩,
  ⟨4337861,4573817⟩,
  ⟨4337558,4573528⟩,
  ⟨4337256,4573240⟩,
  ⟨4336954,4572953⟩,
  ⟨4336653,4572665⟩,
  ⟨4336351,4572378⟩,
  ⟨4336050,4572090⟩,
  ⟨4335749,4571803⟩,
  ⟨4335448,4571516⟩,
  ⟨4335147,4571230⟩,
  ⟨4334846,4570943⟩,
  ⟨4334546,4570657⟩,
  ⟨4334245,4570371⟩,
  ⟨4333945,4570085⟩,
  ⟨4333646,4569799⟩,
  ⟨4333346,4569513⟩,
  ⟨4333046,4569228⟩,
  ⟨4332747,4568942⟩,
  ⟨4332448,4568657⟩
]

theorem screenA156000Block01440_01472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01440 screenA156000Boundary01472 screenA156000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1440 screenA156000Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01472_01504 : List CellEndpoint := [
  ⟨4332149,4568372⟩,
  ⟨4331850,4568088⟩,
  ⟨4331552,4567803⟩,
  ⟨4331253,4567519⟩,
  ⟨4330955,4567234⟩,
  ⟨4330657,4566950⟩,
  ⟨4330359,4566667⟩,
  ⟨4330061,4566383⟩,
  ⟨4329764,4566099⟩,
  ⟨4329467,4565816⟩,
  ⟨4329170,4565533⟩,
  ⟨4328873,4565250⟩,
  ⟨4328576,4564967⟩,
  ⟨4328279,4564684⟩,
  ⟨4327983,4564402⟩,
  ⟨4327687,4564120⟩,
  ⟨4327391,4563838⟩,
  ⟨4327095,4563556⟩,
  ⟨4326799,4563274⟩,
  ⟨4326504,4562992⟩,
  ⟨4326208,4562711⟩,
  ⟨4325913,4562430⟩,
  ⟨4325618,4562148⟩,
  ⟨4325323,4561868⟩,
  ⟨4325029,4561587⟩,
  ⟨4324734,4561306⟩,
  ⟨4324440,4561026⟩,
  ⟨4324146,4560746⟩,
  ⟨4323852,4560466⟩,
  ⟨4323558,4560186⟩,
  ⟨4323265,4559906⟩,
  ⟨4322972,4559626⟩
]

theorem screenA156000Block01472_01504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01472 screenA156000Boundary01504 screenA156000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1472 screenA156000Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01504_01536 : List CellEndpoint := [
  ⟨4322678,4559347⟩,
  ⟨4322385,4559068⟩,
  ⟨4322093,4558789⟩,
  ⟨4321800,4558510⟩,
  ⟨4321507,4558231⟩,
  ⟨4321215,4557953⟩,
  ⟨4320923,4557674⟩,
  ⟨4320631,4557396⟩,
  ⟨4320339,4557118⟩,
  ⟨4320048,4556840⟩,
  ⟨4319756,4556563⟩,
  ⟨4319465,4556285⟩,
  ⟨4319174,4556008⟩,
  ⟨4318883,4555731⟩,
  ⟨4318592,4555454⟩,
  ⟨4318302,4555177⟩,
  ⟨4318011,4554900⟩,
  ⟨4317721,4554624⟩,
  ⟨4317431,4554347⟩,
  ⟨4317141,4554071⟩,
  ⟨4316852,4553795⟩,
  ⟨4316562,4553519⟩,
  ⟨4316273,4553244⟩,
  ⟨4315984,4552968⟩,
  ⟨4315695,4552693⟩,
  ⟨4315406,4552417⟩,
  ⟨4315117,4552142⟩,
  ⟨4314829,4551868⟩,
  ⟨4314540,4551593⟩,
  ⟨4314252,4551318⟩,
  ⟨4313964,4551044⟩,
  ⟨4313676,4550770⟩
]

theorem screenA156000Block01504_01536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01504 screenA156000Boundary01536 screenA156000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 1504 screenA156000Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows01024_01088 : List CellEndpoint := screenA156000Rows01024_01056++screenA156000Rows01056_01088
theorem screenA156000Block01024_01088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary01088 screenA156000Rows01024_01088 :=
  screenA156000Block01024_01056.append screenA156000Block01056_01088

def screenA156000Rows01088_01152 : List CellEndpoint := screenA156000Rows01088_01120++screenA156000Rows01120_01152
theorem screenA156000Block01088_01152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01088 screenA156000Boundary01152 screenA156000Rows01088_01152 :=
  screenA156000Block01088_01120.append screenA156000Block01120_01152

def screenA156000Rows01024_01152 : List CellEndpoint := screenA156000Rows01024_01088++screenA156000Rows01088_01152
theorem screenA156000Block01024_01152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary01152 screenA156000Rows01024_01152 :=
  screenA156000Block01024_01088.append screenA156000Block01088_01152

def screenA156000Rows01152_01216 : List CellEndpoint := screenA156000Rows01152_01184++screenA156000Rows01184_01216
theorem screenA156000Block01152_01216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01152 screenA156000Boundary01216 screenA156000Rows01152_01216 :=
  screenA156000Block01152_01184.append screenA156000Block01184_01216

def screenA156000Rows01216_01280 : List CellEndpoint := screenA156000Rows01216_01248++screenA156000Rows01248_01280
theorem screenA156000Block01216_01280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01216 screenA156000Boundary01280 screenA156000Rows01216_01280 :=
  screenA156000Block01216_01248.append screenA156000Block01248_01280

def screenA156000Rows01152_01280 : List CellEndpoint := screenA156000Rows01152_01216++screenA156000Rows01216_01280
theorem screenA156000Block01152_01280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01152 screenA156000Boundary01280 screenA156000Rows01152_01280 :=
  screenA156000Block01152_01216.append screenA156000Block01216_01280

def screenA156000Rows01024_01280 : List CellEndpoint := screenA156000Rows01024_01152++screenA156000Rows01152_01280
theorem screenA156000Block01024_01280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary01280 screenA156000Rows01024_01280 :=
  screenA156000Block01024_01152.append screenA156000Block01152_01280

def screenA156000Rows01280_01344 : List CellEndpoint := screenA156000Rows01280_01312++screenA156000Rows01312_01344
theorem screenA156000Block01280_01344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01280 screenA156000Boundary01344 screenA156000Rows01280_01344 :=
  screenA156000Block01280_01312.append screenA156000Block01312_01344

def screenA156000Rows01344_01408 : List CellEndpoint := screenA156000Rows01344_01376++screenA156000Rows01376_01408
theorem screenA156000Block01344_01408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01344 screenA156000Boundary01408 screenA156000Rows01344_01408 :=
  screenA156000Block01344_01376.append screenA156000Block01376_01408

def screenA156000Rows01280_01408 : List CellEndpoint := screenA156000Rows01280_01344++screenA156000Rows01344_01408
theorem screenA156000Block01280_01408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01280 screenA156000Boundary01408 screenA156000Rows01280_01408 :=
  screenA156000Block01280_01344.append screenA156000Block01344_01408

def screenA156000Rows01408_01472 : List CellEndpoint := screenA156000Rows01408_01440++screenA156000Rows01440_01472
theorem screenA156000Block01408_01472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01408 screenA156000Boundary01472 screenA156000Rows01408_01472 :=
  screenA156000Block01408_01440.append screenA156000Block01440_01472

def screenA156000Rows01472_01536 : List CellEndpoint := screenA156000Rows01472_01504++screenA156000Rows01504_01536
theorem screenA156000Block01472_01536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01472 screenA156000Boundary01536 screenA156000Rows01472_01536 :=
  screenA156000Block01472_01504.append screenA156000Block01504_01536

def screenA156000Rows01408_01536 : List CellEndpoint := screenA156000Rows01408_01472++screenA156000Rows01472_01536
theorem screenA156000Block01408_01536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01408 screenA156000Boundary01536 screenA156000Rows01408_01536 :=
  screenA156000Block01408_01472.append screenA156000Block01472_01536

def screenA156000Rows01280_01536 : List CellEndpoint := screenA156000Rows01280_01408++screenA156000Rows01408_01536
theorem screenA156000Block01280_01536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01280 screenA156000Boundary01536 screenA156000Rows01280_01536 :=
  screenA156000Block01280_01408.append screenA156000Block01408_01536

def screenA156000Rows01024_01536 : List CellEndpoint := screenA156000Rows01024_01280++screenA156000Rows01280_01536
theorem screenA156000Block01024_01536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary01536 screenA156000Rows01024_01536 :=
  screenA156000Block01024_01280.append screenA156000Block01280_01536

end V8.RealModel.ScreenGrid
