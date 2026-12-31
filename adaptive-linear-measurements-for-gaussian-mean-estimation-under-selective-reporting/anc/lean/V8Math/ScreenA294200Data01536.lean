import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows01536_01568 : List CellEndpoint := [
  ⟨4456827,4687246⟩,
  ⟨4456548,4686980⟩,
  ⟨4456269,4686713⟩,
  ⟨4455991,4686447⟩,
  ⟨4455712,4686181⟩,
  ⟨4455434,4685915⟩,
  ⟨4455156,4685649⟩,
  ⟨4454878,4685384⟩,
  ⟨4454600,4685119⟩,
  ⟨4454322,4684853⟩,
  ⟨4454045,4684588⟩,
  ⟨4453767,4684323⟩,
  ⟨4453490,4684059⟩,
  ⟨4453213,4683794⟩,
  ⟨4452936,4683530⟩,
  ⟨4452660,4683265⟩,
  ⟨4452383,4683001⟩,
  ⟨4452107,4682737⟩,
  ⟨4451831,4682473⟩,
  ⟨4451555,4682210⟩,
  ⟨4451279,4681946⟩,
  ⟨4451003,4681683⟩,
  ⟨4450727,4681420⟩,
  ⟨4450452,4681157⟩,
  ⟨4450177,4680894⟩,
  ⟨4449902,4680631⟩,
  ⟨4449627,4680368⟩,
  ⟨4449352,4680106⟩,
  ⟨4449078,4679844⟩,
  ⟨4448803,4679582⟩,
  ⟨4448529,4679320⟩,
  ⟨4448255,4679058⟩
]

theorem screenA294200Block01536_01568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01536 screenA294200Boundary01568 screenA294200Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1536 screenA294200Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01568_01600 : List CellEndpoint := [
  ⟨4447981,4678796⟩,
  ⟨4447707,4678535⟩,
  ⟨4447433,4678273⟩,
  ⟨4447160,4678012⟩,
  ⟨4446887,4677751⟩,
  ⟨4446613,4677490⟩,
  ⟨4446340,4677230⟩,
  ⟨4446068,4676969⟩,
  ⟨4445795,4676709⟩,
  ⟨4445522,4676448⟩,
  ⟨4445250,4676188⟩,
  ⟨4444978,4675928⟩,
  ⟨4444706,4675668⟩,
  ⟨4444434,4675409⟩,
  ⟨4444162,4675149⟩,
  ⟨4443890,4674890⟩,
  ⟨4443619,4674631⟩,
  ⟨4443348,4674372⟩,
  ⟨4443077,4674113⟩,
  ⟨4442806,4673854⟩,
  ⟨4442535,4673595⟩,
  ⟨4442264,4673337⟩,
  ⟨4441994,4673079⟩,
  ⟨4441723,4672820⟩,
  ⟨4441453,4672562⟩,
  ⟨4441183,4672304⟩,
  ⟨4440913,4672047⟩,
  ⟨4440644,4671789⟩,
  ⟨4440374,4671532⟩,
  ⟨4440105,4671274⟩,
  ⟨4439835,4671017⟩,
  ⟨4439566,4670760⟩
]

theorem screenA294200Block01568_01600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01568 screenA294200Boundary01600 screenA294200Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1568 screenA294200Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01600_01632 : List CellEndpoint := [
  ⟨4439297,4670504⟩,
  ⟨4439028,4670247⟩,
  ⟨4438760,4669990⟩,
  ⟨4438491,4669734⟩,
  ⟨4438223,4669478⟩,
  ⟨4437955,4669222⟩,
  ⟨4437687,4668966⟩,
  ⟨4437419,4668710⟩,
  ⟨4437151,4668454⟩,
  ⟨4436883,4668199⟩,
  ⟨4436616,4667943⟩,
  ⟨4436349,4667688⟩,
  ⟨4436082,4667433⟩,
  ⟨4435815,4667178⟩,
  ⟨4435548,4666923⟩,
  ⟨4435281,4666669⟩,
  ⟨4435015,4666414⟩,
  ⟨4434748,4666160⟩,
  ⟨4434482,4665906⟩,
  ⟨4434216,4665652⟩,
  ⟨4433950,4665398⟩,
  ⟨4433684,4665144⟩,
  ⟨4433419,4664890⟩,
  ⟨4433153,4664637⟩,
  ⟨4432888,4664383⟩,
  ⟨4432623,4664130⟩,
  ⟨4432358,4663877⟩,
  ⟨4432093,4663624⟩,
  ⟨4431828,4663371⟩,
  ⟨4431563,4663119⟩,
  ⟨4431299,4662866⟩,
  ⟨4431035,4662614⟩
]

theorem screenA294200Block01600_01632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01600 screenA294200Boundary01632 screenA294200Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1600 screenA294200Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01632_01664 : List CellEndpoint := [
  ⟨4430770,4662362⟩,
  ⟨4430506,4662110⟩,
  ⟨4430243,4661858⟩,
  ⟨4429979,4661606⟩,
  ⟨4429715,4661354⟩,
  ⟨4429452,4661103⟩,
  ⟨4429189,4660852⟩,
  ⟨4428925,4660600⟩,
  ⟨4428662,4660349⟩,
  ⟨4428400,4660098⟩,
  ⟨4428137,4659848⟩,
  ⟨4427874,4659597⟩,
  ⟨4427612,4659346⟩,
  ⟨4427350,4659096⟩,
  ⟨4427088,4658846⟩,
  ⟨4426826,4658596⟩,
  ⟨4426564,4658346⟩,
  ⟨4426302,4658096⟩,
  ⟨4426041,4657846⟩,
  ⟨4425779,4657597⟩,
  ⟨4425518,4657347⟩,
  ⟨4425257,4657098⟩,
  ⟨4424996,4656849⟩,
  ⟨4424735,4656600⟩,
  ⟨4424475,4656351⟩,
  ⟨4424214,4656102⟩,
  ⟨4423954,4655854⟩,
  ⟨4423693,4655605⟩,
  ⟨4423433,4655357⟩,
  ⟨4423173,4655109⟩,
  ⟨4422914,4654861⟩,
  ⟨4422654,4654613⟩
]

theorem screenA294200Block01632_01664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01632 screenA294200Boundary01664 screenA294200Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1632 screenA294200Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01664_01696 : List CellEndpoint := [
  ⟨4422394,4654365⟩,
  ⟨4422135,4654118⟩,
  ⟨4421876,4653870⟩,
  ⟨4421617,4653623⟩,
  ⟨4421358,4653376⟩,
  ⟨4421099,4653129⟩,
  ⟨4420840,4652882⟩,
  ⟨4420582,4652635⟩,
  ⟨4420323,4652388⟩,
  ⟨4420065,4652142⟩,
  ⟨4419807,4651895⟩,
  ⟨4419549,4651649⟩,
  ⟨4419291,4651403⟩,
  ⟨4419033,4651157⟩,
  ⟨4418776,4650911⟩,
  ⟨4418518,4650666⟩,
  ⟨4418261,4650420⟩,
  ⟨4418004,4650175⟩,
  ⟨4417747,4649929⟩,
  ⟨4417490,4649684⟩,
  ⟨4417234,4649439⟩,
  ⟨4416977,4649194⟩,
  ⟨4416720,4648949⟩,
  ⟨4416464,4648705⟩,
  ⟨4416208,4648460⟩,
  ⟨4415952,4648216⟩,
  ⟨4415696,4647972⟩,
  ⟨4415440,4647728⟩,
  ⟨4415185,4647484⟩,
  ⟨4414929,4647240⟩,
  ⟨4414674,4646996⟩,
  ⟨4414419,4646752⟩
]

theorem screenA294200Block01664_01696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01664 screenA294200Boundary01696 screenA294200Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1664 screenA294200Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01696_01728 : List CellEndpoint := [
  ⟨4414164,4646509⟩,
  ⟨4413909,4646266⟩,
  ⟨4413654,4646022⟩,
  ⟨4413399,4645779⟩,
  ⟨4413145,4645537⟩,
  ⟨4412890,4645294⟩,
  ⟨4412636,4645051⟩,
  ⟨4412382,4644809⟩,
  ⟨4412128,4644566⟩,
  ⟨4411874,4644324⟩,
  ⟨4411621,4644082⟩,
  ⟨4411367,4643840⟩,
  ⟨4411114,4643598⟩,
  ⟨4410860,4643356⟩,
  ⟨4410607,4643114⟩,
  ⟨4410354,4642873⟩,
  ⟨4410101,4642632⟩,
  ⟨4409848,4642390⟩,
  ⟨4409596,4642149⟩,
  ⟨4409343,4641908⟩,
  ⟨4409091,4641668⟩,
  ⟨4408839,4641427⟩,
  ⟨4408587,4641186⟩,
  ⟨4408335,4640946⟩,
  ⟨4408083,4640705⟩,
  ⟨4407831,4640465⟩,
  ⟨4407580,4640225⟩,
  ⟨4407328,4639985⟩,
  ⟨4407077,4639745⟩,
  ⟨4406826,4639506⟩,
  ⟨4406575,4639266⟩,
  ⟨4406324,4639027⟩
]

theorem screenA294200Block01696_01728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01696 screenA294200Boundary01728 screenA294200Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1696 screenA294200Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01728_01760 : List CellEndpoint := [
  ⟨4406073,4638787⟩,
  ⟨4405822,4638548⟩,
  ⟨4405572,4638309⟩,
  ⟨4405322,4638070⟩,
  ⟨4405071,4637832⟩,
  ⟨4404821,4637593⟩,
  ⟨4404571,4637354⟩,
  ⟨4404321,4637116⟩,
  ⟨4404072,4636878⟩,
  ⟨4403822,4636639⟩,
  ⟨4403573,4636401⟩,
  ⟨4403323,4636163⟩,
  ⟨4403074,4635926⟩,
  ⟨4402825,4635688⟩,
  ⟨4402576,4635450⟩,
  ⟨4402327,4635213⟩,
  ⟨4402079,4634976⟩,
  ⟨4401830,4634739⟩,
  ⟨4401582,4634502⟩,
  ⟨4401333,4634265⟩,
  ⟨4401085,4634028⟩,
  ⟨4400837,4633791⟩,
  ⟨4400589,4633555⟩,
  ⟨4400342,4633318⟩,
  ⟨4400094,4633082⟩,
  ⟨4399846,4632846⟩,
  ⟨4399599,4632610⟩,
  ⟨4399352,4632374⟩,
  ⟨4399105,4632138⟩,
  ⟨4398858,4631902⟩,
  ⟨4398611,4631667⟩,
  ⟨4398364,4631431⟩
]

theorem screenA294200Block01728_01760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01728 screenA294200Boundary01760 screenA294200Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1728 screenA294200Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01760_01792 : List CellEndpoint := [
  ⟨4398118,4631196⟩,
  ⟨4397871,4630961⟩,
  ⟨4397625,4630726⟩,
  ⟨4397378,4630491⟩,
  ⟨4397132,4630256⟩,
  ⟨4396886,4630021⟩,
  ⟨4396641,4629787⟩,
  ⟨4396395,4629552⟩,
  ⟨4396149,4629318⟩,
  ⟨4395904,4629084⟩,
  ⟨4395658,4628850⟩,
  ⟨4395413,4628616⟩,
  ⟨4395168,4628382⟩,
  ⟨4394923,4628148⟩,
  ⟨4394678,4627915⟩,
  ⟨4394434,4627681⟩,
  ⟨4394189,4627448⟩,
  ⟨4393944,4627214⟩,
  ⟨4393700,4626981⟩,
  ⟨4393456,4626748⟩,
  ⟨4393212,4626515⟩,
  ⟨4392968,4626283⟩,
  ⟨4392724,4626050⟩,
  ⟨4392480,4625818⟩,
  ⟨4392237,4625585⟩,
  ⟨4391993,4625353⟩,
  ⟨4391750,4625121⟩,
  ⟨4391507,4624889⟩,
  ⟨4391264,4624657⟩,
  ⟨4391021,4624425⟩,
  ⟨4390778,4624193⟩,
  ⟨4390535,4623962⟩
]

theorem screenA294200Block01760_01792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01760 screenA294200Boundary01792 screenA294200Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1760 screenA294200Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01792_01824 : List CellEndpoint := [
  ⟨4390292,4623730⟩,
  ⟨4390050,4623499⟩,
  ⟨4389808,4623268⟩,
  ⟨4389565,4623037⟩,
  ⟨4389323,4622806⟩,
  ⟨4389081,4622575⟩,
  ⟨4388839,4622344⟩,
  ⟨4388598,4622113⟩,
  ⟨4388356,4621883⟩,
  ⟨4388114,4621653⟩,
  ⟨4387873,4621422⟩,
  ⟨4387632,4621192⟩,
  ⟨4387391,4620962⟩,
  ⟨4387150,4620732⟩,
  ⟨4386909,4620502⟩,
  ⟨4386668,4620273⟩,
  ⟨4386427,4620043⟩,
  ⟨4386187,4619814⟩,
  ⟨4385946,4619584⟩,
  ⟨4385706,4619355⟩,
  ⟨4385466,4619126⟩,
  ⟨4385226,4618897⟩,
  ⟨4384986,4618668⟩,
  ⟨4384746,4618439⟩,
  ⟨4384506,4618211⟩,
  ⟨4384267,4617982⟩,
  ⟨4384027,4617754⟩,
  ⟨4383788,4617525⟩,
  ⟨4383549,4617297⟩,
  ⟨4383310,4617069⟩,
  ⟨4383071,4616841⟩,
  ⟨4382832,4616613⟩
]

theorem screenA294200Block01792_01824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01792 screenA294200Boundary01824 screenA294200Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1792 screenA294200Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01824_01856 : List CellEndpoint := [
  ⟨4382593,4616386⟩,
  ⟨4382355,4616158⟩,
  ⟨4382116,4615931⟩,
  ⟨4381878,4615703⟩,
  ⟨4381640,4615476⟩,
  ⟨4381401,4615249⟩,
  ⟨4381163,4615022⟩,
  ⟨4380925,4614795⟩,
  ⟨4380688,4614568⟩,
  ⟨4380450,4614341⟩,
  ⟨4380212,4614115⟩,
  ⟨4379975,4613888⟩,
  ⟨4379738,4613662⟩,
  ⟨4379501,4613436⟩,
  ⟨4379263,4613210⟩,
  ⟨4379026,4612984⟩,
  ⟨4378790,4612758⟩,
  ⟨4378553,4612532⟩,
  ⟨4378316,4612306⟩,
  ⟨4378080,4612081⟩,
  ⟨4377843,4611855⟩,
  ⟨4377607,4611630⟩,
  ⟨4377371,4611405⟩,
  ⟨4377135,4611180⟩,
  ⟨4376899,4610955⟩,
  ⟨4376663,4610730⟩,
  ⟨4376428,4610505⟩,
  ⟨4376192,4610280⟩,
  ⟨4375957,4610056⟩,
  ⟨4375721,4609831⟩,
  ⟨4375486,4609607⟩,
  ⟨4375251,4609383⟩
]

theorem screenA294200Block01824_01856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01824 screenA294200Boundary01856 screenA294200Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1824 screenA294200Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01856_01888 : List CellEndpoint := [
  ⟨4375016,4609158⟩,
  ⟨4374781,4608934⟩,
  ⟨4374546,4608711⟩,
  ⟨4374312,4608487⟩,
  ⟨4374077,4608263⟩,
  ⟨4373843,4608040⟩,
  ⟨4373608,4607816⟩,
  ⟨4373374,4607593⟩,
  ⟨4373140,4607369⟩,
  ⟨4372906,4607146⟩,
  ⟨4372672,4606923⟩,
  ⟨4372439,4606700⟩,
  ⟨4372205,4606478⟩,
  ⟨4371971,4606255⟩,
  ⟨4371738,4606032⟩,
  ⟨4371505,4605810⟩,
  ⟨4371272,4605588⟩,
  ⟨4371039,4605365⟩,
  ⟨4370806,4605143⟩,
  ⟨4370573,4604921⟩,
  ⟨4370340,4604699⟩,
  ⟨4370107,4604477⟩,
  ⟨4369875,4604256⟩,
  ⟨4369643,4604034⟩,
  ⟨4369410,4603813⟩,
  ⟨4369178,4603591⟩,
  ⟨4368946,4603370⟩,
  ⟨4368714,4603149⟩,
  ⟨4368482,4602928⟩,
  ⟨4368251,4602707⟩,
  ⟨4368019,4602486⟩,
  ⟨4367788,4602265⟩
]

theorem screenA294200Block01856_01888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01856 screenA294200Boundary01888 screenA294200Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1856 screenA294200Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01888_01920 : List CellEndpoint := [
  ⟨4367556,4602045⟩,
  ⟨4367325,4601824⟩,
  ⟨4367094,4601604⟩,
  ⟨4366863,4601383⟩,
  ⟨4366632,4601163⟩,
  ⟨4366401,4600943⟩,
  ⟨4366170,4600723⟩,
  ⟨4365940,4600503⟩,
  ⟨4365709,4600283⟩,
  ⟨4365479,4600064⟩,
  ⟨4365249,4599844⟩,
  ⟨4365018,4599625⟩,
  ⟨4364788,4599405⟩,
  ⟨4364558,4599186⟩,
  ⟨4364329,4598967⟩,
  ⟨4364099,4598748⟩,
  ⟨4363869,4598529⟩,
  ⟨4363640,4598310⟩,
  ⟨4363410,4598091⟩,
  ⟨4363181,4597873⟩,
  ⟨4362952,4597654⟩,
  ⟨4362723,4597436⟩,
  ⟨4362494,4597218⟩,
  ⟨4362265,4596999⟩,
  ⟨4362036,4596781⟩,
  ⟨4361808,4596563⟩,
  ⟨4361579,4596345⟩,
  ⟨4361351,4596128⟩,
  ⟨4361123,4595910⟩,
  ⟨4360894,4595692⟩,
  ⟨4360666,4595475⟩,
  ⟨4360438,4595257⟩
]

theorem screenA294200Block01888_01920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01888 screenA294200Boundary01920 screenA294200Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1888 screenA294200Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01920_01952 : List CellEndpoint := [
  ⟨4360210,4595040⟩,
  ⟨4359983,4594823⟩,
  ⟨4359755,4594606⟩,
  ⟨4359528,4594389⟩,
  ⟨4359300,4594172⟩,
  ⟨4359073,4593955⟩,
  ⟨4358846,4593739⟩,
  ⟨4358618,4593522⟩,
  ⟨4358391,4593306⟩,
  ⟨4358165,4593090⟩,
  ⟨4357938,4592873⟩,
  ⟨4357711,4592657⟩,
  ⟨4357484,4592441⟩,
  ⟨4357258,4592225⟩,
  ⟨4357032,4592009⟩,
  ⟨4356805,4591794⟩,
  ⟨4356579,4591578⟩,
  ⟨4356353,4591363⟩,
  ⟨4356127,4591147⟩,
  ⟨4355901,4590932⟩,
  ⟨4355676,4590717⟩,
  ⟨4355450,4590502⟩,
  ⟨4355224,4590287⟩,
  ⟨4354999,4590072⟩,
  ⟨4354774,4589857⟩,
  ⟨4354549,4589642⟩,
  ⟨4354323,4589428⟩,
  ⟨4354098,4589213⟩,
  ⟨4353874,4588999⟩,
  ⟨4353649,4588784⟩,
  ⟨4353424,4588570⟩,
  ⟨4353200,4588356⟩
]

theorem screenA294200Block01920_01952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01920 screenA294200Boundary01952 screenA294200Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1920 screenA294200Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01952_01984 : List CellEndpoint := [
  ⟨4352975,4588142⟩,
  ⟨4352751,4587928⟩,
  ⟨4352526,4587714⟩,
  ⟨4352302,4587501⟩,
  ⟨4352078,4587287⟩,
  ⟨4351854,4587074⟩,
  ⟨4351630,4586860⟩,
  ⟨4351407,4586647⟩,
  ⟨4351183,4586434⟩,
  ⟨4350959,4586221⟩,
  ⟨4350736,4586008⟩,
  ⟨4350513,4585795⟩,
  ⟨4350289,4585582⟩,
  ⟨4350066,4585369⟩,
  ⟨4349843,4585157⟩,
  ⟨4349620,4584944⟩,
  ⟨4349398,4584732⟩,
  ⟨4349175,4584520⟩,
  ⟨4348952,4584307⟩,
  ⟨4348730,4584095⟩,
  ⟨4348507,4583883⟩,
  ⟨4348285,4583671⟩,
  ⟨4348063,4583460⟩,
  ⟨4347841,4583248⟩,
  ⟨4347619,4583036⟩,
  ⟨4347397,4582825⟩,
  ⟨4347175,4582613⟩,
  ⟨4346953,4582402⟩,
  ⟨4346732,4582191⟩,
  ⟨4346510,4581980⟩,
  ⟨4346289,4581769⟩,
  ⟨4346068,4581558⟩
]

theorem screenA294200Block01952_01984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01952 screenA294200Boundary01984 screenA294200Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1952 screenA294200Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01984_02016 : List CellEndpoint := [
  ⟨4345846,4581347⟩,
  ⟨4345625,4581136⟩,
  ⟨4345404,4580925⟩,
  ⟨4345184,4580715⟩,
  ⟨4344963,4580504⟩,
  ⟨4344742,4580294⟩,
  ⟨4344521,4580084⟩,
  ⟨4344301,4579874⟩,
  ⟨4344081,4579664⟩,
  ⟨4343860,4579454⟩,
  ⟨4343640,4579244⟩,
  ⟨4343420,4579034⟩,
  ⟨4343200,4578824⟩,
  ⟨4342980,4578615⟩,
  ⟨4342760,4578405⟩,
  ⟨4342541,4578196⟩,
  ⟨4342321,4577987⟩,
  ⟨4342102,4577778⟩,
  ⟨4341882,4577568⟩,
  ⟨4341663,4577359⟩,
  ⟨4341444,4577151⟩,
  ⟨4341225,4576942⟩,
  ⟨4341006,4576733⟩,
  ⟨4340787,4576524⟩,
  ⟨4340568,4576316⟩,
  ⟨4340349,4576108⟩,
  ⟨4340131,4575899⟩,
  ⟨4339912,4575691⟩,
  ⟨4339694,4575483⟩,
  ⟨4339476,4575275⟩,
  ⟨4339258,4575067⟩,
  ⟨4339039,4574859⟩
]

theorem screenA294200Block01984_02016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01984 screenA294200Boundary02016 screenA294200Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1984 screenA294200Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02016_02048 : List CellEndpoint := [
  ⟨4338821,4574651⟩,
  ⟨4338604,4574444⟩,
  ⟨4338386,4574236⟩,
  ⟨4338168,4574028⟩,
  ⟨4337950,4573821⟩,
  ⟨4337733,4573614⟩,
  ⟨4337515,4573407⟩,
  ⟨4337298,4573200⟩,
  ⟨4337081,4572992⟩,
  ⟨4336864,4572786⟩,
  ⟨4336647,4572579⟩,
  ⟨4336430,4572372⟩,
  ⟨4336213,4572165⟩,
  ⟨4335996,4571959⟩,
  ⟨4335780,4571752⟩,
  ⟨4335563,4571546⟩,
  ⟨4335347,4571340⟩,
  ⟨4335130,4571134⟩,
  ⟨4334914,4570928⟩,
  ⟨4334698,4570722⟩,
  ⟨4334482,4570516⟩,
  ⟨4334266,4570310⟩,
  ⟨4334050,4570104⟩,
  ⟨4333834,4569899⟩,
  ⟨4333619,4569693⟩,
  ⟨4333403,4569488⟩,
  ⟨4333188,4569282⟩,
  ⟨4332972,4569077⟩,
  ⟨4332757,4568872⟩,
  ⟨4332542,4568667⟩,
  ⟨4332327,4568462⟩,
  ⟨4332112,4568257⟩
]

theorem screenA294200Block02016_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02016 screenA294200Boundary02048 screenA294200Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2016 screenA294200Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01536_01600 : List CellEndpoint := screenA294200Rows01536_01568++screenA294200Rows01568_01600
theorem screenA294200Block01536_01600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01536 screenA294200Boundary01600 screenA294200Rows01536_01600 :=
  screenA294200Block01536_01568.append screenA294200Block01568_01600

def screenA294200Rows01600_01664 : List CellEndpoint := screenA294200Rows01600_01632++screenA294200Rows01632_01664
theorem screenA294200Block01600_01664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01600 screenA294200Boundary01664 screenA294200Rows01600_01664 :=
  screenA294200Block01600_01632.append screenA294200Block01632_01664

def screenA294200Rows01536_01664 : List CellEndpoint := screenA294200Rows01536_01600++screenA294200Rows01600_01664
theorem screenA294200Block01536_01664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01536 screenA294200Boundary01664 screenA294200Rows01536_01664 :=
  screenA294200Block01536_01600.append screenA294200Block01600_01664

def screenA294200Rows01664_01728 : List CellEndpoint := screenA294200Rows01664_01696++screenA294200Rows01696_01728
theorem screenA294200Block01664_01728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01664 screenA294200Boundary01728 screenA294200Rows01664_01728 :=
  screenA294200Block01664_01696.append screenA294200Block01696_01728

def screenA294200Rows01728_01792 : List CellEndpoint := screenA294200Rows01728_01760++screenA294200Rows01760_01792
theorem screenA294200Block01728_01792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01728 screenA294200Boundary01792 screenA294200Rows01728_01792 :=
  screenA294200Block01728_01760.append screenA294200Block01760_01792

def screenA294200Rows01664_01792 : List CellEndpoint := screenA294200Rows01664_01728++screenA294200Rows01728_01792
theorem screenA294200Block01664_01792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01664 screenA294200Boundary01792 screenA294200Rows01664_01792 :=
  screenA294200Block01664_01728.append screenA294200Block01728_01792

def screenA294200Rows01536_01792 : List CellEndpoint := screenA294200Rows01536_01664++screenA294200Rows01664_01792
theorem screenA294200Block01536_01792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01536 screenA294200Boundary01792 screenA294200Rows01536_01792 :=
  screenA294200Block01536_01664.append screenA294200Block01664_01792

def screenA294200Rows01792_01856 : List CellEndpoint := screenA294200Rows01792_01824++screenA294200Rows01824_01856
theorem screenA294200Block01792_01856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01792 screenA294200Boundary01856 screenA294200Rows01792_01856 :=
  screenA294200Block01792_01824.append screenA294200Block01824_01856

def screenA294200Rows01856_01920 : List CellEndpoint := screenA294200Rows01856_01888++screenA294200Rows01888_01920
theorem screenA294200Block01856_01920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01856 screenA294200Boundary01920 screenA294200Rows01856_01920 :=
  screenA294200Block01856_01888.append screenA294200Block01888_01920

def screenA294200Rows01792_01920 : List CellEndpoint := screenA294200Rows01792_01856++screenA294200Rows01856_01920
theorem screenA294200Block01792_01920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01792 screenA294200Boundary01920 screenA294200Rows01792_01920 :=
  screenA294200Block01792_01856.append screenA294200Block01856_01920

def screenA294200Rows01920_01984 : List CellEndpoint := screenA294200Rows01920_01952++screenA294200Rows01952_01984
theorem screenA294200Block01920_01984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01920 screenA294200Boundary01984 screenA294200Rows01920_01984 :=
  screenA294200Block01920_01952.append screenA294200Block01952_01984

def screenA294200Rows01984_02048 : List CellEndpoint := screenA294200Rows01984_02016++screenA294200Rows02016_02048
theorem screenA294200Block01984_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01984 screenA294200Boundary02048 screenA294200Rows01984_02048 :=
  screenA294200Block01984_02016.append screenA294200Block02016_02048

def screenA294200Rows01920_02048 : List CellEndpoint := screenA294200Rows01920_01984++screenA294200Rows01984_02048
theorem screenA294200Block01920_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01920 screenA294200Boundary02048 screenA294200Rows01920_02048 :=
  screenA294200Block01920_01984.append screenA294200Block01984_02048

def screenA294200Rows01792_02048 : List CellEndpoint := screenA294200Rows01792_01920++screenA294200Rows01920_02048
theorem screenA294200Block01792_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01792 screenA294200Boundary02048 screenA294200Rows01792_02048 :=
  screenA294200Block01792_01920.append screenA294200Block01920_02048

def screenA294200Rows01536_02048 : List CellEndpoint := screenA294200Rows01536_01792++screenA294200Rows01792_02048
theorem screenA294200Block01536_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01536 screenA294200Boundary02048 screenA294200Rows01536_02048 :=
  screenA294200Block01536_01792.append screenA294200Block01792_02048

end V8.RealModel.ScreenGrid
