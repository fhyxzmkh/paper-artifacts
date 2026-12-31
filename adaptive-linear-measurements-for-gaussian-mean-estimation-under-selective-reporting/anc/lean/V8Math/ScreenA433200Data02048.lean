import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows02048_02080 : List CellEndpoint := [
  ⟨4423431,4655308⟩,
  ⟨4423220,4655107⟩,
  ⟨4423010,4654906⟩,
  ⟨4422799,4654705⟩,
  ⟨4422589,4654504⟩,
  ⟨4422378,4654303⟩,
  ⟨4422168,4654103⟩,
  ⟨4421958,4653902⟩,
  ⟨4421748,4653701⟩,
  ⟨4421538,4653501⟩,
  ⟨4421328,4653301⟩,
  ⟨4421118,4653100⟩,
  ⟨4420908,4652900⟩,
  ⟨4420699,4652700⟩,
  ⟨4420489,4652500⟩,
  ⟨4420280,4652300⟩,
  ⟨4420071,4652100⟩,
  ⟨4419861,4651901⟩,
  ⟨4419652,4651701⟩,
  ⟨4419443,4651502⟩,
  ⟨4419234,4651302⟩,
  ⟨4419025,4651103⟩,
  ⟨4418816,4650903⟩,
  ⟨4418608,4650704⟩,
  ⟨4418399,4650505⟩,
  ⟨4418191,4650306⟩,
  ⟨4417982,4650107⟩,
  ⟨4417774,4649908⟩,
  ⟨4417566,4649710⟩,
  ⟨4417357,4649511⟩,
  ⟨4417149,4649312⟩,
  ⟨4416941,4649114⟩
]

theorem screenA433200Block02048_02080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary02080 screenA433200Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2048 screenA433200Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02080_02112 : List CellEndpoint := [
  ⟨4416734,4648916⟩,
  ⟨4416526,4648717⟩,
  ⟨4416318,4648519⟩,
  ⟨4416110,4648321⟩,
  ⟨4415903,4648123⟩,
  ⟨4415696,4647925⟩,
  ⟨4415488,4647727⟩,
  ⟨4415281,4647529⟩,
  ⟨4415074,4647331⟩,
  ⟨4414867,4647134⟩,
  ⟨4414660,4646936⟩,
  ⟨4414453,4646739⟩,
  ⟨4414246,4646542⟩,
  ⟨4414039,4646344⟩,
  ⟨4413833,4646147⟩,
  ⟨4413626,4645950⟩,
  ⟨4413420,4645753⟩,
  ⟨4413214,4645556⟩,
  ⟨4413007,4645359⟩,
  ⟨4412801,4645163⟩,
  ⟨4412595,4644966⟩,
  ⟨4412389,4644769⟩,
  ⟨4412183,4644573⟩,
  ⟨4411977,4644376⟩,
  ⟨4411772,4644180⟩,
  ⟨4411566,4643984⟩,
  ⟨4411360,4643788⟩,
  ⟨4411155,4643592⟩,
  ⟨4410950,4643396⟩,
  ⟨4410744,4643200⟩,
  ⟨4410539,4643004⟩,
  ⟨4410334,4642808⟩
]

theorem screenA433200Block02080_02112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02080 screenA433200Boundary02112 screenA433200Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2080 screenA433200Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02112_02144 : List CellEndpoint := [
  ⟨4410129,4642613⟩,
  ⟨4409924,4642417⟩,
  ⟨4409719,4642222⟩,
  ⟨4409515,4642026⟩,
  ⟨4409310,4641831⟩,
  ⟨4409105,4641636⟩,
  ⟨4408901,4641441⟩,
  ⟨4408696,4641246⟩,
  ⟨4408492,4641051⟩,
  ⟨4408288,4640856⟩,
  ⟨4408084,4640661⟩,
  ⟨4407880,4640466⟩,
  ⟨4407676,4640272⟩,
  ⟨4407472,4640077⟩,
  ⟨4407268,4639883⟩,
  ⟨4407065,4639688⟩,
  ⟨4406861,4639494⟩,
  ⟨4406657,4639300⟩,
  ⟨4406454,4639106⟩,
  ⟨4406251,4638912⟩,
  ⟨4406047,4638718⟩,
  ⟨4405844,4638524⟩,
  ⟨4405641,4638330⟩,
  ⟨4405438,4638136⟩,
  ⟨4405235,4637943⟩,
  ⟨4405032,4637749⟩,
  ⟨4404830,4637556⟩,
  ⟨4404627,4637362⟩,
  ⟨4404424,4637169⟩,
  ⟨4404222,4636976⟩,
  ⟨4404020,4636783⟩,
  ⟨4403817,4636590⟩
]

theorem screenA433200Block02112_02144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02112 screenA433200Boundary02144 screenA433200Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2112 screenA433200Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02144_02176 : List CellEndpoint := [
  ⟨4403615,4636397⟩,
  ⟨4403413,4636204⟩,
  ⟨4403211,4636011⟩,
  ⟨4403009,4635818⟩,
  ⟨4402807,4635626⟩,
  ⟨4402605,4635433⟩,
  ⟨4402403,4635241⟩,
  ⟨4402202,4635048⟩,
  ⟨4402000,4634856⟩,
  ⟨4401799,4634664⟩,
  ⟨4401597,4634472⟩,
  ⟨4401396,4634280⟩,
  ⟨4401195,4634088⟩,
  ⟨4400994,4633896⟩,
  ⟨4400793,4633704⟩,
  ⟨4400592,4633512⟩,
  ⟨4400391,4633321⟩,
  ⟨4400190,4633129⟩,
  ⟨4399990,4632938⟩,
  ⟨4399789,4632746⟩,
  ⟨4399588,4632555⟩,
  ⟨4399388,4632364⟩,
  ⟨4399188,4632172⟩,
  ⟨4398987,4631981⟩,
  ⟨4398787,4631790⟩,
  ⟨4398587,4631600⟩,
  ⟨4398387,4631409⟩,
  ⟨4398187,4631218⟩,
  ⟨4397987,4631027⟩,
  ⟨4397788,4630837⟩,
  ⟨4397588,4630646⟩,
  ⟨4397388,4630456⟩
]

theorem screenA433200Block02144_02176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02144 screenA433200Boundary02176 screenA433200Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2144 screenA433200Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02176_02208 : List CellEndpoint := [
  ⟨4397189,4630265⟩,
  ⟨4396989,4630075⟩,
  ⟨4396790,4629885⟩,
  ⟨4396591,4629695⟩,
  ⟨4396391,4629505⟩,
  ⟨4396192,4629315⟩,
  ⟨4395993,4629125⟩,
  ⟨4395794,4628935⟩,
  ⟨4395596,4628745⟩,
  ⟨4395397,4628556⟩,
  ⟨4395198,4628366⟩,
  ⟨4395000,4628177⟩,
  ⟨4394801,4627987⟩,
  ⟨4394603,4627798⟩,
  ⟨4394404,4627609⟩,
  ⟨4394206,4627420⟩,
  ⟨4394008,4627231⟩,
  ⟨4393810,4627042⟩,
  ⟨4393612,4626853⟩,
  ⟨4393414,4626664⟩,
  ⟨4393216,4626475⟩,
  ⟨4393018,4626287⟩,
  ⟨4392820,4626098⟩,
  ⟨4392623,4625909⟩,
  ⟨4392425,4625721⟩,
  ⟨4392228,4625533⟩,
  ⟨4392030,4625344⟩,
  ⟨4391833,4625156⟩,
  ⟨4391636,4624968⟩,
  ⟨4391439,4624780⟩,
  ⟨4391242,4624592⟩,
  ⟨4391045,4624404⟩
]

theorem screenA433200Block02176_02208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02176 screenA433200Boundary02208 screenA433200Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2176 screenA433200Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02208_02240 : List CellEndpoint := [
  ⟨4390848,4624216⟩,
  ⟨4390651,4624029⟩,
  ⟨4390454,4623841⟩,
  ⟨4390258,4623653⟩,
  ⟨4390061,4623466⟩,
  ⟨4389865,4623278⟩,
  ⟨4389668,4623091⟩,
  ⟨4389472,4622904⟩,
  ⟨4389276,4622717⟩,
  ⟨4389079,4622529⟩,
  ⟨4388883,4622342⟩,
  ⟨4388687,4622155⟩,
  ⟨4388491,4621969⟩,
  ⟨4388296,4621782⟩,
  ⟨4388100,4621595⟩,
  ⟨4387904,4621408⟩,
  ⟨4387709,4621222⟩,
  ⟨4387513,4621035⟩,
  ⟨4387318,4620849⟩,
  ⟨4387122,4620663⟩,
  ⟨4386927,4620476⟩,
  ⟨4386732,4620290⟩,
  ⟨4386537,4620104⟩,
  ⟨4386342,4619918⟩,
  ⟨4386147,4619732⟩,
  ⟨4385952,4619546⟩,
  ⟨4385757,4619360⟩,
  ⟨4385562,4619175⟩,
  ⟨4385368,4618989⟩,
  ⟨4385173,4618803⟩,
  ⟨4384979,4618618⟩,
  ⟨4384784,4618432⟩
]

theorem screenA433200Block02208_02240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02208 screenA433200Boundary02240 screenA433200Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2208 screenA433200Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02240_02272 : List CellEndpoint := [
  ⟨4384590,4618247⟩,
  ⟨4384396,4618062⟩,
  ⟨4384201,4617877⟩,
  ⟨4384007,4617691⟩,
  ⟨4383813,4617506⟩,
  ⟨4383619,4617321⟩,
  ⟨4383426,4617136⟩,
  ⟨4383232,4616952⟩,
  ⟨4383038,4616767⟩,
  ⟨4382844,4616582⟩,
  ⟨4382651,4616398⟩,
  ⟨4382457,4616213⟩,
  ⟨4382264,4616029⟩,
  ⟨4382071,4615844⟩,
  ⟨4381878,4615660⟩,
  ⟨4381684,4615476⟩,
  ⟨4381491,4615292⟩,
  ⟨4381298,4615108⟩,
  ⟨4381105,4614924⟩,
  ⟨4380913,4614740⟩,
  ⟨4380720,4614556⟩,
  ⟨4380527,4614372⟩,
  ⟨4380334,4614188⟩,
  ⟨4380142,4614005⟩,
  ⟨4379950,4613821⟩,
  ⟨4379757,4613638⟩,
  ⟨4379565,4613454⟩,
  ⟨4379373,4613271⟩,
  ⟨4379180,4613088⟩,
  ⟨4378988,4612905⟩,
  ⟨4378796,4612721⟩,
  ⟨4378604,4612538⟩
]

theorem screenA433200Block02240_02272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02240 screenA433200Boundary02272 screenA433200Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2240 screenA433200Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02272_02304 : List CellEndpoint := [
  ⟨4378413,4612355⟩,
  ⟨4378221,4612173⟩,
  ⟨4378029,4611990⟩,
  ⟨4377838,4611807⟩,
  ⟨4377646,4611624⟩,
  ⟨4377455,4611442⟩,
  ⟨4377263,4611259⟩,
  ⟨4377072,4611077⟩,
  ⟨4376881,4610894⟩,
  ⟨4376690,4610712⟩,
  ⟨4376498,4610530⟩,
  ⟨4376307,4610348⟩,
  ⟨4376117,4610166⟩,
  ⟨4375926,4609984⟩,
  ⟨4375735,4609802⟩,
  ⟨4375544,4609620⟩,
  ⟨4375354,4609438⟩,
  ⟨4375163,4609256⟩,
  ⟨4374973,4609075⟩,
  ⟨4374782,4608893⟩,
  ⟨4374592,4608712⟩,
  ⟨4374402,4608530⟩,
  ⟨4374211,4608349⟩,
  ⟨4374021,4608168⟩,
  ⟨4373831,4607986⟩,
  ⟨4373641,4607805⟩,
  ⟨4373452,4607624⟩,
  ⟨4373262,4607443⟩,
  ⟨4373072,4607262⟩,
  ⟨4372882,4607082⟩,
  ⟨4372693,4606901⟩,
  ⟨4372503,4606720⟩
]

theorem screenA433200Block02272_02304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02272 screenA433200Boundary02304 screenA433200Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2272 screenA433200Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02304_02336 : List CellEndpoint := [
  ⟨4372314,4606539⟩,
  ⟨4372125,4606359⟩,
  ⟨4371935,4606178⟩,
  ⟨4371746,4605998⟩,
  ⟨4371557,4605818⟩,
  ⟨4371368,4605637⟩,
  ⟨4371179,4605457⟩,
  ⟨4370990,4605277⟩,
  ⟨4370801,4605097⟩,
  ⟨4370613,4604917⟩,
  ⟨4370424,4604737⟩,
  ⟨4370235,4604557⟩,
  ⟨4370047,4604378⟩,
  ⟨4369858,4604198⟩,
  ⟨4369670,4604018⟩,
  ⟨4369482,4603839⟩,
  ⟨4369293,4603659⟩,
  ⟨4369105,4603480⟩,
  ⟨4368917,4603300⟩,
  ⟨4368729,4603121⟩,
  ⟨4368541,4602942⟩,
  ⟨4368353,4602763⟩,
  ⟨4368166,4602584⟩,
  ⟨4367978,4602405⟩,
  ⟨4367790,4602226⟩,
  ⟨4367603,4602047⟩,
  ⟨4367415,4601868⟩,
  ⟨4367228,4601690⟩,
  ⟨4367040,4601511⟩,
  ⟨4366853,4601332⟩,
  ⟨4366666,4601154⟩,
  ⟨4366479,4600975⟩
]

theorem screenA433200Block02304_02336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02304 screenA433200Boundary02336 screenA433200Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2304 screenA433200Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02336_02368 : List CellEndpoint := [
  ⟨4366292,4600797⟩,
  ⟨4366105,4600619⟩,
  ⟨4365918,4600441⟩,
  ⟨4365731,4600262⟩,
  ⟨4365544,4600084⟩,
  ⟨4365358,4599906⟩,
  ⟨4365171,4599728⟩,
  ⟨4364984,4599551⟩,
  ⟨4364798,4599373⟩,
  ⟨4364611,4599195⟩,
  ⟨4364425,4599017⟩,
  ⟨4364239,4598840⟩,
  ⟨4364053,4598662⟩,
  ⟨4363867,4598485⟩,
  ⟨4363681,4598307⟩,
  ⟨4363495,4598130⟩,
  ⟨4363309,4597953⟩,
  ⟨4363123,4597776⟩,
  ⟨4362937,4597599⟩,
  ⟨4362751,4597422⟩,
  ⟨4362566,4597245⟩,
  ⟨4362380,4597068⟩,
  ⟨4362195,4596891⟩,
  ⟨4362009,4596714⟩,
  ⟨4361824,4596537⟩,
  ⟨4361639,4596361⟩,
  ⟨4361454,4596184⟩,
  ⟨4361268,4596008⟩,
  ⟨4361083,4595831⟩,
  ⟨4360898,4595655⟩,
  ⟨4360714,4595479⟩,
  ⟨4360529,4595302⟩
]

theorem screenA433200Block02336_02368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02336 screenA433200Boundary02368 screenA433200Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2336 screenA433200Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02368_02400 : List CellEndpoint := [
  ⟨4360344,4595126⟩,
  ⟨4360159,4594950⟩,
  ⟨4359975,4594774⟩,
  ⟨4359790,4594598⟩,
  ⟨4359606,4594422⟩,
  ⟨4359421,4594247⟩,
  ⟨4359237,4594071⟩,
  ⟨4359053,4593895⟩,
  ⟨4358868,4593720⟩,
  ⟨4358684,4593544⟩,
  ⟨4358500,4593369⟩,
  ⟨4358316,4593193⟩,
  ⟨4358132,4593018⟩,
  ⟨4357948,4592843⟩,
  ⟨4357765,4592667⟩,
  ⟨4357581,4592492⟩,
  ⟨4357397,4592317⟩,
  ⟨4357214,4592142⟩,
  ⟨4357030,4591967⟩,
  ⟨4356847,4591792⟩,
  ⟨4356663,4591618⟩,
  ⟨4356480,4591443⟩,
  ⟨4356297,4591268⟩,
  ⟨4356114,4591094⟩,
  ⟨4355931,4590919⟩,
  ⟨4355748,4590745⟩,
  ⟨4355565,4590570⟩,
  ⟨4355382,4590396⟩,
  ⟨4355199,4590222⟩,
  ⟨4355016,4590048⟩,
  ⟨4354834,4589873⟩,
  ⟨4354651,4589699⟩
]

theorem screenA433200Block02368_02400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02368 screenA433200Boundary02400 screenA433200Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2368 screenA433200Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02400_02432 : List CellEndpoint := [
  ⟨4354469,4589525⟩,
  ⟨4354286,4589351⟩,
  ⟨4354104,4589178⟩,
  ⟨4353921,4589004⟩,
  ⟨4353739,4588830⟩,
  ⟨4353557,4588656⟩,
  ⟨4353375,4588483⟩,
  ⟨4353193,4588309⟩,
  ⟨4353011,4588136⟩,
  ⟨4352829,4587962⟩,
  ⟨4352647,4587789⟩,
  ⟨4352465,4587616⟩,
  ⟨4352284,4587443⟩,
  ⟨4352102,4587269⟩,
  ⟨4351921,4587096⟩,
  ⟨4351739,4586923⟩,
  ⟨4351558,4586750⟩,
  ⟨4351376,4586578⟩,
  ⟨4351195,4586405⟩,
  ⟨4351014,4586232⟩,
  ⟨4350833,4586059⟩,
  ⟨4350652,4585887⟩,
  ⟨4350470,4585714⟩,
  ⟨4350290,4585542⟩,
  ⟨4350109,4585369⟩,
  ⟨4349928,4585197⟩,
  ⟨4349747,4585025⟩,
  ⟨4349566,4584853⟩,
  ⟨4349386,4584680⟩,
  ⟨4349205,4584508⟩,
  ⟨4349025,4584336⟩,
  ⟨4348844,4584164⟩
]

theorem screenA433200Block02400_02432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02400 screenA433200Boundary02432 screenA433200Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2400 screenA433200Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02432_02464 : List CellEndpoint := [
  ⟨4348664,4583992⟩,
  ⟨4348484,4583821⟩,
  ⟨4348304,4583649⟩,
  ⟨4348123,4583477⟩,
  ⟨4347943,4583305⟩,
  ⟨4347763,4583134⟩,
  ⟨4347583,4582962⟩,
  ⟨4347404,4582791⟩,
  ⟨4347224,4582620⟩,
  ⟨4347044,4582448⟩,
  ⟨4346864,4582277⟩,
  ⟨4346685,4582106⟩,
  ⟨4346505,4581935⟩,
  ⟨4346326,4581764⟩,
  ⟨4346146,4581593⟩,
  ⟨4345967,4581422⟩,
  ⟨4345788,4581251⟩,
  ⟨4345608,4581080⟩,
  ⟨4345429,4580909⟩,
  ⟨4345250,4580739⟩,
  ⟨4345071,4580568⟩,
  ⟨4344892,4580398⟩,
  ⟨4344713,4580227⟩,
  ⟨4344535,4580057⟩,
  ⟨4344356,4579886⟩,
  ⟨4344177,4579716⟩,
  ⟨4343999,4579546⟩,
  ⟨4343820,4579376⟩,
  ⟨4343642,4579206⟩,
  ⟨4343463,4579035⟩,
  ⟨4343285,4578865⟩,
  ⟨4343107,4578696⟩
]

theorem screenA433200Block02432_02464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02432 screenA433200Boundary02464 screenA433200Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2432 screenA433200Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02464_02496 : List CellEndpoint := [
  ⟨4342928,4578526⟩,
  ⟨4342750,4578356⟩,
  ⟨4342572,4578186⟩,
  ⟨4342394,4578017⟩,
  ⟨4342216,4577847⟩,
  ⟨4342038,4577677⟩,
  ⟨4341860,4577508⟩,
  ⟨4341683,4577339⟩,
  ⟨4341505,4577169⟩,
  ⟨4341327,4577000⟩,
  ⟨4341150,4576831⟩,
  ⟨4340972,4576662⟩,
  ⟨4340795,4576492⟩,
  ⟨4340617,4576323⟩,
  ⟨4340440,4576154⟩,
  ⟨4340263,4575986⟩,
  ⟨4340086,4575817⟩,
  ⟨4339909,4575648⟩,
  ⟨4339732,4575479⟩,
  ⟨4339555,4575311⟩,
  ⟨4339378,4575142⟩,
  ⟨4339201,4574973⟩,
  ⟨4339024,4574805⟩,
  ⟨4338847,4574637⟩,
  ⟨4338671,4574468⟩,
  ⟨4338494,4574300⟩,
  ⟨4338318,4574132⟩,
  ⟨4338141,4573964⟩,
  ⟨4337965,4573795⟩,
  ⟨4337788,4573627⟩,
  ⟨4337612,4573459⟩,
  ⟨4337436,4573292⟩
]

theorem screenA433200Block02464_02496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02464 screenA433200Boundary02496 screenA433200Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2464 screenA433200Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02496_02528 : List CellEndpoint := [
  ⟨4337260,4573124⟩,
  ⟨4337084,4572956⟩,
  ⟨4336908,4572788⟩,
  ⟨4336732,4572621⟩,
  ⟨4336556,4572453⟩,
  ⟨4336380,4572285⟩,
  ⟨4336204,4572118⟩,
  ⟨4336029,4571950⟩,
  ⟨4335853,4571783⟩,
  ⟨4335677,4571616⟩,
  ⟨4335502,4571449⟩,
  ⟨4335326,4571281⟩,
  ⟨4335151,4571114⟩,
  ⟨4334976,4570947⟩,
  ⟨4334800,4570780⟩,
  ⟨4334625,4570613⟩,
  ⟨4334450,4570446⟩,
  ⟨4334275,4570280⟩,
  ⟨4334100,4570113⟩,
  ⟨4333925,4569946⟩,
  ⟨4333750,4569780⟩,
  ⟨4333576,4569613⟩,
  ⟨4333401,4569446⟩,
  ⟨4333226,4569280⟩,
  ⟨4333051,4569114⟩,
  ⟨4332877,4568947⟩,
  ⟨4332702,4568781⟩,
  ⟨4332528,4568615⟩,
  ⟨4332354,4568449⟩,
  ⟨4332179,4568283⟩,
  ⟨4332005,4568117⟩,
  ⟨4331831,4567951⟩
]

theorem screenA433200Block02496_02528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02496 screenA433200Boundary02528 screenA433200Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2496 screenA433200Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02528_02560 : List CellEndpoint := [
  ⟨4331657,4567785⟩,
  ⟨4331483,4567619⟩,
  ⟨4331309,4567453⟩,
  ⟨4331135,4567287⟩,
  ⟨4330961,4567122⟩,
  ⟨4330787,4566956⟩,
  ⟨4330613,4566791⟩,
  ⟨4330440,4566625⟩,
  ⟨4330266,4566460⟩,
  ⟨4330093,4566294⟩,
  ⟨4329919,4566129⟩,
  ⟨4329746,4565964⟩,
  ⟨4329572,4565799⟩,
  ⟨4329399,4565633⟩,
  ⟨4329226,4565468⟩,
  ⟨4329052,4565303⟩,
  ⟨4328879,4565138⟩,
  ⟨4328706,4564973⟩,
  ⟨4328533,4564809⟩,
  ⟨4328360,4564644⟩,
  ⟨4328187,4564479⟩,
  ⟨4328015,4564315⟩,
  ⟨4327842,4564150⟩,
  ⟨4327669,4563985⟩,
  ⟨4327497,4563821⟩,
  ⟨4327324,4563657⟩,
  ⟨4327151,4563492⟩,
  ⟨4326979,4563328⟩,
  ⟨4326807,4563164⟩,
  ⟨4326634,4562999⟩,
  ⟨4326462,4562835⟩,
  ⟨4326290,4562671⟩
]

theorem screenA433200Block02528_02560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02528 screenA433200Boundary02560 screenA433200Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2528 screenA433200Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02048_02112 : List CellEndpoint := screenA433200Rows02048_02080++screenA433200Rows02080_02112
theorem screenA433200Block02048_02112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary02112 screenA433200Rows02048_02112 :=
  screenA433200Block02048_02080.append screenA433200Block02080_02112

def screenA433200Rows02112_02176 : List CellEndpoint := screenA433200Rows02112_02144++screenA433200Rows02144_02176
theorem screenA433200Block02112_02176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02112 screenA433200Boundary02176 screenA433200Rows02112_02176 :=
  screenA433200Block02112_02144.append screenA433200Block02144_02176

def screenA433200Rows02048_02176 : List CellEndpoint := screenA433200Rows02048_02112++screenA433200Rows02112_02176
theorem screenA433200Block02048_02176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary02176 screenA433200Rows02048_02176 :=
  screenA433200Block02048_02112.append screenA433200Block02112_02176

def screenA433200Rows02176_02240 : List CellEndpoint := screenA433200Rows02176_02208++screenA433200Rows02208_02240
theorem screenA433200Block02176_02240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02176 screenA433200Boundary02240 screenA433200Rows02176_02240 :=
  screenA433200Block02176_02208.append screenA433200Block02208_02240

def screenA433200Rows02240_02304 : List CellEndpoint := screenA433200Rows02240_02272++screenA433200Rows02272_02304
theorem screenA433200Block02240_02304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02240 screenA433200Boundary02304 screenA433200Rows02240_02304 :=
  screenA433200Block02240_02272.append screenA433200Block02272_02304

def screenA433200Rows02176_02304 : List CellEndpoint := screenA433200Rows02176_02240++screenA433200Rows02240_02304
theorem screenA433200Block02176_02304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02176 screenA433200Boundary02304 screenA433200Rows02176_02304 :=
  screenA433200Block02176_02240.append screenA433200Block02240_02304

def screenA433200Rows02048_02304 : List CellEndpoint := screenA433200Rows02048_02176++screenA433200Rows02176_02304
theorem screenA433200Block02048_02304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary02304 screenA433200Rows02048_02304 :=
  screenA433200Block02048_02176.append screenA433200Block02176_02304

def screenA433200Rows02304_02368 : List CellEndpoint := screenA433200Rows02304_02336++screenA433200Rows02336_02368
theorem screenA433200Block02304_02368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02304 screenA433200Boundary02368 screenA433200Rows02304_02368 :=
  screenA433200Block02304_02336.append screenA433200Block02336_02368

def screenA433200Rows02368_02432 : List CellEndpoint := screenA433200Rows02368_02400++screenA433200Rows02400_02432
theorem screenA433200Block02368_02432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02368 screenA433200Boundary02432 screenA433200Rows02368_02432 :=
  screenA433200Block02368_02400.append screenA433200Block02400_02432

def screenA433200Rows02304_02432 : List CellEndpoint := screenA433200Rows02304_02368++screenA433200Rows02368_02432
theorem screenA433200Block02304_02432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02304 screenA433200Boundary02432 screenA433200Rows02304_02432 :=
  screenA433200Block02304_02368.append screenA433200Block02368_02432

def screenA433200Rows02432_02496 : List CellEndpoint := screenA433200Rows02432_02464++screenA433200Rows02464_02496
theorem screenA433200Block02432_02496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02432 screenA433200Boundary02496 screenA433200Rows02432_02496 :=
  screenA433200Block02432_02464.append screenA433200Block02464_02496

def screenA433200Rows02496_02560 : List CellEndpoint := screenA433200Rows02496_02528++screenA433200Rows02528_02560
theorem screenA433200Block02496_02560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02496 screenA433200Boundary02560 screenA433200Rows02496_02560 :=
  screenA433200Block02496_02528.append screenA433200Block02528_02560

def screenA433200Rows02432_02560 : List CellEndpoint := screenA433200Rows02432_02496++screenA433200Rows02496_02560
theorem screenA433200Block02432_02560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02432 screenA433200Boundary02560 screenA433200Rows02432_02560 :=
  screenA433200Block02432_02496.append screenA433200Block02496_02560

def screenA433200Rows02304_02560 : List CellEndpoint := screenA433200Rows02304_02432++screenA433200Rows02432_02560
theorem screenA433200Block02304_02560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02304 screenA433200Boundary02560 screenA433200Rows02304_02560 :=
  screenA433200Block02304_02432.append screenA433200Block02432_02560

def screenA433200Rows02048_02560 : List CellEndpoint := screenA433200Rows02048_02304++screenA433200Rows02304_02560
theorem screenA433200Block02048_02560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary02560 screenA433200Rows02048_02560 :=
  screenA433200Block02048_02304.append screenA433200Block02304_02560

end V8.RealModel.ScreenGrid
