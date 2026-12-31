import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows02048_02080 : List CellEndpoint := [
  ⟨4354556,4589638⟩,
  ⟨4354342,4589434⟩,
  ⟨4354128,4589231⟩,
  ⟨4353915,4589027⟩,
  ⟨4353701,4588823⟩,
  ⟨4353488,4588620⟩,
  ⟨4353274,4588417⟩,
  ⟨4353061,4588213⟩,
  ⟨4352848,4588010⟩,
  ⟨4352635,4587807⟩,
  ⟨4352422,4587604⟩,
  ⟨4352209,4587401⟩,
  ⟨4351996,4587198⟩,
  ⟨4351784,4586996⟩,
  ⟨4351571,4586793⟩,
  ⟨4351359,4586591⟩,
  ⟨4351146,4586388⟩,
  ⟨4350934,4586186⟩,
  ⟨4350722,4585984⟩,
  ⟨4350510,4585781⟩,
  ⟨4350298,4585579⟩,
  ⟨4350086,4585377⟩,
  ⟨4349874,4585175⟩,
  ⟨4349662,4584974⟩,
  ⟨4349451,4584772⟩,
  ⟨4349239,4584570⟩,
  ⟨4349028,4584369⟩,
  ⟨4348816,4584167⟩,
  ⟨4348605,4583966⟩,
  ⟨4348394,4583764⟩,
  ⟨4348183,4583563⟩,
  ⟨4347972,4583362⟩
]

theorem screenA322300Block02048_02080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary02080 screenA322300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2048 screenA322300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02080_02112 : List CellEndpoint := [
  ⟨4347761,4583161⟩,
  ⟨4347550,4582960⟩,
  ⟨4347339,4582759⟩,
  ⟨4347129,4582559⟩,
  ⟨4346918,4582358⟩,
  ⟨4346708,4582157⟩,
  ⟨4346498,4581957⟩,
  ⟨4346287,4581756⟩,
  ⟨4346077,4581556⟩,
  ⟨4345867,4581356⟩,
  ⟨4345657,4581156⟩,
  ⟨4345447,4580956⟩,
  ⟨4345237,4580756⟩,
  ⟨4345028,4580556⟩,
  ⟨4344818,4580356⟩,
  ⟨4344609,4580156⟩,
  ⟨4344399,4579957⟩,
  ⟨4344190,4579757⟩,
  ⟨4343981,4579558⟩,
  ⟨4343771,4579358⟩,
  ⟨4343562,4579159⟩,
  ⟨4343353,4578960⟩,
  ⟨4343144,4578761⟩,
  ⟨4342936,4578562⟩,
  ⟨4342727,4578363⟩,
  ⟨4342518,4578164⟩,
  ⟨4342310,4577965⟩,
  ⟨4342101,4577767⟩,
  ⟨4341893,4577568⟩,
  ⟨4341685,4577370⟩,
  ⟨4341477,4577171⟩,
  ⟨4341268,4576973⟩
]

theorem screenA322300Block02080_02112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02080 screenA322300Boundary02112 screenA322300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2080 screenA322300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02112_02144 : List CellEndpoint := [
  ⟨4341060,4576775⟩,
  ⟨4340853,4576577⟩,
  ⟨4340645,4576378⟩,
  ⟨4340437,4576181⟩,
  ⟨4340229,4575983⟩,
  ⟨4340022,4575785⟩,
  ⟨4339814,4575587⟩,
  ⟨4339607,4575389⟩,
  ⟨4339400,4575192⟩,
  ⟨4339193,4574994⟩,
  ⟨4338985,4574797⟩,
  ⟨4338778,4574600⟩,
  ⟨4338572,4574403⟩,
  ⟨4338365,4574205⟩,
  ⟨4338158,4574008⟩,
  ⟨4337951,4573812⟩,
  ⟨4337745,4573615⟩,
  ⟨4337538,4573418⟩,
  ⟨4337332,4573221⟩,
  ⟨4337126,4573025⟩,
  ⟨4336919,4572828⟩,
  ⟨4336713,4572632⟩,
  ⟨4336507,4572435⟩,
  ⟨4336301,4572239⟩,
  ⟨4336095,4572043⟩,
  ⟨4335890,4571847⟩,
  ⟨4335684,4571651⟩,
  ⟨4335478,4571455⟩,
  ⟨4335273,4571259⟩,
  ⟨4335067,4571063⟩,
  ⟨4334862,4570867⟩,
  ⟨4334657,4570672⟩
]

theorem screenA322300Block02112_02144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02112 screenA322300Boundary02144 screenA322300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2112 screenA322300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02144_02176 : List CellEndpoint := [
  ⟨4334451,4570476⟩,
  ⟨4334246,4570281⟩,
  ⟨4334041,4570085⟩,
  ⟨4333836,4569890⟩,
  ⟨4333632,4569695⟩,
  ⟨4333427,4569500⟩,
  ⟨4333222,4569305⟩,
  ⟨4333018,4569110⟩,
  ⟨4332813,4568915⟩,
  ⟨4332609,4568720⟩,
  ⟨4332404,4568526⟩,
  ⟨4332200,4568331⟩,
  ⟨4331996,4568137⟩,
  ⟨4331792,4567942⟩,
  ⟨4331588,4567748⟩,
  ⟨4331384,4567553⟩,
  ⟨4331180,4567359⟩,
  ⟨4330977,4567165⟩,
  ⟨4330773,4566971⟩,
  ⟨4330570,4566777⟩,
  ⟨4330366,4566583⟩,
  ⟨4330163,4566390⟩,
  ⟨4329959,4566196⟩,
  ⟨4329756,4566002⟩,
  ⟨4329553,4565809⟩,
  ⟨4329350,4565615⟩,
  ⟨4329147,4565422⟩,
  ⟨4328944,4565229⟩,
  ⟨4328742,4565035⟩,
  ⟨4328539,4564842⟩,
  ⟨4328336,4564649⟩,
  ⟨4328134,4564456⟩
]

theorem screenA322300Block02144_02176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02144 screenA322300Boundary02176 screenA322300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2144 screenA322300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02176_02208 : List CellEndpoint := [
  ⟨4327931,4564263⟩,
  ⟨4327729,4564071⟩,
  ⟨4327527,4563878⟩,
  ⟨4327324,4563685⟩,
  ⟨4327122,4563493⟩,
  ⟨4326920,4563300⟩,
  ⟨4326718,4563108⟩,
  ⟨4326517,4562915⟩,
  ⟨4326315,4562723⟩,
  ⟨4326113,4562531⟩,
  ⟨4325912,4562339⟩,
  ⟨4325710,4562147⟩,
  ⟨4325509,4561955⟩,
  ⟨4325307,4561763⟩,
  ⟨4325106,4561571⟩,
  ⟨4324905,4561380⟩,
  ⟨4324704,4561188⟩,
  ⟨4324503,4560997⟩,
  ⟨4324302,4560805⟩,
  ⟨4324101,4560614⟩,
  ⟨4323900,4560423⟩,
  ⟨4323699,4560231⟩,
  ⟨4323499,4560040⟩,
  ⟨4323298,4559849⟩,
  ⟨4323098,4559658⟩,
  ⟨4322898,4559467⟩,
  ⟨4322697,4559277⟩,
  ⟨4322497,4559086⟩,
  ⟨4322297,4558895⟩,
  ⟨4322097,4558705⟩,
  ⟨4321897,4558514⟩,
  ⟨4321697,4558324⟩
]

theorem screenA322300Block02176_02208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02176 screenA322300Boundary02208 screenA322300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2176 screenA322300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02208_02240 : List CellEndpoint := [
  ⟨4321497,4558133⟩,
  ⟨4321298,4557943⟩,
  ⟨4321098,4557753⟩,
  ⟨4320899,4557563⟩,
  ⟨4320699,4557373⟩,
  ⟨4320500,4557183⟩,
  ⟨4320300,4556993⟩,
  ⟨4320101,4556803⟩,
  ⟨4319902,4556614⟩,
  ⟨4319703,4556424⟩,
  ⟨4319504,4556235⟩,
  ⟨4319305,4556045⟩,
  ⟨4319106,4555856⟩,
  ⟨4318908,4555666⟩,
  ⟨4318709,4555477⟩,
  ⟨4318511,4555288⟩,
  ⟨4318312,4555099⟩,
  ⟨4318114,4554910⟩,
  ⟨4317915,4554721⟩,
  ⟨4317717,4554532⟩,
  ⟨4317519,4554343⟩,
  ⟨4317321,4554155⟩,
  ⟨4317123,4553966⟩,
  ⟨4316925,4553778⟩,
  ⟨4316727,4553589⟩,
  ⟨4316530,4553401⟩,
  ⟨4316332,4553213⟩,
  ⟨4316134,4553024⟩,
  ⟨4315937,4552836⟩,
  ⟨4315739,4552648⟩,
  ⟨4315542,4552460⟩,
  ⟨4315345,4552272⟩
]

theorem screenA322300Block02208_02240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02208 screenA322300Boundary02240 screenA322300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2208 screenA322300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02240_02272 : List CellEndpoint := [
  ⟨4315148,4552084⟩,
  ⟨4314950,4551897⟩,
  ⟨4314753,4551709⟩,
  ⟨4314556,4551521⟩,
  ⟨4314360,4551334⟩,
  ⟨4314163,4551146⟩,
  ⟨4313966,4550959⟩,
  ⟨4313769,4550772⟩,
  ⟨4313573,4550584⟩,
  ⟨4313376,4550397⟩,
  ⟨4313180,4550210⟩,
  ⟨4312984,4550023⟩,
  ⟨4312788,4549836⟩,
  ⟨4312591,4549649⟩,
  ⟨4312395,4549463⟩,
  ⟨4312199,4549276⟩,
  ⟨4312003,4549089⟩,
  ⟨4311808,4548903⟩,
  ⟨4311612,4548716⟩,
  ⟨4311416,4548530⟩,
  ⟨4311220,4548344⟩,
  ⟨4311025,4548157⟩,
  ⟨4310829,4547971⟩,
  ⟨4310634,4547785⟩,
  ⟨4310439,4547599⟩,
  ⟨4310244,4547413⟩,
  ⟨4310048,4547227⟩,
  ⟨4309853,4547042⟩,
  ⟨4309658,4546856⟩,
  ⟨4309464,4546670⟩,
  ⟨4309269,4546485⟩,
  ⟨4309074,4546299⟩
]

theorem screenA322300Block02240_02272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02240 screenA322300Boundary02272 screenA322300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2240 screenA322300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02272_02304 : List CellEndpoint := [
  ⟨4308879,4546114⟩,
  ⟨4308685,4545928⟩,
  ⟨4308490,4545743⟩,
  ⟨4308296,4545558⟩,
  ⟨4308101,4545373⟩,
  ⟨4307907,4545188⟩,
  ⟨4307713,4545003⟩,
  ⟨4307519,4544818⟩,
  ⟨4307325,4544633⟩,
  ⟨4307131,4544448⟩,
  ⟨4306937,4544264⟩,
  ⟨4306743,4544079⟩,
  ⟨4306549,4543895⟩,
  ⟨4306356,4543710⟩,
  ⟨4306162,4543526⟩,
  ⟨4305969,4543342⟩,
  ⟨4305775,4543157⟩,
  ⟨4305582,4542973⟩,
  ⟨4305388,4542789⟩,
  ⟨4305195,4542605⟩,
  ⟨4305002,4542421⟩,
  ⟨4304809,4542237⟩,
  ⟨4304616,4542053⟩,
  ⟨4304423,4541870⟩,
  ⟨4304230,4541686⟩,
  ⟨4304038,4541503⟩,
  ⟨4303845,4541319⟩,
  ⟨4303652,4541136⟩,
  ⟨4303460,4540952⟩,
  ⟨4303267,4540769⟩,
  ⟨4303075,4540586⟩,
  ⟨4302883,4540403⟩
]

theorem screenA322300Block02272_02304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02272 screenA322300Boundary02304 screenA322300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2272 screenA322300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02304_02336 : List CellEndpoint := [
  ⟨4302691,4540220⟩,
  ⟨4302498,4540037⟩,
  ⟨4302306,4539854⟩,
  ⟨4302114,4539671⟩,
  ⟨4301922,4539488⟩,
  ⟨4301731,4539305⟩,
  ⟨4301539,4539123⟩,
  ⟨4301347,4538940⟩,
  ⟨4301156,4538758⟩,
  ⟨4300964,4538575⟩,
  ⟨4300773,4538393⟩,
  ⟨4300581,4538211⟩,
  ⟨4300390,4538029⟩,
  ⟨4300199,4537847⟩,
  ⟨4300007,4537664⟩,
  ⟨4299816,4537483⟩,
  ⟨4299625,4537301⟩,
  ⟨4299434,4537119⟩,
  ⟨4299244,4536937⟩,
  ⟨4299053,4536755⟩,
  ⟨4298862,4536574⟩,
  ⟨4298671,4536392⟩,
  ⟨4298481,4536211⟩,
  ⟨4298290,4536029⟩,
  ⟨4298100,4535848⟩,
  ⟨4297910,4535667⟩,
  ⟨4297719,4535486⟩,
  ⟨4297529,4535304⟩,
  ⟨4297339,4535123⟩,
  ⟨4297149,4534942⟩,
  ⟨4296959,4534762⟩,
  ⟨4296769,4534581⟩
]

theorem screenA322300Block02304_02336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02304 screenA322300Boundary02336 screenA322300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2304 screenA322300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02336_02368 : List CellEndpoint := [
  ⟨4296579,4534400⟩,
  ⟨4296389,4534219⟩,
  ⟨4296200,4534039⟩,
  ⟨4296010,4533858⟩,
  ⟨4295821,4533678⟩,
  ⟨4295631,4533497⟩,
  ⟨4295442,4533317⟩,
  ⟨4295252,4533137⟩,
  ⟨4295063,4532956⟩,
  ⟨4294874,4532776⟩,
  ⟨4294685,4532596⟩,
  ⟨4294496,4532416⟩,
  ⟨4294307,4532236⟩,
  ⟨4294118,4532056⟩,
  ⟨4293929,4531877⟩,
  ⟨4293740,4531697⟩,
  ⟨4293552,4531517⟩,
  ⟨4293363,4531338⟩,
  ⟨4293175,4531158⟩,
  ⟨4292986,4530979⟩,
  ⟨4292798,4530799⟩,
  ⟨4292610,4530620⟩,
  ⟨4292421,4530441⟩,
  ⟨4292233,4530262⟩,
  ⟨4292045,4530083⟩,
  ⟨4291857,4529904⟩,
  ⟨4291669,4529725⟩,
  ⟨4291481,4529546⟩,
  ⟨4291294,4529367⟩,
  ⟨4291106,4529188⟩,
  ⟨4290918,4529010⟩,
  ⟨4290731,4528831⟩
]

theorem screenA322300Block02336_02368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02336 screenA322300Boundary02368 screenA322300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2336 screenA322300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02368_02400 : List CellEndpoint := [
  ⟨4290543,4528653⟩,
  ⟨4290356,4528474⟩,
  ⟨4290168,4528296⟩,
  ⟨4289981,4528117⟩,
  ⟨4289794,4527939⟩,
  ⟨4289607,4527761⟩,
  ⟨4289420,4527583⟩,
  ⟨4289233,4527405⟩,
  ⟨4289046,4527227⟩,
  ⟨4288859,4527049⟩,
  ⟨4288672,4526871⟩,
  ⟨4288485,4526693⟩,
  ⟨4288299,4526516⟩,
  ⟨4288112,4526338⟩,
  ⟨4287925,4526160⟩,
  ⟨4287739,4525983⟩,
  ⟨4287553,4525806⟩,
  ⟨4287366,4525628⟩,
  ⟨4287180,4525451⟩,
  ⟨4286994,4525274⟩,
  ⟨4286808,4525097⟩,
  ⟨4286622,4524919⟩,
  ⟨4286436,4524742⟩,
  ⟨4286250,4524565⟩,
  ⟨4286064,4524389⟩,
  ⟨4285879,4524212⟩,
  ⟨4285693,4524035⟩,
  ⟨4285507,4523858⟩,
  ⟨4285322,4523682⟩,
  ⟨4285136,4523505⟩,
  ⟨4284951,4523329⟩,
  ⟨4284766,4523152⟩
]

theorem screenA322300Block02368_02400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02368 screenA322300Boundary02400 screenA322300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2368 screenA322300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02400_02432 : List CellEndpoint := [
  ⟨4284580,4522976⟩,
  ⟨4284395,4522800⟩,
  ⟨4284210,4522623⟩,
  ⟨4284025,4522447⟩,
  ⟨4283840,4522271⟩,
  ⟨4283655,4522095⟩,
  ⟨4283470,4521919⟩,
  ⟨4283286,4521743⟩,
  ⟨4283101,4521568⟩,
  ⟨4282916,4521392⟩,
  ⟨4282732,4521216⟩,
  ⟨4282547,4521040⟩,
  ⟨4282363,4520865⟩,
  ⟨4282179,4520689⟩,
  ⟨4281994,4520514⟩,
  ⟨4281810,4520339⟩,
  ⟨4281626,4520163⟩,
  ⟨4281442,4519988⟩,
  ⟨4281258,4519813⟩,
  ⟨4281074,4519638⟩,
  ⟨4280890,4519463⟩,
  ⟨4280706,4519288⟩,
  ⟨4280523,4519113⟩,
  ⟨4280339,4518938⟩,
  ⟨4280155,4518764⟩,
  ⟨4279972,4518589⟩,
  ⟨4279788,4518414⟩,
  ⟨4279605,4518240⟩,
  ⟨4279422,4518065⟩,
  ⟨4279239,4517891⟩,
  ⟨4279055,4517716⟩,
  ⟨4278872,4517542⟩
]

theorem screenA322300Block02400_02432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02400 screenA322300Boundary02432 screenA322300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2400 screenA322300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02432_02464 : List CellEndpoint := [
  ⟨4278689,4517368⟩,
  ⟨4278506,4517194⟩,
  ⟨4278323,4517020⟩,
  ⟨4278141,4516846⟩,
  ⟨4277958,4516672⟩,
  ⟨4277775,4516498⟩,
  ⟨4277592,4516324⟩,
  ⟨4277410,4516150⟩,
  ⟨4277227,4515976⟩,
  ⟨4277045,4515803⟩,
  ⟨4276863,4515629⟩,
  ⟨4276680,4515456⟩,
  ⟨4276498,4515282⟩,
  ⟨4276316,4515109⟩,
  ⟨4276134,4514936⟩,
  ⟨4275952,4514762⟩,
  ⟨4275770,4514589⟩,
  ⟨4275588,4514416⟩,
  ⟨4275406,4514243⟩,
  ⟨4275224,4514070⟩,
  ⟨4275043,4513897⟩,
  ⟨4274861,4513724⟩,
  ⟨4274680,4513551⟩,
  ⟨4274498,4513379⟩,
  ⟨4274317,4513206⟩,
  ⟨4274135,4513033⟩,
  ⟨4273954,4512861⟩,
  ⟨4273773,4512688⟩,
  ⟨4273592,4512516⟩,
  ⟨4273411,4512344⟩,
  ⟨4273230,4512171⟩,
  ⟨4273049,4511999⟩
]

theorem screenA322300Block02432_02464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02432 screenA322300Boundary02464 screenA322300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2432 screenA322300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02464_02496 : List CellEndpoint := [
  ⟨4272868,4511827⟩,
  ⟨4272687,4511655⟩,
  ⟨4272506,4511483⟩,
  ⟨4272326,4511311⟩,
  ⟨4272145,4511139⟩,
  ⟨4271964,4510967⟩,
  ⟨4271784,4510795⟩,
  ⟨4271603,4510624⟩,
  ⟨4271423,4510452⟩,
  ⟨4271243,4510280⟩,
  ⟨4271063,4510109⟩,
  ⟨4270882,4509937⟩,
  ⟨4270702,4509766⟩,
  ⟨4270522,4509595⟩,
  ⟨4270342,4509423⟩,
  ⟨4270162,4509252⟩,
  ⟨4269983,4509081⟩,
  ⟨4269803,4508910⟩,
  ⟨4269623,4508739⟩,
  ⟨4269444,4508568⟩,
  ⟨4269264,4508397⟩,
  ⟨4269084,4508226⟩,
  ⟨4268905,4508056⟩,
  ⟨4268726,4507885⟩,
  ⟨4268546,4507714⟩,
  ⟨4268367,4507544⟩,
  ⟨4268188,4507373⟩,
  ⟨4268009,4507203⟩,
  ⟨4267830,4507032⟩,
  ⟨4267651,4506862⟩,
  ⟨4267472,4506692⟩,
  ⟨4267293,4506522⟩
]

theorem screenA322300Block02464_02496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02464 screenA322300Boundary02496 screenA322300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2464 screenA322300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02496_02528 : List CellEndpoint := [
  ⟨4267114,4506351⟩,
  ⟨4266936,4506181⟩,
  ⟨4266757,4506011⟩,
  ⟨4266578,4505841⟩,
  ⟨4266400,4505671⟩,
  ⟨4266221,4505502⟩,
  ⟨4266043,4505332⟩,
  ⟨4265865,4505162⟩,
  ⟨4265686,4504992⟩,
  ⟨4265508,4504823⟩,
  ⟨4265330,4504653⟩,
  ⟨4265152,4504484⟩,
  ⟨4264974,4504315⟩,
  ⟨4264796,4504145⟩,
  ⟨4264618,4503976⟩,
  ⟨4264440,4503807⟩,
  ⟨4264263,4503638⟩,
  ⟨4264085,4503468⟩,
  ⟨4263907,4503299⟩,
  ⟨4263730,4503130⟩,
  ⟨4263552,4502962⟩,
  ⟨4263375,4502793⟩,
  ⟨4263197,4502624⟩,
  ⟨4263020,4502455⟩,
  ⟨4262843,4502287⟩,
  ⟨4262666,4502118⟩,
  ⟨4262488,4501949⟩,
  ⟨4262311,4501781⟩,
  ⟨4262134,4501613⟩,
  ⟨4261958,4501444⟩,
  ⟨4261781,4501276⟩,
  ⟨4261604,4501108⟩
]

theorem screenA322300Block02496_02528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02496 screenA322300Boundary02528 screenA322300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2496 screenA322300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02528_02560 : List CellEndpoint := [
  ⟨4261427,4500940⟩,
  ⟨4261250,4500771⟩,
  ⟨4261074,4500603⟩,
  ⟨4260897,4500435⟩,
  ⟨4260721,4500267⟩,
  ⟨4260544,4500100⟩,
  ⟨4260368,4499932⟩,
  ⟨4260192,4499764⟩,
  ⟨4260016,4499596⟩,
  ⟨4259839,4499429⟩,
  ⟨4259663,4499261⟩,
  ⟨4259487,4499094⟩,
  ⟨4259311,4498926⟩,
  ⟨4259135,4498759⟩,
  ⟨4258959,4498591⟩,
  ⟨4258784,4498424⟩,
  ⟨4258608,4498257⟩,
  ⟨4258432,4498090⟩,
  ⟨4258257,4497923⟩,
  ⟨4258081,4497756⟩,
  ⟨4257906,4497589⟩,
  ⟨4257730,4497422⟩,
  ⟨4257555,4497255⟩,
  ⟨4257380,4497088⟩,
  ⟨4257204,4496922⟩,
  ⟨4257029,4496755⟩,
  ⟨4256854,4496588⟩,
  ⟨4256679,4496422⟩,
  ⟨4256504,4496255⟩,
  ⟨4256329,4496089⟩,
  ⟨4256154,4495922⟩,
  ⟨4255979,4495756⟩
]

theorem screenA322300Block02528_02560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02528 screenA322300Boundary02560 screenA322300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2528 screenA322300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02048_02112 : List CellEndpoint := screenA322300Rows02048_02080++screenA322300Rows02080_02112
theorem screenA322300Block02048_02112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary02112 screenA322300Rows02048_02112 :=
  screenA322300Block02048_02080.append screenA322300Block02080_02112

def screenA322300Rows02112_02176 : List CellEndpoint := screenA322300Rows02112_02144++screenA322300Rows02144_02176
theorem screenA322300Block02112_02176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02112 screenA322300Boundary02176 screenA322300Rows02112_02176 :=
  screenA322300Block02112_02144.append screenA322300Block02144_02176

def screenA322300Rows02048_02176 : List CellEndpoint := screenA322300Rows02048_02112++screenA322300Rows02112_02176
theorem screenA322300Block02048_02176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary02176 screenA322300Rows02048_02176 :=
  screenA322300Block02048_02112.append screenA322300Block02112_02176

def screenA322300Rows02176_02240 : List CellEndpoint := screenA322300Rows02176_02208++screenA322300Rows02208_02240
theorem screenA322300Block02176_02240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02176 screenA322300Boundary02240 screenA322300Rows02176_02240 :=
  screenA322300Block02176_02208.append screenA322300Block02208_02240

def screenA322300Rows02240_02304 : List CellEndpoint := screenA322300Rows02240_02272++screenA322300Rows02272_02304
theorem screenA322300Block02240_02304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02240 screenA322300Boundary02304 screenA322300Rows02240_02304 :=
  screenA322300Block02240_02272.append screenA322300Block02272_02304

def screenA322300Rows02176_02304 : List CellEndpoint := screenA322300Rows02176_02240++screenA322300Rows02240_02304
theorem screenA322300Block02176_02304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02176 screenA322300Boundary02304 screenA322300Rows02176_02304 :=
  screenA322300Block02176_02240.append screenA322300Block02240_02304

def screenA322300Rows02048_02304 : List CellEndpoint := screenA322300Rows02048_02176++screenA322300Rows02176_02304
theorem screenA322300Block02048_02304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary02304 screenA322300Rows02048_02304 :=
  screenA322300Block02048_02176.append screenA322300Block02176_02304

def screenA322300Rows02304_02368 : List CellEndpoint := screenA322300Rows02304_02336++screenA322300Rows02336_02368
theorem screenA322300Block02304_02368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02304 screenA322300Boundary02368 screenA322300Rows02304_02368 :=
  screenA322300Block02304_02336.append screenA322300Block02336_02368

def screenA322300Rows02368_02432 : List CellEndpoint := screenA322300Rows02368_02400++screenA322300Rows02400_02432
theorem screenA322300Block02368_02432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02368 screenA322300Boundary02432 screenA322300Rows02368_02432 :=
  screenA322300Block02368_02400.append screenA322300Block02400_02432

def screenA322300Rows02304_02432 : List CellEndpoint := screenA322300Rows02304_02368++screenA322300Rows02368_02432
theorem screenA322300Block02304_02432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02304 screenA322300Boundary02432 screenA322300Rows02304_02432 :=
  screenA322300Block02304_02368.append screenA322300Block02368_02432

def screenA322300Rows02432_02496 : List CellEndpoint := screenA322300Rows02432_02464++screenA322300Rows02464_02496
theorem screenA322300Block02432_02496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02432 screenA322300Boundary02496 screenA322300Rows02432_02496 :=
  screenA322300Block02432_02464.append screenA322300Block02464_02496

def screenA322300Rows02496_02560 : List CellEndpoint := screenA322300Rows02496_02528++screenA322300Rows02528_02560
theorem screenA322300Block02496_02560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02496 screenA322300Boundary02560 screenA322300Rows02496_02560 :=
  screenA322300Block02496_02528.append screenA322300Block02528_02560

def screenA322300Rows02432_02560 : List CellEndpoint := screenA322300Rows02432_02496++screenA322300Rows02496_02560
theorem screenA322300Block02432_02560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02432 screenA322300Boundary02560 screenA322300Rows02432_02560 :=
  screenA322300Block02432_02496.append screenA322300Block02496_02560

def screenA322300Rows02304_02560 : List CellEndpoint := screenA322300Rows02304_02432++screenA322300Rows02432_02560
theorem screenA322300Block02304_02560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02304 screenA322300Boundary02560 screenA322300Rows02304_02560 :=
  screenA322300Block02304_02432.append screenA322300Block02432_02560

def screenA322300Rows02048_02560 : List CellEndpoint := screenA322300Rows02048_02304++screenA322300Rows02304_02560
theorem screenA322300Block02048_02560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary02560 screenA322300Rows02048_02560 :=
  screenA322300Block02048_02304.append screenA322300Block02304_02560

end V8.RealModel.ScreenGrid
