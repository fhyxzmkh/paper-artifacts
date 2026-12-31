import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows02048_02080 : List CellEndpoint := [
  ⟨4474050,4703624⟩,
  ⟨4473842,4703424⟩,
  ⟨4473633,4703225⟩,
  ⟨4473425,4703026⟩,
  ⟨4473217,4702827⟩,
  ⟨4473009,4702628⟩,
  ⟨4472801,4702430⟩,
  ⟨4472593,4702231⟩,
  ⟨4472385,4702032⟩,
  ⟨4472177,4701834⟩,
  ⟨4471969,4701635⟩,
  ⟨4471762,4701437⟩,
  ⟨4471554,4701239⟩,
  ⟨4471347,4701040⟩,
  ⟨4471139,4700842⟩,
  ⟨4470932,4700644⟩,
  ⟨4470725,4700446⟩,
  ⟨4470518,4700249⟩,
  ⟨4470311,4700051⟩,
  ⟨4470104,4699853⟩,
  ⟨4469897,4699656⟩,
  ⟨4469690,4699458⟩,
  ⟨4469484,4699261⟩,
  ⟨4469277,4699064⟩,
  ⟨4469071,4698866⟩,
  ⟨4468864,4698669⟩,
  ⟨4468658,4698472⟩,
  ⟨4468452,4698275⟩,
  ⟨4468246,4698078⟩,
  ⟨4468040,4697882⟩,
  ⟨4467834,4697685⟩,
  ⟨4467628,4697488⟩
]

theorem screenB541500Block02048_02080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary02080 screenB541500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2048 screenB541500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02080_02112 : List CellEndpoint := [
  ⟨4467423,4697292⟩,
  ⟨4467217,4697095⟩,
  ⟨4467011,4696899⟩,
  ⟨4466806,4696703⟩,
  ⟨4466601,4696507⟩,
  ⟨4466395,4696311⟩,
  ⟨4466190,4696115⟩,
  ⟨4465985,4695919⟩,
  ⟨4465780,4695723⟩,
  ⟨4465575,4695527⟩,
  ⟨4465370,4695332⟩,
  ⟨4465166,4695136⟩,
  ⟨4464961,4694941⟩,
  ⟨4464756,4694745⟩,
  ⟨4464552,4694550⟩,
  ⟨4464348,4694355⟩,
  ⟨4464143,4694159⟩,
  ⟨4463939,4693964⟩,
  ⟨4463735,4693769⟩,
  ⟨4463531,4693575⟩,
  ⟨4463327,4693380⟩,
  ⟨4463123,4693185⟩,
  ⟨4462920,4692991⟩,
  ⟨4462716,4692796⟩,
  ⟨4462512,4692602⟩,
  ⟨4462309,4692407⟩,
  ⟨4462105,4692213⟩,
  ⟨4461902,4692019⟩,
  ⟨4461699,4691825⟩,
  ⟨4461496,4691631⟩,
  ⟨4461293,4691437⟩,
  ⟨4461090,4691243⟩
]

theorem screenB541500Block02080_02112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02080 screenB541500Boundary02112 screenB541500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2080 screenB541500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02112_02144 : List CellEndpoint := [
  ⟨4460887,4691049⟩,
  ⟨4460684,4690855⟩,
  ⟨4460481,4690662⟩,
  ⟨4460279,4690468⟩,
  ⟨4460076,4690275⟩,
  ⟨4459874,4690081⟩,
  ⟨4459672,4689888⟩,
  ⟨4459469,4689695⟩,
  ⟨4459267,4689502⟩,
  ⟨4459065,4689309⟩,
  ⟨4458863,4689116⟩,
  ⟨4458661,4688923⟩,
  ⟨4458459,4688730⟩,
  ⟨4458258,4688538⟩,
  ⟨4458056,4688345⟩,
  ⟨4457854,4688153⟩,
  ⟨4457653,4687960⟩,
  ⟨4457452,4687768⟩,
  ⟨4457250,4687576⟩,
  ⟨4457049,4687383⟩,
  ⟨4456848,4687191⟩,
  ⟨4456647,4686999⟩,
  ⟨4456446,4686807⟩,
  ⟨4456245,4686615⟩,
  ⟨4456044,4686424⟩,
  ⟨4455844,4686232⟩,
  ⟨4455643,4686040⟩,
  ⟨4455442,4685849⟩,
  ⟨4455242,4685657⟩,
  ⟨4455042,4685466⟩,
  ⟨4454841,4685275⟩,
  ⟨4454641,4685084⟩
]

theorem screenB541500Block02112_02144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02112 screenB541500Boundary02144 screenB541500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2112 screenB541500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02144_02176 : List CellEndpoint := [
  ⟨4454441,4684893⟩,
  ⟨4454241,4684702⟩,
  ⟨4454041,4684511⟩,
  ⟨4453841,4684320⟩,
  ⟨4453641,4684129⟩,
  ⟨4453442,4683938⟩,
  ⟨4453242,4683748⟩,
  ⟨4453043,4683557⟩,
  ⟨4452843,4683367⟩,
  ⟨4452644,4683176⟩,
  ⟨4452445,4682986⟩,
  ⟨4452245,4682796⟩,
  ⟨4452046,4682606⟩,
  ⟨4451847,4682416⟩,
  ⟨4451648,4682226⟩,
  ⟨4451450,4682036⟩,
  ⟨4451251,4681846⟩,
  ⟨4451052,4681656⟩,
  ⟨4450854,4681467⟩,
  ⟨4450655,4681277⟩,
  ⟨4450457,4681088⟩,
  ⟨4450258,4680898⟩,
  ⟨4450060,4680709⟩,
  ⟨4449862,4680520⟩,
  ⟨4449664,4680330⟩,
  ⟨4449466,4680141⟩,
  ⟨4449268,4679952⟩,
  ⟨4449070,4679763⟩,
  ⟨4448872,4679575⟩,
  ⟨4448675,4679386⟩,
  ⟨4448477,4679197⟩,
  ⟨4448280,4679009⟩
]

theorem screenB541500Block02144_02176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02144 screenB541500Boundary02176 screenB541500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2144 screenB541500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02176_02208 : List CellEndpoint := [
  ⟨4448082,4678820⟩,
  ⟨4447885,4678632⟩,
  ⟨4447688,4678443⟩,
  ⟨4447490,4678255⟩,
  ⟨4447293,4678067⟩,
  ⟨4447096,4677879⟩,
  ⟨4446899,4677691⟩,
  ⟨4446702,4677503⟩,
  ⟨4446506,4677315⟩,
  ⟨4446309,4677127⟩,
  ⟨4446112,4676939⟩,
  ⟨4445916,4676751⟩,
  ⟨4445719,4676564⟩,
  ⟨4445523,4676376⟩,
  ⟨4445327,4676189⟩,
  ⟨4445131,4676002⟩,
  ⟨4444935,4675814⟩,
  ⟨4444739,4675627⟩,
  ⟨4444543,4675440⟩,
  ⟨4444347,4675253⟩,
  ⟨4444151,4675066⟩,
  ⟨4443955,4674879⟩,
  ⟨4443760,4674693⟩,
  ⟨4443564,4674506⟩,
  ⟨4443369,4674319⟩,
  ⟨4443173,4674133⟩,
  ⟨4442978,4673946⟩,
  ⟨4442783,4673760⟩,
  ⟨4442588,4673573⟩,
  ⟨4442393,4673387⟩,
  ⟨4442198,4673201⟩,
  ⟨4442003,4673015⟩
]

theorem screenB541500Block02176_02208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02176 screenB541500Boundary02208 screenB541500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2176 screenB541500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02208_02240 : List CellEndpoint := [
  ⟨4441808,4672829⟩,
  ⟨4441613,4672643⟩,
  ⟨4441418,4672457⟩,
  ⟨4441224,4672271⟩,
  ⟨4441029,4672086⟩,
  ⟨4440835,4671900⟩,
  ⟨4440641,4671714⟩,
  ⟨4440446,4671529⟩,
  ⟨4440252,4671344⟩,
  ⟨4440058,4671158⟩,
  ⟨4439864,4670973⟩,
  ⟨4439670,4670788⟩,
  ⟨4439476,4670603⟩,
  ⟨4439283,4670418⟩,
  ⟨4439089,4670233⟩,
  ⟨4438895,4670048⟩,
  ⟨4438702,4669863⟩,
  ⟨4438508,4669679⟩,
  ⟨4438315,4669494⟩,
  ⟨4438122,4669309⟩,
  ⟨4437928,4669125⟩,
  ⟨4437735,4668940⟩,
  ⟨4437542,4668756⟩,
  ⟨4437349,4668572⟩,
  ⟨4437156,4668388⟩,
  ⟨4436963,4668204⟩,
  ⟨4436771,4668020⟩,
  ⟨4436578,4667836⟩,
  ⟨4436385,4667652⟩,
  ⟨4436193,4667468⟩,
  ⟨4436000,4667284⟩,
  ⟨4435808,4667101⟩
]

theorem screenB541500Block02208_02240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02208 screenB541500Boundary02240 screenB541500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2208 screenB541500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02240_02272 : List CellEndpoint := [
  ⟨4435616,4666917⟩,
  ⟨4435424,4666734⟩,
  ⟨4435232,4666550⟩,
  ⟨4435040,4666367⟩,
  ⟨4434848,4666184⟩,
  ⟨4434656,4666000⟩,
  ⟨4434464,4665817⟩,
  ⟨4434272,4665634⟩,
  ⟨4434080,4665451⟩,
  ⟨4433889,4665268⟩,
  ⟨4433697,4665086⟩,
  ⟨4433506,4664903⟩,
  ⟨4433315,4664720⟩,
  ⟨4433123,4664538⟩,
  ⟨4432932,4664355⟩,
  ⟨4432741,4664173⟩,
  ⟨4432550,4663990⟩,
  ⟨4432359,4663808⟩,
  ⟨4432168,4663626⟩,
  ⟨4431977,4663444⟩,
  ⟨4431787,4663261⟩,
  ⟨4431596,4663079⟩,
  ⟨4431405,4662898⟩,
  ⟨4431215,4662716⟩,
  ⟨4431024,4662534⟩,
  ⟨4430834,4662352⟩,
  ⟨4430644,4662171⟩,
  ⟨4430454,4661989⟩,
  ⟨4430264,4661808⟩,
  ⟨4430074,4661626⟩,
  ⟨4429884,4661445⟩,
  ⟨4429694,4661264⟩
]

theorem screenB541500Block02240_02272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02240 screenB541500Boundary02272 screenB541500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2240 screenB541500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02272_02304 : List CellEndpoint := [
  ⟨4429504,4661082⟩,
  ⟨4429314,4660901⟩,
  ⟨4429124,4660720⟩,
  ⟨4428935,4660539⟩,
  ⟨4428745,4660358⟩,
  ⟨4428556,4660178⟩,
  ⟨4428367,4659997⟩,
  ⟨4428177,4659816⟩,
  ⟨4427988,4659635⟩,
  ⟨4427799,4659455⟩,
  ⟨4427610,4659274⟩,
  ⟨4427421,4659094⟩,
  ⟨4427232,4658914⟩,
  ⟨4427043,4658734⟩,
  ⟨4426855,4658553⟩,
  ⟨4426666,4658373⟩,
  ⟨4426477,4658193⟩,
  ⟨4426289,4658013⟩,
  ⟨4426100,4657833⟩,
  ⟨4425912,4657654⟩,
  ⟨4425724,4657474⟩,
  ⟨4425535,4657294⟩,
  ⟨4425347,4657115⟩,
  ⟨4425159,4656935⟩,
  ⟨4424971,4656756⟩,
  ⟨4424783,4656576⟩,
  ⟨4424595,4656397⟩,
  ⟨4424408,4656218⟩,
  ⟨4424220,4656039⟩,
  ⟨4424032,4655859⟩,
  ⟨4423845,4655680⟩,
  ⟨4423657,4655501⟩
]

theorem screenB541500Block02272_02304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02272 screenB541500Boundary02304 screenB541500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2272 screenB541500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02304_02336 : List CellEndpoint := [
  ⟨4423470,4655323⟩,
  ⟨4423282,4655144⟩,
  ⟨4423095,4654965⟩,
  ⟨4422908,4654786⟩,
  ⟨4422721,4654608⟩,
  ⟨4422534,4654429⟩,
  ⟨4422347,4654251⟩,
  ⟨4422160,4654072⟩,
  ⟨4421973,4653894⟩,
  ⟨4421786,4653716⟩,
  ⟨4421600,4653538⟩,
  ⟨4421413,4653360⟩,
  ⟨4421227,4653182⟩,
  ⟨4421040,4653004⟩,
  ⟨4420854,4652826⟩,
  ⟨4420668,4652648⟩,
  ⟨4420481,4652470⟩,
  ⟨4420295,4652293⟩,
  ⟨4420109,4652115⟩,
  ⟨4419923,4651937⟩,
  ⟨4419737,4651760⟩,
  ⟨4419551,4651583⟩,
  ⟨4419365,4651405⟩,
  ⟨4419180,4651228⟩,
  ⟨4418994,4651051⟩,
  ⟨4418808,4650874⟩,
  ⟨4418623,4650697⟩,
  ⟨4418438,4650520⟩,
  ⟨4418252,4650343⟩,
  ⟨4418067,4650166⟩,
  ⟨4417882,4649989⟩,
  ⟨4417697,4649812⟩
]

theorem screenB541500Block02304_02336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02304 screenB541500Boundary02336 screenB541500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2304 screenB541500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02336_02368 : List CellEndpoint := [
  ⟨4417511,4649636⟩,
  ⟨4417326,4649459⟩,
  ⟨4417142,4649283⟩,
  ⟨4416957,4649106⟩,
  ⟨4416772,4648930⟩,
  ⟨4416587,4648754⟩,
  ⟨4416403,4648578⟩,
  ⟨4416218,4648401⟩,
  ⟨4416033,4648225⟩,
  ⟨4415849,4648049⟩,
  ⟨4415665,4647873⟩,
  ⟨4415480,4647698⟩,
  ⟨4415296,4647522⟩,
  ⟨4415112,4647346⟩,
  ⟨4414928,4647170⟩,
  ⟨4414744,4646995⟩,
  ⟨4414560,4646819⟩,
  ⟨4414376,4646644⟩,
  ⟨4414192,4646468⟩,
  ⟨4414009,4646293⟩,
  ⟨4413825,4646118⟩,
  ⟨4413642,4645943⟩,
  ⟨4413458,4645768⟩,
  ⟨4413275,4645593⟩,
  ⟨4413091,4645418⟩,
  ⟨4412908,4645243⟩,
  ⟨4412725,4645068⟩,
  ⟨4412542,4644893⟩,
  ⟨4412359,4644718⟩,
  ⟨4412176,4644544⟩,
  ⟨4411993,4644369⟩,
  ⟨4411810,4644195⟩
]

theorem screenB541500Block02336_02368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02336 screenB541500Boundary02368 screenB541500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2336 screenB541500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02368_02400 : List CellEndpoint := [
  ⟨4411627,4644020⟩,
  ⟨4411444,4643846⟩,
  ⟨4411262,4643672⟩,
  ⟨4411079,4643497⟩,
  ⟨4410896,4643323⟩,
  ⟨4410714,4643149⟩,
  ⟨4410532,4642975⟩,
  ⟨4410349,4642801⟩,
  ⟨4410167,4642627⟩,
  ⟨4409985,4642453⟩,
  ⟨4409803,4642280⟩,
  ⟨4409621,4642106⟩,
  ⟨4409439,4641932⟩,
  ⟨4409257,4641759⟩,
  ⟨4409075,4641585⟩,
  ⟨4408893,4641412⟩,
  ⟨4408712,4641238⟩,
  ⟨4408530,4641065⟩,
  ⟨4408349,4640892⟩,
  ⟨4408167,4640719⟩,
  ⟨4407986,4640546⟩,
  ⟨4407804,4640373⟩,
  ⟨4407623,4640200⟩,
  ⟨4407442,4640027⟩,
  ⟨4407261,4639854⟩,
  ⟨4407080,4639681⟩,
  ⟨4406899,4639509⟩,
  ⟨4406718,4639336⟩,
  ⟨4406537,4639163⟩,
  ⟨4406356,4638991⟩,
  ⟨4406176,4638818⟩,
  ⟨4405995,4638646⟩
]

theorem screenB541500Block02368_02400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02368 screenB541500Boundary02400 screenB541500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2368 screenB541500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02400_02432 : List CellEndpoint := [
  ⟨4405814,4638474⟩,
  ⟨4405634,4638302⟩,
  ⟨4405453,4638129⟩,
  ⟨4405273,4637957⟩,
  ⟨4405093,4637785⟩,
  ⟨4404912,4637613⟩,
  ⟨4404732,4637441⟩,
  ⟨4404552,4637269⟩,
  ⟨4404372,4637098⟩,
  ⟨4404192,4636926⟩,
  ⟨4404012,4636754⟩,
  ⟨4403833,4636583⟩,
  ⟨4403653,4636411⟩,
  ⟨4403473,4636240⟩,
  ⟨4403293,4636068⟩,
  ⟨4403114,4635897⟩,
  ⟨4402934,4635726⟩,
  ⟨4402755,4635555⟩,
  ⟨4402576,4635384⟩,
  ⟨4402396,4635213⟩,
  ⟨4402217,4635042⟩,
  ⟨4402038,4634871⟩,
  ⟨4401859,4634700⟩,
  ⟨4401680,4634529⟩,
  ⟨4401501,4634358⟩,
  ⟨4401322,4634188⟩,
  ⟨4401143,4634017⟩,
  ⟨4400965,4633846⟩,
  ⟨4400786,4633676⟩,
  ⟨4400607,4633506⟩,
  ⟨4400429,4633335⟩,
  ⟨4400250,4633165⟩
]

theorem screenB541500Block02400_02432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02400 screenB541500Boundary02432 screenB541500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2400 screenB541500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02432_02464 : List CellEndpoint := [
  ⟨4400072,4632995⟩,
  ⟨4399893,4632825⟩,
  ⟨4399715,4632654⟩,
  ⟨4399537,4632484⟩,
  ⟨4399359,4632315⟩,
  ⟨4399181,4632145⟩,
  ⟨4399003,4631975⟩,
  ⟨4398825,4631805⟩,
  ⟨4398647,4631635⟩,
  ⟨4398469,4631466⟩,
  ⟨4398291,4631296⟩,
  ⟨4398114,4631127⟩,
  ⟨4397936,4630957⟩,
  ⟨4397758,4630788⟩,
  ⟨4397581,4630618⟩,
  ⟨4397404,4630449⟩,
  ⟨4397226,4630280⟩,
  ⟨4397049,4630111⟩,
  ⟨4396872,4629942⟩,
  ⟨4396695,4629773⟩,
  ⟨4396517,4629604⟩,
  ⟨4396340,4629435⟩,
  ⟨4396163,4629266⟩,
  ⟨4395987,4629097⟩,
  ⟨4395810,4628929⟩,
  ⟨4395633,4628760⟩,
  ⟨4395456,4628592⟩,
  ⟨4395280,4628423⟩,
  ⟨4395103,4628255⟩,
  ⟨4394927,4628086⟩,
  ⟨4394750,4627918⟩,
  ⟨4394574,4627750⟩
]

theorem screenB541500Block02432_02464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02432 screenB541500Boundary02464 screenB541500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2432 screenB541500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02464_02496 : List CellEndpoint := [
  ⟨4394398,4627581⟩,
  ⟨4394221,4627413⟩,
  ⟨4394045,4627245⟩,
  ⟨4393869,4627077⟩,
  ⟨4393693,4626909⟩,
  ⟨4393517,4626742⟩,
  ⟨4393341,4626574⟩,
  ⟨4393165,4626406⟩,
  ⟨4392989,4626238⟩,
  ⟨4392814,4626071⟩,
  ⟨4392638,4625903⟩,
  ⟨4392462,4625736⟩,
  ⟨4392287,4625568⟩,
  ⟨4392111,4625401⟩,
  ⟨4391936,4625233⟩,
  ⟨4391761,4625066⟩,
  ⟨4391585,4624899⟩,
  ⟨4391410,4624732⟩,
  ⟨4391235,4624565⟩,
  ⟨4391060,4624398⟩,
  ⟨4390885,4624231⟩,
  ⟨4390710,4624064⟩,
  ⟨4390535,4623897⟩,
  ⟨4390360,4623730⟩,
  ⟨4390186,4623564⟩,
  ⟨4390011,4623397⟩,
  ⟨4389836,4623231⟩,
  ⟨4389662,4623064⟩,
  ⟨4389487,4622898⟩,
  ⟨4389313,4622731⟩,
  ⟨4389138,4622565⟩,
  ⟨4388964,4622399⟩
]

theorem screenB541500Block02464_02496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02464 screenB541500Boundary02496 screenB541500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2464 screenB541500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02496_02528 : List CellEndpoint := [
  ⟨4388790,4622232⟩,
  ⟨4388616,4622066⟩,
  ⟨4388442,4621900⟩,
  ⟨4388267,4621734⟩,
  ⟨4388093,4621568⟩,
  ⟨4387920,4621402⟩,
  ⟨4387746,4621236⟩,
  ⟨4387572,4621071⟩,
  ⟨4387398,4620905⟩,
  ⟨4387224,4620739⟩,
  ⟨4387051,4620574⟩,
  ⟨4386877,4620408⟩,
  ⟨4386704,4620243⟩,
  ⟨4386530,4620077⟩,
  ⟨4386357,4619912⟩,
  ⟨4386184,4619747⟩,
  ⟨4386010,4619581⟩,
  ⟨4385837,4619416⟩,
  ⟨4385664,4619251⟩,
  ⟨4385491,4619086⟩,
  ⟨4385318,4618921⟩,
  ⟨4385145,4618756⟩,
  ⟨4384972,4618591⟩,
  ⟨4384800,4618426⟩,
  ⟨4384627,4618262⟩,
  ⟨4384454,4618097⟩,
  ⟨4384282,4617932⟩,
  ⟨4384109,4617768⟩,
  ⟨4383936,4617603⟩,
  ⟨4383764,4617439⟩,
  ⟨4383592,4617274⟩,
  ⟨4383419,4617110⟩
]

theorem screenB541500Block02496_02528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02496 screenB541500Boundary02528 screenB541500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2496 screenB541500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02528_02560 : List CellEndpoint := [
  ⟨4383247,4616946⟩,
  ⟨4383075,4616782⟩,
  ⟨4382903,4616617⟩,
  ⟨4382731,4616453⟩,
  ⟨4382559,4616289⟩,
  ⟨4382387,4616125⟩,
  ⟨4382215,4615961⟩,
  ⟨4382043,4615797⟩,
  ⟨4381871,4615634⟩,
  ⟨4381700,4615470⟩,
  ⟨4381528,4615306⟩,
  ⟨4381357,4615143⟩,
  ⟨4381185,4614979⟩,
  ⟨4381014,4614816⟩,
  ⟨4380842,4614652⟩,
  ⟨4380671,4614489⟩,
  ⟨4380500,4614325⟩,
  ⟨4380328,4614162⟩,
  ⟨4380157,4613999⟩,
  ⟨4379986,4613836⟩,
  ⟨4379815,4613673⟩,
  ⟨4379644,4613510⟩,
  ⟨4379473,4613347⟩,
  ⟨4379303,4613184⟩,
  ⟨4379132,4613021⟩,
  ⟨4378961,4612858⟩,
  ⟨4378790,4612695⟩,
  ⟨4378620,4612533⟩,
  ⟨4378449,4612370⟩,
  ⟨4378279,4612208⟩,
  ⟨4378108,4612045⟩,
  ⟨4377938,4611883⟩
]

theorem screenB541500Block02528_02560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02528 screenB541500Boundary02560 screenB541500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2528 screenB541500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02560_02592 : List CellEndpoint := [
  ⟨4377768,4611720⟩,
  ⟨4377598,4611558⟩,
  ⟨4377427,4611396⟩,
  ⟨4377257,4611233⟩,
  ⟨4377087,4611071⟩,
  ⟨4376917,4610909⟩,
  ⟨4376747,4610747⟩,
  ⟨4376578,4610585⟩,
  ⟨4376408,4610423⟩,
  ⟨4376238,4610261⟩,
  ⟨4376068,4610099⟩,
  ⟨4375899,4609938⟩,
  ⟨4375729,4609776⟩,
  ⟨4375560,4609614⟩,
  ⟨4375390,4609453⟩,
  ⟨4375221,4609291⟩,
  ⟨4375051,4609130⟩,
  ⟨4374882,4608968⟩,
  ⟨4374713,4608807⟩,
  ⟨4374544,4608646⟩,
  ⟨4374375,4608484⟩,
  ⟨4374206,4608323⟩,
  ⟨4374037,4608162⟩,
  ⟨4373868,4608001⟩,
  ⟨4373699,4607840⟩,
  ⟨4373530,4607679⟩,
  ⟨4373362,4607518⟩,
  ⟨4373193,4607357⟩,
  ⟨4373024,4607197⟩,
  ⟨4372856,4607036⟩,
  ⟨4372687,4606875⟩,
  ⟨4372519,4606715⟩
]

theorem screenB541500Block02560_02592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02560 screenB541500Boundary02592 screenB541500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2560 screenB541500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02592_02624 : List CellEndpoint := [
  ⟨4372350,4606554⟩,
  ⟨4372182,4606394⟩,
  ⟨4372014,4606233⟩,
  ⟨4371846,4606073⟩,
  ⟨4371677,4605912⟩,
  ⟨4371509,4605752⟩,
  ⟨4371341,4605592⟩,
  ⟨4371173,4605432⟩,
  ⟨4371006,4605272⟩,
  ⟨4370838,4605112⟩,
  ⟨4370670,4604952⟩,
  ⟨4370502,4604792⟩,
  ⟨4370335,4604632⟩,
  ⟨4370167,4604472⟩,
  ⟨4369999,4604312⟩,
  ⟨4369832,4604153⟩,
  ⟨4369664,4603993⟩,
  ⟨4369497,4603833⟩,
  ⟨4369330,4603674⟩,
  ⟨4369162,4603514⟩,
  ⟨4368995,4603355⟩,
  ⟨4368828,4603196⟩,
  ⟨4368661,4603036⟩,
  ⟨4368494,4602877⟩,
  ⟨4368327,4602718⟩,
  ⟨4368160,4602559⟩,
  ⟨4367993,4602400⟩,
  ⟨4367826,4602241⟩,
  ⟨4367660,4602082⟩,
  ⟨4367493,4601923⟩,
  ⟨4367326,4601764⟩,
  ⟨4367160,4601605⟩
]

theorem screenB541500Block02592_02624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02592 screenB541500Boundary02624 screenB541500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2592 screenB541500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02624_02656 : List CellEndpoint := [
  ⟨4366993,4601446⟩,
  ⟨4366827,4601288⟩,
  ⟨4366661,4601129⟩,
  ⟨4366494,4600970⟩,
  ⟨4366328,4600812⟩,
  ⟨4366162,4600653⟩,
  ⟨4365996,4600495⟩,
  ⟨4365829,4600336⟩,
  ⟨4365663,4600178⟩,
  ⟨4365497,4600020⟩,
  ⟨4365331,4599862⟩,
  ⟨4365166,4599704⟩,
  ⟨4365000,4599545⟩,
  ⟨4364834,4599387⟩,
  ⟨4364668,4599229⟩,
  ⟨4364503,4599072⟩,
  ⟨4364337,4598914⟩,
  ⟨4364172,4598756⟩,
  ⟨4364006,4598598⟩,
  ⟨4363841,4598440⟩,
  ⟨4363675,4598283⟩,
  ⟨4363510,4598125⟩,
  ⟨4363345,4597968⟩,
  ⟨4363180,4597810⟩,
  ⟨4363014,4597653⟩,
  ⟨4362849,4597495⟩,
  ⟨4362684,4597338⟩,
  ⟨4362519,4597181⟩,
  ⟨4362354,4597023⟩,
  ⟨4362190,4596866⟩,
  ⟨4362025,4596709⟩,
  ⟨4361860,4596552⟩
]

theorem screenB541500Block02624_02656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02624 screenB541500Boundary02656 screenB541500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2624 screenB541500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02656_02688 : List CellEndpoint := [
  ⟨4361695,4596395⟩,
  ⟨4361531,4596238⟩,
  ⟨4361366,4596081⟩,
  ⟨4361202,4595924⟩,
  ⟨4361037,4595768⟩,
  ⟨4360873,4595611⟩,
  ⟨4360708,4595454⟩,
  ⟨4360544,4595298⟩,
  ⟨4360380,4595141⟩,
  ⟨4360216,4594985⟩,
  ⟨4360052,4594828⟩,
  ⟨4359888,4594672⟩,
  ⟨4359723,4594515⟩,
  ⟨4359560,4594359⟩,
  ⟨4359396,4594203⟩,
  ⟨4359232,4594047⟩,
  ⟨4359068,4593890⟩,
  ⟨4358904,4593734⟩,
  ⟨4358741,4593578⟩,
  ⟨4358577,4593422⟩,
  ⟨4358413,4593266⟩,
  ⟨4358250,4593111⟩,
  ⟨4358086,4592955⟩,
  ⟨4357923,4592799⟩,
  ⟨4357760,4592643⟩,
  ⟨4357596,4592488⟩,
  ⟨4357433,4592332⟩,
  ⟨4357270,4592176⟩,
  ⟨4357107,4592021⟩,
  ⟨4356944,4591865⟩,
  ⟨4356781,4591710⟩,
  ⟨4356618,4591555⟩
]

theorem screenB541500Block02656_02688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02656 screenB541500Boundary02688 screenB541500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2656 screenB541500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02688_02720 : List CellEndpoint := [
  ⟨4356455,4591399⟩,
  ⟨4356292,4591244⟩,
  ⟨4356129,4591089⟩,
  ⟨4355967,4590934⟩,
  ⟨4355804,4590779⟩,
  ⟨4355641,4590624⟩,
  ⟨4355479,4590469⟩,
  ⟨4355316,4590314⟩,
  ⟨4355154,4590159⟩,
  ⟨4354991,4590004⟩,
  ⟨4354829,4589849⟩,
  ⟨4354667,4589695⟩,
  ⟨4354504,4589540⟩,
  ⟨4354342,4589385⟩,
  ⟨4354180,4589231⟩,
  ⟨4354018,4589076⟩,
  ⟨4353856,4588922⟩,
  ⟨4353694,4588768⟩,
  ⟨4353532,4588613⟩,
  ⟨4353370,4588459⟩,
  ⟨4353208,4588305⟩,
  ⟨4353047,4588151⟩,
  ⟨4352885,4587996⟩,
  ⟨4352723,4587842⟩,
  ⟨4352562,4587688⟩,
  ⟨4352400,4587534⟩,
  ⟨4352239,4587380⟩,
  ⟨4352077,4587227⟩,
  ⟨4351916,4587073⟩,
  ⟨4351754,4586919⟩,
  ⟨4351593,4586765⟩,
  ⟨4351432,4586612⟩
]

theorem screenB541500Block02688_02720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02688 screenB541500Boundary02720 screenB541500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2688 screenB541500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02720_02752 : List CellEndpoint := [
  ⟨4351271,4586458⟩,
  ⟨4351110,4586304⟩,
  ⟨4350949,4586151⟩,
  ⟨4350788,4585997⟩,
  ⟨4350627,4585844⟩,
  ⟨4350466,4585691⟩,
  ⟨4350305,4585537⟩,
  ⟨4350144,4585384⟩,
  ⟨4349983,4585231⟩,
  ⟨4349823,4585078⟩,
  ⟨4349662,4584925⟩,
  ⟨4349502,4584772⟩,
  ⟨4349341,4584619⟩,
  ⟨4349181,4584466⟩,
  ⟨4349020,4584313⟩,
  ⟨4348860,4584160⟩,
  ⟨4348700,4584007⟩,
  ⟨4348539,4583854⟩,
  ⟨4348379,4583702⟩,
  ⟨4348219,4583549⟩,
  ⟨4348059,4583396⟩,
  ⟨4347899,4583244⟩,
  ⟨4347739,4583091⟩,
  ⟨4347579,4582939⟩,
  ⟨4347419,4582787⟩,
  ⟨4347259,4582634⟩,
  ⟨4347099,4582482⟩,
  ⟨4346940,4582330⟩,
  ⟨4346780,4582178⟩,
  ⟨4346620,4582026⟩,
  ⟨4346461,4581873⟩,
  ⟨4346301,4581721⟩
]

theorem screenB541500Block02720_02752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02720 screenB541500Boundary02752 screenB541500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2720 screenB541500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02752_02784 : List CellEndpoint := [
  ⟨4346142,4581569⟩,
  ⟨4345982,4581418⟩,
  ⟨4345823,4581266⟩,
  ⟨4345664,4581114⟩,
  ⟨4345505,4580962⟩,
  ⟨4345345,4580810⟩,
  ⟨4345186,4580659⟩,
  ⟨4345027,4580507⟩,
  ⟨4344868,4580355⟩,
  ⟨4344709,4580204⟩,
  ⟨4344550,4580052⟩,
  ⟨4344391,4579901⟩,
  ⟨4344232,4579750⟩,
  ⟨4344074,4579598⟩,
  ⟨4343915,4579447⟩,
  ⟨4343756,4579296⟩,
  ⟨4343598,4579145⟩,
  ⟨4343439,4578994⟩,
  ⟨4343280,4578842⟩,
  ⟨4343122,4578691⟩,
  ⟨4342964,4578540⟩,
  ⟨4342805,4578390⟩,
  ⟨4342647,4578239⟩,
  ⟨4342489,4578088⟩,
  ⟨4342330,4577937⟩,
  ⟨4342172,4577786⟩,
  ⟨4342014,4577636⟩,
  ⟨4341856,4577485⟩,
  ⟨4341698,4577335⟩,
  ⟨4341540,4577184⟩,
  ⟨4341382,4577034⟩,
  ⟨4341224,4576883⟩
]

theorem screenB541500Block02752_02784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02752 screenB541500Boundary02784 screenB541500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2752 screenB541500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02784_02816 : List CellEndpoint := [
  ⟨4341067,4576733⟩,
  ⟨4340909,4576582⟩,
  ⟨4340751,4576432⟩,
  ⟨4340594,4576282⟩,
  ⟨4340436,4576132⟩,
  ⟨4340278,4575982⟩,
  ⟨4340121,4575832⟩,
  ⟨4339963,4575681⟩,
  ⟨4339806,4575531⟩,
  ⟨4339649,4575382⟩,
  ⟨4339491,4575232⟩,
  ⟨4339334,4575082⟩,
  ⟨4339177,4574932⟩,
  ⟨4339020,4574782⟩,
  ⟨4338863,4574633⟩,
  ⟨4338706,4574483⟩,
  ⟨4338549,4574333⟩,
  ⟨4338392,4574184⟩,
  ⟨4338235,4574034⟩,
  ⟨4338078,4573885⟩,
  ⟨4337921,4573736⟩,
  ⟨4337765,4573586⟩,
  ⟨4337608,4573437⟩,
  ⟨4337451,4573288⟩,
  ⟨4337295,4573138⟩,
  ⟨4337138,4572989⟩,
  ⟨4336982,4572840⟩,
  ⟨4336825,4572691⟩,
  ⟨4336669,4572542⟩,
  ⟨4336513,4572393⟩,
  ⟨4336356,4572244⟩,
  ⟨4336200,4572095⟩
]

theorem screenB541500Block02784_02816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02784 screenB541500Boundary02816 screenB541500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2784 screenB541500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02816_02848 : List CellEndpoint := [
  ⟨4336044,4571947⟩,
  ⟨4335888,4571798⟩,
  ⟨4335732,4571649⟩,
  ⟨4335576,4571501⟩,
  ⟨4335420,4571352⟩,
  ⟨4335264,4571203⟩,
  ⟨4335108,4571055⟩,
  ⟨4334952,4570906⟩,
  ⟨4334797,4570758⟩,
  ⟨4334641,4570610⟩,
  ⟨4334485,4570461⟩,
  ⟨4334330,4570313⟩,
  ⟨4334174,4570165⟩,
  ⟨4334018,4570017⟩,
  ⟨4333863,4569868⟩,
  ⟨4333708,4569720⟩,
  ⟨4333552,4569572⟩,
  ⟨4333397,4569424⟩,
  ⟨4333242,4569276⟩,
  ⟨4333086,4569128⟩,
  ⟨4332931,4568981⟩,
  ⟨4332776,4568833⟩,
  ⟨4332621,4568685⟩,
  ⟨4332466,4568537⟩,
  ⟨4332311,4568390⟩,
  ⟨4332156,4568242⟩,
  ⟨4332001,4568094⟩,
  ⟨4331846,4567947⟩,
  ⟨4331692,4567800⟩,
  ⟨4331537,4567652⟩,
  ⟨4331382,4567505⟩,
  ⟨4331228,4567357⟩
]

theorem screenB541500Block02816_02848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02816 screenB541500Boundary02848 screenB541500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2816 screenB541500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02848_02880 : List CellEndpoint := [
  ⟨4331073,4567210⟩,
  ⟨4330919,4567063⟩,
  ⟨4330764,4566916⟩,
  ⟨4330610,4566769⟩,
  ⟨4330455,4566621⟩,
  ⟨4330301,4566474⟩,
  ⟨4330147,4566327⟩,
  ⟨4329992,4566180⟩,
  ⟨4329838,4566034⟩,
  ⟨4329684,4565887⟩,
  ⟨4329530,4565740⟩,
  ⟨4329376,4565593⟩,
  ⟨4329222,4565446⟩,
  ⟨4329068,4565300⟩,
  ⟨4328914,4565153⟩,
  ⟨4328760,4565007⟩,
  ⟨4328606,4564860⟩,
  ⟨4328453,4564714⟩,
  ⟨4328299,4564567⟩,
  ⟨4328145,4564421⟩,
  ⟨4327992,4564274⟩,
  ⟨4327838,4564128⟩,
  ⟨4327685,4563982⟩,
  ⟨4327531,4563836⟩,
  ⟨4327378,4563690⟩,
  ⟨4327225,4563543⟩,
  ⟨4327071,4563397⟩,
  ⟨4326918,4563251⟩,
  ⟨4326765,4563105⟩,
  ⟨4326612,4562960⟩,
  ⟨4326458,4562814⟩,
  ⟨4326305,4562668⟩
]

theorem screenB541500Block02848_02880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02848 screenB541500Boundary02880 screenB541500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2848 screenB541500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02880_02912 : List CellEndpoint := [
  ⟨4326152,4562522⟩,
  ⟨4325999,4562376⟩,
  ⟨4325846,4562231⟩,
  ⟨4325694,4562085⟩,
  ⟨4325541,4561939⟩,
  ⟨4325388,4561794⟩,
  ⟨4325235,4561648⟩,
  ⟨4325083,4561503⟩,
  ⟨4324930,4561357⟩,
  ⟨4324777,4561212⟩,
  ⟨4324625,4561067⟩,
  ⟨4324472,4560922⟩,
  ⟨4324320,4560776⟩,
  ⟨4324167,4560631⟩,
  ⟨4324015,4560486⟩,
  ⟨4323863,4560341⟩,
  ⟨4323711,4560196⟩,
  ⟨4323558,4560051⟩,
  ⟨4323406,4559906⟩,
  ⟨4323254,4559761⟩,
  ⟨4323102,4559616⟩,
  ⟨4322950,4559471⟩,
  ⟨4322798,4559327⟩,
  ⟨4322646,4559182⟩,
  ⟨4322494,4559037⟩,
  ⟨4322342,4558893⟩,
  ⟨4322191,4558748⟩,
  ⟨4322039,4558603⟩,
  ⟨4321887,4558459⟩,
  ⟨4321736,4558314⟩,
  ⟨4321584,4558170⟩,
  ⟨4321433,4558026⟩
]

theorem screenB541500Block02880_02912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02880 screenB541500Boundary02912 screenB541500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2880 screenB541500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02912_02944 : List CellEndpoint := [
  ⟨4321281,4557881⟩,
  ⟨4321130,4557737⟩,
  ⟨4320978,4557593⟩,
  ⟨4320827,4557449⟩,
  ⟨4320676,4557305⟩,
  ⟨4320524,4557161⟩,
  ⟨4320373,4557016⟩,
  ⟨4320222,4556872⟩,
  ⟨4320071,4556729⟩,
  ⟨4319920,4556585⟩,
  ⟨4319769,4556441⟩,
  ⟨4319618,4556297⟩,
  ⟨4319467,4556153⟩,
  ⟨4319316,4556009⟩,
  ⟨4319165,4555866⟩,
  ⟨4319014,4555722⟩,
  ⟨4318864,4555579⟩,
  ⟨4318713,4555435⟩,
  ⟨4318562,4555292⟩,
  ⟨4318412,4555148⟩,
  ⟨4318261,4555005⟩,
  ⟨4318111,4554861⟩,
  ⟨4317960,4554718⟩,
  ⟨4317810,4554575⟩,
  ⟨4317659,4554431⟩,
  ⟨4317509,4554288⟩,
  ⟨4317359,4554145⟩,
  ⟨4317208,4554002⟩,
  ⟨4317058,4553859⟩,
  ⟨4316908,4553716⟩,
  ⟨4316758,4553573⟩,
  ⟨4316608,4553430⟩
]

theorem screenB541500Block02912_02944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02912 screenB541500Boundary02944 screenB541500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2912 screenB541500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02944_02976 : List CellEndpoint := [
  ⟨4316458,4553287⟩,
  ⟨4316308,4553144⟩,
  ⟨4316158,4553002⟩,
  ⟨4316008,4552859⟩,
  ⟨4315858,4552716⟩,
  ⟨4315709,4552573⟩,
  ⟨4315559,4552431⟩,
  ⟨4315409,4552288⟩,
  ⟨4315260,4552146⟩,
  ⟨4315110,4552003⟩,
  ⟨4314960,4551861⟩,
  ⟨4314811,4551718⟩,
  ⟨4314662,4551576⟩,
  ⟨4314512,4551434⟩,
  ⟨4314363,4551292⟩,
  ⟨4314213,4551149⟩,
  ⟨4314064,4551007⟩,
  ⟨4313915,4550865⟩,
  ⟨4313766,4550723⟩,
  ⟨4313617,4550581⟩,
  ⟨4313468,4550439⟩,
  ⟨4313319,4550297⟩,
  ⟨4313170,4550155⟩,
  ⟨4313021,4550013⟩,
  ⟨4312872,4549871⟩,
  ⟨4312723,4549730⟩,
  ⟨4312574,4549588⟩,
  ⟨4312425,4549446⟩,
  ⟨4312277,4549305⟩,
  ⟨4312128,4549163⟩,
  ⟨4311979,4549021⟩,
  ⟨4311831,4548880⟩
]

theorem screenB541500Block02944_02976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02944 screenB541500Boundary02976 screenB541500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2944 screenB541500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02976_03008 : List CellEndpoint := [
  ⟨4311682,4548738⟩,
  ⟨4311534,4548597⟩,
  ⟨4311385,4548456⟩,
  ⟨4311237,4548314⟩,
  ⟨4311088,4548173⟩,
  ⟨4310940,4548032⟩,
  ⟨4310792,4547891⟩,
  ⟨4310644,4547749⟩,
  ⟨4310495,4547608⟩,
  ⟨4310347,4547467⟩,
  ⟨4310199,4547326⟩,
  ⟨4310051,4547185⟩,
  ⟨4309903,4547044⟩,
  ⟨4309755,4546903⟩,
  ⟨4309607,4546762⟩,
  ⟨4309460,4546622⟩,
  ⟨4309312,4546481⟩,
  ⟨4309164,4546340⟩,
  ⟨4309016,4546199⟩,
  ⟨4308869,4546059⟩,
  ⟨4308721,4545918⟩,
  ⟨4308573,4545778⟩,
  ⟨4308426,4545637⟩,
  ⟨4308278,4545497⟩,
  ⟨4308131,4545356⟩,
  ⟨4307983,4545216⟩,
  ⟨4307836,4545075⟩,
  ⟨4307689,4544935⟩,
  ⟨4307541,4544795⟩,
  ⟨4307394,4544655⟩,
  ⟨4307247,4544514⟩,
  ⟨4307100,4544374⟩
]

theorem screenB541500Block02976_03008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02976 screenB541500Boundary03008 screenB541500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2976 screenB541500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03008_03040 : List CellEndpoint := [
  ⟨4306953,4544234⟩,
  ⟨4306806,4544094⟩,
  ⟨4306659,4543954⟩,
  ⟨4306512,4543814⟩,
  ⟨4306365,4543674⟩,
  ⟨4306218,4543534⟩,
  ⟨4306071,4543395⟩,
  ⟨4305924,4543255⟩,
  ⟨4305777,4543115⟩,
  ⟨4305631,4542975⟩,
  ⟨4305484,4542836⟩,
  ⟨4305337,4542696⟩,
  ⟨4305191,4542556⟩,
  ⟨4305044,4542417⟩,
  ⟨4304898,4542277⟩,
  ⟨4304751,4542138⟩,
  ⟨4304605,4541999⟩,
  ⟨4304459,4541859⟩,
  ⟨4304312,4541720⟩,
  ⟨4304166,4541581⟩,
  ⟨4304020,4541441⟩,
  ⟨4303874,4541302⟩,
  ⟨4303728,4541163⟩,
  ⟨4303581,4541024⟩,
  ⟨4303435,4540885⟩,
  ⟨4303289,4540746⟩,
  ⟨4303143,4540607⟩,
  ⟨4302997,4540468⟩,
  ⟨4302852,4540329⟩,
  ⟨4302706,4540190⟩,
  ⟨4302560,4540051⟩,
  ⟨4302414,4539912⟩
]

theorem screenB541500Block03008_03040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03008 screenB541500Boundary03040 screenB541500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3008 screenB541500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows03040_03072 : List CellEndpoint := [
  ⟨4302269,4539774⟩,
  ⟨4302123,4539635⟩,
  ⟨4301977,4539496⟩,
  ⟨4301832,4539358⟩,
  ⟨4301686,4539219⟩,
  ⟨4301541,4539081⟩,
  ⟨4301395,4538942⟩,
  ⟨4301250,4538804⟩,
  ⟨4301104,4538665⟩,
  ⟨4300959,4538527⟩,
  ⟨4300814,4538389⟩,
  ⟨4300669,4538250⟩,
  ⟨4300524,4538112⟩,
  ⟨4300378,4537974⟩,
  ⟨4300233,4537836⟩,
  ⟨4300088,4537698⟩,
  ⟨4299943,4537559⟩,
  ⟨4299798,4537421⟩,
  ⟨4299653,4537283⟩,
  ⟨4299508,4537145⟩,
  ⟨4299364,4537008⟩,
  ⟨4299219,4536870⟩,
  ⟨4299074,4536732⟩,
  ⟨4298929,4536594⟩,
  ⟨4298785,4536456⟩,
  ⟨4298640,4536319⟩,
  ⟨4298495,4536181⟩,
  ⟨4298351,4536043⟩,
  ⟨4298206,4535906⟩,
  ⟨4298062,4535768⟩,
  ⟨4297918,4535631⟩,
  ⟨4297773,4535493⟩
]

theorem screenB541500Block03040_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03040 screenB541500Boundary03072 screenB541500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 3040 screenB541500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02048_02112 : List CellEndpoint := screenB541500Rows02048_02080++screenB541500Rows02080_02112
theorem screenB541500Block02048_02112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary02112 screenB541500Rows02048_02112 :=
  screenB541500Block02048_02080.append screenB541500Block02080_02112

def screenB541500Rows02112_02176 : List CellEndpoint := screenB541500Rows02112_02144++screenB541500Rows02144_02176
theorem screenB541500Block02112_02176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02112 screenB541500Boundary02176 screenB541500Rows02112_02176 :=
  screenB541500Block02112_02144.append screenB541500Block02144_02176

def screenB541500Rows02048_02176 : List CellEndpoint := screenB541500Rows02048_02112++screenB541500Rows02112_02176
theorem screenB541500Block02048_02176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary02176 screenB541500Rows02048_02176 :=
  screenB541500Block02048_02112.append screenB541500Block02112_02176

def screenB541500Rows02176_02240 : List CellEndpoint := screenB541500Rows02176_02208++screenB541500Rows02208_02240
theorem screenB541500Block02176_02240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02176 screenB541500Boundary02240 screenB541500Rows02176_02240 :=
  screenB541500Block02176_02208.append screenB541500Block02208_02240

def screenB541500Rows02240_02304 : List CellEndpoint := screenB541500Rows02240_02272++screenB541500Rows02272_02304
theorem screenB541500Block02240_02304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02240 screenB541500Boundary02304 screenB541500Rows02240_02304 :=
  screenB541500Block02240_02272.append screenB541500Block02272_02304

def screenB541500Rows02176_02304 : List CellEndpoint := screenB541500Rows02176_02240++screenB541500Rows02240_02304
theorem screenB541500Block02176_02304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02176 screenB541500Boundary02304 screenB541500Rows02176_02304 :=
  screenB541500Block02176_02240.append screenB541500Block02240_02304

def screenB541500Rows02048_02304 : List CellEndpoint := screenB541500Rows02048_02176++screenB541500Rows02176_02304
theorem screenB541500Block02048_02304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary02304 screenB541500Rows02048_02304 :=
  screenB541500Block02048_02176.append screenB541500Block02176_02304

def screenB541500Rows02304_02368 : List CellEndpoint := screenB541500Rows02304_02336++screenB541500Rows02336_02368
theorem screenB541500Block02304_02368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02304 screenB541500Boundary02368 screenB541500Rows02304_02368 :=
  screenB541500Block02304_02336.append screenB541500Block02336_02368

def screenB541500Rows02368_02432 : List CellEndpoint := screenB541500Rows02368_02400++screenB541500Rows02400_02432
theorem screenB541500Block02368_02432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02368 screenB541500Boundary02432 screenB541500Rows02368_02432 :=
  screenB541500Block02368_02400.append screenB541500Block02400_02432

def screenB541500Rows02304_02432 : List CellEndpoint := screenB541500Rows02304_02368++screenB541500Rows02368_02432
theorem screenB541500Block02304_02432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02304 screenB541500Boundary02432 screenB541500Rows02304_02432 :=
  screenB541500Block02304_02368.append screenB541500Block02368_02432

def screenB541500Rows02432_02496 : List CellEndpoint := screenB541500Rows02432_02464++screenB541500Rows02464_02496
theorem screenB541500Block02432_02496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02432 screenB541500Boundary02496 screenB541500Rows02432_02496 :=
  screenB541500Block02432_02464.append screenB541500Block02464_02496

def screenB541500Rows02496_02560 : List CellEndpoint := screenB541500Rows02496_02528++screenB541500Rows02528_02560
theorem screenB541500Block02496_02560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02496 screenB541500Boundary02560 screenB541500Rows02496_02560 :=
  screenB541500Block02496_02528.append screenB541500Block02528_02560

def screenB541500Rows02432_02560 : List CellEndpoint := screenB541500Rows02432_02496++screenB541500Rows02496_02560
theorem screenB541500Block02432_02560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02432 screenB541500Boundary02560 screenB541500Rows02432_02560 :=
  screenB541500Block02432_02496.append screenB541500Block02496_02560

def screenB541500Rows02304_02560 : List CellEndpoint := screenB541500Rows02304_02432++screenB541500Rows02432_02560
theorem screenB541500Block02304_02560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02304 screenB541500Boundary02560 screenB541500Rows02304_02560 :=
  screenB541500Block02304_02432.append screenB541500Block02432_02560

def screenB541500Rows02048_02560 : List CellEndpoint := screenB541500Rows02048_02304++screenB541500Rows02304_02560
theorem screenB541500Block02048_02560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary02560 screenB541500Rows02048_02560 :=
  screenB541500Block02048_02304.append screenB541500Block02304_02560

def screenB541500Rows02560_02624 : List CellEndpoint := screenB541500Rows02560_02592++screenB541500Rows02592_02624
theorem screenB541500Block02560_02624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02560 screenB541500Boundary02624 screenB541500Rows02560_02624 :=
  screenB541500Block02560_02592.append screenB541500Block02592_02624

def screenB541500Rows02624_02688 : List CellEndpoint := screenB541500Rows02624_02656++screenB541500Rows02656_02688
theorem screenB541500Block02624_02688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02624 screenB541500Boundary02688 screenB541500Rows02624_02688 :=
  screenB541500Block02624_02656.append screenB541500Block02656_02688

def screenB541500Rows02560_02688 : List CellEndpoint := screenB541500Rows02560_02624++screenB541500Rows02624_02688
theorem screenB541500Block02560_02688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02560 screenB541500Boundary02688 screenB541500Rows02560_02688 :=
  screenB541500Block02560_02624.append screenB541500Block02624_02688

def screenB541500Rows02688_02752 : List CellEndpoint := screenB541500Rows02688_02720++screenB541500Rows02720_02752
theorem screenB541500Block02688_02752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02688 screenB541500Boundary02752 screenB541500Rows02688_02752 :=
  screenB541500Block02688_02720.append screenB541500Block02720_02752

def screenB541500Rows02752_02816 : List CellEndpoint := screenB541500Rows02752_02784++screenB541500Rows02784_02816
theorem screenB541500Block02752_02816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02752 screenB541500Boundary02816 screenB541500Rows02752_02816 :=
  screenB541500Block02752_02784.append screenB541500Block02784_02816

def screenB541500Rows02688_02816 : List CellEndpoint := screenB541500Rows02688_02752++screenB541500Rows02752_02816
theorem screenB541500Block02688_02816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02688 screenB541500Boundary02816 screenB541500Rows02688_02816 :=
  screenB541500Block02688_02752.append screenB541500Block02752_02816

def screenB541500Rows02560_02816 : List CellEndpoint := screenB541500Rows02560_02688++screenB541500Rows02688_02816
theorem screenB541500Block02560_02816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02560 screenB541500Boundary02816 screenB541500Rows02560_02816 :=
  screenB541500Block02560_02688.append screenB541500Block02688_02816

def screenB541500Rows02816_02880 : List CellEndpoint := screenB541500Rows02816_02848++screenB541500Rows02848_02880
theorem screenB541500Block02816_02880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02816 screenB541500Boundary02880 screenB541500Rows02816_02880 :=
  screenB541500Block02816_02848.append screenB541500Block02848_02880

def screenB541500Rows02880_02944 : List CellEndpoint := screenB541500Rows02880_02912++screenB541500Rows02912_02944
theorem screenB541500Block02880_02944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02880 screenB541500Boundary02944 screenB541500Rows02880_02944 :=
  screenB541500Block02880_02912.append screenB541500Block02912_02944

def screenB541500Rows02816_02944 : List CellEndpoint := screenB541500Rows02816_02880++screenB541500Rows02880_02944
theorem screenB541500Block02816_02944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02816 screenB541500Boundary02944 screenB541500Rows02816_02944 :=
  screenB541500Block02816_02880.append screenB541500Block02880_02944

def screenB541500Rows02944_03008 : List CellEndpoint := screenB541500Rows02944_02976++screenB541500Rows02976_03008
theorem screenB541500Block02944_03008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02944 screenB541500Boundary03008 screenB541500Rows02944_03008 :=
  screenB541500Block02944_02976.append screenB541500Block02976_03008

def screenB541500Rows03008_03072 : List CellEndpoint := screenB541500Rows03008_03040++screenB541500Rows03040_03072
theorem screenB541500Block03008_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary03008 screenB541500Boundary03072 screenB541500Rows03008_03072 :=
  screenB541500Block03008_03040.append screenB541500Block03040_03072

def screenB541500Rows02944_03072 : List CellEndpoint := screenB541500Rows02944_03008++screenB541500Rows03008_03072
theorem screenB541500Block02944_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02944 screenB541500Boundary03072 screenB541500Rows02944_03072 :=
  screenB541500Block02944_03008.append screenB541500Block03008_03072

def screenB541500Rows02816_03072 : List CellEndpoint := screenB541500Rows02816_02944++screenB541500Rows02944_03072
theorem screenB541500Block02816_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02816 screenB541500Boundary03072 screenB541500Rows02816_03072 :=
  screenB541500Block02816_02944.append screenB541500Block02944_03072

def screenB541500Rows02560_03072 : List CellEndpoint := screenB541500Rows02560_02816++screenB541500Rows02816_03072
theorem screenB541500Block02560_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02560 screenB541500Boundary03072 screenB541500Rows02560_03072 :=
  screenB541500Block02560_02816.append screenB541500Block02816_03072

def screenB541500Rows02048_03072 : List CellEndpoint := screenB541500Rows02048_02560++screenB541500Rows02560_03072
theorem screenB541500Block02048_03072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary03072 screenB541500Rows02048_03072 :=
  screenB541500Block02048_02560.append screenB541500Block02560_03072

end V8.RealModel.ScreenGrid
