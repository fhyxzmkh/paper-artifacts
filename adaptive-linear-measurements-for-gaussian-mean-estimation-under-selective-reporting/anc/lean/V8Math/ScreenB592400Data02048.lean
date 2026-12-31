import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows02048_02080 : List CellEndpoint := [
  ⟨4493369,4722074⟩,
  ⟨4493161,4721876⟩,
  ⟨4492954,4721678⟩,
  ⟨4492746,4721479⟩,
  ⟨4492539,4721281⟩,
  ⟨4492331,4721083⟩,
  ⟨4492124,4720885⟩,
  ⟨4491917,4720687⟩,
  ⟨4491710,4720489⟩,
  ⟨4491503,4720291⟩,
  ⟨4491296,4720093⟩,
  ⟨4491089,4719896⟩,
  ⟨4490883,4719698⟩,
  ⟨4490676,4719501⟩,
  ⟨4490469,4719303⟩,
  ⟨4490263,4719106⟩,
  ⟨4490057,4718909⟩,
  ⟨4489850,4718712⟩,
  ⟨4489644,4718515⟩,
  ⟨4489438,4718318⟩,
  ⟨4489232,4718121⟩,
  ⟨4489026,4717924⟩,
  ⟨4488821,4717728⟩,
  ⟨4488615,4717531⟩,
  ⟨4488409,4717334⟩,
  ⟨4488204,4717138⟩,
  ⟨4487998,4716942⟩,
  ⟨4487793,4716745⟩,
  ⟨4487588,4716549⟩,
  ⟨4487382,4716353⟩,
  ⟨4487177,4716157⟩,
  ⟨4486972,4715961⟩
]

theorem screenB592400Block02048_02080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary02080 screenB592400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2048 screenB592400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02080_02112 : List CellEndpoint := [
  ⟨4486768,4715766⟩,
  ⟨4486563,4715570⟩,
  ⟨4486358,4715374⟩,
  ⟨4486153,4715179⟩,
  ⟨4485949,4714983⟩,
  ⟨4485744,4714788⟩,
  ⟨4485540,4714593⟩,
  ⟨4485336,4714397⟩,
  ⟨4485132,4714202⟩,
  ⟨4484927,4714007⟩,
  ⟨4484723,4713812⟩,
  ⟨4484520,4713618⟩,
  ⟨4484316,4713423⟩,
  ⟨4484112,4713228⟩,
  ⟨4483908,4713034⟩,
  ⟨4483705,4712839⟩,
  ⟨4483501,4712645⟩,
  ⟨4483298,4712450⟩,
  ⟨4483095,4712256⟩,
  ⟨4482891,4712062⟩,
  ⟨4482688,4711868⟩,
  ⟨4482485,4711674⟩,
  ⟨4482282,4711480⟩,
  ⟨4482080,4711286⟩,
  ⟨4481877,4711092⟩,
  ⟨4481674,4710899⟩,
  ⟨4481472,4710705⟩,
  ⟨4481269,4710512⟩,
  ⟨4481067,4710318⟩,
  ⟨4480864,4710125⟩,
  ⟨4480662,4709932⟩,
  ⟨4480460,4709739⟩
]

theorem screenB592400Block02080_02112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02080 screenB592400Boundary02112 screenB592400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2080 screenB592400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02112_02144 : List CellEndpoint := [
  ⟨4480258,4709545⟩,
  ⟨4480056,4709352⟩,
  ⟨4479854,4709160⟩,
  ⟨4479652,4708967⟩,
  ⟨4479450,4708774⟩,
  ⟨4479249,4708581⟩,
  ⟨4479047,4708389⟩,
  ⟨4478846,4708196⟩,
  ⟨4478645,4708004⟩,
  ⟨4478443,4707812⟩,
  ⟨4478242,4707619⟩,
  ⟨4478041,4707427⟩,
  ⟨4477840,4707235⟩,
  ⟨4477639,4707043⟩,
  ⟨4477438,4706851⟩,
  ⟨4477237,4706660⟩,
  ⟨4477037,4706468⟩,
  ⟨4476836,4706276⟩,
  ⟨4476636,4706085⟩,
  ⟨4476435,4705893⟩,
  ⟨4476235,4705702⟩,
  ⟨4476035,4705510⟩,
  ⟨4475834,4705319⟩,
  ⟨4475634,4705128⟩,
  ⟨4475434,4704937⟩,
  ⟨4475234,4704746⟩,
  ⟨4475035,4704555⟩,
  ⟨4474835,4704364⟩,
  ⟨4474635,4704174⟩,
  ⟨4474436,4703983⟩,
  ⟨4474236,4703792⟩,
  ⟨4474037,4703602⟩
]

theorem screenB592400Block02112_02144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02112 screenB592400Boundary02144 screenB592400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2112 screenB592400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02144_02176 : List CellEndpoint := [
  ⟨4473838,4703411⟩,
  ⟨4473638,4703221⟩,
  ⟨4473439,4703031⟩,
  ⟨4473240,4702841⟩,
  ⟨4473041,4702651⟩,
  ⟨4472842,4702461⟩,
  ⟨4472643,4702271⟩,
  ⟨4472445,4702081⟩,
  ⟨4472246,4701891⟩,
  ⟨4472048,4701701⟩,
  ⟨4471849,4701512⟩,
  ⟨4471651,4701322⟩,
  ⟨4471452,4701133⟩,
  ⟨4471254,4700943⟩,
  ⟨4471056,4700754⟩,
  ⟨4470858,4700565⟩,
  ⟨4470660,4700376⟩,
  ⟨4470462,4700187⟩,
  ⟨4470264,4699998⟩,
  ⟨4470067,4699809⟩,
  ⟨4469869,4699620⟩,
  ⟨4469672,4699432⟩,
  ⟨4469474,4699243⟩,
  ⟨4469277,4699054⟩,
  ⟨4469079,4698866⟩,
  ⟨4468882,4698677⟩,
  ⟨4468685,4698489⟩,
  ⟨4468488,4698301⟩,
  ⟨4468291,4698113⟩,
  ⟨4468094,4697925⟩,
  ⟨4467897,4697737⟩,
  ⟨4467701,4697549⟩
]

theorem screenB592400Block02144_02176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02144 screenB592400Boundary02176 screenB592400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2144 screenB592400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02176_02208 : List CellEndpoint := [
  ⟨4467504,4697361⟩,
  ⟨4467307,4697173⟩,
  ⟨4467111,4696986⟩,
  ⟨4466915,4696798⟩,
  ⟨4466718,4696610⟩,
  ⟨4466522,4696423⟩,
  ⟨4466326,4696236⟩,
  ⟨4466130,4696048⟩,
  ⟨4465934,4695861⟩,
  ⟨4465738,4695674⟩,
  ⟨4465542,4695487⟩,
  ⟨4465346,4695300⟩,
  ⟨4465151,4695113⟩,
  ⟨4464955,4694926⟩,
  ⟨4464760,4694740⟩,
  ⟨4464564,4694553⟩,
  ⟨4464369,4694366⟩,
  ⟨4464174,4694180⟩,
  ⟨4463979,4693993⟩,
  ⟨4463784,4693807⟩,
  ⟨4463589,4693621⟩,
  ⟨4463394,4693435⟩,
  ⟨4463199,4693249⟩,
  ⟨4463004,4693063⟩,
  ⟨4462809,4692877⟩,
  ⟨4462615,4692691⟩,
  ⟨4462420,4692505⟩,
  ⟨4462226,4692319⟩,
  ⟨4462031,4692134⟩,
  ⟨4461837,4691948⟩,
  ⟨4461643,4691763⟩,
  ⟨4461449,4691577⟩
]

theorem screenB592400Block02176_02208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02176 screenB592400Boundary02208 screenB592400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2176 screenB592400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02208_02240 : List CellEndpoint := [
  ⟨4461255,4691392⟩,
  ⟨4461061,4691207⟩,
  ⟨4460867,4691021⟩,
  ⟨4460673,4690836⟩,
  ⟨4460479,4690651⟩,
  ⟨4460286,4690466⟩,
  ⟨4460092,4690281⟩,
  ⟨4459899,4690097⟩,
  ⟨4459705,4689912⟩,
  ⟨4459512,4689727⟩,
  ⟨4459319,4689543⟩,
  ⟨4459126,4689358⟩,
  ⟨4458933,4689174⟩,
  ⟨4458740,4688990⟩,
  ⟨4458547,4688805⟩,
  ⟨4458354,4688621⟩,
  ⟨4458161,4688437⟩,
  ⟨4457968,4688253⟩,
  ⟨4457776,4688069⟩,
  ⟨4457583,4687885⟩,
  ⟨4457391,4687701⟩,
  ⟨4457199,4687518⟩,
  ⟨4457006,4687334⟩,
  ⟨4456814,4687150⟩,
  ⟨4456622,4686967⟩,
  ⟨4456430,4686783⟩,
  ⟨4456238,4686600⟩,
  ⟨4456046,4686417⟩,
  ⟨4455854,4686234⟩,
  ⟨4455662,4686051⟩,
  ⟨4455471,4685868⟩,
  ⟨4455279,4685685⟩
]

theorem screenB592400Block02208_02240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02208 screenB592400Boundary02240 screenB592400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2208 screenB592400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02240_02272 : List CellEndpoint := [
  ⟨4455088,4685502⟩,
  ⟨4454896,4685319⟩,
  ⟨4454705,4685136⟩,
  ⟨4454514,4684953⟩,
  ⟨4454322,4684771⟩,
  ⟨4454131,4684588⟩,
  ⟨4453940,4684406⟩,
  ⟨4453749,4684223⟩,
  ⟨4453558,4684041⟩,
  ⟨4453368,4683859⟩,
  ⟨4453177,4683677⟩,
  ⟨4452986,4683495⟩,
  ⟨4452796,4683313⟩,
  ⟨4452605,4683131⟩,
  ⟨4452415,4682949⟩,
  ⟨4452224,4682767⟩,
  ⟨4452034,4682586⟩,
  ⟨4451844,4682404⟩,
  ⟨4451654,4682222⟩,
  ⟨4451464,4682041⟩,
  ⟨4451274,4681859⟩,
  ⟨4451084,4681678⟩,
  ⟨4450894,4681497⟩,
  ⟨4450704,4681316⟩,
  ⟨4450515,4681135⟩,
  ⟨4450325,4680954⟩,
  ⟨4450136,4680773⟩,
  ⟨4449946,4680592⟩,
  ⟨4449757,4680411⟩,
  ⟨4449568,4680230⟩,
  ⟨4449378,4680049⟩,
  ⟨4449189,4679869⟩
]

theorem screenB592400Block02240_02272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02240 screenB592400Boundary02272 screenB592400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2240 screenB592400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02272_02304 : List CellEndpoint := [
  ⟨4449000,4679688⟩,
  ⟨4448811,4679508⟩,
  ⟨4448622,4679327⟩,
  ⟨4448434,4679147⟩,
  ⟨4448245,4678967⟩,
  ⟨4448056,4678787⟩,
  ⟨4447868,4678607⟩,
  ⟨4447679,4678427⟩,
  ⟨4447491,4678247⟩,
  ⟨4447302,4678067⟩,
  ⟨4447114,4677887⟩,
  ⟨4446926,4677707⟩,
  ⟨4446738,4677528⟩,
  ⟨4446549,4677348⟩,
  ⟨4446361,4677169⟩,
  ⟨4446174,4676989⟩,
  ⟨4445986,4676810⟩,
  ⟨4445798,4676631⟩,
  ⟨4445610,4676451⟩,
  ⟨4445423,4676272⟩,
  ⟨4445235,4676093⟩,
  ⟨4445048,4675914⟩,
  ⟨4444860,4675735⟩,
  ⟨4444673,4675556⟩,
  ⟨4444486,4675378⟩,
  ⟨4444299,4675199⟩,
  ⟨4444111,4675020⟩,
  ⟨4443924,4674842⟩,
  ⟨4443737,4674663⟩,
  ⟨4443551,4674485⟩,
  ⟨4443364,4674306⟩,
  ⟨4443177,4674128⟩
]

theorem screenB592400Block02272_02304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02272 screenB592400Boundary02304 screenB592400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2272 screenB592400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02304_02336 : List CellEndpoint := [
  ⟨4442990,4673950⟩,
  ⟨4442804,4673772⟩,
  ⟨4442617,4673594⟩,
  ⟨4442431,4673416⟩,
  ⟨4442245,4673238⟩,
  ⟨4442058,4673060⟩,
  ⟨4441872,4672882⟩,
  ⟨4441686,4672704⟩,
  ⟨4441500,4672527⟩,
  ⟨4441314,4672349⟩,
  ⟨4441128,4672171⟩,
  ⟨4440942,4671994⟩,
  ⟨4440756,4671817⟩,
  ⟨4440571,4671639⟩,
  ⟨4440385,4671462⟩,
  ⟨4440199,4671285⟩,
  ⟨4440014,4671108⟩,
  ⟨4439829,4670931⟩,
  ⟨4439643,4670754⟩,
  ⟨4439458,4670577⟩,
  ⟨4439273,4670400⟩,
  ⟨4439088,4670224⟩,
  ⟨4438903,4670047⟩,
  ⟨4438718,4669870⟩,
  ⟨4438533,4669694⟩,
  ⟨4438348,4669517⟩,
  ⟨4438163,4669341⟩,
  ⟨4437978,4669165⟩,
  ⟨4437794,4668988⟩,
  ⟨4437609,4668812⟩,
  ⟨4437425,4668636⟩,
  ⟨4437240,4668460⟩
]

theorem screenB592400Block02304_02336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02304 screenB592400Boundary02336 screenB592400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2304 screenB592400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02336_02368 : List CellEndpoint := [
  ⟨4437056,4668284⟩,
  ⟨4436872,4668108⟩,
  ⟨4436688,4667932⟩,
  ⟨4436504,4667756⟩,
  ⟨4436320,4667581⟩,
  ⟨4436136,4667405⟩,
  ⟨4435952,4667230⟩,
  ⟨4435768,4667054⟩,
  ⟨4435584,4666879⟩,
  ⟨4435400,4666703⟩,
  ⟨4435217,4666528⟩,
  ⟨4435033,4666353⟩,
  ⟨4434850,4666178⟩,
  ⟨4434666,4666003⟩,
  ⟨4434483,4665828⟩,
  ⟨4434300,4665653⟩,
  ⟨4434117,4665478⟩,
  ⟨4433934,4665303⟩,
  ⟨4433751,4665128⟩,
  ⟨4433568,4664954⟩,
  ⟨4433385,4664779⟩,
  ⟨4433202,4664604⟩,
  ⟨4433019,4664430⟩,
  ⟨4432836,4664256⟩,
  ⟨4432654,4664081⟩,
  ⟨4432471,4663907⟩,
  ⟨4432289,4663733⟩,
  ⟨4432106,4663559⟩,
  ⟨4431924,4663385⟩,
  ⟨4431742,4663211⟩,
  ⟨4431560,4663037⟩,
  ⟨4431377,4662863⟩
]

theorem screenB592400Block02336_02368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02336 screenB592400Boundary02368 screenB592400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2336 screenB592400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02368_02400 : List CellEndpoint := [
  ⟨4431195,4662689⟩,
  ⟨4431013,4662515⟩,
  ⟨4430832,4662342⟩,
  ⟨4430650,4662168⟩,
  ⟨4430468,4661995⟩,
  ⟨4430286,4661821⟩,
  ⟨4430105,4661648⟩,
  ⟨4429923,4661474⟩,
  ⟨4429742,4661301⟩,
  ⟨4429560,4661128⟩,
  ⟨4429379,4660955⟩,
  ⟨4429197,4660782⟩,
  ⟨4429016,4660609⟩,
  ⟨4428835,4660436⟩,
  ⟨4428654,4660263⟩,
  ⟨4428473,4660090⟩,
  ⟨4428292,4659918⟩,
  ⟨4428111,4659745⟩,
  ⟨4427930,4659572⟩,
  ⟨4427750,4659400⟩,
  ⟨4427569,4659227⟩,
  ⟨4427388,4659055⟩,
  ⟨4427208,4658883⟩,
  ⟨4427027,4658710⟩,
  ⟨4426847,4658538⟩,
  ⟨4426667,4658366⟩,
  ⟨4426486,4658194⟩,
  ⟨4426306,4658022⟩,
  ⟨4426126,4657850⟩,
  ⟨4425946,4657678⟩,
  ⟨4425766,4657507⟩,
  ⟨4425586,4657335⟩
]

theorem screenB592400Block02368_02400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02368 screenB592400Boundary02400 screenB592400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2368 screenB592400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02400_02432 : List CellEndpoint := [
  ⟨4425406,4657163⟩,
  ⟨4425227,4656992⟩,
  ⟨4425047,4656820⟩,
  ⟨4424867,4656649⟩,
  ⟨4424688,4656477⟩,
  ⟨4424508,4656306⟩,
  ⟨4424329,4656135⟩,
  ⟨4424149,4655963⟩,
  ⟨4423970,4655792⟩,
  ⟨4423791,4655621⟩,
  ⟨4423612,4655450⟩,
  ⟨4423433,4655279⟩,
  ⟨4423254,4655108⟩,
  ⟨4423075,4654938⟩,
  ⟨4422896,4654767⟩,
  ⟨4422717,4654596⟩,
  ⟨4422538,4654426⟩,
  ⟨4422359,4654255⟩,
  ⟨4422181,4654084⟩,
  ⟨4422002,4653914⟩,
  ⟨4421824,4653744⟩,
  ⟨4421645,4653573⟩,
  ⟨4421467,4653403⟩,
  ⟨4421289,4653233⟩,
  ⟨4421111,4653063⟩,
  ⟨4420932,4652893⟩,
  ⟨4420754,4652723⟩,
  ⟨4420576,4652553⟩,
  ⟨4420398,4652383⟩,
  ⟨4420220,4652213⟩,
  ⟨4420043,4652044⟩,
  ⟨4419865,4651874⟩
]

theorem screenB592400Block02400_02432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02400 screenB592400Boundary02432 screenB592400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2400 screenB592400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02432_02464 : List CellEndpoint := [
  ⟨4419687,4651704⟩,
  ⟨4419510,4651535⟩,
  ⟨4419332,4651366⟩,
  ⟨4419155,4651196⟩,
  ⟨4418977,4651027⟩,
  ⟨4418800,4650858⟩,
  ⟨4418622,4650688⟩,
  ⟨4418445,4650519⟩,
  ⟨4418268,4650350⟩,
  ⟨4418091,4650181⟩,
  ⟨4417914,4650012⟩,
  ⟨4417737,4649843⟩,
  ⟨4417560,4649674⟩,
  ⟨4417383,4649506⟩,
  ⟨4417207,4649337⟩,
  ⟨4417030,4649168⟩,
  ⟨4416853,4649000⟩,
  ⟨4416677,4648831⟩,
  ⟨4416500,4648663⟩,
  ⟨4416324,4648495⟩,
  ⟨4416147,4648326⟩,
  ⟨4415971,4648158⟩,
  ⟨4415795,4647990⟩,
  ⟨4415619,4647822⟩,
  ⟨4415443,4647654⟩,
  ⟨4415266,4647486⟩,
  ⟨4415091,4647318⟩,
  ⟨4414915,4647150⟩,
  ⟨4414739,4646982⟩,
  ⟨4414563,4646814⟩,
  ⟨4414387,4646647⟩,
  ⟨4414212,4646479⟩
]

theorem screenB592400Block02432_02464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02432 screenB592400Boundary02464 screenB592400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2432 screenB592400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02464_02496 : List CellEndpoint := [
  ⟨4414036,4646311⟩,
  ⟨4413861,4646144⟩,
  ⟨4413685,4645976⟩,
  ⟨4413510,4645809⟩,
  ⟨4413334,4645642⟩,
  ⟨4413159,4645475⟩,
  ⟨4412984,4645307⟩,
  ⟨4412809,4645140⟩,
  ⟨4412634,4644973⟩,
  ⟨4412459,4644806⟩,
  ⟨4412284,4644639⟩,
  ⟨4412109,4644472⟩,
  ⟨4411934,4644306⟩,
  ⟨4411759,4644139⟩,
  ⟨4411585,4643972⟩,
  ⟨4411410,4643805⟩,
  ⟨4411235,4643639⟩,
  ⟨4411061,4643472⟩,
  ⟨4410887,4643306⟩,
  ⟨4410712,4643140⟩,
  ⟨4410538,4642973⟩,
  ⟨4410364,4642807⟩,
  ⟨4410189,4642641⟩,
  ⟨4410015,4642475⟩,
  ⟨4409841,4642309⟩,
  ⟨4409667,4642143⟩,
  ⟨4409493,4641977⟩,
  ⟨4409320,4641811⟩,
  ⟨4409146,4641645⟩,
  ⟨4408972,4641479⟩,
  ⟨4408798,4641313⟩,
  ⟨4408625,4641148⟩
]

theorem screenB592400Block02464_02496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02464 screenB592400Boundary02496 screenB592400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2464 screenB592400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02496_02528 : List CellEndpoint := [
  ⟨4408451,4640982⟩,
  ⟨4408278,4640817⟩,
  ⟨4408104,4640651⟩,
  ⟨4407931,4640486⟩,
  ⟨4407758,4640320⟩,
  ⟨4407585,4640155⟩,
  ⟨4407411,4639990⟩,
  ⟨4407238,4639825⟩,
  ⟨4407065,4639660⟩,
  ⟨4406892,4639495⟩,
  ⟨4406719,4639330⟩,
  ⟨4406547,4639165⟩,
  ⟨4406374,4639000⟩,
  ⟨4406201,4638835⟩,
  ⟨4406028,4638670⟩,
  ⟨4405856,4638506⟩,
  ⟨4405683,4638341⟩,
  ⟨4405511,4638176⟩,
  ⟨4405338,4638012⟩,
  ⟨4405166,4637848⟩,
  ⟨4404994,4637683⟩,
  ⟨4404822,4637519⟩,
  ⟨4404649,4637355⟩,
  ⟨4404477,4637190⟩,
  ⟨4404305,4637026⟩,
  ⟨4404133,4636862⟩,
  ⟨4403961,4636698⟩,
  ⟨4403790,4636534⟩,
  ⟨4403618,4636370⟩,
  ⟨4403446,4636206⟩,
  ⟨4403274,4636043⟩,
  ⟨4403103,4635879⟩
]

theorem screenB592400Block02496_02528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02496 screenB592400Boundary02528 screenB592400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2496 screenB592400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02528_02560 : List CellEndpoint := [
  ⟨4402931,4635715⟩,
  ⟨4402760,4635552⟩,
  ⟨4402588,4635388⟩,
  ⟨4402417,4635225⟩,
  ⟨4402246,4635061⟩,
  ⟨4402074,4634898⟩,
  ⟨4401903,4634735⟩,
  ⟨4401732,4634571⟩,
  ⟨4401561,4634408⟩,
  ⟨4401390,4634245⟩,
  ⟨4401219,4634082⟩,
  ⟨4401048,4633919⟩,
  ⟨4400878,4633756⟩,
  ⟨4400707,4633593⟩,
  ⟨4400536,4633430⟩,
  ⟨4400366,4633267⟩,
  ⟨4400195,4633105⟩,
  ⟨4400025,4632942⟩,
  ⟨4399854,4632780⟩,
  ⟨4399684,4632617⟩,
  ⟨4399513,4632454⟩,
  ⟨4399343,4632292⟩,
  ⟨4399173,4632130⟩,
  ⟨4399003,4631967⟩,
  ⟨4398833,4631805⟩,
  ⟨4398663,4631643⟩,
  ⟨4398493,4631481⟩,
  ⟨4398323,4631319⟩,
  ⟨4398153,4631157⟩,
  ⟨4397983,4630995⟩,
  ⟨4397814,4630833⟩,
  ⟨4397644,4630671⟩
]

theorem screenB592400Block02528_02560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02528 screenB592400Boundary02560 screenB592400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2528 screenB592400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02560_02592 : List CellEndpoint := [
  ⟨4397474,4630509⟩,
  ⟨4397305,4630348⟩,
  ⟨4397135,4630186⟩,
  ⟨4396966,4630024⟩,
  ⟨4396797,4629863⟩,
  ⟨4396627,4629701⟩,
  ⟨4396458,4629540⟩,
  ⟨4396289,4629378⟩,
  ⟨4396120,4629217⟩,
  ⟨4395951,4629056⟩,
  ⟨4395782,4628895⟩,
  ⟨4395613,4628733⟩,
  ⟨4395444,4628572⟩,
  ⟨4395275,4628411⟩,
  ⟨4395107,4628250⟩,
  ⟨4394938,4628089⟩,
  ⟨4394769,4627929⟩,
  ⟨4394601,4627768⟩,
  ⟨4394432,4627607⟩,
  ⟨4394264,4627446⟩,
  ⟨4394095,4627286⟩,
  ⟨4393927,4627125⟩,
  ⟨4393759,4626965⟩,
  ⟨4393590,4626804⟩,
  ⟨4393422,4626644⟩,
  ⟨4393254,4626483⟩,
  ⟨4393086,4626323⟩,
  ⟨4392918,4626163⟩,
  ⟨4392750,4626003⟩,
  ⟨4392582,4625843⟩,
  ⟨4392415,4625683⟩,
  ⟨4392247,4625523⟩
]

theorem screenB592400Block02560_02592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02560 screenB592400Boundary02592 screenB592400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2560 screenB592400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02592_02624 : List CellEndpoint := [
  ⟨4392079,4625363⟩,
  ⟨4391912,4625203⟩,
  ⟨4391744,4625043⟩,
  ⟨4391577,4624883⟩,
  ⟨4391409,4624723⟩,
  ⟨4391242,4624564⟩,
  ⟨4391074,4624404⟩,
  ⟨4390907,4624245⟩,
  ⟨4390740,4624085⟩,
  ⟨4390573,4623926⟩,
  ⟨4390406,4623766⟩,
  ⟨4390239,4623607⟩,
  ⟨4390072,4623448⟩,
  ⟨4389905,4623288⟩,
  ⟨4389738,4623129⟩,
  ⟨4389571,4622970⟩,
  ⟨4389404,4622811⟩,
  ⟨4389238,4622652⟩,
  ⟨4389071,4622493⟩,
  ⟨4388904,4622334⟩,
  ⟨4388738,4622175⟩,
  ⟨4388571,4622017⟩,
  ⟨4388405,4621858⟩,
  ⟨4388239,4621699⟩,
  ⟨4388072,4621541⟩,
  ⟨4387906,4621382⟩,
  ⟨4387740,4621224⟩,
  ⟨4387574,4621065⟩,
  ⟨4387408,4620907⟩,
  ⟨4387242,4620749⟩,
  ⟨4387076,4620590⟩,
  ⟨4386910,4620432⟩
]

theorem screenB592400Block02592_02624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02592 screenB592400Boundary02624 screenB592400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2592 screenB592400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02624_02656 : List CellEndpoint := [
  ⟨4386744,4620274⟩,
  ⟨4386578,4620116⟩,
  ⟨4386413,4619958⟩,
  ⟨4386247,4619800⟩,
  ⟨4386082,4619642⟩,
  ⟨4385916,4619484⟩,
  ⟨4385751,4619326⟩,
  ⟨4385585,4619168⟩,
  ⟨4385420,4619011⟩,
  ⟨4385254,4618853⟩,
  ⟨4385089,4618695⟩,
  ⟨4384924,4618538⟩,
  ⟨4384759,4618380⟩,
  ⟨4384594,4618223⟩,
  ⟨4384429,4618065⟩,
  ⟨4384264,4617908⟩,
  ⟨4384099,4617751⟩,
  ⟨4383934,4617594⟩,
  ⟨4383769,4617436⟩,
  ⟨4383605,4617279⟩,
  ⟨4383440,4617122⟩,
  ⟨4383275,4616965⟩,
  ⟨4383111,4616808⟩,
  ⟨4382946,4616651⟩,
  ⟨4382782,4616495⟩,
  ⟨4382617,4616338⟩,
  ⟨4382453,4616181⟩,
  ⟨4382289,4616024⟩,
  ⟨4382124,4615868⟩,
  ⟨4381960,4615711⟩,
  ⟨4381796,4615555⟩,
  ⟨4381632,4615398⟩
]

theorem screenB592400Block02624_02656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02624 screenB592400Boundary02656 screenB592400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2624 screenB592400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02656_02688 : List CellEndpoint := [
  ⟨4381468,4615242⟩,
  ⟨4381304,4615085⟩,
  ⟨4381140,4614929⟩,
  ⟨4380976,4614773⟩,
  ⟨4380813,4614617⟩,
  ⟨4380649,4614461⟩,
  ⟨4380485,4614304⟩,
  ⟨4380322,4614148⟩,
  ⟨4380158,4613992⟩,
  ⟨4379995,4613836⟩,
  ⟨4379831,4613681⟩,
  ⟨4379668,4613525⟩,
  ⟨4379504,4613369⟩,
  ⟨4379341,4613213⟩,
  ⟨4379178,4613058⟩,
  ⟨4379015,4612902⟩,
  ⟨4378852,4612747⟩,
  ⟨4378689,4612591⟩,
  ⟨4378526,4612436⟩,
  ⟨4378363,4612280⟩,
  ⟨4378200,4612125⟩,
  ⟨4378037,4611970⟩,
  ⟨4377874,4611814⟩,
  ⟨4377711,4611659⟩,
  ⟨4377549,4611504⟩,
  ⟨4377386,4611349⟩,
  ⟨4377224,4611194⟩,
  ⟨4377061,4611039⟩,
  ⟨4376899,4610884⟩,
  ⟨4376736,4610729⟩,
  ⟨4376574,4610574⟩,
  ⟨4376412,4610420⟩
]

theorem screenB592400Block02656_02688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02656 screenB592400Boundary02688 screenB592400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2656 screenB592400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02688_02720 : List CellEndpoint := [
  ⟨4376249,4610265⟩,
  ⟨4376087,4610110⟩,
  ⟨4375925,4609956⟩,
  ⟨4375763,4609801⟩,
  ⟨4375601,4609647⟩,
  ⟨4375439,4609492⟩,
  ⟨4375277,4609338⟩,
  ⟨4375115,4609184⟩,
  ⟨4374954,4609029⟩,
  ⟨4374792,4608875⟩,
  ⟨4374630,4608721⟩,
  ⟨4374468,4608567⟩,
  ⟨4374307,4608413⟩,
  ⟨4374145,4608259⟩,
  ⟨4373984,4608105⟩,
  ⟨4373822,4607951⟩,
  ⟨4373661,4607797⟩,
  ⟨4373500,4607643⟩,
  ⟨4373339,4607489⟩,
  ⟨4373177,4607336⟩,
  ⟨4373016,4607182⟩,
  ⟨4372855,4607028⟩,
  ⟨4372694,4606875⟩,
  ⟨4372533,4606721⟩,
  ⟨4372372,4606568⟩,
  ⟨4372211,4606414⟩,
  ⟨4372051,4606261⟩,
  ⟨4371890,4606108⟩,
  ⟨4371729,4605955⟩,
  ⟨4371568,4605801⟩,
  ⟨4371408,4605648⟩,
  ⟨4371247,4605495⟩
]

theorem screenB592400Block02688_02720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02688 screenB592400Boundary02720 screenB592400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2688 screenB592400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02720_02752 : List CellEndpoint := [
  ⟨4371087,4605342⟩,
  ⟨4370926,4605189⟩,
  ⟨4370766,4605036⟩,
  ⟨4370606,4604883⟩,
  ⟨4370445,4604731⟩,
  ⟨4370285,4604578⟩,
  ⟨4370125,4604425⟩,
  ⟨4369965,4604272⟩,
  ⟨4369805,4604120⟩,
  ⟨4369645,4603967⟩,
  ⟨4369485,4603815⟩,
  ⟨4369325,4603662⟩,
  ⟨4369165,4603510⟩,
  ⟨4369005,4603357⟩,
  ⟨4368845,4603205⟩,
  ⟨4368686,4603053⟩,
  ⟨4368526,4602901⟩,
  ⟨4368367,4602748⟩,
  ⟨4368207,4602596⟩,
  ⟨4368048,4602444⟩,
  ⟨4367888,4602292⟩,
  ⟨4367729,4602140⟩,
  ⟨4367569,4601988⟩,
  ⟨4367410,4601837⟩,
  ⟨4367251,4601685⟩,
  ⟨4367092,4601533⟩,
  ⟨4366933,4601381⟩,
  ⟨4366774,4601230⟩,
  ⟨4366615,4601078⟩,
  ⟨4366456,4600926⟩,
  ⟨4366297,4600775⟩,
  ⟨4366138,4600624⟩
]

theorem screenB592400Block02720_02752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02720 screenB592400Boundary02752 screenB592400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2720 screenB592400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02752_02784 : List CellEndpoint := [
  ⟨4365979,4600472⟩,
  ⟨4365820,4600321⟩,
  ⟨4365662,4600169⟩,
  ⟨4365503,4600018⟩,
  ⟨4365344,4599867⟩,
  ⟨4365186,4599716⟩,
  ⟨4365027,4599565⟩,
  ⟨4364869,4599414⟩,
  ⟨4364711,4599263⟩,
  ⟨4364552,4599112⟩,
  ⟨4364394,4598961⟩,
  ⟨4364236,4598810⟩,
  ⟨4364078,4598659⟩,
  ⟨4363919,4598509⟩,
  ⟨4363761,4598358⟩,
  ⟨4363603,4598207⟩,
  ⟨4363445,4598057⟩,
  ⟨4363287,4597906⟩,
  ⟨4363130,4597756⟩,
  ⟨4362972,4597605⟩,
  ⟨4362814,4597455⟩,
  ⟨4362656,4597304⟩,
  ⟨4362499,4597154⟩,
  ⟨4362341,4597004⟩,
  ⟨4362184,4596854⟩,
  ⟨4362026,4596703⟩,
  ⟨4361869,4596553⟩,
  ⟨4361711,4596403⟩,
  ⟨4361554,4596253⟩,
  ⟨4361397,4596103⟩,
  ⟨4361239,4595953⟩,
  ⟨4361082,4595804⟩
]

theorem screenB592400Block02752_02784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02752 screenB592400Boundary02784 screenB592400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2752 screenB592400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02784_02816 : List CellEndpoint := [
  ⟨4360925,4595654⟩,
  ⟨4360768,4595504⟩,
  ⟨4360611,4595354⟩,
  ⟨4360454,4595205⟩,
  ⟨4360297,4595055⟩,
  ⟨4360140,4594905⟩,
  ⟨4359983,4594756⟩,
  ⟨4359826,4594607⟩,
  ⟨4359670,4594457⟩,
  ⟨4359513,4594308⟩,
  ⟨4359356,4594158⟩,
  ⟨4359200,4594009⟩,
  ⟨4359043,4593860⟩,
  ⟨4358887,4593711⟩,
  ⟨4358730,4593562⟩,
  ⟨4358574,4593413⟩,
  ⟨4358418,4593264⟩,
  ⟨4358261,4593115⟩,
  ⟨4358105,4592966⟩,
  ⟨4357949,4592817⟩,
  ⟨4357793,4592668⟩,
  ⟨4357637,4592519⟩,
  ⟨4357481,4592370⟩,
  ⟨4357325,4592222⟩,
  ⟨4357169,4592073⟩,
  ⟨4357013,4591925⟩,
  ⟨4356857,4591776⟩,
  ⟨4356701,4591628⟩,
  ⟨4356546,4591479⟩,
  ⟨4356390,4591331⟩,
  ⟨4356234,4591182⟩,
  ⟨4356079,4591034⟩
]

theorem screenB592400Block02784_02816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02784 screenB592400Boundary02816 screenB592400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2784 screenB592400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02816_02848 : List CellEndpoint := [
  ⟨4355923,4590886⟩,
  ⟨4355768,4590738⟩,
  ⟨4355613,4590590⟩,
  ⟨4355457,4590441⟩,
  ⟨4355302,4590293⟩,
  ⟨4355147,4590145⟩,
  ⟨4354991,4589997⟩,
  ⟨4354836,4589850⟩,
  ⟨4354681,4589702⟩,
  ⟨4354526,4589554⟩,
  ⟨4354371,4589406⟩,
  ⟨4354216,4589258⟩,
  ⟨4354061,4589111⟩,
  ⟨4353906,4588963⟩,
  ⟨4353751,4588816⟩,
  ⟨4353597,4588668⟩,
  ⟨4353442,4588521⟩,
  ⟨4353287,4588373⟩,
  ⟨4353133,4588226⟩,
  ⟨4352978,4588078⟩,
  ⟨4352824,4587931⟩,
  ⟨4352669,4587784⟩,
  ⟨4352515,4587637⟩,
  ⟨4352360,4587490⟩,
  ⟨4352206,4587342⟩,
  ⟨4352052,4587195⟩,
  ⟨4351897,4587048⟩,
  ⟨4351743,4586901⟩,
  ⟨4351589,4586755⟩,
  ⟨4351435,4586608⟩,
  ⟨4351281,4586461⟩,
  ⟨4351127,4586314⟩
]

theorem screenB592400Block02816_02848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02816 screenB592400Boundary02848 screenB592400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2816 screenB592400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02848_02880 : List CellEndpoint := [
  ⟨4350973,4586167⟩,
  ⟨4350819,4586021⟩,
  ⟨4350665,4585874⟩,
  ⟨4350512,4585727⟩,
  ⟨4350358,4585581⟩,
  ⟨4350204,4585434⟩,
  ⟨4350051,4585288⟩,
  ⟨4349897,4585142⟩,
  ⟨4349743,4584995⟩,
  ⟨4349590,4584849⟩,
  ⟨4349437,4584703⟩,
  ⟨4349283,4584557⟩,
  ⟨4349130,4584410⟩,
  ⟨4348976,4584264⟩,
  ⟨4348823,4584118⟩,
  ⟨4348670,4583972⟩,
  ⟨4348517,4583826⟩,
  ⟨4348364,4583680⟩,
  ⟨4348211,4583535⟩,
  ⟨4348058,4583389⟩,
  ⟨4347905,4583243⟩,
  ⟨4347752,4583097⟩,
  ⟨4347599,4582951⟩,
  ⟨4347446,4582806⟩,
  ⟨4347293,4582660⟩,
  ⟨4347141,4582515⟩,
  ⟨4346988,4582369⟩,
  ⟨4346835,4582224⟩,
  ⟨4346683,4582078⟩,
  ⟨4346530,4581933⟩,
  ⟨4346378,4581788⟩,
  ⟨4346225,4581642⟩
]

theorem screenB592400Block02848_02880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02848 screenB592400Boundary02880 screenB592400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2848 screenB592400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02880_02912 : List CellEndpoint := [
  ⟨4346073,4581497⟩,
  ⟨4345921,4581352⟩,
  ⟨4345768,4581207⟩,
  ⟨4345616,4581062⟩,
  ⟨4345464,4580917⟩,
  ⟨4345312,4580772⟩,
  ⟨4345160,4580627⟩,
  ⟨4345008,4580482⟩,
  ⟨4344856,4580337⟩,
  ⟨4344704,4580192⟩,
  ⟨4344552,4580047⟩,
  ⟨4344400,4579903⟩,
  ⟨4344248,4579758⟩,
  ⟨4344097,4579613⟩,
  ⟨4343945,4579469⟩,
  ⟨4343793,4579324⟩,
  ⟨4343642,4579180⟩,
  ⟨4343490,4579035⟩,
  ⟨4343338,4578891⟩,
  ⟨4343187,4578747⟩,
  ⟨4343036,4578602⟩,
  ⟨4342884,4578458⟩,
  ⟨4342733,4578314⟩,
  ⟨4342582,4578170⟩,
  ⟨4342430,4578026⟩,
  ⟨4342279,4577882⟩,
  ⟨4342128,4577738⟩,
  ⟨4341977,4577594⟩,
  ⟨4341826,4577450⟩,
  ⟨4341675,4577306⟩,
  ⟨4341524,4577162⟩,
  ⟨4341373,4577018⟩
]

theorem screenB592400Block02880_02912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02880 screenB592400Boundary02912 screenB592400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2880 screenB592400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02912_02944 : List CellEndpoint := [
  ⟨4341222,4576874⟩,
  ⟨4341071,4576731⟩,
  ⟨4340921,4576587⟩,
  ⟨4340770,4576443⟩,
  ⟨4340619,4576300⟩,
  ⟨4340469,4576156⟩,
  ⟨4340318,4576013⟩,
  ⟨4340167,4575869⟩,
  ⟨4340017,4575726⟩,
  ⟨4339867,4575582⟩,
  ⟨4339716,4575439⟩,
  ⟨4339566,4575296⟩,
  ⟨4339416,4575153⟩,
  ⟨4339265,4575009⟩,
  ⟨4339115,4574866⟩,
  ⟨4338965,4574723⟩,
  ⟨4338815,4574580⟩,
  ⟨4338665,4574437⟩,
  ⟨4338515,4574294⟩,
  ⟨4338365,4574151⟩,
  ⟨4338215,4574009⟩,
  ⟨4338065,4573866⟩,
  ⟨4337915,4573723⟩,
  ⟨4337765,4573580⟩,
  ⟨4337616,4573438⟩,
  ⟨4337466,4573295⟩,
  ⟨4337316,4573152⟩,
  ⟨4337167,4573010⟩,
  ⟨4337017,4572867⟩,
  ⟨4336868,4572725⟩,
  ⟨4336718,4572582⟩,
  ⟨4336569,4572440⟩
]

theorem screenB592400Block02912_02944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02912 screenB592400Boundary02944 screenB592400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2912 screenB592400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02944_02976 : List CellEndpoint := [
  ⟨4336419,4572298⟩,
  ⟨4336270,4572155⟩,
  ⟨4336121,4572013⟩,
  ⟨4335972,4571871⟩,
  ⟨4335822,4571729⟩,
  ⟨4335673,4571587⟩,
  ⟨4335524,4571445⟩,
  ⟨4335375,4571303⟩,
  ⟨4335226,4571161⟩,
  ⟨4335077,4571019⟩,
  ⟨4334928,4570877⟩,
  ⟨4334779,4570735⟩,
  ⟨4334631,4570593⟩,
  ⟨4334482,4570451⟩,
  ⟨4334333,4570310⟩,
  ⟨4334184,4570168⟩,
  ⟨4334036,4570026⟩,
  ⟨4333887,4569885⟩,
  ⟨4333739,4569743⟩,
  ⟨4333590,4569602⟩,
  ⟨4333442,4569460⟩,
  ⟨4333293,4569319⟩,
  ⟨4333145,4569178⟩,
  ⟨4332997,4569036⟩,
  ⟨4332848,4568895⟩,
  ⟨4332700,4568754⟩,
  ⟨4332552,4568613⟩,
  ⟨4332404,4568471⟩,
  ⟨4332256,4568330⟩,
  ⟨4332108,4568189⟩,
  ⟨4331960,4568048⟩,
  ⟨4331812,4567907⟩
]

theorem screenB592400Block02944_02976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02944 screenB592400Boundary02976 screenB592400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2944 screenB592400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02976_03008 : List CellEndpoint := [
  ⟨4331664,4567766⟩,
  ⟨4331516,4567625⟩,
  ⟨4331368,4567485⟩,
  ⟨4331220,4567344⟩,
  ⟨4331073,4567203⟩,
  ⟨4330925,4567062⟩,
  ⟨4330777,4566922⟩,
  ⟨4330630,4566781⟩,
  ⟨4330482,4566641⟩,
  ⟨4330335,4566500⟩,
  ⟨4330187,4566359⟩,
  ⟨4330040,4566219⟩,
  ⟨4329892,4566079⟩,
  ⟨4329745,4565938⟩,
  ⟨4329598,4565798⟩,
  ⟨4329450,4565658⟩,
  ⟨4329303,4565517⟩,
  ⟨4329156,4565377⟩,
  ⟨4329009,4565237⟩,
  ⟨4328862,4565097⟩,
  ⟨4328715,4564957⟩,
  ⟨4328568,4564817⟩,
  ⟨4328421,4564677⟩,
  ⟨4328274,4564537⟩,
  ⟨4328127,4564397⟩,
  ⟨4327980,4564257⟩,
  ⟨4327834,4564117⟩,
  ⟨4327687,4563978⟩,
  ⟨4327540,4563838⟩,
  ⟨4327394,4563698⟩,
  ⟨4327247,4563559⟩,
  ⟨4327101,4563419⟩
]

theorem screenB592400Block02976_03008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02976 screenB592400Boundary03008 screenB592400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2976 screenB592400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03008_03040 : List CellEndpoint := [
  ⟨4326954,4563279⟩,
  ⟨4326808,4563140⟩,
  ⟨4326661,4563000⟩,
  ⟨4326515,4562861⟩,
  ⟨4326369,4562722⟩,
  ⟨4326222,4562582⟩,
  ⟨4326076,4562443⟩,
  ⟨4325930,4562304⟩,
  ⟨4325784,4562165⟩,
  ⟨4325638,4562025⟩,
  ⟨4325492,4561886⟩,
  ⟨4325346,4561747⟩,
  ⟨4325200,4561608⟩,
  ⟨4325054,4561469⟩,
  ⟨4324908,4561330⟩,
  ⟨4324762,4561191⟩,
  ⟨4324616,4561052⟩,
  ⟨4324471,4560914⟩,
  ⟨4324325,4560775⟩,
  ⟨4324179,4560636⟩,
  ⟨4324034,4560497⟩,
  ⟨4323888,4560359⟩,
  ⟨4323743,4560220⟩,
  ⟨4323597,4560081⟩,
  ⟨4323452,4559943⟩,
  ⟨4323306,4559804⟩,
  ⟨4323161,4559666⟩,
  ⟨4323016,4559527⟩,
  ⟨4322870,4559389⟩,
  ⟨4322725,4559251⟩,
  ⟨4322580,4559112⟩,
  ⟨4322435,4558974⟩
]

theorem screenB592400Block03008_03040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03008 screenB592400Boundary03040 screenB592400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3008 screenB592400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03040_03072 : List CellEndpoint := [
  ⟨4322290,4558836⟩,
  ⟨4322145,4558698⟩,
  ⟨4322000,4558560⟩,
  ⟨4321855,4558422⟩,
  ⟨4321710,4558284⟩,
  ⟨4321565,4558146⟩,
  ⟨4321420,4558008⟩,
  ⟨4321275,4557870⟩,
  ⟨4321131,4557732⟩,
  ⟨4320986,4557594⟩,
  ⟨4320841,4557456⟩,
  ⟨4320697,4557318⟩,
  ⟨4320552,4557181⟩,
  ⟨4320408,4557043⟩,
  ⟨4320263,4556905⟩,
  ⟨4320119,4556768⟩,
  ⟨4319974,4556630⟩,
  ⟨4319830,4556493⟩,
  ⟨4319686,4556355⟩,
  ⟨4319541,4556218⟩,
  ⟨4319397,4556081⟩,
  ⟨4319253,4555943⟩,
  ⟨4319109,4555806⟩,
  ⟨4318965,4555669⟩,
  ⟨4318821,4555531⟩,
  ⟨4318677,4555394⟩,
  ⟨4318533,4555257⟩,
  ⟨4318389,4555120⟩,
  ⟨4318245,4554983⟩,
  ⟨4318101,4554846⟩,
  ⟨4317957,4554709⟩,
  ⟨4317814,4554572⟩
]

theorem screenB592400Block03040_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03040 screenB592400Boundary03072 screenB592400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3040 screenB592400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02048_02112 : List CellEndpoint := screenB592400Rows02048_02080++screenB592400Rows02080_02112
theorem screenB592400Block02048_02112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary02112 screenB592400Rows02048_02112 :=
  screenB592400Block02048_02080.append screenB592400Block02080_02112

def screenB592400Rows02112_02176 : List CellEndpoint := screenB592400Rows02112_02144++screenB592400Rows02144_02176
theorem screenB592400Block02112_02176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02112 screenB592400Boundary02176 screenB592400Rows02112_02176 :=
  screenB592400Block02112_02144.append screenB592400Block02144_02176

def screenB592400Rows02048_02176 : List CellEndpoint := screenB592400Rows02048_02112++screenB592400Rows02112_02176
theorem screenB592400Block02048_02176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary02176 screenB592400Rows02048_02176 :=
  screenB592400Block02048_02112.append screenB592400Block02112_02176

def screenB592400Rows02176_02240 : List CellEndpoint := screenB592400Rows02176_02208++screenB592400Rows02208_02240
theorem screenB592400Block02176_02240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02176 screenB592400Boundary02240 screenB592400Rows02176_02240 :=
  screenB592400Block02176_02208.append screenB592400Block02208_02240

def screenB592400Rows02240_02304 : List CellEndpoint := screenB592400Rows02240_02272++screenB592400Rows02272_02304
theorem screenB592400Block02240_02304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02240 screenB592400Boundary02304 screenB592400Rows02240_02304 :=
  screenB592400Block02240_02272.append screenB592400Block02272_02304

def screenB592400Rows02176_02304 : List CellEndpoint := screenB592400Rows02176_02240++screenB592400Rows02240_02304
theorem screenB592400Block02176_02304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02176 screenB592400Boundary02304 screenB592400Rows02176_02304 :=
  screenB592400Block02176_02240.append screenB592400Block02240_02304

def screenB592400Rows02048_02304 : List CellEndpoint := screenB592400Rows02048_02176++screenB592400Rows02176_02304
theorem screenB592400Block02048_02304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary02304 screenB592400Rows02048_02304 :=
  screenB592400Block02048_02176.append screenB592400Block02176_02304

def screenB592400Rows02304_02368 : List CellEndpoint := screenB592400Rows02304_02336++screenB592400Rows02336_02368
theorem screenB592400Block02304_02368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02304 screenB592400Boundary02368 screenB592400Rows02304_02368 :=
  screenB592400Block02304_02336.append screenB592400Block02336_02368

def screenB592400Rows02368_02432 : List CellEndpoint := screenB592400Rows02368_02400++screenB592400Rows02400_02432
theorem screenB592400Block02368_02432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02368 screenB592400Boundary02432 screenB592400Rows02368_02432 :=
  screenB592400Block02368_02400.append screenB592400Block02400_02432

def screenB592400Rows02304_02432 : List CellEndpoint := screenB592400Rows02304_02368++screenB592400Rows02368_02432
theorem screenB592400Block02304_02432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02304 screenB592400Boundary02432 screenB592400Rows02304_02432 :=
  screenB592400Block02304_02368.append screenB592400Block02368_02432

def screenB592400Rows02432_02496 : List CellEndpoint := screenB592400Rows02432_02464++screenB592400Rows02464_02496
theorem screenB592400Block02432_02496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02432 screenB592400Boundary02496 screenB592400Rows02432_02496 :=
  screenB592400Block02432_02464.append screenB592400Block02464_02496

def screenB592400Rows02496_02560 : List CellEndpoint := screenB592400Rows02496_02528++screenB592400Rows02528_02560
theorem screenB592400Block02496_02560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02496 screenB592400Boundary02560 screenB592400Rows02496_02560 :=
  screenB592400Block02496_02528.append screenB592400Block02528_02560

def screenB592400Rows02432_02560 : List CellEndpoint := screenB592400Rows02432_02496++screenB592400Rows02496_02560
theorem screenB592400Block02432_02560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02432 screenB592400Boundary02560 screenB592400Rows02432_02560 :=
  screenB592400Block02432_02496.append screenB592400Block02496_02560

def screenB592400Rows02304_02560 : List CellEndpoint := screenB592400Rows02304_02432++screenB592400Rows02432_02560
theorem screenB592400Block02304_02560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02304 screenB592400Boundary02560 screenB592400Rows02304_02560 :=
  screenB592400Block02304_02432.append screenB592400Block02432_02560

def screenB592400Rows02048_02560 : List CellEndpoint := screenB592400Rows02048_02304++screenB592400Rows02304_02560
theorem screenB592400Block02048_02560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary02560 screenB592400Rows02048_02560 :=
  screenB592400Block02048_02304.append screenB592400Block02304_02560

def screenB592400Rows02560_02624 : List CellEndpoint := screenB592400Rows02560_02592++screenB592400Rows02592_02624
theorem screenB592400Block02560_02624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02560 screenB592400Boundary02624 screenB592400Rows02560_02624 :=
  screenB592400Block02560_02592.append screenB592400Block02592_02624

def screenB592400Rows02624_02688 : List CellEndpoint := screenB592400Rows02624_02656++screenB592400Rows02656_02688
theorem screenB592400Block02624_02688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02624 screenB592400Boundary02688 screenB592400Rows02624_02688 :=
  screenB592400Block02624_02656.append screenB592400Block02656_02688

def screenB592400Rows02560_02688 : List CellEndpoint := screenB592400Rows02560_02624++screenB592400Rows02624_02688
theorem screenB592400Block02560_02688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02560 screenB592400Boundary02688 screenB592400Rows02560_02688 :=
  screenB592400Block02560_02624.append screenB592400Block02624_02688

def screenB592400Rows02688_02752 : List CellEndpoint := screenB592400Rows02688_02720++screenB592400Rows02720_02752
theorem screenB592400Block02688_02752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02688 screenB592400Boundary02752 screenB592400Rows02688_02752 :=
  screenB592400Block02688_02720.append screenB592400Block02720_02752

def screenB592400Rows02752_02816 : List CellEndpoint := screenB592400Rows02752_02784++screenB592400Rows02784_02816
theorem screenB592400Block02752_02816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02752 screenB592400Boundary02816 screenB592400Rows02752_02816 :=
  screenB592400Block02752_02784.append screenB592400Block02784_02816

def screenB592400Rows02688_02816 : List CellEndpoint := screenB592400Rows02688_02752++screenB592400Rows02752_02816
theorem screenB592400Block02688_02816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02688 screenB592400Boundary02816 screenB592400Rows02688_02816 :=
  screenB592400Block02688_02752.append screenB592400Block02752_02816

def screenB592400Rows02560_02816 : List CellEndpoint := screenB592400Rows02560_02688++screenB592400Rows02688_02816
theorem screenB592400Block02560_02816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02560 screenB592400Boundary02816 screenB592400Rows02560_02816 :=
  screenB592400Block02560_02688.append screenB592400Block02688_02816

def screenB592400Rows02816_02880 : List CellEndpoint := screenB592400Rows02816_02848++screenB592400Rows02848_02880
theorem screenB592400Block02816_02880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02816 screenB592400Boundary02880 screenB592400Rows02816_02880 :=
  screenB592400Block02816_02848.append screenB592400Block02848_02880

def screenB592400Rows02880_02944 : List CellEndpoint := screenB592400Rows02880_02912++screenB592400Rows02912_02944
theorem screenB592400Block02880_02944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02880 screenB592400Boundary02944 screenB592400Rows02880_02944 :=
  screenB592400Block02880_02912.append screenB592400Block02912_02944

def screenB592400Rows02816_02944 : List CellEndpoint := screenB592400Rows02816_02880++screenB592400Rows02880_02944
theorem screenB592400Block02816_02944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02816 screenB592400Boundary02944 screenB592400Rows02816_02944 :=
  screenB592400Block02816_02880.append screenB592400Block02880_02944

def screenB592400Rows02944_03008 : List CellEndpoint := screenB592400Rows02944_02976++screenB592400Rows02976_03008
theorem screenB592400Block02944_03008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02944 screenB592400Boundary03008 screenB592400Rows02944_03008 :=
  screenB592400Block02944_02976.append screenB592400Block02976_03008

def screenB592400Rows03008_03072 : List CellEndpoint := screenB592400Rows03008_03040++screenB592400Rows03040_03072
theorem screenB592400Block03008_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03008 screenB592400Boundary03072 screenB592400Rows03008_03072 :=
  screenB592400Block03008_03040.append screenB592400Block03040_03072

def screenB592400Rows02944_03072 : List CellEndpoint := screenB592400Rows02944_03008++screenB592400Rows03008_03072
theorem screenB592400Block02944_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02944 screenB592400Boundary03072 screenB592400Rows02944_03072 :=
  screenB592400Block02944_03008.append screenB592400Block03008_03072

def screenB592400Rows02816_03072 : List CellEndpoint := screenB592400Rows02816_02944++screenB592400Rows02944_03072
theorem screenB592400Block02816_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02816 screenB592400Boundary03072 screenB592400Rows02816_03072 :=
  screenB592400Block02816_02944.append screenB592400Block02944_03072

def screenB592400Rows02560_03072 : List CellEndpoint := screenB592400Rows02560_02816++screenB592400Rows02816_03072
theorem screenB592400Block02560_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02560 screenB592400Boundary03072 screenB592400Rows02560_03072 :=
  screenB592400Block02560_02816.append screenB592400Block02816_03072

def screenB592400Rows02048_03072 : List CellEndpoint := screenB592400Rows02048_02560++screenB592400Rows02560_03072
theorem screenB592400Block02048_03072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary03072 screenB592400Rows02048_03072 :=
  screenB592400Block02048_02560.append screenB592400Block02560_03072

end V8.RealModel.ScreenGrid
