import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows02048_02080 : List CellEndpoint := [
  ⟨4490719,4719543⟩,
  ⟨4490511,4719344⟩,
  ⟨4490303,4719146⟩,
  ⟨4490096,4718947⟩,
  ⟨4489888,4718749⟩,
  ⟨4489680,4718551⟩,
  ⟨4489473,4718352⟩,
  ⟨4489266,4718154⟩,
  ⟨4489059,4717956⟩,
  ⟨4488852,4717758⟩,
  ⟨4488645,4717561⟩,
  ⟨4488438,4717363⟩,
  ⟨4488231,4717165⟩,
  ⟨4488024,4716968⟩,
  ⟨4487817,4716770⟩,
  ⟨4487611,4716573⟩,
  ⟨4487404,4716375⟩,
  ⟨4487198,4716178⟩,
  ⟨4486992,4715981⟩,
  ⟨4486786,4715784⟩,
  ⟨4486580,4715587⟩,
  ⟨4486374,4715390⟩,
  ⟨4486168,4715194⟩,
  ⟨4485962,4714997⟩,
  ⟨4485756,4714800⟩,
  ⟨4485550,4714604⟩,
  ⟨4485345,4714407⟩,
  ⟨4485139,4714211⟩,
  ⟨4484934,4714015⟩,
  ⟨4484729,4713819⟩,
  ⟨4484524,4713623⟩,
  ⟨4484318,4713427⟩
]

theorem screenB585100Block02048_02080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary02080 screenB585100Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2048 screenB585100Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02080_02112 : List CellEndpoint := [
  ⟨4484113,4713231⟩,
  ⟨4483909,4713035⟩,
  ⟨4483704,4712839⟩,
  ⟨4483499,4712644⟩,
  ⟨4483294,4712448⟩,
  ⟨4483090,4712253⟩,
  ⟨4482885,4712057⟩,
  ⟨4482681,4711862⟩,
  ⟨4482477,4711667⟩,
  ⟨4482272,4711472⟩,
  ⟨4482068,4711277⟩,
  ⟨4481864,4711082⟩,
  ⟨4481660,4710887⟩,
  ⟨4481457,4710692⟩,
  ⟨4481253,4710497⟩,
  ⟨4481049,4710303⟩,
  ⟨4480846,4710108⟩,
  ⟨4480642,4709914⟩,
  ⟨4480439,4709719⟩,
  ⟨4480235,4709525⟩,
  ⟨4480032,4709331⟩,
  ⟨4479829,4709137⟩,
  ⟨4479626,4708943⟩,
  ⟨4479423,4708749⟩,
  ⟨4479220,4708555⟩,
  ⟨4479017,4708361⟩,
  ⟨4478815,4708168⟩,
  ⟨4478612,4707974⟩,
  ⟨4478409,4707781⟩,
  ⟨4478207,4707587⟩,
  ⟨4478005,4707394⟩,
  ⟨4477802,4707201⟩
]

theorem screenB585100Block02080_02112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02080 screenB585100Boundary02112 screenB585100Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2080 screenB585100Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02112_02144 : List CellEndpoint := [
  ⟨4477600,4707007⟩,
  ⟨4477398,4706814⟩,
  ⟨4477196,4706621⟩,
  ⟨4476994,4706429⟩,
  ⟨4476792,4706236⟩,
  ⟨4476591,4706043⟩,
  ⟨4476389,4705850⟩,
  ⟨4476188,4705658⟩,
  ⟨4475986,4705465⟩,
  ⟨4475785,4705273⟩,
  ⟨4475583,4705081⟩,
  ⟨4475382,4704888⟩,
  ⟨4475181,4704696⟩,
  ⟨4474980,4704504⟩,
  ⟨4474779,4704312⟩,
  ⟨4474578,4704120⟩,
  ⟨4474377,4703928⟩,
  ⟨4474177,4703737⟩,
  ⟨4473976,4703545⟩,
  ⟨4473776,4703353⟩,
  ⟨4473575,4703162⟩,
  ⟨4473375,4702970⟩,
  ⟨4473174,4702779⟩,
  ⟨4472974,4702588⟩,
  ⟨4472774,4702397⟩,
  ⟨4472574,4702206⟩,
  ⟨4472374,4702015⟩,
  ⟨4472174,4701824⟩,
  ⟨4471975,4701633⟩,
  ⟨4471775,4701442⟩,
  ⟨4471575,4701251⟩,
  ⟨4471376,4701061⟩
]

theorem screenB585100Block02112_02144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02112 screenB585100Boundary02144 screenB585100Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2112 screenB585100Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02144_02176 : List CellEndpoint := [
  ⟨4471176,4700870⟩,
  ⟨4470977,4700680⟩,
  ⟨4470778,4700490⟩,
  ⟨4470579,4700299⟩,
  ⟨4470380,4700109⟩,
  ⟨4470181,4699919⟩,
  ⟨4469982,4699729⟩,
  ⟨4469783,4699539⟩,
  ⟨4469584,4699349⟩,
  ⟨4469386,4699159⟩,
  ⟨4469187,4698970⟩,
  ⟨4468988,4698780⟩,
  ⟨4468790,4698591⟩,
  ⟨4468592,4698401⟩,
  ⟨4468393,4698212⟩,
  ⟨4468195,4698023⟩,
  ⟨4467997,4697833⟩,
  ⟨4467799,4697644⟩,
  ⟨4467601,4697455⟩,
  ⟨4467404,4697266⟩,
  ⟨4467206,4697077⟩,
  ⟨4467008,4696888⟩,
  ⟨4466811,4696700⟩,
  ⟨4466613,4696511⟩,
  ⟨4466416,4696323⟩,
  ⟨4466218,4696134⟩,
  ⟨4466021,4695946⟩,
  ⟨4465824,4695757⟩,
  ⟨4465627,4695569⟩,
  ⟨4465430,4695381⟩,
  ⟨4465233,4695193⟩,
  ⟨4465036,4695005⟩
]

theorem screenB585100Block02144_02176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02144 screenB585100Boundary02176 screenB585100Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2144 screenB585100Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02176_02208 : List CellEndpoint := [
  ⟨4464839,4694817⟩,
  ⟨4464643,4694629⟩,
  ⟨4464446,4694441⟩,
  ⟨4464250,4694254⟩,
  ⟨4464053,4694066⟩,
  ⟨4463857,4693878⟩,
  ⟨4463661,4693691⟩,
  ⟨4463465,4693504⟩,
  ⟨4463268,4693316⟩,
  ⟨4463072,4693129⟩,
  ⟨4462877,4692942⟩,
  ⟨4462681,4692755⟩,
  ⟨4462485,4692568⟩,
  ⟨4462289,4692381⟩,
  ⟨4462094,4692194⟩,
  ⟨4461898,4692007⟩,
  ⟨4461703,4691821⟩,
  ⟨4461507,4691634⟩,
  ⟨4461312,4691448⟩,
  ⟨4461117,4691261⟩,
  ⟨4460922,4691075⟩,
  ⟨4460727,4690889⟩,
  ⟨4460532,4690702⟩,
  ⟨4460337,4690516⟩,
  ⟨4460142,4690330⟩,
  ⟨4459948,4690144⟩,
  ⟨4459753,4689958⟩,
  ⟨4459558,4689773⟩,
  ⟨4459364,4689587⟩,
  ⟨4459170,4689401⟩,
  ⟨4458975,4689216⟩,
  ⟨4458781,4689030⟩
]

theorem screenB585100Block02176_02208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02176 screenB585100Boundary02208 screenB585100Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2176 screenB585100Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02208_02240 : List CellEndpoint := [
  ⟨4458587,4688845⟩,
  ⟨4458393,4688659⟩,
  ⟨4458199,4688474⟩,
  ⟨4458005,4688289⟩,
  ⟨4457811,4688104⟩,
  ⟨4457617,4687919⟩,
  ⟨4457424,4687734⟩,
  ⟨4457230,4687549⟩,
  ⟨4457037,4687364⟩,
  ⟨4456843,4687179⟩,
  ⟨4456650,4686995⟩,
  ⟨4456457,4686810⟩,
  ⟨4456263,4686626⟩,
  ⟨4456070,4686441⟩,
  ⟨4455877,4686257⟩,
  ⟨4455684,4686073⟩,
  ⟨4455491,4685888⟩,
  ⟨4455299,4685704⟩,
  ⟨4455106,4685520⟩,
  ⟨4454913,4685336⟩,
  ⟨4454721,4685152⟩,
  ⟨4454528,4684969⟩,
  ⟨4454336,4684785⟩,
  ⟨4454144,4684601⟩,
  ⟨4453951,4684418⟩,
  ⟨4453759,4684234⟩,
  ⟨4453567,4684051⟩,
  ⟨4453375,4683867⟩,
  ⟨4453183,4683684⟩,
  ⟨4452991,4683501⟩,
  ⟨4452800,4683318⟩,
  ⟨4452608,4683135⟩
]

theorem screenB585100Block02208_02240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02208 screenB585100Boundary02240 screenB585100Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2208 screenB585100Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02240_02272 : List CellEndpoint := [
  ⟨4452416,4682952⟩,
  ⟨4452225,4682769⟩,
  ⟨4452033,4682586⟩,
  ⟨4451842,4682403⟩,
  ⟨4451651,4682220⟩,
  ⟨4451459,4682038⟩,
  ⟨4451268,4681855⟩,
  ⟨4451077,4681673⟩,
  ⟨4450886,4681490⟩,
  ⟨4450695,4681308⟩,
  ⟨4450504,4681126⟩,
  ⟨4450314,4680944⟩,
  ⟨4450123,4680762⟩,
  ⟨4449932,4680580⟩,
  ⟨4449742,4680398⟩,
  ⟨4449551,4680216⟩,
  ⟨4449361,4680034⟩,
  ⟨4449171,4679852⟩,
  ⟨4448981,4679671⟩,
  ⟨4448790,4679489⟩,
  ⟨4448600,4679308⟩,
  ⟨4448410,4679126⟩,
  ⟨4448220,4678945⟩,
  ⟨4448031,4678764⟩,
  ⟨4447841,4678582⟩,
  ⟨4447651,4678401⟩,
  ⟨4447462,4678220⟩,
  ⟨4447272,4678039⟩,
  ⟨4447083,4677858⟩,
  ⟨4446893,4677677⟩,
  ⟨4446704,4677497⟩,
  ⟨4446515,4677316⟩
]

theorem screenB585100Block02240_02272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02240 screenB585100Boundary02272 screenB585100Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2240 screenB585100Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02272_02304 : List CellEndpoint := [
  ⟨4446325,4677135⟩,
  ⟨4446136,4676955⟩,
  ⟨4445947,4676774⟩,
  ⟨4445758,4676594⟩,
  ⟨4445570,4676414⟩,
  ⟨4445381,4676233⟩,
  ⟨4445192,4676053⟩,
  ⟨4445004,4675873⟩,
  ⟨4444815,4675693⟩,
  ⟨4444627,4675513⟩,
  ⟨4444438,4675333⟩,
  ⟨4444250,4675153⟩,
  ⟨4444062,4674974⟩,
  ⟨4443873,4674794⟩,
  ⟨4443685,4674614⟩,
  ⟨4443497,4674435⟩,
  ⟨4443309,4674255⟩,
  ⟨4443121,4674076⟩,
  ⟨4442934,4673897⟩,
  ⟨4442746,4673717⟩,
  ⟨4442558,4673538⟩,
  ⟨4442371,4673359⟩,
  ⟨4442183,4673180⟩,
  ⟨4441996,4673001⟩,
  ⟨4441808,4672822⟩,
  ⟨4441621,4672644⟩,
  ⟨4441434,4672465⟩,
  ⟨4441247,4672286⟩,
  ⟨4441060,4672108⟩,
  ⟨4440873,4671929⟩,
  ⟨4440686,4671751⟩,
  ⟨4440499,4671572⟩
]

theorem screenB585100Block02272_02304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02272 screenB585100Boundary02304 screenB585100Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2272 screenB585100Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02304_02336 : List CellEndpoint := [
  ⟨4440312,4671394⟩,
  ⟨4440126,4671216⟩,
  ⟨4439939,4671038⟩,
  ⟨4439753,4670859⟩,
  ⟨4439566,4670681⟩,
  ⟨4439380,4670503⟩,
  ⟨4439193,4670326⟩,
  ⟨4439007,4670148⟩,
  ⟨4438821,4669970⟩,
  ⟨4438635,4669792⟩,
  ⟨4438449,4669615⟩,
  ⟨4438263,4669437⟩,
  ⟨4438077,4669260⟩,
  ⟨4437891,4669082⟩,
  ⟨4437705,4668905⟩,
  ⟨4437520,4668728⟩,
  ⟨4437334,4668551⟩,
  ⟨4437149,4668373⟩,
  ⟨4436963,4668196⟩,
  ⟨4436778,4668019⟩,
  ⟨4436593,4667843⟩,
  ⟨4436407,4667666⟩,
  ⟨4436222,4667489⟩,
  ⟨4436037,4667312⟩,
  ⟨4435852,4667136⟩,
  ⟨4435667,4666959⟩,
  ⟨4435482,4666783⟩,
  ⟨4435298,4666606⟩,
  ⟨4435113,4666430⟩,
  ⟨4434928,4666254⟩,
  ⟨4434744,4666077⟩,
  ⟨4434559,4665901⟩
]

theorem screenB585100Block02304_02336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02304 screenB585100Boundary02336 screenB585100Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2304 screenB585100Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02336_02368 : List CellEndpoint := [
  ⟨4434375,4665725⟩,
  ⟨4434190,4665549⟩,
  ⟨4434006,4665373⟩,
  ⟨4433822,4665197⟩,
  ⟨4433638,4665022⟩,
  ⟨4433454,4664846⟩,
  ⟨4433270,4664670⟩,
  ⟨4433086,4664495⟩,
  ⟨4432902,4664319⟩,
  ⟨4432718,4664144⟩,
  ⟨4432534,4663968⟩,
  ⟨4432351,4663793⟩,
  ⟨4432167,4663618⟩,
  ⟨4431984,4663443⟩,
  ⟨4431800,4663268⟩,
  ⟨4431617,4663093⟩,
  ⟨4431434,4662918⟩,
  ⟨4431251,4662743⟩,
  ⟨4431067,4662568⟩,
  ⟨4430884,4662393⟩,
  ⟨4430701,4662218⟩,
  ⟨4430518,4662044⟩,
  ⟨4430336,4661869⟩,
  ⟨4430153,4661695⟩,
  ⟨4429970,4661520⟩,
  ⟨4429787,4661346⟩,
  ⟨4429605,4661172⟩,
  ⟨4429422,4660998⟩,
  ⟨4429240,4660823⟩,
  ⟨4429058,4660649⟩,
  ⟨4428875,4660475⟩,
  ⟨4428693,4660301⟩
]

theorem screenB585100Block02336_02368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02336 screenB585100Boundary02368 screenB585100Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2336 screenB585100Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02368_02400 : List CellEndpoint := [
  ⟨4428511,4660127⟩,
  ⟨4428329,4659954⟩,
  ⟨4428147,4659780⟩,
  ⟨4427965,4659606⟩,
  ⟨4427783,4659433⟩,
  ⟨4427601,4659259⟩,
  ⟨4427419,4659086⟩,
  ⟨4427238,4658912⟩,
  ⟨4427056,4658739⟩,
  ⟨4426875,4658566⟩,
  ⟨4426693,4658392⟩,
  ⟨4426512,4658219⟩,
  ⟨4426330,4658046⟩,
  ⟨4426149,4657873⟩,
  ⟨4425968,4657700⟩,
  ⟨4425787,4657527⟩,
  ⟨4425606,4657355⟩,
  ⟨4425425,4657182⟩,
  ⟨4425244,4657009⟩,
  ⟨4425063,4656837⟩,
  ⟨4424882,4656664⟩,
  ⟨4424702,4656492⟩,
  ⟨4424521,4656319⟩,
  ⟨4424340,4656147⟩,
  ⟨4424160,4655975⟩,
  ⟨4423980,4655802⟩,
  ⟨4423799,4655630⟩,
  ⟨4423619,4655458⟩,
  ⟨4423439,4655286⟩,
  ⟨4423259,4655114⟩,
  ⟨4423079,4654942⟩,
  ⟨4422899,4654771⟩
]

theorem screenB585100Block02368_02400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02368 screenB585100Boundary02400 screenB585100Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2368 screenB585100Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02400_02432 : List CellEndpoint := [
  ⟨4422719,4654599⟩,
  ⟨4422539,4654427⟩,
  ⟨4422359,4654255⟩,
  ⟨4422179,4654084⟩,
  ⟨4421999,4653912⟩,
  ⟨4421820,4653741⟩,
  ⟨4421640,4653570⟩,
  ⟨4421461,4653398⟩,
  ⟨4421281,4653227⟩,
  ⟨4421102,4653056⟩,
  ⟨4420923,4652885⟩,
  ⟨4420744,4652714⟩,
  ⟨4420565,4652543⟩,
  ⟨4420386,4652372⟩,
  ⟨4420207,4652201⟩,
  ⟨4420028,4652030⟩,
  ⟨4419849,4651860⟩,
  ⟨4419670,4651689⟩,
  ⟨4419491,4651519⟩,
  ⟨4419313,4651348⟩,
  ⟨4419134,4651178⟩,
  ⟨4418955,4651007⟩,
  ⟨4418777,4650837⟩,
  ⟨4418599,4650667⟩,
  ⟨4418420,4650496⟩,
  ⟨4418242,4650326⟩,
  ⟨4418064,4650156⟩,
  ⟨4417886,4649986⟩,
  ⟨4417708,4649816⟩,
  ⟨4417530,4649647⟩,
  ⟨4417352,4649477⟩,
  ⟨4417174,4649307⟩
]

theorem screenB585100Block02400_02432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02400 screenB585100Boundary02432 screenB585100Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2400 screenB585100Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02432_02464 : List CellEndpoint := [
  ⟨4416996,4649137⟩,
  ⟨4416818,4648968⟩,
  ⟨4416641,4648798⟩,
  ⟨4416463,4648629⟩,
  ⟨4416286,4648459⟩,
  ⟨4416108,4648290⟩,
  ⟨4415931,4648121⟩,
  ⟨4415754,4647951⟩,
  ⟨4415576,4647782⟩,
  ⟨4415399,4647613⟩,
  ⟨4415222,4647444⟩,
  ⟨4415045,4647275⟩,
  ⟨4414868,4647106⟩,
  ⟨4414691,4646937⟩,
  ⟨4414514,4646769⟩,
  ⟨4414337,4646600⟩,
  ⟨4414161,4646431⟩,
  ⟨4413984,4646263⟩,
  ⟨4413807,4646094⟩,
  ⟨4413631,4645926⟩,
  ⟨4413454,4645757⟩,
  ⟨4413278,4645589⟩,
  ⟨4413102,4645421⟩,
  ⟨4412925,4645253⟩,
  ⟨4412749,4645084⟩,
  ⟨4412573,4644916⟩,
  ⟨4412397,4644748⟩,
  ⟨4412221,4644580⟩,
  ⟨4412045,4644412⟩,
  ⟨4411869,4644245⟩,
  ⟨4411693,4644077⟩,
  ⟨4411518,4643909⟩
]

theorem screenB585100Block02432_02464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02432 screenB585100Boundary02464 screenB585100Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2432 screenB585100Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02464_02496 : List CellEndpoint := [
  ⟨4411342,4643741⟩,
  ⟨4411166,4643574⟩,
  ⟨4410991,4643406⟩,
  ⟨4410815,4643239⟩,
  ⟨4410640,4643071⟩,
  ⟨4410464,4642904⟩,
  ⟨4410289,4642737⟩,
  ⟨4410114,4642570⟩,
  ⟨4409939,4642403⟩,
  ⟨4409764,4642235⟩,
  ⟨4409589,4642068⟩,
  ⟨4409414,4641901⟩,
  ⟨4409239,4641735⟩,
  ⟨4409064,4641568⟩,
  ⟨4408889,4641401⟩,
  ⟨4408714,4641234⟩,
  ⟨4408540,4641068⟩,
  ⟨4408365,4640901⟩,
  ⟨4408191,4640734⟩,
  ⟨4408016,4640568⟩,
  ⟨4407842,4640402⟩,
  ⟨4407667,4640235⟩,
  ⟨4407493,4640069⟩,
  ⟨4407319,4639903⟩,
  ⟨4407145,4639737⟩,
  ⟨4406971,4639571⟩,
  ⟨4406797,4639404⟩,
  ⟨4406623,4639238⟩,
  ⟨4406449,4639073⟩,
  ⟨4406275,4638907⟩,
  ⟨4406101,4638741⟩,
  ⟨4405928,4638575⟩
]

theorem screenB585100Block02464_02496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02464 screenB585100Boundary02496 screenB585100Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2464 screenB585100Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02496_02528 : List CellEndpoint := [
  ⟨4405754,4638410⟩,
  ⟨4405580,4638244⟩,
  ⟨4405407,4638078⟩,
  ⟨4405233,4637913⟩,
  ⟨4405060,4637747⟩,
  ⟨4404887,4637582⟩,
  ⟨4404713,4637417⟩,
  ⟨4404540,4637252⟩,
  ⟨4404367,4637086⟩,
  ⟨4404194,4636921⟩,
  ⟨4404021,4636756⟩,
  ⟨4403848,4636591⟩,
  ⟨4403675,4636426⟩,
  ⟨4403502,4636261⟩,
  ⟨4403330,4636097⟩,
  ⟨4403157,4635932⟩,
  ⟨4402984,4635767⟩,
  ⟨4402812,4635602⟩,
  ⟨4402639,4635438⟩,
  ⟨4402467,4635273⟩,
  ⟨4402295,4635109⟩,
  ⟨4402122,4634944⟩,
  ⟨4401950,4634780⟩,
  ⟨4401778,4634616⟩,
  ⟨4401606,4634452⟩,
  ⟨4401434,4634287⟩,
  ⟨4401262,4634123⟩,
  ⟨4401090,4633959⟩,
  ⟨4400918,4633795⟩,
  ⟨4400746,4633631⟩,
  ⟨4400574,4633468⟩,
  ⟨4400402,4633304⟩
]

theorem screenB585100Block02496_02528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02496 screenB585100Boundary02528 screenB585100Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2496 screenB585100Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02528_02560 : List CellEndpoint := [
  ⟨4400231,4633140⟩,
  ⟨4400059,4632976⟩,
  ⟨4399888,4632813⟩,
  ⟨4399716,4632649⟩,
  ⟨4399545,4632486⟩,
  ⟨4399374,4632322⟩,
  ⟨4399202,4632159⟩,
  ⟨4399031,4631995⟩,
  ⟨4398860,4631832⟩,
  ⟨4398689,4631669⟩,
  ⟨4398518,4631506⟩,
  ⟨4398347,4631343⟩,
  ⟨4398176,4631180⟩,
  ⟨4398005,4631017⟩,
  ⟨4397834,4630854⟩,
  ⟨4397664,4630691⟩,
  ⟨4397493,4630528⟩,
  ⟨4397322,4630365⟩,
  ⟨4397152,4630203⟩,
  ⟨4396981,4630040⟩,
  ⟨4396811,4629877⟩,
  ⟨4396641,4629715⟩,
  ⟨4396470,4629553⟩,
  ⟨4396300,4629390⟩,
  ⟨4396130,4629228⟩,
  ⟨4395960,4629066⟩,
  ⟨4395790,4628903⟩,
  ⟨4395620,4628741⟩,
  ⟨4395450,4628579⟩,
  ⟨4395280,4628417⟩,
  ⟨4395110,4628255⟩,
  ⟨4394941,4628093⟩
]

theorem screenB585100Block02528_02560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02528 screenB585100Boundary02560 screenB585100Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2528 screenB585100Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02560_02592 : List CellEndpoint := [
  ⟨4394771,4627931⟩,
  ⟨4394601,4627769⟩,
  ⟨4394432,4627608⟩,
  ⟨4394262,4627446⟩,
  ⟨4394093,4627284⟩,
  ⟨4393923,4627123⟩,
  ⟨4393754,4626961⟩,
  ⟨4393585,4626800⟩,
  ⟨4393416,4626638⟩,
  ⟨4393246,4626477⟩,
  ⟨4393077,4626316⟩,
  ⟨4392908,4626155⟩,
  ⟨4392739,4625993⟩,
  ⟨4392571,4625832⟩,
  ⟨4392402,4625671⟩,
  ⟨4392233,4625510⟩,
  ⟨4392064,4625349⟩,
  ⟨4391896,4625188⟩,
  ⟨4391727,4625028⟩,
  ⟨4391558,4624867⟩,
  ⟨4391390,4624706⟩,
  ⟨4391221,4624545⟩,
  ⟨4391053,4624385⟩,
  ⟨4390885,4624224⟩,
  ⟨4390717,4624064⟩,
  ⟨4390548,4623903⟩,
  ⟨4390380,4623743⟩,
  ⟨4390212,4623583⟩,
  ⟨4390044,4623422⟩,
  ⟨4389876,4623262⟩,
  ⟨4389708,4623102⟩,
  ⟨4389540,4622942⟩
]

theorem screenB585100Block02560_02592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02560 screenB585100Boundary02592 screenB585100Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2560 screenB585100Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02592_02624 : List CellEndpoint := [
  ⟨4389373,4622782⟩,
  ⟨4389205,4622622⟩,
  ⟨4389037,4622462⟩,
  ⟨4388870,4622302⟩,
  ⟨4388702,4622142⟩,
  ⟨4388535,4621983⟩,
  ⟨4388367,4621823⟩,
  ⟨4388200,4621663⟩,
  ⟨4388033,4621504⟩,
  ⟨4387865,4621344⟩,
  ⟨4387698,4621185⟩,
  ⟨4387531,4621025⟩,
  ⟨4387364,4620866⟩,
  ⟨4387197,4620707⟩,
  ⟨4387030,4620547⟩,
  ⟨4386863,4620388⟩,
  ⟨4386696,4620229⟩,
  ⟨4386529,4620070⟩,
  ⟨4386363,4619911⟩,
  ⟨4386196,4619752⟩,
  ⟨4386029,4619593⟩,
  ⟨4385863,4619434⟩,
  ⟨4385696,4619275⟩,
  ⟨4385530,4619117⟩,
  ⟨4385364,4618958⟩,
  ⟨4385197,4618799⟩,
  ⟨4385031,4618641⟩,
  ⟨4384865,4618482⟩,
  ⟨4384699,4618324⟩,
  ⟨4384533,4618165⟩,
  ⟨4384367,4618007⟩,
  ⟨4384201,4617849⟩
]

theorem screenB585100Block02592_02624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02592 screenB585100Boundary02624 screenB585100Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2592 screenB585100Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02624_02656 : List CellEndpoint := [
  ⟨4384035,4617691⟩,
  ⟨4383869,4617532⟩,
  ⟨4383703,4617374⟩,
  ⟨4383537,4617216⟩,
  ⟨4383372,4617058⟩,
  ⟨4383206,4616900⟩,
  ⟨4383040,4616742⟩,
  ⟨4382875,4616584⟩,
  ⟨4382709,4616427⟩,
  ⟨4382544,4616269⟩,
  ⟨4382379,4616111⟩,
  ⟨4382213,4615954⟩,
  ⟨4382048,4615796⟩,
  ⟨4381883,4615638⟩,
  ⟨4381718,4615481⟩,
  ⟨4381553,4615324⟩,
  ⟨4381388,4615166⟩,
  ⟨4381223,4615009⟩,
  ⟨4381058,4614852⟩,
  ⟨4380893,4614694⟩,
  ⟨4380728,4614537⟩,
  ⟨4380564,4614380⟩,
  ⟨4380399,4614223⟩,
  ⟨4380234,4614066⟩,
  ⟨4380070,4613909⟩,
  ⟨4379905,4613752⟩,
  ⟨4379741,4613596⟩,
  ⟨4379577,4613439⟩,
  ⟨4379412,4613282⟩,
  ⟨4379248,4613126⟩,
  ⟨4379084,4612969⟩,
  ⟨4378920,4612812⟩
]

theorem screenB585100Block02624_02656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02624 screenB585100Boundary02656 screenB585100Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2624 screenB585100Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02656_02688 : List CellEndpoint := [
  ⟨4378756,4612656⟩,
  ⟨4378592,4612499⟩,
  ⟨4378428,4612343⟩,
  ⟨4378264,4612187⟩,
  ⟨4378100,4612030⟩,
  ⟨4377936,4611874⟩,
  ⟨4377772,4611718⟩,
  ⟨4377608,4611562⟩,
  ⟨4377445,4611406⟩,
  ⟨4377281,4611250⟩,
  ⟨4377118,4611094⟩,
  ⟨4376954,4610938⟩,
  ⟨4376791,4610782⟩,
  ⟨4376627,4610626⟩,
  ⟨4376464,4610471⟩,
  ⟨4376301,4610315⟩,
  ⟨4376138,4610159⟩,
  ⟨4375974,4610004⟩,
  ⟨4375811,4609848⟩,
  ⟨4375648,4609693⟩,
  ⟨4375485,4609537⟩,
  ⟨4375322,4609382⟩,
  ⟨4375160,4609227⟩,
  ⟨4374997,4609071⟩,
  ⟨4374834,4608916⟩,
  ⟨4374671,4608761⟩,
  ⟨4374509,4608606⟩,
  ⟨4374346,4608451⟩,
  ⟨4374183,4608296⟩,
  ⟨4374021,4608141⟩,
  ⟨4373859,4607986⟩,
  ⟨4373696,4607831⟩
]

theorem screenB585100Block02656_02688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02656 screenB585100Boundary02688 screenB585100Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2656 screenB585100Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02688_02720 : List CellEndpoint := [
  ⟨4373534,4607676⟩,
  ⟨4373372,4607522⟩,
  ⟨4373209,4607367⟩,
  ⟨4373047,4607212⟩,
  ⟨4372885,4607058⟩,
  ⟨4372723,4606903⟩,
  ⟨4372561,4606749⟩,
  ⟨4372399,4606594⟩,
  ⟨4372237,4606440⟩,
  ⟨4372075,4606286⟩,
  ⟨4371914,4606132⟩,
  ⟨4371752,4605977⟩,
  ⟨4371590,4605823⟩,
  ⟨4371429,4605669⟩,
  ⟨4371267,4605515⟩,
  ⟨4371106,4605361⟩,
  ⟨4370944,4605207⟩,
  ⟨4370783,4605053⟩,
  ⟨4370621,4604899⟩,
  ⟨4370460,4604746⟩,
  ⟨4370299,4604592⟩,
  ⟨4370138,4604438⟩,
  ⟨4369977,4604285⟩,
  ⟨4369816,4604131⟩,
  ⟨4369655,4603977⟩,
  ⟨4369494,4603824⟩,
  ⟨4369333,4603671⟩,
  ⟨4369172,4603517⟩,
  ⟨4369011,4603364⟩,
  ⟨4368850,4603211⟩,
  ⟨4368690,4603057⟩,
  ⟨4368529,4602904⟩
]

theorem screenB585100Block02688_02720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02688 screenB585100Boundary02720 screenB585100Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2688 screenB585100Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02720_02752 : List CellEndpoint := [
  ⟨4368368,4602751⟩,
  ⟨4368208,4602598⟩,
  ⟨4368047,4602445⟩,
  ⟨4367887,4602292⟩,
  ⟨4367727,4602139⟩,
  ⟨4367566,4601986⟩,
  ⟨4367406,4601834⟩,
  ⟨4367246,4601681⟩,
  ⟨4367086,4601528⟩,
  ⟨4366925,4601375⟩,
  ⟨4366765,4601223⟩,
  ⟨4366605,4601070⟩,
  ⟨4366445,4600918⟩,
  ⟨4366286,4600765⟩,
  ⟨4366126,4600613⟩,
  ⟨4365966,4600461⟩,
  ⟨4365806,4600308⟩,
  ⟨4365647,4600156⟩,
  ⟨4365487,4600004⟩,
  ⟨4365327,4599852⟩,
  ⟨4365168,4599700⟩,
  ⟨4365008,4599548⟩,
  ⟨4364849,4599396⟩,
  ⟨4364690,4599244⟩,
  ⟨4364530,4599092⟩,
  ⟨4364371,4598940⟩,
  ⟨4364212,4598788⟩,
  ⟨4364053,4598636⟩,
  ⟨4363894,4598485⟩,
  ⟨4363735,4598333⟩,
  ⟨4363576,4598182⟩,
  ⟨4363417,4598030⟩
]

theorem screenB585100Block02720_02752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02720 screenB585100Boundary02752 screenB585100Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2720 screenB585100Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02752_02784 : List CellEndpoint := [
  ⟨4363258,4597879⟩,
  ⟨4363099,4597727⟩,
  ⟨4362940,4597576⟩,
  ⟨4362781,4597424⟩,
  ⟨4362623,4597273⟩,
  ⟨4362464,4597122⟩,
  ⟨4362305,4596971⟩,
  ⟨4362147,4596820⟩,
  ⟨4361988,4596669⟩,
  ⟨4361830,4596518⟩,
  ⟨4361672,4596367⟩,
  ⟨4361513,4596216⟩,
  ⟨4361355,4596065⟩,
  ⟨4361197,4595914⟩,
  ⟨4361039,4595763⟩,
  ⟨4360881,4595612⟩,
  ⟨4360723,4595462⟩,
  ⟨4360565,4595311⟩,
  ⟨4360407,4595161⟩,
  ⟨4360249,4595010⟩,
  ⟨4360091,4594860⟩,
  ⟨4359933,4594709⟩,
  ⟨4359775,4594559⟩,
  ⟨4359618,4594408⟩,
  ⟨4359460,4594258⟩,
  ⟨4359302,4594108⟩,
  ⟨4359145,4593958⟩,
  ⟨4358987,4593808⟩,
  ⟨4358830,4593658⟩,
  ⟨4358673,4593507⟩,
  ⟨4358515,4593358⟩,
  ⟨4358358,4593208⟩
]

theorem screenB585100Block02752_02784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02752 screenB585100Boundary02784 screenB585100Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2752 screenB585100Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02784_02816 : List CellEndpoint := [
  ⟨4358201,4593058⟩,
  ⟨4358044,4592908⟩,
  ⟨4357886,4592758⟩,
  ⟨4357729,4592608⟩,
  ⟨4357572,4592459⟩,
  ⟨4357415,4592309⟩,
  ⟨4357258,4592159⟩,
  ⟨4357102,4592010⟩,
  ⟨4356945,4591860⟩,
  ⟨4356788,4591711⟩,
  ⟨4356631,4591562⟩,
  ⟨4356475,4591412⟩,
  ⟨4356318,4591263⟩,
  ⟨4356161,4591114⟩,
  ⟨4356005,4590965⟩,
  ⟨4355848,4590815⟩,
  ⟨4355692,4590666⟩,
  ⟨4355536,4590517⟩,
  ⟨4355379,4590368⟩,
  ⟨4355223,4590219⟩,
  ⟨4355067,4590070⟩,
  ⟨4354911,4589922⟩,
  ⟨4354755,4589773⟩,
  ⟨4354599,4589624⟩,
  ⟨4354443,4589475⟩,
  ⟨4354287,4589327⟩,
  ⟨4354131,4589178⟩,
  ⟨4353975,4589029⟩,
  ⟨4353819,4588881⟩,
  ⟨4353663,4588732⟩,
  ⟨4353508,4588584⟩,
  ⟨4353352,4588436⟩
]

theorem screenB585100Block02784_02816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02784 screenB585100Boundary02816 screenB585100Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2784 screenB585100Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02816_02848 : List CellEndpoint := [
  ⟨4353196,4588287⟩,
  ⟨4353041,4588139⟩,
  ⟨4352885,4587991⟩,
  ⟨4352730,4587843⟩,
  ⟨4352574,4587695⟩,
  ⟨4352419,4587546⟩,
  ⟨4352264,4587398⟩,
  ⟨4352108,4587250⟩,
  ⟨4351953,4587102⟩,
  ⟨4351798,4586955⟩,
  ⟨4351643,4586807⟩,
  ⟨4351488,4586659⟩,
  ⟨4351333,4586511⟩,
  ⟨4351178,4586364⟩,
  ⟨4351023,4586216⟩,
  ⟨4350868,4586068⟩,
  ⟨4350713,4585921⟩,
  ⟨4350559,4585773⟩,
  ⟨4350404,4585626⟩,
  ⟨4350249,4585478⟩,
  ⟨4350095,4585331⟩,
  ⟨4349940,4585184⟩,
  ⟨4349786,4585036⟩,
  ⟨4349631,4584889⟩,
  ⟨4349477,4584742⟩,
  ⟨4349322,4584595⟩,
  ⟨4349168,4584448⟩,
  ⟨4349014,4584301⟩,
  ⟨4348860,4584154⟩,
  ⟨4348705,4584007⟩,
  ⟨4348551,4583860⟩,
  ⟨4348397,4583713⟩
]

theorem screenB585100Block02816_02848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02816 screenB585100Boundary02848 screenB585100Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2816 screenB585100Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02848_02880 : List CellEndpoint := [
  ⟨4348243,4583566⟩,
  ⟨4348089,4583420⟩,
  ⟨4347935,4583273⟩,
  ⟨4347781,4583126⟩,
  ⟨4347628,4582980⟩,
  ⟨4347474,4582833⟩,
  ⟨4347320,4582687⟩,
  ⟨4347166,4582540⟩,
  ⟨4347013,4582394⟩,
  ⟨4346859,4582247⟩,
  ⟨4346706,4582101⟩,
  ⟨4346552,4581955⟩,
  ⟨4346399,4581809⟩,
  ⟨4346245,4581662⟩,
  ⟨4346092,4581516⟩,
  ⟨4345939,4581370⟩,
  ⟨4345786,4581224⟩,
  ⟨4345632,4581078⟩,
  ⟨4345479,4580932⟩,
  ⟨4345326,4580786⟩,
  ⟨4345173,4580640⟩,
  ⟨4345020,4580495⟩,
  ⟨4344867,4580349⟩,
  ⟨4344714,4580203⟩,
  ⟨4344561,4580057⟩,
  ⟨4344409,4579912⟩,
  ⟨4344256,4579766⟩,
  ⟨4344103,4579621⟩,
  ⟨4343950,4579475⟩,
  ⟨4343798,4579330⟩,
  ⟨4343645,4579184⟩,
  ⟨4343493,4579039⟩
]

theorem screenB585100Block02848_02880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02848 screenB585100Boundary02880 screenB585100Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2848 screenB585100Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02880_02912 : List CellEndpoint := [
  ⟨4343340,4578894⟩,
  ⟨4343188,4578748⟩,
  ⟨4343036,4578603⟩,
  ⟨4342883,4578458⟩,
  ⟨4342731,4578313⟩,
  ⟨4342579,4578168⟩,
  ⟨4342427,4578023⟩,
  ⟨4342274,4577878⟩,
  ⟨4342122,4577733⟩,
  ⟨4341970,4577588⟩,
  ⟨4341818,4577443⟩,
  ⟨4341666,4577298⟩,
  ⟨4341514,4577154⟩,
  ⟨4341363,4577009⟩,
  ⟨4341211,4576864⟩,
  ⟨4341059,4576720⟩,
  ⟨4340907,4576575⟩,
  ⟨4340756,4576431⟩,
  ⟨4340604,4576286⟩,
  ⟨4340453,4576142⟩,
  ⟨4340301,4575997⟩,
  ⟨4340150,4575853⟩,
  ⟨4339998,4575709⟩,
  ⟨4339847,4575565⟩,
  ⟨4339695,4575420⟩,
  ⟨4339544,4575276⟩,
  ⟨4339393,4575132⟩,
  ⟨4339242,4574988⟩,
  ⟨4339091,4574844⟩,
  ⟨4338940,4574700⟩,
  ⟨4338789,4574556⟩,
  ⟨4338638,4574412⟩
]

theorem screenB585100Block02880_02912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02880 screenB585100Boundary02912 screenB585100Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2880 screenB585100Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02912_02944 : List CellEndpoint := [
  ⟨4338487,4574268⟩,
  ⟨4338336,4574125⟩,
  ⟨4338185,4573981⟩,
  ⟨4338034,4573837⟩,
  ⟨4337883,4573693⟩,
  ⟨4337733,4573550⟩,
  ⟨4337582,4573406⟩,
  ⟨4337431,4573263⟩,
  ⟨4337281,4573119⟩,
  ⟨4337130,4572976⟩,
  ⟨4336980,4572833⟩,
  ⟨4336829,4572689⟩,
  ⟨4336679,4572546⟩,
  ⟨4336529,4572403⟩,
  ⟨4336378,4572259⟩,
  ⟨4336228,4572116⟩,
  ⟨4336078,4571973⟩,
  ⟨4335928,4571830⟩,
  ⟨4335778,4571687⟩,
  ⟨4335628,4571544⟩,
  ⟨4335478,4571401⟩,
  ⟨4335328,4571258⟩,
  ⟨4335178,4571115⟩,
  ⟨4335028,4570973⟩,
  ⟨4334878,4570830⟩,
  ⟨4334728,4570687⟩,
  ⟨4334578,4570544⟩,
  ⟨4334429,4570402⟩,
  ⟨4334279,4570259⟩,
  ⟨4334130,4570117⟩,
  ⟨4333980,4569974⟩,
  ⟨4333831,4569832⟩
]

theorem screenB585100Block02912_02944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02912 screenB585100Boundary02944 screenB585100Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2912 screenB585100Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02944_02976 : List CellEndpoint := [
  ⟨4333681,4569689⟩,
  ⟨4333532,4569547⟩,
  ⟨4333382,4569405⟩,
  ⟨4333233,4569262⟩,
  ⟨4333084,4569120⟩,
  ⟨4332934,4568978⟩,
  ⟨4332785,4568836⟩,
  ⟨4332636,4568694⟩,
  ⟨4332487,4568552⟩,
  ⟨4332338,4568410⟩,
  ⟨4332189,4568268⟩,
  ⟨4332040,4568126⟩,
  ⟨4331891,4567984⟩,
  ⟨4331742,4567842⟩,
  ⟨4331594,4567700⟩,
  ⟨4331445,4567559⟩,
  ⟨4331296,4567417⟩,
  ⟨4331147,4567275⟩,
  ⟨4330999,4567134⟩,
  ⟨4330850,4566992⟩,
  ⟨4330702,4566851⟩,
  ⟨4330553,4566709⟩,
  ⟨4330405,4566568⟩,
  ⟨4330256,4566426⟩,
  ⟨4330108,4566285⟩,
  ⟨4329960,4566144⟩,
  ⟨4329811,4566002⟩,
  ⟨4329663,4565861⟩,
  ⟨4329515,4565720⟩,
  ⟨4329367,4565579⟩,
  ⟨4329219,4565438⟩,
  ⟨4329071,4565297⟩
]

theorem screenB585100Block02944_02976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02944 screenB585100Boundary02976 screenB585100Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2944 screenB585100Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02976_03008 : List CellEndpoint := [
  ⟨4328923,4565156⟩,
  ⟨4328775,4565015⟩,
  ⟨4328627,4564874⟩,
  ⟨4328479,4564733⟩,
  ⟨4328331,4564592⟩,
  ⟨4328183,4564451⟩,
  ⟨4328036,4564311⟩,
  ⟨4327888,4564170⟩,
  ⟨4327740,4564029⟩,
  ⟨4327593,4563889⟩,
  ⟨4327445,4563748⟩,
  ⟨4327298,4563608⟩,
  ⟨4327150,4563467⟩,
  ⟨4327003,4563327⟩,
  ⟨4326855,4563186⟩,
  ⟨4326708,4563046⟩,
  ⟨4326561,4562906⟩,
  ⟨4326414,4562765⟩,
  ⟨4326266,4562625⟩,
  ⟨4326119,4562485⟩,
  ⟨4325972,4562345⟩,
  ⟨4325825,4562205⟩,
  ⟨4325678,4562065⟩,
  ⟨4325531,4561925⟩,
  ⟨4325384,4561785⟩,
  ⟨4325237,4561645⟩,
  ⟨4325090,4561505⟩,
  ⟨4324944,4561365⟩,
  ⟨4324797,4561225⟩,
  ⟨4324650,4561085⟩,
  ⟨4324504,4560946⟩,
  ⟨4324357,4560806⟩
]

theorem screenB585100Block02976_03008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02976 screenB585100Boundary03008 screenB585100Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2976 screenB585100Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03008_03040 : List CellEndpoint := [
  ⟨4324210,4560666⟩,
  ⟨4324064,4560527⟩,
  ⟨4323917,4560387⟩,
  ⟨4323771,4560248⟩,
  ⟨4323625,4560108⟩,
  ⟨4323478,4559969⟩,
  ⟨4323332,4559830⟩,
  ⟨4323186,4559690⟩,
  ⟨4323039,4559551⟩,
  ⟨4322893,4559412⟩,
  ⟨4322747,4559272⟩,
  ⟨4322601,4559133⟩,
  ⟨4322455,4558994⟩,
  ⟨4322309,4558855⟩,
  ⟨4322163,4558716⟩,
  ⟨4322017,4558577⟩,
  ⟨4321871,4558438⟩,
  ⟨4321725,4558299⟩,
  ⟨4321580,4558160⟩,
  ⟨4321434,4558022⟩,
  ⟨4321288,4557883⟩,
  ⟨4321143,4557744⟩,
  ⟨4320997,4557605⟩,
  ⟨4320851,4557467⟩,
  ⟨4320706,4557328⟩,
  ⟨4320560,4557189⟩,
  ⟨4320415,4557051⟩,
  ⟨4320270,4556912⟩,
  ⟨4320124,4556774⟩,
  ⟨4319979,4556636⟩,
  ⟨4319834,4556497⟩,
  ⟨4319689,4556359⟩
]

theorem screenB585100Block03008_03040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03008 screenB585100Boundary03040 screenB585100Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3008 screenB585100Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03040_03072 : List CellEndpoint := [
  ⟨4319543,4556221⟩,
  ⟨4319398,4556082⟩,
  ⟨4319253,4555944⟩,
  ⟨4319108,4555806⟩,
  ⟨4318963,4555668⟩,
  ⟨4318818,4555530⟩,
  ⟨4318673,4555392⟩,
  ⟨4318528,4555254⟩,
  ⟨4318384,4555116⟩,
  ⟨4318239,4554978⟩,
  ⟨4318094,4554840⟩,
  ⟨4317949,4554702⟩,
  ⟨4317805,4554564⟩,
  ⟨4317660,4554427⟩,
  ⟨4317516,4554289⟩,
  ⟨4317371,4554151⟩,
  ⟨4317227,4554014⟩,
  ⟨4317082,4553876⟩,
  ⟨4316938,4553739⟩,
  ⟨4316793,4553601⟩,
  ⟨4316649,4553464⟩,
  ⟨4316505,4553326⟩,
  ⟨4316361,4553189⟩,
  ⟨4316216,4553052⟩,
  ⟨4316072,4552914⟩,
  ⟨4315928,4552777⟩,
  ⟨4315784,4552640⟩,
  ⟨4315640,4552503⟩,
  ⟨4315496,4552366⟩,
  ⟨4315352,4552228⟩,
  ⟨4315208,4552091⟩,
  ⟨4315064,4551954⟩
]

theorem screenB585100Block03040_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03040 screenB585100Boundary03072 screenB585100Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3040 screenB585100Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02048_02112 : List CellEndpoint := screenB585100Rows02048_02080++screenB585100Rows02080_02112
theorem screenB585100Block02048_02112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary02112 screenB585100Rows02048_02112 :=
  screenB585100Block02048_02080.append screenB585100Block02080_02112

def screenB585100Rows02112_02176 : List CellEndpoint := screenB585100Rows02112_02144++screenB585100Rows02144_02176
theorem screenB585100Block02112_02176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02112 screenB585100Boundary02176 screenB585100Rows02112_02176 :=
  screenB585100Block02112_02144.append screenB585100Block02144_02176

def screenB585100Rows02048_02176 : List CellEndpoint := screenB585100Rows02048_02112++screenB585100Rows02112_02176
theorem screenB585100Block02048_02176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary02176 screenB585100Rows02048_02176 :=
  screenB585100Block02048_02112.append screenB585100Block02112_02176

def screenB585100Rows02176_02240 : List CellEndpoint := screenB585100Rows02176_02208++screenB585100Rows02208_02240
theorem screenB585100Block02176_02240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02176 screenB585100Boundary02240 screenB585100Rows02176_02240 :=
  screenB585100Block02176_02208.append screenB585100Block02208_02240

def screenB585100Rows02240_02304 : List CellEndpoint := screenB585100Rows02240_02272++screenB585100Rows02272_02304
theorem screenB585100Block02240_02304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02240 screenB585100Boundary02304 screenB585100Rows02240_02304 :=
  screenB585100Block02240_02272.append screenB585100Block02272_02304

def screenB585100Rows02176_02304 : List CellEndpoint := screenB585100Rows02176_02240++screenB585100Rows02240_02304
theorem screenB585100Block02176_02304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02176 screenB585100Boundary02304 screenB585100Rows02176_02304 :=
  screenB585100Block02176_02240.append screenB585100Block02240_02304

def screenB585100Rows02048_02304 : List CellEndpoint := screenB585100Rows02048_02176++screenB585100Rows02176_02304
theorem screenB585100Block02048_02304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary02304 screenB585100Rows02048_02304 :=
  screenB585100Block02048_02176.append screenB585100Block02176_02304

def screenB585100Rows02304_02368 : List CellEndpoint := screenB585100Rows02304_02336++screenB585100Rows02336_02368
theorem screenB585100Block02304_02368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02304 screenB585100Boundary02368 screenB585100Rows02304_02368 :=
  screenB585100Block02304_02336.append screenB585100Block02336_02368

def screenB585100Rows02368_02432 : List CellEndpoint := screenB585100Rows02368_02400++screenB585100Rows02400_02432
theorem screenB585100Block02368_02432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02368 screenB585100Boundary02432 screenB585100Rows02368_02432 :=
  screenB585100Block02368_02400.append screenB585100Block02400_02432

def screenB585100Rows02304_02432 : List CellEndpoint := screenB585100Rows02304_02368++screenB585100Rows02368_02432
theorem screenB585100Block02304_02432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02304 screenB585100Boundary02432 screenB585100Rows02304_02432 :=
  screenB585100Block02304_02368.append screenB585100Block02368_02432

def screenB585100Rows02432_02496 : List CellEndpoint := screenB585100Rows02432_02464++screenB585100Rows02464_02496
theorem screenB585100Block02432_02496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02432 screenB585100Boundary02496 screenB585100Rows02432_02496 :=
  screenB585100Block02432_02464.append screenB585100Block02464_02496

def screenB585100Rows02496_02560 : List CellEndpoint := screenB585100Rows02496_02528++screenB585100Rows02528_02560
theorem screenB585100Block02496_02560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02496 screenB585100Boundary02560 screenB585100Rows02496_02560 :=
  screenB585100Block02496_02528.append screenB585100Block02528_02560

def screenB585100Rows02432_02560 : List CellEndpoint := screenB585100Rows02432_02496++screenB585100Rows02496_02560
theorem screenB585100Block02432_02560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02432 screenB585100Boundary02560 screenB585100Rows02432_02560 :=
  screenB585100Block02432_02496.append screenB585100Block02496_02560

def screenB585100Rows02304_02560 : List CellEndpoint := screenB585100Rows02304_02432++screenB585100Rows02432_02560
theorem screenB585100Block02304_02560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02304 screenB585100Boundary02560 screenB585100Rows02304_02560 :=
  screenB585100Block02304_02432.append screenB585100Block02432_02560

def screenB585100Rows02048_02560 : List CellEndpoint := screenB585100Rows02048_02304++screenB585100Rows02304_02560
theorem screenB585100Block02048_02560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary02560 screenB585100Rows02048_02560 :=
  screenB585100Block02048_02304.append screenB585100Block02304_02560

def screenB585100Rows02560_02624 : List CellEndpoint := screenB585100Rows02560_02592++screenB585100Rows02592_02624
theorem screenB585100Block02560_02624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02560 screenB585100Boundary02624 screenB585100Rows02560_02624 :=
  screenB585100Block02560_02592.append screenB585100Block02592_02624

def screenB585100Rows02624_02688 : List CellEndpoint := screenB585100Rows02624_02656++screenB585100Rows02656_02688
theorem screenB585100Block02624_02688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02624 screenB585100Boundary02688 screenB585100Rows02624_02688 :=
  screenB585100Block02624_02656.append screenB585100Block02656_02688

def screenB585100Rows02560_02688 : List CellEndpoint := screenB585100Rows02560_02624++screenB585100Rows02624_02688
theorem screenB585100Block02560_02688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02560 screenB585100Boundary02688 screenB585100Rows02560_02688 :=
  screenB585100Block02560_02624.append screenB585100Block02624_02688

def screenB585100Rows02688_02752 : List CellEndpoint := screenB585100Rows02688_02720++screenB585100Rows02720_02752
theorem screenB585100Block02688_02752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02688 screenB585100Boundary02752 screenB585100Rows02688_02752 :=
  screenB585100Block02688_02720.append screenB585100Block02720_02752

def screenB585100Rows02752_02816 : List CellEndpoint := screenB585100Rows02752_02784++screenB585100Rows02784_02816
theorem screenB585100Block02752_02816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02752 screenB585100Boundary02816 screenB585100Rows02752_02816 :=
  screenB585100Block02752_02784.append screenB585100Block02784_02816

def screenB585100Rows02688_02816 : List CellEndpoint := screenB585100Rows02688_02752++screenB585100Rows02752_02816
theorem screenB585100Block02688_02816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02688 screenB585100Boundary02816 screenB585100Rows02688_02816 :=
  screenB585100Block02688_02752.append screenB585100Block02752_02816

def screenB585100Rows02560_02816 : List CellEndpoint := screenB585100Rows02560_02688++screenB585100Rows02688_02816
theorem screenB585100Block02560_02816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02560 screenB585100Boundary02816 screenB585100Rows02560_02816 :=
  screenB585100Block02560_02688.append screenB585100Block02688_02816

def screenB585100Rows02816_02880 : List CellEndpoint := screenB585100Rows02816_02848++screenB585100Rows02848_02880
theorem screenB585100Block02816_02880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02816 screenB585100Boundary02880 screenB585100Rows02816_02880 :=
  screenB585100Block02816_02848.append screenB585100Block02848_02880

def screenB585100Rows02880_02944 : List CellEndpoint := screenB585100Rows02880_02912++screenB585100Rows02912_02944
theorem screenB585100Block02880_02944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02880 screenB585100Boundary02944 screenB585100Rows02880_02944 :=
  screenB585100Block02880_02912.append screenB585100Block02912_02944

def screenB585100Rows02816_02944 : List CellEndpoint := screenB585100Rows02816_02880++screenB585100Rows02880_02944
theorem screenB585100Block02816_02944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02816 screenB585100Boundary02944 screenB585100Rows02816_02944 :=
  screenB585100Block02816_02880.append screenB585100Block02880_02944

def screenB585100Rows02944_03008 : List CellEndpoint := screenB585100Rows02944_02976++screenB585100Rows02976_03008
theorem screenB585100Block02944_03008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02944 screenB585100Boundary03008 screenB585100Rows02944_03008 :=
  screenB585100Block02944_02976.append screenB585100Block02976_03008

def screenB585100Rows03008_03072 : List CellEndpoint := screenB585100Rows03008_03040++screenB585100Rows03040_03072
theorem screenB585100Block03008_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03008 screenB585100Boundary03072 screenB585100Rows03008_03072 :=
  screenB585100Block03008_03040.append screenB585100Block03040_03072

def screenB585100Rows02944_03072 : List CellEndpoint := screenB585100Rows02944_03008++screenB585100Rows03008_03072
theorem screenB585100Block02944_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02944 screenB585100Boundary03072 screenB585100Rows02944_03072 :=
  screenB585100Block02944_03008.append screenB585100Block03008_03072

def screenB585100Rows02816_03072 : List CellEndpoint := screenB585100Rows02816_02944++screenB585100Rows02944_03072
theorem screenB585100Block02816_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02816 screenB585100Boundary03072 screenB585100Rows02816_03072 :=
  screenB585100Block02816_02944.append screenB585100Block02944_03072

def screenB585100Rows02560_03072 : List CellEndpoint := screenB585100Rows02560_02816++screenB585100Rows02816_03072
theorem screenB585100Block02560_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02560 screenB585100Boundary03072 screenB585100Rows02560_03072 :=
  screenB585100Block02560_02816.append screenB585100Block02816_03072

def screenB585100Rows02048_03072 : List CellEndpoint := screenB585100Rows02048_02560++screenB585100Rows02560_03072
theorem screenB585100Block02048_03072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary03072 screenB585100Rows02048_03072 :=
  screenB585100Block02048_02560.append screenB585100Block02560_03072

end V8.RealModel.ScreenGrid
