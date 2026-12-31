import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows05120_05152 : List CellEndpoint := [
  ⟨4010141,4262464⟩,
  ⟨4010048,4262376⟩,
  ⟨4009956,4262289⟩,
  ⟨4009864,4262202⟩,
  ⟨4009772,4262115⟩,
  ⟨4009680,4262027⟩,
  ⟨4009588,4261940⟩,
  ⟨4009495,4261853⟩,
  ⟨4009403,4261766⟩,
  ⟨4009311,4261679⟩,
  ⟨4009219,4261592⟩,
  ⟨4009127,4261505⟩,
  ⟨4009035,4261417⟩,
  ⟨4008943,4261330⟩,
  ⟨4008851,4261243⟩,
  ⟨4008759,4261156⟩,
  ⟨4008667,4261069⟩,
  ⟨4008575,4260982⟩,
  ⟨4008483,4260895⟩,
  ⟨4008391,4260808⟩,
  ⟨4008299,4260721⟩,
  ⟨4008207,4260634⟩,
  ⟨4008115,4260547⟩,
  ⟨4008024,4260461⟩,
  ⟨4007932,4260374⟩,
  ⟨4007840,4260287⟩,
  ⟨4007748,4260200⟩,
  ⟨4007656,4260113⟩,
  ⟨4007564,4260026⟩,
  ⟨4007473,4259939⟩,
  ⟨4007381,4259853⟩,
  ⟨4007289,4259766⟩
]

theorem screenA433200Block05120_05152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary05152 screenA433200Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5120 screenA433200Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05152_05184 : List CellEndpoint := [
  ⟨4007197,4259679⟩,
  ⟨4007106,4259592⟩,
  ⟨4007014,4259505⟩,
  ⟨4006922,4259419⟩,
  ⟨4006831,4259332⟩,
  ⟨4006739,4259245⟩,
  ⟨4006647,4259159⟩,
  ⟨4006556,4259072⟩,
  ⟨4006464,4258985⟩,
  ⟨4006373,4258899⟩,
  ⟨4006281,4258812⟩,
  ⟨4006190,4258725⟩,
  ⟨4006098,4258639⟩,
  ⟨4006006,4258552⟩,
  ⟨4005915,4258466⟩,
  ⟨4005823,4258379⟩,
  ⟨4005732,4258293⟩,
  ⟨4005641,4258206⟩,
  ⟨4005549,4258120⟩,
  ⟨4005458,4258033⟩,
  ⟨4005366,4257947⟩,
  ⟨4005275,4257860⟩,
  ⟨4005183,4257774⟩,
  ⟨4005092,4257687⟩,
  ⟨4005001,4257601⟩,
  ⟨4004909,4257514⟩,
  ⟨4004818,4257428⟩,
  ⟨4004727,4257342⟩,
  ⟨4004636,4257255⟩,
  ⟨4004544,4257169⟩,
  ⟨4004453,4257083⟩,
  ⟨4004362,4256996⟩
]

theorem screenA433200Block05152_05184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05152 screenA433200Boundary05184 screenA433200Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5152 screenA433200Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05184_05216 : List CellEndpoint := [
  ⟨4004271,4256910⟩,
  ⟨4004179,4256824⟩,
  ⟨4004088,4256737⟩,
  ⟨4003997,4256651⟩,
  ⟨4003906,4256565⟩,
  ⟨4003815,4256479⟩,
  ⟨4003724,4256393⟩,
  ⟨4003632,4256306⟩,
  ⟨4003541,4256220⟩,
  ⟨4003450,4256134⟩,
  ⟨4003359,4256048⟩,
  ⟨4003268,4255962⟩,
  ⟨4003177,4255876⟩,
  ⟨4003086,4255790⟩,
  ⟨4002995,4255703⟩,
  ⟨4002904,4255617⟩,
  ⟨4002813,4255531⟩,
  ⟨4002722,4255445⟩,
  ⟨4002631,4255359⟩,
  ⟨4002540,4255273⟩,
  ⟨4002449,4255187⟩,
  ⟨4002359,4255101⟩,
  ⟨4002268,4255015⟩,
  ⟨4002177,4254929⟩,
  ⟨4002086,4254843⟩,
  ⟨4001995,4254758⟩,
  ⟨4001904,4254672⟩,
  ⟨4001813,4254586⟩,
  ⟨4001723,4254500⟩,
  ⟨4001632,4254414⟩,
  ⟨4001541,4254328⟩,
  ⟨4001450,4254242⟩
]

theorem screenA433200Block05184_05216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05184 screenA433200Boundary05216 screenA433200Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5184 screenA433200Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05216_05248 : List CellEndpoint := [
  ⟨4001360,4254156⟩,
  ⟨4001269,4254071⟩,
  ⟨4001178,4253985⟩,
  ⟨4001088,4253899⟩,
  ⟨4000997,4253813⟩,
  ⟨4000906,4253728⟩,
  ⟨4000816,4253642⟩,
  ⟨4000725,4253556⟩,
  ⟨4000634,4253470⟩,
  ⟨4000544,4253385⟩,
  ⟨4000453,4253299⟩,
  ⟨4000363,4253213⟩,
  ⟨4000272,4253128⟩,
  ⟨4000182,4253042⟩,
  ⟨4000091,4252957⟩,
  ⟨4000001,4252871⟩,
  ⟨3999910,4252785⟩,
  ⟨3999820,4252700⟩,
  ⟨3999729,4252614⟩,
  ⟨3999639,4252529⟩,
  ⟨3999548,4252443⟩,
  ⟨3999458,4252358⟩,
  ⟨3999368,4252272⟩,
  ⟨3999277,4252187⟩,
  ⟨3999187,4252101⟩,
  ⟨3999097,4252016⟩,
  ⟨3999006,4251930⟩,
  ⟨3998916,4251845⟩,
  ⟨3998826,4251760⟩,
  ⟨3998735,4251674⟩,
  ⟨3998645,4251589⟩,
  ⟨3998555,4251503⟩
]

theorem screenA433200Block05216_05248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05216 screenA433200Boundary05248 screenA433200Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5216 screenA433200Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05248_05280 : List CellEndpoint := [
  ⟨3998465,4251418⟩,
  ⟨3998374,4251333⟩,
  ⟨3998284,4251248⟩,
  ⟨3998194,4251162⟩,
  ⟨3998104,4251077⟩,
  ⟨3998014,4250992⟩,
  ⟨3997924,4250906⟩,
  ⟨3997833,4250821⟩,
  ⟨3997743,4250736⟩,
  ⟨3997653,4250651⟩,
  ⟨3997563,4250566⟩,
  ⟨3997473,4250480⟩,
  ⟨3997383,4250395⟩,
  ⟨3997293,4250310⟩,
  ⟨3997203,4250225⟩,
  ⟨3997113,4250140⟩,
  ⟨3997023,4250055⟩,
  ⟨3996933,4249970⟩,
  ⟨3996843,4249884⟩,
  ⟨3996753,4249799⟩,
  ⟨3996663,4249714⟩,
  ⟨3996573,4249629⟩,
  ⟨3996483,4249544⟩,
  ⟨3996394,4249459⟩,
  ⟨3996304,4249374⟩,
  ⟨3996214,4249289⟩,
  ⟨3996124,4249204⟩,
  ⟨3996034,4249119⟩,
  ⟨3995944,4249034⟩,
  ⟨3995855,4248950⟩,
  ⟨3995765,4248865⟩,
  ⟨3995675,4248780⟩
]

theorem screenA433200Block05248_05280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05248 screenA433200Boundary05280 screenA433200Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5248 screenA433200Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05280_05312 : List CellEndpoint := [
  ⟨3995585,4248695⟩,
  ⟨3995496,4248610⟩,
  ⟨3995406,4248525⟩,
  ⟨3995316,4248440⟩,
  ⟨3995226,4248356⟩,
  ⟨3995137,4248271⟩,
  ⟨3995047,4248186⟩,
  ⟨3994958,4248101⟩,
  ⟨3994868,4248016⟩,
  ⟨3994778,4247932⟩,
  ⟨3994689,4247847⟩,
  ⟨3994599,4247762⟩,
  ⟨3994510,4247678⟩,
  ⟨3994420,4247593⟩,
  ⟨3994330,4247508⟩,
  ⟨3994241,4247423⟩,
  ⟨3994151,4247339⟩,
  ⟨3994062,4247254⟩,
  ⟨3993973,4247170⟩,
  ⟨3993883,4247085⟩,
  ⟨3993794,4247000⟩,
  ⟨3993704,4246916⟩,
  ⟨3993615,4246831⟩,
  ⟨3993525,4246747⟩,
  ⟨3993436,4246662⟩,
  ⟨3993347,4246578⟩,
  ⟨3993257,4246493⟩,
  ⟨3993168,4246409⟩,
  ⟨3993079,4246324⟩,
  ⟨3992989,4246240⟩,
  ⟨3992900,4246155⟩,
  ⟨3992811,4246071⟩
]

theorem screenA433200Block05280_05312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05280 screenA433200Boundary05312 screenA433200Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5280 screenA433200Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05312_05344 : List CellEndpoint := [
  ⟨3992721,4245986⟩,
  ⟨3992632,4245902⟩,
  ⟨3992543,4245818⟩,
  ⟨3992454,4245733⟩,
  ⟨3992365,4245649⟩,
  ⟨3992275,4245565⟩,
  ⟨3992186,4245480⟩,
  ⟨3992097,4245396⟩,
  ⟨3992008,4245312⟩,
  ⟨3991919,4245227⟩,
  ⟨3991830,4245143⟩,
  ⟨3991741,4245059⟩,
  ⟨3991652,4244975⟩,
  ⟨3991562,4244890⟩,
  ⟨3991473,4244806⟩,
  ⟨3991384,4244722⟩,
  ⟨3991295,4244638⟩,
  ⟨3991206,4244554⟩,
  ⟨3991117,4244470⟩,
  ⟨3991028,4244385⟩,
  ⟨3990939,4244301⟩,
  ⟨3990850,4244217⟩,
  ⟨3990761,4244133⟩,
  ⟨3990673,4244049⟩,
  ⟨3990584,4243965⟩,
  ⟨3990495,4243881⟩,
  ⟨3990406,4243797⟩,
  ⟨3990317,4243713⟩,
  ⟨3990228,4243629⟩,
  ⟨3990139,4243545⟩,
  ⟨3990051,4243461⟩,
  ⟨3989962,4243377⟩
]

theorem screenA433200Block05312_05344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05312 screenA433200Boundary05344 screenA433200Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5312 screenA433200Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05344_05376 : List CellEndpoint := [
  ⟨3989873,4243293⟩,
  ⟨3989784,4243209⟩,
  ⟨3989695,4243125⟩,
  ⟨3989607,4243041⟩,
  ⟨3989518,4242957⟩,
  ⟨3989429,4242873⟩,
  ⟨3989341,4242789⟩,
  ⟨3989252,4242706⟩,
  ⟨3989163,4242622⟩,
  ⟨3989075,4242538⟩,
  ⟨3988986,4242454⟩,
  ⟨3988897,4242370⟩,
  ⟨3988809,4242286⟩,
  ⟨3988720,4242203⟩,
  ⟨3988631,4242119⟩,
  ⟨3988543,4242035⟩,
  ⟨3988454,4241951⟩,
  ⟨3988366,4241868⟩,
  ⟨3988277,4241784⟩,
  ⟨3988189,4241700⟩,
  ⟨3988100,4241617⟩,
  ⟨3988012,4241533⟩,
  ⟨3987923,4241449⟩,
  ⟨3987835,4241366⟩,
  ⟨3987746,4241282⟩,
  ⟨3987658,4241198⟩,
  ⟨3987570,4241115⟩,
  ⟨3987481,4241031⟩,
  ⟨3987393,4240948⟩,
  ⟨3987305,4240864⟩,
  ⟨3987216,4240781⟩,
  ⟨3987128,4240697⟩
]

theorem screenA433200Block05344_05376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05344 screenA433200Boundary05376 screenA433200Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5344 screenA433200Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05376_05408 : List CellEndpoint := [
  ⟨3987040,4240614⟩,
  ⟨3986951,4240530⟩,
  ⟨3986863,4240447⟩,
  ⟨3986775,4240363⟩,
  ⟨3986686,4240280⟩,
  ⟨3986598,4240196⟩,
  ⟨3986510,4240113⟩,
  ⟨3986422,4240030⟩,
  ⟨3986334,4239946⟩,
  ⟨3986245,4239863⟩,
  ⟨3986157,4239779⟩,
  ⟨3986069,4239696⟩,
  ⟨3985981,4239613⟩,
  ⟨3985893,4239529⟩,
  ⟨3985805,4239446⟩,
  ⟨3985717,4239363⟩,
  ⟨3985628,4239279⟩,
  ⟨3985540,4239196⟩,
  ⟨3985452,4239113⟩,
  ⟨3985364,4239030⟩,
  ⟨3985276,4238947⟩,
  ⟨3985188,4238863⟩,
  ⟨3985100,4238780⟩,
  ⟨3985012,4238697⟩,
  ⟨3984924,4238614⟩,
  ⟨3984836,4238531⟩,
  ⟨3984748,4238447⟩,
  ⟨3984661,4238364⟩,
  ⟨3984573,4238281⟩,
  ⟨3984485,4238198⟩,
  ⟨3984397,4238115⟩,
  ⟨3984309,4238032⟩
]

theorem screenA433200Block05376_05408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05376 screenA433200Boundary05408 screenA433200Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5376 screenA433200Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05408_05440 : List CellEndpoint := [
  ⟨3984221,4237949⟩,
  ⟨3984133,4237866⟩,
  ⟨3984045,4237783⟩,
  ⟨3983958,4237700⟩,
  ⟨3983870,4237617⟩,
  ⟨3983782,4237534⟩,
  ⟨3983694,4237451⟩,
  ⟨3983607,4237368⟩,
  ⟨3983519,4237285⟩,
  ⟨3983431,4237202⟩,
  ⟨3983343,4237119⟩,
  ⟨3983256,4237036⟩,
  ⟨3983168,4236953⟩,
  ⟨3983080,4236870⟩,
  ⟨3982993,4236788⟩,
  ⟨3982905,4236705⟩,
  ⟨3982817,4236622⟩,
  ⟨3982730,4236539⟩,
  ⟨3982642,4236456⟩,
  ⟨3982555,4236373⟩,
  ⟨3982467,4236291⟩,
  ⟨3982380,4236208⟩,
  ⟨3982292,4236125⟩,
  ⟨3982205,4236042⟩,
  ⟨3982117,4235960⟩,
  ⟨3982030,4235877⟩,
  ⟨3981942,4235794⟩,
  ⟨3981855,4235712⟩,
  ⟨3981767,4235629⟩,
  ⟨3981680,4235546⟩,
  ⟨3981592,4235464⟩,
  ⟨3981505,4235381⟩
]

theorem screenA433200Block05408_05440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05408 screenA433200Boundary05440 screenA433200Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5408 screenA433200Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05440_05472 : List CellEndpoint := [
  ⟨3981418,4235298⟩,
  ⟨3981330,4235216⟩,
  ⟨3981243,4235133⟩,
  ⟨3981155,4235051⟩,
  ⟨3981068,4234968⟩,
  ⟨3980981,4234885⟩,
  ⟨3980893,4234803⟩,
  ⟨3980806,4234720⟩,
  ⟨3980719,4234638⟩,
  ⟨3980632,4234555⟩,
  ⟨3980544,4234473⟩,
  ⟨3980457,4234390⟩,
  ⟨3980370,4234308⟩,
  ⟨3980283,4234226⟩,
  ⟨3980196,4234143⟩,
  ⟨3980108,4234061⟩,
  ⟨3980021,4233978⟩,
  ⟨3979934,4233896⟩,
  ⟨3979847,4233814⟩,
  ⟨3979760,4233731⟩,
  ⟨3979673,4233649⟩,
  ⟨3979586,4233567⟩,
  ⟨3979498,4233484⟩,
  ⟨3979411,4233402⟩,
  ⟨3979324,4233320⟩,
  ⟨3979237,4233237⟩,
  ⟨3979150,4233155⟩,
  ⟨3979063,4233073⟩,
  ⟨3978976,4232991⟩,
  ⟨3978889,4232908⟩,
  ⟨3978802,4232826⟩,
  ⟨3978715,4232744⟩
]

theorem screenA433200Block05440_05472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05440 screenA433200Boundary05472 screenA433200Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5440 screenA433200Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05472_05504 : List CellEndpoint := [
  ⟨3978628,4232662⟩,
  ⟨3978542,4232580⟩,
  ⟨3978455,4232497⟩,
  ⟨3978368,4232415⟩,
  ⟨3978281,4232333⟩,
  ⟨3978194,4232251⟩,
  ⟨3978107,4232169⟩,
  ⟨3978020,4232087⟩,
  ⟨3977933,4232005⟩,
  ⟨3977847,4231923⟩,
  ⟨3977760,4231841⟩,
  ⟨3977673,4231759⟩,
  ⟨3977586,4231677⟩,
  ⟨3977500,4231595⟩,
  ⟨3977413,4231513⟩,
  ⟨3977326,4231431⟩,
  ⟨3977239,4231349⟩,
  ⟨3977153,4231267⟩,
  ⟨3977066,4231185⟩,
  ⟨3976979,4231103⟩,
  ⟨3976893,4231021⟩,
  ⟨3976806,4230939⟩,
  ⟨3976719,4230857⟩,
  ⟨3976633,4230775⟩,
  ⟨3976546,4230694⟩,
  ⟨3976460,4230612⟩,
  ⟨3976373,4230530⟩,
  ⟨3976287,4230448⟩,
  ⟨3976200,4230366⟩,
  ⟨3976113,4230284⟩,
  ⟨3976027,4230203⟩,
  ⟨3975940,4230121⟩
]

theorem screenA433200Block05472_05504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05472 screenA433200Boundary05504 screenA433200Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5472 screenA433200Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05504_05536 : List CellEndpoint := [
  ⟨3975854,4230039⟩,
  ⟨3975767,4229957⟩,
  ⟨3975681,4229876⟩,
  ⟨3975595,4229794⟩,
  ⟨3975508,4229712⟩,
  ⟨3975422,4229631⟩,
  ⟨3975335,4229549⟩,
  ⟨3975249,4229467⟩,
  ⟨3975163,4229386⟩,
  ⟨3975076,4229304⟩,
  ⟨3974990,4229222⟩,
  ⟨3974903,4229141⟩,
  ⟨3974817,4229059⟩,
  ⟨3974731,4228978⟩,
  ⟨3974645,4228896⟩,
  ⟨3974558,4228815⟩,
  ⟨3974472,4228733⟩,
  ⟨3974386,4228651⟩,
  ⟨3974300,4228570⟩,
  ⟨3974213,4228488⟩,
  ⟨3974127,4228407⟩,
  ⟨3974041,4228326⟩,
  ⟨3973955,4228244⟩,
  ⟨3973869,4228163⟩,
  ⟨3973782,4228081⟩,
  ⟨3973696,4228000⟩,
  ⟨3973610,4227918⟩,
  ⟨3973524,4227837⟩,
  ⟨3973438,4227756⟩,
  ⟨3973352,4227674⟩,
  ⟨3973266,4227593⟩,
  ⟨3973180,4227512⟩
]

theorem screenA433200Block05504_05536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05504 screenA433200Boundary05536 screenA433200Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5504 screenA433200Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05536_05568 : List CellEndpoint := [
  ⟨3973094,4227430⟩,
  ⟨3973008,4227349⟩,
  ⟨3972922,4227268⟩,
  ⟨3972836,4227186⟩,
  ⟨3972750,4227105⟩,
  ⟨3972664,4227024⟩,
  ⟨3972578,4226943⟩,
  ⟨3972492,4226861⟩,
  ⟨3972406,4226780⟩,
  ⟨3972320,4226699⟩,
  ⟨3972234,4226618⟩,
  ⟨3972148,4226537⟩,
  ⟨3972062,4226455⟩,
  ⟨3971976,4226374⟩,
  ⟨3971891,4226293⟩,
  ⟨3971805,4226212⟩,
  ⟨3971719,4226131⟩,
  ⟨3971633,4226050⟩,
  ⟨3971547,4225969⟩,
  ⟨3971461,4225888⟩,
  ⟨3971376,4225807⟩,
  ⟨3971290,4225726⟩,
  ⟨3971204,4225645⟩,
  ⟨3971118,4225564⟩,
  ⟨3971033,4225483⟩,
  ⟨3970947,4225402⟩,
  ⟨3970861,4225321⟩,
  ⟨3970776,4225240⟩,
  ⟨3970690,4225159⟩,
  ⟨3970604,4225078⟩,
  ⟨3970519,4224997⟩,
  ⟨3970433,4224916⟩
]

theorem screenA433200Block05536_05568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05536 screenA433200Boundary05568 screenA433200Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5536 screenA433200Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05568_05600 : List CellEndpoint := [
  ⟨3970348,4224835⟩,
  ⟨3970262,4224754⟩,
  ⟨3970176,4224673⟩,
  ⟨3970091,4224592⟩,
  ⟨3970005,4224511⟩,
  ⟨3969920,4224431⟩,
  ⟨3969834,4224350⟩,
  ⟨3969749,4224269⟩,
  ⟨3969663,4224188⟩,
  ⟨3969578,4224107⟩,
  ⟨3969492,4224027⟩,
  ⟨3969407,4223946⟩,
  ⟨3969321,4223865⟩,
  ⟨3969236,4223784⟩,
  ⟨3969151,4223704⟩,
  ⟨3969065,4223623⟩,
  ⟨3968980,4223542⟩,
  ⟨3968894,4223462⟩,
  ⟨3968809,4223381⟩,
  ⟨3968724,4223300⟩,
  ⟨3968638,4223220⟩,
  ⟨3968553,4223139⟩,
  ⟨3968468,4223058⟩,
  ⟨3968382,4222978⟩,
  ⟨3968297,4222897⟩,
  ⟨3968212,4222817⟩,
  ⟨3968127,4222736⟩,
  ⟨3968041,4222656⟩,
  ⟨3967956,4222575⟩,
  ⟨3967871,4222495⟩,
  ⟨3967786,4222414⟩,
  ⟨3967701,4222334⟩
]

theorem screenA433200Block05568_05600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05568 screenA433200Boundary05600 screenA433200Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5568 screenA433200Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05600_05632 : List CellEndpoint := [
  ⟨3967615,4222253⟩,
  ⟨3967530,4222173⟩,
  ⟨3967445,4222092⟩,
  ⟨3967360,4222012⟩,
  ⟨3967275,4221931⟩,
  ⟨3967190,4221851⟩,
  ⟨3967105,4221770⟩,
  ⟨3967020,4221690⟩,
  ⟨3966935,4221610⟩,
  ⟨3966849,4221529⟩,
  ⟨3966764,4221449⟩,
  ⟨3966679,4221369⟩,
  ⟨3966594,4221288⟩,
  ⟨3966509,4221208⟩,
  ⟨3966424,4221128⟩,
  ⟨3966339,4221047⟩,
  ⟨3966255,4220967⟩,
  ⟨3966170,4220887⟩,
  ⟨3966085,4220807⟩,
  ⟨3966000,4220726⟩,
  ⟨3965915,4220646⟩,
  ⟨3965830,4220566⟩,
  ⟨3965745,4220486⟩,
  ⟨3965660,4220406⟩,
  ⟨3965575,4220325⟩,
  ⟨3965491,4220245⟩,
  ⟨3965406,4220165⟩,
  ⟨3965321,4220085⟩,
  ⟨3965236,4220005⟩,
  ⟨3965151,4219925⟩,
  ⟨3965067,4219845⟩,
  ⟨3964982,4219765⟩
]

theorem screenA433200Block05600_05632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05600 screenA433200Boundary05632 screenA433200Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5600 screenA433200Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05120_05184 : List CellEndpoint := screenA433200Rows05120_05152++screenA433200Rows05152_05184
theorem screenA433200Block05120_05184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary05184 screenA433200Rows05120_05184 :=
  screenA433200Block05120_05152.append screenA433200Block05152_05184

def screenA433200Rows05184_05248 : List CellEndpoint := screenA433200Rows05184_05216++screenA433200Rows05216_05248
theorem screenA433200Block05184_05248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05184 screenA433200Boundary05248 screenA433200Rows05184_05248 :=
  screenA433200Block05184_05216.append screenA433200Block05216_05248

def screenA433200Rows05120_05248 : List CellEndpoint := screenA433200Rows05120_05184++screenA433200Rows05184_05248
theorem screenA433200Block05120_05248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary05248 screenA433200Rows05120_05248 :=
  screenA433200Block05120_05184.append screenA433200Block05184_05248

def screenA433200Rows05248_05312 : List CellEndpoint := screenA433200Rows05248_05280++screenA433200Rows05280_05312
theorem screenA433200Block05248_05312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05248 screenA433200Boundary05312 screenA433200Rows05248_05312 :=
  screenA433200Block05248_05280.append screenA433200Block05280_05312

def screenA433200Rows05312_05376 : List CellEndpoint := screenA433200Rows05312_05344++screenA433200Rows05344_05376
theorem screenA433200Block05312_05376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05312 screenA433200Boundary05376 screenA433200Rows05312_05376 :=
  screenA433200Block05312_05344.append screenA433200Block05344_05376

def screenA433200Rows05248_05376 : List CellEndpoint := screenA433200Rows05248_05312++screenA433200Rows05312_05376
theorem screenA433200Block05248_05376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05248 screenA433200Boundary05376 screenA433200Rows05248_05376 :=
  screenA433200Block05248_05312.append screenA433200Block05312_05376

def screenA433200Rows05120_05376 : List CellEndpoint := screenA433200Rows05120_05248++screenA433200Rows05248_05376
theorem screenA433200Block05120_05376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary05376 screenA433200Rows05120_05376 :=
  screenA433200Block05120_05248.append screenA433200Block05248_05376

def screenA433200Rows05376_05440 : List CellEndpoint := screenA433200Rows05376_05408++screenA433200Rows05408_05440
theorem screenA433200Block05376_05440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05376 screenA433200Boundary05440 screenA433200Rows05376_05440 :=
  screenA433200Block05376_05408.append screenA433200Block05408_05440

def screenA433200Rows05440_05504 : List CellEndpoint := screenA433200Rows05440_05472++screenA433200Rows05472_05504
theorem screenA433200Block05440_05504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05440 screenA433200Boundary05504 screenA433200Rows05440_05504 :=
  screenA433200Block05440_05472.append screenA433200Block05472_05504

def screenA433200Rows05376_05504 : List CellEndpoint := screenA433200Rows05376_05440++screenA433200Rows05440_05504
theorem screenA433200Block05376_05504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05376 screenA433200Boundary05504 screenA433200Rows05376_05504 :=
  screenA433200Block05376_05440.append screenA433200Block05440_05504

def screenA433200Rows05504_05568 : List CellEndpoint := screenA433200Rows05504_05536++screenA433200Rows05536_05568
theorem screenA433200Block05504_05568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05504 screenA433200Boundary05568 screenA433200Rows05504_05568 :=
  screenA433200Block05504_05536.append screenA433200Block05536_05568

def screenA433200Rows05568_05632 : List CellEndpoint := screenA433200Rows05568_05600++screenA433200Rows05600_05632
theorem screenA433200Block05568_05632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05568 screenA433200Boundary05632 screenA433200Rows05568_05632 :=
  screenA433200Block05568_05600.append screenA433200Block05600_05632

def screenA433200Rows05504_05632 : List CellEndpoint := screenA433200Rows05504_05568++screenA433200Rows05568_05632
theorem screenA433200Block05504_05632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05504 screenA433200Boundary05632 screenA433200Rows05504_05632 :=
  screenA433200Block05504_05568.append screenA433200Block05568_05632

def screenA433200Rows05376_05632 : List CellEndpoint := screenA433200Rows05376_05504++screenA433200Rows05504_05632
theorem screenA433200Block05376_05632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05376 screenA433200Boundary05632 screenA433200Rows05376_05632 :=
  screenA433200Block05376_05504.append screenA433200Block05504_05632

def screenA433200Rows05120_05632 : List CellEndpoint := screenA433200Rows05120_05376++screenA433200Rows05376_05632
theorem screenA433200Block05120_05632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary05632 screenA433200Rows05120_05632 :=
  screenA433200Block05120_05376.append screenA433200Block05376_05632

end V8.RealModel.ScreenGrid
