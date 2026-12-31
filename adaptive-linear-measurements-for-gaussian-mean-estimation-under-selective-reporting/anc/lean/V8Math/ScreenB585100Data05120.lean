import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows05120_05152 : List CellEndpoint := [
  ⟨4083620,4332039⟩,
  ⟨4083530,4331953⟩,
  ⟨4083439,4331867⟩,
  ⟨4083348,4331781⟩,
  ⟨4083258,4331695⟩,
  ⟨4083167,4331609⟩,
  ⟨4083076,4331523⟩,
  ⟨4082986,4331438⟩,
  ⟨4082895,4331352⟩,
  ⟨4082805,4331266⟩,
  ⟨4082714,4331180⟩,
  ⟨4082623,4331094⟩,
  ⟨4082533,4331008⟩,
  ⟨4082442,4330923⟩,
  ⟨4082352,4330837⟩,
  ⟨4082261,4330751⟩,
  ⟨4082171,4330665⟩,
  ⟨4082080,4330580⟩,
  ⟨4081990,4330494⟩,
  ⟨4081900,4330408⟩,
  ⟨4081809,4330323⟩,
  ⟨4081719,4330237⟩,
  ⟨4081628,4330151⟩,
  ⟨4081538,4330066⟩,
  ⟨4081448,4329980⟩,
  ⟨4081357,4329894⟩,
  ⟨4081267,4329809⟩,
  ⟨4081177,4329723⟩,
  ⟨4081086,4329638⟩,
  ⟨4080996,4329552⟩,
  ⟨4080906,4329466⟩,
  ⟨4080816,4329381⟩
]

theorem screenB585100Block05120_05152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary05152 screenB585100Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5120 screenB585100Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05152_05184 : List CellEndpoint := [
  ⟨4080725,4329295⟩,
  ⟨4080635,4329210⟩,
  ⟨4080545,4329124⟩,
  ⟨4080455,4329039⟩,
  ⟨4080365,4328954⟩,
  ⟨4080274,4328868⟩,
  ⟨4080184,4328783⟩,
  ⟨4080094,4328697⟩,
  ⟨4080004,4328612⟩,
  ⟨4079914,4328527⟩,
  ⟨4079824,4328441⟩,
  ⟨4079734,4328356⟩,
  ⟨4079644,4328271⟩,
  ⟨4079554,4328185⟩,
  ⟨4079464,4328100⟩,
  ⟨4079374,4328015⟩,
  ⟨4079284,4327929⟩,
  ⟨4079194,4327844⟩,
  ⟨4079104,4327759⟩,
  ⟨4079014,4327674⟩,
  ⟨4078924,4327588⟩,
  ⟨4078834,4327503⟩,
  ⟨4078744,4327418⟩,
  ⟨4078655,4327333⟩,
  ⟨4078565,4327248⟩,
  ⟨4078475,4327163⟩,
  ⟨4078385,4327078⟩,
  ⟨4078295,4326992⟩,
  ⟨4078205,4326907⟩,
  ⟨4078116,4326822⟩,
  ⟨4078026,4326737⟩,
  ⟨4077936,4326652⟩
]

theorem screenB585100Block05152_05184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05152 screenB585100Boundary05184 screenB585100Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5152 screenB585100Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05184_05216 : List CellEndpoint := [
  ⟨4077846,4326567⟩,
  ⟨4077757,4326482⟩,
  ⟨4077667,4326397⟩,
  ⟨4077577,4326312⟩,
  ⟨4077488,4326227⟩,
  ⟨4077398,4326142⟩,
  ⟨4077308,4326057⟩,
  ⟨4077219,4325972⟩,
  ⟨4077129,4325888⟩,
  ⟨4077040,4325803⟩,
  ⟨4076950,4325718⟩,
  ⟨4076860,4325633⟩,
  ⟨4076771,4325548⟩,
  ⟨4076681,4325463⟩,
  ⟨4076592,4325378⟩,
  ⟨4076502,4325294⟩,
  ⟨4076413,4325209⟩,
  ⟨4076323,4325124⟩,
  ⟨4076234,4325039⟩,
  ⟨4076145,4324954⟩,
  ⟨4076055,4324870⟩,
  ⟨4075966,4324785⟩,
  ⟨4075876,4324700⟩,
  ⟨4075787,4324616⟩,
  ⟨4075698,4324531⟩,
  ⟨4075608,4324446⟩,
  ⟨4075519,4324362⟩,
  ⟨4075430,4324277⟩,
  ⟨4075340,4324192⟩,
  ⟨4075251,4324108⟩,
  ⟨4075162,4324023⟩,
  ⟨4075073,4323939⟩
]

theorem screenB585100Block05184_05216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05184 screenB585100Boundary05216 screenB585100Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5184 screenB585100Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05216_05248 : List CellEndpoint := [
  ⟨4074983,4323854⟩,
  ⟨4074894,4323770⟩,
  ⟨4074805,4323685⟩,
  ⟨4074716,4323601⟩,
  ⟨4074627,4323516⟩,
  ⟨4074537,4323432⟩,
  ⟨4074448,4323347⟩,
  ⟨4074359,4323263⟩,
  ⟨4074270,4323178⟩,
  ⟨4074181,4323094⟩,
  ⟨4074092,4323009⟩,
  ⟨4074003,4322925⟩,
  ⟨4073914,4322841⟩,
  ⟨4073825,4322756⟩,
  ⟨4073736,4322672⟩,
  ⟨4073647,4322588⟩,
  ⟨4073558,4322503⟩,
  ⟨4073469,4322419⟩,
  ⟨4073380,4322335⟩,
  ⟨4073291,4322250⟩,
  ⟨4073202,4322166⟩,
  ⟨4073113,4322082⟩,
  ⟨4073024,4321998⟩,
  ⟨4072935,4321913⟩,
  ⟨4072846,4321829⟩,
  ⟨4072757,4321745⟩,
  ⟨4072669,4321661⟩,
  ⟨4072580,4321577⟩,
  ⟨4072491,4321493⟩,
  ⟨4072402,4321408⟩,
  ⟨4072313,4321324⟩,
  ⟨4072225,4321240⟩
]

theorem screenB585100Block05216_05248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05216 screenB585100Boundary05248 screenB585100Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5216 screenB585100Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05248_05280 : List CellEndpoint := [
  ⟨4072136,4321156⟩,
  ⟨4072047,4321072⟩,
  ⟨4071958,4320988⟩,
  ⟨4071870,4320904⟩,
  ⟨4071781,4320820⟩,
  ⟨4071692,4320736⟩,
  ⟨4071604,4320652⟩,
  ⟨4071515,4320568⟩,
  ⟨4071427,4320484⟩,
  ⟨4071338,4320400⟩,
  ⟨4071249,4320316⟩,
  ⟨4071161,4320232⟩,
  ⟨4071072,4320148⟩,
  ⟨4070984,4320064⟩,
  ⟨4070895,4319981⟩,
  ⟨4070807,4319897⟩,
  ⟨4070718,4319813⟩,
  ⟨4070630,4319729⟩,
  ⟨4070541,4319645⟩,
  ⟨4070453,4319561⟩,
  ⟨4070364,4319478⟩,
  ⟨4070276,4319394⟩,
  ⟨4070187,4319310⟩,
  ⟨4070099,4319226⟩,
  ⟨4070011,4319142⟩,
  ⟨4069922,4319059⟩,
  ⟨4069834,4318975⟩,
  ⟨4069745,4318891⟩,
  ⟨4069657,4318808⟩,
  ⟨4069569,4318724⟩,
  ⟨4069481,4318640⟩,
  ⟨4069392,4318557⟩
]

theorem screenB585100Block05248_05280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05248 screenB585100Boundary05280 screenB585100Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5248 screenB585100Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05280_05312 : List CellEndpoint := [
  ⟨4069304,4318473⟩,
  ⟨4069216,4318389⟩,
  ⟨4069128,4318306⟩,
  ⟨4069039,4318222⟩,
  ⟨4068951,4318139⟩,
  ⟨4068863,4318055⟩,
  ⟨4068775,4317972⟩,
  ⟨4068687,4317888⟩,
  ⟨4068598,4317805⟩,
  ⟨4068510,4317721⟩,
  ⟨4068422,4317638⟩,
  ⟨4068334,4317554⟩,
  ⟨4068246,4317471⟩,
  ⟨4068158,4317387⟩,
  ⟨4068070,4317304⟩,
  ⟨4067982,4317220⟩,
  ⟨4067894,4317137⟩,
  ⟨4067806,4317054⟩,
  ⟨4067718,4316970⟩,
  ⟨4067630,4316887⟩,
  ⟨4067542,4316804⟩,
  ⟨4067454,4316720⟩,
  ⟨4067366,4316637⟩,
  ⟨4067278,4316554⟩,
  ⟨4067190,4316470⟩,
  ⟨4067102,4316387⟩,
  ⟨4067014,4316304⟩,
  ⟨4066926,4316221⟩,
  ⟨4066839,4316137⟩,
  ⟨4066751,4316054⟩,
  ⟨4066663,4315971⟩,
  ⟨4066575,4315888⟩
]

theorem screenB585100Block05280_05312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05280 screenB585100Boundary05312 screenB585100Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5280 screenB585100Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05312_05344 : List CellEndpoint := [
  ⟨4066487,4315805⟩,
  ⟨4066400,4315722⟩,
  ⟨4066312,4315638⟩,
  ⟨4066224,4315555⟩,
  ⟨4066136,4315472⟩,
  ⟨4066049,4315389⟩,
  ⟨4065961,4315306⟩,
  ⟨4065873,4315223⟩,
  ⟨4065786,4315140⟩,
  ⟨4065698,4315057⟩,
  ⟨4065610,4314974⟩,
  ⟨4065523,4314891⟩,
  ⟨4065435,4314808⟩,
  ⟨4065347,4314725⟩,
  ⟨4065260,4314642⟩,
  ⟨4065172,4314559⟩,
  ⟨4065085,4314476⟩,
  ⟨4064997,4314393⟩,
  ⟨4064910,4314310⟩,
  ⟨4064822,4314227⟩,
  ⟨4064735,4314144⟩,
  ⟨4064647,4314061⟩,
  ⟨4064560,4313979⟩,
  ⟨4064472,4313896⟩,
  ⟨4064385,4313813⟩,
  ⟨4064297,4313730⟩,
  ⟨4064210,4313647⟩,
  ⟨4064123,4313565⟩,
  ⟨4064035,4313482⟩,
  ⟨4063948,4313399⟩,
  ⟨4063861,4313316⟩,
  ⟨4063773,4313234⟩
]

theorem screenB585100Block05312_05344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05312 screenB585100Boundary05344 screenB585100Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5312 screenB585100Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05344_05376 : List CellEndpoint := [
  ⟨4063686,4313151⟩,
  ⟨4063599,4313068⟩,
  ⟨4063511,4312985⟩,
  ⟨4063424,4312903⟩,
  ⟨4063337,4312820⟩,
  ⟨4063250,4312737⟩,
  ⟨4063162,4312655⟩,
  ⟨4063075,4312572⟩,
  ⟨4062988,4312490⟩,
  ⟨4062901,4312407⟩,
  ⟨4062814,4312324⟩,
  ⟨4062726,4312242⟩,
  ⟨4062639,4312159⟩,
  ⟨4062552,4312077⟩,
  ⟨4062465,4311994⟩,
  ⟨4062378,4311912⟩,
  ⟨4062291,4311829⟩,
  ⟨4062204,4311747⟩,
  ⟨4062117,4311664⟩,
  ⟨4062030,4311582⟩,
  ⟨4061943,4311499⟩,
  ⟨4061856,4311417⟩,
  ⟨4061769,4311335⟩,
  ⟨4061682,4311252⟩,
  ⟨4061595,4311170⟩,
  ⟨4061508,4311087⟩,
  ⟨4061421,4311005⟩,
  ⟨4061334,4310923⟩,
  ⟨4061247,4310840⟩,
  ⟨4061160,4310758⟩,
  ⟨4061073,4310676⟩,
  ⟨4060986,4310594⟩
]

theorem screenB585100Block05344_05376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05344 screenB585100Boundary05376 screenB585100Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5344 screenB585100Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05376_05408 : List CellEndpoint := [
  ⟨4060899,4310511⟩,
  ⟨4060813,4310429⟩,
  ⟨4060726,4310347⟩,
  ⟨4060639,4310265⟩,
  ⟨4060552,4310182⟩,
  ⟨4060465,4310100⟩,
  ⟨4060379,4310018⟩,
  ⟨4060292,4309936⟩,
  ⟨4060205,4309854⟩,
  ⟨4060118,4309772⟩,
  ⟨4060032,4309689⟩,
  ⟨4059945,4309607⟩,
  ⟨4059858,4309525⟩,
  ⟨4059772,4309443⟩,
  ⟨4059685,4309361⟩,
  ⟨4059598,4309279⟩,
  ⟨4059512,4309197⟩,
  ⟨4059425,4309115⟩,
  ⟨4059339,4309033⟩,
  ⟨4059252,4308951⟩,
  ⟨4059165,4308869⟩,
  ⟨4059079,4308787⟩,
  ⟨4058992,4308705⟩,
  ⟨4058906,4308623⟩,
  ⟨4058819,4308541⟩,
  ⟨4058733,4308459⟩,
  ⟨4058646,4308377⟩,
  ⟨4058560,4308295⟩,
  ⟨4058473,4308213⟩,
  ⟨4058387,4308132⟩,
  ⟨4058300,4308050⟩,
  ⟨4058214,4307968⟩
]

theorem screenB585100Block05376_05408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05376 screenB585100Boundary05408 screenB585100Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5376 screenB585100Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05408_05440 : List CellEndpoint := [
  ⟨4058128,4307886⟩,
  ⟨4058041,4307804⟩,
  ⟨4057955,4307722⟩,
  ⟨4057869,4307641⟩,
  ⟨4057782,4307559⟩,
  ⟨4057696,4307477⟩,
  ⟨4057610,4307395⟩,
  ⟨4057523,4307314⟩,
  ⟨4057437,4307232⟩,
  ⟨4057351,4307150⟩,
  ⟨4057265,4307068⟩,
  ⟨4057178,4306987⟩,
  ⟨4057092,4306905⟩,
  ⟨4057006,4306823⟩,
  ⟨4056920,4306742⟩,
  ⟨4056833,4306660⟩,
  ⟨4056747,4306579⟩,
  ⟨4056661,4306497⟩,
  ⟨4056575,4306415⟩,
  ⟨4056489,4306334⟩,
  ⟨4056403,4306252⟩,
  ⟨4056317,4306171⟩,
  ⟨4056231,4306089⟩,
  ⟨4056145,4306008⟩,
  ⟨4056058,4305926⟩,
  ⟨4055972,4305845⟩,
  ⟨4055886,4305763⟩,
  ⟨4055800,4305682⟩,
  ⟨4055714,4305600⟩,
  ⟨4055628,4305519⟩,
  ⟨4055542,4305438⟩,
  ⟨4055457,4305356⟩
]

theorem screenB585100Block05408_05440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05408 screenB585100Boundary05440 screenB585100Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5408 screenB585100Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05440_05472 : List CellEndpoint := [
  ⟨4055371,4305275⟩,
  ⟨4055285,4305193⟩,
  ⟨4055199,4305112⟩,
  ⟨4055113,4305031⟩,
  ⟨4055027,4304949⟩,
  ⟨4054941,4304868⟩,
  ⟨4054855,4304787⟩,
  ⟨4054769,4304705⟩,
  ⟨4054684,4304624⟩,
  ⟨4054598,4304543⟩,
  ⟨4054512,4304462⟩,
  ⟨4054426,4304380⟩,
  ⟨4054340,4304299⟩,
  ⟨4054255,4304218⟩,
  ⟨4054169,4304137⟩,
  ⟨4054083,4304055⟩,
  ⟨4053997,4303974⟩,
  ⟨4053912,4303893⟩,
  ⟨4053826,4303812⟩,
  ⟨4053740,4303731⟩,
  ⟨4053655,4303650⟩,
  ⟨4053569,4303569⟩,
  ⟨4053483,4303488⟩,
  ⟨4053398,4303406⟩,
  ⟨4053312,4303325⟩,
  ⟨4053227,4303244⟩,
  ⟨4053141,4303163⟩,
  ⟨4053056,4303082⟩,
  ⟨4052970,4303001⟩,
  ⟨4052884,4302920⟩,
  ⟨4052799,4302839⟩,
  ⟨4052713,4302758⟩
]

theorem screenB585100Block05440_05472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05440 screenB585100Boundary05472 screenB585100Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5440 screenB585100Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05472_05504 : List CellEndpoint := [
  ⟨4052628,4302677⟩,
  ⟨4052542,4302596⟩,
  ⟨4052457,4302515⟩,
  ⟨4052372,4302435⟩,
  ⟨4052286,4302354⟩,
  ⟨4052201,4302273⟩,
  ⟨4052115,4302192⟩,
  ⟨4052030,4302111⟩,
  ⟨4051945,4302030⟩,
  ⟨4051859,4301949⟩,
  ⟨4051774,4301868⟩,
  ⟨4051688,4301788⟩,
  ⟨4051603,4301707⟩,
  ⟨4051518,4301626⟩,
  ⟨4051433,4301545⟩,
  ⟨4051347,4301465⟩,
  ⟨4051262,4301384⟩,
  ⟨4051177,4301303⟩,
  ⟨4051092,4301222⟩,
  ⟨4051006,4301142⟩,
  ⟨4050921,4301061⟩,
  ⟨4050836,4300980⟩,
  ⟨4050751,4300900⟩,
  ⟨4050666,4300819⟩,
  ⟨4050580,4300738⟩,
  ⟨4050495,4300658⟩,
  ⟨4050410,4300577⟩,
  ⟨4050325,4300496⟩,
  ⟨4050240,4300416⟩,
  ⟨4050155,4300335⟩,
  ⟨4050070,4300255⟩,
  ⟨4049985,4300174⟩
]

theorem screenB585100Block05472_05504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05472 screenB585100Boundary05504 screenB585100Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5472 screenB585100Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05504_05536 : List CellEndpoint := [
  ⟨4049900,4300094⟩,
  ⟨4049815,4300013⟩,
  ⟨4049730,4299933⟩,
  ⟨4049645,4299852⟩,
  ⟨4049560,4299772⟩,
  ⟨4049475,4299691⟩,
  ⟨4049390,4299611⟩,
  ⟨4049305,4299530⟩,
  ⟨4049220,4299450⟩,
  ⟨4049135,4299369⟩,
  ⟨4049050,4299289⟩,
  ⟨4048965,4299209⟩,
  ⟨4048880,4299128⟩,
  ⟨4048795,4299048⟩,
  ⟨4048710,4298968⟩,
  ⟨4048626,4298887⟩,
  ⟨4048541,4298807⟩,
  ⟨4048456,4298727⟩,
  ⟨4048371,4298646⟩,
  ⟨4048286,4298566⟩,
  ⟨4048202,4298486⟩,
  ⟨4048117,4298406⟩,
  ⟨4048032,4298325⟩,
  ⟨4047947,4298245⟩,
  ⟨4047863,4298165⟩,
  ⟨4047778,4298085⟩,
  ⟨4047693,4298004⟩,
  ⟨4047609,4297924⟩,
  ⟨4047524,4297844⟩,
  ⟨4047439,4297764⟩,
  ⟨4047355,4297684⟩,
  ⟨4047270,4297604⟩
]

theorem screenB585100Block05504_05536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05504 screenB585100Boundary05536 screenB585100Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5504 screenB585100Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05536_05568 : List CellEndpoint := [
  ⟨4047185,4297524⟩,
  ⟨4047101,4297444⟩,
  ⟨4047016,4297363⟩,
  ⟨4046932,4297283⟩,
  ⟨4046847,4297203⟩,
  ⟨4046763,4297123⟩,
  ⟨4046678,4297043⟩,
  ⟨4046593,4296963⟩,
  ⟨4046509,4296883⟩,
  ⟨4046425,4296803⟩,
  ⟨4046340,4296723⟩,
  ⟨4046256,4296643⟩,
  ⟨4046171,4296563⟩,
  ⟨4046087,4296483⟩,
  ⟨4046002,4296403⟩,
  ⟨4045918,4296324⟩,
  ⟨4045833,4296244⟩,
  ⟨4045749,4296164⟩,
  ⟨4045665,4296084⟩,
  ⟨4045580,4296004⟩,
  ⟨4045496,4295924⟩,
  ⟨4045412,4295844⟩,
  ⟨4045327,4295764⟩,
  ⟨4045243,4295685⟩,
  ⟨4045159,4295605⟩,
  ⟨4045075,4295525⟩,
  ⟨4044990,4295445⟩,
  ⟨4044906,4295366⟩,
  ⟨4044822,4295286⟩,
  ⟨4044738,4295206⟩,
  ⟨4044653,4295126⟩,
  ⟨4044569,4295047⟩
]

theorem screenB585100Block05536_05568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05536 screenB585100Boundary05568 screenB585100Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5536 screenB585100Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05568_05600 : List CellEndpoint := [
  ⟨4044485,4294967⟩,
  ⟨4044401,4294887⟩,
  ⟨4044317,4294808⟩,
  ⟨4044233,4294728⟩,
  ⟨4044149,4294648⟩,
  ⟨4044064,4294569⟩,
  ⟨4043980,4294489⟩,
  ⟨4043896,4294409⟩,
  ⟨4043812,4294330⟩,
  ⟨4043728,4294250⟩,
  ⟨4043644,4294171⟩,
  ⟨4043560,4294091⟩,
  ⟨4043476,4294012⟩,
  ⟨4043392,4293932⟩,
  ⟨4043308,4293853⟩,
  ⟨4043224,4293773⟩,
  ⟨4043140,4293694⟩,
  ⟨4043056,4293614⟩,
  ⟨4042972,4293535⟩,
  ⟨4042888,4293455⟩,
  ⟨4042805,4293376⟩,
  ⟨4042721,4293296⟩,
  ⟨4042637,4293217⟩,
  ⟨4042553,4293138⟩,
  ⟨4042469,4293058⟩,
  ⟨4042385,4292979⟩,
  ⟨4042301,4292899⟩,
  ⟨4042218,4292820⟩,
  ⟨4042134,4292741⟩,
  ⟨4042050,4292661⟩,
  ⟨4041966,4292582⟩,
  ⟨4041882,4292503⟩
]

theorem screenB585100Block05568_05600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05568 screenB585100Boundary05600 screenB585100Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5568 screenB585100Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05600_05632 : List CellEndpoint := [
  ⟨4041799,4292424⟩,
  ⟨4041715,4292344⟩,
  ⟨4041631,4292265⟩,
  ⟨4041548,4292186⟩,
  ⟨4041464,4292107⟩,
  ⟨4041380,4292027⟩,
  ⟨4041297,4291948⟩,
  ⟨4041213,4291869⟩,
  ⟨4041129,4291790⟩,
  ⟨4041046,4291711⟩,
  ⟨4040962,4291631⟩,
  ⟨4040878,4291552⟩,
  ⟨4040795,4291473⟩,
  ⟨4040711,4291394⟩,
  ⟨4040628,4291315⟩,
  ⟨4040544,4291236⟩,
  ⟨4040461,4291157⟩,
  ⟨4040377,4291078⟩,
  ⟨4040294,4290999⟩,
  ⟨4040210,4290920⟩,
  ⟨4040127,4290841⟩,
  ⟨4040043,4290762⟩,
  ⟨4039960,4290683⟩,
  ⟨4039876,4290604⟩,
  ⟨4039793,4290525⟩,
  ⟨4039709,4290446⟩,
  ⟨4039626,4290367⟩,
  ⟨4039543,4290288⟩,
  ⟨4039459,4290209⟩,
  ⟨4039376,4290130⟩,
  ⟨4039293,4290051⟩,
  ⟨4039209,4289972⟩
]

theorem screenB585100Block05600_05632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05600 screenB585100Boundary05632 screenB585100Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5600 screenB585100Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05632_05664 : List CellEndpoint := [
  ⟨4039126,4289893⟩,
  ⟨4039043,4289814⟩,
  ⟨4038959,4289736⟩,
  ⟨4038876,4289657⟩,
  ⟨4038793,4289578⟩,
  ⟨4038709,4289499⟩,
  ⟨4038626,4289420⟩,
  ⟨4038543,4289342⟩,
  ⟨4038460,4289263⟩,
  ⟨4038377,4289184⟩,
  ⟨4038293,4289105⟩,
  ⟨4038210,4289027⟩,
  ⟨4038127,4288948⟩,
  ⟨4038044,4288869⟩,
  ⟨4037961,4288790⟩,
  ⟨4037878,4288712⟩,
  ⟨4037795,4288633⟩,
  ⟨4037711,4288554⟩,
  ⟨4037628,4288476⟩,
  ⟨4037545,4288397⟩,
  ⟨4037462,4288318⟩,
  ⟨4037379,4288240⟩,
  ⟨4037296,4288161⟩,
  ⟨4037213,4288083⟩,
  ⟨4037130,4288004⟩,
  ⟨4037047,4287926⟩,
  ⟨4036964,4287847⟩,
  ⟨4036881,4287768⟩,
  ⟨4036798,4287690⟩,
  ⟨4036715,4287611⟩,
  ⟨4036632,4287533⟩,
  ⟨4036550,4287454⟩
]

theorem screenB585100Block05632_05664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05632 screenB585100Boundary05664 screenB585100Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5632 screenB585100Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05664_05696 : List CellEndpoint := [
  ⟨4036467,4287376⟩,
  ⟨4036384,4287298⟩,
  ⟨4036301,4287219⟩,
  ⟨4036218,4287141⟩,
  ⟨4036135,4287062⟩,
  ⟨4036052,4286984⟩,
  ⟨4035970,4286905⟩,
  ⟨4035887,4286827⟩,
  ⟨4035804,4286749⟩,
  ⟨4035721,4286670⟩,
  ⟨4035638,4286592⟩,
  ⟨4035556,4286514⟩,
  ⟨4035473,4286435⟩,
  ⟨4035390,4286357⟩,
  ⟨4035307,4286279⟩,
  ⟨4035225,4286200⟩,
  ⟨4035142,4286122⟩,
  ⟨4035059,4286044⟩,
  ⟨4034977,4285966⟩,
  ⟨4034894,4285887⟩,
  ⟨4034811,4285809⟩,
  ⟨4034729,4285731⟩,
  ⟨4034646,4285653⟩,
  ⟨4034564,4285575⟩,
  ⟨4034481,4285496⟩,
  ⟨4034398,4285418⟩,
  ⟨4034316,4285340⟩,
  ⟨4034233,4285262⟩,
  ⟨4034151,4285184⟩,
  ⟨4034068,4285106⟩,
  ⟨4033986,4285028⟩,
  ⟨4033903,4284950⟩
]

theorem screenB585100Block05664_05696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05664 screenB585100Boundary05696 screenB585100Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5664 screenB585100Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05696_05728 : List CellEndpoint := [
  ⟨4033821,4284872⟩,
  ⟨4033738,4284794⟩,
  ⟨4033656,4284715⟩,
  ⟨4033573,4284637⟩,
  ⟨4033491,4284559⟩,
  ⟨4033409,4284481⟩,
  ⟨4033326,4284403⟩,
  ⟨4033244,4284325⟩,
  ⟨4033161,4284247⟩,
  ⟨4033079,4284170⟩,
  ⟨4032997,4284092⟩,
  ⟨4032914,4284014⟩,
  ⟨4032832,4283936⟩,
  ⟨4032750,4283858⟩,
  ⟨4032667,4283780⟩,
  ⟨4032585,4283702⟩,
  ⟨4032503,4283624⟩,
  ⟨4032421,4283546⟩,
  ⟨4032338,4283468⟩,
  ⟨4032256,4283391⟩,
  ⟨4032174,4283313⟩,
  ⟨4032092,4283235⟩,
  ⟨4032009,4283157⟩,
  ⟨4031927,4283079⟩,
  ⟨4031845,4283002⟩,
  ⟨4031763,4282924⟩,
  ⟨4031681,4282846⟩,
  ⟨4031599,4282768⟩,
  ⟨4031516,4282691⟩,
  ⟨4031434,4282613⟩,
  ⟨4031352,4282535⟩,
  ⟨4031270,4282458⟩
]

theorem screenB585100Block05696_05728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05696 screenB585100Boundary05728 screenB585100Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5696 screenB585100Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05728_05760 : List CellEndpoint := [
  ⟨4031188,4282380⟩,
  ⟨4031106,4282302⟩,
  ⟨4031024,4282225⟩,
  ⟨4030942,4282147⟩,
  ⟨4030860,4282069⟩,
  ⟨4030778,4281992⟩,
  ⟨4030696,4281914⟩,
  ⟨4030614,4281836⟩,
  ⟨4030532,4281759⟩,
  ⟨4030450,4281681⟩,
  ⟨4030368,4281604⟩,
  ⟨4030286,4281526⟩,
  ⟨4030204,4281449⟩,
  ⟨4030122,4281371⟩,
  ⟨4030040,4281294⟩,
  ⟨4029959,4281216⟩,
  ⟨4029877,4281139⟩,
  ⟨4029795,4281061⟩,
  ⟨4029713,4280984⟩,
  ⟨4029631,4280906⟩,
  ⟨4029549,4280829⟩,
  ⟨4029468,4280751⟩,
  ⟨4029386,4280674⟩,
  ⟨4029304,4280597⟩,
  ⟨4029222,4280519⟩,
  ⟨4029140,4280442⟩,
  ⟨4029059,4280365⟩,
  ⟨4028977,4280287⟩,
  ⟨4028895,4280210⟩,
  ⟨4028814,4280133⟩,
  ⟨4028732,4280055⟩,
  ⟨4028650,4279978⟩
]

theorem screenB585100Block05728_05760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05728 screenB585100Boundary05760 screenB585100Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5728 screenB585100Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05760_05792 : List CellEndpoint := [
  ⟨4028568,4279901⟩,
  ⟨4028487,4279823⟩,
  ⟨4028405,4279746⟩,
  ⟨4028324,4279669⟩,
  ⟨4028242,4279592⟩,
  ⟨4028160,4279514⟩,
  ⟨4028079,4279437⟩,
  ⟨4027997,4279360⟩,
  ⟨4027916,4279283⟩,
  ⟨4027834,4279206⟩,
  ⟨4027753,4279129⟩,
  ⟨4027671,4279051⟩,
  ⟨4027589,4278974⟩,
  ⟨4027508,4278897⟩,
  ⟨4027426,4278820⟩,
  ⟨4027345,4278743⟩,
  ⟨4027264,4278666⟩,
  ⟨4027182,4278589⟩,
  ⟨4027101,4278512⟩,
  ⟨4027019,4278435⟩,
  ⟨4026938,4278358⟩,
  ⟨4026856,4278281⟩,
  ⟨4026775,4278203⟩,
  ⟨4026694,4278126⟩,
  ⟨4026612,4278049⟩,
  ⟨4026531,4277972⟩,
  ⟨4026450,4277896⟩,
  ⟨4026368,4277819⟩,
  ⟨4026287,4277742⟩,
  ⟨4026206,4277665⟩,
  ⟨4026124,4277588⟩,
  ⟨4026043,4277511⟩
]

theorem screenB585100Block05760_05792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05760 screenB585100Boundary05792 screenB585100Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5760 screenB585100Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05792_05824 : List CellEndpoint := [
  ⟨4025962,4277434⟩,
  ⟨4025881,4277357⟩,
  ⟨4025799,4277280⟩,
  ⟨4025718,4277203⟩,
  ⟨4025637,4277126⟩,
  ⟨4025556,4277050⟩,
  ⟨4025475,4276973⟩,
  ⟨4025393,4276896⟩,
  ⟨4025312,4276819⟩,
  ⟨4025231,4276742⟩,
  ⟨4025150,4276666⟩,
  ⟨4025069,4276589⟩,
  ⟨4024988,4276512⟩,
  ⟨4024907,4276435⟩,
  ⟨4024825,4276359⟩,
  ⟨4024744,4276282⟩,
  ⟨4024663,4276205⟩,
  ⟨4024582,4276129⟩,
  ⟨4024501,4276052⟩,
  ⟨4024420,4275975⟩,
  ⟨4024339,4275899⟩,
  ⟨4024258,4275822⟩,
  ⟨4024177,4275745⟩,
  ⟨4024096,4275669⟩,
  ⟨4024015,4275592⟩,
  ⟨4023934,4275515⟩,
  ⟨4023853,4275439⟩,
  ⟨4023772,4275362⟩,
  ⟨4023692,4275286⟩,
  ⟨4023611,4275209⟩,
  ⟨4023530,4275133⟩,
  ⟨4023449,4275056⟩
]

theorem screenB585100Block05792_05824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05792 screenB585100Boundary05824 screenB585100Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5792 screenB585100Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05824_05856 : List CellEndpoint := [
  ⟨4023368,4274980⟩,
  ⟨4023287,4274903⟩,
  ⟨4023206,4274827⟩,
  ⟨4023125,4274750⟩,
  ⟨4023045,4274674⟩,
  ⟨4022964,4274597⟩,
  ⟨4022883,4274521⟩,
  ⟨4022802,4274444⟩,
  ⟨4022721,4274368⟩,
  ⟨4022641,4274291⟩,
  ⟨4022560,4274215⟩,
  ⟨4022479,4274139⟩,
  ⟨4022399,4274062⟩,
  ⟨4022318,4273986⟩,
  ⟨4022237,4273910⟩,
  ⟨4022156,4273833⟩,
  ⟨4022076,4273757⟩,
  ⟨4021995,4273681⟩,
  ⟨4021915,4273604⟩,
  ⟨4021834,4273528⟩,
  ⟨4021753,4273452⟩,
  ⟨4021673,4273375⟩,
  ⟨4021592,4273299⟩,
  ⟨4021511,4273223⟩,
  ⟨4021431,4273147⟩,
  ⟨4021350,4273070⟩,
  ⟨4021270,4272994⟩,
  ⟨4021189,4272918⟩,
  ⟨4021109,4272842⟩,
  ⟨4021028,4272766⟩,
  ⟨4020948,4272690⟩,
  ⟨4020867,4272613⟩
]

theorem screenB585100Block05824_05856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05824 screenB585100Boundary05856 screenB585100Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5824 screenB585100Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05856_05888 : List CellEndpoint := [
  ⟨4020787,4272537⟩,
  ⟨4020706,4272461⟩,
  ⟨4020626,4272385⟩,
  ⟨4020545,4272309⟩,
  ⟨4020465,4272233⟩,
  ⟨4020385,4272157⟩,
  ⟨4020304,4272081⟩,
  ⟨4020224,4272005⟩,
  ⟨4020143,4271929⟩,
  ⟨4020063,4271853⟩,
  ⟨4019983,4271777⟩,
  ⟨4019902,4271701⟩,
  ⟨4019822,4271625⟩,
  ⟨4019742,4271549⟩,
  ⟨4019661,4271473⟩,
  ⟨4019581,4271397⟩,
  ⟨4019501,4271321⟩,
  ⟨4019421,4271245⟩,
  ⟨4019340,4271169⟩,
  ⟨4019260,4271093⟩,
  ⟨4019180,4271017⟩,
  ⟨4019100,4270941⟩,
  ⟨4019019,4270865⟩,
  ⟨4018939,4270789⟩,
  ⟨4018859,4270714⟩,
  ⟨4018779,4270638⟩,
  ⟨4018699,4270562⟩,
  ⟨4018619,4270486⟩,
  ⟨4018538,4270410⟩,
  ⟨4018458,4270334⟩,
  ⟨4018378,4270259⟩,
  ⟨4018298,4270183⟩
]

theorem screenB585100Block05856_05888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05856 screenB585100Boundary05888 screenB585100Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5856 screenB585100Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05888_05920 : List CellEndpoint := [
  ⟨4018218,4270107⟩,
  ⟨4018138,4270031⟩,
  ⟨4018058,4269956⟩,
  ⟨4017978,4269880⟩,
  ⟨4017898,4269804⟩,
  ⟨4017818,4269728⟩,
  ⟨4017738,4269653⟩,
  ⟨4017658,4269577⟩,
  ⟨4017578,4269501⟩,
  ⟨4017498,4269426⟩,
  ⟨4017418,4269350⟩,
  ⟨4017338,4269274⟩,
  ⟨4017258,4269199⟩,
  ⟨4017178,4269123⟩,
  ⟨4017098,4269048⟩,
  ⟨4017018,4268972⟩,
  ⟨4016938,4268896⟩,
  ⟨4016859,4268821⟩,
  ⟨4016779,4268745⟩,
  ⟨4016699,4268670⟩,
  ⟨4016619,4268594⟩,
  ⟨4016539,4268519⟩,
  ⟨4016459,4268443⟩,
  ⟨4016380,4268368⟩,
  ⟨4016300,4268292⟩,
  ⟨4016220,4268217⟩,
  ⟨4016140,4268141⟩,
  ⟨4016060,4268066⟩,
  ⟨4015981,4267990⟩,
  ⟨4015901,4267915⟩,
  ⟨4015821,4267840⟩,
  ⟨4015742,4267764⟩
]

theorem screenB585100Block05888_05920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05888 screenB585100Boundary05920 screenB585100Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5888 screenB585100Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05920_05952 : List CellEndpoint := [
  ⟨4015662,4267689⟩,
  ⟨4015582,4267613⟩,
  ⟨4015502,4267538⟩,
  ⟨4015423,4267463⟩,
  ⟨4015343,4267387⟩,
  ⟨4015264,4267312⟩,
  ⟨4015184,4267237⟩,
  ⟨4015104,4267161⟩,
  ⟨4015025,4267086⟩,
  ⟨4014945,4267011⟩,
  ⟨4014865,4266936⟩,
  ⟨4014786,4266860⟩,
  ⟨4014706,4266785⟩,
  ⟨4014627,4266710⟩,
  ⟨4014547,4266635⟩,
  ⟨4014468,4266559⟩,
  ⟨4014388,4266484⟩,
  ⟨4014309,4266409⟩,
  ⟨4014229,4266334⟩,
  ⟨4014150,4266259⟩,
  ⟨4014070,4266183⟩,
  ⟨4013991,4266108⟩,
  ⟨4013911,4266033⟩,
  ⟨4013832,4265958⟩,
  ⟨4013753,4265883⟩,
  ⟨4013673,4265808⟩,
  ⟨4013594,4265733⟩,
  ⟨4013514,4265658⟩,
  ⟨4013435,4265582⟩,
  ⟨4013356,4265507⟩,
  ⟨4013276,4265432⟩,
  ⟨4013197,4265357⟩
]

theorem screenB585100Block05920_05952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05920 screenB585100Boundary05952 screenB585100Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5920 screenB585100Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05952_05984 : List CellEndpoint := [
  ⟨4013118,4265282⟩,
  ⟨4013038,4265207⟩,
  ⟨4012959,4265132⟩,
  ⟨4012880,4265057⟩,
  ⟨4012801,4264982⟩,
  ⟨4012721,4264907⟩,
  ⟨4012642,4264832⟩,
  ⟨4012563,4264757⟩,
  ⟨4012484,4264683⟩,
  ⟨4012404,4264608⟩,
  ⟨4012325,4264533⟩,
  ⟨4012246,4264458⟩,
  ⟨4012167,4264383⟩,
  ⟨4012088,4264308⟩,
  ⟨4012009,4264233⟩,
  ⟨4011929,4264158⟩,
  ⟨4011850,4264083⟩,
  ⟨4011771,4264009⟩,
  ⟨4011692,4263934⟩,
  ⟨4011613,4263859⟩,
  ⟨4011534,4263784⟩,
  ⟨4011455,4263709⟩,
  ⟨4011376,4263635⟩,
  ⟨4011297,4263560⟩,
  ⟨4011218,4263485⟩,
  ⟨4011139,4263410⟩,
  ⟨4011060,4263336⟩,
  ⟨4010981,4263261⟩,
  ⟨4010902,4263186⟩,
  ⟨4010823,4263112⟩,
  ⟨4010744,4263037⟩,
  ⟨4010665,4262962⟩
]

theorem screenB585100Block05952_05984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05952 screenB585100Boundary05984 screenB585100Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5952 screenB585100Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05984_06016 : List CellEndpoint := [
  ⟨4010586,4262887⟩,
  ⟨4010507,4262813⟩,
  ⟨4010428,4262738⟩,
  ⟨4010349,4262664⟩,
  ⟨4010270,4262589⟩,
  ⟨4010191,4262514⟩,
  ⟨4010113,4262440⟩,
  ⟨4010034,4262365⟩,
  ⟨4009955,4262291⟩,
  ⟨4009876,4262216⟩,
  ⟨4009797,4262141⟩,
  ⟨4009718,4262067⟩,
  ⟨4009640,4261992⟩,
  ⟨4009561,4261918⟩,
  ⟨4009482,4261843⟩,
  ⟨4009403,4261769⟩,
  ⟨4009324,4261694⟩,
  ⟨4009246,4261620⟩,
  ⟨4009167,4261545⟩,
  ⟨4009088,4261471⟩,
  ⟨4009010,4261397⟩,
  ⟨4008931,4261322⟩,
  ⟨4008852,4261248⟩,
  ⟨4008774,4261173⟩,
  ⟨4008695,4261099⟩,
  ⟨4008616,4261025⟩,
  ⟨4008538,4260950⟩,
  ⟨4008459,4260876⟩,
  ⟨4008380,4260802⟩,
  ⟨4008302,4260727⟩,
  ⟨4008223,4260653⟩,
  ⟨4008145,4260579⟩
]

theorem screenB585100Block05984_06016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05984 screenB585100Boundary06016 screenB585100Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5984 screenB585100Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06016_06048 : List CellEndpoint := [
  ⟨4008066,4260504⟩,
  ⟨4007988,4260430⟩,
  ⟨4007909,4260356⟩,
  ⟨4007830,4260281⟩,
  ⟨4007752,4260207⟩,
  ⟨4007673,4260133⟩,
  ⟨4007595,4260059⟩,
  ⟨4007516,4259984⟩,
  ⟨4007438,4259910⟩,
  ⟨4007359,4259836⟩,
  ⟨4007281,4259762⟩,
  ⟨4007203,4259688⟩,
  ⟨4007124,4259613⟩,
  ⟨4007046,4259539⟩,
  ⟨4006967,4259465⟩,
  ⟨4006889,4259391⟩,
  ⟨4006811,4259317⟩,
  ⟨4006732,4259243⟩,
  ⟨4006654,4259169⟩,
  ⟨4006576,4259095⟩,
  ⟨4006497,4259021⟩,
  ⟨4006419,4258946⟩,
  ⟨4006341,4258872⟩,
  ⟨4006262,4258798⟩,
  ⟨4006184,4258724⟩,
  ⟨4006106,4258650⟩,
  ⟨4006027,4258576⟩,
  ⟨4005949,4258502⟩,
  ⟨4005871,4258428⟩,
  ⟨4005793,4258354⟩,
  ⟨4005714,4258280⟩,
  ⟨4005636,4258206⟩
]

theorem screenB585100Block06016_06048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06016 screenB585100Boundary06048 screenB585100Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6016 screenB585100Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06048_06080 : List CellEndpoint := [
  ⟨4005558,4258132⟩,
  ⟨4005480,4258058⟩,
  ⟨4005402,4257985⟩,
  ⟨4005324,4257911⟩,
  ⟨4005245,4257837⟩,
  ⟨4005167,4257763⟩,
  ⟨4005089,4257689⟩,
  ⟨4005011,4257615⟩,
  ⟨4004933,4257541⟩,
  ⟨4004855,4257467⟩,
  ⟨4004777,4257394⟩,
  ⟨4004699,4257320⟩,
  ⟨4004621,4257246⟩,
  ⟨4004543,4257172⟩,
  ⟨4004465,4257098⟩,
  ⟨4004386,4257025⟩,
  ⟨4004308,4256951⟩,
  ⟨4004230,4256877⟩,
  ⟨4004152,4256803⟩,
  ⟨4004075,4256729⟩,
  ⟨4003997,4256656⟩,
  ⟨4003919,4256582⟩,
  ⟨4003841,4256508⟩,
  ⟨4003763,4256435⟩,
  ⟨4003685,4256361⟩,
  ⟨4003607,4256287⟩,
  ⟨4003529,4256214⟩,
  ⟨4003451,4256140⟩,
  ⟨4003373,4256066⟩,
  ⟨4003295,4255993⟩,
  ⟨4003218,4255919⟩,
  ⟨4003140,4255845⟩
]

theorem screenB585100Block06048_06080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06048 screenB585100Boundary06080 screenB585100Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6048 screenB585100Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06080_06112 : List CellEndpoint := [
  ⟨4003062,4255772⟩,
  ⟨4002984,4255698⟩,
  ⟨4002906,4255625⟩,
  ⟨4002828,4255551⟩,
  ⟨4002751,4255478⟩,
  ⟨4002673,4255404⟩,
  ⟨4002595,4255331⟩,
  ⟨4002517,4255257⟩,
  ⟨4002440,4255184⟩,
  ⟨4002362,4255110⟩,
  ⟨4002284,4255037⟩,
  ⟨4002206,4254963⟩,
  ⟨4002129,4254890⟩,
  ⟨4002051,4254816⟩,
  ⟨4001973,4254743⟩,
  ⟨4001896,4254669⟩,
  ⟨4001818,4254596⟩,
  ⟨4001740,4254522⟩,
  ⟨4001663,4254449⟩,
  ⟨4001585,4254376⟩,
  ⟨4001508,4254302⟩,
  ⟨4001430,4254229⟩,
  ⟨4001352,4254156⟩,
  ⟨4001275,4254082⟩,
  ⟨4001197,4254009⟩,
  ⟨4001120,4253936⟩,
  ⟨4001042,4253862⟩,
  ⟨4000965,4253789⟩,
  ⟨4000887,4253716⟩,
  ⟨4000810,4253642⟩,
  ⟨4000732,4253569⟩,
  ⟨4000655,4253496⟩
]

theorem screenB585100Block06080_06112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06080 screenB585100Boundary06112 screenB585100Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6080 screenB585100Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06112_06144 : List CellEndpoint := [
  ⟨4000577,4253423⟩,
  ⟨4000500,4253349⟩,
  ⟨4000422,4253276⟩,
  ⟨4000345,4253203⟩,
  ⟨4000268,4253130⟩,
  ⟨4000190,4253057⟩,
  ⟨4000113,4252983⟩,
  ⟨4000035,4252910⟩,
  ⟨3999958,4252837⟩,
  ⟨3999881,4252764⟩,
  ⟨3999803,4252691⟩,
  ⟨3999726,4252618⟩,
  ⟨3999649,4252544⟩,
  ⟨3999571,4252471⟩,
  ⟨3999494,4252398⟩,
  ⟨3999417,4252325⟩,
  ⟨3999339,4252252⟩,
  ⟨3999262,4252179⟩,
  ⟨3999185,4252106⟩,
  ⟨3999108,4252033⟩,
  ⟨3999030,4251960⟩,
  ⟨3998953,4251887⟩,
  ⟨3998876,4251814⟩,
  ⟨3998799,4251741⟩,
  ⟨3998721,4251668⟩,
  ⟨3998644,4251595⟩,
  ⟨3998567,4251522⟩,
  ⟨3998490,4251449⟩,
  ⟨3998413,4251376⟩,
  ⟨3998336,4251303⟩,
  ⟨3998258,4251230⟩,
  ⟨3998181,4251157⟩
]

theorem screenB585100Block06112_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06112 screenB585100Boundary06144 screenB585100Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6112 screenB585100Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05120_05184 : List CellEndpoint := screenB585100Rows05120_05152++screenB585100Rows05152_05184
theorem screenB585100Block05120_05184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary05184 screenB585100Rows05120_05184 :=
  screenB585100Block05120_05152.append screenB585100Block05152_05184

def screenB585100Rows05184_05248 : List CellEndpoint := screenB585100Rows05184_05216++screenB585100Rows05216_05248
theorem screenB585100Block05184_05248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05184 screenB585100Boundary05248 screenB585100Rows05184_05248 :=
  screenB585100Block05184_05216.append screenB585100Block05216_05248

def screenB585100Rows05120_05248 : List CellEndpoint := screenB585100Rows05120_05184++screenB585100Rows05184_05248
theorem screenB585100Block05120_05248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary05248 screenB585100Rows05120_05248 :=
  screenB585100Block05120_05184.append screenB585100Block05184_05248

def screenB585100Rows05248_05312 : List CellEndpoint := screenB585100Rows05248_05280++screenB585100Rows05280_05312
theorem screenB585100Block05248_05312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05248 screenB585100Boundary05312 screenB585100Rows05248_05312 :=
  screenB585100Block05248_05280.append screenB585100Block05280_05312

def screenB585100Rows05312_05376 : List CellEndpoint := screenB585100Rows05312_05344++screenB585100Rows05344_05376
theorem screenB585100Block05312_05376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05312 screenB585100Boundary05376 screenB585100Rows05312_05376 :=
  screenB585100Block05312_05344.append screenB585100Block05344_05376

def screenB585100Rows05248_05376 : List CellEndpoint := screenB585100Rows05248_05312++screenB585100Rows05312_05376
theorem screenB585100Block05248_05376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05248 screenB585100Boundary05376 screenB585100Rows05248_05376 :=
  screenB585100Block05248_05312.append screenB585100Block05312_05376

def screenB585100Rows05120_05376 : List CellEndpoint := screenB585100Rows05120_05248++screenB585100Rows05248_05376
theorem screenB585100Block05120_05376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary05376 screenB585100Rows05120_05376 :=
  screenB585100Block05120_05248.append screenB585100Block05248_05376

def screenB585100Rows05376_05440 : List CellEndpoint := screenB585100Rows05376_05408++screenB585100Rows05408_05440
theorem screenB585100Block05376_05440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05376 screenB585100Boundary05440 screenB585100Rows05376_05440 :=
  screenB585100Block05376_05408.append screenB585100Block05408_05440

def screenB585100Rows05440_05504 : List CellEndpoint := screenB585100Rows05440_05472++screenB585100Rows05472_05504
theorem screenB585100Block05440_05504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05440 screenB585100Boundary05504 screenB585100Rows05440_05504 :=
  screenB585100Block05440_05472.append screenB585100Block05472_05504

def screenB585100Rows05376_05504 : List CellEndpoint := screenB585100Rows05376_05440++screenB585100Rows05440_05504
theorem screenB585100Block05376_05504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05376 screenB585100Boundary05504 screenB585100Rows05376_05504 :=
  screenB585100Block05376_05440.append screenB585100Block05440_05504

def screenB585100Rows05504_05568 : List CellEndpoint := screenB585100Rows05504_05536++screenB585100Rows05536_05568
theorem screenB585100Block05504_05568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05504 screenB585100Boundary05568 screenB585100Rows05504_05568 :=
  screenB585100Block05504_05536.append screenB585100Block05536_05568

def screenB585100Rows05568_05632 : List CellEndpoint := screenB585100Rows05568_05600++screenB585100Rows05600_05632
theorem screenB585100Block05568_05632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05568 screenB585100Boundary05632 screenB585100Rows05568_05632 :=
  screenB585100Block05568_05600.append screenB585100Block05600_05632

def screenB585100Rows05504_05632 : List CellEndpoint := screenB585100Rows05504_05568++screenB585100Rows05568_05632
theorem screenB585100Block05504_05632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05504 screenB585100Boundary05632 screenB585100Rows05504_05632 :=
  screenB585100Block05504_05568.append screenB585100Block05568_05632

def screenB585100Rows05376_05632 : List CellEndpoint := screenB585100Rows05376_05504++screenB585100Rows05504_05632
theorem screenB585100Block05376_05632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05376 screenB585100Boundary05632 screenB585100Rows05376_05632 :=
  screenB585100Block05376_05504.append screenB585100Block05504_05632

def screenB585100Rows05120_05632 : List CellEndpoint := screenB585100Rows05120_05376++screenB585100Rows05376_05632
theorem screenB585100Block05120_05632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary05632 screenB585100Rows05120_05632 :=
  screenB585100Block05120_05376.append screenB585100Block05376_05632

def screenB585100Rows05632_05696 : List CellEndpoint := screenB585100Rows05632_05664++screenB585100Rows05664_05696
theorem screenB585100Block05632_05696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05632 screenB585100Boundary05696 screenB585100Rows05632_05696 :=
  screenB585100Block05632_05664.append screenB585100Block05664_05696

def screenB585100Rows05696_05760 : List CellEndpoint := screenB585100Rows05696_05728++screenB585100Rows05728_05760
theorem screenB585100Block05696_05760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05696 screenB585100Boundary05760 screenB585100Rows05696_05760 :=
  screenB585100Block05696_05728.append screenB585100Block05728_05760

def screenB585100Rows05632_05760 : List CellEndpoint := screenB585100Rows05632_05696++screenB585100Rows05696_05760
theorem screenB585100Block05632_05760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05632 screenB585100Boundary05760 screenB585100Rows05632_05760 :=
  screenB585100Block05632_05696.append screenB585100Block05696_05760

def screenB585100Rows05760_05824 : List CellEndpoint := screenB585100Rows05760_05792++screenB585100Rows05792_05824
theorem screenB585100Block05760_05824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05760 screenB585100Boundary05824 screenB585100Rows05760_05824 :=
  screenB585100Block05760_05792.append screenB585100Block05792_05824

def screenB585100Rows05824_05888 : List CellEndpoint := screenB585100Rows05824_05856++screenB585100Rows05856_05888
theorem screenB585100Block05824_05888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05824 screenB585100Boundary05888 screenB585100Rows05824_05888 :=
  screenB585100Block05824_05856.append screenB585100Block05856_05888

def screenB585100Rows05760_05888 : List CellEndpoint := screenB585100Rows05760_05824++screenB585100Rows05824_05888
theorem screenB585100Block05760_05888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05760 screenB585100Boundary05888 screenB585100Rows05760_05888 :=
  screenB585100Block05760_05824.append screenB585100Block05824_05888

def screenB585100Rows05632_05888 : List CellEndpoint := screenB585100Rows05632_05760++screenB585100Rows05760_05888
theorem screenB585100Block05632_05888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05632 screenB585100Boundary05888 screenB585100Rows05632_05888 :=
  screenB585100Block05632_05760.append screenB585100Block05760_05888

def screenB585100Rows05888_05952 : List CellEndpoint := screenB585100Rows05888_05920++screenB585100Rows05920_05952
theorem screenB585100Block05888_05952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05888 screenB585100Boundary05952 screenB585100Rows05888_05952 :=
  screenB585100Block05888_05920.append screenB585100Block05920_05952

def screenB585100Rows05952_06016 : List CellEndpoint := screenB585100Rows05952_05984++screenB585100Rows05984_06016
theorem screenB585100Block05952_06016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05952 screenB585100Boundary06016 screenB585100Rows05952_06016 :=
  screenB585100Block05952_05984.append screenB585100Block05984_06016

def screenB585100Rows05888_06016 : List CellEndpoint := screenB585100Rows05888_05952++screenB585100Rows05952_06016
theorem screenB585100Block05888_06016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05888 screenB585100Boundary06016 screenB585100Rows05888_06016 :=
  screenB585100Block05888_05952.append screenB585100Block05952_06016

def screenB585100Rows06016_06080 : List CellEndpoint := screenB585100Rows06016_06048++screenB585100Rows06048_06080
theorem screenB585100Block06016_06080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06016 screenB585100Boundary06080 screenB585100Rows06016_06080 :=
  screenB585100Block06016_06048.append screenB585100Block06048_06080

def screenB585100Rows06080_06144 : List CellEndpoint := screenB585100Rows06080_06112++screenB585100Rows06112_06144
theorem screenB585100Block06080_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06080 screenB585100Boundary06144 screenB585100Rows06080_06144 :=
  screenB585100Block06080_06112.append screenB585100Block06112_06144

def screenB585100Rows06016_06144 : List CellEndpoint := screenB585100Rows06016_06080++screenB585100Rows06080_06144
theorem screenB585100Block06016_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06016 screenB585100Boundary06144 screenB585100Rows06016_06144 :=
  screenB585100Block06016_06080.append screenB585100Block06080_06144

def screenB585100Rows05888_06144 : List CellEndpoint := screenB585100Rows05888_06016++screenB585100Rows06016_06144
theorem screenB585100Block05888_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05888 screenB585100Boundary06144 screenB585100Rows05888_06144 :=
  screenB585100Block05888_06016.append screenB585100Block06016_06144

def screenB585100Rows05632_06144 : List CellEndpoint := screenB585100Rows05632_05888++screenB585100Rows05888_06144
theorem screenB585100Block05632_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05632 screenB585100Boundary06144 screenB585100Rows05632_06144 :=
  screenB585100Block05632_05888.append screenB585100Block05888_06144

def screenB585100Rows05120_06144 : List CellEndpoint := screenB585100Rows05120_05632++screenB585100Rows05632_06144
theorem screenB585100Block05120_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05120 screenB585100Boundary06144 screenB585100Rows05120_06144 :=
  screenB585100Block05120_05632.append screenB585100Block05632_06144

end V8.RealModel.ScreenGrid
