import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows05120_05152 : List CellEndpoint := [
  ⟨4089364,4337482⟩,
  ⟨4089274,4337397⟩,
  ⟨4089183,4337311⟩,
  ⟨4089093,4337225⟩,
  ⟨4089002,4337139⟩,
  ⟨4088912,4337053⟩,
  ⟨4088821,4336967⟩,
  ⟨4088731,4336882⟩,
  ⟨4088640,4336796⟩,
  ⟨4088550,4336710⟩,
  ⟨4088459,4336624⟩,
  ⟨4088369,4336539⟩,
  ⟨4088278,4336453⟩,
  ⟨4088188,4336367⟩,
  ⟨4088098,4336282⟩,
  ⟨4088007,4336196⟩,
  ⟨4087917,4336110⟩,
  ⟨4087826,4336025⟩,
  ⟨4087736,4335939⟩,
  ⟨4087646,4335853⟩,
  ⟨4087556,4335768⟩,
  ⟨4087465,4335682⟩,
  ⟨4087375,4335597⟩,
  ⟨4087285,4335511⟩,
  ⟨4087194,4335426⟩,
  ⟨4087104,4335340⟩,
  ⟨4087014,4335255⟩,
  ⟨4086924,4335169⟩,
  ⟨4086834,4335084⟩,
  ⟨4086744,4334998⟩,
  ⟨4086653,4334913⟩,
  ⟨4086563,4334827⟩
]

theorem screenB599700Block05120_05152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary05152 screenB599700Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5120 screenB599700Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05152_05184 : List CellEndpoint := [
  ⟨4086473,4334742⟩,
  ⟨4086383,4334656⟩,
  ⟨4086293,4334571⟩,
  ⟨4086203,4334486⟩,
  ⟨4086113,4334400⟩,
  ⟨4086023,4334315⟩,
  ⟨4085933,4334230⟩,
  ⟨4085843,4334144⟩,
  ⟨4085753,4334059⟩,
  ⟨4085663,4333974⟩,
  ⟨4085573,4333889⟩,
  ⟨4085483,4333803⟩,
  ⟨4085393,4333718⟩,
  ⟨4085303,4333633⟩,
  ⟨4085213,4333548⟩,
  ⟨4085123,4333463⟩,
  ⟨4085034,4333377⟩,
  ⟨4084944,4333292⟩,
  ⟨4084854,4333207⟩,
  ⟨4084764,4333122⟩,
  ⟨4084674,4333037⟩,
  ⟨4084584,4332952⟩,
  ⟨4084495,4332867⟩,
  ⟨4084405,4332782⟩,
  ⟨4084315,4332697⟩,
  ⟨4084226,4332612⟩,
  ⟨4084136,4332527⟩,
  ⟨4084046,4332442⟩,
  ⟨4083956,4332357⟩,
  ⟨4083867,4332272⟩,
  ⟨4083777,4332187⟩,
  ⟨4083688,4332102⟩
]

theorem screenB599700Block05152_05184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05152 screenB599700Boundary05184 screenB599700Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5152 screenB599700Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05184_05216 : List CellEndpoint := [
  ⟨4083598,4332017⟩,
  ⟨4083508,4331932⟩,
  ⟨4083419,4331847⟩,
  ⟨4083329,4331762⟩,
  ⟨4083240,4331677⟩,
  ⟨4083150,4331592⟩,
  ⟨4083061,4331508⟩,
  ⟨4082971,4331423⟩,
  ⟨4082882,4331338⟩,
  ⟨4082792,4331253⟩,
  ⟨4082703,4331168⟩,
  ⟨4082613,4331084⟩,
  ⟨4082524,4330999⟩,
  ⟨4082434,4330914⟩,
  ⟨4082345,4330829⟩,
  ⟨4082256,4330745⟩,
  ⟨4082166,4330660⟩,
  ⟨4082077,4330575⟩,
  ⟨4081988,4330491⟩,
  ⟨4081898,4330406⟩,
  ⟨4081809,4330321⟩,
  ⟨4081720,4330237⟩,
  ⟨4081630,4330152⟩,
  ⟨4081541,4330067⟩,
  ⟨4081452,4329983⟩,
  ⟨4081363,4329898⟩,
  ⟨4081273,4329814⟩,
  ⟨4081184,4329729⟩,
  ⟨4081095,4329645⟩,
  ⟨4081006,4329560⟩,
  ⟨4080917,4329476⟩,
  ⟨4080828,4329391⟩
]

theorem screenB599700Block05184_05216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05184 screenB599700Boundary05216 screenB599700Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5184 screenB599700Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05216_05248 : List CellEndpoint := [
  ⟨4080739,4329307⟩,
  ⟨4080649,4329222⟩,
  ⟨4080560,4329138⟩,
  ⟨4080471,4329054⟩,
  ⟨4080382,4328969⟩,
  ⟨4080293,4328885⟩,
  ⟨4080204,4328800⟩,
  ⟨4080115,4328716⟩,
  ⟨4080026,4328632⟩,
  ⟨4079937,4328547⟩,
  ⟨4079848,4328463⟩,
  ⟨4079759,4328379⟩,
  ⟨4079670,4328295⟩,
  ⟨4079581,4328210⟩,
  ⟨4079492,4328126⟩,
  ⟨4079404,4328042⟩,
  ⟨4079315,4327958⟩,
  ⟨4079226,4327873⟩,
  ⟨4079137,4327789⟩,
  ⟨4079048,4327705⟩,
  ⟨4078959,4327621⟩,
  ⟨4078871,4327537⟩,
  ⟨4078782,4327453⟩,
  ⟨4078693,4327368⟩,
  ⟨4078604,4327284⟩,
  ⟨4078516,4327200⟩,
  ⟨4078427,4327116⟩,
  ⟨4078338,4327032⟩,
  ⟨4078249,4326948⟩,
  ⟨4078161,4326864⟩,
  ⟨4078072,4326780⟩,
  ⟨4077983,4326696⟩
]

theorem screenB599700Block05216_05248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05216 screenB599700Boundary05248 screenB599700Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5216 screenB599700Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05248_05280 : List CellEndpoint := [
  ⟨4077895,4326612⟩,
  ⟨4077806,4326528⟩,
  ⟨4077718,4326444⟩,
  ⟨4077629,4326360⟩,
  ⟨4077540,4326276⟩,
  ⟨4077452,4326192⟩,
  ⟨4077363,4326108⟩,
  ⟨4077275,4326024⟩,
  ⟨4077186,4325941⟩,
  ⟨4077098,4325857⟩,
  ⟨4077009,4325773⟩,
  ⟨4076921,4325689⟩,
  ⟨4076832,4325605⟩,
  ⟨4076744,4325521⟩,
  ⟨4076656,4325438⟩,
  ⟨4076567,4325354⟩,
  ⟨4076479,4325270⟩,
  ⟨4076390,4325186⟩,
  ⟨4076302,4325103⟩,
  ⟨4076214,4325019⟩,
  ⟨4076125,4324935⟩,
  ⟨4076037,4324852⟩,
  ⟨4075949,4324768⟩,
  ⟨4075860,4324684⟩,
  ⟨4075772,4324601⟩,
  ⟨4075684,4324517⟩,
  ⟨4075596,4324433⟩,
  ⟨4075507,4324350⟩,
  ⟨4075419,4324266⟩,
  ⟨4075331,4324183⟩,
  ⟨4075243,4324099⟩,
  ⟨4075155,4324016⟩
]

theorem screenB599700Block05248_05280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05248 screenB599700Boundary05280 screenB599700Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5248 screenB599700Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05280_05312 : List CellEndpoint := [
  ⟨4075067,4323932⟩,
  ⟨4074978,4323848⟩,
  ⟨4074890,4323765⟩,
  ⟨4074802,4323681⟩,
  ⟨4074714,4323598⟩,
  ⟨4074626,4323515⟩,
  ⟨4074538,4323431⟩,
  ⟨4074450,4323348⟩,
  ⟨4074362,4323264⟩,
  ⟨4074274,4323181⟩,
  ⟨4074186,4323098⟩,
  ⟨4074098,4323014⟩,
  ⟨4074010,4322931⟩,
  ⟨4073922,4322847⟩,
  ⟨4073834,4322764⟩,
  ⟨4073746,4322681⟩,
  ⟨4073658,4322598⟩,
  ⟨4073570,4322514⟩,
  ⟨4073482,4322431⟩,
  ⟨4073395,4322348⟩,
  ⟨4073307,4322264⟩,
  ⟨4073219,4322181⟩,
  ⟨4073131,4322098⟩,
  ⟨4073043,4322015⟩,
  ⟨4072955,4321932⟩,
  ⟨4072868,4321848⟩,
  ⟨4072780,4321765⟩,
  ⟨4072692,4321682⟩,
  ⟨4072604,4321599⟩,
  ⟨4072517,4321516⟩,
  ⟨4072429,4321433⟩,
  ⟨4072341,4321350⟩
]

theorem screenB599700Block05280_05312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05280 screenB599700Boundary05312 screenB599700Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5280 screenB599700Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05312_05344 : List CellEndpoint := [
  ⟨4072254,4321267⟩,
  ⟨4072166,4321184⟩,
  ⟨4072078,4321101⟩,
  ⟨4071991,4321018⟩,
  ⟨4071903,4320935⟩,
  ⟨4071815,4320852⟩,
  ⟨4071728,4320769⟩,
  ⟨4071640,4320686⟩,
  ⟨4071553,4320603⟩,
  ⟨4071465,4320520⟩,
  ⟨4071378,4320437⟩,
  ⟨4071290,4320354⟩,
  ⟨4071203,4320271⟩,
  ⟨4071115,4320188⟩,
  ⟨4071028,4320105⟩,
  ⟨4070940,4320022⟩,
  ⟨4070853,4319939⟩,
  ⟨4070765,4319857⟩,
  ⟨4070678,4319774⟩,
  ⟨4070591,4319691⟩,
  ⟨4070503,4319608⟩,
  ⟨4070416,4319525⟩,
  ⟨4070329,4319443⟩,
  ⟨4070241,4319360⟩,
  ⟨4070154,4319277⟩,
  ⟨4070067,4319194⟩,
  ⟨4069979,4319112⟩,
  ⟨4069892,4319029⟩,
  ⟨4069805,4318946⟩,
  ⟨4069717,4318864⟩,
  ⟨4069630,4318781⟩,
  ⟨4069543,4318698⟩
]

theorem screenB599700Block05312_05344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05312 screenB599700Boundary05344 screenB599700Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5312 screenB599700Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05344_05376 : List CellEndpoint := [
  ⟨4069456,4318616⟩,
  ⟨4069369,4318533⟩,
  ⟨4069281,4318451⟩,
  ⟨4069194,4318368⟩,
  ⟨4069107,4318286⟩,
  ⟨4069020,4318203⟩,
  ⟨4068933,4318120⟩,
  ⟨4068846,4318038⟩,
  ⟨4068759,4317955⟩,
  ⟨4068672,4317873⟩,
  ⟨4068585,4317790⟩,
  ⟨4068497,4317708⟩,
  ⟨4068410,4317626⟩,
  ⟨4068323,4317543⟩,
  ⟨4068236,4317461⟩,
  ⟨4068149,4317378⟩,
  ⟨4068062,4317296⟩,
  ⟨4067976,4317213⟩,
  ⟨4067889,4317131⟩,
  ⟨4067802,4317049⟩,
  ⟨4067715,4316966⟩,
  ⟨4067628,4316884⟩,
  ⟨4067541,4316802⟩,
  ⟨4067454,4316719⟩,
  ⟨4067367,4316637⟩,
  ⟨4067280,4316555⟩,
  ⟨4067194,4316473⟩,
  ⟨4067107,4316390⟩,
  ⟨4067020,4316308⟩,
  ⟨4066933,4316226⟩,
  ⟨4066846,4316144⟩,
  ⟨4066760,4316062⟩
]

theorem screenB599700Block05344_05376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05344 screenB599700Boundary05376 screenB599700Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5344 screenB599700Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05376_05408 : List CellEndpoint := [
  ⟨4066673,4315979⟩,
  ⟨4066586,4315897⟩,
  ⟨4066499,4315815⟩,
  ⟨4066413,4315733⟩,
  ⟨4066326,4315651⟩,
  ⟨4066239,4315569⟩,
  ⟨4066153,4315487⟩,
  ⟨4066066,4315405⟩,
  ⟨4065980,4315323⟩,
  ⟨4065893,4315240⟩,
  ⟨4065806,4315158⟩,
  ⟨4065720,4315076⟩,
  ⟨4065633,4314994⟩,
  ⟨4065547,4314912⟩,
  ⟨4065460,4314830⟩,
  ⟨4065374,4314748⟩,
  ⟨4065287,4314667⟩,
  ⟨4065201,4314585⟩,
  ⟨4065114,4314503⟩,
  ⟨4065028,4314421⟩,
  ⟨4064941,4314339⟩,
  ⟨4064855,4314257⟩,
  ⟨4064768,4314175⟩,
  ⟨4064682,4314093⟩,
  ⟨4064595,4314011⟩,
  ⟨4064509,4313930⟩,
  ⟨4064423,4313848⟩,
  ⟨4064336,4313766⟩,
  ⟨4064250,4313684⟩,
  ⟨4064164,4313602⟩,
  ⟨4064077,4313521⟩,
  ⟨4063991,4313439⟩
]

theorem screenB599700Block05376_05408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05376 screenB599700Boundary05408 screenB599700Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5376 screenB599700Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05408_05440 : List CellEndpoint := [
  ⟨4063905,4313357⟩,
  ⟨4063819,4313275⟩,
  ⟨4063732,4313194⟩,
  ⟨4063646,4313112⟩,
  ⟨4063560,4313030⟩,
  ⟨4063474,4312949⟩,
  ⟨4063387,4312867⟩,
  ⟨4063301,4312785⟩,
  ⟨4063215,4312704⟩,
  ⟨4063129,4312622⟩,
  ⟨4063043,4312541⟩,
  ⟨4062957,4312459⟩,
  ⟨4062871,4312377⟩,
  ⟨4062784,4312296⟩,
  ⟨4062698,4312214⟩,
  ⟨4062612,4312133⟩,
  ⟨4062526,4312051⟩,
  ⟨4062440,4311970⟩,
  ⟨4062354,4311888⟩,
  ⟨4062268,4311807⟩,
  ⟨4062182,4311725⟩,
  ⟨4062096,4311644⟩,
  ⟨4062010,4311562⟩,
  ⟨4061924,4311481⟩,
  ⟨4061838,4311400⟩,
  ⟨4061752,4311318⟩,
  ⟨4061667,4311237⟩,
  ⟨4061581,4311156⟩,
  ⟨4061495,4311074⟩,
  ⟨4061409,4310993⟩,
  ⟨4061323,4310912⟩,
  ⟨4061237,4310830⟩
]

theorem screenB599700Block05408_05440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05408 screenB599700Boundary05440 screenB599700Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5408 screenB599700Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05440_05472 : List CellEndpoint := [
  ⟨4061151,4310749⟩,
  ⟨4061066,4310668⟩,
  ⟨4060980,4310586⟩,
  ⟨4060894,4310505⟩,
  ⟨4060808,4310424⟩,
  ⟨4060722,4310343⟩,
  ⟨4060637,4310261⟩,
  ⟨4060551,4310180⟩,
  ⟨4060465,4310099⟩,
  ⟨4060380,4310018⟩,
  ⟨4060294,4309937⟩,
  ⟨4060208,4309856⟩,
  ⟨4060123,4309774⟩,
  ⟨4060037,4309693⟩,
  ⟨4059951,4309612⟩,
  ⟨4059866,4309531⟩,
  ⟨4059780,4309450⟩,
  ⟨4059694,4309369⟩,
  ⟨4059609,4309288⟩,
  ⟨4059523,4309207⟩,
  ⟨4059438,4309126⟩,
  ⟨4059352,4309045⟩,
  ⟨4059267,4308964⟩,
  ⟨4059181,4308883⟩,
  ⟨4059096,4308802⟩,
  ⟨4059010,4308721⟩,
  ⟨4058925,4308640⟩,
  ⟨4058839,4308559⟩,
  ⟨4058754,4308478⟩,
  ⟨4058668,4308397⟩,
  ⟨4058583,4308316⟩,
  ⟨4058498,4308235⟩
]

theorem screenB599700Block05440_05472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05440 screenB599700Boundary05472 screenB599700Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5440 screenB599700Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05472_05504 : List CellEndpoint := [
  ⟨4058412,4308155⟩,
  ⟨4058327,4308074⟩,
  ⟨4058242,4307993⟩,
  ⟨4058156,4307912⟩,
  ⟨4058071,4307831⟩,
  ⟨4057986,4307750⟩,
  ⟨4057900,4307670⟩,
  ⟨4057815,4307589⟩,
  ⟨4057730,4307508⟩,
  ⟨4057645,4307427⟩,
  ⟨4057559,4307347⟩,
  ⟨4057474,4307266⟩,
  ⟨4057389,4307185⟩,
  ⟨4057304,4307105⟩,
  ⟨4057218,4307024⟩,
  ⟨4057133,4306943⟩,
  ⟨4057048,4306863⟩,
  ⟨4056963,4306782⟩,
  ⟨4056878,4306701⟩,
  ⟨4056793,4306621⟩,
  ⟨4056708,4306540⟩,
  ⟨4056623,4306459⟩,
  ⟨4056537,4306379⟩,
  ⟨4056452,4306298⟩,
  ⟨4056367,4306218⟩,
  ⟨4056282,4306137⟩,
  ⟨4056197,4306057⟩,
  ⟨4056112,4305976⟩,
  ⟨4056027,4305896⟩,
  ⟨4055942,4305815⟩,
  ⟨4055857,4305735⟩,
  ⟨4055772,4305654⟩
]

theorem screenB599700Block05472_05504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05472 screenB599700Boundary05504 screenB599700Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5472 screenB599700Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05504_05536 : List CellEndpoint := [
  ⟨4055688,4305574⟩,
  ⟨4055603,4305493⟩,
  ⟨4055518,4305413⟩,
  ⟨4055433,4305333⟩,
  ⟨4055348,4305252⟩,
  ⟨4055263,4305172⟩,
  ⟨4055178,4305092⟩,
  ⟨4055093,4305011⟩,
  ⟨4055009,4304931⟩,
  ⟨4054924,4304851⟩,
  ⟨4054839,4304770⟩,
  ⟨4054754,4304690⟩,
  ⟨4054669,4304610⟩,
  ⟨4054585,4304529⟩,
  ⟨4054500,4304449⟩,
  ⟨4054415,4304369⟩,
  ⟨4054330,4304289⟩,
  ⟨4054246,4304208⟩,
  ⟨4054161,4304128⟩,
  ⟨4054076,4304048⟩,
  ⟨4053992,4303968⟩,
  ⟨4053907,4303888⟩,
  ⟨4053822,4303808⟩,
  ⟨4053738,4303727⟩,
  ⟨4053653,4303647⟩,
  ⟨4053569,4303567⟩,
  ⟨4053484,4303487⟩,
  ⟨4053400,4303407⟩,
  ⟨4053315,4303327⟩,
  ⟨4053230,4303247⟩,
  ⟨4053146,4303167⟩,
  ⟨4053061,4303087⟩
]

theorem screenB599700Block05504_05536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05504 screenB599700Boundary05536 screenB599700Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5504 screenB599700Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05536_05568 : List CellEndpoint := [
  ⟨4052977,4303007⟩,
  ⟨4052892,4302927⟩,
  ⟨4052808,4302847⟩,
  ⟨4052723,4302767⟩,
  ⟨4052639,4302687⟩,
  ⟨4052555,4302607⟩,
  ⟨4052470,4302527⟩,
  ⟨4052386,4302447⟩,
  ⟨4052301,4302367⟩,
  ⟨4052217,4302287⟩,
  ⟨4052133,4302207⟩,
  ⟨4052048,4302127⟩,
  ⟨4051964,4302048⟩,
  ⟨4051880,4301968⟩,
  ⟨4051795,4301888⟩,
  ⟨4051711,4301808⟩,
  ⟨4051627,4301728⟩,
  ⟨4051543,4301648⟩,
  ⟨4051458,4301569⟩,
  ⟨4051374,4301489⟩,
  ⟨4051290,4301409⟩,
  ⟨4051206,4301329⟩,
  ⟨4051121,4301250⟩,
  ⟨4051037,4301170⟩,
  ⟨4050953,4301090⟩,
  ⟨4050869,4301011⟩,
  ⟨4050785,4300931⟩,
  ⟨4050701,4300851⟩,
  ⟨4050617,4300772⟩,
  ⟨4050532,4300692⟩,
  ⟨4050448,4300612⟩,
  ⟨4050364,4300533⟩
]

theorem screenB599700Block05536_05568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05536 screenB599700Boundary05568 screenB599700Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5536 screenB599700Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05568_05600 : List CellEndpoint := [
  ⟨4050280,4300453⟩,
  ⟨4050196,4300374⟩,
  ⟨4050112,4300294⟩,
  ⟨4050028,4300214⟩,
  ⟨4049944,4300135⟩,
  ⟨4049860,4300055⟩,
  ⟨4049776,4299976⟩,
  ⟨4049692,4299896⟩,
  ⟨4049608,4299817⟩,
  ⟨4049524,4299737⟩,
  ⟨4049440,4299658⟩,
  ⟨4049356,4299578⟩,
  ⟨4049272,4299499⟩,
  ⟨4049189,4299419⟩,
  ⟨4049105,4299340⟩,
  ⟨4049021,4299261⟩,
  ⟨4048937,4299181⟩,
  ⟨4048853,4299102⟩,
  ⟨4048769,4299022⟩,
  ⟨4048686,4298943⟩,
  ⟨4048602,4298864⟩,
  ⟨4048518,4298784⟩,
  ⟨4048434,4298705⟩,
  ⟨4048350,4298626⟩,
  ⟨4048267,4298547⟩,
  ⟨4048183,4298467⟩,
  ⟨4048099,4298388⟩,
  ⟨4048016,4298309⟩,
  ⟨4047932,4298230⟩,
  ⟨4047848,4298150⟩,
  ⟨4047765,4298071⟩,
  ⟨4047681,4297992⟩
]

theorem screenB599700Block05568_05600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05568 screenB599700Boundary05600 screenB599700Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5568 screenB599700Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05600_05632 : List CellEndpoint := [
  ⟨4047597,4297913⟩,
  ⟨4047514,4297834⟩,
  ⟨4047430,4297754⟩,
  ⟨4047346,4297675⟩,
  ⟨4047263,4297596⟩,
  ⟨4047179,4297517⟩,
  ⟨4047096,4297438⟩,
  ⟨4047012,4297359⟩,
  ⟨4046929,4297280⟩,
  ⟨4046845,4297201⟩,
  ⟨4046762,4297121⟩,
  ⟨4046678,4297042⟩,
  ⟨4046595,4296963⟩,
  ⟨4046511,4296884⟩,
  ⟨4046428,4296805⟩,
  ⟨4046344,4296726⟩,
  ⟨4046261,4296647⟩,
  ⟨4046178,4296568⟩,
  ⟨4046094,4296489⟩,
  ⟨4046011,4296411⟩,
  ⟨4045927,4296332⟩,
  ⟨4045844,4296253⟩,
  ⟨4045761,4296174⟩,
  ⟨4045677,4296095⟩,
  ⟨4045594,4296016⟩,
  ⟨4045511,4295937⟩,
  ⟨4045428,4295858⟩,
  ⟨4045344,4295779⟩,
  ⟨4045261,4295701⟩,
  ⟨4045178,4295622⟩,
  ⟨4045095,4295543⟩,
  ⟨4045011,4295464⟩
]

theorem screenB599700Block05600_05632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05600 screenB599700Boundary05632 screenB599700Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5600 screenB599700Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05632_05664 : List CellEndpoint := [
  ⟨4044928,4295385⟩,
  ⟨4044845,4295307⟩,
  ⟨4044762,4295228⟩,
  ⟨4044679,4295149⟩,
  ⟨4044595,4295070⟩,
  ⟨4044512,4294992⟩,
  ⟨4044429,4294913⟩,
  ⟨4044346,4294834⟩,
  ⟨4044263,4294756⟩,
  ⟨4044180,4294677⟩,
  ⟨4044097,4294598⟩,
  ⟨4044014,4294520⟩,
  ⟨4043931,4294441⟩,
  ⟨4043848,4294362⟩,
  ⟨4043765,4294284⟩,
  ⟨4043682,4294205⟩,
  ⟨4043599,4294127⟩,
  ⟨4043516,4294048⟩,
  ⟨4043433,4293969⟩,
  ⟨4043350,4293891⟩,
  ⟨4043267,4293812⟩,
  ⟨4043184,4293734⟩,
  ⟨4043101,4293655⟩,
  ⟨4043018,4293577⟩,
  ⟨4042935,4293498⟩,
  ⟨4042852,4293420⟩,
  ⟨4042769,4293341⟩,
  ⟨4042686,4293263⟩,
  ⟨4042604,4293185⟩,
  ⟨4042521,4293106⟩,
  ⟨4042438,4293028⟩,
  ⟨4042355,4292949⟩
]

theorem screenB599700Block05632_05664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05632 screenB599700Boundary05664 screenB599700Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5632 screenB599700Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05664_05696 : List CellEndpoint := [
  ⟨4042272,4292871⟩,
  ⟨4042190,4292793⟩,
  ⟨4042107,4292714⟩,
  ⟨4042024,4292636⟩,
  ⟨4041941,4292558⟩,
  ⟨4041859,4292479⟩,
  ⟨4041776,4292401⟩,
  ⟨4041693,4292323⟩,
  ⟨4041611,4292244⟩,
  ⟨4041528,4292166⟩,
  ⟨4041445,4292088⟩,
  ⟨4041363,4292010⟩,
  ⟨4041280,4291931⟩,
  ⟨4041197,4291853⟩,
  ⟨4041115,4291775⟩,
  ⟨4041032,4291697⟩,
  ⟨4040950,4291619⟩,
  ⟨4040867,4291541⟩,
  ⟨4040784,4291462⟩,
  ⟨4040702,4291384⟩,
  ⟨4040619,4291306⟩,
  ⟨4040537,4291228⟩,
  ⟨4040454,4291150⟩,
  ⟨4040372,4291072⟩,
  ⟨4040289,4290994⟩,
  ⟨4040207,4290916⟩,
  ⟨4040124,4290838⟩,
  ⟨4040042,4290760⟩,
  ⟨4039960,4290682⟩,
  ⟨4039877,4290603⟩,
  ⟨4039795,4290525⟩,
  ⟨4039712,4290448⟩
]

theorem screenB599700Block05664_05696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05664 screenB599700Boundary05696 screenB599700Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5664 screenB599700Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05696_05728 : List CellEndpoint := [
  ⟨4039630,4290370⟩,
  ⟨4039548,4290292⟩,
  ⟨4039465,4290214⟩,
  ⟨4039383,4290136⟩,
  ⟨4039301,4290058⟩,
  ⟨4039218,4289980⟩,
  ⟨4039136,4289902⟩,
  ⟨4039054,4289824⟩,
  ⟨4038971,4289746⟩,
  ⟨4038889,4289668⟩,
  ⟨4038807,4289590⟩,
  ⟨4038725,4289513⟩,
  ⟨4038643,4289435⟩,
  ⟨4038560,4289357⟩,
  ⟨4038478,4289279⟩,
  ⟨4038396,4289201⟩,
  ⟨4038314,4289124⟩,
  ⟨4038232,4289046⟩,
  ⟨4038149,4288968⟩,
  ⟨4038067,4288890⟩,
  ⟨4037985,4288813⟩,
  ⟨4037903,4288735⟩,
  ⟨4037821,4288657⟩,
  ⟨4037739,4288579⟩,
  ⟨4037657,4288502⟩,
  ⟨4037575,4288424⟩,
  ⟨4037493,4288346⟩,
  ⟨4037411,4288269⟩,
  ⟨4037329,4288191⟩,
  ⟨4037247,4288114⟩,
  ⟨4037165,4288036⟩,
  ⟨4037083,4287958⟩
]

theorem screenB599700Block05696_05728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05696 screenB599700Boundary05728 screenB599700Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5696 screenB599700Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05728_05760 : List CellEndpoint := [
  ⟨4037001,4287881⟩,
  ⟨4036919,4287803⟩,
  ⟨4036837,4287726⟩,
  ⟨4036755,4287648⟩,
  ⟨4036673,4287570⟩,
  ⟨4036591,4287493⟩,
  ⟨4036509,4287415⟩,
  ⟨4036427,4287338⟩,
  ⟨4036346,4287260⟩,
  ⟨4036264,4287183⟩,
  ⟨4036182,4287106⟩,
  ⟨4036100,4287028⟩,
  ⟨4036018,4286951⟩,
  ⟨4035936,4286873⟩,
  ⟨4035855,4286796⟩,
  ⟨4035773,4286718⟩,
  ⟨4035691,4286641⟩,
  ⟨4035609,4286564⟩,
  ⟨4035528,4286486⟩,
  ⟨4035446,4286409⟩,
  ⟨4035364,4286332⟩,
  ⟨4035283,4286254⟩,
  ⟨4035201,4286177⟩,
  ⟨4035119,4286100⟩,
  ⟨4035038,4286022⟩,
  ⟨4034956,4285945⟩,
  ⟨4034874,4285868⟩,
  ⟨4034793,4285791⟩,
  ⟨4034711,4285713⟩,
  ⟨4034629,4285636⟩,
  ⟨4034548,4285559⟩,
  ⟨4034466,4285482⟩
]

theorem screenB599700Block05728_05760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05728 screenB599700Boundary05760 screenB599700Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5728 screenB599700Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05760_05792 : List CellEndpoint := [
  ⟨4034385,4285404⟩,
  ⟨4034303,4285327⟩,
  ⟨4034222,4285250⟩,
  ⟨4034140,4285173⟩,
  ⟨4034059,4285096⟩,
  ⟨4033977,4285019⟩,
  ⟨4033896,4284942⟩,
  ⟨4033814,4284864⟩,
  ⟨4033733,4284787⟩,
  ⟨4033651,4284710⟩,
  ⟨4033570,4284633⟩,
  ⟨4033488,4284556⟩,
  ⟨4033407,4284479⟩,
  ⟨4033326,4284402⟩,
  ⟨4033244,4284325⟩,
  ⟨4033163,4284248⟩,
  ⟨4033082,4284171⟩,
  ⟨4033000,4284094⟩,
  ⟨4032919,4284017⟩,
  ⟨4032838,4283940⟩,
  ⟨4032756,4283863⟩,
  ⟨4032675,4283786⟩,
  ⟨4032594,4283709⟩,
  ⟨4032512,4283632⟩,
  ⟨4032431,4283555⟩,
  ⟨4032350,4283479⟩,
  ⟨4032269,4283402⟩,
  ⟨4032188,4283325⟩,
  ⟨4032106,4283248⟩,
  ⟨4032025,4283171⟩,
  ⟨4031944,4283094⟩,
  ⟨4031863,4283017⟩
]

theorem screenB599700Block05760_05792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05760 screenB599700Boundary05792 screenB599700Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5760 screenB599700Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05792_05824 : List CellEndpoint := [
  ⟨4031782,4282941⟩,
  ⟨4031700,4282864⟩,
  ⟨4031619,4282787⟩,
  ⟨4031538,4282710⟩,
  ⟨4031457,4282634⟩,
  ⟨4031376,4282557⟩,
  ⟨4031295,4282480⟩,
  ⟨4031214,4282403⟩,
  ⟨4031133,4282327⟩,
  ⟨4031052,4282250⟩,
  ⟨4030971,4282173⟩,
  ⟨4030890,4282097⟩,
  ⟨4030809,4282020⟩,
  ⟨4030728,4281943⟩,
  ⟨4030647,4281867⟩,
  ⟨4030566,4281790⟩,
  ⟨4030485,4281713⟩,
  ⟨4030404,4281637⟩,
  ⟨4030323,4281560⟩,
  ⟨4030242,4281484⟩,
  ⟨4030161,4281407⟩,
  ⟨4030080,4281330⟩,
  ⟨4029999,4281254⟩,
  ⟨4029918,4281177⟩,
  ⟨4029838,4281101⟩,
  ⟨4029757,4281024⟩,
  ⟨4029676,4280948⟩,
  ⟨4029595,4280871⟩,
  ⟨4029514,4280795⟩,
  ⟨4029434,4280718⟩,
  ⟨4029353,4280642⟩,
  ⟨4029272,4280565⟩
]

theorem screenB599700Block05792_05824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05792 screenB599700Boundary05824 screenB599700Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5792 screenB599700Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05824_05856 : List CellEndpoint := [
  ⟨4029191,4280489⟩,
  ⟨4029110,4280413⟩,
  ⟨4029030,4280336⟩,
  ⟨4028949,4280260⟩,
  ⟨4028868,4280183⟩,
  ⟨4028788,4280107⟩,
  ⟨4028707,4280031⟩,
  ⟨4028626,4279954⟩,
  ⟨4028546,4279878⟩,
  ⟨4028465,4279802⟩,
  ⟨4028384,4279725⟩,
  ⟨4028304,4279649⟩,
  ⟨4028223,4279573⟩,
  ⟨4028142,4279497⟩,
  ⟨4028062,4279420⟩,
  ⟨4027981,4279344⟩,
  ⟨4027901,4279268⟩,
  ⟨4027820,4279192⟩,
  ⟨4027740,4279115⟩,
  ⟨4027659,4279039⟩,
  ⟨4027579,4278963⟩,
  ⟨4027498,4278887⟩,
  ⟨4027418,4278811⟩,
  ⟨4027337,4278735⟩,
  ⟨4027257,4278658⟩,
  ⟨4027176,4278582⟩,
  ⟨4027096,4278506⟩,
  ⟨4027015,4278430⟩,
  ⟨4026935,4278354⟩,
  ⟨4026855,4278278⟩,
  ⟨4026774,4278202⟩,
  ⟨4026694,4278126⟩
]

theorem screenB599700Block05824_05856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05824 screenB599700Boundary05856 screenB599700Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5824 screenB599700Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05856_05888 : List CellEndpoint := [
  ⟨4026614,4278050⟩,
  ⟨4026533,4277974⟩,
  ⟨4026453,4277898⟩,
  ⟨4026372,4277822⟩,
  ⟨4026292,4277746⟩,
  ⟨4026212,4277670⟩,
  ⟨4026132,4277594⟩,
  ⟨4026051,4277518⟩,
  ⟨4025971,4277442⟩,
  ⟨4025891,4277366⟩,
  ⟨4025811,4277290⟩,
  ⟨4025730,4277214⟩,
  ⟨4025650,4277138⟩,
  ⟨4025570,4277062⟩,
  ⟨4025490,4276986⟩,
  ⟨4025410,4276910⟩,
  ⟨4025329,4276835⟩,
  ⟨4025249,4276759⟩,
  ⟨4025169,4276683⟩,
  ⟨4025089,4276607⟩,
  ⟨4025009,4276531⟩,
  ⟨4024929,4276455⟩,
  ⟨4024849,4276380⟩,
  ⟨4024769,4276304⟩,
  ⟨4024688,4276228⟩,
  ⟨4024608,4276152⟩,
  ⟨4024528,4276077⟩,
  ⟨4024448,4276001⟩,
  ⟨4024368,4275925⟩,
  ⟨4024288,4275849⟩,
  ⟨4024208,4275774⟩,
  ⟨4024128,4275698⟩
]

theorem screenB599700Block05856_05888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05856 screenB599700Boundary05888 screenB599700Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5856 screenB599700Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05888_05920 : List CellEndpoint := [
  ⟨4024048,4275622⟩,
  ⟨4023968,4275547⟩,
  ⟨4023888,4275471⟩,
  ⟨4023808,4275395⟩,
  ⟨4023729,4275320⟩,
  ⟨4023649,4275244⟩,
  ⟨4023569,4275169⟩,
  ⟨4023489,4275093⟩,
  ⟨4023409,4275017⟩,
  ⟨4023329,4274942⟩,
  ⟨4023249,4274866⟩,
  ⟨4023169,4274791⟩,
  ⟨4023090,4274715⟩,
  ⟨4023010,4274640⟩,
  ⟨4022930,4274564⟩,
  ⟨4022850,4274489⟩,
  ⟨4022770,4274413⟩,
  ⟨4022691,4274338⟩,
  ⟨4022611,4274262⟩,
  ⟨4022531,4274187⟩,
  ⟨4022451,4274111⟩,
  ⟨4022372,4274036⟩,
  ⟨4022292,4273960⟩,
  ⟨4022212,4273885⟩,
  ⟨4022133,4273810⟩,
  ⟨4022053,4273734⟩,
  ⟨4021973,4273659⟩,
  ⟨4021894,4273584⟩,
  ⟨4021814,4273508⟩,
  ⟨4021734,4273433⟩,
  ⟨4021655,4273358⟩,
  ⟨4021575,4273282⟩
]

theorem screenB599700Block05888_05920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05888 screenB599700Boundary05920 screenB599700Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5888 screenB599700Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05920_05952 : List CellEndpoint := [
  ⟨4021496,4273207⟩,
  ⟨4021416,4273132⟩,
  ⟨4021336,4273056⟩,
  ⟨4021257,4272981⟩,
  ⟨4021177,4272906⟩,
  ⟨4021098,4272831⟩,
  ⟨4021018,4272755⟩,
  ⟨4020939,4272680⟩,
  ⟨4020859,4272605⟩,
  ⟨4020780,4272530⟩,
  ⟨4020700,4272455⟩,
  ⟨4020621,4272379⟩,
  ⟨4020541,4272304⟩,
  ⟨4020462,4272229⟩,
  ⟨4020383,4272154⟩,
  ⟨4020303,4272079⟩,
  ⟨4020224,4272004⟩,
  ⟨4020144,4271929⟩,
  ⟨4020065,4271853⟩,
  ⟨4019986,4271778⟩,
  ⟨4019906,4271703⟩,
  ⟨4019827,4271628⟩,
  ⟨4019748,4271553⟩,
  ⟨4019668,4271478⟩,
  ⟨4019589,4271403⟩,
  ⟨4019510,4271328⟩,
  ⟨4019430,4271253⟩,
  ⟨4019351,4271178⟩,
  ⟨4019272,4271103⟩,
  ⟨4019193,4271028⟩,
  ⟨4019113,4270953⟩,
  ⟨4019034,4270878⟩
]

theorem screenB599700Block05920_05952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05920 screenB599700Boundary05952 screenB599700Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5920 screenB599700Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05952_05984 : List CellEndpoint := [
  ⟨4018955,4270803⟩,
  ⟨4018876,4270728⟩,
  ⟨4018797,4270653⟩,
  ⟨4018717,4270579⟩,
  ⟨4018638,4270504⟩,
  ⟨4018559,4270429⟩,
  ⟨4018480,4270354⟩,
  ⟨4018401,4270279⟩,
  ⟨4018322,4270204⟩,
  ⟨4018243,4270129⟩,
  ⟨4018164,4270055⟩,
  ⟨4018084,4269980⟩,
  ⟨4018005,4269905⟩,
  ⟨4017926,4269830⟩,
  ⟨4017847,4269755⟩,
  ⟨4017768,4269681⟩,
  ⟨4017689,4269606⟩,
  ⟨4017610,4269531⟩,
  ⟨4017531,4269456⟩,
  ⟨4017452,4269382⟩,
  ⟨4017373,4269307⟩,
  ⟨4017294,4269232⟩,
  ⟨4017215,4269158⟩,
  ⟨4017136,4269083⟩,
  ⟨4017057,4269008⟩,
  ⟨4016979,4268934⟩,
  ⟨4016900,4268859⟩,
  ⟨4016821,4268784⟩,
  ⟨4016742,4268710⟩,
  ⟨4016663,4268635⟩,
  ⟨4016584,4268560⟩,
  ⟨4016505,4268486⟩
]

theorem screenB599700Block05952_05984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05952 screenB599700Boundary05984 screenB599700Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5952 screenB599700Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05984_06016 : List CellEndpoint := [
  ⟨4016427,4268411⟩,
  ⟨4016348,4268337⟩,
  ⟨4016269,4268262⟩,
  ⟨4016190,4268188⟩,
  ⟨4016111,4268113⟩,
  ⟨4016033,4268039⟩,
  ⟨4015954,4267964⟩,
  ⟨4015875,4267890⟩,
  ⟨4015796,4267815⟩,
  ⟨4015718,4267741⟩,
  ⟨4015639,4267666⟩,
  ⟨4015560,4267592⟩,
  ⟨4015481,4267517⟩,
  ⟨4015403,4267443⟩,
  ⟨4015324,4267368⟩,
  ⟨4015245,4267294⟩,
  ⟨4015167,4267220⟩,
  ⟨4015088,4267145⟩,
  ⟨4015010,4267071⟩,
  ⟨4014931,4266996⟩,
  ⟨4014852,4266922⟩,
  ⟨4014774,4266848⟩,
  ⟨4014695,4266773⟩,
  ⟨4014617,4266699⟩,
  ⟨4014538,4266625⟩,
  ⟨4014460,4266551⟩,
  ⟨4014381,4266476⟩,
  ⟨4014302,4266402⟩,
  ⟨4014224,4266328⟩,
  ⟨4014145,4266253⟩,
  ⟨4014067,4266179⟩,
  ⟨4013989,4266105⟩
]

theorem screenB599700Block05984_06016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05984 screenB599700Boundary06016 screenB599700Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 5984 screenB599700Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06016_06048 : List CellEndpoint := [
  ⟨4013910,4266031⟩,
  ⟨4013832,4265957⟩,
  ⟨4013753,4265882⟩,
  ⟨4013675,4265808⟩,
  ⟨4013596,4265734⟩,
  ⟨4013518,4265660⟩,
  ⟨4013440,4265586⟩,
  ⟨4013361,4265512⟩,
  ⟨4013283,4265437⟩,
  ⟨4013204,4265363⟩,
  ⟨4013126,4265289⟩,
  ⟨4013048,4265215⟩,
  ⟨4012969,4265141⟩,
  ⟨4012891,4265067⟩,
  ⟨4012813,4264993⟩,
  ⟨4012735,4264919⟩,
  ⟨4012656,4264845⟩,
  ⟨4012578,4264771⟩,
  ⟨4012500,4264697⟩,
  ⟨4012422,4264623⟩,
  ⟨4012343,4264549⟩,
  ⟨4012265,4264475⟩,
  ⟨4012187,4264401⟩,
  ⟨4012109,4264327⟩,
  ⟨4012031,4264253⟩,
  ⟨4011952,4264179⟩,
  ⟨4011874,4264105⟩,
  ⟨4011796,4264031⟩,
  ⟨4011718,4263957⟩,
  ⟨4011640,4263883⟩,
  ⟨4011562,4263810⟩,
  ⟨4011484,4263736⟩
]

theorem screenB599700Block06016_06048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06016 screenB599700Boundary06048 screenB599700Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6016 screenB599700Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06048_06080 : List CellEndpoint := [
  ⟨4011406,4263662⟩,
  ⟨4011327,4263588⟩,
  ⟨4011249,4263514⟩,
  ⟨4011171,4263440⟩,
  ⟨4011093,4263366⟩,
  ⟨4011015,4263293⟩,
  ⟨4010937,4263219⟩,
  ⟨4010859,4263145⟩,
  ⟨4010781,4263071⟩,
  ⟨4010703,4262998⟩,
  ⟨4010625,4262924⟩,
  ⟨4010547,4262850⟩,
  ⟨4010469,4262776⟩,
  ⟨4010391,4262703⟩,
  ⟨4010314,4262629⟩,
  ⟨4010236,4262555⟩,
  ⟨4010158,4262482⟩,
  ⟨4010080,4262408⟩,
  ⟨4010002,4262334⟩,
  ⟨4009924,4262261⟩,
  ⟨4009846,4262187⟩,
  ⟨4009768,4262113⟩,
  ⟨4009690,4262040⟩,
  ⟨4009613,4261966⟩,
  ⟨4009535,4261892⟩,
  ⟨4009457,4261819⟩,
  ⟨4009379,4261745⟩,
  ⟨4009301,4261672⟩,
  ⟨4009224,4261598⟩,
  ⟨4009146,4261525⟩,
  ⟨4009068,4261451⟩,
  ⟨4008990,4261378⟩
]

theorem screenB599700Block06048_06080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06048 screenB599700Boundary06080 screenB599700Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6048 screenB599700Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06080_06112 : List CellEndpoint := [
  ⟨4008913,4261304⟩,
  ⟨4008835,4261231⟩,
  ⟨4008757,4261157⟩,
  ⟨4008680,4261084⟩,
  ⟨4008602,4261010⟩,
  ⟨4008524,4260937⟩,
  ⟨4008447,4260863⟩,
  ⟨4008369,4260790⟩,
  ⟨4008291,4260716⟩,
  ⟨4008214,4260643⟩,
  ⟨4008136,4260570⟩,
  ⟨4008059,4260496⟩,
  ⟨4007981,4260423⟩,
  ⟨4007903,4260349⟩,
  ⟨4007826,4260276⟩,
  ⟨4007748,4260203⟩,
  ⟨4007671,4260129⟩,
  ⟨4007593,4260056⟩,
  ⟨4007516,4259983⟩,
  ⟨4007438,4259910⟩,
  ⟨4007361,4259836⟩,
  ⟨4007283,4259763⟩,
  ⟨4007206,4259690⟩,
  ⟨4007128,4259616⟩,
  ⟨4007051,4259543⟩,
  ⟨4006973,4259470⟩,
  ⟨4006896,4259397⟩,
  ⟨4006819,4259323⟩,
  ⟨4006741,4259250⟩,
  ⟨4006664,4259177⟩,
  ⟨4006586,4259104⟩,
  ⟨4006509,4259031⟩
]

theorem screenB599700Block06080_06112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06080 screenB599700Boundary06112 screenB599700Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6080 screenB599700Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06112_06144 : List CellEndpoint := [
  ⟨4006432,4258958⟩,
  ⟨4006354,4258884⟩,
  ⟨4006277,4258811⟩,
  ⟨4006200,4258738⟩,
  ⟨4006122,4258665⟩,
  ⟨4006045,4258592⟩,
  ⟨4005968,4258519⟩,
  ⟨4005890,4258446⟩,
  ⟨4005813,4258373⟩,
  ⟨4005736,4258300⟩,
  ⟨4005659,4258227⟩,
  ⟨4005581,4258154⟩,
  ⟨4005504,4258080⟩,
  ⟨4005427,4258007⟩,
  ⟨4005350,4257934⟩,
  ⟨4005273,4257861⟩,
  ⟨4005195,4257788⟩,
  ⟨4005118,4257716⟩,
  ⟨4005041,4257643⟩,
  ⟨4004964,4257570⟩,
  ⟨4004887,4257497⟩,
  ⟨4004810,4257424⟩,
  ⟨4004732,4257351⟩,
  ⟨4004655,4257278⟩,
  ⟨4004578,4257205⟩,
  ⟨4004501,4257132⟩,
  ⟨4004424,4257059⟩,
  ⟨4004347,4256986⟩,
  ⟨4004270,4256913⟩,
  ⟨4004193,4256841⟩,
  ⟨4004116,4256768⟩,
  ⟨4004039,4256695⟩
]

theorem screenB599700Block06112_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06112 screenB599700Boundary06144 screenB599700Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6112 screenB599700Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows05120_05184 : List CellEndpoint := screenB599700Rows05120_05152++screenB599700Rows05152_05184
theorem screenB599700Block05120_05184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary05184 screenB599700Rows05120_05184 :=
  screenB599700Block05120_05152.append screenB599700Block05152_05184

def screenB599700Rows05184_05248 : List CellEndpoint := screenB599700Rows05184_05216++screenB599700Rows05216_05248
theorem screenB599700Block05184_05248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05184 screenB599700Boundary05248 screenB599700Rows05184_05248 :=
  screenB599700Block05184_05216.append screenB599700Block05216_05248

def screenB599700Rows05120_05248 : List CellEndpoint := screenB599700Rows05120_05184++screenB599700Rows05184_05248
theorem screenB599700Block05120_05248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary05248 screenB599700Rows05120_05248 :=
  screenB599700Block05120_05184.append screenB599700Block05184_05248

def screenB599700Rows05248_05312 : List CellEndpoint := screenB599700Rows05248_05280++screenB599700Rows05280_05312
theorem screenB599700Block05248_05312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05248 screenB599700Boundary05312 screenB599700Rows05248_05312 :=
  screenB599700Block05248_05280.append screenB599700Block05280_05312

def screenB599700Rows05312_05376 : List CellEndpoint := screenB599700Rows05312_05344++screenB599700Rows05344_05376
theorem screenB599700Block05312_05376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05312 screenB599700Boundary05376 screenB599700Rows05312_05376 :=
  screenB599700Block05312_05344.append screenB599700Block05344_05376

def screenB599700Rows05248_05376 : List CellEndpoint := screenB599700Rows05248_05312++screenB599700Rows05312_05376
theorem screenB599700Block05248_05376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05248 screenB599700Boundary05376 screenB599700Rows05248_05376 :=
  screenB599700Block05248_05312.append screenB599700Block05312_05376

def screenB599700Rows05120_05376 : List CellEndpoint := screenB599700Rows05120_05248++screenB599700Rows05248_05376
theorem screenB599700Block05120_05376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary05376 screenB599700Rows05120_05376 :=
  screenB599700Block05120_05248.append screenB599700Block05248_05376

def screenB599700Rows05376_05440 : List CellEndpoint := screenB599700Rows05376_05408++screenB599700Rows05408_05440
theorem screenB599700Block05376_05440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05376 screenB599700Boundary05440 screenB599700Rows05376_05440 :=
  screenB599700Block05376_05408.append screenB599700Block05408_05440

def screenB599700Rows05440_05504 : List CellEndpoint := screenB599700Rows05440_05472++screenB599700Rows05472_05504
theorem screenB599700Block05440_05504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05440 screenB599700Boundary05504 screenB599700Rows05440_05504 :=
  screenB599700Block05440_05472.append screenB599700Block05472_05504

def screenB599700Rows05376_05504 : List CellEndpoint := screenB599700Rows05376_05440++screenB599700Rows05440_05504
theorem screenB599700Block05376_05504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05376 screenB599700Boundary05504 screenB599700Rows05376_05504 :=
  screenB599700Block05376_05440.append screenB599700Block05440_05504

def screenB599700Rows05504_05568 : List CellEndpoint := screenB599700Rows05504_05536++screenB599700Rows05536_05568
theorem screenB599700Block05504_05568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05504 screenB599700Boundary05568 screenB599700Rows05504_05568 :=
  screenB599700Block05504_05536.append screenB599700Block05536_05568

def screenB599700Rows05568_05632 : List CellEndpoint := screenB599700Rows05568_05600++screenB599700Rows05600_05632
theorem screenB599700Block05568_05632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05568 screenB599700Boundary05632 screenB599700Rows05568_05632 :=
  screenB599700Block05568_05600.append screenB599700Block05600_05632

def screenB599700Rows05504_05632 : List CellEndpoint := screenB599700Rows05504_05568++screenB599700Rows05568_05632
theorem screenB599700Block05504_05632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05504 screenB599700Boundary05632 screenB599700Rows05504_05632 :=
  screenB599700Block05504_05568.append screenB599700Block05568_05632

def screenB599700Rows05376_05632 : List CellEndpoint := screenB599700Rows05376_05504++screenB599700Rows05504_05632
theorem screenB599700Block05376_05632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05376 screenB599700Boundary05632 screenB599700Rows05376_05632 :=
  screenB599700Block05376_05504.append screenB599700Block05504_05632

def screenB599700Rows05120_05632 : List CellEndpoint := screenB599700Rows05120_05376++screenB599700Rows05376_05632
theorem screenB599700Block05120_05632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary05632 screenB599700Rows05120_05632 :=
  screenB599700Block05120_05376.append screenB599700Block05376_05632

def screenB599700Rows05632_05696 : List CellEndpoint := screenB599700Rows05632_05664++screenB599700Rows05664_05696
theorem screenB599700Block05632_05696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05632 screenB599700Boundary05696 screenB599700Rows05632_05696 :=
  screenB599700Block05632_05664.append screenB599700Block05664_05696

def screenB599700Rows05696_05760 : List CellEndpoint := screenB599700Rows05696_05728++screenB599700Rows05728_05760
theorem screenB599700Block05696_05760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05696 screenB599700Boundary05760 screenB599700Rows05696_05760 :=
  screenB599700Block05696_05728.append screenB599700Block05728_05760

def screenB599700Rows05632_05760 : List CellEndpoint := screenB599700Rows05632_05696++screenB599700Rows05696_05760
theorem screenB599700Block05632_05760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05632 screenB599700Boundary05760 screenB599700Rows05632_05760 :=
  screenB599700Block05632_05696.append screenB599700Block05696_05760

def screenB599700Rows05760_05824 : List CellEndpoint := screenB599700Rows05760_05792++screenB599700Rows05792_05824
theorem screenB599700Block05760_05824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05760 screenB599700Boundary05824 screenB599700Rows05760_05824 :=
  screenB599700Block05760_05792.append screenB599700Block05792_05824

def screenB599700Rows05824_05888 : List CellEndpoint := screenB599700Rows05824_05856++screenB599700Rows05856_05888
theorem screenB599700Block05824_05888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05824 screenB599700Boundary05888 screenB599700Rows05824_05888 :=
  screenB599700Block05824_05856.append screenB599700Block05856_05888

def screenB599700Rows05760_05888 : List CellEndpoint := screenB599700Rows05760_05824++screenB599700Rows05824_05888
theorem screenB599700Block05760_05888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05760 screenB599700Boundary05888 screenB599700Rows05760_05888 :=
  screenB599700Block05760_05824.append screenB599700Block05824_05888

def screenB599700Rows05632_05888 : List CellEndpoint := screenB599700Rows05632_05760++screenB599700Rows05760_05888
theorem screenB599700Block05632_05888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05632 screenB599700Boundary05888 screenB599700Rows05632_05888 :=
  screenB599700Block05632_05760.append screenB599700Block05760_05888

def screenB599700Rows05888_05952 : List CellEndpoint := screenB599700Rows05888_05920++screenB599700Rows05920_05952
theorem screenB599700Block05888_05952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05888 screenB599700Boundary05952 screenB599700Rows05888_05952 :=
  screenB599700Block05888_05920.append screenB599700Block05920_05952

def screenB599700Rows05952_06016 : List CellEndpoint := screenB599700Rows05952_05984++screenB599700Rows05984_06016
theorem screenB599700Block05952_06016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05952 screenB599700Boundary06016 screenB599700Rows05952_06016 :=
  screenB599700Block05952_05984.append screenB599700Block05984_06016

def screenB599700Rows05888_06016 : List CellEndpoint := screenB599700Rows05888_05952++screenB599700Rows05952_06016
theorem screenB599700Block05888_06016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05888 screenB599700Boundary06016 screenB599700Rows05888_06016 :=
  screenB599700Block05888_05952.append screenB599700Block05952_06016

def screenB599700Rows06016_06080 : List CellEndpoint := screenB599700Rows06016_06048++screenB599700Rows06048_06080
theorem screenB599700Block06016_06080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06016 screenB599700Boundary06080 screenB599700Rows06016_06080 :=
  screenB599700Block06016_06048.append screenB599700Block06048_06080

def screenB599700Rows06080_06144 : List CellEndpoint := screenB599700Rows06080_06112++screenB599700Rows06112_06144
theorem screenB599700Block06080_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06080 screenB599700Boundary06144 screenB599700Rows06080_06144 :=
  screenB599700Block06080_06112.append screenB599700Block06112_06144

def screenB599700Rows06016_06144 : List CellEndpoint := screenB599700Rows06016_06080++screenB599700Rows06080_06144
theorem screenB599700Block06016_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06016 screenB599700Boundary06144 screenB599700Rows06016_06144 :=
  screenB599700Block06016_06080.append screenB599700Block06080_06144

def screenB599700Rows05888_06144 : List CellEndpoint := screenB599700Rows05888_06016++screenB599700Rows06016_06144
theorem screenB599700Block05888_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05888 screenB599700Boundary06144 screenB599700Rows05888_06144 :=
  screenB599700Block05888_06016.append screenB599700Block06016_06144

def screenB599700Rows05632_06144 : List CellEndpoint := screenB599700Rows05632_05888++screenB599700Rows05888_06144
theorem screenB599700Block05632_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05632 screenB599700Boundary06144 screenB599700Rows05632_06144 :=
  screenB599700Block05632_05888.append screenB599700Block05888_06144

def screenB599700Rows05120_06144 : List CellEndpoint := screenB599700Rows05120_05632++screenB599700Rows05632_06144
theorem screenB599700Block05120_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary05120 screenB599700Boundary06144 screenB599700Rows05120_06144 :=
  screenB599700Block05120_05632.append screenB599700Block05632_06144

end V8.RealModel.ScreenGrid
