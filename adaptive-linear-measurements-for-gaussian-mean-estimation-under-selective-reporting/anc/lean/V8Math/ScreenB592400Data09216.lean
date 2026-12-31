import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows09216_09248 : List CellEndpoint := [
  ⟨3804172,4068711⟩,
  ⟨3804118,4068661⟩,
  ⟨3804064,4068610⟩,
  ⟨3804010,4068559⟩,
  ⟨3803955,4068509⟩,
  ⟨3803901,4068458⟩,
  ⟨3803847,4068408⟩,
  ⟨3803793,4068357⟩,
  ⟨3803739,4068307⟩,
  ⟨3803684,4068256⟩,
  ⟨3803630,4068206⟩,
  ⟨3803576,4068155⟩,
  ⟨3803522,4068105⟩,
  ⟨3803468,4068054⟩,
  ⟨3803414,4068004⟩,
  ⟨3803359,4067953⟩,
  ⟨3803305,4067903⟩,
  ⟨3803251,4067852⟩,
  ⟨3803197,4067802⟩,
  ⟨3803143,4067751⟩,
  ⟨3803089,4067701⟩,
  ⟨3803035,4067650⟩,
  ⟨3802981,4067600⟩,
  ⟨3802926,4067549⟩,
  ⟨3802872,4067499⟩,
  ⟨3802818,4067448⟩,
  ⟨3802764,4067398⟩,
  ⟨3802710,4067348⟩,
  ⟨3802656,4067297⟩,
  ⟨3802602,4067247⟩,
  ⟨3802548,4067196⟩,
  ⟨3802494,4067146⟩
]

theorem screenB592400Block09216_09248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary09248 screenB592400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9216 screenB592400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09248_09280 : List CellEndpoint := [
  ⟨3802440,4067095⟩,
  ⟨3802386,4067045⟩,
  ⟨3802332,4066995⟩,
  ⟨3802278,4066944⟩,
  ⟨3802224,4066894⟩,
  ⟨3802170,4066843⟩,
  ⟨3802116,4066793⟩,
  ⟨3802062,4066743⟩,
  ⟨3802008,4066692⟩,
  ⟨3801954,4066642⟩,
  ⟨3801900,4066591⟩,
  ⟨3801845,4066541⟩,
  ⟨3801791,4066491⟩,
  ⟨3801738,4066440⟩,
  ⟨3801684,4066390⟩,
  ⟨3801630,4066340⟩,
  ⟨3801576,4066289⟩,
  ⟨3801522,4066239⟩,
  ⟨3801468,4066189⟩,
  ⟨3801414,4066138⟩,
  ⟨3801360,4066088⟩,
  ⟨3801306,4066038⟩,
  ⟨3801252,4065987⟩,
  ⟨3801198,4065937⟩,
  ⟨3801144,4065887⟩,
  ⟨3801090,4065837⟩,
  ⟨3801036,4065786⟩,
  ⟨3800982,4065736⟩,
  ⟨3800928,4065686⟩,
  ⟨3800874,4065635⟩,
  ⟨3800820,4065585⟩,
  ⟨3800766,4065535⟩
]

theorem screenB592400Block09248_09280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09248 screenB592400Boundary09280 screenB592400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9248 screenB592400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09280_09312 : List CellEndpoint := [
  ⟨3800712,4065485⟩,
  ⟨3800659,4065434⟩,
  ⟨3800605,4065384⟩,
  ⟨3800551,4065334⟩,
  ⟨3800497,4065284⟩,
  ⟨3800443,4065233⟩,
  ⟨3800389,4065183⟩,
  ⟨3800335,4065133⟩,
  ⟨3800281,4065083⟩,
  ⟨3800227,4065032⟩,
  ⟨3800174,4064982⟩,
  ⟨3800120,4064932⟩,
  ⟨3800066,4064882⟩,
  ⟨3800012,4064832⟩,
  ⟨3799958,4064781⟩,
  ⟨3799904,4064731⟩,
  ⟨3799851,4064681⟩,
  ⟨3799797,4064631⟩,
  ⟨3799743,4064581⟩,
  ⟨3799689,4064531⟩,
  ⟨3799635,4064480⟩,
  ⟨3799582,4064430⟩,
  ⟨3799528,4064380⟩,
  ⟨3799474,4064330⟩,
  ⟨3799420,4064280⟩,
  ⟨3799366,4064230⟩,
  ⟨3799313,4064179⟩,
  ⟨3799259,4064129⟩,
  ⟨3799205,4064079⟩,
  ⟨3799151,4064029⟩,
  ⟨3799098,4063979⟩,
  ⟨3799044,4063929⟩
]

theorem screenB592400Block09280_09312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09280 screenB592400Boundary09312 screenB592400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9280 screenB592400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09312_09344 : List CellEndpoint := [
  ⟨3798990,4063879⟩,
  ⟨3798936,4063829⟩,
  ⟨3798883,4063779⟩,
  ⟨3798829,4063728⟩,
  ⟨3798775,4063678⟩,
  ⟨3798721,4063628⟩,
  ⟨3798668,4063578⟩,
  ⟨3798614,4063528⟩,
  ⟨3798560,4063478⟩,
  ⟨3798507,4063428⟩,
  ⟨3798453,4063378⟩,
  ⟨3798399,4063328⟩,
  ⟨3798345,4063278⟩,
  ⟨3798292,4063228⟩,
  ⟨3798238,4063178⟩,
  ⟨3798184,4063128⟩,
  ⟨3798131,4063078⟩,
  ⟨3798077,4063028⟩,
  ⟨3798023,4062978⟩,
  ⟨3797970,4062928⟩,
  ⟨3797916,4062878⟩,
  ⟨3797862,4062828⟩,
  ⟨3797809,4062778⟩,
  ⟨3797755,4062728⟩,
  ⟨3797701,4062678⟩,
  ⟨3797648,4062628⟩,
  ⟨3797594,4062578⟩,
  ⟨3797541,4062528⟩,
  ⟨3797487,4062478⟩,
  ⟨3797433,4062428⟩,
  ⟨3797380,4062378⟩,
  ⟨3797326,4062328⟩
]

theorem screenB592400Block09312_09344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09312 screenB592400Boundary09344 screenB592400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9312 screenB592400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09344_09376 : List CellEndpoint := [
  ⟨3797273,4062278⟩,
  ⟨3797219,4062228⟩,
  ⟨3797165,4062178⟩,
  ⟨3797112,4062128⟩,
  ⟨3797058,4062078⟩,
  ⟨3797005,4062028⟩,
  ⟨3796951,4061978⟩,
  ⟨3796897,4061928⟩,
  ⟨3796844,4061878⟩,
  ⟨3796790,4061828⟩,
  ⟨3796737,4061779⟩,
  ⟨3796683,4061729⟩,
  ⟨3796630,4061679⟩,
  ⟨3796576,4061629⟩,
  ⟨3796523,4061579⟩,
  ⟨3796469,4061529⟩,
  ⟨3796416,4061479⟩,
  ⟨3796362,4061429⟩,
  ⟨3796309,4061380⟩,
  ⟨3796255,4061330⟩,
  ⟨3796202,4061280⟩,
  ⟨3796148,4061230⟩,
  ⟨3796095,4061180⟩,
  ⟨3796041,4061130⟩,
  ⟨3795988,4061080⟩,
  ⟨3795934,4061031⟩,
  ⟨3795881,4060981⟩,
  ⟨3795827,4060931⟩,
  ⟨3795774,4060881⟩,
  ⟨3795720,4060831⟩,
  ⟨3795667,4060781⟩,
  ⟨3795613,4060732⟩
]

theorem screenB592400Block09344_09376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09344 screenB592400Boundary09376 screenB592400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9344 screenB592400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09376_09408 : List CellEndpoint := [
  ⟨3795560,4060682⟩,
  ⟨3795507,4060632⟩,
  ⟨3795453,4060582⟩,
  ⟨3795400,4060533⟩,
  ⟨3795346,4060483⟩,
  ⟨3795293,4060433⟩,
  ⟨3795239,4060383⟩,
  ⟨3795186,4060333⟩,
  ⟨3795133,4060284⟩,
  ⟨3795079,4060234⟩,
  ⟨3795026,4060184⟩,
  ⟨3794972,4060134⟩,
  ⟨3794919,4060085⟩,
  ⟨3794866,4060035⟩,
  ⟨3794812,4059985⟩,
  ⟨3794759,4059935⟩,
  ⟨3794706,4059886⟩,
  ⟨3794652,4059836⟩,
  ⟨3794599,4059786⟩,
  ⟨3794545,4059737⟩,
  ⟨3794492,4059687⟩,
  ⟨3794439,4059637⟩,
  ⟨3794385,4059587⟩,
  ⟨3794332,4059538⟩,
  ⟨3794279,4059488⟩,
  ⟨3794225,4059438⟩,
  ⟨3794172,4059389⟩,
  ⟨3794119,4059339⟩,
  ⟨3794065,4059289⟩,
  ⟨3794012,4059240⟩,
  ⟨3793959,4059190⟩,
  ⟨3793906,4059140⟩
]

theorem screenB592400Block09376_09408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09376 screenB592400Boundary09408 screenB592400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9376 screenB592400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09408_09440 : List CellEndpoint := [
  ⟨3793852,4059091⟩,
  ⟨3793799,4059041⟩,
  ⟨3793746,4058991⟩,
  ⟨3793692,4058942⟩,
  ⟨3793639,4058892⟩,
  ⟨3793586,4058843⟩,
  ⟨3793533,4058793⟩,
  ⟨3793479,4058743⟩,
  ⟨3793426,4058694⟩,
  ⟨3793373,4058644⟩,
  ⟨3793320,4058595⟩,
  ⟨3793266,4058545⟩,
  ⟨3793213,4058495⟩,
  ⟨3793160,4058446⟩,
  ⟨3793107,4058396⟩,
  ⟨3793053,4058347⟩,
  ⟨3793000,4058297⟩,
  ⟨3792947,4058247⟩,
  ⟨3792894,4058198⟩,
  ⟨3792841,4058148⟩,
  ⟨3792787,4058099⟩,
  ⟨3792734,4058049⟩,
  ⟨3792681,4058000⟩,
  ⟨3792628,4057950⟩,
  ⟨3792575,4057901⟩,
  ⟨3792522,4057851⟩,
  ⟨3792468,4057802⟩,
  ⟨3792415,4057752⟩,
  ⟨3792362,4057703⟩,
  ⟨3792309,4057653⟩,
  ⟨3792256,4057603⟩,
  ⟨3792203,4057554⟩
]

theorem screenB592400Block09408_09440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09408 screenB592400Boundary09440 screenB592400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9408 screenB592400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09440_09472 : List CellEndpoint := [
  ⟨3792149,4057504⟩,
  ⟨3792096,4057455⟩,
  ⟨3792043,4057406⟩,
  ⟨3791990,4057356⟩,
  ⟨3791937,4057307⟩,
  ⟨3791884,4057257⟩,
  ⟨3791831,4057208⟩,
  ⟨3791778,4057158⟩,
  ⟨3791724,4057109⟩,
  ⟨3791671,4057059⟩,
  ⟨3791618,4057010⟩,
  ⟨3791565,4056960⟩,
  ⟨3791512,4056911⟩,
  ⟨3791459,4056861⟩,
  ⟨3791406,4056812⟩,
  ⟨3791353,4056763⟩,
  ⟨3791300,4056713⟩,
  ⟨3791247,4056664⟩,
  ⟨3791194,4056614⟩,
  ⟨3791141,4056565⟩,
  ⟨3791088,4056516⟩,
  ⟨3791035,4056466⟩,
  ⟨3790982,4056417⟩,
  ⟨3790928,4056367⟩,
  ⟨3790875,4056318⟩,
  ⟨3790822,4056269⟩,
  ⟨3790769,4056219⟩,
  ⟨3790716,4056170⟩,
  ⟨3790663,4056120⟩,
  ⟨3790610,4056071⟩,
  ⟨3790557,4056022⟩,
  ⟨3790504,4055972⟩
]

theorem screenB592400Block09440_09472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09440 screenB592400Boundary09472 screenB592400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9440 screenB592400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09472_09504 : List CellEndpoint := [
  ⟨3790451,4055923⟩,
  ⟨3790398,4055874⟩,
  ⟨3790345,4055824⟩,
  ⟨3790292,4055775⟩,
  ⟨3790239,4055726⟩,
  ⟨3790187,4055676⟩,
  ⟨3790134,4055627⟩,
  ⟨3790081,4055578⟩,
  ⟨3790028,4055528⟩,
  ⟨3789975,4055479⟩,
  ⟨3789922,4055430⟩,
  ⟨3789869,4055380⟩,
  ⟨3789816,4055331⟩,
  ⟨3789763,4055282⟩,
  ⟨3789710,4055233⟩,
  ⟨3789657,4055183⟩,
  ⟨3789604,4055134⟩,
  ⟨3789551,4055085⟩,
  ⟨3789498,4055036⟩,
  ⟨3789445,4054986⟩,
  ⟨3789393,4054937⟩,
  ⟨3789340,4054888⟩,
  ⟨3789287,4054839⟩,
  ⟨3789234,4054789⟩,
  ⟨3789181,4054740⟩,
  ⟨3789128,4054691⟩,
  ⟨3789075,4054642⟩,
  ⟨3789022,4054592⟩,
  ⟨3788970,4054543⟩,
  ⟨3788917,4054494⟩,
  ⟨3788864,4054445⟩,
  ⟨3788811,4054396⟩
]

theorem screenB592400Block09472_09504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09472 screenB592400Boundary09504 screenB592400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9472 screenB592400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09504_09536 : List CellEndpoint := [
  ⟨3788758,4054346⟩,
  ⟨3788705,4054297⟩,
  ⟨3788652,4054248⟩,
  ⟨3788600,4054199⟩,
  ⟨3788547,4054150⟩,
  ⟨3788494,4054100⟩,
  ⟨3788441,4054051⟩,
  ⟨3788388,4054002⟩,
  ⟨3788336,4053953⟩,
  ⟨3788283,4053904⟩,
  ⟨3788230,4053855⟩,
  ⟨3788177,4053805⟩,
  ⟨3788124,4053756⟩,
  ⟨3788072,4053707⟩,
  ⟨3788019,4053658⟩,
  ⟨3787966,4053609⟩,
  ⟨3787913,4053560⟩,
  ⟨3787860,4053511⟩,
  ⟨3787808,4053462⟩,
  ⟨3787755,4053412⟩,
  ⟨3787702,4053363⟩,
  ⟨3787649,4053314⟩,
  ⟨3787597,4053265⟩,
  ⟨3787544,4053216⟩,
  ⟨3787491,4053167⟩,
  ⟨3787438,4053118⟩,
  ⟨3787386,4053069⟩,
  ⟨3787333,4053020⟩,
  ⟨3787280,4052971⟩,
  ⟨3787228,4052922⟩,
  ⟨3787175,4052873⟩,
  ⟨3787122,4052823⟩
]

theorem screenB592400Block09504_09536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09504 screenB592400Boundary09536 screenB592400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9504 screenB592400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09536_09568 : List CellEndpoint := [
  ⟨3787070,4052774⟩,
  ⟨3787017,4052725⟩,
  ⟨3786964,4052676⟩,
  ⟨3786911,4052627⟩,
  ⟨3786859,4052578⟩,
  ⟨3786806,4052529⟩,
  ⟨3786753,4052480⟩,
  ⟨3786701,4052431⟩,
  ⟨3786648,4052382⟩,
  ⟨3786595,4052333⟩,
  ⟨3786543,4052284⟩,
  ⟨3786490,4052235⟩,
  ⟨3786438,4052186⟩,
  ⟨3786385,4052137⟩,
  ⟨3786332,4052088⟩,
  ⟨3786280,4052039⟩,
  ⟨3786227,4051990⟩,
  ⟨3786174,4051941⟩,
  ⟨3786122,4051892⟩,
  ⟨3786069,4051843⟩,
  ⟨3786017,4051794⟩,
  ⟨3785964,4051745⟩,
  ⟨3785911,4051696⟩,
  ⟨3785859,4051647⟩,
  ⟨3785806,4051599⟩,
  ⟨3785754,4051550⟩,
  ⟨3785701,4051501⟩,
  ⟨3785648,4051452⟩,
  ⟨3785596,4051403⟩,
  ⟨3785543,4051354⟩,
  ⟨3785491,4051305⟩,
  ⟨3785438,4051256⟩
]

theorem screenB592400Block09536_09568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09536 screenB592400Boundary09568 screenB592400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9536 screenB592400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09568_09600 : List CellEndpoint := [
  ⟨3785386,4051207⟩,
  ⟨3785333,4051158⟩,
  ⟨3785281,4051109⟩,
  ⟨3785228,4051060⟩,
  ⟨3785176,4051012⟩,
  ⟨3785123,4050963⟩,
  ⟨3785070,4050914⟩,
  ⟨3785018,4050865⟩,
  ⟨3784965,4050816⟩,
  ⟨3784913,4050767⟩,
  ⟨3784860,4050718⟩,
  ⟨3784808,4050670⟩,
  ⟨3784755,4050621⟩,
  ⟨3784703,4050572⟩,
  ⟨3784650,4050523⟩,
  ⟨3784598,4050474⟩,
  ⟨3784546,4050425⟩,
  ⟨3784493,4050376⟩,
  ⟨3784441,4050328⟩,
  ⟨3784388,4050279⟩,
  ⟨3784336,4050230⟩,
  ⟨3784283,4050181⟩,
  ⟨3784231,4050132⟩,
  ⟨3784178,4050084⟩,
  ⟨3784126,4050035⟩,
  ⟨3784073,4049986⟩,
  ⟨3784021,4049937⟩,
  ⟨3783969,4049888⟩,
  ⟨3783916,4049840⟩,
  ⟨3783864,4049791⟩,
  ⟨3783811,4049742⟩,
  ⟨3783759,4049693⟩
]

theorem screenB592400Block09568_09600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09568 screenB592400Boundary09600 screenB592400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9568 screenB592400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09600_09632 : List CellEndpoint := [
  ⟨3783707,4049645⟩,
  ⟨3783654,4049596⟩,
  ⟨3783602,4049547⟩,
  ⟨3783549,4049498⟩,
  ⟨3783497,4049450⟩,
  ⟨3783445,4049401⟩,
  ⟨3783392,4049352⟩,
  ⟨3783340,4049303⟩,
  ⟨3783288,4049255⟩,
  ⟨3783235,4049206⟩,
  ⟨3783183,4049157⟩,
  ⟨3783130,4049109⟩,
  ⟨3783078,4049060⟩,
  ⟨3783026,4049011⟩,
  ⟨3782973,4048962⟩,
  ⟨3782921,4048914⟩,
  ⟨3782869,4048865⟩,
  ⟨3782816,4048816⟩,
  ⟨3782764,4048768⟩,
  ⟨3782712,4048719⟩,
  ⟨3782659,4048670⟩,
  ⟨3782607,4048622⟩,
  ⟨3782555,4048573⟩,
  ⟨3782503,4048524⟩,
  ⟨3782450,4048476⟩,
  ⟨3782398,4048427⟩,
  ⟨3782346,4048379⟩,
  ⟨3782293,4048330⟩,
  ⟨3782241,4048281⟩,
  ⟨3782189,4048233⟩,
  ⟨3782137,4048184⟩,
  ⟨3782084,4048135⟩
]

theorem screenB592400Block09600_09632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09600 screenB592400Boundary09632 screenB592400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9600 screenB592400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09632_09664 : List CellEndpoint := [
  ⟨3782032,4048087⟩,
  ⟨3781980,4048038⟩,
  ⟨3781928,4047990⟩,
  ⟨3781875,4047941⟩,
  ⟨3781823,4047892⟩,
  ⟨3781771,4047844⟩,
  ⟨3781719,4047795⟩,
  ⟨3781666,4047747⟩,
  ⟨3781614,4047698⟩,
  ⟨3781562,4047649⟩,
  ⟨3781510,4047601⟩,
  ⟨3781457,4047552⟩,
  ⟨3781405,4047504⟩,
  ⟨3781353,4047455⟩,
  ⟨3781301,4047407⟩,
  ⟨3781249,4047358⟩,
  ⟨3781197,4047310⟩,
  ⟨3781144,4047261⟩,
  ⟨3781092,4047212⟩,
  ⟨3781040,4047164⟩,
  ⟨3780988,4047115⟩,
  ⟨3780936,4047067⟩,
  ⟨3780883,4047018⟩,
  ⟨3780831,4046970⟩,
  ⟨3780779,4046921⟩,
  ⟨3780727,4046873⟩,
  ⟨3780675,4046824⟩,
  ⟨3780623,4046776⟩,
  ⟨3780571,4046727⟩,
  ⟨3780518,4046679⟩,
  ⟨3780466,4046630⟩,
  ⟨3780414,4046582⟩
]

theorem screenB592400Block09632_09664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09632 screenB592400Boundary09664 screenB592400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9632 screenB592400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09664_09696 : List CellEndpoint := [
  ⟨3780362,4046534⟩,
  ⟨3780310,4046485⟩,
  ⟨3780258,4046437⟩,
  ⟨3780206,4046388⟩,
  ⟨3780154,4046340⟩,
  ⟨3780102,4046291⟩,
  ⟨3780049,4046243⟩,
  ⟨3779997,4046194⟩,
  ⟨3779945,4046146⟩,
  ⟨3779893,4046097⟩,
  ⟨3779841,4046049⟩,
  ⟨3779789,4046001⟩,
  ⟨3779737,4045952⟩,
  ⟨3779685,4045904⟩,
  ⟨3779633,4045855⟩,
  ⟨3779581,4045807⟩,
  ⟨3779529,4045759⟩,
  ⟨3779477,4045710⟩,
  ⟨3779425,4045662⟩,
  ⟨3779373,4045613⟩,
  ⟨3779321,4045565⟩,
  ⟨3779269,4045517⟩,
  ⟨3779217,4045468⟩,
  ⟨3779165,4045420⟩,
  ⟨3779113,4045372⟩,
  ⟨3779061,4045323⟩,
  ⟨3779009,4045275⟩,
  ⟨3778957,4045227⟩,
  ⟨3778905,4045178⟩,
  ⟨3778853,4045130⟩,
  ⟨3778801,4045082⟩,
  ⟨3778749,4045033⟩
]

theorem screenB592400Block09664_09696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09664 screenB592400Boundary09696 screenB592400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9664 screenB592400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09696_09728 : List CellEndpoint := [
  ⟨3778697,4044985⟩,
  ⟨3778645,4044937⟩,
  ⟨3778593,4044888⟩,
  ⟨3778541,4044840⟩,
  ⟨3778489,4044792⟩,
  ⟨3778437,4044743⟩,
  ⟨3778385,4044695⟩,
  ⟨3778333,4044647⟩,
  ⟨3778281,4044598⟩,
  ⟨3778229,4044550⟩,
  ⟨3778177,4044502⟩,
  ⟨3778125,4044454⟩,
  ⟨3778073,4044405⟩,
  ⟨3778021,4044357⟩,
  ⟨3777970,4044309⟩,
  ⟨3777918,4044261⟩,
  ⟨3777866,4044212⟩,
  ⟨3777814,4044164⟩,
  ⟨3777762,4044116⟩,
  ⟨3777710,4044068⟩,
  ⟨3777658,4044019⟩,
  ⟨3777606,4043971⟩,
  ⟨3777554,4043923⟩,
  ⟨3777503,4043875⟩,
  ⟨3777451,4043826⟩,
  ⟨3777399,4043778⟩,
  ⟨3777347,4043730⟩,
  ⟨3777295,4043682⟩,
  ⟨3777243,4043634⟩,
  ⟨3777191,4043585⟩,
  ⟨3777140,4043537⟩,
  ⟨3777088,4043489⟩
]

theorem screenB592400Block09696_09728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09696 screenB592400Boundary09728 screenB592400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9696 screenB592400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09728_09760 : List CellEndpoint := [
  ⟨3777036,4043441⟩,
  ⟨3776984,4043393⟩,
  ⟨3776932,4043344⟩,
  ⟨3776880,4043296⟩,
  ⟨3776829,4043248⟩,
  ⟨3776777,4043200⟩,
  ⟨3776725,4043152⟩,
  ⟨3776673,4043104⟩,
  ⟨3776621,4043055⟩,
  ⟨3776570,4043007⟩,
  ⟨3776518,4042959⟩,
  ⟨3776466,4042911⟩,
  ⟨3776414,4042863⟩,
  ⟨3776363,4042815⟩,
  ⟨3776311,4042767⟩,
  ⟨3776259,4042719⟩,
  ⟨3776207,4042670⟩,
  ⟨3776155,4042622⟩,
  ⟨3776104,4042574⟩,
  ⟨3776052,4042526⟩,
  ⟨3776000,4042478⟩,
  ⟨3775949,4042430⟩,
  ⟨3775897,4042382⟩,
  ⟨3775845,4042334⟩,
  ⟨3775793,4042286⟩,
  ⟨3775742,4042238⟩,
  ⟨3775690,4042190⟩,
  ⟨3775638,4042141⟩,
  ⟨3775586,4042093⟩,
  ⟨3775535,4042045⟩,
  ⟨3775483,4041997⟩,
  ⟨3775431,4041949⟩
]

theorem screenB592400Block09728_09760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09728 screenB592400Boundary09760 screenB592400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9728 screenB592400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09760_09792 : List CellEndpoint := [
  ⟨3775380,4041901⟩,
  ⟨3775328,4041853⟩,
  ⟨3775276,4041805⟩,
  ⟨3775225,4041757⟩,
  ⟨3775173,4041709⟩,
  ⟨3775121,4041661⟩,
  ⟨3775070,4041613⟩,
  ⟨3775018,4041565⟩,
  ⟨3774966,4041517⟩,
  ⟨3774915,4041469⟩,
  ⟨3774863,4041421⟩,
  ⟨3774811,4041373⟩,
  ⟨3774760,4041325⟩,
  ⟨3774708,4041277⟩,
  ⟨3774657,4041229⟩,
  ⟨3774605,4041181⟩,
  ⟨3774553,4041133⟩,
  ⟨3774502,4041085⟩,
  ⟨3774450,4041037⟩,
  ⟨3774398,4040989⟩,
  ⟨3774347,4040941⟩,
  ⟨3774295,4040893⟩,
  ⟨3774244,4040845⟩,
  ⟨3774192,4040797⟩,
  ⟨3774140,4040750⟩,
  ⟨3774089,4040702⟩,
  ⟨3774037,4040654⟩,
  ⟨3773986,4040606⟩,
  ⟨3773934,4040558⟩,
  ⟨3773883,4040510⟩,
  ⟨3773831,4040462⟩,
  ⟨3773780,4040414⟩
]

theorem screenB592400Block09760_09792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09760 screenB592400Boundary09792 screenB592400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9760 screenB592400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09792_09824 : List CellEndpoint := [
  ⟨3773728,4040366⟩,
  ⟨3773676,4040318⟩,
  ⟨3773625,4040270⟩,
  ⟨3773573,4040223⟩,
  ⟨3773522,4040175⟩,
  ⟨3773470,4040127⟩,
  ⟨3773419,4040079⟩,
  ⟨3773367,4040031⟩,
  ⟨3773316,4039983⟩,
  ⟨3773264,4039935⟩,
  ⟨3773213,4039887⟩,
  ⟨3773161,4039840⟩,
  ⟨3773110,4039792⟩,
  ⟨3773058,4039744⟩,
  ⟨3773007,4039696⟩,
  ⟨3772955,4039648⟩,
  ⟨3772904,4039600⟩,
  ⟨3772852,4039553⟩,
  ⟨3772801,4039505⟩,
  ⟨3772749,4039457⟩,
  ⟨3772698,4039409⟩,
  ⟨3772646,4039361⟩,
  ⟨3772595,4039313⟩,
  ⟨3772543,4039266⟩,
  ⟨3772492,4039218⟩,
  ⟨3772441,4039170⟩,
  ⟨3772389,4039122⟩,
  ⟨3772338,4039075⟩,
  ⟨3772286,4039027⟩,
  ⟨3772235,4038979⟩,
  ⟨3772183,4038931⟩,
  ⟨3772132,4038883⟩
]

theorem screenB592400Block09792_09824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09792 screenB592400Boundary09824 screenB592400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9792 screenB592400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09824_09856 : List CellEndpoint := [
  ⟨3772081,4038836⟩,
  ⟨3772029,4038788⟩,
  ⟨3771978,4038740⟩,
  ⟨3771926,4038692⟩,
  ⟨3771875,4038645⟩,
  ⟨3771824,4038597⟩,
  ⟨3771772,4038549⟩,
  ⟨3771721,4038501⟩,
  ⟨3771669,4038454⟩,
  ⟨3771618,4038406⟩,
  ⟨3771567,4038358⟩,
  ⟨3771515,4038311⟩,
  ⟨3771464,4038263⟩,
  ⟨3771413,4038215⟩,
  ⟨3771361,4038167⟩,
  ⟨3771310,4038120⟩,
  ⟨3771258,4038072⟩,
  ⟨3771207,4038024⟩,
  ⟨3771156,4037977⟩,
  ⟨3771104,4037929⟩,
  ⟨3771053,4037881⟩,
  ⟨3771002,4037834⟩,
  ⟨3770950,4037786⟩,
  ⟨3770899,4037738⟩,
  ⟨3770848,4037691⟩,
  ⟨3770797,4037643⟩,
  ⟨3770745,4037595⟩,
  ⟨3770694,4037548⟩,
  ⟨3770643,4037500⟩,
  ⟨3770591,4037452⟩,
  ⟨3770540,4037405⟩,
  ⟨3770489,4037357⟩
]

theorem screenB592400Block09824_09856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09824 screenB592400Boundary09856 screenB592400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9824 screenB592400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09856_09888 : List CellEndpoint := [
  ⟨3770438,4037310⟩,
  ⟨3770386,4037262⟩,
  ⟨3770335,4037214⟩,
  ⟨3770284,4037167⟩,
  ⟨3770232,4037119⟩,
  ⟨3770181,4037072⟩,
  ⟨3770130,4037024⟩,
  ⟨3770079,4036976⟩,
  ⟨3770027,4036929⟩,
  ⟨3769976,4036881⟩,
  ⟨3769925,4036834⟩,
  ⟨3769874,4036786⟩,
  ⟨3769823,4036738⟩,
  ⟨3769771,4036691⟩,
  ⟨3769720,4036643⟩,
  ⟨3769669,4036596⟩,
  ⟨3769618,4036548⟩,
  ⟨3769567,4036501⟩,
  ⟨3769515,4036453⟩,
  ⟨3769464,4036406⟩,
  ⟨3769413,4036358⟩,
  ⟨3769362,4036310⟩,
  ⟨3769311,4036263⟩,
  ⟨3769259,4036215⟩,
  ⟨3769208,4036168⟩,
  ⟨3769157,4036120⟩,
  ⟨3769106,4036073⟩,
  ⟨3769055,4036025⟩,
  ⟨3769004,4035978⟩,
  ⟨3768953,4035930⟩,
  ⟨3768901,4035883⟩,
  ⟨3768850,4035835⟩
]

theorem screenB592400Block09856_09888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09856 screenB592400Boundary09888 screenB592400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9856 screenB592400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09888_09920 : List CellEndpoint := [
  ⟨3768799,4035788⟩,
  ⟨3768748,4035740⟩,
  ⟨3768697,4035693⟩,
  ⟨3768646,4035645⟩,
  ⟨3768595,4035598⟩,
  ⟨3768544,4035551⟩,
  ⟨3768492,4035503⟩,
  ⟨3768441,4035456⟩,
  ⟨3768390,4035408⟩,
  ⟨3768339,4035361⟩,
  ⟨3768288,4035313⟩,
  ⟨3768237,4035266⟩,
  ⟨3768186,4035218⟩,
  ⟨3768135,4035171⟩,
  ⟨3768084,4035124⟩,
  ⟨3768033,4035076⟩,
  ⟨3767982,4035029⟩,
  ⟨3767931,4034981⟩,
  ⟨3767880,4034934⟩,
  ⟨3767828,4034887⟩,
  ⟨3767777,4034839⟩,
  ⟨3767726,4034792⟩,
  ⟨3767675,4034744⟩,
  ⟨3767624,4034697⟩,
  ⟨3767573,4034650⟩,
  ⟨3767522,4034602⟩,
  ⟨3767471,4034555⟩,
  ⟨3767420,4034507⟩,
  ⟨3767369,4034460⟩,
  ⟨3767318,4034413⟩,
  ⟨3767267,4034365⟩,
  ⟨3767216,4034318⟩
]

theorem screenB592400Block09888_09920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09888 screenB592400Boundary09920 screenB592400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9888 screenB592400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09920_09952 : List CellEndpoint := [
  ⟨3767165,4034271⟩,
  ⟨3767114,4034223⟩,
  ⟨3767063,4034176⟩,
  ⟨3767012,4034129⟩,
  ⟨3766961,4034081⟩,
  ⟨3766910,4034034⟩,
  ⟨3766859,4033987⟩,
  ⟨3766808,4033939⟩,
  ⟨3766757,4033892⟩,
  ⟨3766706,4033845⟩,
  ⟨3766655,4033797⟩,
  ⟨3766604,4033750⟩,
  ⟨3766553,4033703⟩,
  ⟨3766502,4033656⟩,
  ⟨3766451,4033608⟩,
  ⟨3766401,4033561⟩,
  ⟨3766350,4033514⟩,
  ⟨3766299,4033466⟩,
  ⟨3766248,4033419⟩,
  ⟨3766197,4033372⟩,
  ⟨3766146,4033325⟩,
  ⟨3766095,4033277⟩,
  ⟨3766044,4033230⟩,
  ⟨3765993,4033183⟩,
  ⟨3765942,4033136⟩,
  ⟨3765891,4033088⟩,
  ⟨3765840,4033041⟩,
  ⟨3765790,4032994⟩,
  ⟨3765739,4032947⟩,
  ⟨3765688,4032899⟩,
  ⟨3765637,4032852⟩,
  ⟨3765586,4032805⟩
]

theorem screenB592400Block09920_09952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09920 screenB592400Boundary09952 screenB592400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9920 screenB592400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09952_09984 : List CellEndpoint := [
  ⟨3765535,4032758⟩,
  ⟨3765484,4032711⟩,
  ⟨3765433,4032663⟩,
  ⟨3765383,4032616⟩,
  ⟨3765332,4032569⟩,
  ⟨3765281,4032522⟩,
  ⟨3765230,4032475⟩,
  ⟨3765179,4032427⟩,
  ⟨3765128,4032380⟩,
  ⟨3765078,4032333⟩,
  ⟨3765027,4032286⟩,
  ⟨3764976,4032239⟩,
  ⟨3764925,4032192⟩,
  ⟨3764874,4032144⟩,
  ⟨3764823,4032097⟩,
  ⟨3764773,4032050⟩,
  ⟨3764722,4032003⟩,
  ⟨3764671,4031956⟩,
  ⟨3764620,4031909⟩,
  ⟨3764569,4031862⟩,
  ⟨3764519,4031814⟩,
  ⟨3764468,4031767⟩,
  ⟨3764417,4031720⟩,
  ⟨3764366,4031673⟩,
  ⟨3764316,4031626⟩,
  ⟨3764265,4031579⟩,
  ⟨3764214,4031532⟩,
  ⟨3764163,4031485⟩,
  ⟨3764113,4031438⟩,
  ⟨3764062,4031390⟩,
  ⟨3764011,4031343⟩,
  ⟨3763960,4031296⟩
]

theorem screenB592400Block09952_09984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09952 screenB592400Boundary09984 screenB592400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9952 screenB592400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09984_10016 : List CellEndpoint := [
  ⟨3763910,4031249⟩,
  ⟨3763859,4031202⟩,
  ⟨3763808,4031155⟩,
  ⟨3763757,4031108⟩,
  ⟨3763707,4031061⟩,
  ⟨3763656,4031014⟩,
  ⟨3763605,4030967⟩,
  ⟨3763555,4030920⟩,
  ⟨3763504,4030873⟩,
  ⟨3763453,4030826⟩,
  ⟨3763403,4030779⟩,
  ⟨3763352,4030732⟩,
  ⟨3763301,4030685⟩,
  ⟨3763250,4030638⟩,
  ⟨3763200,4030591⟩,
  ⟨3763149,4030544⟩,
  ⟨3763098,4030497⟩,
  ⟨3763048,4030450⟩,
  ⟨3762997,4030403⟩,
  ⟨3762947,4030356⟩,
  ⟨3762896,4030309⟩,
  ⟨3762845,4030262⟩,
  ⟨3762795,4030215⟩,
  ⟨3762744,4030168⟩,
  ⟨3762693,4030121⟩,
  ⟨3762643,4030074⟩,
  ⟨3762592,4030027⟩,
  ⟨3762542,4029980⟩,
  ⟨3762491,4029933⟩,
  ⟨3762440,4029886⟩,
  ⟨3762390,4029839⟩,
  ⟨3762339,4029792⟩
]

theorem screenB592400Block09984_10016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09984 screenB592400Boundary10016 screenB592400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9984 screenB592400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10016_10048 : List CellEndpoint := [
  ⟨3762289,4029745⟩,
  ⟨3762238,4029698⟩,
  ⟨3762187,4029651⟩,
  ⟨3762137,4029604⟩,
  ⟨3762086,4029557⟩,
  ⟨3762036,4029510⟩,
  ⟨3761985,4029463⟩,
  ⟨3761934,4029417⟩,
  ⟨3761884,4029370⟩,
  ⟨3761833,4029323⟩,
  ⟨3761783,4029276⟩,
  ⟨3761732,4029229⟩,
  ⟨3761682,4029182⟩,
  ⟨3761631,4029135⟩,
  ⟨3761581,4029088⟩,
  ⟨3761530,4029041⟩,
  ⟨3761480,4028994⟩,
  ⟨3761429,4028948⟩,
  ⟨3761379,4028901⟩,
  ⟨3761328,4028854⟩,
  ⟨3761278,4028807⟩,
  ⟨3761227,4028760⟩,
  ⟨3761177,4028713⟩,
  ⟨3761126,4028666⟩,
  ⟨3761076,4028620⟩,
  ⟨3761025,4028573⟩,
  ⟨3760975,4028526⟩,
  ⟨3760924,4028479⟩,
  ⟨3760874,4028432⟩,
  ⟨3760823,4028385⟩,
  ⟨3760773,4028339⟩,
  ⟨3760722,4028292⟩
]

theorem screenB592400Block10016_10048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10016 screenB592400Boundary10048 screenB592400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10016 screenB592400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10048_10080 : List CellEndpoint := [
  ⟨3760672,4028245⟩,
  ⟨3760621,4028198⟩,
  ⟨3760571,4028151⟩,
  ⟨3760520,4028105⟩,
  ⟨3760470,4028058⟩,
  ⟨3760419,4028011⟩,
  ⟨3760369,4027964⟩,
  ⟨3760319,4027918⟩,
  ⟨3760268,4027871⟩,
  ⟨3760218,4027824⟩,
  ⟨3760167,4027777⟩,
  ⟨3760117,4027730⟩,
  ⟨3760066,4027684⟩,
  ⟨3760016,4027637⟩,
  ⟨3759966,4027590⟩,
  ⟨3759915,4027543⟩,
  ⟨3759865,4027497⟩,
  ⟨3759814,4027450⟩,
  ⟨3759764,4027403⟩,
  ⟨3759714,4027356⟩,
  ⟨3759663,4027310⟩,
  ⟨3759613,4027263⟩,
  ⟨3759562,4027216⟩,
  ⟨3759512,4027170⟩,
  ⟨3759462,4027123⟩,
  ⟨3759411,4027076⟩,
  ⟨3759361,4027030⟩,
  ⟨3759311,4026983⟩,
  ⟨3759260,4026936⟩,
  ⟨3759210,4026889⟩,
  ⟨3759159,4026843⟩,
  ⟨3759109,4026796⟩
]

theorem screenB592400Block10048_10080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10048 screenB592400Boundary10080 screenB592400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10048 screenB592400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10080_10112 : List CellEndpoint := [
  ⟨3759059,4026749⟩,
  ⟨3759008,4026703⟩,
  ⟨3758958,4026656⟩,
  ⟨3758908,4026609⟩,
  ⟨3758857,4026563⟩,
  ⟨3758807,4026516⟩,
  ⟨3758757,4026469⟩,
  ⟨3758707,4026423⟩,
  ⟨3758656,4026376⟩,
  ⟨3758606,4026329⟩,
  ⟨3758556,4026283⟩,
  ⟨3758505,4026236⟩,
  ⟨3758455,4026190⟩,
  ⟨3758405,4026143⟩,
  ⟨3758354,4026096⟩,
  ⟨3758304,4026050⟩,
  ⟨3758254,4026003⟩,
  ⟨3758204,4025957⟩,
  ⟨3758153,4025910⟩,
  ⟨3758103,4025863⟩,
  ⟨3758053,4025817⟩,
  ⟨3758003,4025770⟩,
  ⟨3757952,4025724⟩,
  ⟨3757902,4025677⟩,
  ⟨3757852,4025630⟩,
  ⟨3757802,4025584⟩,
  ⟨3757751,4025537⟩,
  ⟨3757701,4025491⟩,
  ⟨3757651,4025444⟩,
  ⟨3757601,4025398⟩,
  ⟨3757551,4025351⟩,
  ⟨3757500,4025305⟩
]

theorem screenB592400Block10080_10112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10080 screenB592400Boundary10112 screenB592400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10080 screenB592400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10112_10144 : List CellEndpoint := [
  ⟨3757450,4025258⟩,
  ⟨3757400,4025211⟩,
  ⟨3757350,4025165⟩,
  ⟨3757300,4025118⟩,
  ⟨3757249,4025072⟩,
  ⟨3757199,4025025⟩,
  ⟨3757149,4024979⟩,
  ⟨3757099,4024932⟩,
  ⟨3757049,4024886⟩,
  ⟨3756999,4024839⟩,
  ⟨3756948,4024793⟩,
  ⟨3756898,4024746⟩,
  ⟨3756848,4024700⟩,
  ⟨3756798,4024653⟩,
  ⟨3756748,4024607⟩,
  ⟨3756698,4024560⟩,
  ⟨3756648,4024514⟩,
  ⟨3756597,4024467⟩,
  ⟨3756547,4024421⟩,
  ⟨3756497,4024374⟩,
  ⟨3756447,4024328⟩,
  ⟨3756397,4024282⟩,
  ⟨3756347,4024235⟩,
  ⟨3756297,4024189⟩,
  ⟨3756247,4024142⟩,
  ⟨3756197,4024096⟩,
  ⟨3756147,4024049⟩,
  ⟨3756096,4024003⟩,
  ⟨3756046,4023956⟩,
  ⟨3755996,4023910⟩,
  ⟨3755946,4023864⟩,
  ⟨3755896,4023817⟩
]

theorem screenB592400Block10112_10144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10112 screenB592400Boundary10144 screenB592400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10112 screenB592400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10144_10176 : List CellEndpoint := [
  ⟨3755846,4023771⟩,
  ⟨3755796,4023724⟩,
  ⟨3755746,4023678⟩,
  ⟨3755696,4023632⟩,
  ⟨3755646,4023585⟩,
  ⟨3755596,4023539⟩,
  ⟨3755546,4023492⟩,
  ⟨3755496,4023446⟩,
  ⟨3755446,4023400⟩,
  ⟨3755396,4023353⟩,
  ⟨3755346,4023307⟩,
  ⟨3755296,4023260⟩,
  ⟨3755246,4023214⟩,
  ⟨3755196,4023168⟩,
  ⟨3755146,4023121⟩,
  ⟨3755096,4023075⟩,
  ⟨3755046,4023029⟩,
  ⟨3754996,4022982⟩,
  ⟨3754946,4022936⟩,
  ⟨3754896,4022890⟩,
  ⟨3754846,4022843⟩,
  ⟨3754796,4022797⟩,
  ⟨3754746,4022751⟩,
  ⟨3754696,4022704⟩,
  ⟨3754646,4022658⟩,
  ⟨3754596,4022612⟩,
  ⟨3754546,4022565⟩,
  ⟨3754496,4022519⟩,
  ⟨3754446,4022473⟩,
  ⟨3754396,4022427⟩,
  ⟨3754346,4022380⟩,
  ⟨3754296,4022334⟩
]

theorem screenB592400Block10144_10176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10144 screenB592400Boundary10176 screenB592400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10144 screenB592400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10176_10208 : List CellEndpoint := [
  ⟨3754246,4022288⟩,
  ⟨3754196,4022241⟩,
  ⟨3754146,4022195⟩,
  ⟨3754096,4022149⟩,
  ⟨3754046,4022103⟩,
  ⟨3753996,4022056⟩,
  ⟨3753946,4022010⟩,
  ⟨3753896,4021964⟩,
  ⟨3753846,4021918⟩,
  ⟨3753797,4021871⟩,
  ⟨3753747,4021825⟩,
  ⟨3753697,4021779⟩,
  ⟨3753647,4021733⟩,
  ⟨3753597,4021686⟩,
  ⟨3753547,4021640⟩,
  ⟨3753497,4021594⟩,
  ⟨3753447,4021548⟩,
  ⟨3753397,4021502⟩,
  ⟨3753348,4021455⟩,
  ⟨3753298,4021409⟩,
  ⟨3753248,4021363⟩,
  ⟨3753198,4021317⟩,
  ⟨3753148,4021271⟩,
  ⟨3753098,4021224⟩,
  ⟨3753048,4021178⟩,
  ⟨3752999,4021132⟩,
  ⟨3752949,4021086⟩,
  ⟨3752899,4021040⟩,
  ⟨3752849,4020994⟩,
  ⟨3752799,4020947⟩,
  ⟨3752749,4020901⟩,
  ⟨3752700,4020855⟩
]

theorem screenB592400Block10176_10208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10176 screenB592400Boundary10208 screenB592400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10176 screenB592400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10208_10240 : List CellEndpoint := [
  ⟨3752650,4020809⟩,
  ⟨3752600,4020763⟩,
  ⟨3752550,4020717⟩,
  ⟨3752500,4020670⟩,
  ⟨3752450,4020624⟩,
  ⟨3752401,4020578⟩,
  ⟨3752351,4020532⟩,
  ⟨3752301,4020486⟩,
  ⟨3752251,4020440⟩,
  ⟨3752202,4020394⟩,
  ⟨3752152,4020348⟩,
  ⟨3752102,4020301⟩,
  ⟨3752052,4020255⟩,
  ⟨3752002,4020209⟩,
  ⟨3751953,4020163⟩,
  ⟨3751903,4020117⟩,
  ⟨3751853,4020071⟩,
  ⟨3751803,4020025⟩,
  ⟨3751754,4019979⟩,
  ⟨3751704,4019933⟩,
  ⟨3751654,4019887⟩,
  ⟨3751604,4019841⟩,
  ⟨3751555,4019795⟩,
  ⟨3751505,4019749⟩,
  ⟨3751455,4019702⟩,
  ⟨3751406,4019656⟩,
  ⟨3751356,4019610⟩,
  ⟨3751306,4019564⟩,
  ⟨3751256,4019518⟩,
  ⟨3751207,4019472⟩,
  ⟨3751157,4019426⟩,
  ⟨3751107,4019380⟩
]

theorem screenB592400Block10208_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10208 screenB592400Boundary10240 screenB592400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10208 screenB592400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09216_09280 : List CellEndpoint := screenB592400Rows09216_09248++screenB592400Rows09248_09280
theorem screenB592400Block09216_09280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary09280 screenB592400Rows09216_09280 :=
  screenB592400Block09216_09248.append screenB592400Block09248_09280

def screenB592400Rows09280_09344 : List CellEndpoint := screenB592400Rows09280_09312++screenB592400Rows09312_09344
theorem screenB592400Block09280_09344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09280 screenB592400Boundary09344 screenB592400Rows09280_09344 :=
  screenB592400Block09280_09312.append screenB592400Block09312_09344

def screenB592400Rows09216_09344 : List CellEndpoint := screenB592400Rows09216_09280++screenB592400Rows09280_09344
theorem screenB592400Block09216_09344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary09344 screenB592400Rows09216_09344 :=
  screenB592400Block09216_09280.append screenB592400Block09280_09344

def screenB592400Rows09344_09408 : List CellEndpoint := screenB592400Rows09344_09376++screenB592400Rows09376_09408
theorem screenB592400Block09344_09408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09344 screenB592400Boundary09408 screenB592400Rows09344_09408 :=
  screenB592400Block09344_09376.append screenB592400Block09376_09408

def screenB592400Rows09408_09472 : List CellEndpoint := screenB592400Rows09408_09440++screenB592400Rows09440_09472
theorem screenB592400Block09408_09472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09408 screenB592400Boundary09472 screenB592400Rows09408_09472 :=
  screenB592400Block09408_09440.append screenB592400Block09440_09472

def screenB592400Rows09344_09472 : List CellEndpoint := screenB592400Rows09344_09408++screenB592400Rows09408_09472
theorem screenB592400Block09344_09472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09344 screenB592400Boundary09472 screenB592400Rows09344_09472 :=
  screenB592400Block09344_09408.append screenB592400Block09408_09472

def screenB592400Rows09216_09472 : List CellEndpoint := screenB592400Rows09216_09344++screenB592400Rows09344_09472
theorem screenB592400Block09216_09472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary09472 screenB592400Rows09216_09472 :=
  screenB592400Block09216_09344.append screenB592400Block09344_09472

def screenB592400Rows09472_09536 : List CellEndpoint := screenB592400Rows09472_09504++screenB592400Rows09504_09536
theorem screenB592400Block09472_09536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09472 screenB592400Boundary09536 screenB592400Rows09472_09536 :=
  screenB592400Block09472_09504.append screenB592400Block09504_09536

def screenB592400Rows09536_09600 : List CellEndpoint := screenB592400Rows09536_09568++screenB592400Rows09568_09600
theorem screenB592400Block09536_09600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09536 screenB592400Boundary09600 screenB592400Rows09536_09600 :=
  screenB592400Block09536_09568.append screenB592400Block09568_09600

def screenB592400Rows09472_09600 : List CellEndpoint := screenB592400Rows09472_09536++screenB592400Rows09536_09600
theorem screenB592400Block09472_09600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09472 screenB592400Boundary09600 screenB592400Rows09472_09600 :=
  screenB592400Block09472_09536.append screenB592400Block09536_09600

def screenB592400Rows09600_09664 : List CellEndpoint := screenB592400Rows09600_09632++screenB592400Rows09632_09664
theorem screenB592400Block09600_09664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09600 screenB592400Boundary09664 screenB592400Rows09600_09664 :=
  screenB592400Block09600_09632.append screenB592400Block09632_09664

def screenB592400Rows09664_09728 : List CellEndpoint := screenB592400Rows09664_09696++screenB592400Rows09696_09728
theorem screenB592400Block09664_09728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09664 screenB592400Boundary09728 screenB592400Rows09664_09728 :=
  screenB592400Block09664_09696.append screenB592400Block09696_09728

def screenB592400Rows09600_09728 : List CellEndpoint := screenB592400Rows09600_09664++screenB592400Rows09664_09728
theorem screenB592400Block09600_09728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09600 screenB592400Boundary09728 screenB592400Rows09600_09728 :=
  screenB592400Block09600_09664.append screenB592400Block09664_09728

def screenB592400Rows09472_09728 : List CellEndpoint := screenB592400Rows09472_09600++screenB592400Rows09600_09728
theorem screenB592400Block09472_09728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09472 screenB592400Boundary09728 screenB592400Rows09472_09728 :=
  screenB592400Block09472_09600.append screenB592400Block09600_09728

def screenB592400Rows09216_09728 : List CellEndpoint := screenB592400Rows09216_09472++screenB592400Rows09472_09728
theorem screenB592400Block09216_09728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary09728 screenB592400Rows09216_09728 :=
  screenB592400Block09216_09472.append screenB592400Block09472_09728

def screenB592400Rows09728_09792 : List CellEndpoint := screenB592400Rows09728_09760++screenB592400Rows09760_09792
theorem screenB592400Block09728_09792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09728 screenB592400Boundary09792 screenB592400Rows09728_09792 :=
  screenB592400Block09728_09760.append screenB592400Block09760_09792

def screenB592400Rows09792_09856 : List CellEndpoint := screenB592400Rows09792_09824++screenB592400Rows09824_09856
theorem screenB592400Block09792_09856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09792 screenB592400Boundary09856 screenB592400Rows09792_09856 :=
  screenB592400Block09792_09824.append screenB592400Block09824_09856

def screenB592400Rows09728_09856 : List CellEndpoint := screenB592400Rows09728_09792++screenB592400Rows09792_09856
theorem screenB592400Block09728_09856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09728 screenB592400Boundary09856 screenB592400Rows09728_09856 :=
  screenB592400Block09728_09792.append screenB592400Block09792_09856

def screenB592400Rows09856_09920 : List CellEndpoint := screenB592400Rows09856_09888++screenB592400Rows09888_09920
theorem screenB592400Block09856_09920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09856 screenB592400Boundary09920 screenB592400Rows09856_09920 :=
  screenB592400Block09856_09888.append screenB592400Block09888_09920

def screenB592400Rows09920_09984 : List CellEndpoint := screenB592400Rows09920_09952++screenB592400Rows09952_09984
theorem screenB592400Block09920_09984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09920 screenB592400Boundary09984 screenB592400Rows09920_09984 :=
  screenB592400Block09920_09952.append screenB592400Block09952_09984

def screenB592400Rows09856_09984 : List CellEndpoint := screenB592400Rows09856_09920++screenB592400Rows09920_09984
theorem screenB592400Block09856_09984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09856 screenB592400Boundary09984 screenB592400Rows09856_09984 :=
  screenB592400Block09856_09920.append screenB592400Block09920_09984

def screenB592400Rows09728_09984 : List CellEndpoint := screenB592400Rows09728_09856++screenB592400Rows09856_09984
theorem screenB592400Block09728_09984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09728 screenB592400Boundary09984 screenB592400Rows09728_09984 :=
  screenB592400Block09728_09856.append screenB592400Block09856_09984

def screenB592400Rows09984_10048 : List CellEndpoint := screenB592400Rows09984_10016++screenB592400Rows10016_10048
theorem screenB592400Block09984_10048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09984 screenB592400Boundary10048 screenB592400Rows09984_10048 :=
  screenB592400Block09984_10016.append screenB592400Block10016_10048

def screenB592400Rows10048_10112 : List CellEndpoint := screenB592400Rows10048_10080++screenB592400Rows10080_10112
theorem screenB592400Block10048_10112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10048 screenB592400Boundary10112 screenB592400Rows10048_10112 :=
  screenB592400Block10048_10080.append screenB592400Block10080_10112

def screenB592400Rows09984_10112 : List CellEndpoint := screenB592400Rows09984_10048++screenB592400Rows10048_10112
theorem screenB592400Block09984_10112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09984 screenB592400Boundary10112 screenB592400Rows09984_10112 :=
  screenB592400Block09984_10048.append screenB592400Block10048_10112

def screenB592400Rows10112_10176 : List CellEndpoint := screenB592400Rows10112_10144++screenB592400Rows10144_10176
theorem screenB592400Block10112_10176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10112 screenB592400Boundary10176 screenB592400Rows10112_10176 :=
  screenB592400Block10112_10144.append screenB592400Block10144_10176

def screenB592400Rows10176_10240 : List CellEndpoint := screenB592400Rows10176_10208++screenB592400Rows10208_10240
theorem screenB592400Block10176_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10176 screenB592400Boundary10240 screenB592400Rows10176_10240 :=
  screenB592400Block10176_10208.append screenB592400Block10208_10240

def screenB592400Rows10112_10240 : List CellEndpoint := screenB592400Rows10112_10176++screenB592400Rows10176_10240
theorem screenB592400Block10112_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10112 screenB592400Boundary10240 screenB592400Rows10112_10240 :=
  screenB592400Block10112_10176.append screenB592400Block10176_10240

def screenB592400Rows09984_10240 : List CellEndpoint := screenB592400Rows09984_10112++screenB592400Rows10112_10240
theorem screenB592400Block09984_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09984 screenB592400Boundary10240 screenB592400Rows09984_10240 :=
  screenB592400Block09984_10112.append screenB592400Block10112_10240

def screenB592400Rows09728_10240 : List CellEndpoint := screenB592400Rows09728_09984++screenB592400Rows09984_10240
theorem screenB592400Block09728_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09728 screenB592400Boundary10240 screenB592400Rows09728_10240 :=
  screenB592400Block09728_09984.append screenB592400Block09984_10240

def screenB592400Rows09216_10240 : List CellEndpoint := screenB592400Rows09216_09728++screenB592400Rows09728_10240
theorem screenB592400Block09216_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09216 screenB592400Boundary10240 screenB592400Rows09216_10240 :=
  screenB592400Block09216_09728.append screenB592400Block09728_10240

end V8.RealModel.ScreenGrid
