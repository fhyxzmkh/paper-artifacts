import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows09216_09248 : List CellEndpoint := [
  ⟨3792009,4057375⟩,
  ⟨3791955,4057324⟩,
  ⟨3791900,4057274⟩,
  ⟨3791846,4057223⟩,
  ⟨3791791,4057172⟩,
  ⟨3791737,4057122⟩,
  ⟨3791683,4057071⟩,
  ⟨3791628,4057020⟩,
  ⟨3791574,4056970⟩,
  ⟨3791519,4056919⟩,
  ⟨3791465,4056868⟩,
  ⟨3791411,4056818⟩,
  ⟨3791356,4056767⟩,
  ⟨3791302,4056716⟩,
  ⟨3791248,4056666⟩,
  ⟨3791193,4056615⟩,
  ⟨3791139,4056564⟩,
  ⟨3791084,4056514⟩,
  ⟨3791030,4056463⟩,
  ⟨3790976,4056413⟩,
  ⟨3790921,4056362⟩,
  ⟨3790867,4056311⟩,
  ⟨3790813,4056261⟩,
  ⟨3790758,4056210⟩,
  ⟨3790704,4056160⟩,
  ⟨3790650,4056109⟩,
  ⟨3790596,4056058⟩,
  ⟨3790541,4056008⟩,
  ⟨3790487,4055957⟩,
  ⟨3790433,4055907⟩,
  ⟨3790378,4055856⟩,
  ⟨3790324,4055806⟩
]

theorem screenB564600Block09216_09248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary09248 screenB564600Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9216 screenB564600Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09248_09280 : List CellEndpoint := [
  ⟨3790270,4055755⟩,
  ⟨3790216,4055705⟩,
  ⟨3790161,4055654⟩,
  ⟨3790107,4055604⟩,
  ⟨3790053,4055553⟩,
  ⟨3789998,4055502⟩,
  ⟨3789944,4055452⟩,
  ⟨3789890,4055401⟩,
  ⟨3789836,4055351⟩,
  ⟨3789782,4055300⟩,
  ⟨3789727,4055250⟩,
  ⟨3789673,4055199⟩,
  ⟨3789619,4055149⟩,
  ⟨3789565,4055098⟩,
  ⟨3789510,4055048⟩,
  ⟨3789456,4054998⟩,
  ⟨3789402,4054947⟩,
  ⟨3789348,4054897⟩,
  ⟨3789294,4054846⟩,
  ⟨3789239,4054796⟩,
  ⟨3789185,4054745⟩,
  ⟨3789131,4054695⟩,
  ⟨3789077,4054644⟩,
  ⟨3789023,4054594⟩,
  ⟨3788969,4054543⟩,
  ⟨3788914,4054493⟩,
  ⟨3788860,4054443⟩,
  ⟨3788806,4054392⟩,
  ⟨3788752,4054342⟩,
  ⟨3788698,4054291⟩,
  ⟨3788644,4054241⟩,
  ⟨3788590,4054191⟩
]

theorem screenB564600Block09248_09280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09248 screenB564600Boundary09280 screenB564600Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9248 screenB564600Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09280_09312 : List CellEndpoint := [
  ⟨3788535,4054140⟩,
  ⟨3788481,4054090⟩,
  ⟨3788427,4054039⟩,
  ⟨3788373,4053989⟩,
  ⟨3788319,4053939⟩,
  ⟨3788265,4053888⟩,
  ⟨3788211,4053838⟩,
  ⟨3788157,4053788⟩,
  ⟨3788103,4053737⟩,
  ⟨3788049,4053687⟩,
  ⟨3787994,4053637⟩,
  ⟨3787940,4053586⟩,
  ⟨3787886,4053536⟩,
  ⟨3787832,4053486⟩,
  ⟨3787778,4053435⟩,
  ⟨3787724,4053385⟩,
  ⟨3787670,4053335⟩,
  ⟨3787616,4053284⟩,
  ⟨3787562,4053234⟩,
  ⟨3787508,4053184⟩,
  ⟨3787454,4053133⟩,
  ⟨3787400,4053083⟩,
  ⟨3787346,4053033⟩,
  ⟨3787292,4052983⟩,
  ⟨3787238,4052932⟩,
  ⟨3787184,4052882⟩,
  ⟨3787130,4052832⟩,
  ⟨3787076,4052782⟩,
  ⟨3787022,4052731⟩,
  ⟨3786968,4052681⟩,
  ⟨3786914,4052631⟩,
  ⟨3786860,4052581⟩
]

theorem screenB564600Block09280_09312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09280 screenB564600Boundary09312 screenB564600Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9280 screenB564600Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09312_09344 : List CellEndpoint := [
  ⟨3786806,4052530⟩,
  ⟨3786752,4052480⟩,
  ⟨3786698,4052430⟩,
  ⟨3786644,4052380⟩,
  ⟨3786590,4052329⟩,
  ⟨3786536,4052279⟩,
  ⟨3786482,4052229⟩,
  ⟨3786428,4052179⟩,
  ⟨3786374,4052129⟩,
  ⟨3786321,4052078⟩,
  ⟨3786267,4052028⟩,
  ⟨3786213,4051978⟩,
  ⟨3786159,4051928⟩,
  ⟨3786105,4051878⟩,
  ⟨3786051,4051828⟩,
  ⟨3785997,4051777⟩,
  ⟨3785943,4051727⟩,
  ⟨3785889,4051677⟩,
  ⟨3785835,4051627⟩,
  ⟨3785782,4051577⟩,
  ⟨3785728,4051527⟩,
  ⟨3785674,4051477⟩,
  ⟨3785620,4051426⟩,
  ⟨3785566,4051376⟩,
  ⟨3785512,4051326⟩,
  ⟨3785458,4051276⟩,
  ⟨3785405,4051226⟩,
  ⟨3785351,4051176⟩,
  ⟨3785297,4051126⟩,
  ⟨3785243,4051076⟩,
  ⟨3785189,4051026⟩,
  ⟨3785135,4050975⟩
]

theorem screenB564600Block09312_09344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09312 screenB564600Boundary09344 screenB564600Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9312 screenB564600Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09344_09376 : List CellEndpoint := [
  ⟨3785082,4050925⟩,
  ⟨3785028,4050875⟩,
  ⟨3784974,4050825⟩,
  ⟨3784920,4050775⟩,
  ⟨3784866,4050725⟩,
  ⟨3784813,4050675⟩,
  ⟨3784759,4050625⟩,
  ⟨3784705,4050575⟩,
  ⟨3784651,4050525⟩,
  ⟨3784597,4050475⟩,
  ⟨3784544,4050425⟩,
  ⟨3784490,4050375⟩,
  ⟨3784436,4050325⟩,
  ⟨3784382,4050275⟩,
  ⟨3784329,4050225⟩,
  ⟨3784275,4050175⟩,
  ⟨3784221,4050125⟩,
  ⟨3784168,4050075⟩,
  ⟨3784114,4050025⟩,
  ⟨3784060,4049975⟩,
  ⟨3784006,4049925⟩,
  ⟨3783953,4049875⟩,
  ⟨3783899,4049825⟩,
  ⟨3783845,4049775⟩,
  ⟨3783792,4049725⟩,
  ⟨3783738,4049675⟩,
  ⟨3783684,4049625⟩,
  ⟨3783630,4049575⟩,
  ⟨3783577,4049525⟩,
  ⟨3783523,4049475⟩,
  ⟨3783469,4049425⟩,
  ⟨3783416,4049375⟩
]

theorem screenB564600Block09344_09376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09344 screenB564600Boundary09376 screenB564600Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9344 screenB564600Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09376_09408 : List CellEndpoint := [
  ⟨3783362,4049325⟩,
  ⟨3783308,4049275⟩,
  ⟨3783255,4049226⟩,
  ⟨3783201,4049176⟩,
  ⟨3783148,4049126⟩,
  ⟨3783094,4049076⟩,
  ⟨3783040,4049026⟩,
  ⟨3782987,4048976⟩,
  ⟨3782933,4048926⟩,
  ⟨3782879,4048876⟩,
  ⟨3782826,4048826⟩,
  ⟨3782772,4048776⟩,
  ⟨3782719,4048727⟩,
  ⟨3782665,4048677⟩,
  ⟨3782611,4048627⟩,
  ⟨3782558,4048577⟩,
  ⟨3782504,4048527⟩,
  ⟨3782451,4048477⟩,
  ⟨3782397,4048427⟩,
  ⟨3782343,4048378⟩,
  ⟨3782290,4048328⟩,
  ⟨3782236,4048278⟩,
  ⟨3782183,4048228⟩,
  ⟨3782129,4048178⟩,
  ⟨3782076,4048129⟩,
  ⟨3782022,4048079⟩,
  ⟨3781969,4048029⟩,
  ⟨3781915,4047979⟩,
  ⟨3781862,4047929⟩,
  ⟨3781808,4047880⟩,
  ⟨3781754,4047830⟩,
  ⟨3781701,4047780⟩
]

theorem screenB564600Block09376_09408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09376 screenB564600Boundary09408 screenB564600Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9376 screenB564600Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09408_09440 : List CellEndpoint := [
  ⟨3781647,4047730⟩,
  ⟨3781594,4047680⟩,
  ⟨3781540,4047631⟩,
  ⟨3781487,4047581⟩,
  ⟨3781433,4047531⟩,
  ⟨3781380,4047481⟩,
  ⟨3781326,4047432⟩,
  ⟨3781273,4047382⟩,
  ⟨3781220,4047332⟩,
  ⟨3781166,4047282⟩,
  ⟨3781113,4047233⟩,
  ⟨3781059,4047183⟩,
  ⟨3781006,4047133⟩,
  ⟨3780952,4047084⟩,
  ⟨3780899,4047034⟩,
  ⟨3780845,4046984⟩,
  ⟨3780792,4046934⟩,
  ⟨3780738,4046885⟩,
  ⟨3780685,4046835⟩,
  ⟨3780632,4046785⟩,
  ⟨3780578,4046736⟩,
  ⟨3780525,4046686⟩,
  ⟨3780471,4046636⟩,
  ⟨3780418,4046587⟩,
  ⟨3780365,4046537⟩,
  ⟨3780311,4046487⟩,
  ⟨3780258,4046438⟩,
  ⟨3780204,4046388⟩,
  ⟨3780151,4046338⟩,
  ⟨3780098,4046289⟩,
  ⟨3780044,4046239⟩,
  ⟨3779991,4046190⟩
]

theorem screenB564600Block09408_09440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09408 screenB564600Boundary09440 screenB564600Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9408 screenB564600Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09440_09472 : List CellEndpoint := [
  ⟨3779938,4046140⟩,
  ⟨3779884,4046090⟩,
  ⟨3779831,4046041⟩,
  ⟨3779778,4045991⟩,
  ⟨3779724,4045941⟩,
  ⟨3779671,4045892⟩,
  ⟨3779618,4045842⟩,
  ⟨3779564,4045793⟩,
  ⟨3779511,4045743⟩,
  ⟨3779458,4045693⟩,
  ⟨3779404,4045644⟩,
  ⟨3779351,4045594⟩,
  ⟨3779298,4045545⟩,
  ⟨3779244,4045495⟩,
  ⟨3779191,4045446⟩,
  ⟨3779138,4045396⟩,
  ⟨3779084,4045347⟩,
  ⟨3779031,4045297⟩,
  ⟨3778978,4045247⟩,
  ⟨3778925,4045198⟩,
  ⟨3778871,4045148⟩,
  ⟨3778818,4045099⟩,
  ⟨3778765,4045049⟩,
  ⟨3778712,4045000⟩,
  ⟨3778658,4044950⟩,
  ⟨3778605,4044901⟩,
  ⟨3778552,4044851⟩,
  ⟨3778499,4044802⟩,
  ⟨3778445,4044752⟩,
  ⟨3778392,4044703⟩,
  ⟨3778339,4044653⟩,
  ⟨3778286,4044604⟩
]

theorem screenB564600Block09440_09472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09440 screenB564600Boundary09472 screenB564600Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9440 screenB564600Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09472_09504 : List CellEndpoint := [
  ⟨3778232,4044554⟩,
  ⟨3778179,4044505⟩,
  ⟨3778126,4044455⟩,
  ⟨3778073,4044406⟩,
  ⟨3778020,4044357⟩,
  ⟨3777966,4044307⟩,
  ⟨3777913,4044258⟩,
  ⟨3777860,4044208⟩,
  ⟨3777807,4044159⟩,
  ⟨3777754,4044109⟩,
  ⟨3777701,4044060⟩,
  ⟨3777647,4044011⟩,
  ⟨3777594,4043961⟩,
  ⟨3777541,4043912⟩,
  ⟨3777488,4043862⟩,
  ⟨3777435,4043813⟩,
  ⟨3777382,4043763⟩,
  ⟨3777329,4043714⟩,
  ⟨3777275,4043665⟩,
  ⟨3777222,4043615⟩,
  ⟨3777169,4043566⟩,
  ⟨3777116,4043517⟩,
  ⟨3777063,4043467⟩,
  ⟨3777010,4043418⟩,
  ⟨3776957,4043368⟩,
  ⟨3776904,4043319⟩,
  ⟨3776851,4043270⟩,
  ⟨3776798,4043220⟩,
  ⟨3776744,4043171⟩,
  ⟨3776691,4043122⟩,
  ⟨3776638,4043072⟩,
  ⟨3776585,4043023⟩
]

theorem screenB564600Block09472_09504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09472 screenB564600Boundary09504 screenB564600Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9472 screenB564600Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09504_09536 : List CellEndpoint := [
  ⟨3776532,4042974⟩,
  ⟨3776479,4042924⟩,
  ⟨3776426,4042875⟩,
  ⟨3776373,4042826⟩,
  ⟨3776320,4042776⟩,
  ⟨3776267,4042727⟩,
  ⟨3776214,4042678⟩,
  ⟨3776161,4042629⟩,
  ⟨3776108,4042579⟩,
  ⟨3776055,4042530⟩,
  ⟨3776002,4042481⟩,
  ⟨3775949,4042431⟩,
  ⟨3775896,4042382⟩,
  ⟨3775843,4042333⟩,
  ⟨3775790,4042284⟩,
  ⟨3775737,4042234⟩,
  ⟨3775684,4042185⟩,
  ⟨3775631,4042136⟩,
  ⟨3775578,4042087⟩,
  ⟨3775525,4042037⟩,
  ⟨3775472,4041988⟩,
  ⟨3775419,4041939⟩,
  ⟨3775366,4041890⟩,
  ⟨3775313,4041841⟩,
  ⟨3775260,4041791⟩,
  ⟨3775207,4041742⟩,
  ⟨3775154,4041693⟩,
  ⟨3775101,4041644⟩,
  ⟨3775048,4041595⟩,
  ⟨3774996,4041545⟩,
  ⟨3774943,4041496⟩,
  ⟨3774890,4041447⟩
]

theorem screenB564600Block09504_09536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09504 screenB564600Boundary09536 screenB564600Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9504 screenB564600Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09536_09568 : List CellEndpoint := [
  ⟨3774837,4041398⟩,
  ⟨3774784,4041349⟩,
  ⟨3774731,4041299⟩,
  ⟨3774678,4041250⟩,
  ⟨3774625,4041201⟩,
  ⟨3774572,4041152⟩,
  ⟨3774519,4041103⟩,
  ⟨3774467,4041054⟩,
  ⟨3774414,4041005⟩,
  ⟨3774361,4040955⟩,
  ⟨3774308,4040906⟩,
  ⟨3774255,4040857⟩,
  ⟨3774202,4040808⟩,
  ⟨3774149,4040759⟩,
  ⟨3774096,4040710⟩,
  ⟨3774044,4040661⟩,
  ⟨3773991,4040612⟩,
  ⟨3773938,4040562⟩,
  ⟨3773885,4040513⟩,
  ⟨3773832,4040464⟩,
  ⟨3773779,4040415⟩,
  ⟨3773727,4040366⟩,
  ⟨3773674,4040317⟩,
  ⟨3773621,4040268⟩,
  ⟨3773568,4040219⟩,
  ⟨3773515,4040170⟩,
  ⟨3773463,4040121⟩,
  ⟨3773410,4040072⟩,
  ⟨3773357,4040023⟩,
  ⟨3773304,4039974⟩,
  ⟨3773251,4039925⟩,
  ⟨3773199,4039876⟩
]

theorem screenB564600Block09536_09568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09536 screenB564600Boundary09568 screenB564600Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9536 screenB564600Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09568_09600 : List CellEndpoint := [
  ⟨3773146,4039827⟩,
  ⟨3773093,4039778⟩,
  ⟨3773040,4039729⟩,
  ⟨3772988,4039680⟩,
  ⟨3772935,4039630⟩,
  ⟨3772882,4039581⟩,
  ⟨3772829,4039532⟩,
  ⟨3772777,4039483⟩,
  ⟨3772724,4039434⟩,
  ⟨3772671,4039386⟩,
  ⟨3772618,4039337⟩,
  ⟨3772566,4039288⟩,
  ⟨3772513,4039239⟩,
  ⟨3772460,4039190⟩,
  ⟨3772408,4039141⟩,
  ⟨3772355,4039092⟩,
  ⟨3772302,4039043⟩,
  ⟨3772249,4038994⟩,
  ⟨3772197,4038945⟩,
  ⟨3772144,4038896⟩,
  ⟨3772091,4038847⟩,
  ⟨3772039,4038798⟩,
  ⟨3771986,4038749⟩,
  ⟨3771933,4038700⟩,
  ⟨3771881,4038651⟩,
  ⟨3771828,4038602⟩,
  ⟨3771775,4038553⟩,
  ⟨3771723,4038505⟩,
  ⟨3771670,4038456⟩,
  ⟨3771618,4038407⟩,
  ⟨3771565,4038358⟩,
  ⟨3771512,4038309⟩
]

theorem screenB564600Block09568_09600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09568 screenB564600Boundary09600 screenB564600Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9568 screenB564600Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09600_09632 : List CellEndpoint := [
  ⟨3771460,4038260⟩,
  ⟨3771407,4038211⟩,
  ⟨3771354,4038162⟩,
  ⟨3771302,4038113⟩,
  ⟨3771249,4038065⟩,
  ⟨3771197,4038016⟩,
  ⟨3771144,4037967⟩,
  ⟨3771091,4037918⟩,
  ⟨3771039,4037869⟩,
  ⟨3770986,4037820⟩,
  ⟨3770934,4037771⟩,
  ⟨3770881,4037723⟩,
  ⟨3770828,4037674⟩,
  ⟨3770776,4037625⟩,
  ⟨3770723,4037576⟩,
  ⟨3770671,4037527⟩,
  ⟨3770618,4037479⟩,
  ⟨3770566,4037430⟩,
  ⟨3770513,4037381⟩,
  ⟨3770461,4037332⟩,
  ⟨3770408,4037283⟩,
  ⟨3770356,4037235⟩,
  ⟨3770303,4037186⟩,
  ⟨3770250,4037137⟩,
  ⟨3770198,4037088⟩,
  ⟨3770145,4037039⟩,
  ⟨3770093,4036991⟩,
  ⟨3770040,4036942⟩,
  ⟨3769988,4036893⟩,
  ⟨3769935,4036844⟩,
  ⟨3769883,4036796⟩,
  ⟨3769830,4036747⟩
]

theorem screenB564600Block09600_09632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09600 screenB564600Boundary09632 screenB564600Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9600 screenB564600Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09632_09664 : List CellEndpoint := [
  ⟨3769778,4036698⟩,
  ⟨3769726,4036649⟩,
  ⟨3769673,4036601⟩,
  ⟨3769621,4036552⟩,
  ⟨3769568,4036503⟩,
  ⟨3769516,4036455⟩,
  ⟨3769463,4036406⟩,
  ⟨3769411,4036357⟩,
  ⟨3769358,4036308⟩,
  ⟨3769306,4036260⟩,
  ⟨3769254,4036211⟩,
  ⟨3769201,4036162⟩,
  ⟨3769149,4036114⟩,
  ⟨3769096,4036065⟩,
  ⟨3769044,4036016⟩,
  ⟨3768991,4035968⟩,
  ⟨3768939,4035919⟩,
  ⟨3768887,4035870⟩,
  ⟨3768834,4035822⟩,
  ⟨3768782,4035773⟩,
  ⟨3768729,4035724⟩,
  ⟨3768677,4035676⟩,
  ⟨3768625,4035627⟩,
  ⟨3768572,4035578⟩,
  ⟨3768520,4035530⟩,
  ⟨3768468,4035481⟩,
  ⟨3768415,4035433⟩,
  ⟨3768363,4035384⟩,
  ⟨3768311,4035335⟩,
  ⟨3768258,4035287⟩,
  ⟨3768206,4035238⟩,
  ⟨3768154,4035190⟩
]

theorem screenB564600Block09632_09664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09632 screenB564600Boundary09664 screenB564600Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9632 screenB564600Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09664_09696 : List CellEndpoint := [
  ⟨3768101,4035141⟩,
  ⟨3768049,4035092⟩,
  ⟨3767997,4035044⟩,
  ⟨3767944,4034995⟩,
  ⟨3767892,4034947⟩,
  ⟨3767840,4034898⟩,
  ⟨3767787,4034850⟩,
  ⟨3767735,4034801⟩,
  ⟨3767683,4034752⟩,
  ⟨3767631,4034704⟩,
  ⟨3767578,4034655⟩,
  ⟨3767526,4034607⟩,
  ⟨3767474,4034558⟩,
  ⟨3767421,4034510⟩,
  ⟨3767369,4034461⟩,
  ⟨3767317,4034413⟩,
  ⟨3767265,4034364⟩,
  ⟨3767212,4034316⟩,
  ⟨3767160,4034267⟩,
  ⟨3767108,4034219⟩,
  ⟨3767056,4034170⟩,
  ⟨3767003,4034122⟩,
  ⟨3766951,4034073⟩,
  ⟨3766899,4034025⟩,
  ⟨3766847,4033976⟩,
  ⟨3766794,4033928⟩,
  ⟨3766742,4033879⟩,
  ⟨3766690,4033831⟩,
  ⟨3766638,4033782⟩,
  ⟨3766585,4033734⟩,
  ⟨3766533,4033685⟩,
  ⟨3766481,4033637⟩
]

theorem screenB564600Block09664_09696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09664 screenB564600Boundary09696 screenB564600Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9664 screenB564600Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09696_09728 : List CellEndpoint := [
  ⟨3766429,4033588⟩,
  ⟨3766377,4033540⟩,
  ⟨3766324,4033492⟩,
  ⟨3766272,4033443⟩,
  ⟨3766220,4033395⟩,
  ⟨3766168,4033346⟩,
  ⟨3766116,4033298⟩,
  ⟨3766064,4033249⟩,
  ⟨3766011,4033201⟩,
  ⟨3765959,4033153⟩,
  ⟨3765907,4033104⟩,
  ⟨3765855,4033056⟩,
  ⟨3765803,4033007⟩,
  ⟨3765751,4032959⟩,
  ⟨3765699,4032911⟩,
  ⟨3765646,4032862⟩,
  ⟨3765594,4032814⟩,
  ⟨3765542,4032765⟩,
  ⟨3765490,4032717⟩,
  ⟨3765438,4032669⟩,
  ⟨3765386,4032620⟩,
  ⟨3765334,4032572⟩,
  ⟨3765282,4032524⟩,
  ⟨3765230,4032475⟩,
  ⟨3765177,4032427⟩,
  ⟨3765125,4032379⟩,
  ⟨3765073,4032330⟩,
  ⟨3765021,4032282⟩,
  ⟨3764969,4032234⟩,
  ⟨3764917,4032185⟩,
  ⟨3764865,4032137⟩,
  ⟨3764813,4032089⟩
]

theorem screenB564600Block09696_09728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09696 screenB564600Boundary09728 screenB564600Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9696 screenB564600Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09728_09760 : List CellEndpoint := [
  ⟨3764761,4032040⟩,
  ⟨3764709,4031992⟩,
  ⟨3764657,4031944⟩,
  ⟨3764605,4031895⟩,
  ⟨3764553,4031847⟩,
  ⟨3764501,4031799⟩,
  ⟨3764449,4031751⟩,
  ⟨3764397,4031702⟩,
  ⟨3764345,4031654⟩,
  ⟨3764293,4031606⟩,
  ⟨3764241,4031558⟩,
  ⟨3764189,4031509⟩,
  ⟨3764137,4031461⟩,
  ⟨3764085,4031413⟩,
  ⟨3764033,4031365⟩,
  ⟨3763981,4031316⟩,
  ⟨3763929,4031268⟩,
  ⟨3763877,4031220⟩,
  ⟨3763825,4031172⟩,
  ⟨3763773,4031123⟩,
  ⟨3763721,4031075⟩,
  ⟨3763669,4031027⟩,
  ⟨3763617,4030979⟩,
  ⟨3763565,4030931⟩,
  ⟨3763513,4030882⟩,
  ⟨3763461,4030834⟩,
  ⟨3763409,4030786⟩,
  ⟨3763357,4030738⟩,
  ⟨3763305,4030690⟩,
  ⟨3763253,4030641⟩,
  ⟨3763201,4030593⟩,
  ⟨3763150,4030545⟩
]

theorem screenB564600Block09728_09760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09728 screenB564600Boundary09760 screenB564600Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9728 screenB564600Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09760_09792 : List CellEndpoint := [
  ⟨3763098,4030497⟩,
  ⟨3763046,4030449⟩,
  ⟨3762994,4030401⟩,
  ⟨3762942,4030352⟩,
  ⟨3762890,4030304⟩,
  ⟨3762838,4030256⟩,
  ⟨3762786,4030208⟩,
  ⟨3762734,4030160⟩,
  ⟨3762683,4030112⟩,
  ⟨3762631,4030064⟩,
  ⟨3762579,4030015⟩,
  ⟨3762527,4029967⟩,
  ⟨3762475,4029919⟩,
  ⟨3762423,4029871⟩,
  ⟨3762371,4029823⟩,
  ⟨3762320,4029775⟩,
  ⟨3762268,4029727⟩,
  ⟨3762216,4029679⟩,
  ⟨3762164,4029631⟩,
  ⟨3762112,4029583⟩,
  ⟨3762060,4029535⟩,
  ⟨3762009,4029486⟩,
  ⟨3761957,4029438⟩,
  ⟨3761905,4029390⟩,
  ⟨3761853,4029342⟩,
  ⟨3761801,4029294⟩,
  ⟨3761750,4029246⟩,
  ⟨3761698,4029198⟩,
  ⟨3761646,4029150⟩,
  ⟨3761594,4029102⟩,
  ⟨3761543,4029054⟩,
  ⟨3761491,4029006⟩
]

theorem screenB564600Block09760_09792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09760 screenB564600Boundary09792 screenB564600Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9760 screenB564600Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09792_09824 : List CellEndpoint := [
  ⟨3761439,4028958⟩,
  ⟨3761387,4028910⟩,
  ⟨3761336,4028862⟩,
  ⟨3761284,4028814⟩,
  ⟨3761232,4028766⟩,
  ⟨3761180,4028718⟩,
  ⟨3761129,4028670⟩,
  ⟨3761077,4028622⟩,
  ⟨3761025,4028574⟩,
  ⟨3760973,4028526⟩,
  ⟨3760922,4028478⟩,
  ⟨3760870,4028430⟩,
  ⟨3760818,4028382⟩,
  ⟨3760766,4028334⟩,
  ⟨3760715,4028286⟩,
  ⟨3760663,4028238⟩,
  ⟨3760611,4028190⟩,
  ⟨3760560,4028142⟩,
  ⟨3760508,4028094⟩,
  ⟨3760456,4028046⟩,
  ⟨3760405,4027998⟩,
  ⟨3760353,4027950⟩,
  ⟨3760301,4027903⟩,
  ⟨3760249,4027855⟩,
  ⟨3760198,4027807⟩,
  ⟨3760146,4027759⟩,
  ⟨3760094,4027711⟩,
  ⟨3760043,4027663⟩,
  ⟨3759991,4027615⟩,
  ⟨3759939,4027567⟩,
  ⟨3759888,4027519⟩,
  ⟨3759836,4027471⟩
]

theorem screenB564600Block09792_09824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09792 screenB564600Boundary09824 screenB564600Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9792 screenB564600Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09824_09856 : List CellEndpoint := [
  ⟨3759785,4027423⟩,
  ⟨3759733,4027376⟩,
  ⟨3759681,4027328⟩,
  ⟨3759630,4027280⟩,
  ⟨3759578,4027232⟩,
  ⟨3759526,4027184⟩,
  ⟨3759475,4027136⟩,
  ⟨3759423,4027088⟩,
  ⟨3759372,4027041⟩,
  ⟨3759320,4026993⟩,
  ⟨3759268,4026945⟩,
  ⟨3759217,4026897⟩,
  ⟨3759165,4026849⟩,
  ⟨3759114,4026801⟩,
  ⟨3759062,4026754⟩,
  ⟨3759010,4026706⟩,
  ⟨3758959,4026658⟩,
  ⟨3758907,4026610⟩,
  ⟨3758856,4026562⟩,
  ⟨3758804,4026514⟩,
  ⟨3758753,4026467⟩,
  ⟨3758701,4026419⟩,
  ⟨3758650,4026371⟩,
  ⟨3758598,4026323⟩,
  ⟨3758547,4026276⟩,
  ⟨3758495,4026228⟩,
  ⟨3758443,4026180⟩,
  ⟨3758392,4026132⟩,
  ⟨3758340,4026084⟩,
  ⟨3758289,4026037⟩,
  ⟨3758237,4025989⟩,
  ⟨3758186,4025941⟩
]

theorem screenB564600Block09824_09856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09824 screenB564600Boundary09856 screenB564600Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9824 screenB564600Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09856_09888 : List CellEndpoint := [
  ⟨3758134,4025893⟩,
  ⟨3758083,4025846⟩,
  ⟨3758031,4025798⟩,
  ⟨3757980,4025750⟩,
  ⟨3757928,4025703⟩,
  ⟨3757877,4025655⟩,
  ⟨3757826,4025607⟩,
  ⟨3757774,4025559⟩,
  ⟨3757723,4025512⟩,
  ⟨3757671,4025464⟩,
  ⟨3757620,4025416⟩,
  ⟨3757568,4025369⟩,
  ⟨3757517,4025321⟩,
  ⟨3757465,4025273⟩,
  ⟨3757414,4025225⟩,
  ⟨3757363,4025178⟩,
  ⟨3757311,4025130⟩,
  ⟨3757260,4025082⟩,
  ⟨3757208,4025035⟩,
  ⟨3757157,4024987⟩,
  ⟨3757105,4024939⟩,
  ⟨3757054,4024892⟩,
  ⟨3757003,4024844⟩,
  ⟨3756951,4024797⟩,
  ⟨3756900,4024749⟩,
  ⟨3756849,4024701⟩,
  ⟨3756797,4024654⟩,
  ⟨3756746,4024606⟩,
  ⟨3756694,4024558⟩,
  ⟨3756643,4024511⟩,
  ⟨3756592,4024463⟩,
  ⟨3756540,4024416⟩
]

theorem screenB564600Block09856_09888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09856 screenB564600Boundary09888 screenB564600Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9856 screenB564600Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09888_09920 : List CellEndpoint := [
  ⟨3756489,4024368⟩,
  ⟨3756438,4024320⟩,
  ⟨3756386,4024273⟩,
  ⟨3756335,4024225⟩,
  ⟨3756284,4024178⟩,
  ⟨3756232,4024130⟩,
  ⟨3756181,4024082⟩,
  ⟨3756130,4024035⟩,
  ⟨3756078,4023987⟩,
  ⟨3756027,4023940⟩,
  ⟨3755976,4023892⟩,
  ⟨3755924,4023845⟩,
  ⟨3755873,4023797⟩,
  ⟨3755822,4023749⟩,
  ⟨3755771,4023702⟩,
  ⟨3755719,4023654⟩,
  ⟨3755668,4023607⟩,
  ⟨3755617,4023559⟩,
  ⟨3755565,4023512⟩,
  ⟨3755514,4023464⟩,
  ⟨3755463,4023417⟩,
  ⟨3755412,4023369⟩,
  ⟨3755360,4023322⟩,
  ⟨3755309,4023274⟩,
  ⟨3755258,4023227⟩,
  ⟨3755207,4023179⟩,
  ⟨3755155,4023132⟩,
  ⟨3755104,4023084⟩,
  ⟨3755053,4023037⟩,
  ⟨3755002,4022989⟩,
  ⟨3754950,4022942⟩,
  ⟨3754899,4022894⟩
]

theorem screenB564600Block09888_09920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09888 screenB564600Boundary09920 screenB564600Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9888 screenB564600Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09920_09952 : List CellEndpoint := [
  ⟨3754848,4022847⟩,
  ⟨3754797,4022799⟩,
  ⟨3754746,4022752⟩,
  ⟨3754694,4022704⟩,
  ⟨3754643,4022657⟩,
  ⟨3754592,4022609⟩,
  ⟨3754541,4022562⟩,
  ⟨3754490,4022515⟩,
  ⟨3754438,4022467⟩,
  ⟨3754387,4022420⟩,
  ⟨3754336,4022372⟩,
  ⟨3754285,4022325⟩,
  ⟨3754234,4022277⟩,
  ⟨3754182,4022230⟩,
  ⟨3754131,4022183⟩,
  ⟨3754080,4022135⟩,
  ⟨3754029,4022088⟩,
  ⟨3753978,4022040⟩,
  ⟨3753927,4021993⟩,
  ⟨3753875,4021946⟩,
  ⟨3753824,4021898⟩,
  ⟨3753773,4021851⟩,
  ⟨3753722,4021803⟩,
  ⟨3753671,4021756⟩,
  ⟨3753620,4021709⟩,
  ⟨3753569,4021661⟩,
  ⟨3753518,4021614⟩,
  ⟨3753466,4021567⟩,
  ⟨3753415,4021519⟩,
  ⟨3753364,4021472⟩,
  ⟨3753313,4021425⟩,
  ⟨3753262,4021377⟩
]

theorem screenB564600Block09920_09952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09920 screenB564600Boundary09952 screenB564600Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9920 screenB564600Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09952_09984 : List CellEndpoint := [
  ⟨3753211,4021330⟩,
  ⟨3753160,4021283⟩,
  ⟨3753109,4021235⟩,
  ⟨3753058,4021188⟩,
  ⟨3753007,4021141⟩,
  ⟨3752956,4021093⟩,
  ⟨3752905,4021046⟩,
  ⟨3752853,4020999⟩,
  ⟨3752802,4020951⟩,
  ⟨3752751,4020904⟩,
  ⟨3752700,4020857⟩,
  ⟨3752649,4020810⟩,
  ⟨3752598,4020762⟩,
  ⟨3752547,4020715⟩,
  ⟨3752496,4020668⟩,
  ⟨3752445,4020620⟩,
  ⟨3752394,4020573⟩,
  ⟨3752343,4020526⟩,
  ⟨3752292,4020479⟩,
  ⟨3752241,4020431⟩,
  ⟨3752190,4020384⟩,
  ⟨3752139,4020337⟩,
  ⟨3752088,4020290⟩,
  ⟨3752037,4020242⟩,
  ⟨3751986,4020195⟩,
  ⟨3751935,4020148⟩,
  ⟨3751884,4020101⟩,
  ⟨3751833,4020054⟩,
  ⟨3751782,4020006⟩,
  ⟨3751731,4019959⟩,
  ⟨3751680,4019912⟩,
  ⟨3751629,4019865⟩
]

theorem screenB564600Block09952_09984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09952 screenB564600Boundary09984 screenB564600Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9952 screenB564600Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09984_10016 : List CellEndpoint := [
  ⟨3751578,4019818⟩,
  ⟨3751527,4019770⟩,
  ⟨3751476,4019723⟩,
  ⟨3751425,4019676⟩,
  ⟨3751375,4019629⟩,
  ⟨3751324,4019582⟩,
  ⟨3751273,4019534⟩,
  ⟨3751222,4019487⟩,
  ⟨3751171,4019440⟩,
  ⟨3751120,4019393⟩,
  ⟨3751069,4019346⟩,
  ⟨3751018,4019299⟩,
  ⟨3750967,4019252⟩,
  ⟨3750916,4019204⟩,
  ⟨3750865,4019157⟩,
  ⟨3750815,4019110⟩,
  ⟨3750764,4019063⟩,
  ⟨3750713,4019016⟩,
  ⟨3750662,4018969⟩,
  ⟨3750611,4018922⟩,
  ⟨3750560,4018874⟩,
  ⟨3750509,4018827⟩,
  ⟨3750458,4018780⟩,
  ⟨3750408,4018733⟩,
  ⟨3750357,4018686⟩,
  ⟨3750306,4018639⟩,
  ⟨3750255,4018592⟩,
  ⟨3750204,4018545⟩,
  ⟨3750153,4018498⟩,
  ⟨3750103,4018451⟩,
  ⟨3750052,4018404⟩,
  ⟨3750001,4018357⟩
]

theorem screenB564600Block09984_10016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09984 screenB564600Boundary10016 screenB564600Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9984 screenB564600Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10016_10048 : List CellEndpoint := [
  ⟨3749950,4018309⟩,
  ⟨3749899,4018262⟩,
  ⟨3749849,4018215⟩,
  ⟨3749798,4018168⟩,
  ⟨3749747,4018121⟩,
  ⟨3749696,4018074⟩,
  ⟨3749645,4018027⟩,
  ⟨3749595,4017980⟩,
  ⟨3749544,4017933⟩,
  ⟨3749493,4017886⟩,
  ⟨3749442,4017839⟩,
  ⟨3749392,4017792⟩,
  ⟨3749341,4017745⟩,
  ⟨3749290,4017698⟩,
  ⟨3749239,4017651⟩,
  ⟨3749189,4017604⟩,
  ⟨3749138,4017557⟩,
  ⟨3749087,4017510⟩,
  ⟨3749036,4017463⟩,
  ⟨3748986,4017416⟩,
  ⟨3748935,4017369⟩,
  ⟨3748884,4017322⟩,
  ⟨3748833,4017275⟩,
  ⟨3748783,4017228⟩,
  ⟨3748732,4017181⟩,
  ⟨3748681,4017134⟩,
  ⟨3748630,4017087⟩,
  ⟨3748580,4017040⟩,
  ⟨3748529,4016993⟩,
  ⟨3748478,4016946⟩,
  ⟨3748428,4016900⟩,
  ⟨3748377,4016853⟩
]

theorem screenB564600Block10016_10048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10016 screenB564600Boundary10048 screenB564600Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10016 screenB564600Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10048_10080 : List CellEndpoint := [
  ⟨3748326,4016806⟩,
  ⟨3748276,4016759⟩,
  ⟨3748225,4016712⟩,
  ⟨3748174,4016665⟩,
  ⟨3748124,4016618⟩,
  ⟨3748073,4016571⟩,
  ⟨3748022,4016524⟩,
  ⟨3747972,4016477⟩,
  ⟨3747921,4016430⟩,
  ⟨3747870,4016384⟩,
  ⟨3747820,4016337⟩,
  ⟨3747769,4016290⟩,
  ⟨3747718,4016243⟩,
  ⟨3747668,4016196⟩,
  ⟨3747617,4016149⟩,
  ⟨3747566,4016102⟩,
  ⟨3747516,4016055⟩,
  ⟨3747465,4016009⟩,
  ⟨3747415,4015962⟩,
  ⟨3747364,4015915⟩,
  ⟨3747313,4015868⟩,
  ⟨3747263,4015821⟩,
  ⟨3747212,4015774⟩,
  ⟨3747162,4015727⟩,
  ⟨3747111,4015681⟩,
  ⟨3747060,4015634⟩,
  ⟨3747010,4015587⟩,
  ⟨3746959,4015540⟩,
  ⟨3746909,4015493⟩,
  ⟨3746858,4015447⟩,
  ⟨3746808,4015400⟩,
  ⟨3746757,4015353⟩
]

theorem screenB564600Block10048_10080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10048 screenB564600Boundary10080 screenB564600Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10048 screenB564600Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10080_10112 : List CellEndpoint := [
  ⟨3746706,4015306⟩,
  ⟨3746656,4015259⟩,
  ⟨3746605,4015213⟩,
  ⟨3746555,4015166⟩,
  ⟨3746504,4015119⟩,
  ⟨3746454,4015072⟩,
  ⟨3746403,4015025⟩,
  ⟨3746353,4014979⟩,
  ⟨3746302,4014932⟩,
  ⟨3746252,4014885⟩,
  ⟨3746201,4014838⟩,
  ⟨3746151,4014792⟩,
  ⟨3746100,4014745⟩,
  ⟨3746050,4014698⟩,
  ⟨3745999,4014651⟩,
  ⟨3745949,4014605⟩,
  ⟨3745898,4014558⟩,
  ⟨3745848,4014511⟩,
  ⟨3745797,4014465⟩,
  ⟨3745747,4014418⟩,
  ⟨3745696,4014371⟩,
  ⟨3745646,4014324⟩,
  ⟨3745595,4014278⟩,
  ⟨3745545,4014231⟩,
  ⟨3745494,4014184⟩,
  ⟨3745444,4014138⟩,
  ⟨3745393,4014091⟩,
  ⟨3745343,4014044⟩,
  ⟨3745293,4013998⟩,
  ⟨3745242,4013951⟩,
  ⟨3745192,4013904⟩,
  ⟨3745141,4013858⟩
]

theorem screenB564600Block10080_10112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10080 screenB564600Boundary10112 screenB564600Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10080 screenB564600Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10112_10144 : List CellEndpoint := [
  ⟨3745091,4013811⟩,
  ⟨3745040,4013764⟩,
  ⟨3744990,4013718⟩,
  ⟨3744940,4013671⟩,
  ⟨3744889,4013624⟩,
  ⟨3744839,4013578⟩,
  ⟨3744788,4013531⟩,
  ⟨3744738,4013484⟩,
  ⟨3744688,4013438⟩,
  ⟨3744637,4013391⟩,
  ⟨3744587,4013344⟩,
  ⟨3744536,4013298⟩,
  ⟨3744486,4013251⟩,
  ⟨3744436,4013205⟩,
  ⟨3744385,4013158⟩,
  ⟨3744335,4013111⟩,
  ⟨3744285,4013065⟩,
  ⟨3744234,4013018⟩,
  ⟨3744184,4012972⟩,
  ⟨3744134,4012925⟩,
  ⟨3744083,4012879⟩,
  ⟨3744033,4012832⟩,
  ⟨3743983,4012785⟩,
  ⟨3743932,4012739⟩,
  ⟨3743882,4012692⟩,
  ⟨3743832,4012646⟩,
  ⟨3743781,4012599⟩,
  ⟨3743731,4012553⟩,
  ⟨3743681,4012506⟩,
  ⟨3743630,4012459⟩,
  ⟨3743580,4012413⟩,
  ⟨3743530,4012366⟩
]

theorem screenB564600Block10112_10144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10112 screenB564600Boundary10144 screenB564600Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10112 screenB564600Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10144_10176 : List CellEndpoint := [
  ⟨3743480,4012320⟩,
  ⟨3743429,4012273⟩,
  ⟨3743379,4012227⟩,
  ⟨3743329,4012180⟩,
  ⟨3743278,4012134⟩,
  ⟨3743228,4012087⟩,
  ⟨3743178,4012041⟩,
  ⟨3743128,4011994⟩,
  ⟨3743077,4011948⟩,
  ⟨3743027,4011901⟩,
  ⟨3742977,4011855⟩,
  ⟨3742927,4011808⟩,
  ⟨3742876,4011762⟩,
  ⟨3742826,4011715⟩,
  ⟨3742776,4011669⟩,
  ⟨3742726,4011622⟩,
  ⟨3742675,4011576⟩,
  ⟨3742625,4011529⟩,
  ⟨3742575,4011483⟩,
  ⟨3742525,4011437⟩,
  ⟨3742474,4011390⟩,
  ⟨3742424,4011344⟩,
  ⟨3742374,4011297⟩,
  ⟨3742324,4011251⟩,
  ⟨3742274,4011204⟩,
  ⟨3742223,4011158⟩,
  ⟨3742173,4011111⟩,
  ⟨3742123,4011065⟩,
  ⟨3742073,4011019⟩,
  ⟨3742023,4010972⟩,
  ⟨3741973,4010926⟩,
  ⟨3741922,4010879⟩
]

theorem screenB564600Block10144_10176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10144 screenB564600Boundary10176 screenB564600Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10144 screenB564600Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10176_10208 : List CellEndpoint := [
  ⟨3741872,4010833⟩,
  ⟨3741822,4010787⟩,
  ⟨3741772,4010740⟩,
  ⟨3741722,4010694⟩,
  ⟨3741672,4010647⟩,
  ⟨3741621,4010601⟩,
  ⟨3741571,4010555⟩,
  ⟨3741521,4010508⟩,
  ⟨3741471,4010462⟩,
  ⟨3741421,4010416⟩,
  ⟨3741371,4010369⟩,
  ⟨3741321,4010323⟩,
  ⟨3741271,4010277⟩,
  ⟨3741220,4010230⟩,
  ⟨3741170,4010184⟩,
  ⟨3741120,4010137⟩,
  ⟨3741070,4010091⟩,
  ⟨3741020,4010045⟩,
  ⟨3740970,4009999⟩,
  ⟨3740920,4009952⟩,
  ⟨3740870,4009906⟩,
  ⟨3740820,4009860⟩,
  ⟨3740770,4009813⟩,
  ⟨3740719,4009767⟩,
  ⟨3740669,4009721⟩,
  ⟨3740619,4009674⟩,
  ⟨3740569,4009628⟩,
  ⟨3740519,4009582⟩,
  ⟨3740469,4009535⟩,
  ⟨3740419,4009489⟩,
  ⟨3740369,4009443⟩,
  ⟨3740319,4009397⟩
]

theorem screenB564600Block10176_10208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10176 screenB564600Boundary10208 screenB564600Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10176 screenB564600Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10208_10240 : List CellEndpoint := [
  ⟨3740269,4009350⟩,
  ⟨3740219,4009304⟩,
  ⟨3740169,4009258⟩,
  ⟨3740119,4009212⟩,
  ⟨3740069,4009165⟩,
  ⟨3740019,4009119⟩,
  ⟨3739969,4009073⟩,
  ⟨3739919,4009027⟩,
  ⟨3739869,4008980⟩,
  ⟨3739819,4008934⟩,
  ⟨3739769,4008888⟩,
  ⟨3739719,4008842⟩,
  ⟨3739669,4008795⟩,
  ⟨3739619,4008749⟩,
  ⟨3739569,4008703⟩,
  ⟨3739519,4008657⟩,
  ⟨3739469,4008611⟩,
  ⟨3739419,4008564⟩,
  ⟨3739369,4008518⟩,
  ⟨3739319,4008472⟩,
  ⟨3739269,4008426⟩,
  ⟨3739219,4008380⟩,
  ⟨3739169,4008333⟩,
  ⟨3739119,4008287⟩,
  ⟨3739070,4008241⟩,
  ⟨3739020,4008195⟩,
  ⟨3738970,4008149⟩,
  ⟨3738920,4008103⟩,
  ⟨3738870,4008056⟩,
  ⟨3738820,4008010⟩,
  ⟨3738770,4007964⟩,
  ⟨3738720,4007918⟩
]

theorem screenB564600Block10208_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10208 screenB564600Boundary10240 screenB564600Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10208 screenB564600Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09216_09280 : List CellEndpoint := screenB564600Rows09216_09248++screenB564600Rows09248_09280
theorem screenB564600Block09216_09280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary09280 screenB564600Rows09216_09280 :=
  screenB564600Block09216_09248.append screenB564600Block09248_09280

def screenB564600Rows09280_09344 : List CellEndpoint := screenB564600Rows09280_09312++screenB564600Rows09312_09344
theorem screenB564600Block09280_09344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09280 screenB564600Boundary09344 screenB564600Rows09280_09344 :=
  screenB564600Block09280_09312.append screenB564600Block09312_09344

def screenB564600Rows09216_09344 : List CellEndpoint := screenB564600Rows09216_09280++screenB564600Rows09280_09344
theorem screenB564600Block09216_09344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary09344 screenB564600Rows09216_09344 :=
  screenB564600Block09216_09280.append screenB564600Block09280_09344

def screenB564600Rows09344_09408 : List CellEndpoint := screenB564600Rows09344_09376++screenB564600Rows09376_09408
theorem screenB564600Block09344_09408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09344 screenB564600Boundary09408 screenB564600Rows09344_09408 :=
  screenB564600Block09344_09376.append screenB564600Block09376_09408

def screenB564600Rows09408_09472 : List CellEndpoint := screenB564600Rows09408_09440++screenB564600Rows09440_09472
theorem screenB564600Block09408_09472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09408 screenB564600Boundary09472 screenB564600Rows09408_09472 :=
  screenB564600Block09408_09440.append screenB564600Block09440_09472

def screenB564600Rows09344_09472 : List CellEndpoint := screenB564600Rows09344_09408++screenB564600Rows09408_09472
theorem screenB564600Block09344_09472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09344 screenB564600Boundary09472 screenB564600Rows09344_09472 :=
  screenB564600Block09344_09408.append screenB564600Block09408_09472

def screenB564600Rows09216_09472 : List CellEndpoint := screenB564600Rows09216_09344++screenB564600Rows09344_09472
theorem screenB564600Block09216_09472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary09472 screenB564600Rows09216_09472 :=
  screenB564600Block09216_09344.append screenB564600Block09344_09472

def screenB564600Rows09472_09536 : List CellEndpoint := screenB564600Rows09472_09504++screenB564600Rows09504_09536
theorem screenB564600Block09472_09536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09472 screenB564600Boundary09536 screenB564600Rows09472_09536 :=
  screenB564600Block09472_09504.append screenB564600Block09504_09536

def screenB564600Rows09536_09600 : List CellEndpoint := screenB564600Rows09536_09568++screenB564600Rows09568_09600
theorem screenB564600Block09536_09600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09536 screenB564600Boundary09600 screenB564600Rows09536_09600 :=
  screenB564600Block09536_09568.append screenB564600Block09568_09600

def screenB564600Rows09472_09600 : List CellEndpoint := screenB564600Rows09472_09536++screenB564600Rows09536_09600
theorem screenB564600Block09472_09600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09472 screenB564600Boundary09600 screenB564600Rows09472_09600 :=
  screenB564600Block09472_09536.append screenB564600Block09536_09600

def screenB564600Rows09600_09664 : List CellEndpoint := screenB564600Rows09600_09632++screenB564600Rows09632_09664
theorem screenB564600Block09600_09664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09600 screenB564600Boundary09664 screenB564600Rows09600_09664 :=
  screenB564600Block09600_09632.append screenB564600Block09632_09664

def screenB564600Rows09664_09728 : List CellEndpoint := screenB564600Rows09664_09696++screenB564600Rows09696_09728
theorem screenB564600Block09664_09728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09664 screenB564600Boundary09728 screenB564600Rows09664_09728 :=
  screenB564600Block09664_09696.append screenB564600Block09696_09728

def screenB564600Rows09600_09728 : List CellEndpoint := screenB564600Rows09600_09664++screenB564600Rows09664_09728
theorem screenB564600Block09600_09728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09600 screenB564600Boundary09728 screenB564600Rows09600_09728 :=
  screenB564600Block09600_09664.append screenB564600Block09664_09728

def screenB564600Rows09472_09728 : List CellEndpoint := screenB564600Rows09472_09600++screenB564600Rows09600_09728
theorem screenB564600Block09472_09728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09472 screenB564600Boundary09728 screenB564600Rows09472_09728 :=
  screenB564600Block09472_09600.append screenB564600Block09600_09728

def screenB564600Rows09216_09728 : List CellEndpoint := screenB564600Rows09216_09472++screenB564600Rows09472_09728
theorem screenB564600Block09216_09728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary09728 screenB564600Rows09216_09728 :=
  screenB564600Block09216_09472.append screenB564600Block09472_09728

def screenB564600Rows09728_09792 : List CellEndpoint := screenB564600Rows09728_09760++screenB564600Rows09760_09792
theorem screenB564600Block09728_09792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09728 screenB564600Boundary09792 screenB564600Rows09728_09792 :=
  screenB564600Block09728_09760.append screenB564600Block09760_09792

def screenB564600Rows09792_09856 : List CellEndpoint := screenB564600Rows09792_09824++screenB564600Rows09824_09856
theorem screenB564600Block09792_09856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09792 screenB564600Boundary09856 screenB564600Rows09792_09856 :=
  screenB564600Block09792_09824.append screenB564600Block09824_09856

def screenB564600Rows09728_09856 : List CellEndpoint := screenB564600Rows09728_09792++screenB564600Rows09792_09856
theorem screenB564600Block09728_09856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09728 screenB564600Boundary09856 screenB564600Rows09728_09856 :=
  screenB564600Block09728_09792.append screenB564600Block09792_09856

def screenB564600Rows09856_09920 : List CellEndpoint := screenB564600Rows09856_09888++screenB564600Rows09888_09920
theorem screenB564600Block09856_09920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09856 screenB564600Boundary09920 screenB564600Rows09856_09920 :=
  screenB564600Block09856_09888.append screenB564600Block09888_09920

def screenB564600Rows09920_09984 : List CellEndpoint := screenB564600Rows09920_09952++screenB564600Rows09952_09984
theorem screenB564600Block09920_09984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09920 screenB564600Boundary09984 screenB564600Rows09920_09984 :=
  screenB564600Block09920_09952.append screenB564600Block09952_09984

def screenB564600Rows09856_09984 : List CellEndpoint := screenB564600Rows09856_09920++screenB564600Rows09920_09984
theorem screenB564600Block09856_09984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09856 screenB564600Boundary09984 screenB564600Rows09856_09984 :=
  screenB564600Block09856_09920.append screenB564600Block09920_09984

def screenB564600Rows09728_09984 : List CellEndpoint := screenB564600Rows09728_09856++screenB564600Rows09856_09984
theorem screenB564600Block09728_09984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09728 screenB564600Boundary09984 screenB564600Rows09728_09984 :=
  screenB564600Block09728_09856.append screenB564600Block09856_09984

def screenB564600Rows09984_10048 : List CellEndpoint := screenB564600Rows09984_10016++screenB564600Rows10016_10048
theorem screenB564600Block09984_10048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09984 screenB564600Boundary10048 screenB564600Rows09984_10048 :=
  screenB564600Block09984_10016.append screenB564600Block10016_10048

def screenB564600Rows10048_10112 : List CellEndpoint := screenB564600Rows10048_10080++screenB564600Rows10080_10112
theorem screenB564600Block10048_10112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10048 screenB564600Boundary10112 screenB564600Rows10048_10112 :=
  screenB564600Block10048_10080.append screenB564600Block10080_10112

def screenB564600Rows09984_10112 : List CellEndpoint := screenB564600Rows09984_10048++screenB564600Rows10048_10112
theorem screenB564600Block09984_10112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09984 screenB564600Boundary10112 screenB564600Rows09984_10112 :=
  screenB564600Block09984_10048.append screenB564600Block10048_10112

def screenB564600Rows10112_10176 : List CellEndpoint := screenB564600Rows10112_10144++screenB564600Rows10144_10176
theorem screenB564600Block10112_10176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10112 screenB564600Boundary10176 screenB564600Rows10112_10176 :=
  screenB564600Block10112_10144.append screenB564600Block10144_10176

def screenB564600Rows10176_10240 : List CellEndpoint := screenB564600Rows10176_10208++screenB564600Rows10208_10240
theorem screenB564600Block10176_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10176 screenB564600Boundary10240 screenB564600Rows10176_10240 :=
  screenB564600Block10176_10208.append screenB564600Block10208_10240

def screenB564600Rows10112_10240 : List CellEndpoint := screenB564600Rows10112_10176++screenB564600Rows10176_10240
theorem screenB564600Block10112_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10112 screenB564600Boundary10240 screenB564600Rows10112_10240 :=
  screenB564600Block10112_10176.append screenB564600Block10176_10240

def screenB564600Rows09984_10240 : List CellEndpoint := screenB564600Rows09984_10112++screenB564600Rows10112_10240
theorem screenB564600Block09984_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09984 screenB564600Boundary10240 screenB564600Rows09984_10240 :=
  screenB564600Block09984_10112.append screenB564600Block10112_10240

def screenB564600Rows09728_10240 : List CellEndpoint := screenB564600Rows09728_09984++screenB564600Rows09984_10240
theorem screenB564600Block09728_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09728 screenB564600Boundary10240 screenB564600Rows09728_10240 :=
  screenB564600Block09728_09984.append screenB564600Block09984_10240

def screenB564600Rows09216_10240 : List CellEndpoint := screenB564600Rows09216_09728++screenB564600Rows09728_10240
theorem screenB564600Block09216_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09216 screenB564600Boundary10240 screenB564600Rows09216_10240 :=
  screenB564600Block09216_09728.append screenB564600Block09728_10240

end V8.RealModel.ScreenGrid
