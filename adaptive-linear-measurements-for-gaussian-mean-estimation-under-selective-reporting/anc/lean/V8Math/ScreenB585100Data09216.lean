import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows09216_09248 : List CellEndpoint := [
  ⟨3801060,4065809⟩,
  ⟨3801006,4065759⟩,
  ⟨3800952,4065708⟩,
  ⟨3800898,4065658⟩,
  ⟨3800843,4065607⟩,
  ⟨3800789,4065556⟩,
  ⟨3800735,4065506⟩,
  ⟨3800681,4065455⟩,
  ⟨3800626,4065405⟩,
  ⟨3800572,4065354⟩,
  ⟨3800518,4065304⟩,
  ⟨3800464,4065253⟩,
  ⟨3800409,4065202⟩,
  ⟨3800355,4065152⟩,
  ⟨3800301,4065101⟩,
  ⟨3800247,4065051⟩,
  ⟨3800193,4065000⟩,
  ⟨3800138,4064950⟩,
  ⟨3800084,4064899⟩,
  ⟨3800030,4064849⟩,
  ⟨3799976,4064798⟩,
  ⟨3799922,4064748⟩,
  ⟨3799868,4064697⟩,
  ⟨3799813,4064647⟩,
  ⟨3799759,4064596⟩,
  ⟨3799705,4064546⟩,
  ⟨3799651,4064495⟩,
  ⟨3799597,4064445⟩,
  ⟨3799543,4064394⟩,
  ⟨3799489,4064344⟩,
  ⟨3799434,4064293⟩,
  ⟨3799380,4064243⟩
]

theorem screenB585100Block09216_09248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary09248 screenB585100Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9216 screenB585100Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09248_09280 : List CellEndpoint := [
  ⟨3799326,4064192⟩,
  ⟨3799272,4064142⟩,
  ⟨3799218,4064092⟩,
  ⟨3799164,4064041⟩,
  ⟨3799110,4063991⟩,
  ⟨3799056,4063940⟩,
  ⟨3799002,4063890⟩,
  ⟨3798948,4063839⟩,
  ⟨3798893,4063789⟩,
  ⟨3798839,4063739⟩,
  ⟨3798785,4063688⟩,
  ⟨3798731,4063638⟩,
  ⟨3798677,4063587⟩,
  ⟨3798623,4063537⟩,
  ⟨3798569,4063487⟩,
  ⟨3798515,4063436⟩,
  ⟨3798461,4063386⟩,
  ⟨3798407,4063336⟩,
  ⟨3798353,4063285⟩,
  ⟨3798299,4063235⟩,
  ⟨3798245,4063185⟩,
  ⟨3798191,4063134⟩,
  ⟨3798137,4063084⟩,
  ⟨3798083,4063033⟩,
  ⟨3798029,4062983⟩,
  ⟨3797975,4062933⟩,
  ⟨3797921,4062882⟩,
  ⟨3797867,4062832⟩,
  ⟨3797813,4062782⟩,
  ⟨3797759,4062732⟩,
  ⟨3797705,4062681⟩,
  ⟨3797651,4062631⟩
]

theorem screenB585100Block09248_09280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09248 screenB585100Boundary09280 screenB585100Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9248 screenB585100Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09280_09312 : List CellEndpoint := [
  ⟨3797597,4062581⟩,
  ⟨3797543,4062530⟩,
  ⟨3797489,4062480⟩,
  ⟨3797435,4062430⟩,
  ⟨3797381,4062380⟩,
  ⟨3797327,4062329⟩,
  ⟨3797273,4062279⟩,
  ⟨3797219,4062229⟩,
  ⟨3797166,4062178⟩,
  ⟨3797112,4062128⟩,
  ⟨3797058,4062078⟩,
  ⟨3797004,4062028⟩,
  ⟨3796950,4061977⟩,
  ⟨3796896,4061927⟩,
  ⟨3796842,4061877⟩,
  ⟨3796788,4061827⟩,
  ⟨3796734,4061777⟩,
  ⟨3796680,4061726⟩,
  ⟨3796627,4061676⟩,
  ⟨3796573,4061626⟩,
  ⟨3796519,4061576⟩,
  ⟨3796465,4061526⟩,
  ⟨3796411,4061475⟩,
  ⟨3796357,4061425⟩,
  ⟨3796303,4061375⟩,
  ⟨3796250,4061325⟩,
  ⟨3796196,4061275⟩,
  ⟨3796142,4061225⟩,
  ⟨3796088,4061174⟩,
  ⟨3796034,4061124⟩,
  ⟨3795980,4061074⟩,
  ⟨3795927,4061024⟩
]

theorem screenB585100Block09280_09312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09280 screenB585100Boundary09312 screenB585100Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9280 screenB585100Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09312_09344 : List CellEndpoint := [
  ⟨3795873,4060974⟩,
  ⟨3795819,4060924⟩,
  ⟨3795765,4060874⟩,
  ⟨3795712,4060823⟩,
  ⟨3795658,4060773⟩,
  ⟨3795604,4060723⟩,
  ⟨3795550,4060673⟩,
  ⟨3795496,4060623⟩,
  ⟨3795443,4060573⟩,
  ⟨3795389,4060523⟩,
  ⟨3795335,4060473⟩,
  ⟨3795281,4060423⟩,
  ⟨3795228,4060372⟩,
  ⟨3795174,4060322⟩,
  ⟨3795120,4060272⟩,
  ⟨3795066,4060222⟩,
  ⟨3795013,4060172⟩,
  ⟨3794959,4060122⟩,
  ⟨3794905,4060072⟩,
  ⟨3794852,4060022⟩,
  ⟨3794798,4059972⟩,
  ⟨3794744,4059922⟩,
  ⟨3794690,4059872⟩,
  ⟨3794637,4059822⟩,
  ⟨3794583,4059772⟩,
  ⟨3794529,4059722⟩,
  ⟨3794476,4059672⟩,
  ⟨3794422,4059622⟩,
  ⟨3794368,4059572⟩,
  ⟨3794315,4059522⟩,
  ⟨3794261,4059472⟩,
  ⟨3794207,4059422⟩
]

theorem screenB585100Block09312_09344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09312 screenB585100Boundary09344 screenB585100Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9312 screenB585100Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09344_09376 : List CellEndpoint := [
  ⟨3794154,4059372⟩,
  ⟨3794100,4059322⟩,
  ⟨3794046,4059272⟩,
  ⟨3793993,4059222⟩,
  ⟨3793939,4059172⟩,
  ⟨3793885,4059122⟩,
  ⟨3793832,4059072⟩,
  ⟨3793778,4059022⟩,
  ⟨3793725,4058972⟩,
  ⟨3793671,4058922⟩,
  ⟨3793617,4058872⟩,
  ⟨3793564,4058822⟩,
  ⟨3793510,4058772⟩,
  ⟨3793457,4058722⟩,
  ⟨3793403,4058673⟩,
  ⟨3793349,4058623⟩,
  ⟨3793296,4058573⟩,
  ⟨3793242,4058523⟩,
  ⟨3793189,4058473⟩,
  ⟨3793135,4058423⟩,
  ⟨3793082,4058373⟩,
  ⟨3793028,4058323⟩,
  ⟨3792975,4058273⟩,
  ⟨3792921,4058223⟩,
  ⟨3792867,4058174⟩,
  ⟨3792814,4058124⟩,
  ⟨3792760,4058074⟩,
  ⟨3792707,4058024⟩,
  ⟨3792653,4057974⟩,
  ⟨3792600,4057924⟩,
  ⟨3792546,4057874⟩,
  ⟨3792493,4057825⟩
]

theorem screenB585100Block09344_09376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09344 screenB585100Boundary09376 screenB585100Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9344 screenB585100Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09376_09408 : List CellEndpoint := [
  ⟨3792439,4057775⟩,
  ⟨3792386,4057725⟩,
  ⟨3792332,4057675⟩,
  ⟨3792279,4057625⟩,
  ⟨3792225,4057576⟩,
  ⟨3792172,4057526⟩,
  ⟨3792118,4057476⟩,
  ⟨3792065,4057426⟩,
  ⟨3792012,4057376⟩,
  ⟨3791958,4057327⟩,
  ⟨3791905,4057277⟩,
  ⟨3791851,4057227⟩,
  ⟨3791798,4057177⟩,
  ⟨3791744,4057127⟩,
  ⟨3791691,4057078⟩,
  ⟨3791637,4057028⟩,
  ⟨3791584,4056978⟩,
  ⟨3791531,4056928⟩,
  ⟨3791477,4056879⟩,
  ⟨3791424,4056829⟩,
  ⟨3791370,4056779⟩,
  ⟨3791317,4056729⟩,
  ⟨3791264,4056680⟩,
  ⟨3791210,4056630⟩,
  ⟨3791157,4056580⟩,
  ⟨3791103,4056531⟩,
  ⟨3791050,4056481⟩,
  ⟨3790997,4056431⟩,
  ⟨3790943,4056381⟩,
  ⟨3790890,4056332⟩,
  ⟨3790837,4056282⟩,
  ⟨3790783,4056232⟩
]

theorem screenB585100Block09376_09408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09376 screenB585100Boundary09408 screenB585100Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9376 screenB585100Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09408_09440 : List CellEndpoint := [
  ⟨3790730,4056183⟩,
  ⟨3790677,4056133⟩,
  ⟨3790623,4056083⟩,
  ⟨3790570,4056034⟩,
  ⟨3790517,4055984⟩,
  ⟨3790463,4055934⟩,
  ⟨3790410,4055885⟩,
  ⟨3790357,4055835⟩,
  ⟨3790303,4055785⟩,
  ⟨3790250,4055736⟩,
  ⟨3790197,4055686⟩,
  ⟨3790143,4055636⟩,
  ⟨3790090,4055587⟩,
  ⟨3790037,4055537⟩,
  ⟨3789984,4055488⟩,
  ⟨3789930,4055438⟩,
  ⟨3789877,4055388⟩,
  ⟨3789824,4055339⟩,
  ⟨3789770,4055289⟩,
  ⟨3789717,4055240⟩,
  ⟨3789664,4055190⟩,
  ⟨3789611,4055140⟩,
  ⟨3789557,4055091⟩,
  ⟨3789504,4055041⟩,
  ⟨3789451,4054992⟩,
  ⟨3789398,4054942⟩,
  ⟨3789345,4054893⟩,
  ⟨3789291,4054843⟩,
  ⟨3789238,4054794⟩,
  ⟨3789185,4054744⟩,
  ⟨3789132,4054694⟩,
  ⟨3789078,4054645⟩
]

theorem screenB585100Block09408_09440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09408 screenB585100Boundary09440 screenB585100Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9408 screenB585100Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09440_09472 : List CellEndpoint := [
  ⟨3789025,4054595⟩,
  ⟨3788972,4054546⟩,
  ⟨3788919,4054496⟩,
  ⟨3788866,4054447⟩,
  ⟨3788813,4054397⟩,
  ⟨3788759,4054348⟩,
  ⟨3788706,4054298⟩,
  ⟨3788653,4054249⟩,
  ⟨3788600,4054199⟩,
  ⟨3788547,4054150⟩,
  ⟨3788494,4054100⟩,
  ⟨3788440,4054051⟩,
  ⟨3788387,4054001⟩,
  ⟨3788334,4053952⟩,
  ⟨3788281,4053902⟩,
  ⟨3788228,4053853⟩,
  ⟨3788175,4053804⟩,
  ⟨3788122,4053754⟩,
  ⟨3788069,4053705⟩,
  ⟨3788015,4053655⟩,
  ⟨3787962,4053606⟩,
  ⟨3787909,4053556⟩,
  ⟨3787856,4053507⟩,
  ⟨3787803,4053457⟩,
  ⟨3787750,4053408⟩,
  ⟨3787697,4053359⟩,
  ⟨3787644,4053309⟩,
  ⟨3787591,4053260⟩,
  ⟨3787538,4053210⟩,
  ⟨3787485,4053161⟩,
  ⟨3787431,4053112⟩,
  ⟨3787378,4053062⟩
]

theorem screenB585100Block09440_09472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09440 screenB585100Boundary09472 screenB585100Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9440 screenB585100Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09472_09504 : List CellEndpoint := [
  ⟨3787325,4053013⟩,
  ⟨3787272,4052964⟩,
  ⟨3787219,4052914⟩,
  ⟨3787166,4052865⟩,
  ⟨3787113,4052815⟩,
  ⟨3787060,4052766⟩,
  ⟨3787007,4052717⟩,
  ⟨3786954,4052667⟩,
  ⟨3786901,4052618⟩,
  ⟨3786848,4052569⟩,
  ⟨3786795,4052519⟩,
  ⟨3786742,4052470⟩,
  ⟨3786689,4052421⟩,
  ⟨3786636,4052371⟩,
  ⟨3786583,4052322⟩,
  ⟨3786530,4052273⟩,
  ⟨3786477,4052223⟩,
  ⟨3786424,4052174⟩,
  ⟨3786371,4052125⟩,
  ⟨3786318,4052076⟩,
  ⟨3786265,4052026⟩,
  ⟨3786212,4051977⟩,
  ⟨3786160,4051928⟩,
  ⟨3786107,4051878⟩,
  ⟨3786054,4051829⟩,
  ⟨3786001,4051780⟩,
  ⟨3785948,4051731⟩,
  ⟨3785895,4051681⟩,
  ⟨3785842,4051632⟩,
  ⟨3785789,4051583⟩,
  ⟨3785736,4051534⟩,
  ⟨3785683,4051484⟩
]

theorem screenB585100Block09472_09504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09472 screenB585100Boundary09504 screenB585100Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9472 screenB585100Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09504_09536 : List CellEndpoint := [
  ⟨3785630,4051435⟩,
  ⟨3785577,4051386⟩,
  ⟨3785525,4051337⟩,
  ⟨3785472,4051288⟩,
  ⟨3785419,4051238⟩,
  ⟨3785366,4051189⟩,
  ⟨3785313,4051140⟩,
  ⟨3785260,4051091⟩,
  ⟨3785207,4051041⟩,
  ⟨3785154,4050992⟩,
  ⟨3785102,4050943⟩,
  ⟨3785049,4050894⟩,
  ⟨3784996,4050845⟩,
  ⟨3784943,4050796⟩,
  ⟨3784890,4050746⟩,
  ⟨3784837,4050697⟩,
  ⟨3784785,4050648⟩,
  ⟨3784732,4050599⟩,
  ⟨3784679,4050550⟩,
  ⟨3784626,4050501⟩,
  ⟨3784573,4050452⟩,
  ⟨3784521,4050402⟩,
  ⟨3784468,4050353⟩,
  ⟨3784415,4050304⟩,
  ⟨3784362,4050255⟩,
  ⟨3784309,4050206⟩,
  ⟨3784257,4050157⟩,
  ⟨3784204,4050108⟩,
  ⟨3784151,4050059⟩,
  ⟨3784098,4050009⟩,
  ⟨3784046,4049960⟩,
  ⟨3783993,4049911⟩
]

theorem screenB585100Block09504_09536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09504 screenB585100Boundary09536 screenB585100Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9504 screenB585100Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09536_09568 : List CellEndpoint := [
  ⟨3783940,4049862⟩,
  ⟨3783887,4049813⟩,
  ⟨3783835,4049764⟩,
  ⟨3783782,4049715⟩,
  ⟨3783729,4049666⟩,
  ⟨3783676,4049617⟩,
  ⟨3783624,4049568⟩,
  ⟨3783571,4049519⟩,
  ⟨3783518,4049470⟩,
  ⟨3783466,4049421⟩,
  ⟨3783413,4049372⟩,
  ⟨3783360,4049323⟩,
  ⟨3783307,4049274⟩,
  ⟨3783255,4049225⟩,
  ⟨3783202,4049176⟩,
  ⟨3783149,4049127⟩,
  ⟨3783097,4049078⟩,
  ⟨3783044,4049028⟩,
  ⟨3782991,4048979⟩,
  ⟨3782939,4048930⟩,
  ⟨3782886,4048882⟩,
  ⟨3782833,4048833⟩,
  ⟨3782781,4048784⟩,
  ⟨3782728,4048735⟩,
  ⟨3782675,4048686⟩,
  ⟨3782623,4048637⟩,
  ⟨3782570,4048588⟩,
  ⟨3782518,4048539⟩,
  ⟨3782465,4048490⟩,
  ⟨3782412,4048441⟩,
  ⟨3782360,4048392⟩,
  ⟨3782307,4048343⟩
]

theorem screenB585100Block09536_09568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09536 screenB585100Boundary09568 screenB585100Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9536 screenB585100Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09568_09600 : List CellEndpoint := [
  ⟨3782254,4048294⟩,
  ⟨3782202,4048245⟩,
  ⟨3782149,4048196⟩,
  ⟨3782097,4048147⟩,
  ⟨3782044,4048098⟩,
  ⟨3781991,4048049⟩,
  ⟨3781939,4048000⟩,
  ⟨3781886,4047952⟩,
  ⟨3781834,4047903⟩,
  ⟨3781781,4047854⟩,
  ⟨3781729,4047805⟩,
  ⟨3781676,4047756⟩,
  ⟨3781624,4047707⟩,
  ⟨3781571,4047658⟩,
  ⟨3781518,4047609⟩,
  ⟨3781466,4047560⟩,
  ⟨3781413,4047512⟩,
  ⟨3781361,4047463⟩,
  ⟨3781308,4047414⟩,
  ⟨3781256,4047365⟩,
  ⟨3781203,4047316⟩,
  ⟨3781151,4047267⟩,
  ⟨3781098,4047219⟩,
  ⟨3781046,4047170⟩,
  ⟨3780993,4047121⟩,
  ⟨3780941,4047072⟩,
  ⟨3780888,4047023⟩,
  ⟨3780836,4046974⟩,
  ⟨3780783,4046926⟩,
  ⟨3780731,4046877⟩,
  ⟨3780678,4046828⟩,
  ⟨3780626,4046779⟩
]

theorem screenB585100Block09568_09600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09568 screenB585100Boundary09600 screenB585100Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9568 screenB585100Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09600_09632 : List CellEndpoint := [
  ⟨3780573,4046730⟩,
  ⟨3780521,4046682⟩,
  ⟨3780469,4046633⟩,
  ⟨3780416,4046584⟩,
  ⟨3780364,4046535⟩,
  ⟨3780311,4046487⟩,
  ⟨3780259,4046438⟩,
  ⟨3780206,4046389⟩,
  ⟨3780154,4046340⟩,
  ⟨3780102,4046292⟩,
  ⟨3780049,4046243⟩,
  ⟨3779997,4046194⟩,
  ⟨3779944,4046145⟩,
  ⟨3779892,4046097⟩,
  ⟨3779840,4046048⟩,
  ⟨3779787,4045999⟩,
  ⟨3779735,4045950⟩,
  ⟨3779682,4045902⟩,
  ⟨3779630,4045853⟩,
  ⟨3779578,4045804⟩,
  ⟨3779525,4045756⟩,
  ⟨3779473,4045707⟩,
  ⟨3779421,4045658⟩,
  ⟨3779368,4045609⟩,
  ⟨3779316,4045561⟩,
  ⟨3779263,4045512⟩,
  ⟨3779211,4045463⟩,
  ⟨3779159,4045415⟩,
  ⟨3779106,4045366⟩,
  ⟨3779054,4045317⟩,
  ⟨3779002,4045269⟩,
  ⟨3778949,4045220⟩
]

theorem screenB585100Block09600_09632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09600 screenB585100Boundary09632 screenB585100Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9600 screenB585100Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09632_09664 : List CellEndpoint := [
  ⟨3778897,4045172⟩,
  ⟨3778845,4045123⟩,
  ⟨3778793,4045074⟩,
  ⟨3778740,4045026⟩,
  ⟨3778688,4044977⟩,
  ⟨3778636,4044928⟩,
  ⟨3778583,4044880⟩,
  ⟨3778531,4044831⟩,
  ⟨3778479,4044783⟩,
  ⟨3778426,4044734⟩,
  ⟨3778374,4044685⟩,
  ⟨3778322,4044637⟩,
  ⟨3778270,4044588⟩,
  ⟨3778217,4044540⟩,
  ⟨3778165,4044491⟩,
  ⟨3778113,4044442⟩,
  ⟨3778061,4044394⟩,
  ⟨3778008,4044345⟩,
  ⟨3777956,4044297⟩,
  ⟨3777904,4044248⟩,
  ⟨3777852,4044200⟩,
  ⟨3777800,4044151⟩,
  ⟨3777747,4044102⟩,
  ⟨3777695,4044054⟩,
  ⟨3777643,4044005⟩,
  ⟨3777591,4043957⟩,
  ⟨3777539,4043908⟩,
  ⟨3777486,4043860⟩,
  ⟨3777434,4043811⟩,
  ⟨3777382,4043763⟩,
  ⟨3777330,4043714⟩,
  ⟨3777278,4043666⟩
]

theorem screenB585100Block09632_09664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09632 screenB585100Boundary09664 screenB585100Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9632 screenB585100Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09664_09696 : List CellEndpoint := [
  ⟨3777225,4043617⟩,
  ⟨3777173,4043569⟩,
  ⟨3777121,4043520⟩,
  ⟨3777069,4043472⟩,
  ⟨3777017,4043423⟩,
  ⟨3776965,4043375⟩,
  ⟨3776912,4043326⟩,
  ⟨3776860,4043278⟩,
  ⟨3776808,4043229⟩,
  ⟨3776756,4043181⟩,
  ⟨3776704,4043133⟩,
  ⟨3776652,4043084⟩,
  ⟨3776600,4043036⟩,
  ⟨3776548,4042987⟩,
  ⟨3776496,4042939⟩,
  ⟨3776443,4042890⟩,
  ⟨3776391,4042842⟩,
  ⟨3776339,4042793⟩,
  ⟨3776287,4042745⟩,
  ⟨3776235,4042697⟩,
  ⟨3776183,4042648⟩,
  ⟨3776131,4042600⟩,
  ⟨3776079,4042551⟩,
  ⟨3776027,4042503⟩,
  ⟨3775975,4042455⟩,
  ⟨3775923,4042406⟩,
  ⟨3775871,4042358⟩,
  ⟨3775819,4042309⟩,
  ⟨3775766,4042261⟩,
  ⟨3775714,4042213⟩,
  ⟨3775662,4042164⟩,
  ⟨3775610,4042116⟩
]

theorem screenB585100Block09664_09696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09664 screenB585100Boundary09696 screenB585100Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9664 screenB585100Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09696_09728 : List CellEndpoint := [
  ⟨3775558,4042068⟩,
  ⟨3775506,4042019⟩,
  ⟨3775454,4041971⟩,
  ⟨3775402,4041923⟩,
  ⟨3775350,4041874⟩,
  ⟨3775298,4041826⟩,
  ⟨3775246,4041778⟩,
  ⟨3775194,4041729⟩,
  ⟨3775142,4041681⟩,
  ⟨3775090,4041633⟩,
  ⟨3775038,4041584⟩,
  ⟨3774986,4041536⟩,
  ⟨3774934,4041488⟩,
  ⟨3774882,4041439⟩,
  ⟨3774830,4041391⟩,
  ⟨3774779,4041343⟩,
  ⟨3774727,4041294⟩,
  ⟨3774675,4041246⟩,
  ⟨3774623,4041198⟩,
  ⟨3774571,4041150⟩,
  ⟨3774519,4041101⟩,
  ⟨3774467,4041053⟩,
  ⟨3774415,4041005⟩,
  ⟨3774363,4040957⟩,
  ⟨3774311,4040908⟩,
  ⟨3774259,4040860⟩,
  ⟨3774207,4040812⟩,
  ⟨3774155,4040764⟩,
  ⟨3774103,4040715⟩,
  ⟨3774052,4040667⟩,
  ⟨3774000,4040619⟩,
  ⟨3773948,4040571⟩
]

theorem screenB585100Block09696_09728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09696 screenB585100Boundary09728 screenB585100Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9696 screenB585100Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09728_09760 : List CellEndpoint := [
  ⟨3773896,4040523⟩,
  ⟨3773844,4040474⟩,
  ⟨3773792,4040426⟩,
  ⟨3773740,4040378⟩,
  ⟨3773688,4040330⟩,
  ⟨3773636,4040282⟩,
  ⟨3773585,4040233⟩,
  ⟨3773533,4040185⟩,
  ⟨3773481,4040137⟩,
  ⟨3773429,4040089⟩,
  ⟨3773377,4040041⟩,
  ⟨3773325,4039992⟩,
  ⟨3773274,4039944⟩,
  ⟨3773222,4039896⟩,
  ⟨3773170,4039848⟩,
  ⟨3773118,4039800⟩,
  ⟨3773066,4039752⟩,
  ⟨3773014,4039704⟩,
  ⟨3772963,4039655⟩,
  ⟨3772911,4039607⟩,
  ⟨3772859,4039559⟩,
  ⟨3772807,4039511⟩,
  ⟨3772755,4039463⟩,
  ⟨3772704,4039415⟩,
  ⟨3772652,4039367⟩,
  ⟨3772600,4039319⟩,
  ⟨3772548,4039270⟩,
  ⟨3772496,4039222⟩,
  ⟨3772445,4039174⟩,
  ⟨3772393,4039126⟩,
  ⟨3772341,4039078⟩,
  ⟨3772289,4039030⟩
]

theorem screenB585100Block09728_09760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09728 screenB585100Boundary09760 screenB585100Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9728 screenB585100Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09760_09792 : List CellEndpoint := [
  ⟨3772238,4038982⟩,
  ⟨3772186,4038934⟩,
  ⟨3772134,4038886⟩,
  ⟨3772082,4038838⟩,
  ⟨3772031,4038790⟩,
  ⟨3771979,4038742⟩,
  ⟨3771927,4038694⟩,
  ⟨3771876,4038646⟩,
  ⟨3771824,4038598⟩,
  ⟨3771772,4038549⟩,
  ⟨3771720,4038501⟩,
  ⟨3771669,4038453⟩,
  ⟨3771617,4038405⟩,
  ⟨3771565,4038357⟩,
  ⟨3771514,4038309⟩,
  ⟨3771462,4038261⟩,
  ⟨3771410,4038213⟩,
  ⟨3771359,4038165⟩,
  ⟨3771307,4038117⟩,
  ⟨3771255,4038069⟩,
  ⟨3771204,4038021⟩,
  ⟨3771152,4037973⟩,
  ⟨3771100,4037925⟩,
  ⟨3771049,4037877⟩,
  ⟨3770997,4037830⟩,
  ⟨3770945,4037782⟩,
  ⟨3770894,4037734⟩,
  ⟨3770842,4037686⟩,
  ⟨3770790,4037638⟩,
  ⟨3770739,4037590⟩,
  ⟨3770687,4037542⟩,
  ⟨3770636,4037494⟩
]

theorem screenB585100Block09760_09792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09760 screenB585100Boundary09792 screenB585100Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9760 screenB585100Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09792_09824 : List CellEndpoint := [
  ⟨3770584,4037446⟩,
  ⟨3770532,4037398⟩,
  ⟨3770481,4037350⟩,
  ⟨3770429,4037302⟩,
  ⟨3770378,4037254⟩,
  ⟨3770326,4037206⟩,
  ⟨3770274,4037158⟩,
  ⟨3770223,4037111⟩,
  ⟨3770171,4037063⟩,
  ⟨3770120,4037015⟩,
  ⟨3770068,4036967⟩,
  ⟨3770017,4036919⟩,
  ⟨3769965,4036871⟩,
  ⟨3769914,4036823⟩,
  ⟨3769862,4036775⟩,
  ⟨3769810,4036727⟩,
  ⟨3769759,4036680⟩,
  ⟨3769707,4036632⟩,
  ⟨3769656,4036584⟩,
  ⟨3769604,4036536⟩,
  ⟨3769553,4036488⟩,
  ⟨3769501,4036440⟩,
  ⟨3769450,4036393⟩,
  ⟨3769398,4036345⟩,
  ⟨3769347,4036297⟩,
  ⟨3769295,4036249⟩,
  ⟨3769244,4036201⟩,
  ⟨3769192,4036153⟩,
  ⟨3769141,4036106⟩,
  ⟨3769089,4036058⟩,
  ⟨3769038,4036010⟩,
  ⟨3768986,4035962⟩
]

theorem screenB585100Block09792_09824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09792 screenB585100Boundary09824 screenB585100Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9792 screenB585100Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09824_09856 : List CellEndpoint := [
  ⟨3768935,4035914⟩,
  ⟨3768884,4035867⟩,
  ⟨3768832,4035819⟩,
  ⟨3768781,4035771⟩,
  ⟨3768729,4035723⟩,
  ⟨3768678,4035675⟩,
  ⟨3768626,4035628⟩,
  ⟨3768575,4035580⟩,
  ⟨3768523,4035532⟩,
  ⟨3768472,4035484⟩,
  ⟨3768421,4035437⟩,
  ⟨3768369,4035389⟩,
  ⟨3768318,4035341⟩,
  ⟨3768266,4035293⟩,
  ⟨3768215,4035246⟩,
  ⟨3768164,4035198⟩,
  ⟨3768112,4035150⟩,
  ⟨3768061,4035103⟩,
  ⟨3768009,4035055⟩,
  ⟨3767958,4035007⟩,
  ⟨3767907,4034959⟩,
  ⟨3767855,4034912⟩,
  ⟨3767804,4034864⟩,
  ⟨3767753,4034816⟩,
  ⟨3767701,4034769⟩,
  ⟨3767650,4034721⟩,
  ⟨3767599,4034673⟩,
  ⟨3767547,4034626⟩,
  ⟨3767496,4034578⟩,
  ⟨3767444,4034530⟩,
  ⟨3767393,4034483⟩,
  ⟨3767342,4034435⟩
]

theorem screenB585100Block09824_09856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09824 screenB585100Boundary09856 screenB585100Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9824 screenB585100Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09856_09888 : List CellEndpoint := [
  ⟨3767290,4034387⟩,
  ⟨3767239,4034340⟩,
  ⟨3767188,4034292⟩,
  ⟨3767136,4034244⟩,
  ⟨3767085,4034197⟩,
  ⟨3767034,4034149⟩,
  ⟨3766983,4034101⟩,
  ⟨3766931,4034054⟩,
  ⟨3766880,4034006⟩,
  ⟨3766829,4033959⟩,
  ⟨3766777,4033911⟩,
  ⟨3766726,4033863⟩,
  ⟨3766675,4033816⟩,
  ⟨3766624,4033768⟩,
  ⟨3766572,4033721⟩,
  ⟨3766521,4033673⟩,
  ⟨3766470,4033625⟩,
  ⟨3766418,4033578⟩,
  ⟨3766367,4033530⟩,
  ⟨3766316,4033483⟩,
  ⟨3766265,4033435⟩,
  ⟨3766213,4033388⟩,
  ⟨3766162,4033340⟩,
  ⟨3766111,4033292⟩,
  ⟨3766060,4033245⟩,
  ⟨3766009,4033197⟩,
  ⟨3765957,4033150⟩,
  ⟨3765906,4033102⟩,
  ⟨3765855,4033055⟩,
  ⟨3765804,4033007⟩,
  ⟨3765752,4032960⟩,
  ⟨3765701,4032912⟩
]

theorem screenB585100Block09856_09888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09856 screenB585100Boundary09888 screenB585100Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9856 screenB585100Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09888_09920 : List CellEndpoint := [
  ⟨3765650,4032865⟩,
  ⟨3765599,4032817⟩,
  ⟨3765548,4032770⟩,
  ⟨3765496,4032722⟩,
  ⟨3765445,4032675⟩,
  ⟨3765394,4032627⟩,
  ⟨3765343,4032580⟩,
  ⟨3765292,4032532⟩,
  ⟨3765241,4032485⟩,
  ⟨3765189,4032437⟩,
  ⟨3765138,4032390⟩,
  ⟨3765087,4032342⟩,
  ⟨3765036,4032295⟩,
  ⟨3764985,4032247⟩,
  ⟨3764934,4032200⟩,
  ⟨3764883,4032152⟩,
  ⟨3764831,4032105⟩,
  ⟨3764780,4032058⟩,
  ⟨3764729,4032010⟩,
  ⟨3764678,4031963⟩,
  ⟨3764627,4031915⟩,
  ⟨3764576,4031868⟩,
  ⟨3764525,4031820⟩,
  ⟨3764474,4031773⟩,
  ⟨3764423,4031726⟩,
  ⟨3764371,4031678⟩,
  ⟨3764320,4031631⟩,
  ⟨3764269,4031583⟩,
  ⟨3764218,4031536⟩,
  ⟨3764167,4031489⟩,
  ⟨3764116,4031441⟩,
  ⟨3764065,4031394⟩
]

theorem screenB585100Block09888_09920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09888 screenB585100Boundary09920 screenB585100Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9888 screenB585100Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09920_09952 : List CellEndpoint := [
  ⟨3764014,4031346⟩,
  ⟨3763963,4031299⟩,
  ⟨3763912,4031252⟩,
  ⟨3763861,4031204⟩,
  ⟨3763810,4031157⟩,
  ⟨3763759,4031110⟩,
  ⟨3763708,4031062⟩,
  ⟨3763657,4031015⟩,
  ⟨3763606,4030967⟩,
  ⟨3763555,4030920⟩,
  ⟨3763504,4030873⟩,
  ⟨3763453,4030825⟩,
  ⟨3763402,4030778⟩,
  ⟨3763351,4030731⟩,
  ⟨3763300,4030684⟩,
  ⟨3763249,4030636⟩,
  ⟨3763198,4030589⟩,
  ⟨3763147,4030542⟩,
  ⟨3763096,4030494⟩,
  ⟨3763045,4030447⟩,
  ⟨3762994,4030400⟩,
  ⟨3762943,4030352⟩,
  ⟨3762892,4030305⟩,
  ⟨3762841,4030258⟩,
  ⟨3762790,4030211⟩,
  ⟨3762739,4030163⟩,
  ⟨3762688,4030116⟩,
  ⟨3762637,4030069⟩,
  ⟨3762586,4030021⟩,
  ⟨3762535,4029974⟩,
  ⟨3762484,4029927⟩,
  ⟨3762433,4029880⟩
]

theorem screenB585100Block09920_09952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09920 screenB585100Boundary09952 screenB585100Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9920 screenB585100Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09952_09984 : List CellEndpoint := [
  ⟨3762383,4029832⟩,
  ⟨3762332,4029785⟩,
  ⟨3762281,4029738⟩,
  ⟨3762230,4029691⟩,
  ⟨3762179,4029644⟩,
  ⟨3762128,4029596⟩,
  ⟨3762077,4029549⟩,
  ⟨3762026,4029502⟩,
  ⟨3761975,4029455⟩,
  ⟨3761924,4029407⟩,
  ⟨3761874,4029360⟩,
  ⟨3761823,4029313⟩,
  ⟨3761772,4029266⟩,
  ⟨3761721,4029219⟩,
  ⟨3761670,4029172⟩,
  ⟨3761619,4029124⟩,
  ⟨3761568,4029077⟩,
  ⟨3761518,4029030⟩,
  ⟨3761467,4028983⟩,
  ⟨3761416,4028936⟩,
  ⟨3761365,4028889⟩,
  ⟨3761314,4028841⟩,
  ⟨3761263,4028794⟩,
  ⟨3761213,4028747⟩,
  ⟨3761162,4028700⟩,
  ⟨3761111,4028653⟩,
  ⟨3761060,4028606⟩,
  ⟨3761009,4028559⟩,
  ⟨3760959,4028511⟩,
  ⟨3760908,4028464⟩,
  ⟨3760857,4028417⟩,
  ⟨3760806,4028370⟩
]

theorem screenB585100Block09952_09984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09952 screenB585100Boundary09984 screenB585100Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9952 screenB585100Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09984_10016 : List CellEndpoint := [
  ⟨3760755,4028323⟩,
  ⟨3760705,4028276⟩,
  ⟨3760654,4028229⟩,
  ⟨3760603,4028182⟩,
  ⟨3760552,4028135⟩,
  ⟨3760502,4028087⟩,
  ⟨3760451,4028040⟩,
  ⟨3760400,4027993⟩,
  ⟨3760349,4027946⟩,
  ⟨3760298,4027899⟩,
  ⟨3760248,4027852⟩,
  ⟨3760197,4027805⟩,
  ⟨3760146,4027758⟩,
  ⟨3760095,4027711⟩,
  ⟨3760045,4027664⟩,
  ⟨3759994,4027617⟩,
  ⟨3759943,4027570⟩,
  ⟨3759893,4027523⟩,
  ⟨3759842,4027476⟩,
  ⟨3759791,4027429⟩,
  ⟨3759740,4027382⟩,
  ⟨3759690,4027335⟩,
  ⟨3759639,4027288⟩,
  ⟨3759588,4027241⟩,
  ⟨3759538,4027194⟩,
  ⟨3759487,4027147⟩,
  ⟨3759436,4027100⟩,
  ⟨3759386,4027053⟩,
  ⟨3759335,4027006⟩,
  ⟨3759284,4026959⟩,
  ⟨3759234,4026912⟩,
  ⟨3759183,4026865⟩
]

theorem screenB585100Block09984_10016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09984 screenB585100Boundary10016 screenB585100Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9984 screenB585100Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10016_10048 : List CellEndpoint := [
  ⟨3759132,4026818⟩,
  ⟨3759082,4026771⟩,
  ⟨3759031,4026724⟩,
  ⟨3758980,4026677⟩,
  ⟨3758930,4026630⟩,
  ⟨3758879,4026583⟩,
  ⟨3758828,4026536⟩,
  ⟨3758778,4026489⟩,
  ⟨3758727,4026442⟩,
  ⟨3758676,4026395⟩,
  ⟨3758626,4026348⟩,
  ⟨3758575,4026301⟩,
  ⟨3758525,4026254⟩,
  ⟨3758474,4026207⟩,
  ⟨3758423,4026161⟩,
  ⟨3758373,4026114⟩,
  ⟨3758322,4026067⟩,
  ⟨3758272,4026020⟩,
  ⟨3758221,4025973⟩,
  ⟨3758171,4025926⟩,
  ⟨3758120,4025879⟩,
  ⟨3758069,4025832⟩,
  ⟨3758019,4025785⟩,
  ⟨3757968,4025739⟩,
  ⟨3757918,4025692⟩,
  ⟨3757867,4025645⟩,
  ⟨3757817,4025598⟩,
  ⟨3757766,4025551⟩,
  ⟨3757716,4025504⟩,
  ⟨3757665,4025457⟩,
  ⟨3757614,4025411⟩,
  ⟨3757564,4025364⟩
]

theorem screenB585100Block10016_10048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10016 screenB585100Boundary10048 screenB585100Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10016 screenB585100Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10048_10080 : List CellEndpoint := [
  ⟨3757513,4025317⟩,
  ⟨3757463,4025270⟩,
  ⟨3757412,4025223⟩,
  ⟨3757362,4025176⟩,
  ⟨3757311,4025130⟩,
  ⟨3757261,4025083⟩,
  ⟨3757210,4025036⟩,
  ⟨3757160,4024989⟩,
  ⟨3757109,4024942⟩,
  ⟨3757059,4024895⟩,
  ⟨3757008,4024849⟩,
  ⟨3756958,4024802⟩,
  ⟨3756908,4024755⟩,
  ⟨3756857,4024708⟩,
  ⟨3756807,4024662⟩,
  ⟨3756756,4024615⟩,
  ⟨3756706,4024568⟩,
  ⟨3756655,4024521⟩,
  ⟨3756605,4024474⟩,
  ⟨3756554,4024428⟩,
  ⟨3756504,4024381⟩,
  ⟨3756454,4024334⟩,
  ⟨3756403,4024287⟩,
  ⟨3756353,4024241⟩,
  ⟨3756302,4024194⟩,
  ⟨3756252,4024147⟩,
  ⟨3756201,4024100⟩,
  ⟨3756151,4024054⟩,
  ⟨3756101,4024007⟩,
  ⟨3756050,4023960⟩,
  ⟨3756000,4023914⟩,
  ⟨3755949,4023867⟩
]

theorem screenB585100Block10048_10080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10048 screenB585100Boundary10080 screenB585100Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10048 screenB585100Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10080_10112 : List CellEndpoint := [
  ⟨3755899,4023820⟩,
  ⟨3755849,4023773⟩,
  ⟨3755798,4023727⟩,
  ⟨3755748,4023680⟩,
  ⟨3755698,4023633⟩,
  ⟨3755647,4023587⟩,
  ⟨3755597,4023540⟩,
  ⟨3755547,4023493⟩,
  ⟨3755496,4023447⟩,
  ⟨3755446,4023400⟩,
  ⟨3755395,4023353⟩,
  ⟨3755345,4023307⟩,
  ⟨3755295,4023260⟩,
  ⟨3755244,4023213⟩,
  ⟨3755194,4023167⟩,
  ⟨3755144,4023120⟩,
  ⟨3755094,4023073⟩,
  ⟨3755043,4023027⟩,
  ⟨3754993,4022980⟩,
  ⟨3754943,4022934⟩,
  ⟨3754892,4022887⟩,
  ⟨3754842,4022840⟩,
  ⟨3754792,4022794⟩,
  ⟨3754741,4022747⟩,
  ⟨3754691,4022700⟩,
  ⟨3754641,4022654⟩,
  ⟨3754590,4022607⟩,
  ⟨3754540,4022561⟩,
  ⟨3754490,4022514⟩,
  ⟨3754440,4022468⟩,
  ⟨3754389,4022421⟩,
  ⟨3754339,4022374⟩
]

theorem screenB585100Block10080_10112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10080 screenB585100Boundary10112 screenB585100Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10080 screenB585100Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10112_10144 : List CellEndpoint := [
  ⟨3754289,4022328⟩,
  ⟨3754239,4022281⟩,
  ⟨3754188,4022235⟩,
  ⟨3754138,4022188⟩,
  ⟨3754088,4022142⟩,
  ⟨3754038,4022095⟩,
  ⟨3753987,4022048⟩,
  ⟨3753937,4022002⟩,
  ⟨3753887,4021955⟩,
  ⟨3753837,4021909⟩,
  ⟨3753786,4021862⟩,
  ⟨3753736,4021816⟩,
  ⟨3753686,4021769⟩,
  ⟨3753636,4021723⟩,
  ⟨3753586,4021676⟩,
  ⟨3753535,4021630⟩,
  ⟨3753485,4021583⟩,
  ⟨3753435,4021537⟩,
  ⟨3753385,4021490⟩,
  ⟨3753335,4021444⟩,
  ⟨3753284,4021397⟩,
  ⟨3753234,4021351⟩,
  ⟨3753184,4021304⟩,
  ⟨3753134,4021258⟩,
  ⟨3753084,4021211⟩,
  ⟨3753034,4021165⟩,
  ⟨3752983,4021118⟩,
  ⟨3752933,4021072⟩,
  ⟨3752883,4021025⟩,
  ⟨3752833,4020979⟩,
  ⟨3752783,4020932⟩,
  ⟨3752733,4020886⟩
]

theorem screenB585100Block10112_10144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10112 screenB585100Boundary10144 screenB585100Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10112 screenB585100Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10144_10176 : List CellEndpoint := [
  ⟨3752683,4020840⟩,
  ⟨3752632,4020793⟩,
  ⟨3752582,4020747⟩,
  ⟨3752532,4020700⟩,
  ⟨3752482,4020654⟩,
  ⟨3752432,4020607⟩,
  ⟨3752382,4020561⟩,
  ⟨3752332,4020515⟩,
  ⟨3752282,4020468⟩,
  ⟨3752232,4020422⟩,
  ⟨3752181,4020375⟩,
  ⟨3752131,4020329⟩,
  ⟨3752081,4020283⟩,
  ⟨3752031,4020236⟩,
  ⟨3751981,4020190⟩,
  ⟨3751931,4020143⟩,
  ⟨3751881,4020097⟩,
  ⟨3751831,4020051⟩,
  ⟨3751781,4020004⟩,
  ⟨3751731,4019958⟩,
  ⟨3751681,4019912⟩,
  ⟨3751631,4019865⟩,
  ⟨3751581,4019819⟩,
  ⟨3751531,4019773⟩,
  ⟨3751481,4019726⟩,
  ⟨3751431,4019680⟩,
  ⟨3751381,4019634⟩,
  ⟨3751331,4019587⟩,
  ⟨3751281,4019541⟩,
  ⟨3751231,4019495⟩,
  ⟨3751181,4019448⟩,
  ⟨3751131,4019402⟩
]

theorem screenB585100Block10144_10176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10144 screenB585100Boundary10176 screenB585100Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10144 screenB585100Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10176_10208 : List CellEndpoint := [
  ⟨3751081,4019356⟩,
  ⟨3751031,4019309⟩,
  ⟨3750981,4019263⟩,
  ⟨3750931,4019217⟩,
  ⟨3750881,4019170⟩,
  ⟨3750831,4019124⟩,
  ⟨3750781,4019078⟩,
  ⟨3750731,4019032⟩,
  ⟨3750681,4018985⟩,
  ⟨3750631,4018939⟩,
  ⟨3750581,4018893⟩,
  ⟨3750531,4018846⟩,
  ⟨3750481,4018800⟩,
  ⟨3750431,4018754⟩,
  ⟨3750381,4018708⟩,
  ⟨3750331,4018661⟩,
  ⟨3750281,4018615⟩,
  ⟨3750231,4018569⟩,
  ⟨3750181,4018523⟩,
  ⟨3750131,4018476⟩,
  ⟨3750081,4018430⟩,
  ⟨3750032,4018384⟩,
  ⟨3749982,4018338⟩,
  ⟨3749932,4018292⟩,
  ⟨3749882,4018245⟩,
  ⟨3749832,4018199⟩,
  ⟨3749782,4018153⟩,
  ⟨3749732,4018107⟩,
  ⟨3749682,4018061⟩,
  ⟨3749632,4018014⟩,
  ⟨3749583,4017968⟩,
  ⟨3749533,4017922⟩
]

theorem screenB585100Block10176_10208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10176 screenB585100Boundary10208 screenB585100Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10176 screenB585100Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10208_10240 : List CellEndpoint := [
  ⟨3749483,4017876⟩,
  ⟨3749433,4017830⟩,
  ⟨3749383,4017783⟩,
  ⟨3749333,4017737⟩,
  ⟨3749283,4017691⟩,
  ⟨3749234,4017645⟩,
  ⟨3749184,4017599⟩,
  ⟨3749134,4017553⟩,
  ⟨3749084,4017506⟩,
  ⟨3749034,4017460⟩,
  ⟨3748984,4017414⟩,
  ⟨3748935,4017368⟩,
  ⟨3748885,4017322⟩,
  ⟨3748835,4017276⟩,
  ⟨3748785,4017230⟩,
  ⟨3748735,4017184⟩,
  ⟨3748685,4017137⟩,
  ⟨3748636,4017091⟩,
  ⟨3748586,4017045⟩,
  ⟨3748536,4016999⟩,
  ⟨3748486,4016953⟩,
  ⟨3748437,4016907⟩,
  ⟨3748387,4016861⟩,
  ⟨3748337,4016815⟩,
  ⟨3748287,4016769⟩,
  ⟨3748237,4016723⟩,
  ⟨3748188,4016676⟩,
  ⟨3748138,4016630⟩,
  ⟨3748088,4016584⟩,
  ⟨3748038,4016538⟩,
  ⟨3747989,4016492⟩,
  ⟨3747939,4016446⟩
]

theorem screenB585100Block10208_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10208 screenB585100Boundary10240 screenB585100Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10208 screenB585100Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09216_09280 : List CellEndpoint := screenB585100Rows09216_09248++screenB585100Rows09248_09280
theorem screenB585100Block09216_09280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary09280 screenB585100Rows09216_09280 :=
  screenB585100Block09216_09248.append screenB585100Block09248_09280

def screenB585100Rows09280_09344 : List CellEndpoint := screenB585100Rows09280_09312++screenB585100Rows09312_09344
theorem screenB585100Block09280_09344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09280 screenB585100Boundary09344 screenB585100Rows09280_09344 :=
  screenB585100Block09280_09312.append screenB585100Block09312_09344

def screenB585100Rows09216_09344 : List CellEndpoint := screenB585100Rows09216_09280++screenB585100Rows09280_09344
theorem screenB585100Block09216_09344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary09344 screenB585100Rows09216_09344 :=
  screenB585100Block09216_09280.append screenB585100Block09280_09344

def screenB585100Rows09344_09408 : List CellEndpoint := screenB585100Rows09344_09376++screenB585100Rows09376_09408
theorem screenB585100Block09344_09408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09344 screenB585100Boundary09408 screenB585100Rows09344_09408 :=
  screenB585100Block09344_09376.append screenB585100Block09376_09408

def screenB585100Rows09408_09472 : List CellEndpoint := screenB585100Rows09408_09440++screenB585100Rows09440_09472
theorem screenB585100Block09408_09472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09408 screenB585100Boundary09472 screenB585100Rows09408_09472 :=
  screenB585100Block09408_09440.append screenB585100Block09440_09472

def screenB585100Rows09344_09472 : List CellEndpoint := screenB585100Rows09344_09408++screenB585100Rows09408_09472
theorem screenB585100Block09344_09472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09344 screenB585100Boundary09472 screenB585100Rows09344_09472 :=
  screenB585100Block09344_09408.append screenB585100Block09408_09472

def screenB585100Rows09216_09472 : List CellEndpoint := screenB585100Rows09216_09344++screenB585100Rows09344_09472
theorem screenB585100Block09216_09472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary09472 screenB585100Rows09216_09472 :=
  screenB585100Block09216_09344.append screenB585100Block09344_09472

def screenB585100Rows09472_09536 : List CellEndpoint := screenB585100Rows09472_09504++screenB585100Rows09504_09536
theorem screenB585100Block09472_09536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09472 screenB585100Boundary09536 screenB585100Rows09472_09536 :=
  screenB585100Block09472_09504.append screenB585100Block09504_09536

def screenB585100Rows09536_09600 : List CellEndpoint := screenB585100Rows09536_09568++screenB585100Rows09568_09600
theorem screenB585100Block09536_09600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09536 screenB585100Boundary09600 screenB585100Rows09536_09600 :=
  screenB585100Block09536_09568.append screenB585100Block09568_09600

def screenB585100Rows09472_09600 : List CellEndpoint := screenB585100Rows09472_09536++screenB585100Rows09536_09600
theorem screenB585100Block09472_09600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09472 screenB585100Boundary09600 screenB585100Rows09472_09600 :=
  screenB585100Block09472_09536.append screenB585100Block09536_09600

def screenB585100Rows09600_09664 : List CellEndpoint := screenB585100Rows09600_09632++screenB585100Rows09632_09664
theorem screenB585100Block09600_09664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09600 screenB585100Boundary09664 screenB585100Rows09600_09664 :=
  screenB585100Block09600_09632.append screenB585100Block09632_09664

def screenB585100Rows09664_09728 : List CellEndpoint := screenB585100Rows09664_09696++screenB585100Rows09696_09728
theorem screenB585100Block09664_09728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09664 screenB585100Boundary09728 screenB585100Rows09664_09728 :=
  screenB585100Block09664_09696.append screenB585100Block09696_09728

def screenB585100Rows09600_09728 : List CellEndpoint := screenB585100Rows09600_09664++screenB585100Rows09664_09728
theorem screenB585100Block09600_09728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09600 screenB585100Boundary09728 screenB585100Rows09600_09728 :=
  screenB585100Block09600_09664.append screenB585100Block09664_09728

def screenB585100Rows09472_09728 : List CellEndpoint := screenB585100Rows09472_09600++screenB585100Rows09600_09728
theorem screenB585100Block09472_09728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09472 screenB585100Boundary09728 screenB585100Rows09472_09728 :=
  screenB585100Block09472_09600.append screenB585100Block09600_09728

def screenB585100Rows09216_09728 : List CellEndpoint := screenB585100Rows09216_09472++screenB585100Rows09472_09728
theorem screenB585100Block09216_09728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary09728 screenB585100Rows09216_09728 :=
  screenB585100Block09216_09472.append screenB585100Block09472_09728

def screenB585100Rows09728_09792 : List CellEndpoint := screenB585100Rows09728_09760++screenB585100Rows09760_09792
theorem screenB585100Block09728_09792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09728 screenB585100Boundary09792 screenB585100Rows09728_09792 :=
  screenB585100Block09728_09760.append screenB585100Block09760_09792

def screenB585100Rows09792_09856 : List CellEndpoint := screenB585100Rows09792_09824++screenB585100Rows09824_09856
theorem screenB585100Block09792_09856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09792 screenB585100Boundary09856 screenB585100Rows09792_09856 :=
  screenB585100Block09792_09824.append screenB585100Block09824_09856

def screenB585100Rows09728_09856 : List CellEndpoint := screenB585100Rows09728_09792++screenB585100Rows09792_09856
theorem screenB585100Block09728_09856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09728 screenB585100Boundary09856 screenB585100Rows09728_09856 :=
  screenB585100Block09728_09792.append screenB585100Block09792_09856

def screenB585100Rows09856_09920 : List CellEndpoint := screenB585100Rows09856_09888++screenB585100Rows09888_09920
theorem screenB585100Block09856_09920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09856 screenB585100Boundary09920 screenB585100Rows09856_09920 :=
  screenB585100Block09856_09888.append screenB585100Block09888_09920

def screenB585100Rows09920_09984 : List CellEndpoint := screenB585100Rows09920_09952++screenB585100Rows09952_09984
theorem screenB585100Block09920_09984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09920 screenB585100Boundary09984 screenB585100Rows09920_09984 :=
  screenB585100Block09920_09952.append screenB585100Block09952_09984

def screenB585100Rows09856_09984 : List CellEndpoint := screenB585100Rows09856_09920++screenB585100Rows09920_09984
theorem screenB585100Block09856_09984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09856 screenB585100Boundary09984 screenB585100Rows09856_09984 :=
  screenB585100Block09856_09920.append screenB585100Block09920_09984

def screenB585100Rows09728_09984 : List CellEndpoint := screenB585100Rows09728_09856++screenB585100Rows09856_09984
theorem screenB585100Block09728_09984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09728 screenB585100Boundary09984 screenB585100Rows09728_09984 :=
  screenB585100Block09728_09856.append screenB585100Block09856_09984

def screenB585100Rows09984_10048 : List CellEndpoint := screenB585100Rows09984_10016++screenB585100Rows10016_10048
theorem screenB585100Block09984_10048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09984 screenB585100Boundary10048 screenB585100Rows09984_10048 :=
  screenB585100Block09984_10016.append screenB585100Block10016_10048

def screenB585100Rows10048_10112 : List CellEndpoint := screenB585100Rows10048_10080++screenB585100Rows10080_10112
theorem screenB585100Block10048_10112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10048 screenB585100Boundary10112 screenB585100Rows10048_10112 :=
  screenB585100Block10048_10080.append screenB585100Block10080_10112

def screenB585100Rows09984_10112 : List CellEndpoint := screenB585100Rows09984_10048++screenB585100Rows10048_10112
theorem screenB585100Block09984_10112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09984 screenB585100Boundary10112 screenB585100Rows09984_10112 :=
  screenB585100Block09984_10048.append screenB585100Block10048_10112

def screenB585100Rows10112_10176 : List CellEndpoint := screenB585100Rows10112_10144++screenB585100Rows10144_10176
theorem screenB585100Block10112_10176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10112 screenB585100Boundary10176 screenB585100Rows10112_10176 :=
  screenB585100Block10112_10144.append screenB585100Block10144_10176

def screenB585100Rows10176_10240 : List CellEndpoint := screenB585100Rows10176_10208++screenB585100Rows10208_10240
theorem screenB585100Block10176_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10176 screenB585100Boundary10240 screenB585100Rows10176_10240 :=
  screenB585100Block10176_10208.append screenB585100Block10208_10240

def screenB585100Rows10112_10240 : List CellEndpoint := screenB585100Rows10112_10176++screenB585100Rows10176_10240
theorem screenB585100Block10112_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10112 screenB585100Boundary10240 screenB585100Rows10112_10240 :=
  screenB585100Block10112_10176.append screenB585100Block10176_10240

def screenB585100Rows09984_10240 : List CellEndpoint := screenB585100Rows09984_10112++screenB585100Rows10112_10240
theorem screenB585100Block09984_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09984 screenB585100Boundary10240 screenB585100Rows09984_10240 :=
  screenB585100Block09984_10112.append screenB585100Block10112_10240

def screenB585100Rows09728_10240 : List CellEndpoint := screenB585100Rows09728_09984++screenB585100Rows09984_10240
theorem screenB585100Block09728_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09728 screenB585100Boundary10240 screenB585100Rows09728_10240 :=
  screenB585100Block09728_09984.append screenB585100Block09984_10240

def screenB585100Rows09216_10240 : List CellEndpoint := screenB585100Rows09216_09728++screenB585100Rows09728_10240
theorem screenB585100Block09216_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09216 screenB585100Boundary10240 screenB585100Rows09216_10240 :=
  screenB585100Block09216_09728.append screenB585100Block09728_10240

end V8.RealModel.ScreenGrid
