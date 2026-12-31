import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows09216_09248 : List CellEndpoint := [
  ⟨3783718,4049657⟩,
  ⟨3783663,4049606⟩,
  ⟨3783609,4049556⟩,
  ⟨3783554,4049505⟩,
  ⟨3783500,4049454⟩,
  ⟨3783445,4049403⟩,
  ⟨3783391,4049353⟩,
  ⟨3783336,4049302⟩,
  ⟨3783281,4049251⟩,
  ⟨3783227,4049200⟩,
  ⟨3783172,4049150⟩,
  ⟨3783118,4049099⟩,
  ⟨3783063,4049048⟩,
  ⟨3783009,4048997⟩,
  ⟨3782954,4048947⟩,
  ⟨3782900,4048896⟩,
  ⟨3782845,4048845⟩,
  ⟨3782791,4048795⟩,
  ⟨3782736,4048744⟩,
  ⟨3782682,4048693⟩,
  ⟨3782627,4048642⟩,
  ⟨3782573,4048592⟩,
  ⟨3782518,4048541⟩,
  ⟨3782464,4048490⟩,
  ⟨3782409,4048440⟩,
  ⟨3782355,4048389⟩,
  ⟨3782300,4048338⟩,
  ⟨3782246,4048288⟩,
  ⟨3782191,4048237⟩,
  ⟨3782137,4048186⟩,
  ⟨3782083,4048136⟩,
  ⟨3782028,4048085⟩
]

theorem screenB546400Block09216_09248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary09248 screenB546400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9216 screenB546400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09248_09280 : List CellEndpoint := [
  ⟨3781974,4048035⟩,
  ⟨3781919,4047984⟩,
  ⟨3781865,4047933⟩,
  ⟨3781810,4047883⟩,
  ⟨3781756,4047832⟩,
  ⟨3781702,4047781⟩,
  ⟨3781647,4047731⟩,
  ⟨3781593,4047680⟩,
  ⟨3781538,4047630⟩,
  ⟨3781484,4047579⟩,
  ⟨3781430,4047528⟩,
  ⟨3781375,4047478⟩,
  ⟨3781321,4047427⟩,
  ⟨3781267,4047377⟩,
  ⟨3781212,4047326⟩,
  ⟨3781158,4047276⟩,
  ⟨3781103,4047225⟩,
  ⟨3781049,4047175⟩,
  ⟨3780995,4047124⟩,
  ⟨3780940,4047073⟩,
  ⟨3780886,4047023⟩,
  ⟨3780832,4046972⟩,
  ⟨3780777,4046922⟩,
  ⟨3780723,4046871⟩,
  ⟨3780669,4046821⟩,
  ⟨3780615,4046770⟩,
  ⟨3780560,4046720⟩,
  ⟨3780506,4046669⟩,
  ⟨3780452,4046619⟩,
  ⟨3780397,4046568⟩,
  ⟨3780343,4046518⟩,
  ⟨3780289,4046467⟩
]

theorem screenB546400Block09248_09280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09248 screenB546400Boundary09280 screenB546400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9248 screenB546400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09280_09312 : List CellEndpoint := [
  ⟨3780234,4046417⟩,
  ⟨3780180,4046366⟩,
  ⟨3780126,4046316⟩,
  ⟨3780072,4046265⟩,
  ⟨3780017,4046215⟩,
  ⟨3779963,4046165⟩,
  ⟨3779909,4046114⟩,
  ⟨3779855,4046064⟩,
  ⟨3779800,4046013⟩,
  ⟨3779746,4045963⟩,
  ⟨3779692,4045912⟩,
  ⟨3779638,4045862⟩,
  ⟨3779584,4045812⟩,
  ⟨3779529,4045761⟩,
  ⟨3779475,4045711⟩,
  ⟨3779421,4045660⟩,
  ⟨3779367,4045610⟩,
  ⟨3779313,4045560⟩,
  ⟨3779258,4045509⟩,
  ⟨3779204,4045459⟩,
  ⟨3779150,4045408⟩,
  ⟨3779096,4045358⟩,
  ⟨3779042,4045308⟩,
  ⟨3778987,4045257⟩,
  ⟨3778933,4045207⟩,
  ⟨3778879,4045157⟩,
  ⟨3778825,4045106⟩,
  ⟨3778771,4045056⟩,
  ⟨3778717,4045005⟩,
  ⟨3778663,4044955⟩,
  ⟨3778608,4044905⟩,
  ⟨3778554,4044855⟩
]

theorem screenB546400Block09280_09312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09280 screenB546400Boundary09312 screenB546400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9280 screenB546400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09312_09344 : List CellEndpoint := [
  ⟨3778500,4044804⟩,
  ⟨3778446,4044754⟩,
  ⟨3778392,4044704⟩,
  ⟨3778338,4044653⟩,
  ⟨3778284,4044603⟩,
  ⟨3778230,4044553⟩,
  ⟨3778176,4044502⟩,
  ⟨3778122,4044452⟩,
  ⟨3778067,4044402⟩,
  ⟨3778013,4044352⟩,
  ⟨3777959,4044301⟩,
  ⟨3777905,4044251⟩,
  ⟨3777851,4044201⟩,
  ⟨3777797,4044150⟩,
  ⟨3777743,4044100⟩,
  ⟨3777689,4044050⟩,
  ⟨3777635,4044000⟩,
  ⟨3777581,4043949⟩,
  ⟨3777527,4043899⟩,
  ⟨3777473,4043849⟩,
  ⟨3777419,4043799⟩,
  ⟨3777365,4043749⟩,
  ⟨3777311,4043698⟩,
  ⟨3777257,4043648⟩,
  ⟨3777203,4043598⟩,
  ⟨3777149,4043548⟩,
  ⟨3777095,4043498⟩,
  ⟨3777041,4043447⟩,
  ⟨3776987,4043397⟩,
  ⟨3776933,4043347⟩,
  ⟨3776879,4043297⟩,
  ⟨3776825,4043247⟩
]

theorem screenB546400Block09312_09344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09312 screenB546400Boundary09344 screenB546400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9312 screenB546400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09344_09376 : List CellEndpoint := [
  ⟨3776771,4043196⟩,
  ⟨3776717,4043146⟩,
  ⟨3776663,4043096⟩,
  ⟨3776609,4043046⟩,
  ⟨3776555,4042996⟩,
  ⟨3776501,4042946⟩,
  ⟨3776447,4042896⟩,
  ⟨3776393,4042845⟩,
  ⟨3776339,4042795⟩,
  ⟨3776285,4042745⟩,
  ⟨3776232,4042695⟩,
  ⟨3776178,4042645⟩,
  ⟨3776124,4042595⟩,
  ⟨3776070,4042545⟩,
  ⟨3776016,4042495⟩,
  ⟨3775962,4042445⟩,
  ⟨3775908,4042394⟩,
  ⟨3775854,4042344⟩,
  ⟨3775800,4042294⟩,
  ⟨3775747,4042244⟩,
  ⟨3775693,4042194⟩,
  ⟨3775639,4042144⟩,
  ⟨3775585,4042094⟩,
  ⟨3775531,4042044⟩,
  ⟨3775477,4041994⟩,
  ⟨3775423,4041944⟩,
  ⟨3775370,4041894⟩,
  ⟨3775316,4041844⟩,
  ⟨3775262,4041794⟩,
  ⟨3775208,4041744⟩,
  ⟨3775154,4041694⟩,
  ⟨3775100,4041644⟩
]

theorem screenB546400Block09344_09376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09344 screenB546400Boundary09376 screenB546400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9344 screenB546400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09376_09408 : List CellEndpoint := [
  ⟨3775047,4041594⟩,
  ⟨3774993,4041544⟩,
  ⟨3774939,4041494⟩,
  ⟨3774885,4041444⟩,
  ⟨3774831,4041394⟩,
  ⟨3774778,4041344⟩,
  ⟨3774724,4041294⟩,
  ⟨3774670,4041244⟩,
  ⟨3774616,4041194⟩,
  ⟨3774563,4041144⟩,
  ⟨3774509,4041094⟩,
  ⟨3774455,4041044⟩,
  ⟨3774401,4040994⟩,
  ⟨3774348,4040944⟩,
  ⟨3774294,4040894⟩,
  ⟨3774240,4040844⟩,
  ⟨3774186,4040794⟩,
  ⟨3774133,4040744⟩,
  ⟨3774079,4040694⟩,
  ⟨3774025,4040644⟩,
  ⟨3773971,4040594⟩,
  ⟨3773918,4040544⟩,
  ⟨3773864,4040495⟩,
  ⟨3773810,4040445⟩,
  ⟨3773757,4040395⟩,
  ⟨3773703,4040345⟩,
  ⟨3773649,4040295⟩,
  ⟨3773595,4040245⟩,
  ⟨3773542,4040195⟩,
  ⟨3773488,4040145⟩,
  ⟨3773434,4040095⟩,
  ⟨3773381,4040046⟩
]

theorem screenB546400Block09376_09408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09376 screenB546400Boundary09408 screenB546400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9376 screenB546400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09408_09440 : List CellEndpoint := [
  ⟨3773327,4039996⟩,
  ⟨3773273,4039946⟩,
  ⟨3773220,4039896⟩,
  ⟨3773166,4039846⟩,
  ⟨3773112,4039796⟩,
  ⟨3773059,4039747⟩,
  ⟨3773005,4039697⟩,
  ⟨3772952,4039647⟩,
  ⟨3772898,4039597⟩,
  ⟨3772844,4039547⟩,
  ⟨3772791,4039497⟩,
  ⟨3772737,4039448⟩,
  ⟨3772683,4039398⟩,
  ⟨3772630,4039348⟩,
  ⟨3772576,4039298⟩,
  ⟨3772523,4039248⟩,
  ⟨3772469,4039199⟩,
  ⟨3772415,4039149⟩,
  ⟨3772362,4039099⟩,
  ⟨3772308,4039049⟩,
  ⟨3772255,4039000⟩,
  ⟨3772201,4038950⟩,
  ⟨3772148,4038900⟩,
  ⟨3772094,4038850⟩,
  ⟨3772041,4038800⟩,
  ⟨3771987,4038751⟩,
  ⟨3771933,4038701⟩,
  ⟨3771880,4038651⟩,
  ⟨3771826,4038602⟩,
  ⟨3771773,4038552⟩,
  ⟨3771719,4038502⟩,
  ⟨3771666,4038452⟩
]

theorem screenB546400Block09408_09440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09408 screenB546400Boundary09440 screenB546400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9408 screenB546400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09440_09472 : List CellEndpoint := [
  ⟨3771612,4038403⟩,
  ⟨3771559,4038353⟩,
  ⟨3771505,4038303⟩,
  ⟨3771452,4038254⟩,
  ⟨3771398,4038204⟩,
  ⟨3771345,4038154⟩,
  ⟨3771291,4038105⟩,
  ⟨3771238,4038055⟩,
  ⟨3771184,4038005⟩,
  ⟨3771131,4037956⟩,
  ⟨3771077,4037906⟩,
  ⟨3771024,4037856⟩,
  ⟨3770970,4037807⟩,
  ⟨3770917,4037757⟩,
  ⟨3770864,4037707⟩,
  ⟨3770810,4037658⟩,
  ⟨3770757,4037608⟩,
  ⟨3770703,4037558⟩,
  ⟨3770650,4037509⟩,
  ⟨3770596,4037459⟩,
  ⟨3770543,4037409⟩,
  ⟨3770490,4037360⟩,
  ⟨3770436,4037310⟩,
  ⟨3770383,4037261⟩,
  ⟨3770329,4037211⟩,
  ⟨3770276,4037161⟩,
  ⟨3770223,4037112⟩,
  ⟨3770169,4037062⟩,
  ⟨3770116,4037013⟩,
  ⟨3770062,4036963⟩,
  ⟨3770009,4036914⟩,
  ⟨3769956,4036864⟩
]

theorem screenB546400Block09440_09472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09440 screenB546400Boundary09472 screenB546400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9440 screenB546400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09472_09504 : List CellEndpoint := [
  ⟨3769902,4036814⟩,
  ⟨3769849,4036765⟩,
  ⟨3769796,4036715⟩,
  ⟨3769742,4036666⟩,
  ⟨3769689,4036616⟩,
  ⟨3769636,4036567⟩,
  ⟨3769582,4036517⟩,
  ⟨3769529,4036468⟩,
  ⟨3769476,4036418⟩,
  ⟨3769422,4036369⟩,
  ⟨3769369,4036319⟩,
  ⟨3769316,4036270⟩,
  ⟨3769262,4036220⟩,
  ⟨3769209,4036171⟩,
  ⟨3769156,4036121⟩,
  ⟨3769103,4036072⟩,
  ⟨3769049,4036022⟩,
  ⟨3768996,4035973⟩,
  ⟨3768943,4035923⟩,
  ⟨3768889,4035874⟩,
  ⟨3768836,4035824⟩,
  ⟨3768783,4035775⟩,
  ⟨3768730,4035725⟩,
  ⟨3768676,4035676⟩,
  ⟨3768623,4035626⟩,
  ⟨3768570,4035577⟩,
  ⟨3768517,4035528⟩,
  ⟨3768463,4035478⟩,
  ⟨3768410,4035429⟩,
  ⟨3768357,4035379⟩,
  ⟨3768304,4035330⟩,
  ⟨3768251,4035280⟩
]

theorem screenB546400Block09472_09504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09472 screenB546400Boundary09504 screenB546400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9472 screenB546400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09504_09536 : List CellEndpoint := [
  ⟨3768197,4035231⟩,
  ⟨3768144,4035182⟩,
  ⟨3768091,4035132⟩,
  ⟨3768038,4035083⟩,
  ⟨3767985,4035033⟩,
  ⟨3767931,4034984⟩,
  ⟨3767878,4034935⟩,
  ⟨3767825,4034885⟩,
  ⟨3767772,4034836⟩,
  ⟨3767719,4034787⟩,
  ⟨3767666,4034737⟩,
  ⟨3767612,4034688⟩,
  ⟨3767559,4034638⟩,
  ⟨3767506,4034589⟩,
  ⟨3767453,4034540⟩,
  ⟨3767400,4034490⟩,
  ⟨3767347,4034441⟩,
  ⟨3767293,4034392⟩,
  ⟨3767240,4034342⟩,
  ⟨3767187,4034293⟩,
  ⟨3767134,4034244⟩,
  ⟨3767081,4034194⟩,
  ⟨3767028,4034145⟩,
  ⟨3766975,4034096⟩,
  ⟨3766922,4034047⟩,
  ⟨3766869,4033997⟩,
  ⟨3766815,4033948⟩,
  ⟨3766762,4033899⟩,
  ⟨3766709,4033849⟩,
  ⟨3766656,4033800⟩,
  ⟨3766603,4033751⟩,
  ⟨3766550,4033702⟩
]

theorem screenB546400Block09504_09536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09504 screenB546400Boundary09536 screenB546400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9504 screenB546400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09536_09568 : List CellEndpoint := [
  ⟨3766497,4033652⟩,
  ⟨3766444,4033603⟩,
  ⟨3766391,4033554⟩,
  ⟨3766338,4033505⟩,
  ⟨3766285,4033455⟩,
  ⟨3766232,4033406⟩,
  ⟨3766179,4033357⟩,
  ⟨3766126,4033308⟩,
  ⟨3766073,4033258⟩,
  ⟨3766019,4033209⟩,
  ⟨3765966,4033160⟩,
  ⟨3765913,4033111⟩,
  ⟨3765860,4033062⟩,
  ⟨3765807,4033012⟩,
  ⟨3765754,4032963⟩,
  ⟨3765701,4032914⟩,
  ⟨3765648,4032865⟩,
  ⟨3765595,4032816⟩,
  ⟨3765542,4032766⟩,
  ⟨3765489,4032717⟩,
  ⟨3765436,4032668⟩,
  ⟨3765383,4032619⟩,
  ⟨3765330,4032570⟩,
  ⟨3765278,4032521⟩,
  ⟨3765225,4032471⟩,
  ⟨3765172,4032422⟩,
  ⟨3765119,4032373⟩,
  ⟨3765066,4032324⟩,
  ⟨3765013,4032275⟩,
  ⟨3764960,4032226⟩,
  ⟨3764907,4032177⟩,
  ⟨3764854,4032128⟩
]

theorem screenB546400Block09536_09568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09536 screenB546400Boundary09568 screenB546400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9536 screenB546400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09568_09600 : List CellEndpoint := [
  ⟨3764801,4032078⟩,
  ⟨3764748,4032029⟩,
  ⟨3764695,4031980⟩,
  ⟨3764642,4031931⟩,
  ⟨3764589,4031882⟩,
  ⟨3764536,4031833⟩,
  ⟨3764484,4031784⟩,
  ⟨3764431,4031735⟩,
  ⟨3764378,4031686⟩,
  ⟨3764325,4031637⟩,
  ⟨3764272,4031588⟩,
  ⟨3764219,4031538⟩,
  ⟨3764166,4031489⟩,
  ⟨3764113,4031440⟩,
  ⟨3764061,4031391⟩,
  ⟨3764008,4031342⟩,
  ⟨3763955,4031293⟩,
  ⟨3763902,4031244⟩,
  ⟨3763849,4031195⟩,
  ⟨3763796,4031146⟩,
  ⟨3763744,4031097⟩,
  ⟨3763691,4031048⟩,
  ⟨3763638,4030999⟩,
  ⟨3763585,4030950⟩,
  ⟨3763532,4030901⟩,
  ⟨3763479,4030852⟩,
  ⟨3763427,4030803⟩,
  ⟨3763374,4030754⟩,
  ⟨3763321,4030705⟩,
  ⟨3763268,4030656⟩,
  ⟨3763216,4030607⟩,
  ⟨3763163,4030558⟩
]

theorem screenB546400Block09568_09600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09568 screenB546400Boundary09600 screenB546400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9568 screenB546400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09600_09632 : List CellEndpoint := [
  ⟨3763110,4030509⟩,
  ⟨3763057,4030460⟩,
  ⟨3763004,4030411⟩,
  ⟨3762952,4030362⟩,
  ⟨3762899,4030313⟩,
  ⟨3762846,4030264⟩,
  ⟨3762793,4030215⟩,
  ⟨3762741,4030167⟩,
  ⟨3762688,4030118⟩,
  ⟨3762635,4030069⟩,
  ⟨3762583,4030020⟩,
  ⟨3762530,4029971⟩,
  ⟨3762477,4029922⟩,
  ⟨3762424,4029873⟩,
  ⟨3762372,4029824⟩,
  ⟨3762319,4029775⟩,
  ⟨3762266,4029726⟩,
  ⟨3762214,4029677⟩,
  ⟨3762161,4029629⟩,
  ⟨3762108,4029580⟩,
  ⟨3762056,4029531⟩,
  ⟨3762003,4029482⟩,
  ⟨3761950,4029433⟩,
  ⟨3761898,4029384⟩,
  ⟨3761845,4029335⟩,
  ⟨3761792,4029286⟩,
  ⟨3761740,4029238⟩,
  ⟨3761687,4029189⟩,
  ⟨3761634,4029140⟩,
  ⟨3761582,4029091⟩,
  ⟨3761529,4029042⟩,
  ⟨3761476,4028993⟩
]

theorem screenB546400Block09600_09632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09600 screenB546400Boundary09632 screenB546400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9600 screenB546400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09632_09664 : List CellEndpoint := [
  ⟨3761424,4028945⟩,
  ⟨3761371,4028896⟩,
  ⟨3761319,4028847⟩,
  ⟨3761266,4028798⟩,
  ⟨3761213,4028749⟩,
  ⟨3761161,4028701⟩,
  ⟨3761108,4028652⟩,
  ⟨3761056,4028603⟩,
  ⟨3761003,4028554⟩,
  ⟨3760950,4028505⟩,
  ⟨3760898,4028457⟩,
  ⟨3760845,4028408⟩,
  ⟨3760793,4028359⟩,
  ⟨3760740,4028310⟩,
  ⟨3760687,4028262⟩,
  ⟨3760635,4028213⟩,
  ⟨3760582,4028164⟩,
  ⟨3760530,4028115⟩,
  ⟨3760477,4028067⟩,
  ⟨3760425,4028018⟩,
  ⟨3760372,4027969⟩,
  ⟨3760320,4027920⟩,
  ⟨3760267,4027872⟩,
  ⟨3760214,4027823⟩,
  ⟨3760162,4027774⟩,
  ⟨3760109,4027726⟩,
  ⟨3760057,4027677⟩,
  ⟨3760004,4027628⟩,
  ⟨3759952,4027579⟩,
  ⟨3759899,4027531⟩,
  ⟨3759847,4027482⟩,
  ⟨3759794,4027433⟩
]

theorem screenB546400Block09632_09664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09632 screenB546400Boundary09664 screenB546400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9632 screenB546400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09664_09696 : List CellEndpoint := [
  ⟨3759742,4027385⟩,
  ⟨3759689,4027336⟩,
  ⟨3759637,4027287⟩,
  ⟨3759584,4027239⟩,
  ⟨3759532,4027190⟩,
  ⟨3759479,4027141⟩,
  ⟨3759427,4027093⟩,
  ⟨3759375,4027044⟩,
  ⟨3759322,4026995⟩,
  ⟨3759270,4026947⟩,
  ⟨3759217,4026898⟩,
  ⟨3759165,4026850⟩,
  ⟨3759112,4026801⟩,
  ⟨3759060,4026752⟩,
  ⟨3759007,4026704⟩,
  ⟨3758955,4026655⟩,
  ⟨3758903,4026606⟩,
  ⟨3758850,4026558⟩,
  ⟨3758798,4026509⟩,
  ⟨3758745,4026461⟩,
  ⟨3758693,4026412⟩,
  ⟨3758641,4026364⟩,
  ⟨3758588,4026315⟩,
  ⟨3758536,4026266⟩,
  ⟨3758483,4026218⟩,
  ⟨3758431,4026169⟩,
  ⟨3758379,4026121⟩,
  ⟨3758326,4026072⟩,
  ⟨3758274,4026024⟩,
  ⟨3758222,4025975⟩,
  ⟨3758169,4025926⟩,
  ⟨3758117,4025878⟩
]

theorem screenB546400Block09664_09696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09664 screenB546400Boundary09696 screenB546400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9664 screenB546400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09696_09728 : List CellEndpoint := [
  ⟨3758064,4025829⟩,
  ⟨3758012,4025781⟩,
  ⟨3757960,4025732⟩,
  ⟨3757907,4025684⟩,
  ⟨3757855,4025635⟩,
  ⟨3757803,4025587⟩,
  ⟨3757750,4025538⟩,
  ⟨3757698,4025490⟩,
  ⟨3757646,4025441⟩,
  ⟨3757594,4025393⟩,
  ⟨3757541,4025344⟩,
  ⟨3757489,4025296⟩,
  ⟨3757437,4025247⟩,
  ⟨3757384,4025199⟩,
  ⟨3757332,4025150⟩,
  ⟨3757280,4025102⟩,
  ⟨3757228,4025053⟩,
  ⟨3757175,4025005⟩,
  ⟨3757123,4024957⟩,
  ⟨3757071,4024908⟩,
  ⟨3757019,4024860⟩,
  ⟨3756966,4024811⟩,
  ⟨3756914,4024763⟩,
  ⟨3756862,4024714⟩,
  ⟨3756810,4024666⟩,
  ⟨3756757,4024617⟩,
  ⟨3756705,4024569⟩,
  ⟨3756653,4024521⟩,
  ⟨3756601,4024472⟩,
  ⟨3756548,4024424⟩,
  ⟨3756496,4024375⟩,
  ⟨3756444,4024327⟩
]

theorem screenB546400Block09696_09728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09696 screenB546400Boundary09728 screenB546400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9696 screenB546400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09728_09760 : List CellEndpoint := [
  ⟨3756392,4024279⟩,
  ⟨3756340,4024230⟩,
  ⟨3756287,4024182⟩,
  ⟨3756235,4024134⟩,
  ⟨3756183,4024085⟩,
  ⟨3756131,4024037⟩,
  ⟨3756079,4023988⟩,
  ⟨3756027,4023940⟩,
  ⟨3755974,4023892⟩,
  ⟨3755922,4023843⟩,
  ⟨3755870,4023795⟩,
  ⟨3755818,4023747⟩,
  ⟨3755766,4023698⟩,
  ⟨3755714,4023650⟩,
  ⟨3755662,4023602⟩,
  ⟨3755609,4023553⟩,
  ⟨3755557,4023505⟩,
  ⟨3755505,4023457⟩,
  ⟨3755453,4023408⟩,
  ⟨3755401,4023360⟩,
  ⟨3755349,4023312⟩,
  ⟨3755297,4023263⟩,
  ⟨3755245,4023215⟩,
  ⟨3755193,4023167⟩,
  ⟨3755140,4023119⟩,
  ⟨3755088,4023070⟩,
  ⟨3755036,4023022⟩,
  ⟨3754984,4022974⟩,
  ⟨3754932,4022926⟩,
  ⟨3754880,4022877⟩,
  ⟨3754828,4022829⟩,
  ⟨3754776,4022781⟩
]

theorem screenB546400Block09728_09760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09728 screenB546400Boundary09760 screenB546400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9728 screenB546400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09760_09792 : List CellEndpoint := [
  ⟨3754724,4022732⟩,
  ⟨3754672,4022684⟩,
  ⟨3754620,4022636⟩,
  ⟨3754568,4022588⟩,
  ⟨3754516,4022540⟩,
  ⟨3754464,4022491⟩,
  ⟨3754412,4022443⟩,
  ⟨3754359,4022395⟩,
  ⟨3754307,4022347⟩,
  ⟨3754255,4022298⟩,
  ⟨3754203,4022250⟩,
  ⟨3754151,4022202⟩,
  ⟨3754099,4022154⟩,
  ⟨3754047,4022106⟩,
  ⟨3753995,4022057⟩,
  ⟨3753943,4022009⟩,
  ⟨3753891,4021961⟩,
  ⟨3753839,4021913⟩,
  ⟨3753787,4021865⟩,
  ⟨3753735,4021817⟩,
  ⟨3753683,4021768⟩,
  ⟨3753631,4021720⟩,
  ⟨3753579,4021672⟩,
  ⟨3753527,4021624⟩,
  ⟨3753476,4021576⟩,
  ⟨3753424,4021528⟩,
  ⟨3753372,4021480⟩,
  ⟨3753320,4021431⟩,
  ⟨3753268,4021383⟩,
  ⟨3753216,4021335⟩,
  ⟨3753164,4021287⟩,
  ⟨3753112,4021239⟩
]

theorem screenB546400Block09760_09792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09760 screenB546400Boundary09792 screenB546400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9760 screenB546400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09792_09824 : List CellEndpoint := [
  ⟨3753060,4021191⟩,
  ⟨3753008,4021143⟩,
  ⟨3752956,4021095⟩,
  ⟨3752904,4021047⟩,
  ⟨3752852,4020998⟩,
  ⟨3752800,4020950⟩,
  ⟨3752748,4020902⟩,
  ⟨3752697,4020854⟩,
  ⟨3752645,4020806⟩,
  ⟨3752593,4020758⟩,
  ⟨3752541,4020710⟩,
  ⟨3752489,4020662⟩,
  ⟨3752437,4020614⟩,
  ⟨3752385,4020566⟩,
  ⟨3752333,4020518⟩,
  ⟨3752282,4020470⟩,
  ⟨3752230,4020422⟩,
  ⟨3752178,4020374⟩,
  ⟨3752126,4020326⟩,
  ⟨3752074,4020278⟩,
  ⟨3752022,4020230⟩,
  ⟨3751970,4020182⟩,
  ⟨3751919,4020134⟩,
  ⟨3751867,4020086⟩,
  ⟨3751815,4020038⟩,
  ⟨3751763,4019990⟩,
  ⟨3751711,4019942⟩,
  ⟨3751660,4019894⟩,
  ⟨3751608,4019846⟩,
  ⟨3751556,4019798⟩,
  ⟨3751504,4019750⟩,
  ⟨3751452,4019702⟩
]

theorem screenB546400Block09792_09824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09792 screenB546400Boundary09824 screenB546400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9792 screenB546400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09824_09856 : List CellEndpoint := [
  ⟨3751401,4019654⟩,
  ⟨3751349,4019606⟩,
  ⟨3751297,4019558⟩,
  ⟨3751245,4019510⟩,
  ⟨3751194,4019462⟩,
  ⟨3751142,4019414⟩,
  ⟨3751090,4019366⟩,
  ⟨3751038,4019318⟩,
  ⟨3750986,4019270⟩,
  ⟨3750935,4019222⟩,
  ⟨3750883,4019174⟩,
  ⟨3750831,4019126⟩,
  ⟨3750780,4019078⟩,
  ⟨3750728,4019031⟩,
  ⟨3750676,4018983⟩,
  ⟨3750624,4018935⟩,
  ⟨3750573,4018887⟩,
  ⟨3750521,4018839⟩,
  ⟨3750469,4018791⟩,
  ⟨3750418,4018743⟩,
  ⟨3750366,4018695⟩,
  ⟨3750314,4018647⟩,
  ⟨3750262,4018600⟩,
  ⟨3750211,4018552⟩,
  ⟨3750159,4018504⟩,
  ⟨3750107,4018456⟩,
  ⟨3750056,4018408⟩,
  ⟨3750004,4018360⟩,
  ⟨3749952,4018312⟩,
  ⟨3749901,4018265⟩,
  ⟨3749849,4018217⟩,
  ⟨3749798,4018169⟩
]

theorem screenB546400Block09824_09856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09824 screenB546400Boundary09856 screenB546400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9824 screenB546400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09856_09888 : List CellEndpoint := [
  ⟨3749746,4018121⟩,
  ⟨3749694,4018073⟩,
  ⟨3749643,4018025⟩,
  ⟨3749591,4017978⟩,
  ⟨3749539,4017930⟩,
  ⟨3749488,4017882⟩,
  ⟨3749436,4017834⟩,
  ⟨3749385,4017786⟩,
  ⟨3749333,4017739⟩,
  ⟨3749281,4017691⟩,
  ⟨3749230,4017643⟩,
  ⟨3749178,4017595⟩,
  ⟨3749127,4017547⟩,
  ⟨3749075,4017500⟩,
  ⟨3749023,4017452⟩,
  ⟨3748972,4017404⟩,
  ⟨3748920,4017356⟩,
  ⟨3748869,4017309⟩,
  ⟨3748817,4017261⟩,
  ⟨3748766,4017213⟩,
  ⟨3748714,4017165⟩,
  ⟨3748662,4017118⟩,
  ⟨3748611,4017070⟩,
  ⟨3748559,4017022⟩,
  ⟨3748508,4016974⟩,
  ⟨3748456,4016927⟩,
  ⟨3748405,4016879⟩,
  ⟨3748353,4016831⟩,
  ⟨3748302,4016784⟩,
  ⟨3748250,4016736⟩,
  ⟨3748199,4016688⟩,
  ⟨3748147,4016640⟩
]

theorem screenB546400Block09856_09888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09856 screenB546400Boundary09888 screenB546400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9856 screenB546400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09888_09920 : List CellEndpoint := [
  ⟨3748096,4016593⟩,
  ⟨3748044,4016545⟩,
  ⟨3747992,4016497⟩,
  ⟨3747941,4016450⟩,
  ⟨3747889,4016402⟩,
  ⟨3747838,4016354⟩,
  ⟨3747787,4016307⟩,
  ⟨3747735,4016259⟩,
  ⟨3747684,4016211⟩,
  ⟨3747632,4016164⟩,
  ⟨3747581,4016116⟩,
  ⟨3747529,4016069⟩,
  ⟨3747478,4016021⟩,
  ⟨3747426,4015973⟩,
  ⟨3747375,4015926⟩,
  ⟨3747323,4015878⟩,
  ⟨3747272,4015830⟩,
  ⟨3747220,4015783⟩,
  ⟨3747169,4015735⟩,
  ⟨3747118,4015688⟩,
  ⟨3747066,4015640⟩,
  ⟨3747015,4015592⟩,
  ⟨3746963,4015545⟩,
  ⟨3746912,4015497⟩,
  ⟨3746860,4015450⟩,
  ⟨3746809,4015402⟩,
  ⟨3746758,4015354⟩,
  ⟨3746706,4015307⟩,
  ⟨3746655,4015259⟩,
  ⟨3746603,4015212⟩,
  ⟨3746552,4015164⟩,
  ⟨3746501,4015117⟩
]

theorem screenB546400Block09888_09920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09888 screenB546400Boundary09920 screenB546400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9888 screenB546400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09920_09952 : List CellEndpoint := [
  ⟨3746449,4015069⟩,
  ⟨3746398,4015021⟩,
  ⟨3746347,4014974⟩,
  ⟨3746295,4014926⟩,
  ⟨3746244,4014879⟩,
  ⟨3746193,4014831⟩,
  ⟨3746141,4014784⟩,
  ⟨3746090,4014736⟩,
  ⟨3746039,4014689⟩,
  ⟨3745987,4014641⟩,
  ⟨3745936,4014594⟩,
  ⟨3745884,4014546⟩,
  ⟨3745833,4014499⟩,
  ⟨3745782,4014451⟩,
  ⟨3745731,4014404⟩,
  ⟨3745679,4014356⟩,
  ⟨3745628,4014309⟩,
  ⟨3745577,4014261⟩,
  ⟨3745525,4014214⟩,
  ⟨3745474,4014166⟩,
  ⟨3745423,4014119⟩,
  ⟨3745371,4014071⟩,
  ⟨3745320,4014024⟩,
  ⟨3745269,4013976⟩,
  ⟨3745218,4013929⟩,
  ⟨3745166,4013882⟩,
  ⟨3745115,4013834⟩,
  ⟨3745064,4013787⟩,
  ⟨3745013,4013739⟩,
  ⟨3744961,4013692⟩,
  ⟨3744910,4013644⟩,
  ⟨3744859,4013597⟩
]

theorem screenB546400Block09920_09952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09920 screenB546400Boundary09952 screenB546400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9920 screenB546400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09952_09984 : List CellEndpoint := [
  ⟨3744808,4013550⟩,
  ⟨3744756,4013502⟩,
  ⟨3744705,4013455⟩,
  ⟨3744654,4013407⟩,
  ⟨3744603,4013360⟩,
  ⟨3744551,4013313⟩,
  ⟨3744500,4013265⟩,
  ⟨3744449,4013218⟩,
  ⟨3744398,4013170⟩,
  ⟨3744347,4013123⟩,
  ⟨3744295,4013076⟩,
  ⟨3744244,4013028⟩,
  ⟨3744193,4012981⟩,
  ⟨3744142,4012934⟩,
  ⟨3744091,4012886⟩,
  ⟨3744040,4012839⟩,
  ⟨3743988,4012791⟩,
  ⟨3743937,4012744⟩,
  ⟨3743886,4012697⟩,
  ⟨3743835,4012649⟩,
  ⟨3743784,4012602⟩,
  ⟨3743733,4012555⟩,
  ⟨3743681,4012507⟩,
  ⟨3743630,4012460⟩,
  ⟨3743579,4012413⟩,
  ⟨3743528,4012366⟩,
  ⟨3743477,4012318⟩,
  ⟨3743426,4012271⟩,
  ⟨3743375,4012224⟩,
  ⟨3743324,4012176⟩,
  ⟨3743272,4012129⟩,
  ⟨3743221,4012082⟩
]

theorem screenB546400Block09952_09984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09952 screenB546400Boundary09984 screenB546400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9952 screenB546400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09984_10016 : List CellEndpoint := [
  ⟨3743170,4012035⟩,
  ⟨3743119,4011987⟩,
  ⟨3743068,4011940⟩,
  ⟨3743017,4011893⟩,
  ⟨3742966,4011845⟩,
  ⟨3742915,4011798⟩,
  ⟨3742864,4011751⟩,
  ⟨3742813,4011704⟩,
  ⟨3742762,4011656⟩,
  ⟨3742710,4011609⟩,
  ⟨3742659,4011562⟩,
  ⟨3742608,4011515⟩,
  ⟨3742557,4011467⟩,
  ⟨3742506,4011420⟩,
  ⟨3742455,4011373⟩,
  ⟨3742404,4011326⟩,
  ⟨3742353,4011279⟩,
  ⟨3742302,4011231⟩,
  ⟨3742251,4011184⟩,
  ⟨3742200,4011137⟩,
  ⟨3742149,4011090⟩,
  ⟨3742098,4011043⟩,
  ⟨3742047,4010995⟩,
  ⟨3741996,4010948⟩,
  ⟨3741945,4010901⟩,
  ⟨3741894,4010854⟩,
  ⟨3741843,4010807⟩,
  ⟨3741792,4010760⟩,
  ⟨3741741,4010712⟩,
  ⟨3741690,4010665⟩,
  ⟨3741639,4010618⟩,
  ⟨3741588,4010571⟩
]

theorem screenB546400Block09984_10016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09984 screenB546400Boundary10016 screenB546400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9984 screenB546400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10016_10048 : List CellEndpoint := [
  ⟨3741537,4010524⟩,
  ⟨3741486,4010477⟩,
  ⟨3741435,4010429⟩,
  ⟨3741384,4010382⟩,
  ⟨3741333,4010335⟩,
  ⟨3741282,4010288⟩,
  ⟨3741231,4010241⟩,
  ⟨3741180,4010194⟩,
  ⟨3741129,4010147⟩,
  ⟨3741078,4010100⟩,
  ⟨3741027,4010053⟩,
  ⟨3740977,4010005⟩,
  ⟨3740926,4009958⟩,
  ⟨3740875,4009911⟩,
  ⟨3740824,4009864⟩,
  ⟨3740773,4009817⟩,
  ⟨3740722,4009770⟩,
  ⟨3740671,4009723⟩,
  ⟨3740620,4009676⟩,
  ⟨3740569,4009629⟩,
  ⟨3740518,4009582⟩,
  ⟨3740468,4009535⟩,
  ⟨3740417,4009488⟩,
  ⟨3740366,4009441⟩,
  ⟨3740315,4009394⟩,
  ⟨3740264,4009347⟩,
  ⟨3740213,4009299⟩,
  ⟨3740162,4009252⟩,
  ⟨3740111,4009205⟩,
  ⟨3740061,4009158⟩,
  ⟨3740010,4009111⟩,
  ⟨3739959,4009064⟩
]

theorem screenB546400Block10016_10048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10016 screenB546400Boundary10048 screenB546400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10016 screenB546400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10048_10080 : List CellEndpoint := [
  ⟨3739908,4009017⟩,
  ⟨3739857,4008970⟩,
  ⟨3739806,4008923⟩,
  ⟨3739756,4008876⟩,
  ⟨3739705,4008829⟩,
  ⟨3739654,4008782⟩,
  ⟨3739603,4008735⟩,
  ⟨3739552,4008688⟩,
  ⟨3739502,4008641⟩,
  ⟨3739451,4008594⟩,
  ⟨3739400,4008547⟩,
  ⟨3739349,4008500⟩,
  ⟨3739298,4008454⟩,
  ⟨3739248,4008407⟩,
  ⟨3739197,4008360⟩,
  ⟨3739146,4008313⟩,
  ⟨3739095,4008266⟩,
  ⟨3739045,4008219⟩,
  ⟨3738994,4008172⟩,
  ⟨3738943,4008125⟩,
  ⟨3738892,4008078⟩,
  ⟨3738842,4008031⟩,
  ⟨3738791,4007984⟩,
  ⟨3738740,4007937⟩,
  ⟨3738689,4007890⟩,
  ⟨3738639,4007843⟩,
  ⟨3738588,4007797⟩,
  ⟨3738537,4007750⟩,
  ⟨3738486,4007703⟩,
  ⟨3738436,4007656⟩,
  ⟨3738385,4007609⟩,
  ⟨3738334,4007562⟩
]

theorem screenB546400Block10048_10080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10048 screenB546400Boundary10080 screenB546400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10048 screenB546400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10080_10112 : List CellEndpoint := [
  ⟨3738284,4007515⟩,
  ⟨3738233,4007468⟩,
  ⟨3738182,4007421⟩,
  ⟨3738131,4007375⟩,
  ⟨3738081,4007328⟩,
  ⟨3738030,4007281⟩,
  ⟨3737979,4007234⟩,
  ⟨3737929,4007187⟩,
  ⟨3737878,4007140⟩,
  ⟨3737827,4007093⟩,
  ⟨3737777,4007047⟩,
  ⟨3737726,4007000⟩,
  ⟨3737675,4006953⟩,
  ⟨3737625,4006906⟩,
  ⟨3737574,4006859⟩,
  ⟨3737523,4006813⟩,
  ⟨3737473,4006766⟩,
  ⟨3737422,4006719⟩,
  ⟨3737372,4006672⟩,
  ⟨3737321,4006625⟩,
  ⟨3737270,4006579⟩,
  ⟨3737220,4006532⟩,
  ⟨3737169,4006485⟩,
  ⟨3737118,4006438⟩,
  ⟨3737068,4006391⟩,
  ⟨3737017,4006345⟩,
  ⟨3736967,4006298⟩,
  ⟨3736916,4006251⟩,
  ⟨3736865,4006204⟩,
  ⟨3736815,4006158⟩,
  ⟨3736764,4006111⟩,
  ⟨3736714,4006064⟩
]

theorem screenB546400Block10080_10112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10080 screenB546400Boundary10112 screenB546400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10080 screenB546400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10112_10144 : List CellEndpoint := [
  ⟨3736663,4006017⟩,
  ⟨3736612,4005971⟩,
  ⟨3736562,4005924⟩,
  ⟨3736511,4005877⟩,
  ⟨3736461,4005830⟩,
  ⟨3736410,4005784⟩,
  ⟨3736360,4005737⟩,
  ⟨3736309,4005690⟩,
  ⟨3736259,4005644⟩,
  ⟨3736208,4005597⟩,
  ⟨3736157,4005550⟩,
  ⟨3736107,4005503⟩,
  ⟨3736056,4005457⟩,
  ⟨3736006,4005410⟩,
  ⟨3735955,4005363⟩,
  ⟨3735905,4005317⟩,
  ⟨3735854,4005270⟩,
  ⟨3735804,4005223⟩,
  ⟨3735753,4005177⟩,
  ⟨3735703,4005130⟩,
  ⟨3735652,4005083⟩,
  ⟨3735602,4005037⟩,
  ⟨3735551,4004990⟩,
  ⟨3735501,4004943⟩,
  ⟨3735450,4004897⟩,
  ⟨3735400,4004850⟩,
  ⟨3735349,4004803⟩,
  ⟨3735299,4004757⟩,
  ⟨3735248,4004710⟩,
  ⟨3735198,4004664⟩,
  ⟨3735148,4004617⟩,
  ⟨3735097,4004570⟩
]

theorem screenB546400Block10112_10144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10112 screenB546400Boundary10144 screenB546400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10112 screenB546400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10144_10176 : List CellEndpoint := [
  ⟨3735047,4004524⟩,
  ⟨3734996,4004477⟩,
  ⟨3734946,4004430⟩,
  ⟨3734895,4004384⟩,
  ⟨3734845,4004337⟩,
  ⟨3734794,4004291⟩,
  ⟨3734744,4004244⟩,
  ⟨3734694,4004197⟩,
  ⟨3734643,4004151⟩,
  ⟨3734593,4004104⟩,
  ⟨3734542,4004058⟩,
  ⟨3734492,4004011⟩,
  ⟨3734442,4003965⟩,
  ⟨3734391,4003918⟩,
  ⟨3734341,4003871⟩,
  ⟨3734290,4003825⟩,
  ⟨3734240,4003778⟩,
  ⟨3734190,4003732⟩,
  ⟨3734139,4003685⟩,
  ⟨3734089,4003639⟩,
  ⟨3734039,4003592⟩,
  ⟨3733988,4003546⟩,
  ⟨3733938,4003499⟩,
  ⟨3733887,4003453⟩,
  ⟨3733837,4003406⟩,
  ⟨3733787,4003360⟩,
  ⟨3733736,4003313⟩,
  ⟨3733686,4003267⟩,
  ⟨3733636,4003220⟩,
  ⟨3733585,4003174⟩,
  ⟨3733535,4003127⟩,
  ⟨3733485,4003081⟩
]

theorem screenB546400Block10144_10176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10144 screenB546400Boundary10176 screenB546400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10144 screenB546400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10176_10208 : List CellEndpoint := [
  ⟨3733435,4003034⟩,
  ⟨3733384,4002988⟩,
  ⟨3733334,4002941⟩,
  ⟨3733284,4002895⟩,
  ⟨3733233,4002848⟩,
  ⟨3733183,4002802⟩,
  ⟨3733133,4002755⟩,
  ⟨3733082,4002709⟩,
  ⟨3733032,4002662⟩,
  ⟨3732982,4002616⟩,
  ⟨3732932,4002570⟩,
  ⟨3732881,4002523⟩,
  ⟨3732831,4002477⟩,
  ⟨3732781,4002430⟩,
  ⟨3732731,4002384⟩,
  ⟨3732680,4002337⟩,
  ⟨3732630,4002291⟩,
  ⟨3732580,4002245⟩,
  ⟨3732530,4002198⟩,
  ⟨3732479,4002152⟩,
  ⟨3732429,4002105⟩,
  ⟨3732379,4002059⟩,
  ⟨3732329,4002013⟩,
  ⟨3732278,4001966⟩,
  ⟨3732228,4001920⟩,
  ⟨3732178,4001873⟩,
  ⟨3732128,4001827⟩,
  ⟨3732078,4001781⟩,
  ⟨3732027,4001734⟩,
  ⟨3731977,4001688⟩,
  ⟨3731927,4001642⟩,
  ⟨3731877,4001595⟩
]

theorem screenB546400Block10176_10208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10176 screenB546400Boundary10208 screenB546400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10176 screenB546400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10208_10240 : List CellEndpoint := [
  ⟨3731827,4001549⟩,
  ⟨3731776,4001503⟩,
  ⟨3731726,4001456⟩,
  ⟨3731676,4001410⟩,
  ⟨3731626,4001364⟩,
  ⟨3731576,4001317⟩,
  ⟨3731526,4001271⟩,
  ⟨3731475,4001225⟩,
  ⟨3731425,4001178⟩,
  ⟨3731375,4001132⟩,
  ⟨3731325,4001086⟩,
  ⟨3731275,4001039⟩,
  ⟨3731225,4000993⟩,
  ⟨3731175,4000947⟩,
  ⟨3731124,4000900⟩,
  ⟨3731074,4000854⟩,
  ⟨3731024,4000808⟩,
  ⟨3730974,4000762⟩,
  ⟨3730924,4000715⟩,
  ⟨3730874,4000669⟩,
  ⟨3730824,4000623⟩,
  ⟨3730774,4000576⟩,
  ⟨3730723,4000530⟩,
  ⟨3730673,4000484⟩,
  ⟨3730623,4000438⟩,
  ⟨3730573,4000391⟩,
  ⟨3730523,4000345⟩,
  ⟨3730473,4000299⟩,
  ⟨3730423,4000253⟩,
  ⟨3730373,4000206⟩,
  ⟨3730323,4000160⟩,
  ⟨3730273,4000114⟩
]

theorem screenB546400Block10208_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10208 screenB546400Boundary10240 screenB546400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10208 screenB546400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09216_09280 : List CellEndpoint := screenB546400Rows09216_09248++screenB546400Rows09248_09280
theorem screenB546400Block09216_09280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary09280 screenB546400Rows09216_09280 :=
  screenB546400Block09216_09248.append screenB546400Block09248_09280

def screenB546400Rows09280_09344 : List CellEndpoint := screenB546400Rows09280_09312++screenB546400Rows09312_09344
theorem screenB546400Block09280_09344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09280 screenB546400Boundary09344 screenB546400Rows09280_09344 :=
  screenB546400Block09280_09312.append screenB546400Block09312_09344

def screenB546400Rows09216_09344 : List CellEndpoint := screenB546400Rows09216_09280++screenB546400Rows09280_09344
theorem screenB546400Block09216_09344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary09344 screenB546400Rows09216_09344 :=
  screenB546400Block09216_09280.append screenB546400Block09280_09344

def screenB546400Rows09344_09408 : List CellEndpoint := screenB546400Rows09344_09376++screenB546400Rows09376_09408
theorem screenB546400Block09344_09408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09344 screenB546400Boundary09408 screenB546400Rows09344_09408 :=
  screenB546400Block09344_09376.append screenB546400Block09376_09408

def screenB546400Rows09408_09472 : List CellEndpoint := screenB546400Rows09408_09440++screenB546400Rows09440_09472
theorem screenB546400Block09408_09472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09408 screenB546400Boundary09472 screenB546400Rows09408_09472 :=
  screenB546400Block09408_09440.append screenB546400Block09440_09472

def screenB546400Rows09344_09472 : List CellEndpoint := screenB546400Rows09344_09408++screenB546400Rows09408_09472
theorem screenB546400Block09344_09472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09344 screenB546400Boundary09472 screenB546400Rows09344_09472 :=
  screenB546400Block09344_09408.append screenB546400Block09408_09472

def screenB546400Rows09216_09472 : List CellEndpoint := screenB546400Rows09216_09344++screenB546400Rows09344_09472
theorem screenB546400Block09216_09472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary09472 screenB546400Rows09216_09472 :=
  screenB546400Block09216_09344.append screenB546400Block09344_09472

def screenB546400Rows09472_09536 : List CellEndpoint := screenB546400Rows09472_09504++screenB546400Rows09504_09536
theorem screenB546400Block09472_09536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09472 screenB546400Boundary09536 screenB546400Rows09472_09536 :=
  screenB546400Block09472_09504.append screenB546400Block09504_09536

def screenB546400Rows09536_09600 : List CellEndpoint := screenB546400Rows09536_09568++screenB546400Rows09568_09600
theorem screenB546400Block09536_09600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09536 screenB546400Boundary09600 screenB546400Rows09536_09600 :=
  screenB546400Block09536_09568.append screenB546400Block09568_09600

def screenB546400Rows09472_09600 : List CellEndpoint := screenB546400Rows09472_09536++screenB546400Rows09536_09600
theorem screenB546400Block09472_09600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09472 screenB546400Boundary09600 screenB546400Rows09472_09600 :=
  screenB546400Block09472_09536.append screenB546400Block09536_09600

def screenB546400Rows09600_09664 : List CellEndpoint := screenB546400Rows09600_09632++screenB546400Rows09632_09664
theorem screenB546400Block09600_09664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09600 screenB546400Boundary09664 screenB546400Rows09600_09664 :=
  screenB546400Block09600_09632.append screenB546400Block09632_09664

def screenB546400Rows09664_09728 : List CellEndpoint := screenB546400Rows09664_09696++screenB546400Rows09696_09728
theorem screenB546400Block09664_09728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09664 screenB546400Boundary09728 screenB546400Rows09664_09728 :=
  screenB546400Block09664_09696.append screenB546400Block09696_09728

def screenB546400Rows09600_09728 : List CellEndpoint := screenB546400Rows09600_09664++screenB546400Rows09664_09728
theorem screenB546400Block09600_09728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09600 screenB546400Boundary09728 screenB546400Rows09600_09728 :=
  screenB546400Block09600_09664.append screenB546400Block09664_09728

def screenB546400Rows09472_09728 : List CellEndpoint := screenB546400Rows09472_09600++screenB546400Rows09600_09728
theorem screenB546400Block09472_09728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09472 screenB546400Boundary09728 screenB546400Rows09472_09728 :=
  screenB546400Block09472_09600.append screenB546400Block09600_09728

def screenB546400Rows09216_09728 : List CellEndpoint := screenB546400Rows09216_09472++screenB546400Rows09472_09728
theorem screenB546400Block09216_09728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary09728 screenB546400Rows09216_09728 :=
  screenB546400Block09216_09472.append screenB546400Block09472_09728

def screenB546400Rows09728_09792 : List CellEndpoint := screenB546400Rows09728_09760++screenB546400Rows09760_09792
theorem screenB546400Block09728_09792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09728 screenB546400Boundary09792 screenB546400Rows09728_09792 :=
  screenB546400Block09728_09760.append screenB546400Block09760_09792

def screenB546400Rows09792_09856 : List CellEndpoint := screenB546400Rows09792_09824++screenB546400Rows09824_09856
theorem screenB546400Block09792_09856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09792 screenB546400Boundary09856 screenB546400Rows09792_09856 :=
  screenB546400Block09792_09824.append screenB546400Block09824_09856

def screenB546400Rows09728_09856 : List CellEndpoint := screenB546400Rows09728_09792++screenB546400Rows09792_09856
theorem screenB546400Block09728_09856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09728 screenB546400Boundary09856 screenB546400Rows09728_09856 :=
  screenB546400Block09728_09792.append screenB546400Block09792_09856

def screenB546400Rows09856_09920 : List CellEndpoint := screenB546400Rows09856_09888++screenB546400Rows09888_09920
theorem screenB546400Block09856_09920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09856 screenB546400Boundary09920 screenB546400Rows09856_09920 :=
  screenB546400Block09856_09888.append screenB546400Block09888_09920

def screenB546400Rows09920_09984 : List CellEndpoint := screenB546400Rows09920_09952++screenB546400Rows09952_09984
theorem screenB546400Block09920_09984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09920 screenB546400Boundary09984 screenB546400Rows09920_09984 :=
  screenB546400Block09920_09952.append screenB546400Block09952_09984

def screenB546400Rows09856_09984 : List CellEndpoint := screenB546400Rows09856_09920++screenB546400Rows09920_09984
theorem screenB546400Block09856_09984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09856 screenB546400Boundary09984 screenB546400Rows09856_09984 :=
  screenB546400Block09856_09920.append screenB546400Block09920_09984

def screenB546400Rows09728_09984 : List CellEndpoint := screenB546400Rows09728_09856++screenB546400Rows09856_09984
theorem screenB546400Block09728_09984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09728 screenB546400Boundary09984 screenB546400Rows09728_09984 :=
  screenB546400Block09728_09856.append screenB546400Block09856_09984

def screenB546400Rows09984_10048 : List CellEndpoint := screenB546400Rows09984_10016++screenB546400Rows10016_10048
theorem screenB546400Block09984_10048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09984 screenB546400Boundary10048 screenB546400Rows09984_10048 :=
  screenB546400Block09984_10016.append screenB546400Block10016_10048

def screenB546400Rows10048_10112 : List CellEndpoint := screenB546400Rows10048_10080++screenB546400Rows10080_10112
theorem screenB546400Block10048_10112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10048 screenB546400Boundary10112 screenB546400Rows10048_10112 :=
  screenB546400Block10048_10080.append screenB546400Block10080_10112

def screenB546400Rows09984_10112 : List CellEndpoint := screenB546400Rows09984_10048++screenB546400Rows10048_10112
theorem screenB546400Block09984_10112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09984 screenB546400Boundary10112 screenB546400Rows09984_10112 :=
  screenB546400Block09984_10048.append screenB546400Block10048_10112

def screenB546400Rows10112_10176 : List CellEndpoint := screenB546400Rows10112_10144++screenB546400Rows10144_10176
theorem screenB546400Block10112_10176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10112 screenB546400Boundary10176 screenB546400Rows10112_10176 :=
  screenB546400Block10112_10144.append screenB546400Block10144_10176

def screenB546400Rows10176_10240 : List CellEndpoint := screenB546400Rows10176_10208++screenB546400Rows10208_10240
theorem screenB546400Block10176_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10176 screenB546400Boundary10240 screenB546400Rows10176_10240 :=
  screenB546400Block10176_10208.append screenB546400Block10208_10240

def screenB546400Rows10112_10240 : List CellEndpoint := screenB546400Rows10112_10176++screenB546400Rows10176_10240
theorem screenB546400Block10112_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10112 screenB546400Boundary10240 screenB546400Rows10112_10240 :=
  screenB546400Block10112_10176.append screenB546400Block10176_10240

def screenB546400Rows09984_10240 : List CellEndpoint := screenB546400Rows09984_10112++screenB546400Rows10112_10240
theorem screenB546400Block09984_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09984 screenB546400Boundary10240 screenB546400Rows09984_10240 :=
  screenB546400Block09984_10112.append screenB546400Block10112_10240

def screenB546400Rows09728_10240 : List CellEndpoint := screenB546400Rows09728_09984++screenB546400Rows09984_10240
theorem screenB546400Block09728_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09728 screenB546400Boundary10240 screenB546400Rows09728_10240 :=
  screenB546400Block09728_09984.append screenB546400Block09984_10240

def screenB546400Rows09216_10240 : List CellEndpoint := screenB546400Rows09216_09728++screenB546400Rows09728_10240
theorem screenB546400Block09216_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09216 screenB546400Boundary10240 screenB546400Rows09216_10240 :=
  screenB546400Block09216_09728.append screenB546400Block09728_10240

end V8.RealModel.ScreenGrid
