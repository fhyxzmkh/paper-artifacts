import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows09216_09248 : List CellEndpoint := [
  ⟨3786515,4052260⟩,
  ⟨3786460,4052209⟩,
  ⟨3786406,4052158⟩,
  ⟨3786351,4052107⟩,
  ⟨3786297,4052057⟩,
  ⟨3786242,4052006⟩,
  ⟨3786188,4051955⟩,
  ⟨3786133,4051905⟩,
  ⟨3786079,4051854⟩,
  ⟨3786024,4051803⟩,
  ⟨3785970,4051752⟩,
  ⟨3785915,4051702⟩,
  ⟨3785861,4051651⟩,
  ⟨3785806,4051600⟩,
  ⟨3785752,4051550⟩,
  ⟨3785697,4051499⟩,
  ⟨3785643,4051448⟩,
  ⟨3785588,4051398⟩,
  ⟨3785534,4051347⟩,
  ⟨3785479,4051296⟩,
  ⟨3785425,4051246⟩,
  ⟨3785371,4051195⟩,
  ⟨3785316,4051144⟩,
  ⟨3785262,4051094⟩,
  ⟨3785207,4051043⟩,
  ⟨3785153,4050992⟩,
  ⟨3785098,4050942⟩,
  ⟨3785044,4050891⟩,
  ⟨3784990,4050840⟩,
  ⟨3784935,4050790⟩,
  ⟨3784881,4050739⟩,
  ⟨3784827,4050689⟩
]

theorem screenB552400Block09216_09248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary09248 screenB552400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9216 screenB552400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09248_09280 : List CellEndpoint := [
  ⟨3784772,4050638⟩,
  ⟨3784718,4050587⟩,
  ⟨3784663,4050537⟩,
  ⟨3784609,4050486⟩,
  ⟨3784555,4050436⟩,
  ⟨3784500,4050385⟩,
  ⟨3784446,4050334⟩,
  ⟨3784392,4050284⟩,
  ⟨3784337,4050233⟩,
  ⟨3784283,4050183⟩,
  ⟨3784229,4050132⟩,
  ⟨3784174,4050082⟩,
  ⟨3784120,4050031⟩,
  ⟨3784066,4049981⟩,
  ⟨3784011,4049930⟩,
  ⟨3783957,4049879⟩,
  ⟨3783903,4049829⟩,
  ⟨3783848,4049778⟩,
  ⟨3783794,4049728⟩,
  ⟨3783740,4049677⟩,
  ⟨3783686,4049627⟩,
  ⟨3783631,4049576⟩,
  ⟨3783577,4049526⟩,
  ⟨3783523,4049475⟩,
  ⟨3783469,4049425⟩,
  ⟨3783414,4049374⟩,
  ⟨3783360,4049324⟩,
  ⟨3783306,4049274⟩,
  ⟨3783252,4049223⟩,
  ⟨3783197,4049173⟩,
  ⟨3783143,4049122⟩,
  ⟨3783089,4049072⟩
]

theorem screenB552400Block09248_09280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09248 screenB552400Boundary09280 screenB552400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9248 screenB552400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09280_09312 : List CellEndpoint := [
  ⟨3783035,4049021⟩,
  ⟨3782980,4048971⟩,
  ⟨3782926,4048920⟩,
  ⟨3782872,4048870⟩,
  ⟨3782818,4048819⟩,
  ⟨3782764,4048769⟩,
  ⟨3782709,4048719⟩,
  ⟨3782655,4048668⟩,
  ⟨3782601,4048618⟩,
  ⟨3782547,4048567⟩,
  ⟨3782493,4048517⟩,
  ⟨3782439,4048467⟩,
  ⟨3782384,4048416⟩,
  ⟨3782330,4048366⟩,
  ⟨3782276,4048315⟩,
  ⟨3782222,4048265⟩,
  ⟨3782168,4048215⟩,
  ⟨3782114,4048164⟩,
  ⟨3782059,4048114⟩,
  ⟨3782005,4048064⟩,
  ⟨3781951,4048013⟩,
  ⟨3781897,4047963⟩,
  ⟨3781843,4047913⟩,
  ⟨3781789,4047862⟩,
  ⟨3781735,4047812⟩,
  ⟨3781681,4047762⟩,
  ⟨3781627,4047711⟩,
  ⟨3781572,4047661⟩,
  ⟨3781518,4047611⟩,
  ⟨3781464,4047560⟩,
  ⟨3781410,4047510⟩,
  ⟨3781356,4047460⟩
]

theorem screenB552400Block09280_09312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09280 screenB552400Boundary09312 screenB552400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9280 screenB552400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09312_09344 : List CellEndpoint := [
  ⟨3781302,4047409⟩,
  ⟨3781248,4047359⟩,
  ⟨3781194,4047309⟩,
  ⟨3781140,4047259⟩,
  ⟨3781086,4047208⟩,
  ⟨3781032,4047158⟩,
  ⟨3780978,4047108⟩,
  ⟨3780924,4047058⟩,
  ⟨3780870,4047007⟩,
  ⟨3780816,4046957⟩,
  ⟨3780762,4046907⟩,
  ⟨3780708,4046857⟩,
  ⟨3780654,4046806⟩,
  ⟨3780600,4046756⟩,
  ⟨3780546,4046706⟩,
  ⟨3780492,4046656⟩,
  ⟨3780438,4046605⟩,
  ⟨3780384,4046555⟩,
  ⟨3780330,4046505⟩,
  ⟨3780276,4046455⟩,
  ⟨3780222,4046405⟩,
  ⟨3780168,4046354⟩,
  ⟨3780114,4046304⟩,
  ⟨3780060,4046254⟩,
  ⟨3780006,4046204⟩,
  ⟨3779952,4046154⟩,
  ⟨3779898,4046104⟩,
  ⟨3779844,4046053⟩,
  ⟨3779790,4046003⟩,
  ⟨3779736,4045953⟩,
  ⟨3779682,4045903⟩,
  ⟨3779628,4045853⟩
]

theorem screenB552400Block09312_09344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09312 screenB552400Boundary09344 screenB552400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9312 screenB552400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09344_09376 : List CellEndpoint := [
  ⟨3779574,4045803⟩,
  ⟨3779520,4045753⟩,
  ⟨3779467,4045702⟩,
  ⟨3779413,4045652⟩,
  ⟨3779359,4045602⟩,
  ⟨3779305,4045552⟩,
  ⟨3779251,4045502⟩,
  ⟨3779197,4045452⟩,
  ⟨3779143,4045402⟩,
  ⟨3779089,4045352⟩,
  ⟨3779035,4045302⟩,
  ⟨3778982,4045252⟩,
  ⟨3778928,4045201⟩,
  ⟨3778874,4045151⟩,
  ⟨3778820,4045101⟩,
  ⟨3778766,4045051⟩,
  ⟨3778712,4045001⟩,
  ⟨3778659,4044951⟩,
  ⟨3778605,4044901⟩,
  ⟨3778551,4044851⟩,
  ⟨3778497,4044801⟩,
  ⟨3778443,4044751⟩,
  ⟨3778389,4044701⟩,
  ⟨3778336,4044651⟩,
  ⟨3778282,4044601⟩,
  ⟨3778228,4044551⟩,
  ⟨3778174,4044501⟩,
  ⟨3778120,4044451⟩,
  ⟨3778067,4044401⟩,
  ⟨3778013,4044351⟩,
  ⟨3777959,4044301⟩,
  ⟨3777905,4044251⟩
]

theorem screenB552400Block09344_09376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09344 screenB552400Boundary09376 screenB552400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9344 screenB552400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09376_09408 : List CellEndpoint := [
  ⟨3777852,4044201⟩,
  ⟨3777798,4044151⟩,
  ⟨3777744,4044101⟩,
  ⟨3777690,4044051⟩,
  ⟨3777637,4044001⟩,
  ⟨3777583,4043951⟩,
  ⟨3777529,4043901⟩,
  ⟨3777475,4043851⟩,
  ⟨3777422,4043801⟩,
  ⟨3777368,4043751⟩,
  ⟨3777314,4043701⟩,
  ⟨3777261,4043651⟩,
  ⟨3777207,4043601⟩,
  ⟨3777153,4043551⟩,
  ⟨3777099,4043502⟩,
  ⟨3777046,4043452⟩,
  ⟨3776992,4043402⟩,
  ⟨3776938,4043352⟩,
  ⟨3776885,4043302⟩,
  ⟨3776831,4043252⟩,
  ⟨3776777,4043202⟩,
  ⟨3776724,4043152⟩,
  ⟨3776670,4043102⟩,
  ⟨3776616,4043053⟩,
  ⟨3776563,4043003⟩,
  ⟨3776509,4042953⟩,
  ⟨3776455,4042903⟩,
  ⟨3776402,4042853⟩,
  ⟨3776348,4042803⟩,
  ⟨3776295,4042753⟩,
  ⟨3776241,4042704⟩,
  ⟨3776187,4042654⟩
]

theorem screenB552400Block09376_09408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09376 screenB552400Boundary09408 screenB552400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9376 screenB552400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09408_09440 : List CellEndpoint := [
  ⟨3776134,4042604⟩,
  ⟨3776080,4042554⟩,
  ⟨3776027,4042504⟩,
  ⟨3775973,4042454⟩,
  ⟨3775919,4042405⟩,
  ⟨3775866,4042355⟩,
  ⟨3775812,4042305⟩,
  ⟨3775759,4042255⟩,
  ⟨3775705,4042205⟩,
  ⟨3775651,4042156⟩,
  ⟨3775598,4042106⟩,
  ⟨3775544,4042056⟩,
  ⟨3775491,4042006⟩,
  ⟨3775437,4041956⟩,
  ⟨3775384,4041907⟩,
  ⟨3775330,4041857⟩,
  ⟨3775277,4041807⟩,
  ⟨3775223,4041757⟩,
  ⟨3775170,4041708⟩,
  ⟨3775116,4041658⟩,
  ⟨3775063,4041608⟩,
  ⟨3775009,4041558⟩,
  ⟨3774956,4041509⟩,
  ⟨3774902,4041459⟩,
  ⟨3774849,4041409⟩,
  ⟨3774795,4041360⟩,
  ⟨3774742,4041310⟩,
  ⟨3774688,4041260⟩,
  ⟨3774635,4041210⟩,
  ⟨3774581,4041161⟩,
  ⟨3774528,4041111⟩,
  ⟨3774474,4041061⟩
]

theorem screenB552400Block09408_09440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09408 screenB552400Boundary09440 screenB552400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9408 screenB552400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09440_09472 : List CellEndpoint := [
  ⟨3774421,4041012⟩,
  ⟨3774367,4040962⟩,
  ⟨3774314,4040912⟩,
  ⟨3774260,4040863⟩,
  ⟨3774207,4040813⟩,
  ⟨3774154,4040763⟩,
  ⟨3774100,4040714⟩,
  ⟨3774047,4040664⟩,
  ⟨3773993,4040614⟩,
  ⟨3773940,4040565⟩,
  ⟨3773886,4040515⟩,
  ⟨3773833,4040466⟩,
  ⟨3773780,4040416⟩,
  ⟨3773726,4040366⟩,
  ⟨3773673,4040317⟩,
  ⟨3773619,4040267⟩,
  ⟨3773566,4040217⟩,
  ⟨3773513,4040168⟩,
  ⟨3773459,4040118⟩,
  ⟨3773406,4040069⟩,
  ⟨3773353,4040019⟩,
  ⟨3773299,4039970⟩,
  ⟨3773246,4039920⟩,
  ⟨3773192,4039870⟩,
  ⟨3773139,4039821⟩,
  ⟨3773086,4039771⟩,
  ⟨3773032,4039722⟩,
  ⟨3772979,4039672⟩,
  ⟨3772926,4039623⟩,
  ⟨3772872,4039573⟩,
  ⟨3772819,4039523⟩,
  ⟨3772766,4039474⟩
]

theorem screenB552400Block09440_09472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09440 screenB552400Boundary09472 screenB552400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9440 screenB552400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09472_09504 : List CellEndpoint := [
  ⟨3772712,4039424⟩,
  ⟨3772659,4039375⟩,
  ⟨3772606,4039325⟩,
  ⟨3772553,4039276⟩,
  ⟨3772499,4039226⟩,
  ⟨3772446,4039177⟩,
  ⟨3772393,4039127⟩,
  ⟨3772339,4039078⟩,
  ⟨3772286,4039028⟩,
  ⟨3772233,4038979⟩,
  ⟨3772180,4038929⟩,
  ⟨3772126,4038880⟩,
  ⟨3772073,4038830⟩,
  ⟨3772020,4038781⟩,
  ⟨3771967,4038731⟩,
  ⟨3771913,4038682⟩,
  ⟨3771860,4038633⟩,
  ⟨3771807,4038583⟩,
  ⟨3771754,4038534⟩,
  ⟨3771700,4038484⟩,
  ⟨3771647,4038435⟩,
  ⟨3771594,4038385⟩,
  ⟨3771541,4038336⟩,
  ⟨3771488,4038287⟩,
  ⟨3771434,4038237⟩,
  ⟨3771381,4038188⟩,
  ⟨3771328,4038138⟩,
  ⟨3771275,4038089⟩,
  ⟨3771222,4038039⟩,
  ⟨3771168,4037990⟩,
  ⟨3771115,4037941⟩,
  ⟨3771062,4037891⟩
]

theorem screenB552400Block09472_09504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09472 screenB552400Boundary09504 screenB552400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9472 screenB552400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09504_09536 : List CellEndpoint := [
  ⟨3771009,4037842⟩,
  ⟨3770956,4037793⟩,
  ⟨3770903,4037743⟩,
  ⟨3770849,4037694⟩,
  ⟨3770796,4037644⟩,
  ⟨3770743,4037595⟩,
  ⟨3770690,4037546⟩,
  ⟨3770637,4037496⟩,
  ⟨3770584,4037447⟩,
  ⟨3770531,4037398⟩,
  ⟨3770477,4037348⟩,
  ⟨3770424,4037299⟩,
  ⟨3770371,4037250⟩,
  ⟨3770318,4037200⟩,
  ⟨3770265,4037151⟩,
  ⟨3770212,4037102⟩,
  ⟨3770159,4037052⟩,
  ⟨3770106,4037003⟩,
  ⟨3770053,4036954⟩,
  ⟨3770000,4036905⟩,
  ⟨3769947,4036855⟩,
  ⟨3769893,4036806⟩,
  ⟨3769840,4036757⟩,
  ⟨3769787,4036707⟩,
  ⟨3769734,4036658⟩,
  ⟨3769681,4036609⟩,
  ⟨3769628,4036560⟩,
  ⟨3769575,4036510⟩,
  ⟨3769522,4036461⟩,
  ⟨3769469,4036412⟩,
  ⟨3769416,4036363⟩,
  ⟨3769363,4036313⟩
]

theorem screenB552400Block09504_09536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09504 screenB552400Boundary09536 screenB552400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9504 screenB552400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09536_09568 : List CellEndpoint := [
  ⟨3769310,4036264⟩,
  ⟨3769257,4036215⟩,
  ⟨3769204,4036166⟩,
  ⟨3769151,4036116⟩,
  ⟨3769098,4036067⟩,
  ⟨3769045,4036018⟩,
  ⟨3768992,4035969⟩,
  ⟨3768939,4035920⟩,
  ⟨3768886,4035870⟩,
  ⟨3768833,4035821⟩,
  ⟨3768780,4035772⟩,
  ⟨3768727,4035723⟩,
  ⟨3768674,4035674⟩,
  ⟨3768621,4035625⟩,
  ⟨3768568,4035575⟩,
  ⟨3768516,4035526⟩,
  ⟨3768463,4035477⟩,
  ⟨3768410,4035428⟩,
  ⟨3768357,4035379⟩,
  ⟨3768304,4035330⟩,
  ⟨3768251,4035280⟩,
  ⟨3768198,4035231⟩,
  ⟨3768145,4035182⟩,
  ⟨3768092,4035133⟩,
  ⟨3768039,4035084⟩,
  ⟨3767986,4035035⟩,
  ⟨3767934,4034986⟩,
  ⟨3767881,4034937⟩,
  ⟨3767828,4034888⟩,
  ⟨3767775,4034838⟩,
  ⟨3767722,4034789⟩,
  ⟨3767669,4034740⟩
]

theorem screenB552400Block09536_09568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09536 screenB552400Boundary09568 screenB552400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9536 screenB552400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09568_09600 : List CellEndpoint := [
  ⟨3767616,4034691⟩,
  ⟨3767563,4034642⟩,
  ⟨3767511,4034593⟩,
  ⟨3767458,4034544⟩,
  ⟨3767405,4034495⟩,
  ⟨3767352,4034446⟩,
  ⟨3767299,4034397⟩,
  ⟨3767246,4034348⟩,
  ⟨3767193,4034299⟩,
  ⟨3767141,4034250⟩,
  ⟨3767088,4034201⟩,
  ⟨3767035,4034152⟩,
  ⟨3766982,4034102⟩,
  ⟨3766929,4034053⟩,
  ⟨3766877,4034004⟩,
  ⟨3766824,4033955⟩,
  ⟨3766771,4033906⟩,
  ⟨3766718,4033857⟩,
  ⟨3766665,4033808⟩,
  ⟨3766613,4033759⟩,
  ⟨3766560,4033710⟩,
  ⟨3766507,4033661⟩,
  ⟨3766454,4033612⟩,
  ⟨3766401,4033563⟩,
  ⟨3766349,4033514⟩,
  ⟨3766296,4033466⟩,
  ⟨3766243,4033417⟩,
  ⟨3766190,4033368⟩,
  ⟨3766138,4033319⟩,
  ⟨3766085,4033270⟩,
  ⟨3766032,4033221⟩,
  ⟨3765979,4033172⟩
]

theorem screenB552400Block09568_09600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09568 screenB552400Boundary09600 screenB552400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9568 screenB552400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09600_09632 : List CellEndpoint := [
  ⟨3765927,4033123⟩,
  ⟨3765874,4033074⟩,
  ⟨3765821,4033025⟩,
  ⟨3765769,4032976⟩,
  ⟨3765716,4032927⟩,
  ⟨3765663,4032878⟩,
  ⟨3765610,4032829⟩,
  ⟨3765558,4032780⟩,
  ⟨3765505,4032731⟩,
  ⟨3765452,4032683⟩,
  ⟨3765400,4032634⟩,
  ⟨3765347,4032585⟩,
  ⟨3765294,4032536⟩,
  ⟨3765242,4032487⟩,
  ⟨3765189,4032438⟩,
  ⟨3765136,4032389⟩,
  ⟨3765084,4032340⟩,
  ⟨3765031,4032292⟩,
  ⟨3764978,4032243⟩,
  ⟨3764926,4032194⟩,
  ⟨3764873,4032145⟩,
  ⟨3764820,4032096⟩,
  ⟨3764768,4032047⟩,
  ⟨3764715,4031998⟩,
  ⟨3764663,4031950⟩,
  ⟨3764610,4031901⟩,
  ⟨3764557,4031852⟩,
  ⟨3764505,4031803⟩,
  ⟨3764452,4031754⟩,
  ⟨3764400,4031706⟩,
  ⟨3764347,4031657⟩,
  ⟨3764294,4031608⟩
]

theorem screenB552400Block09600_09632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09600 screenB552400Boundary09632 screenB552400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9600 screenB552400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09632_09664 : List CellEndpoint := [
  ⟨3764242,4031559⟩,
  ⟨3764189,4031510⟩,
  ⟨3764137,4031462⟩,
  ⟨3764084,4031413⟩,
  ⟨3764032,4031364⟩,
  ⟨3763979,4031315⟩,
  ⟨3763926,4031267⟩,
  ⟨3763874,4031218⟩,
  ⟨3763821,4031169⟩,
  ⟨3763769,4031120⟩,
  ⟨3763716,4031072⟩,
  ⟨3763664,4031023⟩,
  ⟨3763611,4030974⟩,
  ⟨3763559,4030925⟩,
  ⟨3763506,4030877⟩,
  ⟨3763454,4030828⟩,
  ⟨3763401,4030779⟩,
  ⟨3763349,4030730⟩,
  ⟨3763296,4030682⟩,
  ⟨3763244,4030633⟩,
  ⟨3763191,4030584⟩,
  ⟨3763139,4030536⟩,
  ⟨3763086,4030487⟩,
  ⟨3763034,4030438⟩,
  ⟨3762981,4030389⟩,
  ⟨3762929,4030341⟩,
  ⟨3762876,4030292⟩,
  ⟨3762824,4030243⟩,
  ⟨3762771,4030195⟩,
  ⟨3762719,4030146⟩,
  ⟨3762667,4030097⟩,
  ⟨3762614,4030049⟩
]

theorem screenB552400Block09632_09664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09632 screenB552400Boundary09664 screenB552400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9632 screenB552400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09664_09696 : List CellEndpoint := [
  ⟨3762562,4030000⟩,
  ⟨3762509,4029952⟩,
  ⟨3762457,4029903⟩,
  ⟨3762404,4029854⟩,
  ⟨3762352,4029806⟩,
  ⟨3762300,4029757⟩,
  ⟨3762247,4029708⟩,
  ⟨3762195,4029660⟩,
  ⟨3762142,4029611⟩,
  ⟨3762090,4029563⟩,
  ⟨3762038,4029514⟩,
  ⟨3761985,4029465⟩,
  ⟨3761933,4029417⟩,
  ⟨3761881,4029368⟩,
  ⟨3761828,4029320⟩,
  ⟨3761776,4029271⟩,
  ⟨3761723,4029222⟩,
  ⟨3761671,4029174⟩,
  ⟨3761619,4029125⟩,
  ⟨3761566,4029077⟩,
  ⟨3761514,4029028⟩,
  ⟨3761462,4028980⟩,
  ⟨3761409,4028931⟩,
  ⟨3761357,4028882⟩,
  ⟨3761305,4028834⟩,
  ⟨3761253,4028785⟩,
  ⟨3761200,4028737⟩,
  ⟨3761148,4028688⟩,
  ⟨3761096,4028640⟩,
  ⟨3761043,4028591⟩,
  ⟨3760991,4028543⟩,
  ⟨3760939,4028494⟩
]

theorem screenB552400Block09664_09696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09664 screenB552400Boundary09696 screenB552400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9664 screenB552400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09696_09728 : List CellEndpoint := [
  ⟨3760886,4028446⟩,
  ⟨3760834,4028397⟩,
  ⟨3760782,4028349⟩,
  ⟨3760729,4028300⟩,
  ⟨3760677,4028252⟩,
  ⟨3760625,4028203⟩,
  ⟨3760573,4028155⟩,
  ⟨3760520,4028106⟩,
  ⟨3760468,4028058⟩,
  ⟨3760416,4028009⟩,
  ⟨3760364,4027961⟩,
  ⟨3760311,4027913⟩,
  ⟨3760259,4027864⟩,
  ⟨3760207,4027816⟩,
  ⟨3760155,4027767⟩,
  ⟨3760102,4027719⟩,
  ⟨3760050,4027670⟩,
  ⟨3759998,4027622⟩,
  ⟨3759946,4027573⟩,
  ⟨3759893,4027525⟩,
  ⟨3759841,4027477⟩,
  ⟨3759789,4027428⟩,
  ⟨3759737,4027380⟩,
  ⟨3759685,4027331⟩,
  ⟨3759632,4027283⟩,
  ⟨3759580,4027235⟩,
  ⟨3759528,4027186⟩,
  ⟨3759476,4027138⟩,
  ⟨3759424,4027089⟩,
  ⟨3759372,4027041⟩,
  ⟨3759319,4026993⟩,
  ⟨3759267,4026944⟩
]

theorem screenB552400Block09696_09728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09696 screenB552400Boundary09728 screenB552400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9696 screenB552400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09728_09760 : List CellEndpoint := [
  ⟨3759215,4026896⟩,
  ⟨3759163,4026848⟩,
  ⟨3759111,4026799⟩,
  ⟨3759059,4026751⟩,
  ⟨3759006,4026703⟩,
  ⟨3758954,4026654⟩,
  ⟨3758902,4026606⟩,
  ⟨3758850,4026558⟩,
  ⟨3758798,4026509⟩,
  ⟨3758746,4026461⟩,
  ⟨3758694,4026413⟩,
  ⟨3758642,4026364⟩,
  ⟨3758590,4026316⟩,
  ⟨3758537,4026268⟩,
  ⟨3758485,4026219⟩,
  ⟨3758433,4026171⟩,
  ⟨3758381,4026123⟩,
  ⟨3758329,4026074⟩,
  ⟨3758277,4026026⟩,
  ⟨3758225,4025978⟩,
  ⟨3758173,4025930⟩,
  ⟨3758121,4025881⟩,
  ⟨3758069,4025833⟩,
  ⟨3758017,4025785⟩,
  ⟨3757965,4025737⟩,
  ⟨3757913,4025688⟩,
  ⟨3757861,4025640⟩,
  ⟨3757809,4025592⟩,
  ⟨3757757,4025544⟩,
  ⟨3757705,4025495⟩,
  ⟨3757652,4025447⟩,
  ⟨3757600,4025399⟩
]

theorem screenB552400Block09728_09760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09728 screenB552400Boundary09760 screenB552400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9728 screenB552400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09760_09792 : List CellEndpoint := [
  ⟨3757548,4025351⟩,
  ⟨3757496,4025302⟩,
  ⟨3757444,4025254⟩,
  ⟨3757392,4025206⟩,
  ⟨3757340,4025158⟩,
  ⟨3757288,4025110⟩,
  ⟨3757237,4025061⟩,
  ⟨3757185,4025013⟩,
  ⟨3757133,4024965⟩,
  ⟨3757081,4024917⟩,
  ⟨3757029,4024869⟩,
  ⟨3756977,4024821⟩,
  ⟨3756925,4024772⟩,
  ⟨3756873,4024724⟩,
  ⟨3756821,4024676⟩,
  ⟨3756769,4024628⟩,
  ⟨3756717,4024580⟩,
  ⟨3756665,4024532⟩,
  ⟨3756613,4024483⟩,
  ⟨3756561,4024435⟩,
  ⟨3756509,4024387⟩,
  ⟨3756457,4024339⟩,
  ⟨3756405,4024291⟩,
  ⟨3756354,4024243⟩,
  ⟨3756302,4024195⟩,
  ⟨3756250,4024147⟩,
  ⟨3756198,4024099⟩,
  ⟨3756146,4024050⟩,
  ⟨3756094,4024002⟩,
  ⟨3756042,4023954⟩,
  ⟨3755990,4023906⟩,
  ⟨3755938,4023858⟩
]

theorem screenB552400Block09760_09792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09760 screenB552400Boundary09792 screenB552400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9760 screenB552400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09792_09824 : List CellEndpoint := [
  ⟨3755887,4023810⟩,
  ⟨3755835,4023762⟩,
  ⟨3755783,4023714⟩,
  ⟨3755731,4023666⟩,
  ⟨3755679,4023618⟩,
  ⟨3755627,4023570⟩,
  ⟨3755575,4023522⟩,
  ⟨3755524,4023474⟩,
  ⟨3755472,4023425⟩,
  ⟨3755420,4023377⟩,
  ⟨3755368,4023329⟩,
  ⟨3755316,4023281⟩,
  ⟨3755265,4023233⟩,
  ⟨3755213,4023185⟩,
  ⟨3755161,4023137⟩,
  ⟨3755109,4023089⟩,
  ⟨3755057,4023041⟩,
  ⟨3755006,4022993⟩,
  ⟨3754954,4022945⟩,
  ⟨3754902,4022897⟩,
  ⟨3754850,4022849⟩,
  ⟨3754798,4022801⟩,
  ⟨3754747,4022753⟩,
  ⟨3754695,4022705⟩,
  ⟨3754643,4022657⟩,
  ⟨3754591,4022609⟩,
  ⟨3754540,4022561⟩,
  ⟨3754488,4022513⟩,
  ⟨3754436,4022466⟩,
  ⟨3754384,4022418⟩,
  ⟨3754333,4022370⟩,
  ⟨3754281,4022322⟩
]

theorem screenB552400Block09792_09824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09792 screenB552400Boundary09824 screenB552400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9792 screenB552400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09824_09856 : List CellEndpoint := [
  ⟨3754229,4022274⟩,
  ⟨3754177,4022226⟩,
  ⟨3754126,4022178⟩,
  ⟨3754074,4022130⟩,
  ⟨3754022,4022082⟩,
  ⟨3753970,4022034⟩,
  ⟨3753919,4021986⟩,
  ⟨3753867,4021938⟩,
  ⟨3753815,4021890⟩,
  ⟨3753764,4021842⟩,
  ⟨3753712,4021795⟩,
  ⟨3753660,4021747⟩,
  ⟨3753609,4021699⟩,
  ⟨3753557,4021651⟩,
  ⟨3753505,4021603⟩,
  ⟨3753453,4021555⟩,
  ⟨3753402,4021507⟩,
  ⟨3753350,4021459⟩,
  ⟨3753298,4021412⟩,
  ⟨3753247,4021364⟩,
  ⟨3753195,4021316⟩,
  ⟨3753144,4021268⟩,
  ⟨3753092,4021220⟩,
  ⟨3753040,4021172⟩,
  ⟨3752989,4021124⟩,
  ⟨3752937,4021077⟩,
  ⟨3752885,4021029⟩,
  ⟨3752834,4020981⟩,
  ⟨3752782,4020933⟩,
  ⟨3752731,4020885⟩,
  ⟨3752679,4020838⟩,
  ⟨3752627,4020790⟩
]

theorem screenB552400Block09824_09856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09824 screenB552400Boundary09856 screenB552400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9824 screenB552400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09856_09888 : List CellEndpoint := [
  ⟨3752576,4020742⟩,
  ⟨3752524,4020694⟩,
  ⟨3752473,4020646⟩,
  ⟨3752421,4020599⟩,
  ⟨3752369,4020551⟩,
  ⟨3752318,4020503⟩,
  ⟨3752266,4020455⟩,
  ⟨3752215,4020407⟩,
  ⟨3752163,4020360⟩,
  ⟨3752111,4020312⟩,
  ⟨3752060,4020264⟩,
  ⟨3752008,4020216⟩,
  ⟨3751957,4020169⟩,
  ⟨3751905,4020121⟩,
  ⟨3751854,4020073⟩,
  ⟨3751802,4020025⟩,
  ⟨3751751,4019978⟩,
  ⟨3751699,4019930⟩,
  ⟨3751648,4019882⟩,
  ⟨3751596,4019835⟩,
  ⟨3751545,4019787⟩,
  ⟨3751493,4019739⟩,
  ⟨3751442,4019691⟩,
  ⟨3751390,4019644⟩,
  ⟨3751339,4019596⟩,
  ⟨3751287,4019548⟩,
  ⟨3751236,4019501⟩,
  ⟨3751184,4019453⟩,
  ⟨3751133,4019405⟩,
  ⟨3751081,4019358⟩,
  ⟨3751030,4019310⟩,
  ⟨3750978,4019262⟩
]

theorem screenB552400Block09856_09888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09856 screenB552400Boundary09888 screenB552400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9856 screenB552400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09888_09920 : List CellEndpoint := [
  ⟨3750927,4019215⟩,
  ⟨3750875,4019167⟩,
  ⟨3750824,4019119⟩,
  ⟨3750773,4019072⟩,
  ⟨3750721,4019024⟩,
  ⟨3750670,4018976⟩,
  ⟨3750618,4018929⟩,
  ⟨3750567,4018881⟩,
  ⟨3750515,4018833⟩,
  ⟨3750464,4018786⟩,
  ⟨3750413,4018738⟩,
  ⟨3750361,4018691⟩,
  ⟨3750310,4018643⟩,
  ⟨3750258,4018595⟩,
  ⟨3750207,4018548⟩,
  ⟨3750156,4018500⟩,
  ⟨3750104,4018453⟩,
  ⟨3750053,4018405⟩,
  ⟨3750001,4018357⟩,
  ⟨3749950,4018310⟩,
  ⟨3749899,4018262⟩,
  ⟨3749847,4018215⟩,
  ⟨3749796,4018167⟩,
  ⟨3749745,4018120⟩,
  ⟨3749693,4018072⟩,
  ⟨3749642,4018024⟩,
  ⟨3749591,4017977⟩,
  ⟨3749539,4017929⟩,
  ⟨3749488,4017882⟩,
  ⟨3749437,4017834⟩,
  ⟨3749385,4017787⟩,
  ⟨3749334,4017739⟩
]

theorem screenB552400Block09888_09920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09888 screenB552400Boundary09920 screenB552400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9888 screenB552400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09920_09952 : List CellEndpoint := [
  ⟨3749283,4017692⟩,
  ⟨3749231,4017644⟩,
  ⟨3749180,4017597⟩,
  ⟨3749129,4017549⟩,
  ⟨3749077,4017502⟩,
  ⟨3749026,4017454⟩,
  ⟨3748975,4017407⟩,
  ⟨3748924,4017359⟩,
  ⟨3748872,4017312⟩,
  ⟨3748821,4017264⟩,
  ⟨3748770,4017217⟩,
  ⟨3748718,4017169⟩,
  ⟨3748667,4017122⟩,
  ⟨3748616,4017074⟩,
  ⟨3748565,4017027⟩,
  ⟨3748513,4016979⟩,
  ⟨3748462,4016932⟩,
  ⟨3748411,4016884⟩,
  ⟨3748360,4016837⟩,
  ⟨3748308,4016790⟩,
  ⟨3748257,4016742⟩,
  ⟨3748206,4016695⟩,
  ⟨3748155,4016647⟩,
  ⟨3748103,4016600⟩,
  ⟨3748052,4016552⟩,
  ⟨3748001,4016505⟩,
  ⟨3747950,4016458⟩,
  ⟨3747899,4016410⟩,
  ⟨3747847,4016363⟩,
  ⟨3747796,4016315⟩,
  ⟨3747745,4016268⟩,
  ⟨3747694,4016221⟩
]

theorem screenB552400Block09920_09952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09920 screenB552400Boundary09952 screenB552400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9920 screenB552400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09952_09984 : List CellEndpoint := [
  ⟨3747643,4016173⟩,
  ⟨3747591,4016126⟩,
  ⟨3747540,4016078⟩,
  ⟨3747489,4016031⟩,
  ⟨3747438,4015984⟩,
  ⟨3747387,4015936⟩,
  ⟨3747335,4015889⟩,
  ⟨3747284,4015842⟩,
  ⟨3747233,4015794⟩,
  ⟨3747182,4015747⟩,
  ⟨3747131,4015700⟩,
  ⟨3747080,4015652⟩,
  ⟨3747029,4015605⟩,
  ⟨3746977,4015558⟩,
  ⟨3746926,4015510⟩,
  ⟨3746875,4015463⟩,
  ⟨3746824,4015416⟩,
  ⟨3746773,4015368⟩,
  ⟨3746722,4015321⟩,
  ⟨3746671,4015274⟩,
  ⟨3746620,4015226⟩,
  ⟨3746568,4015179⟩,
  ⟨3746517,4015132⟩,
  ⟨3746466,4015084⟩,
  ⟨3746415,4015037⟩,
  ⟨3746364,4014990⟩,
  ⟨3746313,4014943⟩,
  ⟨3746262,4014895⟩,
  ⟨3746211,4014848⟩,
  ⟨3746160,4014801⟩,
  ⟨3746109,4014754⟩,
  ⟨3746058,4014706⟩
]

theorem screenB552400Block09952_09984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09952 screenB552400Boundary09984 screenB552400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9952 screenB552400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09984_10016 : List CellEndpoint := [
  ⟨3746007,4014659⟩,
  ⟨3745956,4014612⟩,
  ⟨3745905,4014565⟩,
  ⟨3745854,4014517⟩,
  ⟨3745803,4014470⟩,
  ⟨3745751,4014423⟩,
  ⟨3745700,4014376⟩,
  ⟨3745649,4014328⟩,
  ⟨3745598,4014281⟩,
  ⟨3745547,4014234⟩,
  ⟨3745496,4014187⟩,
  ⟨3745445,4014140⟩,
  ⟨3745394,4014092⟩,
  ⟨3745343,4014045⟩,
  ⟨3745292,4013998⟩,
  ⟨3745241,4013951⟩,
  ⟨3745190,4013904⟩,
  ⟨3745139,4013856⟩,
  ⟨3745088,4013809⟩,
  ⟨3745037,4013762⟩,
  ⟨3744986,4013715⟩,
  ⟨3744936,4013668⟩,
  ⟨3744885,4013621⟩,
  ⟨3744834,4013573⟩,
  ⟨3744783,4013526⟩,
  ⟨3744732,4013479⟩,
  ⟨3744681,4013432⟩,
  ⟨3744630,4013385⟩,
  ⟨3744579,4013338⟩,
  ⟨3744528,4013291⟩,
  ⟨3744477,4013243⟩,
  ⟨3744426,4013196⟩
]

theorem screenB552400Block09984_10016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09984 screenB552400Boundary10016 screenB552400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9984 screenB552400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10016_10048 : List CellEndpoint := [
  ⟨3744375,4013149⟩,
  ⟨3744324,4013102⟩,
  ⟨3744273,4013055⟩,
  ⟨3744222,4013008⟩,
  ⟨3744172,4012961⟩,
  ⟨3744121,4012914⟩,
  ⟨3744070,4012867⟩,
  ⟨3744019,4012819⟩,
  ⟨3743968,4012772⟩,
  ⟨3743917,4012725⟩,
  ⟨3743866,4012678⟩,
  ⟨3743815,4012631⟩,
  ⟨3743765,4012584⟩,
  ⟨3743714,4012537⟩,
  ⟨3743663,4012490⟩,
  ⟨3743612,4012443⟩,
  ⟨3743561,4012396⟩,
  ⟨3743510,4012349⟩,
  ⟨3743459,4012302⟩,
  ⟨3743409,4012255⟩,
  ⟨3743358,4012208⟩,
  ⟨3743307,4012161⟩,
  ⟨3743256,4012114⟩,
  ⟨3743205,4012067⟩,
  ⟨3743154,4012020⟩,
  ⟨3743104,4011973⟩,
  ⟨3743053,4011926⟩,
  ⟨3743002,4011879⟩,
  ⟨3742951,4011832⟩,
  ⟨3742900,4011785⟩,
  ⟨3742850,4011738⟩,
  ⟨3742799,4011691⟩
]

theorem screenB552400Block10016_10048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10016 screenB552400Boundary10048 screenB552400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10016 screenB552400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10048_10080 : List CellEndpoint := [
  ⟨3742748,4011644⟩,
  ⟨3742697,4011597⟩,
  ⟨3742646,4011550⟩,
  ⟨3742596,4011503⟩,
  ⟨3742545,4011456⟩,
  ⟨3742494,4011409⟩,
  ⟨3742443,4011362⟩,
  ⟨3742393,4011315⟩,
  ⟨3742342,4011268⟩,
  ⟨3742291,4011221⟩,
  ⟨3742240,4011174⟩,
  ⟨3742190,4011127⟩,
  ⟨3742139,4011080⟩,
  ⟨3742088,4011033⟩,
  ⟨3742037,4010986⟩,
  ⟨3741987,4010939⟩,
  ⟨3741936,4010892⟩,
  ⟨3741885,4010846⟩,
  ⟨3741835,4010799⟩,
  ⟨3741784,4010752⟩,
  ⟨3741733,4010705⟩,
  ⟨3741682,4010658⟩,
  ⟨3741632,4010611⟩,
  ⟨3741581,4010564⟩,
  ⟨3741530,4010517⟩,
  ⟨3741480,4010470⟩,
  ⟨3741429,4010424⟩,
  ⟨3741378,4010377⟩,
  ⟨3741328,4010330⟩,
  ⟨3741277,4010283⟩,
  ⟨3741226,4010236⟩,
  ⟨3741176,4010189⟩
]

theorem screenB552400Block10048_10080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10048 screenB552400Boundary10080 screenB552400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10048 screenB552400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10080_10112 : List CellEndpoint := [
  ⟨3741125,4010142⟩,
  ⟨3741074,4010096⟩,
  ⟨3741024,4010049⟩,
  ⟨3740973,4010002⟩,
  ⟨3740922,4009955⟩,
  ⟨3740872,4009908⟩,
  ⟨3740821,4009861⟩,
  ⟨3740770,4009815⟩,
  ⟨3740720,4009768⟩,
  ⟨3740669,4009721⟩,
  ⟨3740619,4009674⟩,
  ⟨3740568,4009627⟩,
  ⟨3740517,4009581⟩,
  ⟨3740467,4009534⟩,
  ⟨3740416,4009487⟩,
  ⟨3740366,4009440⟩,
  ⟨3740315,4009393⟩,
  ⟨3740264,4009347⟩,
  ⟨3740214,4009300⟩,
  ⟨3740163,4009253⟩,
  ⟨3740113,4009206⟩,
  ⟨3740062,4009160⟩,
  ⟨3740012,4009113⟩,
  ⟨3739961,4009066⟩,
  ⟨3739910,4009019⟩,
  ⟨3739860,4008972⟩,
  ⟨3739809,4008926⟩,
  ⟨3739759,4008879⟩,
  ⟨3739708,4008832⟩,
  ⟨3739658,4008786⟩,
  ⟨3739607,4008739⟩,
  ⟨3739557,4008692⟩
]

theorem screenB552400Block10080_10112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10080 screenB552400Boundary10112 screenB552400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10080 screenB552400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10112_10144 : List CellEndpoint := [
  ⟨3739506,4008645⟩,
  ⟨3739456,4008599⟩,
  ⟨3739405,4008552⟩,
  ⟨3739355,4008505⟩,
  ⟨3739304,4008459⟩,
  ⟨3739254,4008412⟩,
  ⟨3739203,4008365⟩,
  ⟨3739153,4008318⟩,
  ⟨3739102,4008272⟩,
  ⟨3739052,4008225⟩,
  ⟨3739001,4008178⟩,
  ⟨3738951,4008132⟩,
  ⟨3738900,4008085⟩,
  ⟨3738850,4008038⟩,
  ⟨3738799,4007992⟩,
  ⟨3738749,4007945⟩,
  ⟨3738698,4007898⟩,
  ⟨3738648,4007852⟩,
  ⟨3738598,4007805⟩,
  ⟨3738547,4007759⟩,
  ⟨3738497,4007712⟩,
  ⟨3738446,4007665⟩,
  ⟨3738396,4007619⟩,
  ⟨3738345,4007572⟩,
  ⟨3738295,4007525⟩,
  ⟨3738244,4007479⟩,
  ⟨3738194,4007432⟩,
  ⟨3738144,4007386⟩,
  ⟨3738093,4007339⟩,
  ⟨3738043,4007292⟩,
  ⟨3737992,4007246⟩,
  ⟨3737942,4007199⟩
]

theorem screenB552400Block10112_10144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10112 screenB552400Boundary10144 screenB552400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10112 screenB552400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10144_10176 : List CellEndpoint := [
  ⟨3737892,4007153⟩,
  ⟨3737841,4007106⟩,
  ⟨3737791,4007059⟩,
  ⟨3737740,4007013⟩,
  ⟨3737690,4006966⟩,
  ⟨3737640,4006920⟩,
  ⟨3737589,4006873⟩,
  ⟨3737539,4006827⟩,
  ⟨3737489,4006780⟩,
  ⟨3737438,4006734⟩,
  ⟨3737388,4006687⟩,
  ⟨3737338,4006640⟩,
  ⟨3737287,4006594⟩,
  ⟨3737237,4006547⟩,
  ⟨3737186,4006501⟩,
  ⟨3737136,4006454⟩,
  ⟨3737086,4006408⟩,
  ⟨3737035,4006361⟩,
  ⟨3736985,4006315⟩,
  ⟨3736935,4006268⟩,
  ⟨3736885,4006222⟩,
  ⟨3736834,4006175⟩,
  ⟨3736784,4006129⟩,
  ⟨3736734,4006082⟩,
  ⟨3736683,4006036⟩,
  ⟨3736633,4005989⟩,
  ⟨3736583,4005943⟩,
  ⟨3736532,4005896⟩,
  ⟨3736482,4005850⟩,
  ⟨3736432,4005803⟩,
  ⟨3736382,4005757⟩,
  ⟨3736331,4005710⟩
]

theorem screenB552400Block10144_10176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10144 screenB552400Boundary10176 screenB552400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10144 screenB552400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10176_10208 : List CellEndpoint := [
  ⟨3736281,4005664⟩,
  ⟨3736231,4005618⟩,
  ⟨3736181,4005571⟩,
  ⟨3736130,4005525⟩,
  ⟨3736080,4005478⟩,
  ⟨3736030,4005432⟩,
  ⟨3735980,4005385⟩,
  ⟨3735929,4005339⟩,
  ⟨3735879,4005293⟩,
  ⟨3735829,4005246⟩,
  ⟨3735779,4005200⟩,
  ⟨3735728,4005153⟩,
  ⟨3735678,4005107⟩,
  ⟨3735628,4005061⟩,
  ⟨3735578,4005014⟩,
  ⟨3735528,4004968⟩,
  ⟨3735477,4004921⟩,
  ⟨3735427,4004875⟩,
  ⟨3735377,4004829⟩,
  ⟨3735327,4004782⟩,
  ⟨3735277,4004736⟩,
  ⟨3735226,4004689⟩,
  ⟨3735176,4004643⟩,
  ⟨3735126,4004597⟩,
  ⟨3735076,4004550⟩,
  ⟨3735026,4004504⟩,
  ⟨3734975,4004458⟩,
  ⟨3734925,4004411⟩,
  ⟨3734875,4004365⟩,
  ⟨3734825,4004319⟩,
  ⟨3734775,4004272⟩,
  ⟨3734725,4004226⟩
]

theorem screenB552400Block10176_10208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10176 screenB552400Boundary10208 screenB552400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10176 screenB552400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10208_10240 : List CellEndpoint := [
  ⟨3734675,4004180⟩,
  ⟨3734624,4004133⟩,
  ⟨3734574,4004087⟩,
  ⟨3734524,4004041⟩,
  ⟨3734474,4003994⟩,
  ⟨3734424,4003948⟩,
  ⟨3734374,4003902⟩,
  ⟨3734324,4003855⟩,
  ⟨3734274,4003809⟩,
  ⟨3734224,4003763⟩,
  ⟨3734173,4003717⟩,
  ⟨3734123,4003670⟩,
  ⟨3734073,4003624⟩,
  ⟨3734023,4003578⟩,
  ⟨3733973,4003532⟩,
  ⟨3733923,4003485⟩,
  ⟨3733873,4003439⟩,
  ⟨3733823,4003393⟩,
  ⟨3733773,4003346⟩,
  ⟨3733723,4003300⟩,
  ⟨3733673,4003254⟩,
  ⟨3733623,4003208⟩,
  ⟨3733573,4003162⟩,
  ⟨3733523,4003115⟩,
  ⟨3733473,4003069⟩,
  ⟨3733423,4003023⟩,
  ⟨3733372,4002977⟩,
  ⟨3733322,4002930⟩,
  ⟨3733272,4002884⟩,
  ⟨3733222,4002838⟩,
  ⟨3733172,4002792⟩,
  ⟨3733122,4002746⟩
]

theorem screenB552400Block10208_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10208 screenB552400Boundary10240 screenB552400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10208 screenB552400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09216_09280 : List CellEndpoint := screenB552400Rows09216_09248++screenB552400Rows09248_09280
theorem screenB552400Block09216_09280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary09280 screenB552400Rows09216_09280 :=
  screenB552400Block09216_09248.append screenB552400Block09248_09280

def screenB552400Rows09280_09344 : List CellEndpoint := screenB552400Rows09280_09312++screenB552400Rows09312_09344
theorem screenB552400Block09280_09344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09280 screenB552400Boundary09344 screenB552400Rows09280_09344 :=
  screenB552400Block09280_09312.append screenB552400Block09312_09344

def screenB552400Rows09216_09344 : List CellEndpoint := screenB552400Rows09216_09280++screenB552400Rows09280_09344
theorem screenB552400Block09216_09344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary09344 screenB552400Rows09216_09344 :=
  screenB552400Block09216_09280.append screenB552400Block09280_09344

def screenB552400Rows09344_09408 : List CellEndpoint := screenB552400Rows09344_09376++screenB552400Rows09376_09408
theorem screenB552400Block09344_09408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09344 screenB552400Boundary09408 screenB552400Rows09344_09408 :=
  screenB552400Block09344_09376.append screenB552400Block09376_09408

def screenB552400Rows09408_09472 : List CellEndpoint := screenB552400Rows09408_09440++screenB552400Rows09440_09472
theorem screenB552400Block09408_09472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09408 screenB552400Boundary09472 screenB552400Rows09408_09472 :=
  screenB552400Block09408_09440.append screenB552400Block09440_09472

def screenB552400Rows09344_09472 : List CellEndpoint := screenB552400Rows09344_09408++screenB552400Rows09408_09472
theorem screenB552400Block09344_09472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09344 screenB552400Boundary09472 screenB552400Rows09344_09472 :=
  screenB552400Block09344_09408.append screenB552400Block09408_09472

def screenB552400Rows09216_09472 : List CellEndpoint := screenB552400Rows09216_09344++screenB552400Rows09344_09472
theorem screenB552400Block09216_09472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary09472 screenB552400Rows09216_09472 :=
  screenB552400Block09216_09344.append screenB552400Block09344_09472

def screenB552400Rows09472_09536 : List CellEndpoint := screenB552400Rows09472_09504++screenB552400Rows09504_09536
theorem screenB552400Block09472_09536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09472 screenB552400Boundary09536 screenB552400Rows09472_09536 :=
  screenB552400Block09472_09504.append screenB552400Block09504_09536

def screenB552400Rows09536_09600 : List CellEndpoint := screenB552400Rows09536_09568++screenB552400Rows09568_09600
theorem screenB552400Block09536_09600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09536 screenB552400Boundary09600 screenB552400Rows09536_09600 :=
  screenB552400Block09536_09568.append screenB552400Block09568_09600

def screenB552400Rows09472_09600 : List CellEndpoint := screenB552400Rows09472_09536++screenB552400Rows09536_09600
theorem screenB552400Block09472_09600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09472 screenB552400Boundary09600 screenB552400Rows09472_09600 :=
  screenB552400Block09472_09536.append screenB552400Block09536_09600

def screenB552400Rows09600_09664 : List CellEndpoint := screenB552400Rows09600_09632++screenB552400Rows09632_09664
theorem screenB552400Block09600_09664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09600 screenB552400Boundary09664 screenB552400Rows09600_09664 :=
  screenB552400Block09600_09632.append screenB552400Block09632_09664

def screenB552400Rows09664_09728 : List CellEndpoint := screenB552400Rows09664_09696++screenB552400Rows09696_09728
theorem screenB552400Block09664_09728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09664 screenB552400Boundary09728 screenB552400Rows09664_09728 :=
  screenB552400Block09664_09696.append screenB552400Block09696_09728

def screenB552400Rows09600_09728 : List CellEndpoint := screenB552400Rows09600_09664++screenB552400Rows09664_09728
theorem screenB552400Block09600_09728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09600 screenB552400Boundary09728 screenB552400Rows09600_09728 :=
  screenB552400Block09600_09664.append screenB552400Block09664_09728

def screenB552400Rows09472_09728 : List CellEndpoint := screenB552400Rows09472_09600++screenB552400Rows09600_09728
theorem screenB552400Block09472_09728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09472 screenB552400Boundary09728 screenB552400Rows09472_09728 :=
  screenB552400Block09472_09600.append screenB552400Block09600_09728

def screenB552400Rows09216_09728 : List CellEndpoint := screenB552400Rows09216_09472++screenB552400Rows09472_09728
theorem screenB552400Block09216_09728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary09728 screenB552400Rows09216_09728 :=
  screenB552400Block09216_09472.append screenB552400Block09472_09728

def screenB552400Rows09728_09792 : List CellEndpoint := screenB552400Rows09728_09760++screenB552400Rows09760_09792
theorem screenB552400Block09728_09792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09728 screenB552400Boundary09792 screenB552400Rows09728_09792 :=
  screenB552400Block09728_09760.append screenB552400Block09760_09792

def screenB552400Rows09792_09856 : List CellEndpoint := screenB552400Rows09792_09824++screenB552400Rows09824_09856
theorem screenB552400Block09792_09856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09792 screenB552400Boundary09856 screenB552400Rows09792_09856 :=
  screenB552400Block09792_09824.append screenB552400Block09824_09856

def screenB552400Rows09728_09856 : List CellEndpoint := screenB552400Rows09728_09792++screenB552400Rows09792_09856
theorem screenB552400Block09728_09856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09728 screenB552400Boundary09856 screenB552400Rows09728_09856 :=
  screenB552400Block09728_09792.append screenB552400Block09792_09856

def screenB552400Rows09856_09920 : List CellEndpoint := screenB552400Rows09856_09888++screenB552400Rows09888_09920
theorem screenB552400Block09856_09920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09856 screenB552400Boundary09920 screenB552400Rows09856_09920 :=
  screenB552400Block09856_09888.append screenB552400Block09888_09920

def screenB552400Rows09920_09984 : List CellEndpoint := screenB552400Rows09920_09952++screenB552400Rows09952_09984
theorem screenB552400Block09920_09984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09920 screenB552400Boundary09984 screenB552400Rows09920_09984 :=
  screenB552400Block09920_09952.append screenB552400Block09952_09984

def screenB552400Rows09856_09984 : List CellEndpoint := screenB552400Rows09856_09920++screenB552400Rows09920_09984
theorem screenB552400Block09856_09984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09856 screenB552400Boundary09984 screenB552400Rows09856_09984 :=
  screenB552400Block09856_09920.append screenB552400Block09920_09984

def screenB552400Rows09728_09984 : List CellEndpoint := screenB552400Rows09728_09856++screenB552400Rows09856_09984
theorem screenB552400Block09728_09984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09728 screenB552400Boundary09984 screenB552400Rows09728_09984 :=
  screenB552400Block09728_09856.append screenB552400Block09856_09984

def screenB552400Rows09984_10048 : List CellEndpoint := screenB552400Rows09984_10016++screenB552400Rows10016_10048
theorem screenB552400Block09984_10048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09984 screenB552400Boundary10048 screenB552400Rows09984_10048 :=
  screenB552400Block09984_10016.append screenB552400Block10016_10048

def screenB552400Rows10048_10112 : List CellEndpoint := screenB552400Rows10048_10080++screenB552400Rows10080_10112
theorem screenB552400Block10048_10112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10048 screenB552400Boundary10112 screenB552400Rows10048_10112 :=
  screenB552400Block10048_10080.append screenB552400Block10080_10112

def screenB552400Rows09984_10112 : List CellEndpoint := screenB552400Rows09984_10048++screenB552400Rows10048_10112
theorem screenB552400Block09984_10112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09984 screenB552400Boundary10112 screenB552400Rows09984_10112 :=
  screenB552400Block09984_10048.append screenB552400Block10048_10112

def screenB552400Rows10112_10176 : List CellEndpoint := screenB552400Rows10112_10144++screenB552400Rows10144_10176
theorem screenB552400Block10112_10176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10112 screenB552400Boundary10176 screenB552400Rows10112_10176 :=
  screenB552400Block10112_10144.append screenB552400Block10144_10176

def screenB552400Rows10176_10240 : List CellEndpoint := screenB552400Rows10176_10208++screenB552400Rows10208_10240
theorem screenB552400Block10176_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10176 screenB552400Boundary10240 screenB552400Rows10176_10240 :=
  screenB552400Block10176_10208.append screenB552400Block10208_10240

def screenB552400Rows10112_10240 : List CellEndpoint := screenB552400Rows10112_10176++screenB552400Rows10176_10240
theorem screenB552400Block10112_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10112 screenB552400Boundary10240 screenB552400Rows10112_10240 :=
  screenB552400Block10112_10176.append screenB552400Block10176_10240

def screenB552400Rows09984_10240 : List CellEndpoint := screenB552400Rows09984_10112++screenB552400Rows10112_10240
theorem screenB552400Block09984_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09984 screenB552400Boundary10240 screenB552400Rows09984_10240 :=
  screenB552400Block09984_10112.append screenB552400Block10112_10240

def screenB552400Rows09728_10240 : List CellEndpoint := screenB552400Rows09728_09984++screenB552400Rows09984_10240
theorem screenB552400Block09728_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09728 screenB552400Boundary10240 screenB552400Rows09728_10240 :=
  screenB552400Block09728_09984.append screenB552400Block09984_10240

def screenB552400Rows09216_10240 : List CellEndpoint := screenB552400Rows09216_09728++screenB552400Rows09728_10240
theorem screenB552400Block09216_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09216 screenB552400Boundary10240 screenB552400Rows09216_10240 :=
  screenB552400Block09216_09728.append screenB552400Block09728_10240

end V8.RealModel.ScreenGrid
