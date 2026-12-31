import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows15872_15904 : List CellEndpoint := [
  ⟨3004452,3339408⟩,
  ⟨3004411,3339373⟩,
  ⟨3004369,3339338⟩,
  ⟨3004328,3339303⟩,
  ⟨3004287,3339268⟩,
  ⟨3004246,3339233⟩,
  ⟨3004205,3339199⟩,
  ⟨3004164,3339164⟩,
  ⟨3004123,3339129⟩,
  ⟨3004082,3339094⟩,
  ⟨3004041,3339059⟩,
  ⟨3003999,3339024⟩,
  ⟨3003958,3338989⟩,
  ⟨3003917,3338954⟩,
  ⟨3003876,3338919⟩,
  ⟨3003835,3338884⟩,
  ⟨3003794,3338849⟩,
  ⟨3003753,3338814⟩,
  ⟨3003712,3338779⟩,
  ⟨3003671,3338744⟩,
  ⟨3003630,3338709⟩,
  ⟨3003588,3338674⟩,
  ⟨3003547,3338639⟩,
  ⟨3003506,3338604⟩,
  ⟨3003465,3338569⟩,
  ⟨3003424,3338534⟩,
  ⟨3003383,3338499⟩,
  ⟨3003342,3338464⟩,
  ⟨3003301,3338429⟩,
  ⟨3003260,3338394⟩,
  ⟨3003219,3338359⟩,
  ⟨3003178,3338324⟩
]

theorem screenA109300Block15872_15904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15872 screenA109300Boundary15904 screenA109300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15872 screenA109300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15904_15936 : List CellEndpoint := [
  ⟨3003137,3338289⟩,
  ⟨3003096,3338255⟩,
  ⟨3003054,3338220⟩,
  ⟨3003013,3338185⟩,
  ⟨3002972,3338150⟩,
  ⟨3002931,3338115⟩,
  ⟨3002890,3338080⟩,
  ⟨3002849,3338045⟩,
  ⟨3002808,3338010⟩,
  ⟨3002767,3337975⟩,
  ⟨3002726,3337940⟩,
  ⟨3002685,3337905⟩,
  ⟨3002644,3337870⟩,
  ⟨3002603,3337835⟩,
  ⟨3002562,3337800⟩,
  ⟨3002521,3337766⟩,
  ⟨3002480,3337731⟩,
  ⟨3002439,3337696⟩,
  ⟨3002398,3337661⟩,
  ⟨3002357,3337626⟩,
  ⟨3002316,3337591⟩,
  ⟨3002275,3337556⟩,
  ⟨3002234,3337521⟩,
  ⟨3002193,3337486⟩,
  ⟨3002152,3337451⟩,
  ⟨3002111,3337417⟩,
  ⟨3002069,3337382⟩,
  ⟨3002028,3337347⟩,
  ⟨3001987,3337312⟩,
  ⟨3001946,3337277⟩,
  ⟨3001905,3337242⟩,
  ⟨3001864,3337207⟩
]

theorem screenA109300Block15904_15936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15904 screenA109300Boundary15936 screenA109300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15904 screenA109300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15936_15968 : List CellEndpoint := [
  ⟨3001823,3337172⟩,
  ⟨3001782,3337137⟩,
  ⟨3001741,3337103⟩,
  ⟨3001700,3337068⟩,
  ⟨3001659,3337033⟩,
  ⟨3001618,3336998⟩,
  ⟨3001577,3336963⟩,
  ⟨3001536,3336928⟩,
  ⟨3001495,3336893⟩,
  ⟨3001454,3336858⟩,
  ⟨3001413,3336824⟩,
  ⟨3001372,3336789⟩,
  ⟨3001331,3336754⟩,
  ⟨3001290,3336719⟩,
  ⟨3001249,3336684⟩,
  ⟨3001209,3336649⟩,
  ⟨3001168,3336615⟩,
  ⟨3001127,3336580⟩,
  ⟨3001086,3336545⟩,
  ⟨3001045,3336510⟩,
  ⟨3001004,3336475⟩,
  ⟨3000963,3336440⟩,
  ⟨3000922,3336405⟩,
  ⟨3000881,3336371⟩,
  ⟨3000840,3336336⟩,
  ⟨3000799,3336301⟩,
  ⟨3000758,3336266⟩,
  ⟨3000717,3336231⟩,
  ⟨3000676,3336196⟩,
  ⟨3000635,3336162⟩,
  ⟨3000594,3336127⟩,
  ⟨3000553,3336092⟩
]

theorem screenA109300Block15936_15968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15936 screenA109300Boundary15968 screenA109300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15936 screenA109300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15968_16000 : List CellEndpoint := [
  ⟨3000512,3336057⟩,
  ⟨3000471,3336022⟩,
  ⟨3000430,3335988⟩,
  ⟨3000389,3335953⟩,
  ⟨3000348,3335918⟩,
  ⟨3000307,3335883⟩,
  ⟨3000266,3335848⟩,
  ⟨3000225,3335813⟩,
  ⟨3000184,3335779⟩,
  ⟨3000144,3335744⟩,
  ⟨3000103,3335709⟩,
  ⟨3000062,3335674⟩,
  ⟨3000021,3335639⟩,
  ⟨2999980,3335605⟩,
  ⟨2999939,3335570⟩,
  ⟨2999898,3335535⟩,
  ⟨2999857,3335500⟩,
  ⟨2999816,3335465⟩,
  ⟨2999775,3335431⟩,
  ⟨2999734,3335396⟩,
  ⟨2999693,3335361⟩,
  ⟨2999652,3335326⟩,
  ⟨2999612,3335292⟩,
  ⟨2999571,3335257⟩,
  ⟨2999530,3335222⟩,
  ⟨2999489,3335187⟩,
  ⟨2999448,3335152⟩,
  ⟨2999407,3335118⟩,
  ⟨2999366,3335083⟩,
  ⟨2999325,3335048⟩,
  ⟨2999284,3335013⟩,
  ⟨2999243,3334979⟩
]

theorem screenA109300Block15968_16000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15968 screenA109300Boundary16000 screenA109300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15968 screenA109300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16000_16032 : List CellEndpoint := [
  ⟨2999203,3334944⟩,
  ⟨2999162,3334909⟩,
  ⟨2999121,3334874⟩,
  ⟨2999080,3334840⟩,
  ⟨2999039,3334805⟩,
  ⟨2998998,3334770⟩,
  ⟨2998957,3334735⟩,
  ⟨2998916,3334701⟩,
  ⟨2998875,3334666⟩,
  ⟨2998835,3334631⟩,
  ⟨2998794,3334596⟩,
  ⟨2998753,3334562⟩,
  ⟨2998712,3334527⟩,
  ⟨2998671,3334492⟩,
  ⟨2998630,3334457⟩,
  ⟨2998589,3334423⟩,
  ⟨2998548,3334388⟩,
  ⟨2998508,3334353⟩,
  ⟨2998467,3334318⟩,
  ⟨2998426,3334284⟩,
  ⟨2998385,3334249⟩,
  ⟨2998344,3334214⟩,
  ⟨2998303,3334180⟩,
  ⟨2998262,3334145⟩,
  ⟨2998222,3334110⟩,
  ⟨2998181,3334075⟩,
  ⟨2998140,3334041⟩,
  ⟨2998099,3334006⟩,
  ⟨2998058,3333971⟩,
  ⟨2998017,3333937⟩,
  ⟨2997976,3333902⟩,
  ⟨2997936,3333867⟩
]

theorem screenA109300Block16000_16032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16000 screenA109300Boundary16032 screenA109300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16000 screenA109300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16032_16064 : List CellEndpoint := [
  ⟨2997895,3333832⟩,
  ⟨2997854,3333798⟩,
  ⟨2997813,3333763⟩,
  ⟨2997772,3333728⟩,
  ⟨2997731,3333694⟩,
  ⟨2997691,3333659⟩,
  ⟨2997650,3333624⟩,
  ⟨2997609,3333590⟩,
  ⟨2997568,3333555⟩,
  ⟨2997527,3333520⟩,
  ⟨2997486,3333486⟩,
  ⟨2997446,3333451⟩,
  ⟨2997405,3333416⟩,
  ⟨2997364,3333382⟩,
  ⟨2997323,3333347⟩,
  ⟨2997282,3333312⟩,
  ⟨2997242,3333278⟩,
  ⟨2997201,3333243⟩,
  ⟨2997160,3333208⟩,
  ⟨2997119,3333174⟩,
  ⟨2997078,3333139⟩,
  ⟨2997037,3333104⟩,
  ⟨2996997,3333070⟩,
  ⟨2996956,3333035⟩,
  ⟨2996915,3333000⟩,
  ⟨2996874,3332966⟩,
  ⟨2996833,3332931⟩,
  ⟨2996793,3332896⟩,
  ⟨2996752,3332862⟩,
  ⟨2996711,3332827⟩,
  ⟨2996670,3332792⟩,
  ⟨2996630,3332758⟩
]

theorem screenA109300Block16032_16064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16032 screenA109300Boundary16064 screenA109300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16032 screenA109300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16064_16096 : List CellEndpoint := [
  ⟨2996589,3332723⟩,
  ⟨2996548,3332688⟩,
  ⟨2996507,3332654⟩,
  ⟨2996466,3332619⟩,
  ⟨2996426,3332584⟩,
  ⟨2996385,3332550⟩,
  ⟨2996344,3332515⟩,
  ⟨2996303,3332481⟩,
  ⟨2996263,3332446⟩,
  ⟨2996222,3332411⟩,
  ⟨2996181,3332377⟩,
  ⟨2996140,3332342⟩,
  ⟨2996099,3332307⟩,
  ⟨2996059,3332273⟩,
  ⟨2996018,3332238⟩,
  ⟨2995977,3332204⟩,
  ⟨2995936,3332169⟩,
  ⟨2995896,3332134⟩,
  ⟨2995855,3332100⟩,
  ⟨2995814,3332065⟩,
  ⟨2995773,3332031⟩,
  ⟨2995733,3331996⟩,
  ⟨2995692,3331961⟩,
  ⟨2995651,3331927⟩,
  ⟨2995610,3331892⟩,
  ⟨2995570,3331858⟩,
  ⟨2995529,3331823⟩,
  ⟨2995488,3331788⟩,
  ⟨2995447,3331754⟩,
  ⟨2995407,3331719⟩,
  ⟨2995366,3331685⟩,
  ⟨2995325,3331650⟩
]

theorem screenA109300Block16064_16096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16064 screenA109300Boundary16096 screenA109300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16064 screenA109300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16096_16128 : List CellEndpoint := [
  ⟨2995284,3331615⟩,
  ⟨2995244,3331581⟩,
  ⟨2995203,3331546⟩,
  ⟨2995162,3331512⟩,
  ⟨2995122,3331477⟩,
  ⟨2995081,3331443⟩,
  ⟨2995040,3331408⟩,
  ⟨2994999,3331373⟩,
  ⟨2994959,3331339⟩,
  ⟨2994918,3331304⟩,
  ⟨2994877,3331270⟩,
  ⟨2994837,3331235⟩,
  ⟨2994796,3331201⟩,
  ⟨2994755,3331166⟩,
  ⟨2994714,3331131⟩,
  ⟨2994674,3331097⟩,
  ⟨2994633,3331062⟩,
  ⟨2994592,3331028⟩,
  ⟨2994552,3330993⟩,
  ⟨2994511,3330959⟩,
  ⟨2994470,3330924⟩,
  ⟨2994430,3330890⟩,
  ⟨2994389,3330855⟩,
  ⟨2994348,3330820⟩,
  ⟨2994308,3330786⟩,
  ⟨2994267,3330751⟩,
  ⟨2994226,3330717⟩,
  ⟨2994185,3330682⟩,
  ⟨2994145,3330648⟩,
  ⟨2994104,3330613⟩,
  ⟨2994063,3330579⟩,
  ⟨2994023,3330544⟩
]

theorem screenA109300Block16096_16128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16096 screenA109300Boundary16128 screenA109300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16096 screenA109300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16128_16160 : List CellEndpoint := [
  ⟨2993982,3330510⟩,
  ⟨2993941,3330475⟩,
  ⟨2993901,3330441⟩,
  ⟨2993860,3330406⟩,
  ⟨2993819,3330372⟩,
  ⟨2993779,3330337⟩,
  ⟨2993738,3330303⟩,
  ⟨2993697,3330268⟩,
  ⟨2993657,3330234⟩,
  ⟨2993616,3330199⟩,
  ⟨2993575,3330165⟩,
  ⟨2993535,3330130⟩,
  ⟨2993494,3330096⟩,
  ⟨2993454,3330061⟩,
  ⟨2993413,3330027⟩,
  ⟨2993372,3329992⟩,
  ⟨2993332,3329958⟩,
  ⟨2993291,3329923⟩,
  ⟨2993250,3329889⟩,
  ⟨2993210,3329854⟩,
  ⟨2993169,3329820⟩,
  ⟨2993128,3329785⟩,
  ⟨2993088,3329751⟩,
  ⟨2993047,3329716⟩,
  ⟨2993006,3329682⟩,
  ⟨2992966,3329647⟩,
  ⟨2992925,3329613⟩,
  ⟨2992885,3329578⟩,
  ⟨2992844,3329544⟩,
  ⟨2992803,3329509⟩,
  ⟨2992763,3329475⟩,
  ⟨2992722,3329440⟩
]

theorem screenA109300Block16128_16160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16128 screenA109300Boundary16160 screenA109300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16128 screenA109300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16160_16192 : List CellEndpoint := [
  ⟨2992682,3329406⟩,
  ⟨2992641,3329371⟩,
  ⟨2992600,3329337⟩,
  ⟨2992560,3329302⟩,
  ⟨2992519,3329268⟩,
  ⟨2992478,3329234⟩,
  ⟨2992438,3329199⟩,
  ⟨2992397,3329165⟩,
  ⟨2992357,3329130⟩,
  ⟨2992316,3329096⟩,
  ⟨2992275,3329061⟩,
  ⟨2992235,3329027⟩,
  ⟨2992194,3328992⟩,
  ⟨2992154,3328958⟩,
  ⟨2992113,3328924⟩,
  ⟨2992073,3328889⟩,
  ⟨2992032,3328855⟩,
  ⟨2991991,3328820⟩,
  ⟨2991951,3328786⟩,
  ⟨2991910,3328751⟩,
  ⟨2991870,3328717⟩,
  ⟨2991829,3328682⟩,
  ⟨2991788,3328648⟩,
  ⟨2991748,3328614⟩,
  ⟨2991707,3328579⟩,
  ⟨2991667,3328545⟩,
  ⟨2991626,3328510⟩,
  ⟨2991586,3328476⟩,
  ⟨2991545,3328442⟩,
  ⟨2991504,3328407⟩,
  ⟨2991464,3328373⟩,
  ⟨2991423,3328338⟩
]

theorem screenA109300Block16160_16192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16160 screenA109300Boundary16192 screenA109300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16160 screenA109300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16192_16224 : List CellEndpoint := [
  ⟨2991383,3328304⟩,
  ⟨2991342,3328269⟩,
  ⟨2991302,3328235⟩,
  ⟨2991261,3328201⟩,
  ⟨2991220,3328166⟩,
  ⟨2991180,3328132⟩,
  ⟨2991139,3328097⟩,
  ⟨2991099,3328063⟩,
  ⟨2991058,3328029⟩,
  ⟨2991018,3327994⟩,
  ⟨2990977,3327960⟩,
  ⟨2990937,3327925⟩,
  ⟨2990896,3327891⟩,
  ⟨2990855,3327857⟩,
  ⟨2990815,3327822⟩,
  ⟨2990774,3327788⟩,
  ⟨2990734,3327754⟩,
  ⟨2990693,3327719⟩,
  ⟨2990653,3327685⟩,
  ⟨2990612,3327650⟩,
  ⟨2990572,3327616⟩,
  ⟨2990531,3327582⟩,
  ⟨2990491,3327547⟩,
  ⟨2990450,3327513⟩,
  ⟨2990410,3327479⟩,
  ⟨2990369,3327444⟩,
  ⟨2990329,3327410⟩,
  ⟨2990288,3327376⟩,
  ⟨2990248,3327341⟩,
  ⟨2990207,3327307⟩,
  ⟨2990166,3327272⟩,
  ⟨2990126,3327238⟩
]

theorem screenA109300Block16192_16224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16192 screenA109300Boundary16224 screenA109300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16192 screenA109300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16224_16256 : List CellEndpoint := [
  ⟨2990085,3327204⟩,
  ⟨2990045,3327169⟩,
  ⟨2990004,3327135⟩,
  ⟨2989964,3327101⟩,
  ⟨2989923,3327066⟩,
  ⟨2989883,3327032⟩,
  ⟨2989842,3326998⟩,
  ⟨2989802,3326963⟩,
  ⟨2989761,3326929⟩,
  ⟨2989721,3326895⟩,
  ⟨2989680,3326860⟩,
  ⟨2989640,3326826⟩,
  ⟨2989599,3326792⟩,
  ⟨2989559,3326757⟩,
  ⟨2989518,3326723⟩,
  ⟨2989478,3326689⟩,
  ⟨2989438,3326654⟩,
  ⟨2989397,3326620⟩,
  ⟨2989357,3326586⟩,
  ⟨2989316,3326551⟩,
  ⟨2989276,3326517⟩,
  ⟨2989235,3326483⟩,
  ⟨2989195,3326448⟩,
  ⟨2989154,3326414⟩,
  ⟨2989114,3326380⟩,
  ⟨2989073,3326346⟩,
  ⟨2989033,3326311⟩,
  ⟨2988992,3326277⟩,
  ⟨2988952,3326243⟩,
  ⟨2988911,3326208⟩,
  ⟨2988871,3326174⟩,
  ⟨2988831,3326140⟩
]

theorem screenA109300Block16224_16256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16224 screenA109300Boundary16256 screenA109300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16224 screenA109300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16256_16288 : List CellEndpoint := [
  ⟨2988790,3326105⟩,
  ⟨2988750,3326071⟩,
  ⟨2988709,3326037⟩,
  ⟨2988669,3326003⟩,
  ⟨2988628,3325968⟩,
  ⟨2988588,3325934⟩,
  ⟨2988547,3325900⟩,
  ⟨2988507,3325865⟩,
  ⟨2988466,3325831⟩,
  ⟨2988426,3325797⟩,
  ⟨2988386,3325763⟩,
  ⟨2988345,3325728⟩,
  ⟨2988305,3325694⟩,
  ⟨2988264,3325660⟩,
  ⟨2988224,3325626⟩,
  ⟨2988183,3325591⟩,
  ⟨2988143,3325557⟩,
  ⟨2988103,3325523⟩,
  ⟨2988062,3325489⟩,
  ⟨2988022,3325454⟩,
  ⟨2987981,3325420⟩,
  ⟨2987941,3325386⟩,
  ⟨2987901,3325351⟩,
  ⟨2987860,3325317⟩,
  ⟨2987820,3325283⟩,
  ⟨2987779,3325249⟩,
  ⟨2987739,3325214⟩,
  ⟨2987698,3325180⟩,
  ⟨2987658,3325146⟩,
  ⟨2987618,3325112⟩,
  ⟨2987577,3325078⟩,
  ⟨2987537,3325043⟩
]

theorem screenA109300Block16256_16288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16256 screenA109300Boundary16288 screenA109300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16256 screenA109300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16288_16320 : List CellEndpoint := [
  ⟨2987496,3325009⟩,
  ⟨2987456,3324975⟩,
  ⟨2987416,3324941⟩,
  ⟨2987375,3324906⟩,
  ⟨2987335,3324872⟩,
  ⟨2987295,3324838⟩,
  ⟨2987254,3324804⟩,
  ⟨2987214,3324769⟩,
  ⟨2987173,3324735⟩,
  ⟨2987133,3324701⟩,
  ⟨2987093,3324667⟩,
  ⟨2987052,3324633⟩,
  ⟨2987012,3324598⟩,
  ⟨2986971,3324564⟩,
  ⟨2986931,3324530⟩,
  ⟨2986891,3324496⟩,
  ⟨2986850,3324462⟩,
  ⟨2986810,3324427⟩,
  ⟨2986770,3324393⟩,
  ⟨2986729,3324359⟩,
  ⟨2986689,3324325⟩,
  ⟨2986649,3324291⟩,
  ⟨2986608,3324256⟩,
  ⟨2986568,3324222⟩,
  ⟨2986527,3324188⟩,
  ⟨2986487,3324154⟩,
  ⟨2986447,3324120⟩,
  ⟨2986406,3324085⟩,
  ⟨2986366,3324051⟩,
  ⟨2986326,3324017⟩,
  ⟨2986285,3323983⟩,
  ⟨2986245,3323949⟩
]

theorem screenA109300Block16288_16320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16288 screenA109300Boundary16320 screenA109300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16288 screenA109300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16320_16352 : List CellEndpoint := [
  ⟨2986205,3323914⟩,
  ⟨2986164,3323880⟩,
  ⟨2986124,3323846⟩,
  ⟨2986084,3323812⟩,
  ⟨2986043,3323778⟩,
  ⟨2986003,3323744⟩,
  ⟨2985963,3323709⟩,
  ⟨2985922,3323675⟩,
  ⟨2985882,3323641⟩,
  ⟨2985842,3323607⟩,
  ⟨2985801,3323573⟩,
  ⟨2985761,3323539⟩,
  ⟨2985721,3323504⟩,
  ⟨2985680,3323470⟩,
  ⟨2985640,3323436⟩,
  ⟨2985600,3323402⟩,
  ⟨2985559,3323368⟩,
  ⟨2985519,3323334⟩,
  ⟨2985479,3323300⟩,
  ⟨2985438,3323265⟩,
  ⟨2985398,3323231⟩,
  ⟨2985358,3323197⟩,
  ⟨2985318,3323163⟩,
  ⟨2985277,3323129⟩,
  ⟨2985237,3323095⟩,
  ⟨2985197,3323061⟩,
  ⟨2985156,3323026⟩,
  ⟨2985116,3322992⟩,
  ⟨2985076,3322958⟩,
  ⟨2985035,3322924⟩,
  ⟨2984995,3322890⟩,
  ⟨2984955,3322856⟩
]

theorem screenA109300Block16320_16352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16320 screenA109300Boundary16352 screenA109300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16320 screenA109300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows16352_16384 : List CellEndpoint := [
  ⟨2984914,3322822⟩,
  ⟨2984874,3322788⟩,
  ⟨2984834,3322753⟩,
  ⟨2984794,3322719⟩,
  ⟨2984753,3322685⟩,
  ⟨2984713,3322651⟩,
  ⟨2984673,3322617⟩,
  ⟨2984632,3322583⟩,
  ⟨2984592,3322549⟩,
  ⟨2984552,3322515⟩,
  ⟨2984512,3322481⟩,
  ⟨2984471,3322447⟩,
  ⟨2984431,3322412⟩,
  ⟨2984391,3322378⟩,
  ⟨2984351,3322344⟩,
  ⟨2984310,3322310⟩,
  ⟨2984270,3322276⟩,
  ⟨2984230,3322242⟩,
  ⟨2984189,3322208⟩,
  ⟨2984149,3322174⟩,
  ⟨2984109,3322140⟩,
  ⟨2984069,3322106⟩,
  ⟨2984028,3322072⟩,
  ⟨2983988,3322037⟩,
  ⟨2983948,3322003⟩,
  ⟨2983908,3321969⟩,
  ⟨2983867,3321935⟩,
  ⟨2983827,3321901⟩,
  ⟨2983787,3321867⟩,
  ⟨2983747,3321833⟩,
  ⟨2983706,3321799⟩,
  ⟨2983666,3321765⟩
]

theorem screenA109300Block16352_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16352 screenA109300Boundary16384 screenA109300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 16352 screenA109300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15872_15936 : List CellEndpoint := screenA109300Rows15872_15904++screenA109300Rows15904_15936
theorem screenA109300Block15872_15936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15872 screenA109300Boundary15936 screenA109300Rows15872_15936 :=
  screenA109300Block15872_15904.append screenA109300Block15904_15936

def screenA109300Rows15936_16000 : List CellEndpoint := screenA109300Rows15936_15968++screenA109300Rows15968_16000
theorem screenA109300Block15936_16000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15936 screenA109300Boundary16000 screenA109300Rows15936_16000 :=
  screenA109300Block15936_15968.append screenA109300Block15968_16000

def screenA109300Rows15872_16000 : List CellEndpoint := screenA109300Rows15872_15936++screenA109300Rows15936_16000
theorem screenA109300Block15872_16000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15872 screenA109300Boundary16000 screenA109300Rows15872_16000 :=
  screenA109300Block15872_15936.append screenA109300Block15936_16000

def screenA109300Rows16000_16064 : List CellEndpoint := screenA109300Rows16000_16032++screenA109300Rows16032_16064
theorem screenA109300Block16000_16064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16000 screenA109300Boundary16064 screenA109300Rows16000_16064 :=
  screenA109300Block16000_16032.append screenA109300Block16032_16064

def screenA109300Rows16064_16128 : List CellEndpoint := screenA109300Rows16064_16096++screenA109300Rows16096_16128
theorem screenA109300Block16064_16128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16064 screenA109300Boundary16128 screenA109300Rows16064_16128 :=
  screenA109300Block16064_16096.append screenA109300Block16096_16128

def screenA109300Rows16000_16128 : List CellEndpoint := screenA109300Rows16000_16064++screenA109300Rows16064_16128
theorem screenA109300Block16000_16128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16000 screenA109300Boundary16128 screenA109300Rows16000_16128 :=
  screenA109300Block16000_16064.append screenA109300Block16064_16128

def screenA109300Rows15872_16128 : List CellEndpoint := screenA109300Rows15872_16000++screenA109300Rows16000_16128
theorem screenA109300Block15872_16128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15872 screenA109300Boundary16128 screenA109300Rows15872_16128 :=
  screenA109300Block15872_16000.append screenA109300Block16000_16128

def screenA109300Rows16128_16192 : List CellEndpoint := screenA109300Rows16128_16160++screenA109300Rows16160_16192
theorem screenA109300Block16128_16192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16128 screenA109300Boundary16192 screenA109300Rows16128_16192 :=
  screenA109300Block16128_16160.append screenA109300Block16160_16192

def screenA109300Rows16192_16256 : List CellEndpoint := screenA109300Rows16192_16224++screenA109300Rows16224_16256
theorem screenA109300Block16192_16256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16192 screenA109300Boundary16256 screenA109300Rows16192_16256 :=
  screenA109300Block16192_16224.append screenA109300Block16224_16256

def screenA109300Rows16128_16256 : List CellEndpoint := screenA109300Rows16128_16192++screenA109300Rows16192_16256
theorem screenA109300Block16128_16256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16128 screenA109300Boundary16256 screenA109300Rows16128_16256 :=
  screenA109300Block16128_16192.append screenA109300Block16192_16256

def screenA109300Rows16256_16320 : List CellEndpoint := screenA109300Rows16256_16288++screenA109300Rows16288_16320
theorem screenA109300Block16256_16320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16256 screenA109300Boundary16320 screenA109300Rows16256_16320 :=
  screenA109300Block16256_16288.append screenA109300Block16288_16320

def screenA109300Rows16320_16384 : List CellEndpoint := screenA109300Rows16320_16352++screenA109300Rows16352_16384
theorem screenA109300Block16320_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16320 screenA109300Boundary16384 screenA109300Rows16320_16384 :=
  screenA109300Block16320_16352.append screenA109300Block16352_16384

def screenA109300Rows16256_16384 : List CellEndpoint := screenA109300Rows16256_16320++screenA109300Rows16320_16384
theorem screenA109300Block16256_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16256 screenA109300Boundary16384 screenA109300Rows16256_16384 :=
  screenA109300Block16256_16320.append screenA109300Block16320_16384

def screenA109300Rows16128_16384 : List CellEndpoint := screenA109300Rows16128_16256++screenA109300Rows16256_16384
theorem screenA109300Block16128_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary16128 screenA109300Boundary16384 screenA109300Rows16128_16384 :=
  screenA109300Block16128_16256.append screenA109300Block16256_16384

def screenA109300Rows15872_16384 : List CellEndpoint := screenA109300Rows15872_16128++screenA109300Rows16128_16384
theorem screenA109300Block15872_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15872 screenA109300Boundary16384 screenA109300Rows15872_16384 :=
  screenA109300Block15872_16128.append screenA109300Block16128_16384

end V8.RealModel.ScreenGrid
