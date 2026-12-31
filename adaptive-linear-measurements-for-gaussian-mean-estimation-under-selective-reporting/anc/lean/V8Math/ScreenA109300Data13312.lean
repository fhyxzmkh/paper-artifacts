import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows13312_13344 : List CellEndpoint := [
  ⟨3116295,3435903⟩,
  ⟨3116248,3435862⟩,
  ⟨3116202,3435822⟩,
  ⟨3116155,3435781⟩,
  ⟨3116109,3435740⟩,
  ⟨3116062,3435700⟩,
  ⟨3116016,3435659⟩,
  ⟨3115969,3435618⟩,
  ⟨3115922,3435578⟩,
  ⟨3115876,3435537⟩,
  ⟨3115829,3435496⟩,
  ⟨3115783,3435456⟩,
  ⟨3115736,3435415⟩,
  ⟨3115690,3435374⟩,
  ⟨3115643,3435334⟩,
  ⟨3115597,3435293⟩,
  ⟨3115550,3435252⟩,
  ⟨3115504,3435212⟩,
  ⟨3115457,3435171⟩,
  ⟨3115411,3435130⟩,
  ⟨3115364,3435090⟩,
  ⟨3115318,3435049⟩,
  ⟨3115271,3435008⟩,
  ⟨3115224,3434968⟩,
  ⟨3115178,3434927⟩,
  ⟨3115131,3434886⟩,
  ⟨3115085,3434846⟩,
  ⟨3115038,3434805⟩,
  ⟨3114992,3434764⟩,
  ⟨3114945,3434724⟩,
  ⟨3114899,3434683⟩,
  ⟨3114852,3434643⟩
]

theorem screenA109300Block13312_13344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary13344 screenA109300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13312 screenA109300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13344_13376 : List CellEndpoint := [
  ⟨3114806,3434602⟩,
  ⟨3114759,3434561⟩,
  ⟨3114713,3434521⟩,
  ⟨3114667,3434480⟩,
  ⟨3114620,3434439⟩,
  ⟨3114574,3434399⟩,
  ⟨3114527,3434358⟩,
  ⟨3114481,3434318⟩,
  ⟨3114434,3434277⟩,
  ⟨3114388,3434236⟩,
  ⟨3114341,3434196⟩,
  ⟨3114295,3434155⟩,
  ⟨3114248,3434115⟩,
  ⟨3114202,3434074⟩,
  ⟨3114155,3434034⟩,
  ⟨3114109,3433993⟩,
  ⟨3114062,3433952⟩,
  ⟨3114016,3433912⟩,
  ⟨3113970,3433871⟩,
  ⟨3113923,3433831⟩,
  ⟨3113877,3433790⟩,
  ⟨3113830,3433750⟩,
  ⟨3113784,3433709⟩,
  ⟨3113737,3433668⟩,
  ⟨3113691,3433628⟩,
  ⟨3113645,3433587⟩,
  ⟨3113598,3433547⟩,
  ⟨3113552,3433506⟩,
  ⟨3113505,3433466⟩,
  ⟨3113459,3433425⟩,
  ⟨3113412,3433385⟩,
  ⟨3113366,3433344⟩
]

theorem screenA109300Block13344_13376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13344 screenA109300Boundary13376 screenA109300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13344 screenA109300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13376_13408 : List CellEndpoint := [
  ⟨3113320,3433303⟩,
  ⟨3113273,3433263⟩,
  ⟨3113227,3433222⟩,
  ⟨3113180,3433182⟩,
  ⟨3113134,3433141⟩,
  ⟨3113088,3433101⟩,
  ⟨3113041,3433060⟩,
  ⟨3112995,3433020⟩,
  ⟨3112948,3432979⟩,
  ⟨3112902,3432939⟩,
  ⟨3112856,3432898⟩,
  ⟨3112809,3432858⟩,
  ⟨3112763,3432817⟩,
  ⟨3112717,3432777⟩,
  ⟨3112670,3432736⟩,
  ⟨3112624,3432696⟩,
  ⟨3112577,3432655⟩,
  ⟨3112531,3432615⟩,
  ⟨3112485,3432574⟩,
  ⟨3112438,3432534⟩,
  ⟨3112392,3432493⟩,
  ⟨3112346,3432453⟩,
  ⟨3112299,3432412⟩,
  ⟨3112253,3432372⟩,
  ⟨3112207,3432331⟩,
  ⟨3112160,3432291⟩,
  ⟨3112114,3432250⟩,
  ⟨3112068,3432210⟩,
  ⟨3112021,3432169⟩,
  ⟨3111975,3432129⟩,
  ⟨3111929,3432089⟩,
  ⟨3111882,3432048⟩
]

theorem screenA109300Block13376_13408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13376 screenA109300Boundary13408 screenA109300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13376 screenA109300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13408_13440 : List CellEndpoint := [
  ⟨3111836,3432008⟩,
  ⟨3111790,3431967⟩,
  ⟨3111743,3431927⟩,
  ⟨3111697,3431886⟩,
  ⟨3111651,3431846⟩,
  ⟨3111604,3431805⟩,
  ⟨3111558,3431765⟩,
  ⟨3111512,3431724⟩,
  ⟨3111465,3431684⟩,
  ⟨3111419,3431644⟩,
  ⟨3111373,3431603⟩,
  ⟨3111327,3431563⟩,
  ⟨3111280,3431522⟩,
  ⟨3111234,3431482⟩,
  ⟨3111188,3431442⟩,
  ⟨3111141,3431401⟩,
  ⟨3111095,3431361⟩,
  ⟨3111049,3431320⟩,
  ⟨3111002,3431280⟩,
  ⟨3110956,3431239⟩,
  ⟨3110910,3431199⟩,
  ⟨3110864,3431159⟩,
  ⟨3110817,3431118⟩,
  ⟨3110771,3431078⟩,
  ⟨3110725,3431037⟩,
  ⟨3110679,3430997⟩,
  ⟨3110632,3430957⟩,
  ⟨3110586,3430916⟩,
  ⟨3110540,3430876⟩,
  ⟨3110494,3430836⟩,
  ⟨3110447,3430795⟩,
  ⟨3110401,3430755⟩
]

theorem screenA109300Block13408_13440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13408 screenA109300Boundary13440 screenA109300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13408 screenA109300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13440_13472 : List CellEndpoint := [
  ⟨3110355,3430714⟩,
  ⟨3110308,3430674⟩,
  ⟨3110262,3430634⟩,
  ⟨3110216,3430593⟩,
  ⟨3110170,3430553⟩,
  ⟨3110123,3430513⟩,
  ⟨3110077,3430472⟩,
  ⟨3110031,3430432⟩,
  ⟨3109985,3430392⟩,
  ⟨3109939,3430351⟩,
  ⟨3109892,3430311⟩,
  ⟨3109846,3430271⟩,
  ⟨3109800,3430230⟩,
  ⟨3109754,3430190⟩,
  ⟨3109707,3430149⟩,
  ⟨3109661,3430109⟩,
  ⟨3109615,3430069⟩,
  ⟨3109569,3430029⟩,
  ⟨3109523,3429988⟩,
  ⟨3109476,3429948⟩,
  ⟨3109430,3429908⟩,
  ⟨3109384,3429867⟩,
  ⟨3109338,3429827⟩,
  ⟨3109292,3429787⟩,
  ⟨3109245,3429746⟩,
  ⟨3109199,3429706⟩,
  ⟨3109153,3429666⟩,
  ⟨3109107,3429625⟩,
  ⟨3109061,3429585⟩,
  ⟨3109014,3429545⟩,
  ⟨3108968,3429504⟩,
  ⟨3108922,3429464⟩
]

theorem screenA109300Block13440_13472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13440 screenA109300Boundary13472 screenA109300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13440 screenA109300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13472_13504 : List CellEndpoint := [
  ⟨3108876,3429424⟩,
  ⟨3108830,3429384⟩,
  ⟨3108784,3429343⟩,
  ⟨3108737,3429303⟩,
  ⟨3108691,3429263⟩,
  ⟨3108645,3429222⟩,
  ⟨3108599,3429182⟩,
  ⟨3108553,3429142⟩,
  ⟨3108507,3429102⟩,
  ⟨3108460,3429061⟩,
  ⟨3108414,3429021⟩,
  ⟨3108368,3428981⟩,
  ⟨3108322,3428941⟩,
  ⟨3108276,3428900⟩,
  ⟨3108230,3428860⟩,
  ⟨3108184,3428820⟩,
  ⟨3108137,3428780⟩,
  ⟨3108091,3428739⟩,
  ⟨3108045,3428699⟩,
  ⟨3107999,3428659⟩,
  ⟨3107953,3428619⟩,
  ⟨3107907,3428578⟩,
  ⟨3107861,3428538⟩,
  ⟨3107815,3428498⟩,
  ⟨3107769,3428458⟩,
  ⟨3107722,3428418⟩,
  ⟨3107676,3428377⟩,
  ⟨3107630,3428337⟩,
  ⟨3107584,3428297⟩,
  ⟨3107538,3428257⟩,
  ⟨3107492,3428216⟩,
  ⟨3107446,3428176⟩
]

theorem screenA109300Block13472_13504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13472 screenA109300Boundary13504 screenA109300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13472 screenA109300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13504_13536 : List CellEndpoint := [
  ⟨3107400,3428136⟩,
  ⟨3107354,3428096⟩,
  ⟨3107308,3428056⟩,
  ⟨3107261,3428015⟩,
  ⟨3107215,3427975⟩,
  ⟨3107169,3427935⟩,
  ⟨3107123,3427895⟩,
  ⟨3107077,3427855⟩,
  ⟨3107031,3427814⟩,
  ⟨3106985,3427774⟩,
  ⟨3106939,3427734⟩,
  ⟨3106893,3427694⟩,
  ⟨3106847,3427654⟩,
  ⟨3106801,3427614⟩,
  ⟨3106755,3427573⟩,
  ⟨3106709,3427533⟩,
  ⟨3106663,3427493⟩,
  ⟨3106617,3427453⟩,
  ⟨3106571,3427413⟩,
  ⟨3106525,3427373⟩,
  ⟨3106478,3427332⟩,
  ⟨3106432,3427292⟩,
  ⟨3106386,3427252⟩,
  ⟨3106340,3427212⟩,
  ⟨3106294,3427172⟩,
  ⟨3106248,3427132⟩,
  ⟨3106202,3427092⟩,
  ⟨3106156,3427051⟩,
  ⟨3106110,3427011⟩,
  ⟨3106064,3426971⟩,
  ⟨3106018,3426931⟩,
  ⟨3105972,3426891⟩
]

theorem screenA109300Block13504_13536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13504 screenA109300Boundary13536 screenA109300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13504 screenA109300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13536_13568 : List CellEndpoint := [
  ⟨3105926,3426851⟩,
  ⟨3105880,3426811⟩,
  ⟨3105834,3426770⟩,
  ⟨3105788,3426730⟩,
  ⟨3105742,3426690⟩,
  ⟨3105696,3426650⟩,
  ⟨3105650,3426610⟩,
  ⟨3105604,3426570⟩,
  ⟨3105558,3426530⟩,
  ⟨3105512,3426490⟩,
  ⟨3105466,3426450⟩,
  ⟨3105420,3426410⟩,
  ⟨3105374,3426369⟩,
  ⟨3105328,3426329⟩,
  ⟨3105282,3426289⟩,
  ⟨3105236,3426249⟩,
  ⟨3105190,3426209⟩,
  ⟨3105144,3426169⟩,
  ⟨3105098,3426129⟩,
  ⟨3105052,3426089⟩,
  ⟨3105006,3426049⟩,
  ⟨3104960,3426009⟩,
  ⟨3104914,3425969⟩,
  ⟨3104869,3425929⟩,
  ⟨3104823,3425889⟩,
  ⟨3104777,3425848⟩,
  ⟨3104731,3425808⟩,
  ⟨3104685,3425768⟩,
  ⟨3104639,3425728⟩,
  ⟨3104593,3425688⟩,
  ⟨3104547,3425648⟩,
  ⟨3104501,3425608⟩
]

theorem screenA109300Block13536_13568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13536 screenA109300Boundary13568 screenA109300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13536 screenA109300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13568_13600 : List CellEndpoint := [
  ⟨3104455,3425568⟩,
  ⟨3104409,3425528⟩,
  ⟨3104363,3425488⟩,
  ⟨3104317,3425448⟩,
  ⟨3104271,3425408⟩,
  ⟨3104225,3425368⟩,
  ⟨3104179,3425328⟩,
  ⟨3104134,3425288⟩,
  ⟨3104088,3425248⟩,
  ⟨3104042,3425208⟩,
  ⟨3103996,3425168⟩,
  ⟨3103950,3425128⟩,
  ⟨3103904,3425088⟩,
  ⟨3103858,3425048⟩,
  ⟨3103812,3425008⟩,
  ⟨3103766,3424968⟩,
  ⟨3103720,3424928⟩,
  ⟨3103674,3424888⟩,
  ⟨3103629,3424848⟩,
  ⟨3103583,3424808⟩,
  ⟨3103537,3424768⟩,
  ⟨3103491,3424728⟩,
  ⟨3103445,3424688⟩,
  ⟨3103399,3424648⟩,
  ⟨3103353,3424608⟩,
  ⟨3103307,3424568⟩,
  ⟨3103262,3424528⟩,
  ⟨3103216,3424488⟩,
  ⟨3103170,3424448⟩,
  ⟨3103124,3424408⟩,
  ⟨3103078,3424368⟩,
  ⟨3103032,3424328⟩
]

theorem screenA109300Block13568_13600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13568 screenA109300Boundary13600 screenA109300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13568 screenA109300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13600_13632 : List CellEndpoint := [
  ⟨3102986,3424288⟩,
  ⟨3102941,3424248⟩,
  ⟨3102895,3424208⟩,
  ⟨3102849,3424168⟩,
  ⟨3102803,3424128⟩,
  ⟨3102757,3424088⟩,
  ⟨3102711,3424048⟩,
  ⟨3102665,3424008⟩,
  ⟨3102620,3423968⟩,
  ⟨3102574,3423928⟩,
  ⟨3102528,3423889⟩,
  ⟨3102482,3423849⟩,
  ⟨3102436,3423809⟩,
  ⟨3102390,3423769⟩,
  ⟨3102345,3423729⟩,
  ⟨3102299,3423689⟩,
  ⟨3102253,3423649⟩,
  ⟨3102207,3423609⟩,
  ⟨3102161,3423569⟩,
  ⟨3102116,3423529⟩,
  ⟨3102070,3423489⟩,
  ⟨3102024,3423449⟩,
  ⟨3101978,3423410⟩,
  ⟨3101932,3423370⟩,
  ⟨3101887,3423330⟩,
  ⟨3101841,3423290⟩,
  ⟨3101795,3423250⟩,
  ⟨3101749,3423210⟩,
  ⟨3101703,3423170⟩,
  ⟨3101658,3423130⟩,
  ⟨3101612,3423090⟩,
  ⟨3101566,3423050⟩
]

theorem screenA109300Block13600_13632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13600 screenA109300Boundary13632 screenA109300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13600 screenA109300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13632_13664 : List CellEndpoint := [
  ⟨3101520,3423011⟩,
  ⟨3101474,3422971⟩,
  ⟨3101429,3422931⟩,
  ⟨3101383,3422891⟩,
  ⟨3101337,3422851⟩,
  ⟨3101291,3422811⟩,
  ⟨3101246,3422771⟩,
  ⟨3101200,3422731⟩,
  ⟨3101154,3422692⟩,
  ⟨3101108,3422652⟩,
  ⟨3101063,3422612⟩,
  ⟨3101017,3422572⟩,
  ⟨3100971,3422532⟩,
  ⟨3100925,3422492⟩,
  ⟨3100880,3422452⟩,
  ⟨3100834,3422413⟩,
  ⟨3100788,3422373⟩,
  ⟨3100742,3422333⟩,
  ⟨3100697,3422293⟩,
  ⟨3100651,3422253⟩,
  ⟨3100605,3422213⟩,
  ⟨3100559,3422174⟩,
  ⟨3100514,3422134⟩,
  ⟨3100468,3422094⟩,
  ⟨3100422,3422054⟩,
  ⟨3100377,3422014⟩,
  ⟨3100331,3421975⟩,
  ⟨3100285,3421935⟩,
  ⟨3100239,3421895⟩,
  ⟨3100194,3421855⟩,
  ⟨3100148,3421815⟩,
  ⟨3100102,3421775⟩
]

theorem screenA109300Block13632_13664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13632 screenA109300Boundary13664 screenA109300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13632 screenA109300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13664_13696 : List CellEndpoint := [
  ⟨3100057,3421736⟩,
  ⟨3100011,3421696⟩,
  ⟨3099965,3421656⟩,
  ⟨3099919,3421616⟩,
  ⟨3099874,3421577⟩,
  ⟨3099828,3421537⟩,
  ⟨3099782,3421497⟩,
  ⟨3099737,3421457⟩,
  ⟨3099691,3421417⟩,
  ⟨3099645,3421378⟩,
  ⟨3099600,3421338⟩,
  ⟨3099554,3421298⟩,
  ⟨3099508,3421258⟩,
  ⟨3099463,3421219⟩,
  ⟨3099417,3421179⟩,
  ⟨3099371,3421139⟩,
  ⟨3099326,3421099⟩,
  ⟨3099280,3421059⟩,
  ⟨3099234,3421020⟩,
  ⟨3099189,3420980⟩,
  ⟨3099143,3420940⟩,
  ⟨3099097,3420900⟩,
  ⟨3099052,3420861⟩,
  ⟨3099006,3420821⟩,
  ⟨3098960,3420781⟩,
  ⟨3098915,3420741⟩,
  ⟨3098869,3420702⟩,
  ⟨3098823,3420662⟩,
  ⟨3098778,3420622⟩,
  ⟨3098732,3420583⟩,
  ⟨3098686,3420543⟩,
  ⟨3098641,3420503⟩
]

theorem screenA109300Block13664_13696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13664 screenA109300Boundary13696 screenA109300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13664 screenA109300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13696_13728 : List CellEndpoint := [
  ⟨3098595,3420463⟩,
  ⟨3098550,3420424⟩,
  ⟨3098504,3420384⟩,
  ⟨3098458,3420344⟩,
  ⟨3098413,3420305⟩,
  ⟨3098367,3420265⟩,
  ⟨3098322,3420225⟩,
  ⟨3098276,3420185⟩,
  ⟨3098230,3420146⟩,
  ⟨3098185,3420106⟩,
  ⟨3098139,3420066⟩,
  ⟨3098093,3420027⟩,
  ⟨3098048,3419987⟩,
  ⟨3098002,3419947⟩,
  ⟨3097957,3419908⟩,
  ⟨3097911,3419868⟩,
  ⟨3097866,3419828⟩,
  ⟨3097820,3419789⟩,
  ⟨3097774,3419749⟩,
  ⟨3097729,3419709⟩,
  ⟨3097683,3419669⟩,
  ⟨3097638,3419630⟩,
  ⟨3097592,3419590⟩,
  ⟨3097547,3419550⟩,
  ⟨3097501,3419511⟩,
  ⟨3097455,3419471⟩,
  ⟨3097410,3419432⟩,
  ⟨3097364,3419392⟩,
  ⟨3097319,3419352⟩,
  ⟨3097273,3419313⟩,
  ⟨3097228,3419273⟩,
  ⟨3097182,3419233⟩
]

theorem screenA109300Block13696_13728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13696 screenA109300Boundary13728 screenA109300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13696 screenA109300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13728_13760 : List CellEndpoint := [
  ⟨3097137,3419194⟩,
  ⟨3097091,3419154⟩,
  ⟨3097045,3419114⟩,
  ⟨3097000,3419075⟩,
  ⟨3096954,3419035⟩,
  ⟨3096909,3418995⟩,
  ⟨3096863,3418956⟩,
  ⟨3096818,3418916⟩,
  ⟨3096772,3418877⟩,
  ⟨3096727,3418837⟩,
  ⟨3096681,3418797⟩,
  ⟨3096636,3418758⟩,
  ⟨3096590,3418718⟩,
  ⟨3096545,3418679⟩,
  ⟨3096499,3418639⟩,
  ⟨3096454,3418599⟩,
  ⟨3096408,3418560⟩,
  ⟨3096363,3418520⟩,
  ⟨3096317,3418481⟩,
  ⟨3096272,3418441⟩,
  ⟨3096226,3418401⟩,
  ⟨3096181,3418362⟩,
  ⟨3096135,3418322⟩,
  ⟨3096090,3418283⟩,
  ⟨3096044,3418243⟩,
  ⟨3095999,3418203⟩,
  ⟨3095953,3418164⟩,
  ⟨3095908,3418124⟩,
  ⟨3095862,3418085⟩,
  ⟨3095817,3418045⟩,
  ⟨3095771,3418006⟩,
  ⟨3095726,3417966⟩
]

theorem screenA109300Block13728_13760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13728 screenA109300Boundary13760 screenA109300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13728 screenA109300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13760_13792 : List CellEndpoint := [
  ⟨3095680,3417926⟩,
  ⟨3095635,3417887⟩,
  ⟨3095589,3417847⟩,
  ⟨3095544,3417808⟩,
  ⟨3095498,3417768⟩,
  ⟨3095453,3417729⟩,
  ⟨3095408,3417689⟩,
  ⟨3095362,3417650⟩,
  ⟨3095317,3417610⟩,
  ⟨3095271,3417570⟩,
  ⟨3095226,3417531⟩,
  ⟨3095180,3417491⟩,
  ⟨3095135,3417452⟩,
  ⟨3095089,3417412⟩,
  ⟨3095044,3417373⟩,
  ⟨3094998,3417333⟩,
  ⟨3094953,3417294⟩,
  ⟨3094908,3417254⟩,
  ⟨3094862,3417215⟩,
  ⟨3094817,3417175⟩,
  ⟨3094771,3417136⟩,
  ⟨3094726,3417096⟩,
  ⟨3094680,3417057⟩,
  ⟨3094635,3417017⟩,
  ⟨3094590,3416978⟩,
  ⟨3094544,3416938⟩,
  ⟨3094499,3416899⟩,
  ⟨3094453,3416859⟩,
  ⟨3094408,3416820⟩,
  ⟨3094363,3416780⟩,
  ⟨3094317,3416741⟩,
  ⟨3094272,3416701⟩
]

theorem screenA109300Block13760_13792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13760 screenA109300Boundary13792 screenA109300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13760 screenA109300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13792_13824 : List CellEndpoint := [
  ⟨3094226,3416662⟩,
  ⟨3094181,3416622⟩,
  ⟨3094136,3416583⟩,
  ⟨3094090,3416543⟩,
  ⟨3094045,3416504⟩,
  ⟨3093999,3416464⟩,
  ⟨3093954,3416425⟩,
  ⟨3093909,3416385⟩,
  ⟨3093863,3416346⟩,
  ⟨3093818,3416307⟩,
  ⟨3093772,3416267⟩,
  ⟨3093727,3416228⟩,
  ⟨3093682,3416188⟩,
  ⟨3093636,3416149⟩,
  ⟨3093591,3416109⟩,
  ⟨3093546,3416070⟩,
  ⟨3093500,3416030⟩,
  ⟨3093455,3415991⟩,
  ⟨3093410,3415951⟩,
  ⟨3093364,3415912⟩,
  ⟨3093319,3415873⟩,
  ⟨3093273,3415833⟩,
  ⟨3093228,3415794⟩,
  ⟨3093183,3415754⟩,
  ⟨3093137,3415715⟩,
  ⟨3093092,3415675⟩,
  ⟨3093047,3415636⟩,
  ⟨3093001,3415597⟩,
  ⟨3092956,3415557⟩,
  ⟨3092911,3415518⟩,
  ⟨3092865,3415478⟩,
  ⟨3092820,3415439⟩
]

theorem screenA109300Block13792_13824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13792 screenA109300Boundary13824 screenA109300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13792 screenA109300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13312_13376 : List CellEndpoint := screenA109300Rows13312_13344++screenA109300Rows13344_13376
theorem screenA109300Block13312_13376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary13376 screenA109300Rows13312_13376 :=
  screenA109300Block13312_13344.append screenA109300Block13344_13376

def screenA109300Rows13376_13440 : List CellEndpoint := screenA109300Rows13376_13408++screenA109300Rows13408_13440
theorem screenA109300Block13376_13440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13376 screenA109300Boundary13440 screenA109300Rows13376_13440 :=
  screenA109300Block13376_13408.append screenA109300Block13408_13440

def screenA109300Rows13312_13440 : List CellEndpoint := screenA109300Rows13312_13376++screenA109300Rows13376_13440
theorem screenA109300Block13312_13440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary13440 screenA109300Rows13312_13440 :=
  screenA109300Block13312_13376.append screenA109300Block13376_13440

def screenA109300Rows13440_13504 : List CellEndpoint := screenA109300Rows13440_13472++screenA109300Rows13472_13504
theorem screenA109300Block13440_13504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13440 screenA109300Boundary13504 screenA109300Rows13440_13504 :=
  screenA109300Block13440_13472.append screenA109300Block13472_13504

def screenA109300Rows13504_13568 : List CellEndpoint := screenA109300Rows13504_13536++screenA109300Rows13536_13568
theorem screenA109300Block13504_13568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13504 screenA109300Boundary13568 screenA109300Rows13504_13568 :=
  screenA109300Block13504_13536.append screenA109300Block13536_13568

def screenA109300Rows13440_13568 : List CellEndpoint := screenA109300Rows13440_13504++screenA109300Rows13504_13568
theorem screenA109300Block13440_13568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13440 screenA109300Boundary13568 screenA109300Rows13440_13568 :=
  screenA109300Block13440_13504.append screenA109300Block13504_13568

def screenA109300Rows13312_13568 : List CellEndpoint := screenA109300Rows13312_13440++screenA109300Rows13440_13568
theorem screenA109300Block13312_13568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary13568 screenA109300Rows13312_13568 :=
  screenA109300Block13312_13440.append screenA109300Block13440_13568

def screenA109300Rows13568_13632 : List CellEndpoint := screenA109300Rows13568_13600++screenA109300Rows13600_13632
theorem screenA109300Block13568_13632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13568 screenA109300Boundary13632 screenA109300Rows13568_13632 :=
  screenA109300Block13568_13600.append screenA109300Block13600_13632

def screenA109300Rows13632_13696 : List CellEndpoint := screenA109300Rows13632_13664++screenA109300Rows13664_13696
theorem screenA109300Block13632_13696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13632 screenA109300Boundary13696 screenA109300Rows13632_13696 :=
  screenA109300Block13632_13664.append screenA109300Block13664_13696

def screenA109300Rows13568_13696 : List CellEndpoint := screenA109300Rows13568_13632++screenA109300Rows13632_13696
theorem screenA109300Block13568_13696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13568 screenA109300Boundary13696 screenA109300Rows13568_13696 :=
  screenA109300Block13568_13632.append screenA109300Block13632_13696

def screenA109300Rows13696_13760 : List CellEndpoint := screenA109300Rows13696_13728++screenA109300Rows13728_13760
theorem screenA109300Block13696_13760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13696 screenA109300Boundary13760 screenA109300Rows13696_13760 :=
  screenA109300Block13696_13728.append screenA109300Block13728_13760

def screenA109300Rows13760_13824 : List CellEndpoint := screenA109300Rows13760_13792++screenA109300Rows13792_13824
theorem screenA109300Block13760_13824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13760 screenA109300Boundary13824 screenA109300Rows13760_13824 :=
  screenA109300Block13760_13792.append screenA109300Block13792_13824

def screenA109300Rows13696_13824 : List CellEndpoint := screenA109300Rows13696_13760++screenA109300Rows13760_13824
theorem screenA109300Block13696_13824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13696 screenA109300Boundary13824 screenA109300Rows13696_13824 :=
  screenA109300Block13696_13760.append screenA109300Block13760_13824

def screenA109300Rows13568_13824 : List CellEndpoint := screenA109300Rows13568_13696++screenA109300Rows13696_13824
theorem screenA109300Block13568_13824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13568 screenA109300Boundary13824 screenA109300Rows13568_13824 :=
  screenA109300Block13568_13696.append screenA109300Block13696_13824

def screenA109300Rows13312_13824 : List CellEndpoint := screenA109300Rows13312_13568++screenA109300Rows13568_13824
theorem screenA109300Block13312_13824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary13824 screenA109300Rows13312_13824 :=
  screenA109300Block13312_13568.append screenA109300Block13568_13824

end V8.RealModel.ScreenGrid
