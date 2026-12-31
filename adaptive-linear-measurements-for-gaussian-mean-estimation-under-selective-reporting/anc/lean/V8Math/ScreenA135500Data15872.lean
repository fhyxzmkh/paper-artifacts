import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows15872_15904 : List CellEndpoint := [
  ⟨3075135,3402912⟩,
  ⟨3075095,3402878⟩,
  ⟨3075055,3402843⟩,
  ⟨3075015,3402809⟩,
  ⟨3074975,3402774⟩,
  ⟨3074935,3402740⟩,
  ⟨3074895,3402706⟩,
  ⟨3074854,3402671⟩,
  ⟨3074814,3402637⟩,
  ⟨3074774,3402602⟩,
  ⟨3074734,3402568⟩,
  ⟨3074694,3402533⟩,
  ⟨3074654,3402499⟩,
  ⟨3074614,3402465⟩,
  ⟨3074574,3402430⟩,
  ⟨3074533,3402396⟩,
  ⟨3074493,3402361⟩,
  ⟨3074453,3402327⟩,
  ⟨3074413,3402293⟩,
  ⟨3074373,3402258⟩,
  ⟨3074333,3402224⟩,
  ⟨3074293,3402189⟩,
  ⟨3074253,3402155⟩,
  ⟨3074213,3402121⟩,
  ⟨3074173,3402086⟩,
  ⟨3074132,3402052⟩,
  ⟨3074092,3402018⟩,
  ⟨3074052,3401983⟩,
  ⟨3074012,3401949⟩,
  ⟨3073972,3401914⟩,
  ⟨3073932,3401880⟩,
  ⟨3073892,3401846⟩
]

theorem screenA135500Block15872_15904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15872 screenA135500Boundary15904 screenA135500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15872 screenA135500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15904_15936 : List CellEndpoint := [
  ⟨3073852,3401811⟩,
  ⟨3073812,3401777⟩,
  ⟨3073772,3401743⟩,
  ⟨3073732,3401708⟩,
  ⟨3073692,3401674⟩,
  ⟨3073651,3401639⟩,
  ⟨3073611,3401605⟩,
  ⟨3073571,3401571⟩,
  ⟨3073531,3401536⟩,
  ⟨3073491,3401502⟩,
  ⟨3073451,3401468⟩,
  ⟨3073411,3401433⟩,
  ⟨3073371,3401399⟩,
  ⟨3073331,3401365⟩,
  ⟨3073291,3401330⟩,
  ⟨3073251,3401296⟩,
  ⟨3073211,3401262⟩,
  ⟨3073171,3401227⟩,
  ⟨3073131,3401193⟩,
  ⟨3073091,3401159⟩,
  ⟨3073051,3401124⟩,
  ⟨3073011,3401090⟩,
  ⟨3072971,3401056⟩,
  ⟨3072930,3401021⟩,
  ⟨3072890,3400987⟩,
  ⟨3072850,3400953⟩,
  ⟨3072810,3400918⟩,
  ⟨3072770,3400884⟩,
  ⟨3072730,3400850⟩,
  ⟨3072690,3400815⟩,
  ⟨3072650,3400781⟩,
  ⟨3072610,3400747⟩
]

theorem screenA135500Block15904_15936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15904 screenA135500Boundary15936 screenA135500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15904 screenA135500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15936_15968 : List CellEndpoint := [
  ⟨3072570,3400712⟩,
  ⟨3072530,3400678⟩,
  ⟨3072490,3400644⟩,
  ⟨3072450,3400609⟩,
  ⟨3072410,3400575⟩,
  ⟨3072370,3400541⟩,
  ⟨3072330,3400507⟩,
  ⟨3072290,3400472⟩,
  ⟨3072250,3400438⟩,
  ⟨3072210,3400404⟩,
  ⟨3072170,3400369⟩,
  ⟨3072130,3400335⟩,
  ⟨3072090,3400301⟩,
  ⟨3072050,3400267⟩,
  ⟨3072010,3400232⟩,
  ⟨3071970,3400198⟩,
  ⟨3071930,3400164⟩,
  ⟨3071890,3400129⟩,
  ⟨3071850,3400095⟩,
  ⟨3071810,3400061⟩,
  ⟨3071770,3400027⟩,
  ⟨3071730,3399992⟩,
  ⟨3071690,3399958⟩,
  ⟨3071650,3399924⟩,
  ⟨3071610,3399889⟩,
  ⟨3071570,3399855⟩,
  ⟨3071530,3399821⟩,
  ⟨3071490,3399787⟩,
  ⟨3071450,3399752⟩,
  ⟨3071410,3399718⟩,
  ⟨3071370,3399684⟩,
  ⟨3071330,3399650⟩
]

theorem screenA135500Block15936_15968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15936 screenA135500Boundary15968 screenA135500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15936 screenA135500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15968_16000 : List CellEndpoint := [
  ⟨3071290,3399615⟩,
  ⟨3071250,3399581⟩,
  ⟨3071210,3399547⟩,
  ⟨3071171,3399513⟩,
  ⟨3071131,3399478⟩,
  ⟨3071091,3399444⟩,
  ⟨3071051,3399410⟩,
  ⟨3071011,3399376⟩,
  ⟨3070971,3399341⟩,
  ⟨3070931,3399307⟩,
  ⟨3070891,3399273⟩,
  ⟨3070851,3399239⟩,
  ⟨3070811,3399205⟩,
  ⟨3070771,3399170⟩,
  ⟨3070731,3399136⟩,
  ⟨3070691,3399102⟩,
  ⟨3070651,3399068⟩,
  ⟨3070611,3399033⟩,
  ⟨3070571,3398999⟩,
  ⟨3070531,3398965⟩,
  ⟨3070491,3398931⟩,
  ⟨3070452,3398897⟩,
  ⟨3070412,3398862⟩,
  ⟨3070372,3398828⟩,
  ⟨3070332,3398794⟩,
  ⟨3070292,3398760⟩,
  ⟨3070252,3398726⟩,
  ⟨3070212,3398691⟩,
  ⟨3070172,3398657⟩,
  ⟨3070132,3398623⟩,
  ⟨3070092,3398589⟩,
  ⟨3070052,3398555⟩
]

theorem screenA135500Block15968_16000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15968 screenA135500Boundary16000 screenA135500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15968 screenA135500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16000_16032 : List CellEndpoint := [
  ⟨3070012,3398520⟩,
  ⟨3069973,3398486⟩,
  ⟨3069933,3398452⟩,
  ⟨3069893,3398418⟩,
  ⟨3069853,3398384⟩,
  ⟨3069813,3398349⟩,
  ⟨3069773,3398315⟩,
  ⟨3069733,3398281⟩,
  ⟨3069693,3398247⟩,
  ⟨3069653,3398213⟩,
  ⟨3069613,3398179⟩,
  ⟨3069574,3398144⟩,
  ⟨3069534,3398110⟩,
  ⟨3069494,3398076⟩,
  ⟨3069454,3398042⟩,
  ⟨3069414,3398008⟩,
  ⟨3069374,3397973⟩,
  ⟨3069334,3397939⟩,
  ⟨3069294,3397905⟩,
  ⟨3069255,3397871⟩,
  ⟨3069215,3397837⟩,
  ⟨3069175,3397803⟩,
  ⟨3069135,3397769⟩,
  ⟨3069095,3397734⟩,
  ⟨3069055,3397700⟩,
  ⟨3069015,3397666⟩,
  ⟨3068975,3397632⟩,
  ⟨3068936,3397598⟩,
  ⟨3068896,3397564⟩,
  ⟨3068856,3397530⟩,
  ⟨3068816,3397495⟩,
  ⟨3068776,3397461⟩
]

theorem screenA135500Block16000_16032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16000 screenA135500Boundary16032 screenA135500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16000 screenA135500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16032_16064 : List CellEndpoint := [
  ⟨3068736,3397427⟩,
  ⟨3068696,3397393⟩,
  ⟨3068657,3397359⟩,
  ⟨3068617,3397325⟩,
  ⟨3068577,3397291⟩,
  ⟨3068537,3397256⟩,
  ⟨3068497,3397222⟩,
  ⟨3068457,3397188⟩,
  ⟨3068418,3397154⟩,
  ⟨3068378,3397120⟩,
  ⟨3068338,3397086⟩,
  ⟨3068298,3397052⟩,
  ⟨3068258,3397018⟩,
  ⟨3068218,3396984⟩,
  ⟨3068179,3396949⟩,
  ⟨3068139,3396915⟩,
  ⟨3068099,3396881⟩,
  ⟨3068059,3396847⟩,
  ⟨3068019,3396813⟩,
  ⟨3067979,3396779⟩,
  ⟨3067940,3396745⟩,
  ⟨3067900,3396711⟩,
  ⟨3067860,3396677⟩,
  ⟨3067820,3396643⟩,
  ⟨3067780,3396608⟩,
  ⟨3067741,3396574⟩,
  ⟨3067701,3396540⟩,
  ⟨3067661,3396506⟩,
  ⟨3067621,3396472⟩,
  ⟨3067581,3396438⟩,
  ⟨3067542,3396404⟩,
  ⟨3067502,3396370⟩
]

theorem screenA135500Block16032_16064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16032 screenA135500Boundary16064 screenA135500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16032 screenA135500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16064_16096 : List CellEndpoint := [
  ⟨3067462,3396336⟩,
  ⟨3067422,3396302⟩,
  ⟨3067382,3396268⟩,
  ⟨3067343,3396234⟩,
  ⟨3067303,3396199⟩,
  ⟨3067263,3396165⟩,
  ⟨3067223,3396131⟩,
  ⟨3067183,3396097⟩,
  ⟨3067144,3396063⟩,
  ⟨3067104,3396029⟩,
  ⟨3067064,3395995⟩,
  ⟨3067024,3395961⟩,
  ⟨3066984,3395927⟩,
  ⟨3066945,3395893⟩,
  ⟨3066905,3395859⟩,
  ⟨3066865,3395825⟩,
  ⟨3066825,3395791⟩,
  ⟨3066786,3395757⟩,
  ⟨3066746,3395723⟩,
  ⟨3066706,3395689⟩,
  ⟨3066666,3395655⟩,
  ⟨3066627,3395621⟩,
  ⟨3066587,3395587⟩,
  ⟨3066547,3395553⟩,
  ⟨3066507,3395519⟩,
  ⟨3066468,3395484⟩,
  ⟨3066428,3395450⟩,
  ⟨3066388,3395416⟩,
  ⟨3066348,3395382⟩,
  ⟨3066309,3395348⟩,
  ⟨3066269,3395314⟩,
  ⟨3066229,3395280⟩
]

theorem screenA135500Block16064_16096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16064 screenA135500Boundary16096 screenA135500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16064 screenA135500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16096_16128 : List CellEndpoint := [
  ⟨3066189,3395246⟩,
  ⟨3066150,3395212⟩,
  ⟨3066110,3395178⟩,
  ⟨3066070,3395144⟩,
  ⟨3066030,3395110⟩,
  ⟨3065991,3395076⟩,
  ⟨3065951,3395042⟩,
  ⟨3065911,3395008⟩,
  ⟨3065871,3394974⟩,
  ⟨3065832,3394940⟩,
  ⟨3065792,3394906⟩,
  ⟨3065752,3394872⟩,
  ⟨3065713,3394838⟩,
  ⟨3065673,3394804⟩,
  ⟨3065633,3394770⟩,
  ⟨3065593,3394736⟩,
  ⟨3065554,3394702⟩,
  ⟨3065514,3394668⟩,
  ⟨3065474,3394634⟩,
  ⟨3065435,3394600⟩,
  ⟨3065395,3394566⟩,
  ⟨3065355,3394532⟩,
  ⟨3065315,3394498⟩,
  ⟨3065276,3394464⟩,
  ⟨3065236,3394430⟩,
  ⟨3065196,3394396⟩,
  ⟨3065157,3394362⟩,
  ⟨3065117,3394329⟩,
  ⟨3065077,3394295⟩,
  ⟨3065038,3394261⟩,
  ⟨3064998,3394227⟩,
  ⟨3064958,3394193⟩
]

theorem screenA135500Block16096_16128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16096 screenA135500Boundary16128 screenA135500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16096 screenA135500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16128_16160 : List CellEndpoint := [
  ⟨3064918,3394159⟩,
  ⟨3064879,3394125⟩,
  ⟨3064839,3394091⟩,
  ⟨3064799,3394057⟩,
  ⟨3064760,3394023⟩,
  ⟨3064720,3393989⟩,
  ⟨3064680,3393955⟩,
  ⟨3064641,3393921⟩,
  ⟨3064601,3393887⟩,
  ⟨3064561,3393853⟩,
  ⟨3064522,3393819⟩,
  ⟨3064482,3393785⟩,
  ⟨3064442,3393751⟩,
  ⟨3064403,3393717⟩,
  ⟨3064363,3393683⟩,
  ⟨3064323,3393650⟩,
  ⟨3064284,3393616⟩,
  ⟨3064244,3393582⟩,
  ⟨3064204,3393548⟩,
  ⟨3064165,3393514⟩,
  ⟨3064125,3393480⟩,
  ⟨3064085,3393446⟩,
  ⟨3064046,3393412⟩,
  ⟨3064006,3393378⟩,
  ⟨3063966,3393344⟩,
  ⟨3063927,3393310⟩,
  ⟨3063887,3393276⟩,
  ⟨3063848,3393242⟩,
  ⟨3063808,3393209⟩,
  ⟨3063768,3393175⟩,
  ⟨3063729,3393141⟩,
  ⟨3063689,3393107⟩
]

theorem screenA135500Block16128_16160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16128 screenA135500Boundary16160 screenA135500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16128 screenA135500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16160_16192 : List CellEndpoint := [
  ⟨3063649,3393073⟩,
  ⟨3063610,3393039⟩,
  ⟨3063570,3393005⟩,
  ⟨3063530,3392971⟩,
  ⟨3063491,3392937⟩,
  ⟨3063451,3392903⟩,
  ⟨3063412,3392870⟩,
  ⟨3063372,3392836⟩,
  ⟨3063332,3392802⟩,
  ⟨3063293,3392768⟩,
  ⟨3063253,3392734⟩,
  ⟨3063214,3392700⟩,
  ⟨3063174,3392666⟩,
  ⟨3063134,3392632⟩,
  ⟨3063095,3392599⟩,
  ⟨3063055,3392565⟩,
  ⟨3063015,3392531⟩,
  ⟨3062976,3392497⟩,
  ⟨3062936,3392463⟩,
  ⟨3062897,3392429⟩,
  ⟨3062857,3392395⟩,
  ⟨3062818,3392361⟩,
  ⟨3062778,3392328⟩,
  ⟨3062738,3392294⟩,
  ⟨3062699,3392260⟩,
  ⟨3062659,3392226⟩,
  ⟨3062620,3392192⟩,
  ⟨3062580,3392158⟩,
  ⟨3062540,3392124⟩,
  ⟨3062501,3392091⟩,
  ⟨3062461,3392057⟩,
  ⟨3062422,3392023⟩
]

theorem screenA135500Block16160_16192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16160 screenA135500Boundary16192 screenA135500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16160 screenA135500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16192_16224 : List CellEndpoint := [
  ⟨3062382,3391989⟩,
  ⟨3062343,3391955⟩,
  ⟨3062303,3391921⟩,
  ⟨3062263,3391888⟩,
  ⟨3062224,3391854⟩,
  ⟨3062184,3391820⟩,
  ⟨3062145,3391786⟩,
  ⟨3062105,3391752⟩,
  ⟨3062066,3391718⟩,
  ⟨3062026,3391685⟩,
  ⟨3061986,3391651⟩,
  ⟨3061947,3391617⟩,
  ⟨3061907,3391583⟩,
  ⟨3061868,3391549⟩,
  ⟨3061828,3391515⟩,
  ⟨3061789,3391482⟩,
  ⟨3061749,3391448⟩,
  ⟨3061710,3391414⟩,
  ⟨3061670,3391380⟩,
  ⟨3061631,3391346⟩,
  ⟨3061591,3391313⟩,
  ⟨3061551,3391279⟩,
  ⟨3061512,3391245⟩,
  ⟨3061472,3391211⟩,
  ⟨3061433,3391177⟩,
  ⟨3061393,3391144⟩,
  ⟨3061354,3391110⟩,
  ⟨3061314,3391076⟩,
  ⟨3061275,3391042⟩,
  ⟨3061235,3391008⟩,
  ⟨3061196,3390975⟩,
  ⟨3061156,3390941⟩
]

theorem screenA135500Block16192_16224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16192 screenA135500Boundary16224 screenA135500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16192 screenA135500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16224_16256 : List CellEndpoint := [
  ⟨3061117,3390907⟩,
  ⟨3061077,3390873⟩,
  ⟨3061038,3390839⟩,
  ⟨3060998,3390806⟩,
  ⟨3060959,3390772⟩,
  ⟨3060919,3390738⟩,
  ⟨3060880,3390704⟩,
  ⟨3060840,3390670⟩,
  ⟨3060801,3390637⟩,
  ⟨3060761,3390603⟩,
  ⟨3060722,3390569⟩,
  ⟨3060682,3390535⟩,
  ⟨3060643,3390502⟩,
  ⟨3060603,3390468⟩,
  ⟨3060564,3390434⟩,
  ⟨3060524,3390400⟩,
  ⟨3060485,3390367⟩,
  ⟨3060445,3390333⟩,
  ⟨3060406,3390299⟩,
  ⟨3060366,3390265⟩,
  ⟨3060327,3390232⟩,
  ⟨3060287,3390198⟩,
  ⟨3060248,3390164⟩,
  ⟨3060208,3390130⟩,
  ⟨3060169,3390097⟩,
  ⟨3060129,3390063⟩,
  ⟨3060090,3390029⟩,
  ⟨3060050,3389995⟩,
  ⟨3060011,3389962⟩,
  ⟨3059971,3389928⟩,
  ⟨3059932,3389894⟩,
  ⟨3059892,3389860⟩
]

theorem screenA135500Block16224_16256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16224 screenA135500Boundary16256 screenA135500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16224 screenA135500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16256_16288 : List CellEndpoint := [
  ⟨3059853,3389827⟩,
  ⟨3059813,3389793⟩,
  ⟨3059774,3389759⟩,
  ⟨3059734,3389726⟩,
  ⟨3059695,3389692⟩,
  ⟨3059655,3389658⟩,
  ⟨3059616,3389624⟩,
  ⟨3059577,3389591⟩,
  ⟨3059537,3389557⟩,
  ⟨3059498,3389523⟩,
  ⟨3059458,3389490⟩,
  ⟨3059419,3389456⟩,
  ⟨3059379,3389422⟩,
  ⟨3059340,3389388⟩,
  ⟨3059300,3389355⟩,
  ⟨3059261,3389321⟩,
  ⟨3059221,3389287⟩,
  ⟨3059182,3389254⟩,
  ⟨3059143,3389220⟩,
  ⟨3059103,3389186⟩,
  ⟨3059064,3389152⟩,
  ⟨3059024,3389119⟩,
  ⟨3058985,3389085⟩,
  ⟨3058945,3389051⟩,
  ⟨3058906,3389018⟩,
  ⟨3058867,3388984⟩,
  ⟨3058827,3388950⟩,
  ⟨3058788,3388917⟩,
  ⟨3058748,3388883⟩,
  ⟨3058709,3388849⟩,
  ⟨3058669,3388816⟩,
  ⟨3058630,3388782⟩
]

theorem screenA135500Block16256_16288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16256 screenA135500Boundary16288 screenA135500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16256 screenA135500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16288_16320 : List CellEndpoint := [
  ⟨3058591,3388748⟩,
  ⟨3058551,3388715⟩,
  ⟨3058512,3388681⟩,
  ⟨3058472,3388647⟩,
  ⟨3058433,3388614⟩,
  ⟨3058394,3388580⟩,
  ⟨3058354,3388546⟩,
  ⟨3058315,3388513⟩,
  ⟨3058275,3388479⟩,
  ⟨3058236,3388445⟩,
  ⟨3058197,3388412⟩,
  ⟨3058157,3388378⟩,
  ⟨3058118,3388344⟩,
  ⟨3058078,3388311⟩,
  ⟨3058039,3388277⟩,
  ⟨3058000,3388243⟩,
  ⟨3057960,3388210⟩,
  ⟨3057921,3388176⟩,
  ⟨3057881,3388142⟩,
  ⟨3057842,3388109⟩,
  ⟨3057803,3388075⟩,
  ⟨3057763,3388042⟩,
  ⟨3057724,3388008⟩,
  ⟨3057685,3387974⟩,
  ⟨3057645,3387941⟩,
  ⟨3057606,3387907⟩,
  ⟨3057566,3387873⟩,
  ⟨3057527,3387840⟩,
  ⟨3057488,3387806⟩,
  ⟨3057448,3387773⟩,
  ⟨3057409,3387739⟩,
  ⟨3057370,3387705⟩
]

theorem screenA135500Block16288_16320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16288 screenA135500Boundary16320 screenA135500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16288 screenA135500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16320_16352 : List CellEndpoint := [
  ⟨3057330,3387672⟩,
  ⟨3057291,3387638⟩,
  ⟨3057252,3387604⟩,
  ⟨3057212,3387571⟩,
  ⟨3057173,3387537⟩,
  ⟨3057134,3387504⟩,
  ⟨3057094,3387470⟩,
  ⟨3057055,3387436⟩,
  ⟨3057016,3387403⟩,
  ⟨3056976,3387369⟩,
  ⟨3056937,3387336⟩,
  ⟨3056897,3387302⟩,
  ⟨3056858,3387268⟩,
  ⟨3056819,3387235⟩,
  ⟨3056779,3387201⟩,
  ⟨3056740,3387168⟩,
  ⟨3056701,3387134⟩,
  ⟨3056662,3387100⟩,
  ⟨3056622,3387067⟩,
  ⟨3056583,3387033⟩,
  ⟨3056544,3387000⟩,
  ⟨3056504,3386966⟩,
  ⟨3056465,3386933⟩,
  ⟨3056426,3386899⟩,
  ⟨3056386,3386865⟩,
  ⟨3056347,3386832⟩,
  ⟨3056308,3386798⟩,
  ⟨3056268,3386765⟩,
  ⟨3056229,3386731⟩,
  ⟨3056190,3386698⟩,
  ⟨3056150,3386664⟩,
  ⟨3056111,3386630⟩
]

theorem screenA135500Block16320_16352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16320 screenA135500Boundary16352 screenA135500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16320 screenA135500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows16352_16384 : List CellEndpoint := [
  ⟨3056072,3386597⟩,
  ⟨3056033,3386563⟩,
  ⟨3055993,3386530⟩,
  ⟨3055954,3386496⟩,
  ⟨3055915,3386463⟩,
  ⟨3055875,3386429⟩,
  ⟨3055836,3386396⟩,
  ⟨3055797,3386362⟩,
  ⟨3055757,3386328⟩,
  ⟨3055718,3386295⟩,
  ⟨3055679,3386261⟩,
  ⟨3055640,3386228⟩,
  ⟨3055600,3386194⟩,
  ⟨3055561,3386161⟩,
  ⟨3055522,3386127⟩,
  ⟨3055482,3386094⟩,
  ⟨3055443,3386060⟩,
  ⟨3055404,3386027⟩,
  ⟨3055365,3385993⟩,
  ⟨3055325,3385960⟩,
  ⟨3055286,3385926⟩,
  ⟨3055247,3385893⟩,
  ⟨3055208,3385859⟩,
  ⟨3055168,3385826⟩,
  ⟨3055129,3385792⟩,
  ⟨3055090,3385758⟩,
  ⟨3055050,3385725⟩,
  ⟨3055011,3385691⟩,
  ⟨3054972,3385658⟩,
  ⟨3054933,3385624⟩,
  ⟨3054893,3385591⟩,
  ⟨3054854,3385557⟩
]

theorem screenA135500Block16352_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16352 screenA135500Boundary16384 screenA135500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 16352 screenA135500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15872_15936 : List CellEndpoint := screenA135500Rows15872_15904++screenA135500Rows15904_15936
theorem screenA135500Block15872_15936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15872 screenA135500Boundary15936 screenA135500Rows15872_15936 :=
  screenA135500Block15872_15904.append screenA135500Block15904_15936

def screenA135500Rows15936_16000 : List CellEndpoint := screenA135500Rows15936_15968++screenA135500Rows15968_16000
theorem screenA135500Block15936_16000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15936 screenA135500Boundary16000 screenA135500Rows15936_16000 :=
  screenA135500Block15936_15968.append screenA135500Block15968_16000

def screenA135500Rows15872_16000 : List CellEndpoint := screenA135500Rows15872_15936++screenA135500Rows15936_16000
theorem screenA135500Block15872_16000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15872 screenA135500Boundary16000 screenA135500Rows15872_16000 :=
  screenA135500Block15872_15936.append screenA135500Block15936_16000

def screenA135500Rows16000_16064 : List CellEndpoint := screenA135500Rows16000_16032++screenA135500Rows16032_16064
theorem screenA135500Block16000_16064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16000 screenA135500Boundary16064 screenA135500Rows16000_16064 :=
  screenA135500Block16000_16032.append screenA135500Block16032_16064

def screenA135500Rows16064_16128 : List CellEndpoint := screenA135500Rows16064_16096++screenA135500Rows16096_16128
theorem screenA135500Block16064_16128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16064 screenA135500Boundary16128 screenA135500Rows16064_16128 :=
  screenA135500Block16064_16096.append screenA135500Block16096_16128

def screenA135500Rows16000_16128 : List CellEndpoint := screenA135500Rows16000_16064++screenA135500Rows16064_16128
theorem screenA135500Block16000_16128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16000 screenA135500Boundary16128 screenA135500Rows16000_16128 :=
  screenA135500Block16000_16064.append screenA135500Block16064_16128

def screenA135500Rows15872_16128 : List CellEndpoint := screenA135500Rows15872_16000++screenA135500Rows16000_16128
theorem screenA135500Block15872_16128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15872 screenA135500Boundary16128 screenA135500Rows15872_16128 :=
  screenA135500Block15872_16000.append screenA135500Block16000_16128

def screenA135500Rows16128_16192 : List CellEndpoint := screenA135500Rows16128_16160++screenA135500Rows16160_16192
theorem screenA135500Block16128_16192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16128 screenA135500Boundary16192 screenA135500Rows16128_16192 :=
  screenA135500Block16128_16160.append screenA135500Block16160_16192

def screenA135500Rows16192_16256 : List CellEndpoint := screenA135500Rows16192_16224++screenA135500Rows16224_16256
theorem screenA135500Block16192_16256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16192 screenA135500Boundary16256 screenA135500Rows16192_16256 :=
  screenA135500Block16192_16224.append screenA135500Block16224_16256

def screenA135500Rows16128_16256 : List CellEndpoint := screenA135500Rows16128_16192++screenA135500Rows16192_16256
theorem screenA135500Block16128_16256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16128 screenA135500Boundary16256 screenA135500Rows16128_16256 :=
  screenA135500Block16128_16192.append screenA135500Block16192_16256

def screenA135500Rows16256_16320 : List CellEndpoint := screenA135500Rows16256_16288++screenA135500Rows16288_16320
theorem screenA135500Block16256_16320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16256 screenA135500Boundary16320 screenA135500Rows16256_16320 :=
  screenA135500Block16256_16288.append screenA135500Block16288_16320

def screenA135500Rows16320_16384 : List CellEndpoint := screenA135500Rows16320_16352++screenA135500Rows16352_16384
theorem screenA135500Block16320_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16320 screenA135500Boundary16384 screenA135500Rows16320_16384 :=
  screenA135500Block16320_16352.append screenA135500Block16352_16384

def screenA135500Rows16256_16384 : List CellEndpoint := screenA135500Rows16256_16320++screenA135500Rows16320_16384
theorem screenA135500Block16256_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16256 screenA135500Boundary16384 screenA135500Rows16256_16384 :=
  screenA135500Block16256_16320.append screenA135500Block16320_16384

def screenA135500Rows16128_16384 : List CellEndpoint := screenA135500Rows16128_16256++screenA135500Rows16256_16384
theorem screenA135500Block16128_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary16128 screenA135500Boundary16384 screenA135500Rows16128_16384 :=
  screenA135500Block16128_16256.append screenA135500Block16256_16384

def screenA135500Rows15872_16384 : List CellEndpoint := screenA135500Rows15872_16128++screenA135500Rows16128_16384
theorem screenA135500Block15872_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15872 screenA135500Boundary16384 screenA135500Rows15872_16384 :=
  screenA135500Block15872_16128.append screenA135500Block16128_16384

end V8.RealModel.ScreenGrid
