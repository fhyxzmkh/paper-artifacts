import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows15872_15904 : List CellEndpoint := [
  ⟨3342402,3645679⟩,
  ⟨3342365,3645646⟩,
  ⟨3342328,3645614⟩,
  ⟨3342291,3645582⟩,
  ⟨3342254,3645549⟩,
  ⟨3342217,3645517⟩,
  ⟨3342180,3645484⟩,
  ⟨3342144,3645452⟩,
  ⟨3342107,3645420⟩,
  ⟨3342070,3645387⟩,
  ⟨3342033,3645355⟩,
  ⟨3341996,3645323⟩,
  ⟨3341959,3645290⟩,
  ⟨3341922,3645258⟩,
  ⟨3341886,3645225⟩,
  ⟨3341849,3645193⟩,
  ⟨3341812,3645161⟩,
  ⟨3341775,3645128⟩,
  ⟨3341738,3645096⟩,
  ⟨3341701,3645064⟩,
  ⟨3341664,3645031⟩,
  ⟨3341628,3644999⟩,
  ⟨3341591,3644966⟩,
  ⟨3341554,3644934⟩,
  ⟨3341517,3644902⟩,
  ⟨3341480,3644869⟩,
  ⟨3341443,3644837⟩,
  ⟨3341407,3644805⟩,
  ⟨3341370,3644772⟩,
  ⟨3341333,3644740⟩,
  ⟨3341296,3644708⟩,
  ⟨3341259,3644675⟩
]

theorem screenA322300Block15872_15904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15872 screenA322300Boundary15904 screenA322300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15872 screenA322300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15904_15936 : List CellEndpoint := [
  ⟨3341223,3644643⟩,
  ⟨3341186,3644611⟩,
  ⟨3341149,3644578⟩,
  ⟨3341112,3644546⟩,
  ⟨3341075,3644514⟩,
  ⟨3341038,3644481⟩,
  ⟨3341002,3644449⟩,
  ⟨3340965,3644417⟩,
  ⟨3340928,3644384⟩,
  ⟨3340891,3644352⟩,
  ⟨3340854,3644320⟩,
  ⟨3340818,3644287⟩,
  ⟨3340781,3644255⟩,
  ⟨3340744,3644223⟩,
  ⟨3340707,3644190⟩,
  ⟨3340670,3644158⟩,
  ⟨3340634,3644126⟩,
  ⟨3340597,3644093⟩,
  ⟨3340560,3644061⟩,
  ⟨3340523,3644029⟩,
  ⟨3340486,3643996⟩,
  ⟨3340450,3643964⟩,
  ⟨3340413,3643932⟩,
  ⟨3340376,3643899⟩,
  ⟨3340339,3643867⟩,
  ⟨3340303,3643835⟩,
  ⟨3340266,3643803⟩,
  ⟨3340229,3643770⟩,
  ⟨3340192,3643738⟩,
  ⟨3340156,3643706⟩,
  ⟨3340119,3643673⟩,
  ⟨3340082,3643641⟩
]

theorem screenA322300Block15904_15936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15904 screenA322300Boundary15936 screenA322300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15904 screenA322300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15936_15968 : List CellEndpoint := [
  ⟨3340045,3643609⟩,
  ⟨3340008,3643577⟩,
  ⟨3339972,3643544⟩,
  ⟨3339935,3643512⟩,
  ⟨3339898,3643480⟩,
  ⟨3339861,3643447⟩,
  ⟨3339825,3643415⟩,
  ⟨3339788,3643383⟩,
  ⟨3339751,3643351⟩,
  ⟨3339714,3643318⟩,
  ⟨3339678,3643286⟩,
  ⟨3339641,3643254⟩,
  ⟨3339604,3643222⟩,
  ⟨3339567,3643189⟩,
  ⟨3339531,3643157⟩,
  ⟨3339494,3643125⟩,
  ⟨3339457,3643092⟩,
  ⟨3339421,3643060⟩,
  ⟨3339384,3643028⟩,
  ⟨3339347,3642996⟩,
  ⟨3339310,3642963⟩,
  ⟨3339274,3642931⟩,
  ⟨3339237,3642899⟩,
  ⟨3339200,3642867⟩,
  ⟨3339163,3642834⟩,
  ⟨3339127,3642802⟩,
  ⟨3339090,3642770⟩,
  ⟨3339053,3642738⟩,
  ⟨3339017,3642705⟩,
  ⟨3338980,3642673⟩,
  ⟨3338943,3642641⟩,
  ⟨3338906,3642609⟩
]

theorem screenA322300Block15936_15968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15936 screenA322300Boundary15968 screenA322300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15936 screenA322300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15968_16000 : List CellEndpoint := [
  ⟨3338870,3642577⟩,
  ⟨3338833,3642544⟩,
  ⟨3338796,3642512⟩,
  ⟨3338760,3642480⟩,
  ⟨3338723,3642448⟩,
  ⟨3338686,3642415⟩,
  ⟨3338649,3642383⟩,
  ⟨3338613,3642351⟩,
  ⟨3338576,3642319⟩,
  ⟨3338539,3642287⟩,
  ⟨3338503,3642254⟩,
  ⟨3338466,3642222⟩,
  ⟨3338429,3642190⟩,
  ⟨3338393,3642158⟩,
  ⟨3338356,3642125⟩,
  ⟨3338319,3642093⟩,
  ⟨3338283,3642061⟩,
  ⟨3338246,3642029⟩,
  ⟨3338209,3641997⟩,
  ⟨3338173,3641964⟩,
  ⟨3338136,3641932⟩,
  ⟨3338099,3641900⟩,
  ⟨3338063,3641868⟩,
  ⟨3338026,3641836⟩,
  ⟨3337989,3641804⟩,
  ⟨3337953,3641771⟩,
  ⟨3337916,3641739⟩,
  ⟨3337879,3641707⟩,
  ⟨3337843,3641675⟩,
  ⟨3337806,3641643⟩,
  ⟨3337769,3641610⟩,
  ⟨3337733,3641578⟩
]

theorem screenA322300Block15968_16000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15968 screenA322300Boundary16000 screenA322300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15968 screenA322300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16000_16032 : List CellEndpoint := [
  ⟨3337696,3641546⟩,
  ⟨3337659,3641514⟩,
  ⟨3337623,3641482⟩,
  ⟨3337586,3641450⟩,
  ⟨3337549,3641417⟩,
  ⟨3337513,3641385⟩,
  ⟨3337476,3641353⟩,
  ⟨3337439,3641321⟩,
  ⟨3337403,3641289⟩,
  ⟨3337366,3641257⟩,
  ⟨3337329,3641224⟩,
  ⟨3337293,3641192⟩,
  ⟨3337256,3641160⟩,
  ⟨3337219,3641128⟩,
  ⟨3337183,3641096⟩,
  ⟨3337146,3641064⟩,
  ⟨3337110,3641032⟩,
  ⟨3337073,3640999⟩,
  ⟨3337036,3640967⟩,
  ⟨3337000,3640935⟩,
  ⟨3336963,3640903⟩,
  ⟨3336926,3640871⟩,
  ⟨3336890,3640839⟩,
  ⟨3336853,3640807⟩,
  ⟨3336817,3640774⟩,
  ⟨3336780,3640742⟩,
  ⟨3336743,3640710⟩,
  ⟨3336707,3640678⟩,
  ⟨3336670,3640646⟩,
  ⟨3336634,3640614⟩,
  ⟨3336597,3640582⟩,
  ⟨3336560,3640550⟩
]

theorem screenA322300Block16000_16032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16000 screenA322300Boundary16032 screenA322300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16000 screenA322300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16032_16064 : List CellEndpoint := [
  ⟨3336524,3640517⟩,
  ⟨3336487,3640485⟩,
  ⟨3336451,3640453⟩,
  ⟨3336414,3640421⟩,
  ⟨3336377,3640389⟩,
  ⟨3336341,3640357⟩,
  ⟨3336304,3640325⟩,
  ⟨3336268,3640293⟩,
  ⟨3336231,3640261⟩,
  ⟨3336194,3640228⟩,
  ⟨3336158,3640196⟩,
  ⟨3336121,3640164⟩,
  ⟨3336085,3640132⟩,
  ⟨3336048,3640100⟩,
  ⟨3336011,3640068⟩,
  ⟨3335975,3640036⟩,
  ⟨3335938,3640004⟩,
  ⟨3335902,3639972⟩,
  ⟨3335865,3639940⟩,
  ⟨3335829,3639907⟩,
  ⟨3335792,3639875⟩,
  ⟨3335755,3639843⟩,
  ⟨3335719,3639811⟩,
  ⟨3335682,3639779⟩,
  ⟨3335646,3639747⟩,
  ⟨3335609,3639715⟩,
  ⟨3335573,3639683⟩,
  ⟨3335536,3639651⟩,
  ⟨3335500,3639619⟩,
  ⟨3335463,3639587⟩,
  ⟨3335426,3639555⟩,
  ⟨3335390,3639523⟩
]

theorem screenA322300Block16032_16064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16032 screenA322300Boundary16064 screenA322300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16032 screenA322300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16064_16096 : List CellEndpoint := [
  ⟨3335353,3639491⟩,
  ⟨3335317,3639458⟩,
  ⟨3335280,3639426⟩,
  ⟨3335244,3639394⟩,
  ⟨3335207,3639362⟩,
  ⟨3335171,3639330⟩,
  ⟨3335134,3639298⟩,
  ⟨3335098,3639266⟩,
  ⟨3335061,3639234⟩,
  ⟨3335025,3639202⟩,
  ⟨3334988,3639170⟩,
  ⟨3334952,3639138⟩,
  ⟨3334915,3639106⟩,
  ⟨3334878,3639074⟩,
  ⟨3334842,3639042⟩,
  ⟨3334805,3639010⟩,
  ⟨3334769,3638978⟩,
  ⟨3334732,3638946⟩,
  ⟨3334696,3638914⟩,
  ⟨3334659,3638882⟩,
  ⟨3334623,3638850⟩,
  ⟨3334586,3638818⟩,
  ⟨3334550,3638786⟩,
  ⟨3334513,3638754⟩,
  ⟨3334477,3638722⟩,
  ⟨3334440,3638690⟩,
  ⟨3334404,3638657⟩,
  ⟨3334367,3638625⟩,
  ⟨3334331,3638593⟩,
  ⟨3334294,3638561⟩,
  ⟨3334258,3638529⟩,
  ⟨3334221,3638497⟩
]

theorem screenA322300Block16064_16096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16064 screenA322300Boundary16096 screenA322300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16064 screenA322300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16096_16128 : List CellEndpoint := [
  ⟨3334185,3638465⟩,
  ⟨3334148,3638433⟩,
  ⟨3334112,3638401⟩,
  ⟨3334075,3638369⟩,
  ⟨3334039,3638337⟩,
  ⟨3334002,3638305⟩,
  ⟨3333966,3638273⟩,
  ⟨3333930,3638241⟩,
  ⟨3333893,3638209⟩,
  ⟨3333857,3638177⟩,
  ⟨3333820,3638145⟩,
  ⟨3333784,3638113⟩,
  ⟨3333747,3638081⟩,
  ⟨3333711,3638049⟩,
  ⟨3333674,3638018⟩,
  ⟨3333638,3637986⟩,
  ⟨3333601,3637954⟩,
  ⟨3333565,3637922⟩,
  ⟨3333528,3637890⟩,
  ⟨3333492,3637858⟩,
  ⟨3333455,3637826⟩,
  ⟨3333419,3637794⟩,
  ⟨3333383,3637762⟩,
  ⟨3333346,3637730⟩,
  ⟨3333310,3637698⟩,
  ⟨3333273,3637666⟩,
  ⟨3333237,3637634⟩,
  ⟨3333200,3637602⟩,
  ⟨3333164,3637570⟩,
  ⟨3333127,3637538⟩,
  ⟨3333091,3637506⟩,
  ⟨3333054,3637474⟩
]

theorem screenA322300Block16096_16128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16096 screenA322300Boundary16128 screenA322300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16096 screenA322300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16128_16160 : List CellEndpoint := [
  ⟨3333018,3637442⟩,
  ⟨3332982,3637410⟩,
  ⟨3332945,3637378⟩,
  ⟨3332909,3637346⟩,
  ⟨3332872,3637314⟩,
  ⟨3332836,3637282⟩,
  ⟨3332799,3637250⟩,
  ⟨3332763,3637219⟩,
  ⟨3332727,3637187⟩,
  ⟨3332690,3637155⟩,
  ⟨3332654,3637123⟩,
  ⟨3332617,3637091⟩,
  ⟨3332581,3637059⟩,
  ⟨3332545,3637027⟩,
  ⟨3332508,3636995⟩,
  ⟨3332472,3636963⟩,
  ⟨3332435,3636931⟩,
  ⟨3332399,3636899⟩,
  ⟨3332362,3636867⟩,
  ⟨3332326,3636835⟩,
  ⟨3332290,3636803⟩,
  ⟨3332253,3636772⟩,
  ⟨3332217,3636740⟩,
  ⟨3332180,3636708⟩,
  ⟨3332144,3636676⟩,
  ⟨3332108,3636644⟩,
  ⟨3332071,3636612⟩,
  ⟨3332035,3636580⟩,
  ⟨3331999,3636548⟩,
  ⟨3331962,3636516⟩,
  ⟨3331926,3636484⟩,
  ⟨3331889,3636452⟩
]

theorem screenA322300Block16128_16160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16128 screenA322300Boundary16160 screenA322300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16128 screenA322300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16160_16192 : List CellEndpoint := [
  ⟨3331853,3636421⟩,
  ⟨3331817,3636389⟩,
  ⟨3331780,3636357⟩,
  ⟨3331744,3636325⟩,
  ⟨3331707,3636293⟩,
  ⟨3331671,3636261⟩,
  ⟨3331635,3636229⟩,
  ⟨3331598,3636197⟩,
  ⟨3331562,3636165⟩,
  ⟨3331526,3636134⟩,
  ⟨3331489,3636102⟩,
  ⟨3331453,3636070⟩,
  ⟨3331417,3636038⟩,
  ⟨3331380,3636006⟩,
  ⟨3331344,3635974⟩,
  ⟨3331307,3635942⟩,
  ⟨3331271,3635910⟩,
  ⟨3331235,3635879⟩,
  ⟨3331198,3635847⟩,
  ⟨3331162,3635815⟩,
  ⟨3331126,3635783⟩,
  ⟨3331089,3635751⟩,
  ⟨3331053,3635719⟩,
  ⟨3331017,3635687⟩,
  ⟨3330980,3635656⟩,
  ⟨3330944,3635624⟩,
  ⟨3330908,3635592⟩,
  ⟨3330871,3635560⟩,
  ⟨3330835,3635528⟩,
  ⟨3330799,3635496⟩,
  ⟨3330762,3635464⟩,
  ⟨3330726,3635433⟩
]

theorem screenA322300Block16160_16192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16160 screenA322300Boundary16192 screenA322300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16160 screenA322300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16192_16224 : List CellEndpoint := [
  ⟨3330690,3635401⟩,
  ⟨3330653,3635369⟩,
  ⟨3330617,3635337⟩,
  ⟨3330581,3635305⟩,
  ⟨3330544,3635273⟩,
  ⟨3330508,3635242⟩,
  ⟨3330472,3635210⟩,
  ⟨3330435,3635178⟩,
  ⟨3330399,3635146⟩,
  ⟨3330363,3635114⟩,
  ⟨3330326,3635082⟩,
  ⟨3330290,3635051⟩,
  ⟨3330254,3635019⟩,
  ⟨3330218,3634987⟩,
  ⟨3330181,3634955⟩,
  ⟨3330145,3634923⟩,
  ⟨3330109,3634892⟩,
  ⟨3330072,3634860⟩,
  ⟨3330036,3634828⟩,
  ⟨3330000,3634796⟩,
  ⟨3329963,3634764⟩,
  ⟨3329927,3634733⟩,
  ⟨3329891,3634701⟩,
  ⟨3329855,3634669⟩,
  ⟨3329818,3634637⟩,
  ⟨3329782,3634605⟩,
  ⟨3329746,3634574⟩,
  ⟨3329709,3634542⟩,
  ⟨3329673,3634510⟩,
  ⟨3329637,3634478⟩,
  ⟨3329601,3634446⟩,
  ⟨3329564,3634415⟩
]

theorem screenA322300Block16192_16224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16192 screenA322300Boundary16224 screenA322300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16192 screenA322300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16224_16256 : List CellEndpoint := [
  ⟨3329528,3634383⟩,
  ⟨3329492,3634351⟩,
  ⟨3329455,3634319⟩,
  ⟨3329419,3634287⟩,
  ⟨3329383,3634256⟩,
  ⟨3329347,3634224⟩,
  ⟨3329310,3634192⟩,
  ⟨3329274,3634160⟩,
  ⟨3329238,3634129⟩,
  ⟨3329202,3634097⟩,
  ⟨3329165,3634065⟩,
  ⟨3329129,3634033⟩,
  ⟨3329093,3634001⟩,
  ⟨3329057,3633970⟩,
  ⟨3329020,3633938⟩,
  ⟨3328984,3633906⟩,
  ⟨3328948,3633874⟩,
  ⟨3328912,3633843⟩,
  ⟨3328875,3633811⟩,
  ⟨3328839,3633779⟩,
  ⟨3328803,3633747⟩,
  ⟨3328767,3633716⟩,
  ⟨3328730,3633684⟩,
  ⟨3328694,3633652⟩,
  ⟨3328658,3633620⟩,
  ⟨3328622,3633589⟩,
  ⟨3328585,3633557⟩,
  ⟨3328549,3633525⟩,
  ⟨3328513,3633493⟩,
  ⟨3328477,3633462⟩,
  ⟨3328440,3633430⟩,
  ⟨3328404,3633398⟩
]

theorem screenA322300Block16224_16256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16224 screenA322300Boundary16256 screenA322300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16224 screenA322300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16256_16288 : List CellEndpoint := [
  ⟨3328368,3633367⟩,
  ⟨3328332,3633335⟩,
  ⟨3328296,3633303⟩,
  ⟨3328259,3633271⟩,
  ⟨3328223,3633240⟩,
  ⟨3328187,3633208⟩,
  ⟨3328151,3633176⟩,
  ⟨3328115,3633144⟩,
  ⟨3328078,3633113⟩,
  ⟨3328042,3633081⟩,
  ⟨3328006,3633049⟩,
  ⟨3327970,3633018⟩,
  ⟨3327934,3632986⟩,
  ⟨3327897,3632954⟩,
  ⟨3327861,3632922⟩,
  ⟨3327825,3632891⟩,
  ⟨3327789,3632859⟩,
  ⟨3327753,3632827⟩,
  ⟨3327716,3632796⟩,
  ⟨3327680,3632764⟩,
  ⟨3327644,3632732⟩,
  ⟨3327608,3632701⟩,
  ⟨3327572,3632669⟩,
  ⟨3327535,3632637⟩,
  ⟨3327499,3632605⟩,
  ⟨3327463,3632574⟩,
  ⟨3327427,3632542⟩,
  ⟨3327391,3632510⟩,
  ⟨3327354,3632479⟩,
  ⟨3327318,3632447⟩,
  ⟨3327282,3632415⟩,
  ⟨3327246,3632384⟩
]

theorem screenA322300Block16256_16288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16256 screenA322300Boundary16288 screenA322300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16256 screenA322300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16288_16320 : List CellEndpoint := [
  ⟨3327210,3632352⟩,
  ⟨3327174,3632320⟩,
  ⟨3327137,3632289⟩,
  ⟨3327101,3632257⟩,
  ⟨3327065,3632225⟩,
  ⟨3327029,3632194⟩,
  ⟨3326993,3632162⟩,
  ⟨3326957,3632130⟩,
  ⟨3326920,3632099⟩,
  ⟨3326884,3632067⟩,
  ⟨3326848,3632035⟩,
  ⟨3326812,3632004⟩,
  ⟨3326776,3631972⟩,
  ⟨3326740,3631940⟩,
  ⟨3326704,3631909⟩,
  ⟨3326667,3631877⟩,
  ⟨3326631,3631845⟩,
  ⟨3326595,3631814⟩,
  ⟨3326559,3631782⟩,
  ⟨3326523,3631750⟩,
  ⟨3326487,3631719⟩,
  ⟨3326451,3631687⟩,
  ⟨3326414,3631656⟩,
  ⟨3326378,3631624⟩,
  ⟨3326342,3631592⟩,
  ⟨3326306,3631561⟩,
  ⟨3326270,3631529⟩,
  ⟨3326234,3631497⟩,
  ⟨3326198,3631466⟩,
  ⟨3326162,3631434⟩,
  ⟨3326125,3631403⟩,
  ⟨3326089,3631371⟩
]

theorem screenA322300Block16288_16320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16288 screenA322300Boundary16320 screenA322300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16288 screenA322300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16320_16352 : List CellEndpoint := [
  ⟨3326053,3631339⟩,
  ⟨3326017,3631308⟩,
  ⟨3325981,3631276⟩,
  ⟨3325945,3631244⟩,
  ⟨3325909,3631213⟩,
  ⟨3325873,3631181⟩,
  ⟨3325837,3631150⟩,
  ⟨3325800,3631118⟩,
  ⟨3325764,3631086⟩,
  ⟨3325728,3631055⟩,
  ⟨3325692,3631023⟩,
  ⟨3325656,3630992⟩,
  ⟨3325620,3630960⟩,
  ⟨3325584,3630928⟩,
  ⟨3325548,3630897⟩,
  ⟨3325512,3630865⟩,
  ⟨3325476,3630834⟩,
  ⟨3325439,3630802⟩,
  ⟨3325403,3630770⟩,
  ⟨3325367,3630739⟩,
  ⟨3325331,3630707⟩,
  ⟨3325295,3630676⟩,
  ⟨3325259,3630644⟩,
  ⟨3325223,3630612⟩,
  ⟨3325187,3630581⟩,
  ⟨3325151,3630549⟩,
  ⟨3325115,3630518⟩,
  ⟨3325079,3630486⟩,
  ⟨3325043,3630455⟩,
  ⟨3325007,3630423⟩,
  ⟨3324971,3630391⟩,
  ⟨3324934,3630360⟩
]

theorem screenA322300Block16320_16352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16320 screenA322300Boundary16352 screenA322300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16320 screenA322300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows16352_16384 : List CellEndpoint := [
  ⟨3324898,3630328⟩,
  ⟨3324862,3630297⟩,
  ⟨3324826,3630265⟩,
  ⟨3324790,3630234⟩,
  ⟨3324754,3630202⟩,
  ⟨3324718,3630170⟩,
  ⟨3324682,3630139⟩,
  ⟨3324646,3630107⟩,
  ⟨3324610,3630076⟩,
  ⟨3324574,3630044⟩,
  ⟨3324538,3630013⟩,
  ⟨3324502,3629981⟩,
  ⟨3324466,3629950⟩,
  ⟨3324430,3629918⟩,
  ⟨3324394,3629886⟩,
  ⟨3324358,3629855⟩,
  ⟨3324322,3629823⟩,
  ⟨3324286,3629792⟩,
  ⟨3324250,3629760⟩,
  ⟨3324214,3629729⟩,
  ⟨3324178,3629697⟩,
  ⟨3324141,3629666⟩,
  ⟨3324105,3629634⟩,
  ⟨3324069,3629603⟩,
  ⟨3324033,3629571⟩,
  ⟨3323997,3629540⟩,
  ⟨3323961,3629508⟩,
  ⟨3323925,3629477⟩,
  ⟨3323889,3629445⟩,
  ⟨3323853,3629413⟩,
  ⟨3323817,3629382⟩,
  ⟨3323781,3629350⟩
]

theorem screenA322300Block16352_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16352 screenA322300Boundary16384 screenA322300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 16352 screenA322300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15872_15936 : List CellEndpoint := screenA322300Rows15872_15904++screenA322300Rows15904_15936
theorem screenA322300Block15872_15936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15872 screenA322300Boundary15936 screenA322300Rows15872_15936 :=
  screenA322300Block15872_15904.append screenA322300Block15904_15936

def screenA322300Rows15936_16000 : List CellEndpoint := screenA322300Rows15936_15968++screenA322300Rows15968_16000
theorem screenA322300Block15936_16000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15936 screenA322300Boundary16000 screenA322300Rows15936_16000 :=
  screenA322300Block15936_15968.append screenA322300Block15968_16000

def screenA322300Rows15872_16000 : List CellEndpoint := screenA322300Rows15872_15936++screenA322300Rows15936_16000
theorem screenA322300Block15872_16000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15872 screenA322300Boundary16000 screenA322300Rows15872_16000 :=
  screenA322300Block15872_15936.append screenA322300Block15936_16000

def screenA322300Rows16000_16064 : List CellEndpoint := screenA322300Rows16000_16032++screenA322300Rows16032_16064
theorem screenA322300Block16000_16064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16000 screenA322300Boundary16064 screenA322300Rows16000_16064 :=
  screenA322300Block16000_16032.append screenA322300Block16032_16064

def screenA322300Rows16064_16128 : List CellEndpoint := screenA322300Rows16064_16096++screenA322300Rows16096_16128
theorem screenA322300Block16064_16128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16064 screenA322300Boundary16128 screenA322300Rows16064_16128 :=
  screenA322300Block16064_16096.append screenA322300Block16096_16128

def screenA322300Rows16000_16128 : List CellEndpoint := screenA322300Rows16000_16064++screenA322300Rows16064_16128
theorem screenA322300Block16000_16128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16000 screenA322300Boundary16128 screenA322300Rows16000_16128 :=
  screenA322300Block16000_16064.append screenA322300Block16064_16128

def screenA322300Rows15872_16128 : List CellEndpoint := screenA322300Rows15872_16000++screenA322300Rows16000_16128
theorem screenA322300Block15872_16128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15872 screenA322300Boundary16128 screenA322300Rows15872_16128 :=
  screenA322300Block15872_16000.append screenA322300Block16000_16128

def screenA322300Rows16128_16192 : List CellEndpoint := screenA322300Rows16128_16160++screenA322300Rows16160_16192
theorem screenA322300Block16128_16192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16128 screenA322300Boundary16192 screenA322300Rows16128_16192 :=
  screenA322300Block16128_16160.append screenA322300Block16160_16192

def screenA322300Rows16192_16256 : List CellEndpoint := screenA322300Rows16192_16224++screenA322300Rows16224_16256
theorem screenA322300Block16192_16256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16192 screenA322300Boundary16256 screenA322300Rows16192_16256 :=
  screenA322300Block16192_16224.append screenA322300Block16224_16256

def screenA322300Rows16128_16256 : List CellEndpoint := screenA322300Rows16128_16192++screenA322300Rows16192_16256
theorem screenA322300Block16128_16256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16128 screenA322300Boundary16256 screenA322300Rows16128_16256 :=
  screenA322300Block16128_16192.append screenA322300Block16192_16256

def screenA322300Rows16256_16320 : List CellEndpoint := screenA322300Rows16256_16288++screenA322300Rows16288_16320
theorem screenA322300Block16256_16320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16256 screenA322300Boundary16320 screenA322300Rows16256_16320 :=
  screenA322300Block16256_16288.append screenA322300Block16288_16320

def screenA322300Rows16320_16384 : List CellEndpoint := screenA322300Rows16320_16352++screenA322300Rows16352_16384
theorem screenA322300Block16320_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16320 screenA322300Boundary16384 screenA322300Rows16320_16384 :=
  screenA322300Block16320_16352.append screenA322300Block16352_16384

def screenA322300Rows16256_16384 : List CellEndpoint := screenA322300Rows16256_16320++screenA322300Rows16320_16384
theorem screenA322300Block16256_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16256 screenA322300Boundary16384 screenA322300Rows16256_16384 :=
  screenA322300Block16256_16320.append screenA322300Block16320_16384

def screenA322300Rows16128_16384 : List CellEndpoint := screenA322300Rows16128_16256++screenA322300Rows16256_16384
theorem screenA322300Block16128_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary16128 screenA322300Boundary16384 screenA322300Rows16128_16384 :=
  screenA322300Block16128_16256.append screenA322300Block16256_16384

def screenA322300Rows15872_16384 : List CellEndpoint := screenA322300Rows15872_16128++screenA322300Rows16128_16384
theorem screenA322300Block15872_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15872 screenA322300Boundary16384 screenA322300Rows15872_16384 :=
  screenA322300Block15872_16128.append screenA322300Block16128_16384

end V8.RealModel.ScreenGrid
