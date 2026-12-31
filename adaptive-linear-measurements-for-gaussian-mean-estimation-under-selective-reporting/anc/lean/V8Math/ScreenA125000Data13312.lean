import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows13312_13344 : List CellEndpoint := [
  ⟨3159518,3476025⟩,
  ⟨3159472,3475984⟩,
  ⟨3159426,3475944⟩,
  ⟨3159380,3475904⟩,
  ⟨3159334,3475863⟩,
  ⟨3159287,3475823⟩,
  ⟨3159241,3475783⟩,
  ⟨3159195,3475743⟩,
  ⟨3159149,3475702⟩,
  ⟨3159103,3475662⟩,
  ⟨3159057,3475622⟩,
  ⟨3159011,3475581⟩,
  ⟨3158965,3475541⟩,
  ⟨3158919,3475501⟩,
  ⟨3158873,3475461⟩,
  ⟨3158827,3475420⟩,
  ⟨3158781,3475380⟩,
  ⟨3158735,3475340⟩,
  ⟨3158689,3475300⟩,
  ⟨3158643,3475259⟩,
  ⟨3158597,3475219⟩,
  ⟨3158551,3475179⟩,
  ⟨3158505,3475139⟩,
  ⟨3158459,3475098⟩,
  ⟨3158413,3475058⟩,
  ⟨3158367,3475018⟩,
  ⟨3158321,3474978⟩,
  ⟨3158275,3474938⟩,
  ⟨3158229,3474897⟩,
  ⟨3158183,3474857⟩,
  ⟨3158137,3474817⟩,
  ⟨3158091,3474777⟩
]

theorem screenA125000Block13312_13344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary13344 screenA125000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13312 screenA125000Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13344_13376 : List CellEndpoint := [
  ⟨3158045,3474737⟩,
  ⟨3157999,3474696⟩,
  ⟨3157953,3474656⟩,
  ⟨3157907,3474616⟩,
  ⟨3157861,3474576⟩,
  ⟨3157815,3474535⟩,
  ⟨3157769,3474495⟩,
  ⟨3157723,3474455⟩,
  ⟨3157677,3474415⟩,
  ⟨3157631,3474375⟩,
  ⟨3157585,3474335⟩,
  ⟨3157540,3474294⟩,
  ⟨3157494,3474254⟩,
  ⟨3157448,3474214⟩,
  ⟨3157402,3474174⟩,
  ⟨3157356,3474134⟩,
  ⟨3157310,3474094⟩,
  ⟨3157264,3474053⟩,
  ⟨3157218,3474013⟩,
  ⟨3157172,3473973⟩,
  ⟨3157126,3473933⟩,
  ⟨3157080,3473893⟩,
  ⟨3157034,3473853⟩,
  ⟨3156988,3473812⟩,
  ⟨3156942,3473772⟩,
  ⟨3156897,3473732⟩,
  ⟨3156851,3473692⟩,
  ⟨3156805,3473652⟩,
  ⟨3156759,3473612⟩,
  ⟨3156713,3473572⟩,
  ⟨3156667,3473531⟩,
  ⟨3156621,3473491⟩
]

theorem screenA125000Block13344_13376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13344 screenA125000Boundary13376 screenA125000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13344 screenA125000Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13376_13408 : List CellEndpoint := [
  ⟨3156575,3473451⟩,
  ⟨3156529,3473411⟩,
  ⟨3156483,3473371⟩,
  ⟨3156438,3473331⟩,
  ⟨3156392,3473291⟩,
  ⟨3156346,3473251⟩,
  ⟨3156300,3473210⟩,
  ⟨3156254,3473170⟩,
  ⟨3156208,3473130⟩,
  ⟨3156162,3473090⟩,
  ⟨3156116,3473050⟩,
  ⟨3156071,3473010⟩,
  ⟨3156025,3472970⟩,
  ⟨3155979,3472930⟩,
  ⟨3155933,3472890⟩,
  ⟨3155887,3472850⟩,
  ⟨3155841,3472809⟩,
  ⟨3155795,3472769⟩,
  ⟨3155750,3472729⟩,
  ⟨3155704,3472689⟩,
  ⟨3155658,3472649⟩,
  ⟨3155612,3472609⟩,
  ⟨3155566,3472569⟩,
  ⟨3155520,3472529⟩,
  ⟨3155474,3472489⟩,
  ⟨3155429,3472449⟩,
  ⟨3155383,3472409⟩,
  ⟨3155337,3472369⟩,
  ⟨3155291,3472329⟩,
  ⟨3155245,3472289⟩,
  ⟨3155199,3472249⟩,
  ⟨3155154,3472209⟩
]

theorem screenA125000Block13376_13408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13376 screenA125000Boundary13408 screenA125000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13376 screenA125000Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13408_13440 : List CellEndpoint := [
  ⟨3155108,3472168⟩,
  ⟨3155062,3472128⟩,
  ⟨3155016,3472088⟩,
  ⟨3154970,3472048⟩,
  ⟨3154925,3472008⟩,
  ⟨3154879,3471968⟩,
  ⟨3154833,3471928⟩,
  ⟨3154787,3471888⟩,
  ⟨3154741,3471848⟩,
  ⟨3154695,3471808⟩,
  ⟨3154650,3471768⟩,
  ⟨3154604,3471728⟩,
  ⟨3154558,3471688⟩,
  ⟨3154512,3471648⟩,
  ⟨3154467,3471608⟩,
  ⟨3154421,3471568⟩,
  ⟨3154375,3471528⟩,
  ⟨3154329,3471488⟩,
  ⟨3154283,3471448⟩,
  ⟨3154238,3471408⟩,
  ⟨3154192,3471368⟩,
  ⟨3154146,3471328⟩,
  ⟨3154100,3471288⟩,
  ⟨3154055,3471248⟩,
  ⟨3154009,3471208⟩,
  ⟨3153963,3471168⟩,
  ⟨3153917,3471128⟩,
  ⟨3153872,3471088⟩,
  ⟨3153826,3471048⟩,
  ⟨3153780,3471008⟩,
  ⟨3153734,3470968⟩,
  ⟨3153689,3470928⟩
]

theorem screenA125000Block13408_13440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13408 screenA125000Boundary13440 screenA125000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13408 screenA125000Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13440_13472 : List CellEndpoint := [
  ⟨3153643,3470888⟩,
  ⟨3153597,3470848⟩,
  ⟨3153551,3470809⟩,
  ⟨3153506,3470769⟩,
  ⟨3153460,3470729⟩,
  ⟨3153414,3470689⟩,
  ⟨3153368,3470649⟩,
  ⟨3153323,3470609⟩,
  ⟨3153277,3470569⟩,
  ⟨3153231,3470529⟩,
  ⟨3153186,3470489⟩,
  ⟨3153140,3470449⟩,
  ⟨3153094,3470409⟩,
  ⟨3153048,3470369⟩,
  ⟨3153003,3470329⟩,
  ⟨3152957,3470289⟩,
  ⟨3152911,3470249⟩,
  ⟨3152866,3470209⟩,
  ⟨3152820,3470170⟩,
  ⟨3152774,3470130⟩,
  ⟨3152729,3470090⟩,
  ⟨3152683,3470050⟩,
  ⟨3152637,3470010⟩,
  ⟨3152592,3469970⟩,
  ⟨3152546,3469930⟩,
  ⟨3152500,3469890⟩,
  ⟨3152455,3469850⟩,
  ⟨3152409,3469810⟩,
  ⟨3152363,3469771⟩,
  ⟨3152317,3469731⟩,
  ⟨3152272,3469691⟩,
  ⟨3152226,3469651⟩
]

theorem screenA125000Block13440_13472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13440 screenA125000Boundary13472 screenA125000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13440 screenA125000Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13472_13504 : List CellEndpoint := [
  ⟨3152181,3469611⟩,
  ⟨3152135,3469571⟩,
  ⟨3152089,3469531⟩,
  ⟨3152044,3469491⟩,
  ⟨3151998,3469452⟩,
  ⟨3151952,3469412⟩,
  ⟨3151907,3469372⟩,
  ⟨3151861,3469332⟩,
  ⟨3151815,3469292⟩,
  ⟨3151770,3469252⟩,
  ⟨3151724,3469212⟩,
  ⟨3151678,3469173⟩,
  ⟨3151633,3469133⟩,
  ⟨3151587,3469093⟩,
  ⟨3151542,3469053⟩,
  ⟨3151496,3469013⟩,
  ⟨3151450,3468973⟩,
  ⟨3151405,3468933⟩,
  ⟨3151359,3468894⟩,
  ⟨3151313,3468854⟩,
  ⟨3151268,3468814⟩,
  ⟨3151222,3468774⟩,
  ⟨3151177,3468734⟩,
  ⟨3151131,3468695⟩,
  ⟨3151085,3468655⟩,
  ⟨3151040,3468615⟩,
  ⟨3150994,3468575⟩,
  ⟨3150949,3468535⟩,
  ⟨3150903,3468495⟩,
  ⟨3150857,3468456⟩,
  ⟨3150812,3468416⟩,
  ⟨3150766,3468376⟩
]

theorem screenA125000Block13472_13504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13472 screenA125000Boundary13504 screenA125000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13472 screenA125000Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13504_13536 : List CellEndpoint := [
  ⟨3150721,3468336⟩,
  ⟨3150675,3468296⟩,
  ⟨3150630,3468257⟩,
  ⟨3150584,3468217⟩,
  ⟨3150538,3468177⟩,
  ⟨3150493,3468137⟩,
  ⟨3150447,3468097⟩,
  ⟨3150402,3468058⟩,
  ⟨3150356,3468018⟩,
  ⟨3150311,3467978⟩,
  ⟨3150265,3467938⟩,
  ⟨3150219,3467899⟩,
  ⟨3150174,3467859⟩,
  ⟨3150128,3467819⟩,
  ⟨3150083,3467779⟩,
  ⟨3150037,3467740⟩,
  ⟨3149992,3467700⟩,
  ⟨3149946,3467660⟩,
  ⟨3149901,3467620⟩,
  ⟨3149855,3467581⟩,
  ⟨3149810,3467541⟩,
  ⟨3149764,3467501⟩,
  ⟨3149718,3467461⟩,
  ⟨3149673,3467422⟩,
  ⟨3149627,3467382⟩,
  ⟨3149582,3467342⟩,
  ⟨3149536,3467302⟩,
  ⟨3149491,3467263⟩,
  ⟨3149445,3467223⟩,
  ⟨3149400,3467183⟩,
  ⟨3149354,3467143⟩,
  ⟨3149309,3467104⟩
]

theorem screenA125000Block13504_13536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13504 screenA125000Boundary13536 screenA125000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13504 screenA125000Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13536_13568 : List CellEndpoint := [
  ⟨3149263,3467064⟩,
  ⟨3149218,3467024⟩,
  ⟨3149172,3466985⟩,
  ⟨3149127,3466945⟩,
  ⟨3149081,3466905⟩,
  ⟨3149036,3466866⟩,
  ⟨3148990,3466826⟩,
  ⟨3148945,3466786⟩,
  ⟨3148899,3466746⟩,
  ⟨3148854,3466707⟩,
  ⟨3148808,3466667⟩,
  ⟨3148763,3466627⟩,
  ⟨3148717,3466588⟩,
  ⟨3148672,3466548⟩,
  ⟨3148626,3466508⟩,
  ⟨3148581,3466469⟩,
  ⟨3148535,3466429⟩,
  ⟨3148490,3466389⟩,
  ⟨3148445,3466350⟩,
  ⟨3148399,3466310⟩,
  ⟨3148354,3466270⟩,
  ⟨3148308,3466231⟩,
  ⟨3148263,3466191⟩,
  ⟨3148217,3466151⟩,
  ⟨3148172,3466112⟩,
  ⟨3148126,3466072⟩,
  ⟨3148081,3466032⟩,
  ⟨3148036,3465993⟩,
  ⟨3147990,3465953⟩,
  ⟨3147945,3465913⟩,
  ⟨3147899,3465874⟩,
  ⟨3147854,3465834⟩
]

theorem screenA125000Block13536_13568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13536 screenA125000Boundary13568 screenA125000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13536 screenA125000Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13568_13600 : List CellEndpoint := [
  ⟨3147808,3465794⟩,
  ⟨3147763,3465755⟩,
  ⟨3147718,3465715⟩,
  ⟨3147672,3465676⟩,
  ⟨3147627,3465636⟩,
  ⟨3147581,3465596⟩,
  ⟨3147536,3465557⟩,
  ⟨3147491,3465517⟩,
  ⟨3147445,3465477⟩,
  ⟨3147400,3465438⟩,
  ⟨3147354,3465398⟩,
  ⟨3147309,3465359⟩,
  ⟨3147264,3465319⟩,
  ⟨3147218,3465279⟩,
  ⟨3147173,3465240⟩,
  ⟨3147127,3465200⟩,
  ⟨3147082,3465161⟩,
  ⟨3147037,3465121⟩,
  ⟨3146991,3465081⟩,
  ⟨3146946,3465042⟩,
  ⟨3146900,3465002⟩,
  ⟨3146855,3464963⟩,
  ⟨3146810,3464923⟩,
  ⟨3146764,3464884⟩,
  ⟨3146719,3464844⟩,
  ⟨3146674,3464804⟩,
  ⟨3146628,3464765⟩,
  ⟨3146583,3464725⟩,
  ⟨3146538,3464686⟩,
  ⟨3146492,3464646⟩,
  ⟨3146447,3464607⟩,
  ⟨3146402,3464567⟩
]

theorem screenA125000Block13568_13600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13568 screenA125000Boundary13600 screenA125000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13568 screenA125000Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13600_13632 : List CellEndpoint := [
  ⟨3146356,3464527⟩,
  ⟨3146311,3464488⟩,
  ⟨3146265,3464448⟩,
  ⟨3146220,3464409⟩,
  ⟨3146175,3464369⟩,
  ⟨3146129,3464330⟩,
  ⟨3146084,3464290⟩,
  ⟨3146039,3464251⟩,
  ⟨3145993,3464211⟩,
  ⟨3145948,3464172⟩,
  ⟨3145903,3464132⟩,
  ⟨3145858,3464093⟩,
  ⟨3145812,3464053⟩,
  ⟨3145767,3464013⟩,
  ⟨3145722,3463974⟩,
  ⟨3145676,3463934⟩,
  ⟨3145631,3463895⟩,
  ⟨3145586,3463855⟩,
  ⟨3145540,3463816⟩,
  ⟨3145495,3463776⟩,
  ⟨3145450,3463737⟩,
  ⟨3145404,3463697⟩,
  ⟨3145359,3463658⟩,
  ⟨3145314,3463618⟩,
  ⟨3145269,3463579⟩,
  ⟨3145223,3463539⟩,
  ⟨3145178,3463500⟩,
  ⟨3145133,3463460⟩,
  ⟨3145087,3463421⟩,
  ⟨3145042,3463381⟩,
  ⟨3144997,3463342⟩,
  ⟨3144952,3463302⟩
]

theorem screenA125000Block13600_13632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13600 screenA125000Boundary13632 screenA125000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13600 screenA125000Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13632_13664 : List CellEndpoint := [
  ⟨3144906,3463263⟩,
  ⟨3144861,3463224⟩,
  ⟨3144816,3463184⟩,
  ⟨3144771,3463145⟩,
  ⟨3144725,3463105⟩,
  ⟨3144680,3463066⟩,
  ⟨3144635,3463026⟩,
  ⟨3144589,3462987⟩,
  ⟨3144544,3462947⟩,
  ⟨3144499,3462908⟩,
  ⟨3144454,3462868⟩,
  ⟨3144408,3462829⟩,
  ⟨3144363,3462790⟩,
  ⟨3144318,3462750⟩,
  ⟨3144273,3462711⟩,
  ⟨3144227,3462671⟩,
  ⟨3144182,3462632⟩,
  ⟨3144137,3462592⟩,
  ⟨3144092,3462553⟩,
  ⟨3144047,3462513⟩,
  ⟨3144001,3462474⟩,
  ⟨3143956,3462435⟩,
  ⟨3143911,3462395⟩,
  ⟨3143866,3462356⟩,
  ⟨3143820,3462316⟩,
  ⟨3143775,3462277⟩,
  ⟨3143730,3462238⟩,
  ⟨3143685,3462198⟩,
  ⟨3143640,3462159⟩,
  ⟨3143594,3462119⟩,
  ⟨3143549,3462080⟩,
  ⟨3143504,3462041⟩
]

theorem screenA125000Block13632_13664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13632 screenA125000Boundary13664 screenA125000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13632 screenA125000Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13664_13696 : List CellEndpoint := [
  ⟨3143459,3462001⟩,
  ⟨3143414,3461962⟩,
  ⟨3143368,3461922⟩,
  ⟨3143323,3461883⟩,
  ⟨3143278,3461844⟩,
  ⟨3143233,3461804⟩,
  ⟨3143188,3461765⟩,
  ⟨3143143,3461725⟩,
  ⟨3143097,3461686⟩,
  ⟨3143052,3461647⟩,
  ⟨3143007,3461607⟩,
  ⟨3142962,3461568⟩,
  ⟨3142917,3461529⟩,
  ⟨3142871,3461489⟩,
  ⟨3142826,3461450⟩,
  ⟨3142781,3461411⟩,
  ⟨3142736,3461371⟩,
  ⟨3142691,3461332⟩,
  ⟨3142646,3461292⟩,
  ⟨3142601,3461253⟩,
  ⟨3142555,3461214⟩,
  ⟨3142510,3461174⟩,
  ⟨3142465,3461135⟩,
  ⟨3142420,3461096⟩,
  ⟨3142375,3461056⟩,
  ⟨3142330,3461017⟩,
  ⟨3142285,3460978⟩,
  ⟨3142239,3460938⟩,
  ⟨3142194,3460899⟩,
  ⟨3142149,3460860⟩,
  ⟨3142104,3460820⟩,
  ⟨3142059,3460781⟩
]

theorem screenA125000Block13664_13696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13664 screenA125000Boundary13696 screenA125000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13664 screenA125000Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13696_13728 : List CellEndpoint := [
  ⟨3142014,3460742⟩,
  ⟨3141969,3460703⟩,
  ⟨3141924,3460663⟩,
  ⟨3141878,3460624⟩,
  ⟨3141833,3460585⟩,
  ⟨3141788,3460545⟩,
  ⟨3141743,3460506⟩,
  ⟨3141698,3460467⟩,
  ⟨3141653,3460427⟩,
  ⟨3141608,3460388⟩,
  ⟨3141563,3460349⟩,
  ⟨3141518,3460310⟩,
  ⟨3141473,3460270⟩,
  ⟨3141428,3460231⟩,
  ⟨3141382,3460192⟩,
  ⟨3141337,3460152⟩,
  ⟨3141292,3460113⟩,
  ⟨3141247,3460074⟩,
  ⟨3141202,3460035⟩,
  ⟨3141157,3459995⟩,
  ⟨3141112,3459956⟩,
  ⟨3141067,3459917⟩,
  ⟨3141022,3459878⟩,
  ⟨3140977,3459838⟩,
  ⟨3140932,3459799⟩,
  ⟨3140887,3459760⟩,
  ⟨3140842,3459720⟩,
  ⟨3140797,3459681⟩,
  ⟨3140751,3459642⟩,
  ⟨3140706,3459603⟩,
  ⟨3140661,3459564⟩,
  ⟨3140616,3459524⟩
]

theorem screenA125000Block13696_13728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13696 screenA125000Boundary13728 screenA125000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13696 screenA125000Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13728_13760 : List CellEndpoint := [
  ⟨3140571,3459485⟩,
  ⟨3140526,3459446⟩,
  ⟨3140481,3459407⟩,
  ⟨3140436,3459367⟩,
  ⟨3140391,3459328⟩,
  ⟨3140346,3459289⟩,
  ⟨3140301,3459250⟩,
  ⟨3140256,3459210⟩,
  ⟨3140211,3459171⟩,
  ⟨3140166,3459132⟩,
  ⟨3140121,3459093⟩,
  ⟨3140076,3459054⟩,
  ⟨3140031,3459014⟩,
  ⟨3139986,3458975⟩,
  ⟨3139941,3458936⟩,
  ⟨3139896,3458897⟩,
  ⟨3139851,3458858⟩,
  ⟨3139806,3458818⟩,
  ⟨3139761,3458779⟩,
  ⟨3139716,3458740⟩,
  ⟨3139671,3458701⟩,
  ⟨3139626,3458662⟩,
  ⟨3139581,3458622⟩,
  ⟨3139536,3458583⟩,
  ⟨3139491,3458544⟩,
  ⟨3139446,3458505⟩,
  ⟨3139401,3458466⟩,
  ⟨3139356,3458427⟩,
  ⟨3139311,3458387⟩,
  ⟨3139266,3458348⟩,
  ⟨3139221,3458309⟩,
  ⟨3139176,3458270⟩
]

theorem screenA125000Block13728_13760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13728 screenA125000Boundary13760 screenA125000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13728 screenA125000Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13760_13792 : List CellEndpoint := [
  ⟨3139131,3458231⟩,
  ⟨3139086,3458192⟩,
  ⟨3139041,3458152⟩,
  ⟨3138996,3458113⟩,
  ⟨3138952,3458074⟩,
  ⟨3138907,3458035⟩,
  ⟨3138862,3457996⟩,
  ⟨3138817,3457957⟩,
  ⟨3138772,3457918⟩,
  ⟨3138727,3457878⟩,
  ⟨3138682,3457839⟩,
  ⟨3138637,3457800⟩,
  ⟨3138592,3457761⟩,
  ⟨3138547,3457722⟩,
  ⟨3138502,3457683⟩,
  ⟨3138457,3457644⟩,
  ⟨3138412,3457605⟩,
  ⟨3138367,3457565⟩,
  ⟨3138322,3457526⟩,
  ⟨3138277,3457487⟩,
  ⟨3138233,3457448⟩,
  ⟨3138188,3457409⟩,
  ⟨3138143,3457370⟩,
  ⟨3138098,3457331⟩,
  ⟨3138053,3457292⟩,
  ⟨3138008,3457253⟩,
  ⟨3137963,3457214⟩,
  ⟨3137918,3457174⟩,
  ⟨3137873,3457135⟩,
  ⟨3137828,3457096⟩,
  ⟨3137783,3457057⟩,
  ⟨3137739,3457018⟩
]

theorem screenA125000Block13760_13792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13760 screenA125000Boundary13792 screenA125000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13760 screenA125000Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13792_13824 : List CellEndpoint := [
  ⟨3137694,3456979⟩,
  ⟨3137649,3456940⟩,
  ⟨3137604,3456901⟩,
  ⟨3137559,3456862⟩,
  ⟨3137514,3456823⟩,
  ⟨3137469,3456784⟩,
  ⟨3137424,3456745⟩,
  ⟨3137379,3456706⟩,
  ⟨3137335,3456666⟩,
  ⟨3137290,3456627⟩,
  ⟨3137245,3456588⟩,
  ⟨3137200,3456549⟩,
  ⟨3137155,3456510⟩,
  ⟨3137110,3456471⟩,
  ⟨3137065,3456432⟩,
  ⟨3137021,3456393⟩,
  ⟨3136976,3456354⟩,
  ⟨3136931,3456315⟩,
  ⟨3136886,3456276⟩,
  ⟨3136841,3456237⟩,
  ⟨3136796,3456198⟩,
  ⟨3136751,3456159⟩,
  ⟨3136707,3456120⟩,
  ⟨3136662,3456081⟩,
  ⟨3136617,3456042⟩,
  ⟨3136572,3456003⟩,
  ⟨3136527,3455964⟩,
  ⟨3136482,3455925⟩,
  ⟨3136438,3455886⟩,
  ⟨3136393,3455847⟩,
  ⟨3136348,3455808⟩,
  ⟨3136303,3455769⟩
]

theorem screenA125000Block13792_13824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13792 screenA125000Boundary13824 screenA125000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13792 screenA125000Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13312_13376 : List CellEndpoint := screenA125000Rows13312_13344++screenA125000Rows13344_13376
theorem screenA125000Block13312_13376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary13376 screenA125000Rows13312_13376 :=
  screenA125000Block13312_13344.append screenA125000Block13344_13376

def screenA125000Rows13376_13440 : List CellEndpoint := screenA125000Rows13376_13408++screenA125000Rows13408_13440
theorem screenA125000Block13376_13440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13376 screenA125000Boundary13440 screenA125000Rows13376_13440 :=
  screenA125000Block13376_13408.append screenA125000Block13408_13440

def screenA125000Rows13312_13440 : List CellEndpoint := screenA125000Rows13312_13376++screenA125000Rows13376_13440
theorem screenA125000Block13312_13440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary13440 screenA125000Rows13312_13440 :=
  screenA125000Block13312_13376.append screenA125000Block13376_13440

def screenA125000Rows13440_13504 : List CellEndpoint := screenA125000Rows13440_13472++screenA125000Rows13472_13504
theorem screenA125000Block13440_13504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13440 screenA125000Boundary13504 screenA125000Rows13440_13504 :=
  screenA125000Block13440_13472.append screenA125000Block13472_13504

def screenA125000Rows13504_13568 : List CellEndpoint := screenA125000Rows13504_13536++screenA125000Rows13536_13568
theorem screenA125000Block13504_13568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13504 screenA125000Boundary13568 screenA125000Rows13504_13568 :=
  screenA125000Block13504_13536.append screenA125000Block13536_13568

def screenA125000Rows13440_13568 : List CellEndpoint := screenA125000Rows13440_13504++screenA125000Rows13504_13568
theorem screenA125000Block13440_13568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13440 screenA125000Boundary13568 screenA125000Rows13440_13568 :=
  screenA125000Block13440_13504.append screenA125000Block13504_13568

def screenA125000Rows13312_13568 : List CellEndpoint := screenA125000Rows13312_13440++screenA125000Rows13440_13568
theorem screenA125000Block13312_13568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary13568 screenA125000Rows13312_13568 :=
  screenA125000Block13312_13440.append screenA125000Block13440_13568

def screenA125000Rows13568_13632 : List CellEndpoint := screenA125000Rows13568_13600++screenA125000Rows13600_13632
theorem screenA125000Block13568_13632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13568 screenA125000Boundary13632 screenA125000Rows13568_13632 :=
  screenA125000Block13568_13600.append screenA125000Block13600_13632

def screenA125000Rows13632_13696 : List CellEndpoint := screenA125000Rows13632_13664++screenA125000Rows13664_13696
theorem screenA125000Block13632_13696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13632 screenA125000Boundary13696 screenA125000Rows13632_13696 :=
  screenA125000Block13632_13664.append screenA125000Block13664_13696

def screenA125000Rows13568_13696 : List CellEndpoint := screenA125000Rows13568_13632++screenA125000Rows13632_13696
theorem screenA125000Block13568_13696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13568 screenA125000Boundary13696 screenA125000Rows13568_13696 :=
  screenA125000Block13568_13632.append screenA125000Block13632_13696

def screenA125000Rows13696_13760 : List CellEndpoint := screenA125000Rows13696_13728++screenA125000Rows13728_13760
theorem screenA125000Block13696_13760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13696 screenA125000Boundary13760 screenA125000Rows13696_13760 :=
  screenA125000Block13696_13728.append screenA125000Block13728_13760

def screenA125000Rows13760_13824 : List CellEndpoint := screenA125000Rows13760_13792++screenA125000Rows13792_13824
theorem screenA125000Block13760_13824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13760 screenA125000Boundary13824 screenA125000Rows13760_13824 :=
  screenA125000Block13760_13792.append screenA125000Block13792_13824

def screenA125000Rows13696_13824 : List CellEndpoint := screenA125000Rows13696_13760++screenA125000Rows13760_13824
theorem screenA125000Block13696_13824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13696 screenA125000Boundary13824 screenA125000Rows13696_13824 :=
  screenA125000Block13696_13760.append screenA125000Block13760_13824

def screenA125000Rows13568_13824 : List CellEndpoint := screenA125000Rows13568_13696++screenA125000Rows13696_13824
theorem screenA125000Block13568_13824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13568 screenA125000Boundary13824 screenA125000Rows13568_13824 :=
  screenA125000Block13568_13696.append screenA125000Block13696_13824

def screenA125000Rows13312_13824 : List CellEndpoint := screenA125000Rows13312_13568++screenA125000Rows13568_13824
theorem screenA125000Block13312_13824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary13824 screenA125000Rows13312_13824 :=
  screenA125000Block13312_13568.append screenA125000Block13568_13824

end V8.RealModel.ScreenGrid
