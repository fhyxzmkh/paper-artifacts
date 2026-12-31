import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows10240_10272 : List CellEndpoint := [
  ⟨3287421,3588166⟩,
  ⟨3287364,3588115⟩,
  ⟨3287308,3588065⟩,
  ⟨3287252,3588014⟩,
  ⟨3287196,3587963⟩,
  ⟨3287139,3587912⟩,
  ⟨3287083,3587861⟩,
  ⟨3287027,3587810⟩,
  ⟨3286970,3587759⟩,
  ⟨3286914,3587708⟩,
  ⟨3286858,3587657⟩,
  ⟨3286801,3587606⟩,
  ⟨3286745,3587556⟩,
  ⟨3286689,3587505⟩,
  ⟨3286633,3587454⟩,
  ⟨3286576,3587403⟩,
  ⟨3286520,3587352⟩,
  ⟨3286464,3587301⟩,
  ⟨3286408,3587250⟩,
  ⟨3286351,3587199⟩,
  ⟨3286295,3587149⟩,
  ⟨3286239,3587098⟩,
  ⟨3286183,3587047⟩,
  ⟨3286126,3586996⟩,
  ⟨3286070,3586945⟩,
  ⟨3286014,3586894⟩,
  ⟨3285958,3586844⟩,
  ⟨3285902,3586793⟩,
  ⟨3285845,3586742⟩,
  ⟨3285789,3586691⟩,
  ⟨3285733,3586640⟩,
  ⟨3285677,3586590⟩
]

theorem screenA114500Block10240_10272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary10272 screenA114500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10240 screenA114500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10272_10304 : List CellEndpoint := [
  ⟨3285621,3586539⟩,
  ⟨3285564,3586488⟩,
  ⟨3285508,3586437⟩,
  ⟨3285452,3586386⟩,
  ⟨3285396,3586336⟩,
  ⟨3285340,3586285⟩,
  ⟨3285284,3586234⟩,
  ⟨3285227,3586183⟩,
  ⟨3285171,3586133⟩,
  ⟨3285115,3586082⟩,
  ⟨3285059,3586031⟩,
  ⟨3285003,3585980⟩,
  ⟨3284947,3585930⟩,
  ⟨3284891,3585879⟩,
  ⟨3284834,3585828⟩,
  ⟨3284778,3585777⟩,
  ⟨3284722,3585727⟩,
  ⟨3284666,3585676⟩,
  ⟨3284610,3585625⟩,
  ⟨3284554,3585574⟩,
  ⟨3284498,3585524⟩,
  ⟨3284442,3585473⟩,
  ⟨3284386,3585422⟩,
  ⟨3284330,3585372⟩,
  ⟨3284273,3585321⟩,
  ⟨3284217,3585270⟩,
  ⟨3284161,3585220⟩,
  ⟨3284105,3585169⟩,
  ⟨3284049,3585118⟩,
  ⟨3283993,3585067⟩,
  ⟨3283937,3585017⟩,
  ⟨3283881,3584966⟩
]

theorem screenA114500Block10272_10304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10272 screenA114500Boundary10304 screenA114500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10272 screenA114500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10304_10336 : List CellEndpoint := [
  ⟨3283825,3584915⟩,
  ⟨3283769,3584865⟩,
  ⟨3283713,3584814⟩,
  ⟨3283657,3584764⟩,
  ⟨3283601,3584713⟩,
  ⟨3283545,3584662⟩,
  ⟨3283489,3584612⟩,
  ⟨3283433,3584561⟩,
  ⟨3283377,3584510⟩,
  ⟨3283321,3584460⟩,
  ⟨3283265,3584409⟩,
  ⟨3283209,3584359⟩,
  ⟨3283153,3584308⟩,
  ⟨3283097,3584257⟩,
  ⟨3283041,3584207⟩,
  ⟨3282985,3584156⟩,
  ⟨3282929,3584106⟩,
  ⟨3282873,3584055⟩,
  ⟨3282817,3584004⟩,
  ⟨3282761,3583954⟩,
  ⟨3282705,3583903⟩,
  ⟨3282649,3583853⟩,
  ⟨3282593,3583802⟩,
  ⟨3282537,3583751⟩,
  ⟨3282481,3583701⟩,
  ⟨3282425,3583650⟩,
  ⟨3282369,3583600⟩,
  ⟨3282313,3583549⟩,
  ⟨3282257,3583499⟩,
  ⟨3282201,3583448⟩,
  ⟨3282145,3583398⟩,
  ⟨3282089,3583347⟩
]

theorem screenA114500Block10304_10336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10304 screenA114500Boundary10336 screenA114500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10304 screenA114500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10336_10368 : List CellEndpoint := [
  ⟨3282034,3583297⟩,
  ⟨3281978,3583246⟩,
  ⟨3281922,3583196⟩,
  ⟨3281866,3583145⟩,
  ⟨3281810,3583095⟩,
  ⟨3281754,3583044⟩,
  ⟨3281698,3582994⟩,
  ⟨3281642,3582943⟩,
  ⟨3281586,3582893⟩,
  ⟨3281530,3582842⟩,
  ⟨3281475,3582792⟩,
  ⟨3281419,3582741⟩,
  ⟨3281363,3582691⟩,
  ⟨3281307,3582640⟩,
  ⟨3281251,3582590⟩,
  ⟨3281195,3582539⟩,
  ⟨3281139,3582489⟩,
  ⟨3281083,3582438⟩,
  ⟨3281028,3582388⟩,
  ⟨3280972,3582337⟩,
  ⟨3280916,3582287⟩,
  ⟨3280860,3582237⟩,
  ⟨3280804,3582186⟩,
  ⟨3280748,3582136⟩,
  ⟨3280693,3582085⟩,
  ⟨3280637,3582035⟩,
  ⟨3280581,3581984⟩,
  ⟨3280525,3581934⟩,
  ⟨3280469,3581884⟩,
  ⟨3280414,3581833⟩,
  ⟨3280358,3581783⟩,
  ⟨3280302,3581732⟩
]

theorem screenA114500Block10336_10368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10336 screenA114500Boundary10368 screenA114500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10336 screenA114500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10368_10400 : List CellEndpoint := [
  ⟨3280246,3581682⟩,
  ⟨3280190,3581632⟩,
  ⟨3280135,3581581⟩,
  ⟨3280079,3581531⟩,
  ⟨3280023,3581481⟩,
  ⟨3279967,3581430⟩,
  ⟨3279912,3581380⟩,
  ⟨3279856,3581330⟩,
  ⟨3279800,3581279⟩,
  ⟨3279744,3581229⟩,
  ⟨3279689,3581178⟩,
  ⟨3279633,3581128⟩,
  ⟨3279577,3581078⟩,
  ⟨3279521,3581027⟩,
  ⟨3279466,3580977⟩,
  ⟨3279410,3580927⟩,
  ⟨3279354,3580876⟩,
  ⟨3279298,3580826⟩,
  ⟨3279243,3580776⟩,
  ⟨3279187,3580726⟩,
  ⟨3279131,3580675⟩,
  ⟨3279076,3580625⟩,
  ⟨3279020,3580575⟩,
  ⟨3278964,3580524⟩,
  ⟨3278909,3580474⟩,
  ⟨3278853,3580424⟩,
  ⟨3278797,3580374⟩,
  ⟨3278742,3580323⟩,
  ⟨3278686,3580273⟩,
  ⟨3278630,3580223⟩,
  ⟨3278575,3580172⟩,
  ⟨3278519,3580122⟩
]

theorem screenA114500Block10368_10400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10368 screenA114500Boundary10400 screenA114500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10368 screenA114500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10400_10432 : List CellEndpoint := [
  ⟨3278463,3580072⟩,
  ⟨3278408,3580022⟩,
  ⟨3278352,3579971⟩,
  ⟨3278296,3579921⟩,
  ⟨3278241,3579871⟩,
  ⟨3278185,3579821⟩,
  ⟨3278129,3579770⟩,
  ⟨3278074,3579720⟩,
  ⟨3278018,3579670⟩,
  ⟨3277963,3579620⟩,
  ⟨3277907,3579570⟩,
  ⟨3277851,3579519⟩,
  ⟨3277796,3579469⟩,
  ⟨3277740,3579419⟩,
  ⟨3277685,3579369⟩,
  ⟨3277629,3579319⟩,
  ⟨3277573,3579268⟩,
  ⟨3277518,3579218⟩,
  ⟨3277462,3579168⟩,
  ⟨3277407,3579118⟩,
  ⟨3277351,3579068⟩,
  ⟨3277295,3579018⟩,
  ⟨3277240,3578967⟩,
  ⟨3277184,3578917⟩,
  ⟨3277129,3578867⟩,
  ⟨3277073,3578817⟩,
  ⟨3277018,3578767⟩,
  ⟨3276962,3578717⟩,
  ⟨3276907,3578667⟩,
  ⟨3276851,3578616⟩,
  ⟨3276796,3578566⟩,
  ⟨3276740,3578516⟩
]

theorem screenA114500Block10400_10432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10400 screenA114500Boundary10432 screenA114500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10400 screenA114500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10432_10464 : List CellEndpoint := [
  ⟨3276685,3578466⟩,
  ⟨3276629,3578416⟩,
  ⟨3276574,3578366⟩,
  ⟨3276518,3578316⟩,
  ⟨3276463,3578266⟩,
  ⟨3276407,3578216⟩,
  ⟨3276352,3578165⟩,
  ⟨3276296,3578115⟩,
  ⟨3276241,3578065⟩,
  ⟨3276185,3578015⟩,
  ⟨3276130,3577965⟩,
  ⟨3276074,3577915⟩,
  ⟨3276019,3577865⟩,
  ⟨3275963,3577815⟩,
  ⟨3275908,3577765⟩,
  ⟨3275852,3577715⟩,
  ⟨3275797,3577665⟩,
  ⟨3275741,3577615⟩,
  ⟨3275686,3577565⟩,
  ⟨3275630,3577515⟩,
  ⟨3275575,3577465⟩,
  ⟨3275520,3577415⟩,
  ⟨3275464,3577365⟩,
  ⟨3275409,3577314⟩,
  ⟨3275353,3577264⟩,
  ⟨3275298,3577214⟩,
  ⟨3275242,3577164⟩,
  ⟨3275187,3577114⟩,
  ⟨3275132,3577064⟩,
  ⟨3275076,3577014⟩,
  ⟨3275021,3576964⟩,
  ⟨3274965,3576914⟩
]

theorem screenA114500Block10432_10464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10432 screenA114500Boundary10464 screenA114500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10432 screenA114500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10464_10496 : List CellEndpoint := [
  ⟨3274910,3576864⟩,
  ⟨3274855,3576814⟩,
  ⟨3274799,3576765⟩,
  ⟨3274744,3576715⟩,
  ⟨3274688,3576665⟩,
  ⟨3274633,3576615⟩,
  ⟨3274578,3576565⟩,
  ⟨3274522,3576515⟩,
  ⟨3274467,3576465⟩,
  ⟨3274412,3576415⟩,
  ⟨3274356,3576365⟩,
  ⟨3274301,3576315⟩,
  ⟨3274246,3576265⟩,
  ⟨3274190,3576215⟩,
  ⟨3274135,3576165⟩,
  ⟨3274080,3576115⟩,
  ⟨3274024,3576065⟩,
  ⟨3273969,3576015⟩,
  ⟨3273914,3575965⟩,
  ⟨3273858,3575916⟩,
  ⟨3273803,3575866⟩,
  ⟨3273748,3575816⟩,
  ⟨3273692,3575766⟩,
  ⟨3273637,3575716⟩,
  ⟨3273582,3575666⟩,
  ⟨3273526,3575616⟩,
  ⟨3273471,3575566⟩,
  ⟨3273416,3575516⟩,
  ⟨3273361,3575467⟩,
  ⟨3273305,3575417⟩,
  ⟨3273250,3575367⟩,
  ⟨3273195,3575317⟩
]

theorem screenA114500Block10464_10496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10464 screenA114500Boundary10496 screenA114500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10464 screenA114500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10496_10528 : List CellEndpoint := [
  ⟨3273140,3575267⟩,
  ⟨3273084,3575217⟩,
  ⟨3273029,3575167⟩,
  ⟨3272974,3575118⟩,
  ⟨3272919,3575068⟩,
  ⟨3272863,3575018⟩,
  ⟨3272808,3574968⟩,
  ⟨3272753,3574918⟩,
  ⟨3272698,3574868⟩,
  ⟨3272642,3574819⟩,
  ⟨3272587,3574769⟩,
  ⟨3272532,3574719⟩,
  ⟨3272477,3574669⟩,
  ⟨3272422,3574619⟩,
  ⟨3272366,3574570⟩,
  ⟨3272311,3574520⟩,
  ⟨3272256,3574470⟩,
  ⟨3272201,3574420⟩,
  ⟨3272146,3574371⟩,
  ⟨3272090,3574321⟩,
  ⟨3272035,3574271⟩,
  ⟨3271980,3574221⟩,
  ⟨3271925,3574171⟩,
  ⟨3271870,3574122⟩,
  ⟨3271815,3574072⟩,
  ⟨3271759,3574022⟩,
  ⟨3271704,3573972⟩,
  ⟨3271649,3573923⟩,
  ⟨3271594,3573873⟩,
  ⟨3271539,3573823⟩,
  ⟨3271484,3573774⟩,
  ⟨3271429,3573724⟩
]

theorem screenA114500Block10496_10528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10496 screenA114500Boundary10528 screenA114500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10496 screenA114500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10528_10560 : List CellEndpoint := [
  ⟨3271373,3573674⟩,
  ⟨3271318,3573624⟩,
  ⟨3271263,3573575⟩,
  ⟨3271208,3573525⟩,
  ⟨3271153,3573475⟩,
  ⟨3271098,3573426⟩,
  ⟨3271043,3573376⟩,
  ⟨3270988,3573326⟩,
  ⟨3270933,3573276⟩,
  ⟨3270877,3573227⟩,
  ⟨3270822,3573177⟩,
  ⟨3270767,3573127⟩,
  ⟨3270712,3573078⟩,
  ⟨3270657,3573028⟩,
  ⟨3270602,3572978⟩,
  ⟨3270547,3572929⟩,
  ⟨3270492,3572879⟩,
  ⟨3270437,3572829⟩,
  ⟨3270382,3572780⟩,
  ⟨3270327,3572730⟩,
  ⟨3270272,3572681⟩,
  ⟨3270217,3572631⟩,
  ⟨3270162,3572581⟩,
  ⟨3270106,3572532⟩,
  ⟨3270051,3572482⟩,
  ⟨3269996,3572432⟩,
  ⟨3269941,3572383⟩,
  ⟨3269886,3572333⟩,
  ⟨3269831,3572284⟩,
  ⟨3269776,3572234⟩,
  ⟨3269721,3572184⟩,
  ⟨3269666,3572135⟩
]

theorem screenA114500Block10528_10560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10528 screenA114500Boundary10560 screenA114500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10528 screenA114500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10560_10592 : List CellEndpoint := [
  ⟨3269611,3572085⟩,
  ⟨3269556,3572036⟩,
  ⟨3269501,3571986⟩,
  ⟨3269446,3571936⟩,
  ⟨3269391,3571887⟩,
  ⟨3269336,3571837⟩,
  ⟨3269281,3571788⟩,
  ⟨3269226,3571738⟩,
  ⟨3269171,3571689⟩,
  ⟨3269116,3571639⟩,
  ⟨3269061,3571590⟩,
  ⟨3269006,3571540⟩,
  ⟨3268951,3571490⟩,
  ⟨3268897,3571441⟩,
  ⟨3268842,3571391⟩,
  ⟨3268787,3571342⟩,
  ⟨3268732,3571292⟩,
  ⟨3268677,3571243⟩,
  ⟨3268622,3571193⟩,
  ⟨3268567,3571144⟩,
  ⟨3268512,3571094⟩,
  ⟨3268457,3571045⟩,
  ⟨3268402,3570995⟩,
  ⟨3268347,3570946⟩,
  ⟨3268292,3570896⟩,
  ⟨3268237,3570847⟩,
  ⟨3268183,3570797⟩,
  ⟨3268128,3570748⟩,
  ⟨3268073,3570698⟩,
  ⟨3268018,3570649⟩,
  ⟨3267963,3570599⟩,
  ⟨3267908,3570550⟩
]

theorem screenA114500Block10560_10592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10560 screenA114500Boundary10592 screenA114500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10560 screenA114500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10592_10624 : List CellEndpoint := [
  ⟨3267853,3570500⟩,
  ⟨3267798,3570451⟩,
  ⟨3267743,3570402⟩,
  ⟨3267689,3570352⟩,
  ⟨3267634,3570303⟩,
  ⟨3267579,3570253⟩,
  ⟨3267524,3570204⟩,
  ⟨3267469,3570154⟩,
  ⟨3267414,3570105⟩,
  ⟨3267360,3570056⟩,
  ⟨3267305,3570006⟩,
  ⟨3267250,3569957⟩,
  ⟨3267195,3569907⟩,
  ⟨3267140,3569858⟩,
  ⟨3267085,3569808⟩,
  ⟨3267031,3569759⟩,
  ⟨3266976,3569710⟩,
  ⟨3266921,3569660⟩,
  ⟨3266866,3569611⟩,
  ⟨3266811,3569562⟩,
  ⟨3266757,3569512⟩,
  ⟨3266702,3569463⟩,
  ⟨3266647,3569413⟩,
  ⟨3266592,3569364⟩,
  ⟨3266537,3569315⟩,
  ⟨3266483,3569265⟩,
  ⟨3266428,3569216⟩,
  ⟨3266373,3569167⟩,
  ⟨3266318,3569117⟩,
  ⟨3266264,3569068⟩,
  ⟨3266209,3569019⟩,
  ⟨3266154,3568969⟩
]

theorem screenA114500Block10592_10624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10592 screenA114500Boundary10624 screenA114500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10592 screenA114500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10624_10656 : List CellEndpoint := [
  ⟨3266099,3568920⟩,
  ⟨3266045,3568871⟩,
  ⟨3265990,3568821⟩,
  ⟨3265935,3568772⟩,
  ⟨3265880,3568723⟩,
  ⟨3265826,3568673⟩,
  ⟨3265771,3568624⟩,
  ⟨3265716,3568575⟩,
  ⟨3265662,3568525⟩,
  ⟨3265607,3568476⟩,
  ⟨3265552,3568427⟩,
  ⟨3265497,3568378⟩,
  ⟨3265443,3568328⟩,
  ⟨3265388,3568279⟩,
  ⟨3265333,3568230⟩,
  ⟨3265279,3568181⟩,
  ⟨3265224,3568131⟩,
  ⟨3265169,3568082⟩,
  ⟨3265115,3568033⟩,
  ⟨3265060,3567983⟩,
  ⟨3265005,3567934⟩,
  ⟨3264950,3567885⟩,
  ⟨3264896,3567836⟩,
  ⟨3264841,3567787⟩,
  ⟨3264787,3567737⟩,
  ⟨3264732,3567688⟩,
  ⟨3264677,3567639⟩,
  ⟨3264623,3567590⟩,
  ⟨3264568,3567540⟩,
  ⟨3264513,3567491⟩,
  ⟨3264459,3567442⟩,
  ⟨3264404,3567393⟩
]

theorem screenA114500Block10624_10656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10624 screenA114500Boundary10656 screenA114500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10624 screenA114500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10656_10688 : List CellEndpoint := [
  ⟨3264349,3567344⟩,
  ⟨3264295,3567294⟩,
  ⟨3264240,3567245⟩,
  ⟨3264185,3567196⟩,
  ⟨3264131,3567147⟩,
  ⟨3264076,3567098⟩,
  ⟨3264022,3567048⟩,
  ⟨3263967,3566999⟩,
  ⟨3263912,3566950⟩,
  ⟨3263858,3566901⟩,
  ⟨3263803,3566852⟩,
  ⟨3263749,3566803⟩,
  ⟨3263694,3566753⟩,
  ⟨3263640,3566704⟩,
  ⟨3263585,3566655⟩,
  ⟨3263530,3566606⟩,
  ⟨3263476,3566557⟩,
  ⟨3263421,3566508⟩,
  ⟨3263367,3566459⟩,
  ⟨3263312,3566410⟩,
  ⟨3263258,3566360⟩,
  ⟨3263203,3566311⟩,
  ⟨3263149,3566262⟩,
  ⟨3263094,3566213⟩,
  ⟨3263040,3566164⟩,
  ⟨3262985,3566115⟩,
  ⟨3262930,3566066⟩,
  ⟨3262876,3566017⟩,
  ⟨3262821,3565968⟩,
  ⟨3262767,3565919⟩,
  ⟨3262712,3565869⟩,
  ⟨3262658,3565820⟩
]

theorem screenA114500Block10656_10688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10656 screenA114500Boundary10688 screenA114500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10656 screenA114500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10688_10720 : List CellEndpoint := [
  ⟨3262603,3565771⟩,
  ⟨3262549,3565722⟩,
  ⟨3262494,3565673⟩,
  ⟨3262440,3565624⟩,
  ⟨3262385,3565575⟩,
  ⟨3262331,3565526⟩,
  ⟨3262277,3565477⟩,
  ⟨3262222,3565428⟩,
  ⟨3262168,3565379⟩,
  ⟨3262113,3565330⟩,
  ⟨3262059,3565281⟩,
  ⟨3262004,3565232⟩,
  ⟨3261950,3565183⟩,
  ⟨3261895,3565134⟩,
  ⟨3261841,3565085⟩,
  ⟨3261786,3565036⟩,
  ⟨3261732,3564987⟩,
  ⟨3261678,3564938⟩,
  ⟨3261623,3564889⟩,
  ⟨3261569,3564840⟩,
  ⟨3261514,3564791⟩,
  ⟨3261460,3564742⟩,
  ⟨3261406,3564693⟩,
  ⟨3261351,3564644⟩,
  ⟨3261297,3564595⟩,
  ⟨3261242,3564546⟩,
  ⟨3261188,3564497⟩,
  ⟨3261134,3564448⟩,
  ⟨3261079,3564399⟩,
  ⟨3261025,3564350⟩,
  ⟨3260970,3564301⟩,
  ⟨3260916,3564252⟩
]

theorem screenA114500Block10688_10720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10688 screenA114500Boundary10720 screenA114500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10688 screenA114500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10720_10752 : List CellEndpoint := [
  ⟨3260862,3564203⟩,
  ⟨3260807,3564154⟩,
  ⟨3260753,3564105⟩,
  ⟨3260699,3564056⟩,
  ⟨3260644,3564007⟩,
  ⟨3260590,3563958⟩,
  ⟨3260536,3563910⟩,
  ⟨3260481,3563861⟩,
  ⟨3260427,3563812⟩,
  ⟨3260373,3563763⟩,
  ⟨3260318,3563714⟩,
  ⟨3260264,3563665⟩,
  ⟨3260210,3563616⟩,
  ⟨3260155,3563567⟩,
  ⟨3260101,3563518⟩,
  ⟨3260047,3563469⟩,
  ⟨3259992,3563421⟩,
  ⟨3259938,3563372⟩,
  ⟨3259884,3563323⟩,
  ⟨3259829,3563274⟩,
  ⟨3259775,3563225⟩,
  ⟨3259721,3563176⟩,
  ⟨3259666,3563127⟩,
  ⟨3259612,3563078⟩,
  ⟨3259558,3563030⟩,
  ⟨3259504,3562981⟩,
  ⟨3259449,3562932⟩,
  ⟨3259395,3562883⟩,
  ⟨3259341,3562834⟩,
  ⟨3259287,3562785⟩,
  ⟨3259232,3562737⟩,
  ⟨3259178,3562688⟩
]

theorem screenA114500Block10720_10752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10720 screenA114500Boundary10752 screenA114500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10720 screenA114500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10240_10304 : List CellEndpoint := screenA114500Rows10240_10272++screenA114500Rows10272_10304
theorem screenA114500Block10240_10304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary10304 screenA114500Rows10240_10304 :=
  screenA114500Block10240_10272.append screenA114500Block10272_10304

def screenA114500Rows10304_10368 : List CellEndpoint := screenA114500Rows10304_10336++screenA114500Rows10336_10368
theorem screenA114500Block10304_10368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10304 screenA114500Boundary10368 screenA114500Rows10304_10368 :=
  screenA114500Block10304_10336.append screenA114500Block10336_10368

def screenA114500Rows10240_10368 : List CellEndpoint := screenA114500Rows10240_10304++screenA114500Rows10304_10368
theorem screenA114500Block10240_10368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary10368 screenA114500Rows10240_10368 :=
  screenA114500Block10240_10304.append screenA114500Block10304_10368

def screenA114500Rows10368_10432 : List CellEndpoint := screenA114500Rows10368_10400++screenA114500Rows10400_10432
theorem screenA114500Block10368_10432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10368 screenA114500Boundary10432 screenA114500Rows10368_10432 :=
  screenA114500Block10368_10400.append screenA114500Block10400_10432

def screenA114500Rows10432_10496 : List CellEndpoint := screenA114500Rows10432_10464++screenA114500Rows10464_10496
theorem screenA114500Block10432_10496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10432 screenA114500Boundary10496 screenA114500Rows10432_10496 :=
  screenA114500Block10432_10464.append screenA114500Block10464_10496

def screenA114500Rows10368_10496 : List CellEndpoint := screenA114500Rows10368_10432++screenA114500Rows10432_10496
theorem screenA114500Block10368_10496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10368 screenA114500Boundary10496 screenA114500Rows10368_10496 :=
  screenA114500Block10368_10432.append screenA114500Block10432_10496

def screenA114500Rows10240_10496 : List CellEndpoint := screenA114500Rows10240_10368++screenA114500Rows10368_10496
theorem screenA114500Block10240_10496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary10496 screenA114500Rows10240_10496 :=
  screenA114500Block10240_10368.append screenA114500Block10368_10496

def screenA114500Rows10496_10560 : List CellEndpoint := screenA114500Rows10496_10528++screenA114500Rows10528_10560
theorem screenA114500Block10496_10560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10496 screenA114500Boundary10560 screenA114500Rows10496_10560 :=
  screenA114500Block10496_10528.append screenA114500Block10528_10560

def screenA114500Rows10560_10624 : List CellEndpoint := screenA114500Rows10560_10592++screenA114500Rows10592_10624
theorem screenA114500Block10560_10624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10560 screenA114500Boundary10624 screenA114500Rows10560_10624 :=
  screenA114500Block10560_10592.append screenA114500Block10592_10624

def screenA114500Rows10496_10624 : List CellEndpoint := screenA114500Rows10496_10560++screenA114500Rows10560_10624
theorem screenA114500Block10496_10624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10496 screenA114500Boundary10624 screenA114500Rows10496_10624 :=
  screenA114500Block10496_10560.append screenA114500Block10560_10624

def screenA114500Rows10624_10688 : List CellEndpoint := screenA114500Rows10624_10656++screenA114500Rows10656_10688
theorem screenA114500Block10624_10688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10624 screenA114500Boundary10688 screenA114500Rows10624_10688 :=
  screenA114500Block10624_10656.append screenA114500Block10656_10688

def screenA114500Rows10688_10752 : List CellEndpoint := screenA114500Rows10688_10720++screenA114500Rows10720_10752
theorem screenA114500Block10688_10752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10688 screenA114500Boundary10752 screenA114500Rows10688_10752 :=
  screenA114500Block10688_10720.append screenA114500Block10720_10752

def screenA114500Rows10624_10752 : List CellEndpoint := screenA114500Rows10624_10688++screenA114500Rows10688_10752
theorem screenA114500Block10624_10752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10624 screenA114500Boundary10752 screenA114500Rows10624_10752 :=
  screenA114500Block10624_10688.append screenA114500Block10688_10752

def screenA114500Rows10496_10752 : List CellEndpoint := screenA114500Rows10496_10624++screenA114500Rows10624_10752
theorem screenA114500Block10496_10752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10496 screenA114500Boundary10752 screenA114500Rows10496_10752 :=
  screenA114500Block10496_10624.append screenA114500Block10624_10752

def screenA114500Rows10240_10752 : List CellEndpoint := screenA114500Rows10240_10496++screenA114500Rows10496_10752
theorem screenA114500Block10240_10752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary10752 screenA114500Rows10240_10752 :=
  screenA114500Block10240_10496.append screenA114500Block10496_10752

end V8.RealModel.ScreenGrid
