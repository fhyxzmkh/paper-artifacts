import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows10240_10272 : List CellEndpoint := [
  ⟨3366183,3661753⟩,
  ⟨3366128,3661703⟩,
  ⟨3366073,3661653⟩,
  ⟨3366017,3661603⟩,
  ⟨3365962,3661553⟩,
  ⟨3365907,3661503⟩,
  ⟨3365851,3661453⟩,
  ⟨3365796,3661403⟩,
  ⟨3365741,3661353⟩,
  ⟨3365686,3661303⟩,
  ⟨3365630,3661253⟩,
  ⟨3365575,3661203⟩,
  ⟨3365520,3661153⟩,
  ⟨3365465,3661103⟩,
  ⟨3365409,3661053⟩,
  ⟨3365354,3661003⟩,
  ⟨3365299,3660953⟩,
  ⟨3365244,3660903⟩,
  ⟨3365188,3660853⟩,
  ⟨3365133,3660803⟩,
  ⟨3365078,3660753⟩,
  ⟨3365023,3660703⟩,
  ⟨3364967,3660653⟩,
  ⟨3364912,3660603⟩,
  ⟨3364857,3660553⟩,
  ⟨3364802,3660503⟩,
  ⟨3364747,3660454⟩,
  ⟨3364691,3660404⟩,
  ⟨3364636,3660354⟩,
  ⟨3364581,3660304⟩,
  ⟨3364526,3660254⟩,
  ⟨3364471,3660204⟩
]

theorem screenA148300Block10240_10272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary10272 screenA148300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10240 screenA148300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10272_10304 : List CellEndpoint := [
  ⟨3364415,3660154⟩,
  ⟨3364360,3660104⟩,
  ⟨3364305,3660054⟩,
  ⟨3364250,3660005⟩,
  ⟨3364195,3659955⟩,
  ⟨3364139,3659905⟩,
  ⟨3364084,3659855⟩,
  ⟨3364029,3659805⟩,
  ⟨3363974,3659755⟩,
  ⟨3363919,3659705⟩,
  ⟨3363864,3659655⟩,
  ⟨3363809,3659606⟩,
  ⟨3363753,3659556⟩,
  ⟨3363698,3659506⟩,
  ⟨3363643,3659456⟩,
  ⟨3363588,3659406⟩,
  ⟨3363533,3659356⟩,
  ⟨3363478,3659307⟩,
  ⟨3363423,3659257⟩,
  ⟨3363368,3659207⟩,
  ⟨3363313,3659157⟩,
  ⟨3363257,3659107⟩,
  ⟨3363202,3659058⟩,
  ⟨3363147,3659008⟩,
  ⟨3363092,3658958⟩,
  ⟨3363037,3658908⟩,
  ⟨3362982,3658858⟩,
  ⟨3362927,3658809⟩,
  ⟨3362872,3658759⟩,
  ⟨3362817,3658709⟩,
  ⟨3362762,3658659⟩,
  ⟨3362707,3658610⟩
]

theorem screenA148300Block10272_10304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10272 screenA148300Boundary10304 screenA148300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10272 screenA148300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10304_10336 : List CellEndpoint := [
  ⟨3362652,3658560⟩,
  ⟨3362597,3658510⟩,
  ⟨3362542,3658460⟩,
  ⟨3362487,3658411⟩,
  ⟨3362432,3658361⟩,
  ⟨3362377,3658311⟩,
  ⟨3362322,3658261⟩,
  ⟨3362267,3658212⟩,
  ⟨3362212,3658162⟩,
  ⟨3362157,3658112⟩,
  ⟨3362102,3658063⟩,
  ⟨3362047,3658013⟩,
  ⟨3361992,3657963⟩,
  ⟨3361937,3657913⟩,
  ⟨3361882,3657864⟩,
  ⟨3361827,3657814⟩,
  ⟨3361772,3657764⟩,
  ⟨3361717,3657715⟩,
  ⟨3361662,3657665⟩,
  ⟨3361607,3657615⟩,
  ⟨3361552,3657566⟩,
  ⟨3361497,3657516⟩,
  ⟨3361442,3657466⟩,
  ⟨3361387,3657417⟩,
  ⟨3361332,3657367⟩,
  ⟨3361277,3657317⟩,
  ⟨3361222,3657268⟩,
  ⟨3361167,3657218⟩,
  ⟨3361112,3657168⟩,
  ⟨3361057,3657119⟩,
  ⟨3361002,3657069⟩,
  ⟨3360948,3657020⟩
]

theorem screenA148300Block10304_10336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10304 screenA148300Boundary10336 screenA148300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10304 screenA148300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10336_10368 : List CellEndpoint := [
  ⟨3360893,3656970⟩,
  ⟨3360838,3656920⟩,
  ⟨3360783,3656871⟩,
  ⟨3360728,3656821⟩,
  ⟨3360673,3656771⟩,
  ⟨3360618,3656722⟩,
  ⟨3360563,3656672⟩,
  ⟨3360508,3656623⟩,
  ⟨3360453,3656573⟩,
  ⟨3360399,3656524⟩,
  ⟨3360344,3656474⟩,
  ⟨3360289,3656424⟩,
  ⟨3360234,3656375⟩,
  ⟨3360179,3656325⟩,
  ⟨3360124,3656276⟩,
  ⟨3360069,3656226⟩,
  ⟨3360015,3656177⟩,
  ⟨3359960,3656127⟩,
  ⟨3359905,3656077⟩,
  ⟨3359850,3656028⟩,
  ⟨3359795,3655978⟩,
  ⟨3359740,3655929⟩,
  ⟨3359686,3655879⟩,
  ⟨3359631,3655830⟩,
  ⟨3359576,3655780⟩,
  ⟨3359521,3655731⟩,
  ⟨3359466,3655681⟩,
  ⟨3359411,3655632⟩,
  ⟨3359357,3655582⟩,
  ⟨3359302,3655533⟩,
  ⟨3359247,3655483⟩,
  ⟨3359192,3655434⟩
]

theorem screenA148300Block10336_10368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10336 screenA148300Boundary10368 screenA148300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10336 screenA148300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10368_10400 : List CellEndpoint := [
  ⟨3359137,3655384⟩,
  ⟨3359083,3655335⟩,
  ⟨3359028,3655285⟩,
  ⟨3358973,3655236⟩,
  ⟨3358918,3655186⟩,
  ⟨3358864,3655137⟩,
  ⟨3358809,3655087⟩,
  ⟨3358754,3655038⟩,
  ⟨3358699,3654989⟩,
  ⟨3358645,3654939⟩,
  ⟨3358590,3654890⟩,
  ⟨3358535,3654840⟩,
  ⟨3358480,3654791⟩,
  ⟨3358426,3654741⟩,
  ⟨3358371,3654692⟩,
  ⟨3358316,3654642⟩,
  ⟨3358261,3654593⟩,
  ⟨3358207,3654544⟩,
  ⟨3358152,3654494⟩,
  ⟨3358097,3654445⟩,
  ⟨3358043,3654395⟩,
  ⟨3357988,3654346⟩,
  ⟨3357933,3654297⟩,
  ⟨3357878,3654247⟩,
  ⟨3357824,3654198⟩,
  ⟨3357769,3654148⟩,
  ⟨3357714,3654099⟩,
  ⟨3357660,3654050⟩,
  ⟨3357605,3654000⟩,
  ⟨3357550,3653951⟩,
  ⟨3357496,3653902⟩,
  ⟨3357441,3653852⟩
]

theorem screenA148300Block10368_10400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10368 screenA148300Boundary10400 screenA148300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10368 screenA148300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10400_10432 : List CellEndpoint := [
  ⟨3357386,3653803⟩,
  ⟨3357332,3653754⟩,
  ⟨3357277,3653704⟩,
  ⟨3357222,3653655⟩,
  ⟨3357168,3653606⟩,
  ⟨3357113,3653556⟩,
  ⟨3357059,3653507⟩,
  ⟨3357004,3653458⟩,
  ⟨3356949,3653408⟩,
  ⟨3356895,3653359⟩,
  ⟨3356840,3653310⟩,
  ⟨3356786,3653260⟩,
  ⟨3356731,3653211⟩,
  ⟨3356676,3653162⟩,
  ⟨3356622,3653112⟩,
  ⟨3356567,3653063⟩,
  ⟨3356513,3653014⟩,
  ⟨3356458,3652965⟩,
  ⟨3356403,3652915⟩,
  ⟨3356349,3652866⟩,
  ⟨3356294,3652817⟩,
  ⟨3356240,3652767⟩,
  ⟨3356185,3652718⟩,
  ⟨3356131,3652669⟩,
  ⟨3356076,3652620⟩,
  ⟨3356021,3652570⟩,
  ⟨3355967,3652521⟩,
  ⟨3355912,3652472⟩,
  ⟨3355858,3652423⟩,
  ⟨3355803,3652373⟩,
  ⟨3355749,3652324⟩,
  ⟨3355694,3652275⟩
]

theorem screenA148300Block10400_10432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10400 screenA148300Boundary10432 screenA148300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10400 screenA148300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10432_10464 : List CellEndpoint := [
  ⟨3355640,3652226⟩,
  ⟨3355585,3652177⟩,
  ⟨3355531,3652127⟩,
  ⟨3355476,3652078⟩,
  ⟨3355422,3652029⟩,
  ⟨3355367,3651980⟩,
  ⟨3355313,3651931⟩,
  ⟨3355258,3651881⟩,
  ⟨3355204,3651832⟩,
  ⟨3355149,3651783⟩,
  ⟨3355095,3651734⟩,
  ⟨3355040,3651685⟩,
  ⟨3354986,3651635⟩,
  ⟨3354931,3651586⟩,
  ⟨3354877,3651537⟩,
  ⟨3354822,3651488⟩,
  ⟨3354768,3651439⟩,
  ⟨3354713,3651390⟩,
  ⟨3354659,3651340⟩,
  ⟨3354605,3651291⟩,
  ⟨3354550,3651242⟩,
  ⟨3354496,3651193⟩,
  ⟨3354441,3651144⟩,
  ⟨3354387,3651095⟩,
  ⟨3354332,3651046⟩,
  ⟨3354278,3650997⟩,
  ⟨3354224,3650947⟩,
  ⟨3354169,3650898⟩,
  ⟨3354115,3650849⟩,
  ⟨3354060,3650800⟩,
  ⟨3354006,3650751⟩,
  ⟨3353952,3650702⟩
]

theorem screenA148300Block10432_10464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10432 screenA148300Boundary10464 screenA148300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10432 screenA148300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10464_10496 : List CellEndpoint := [
  ⟨3353897,3650653⟩,
  ⟨3353843,3650604⟩,
  ⟨3353789,3650555⟩,
  ⟨3353734,3650506⟩,
  ⟨3353680,3650457⟩,
  ⟨3353625,3650407⟩,
  ⟨3353571,3650358⟩,
  ⟨3353517,3650309⟩,
  ⟨3353462,3650260⟩,
  ⟨3353408,3650211⟩,
  ⟨3353354,3650162⟩,
  ⟨3353299,3650113⟩,
  ⟨3353245,3650064⟩,
  ⟨3353191,3650015⟩,
  ⟨3353136,3649966⟩,
  ⟨3353082,3649917⟩,
  ⟨3353028,3649868⟩,
  ⟨3352973,3649819⟩,
  ⟨3352919,3649770⟩,
  ⟨3352865,3649721⟩,
  ⟨3352810,3649672⟩,
  ⟨3352756,3649623⟩,
  ⟨3352702,3649574⟩,
  ⟨3352647,3649525⟩,
  ⟨3352593,3649476⟩,
  ⟨3352539,3649427⟩,
  ⟨3352484,3649378⟩,
  ⟨3352430,3649329⟩,
  ⟨3352376,3649280⟩,
  ⟨3352322,3649231⟩,
  ⟨3352267,3649182⟩,
  ⟨3352213,3649133⟩
]

theorem screenA148300Block10464_10496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10464 screenA148300Boundary10496 screenA148300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10464 screenA148300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10496_10528 : List CellEndpoint := [
  ⟨3352159,3649084⟩,
  ⟨3352104,3649035⟩,
  ⟨3352050,3648986⟩,
  ⟨3351996,3648937⟩,
  ⟨3351942,3648888⟩,
  ⟨3351887,3648839⟩,
  ⟨3351833,3648791⟩,
  ⟨3351779,3648742⟩,
  ⟨3351725,3648693⟩,
  ⟨3351671,3648644⟩,
  ⟨3351616,3648595⟩,
  ⟨3351562,3648546⟩,
  ⟨3351508,3648497⟩,
  ⟨3351454,3648448⟩,
  ⟨3351399,3648399⟩,
  ⟨3351345,3648350⟩,
  ⟨3351291,3648301⟩,
  ⟨3351237,3648253⟩,
  ⟨3351183,3648204⟩,
  ⟨3351128,3648155⟩,
  ⟨3351074,3648106⟩,
  ⟨3351020,3648057⟩,
  ⟨3350966,3648008⟩,
  ⟨3350912,3647959⟩,
  ⟨3350858,3647910⟩,
  ⟨3350803,3647862⟩,
  ⟨3350749,3647813⟩,
  ⟨3350695,3647764⟩,
  ⟨3350641,3647715⟩,
  ⟨3350587,3647666⟩,
  ⟨3350533,3647617⟩,
  ⟨3350478,3647569⟩
]

theorem screenA148300Block10496_10528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10496 screenA148300Boundary10528 screenA148300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10496 screenA148300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10528_10560 : List CellEndpoint := [
  ⟨3350424,3647520⟩,
  ⟨3350370,3647471⟩,
  ⟨3350316,3647422⟩,
  ⟨3350262,3647373⟩,
  ⟨3350208,3647324⟩,
  ⟨3350154,3647276⟩,
  ⟨3350100,3647227⟩,
  ⟨3350045,3647178⟩,
  ⟨3349991,3647129⟩,
  ⟨3349937,3647080⟩,
  ⟨3349883,3647032⟩,
  ⟨3349829,3646983⟩,
  ⟨3349775,3646934⟩,
  ⟨3349721,3646885⟩,
  ⟨3349667,3646837⟩,
  ⟨3349613,3646788⟩,
  ⟨3349559,3646739⟩,
  ⟨3349505,3646690⟩,
  ⟨3349450,3646641⟩,
  ⟨3349396,3646593⟩,
  ⟨3349342,3646544⟩,
  ⟨3349288,3646495⟩,
  ⟨3349234,3646446⟩,
  ⟨3349180,3646398⟩,
  ⟨3349126,3646349⟩,
  ⟨3349072,3646300⟩,
  ⟨3349018,3646252⟩,
  ⟨3348964,3646203⟩,
  ⟨3348910,3646154⟩,
  ⟨3348856,3646105⟩,
  ⟨3348802,3646057⟩,
  ⟨3348748,3646008⟩
]

theorem screenA148300Block10528_10560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10528 screenA148300Boundary10560 screenA148300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10528 screenA148300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10560_10592 : List CellEndpoint := [
  ⟨3348694,3645959⟩,
  ⟨3348640,3645911⟩,
  ⟨3348586,3645862⟩,
  ⟨3348532,3645813⟩,
  ⟨3348478,3645765⟩,
  ⟨3348424,3645716⟩,
  ⟨3348370,3645667⟩,
  ⟨3348316,3645619⟩,
  ⟨3348262,3645570⟩,
  ⟨3348208,3645521⟩,
  ⟨3348154,3645473⟩,
  ⟨3348100,3645424⟩,
  ⟨3348046,3645375⟩,
  ⟨3347992,3645327⟩,
  ⟨3347938,3645278⟩,
  ⟨3347884,3645229⟩,
  ⟨3347830,3645181⟩,
  ⟨3347776,3645132⟩,
  ⟨3347723,3645083⟩,
  ⟨3347669,3645035⟩,
  ⟨3347615,3644986⟩,
  ⟨3347561,3644938⟩,
  ⟨3347507,3644889⟩,
  ⟨3347453,3644840⟩,
  ⟨3347399,3644792⟩,
  ⟨3347345,3644743⟩,
  ⟨3347291,3644695⟩,
  ⟨3347237,3644646⟩,
  ⟨3347183,3644597⟩,
  ⟨3347130,3644549⟩,
  ⟨3347076,3644500⟩,
  ⟨3347022,3644452⟩
]

theorem screenA148300Block10560_10592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10560 screenA148300Boundary10592 screenA148300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10560 screenA148300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10592_10624 : List CellEndpoint := [
  ⟨3346968,3644403⟩,
  ⟨3346914,3644355⟩,
  ⟨3346860,3644306⟩,
  ⟨3346806,3644257⟩,
  ⟨3346752,3644209⟩,
  ⟨3346698,3644160⟩,
  ⟨3346645,3644112⟩,
  ⟨3346591,3644063⟩,
  ⟨3346537,3644015⟩,
  ⟨3346483,3643966⟩,
  ⟨3346429,3643918⟩,
  ⟨3346375,3643869⟩,
  ⟨3346322,3643821⟩,
  ⟨3346268,3643772⟩,
  ⟨3346214,3643724⟩,
  ⟨3346160,3643675⟩,
  ⟨3346106,3643627⟩,
  ⟨3346052,3643578⟩,
  ⟨3345999,3643530⟩,
  ⟨3345945,3643481⟩,
  ⟨3345891,3643433⟩,
  ⟨3345837,3643384⟩,
  ⟨3345783,3643336⟩,
  ⟨3345730,3643287⟩,
  ⟨3345676,3643239⟩,
  ⟨3345622,3643190⟩,
  ⟨3345568,3643142⟩,
  ⟨3345514,3643093⟩,
  ⟨3345461,3643045⟩,
  ⟨3345407,3642996⟩,
  ⟨3345353,3642948⟩,
  ⟨3345299,3642899⟩
]

theorem screenA148300Block10592_10624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10592 screenA148300Boundary10624 screenA148300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10592 screenA148300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10624_10656 : List CellEndpoint := [
  ⟨3345246,3642851⟩,
  ⟨3345192,3642803⟩,
  ⟨3345138,3642754⟩,
  ⟨3345084,3642706⟩,
  ⟨3345030,3642657⟩,
  ⟨3344977,3642609⟩,
  ⟨3344923,3642560⟩,
  ⟨3344869,3642512⟩,
  ⟨3344816,3642464⟩,
  ⟨3344762,3642415⟩,
  ⟨3344708,3642367⟩,
  ⟨3344654,3642318⟩,
  ⟨3344601,3642270⟩,
  ⟨3344547,3642222⟩,
  ⟨3344493,3642173⟩,
  ⟨3344440,3642125⟩,
  ⟨3344386,3642076⟩,
  ⟨3344332,3642028⟩,
  ⟨3344278,3641980⟩,
  ⟨3344225,3641931⟩,
  ⟨3344171,3641883⟩,
  ⟨3344117,3641835⟩,
  ⟨3344064,3641786⟩,
  ⟨3344010,3641738⟩,
  ⟨3343956,3641690⟩,
  ⟨3343903,3641641⟩,
  ⟨3343849,3641593⟩,
  ⟨3343795,3641545⟩,
  ⟨3343742,3641496⟩,
  ⟨3343688,3641448⟩,
  ⟨3343634,3641400⟩,
  ⟨3343581,3641351⟩
]

theorem screenA148300Block10624_10656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10624 screenA148300Boundary10656 screenA148300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10624 screenA148300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10656_10688 : List CellEndpoint := [
  ⟨3343527,3641303⟩,
  ⟨3343474,3641255⟩,
  ⟨3343420,3641206⟩,
  ⟨3343366,3641158⟩,
  ⟨3343313,3641110⟩,
  ⟨3343259,3641061⟩,
  ⟨3343205,3641013⟩,
  ⟨3343152,3640965⟩,
  ⟨3343098,3640917⟩,
  ⟨3343045,3640868⟩,
  ⟨3342991,3640820⟩,
  ⟨3342938,3640772⟩,
  ⟨3342884,3640723⟩,
  ⟨3342830,3640675⟩,
  ⟨3342777,3640627⟩,
  ⟨3342723,3640579⟩,
  ⟨3342670,3640530⟩,
  ⟨3342616,3640482⟩,
  ⟨3342563,3640434⟩,
  ⟨3342509,3640386⟩,
  ⟨3342455,3640337⟩,
  ⟨3342402,3640289⟩,
  ⟨3342348,3640241⟩,
  ⟨3342295,3640193⟩,
  ⟨3342241,3640145⟩,
  ⟨3342188,3640096⟩,
  ⟨3342134,3640048⟩,
  ⟨3342081,3640000⟩,
  ⟨3342027,3639952⟩,
  ⟨3341974,3639904⟩,
  ⟨3341920,3639855⟩,
  ⟨3341867,3639807⟩
]

theorem screenA148300Block10656_10688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10656 screenA148300Boundary10688 screenA148300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10656 screenA148300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10688_10720 : List CellEndpoint := [
  ⟨3341813,3639759⟩,
  ⟨3341760,3639711⟩,
  ⟨3341706,3639663⟩,
  ⟨3341653,3639614⟩,
  ⟨3341599,3639566⟩,
  ⟨3341546,3639518⟩,
  ⟨3341492,3639470⟩,
  ⟨3341439,3639422⟩,
  ⟨3341385,3639374⟩,
  ⟨3341332,3639325⟩,
  ⟨3341278,3639277⟩,
  ⟨3341225,3639229⟩,
  ⟨3341171,3639181⟩,
  ⟨3341118,3639133⟩,
  ⟨3341064,3639085⟩,
  ⟨3341011,3639037⟩,
  ⟨3340957,3638989⟩,
  ⟨3340904,3638940⟩,
  ⟨3340851,3638892⟩,
  ⟨3340797,3638844⟩,
  ⟨3340744,3638796⟩,
  ⟨3340690,3638748⟩,
  ⟨3340637,3638700⟩,
  ⟨3340583,3638652⟩,
  ⟨3340530,3638604⟩,
  ⟨3340477,3638556⟩,
  ⟨3340423,3638507⟩,
  ⟨3340370,3638459⟩,
  ⟨3340316,3638411⟩,
  ⟨3340263,3638363⟩,
  ⟨3340209,3638315⟩,
  ⟨3340156,3638267⟩
]

theorem screenA148300Block10688_10720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10688 screenA148300Boundary10720 screenA148300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10688 screenA148300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10720_10752 : List CellEndpoint := [
  ⟨3340103,3638219⟩,
  ⟨3340049,3638171⟩,
  ⟨3339996,3638123⟩,
  ⟨3339943,3638075⟩,
  ⟨3339889,3638027⟩,
  ⟨3339836,3637979⟩,
  ⟨3339782,3637931⟩,
  ⟨3339729,3637883⟩,
  ⟨3339676,3637835⟩,
  ⟨3339622,3637787⟩,
  ⟨3339569,3637739⟩,
  ⟨3339516,3637691⟩,
  ⟨3339462,3637643⟩,
  ⟨3339409,3637595⟩,
  ⟨3339356,3637547⟩,
  ⟨3339302,3637499⟩,
  ⟨3339249,3637451⟩,
  ⟨3339196,3637403⟩,
  ⟨3339142,3637355⟩,
  ⟨3339089,3637307⟩,
  ⟨3339036,3637259⟩,
  ⟨3338982,3637211⟩,
  ⟨3338929,3637163⟩,
  ⟨3338876,3637115⟩,
  ⟨3338823,3637067⟩,
  ⟨3338769,3637019⟩,
  ⟨3338716,3636971⟩,
  ⟨3338663,3636923⟩,
  ⟨3338609,3636875⟩,
  ⟨3338556,3636827⟩,
  ⟨3338503,3636779⟩,
  ⟨3338450,3636731⟩
]

theorem screenA148300Block10720_10752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10720 screenA148300Boundary10752 screenA148300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10720 screenA148300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10240_10304 : List CellEndpoint := screenA148300Rows10240_10272++screenA148300Rows10272_10304
theorem screenA148300Block10240_10304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary10304 screenA148300Rows10240_10304 :=
  screenA148300Block10240_10272.append screenA148300Block10272_10304

def screenA148300Rows10304_10368 : List CellEndpoint := screenA148300Rows10304_10336++screenA148300Rows10336_10368
theorem screenA148300Block10304_10368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10304 screenA148300Boundary10368 screenA148300Rows10304_10368 :=
  screenA148300Block10304_10336.append screenA148300Block10336_10368

def screenA148300Rows10240_10368 : List CellEndpoint := screenA148300Rows10240_10304++screenA148300Rows10304_10368
theorem screenA148300Block10240_10368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary10368 screenA148300Rows10240_10368 :=
  screenA148300Block10240_10304.append screenA148300Block10304_10368

def screenA148300Rows10368_10432 : List CellEndpoint := screenA148300Rows10368_10400++screenA148300Rows10400_10432
theorem screenA148300Block10368_10432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10368 screenA148300Boundary10432 screenA148300Rows10368_10432 :=
  screenA148300Block10368_10400.append screenA148300Block10400_10432

def screenA148300Rows10432_10496 : List CellEndpoint := screenA148300Rows10432_10464++screenA148300Rows10464_10496
theorem screenA148300Block10432_10496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10432 screenA148300Boundary10496 screenA148300Rows10432_10496 :=
  screenA148300Block10432_10464.append screenA148300Block10464_10496

def screenA148300Rows10368_10496 : List CellEndpoint := screenA148300Rows10368_10432++screenA148300Rows10432_10496
theorem screenA148300Block10368_10496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10368 screenA148300Boundary10496 screenA148300Rows10368_10496 :=
  screenA148300Block10368_10432.append screenA148300Block10432_10496

def screenA148300Rows10240_10496 : List CellEndpoint := screenA148300Rows10240_10368++screenA148300Rows10368_10496
theorem screenA148300Block10240_10496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary10496 screenA148300Rows10240_10496 :=
  screenA148300Block10240_10368.append screenA148300Block10368_10496

def screenA148300Rows10496_10560 : List CellEndpoint := screenA148300Rows10496_10528++screenA148300Rows10528_10560
theorem screenA148300Block10496_10560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10496 screenA148300Boundary10560 screenA148300Rows10496_10560 :=
  screenA148300Block10496_10528.append screenA148300Block10528_10560

def screenA148300Rows10560_10624 : List CellEndpoint := screenA148300Rows10560_10592++screenA148300Rows10592_10624
theorem screenA148300Block10560_10624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10560 screenA148300Boundary10624 screenA148300Rows10560_10624 :=
  screenA148300Block10560_10592.append screenA148300Block10592_10624

def screenA148300Rows10496_10624 : List CellEndpoint := screenA148300Rows10496_10560++screenA148300Rows10560_10624
theorem screenA148300Block10496_10624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10496 screenA148300Boundary10624 screenA148300Rows10496_10624 :=
  screenA148300Block10496_10560.append screenA148300Block10560_10624

def screenA148300Rows10624_10688 : List CellEndpoint := screenA148300Rows10624_10656++screenA148300Rows10656_10688
theorem screenA148300Block10624_10688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10624 screenA148300Boundary10688 screenA148300Rows10624_10688 :=
  screenA148300Block10624_10656.append screenA148300Block10656_10688

def screenA148300Rows10688_10752 : List CellEndpoint := screenA148300Rows10688_10720++screenA148300Rows10720_10752
theorem screenA148300Block10688_10752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10688 screenA148300Boundary10752 screenA148300Rows10688_10752 :=
  screenA148300Block10688_10720.append screenA148300Block10720_10752

def screenA148300Rows10624_10752 : List CellEndpoint := screenA148300Rows10624_10688++screenA148300Rows10688_10752
theorem screenA148300Block10624_10752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10624 screenA148300Boundary10752 screenA148300Rows10624_10752 :=
  screenA148300Block10624_10688.append screenA148300Block10688_10752

def screenA148300Rows10496_10752 : List CellEndpoint := screenA148300Rows10496_10624++screenA148300Rows10624_10752
theorem screenA148300Block10496_10752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10496 screenA148300Boundary10752 screenA148300Rows10496_10752 :=
  screenA148300Block10496_10624.append screenA148300Block10624_10752

def screenA148300Rows10240_10752 : List CellEndpoint := screenA148300Rows10240_10496++screenA148300Rows10496_10752
theorem screenA148300Block10240_10752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary10752 screenA148300Rows10240_10752 :=
  screenA148300Block10240_10496.append screenA148300Block10496_10752

end V8.RealModel.ScreenGrid
