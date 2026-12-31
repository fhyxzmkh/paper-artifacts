import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows10240_10272 : List CellEndpoint := [
  ⟨3266221,3569031⟩,
  ⟨3266164,3568980⟩,
  ⟨3266107,3568929⟩,
  ⟨3266050,3568878⟩,
  ⟨3265994,3568827⟩,
  ⟨3265937,3568775⟩,
  ⟨3265880,3568724⟩,
  ⟨3265823,3568673⟩,
  ⟨3265767,3568622⟩,
  ⟨3265710,3568571⟩,
  ⟨3265653,3568520⟩,
  ⟨3265596,3568469⟩,
  ⟨3265540,3568417⟩,
  ⟨3265483,3568366⟩,
  ⟨3265426,3568315⟩,
  ⟨3265369,3568264⟩,
  ⟨3265313,3568213⟩,
  ⟨3265256,3568162⟩,
  ⟨3265199,3568111⟩,
  ⟨3265142,3568060⟩,
  ⟨3265086,3568009⟩,
  ⟨3265029,3567957⟩,
  ⟨3264972,3567906⟩,
  ⟨3264916,3567855⟩,
  ⟨3264859,3567804⟩,
  ⟨3264802,3567753⟩,
  ⟨3264745,3567702⟩,
  ⟨3264689,3567651⟩,
  ⟨3264632,3567600⟩,
  ⟨3264575,3567549⟩,
  ⟨3264519,3567498⟩,
  ⟨3264462,3567447⟩
]

theorem screenA106600Block10240_10272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary10272 screenA106600Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10240 screenA106600Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10272_10304 : List CellEndpoint := [
  ⟨3264405,3567396⟩,
  ⟨3264349,3567345⟩,
  ⟨3264292,3567294⟩,
  ⟨3264235,3567243⟩,
  ⟨3264179,3567192⟩,
  ⟨3264122,3567141⟩,
  ⟨3264065,3567090⟩,
  ⟨3264009,3567039⟩,
  ⟨3263952,3566988⟩,
  ⟨3263895,3566937⟩,
  ⟨3263839,3566886⟩,
  ⟨3263782,3566835⟩,
  ⟨3263726,3566784⟩,
  ⟨3263669,3566733⟩,
  ⟨3263612,3566682⟩,
  ⟨3263556,3566631⟩,
  ⟨3263499,3566580⟩,
  ⟨3263443,3566529⟩,
  ⟨3263386,3566478⟩,
  ⟨3263329,3566427⟩,
  ⟨3263273,3566376⟩,
  ⟨3263216,3566325⟩,
  ⟨3263160,3566274⟩,
  ⟨3263103,3566223⟩,
  ⟨3263047,3566172⟩,
  ⟨3262990,3566121⟩,
  ⟨3262933,3566070⟩,
  ⟨3262877,3566019⟩,
  ⟨3262820,3565968⟩,
  ⟨3262764,3565918⟩,
  ⟨3262707,3565867⟩,
  ⟨3262651,3565816⟩
]

theorem screenA106600Block10272_10304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10272 screenA106600Boundary10304 screenA106600Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10272 screenA106600Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10304_10336 : List CellEndpoint := [
  ⟨3262594,3565765⟩,
  ⟨3262538,3565714⟩,
  ⟨3262481,3565663⟩,
  ⟨3262425,3565612⟩,
  ⟨3262368,3565561⟩,
  ⟨3262312,3565510⟩,
  ⟨3262255,3565460⟩,
  ⟨3262199,3565409⟩,
  ⟨3262142,3565358⟩,
  ⟨3262086,3565307⟩,
  ⟨3262029,3565256⟩,
  ⟨3261973,3565205⟩,
  ⟨3261916,3565154⟩,
  ⟨3261860,3565104⟩,
  ⟨3261803,3565053⟩,
  ⟨3261747,3565002⟩,
  ⟨3261690,3564951⟩,
  ⟨3261634,3564900⟩,
  ⟨3261578,3564849⟩,
  ⟨3261521,3564799⟩,
  ⟨3261465,3564748⟩,
  ⟨3261408,3564697⟩,
  ⟨3261352,3564646⟩,
  ⟨3261295,3564595⟩,
  ⟨3261239,3564545⟩,
  ⟨3261183,3564494⟩,
  ⟨3261126,3564443⟩,
  ⟨3261070,3564392⟩,
  ⟨3261013,3564341⟩,
  ⟨3260957,3564291⟩,
  ⟨3260901,3564240⟩,
  ⟨3260844,3564189⟩
]

theorem screenA106600Block10304_10336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10304 screenA106600Boundary10336 screenA106600Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10304 screenA106600Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10336_10368 : List CellEndpoint := [
  ⟨3260788,3564138⟩,
  ⟨3260731,3564088⟩,
  ⟨3260675,3564037⟩,
  ⟨3260619,3563986⟩,
  ⟨3260562,3563935⟩,
  ⟨3260506,3563885⟩,
  ⟨3260449,3563834⟩,
  ⟨3260393,3563783⟩,
  ⟨3260337,3563732⟩,
  ⟨3260280,3563682⟩,
  ⟨3260224,3563631⟩,
  ⟨3260168,3563580⟩,
  ⟨3260111,3563529⟩,
  ⟨3260055,3563479⟩,
  ⟨3259999,3563428⟩,
  ⟨3259942,3563377⟩,
  ⟨3259886,3563327⟩,
  ⟨3259830,3563276⟩,
  ⟨3259773,3563225⟩,
  ⟨3259717,3563175⟩,
  ⟨3259661,3563124⟩,
  ⟨3259604,3563073⟩,
  ⟨3259548,3563023⟩,
  ⟨3259492,3562972⟩,
  ⟨3259435,3562921⟩,
  ⟨3259379,3562871⟩,
  ⟨3259323,3562820⟩,
  ⟨3259267,3562769⟩,
  ⟨3259210,3562719⟩,
  ⟨3259154,3562668⟩,
  ⟨3259098,3562617⟩,
  ⟨3259041,3562567⟩
]

theorem screenA106600Block10336_10368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10336 screenA106600Boundary10368 screenA106600Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10336 screenA106600Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10368_10400 : List CellEndpoint := [
  ⟨3258985,3562516⟩,
  ⟨3258929,3562465⟩,
  ⟨3258873,3562415⟩,
  ⟨3258816,3562364⟩,
  ⟨3258760,3562314⟩,
  ⟨3258704,3562263⟩,
  ⟨3258648,3562212⟩,
  ⟨3258591,3562162⟩,
  ⟨3258535,3562111⟩,
  ⟨3258479,3562061⟩,
  ⟨3258423,3562010⟩,
  ⟨3258367,3561960⟩,
  ⟨3258310,3561909⟩,
  ⟨3258254,3561858⟩,
  ⟨3258198,3561808⟩,
  ⟨3258142,3561757⟩,
  ⟨3258085,3561707⟩,
  ⟨3258029,3561656⟩,
  ⟨3257973,3561606⟩,
  ⟨3257917,3561555⟩,
  ⟨3257861,3561504⟩,
  ⟨3257805,3561454⟩,
  ⟨3257748,3561403⟩,
  ⟨3257692,3561353⟩,
  ⟨3257636,3561302⟩,
  ⟨3257580,3561252⟩,
  ⟨3257524,3561201⟩,
  ⟨3257468,3561151⟩,
  ⟨3257411,3561100⟩,
  ⟨3257355,3561050⟩,
  ⟨3257299,3560999⟩,
  ⟨3257243,3560949⟩
]

theorem screenA106600Block10368_10400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10368 screenA106600Boundary10400 screenA106600Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10368 screenA106600Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10400_10432 : List CellEndpoint := [
  ⟨3257187,3560898⟩,
  ⟨3257131,3560848⟩,
  ⟨3257075,3560797⟩,
  ⟨3257018,3560747⟩,
  ⟨3256962,3560696⟩,
  ⟨3256906,3560646⟩,
  ⟨3256850,3560595⟩,
  ⟨3256794,3560545⟩,
  ⟨3256738,3560495⟩,
  ⟨3256682,3560444⟩,
  ⟨3256626,3560394⟩,
  ⟨3256570,3560343⟩,
  ⟨3256514,3560293⟩,
  ⟨3256458,3560242⟩,
  ⟨3256401,3560192⟩,
  ⟨3256345,3560141⟩,
  ⟨3256289,3560091⟩,
  ⟨3256233,3560041⟩,
  ⟨3256177,3559990⟩,
  ⟨3256121,3559940⟩,
  ⟨3256065,3559889⟩,
  ⟨3256009,3559839⟩,
  ⟨3255953,3559789⟩,
  ⟨3255897,3559738⟩,
  ⟨3255841,3559688⟩,
  ⟨3255785,3559637⟩,
  ⟨3255729,3559587⟩,
  ⟨3255673,3559537⟩,
  ⟨3255617,3559486⟩,
  ⟨3255561,3559436⟩,
  ⟨3255505,3559386⟩,
  ⟨3255449,3559335⟩
]

theorem screenA106600Block10400_10432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10400 screenA106600Boundary10432 screenA106600Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10400 screenA106600Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10432_10464 : List CellEndpoint := [
  ⟨3255393,3559285⟩,
  ⟨3255337,3559234⟩,
  ⟨3255281,3559184⟩,
  ⟨3255225,3559134⟩,
  ⟨3255169,3559083⟩,
  ⟨3255113,3559033⟩,
  ⟨3255057,3558983⟩,
  ⟨3255001,3558932⟩,
  ⟨3254945,3558882⟩,
  ⟨3254889,3558832⟩,
  ⟨3254833,3558781⟩,
  ⟨3254777,3558731⟩,
  ⟨3254721,3558681⟩,
  ⟨3254665,3558631⟩,
  ⟨3254609,3558580⟩,
  ⟨3254553,3558530⟩,
  ⟨3254498,3558480⟩,
  ⟨3254442,3558429⟩,
  ⟨3254386,3558379⟩,
  ⟨3254330,3558329⟩,
  ⟨3254274,3558279⟩,
  ⟨3254218,3558228⟩,
  ⟨3254162,3558178⟩,
  ⟨3254106,3558128⟩,
  ⟨3254050,3558077⟩,
  ⟨3253994,3558027⟩,
  ⟨3253938,3557977⟩,
  ⟨3253883,3557927⟩,
  ⟨3253827,3557876⟩,
  ⟨3253771,3557826⟩,
  ⟨3253715,3557776⟩,
  ⟨3253659,3557726⟩
]

theorem screenA106600Block10432_10464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10432 screenA106600Boundary10464 screenA106600Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10432 screenA106600Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10464_10496 : List CellEndpoint := [
  ⟨3253603,3557676⟩,
  ⟨3253547,3557625⟩,
  ⟨3253492,3557575⟩,
  ⟨3253436,3557525⟩,
  ⟨3253380,3557475⟩,
  ⟨3253324,3557425⟩,
  ⟨3253268,3557374⟩,
  ⟨3253212,3557324⟩,
  ⟨3253156,3557274⟩,
  ⟨3253101,3557224⟩,
  ⟨3253045,3557174⟩,
  ⟨3252989,3557123⟩,
  ⟨3252933,3557073⟩,
  ⟨3252877,3557023⟩,
  ⟨3252822,3556973⟩,
  ⟨3252766,3556923⟩,
  ⟨3252710,3556873⟩,
  ⟨3252654,3556822⟩,
  ⟨3252598,3556772⟩,
  ⟨3252542,3556722⟩,
  ⟨3252487,3556672⟩,
  ⟨3252431,3556622⟩,
  ⟨3252375,3556572⟩,
  ⟨3252319,3556522⟩,
  ⟨3252264,3556471⟩,
  ⟨3252208,3556421⟩,
  ⟨3252152,3556371⟩,
  ⟨3252096,3556321⟩,
  ⟨3252041,3556271⟩,
  ⟨3251985,3556221⟩,
  ⟨3251929,3556171⟩,
  ⟨3251873,3556121⟩
]

theorem screenA106600Block10464_10496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10464 screenA106600Boundary10496 screenA106600Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10464 screenA106600Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10496_10528 : List CellEndpoint := [
  ⟨3251818,3556071⟩,
  ⟨3251762,3556021⟩,
  ⟨3251706,3555970⟩,
  ⟨3251650,3555920⟩,
  ⟨3251595,3555870⟩,
  ⟨3251539,3555820⟩,
  ⟨3251483,3555770⟩,
  ⟨3251427,3555720⟩,
  ⟨3251372,3555670⟩,
  ⟨3251316,3555620⟩,
  ⟨3251260,3555570⟩,
  ⟨3251205,3555520⟩,
  ⟨3251149,3555470⟩,
  ⟨3251093,3555420⟩,
  ⟨3251038,3555370⟩,
  ⟨3250982,3555320⟩,
  ⟨3250926,3555270⟩,
  ⟨3250871,3555220⟩,
  ⟨3250815,3555170⟩,
  ⟨3250759,3555120⟩,
  ⟨3250704,3555070⟩,
  ⟨3250648,3555020⟩,
  ⟨3250592,3554970⟩,
  ⟨3250537,3554920⟩,
  ⟨3250481,3554870⟩,
  ⟨3250425,3554820⟩,
  ⟨3250370,3554770⟩,
  ⟨3250314,3554720⟩,
  ⟨3250258,3554670⟩,
  ⟨3250203,3554620⟩,
  ⟨3250147,3554570⟩,
  ⟨3250092,3554520⟩
]

theorem screenA106600Block10496_10528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10496 screenA106600Boundary10528 screenA106600Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10496 screenA106600Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10528_10560 : List CellEndpoint := [
  ⟨3250036,3554470⟩,
  ⟨3249980,3554420⟩,
  ⟨3249925,3554370⟩,
  ⟨3249869,3554320⟩,
  ⟨3249814,3554270⟩,
  ⟨3249758,3554220⟩,
  ⟨3249702,3554170⟩,
  ⟨3249647,3554120⟩,
  ⟨3249591,3554070⟩,
  ⟨3249536,3554021⟩,
  ⟨3249480,3553971⟩,
  ⟨3249425,3553921⟩,
  ⟨3249369,3553871⟩,
  ⟨3249313,3553821⟩,
  ⟨3249258,3553771⟩,
  ⟨3249202,3553721⟩,
  ⟨3249147,3553671⟩,
  ⟨3249091,3553621⟩,
  ⟨3249036,3553571⟩,
  ⟨3248980,3553522⟩,
  ⟨3248925,3553472⟩,
  ⟨3248869,3553422⟩,
  ⟨3248814,3553372⟩,
  ⟨3248758,3553322⟩,
  ⟨3248703,3553272⟩,
  ⟨3248647,3553222⟩,
  ⟨3248592,3553173⟩,
  ⟨3248536,3553123⟩,
  ⟨3248481,3553073⟩,
  ⟨3248425,3553023⟩,
  ⟨3248370,3552973⟩,
  ⟨3248314,3552923⟩
]

theorem screenA106600Block10528_10560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10528 screenA106600Boundary10560 screenA106600Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10528 screenA106600Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10560_10592 : List CellEndpoint := [
  ⟨3248259,3552873⟩,
  ⟨3248203,3552824⟩,
  ⟨3248148,3552774⟩,
  ⟨3248092,3552724⟩,
  ⟨3248037,3552674⟩,
  ⟨3247981,3552624⟩,
  ⟨3247926,3552575⟩,
  ⟨3247870,3552525⟩,
  ⟨3247815,3552475⟩,
  ⟨3247760,3552425⟩,
  ⟨3247704,3552375⟩,
  ⟨3247649,3552326⟩,
  ⟨3247593,3552276⟩,
  ⟨3247538,3552226⟩,
  ⟨3247482,3552176⟩,
  ⟨3247427,3552127⟩,
  ⟨3247372,3552077⟩,
  ⟨3247316,3552027⟩,
  ⟨3247261,3551977⟩,
  ⟨3247205,3551928⟩,
  ⟨3247150,3551878⟩,
  ⟨3247095,3551828⟩,
  ⟨3247039,3551778⟩,
  ⟨3246984,3551729⟩,
  ⟨3246928,3551679⟩,
  ⟨3246873,3551629⟩,
  ⟨3246818,3551579⟩,
  ⟨3246762,3551530⟩,
  ⟨3246707,3551480⟩,
  ⟨3246652,3551430⟩,
  ⟨3246596,3551381⟩,
  ⟨3246541,3551331⟩
]

theorem screenA106600Block10560_10592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10560 screenA106600Boundary10592 screenA106600Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10560 screenA106600Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10592_10624 : List CellEndpoint := [
  ⟨3246485,3551281⟩,
  ⟨3246430,3551232⟩,
  ⟨3246375,3551182⟩,
  ⟨3246319,3551132⟩,
  ⟨3246264,3551082⟩,
  ⟨3246209,3551033⟩,
  ⟨3246153,3550983⟩,
  ⟨3246098,3550933⟩,
  ⟨3246043,3550884⟩,
  ⟨3245987,3550834⟩,
  ⟨3245932,3550785⟩,
  ⟨3245877,3550735⟩,
  ⟨3245822,3550685⟩,
  ⟨3245766,3550636⟩,
  ⟨3245711,3550586⟩,
  ⟨3245656,3550536⟩,
  ⟨3245600,3550487⟩,
  ⟨3245545,3550437⟩,
  ⟨3245490,3550387⟩,
  ⟨3245434,3550338⟩,
  ⟨3245379,3550288⟩,
  ⟨3245324,3550239⟩,
  ⟨3245269,3550189⟩,
  ⟨3245213,3550139⟩,
  ⟨3245158,3550090⟩,
  ⟨3245103,3550040⟩,
  ⟨3245048,3549991⟩,
  ⟨3244992,3549941⟩,
  ⟨3244937,3549891⟩,
  ⟨3244882,3549842⟩,
  ⟨3244827,3549792⟩,
  ⟨3244771,3549743⟩
]

theorem screenA106600Block10592_10624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10592 screenA106600Boundary10624 screenA106600Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10592 screenA106600Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10624_10656 : List CellEndpoint := [
  ⟨3244716,3549693⟩,
  ⟨3244661,3549644⟩,
  ⟨3244606,3549594⟩,
  ⟨3244550,3549544⟩,
  ⟨3244495,3549495⟩,
  ⟨3244440,3549445⟩,
  ⟨3244385,3549396⟩,
  ⟨3244330,3549346⟩,
  ⟨3244274,3549297⟩,
  ⟨3244219,3549247⟩,
  ⟨3244164,3549198⟩,
  ⟨3244109,3549148⟩,
  ⟨3244054,3549099⟩,
  ⟨3243999,3549049⟩,
  ⟨3243943,3549000⟩,
  ⟨3243888,3548950⟩,
  ⟨3243833,3548901⟩,
  ⟨3243778,3548851⟩,
  ⟨3243723,3548802⟩,
  ⟨3243668,3548752⟩,
  ⟨3243612,3548703⟩,
  ⟨3243557,3548653⟩,
  ⟨3243502,3548604⟩,
  ⟨3243447,3548554⟩,
  ⟨3243392,3548505⟩,
  ⟨3243337,3548455⟩,
  ⟨3243282,3548406⟩,
  ⟨3243227,3548356⟩,
  ⟨3243171,3548307⟩,
  ⟨3243116,3548258⟩,
  ⟨3243061,3548208⟩,
  ⟨3243006,3548159⟩
]

theorem screenA106600Block10624_10656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10624 screenA106600Boundary10656 screenA106600Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10624 screenA106600Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10656_10688 : List CellEndpoint := [
  ⟨3242951,3548109⟩,
  ⟨3242896,3548060⟩,
  ⟨3242841,3548010⟩,
  ⟨3242786,3547961⟩,
  ⟨3242731,3547912⟩,
  ⟨3242676,3547862⟩,
  ⟨3242620,3547813⟩,
  ⟨3242565,3547763⟩,
  ⟨3242510,3547714⟩,
  ⟨3242455,3547664⟩,
  ⟨3242400,3547615⟩,
  ⟨3242345,3547566⟩,
  ⟨3242290,3547516⟩,
  ⟨3242235,3547467⟩,
  ⟨3242180,3547418⟩,
  ⟨3242125,3547368⟩,
  ⟨3242070,3547319⟩,
  ⟨3242015,3547269⟩,
  ⟨3241960,3547220⟩,
  ⟨3241905,3547171⟩,
  ⟨3241850,3547121⟩,
  ⟨3241795,3547072⟩,
  ⟨3241740,3547023⟩,
  ⟨3241685,3546973⟩,
  ⟨3241630,3546924⟩,
  ⟨3241575,3546875⟩,
  ⟨3241520,3546825⟩,
  ⟨3241465,3546776⟩,
  ⟨3241410,3546727⟩,
  ⟨3241355,3546677⟩,
  ⟨3241300,3546628⟩,
  ⟨3241245,3546579⟩
]

theorem screenA106600Block10656_10688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10656 screenA106600Boundary10688 screenA106600Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10656 screenA106600Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10688_10720 : List CellEndpoint := [
  ⟨3241190,3546529⟩,
  ⟨3241135,3546480⟩,
  ⟨3241080,3546431⟩,
  ⟨3241025,3546382⟩,
  ⟨3240970,3546332⟩,
  ⟨3240915,3546283⟩,
  ⟨3240860,3546234⟩,
  ⟨3240805,3546184⟩,
  ⟨3240750,3546135⟩,
  ⟨3240695,3546086⟩,
  ⟨3240640,3546037⟩,
  ⟨3240585,3545987⟩,
  ⟨3240531,3545938⟩,
  ⟨3240476,3545889⟩,
  ⟨3240421,3545840⟩,
  ⟨3240366,3545790⟩,
  ⟨3240311,3545741⟩,
  ⟨3240256,3545692⟩,
  ⟨3240201,3545643⟩,
  ⟨3240146,3545593⟩,
  ⟨3240091,3545544⟩,
  ⟨3240036,3545495⟩,
  ⟨3239981,3545446⟩,
  ⟨3239927,3545396⟩,
  ⟨3239872,3545347⟩,
  ⟨3239817,3545298⟩,
  ⟨3239762,3545249⟩,
  ⟨3239707,3545200⟩,
  ⟨3239652,3545150⟩,
  ⟨3239597,3545101⟩,
  ⟨3239542,3545052⟩,
  ⟨3239488,3545003⟩
]

theorem screenA106600Block10688_10720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10688 screenA106600Boundary10720 screenA106600Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10688 screenA106600Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10720_10752 : List CellEndpoint := [
  ⟨3239433,3544954⟩,
  ⟨3239378,3544905⟩,
  ⟨3239323,3544855⟩,
  ⟨3239268,3544806⟩,
  ⟨3239213,3544757⟩,
  ⟨3239159,3544708⟩,
  ⟨3239104,3544659⟩,
  ⟨3239049,3544610⟩,
  ⟨3238994,3544560⟩,
  ⟨3238939,3544511⟩,
  ⟨3238884,3544462⟩,
  ⟨3238830,3544413⟩,
  ⟨3238775,3544364⟩,
  ⟨3238720,3544315⟩,
  ⟨3238665,3544266⟩,
  ⟨3238610,3544217⟩,
  ⟨3238556,3544167⟩,
  ⟨3238501,3544118⟩,
  ⟨3238446,3544069⟩,
  ⟨3238391,3544020⟩,
  ⟨3238337,3543971⟩,
  ⟨3238282,3543922⟩,
  ⟨3238227,3543873⟩,
  ⟨3238172,3543824⟩,
  ⟨3238117,3543775⟩,
  ⟨3238063,3543726⟩,
  ⟨3238008,3543676⟩,
  ⟨3237953,3543627⟩,
  ⟨3237898,3543578⟩,
  ⟨3237844,3543529⟩,
  ⟨3237789,3543480⟩,
  ⟨3237734,3543431⟩
]

theorem screenA106600Block10720_10752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10720 screenA106600Boundary10752 screenA106600Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10720 screenA106600Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10240_10304 : List CellEndpoint := screenA106600Rows10240_10272++screenA106600Rows10272_10304
theorem screenA106600Block10240_10304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary10304 screenA106600Rows10240_10304 :=
  screenA106600Block10240_10272.append screenA106600Block10272_10304

def screenA106600Rows10304_10368 : List CellEndpoint := screenA106600Rows10304_10336++screenA106600Rows10336_10368
theorem screenA106600Block10304_10368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10304 screenA106600Boundary10368 screenA106600Rows10304_10368 :=
  screenA106600Block10304_10336.append screenA106600Block10336_10368

def screenA106600Rows10240_10368 : List CellEndpoint := screenA106600Rows10240_10304++screenA106600Rows10304_10368
theorem screenA106600Block10240_10368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary10368 screenA106600Rows10240_10368 :=
  screenA106600Block10240_10304.append screenA106600Block10304_10368

def screenA106600Rows10368_10432 : List CellEndpoint := screenA106600Rows10368_10400++screenA106600Rows10400_10432
theorem screenA106600Block10368_10432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10368 screenA106600Boundary10432 screenA106600Rows10368_10432 :=
  screenA106600Block10368_10400.append screenA106600Block10400_10432

def screenA106600Rows10432_10496 : List CellEndpoint := screenA106600Rows10432_10464++screenA106600Rows10464_10496
theorem screenA106600Block10432_10496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10432 screenA106600Boundary10496 screenA106600Rows10432_10496 :=
  screenA106600Block10432_10464.append screenA106600Block10464_10496

def screenA106600Rows10368_10496 : List CellEndpoint := screenA106600Rows10368_10432++screenA106600Rows10432_10496
theorem screenA106600Block10368_10496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10368 screenA106600Boundary10496 screenA106600Rows10368_10496 :=
  screenA106600Block10368_10432.append screenA106600Block10432_10496

def screenA106600Rows10240_10496 : List CellEndpoint := screenA106600Rows10240_10368++screenA106600Rows10368_10496
theorem screenA106600Block10240_10496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary10496 screenA106600Rows10240_10496 :=
  screenA106600Block10240_10368.append screenA106600Block10368_10496

def screenA106600Rows10496_10560 : List CellEndpoint := screenA106600Rows10496_10528++screenA106600Rows10528_10560
theorem screenA106600Block10496_10560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10496 screenA106600Boundary10560 screenA106600Rows10496_10560 :=
  screenA106600Block10496_10528.append screenA106600Block10528_10560

def screenA106600Rows10560_10624 : List CellEndpoint := screenA106600Rows10560_10592++screenA106600Rows10592_10624
theorem screenA106600Block10560_10624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10560 screenA106600Boundary10624 screenA106600Rows10560_10624 :=
  screenA106600Block10560_10592.append screenA106600Block10592_10624

def screenA106600Rows10496_10624 : List CellEndpoint := screenA106600Rows10496_10560++screenA106600Rows10560_10624
theorem screenA106600Block10496_10624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10496 screenA106600Boundary10624 screenA106600Rows10496_10624 :=
  screenA106600Block10496_10560.append screenA106600Block10560_10624

def screenA106600Rows10624_10688 : List CellEndpoint := screenA106600Rows10624_10656++screenA106600Rows10656_10688
theorem screenA106600Block10624_10688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10624 screenA106600Boundary10688 screenA106600Rows10624_10688 :=
  screenA106600Block10624_10656.append screenA106600Block10656_10688

def screenA106600Rows10688_10752 : List CellEndpoint := screenA106600Rows10688_10720++screenA106600Rows10720_10752
theorem screenA106600Block10688_10752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10688 screenA106600Boundary10752 screenA106600Rows10688_10752 :=
  screenA106600Block10688_10720.append screenA106600Block10720_10752

def screenA106600Rows10624_10752 : List CellEndpoint := screenA106600Rows10624_10688++screenA106600Rows10688_10752
theorem screenA106600Block10624_10752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10624 screenA106600Boundary10752 screenA106600Rows10624_10752 :=
  screenA106600Block10624_10688.append screenA106600Block10688_10752

def screenA106600Rows10496_10752 : List CellEndpoint := screenA106600Rows10496_10624++screenA106600Rows10624_10752
theorem screenA106600Block10496_10752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10496 screenA106600Boundary10752 screenA106600Rows10496_10752 :=
  screenA106600Block10496_10624.append screenA106600Block10624_10752

def screenA106600Rows10240_10752 : List CellEndpoint := screenA106600Rows10240_10496++screenA106600Rows10496_10752
theorem screenA106600Block10240_10752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary10752 screenA106600Rows10240_10752 :=
  screenA106600Block10240_10496.append screenA106600Block10496_10752

end V8.RealModel.ScreenGrid
