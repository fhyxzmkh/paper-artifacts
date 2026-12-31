import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows10240_10272 : List CellEndpoint := [
  ⟨3338410,3635437⟩,
  ⟨3338355,3635387⟩,
  ⟨3338299,3635336⟩,
  ⟨3338244,3635286⟩,
  ⟨3338188,3635236⟩,
  ⟨3338133,3635185⟩,
  ⟨3338077,3635135⟩,
  ⟨3338022,3635085⟩,
  ⟨3337966,3635034⟩,
  ⟨3337911,3634984⟩,
  ⟨3337855,3634934⟩,
  ⟨3337800,3634883⟩,
  ⟨3337744,3634833⟩,
  ⟨3337689,3634783⟩,
  ⟨3337633,3634733⟩,
  ⟨3337578,3634682⟩,
  ⟨3337522,3634632⟩,
  ⟨3337467,3634582⟩,
  ⟨3337411,3634532⟩,
  ⟨3337356,3634481⟩,
  ⟨3337300,3634431⟩,
  ⟨3337245,3634381⟩,
  ⟨3337189,3634330⟩,
  ⟨3337134,3634280⟩,
  ⟨3337078,3634230⟩,
  ⟨3337023,3634180⟩,
  ⟨3336967,3634129⟩,
  ⟨3336912,3634079⟩,
  ⟨3336856,3634029⟩,
  ⟨3336801,3633979⟩,
  ⟨3336746,3633929⟩,
  ⟨3336690,3633878⟩
]

theorem screenA135500Block10240_10272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary10272 screenA135500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10240 screenA135500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10272_10304 : List CellEndpoint := [
  ⟨3336635,3633828⟩,
  ⟨3336579,3633778⟩,
  ⟨3336524,3633728⟩,
  ⟨3336468,3633678⟩,
  ⟨3336413,3633627⟩,
  ⟨3336358,3633577⟩,
  ⟨3336302,3633527⟩,
  ⟨3336247,3633477⟩,
  ⟨3336191,3633427⟩,
  ⟨3336136,3633376⟩,
  ⟨3336081,3633326⟩,
  ⟨3336025,3633276⟩,
  ⟨3335970,3633226⟩,
  ⟨3335915,3633176⟩,
  ⟨3335859,3633126⟩,
  ⟨3335804,3633075⟩,
  ⟨3335748,3633025⟩,
  ⟨3335693,3632975⟩,
  ⟨3335638,3632925⟩,
  ⟨3335582,3632875⟩,
  ⟨3335527,3632825⟩,
  ⟨3335472,3632775⟩,
  ⟨3335416,3632725⟩,
  ⟨3335361,3632674⟩,
  ⟨3335306,3632624⟩,
  ⟨3335250,3632574⟩,
  ⟨3335195,3632524⟩,
  ⟨3335140,3632474⟩,
  ⟨3335084,3632424⟩,
  ⟨3335029,3632374⟩,
  ⟨3334974,3632324⟩,
  ⟨3334919,3632274⟩
]

theorem screenA135500Block10272_10304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10272 screenA135500Boundary10304 screenA135500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10272 screenA135500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10304_10336 : List CellEndpoint := [
  ⟨3334863,3632224⟩,
  ⟨3334808,3632174⟩,
  ⟨3334753,3632123⟩,
  ⟨3334697,3632073⟩,
  ⟨3334642,3632023⟩,
  ⟨3334587,3631973⟩,
  ⟨3334532,3631923⟩,
  ⟨3334476,3631873⟩,
  ⟨3334421,3631823⟩,
  ⟨3334366,3631773⟩,
  ⟨3334311,3631723⟩,
  ⟨3334255,3631673⟩,
  ⟨3334200,3631623⟩,
  ⟨3334145,3631573⟩,
  ⟨3334090,3631523⟩,
  ⟨3334034,3631473⟩,
  ⟨3333979,3631423⟩,
  ⟨3333924,3631373⟩,
  ⟨3333869,3631323⟩,
  ⟨3333814,3631273⟩,
  ⟨3333758,3631223⟩,
  ⟨3333703,3631173⟩,
  ⟨3333648,3631123⟩,
  ⟨3333593,3631073⟩,
  ⟨3333538,3631023⟩,
  ⟨3333482,3630973⟩,
  ⟨3333427,3630923⟩,
  ⟨3333372,3630873⟩,
  ⟨3333317,3630823⟩,
  ⟨3333262,3630773⟩,
  ⟨3333207,3630723⟩,
  ⟨3333151,3630673⟩
]

theorem screenA135500Block10304_10336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10304 screenA135500Boundary10336 screenA135500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10304 screenA135500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10336_10368 : List CellEndpoint := [
  ⟨3333096,3630623⟩,
  ⟨3333041,3630573⟩,
  ⟨3332986,3630524⟩,
  ⟨3332931,3630474⟩,
  ⟨3332876,3630424⟩,
  ⟨3332821,3630374⟩,
  ⟨3332765,3630324⟩,
  ⟨3332710,3630274⟩,
  ⟨3332655,3630224⟩,
  ⟨3332600,3630174⟩,
  ⟨3332545,3630124⟩,
  ⟨3332490,3630074⟩,
  ⟨3332435,3630024⟩,
  ⟨3332380,3629975⟩,
  ⟨3332324,3629925⟩,
  ⟨3332269,3629875⟩,
  ⟨3332214,3629825⟩,
  ⟨3332159,3629775⟩,
  ⟨3332104,3629725⟩,
  ⟨3332049,3629675⟩,
  ⟨3331994,3629626⟩,
  ⟨3331939,3629576⟩,
  ⟨3331884,3629526⟩,
  ⟨3331829,3629476⟩,
  ⟨3331774,3629426⟩,
  ⟨3331719,3629376⟩,
  ⟨3331664,3629326⟩,
  ⟨3331609,3629277⟩,
  ⟨3331553,3629227⟩,
  ⟨3331498,3629177⟩,
  ⟨3331443,3629127⟩,
  ⟨3331388,3629077⟩
]

theorem screenA135500Block10336_10368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10336 screenA135500Boundary10368 screenA135500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10336 screenA135500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10368_10400 : List CellEndpoint := [
  ⟨3331333,3629028⟩,
  ⟨3331278,3628978⟩,
  ⟨3331223,3628928⟩,
  ⟨3331168,3628878⟩,
  ⟨3331113,3628828⟩,
  ⟨3331058,3628779⟩,
  ⟨3331003,3628729⟩,
  ⟨3330948,3628679⟩,
  ⟨3330893,3628629⟩,
  ⟨3330838,3628580⟩,
  ⟨3330783,3628530⟩,
  ⟨3330728,3628480⟩,
  ⟨3330673,3628430⟩,
  ⟨3330618,3628380⟩,
  ⟨3330563,3628331⟩,
  ⟨3330508,3628281⟩,
  ⟨3330453,3628231⟩,
  ⟨3330398,3628182⟩,
  ⟨3330343,3628132⟩,
  ⟨3330289,3628082⟩,
  ⟨3330234,3628032⟩,
  ⟨3330179,3627983⟩,
  ⟨3330124,3627933⟩,
  ⟨3330069,3627883⟩,
  ⟨3330014,3627833⟩,
  ⟨3329959,3627784⟩,
  ⟨3329904,3627734⟩,
  ⟨3329849,3627684⟩,
  ⟨3329794,3627635⟩,
  ⟨3329739,3627585⟩,
  ⟨3329684,3627535⟩,
  ⟨3329629,3627486⟩
]

theorem screenA135500Block10368_10400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10368 screenA135500Boundary10400 screenA135500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10368 screenA135500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10400_10432 : List CellEndpoint := [
  ⟨3329575,3627436⟩,
  ⟨3329520,3627386⟩,
  ⟨3329465,3627337⟩,
  ⟨3329410,3627287⟩,
  ⟨3329355,3627237⟩,
  ⟨3329300,3627188⟩,
  ⟨3329245,3627138⟩,
  ⟨3329190,3627088⟩,
  ⟨3329136,3627039⟩,
  ⟨3329081,3626989⟩,
  ⟨3329026,3626940⟩,
  ⟨3328971,3626890⟩,
  ⟨3328916,3626840⟩,
  ⟨3328861,3626791⟩,
  ⟨3328806,3626741⟩,
  ⟨3328752,3626691⟩,
  ⟨3328697,3626642⟩,
  ⟨3328642,3626592⟩,
  ⟨3328587,3626543⟩,
  ⟨3328532,3626493⟩,
  ⟨3328478,3626443⟩,
  ⟨3328423,3626394⟩,
  ⟨3328368,3626344⟩,
  ⟨3328313,3626295⟩,
  ⟨3328258,3626245⟩,
  ⟨3328204,3626196⟩,
  ⟨3328149,3626146⟩,
  ⟨3328094,3626096⟩,
  ⟨3328039,3626047⟩,
  ⟨3327984,3625997⟩,
  ⟨3327930,3625948⟩,
  ⟨3327875,3625898⟩
]

theorem screenA135500Block10400_10432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10400 screenA135500Boundary10432 screenA135500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10400 screenA135500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10432_10464 : List CellEndpoint := [
  ⟨3327820,3625849⟩,
  ⟨3327765,3625799⟩,
  ⟨3327711,3625750⟩,
  ⟨3327656,3625700⟩,
  ⟨3327601,3625651⟩,
  ⟨3327546,3625601⟩,
  ⟨3327492,3625552⟩,
  ⟨3327437,3625502⟩,
  ⟨3327382,3625453⟩,
  ⟨3327327,3625403⟩,
  ⟨3327273,3625354⟩,
  ⟨3327218,3625304⟩,
  ⟨3327163,3625255⟩,
  ⟨3327109,3625205⟩,
  ⟨3327054,3625156⟩,
  ⟨3326999,3625106⟩,
  ⟨3326945,3625057⟩,
  ⟨3326890,3625007⟩,
  ⟨3326835,3624958⟩,
  ⟨3326780,3624908⟩,
  ⟨3326726,3624859⟩,
  ⟨3326671,3624809⟩,
  ⟨3326616,3624760⟩,
  ⟨3326562,3624710⟩,
  ⟨3326507,3624661⟩,
  ⟨3326452,3624612⟩,
  ⟨3326398,3624562⟩,
  ⟨3326343,3624513⟩,
  ⟨3326288,3624463⟩,
  ⟨3326234,3624414⟩,
  ⟨3326179,3624364⟩,
  ⟨3326125,3624315⟩
]

theorem screenA135500Block10432_10464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10432 screenA135500Boundary10464 screenA135500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10432 screenA135500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10464_10496 : List CellEndpoint := [
  ⟨3326070,3624266⟩,
  ⟨3326015,3624216⟩,
  ⟨3325961,3624167⟩,
  ⟨3325906,3624117⟩,
  ⟨3325851,3624068⟩,
  ⟨3325797,3624019⟩,
  ⟨3325742,3623969⟩,
  ⟨3325688,3623920⟩,
  ⟨3325633,3623871⟩,
  ⟨3325578,3623821⟩,
  ⟨3325524,3623772⟩,
  ⟨3325469,3623722⟩,
  ⟨3325415,3623673⟩,
  ⟨3325360,3623624⟩,
  ⟨3325305,3623574⟩,
  ⟨3325251,3623525⟩,
  ⟨3325196,3623476⟩,
  ⟨3325142,3623426⟩,
  ⟨3325087,3623377⟩,
  ⟨3325033,3623328⟩,
  ⟨3324978,3623278⟩,
  ⟨3324923,3623229⟩,
  ⟨3324869,3623180⟩,
  ⟨3324814,3623130⟩,
  ⟨3324760,3623081⟩,
  ⟨3324705,3623032⟩,
  ⟨3324651,3622983⟩,
  ⟨3324596,3622933⟩,
  ⟨3324542,3622884⟩,
  ⟨3324487,3622835⟩,
  ⟨3324433,3622785⟩,
  ⟨3324378,3622736⟩
]

theorem screenA135500Block10464_10496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10464 screenA135500Boundary10496 screenA135500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10464 screenA135500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10496_10528 : List CellEndpoint := [
  ⟨3324324,3622687⟩,
  ⟨3324269,3622638⟩,
  ⟨3324215,3622588⟩,
  ⟨3324160,3622539⟩,
  ⟨3324106,3622490⟩,
  ⟨3324051,3622441⟩,
  ⟨3323997,3622391⟩,
  ⟨3323942,3622342⟩,
  ⟨3323888,3622293⟩,
  ⟨3323833,3622244⟩,
  ⟨3323779,3622194⟩,
  ⟨3323724,3622145⟩,
  ⟨3323670,3622096⟩,
  ⟨3323615,3622047⟩,
  ⟨3323561,3621997⟩,
  ⟨3323507,3621948⟩,
  ⟨3323452,3621899⟩,
  ⟨3323398,3621850⟩,
  ⟨3323343,3621801⟩,
  ⟨3323289,3621751⟩,
  ⟨3323234,3621702⟩,
  ⟨3323180,3621653⟩,
  ⟨3323126,3621604⟩,
  ⟨3323071,3621555⟩,
  ⟨3323017,3621506⟩,
  ⟨3322962,3621456⟩,
  ⟨3322908,3621407⟩,
  ⟨3322854,3621358⟩,
  ⟨3322799,3621309⟩,
  ⟨3322745,3621260⟩,
  ⟨3322690,3621211⟩,
  ⟨3322636,3621161⟩
]

theorem screenA135500Block10496_10528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10496 screenA135500Boundary10528 screenA135500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10496 screenA135500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10528_10560 : List CellEndpoint := [
  ⟨3322582,3621112⟩,
  ⟨3322527,3621063⟩,
  ⟨3322473,3621014⟩,
  ⟨3322419,3620965⟩,
  ⟨3322364,3620916⟩,
  ⟨3322310,3620867⟩,
  ⟨3322256,3620817⟩,
  ⟨3322201,3620768⟩,
  ⟨3322147,3620719⟩,
  ⟨3322092,3620670⟩,
  ⟨3322038,3620621⟩,
  ⟨3321984,3620572⟩,
  ⟨3321930,3620523⟩,
  ⟨3321875,3620474⟩,
  ⟨3321821,3620425⟩,
  ⟨3321767,3620376⟩,
  ⟨3321712,3620327⟩,
  ⟨3321658,3620277⟩,
  ⟨3321604,3620228⟩,
  ⟨3321549,3620179⟩,
  ⟨3321495,3620130⟩,
  ⟨3321441,3620081⟩,
  ⟨3321386,3620032⟩,
  ⟨3321332,3619983⟩,
  ⟨3321278,3619934⟩,
  ⟨3321224,3619885⟩,
  ⟨3321169,3619836⟩,
  ⟨3321115,3619787⟩,
  ⟨3321061,3619738⟩,
  ⟨3321007,3619689⟩,
  ⟨3320952,3619640⟩,
  ⟨3320898,3619591⟩
]

theorem screenA135500Block10528_10560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10528 screenA135500Boundary10560 screenA135500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10528 screenA135500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10560_10592 : List CellEndpoint := [
  ⟨3320844,3619542⟩,
  ⟨3320790,3619493⟩,
  ⟨3320735,3619444⟩,
  ⟨3320681,3619395⟩,
  ⟨3320627,3619346⟩,
  ⟨3320573,3619297⟩,
  ⟨3320518,3619248⟩,
  ⟨3320464,3619199⟩,
  ⟨3320410,3619150⟩,
  ⟨3320356,3619101⟩,
  ⟨3320301,3619052⟩,
  ⟨3320247,3619003⟩,
  ⟨3320193,3618954⟩,
  ⟨3320139,3618905⟩,
  ⟨3320085,3618856⟩,
  ⟨3320030,3618807⟩,
  ⟨3319976,3618758⟩,
  ⟨3319922,3618709⟩,
  ⟨3319868,3618660⟩,
  ⟨3319814,3618611⟩,
  ⟨3319760,3618562⟩,
  ⟨3319705,3618513⟩,
  ⟨3319651,3618465⟩,
  ⟨3319597,3618416⟩,
  ⟨3319543,3618367⟩,
  ⟨3319489,3618318⟩,
  ⟨3319435,3618269⟩,
  ⟨3319380,3618220⟩,
  ⟨3319326,3618171⟩,
  ⟨3319272,3618122⟩,
  ⟨3319218,3618073⟩,
  ⟨3319164,3618024⟩
]

theorem screenA135500Block10560_10592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10560 screenA135500Boundary10592 screenA135500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10560 screenA135500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10592_10624 : List CellEndpoint := [
  ⟨3319110,3617976⟩,
  ⟨3319056,3617927⟩,
  ⟨3319002,3617878⟩,
  ⟨3318947,3617829⟩,
  ⟨3318893,3617780⟩,
  ⟨3318839,3617731⟩,
  ⟨3318785,3617682⟩,
  ⟨3318731,3617633⟩,
  ⟨3318677,3617585⟩,
  ⟨3318623,3617536⟩,
  ⟨3318569,3617487⟩,
  ⟨3318515,3617438⟩,
  ⟨3318461,3617389⟩,
  ⟨3318407,3617340⟩,
  ⟨3318352,3617292⟩,
  ⟨3318298,3617243⟩,
  ⟨3318244,3617194⟩,
  ⟨3318190,3617145⟩,
  ⟨3318136,3617096⟩,
  ⟨3318082,3617047⟩,
  ⟨3318028,3616999⟩,
  ⟨3317974,3616950⟩,
  ⟨3317920,3616901⟩,
  ⟨3317866,3616852⟩,
  ⟨3317812,3616804⟩,
  ⟨3317758,3616755⟩,
  ⟨3317704,3616706⟩,
  ⟨3317650,3616657⟩,
  ⟨3317596,3616608⟩,
  ⟨3317542,3616560⟩,
  ⟨3317488,3616511⟩,
  ⟨3317434,3616462⟩
]

theorem screenA135500Block10592_10624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10592 screenA135500Boundary10624 screenA135500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10592 screenA135500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10624_10656 : List CellEndpoint := [
  ⟨3317380,3616413⟩,
  ⟨3317326,3616365⟩,
  ⟨3317272,3616316⟩,
  ⟨3317218,3616267⟩,
  ⟨3317164,3616218⟩,
  ⟨3317110,3616170⟩,
  ⟨3317056,3616121⟩,
  ⟨3317002,3616072⟩,
  ⟨3316948,3616023⟩,
  ⟨3316894,3615975⟩,
  ⟨3316840,3615926⟩,
  ⟨3316786,3615877⟩,
  ⟨3316732,3615829⟩,
  ⟨3316678,3615780⟩,
  ⟨3316624,3615731⟩,
  ⟨3316571,3615683⟩,
  ⟨3316517,3615634⟩,
  ⟨3316463,3615585⟩,
  ⟨3316409,3615536⟩,
  ⟨3316355,3615488⟩,
  ⟨3316301,3615439⟩,
  ⟨3316247,3615390⟩,
  ⟨3316193,3615342⟩,
  ⟨3316139,3615293⟩,
  ⟨3316085,3615244⟩,
  ⟨3316031,3615196⟩,
  ⟨3315978,3615147⟩,
  ⟨3315924,3615098⟩,
  ⟨3315870,3615050⟩,
  ⟨3315816,3615001⟩,
  ⟨3315762,3614953⟩,
  ⟨3315708,3614904⟩
]

theorem screenA135500Block10624_10656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10624 screenA135500Boundary10656 screenA135500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10624 screenA135500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10656_10688 : List CellEndpoint := [
  ⟨3315654,3614855⟩,
  ⟨3315600,3614807⟩,
  ⟨3315547,3614758⟩,
  ⟨3315493,3614709⟩,
  ⟨3315439,3614661⟩,
  ⟨3315385,3614612⟩,
  ⟨3315331,3614564⟩,
  ⟨3315277,3614515⟩,
  ⟨3315223,3614466⟩,
  ⟨3315170,3614418⟩,
  ⟨3315116,3614369⟩,
  ⟨3315062,3614321⟩,
  ⟨3315008,3614272⟩,
  ⟨3314954,3614223⟩,
  ⟨3314900,3614175⟩,
  ⟨3314847,3614126⟩,
  ⟨3314793,3614078⟩,
  ⟨3314739,3614029⟩,
  ⟨3314685,3613981⟩,
  ⟨3314631,3613932⟩,
  ⟨3314578,3613884⟩,
  ⟨3314524,3613835⟩,
  ⟨3314470,3613786⟩,
  ⟨3314416,3613738⟩,
  ⟨3314362,3613689⟩,
  ⟨3314309,3613641⟩,
  ⟨3314255,3613592⟩,
  ⟨3314201,3613544⟩,
  ⟨3314147,3613495⟩,
  ⟨3314094,3613447⟩,
  ⟨3314040,3613398⟩,
  ⟨3313986,3613350⟩
]

theorem screenA135500Block10656_10688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10656 screenA135500Boundary10688 screenA135500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10656 screenA135500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10688_10720 : List CellEndpoint := [
  ⟨3313932,3613301⟩,
  ⟨3313879,3613253⟩,
  ⟨3313825,3613204⟩,
  ⟨3313771,3613156⟩,
  ⟨3313717,3613107⟩,
  ⟨3313664,3613059⟩,
  ⟨3313610,3613010⟩,
  ⟨3313556,3612962⟩,
  ⟨3313502,3612913⟩,
  ⟨3313449,3612865⟩,
  ⟨3313395,3612817⟩,
  ⟨3313341,3612768⟩,
  ⟨3313288,3612720⟩,
  ⟨3313234,3612671⟩,
  ⟨3313180,3612623⟩,
  ⟨3313127,3612574⟩,
  ⟨3313073,3612526⟩,
  ⟨3313019,3612477⟩,
  ⟨3312965,3612429⟩,
  ⟨3312912,3612381⟩,
  ⟨3312858,3612332⟩,
  ⟨3312804,3612284⟩,
  ⟨3312751,3612235⟩,
  ⟨3312697,3612187⟩,
  ⟨3312644,3612138⟩,
  ⟨3312590,3612090⟩,
  ⟨3312536,3612042⟩,
  ⟨3312483,3611993⟩,
  ⟨3312429,3611945⟩,
  ⟨3312375,3611897⟩,
  ⟨3312322,3611848⟩,
  ⟨3312268,3611800⟩
]

theorem screenA135500Block10688_10720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10688 screenA135500Boundary10720 screenA135500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10688 screenA135500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10720_10752 : List CellEndpoint := [
  ⟨3312214,3611751⟩,
  ⟨3312161,3611703⟩,
  ⟨3312107,3611655⟩,
  ⟨3312054,3611606⟩,
  ⟨3312000,3611558⟩,
  ⟨3311946,3611510⟩,
  ⟨3311893,3611461⟩,
  ⟨3311839,3611413⟩,
  ⟨3311786,3611365⟩,
  ⟨3311732,3611316⟩,
  ⟨3311678,3611268⟩,
  ⟨3311625,3611220⟩,
  ⟨3311571,3611171⟩,
  ⟨3311518,3611123⟩,
  ⟨3311464,3611075⟩,
  ⟨3311411,3611026⟩,
  ⟨3311357,3610978⟩,
  ⟨3311304,3610930⟩,
  ⟨3311250,3610881⟩,
  ⟨3311196,3610833⟩,
  ⟨3311143,3610785⟩,
  ⟨3311089,3610736⟩,
  ⟨3311036,3610688⟩,
  ⟨3310982,3610640⟩,
  ⟨3310929,3610592⟩,
  ⟨3310875,3610543⟩,
  ⟨3310822,3610495⟩,
  ⟨3310768,3610447⟩,
  ⟨3310715,3610399⟩,
  ⟨3310661,3610350⟩,
  ⟨3310608,3610302⟩,
  ⟨3310554,3610254⟩
]

theorem screenA135500Block10720_10752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10720 screenA135500Boundary10752 screenA135500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10720 screenA135500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10240_10304 : List CellEndpoint := screenA135500Rows10240_10272++screenA135500Rows10272_10304
theorem screenA135500Block10240_10304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary10304 screenA135500Rows10240_10304 :=
  screenA135500Block10240_10272.append screenA135500Block10272_10304

def screenA135500Rows10304_10368 : List CellEndpoint := screenA135500Rows10304_10336++screenA135500Rows10336_10368
theorem screenA135500Block10304_10368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10304 screenA135500Boundary10368 screenA135500Rows10304_10368 :=
  screenA135500Block10304_10336.append screenA135500Block10336_10368

def screenA135500Rows10240_10368 : List CellEndpoint := screenA135500Rows10240_10304++screenA135500Rows10304_10368
theorem screenA135500Block10240_10368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary10368 screenA135500Rows10240_10368 :=
  screenA135500Block10240_10304.append screenA135500Block10304_10368

def screenA135500Rows10368_10432 : List CellEndpoint := screenA135500Rows10368_10400++screenA135500Rows10400_10432
theorem screenA135500Block10368_10432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10368 screenA135500Boundary10432 screenA135500Rows10368_10432 :=
  screenA135500Block10368_10400.append screenA135500Block10400_10432

def screenA135500Rows10432_10496 : List CellEndpoint := screenA135500Rows10432_10464++screenA135500Rows10464_10496
theorem screenA135500Block10432_10496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10432 screenA135500Boundary10496 screenA135500Rows10432_10496 :=
  screenA135500Block10432_10464.append screenA135500Block10464_10496

def screenA135500Rows10368_10496 : List CellEndpoint := screenA135500Rows10368_10432++screenA135500Rows10432_10496
theorem screenA135500Block10368_10496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10368 screenA135500Boundary10496 screenA135500Rows10368_10496 :=
  screenA135500Block10368_10432.append screenA135500Block10432_10496

def screenA135500Rows10240_10496 : List CellEndpoint := screenA135500Rows10240_10368++screenA135500Rows10368_10496
theorem screenA135500Block10240_10496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary10496 screenA135500Rows10240_10496 :=
  screenA135500Block10240_10368.append screenA135500Block10368_10496

def screenA135500Rows10496_10560 : List CellEndpoint := screenA135500Rows10496_10528++screenA135500Rows10528_10560
theorem screenA135500Block10496_10560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10496 screenA135500Boundary10560 screenA135500Rows10496_10560 :=
  screenA135500Block10496_10528.append screenA135500Block10528_10560

def screenA135500Rows10560_10624 : List CellEndpoint := screenA135500Rows10560_10592++screenA135500Rows10592_10624
theorem screenA135500Block10560_10624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10560 screenA135500Boundary10624 screenA135500Rows10560_10624 :=
  screenA135500Block10560_10592.append screenA135500Block10592_10624

def screenA135500Rows10496_10624 : List CellEndpoint := screenA135500Rows10496_10560++screenA135500Rows10560_10624
theorem screenA135500Block10496_10624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10496 screenA135500Boundary10624 screenA135500Rows10496_10624 :=
  screenA135500Block10496_10560.append screenA135500Block10560_10624

def screenA135500Rows10624_10688 : List CellEndpoint := screenA135500Rows10624_10656++screenA135500Rows10656_10688
theorem screenA135500Block10624_10688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10624 screenA135500Boundary10688 screenA135500Rows10624_10688 :=
  screenA135500Block10624_10656.append screenA135500Block10656_10688

def screenA135500Rows10688_10752 : List CellEndpoint := screenA135500Rows10688_10720++screenA135500Rows10720_10752
theorem screenA135500Block10688_10752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10688 screenA135500Boundary10752 screenA135500Rows10688_10752 :=
  screenA135500Block10688_10720.append screenA135500Block10720_10752

def screenA135500Rows10624_10752 : List CellEndpoint := screenA135500Rows10624_10688++screenA135500Rows10688_10752
theorem screenA135500Block10624_10752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10624 screenA135500Boundary10752 screenA135500Rows10624_10752 :=
  screenA135500Block10624_10688.append screenA135500Block10688_10752

def screenA135500Rows10496_10752 : List CellEndpoint := screenA135500Rows10496_10624++screenA135500Rows10624_10752
theorem screenA135500Block10496_10752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10496 screenA135500Boundary10752 screenA135500Rows10496_10752 :=
  screenA135500Block10496_10624.append screenA135500Block10624_10752

def screenA135500Rows10240_10752 : List CellEndpoint := screenA135500Rows10240_10496++screenA135500Rows10496_10752
theorem screenA135500Block10240_10752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary10752 screenA135500Rows10240_10752 :=
  screenA135500Block10240_10496.append screenA135500Block10496_10752

end V8.RealModel.ScreenGrid
