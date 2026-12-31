import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows14336_14368 : List CellEndpoint := [
  ⟨3454338,3746993⟩,
  ⟨3454298,3746958⟩,
  ⟨3454259,3746923⟩,
  ⟨3454220,3746888⟩,
  ⟨3454181,3746853⟩,
  ⟨3454141,3746818⟩,
  ⟨3454102,3746783⟩,
  ⟨3454063,3746748⟩,
  ⟨3454024,3746713⟩,
  ⟨3453985,3746678⟩,
  ⟨3453945,3746643⟩,
  ⟨3453906,3746608⟩,
  ⟨3453867,3746573⟩,
  ⟨3453828,3746538⟩,
  ⟨3453788,3746503⟩,
  ⟨3453749,3746468⟩,
  ⟨3453710,3746433⟩,
  ⟨3453671,3746398⟩,
  ⟨3453631,3746363⟩,
  ⟨3453592,3746328⟩,
  ⟨3453553,3746294⟩,
  ⟨3453514,3746259⟩,
  ⟨3453475,3746224⟩,
  ⟨3453435,3746189⟩,
  ⟨3453396,3746154⟩,
  ⟨3453357,3746119⟩,
  ⟨3453318,3746084⟩,
  ⟨3453279,3746049⟩,
  ⟨3453239,3746014⟩,
  ⟨3453200,3745979⟩,
  ⟨3453161,3745944⟩,
  ⟨3453122,3745909⟩
]

theorem screenA387000Block14336_14368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary14368 screenA387000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14336 screenA387000Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14368_14400 : List CellEndpoint := [
  ⟨3453083,3745874⟩,
  ⟨3453043,3745839⟩,
  ⟨3453004,3745804⟩,
  ⟨3452965,3745769⟩,
  ⟨3452926,3745734⟩,
  ⟨3452887,3745699⟩,
  ⟨3452847,3745664⟩,
  ⟨3452808,3745630⟩,
  ⟨3452769,3745595⟩,
  ⟨3452730,3745560⟩,
  ⟨3452691,3745525⟩,
  ⟨3452652,3745490⟩,
  ⟨3452612,3745455⟩,
  ⟨3452573,3745420⟩,
  ⟨3452534,3745385⟩,
  ⟨3452495,3745350⟩,
  ⟨3452456,3745315⟩,
  ⟨3452417,3745280⟩,
  ⟨3452377,3745246⟩,
  ⟨3452338,3745211⟩,
  ⟨3452299,3745176⟩,
  ⟨3452260,3745141⟩,
  ⟨3452221,3745106⟩,
  ⟨3452182,3745071⟩,
  ⟨3452143,3745036⟩,
  ⟨3452103,3745001⟩,
  ⟨3452064,3744966⟩,
  ⟨3452025,3744931⟩,
  ⟨3451986,3744897⟩,
  ⟨3451947,3744862⟩,
  ⟨3451908,3744827⟩,
  ⟨3451869,3744792⟩
]

theorem screenA387000Block14368_14400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14368 screenA387000Boundary14400 screenA387000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14368 screenA387000Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14400_14432 : List CellEndpoint := [
  ⟨3451829,3744757⟩,
  ⟨3451790,3744722⟩,
  ⟨3451751,3744687⟩,
  ⟨3451712,3744652⟩,
  ⟨3451673,3744618⟩,
  ⟨3451634,3744583⟩,
  ⟨3451595,3744548⟩,
  ⟨3451556,3744513⟩,
  ⟨3451517,3744478⟩,
  ⟨3451477,3744443⟩,
  ⟨3451438,3744408⟩,
  ⟨3451399,3744374⟩,
  ⟨3451360,3744339⟩,
  ⟨3451321,3744304⟩,
  ⟨3451282,3744269⟩,
  ⟨3451243,3744234⟩,
  ⟨3451204,3744199⟩,
  ⟨3451165,3744165⟩,
  ⟨3451125,3744130⟩,
  ⟨3451086,3744095⟩,
  ⟨3451047,3744060⟩,
  ⟨3451008,3744025⟩,
  ⟨3450969,3743990⟩,
  ⟨3450930,3743956⟩,
  ⟨3450891,3743921⟩,
  ⟨3450852,3743886⟩,
  ⟨3450813,3743851⟩,
  ⟨3450774,3743816⟩,
  ⟨3450735,3743782⟩,
  ⟨3450696,3743747⟩,
  ⟨3450657,3743712⟩,
  ⟨3450617,3743677⟩
]

theorem screenA387000Block14400_14432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14400 screenA387000Boundary14432 screenA387000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14400 screenA387000Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14432_14464 : List CellEndpoint := [
  ⟨3450578,3743642⟩,
  ⟨3450539,3743607⟩,
  ⟨3450500,3743573⟩,
  ⟨3450461,3743538⟩,
  ⟨3450422,3743503⟩,
  ⟨3450383,3743468⟩,
  ⟨3450344,3743434⟩,
  ⟨3450305,3743399⟩,
  ⟨3450266,3743364⟩,
  ⟨3450227,3743329⟩,
  ⟨3450188,3743294⟩,
  ⟨3450149,3743260⟩,
  ⟨3450110,3743225⟩,
  ⟨3450071,3743190⟩,
  ⟨3450032,3743155⟩,
  ⟨3449993,3743120⟩,
  ⟨3449954,3743086⟩,
  ⟨3449915,3743051⟩,
  ⟨3449876,3743016⟩,
  ⟨3449837,3742981⟩,
  ⟨3449798,3742947⟩,
  ⟨3449759,3742912⟩,
  ⟨3449720,3742877⟩,
  ⟨3449680,3742842⟩,
  ⟨3449641,3742808⟩,
  ⟨3449602,3742773⟩,
  ⟨3449563,3742738⟩,
  ⟨3449524,3742703⟩,
  ⟨3449485,3742669⟩,
  ⟨3449446,3742634⟩,
  ⟨3449407,3742599⟩,
  ⟨3449368,3742564⟩
]

theorem screenA387000Block14432_14464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14432 screenA387000Boundary14464 screenA387000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14432 screenA387000Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14464_14496 : List CellEndpoint := [
  ⟨3449329,3742530⟩,
  ⟨3449290,3742495⟩,
  ⟨3449251,3742460⟩,
  ⟨3449212,3742425⟩,
  ⟨3449174,3742391⟩,
  ⟨3449135,3742356⟩,
  ⟨3449096,3742321⟩,
  ⟨3449057,3742287⟩,
  ⟨3449018,3742252⟩,
  ⟨3448979,3742217⟩,
  ⟨3448940,3742182⟩,
  ⟨3448901,3742148⟩,
  ⟨3448862,3742113⟩,
  ⟨3448823,3742078⟩,
  ⟨3448784,3742044⟩,
  ⟨3448745,3742009⟩,
  ⟨3448706,3741974⟩,
  ⟨3448667,3741939⟩,
  ⟨3448628,3741905⟩,
  ⟨3448589,3741870⟩,
  ⟨3448550,3741835⟩,
  ⟨3448511,3741801⟩,
  ⟨3448472,3741766⟩,
  ⟨3448433,3741731⟩,
  ⟨3448394,3741697⟩,
  ⟨3448355,3741662⟩,
  ⟨3448316,3741627⟩,
  ⟨3448277,3741593⟩,
  ⟨3448238,3741558⟩,
  ⟨3448200,3741523⟩,
  ⟨3448161,3741489⟩,
  ⟨3448122,3741454⟩
]

theorem screenA387000Block14464_14496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14464 screenA387000Boundary14496 screenA387000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14464 screenA387000Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14496_14528 : List CellEndpoint := [
  ⟨3448083,3741419⟩,
  ⟨3448044,3741385⟩,
  ⟨3448005,3741350⟩,
  ⟨3447966,3741315⟩,
  ⟨3447927,3741281⟩,
  ⟨3447888,3741246⟩,
  ⟨3447849,3741211⟩,
  ⟨3447810,3741177⟩,
  ⟨3447771,3741142⟩,
  ⟨3447733,3741107⟩,
  ⟨3447694,3741073⟩,
  ⟨3447655,3741038⟩,
  ⟨3447616,3741003⟩,
  ⟨3447577,3740969⟩,
  ⟨3447538,3740934⟩,
  ⟨3447499,3740899⟩,
  ⟨3447460,3740865⟩,
  ⟨3447421,3740830⟩,
  ⟨3447382,3740796⟩,
  ⟨3447344,3740761⟩,
  ⟨3447305,3740726⟩,
  ⟨3447266,3740692⟩,
  ⟨3447227,3740657⟩,
  ⟨3447188,3740622⟩,
  ⟨3447149,3740588⟩,
  ⟨3447110,3740553⟩,
  ⟨3447071,3740519⟩,
  ⟨3447033,3740484⟩,
  ⟨3446994,3740449⟩,
  ⟨3446955,3740415⟩,
  ⟨3446916,3740380⟩,
  ⟨3446877,3740346⟩
]

theorem screenA387000Block14496_14528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14496 screenA387000Boundary14528 screenA387000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14496 screenA387000Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14528_14560 : List CellEndpoint := [
  ⟨3446838,3740311⟩,
  ⟨3446799,3740276⟩,
  ⟨3446760,3740242⟩,
  ⟨3446722,3740207⟩,
  ⟨3446683,3740173⟩,
  ⟨3446644,3740138⟩,
  ⟨3446605,3740103⟩,
  ⟨3446566,3740069⟩,
  ⟨3446527,3740034⟩,
  ⟨3446489,3740000⟩,
  ⟨3446450,3739965⟩,
  ⟨3446411,3739930⟩,
  ⟨3446372,3739896⟩,
  ⟨3446333,3739861⟩,
  ⟨3446294,3739827⟩,
  ⟨3446255,3739792⟩,
  ⟨3446217,3739758⟩,
  ⟨3446178,3739723⟩,
  ⟨3446139,3739688⟩,
  ⟨3446100,3739654⟩,
  ⟨3446061,3739619⟩,
  ⟨3446023,3739585⟩,
  ⟨3445984,3739550⟩,
  ⟨3445945,3739516⟩,
  ⟨3445906,3739481⟩,
  ⟨3445867,3739447⟩,
  ⟨3445828,3739412⟩,
  ⟨3445790,3739377⟩,
  ⟨3445751,3739343⟩,
  ⟨3445712,3739308⟩,
  ⟨3445673,3739274⟩,
  ⟨3445634,3739239⟩
]

theorem screenA387000Block14528_14560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14528 screenA387000Boundary14560 screenA387000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14528 screenA387000Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14560_14592 : List CellEndpoint := [
  ⟨3445596,3739205⟩,
  ⟨3445557,3739170⟩,
  ⟨3445518,3739136⟩,
  ⟨3445479,3739101⟩,
  ⟨3445440,3739067⟩,
  ⟨3445402,3739032⟩,
  ⟨3445363,3738998⟩,
  ⟨3445324,3738963⟩,
  ⟨3445285,3738929⟩,
  ⟨3445246,3738894⟩,
  ⟨3445208,3738860⟩,
  ⟨3445169,3738825⟩,
  ⟨3445130,3738791⟩,
  ⟨3445091,3738756⟩,
  ⟨3445053,3738721⟩,
  ⟨3445014,3738687⟩,
  ⟨3444975,3738652⟩,
  ⟨3444936,3738618⟩,
  ⟨3444898,3738583⟩,
  ⟨3444859,3738549⟩,
  ⟨3444820,3738515⟩,
  ⟨3444781,3738480⟩,
  ⟨3444743,3738446⟩,
  ⟨3444704,3738411⟩,
  ⟨3444665,3738377⟩,
  ⟨3444626,3738342⟩,
  ⟨3444588,3738308⟩,
  ⟨3444549,3738273⟩,
  ⟨3444510,3738239⟩,
  ⟨3444471,3738204⟩,
  ⟨3444433,3738170⟩,
  ⟨3444394,3738135⟩
]

theorem screenA387000Block14560_14592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14560 screenA387000Boundary14592 screenA387000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14560 screenA387000Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14592_14624 : List CellEndpoint := [
  ⟨3444355,3738101⟩,
  ⟨3444316,3738066⟩,
  ⟨3444278,3738032⟩,
  ⟨3444239,3737997⟩,
  ⟨3444200,3737963⟩,
  ⟨3444161,3737928⟩,
  ⟨3444123,3737894⟩,
  ⟨3444084,3737860⟩,
  ⟨3444045,3737825⟩,
  ⟨3444007,3737791⟩,
  ⟨3443968,3737756⟩,
  ⟨3443929,3737722⟩,
  ⟨3443890,3737687⟩,
  ⟨3443852,3737653⟩,
  ⟨3443813,3737618⟩,
  ⟨3443774,3737584⟩,
  ⟨3443736,3737550⟩,
  ⟨3443697,3737515⟩,
  ⟨3443658,3737481⟩,
  ⟨3443620,3737446⟩,
  ⟨3443581,3737412⟩,
  ⟨3443542,3737377⟩,
  ⟨3443504,3737343⟩,
  ⟨3443465,3737309⟩,
  ⟨3443426,3737274⟩,
  ⟨3443387,3737240⟩,
  ⟨3443349,3737205⟩,
  ⟨3443310,3737171⟩,
  ⟨3443271,3737136⟩,
  ⟨3443233,3737102⟩,
  ⟨3443194,3737068⟩,
  ⟨3443155,3737033⟩
]

theorem screenA387000Block14592_14624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14592 screenA387000Boundary14624 screenA387000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14592 screenA387000Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14624_14656 : List CellEndpoint := [
  ⟨3443117,3736999⟩,
  ⟨3443078,3736964⟩,
  ⟨3443039,3736930⟩,
  ⟨3443001,3736896⟩,
  ⟨3442962,3736861⟩,
  ⟨3442924,3736827⟩,
  ⟨3442885,3736792⟩,
  ⟨3442846,3736758⟩,
  ⟨3442808,3736724⟩,
  ⟨3442769,3736689⟩,
  ⟨3442730,3736655⟩,
  ⟨3442692,3736621⟩,
  ⟨3442653,3736586⟩,
  ⟨3442614,3736552⟩,
  ⟨3442576,3736517⟩,
  ⟨3442537,3736483⟩,
  ⟨3442498,3736449⟩,
  ⟨3442460,3736414⟩,
  ⟨3442421,3736380⟩,
  ⟨3442383,3736346⟩,
  ⟨3442344,3736311⟩,
  ⟨3442305,3736277⟩,
  ⟨3442267,3736243⟩,
  ⟨3442228,3736208⟩,
  ⟨3442189,3736174⟩,
  ⟨3442151,3736139⟩,
  ⟨3442112,3736105⟩,
  ⟨3442074,3736071⟩,
  ⟨3442035,3736036⟩,
  ⟨3441996,3736002⟩,
  ⟨3441958,3735968⟩,
  ⟨3441919,3735933⟩
]

theorem screenA387000Block14624_14656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14624 screenA387000Boundary14656 screenA387000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14624 screenA387000Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14656_14688 : List CellEndpoint := [
  ⟨3441881,3735899⟩,
  ⟨3441842,3735865⟩,
  ⟨3441803,3735830⟩,
  ⟨3441765,3735796⟩,
  ⟨3441726,3735762⟩,
  ⟨3441688,3735727⟩,
  ⟨3441649,3735693⟩,
  ⟨3441610,3735659⟩,
  ⟨3441572,3735624⟩,
  ⟨3441533,3735590⟩,
  ⟨3441495,3735556⟩,
  ⟨3441456,3735522⟩,
  ⟨3441418,3735487⟩,
  ⟨3441379,3735453⟩,
  ⟨3441340,3735419⟩,
  ⟨3441302,3735384⟩,
  ⟨3441263,3735350⟩,
  ⟨3441225,3735316⟩,
  ⟨3441186,3735281⟩,
  ⟨3441148,3735247⟩,
  ⟨3441109,3735213⟩,
  ⟨3441070,3735179⟩,
  ⟨3441032,3735144⟩,
  ⟨3440993,3735110⟩,
  ⟨3440955,3735076⟩,
  ⟨3440916,3735041⟩,
  ⟨3440878,3735007⟩,
  ⟨3440839,3734973⟩,
  ⟨3440801,3734939⟩,
  ⟨3440762,3734904⟩,
  ⟨3440723,3734870⟩,
  ⟨3440685,3734836⟩
]

theorem screenA387000Block14656_14688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14656 screenA387000Boundary14688 screenA387000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14656 screenA387000Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14688_14720 : List CellEndpoint := [
  ⟨3440646,3734801⟩,
  ⟨3440608,3734767⟩,
  ⟨3440569,3734733⟩,
  ⟨3440531,3734699⟩,
  ⟨3440492,3734664⟩,
  ⟨3440454,3734630⟩,
  ⟨3440415,3734596⟩,
  ⟨3440377,3734562⟩,
  ⟨3440338,3734527⟩,
  ⟨3440300,3734493⟩,
  ⟨3440261,3734459⟩,
  ⟨3440223,3734425⟩,
  ⟨3440184,3734390⟩,
  ⟨3440145,3734356⟩,
  ⟨3440107,3734322⟩,
  ⟨3440068,3734288⟩,
  ⟨3440030,3734253⟩,
  ⟨3439991,3734219⟩,
  ⟨3439953,3734185⟩,
  ⟨3439914,3734151⟩,
  ⟨3439876,3734116⟩,
  ⟨3439837,3734082⟩,
  ⟨3439799,3734048⟩,
  ⟨3439760,3734014⟩,
  ⟨3439722,3733980⟩,
  ⟨3439683,3733945⟩,
  ⟨3439645,3733911⟩,
  ⟨3439606,3733877⟩,
  ⟨3439568,3733843⟩,
  ⟨3439530,3733808⟩,
  ⟨3439491,3733774⟩,
  ⟨3439453,3733740⟩
]

theorem screenA387000Block14688_14720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14688 screenA387000Boundary14720 screenA387000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14688 screenA387000Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14720_14752 : List CellEndpoint := [
  ⟨3439414,3733706⟩,
  ⟨3439376,3733672⟩,
  ⟨3439337,3733637⟩,
  ⟨3439299,3733603⟩,
  ⟨3439260,3733569⟩,
  ⟨3439222,3733535⟩,
  ⟨3439183,3733501⟩,
  ⟨3439145,3733467⟩,
  ⟨3439106,3733432⟩,
  ⟨3439068,3733398⟩,
  ⟨3439029,3733364⟩,
  ⟨3438991,3733330⟩,
  ⟨3438953,3733296⟩,
  ⟨3438914,3733261⟩,
  ⟨3438876,3733227⟩,
  ⟨3438837,3733193⟩,
  ⟨3438799,3733159⟩,
  ⟨3438760,3733125⟩,
  ⟨3438722,3733091⟩,
  ⟨3438683,3733056⟩,
  ⟨3438645,3733022⟩,
  ⟨3438607,3732988⟩,
  ⟨3438568,3732954⟩,
  ⟨3438530,3732920⟩,
  ⟨3438491,3732886⟩,
  ⟨3438453,3732851⟩,
  ⟨3438414,3732817⟩,
  ⟨3438376,3732783⟩,
  ⟨3438338,3732749⟩,
  ⟨3438299,3732715⟩,
  ⟨3438261,3732681⟩,
  ⟨3438222,3732647⟩
]

theorem screenA387000Block14720_14752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14720 screenA387000Boundary14752 screenA387000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14720 screenA387000Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14752_14784 : List CellEndpoint := [
  ⟨3438184,3732612⟩,
  ⟨3438146,3732578⟩,
  ⟨3438107,3732544⟩,
  ⟨3438069,3732510⟩,
  ⟨3438030,3732476⟩,
  ⟨3437992,3732442⟩,
  ⟨3437954,3732408⟩,
  ⟨3437915,3732373⟩,
  ⟨3437877,3732339⟩,
  ⟨3437838,3732305⟩,
  ⟨3437800,3732271⟩,
  ⟨3437762,3732237⟩,
  ⟨3437723,3732203⟩,
  ⟨3437685,3732169⟩,
  ⟨3437646,3732135⟩,
  ⟨3437608,3732101⟩,
  ⟨3437570,3732066⟩,
  ⟨3437531,3732032⟩,
  ⟨3437493,3731998⟩,
  ⟨3437455,3731964⟩,
  ⟨3437416,3731930⟩,
  ⟨3437378,3731896⟩,
  ⟨3437339,3731862⟩,
  ⟨3437301,3731828⟩,
  ⟨3437263,3731794⟩,
  ⟨3437224,3731760⟩,
  ⟨3437186,3731726⟩,
  ⟨3437148,3731691⟩,
  ⟨3437109,3731657⟩,
  ⟨3437071,3731623⟩,
  ⟨3437033,3731589⟩,
  ⟨3436994,3731555⟩
]

theorem screenA387000Block14752_14784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14752 screenA387000Boundary14784 screenA387000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14752 screenA387000Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14784_14816 : List CellEndpoint := [
  ⟨3436956,3731521⟩,
  ⟨3436918,3731487⟩,
  ⟨3436879,3731453⟩,
  ⟨3436841,3731419⟩,
  ⟨3436803,3731385⟩,
  ⟨3436764,3731351⟩,
  ⟨3436726,3731317⟩,
  ⟨3436688,3731283⟩,
  ⟨3436649,3731249⟩,
  ⟨3436611,3731214⟩,
  ⟨3436573,3731180⟩,
  ⟨3436534,3731146⟩,
  ⟨3436496,3731112⟩,
  ⟨3436458,3731078⟩,
  ⟨3436419,3731044⟩,
  ⟨3436381,3731010⟩,
  ⟨3436343,3730976⟩,
  ⟨3436304,3730942⟩,
  ⟨3436266,3730908⟩,
  ⟨3436228,3730874⟩,
  ⟨3436189,3730840⟩,
  ⟨3436151,3730806⟩,
  ⟨3436113,3730772⟩,
  ⟨3436075,3730738⟩,
  ⟨3436036,3730704⟩,
  ⟨3435998,3730670⟩,
  ⟨3435960,3730636⟩,
  ⟨3435921,3730602⟩,
  ⟨3435883,3730568⟩,
  ⟨3435845,3730534⟩,
  ⟨3435807,3730500⟩,
  ⟨3435768,3730466⟩
]

theorem screenA387000Block14784_14816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14784 screenA387000Boundary14816 screenA387000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14784 screenA387000Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14816_14848 : List CellEndpoint := [
  ⟨3435730,3730432⟩,
  ⟨3435692,3730398⟩,
  ⟨3435653,3730364⟩,
  ⟨3435615,3730330⟩,
  ⟨3435577,3730296⟩,
  ⟨3435539,3730262⟩,
  ⟨3435500,3730228⟩,
  ⟨3435462,3730194⟩,
  ⟨3435424,3730160⟩,
  ⟨3435386,3730126⟩,
  ⟨3435347,3730092⟩,
  ⟨3435309,3730058⟩,
  ⟨3435271,3730024⟩,
  ⟨3435233,3729990⟩,
  ⟨3435194,3729956⟩,
  ⟨3435156,3729922⟩,
  ⟨3435118,3729888⟩,
  ⟨3435080,3729854⟩,
  ⟨3435041,3729820⟩,
  ⟨3435003,3729786⟩,
  ⟨3434965,3729752⟩,
  ⟨3434927,3729718⟩,
  ⟨3434888,3729684⟩,
  ⟨3434850,3729650⟩,
  ⟨3434812,3729616⟩,
  ⟨3434774,3729582⟩,
  ⟨3434735,3729548⟩,
  ⟨3434697,3729514⟩,
  ⟨3434659,3729480⟩,
  ⟨3434621,3729446⟩,
  ⟨3434582,3729412⟩,
  ⟨3434544,3729378⟩
]

theorem screenA387000Block14816_14848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14816 screenA387000Boundary14848 screenA387000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14816 screenA387000Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14336_14400 : List CellEndpoint := screenA387000Rows14336_14368++screenA387000Rows14368_14400
theorem screenA387000Block14336_14400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary14400 screenA387000Rows14336_14400 :=
  screenA387000Block14336_14368.append screenA387000Block14368_14400

def screenA387000Rows14400_14464 : List CellEndpoint := screenA387000Rows14400_14432++screenA387000Rows14432_14464
theorem screenA387000Block14400_14464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14400 screenA387000Boundary14464 screenA387000Rows14400_14464 :=
  screenA387000Block14400_14432.append screenA387000Block14432_14464

def screenA387000Rows14336_14464 : List CellEndpoint := screenA387000Rows14336_14400++screenA387000Rows14400_14464
theorem screenA387000Block14336_14464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary14464 screenA387000Rows14336_14464 :=
  screenA387000Block14336_14400.append screenA387000Block14400_14464

def screenA387000Rows14464_14528 : List CellEndpoint := screenA387000Rows14464_14496++screenA387000Rows14496_14528
theorem screenA387000Block14464_14528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14464 screenA387000Boundary14528 screenA387000Rows14464_14528 :=
  screenA387000Block14464_14496.append screenA387000Block14496_14528

def screenA387000Rows14528_14592 : List CellEndpoint := screenA387000Rows14528_14560++screenA387000Rows14560_14592
theorem screenA387000Block14528_14592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14528 screenA387000Boundary14592 screenA387000Rows14528_14592 :=
  screenA387000Block14528_14560.append screenA387000Block14560_14592

def screenA387000Rows14464_14592 : List CellEndpoint := screenA387000Rows14464_14528++screenA387000Rows14528_14592
theorem screenA387000Block14464_14592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14464 screenA387000Boundary14592 screenA387000Rows14464_14592 :=
  screenA387000Block14464_14528.append screenA387000Block14528_14592

def screenA387000Rows14336_14592 : List CellEndpoint := screenA387000Rows14336_14464++screenA387000Rows14464_14592
theorem screenA387000Block14336_14592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary14592 screenA387000Rows14336_14592 :=
  screenA387000Block14336_14464.append screenA387000Block14464_14592

def screenA387000Rows14592_14656 : List CellEndpoint := screenA387000Rows14592_14624++screenA387000Rows14624_14656
theorem screenA387000Block14592_14656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14592 screenA387000Boundary14656 screenA387000Rows14592_14656 :=
  screenA387000Block14592_14624.append screenA387000Block14624_14656

def screenA387000Rows14656_14720 : List CellEndpoint := screenA387000Rows14656_14688++screenA387000Rows14688_14720
theorem screenA387000Block14656_14720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14656 screenA387000Boundary14720 screenA387000Rows14656_14720 :=
  screenA387000Block14656_14688.append screenA387000Block14688_14720

def screenA387000Rows14592_14720 : List CellEndpoint := screenA387000Rows14592_14656++screenA387000Rows14656_14720
theorem screenA387000Block14592_14720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14592 screenA387000Boundary14720 screenA387000Rows14592_14720 :=
  screenA387000Block14592_14656.append screenA387000Block14656_14720

def screenA387000Rows14720_14784 : List CellEndpoint := screenA387000Rows14720_14752++screenA387000Rows14752_14784
theorem screenA387000Block14720_14784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14720 screenA387000Boundary14784 screenA387000Rows14720_14784 :=
  screenA387000Block14720_14752.append screenA387000Block14752_14784

def screenA387000Rows14784_14848 : List CellEndpoint := screenA387000Rows14784_14816++screenA387000Rows14816_14848
theorem screenA387000Block14784_14848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14784 screenA387000Boundary14848 screenA387000Rows14784_14848 :=
  screenA387000Block14784_14816.append screenA387000Block14816_14848

def screenA387000Rows14720_14848 : List CellEndpoint := screenA387000Rows14720_14784++screenA387000Rows14784_14848
theorem screenA387000Block14720_14848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14720 screenA387000Boundary14848 screenA387000Rows14720_14848 :=
  screenA387000Block14720_14784.append screenA387000Block14784_14848

def screenA387000Rows14592_14848 : List CellEndpoint := screenA387000Rows14592_14720++screenA387000Rows14720_14848
theorem screenA387000Block14592_14848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14592 screenA387000Boundary14848 screenA387000Rows14592_14848 :=
  screenA387000Block14592_14720.append screenA387000Block14720_14848

def screenA387000Rows14336_14848 : List CellEndpoint := screenA387000Rows14336_14592++screenA387000Rows14592_14848
theorem screenA387000Block14336_14848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary14848 screenA387000Rows14336_14848 :=
  screenA387000Block14336_14592.append screenA387000Block14592_14848

end V8.RealModel.ScreenGrid
