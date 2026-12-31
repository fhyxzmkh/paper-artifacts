import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows14336_14368 : List CellEndpoint := [
  ⟨3577446,3860850⟩,
  ⟨3577408,3860816⟩,
  ⟨3577370,3860782⟩,
  ⟨3577332,3860748⟩,
  ⟨3577294,3860713⟩,
  ⟨3577256,3860679⟩,
  ⟨3577218,3860645⟩,
  ⟨3577180,3860611⟩,
  ⟨3577142,3860577⟩,
  ⟨3577105,3860543⟩,
  ⟨3577067,3860509⟩,
  ⟨3577029,3860475⟩,
  ⟨3576991,3860441⟩,
  ⟨3576953,3860407⟩,
  ⟨3576915,3860373⟩,
  ⟨3576877,3860339⟩,
  ⟨3576839,3860305⟩,
  ⟨3576801,3860271⟩,
  ⟨3576763,3860237⟩,
  ⟨3576725,3860203⟩,
  ⟨3576688,3860169⟩,
  ⟨3576650,3860135⟩,
  ⟨3576612,3860100⟩,
  ⟨3576574,3860066⟩,
  ⟨3576536,3860032⟩,
  ⟨3576498,3859998⟩,
  ⟨3576460,3859964⟩,
  ⟨3576422,3859930⟩,
  ⟨3576385,3859896⟩,
  ⟨3576347,3859862⟩,
  ⟨3576309,3859828⟩,
  ⟨3576271,3859794⟩
]

theorem screenB599700Block14336_14368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary14368 screenB599700Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14336 screenB599700Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14368_14400 : List CellEndpoint := [
  ⟨3576233,3859760⟩,
  ⟨3576195,3859726⟩,
  ⟨3576157,3859692⟩,
  ⟨3576119,3859658⟩,
  ⟨3576082,3859624⟩,
  ⟨3576044,3859590⟩,
  ⟨3576006,3859556⟩,
  ⟨3575968,3859522⟩,
  ⟨3575930,3859488⟩,
  ⟨3575892,3859454⟩,
  ⟨3575854,3859420⟩,
  ⟨3575817,3859386⟩,
  ⟨3575779,3859352⟩,
  ⟨3575741,3859318⟩,
  ⟨3575703,3859284⟩,
  ⟨3575665,3859250⟩,
  ⟨3575627,3859216⟩,
  ⟨3575590,3859182⟩,
  ⟨3575552,3859148⟩,
  ⟨3575514,3859114⟩,
  ⟨3575476,3859080⟩,
  ⟨3575438,3859046⟩,
  ⟨3575400,3859012⟩,
  ⟨3575363,3858978⟩,
  ⟨3575325,3858944⟩,
  ⟨3575287,3858910⟩,
  ⟨3575249,3858876⟩,
  ⟨3575211,3858843⟩,
  ⟨3575173,3858809⟩,
  ⟨3575136,3858775⟩,
  ⟨3575098,3858741⟩,
  ⟨3575060,3858707⟩
]

theorem screenB599700Block14368_14400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14368 screenB599700Boundary14400 screenB599700Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14368 screenB599700Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14400_14432 : List CellEndpoint := [
  ⟨3575022,3858673⟩,
  ⟨3574984,3858639⟩,
  ⟨3574947,3858605⟩,
  ⟨3574909,3858571⟩,
  ⟨3574871,3858537⟩,
  ⟨3574833,3858503⟩,
  ⟨3574795,3858469⟩,
  ⟨3574758,3858435⟩,
  ⟨3574720,3858401⟩,
  ⟨3574682,3858367⟩,
  ⟨3574644,3858333⟩,
  ⟨3574607,3858299⟩,
  ⟨3574569,3858266⟩,
  ⟨3574531,3858232⟩,
  ⟨3574493,3858198⟩,
  ⟨3574455,3858164⟩,
  ⟨3574418,3858130⟩,
  ⟨3574380,3858096⟩,
  ⟨3574342,3858062⟩,
  ⟨3574304,3858028⟩,
  ⟨3574267,3857994⟩,
  ⟨3574229,3857960⟩,
  ⟨3574191,3857926⟩,
  ⟨3574153,3857892⟩,
  ⟨3574116,3857859⟩,
  ⟨3574078,3857825⟩,
  ⟨3574040,3857791⟩,
  ⟨3574002,3857757⟩,
  ⟨3573965,3857723⟩,
  ⟨3573927,3857689⟩,
  ⟨3573889,3857655⟩,
  ⟨3573851,3857621⟩
]

theorem screenB599700Block14400_14432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14400 screenB599700Boundary14432 screenB599700Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14400 screenB599700Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14432_14464 : List CellEndpoint := [
  ⟨3573814,3857587⟩,
  ⟨3573776,3857554⟩,
  ⟨3573738,3857520⟩,
  ⟨3573700,3857486⟩,
  ⟨3573663,3857452⟩,
  ⟨3573625,3857418⟩,
  ⟨3573587,3857384⟩,
  ⟨3573550,3857350⟩,
  ⟨3573512,3857316⟩,
  ⟨3573474,3857283⟩,
  ⟨3573436,3857249⟩,
  ⟨3573399,3857215⟩,
  ⟨3573361,3857181⟩,
  ⟨3573323,3857147⟩,
  ⟨3573286,3857113⟩,
  ⟨3573248,3857079⟩,
  ⟨3573210,3857046⟩,
  ⟨3573172,3857012⟩,
  ⟨3573135,3856978⟩,
  ⟨3573097,3856944⟩,
  ⟨3573059,3856910⟩,
  ⟨3573022,3856876⟩,
  ⟨3572984,3856843⟩,
  ⟨3572946,3856809⟩,
  ⟨3572909,3856775⟩,
  ⟨3572871,3856741⟩,
  ⟨3572833,3856707⟩,
  ⟨3572796,3856673⟩,
  ⟨3572758,3856640⟩,
  ⟨3572720,3856606⟩,
  ⟨3572683,3856572⟩,
  ⟨3572645,3856538⟩
]

theorem screenB599700Block14432_14464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14432 screenB599700Boundary14464 screenB599700Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14432 screenB599700Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14464_14496 : List CellEndpoint := [
  ⟨3572607,3856504⟩,
  ⟨3572570,3856470⟩,
  ⟨3572532,3856437⟩,
  ⟨3572494,3856403⟩,
  ⟨3572457,3856369⟩,
  ⟨3572419,3856335⟩,
  ⟨3572381,3856301⟩,
  ⟨3572344,3856268⟩,
  ⟨3572306,3856234⟩,
  ⟨3572268,3856200⟩,
  ⟨3572231,3856166⟩,
  ⟨3572193,3856132⟩,
  ⟨3572155,3856099⟩,
  ⟨3572118,3856065⟩,
  ⟨3572080,3856031⟩,
  ⟨3572042,3855997⟩,
  ⟨3572005,3855963⟩,
  ⟨3571967,3855930⟩,
  ⟨3571929,3855896⟩,
  ⟨3571892,3855862⟩,
  ⟨3571854,3855828⟩,
  ⟨3571817,3855795⟩,
  ⟨3571779,3855761⟩,
  ⟨3571741,3855727⟩,
  ⟨3571704,3855693⟩,
  ⟨3571666,3855660⟩,
  ⟨3571628,3855626⟩,
  ⟨3571591,3855592⟩,
  ⟨3571553,3855558⟩,
  ⟨3571516,3855524⟩,
  ⟨3571478,3855491⟩,
  ⟨3571440,3855457⟩
]

theorem screenB599700Block14464_14496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14464 screenB599700Boundary14496 screenB599700Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14464 screenB599700Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14496_14528 : List CellEndpoint := [
  ⟨3571403,3855423⟩,
  ⟨3571365,3855389⟩,
  ⟨3571327,3855356⟩,
  ⟨3571290,3855322⟩,
  ⟨3571252,3855288⟩,
  ⟨3571215,3855254⟩,
  ⟨3571177,3855221⟩,
  ⟨3571139,3855187⟩,
  ⟨3571102,3855153⟩,
  ⟨3571064,3855120⟩,
  ⟨3571027,3855086⟩,
  ⟨3570989,3855052⟩,
  ⟨3570952,3855018⟩,
  ⟨3570914,3854985⟩,
  ⟨3570876,3854951⟩,
  ⟨3570839,3854917⟩,
  ⟨3570801,3854883⟩,
  ⟨3570764,3854850⟩,
  ⟨3570726,3854816⟩,
  ⟨3570688,3854782⟩,
  ⟨3570651,3854749⟩,
  ⟨3570613,3854715⟩,
  ⟨3570576,3854681⟩,
  ⟨3570538,3854648⟩,
  ⟨3570501,3854614⟩,
  ⟨3570463,3854580⟩,
  ⟨3570426,3854546⟩,
  ⟨3570388,3854513⟩,
  ⟨3570350,3854479⟩,
  ⟨3570313,3854445⟩,
  ⟨3570275,3854412⟩,
  ⟨3570238,3854378⟩
]

theorem screenB599700Block14496_14528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14496 screenB599700Boundary14528 screenB599700Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14496 screenB599700Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14528_14560 : List CellEndpoint := [
  ⟨3570200,3854344⟩,
  ⟨3570163,3854311⟩,
  ⟨3570125,3854277⟩,
  ⟨3570088,3854243⟩,
  ⟨3570050,3854210⟩,
  ⟨3570013,3854176⟩,
  ⟨3569975,3854142⟩,
  ⟨3569937,3854109⟩,
  ⟨3569900,3854075⟩,
  ⟨3569862,3854041⟩,
  ⟨3569825,3854008⟩,
  ⟨3569787,3853974⟩,
  ⟨3569750,3853940⟩,
  ⟨3569712,3853907⟩,
  ⟨3569675,3853873⟩,
  ⟨3569637,3853839⟩,
  ⟨3569600,3853806⟩,
  ⟨3569562,3853772⟩,
  ⟨3569525,3853738⟩,
  ⟨3569487,3853705⟩,
  ⟨3569450,3853671⟩,
  ⟨3569412,3853637⟩,
  ⟨3569375,3853604⟩,
  ⟨3569337,3853570⟩,
  ⟨3569300,3853536⟩,
  ⟨3569262,3853503⟩,
  ⟨3569225,3853469⟩,
  ⟨3569187,3853436⟩,
  ⟨3569150,3853402⟩,
  ⟨3569112,3853368⟩,
  ⟨3569075,3853335⟩,
  ⟨3569037,3853301⟩
]

theorem screenB599700Block14528_14560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14528 screenB599700Boundary14560 screenB599700Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14528 screenB599700Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14560_14592 : List CellEndpoint := [
  ⟨3569000,3853267⟩,
  ⟨3568962,3853234⟩,
  ⟨3568925,3853200⟩,
  ⟨3568888,3853167⟩,
  ⟨3568850,3853133⟩,
  ⟨3568813,3853099⟩,
  ⟨3568775,3853066⟩,
  ⟨3568738,3853032⟩,
  ⟨3568700,3852999⟩,
  ⟨3568663,3852965⟩,
  ⟨3568625,3852931⟩,
  ⟨3568588,3852898⟩,
  ⟨3568550,3852864⟩,
  ⟨3568513,3852831⟩,
  ⟨3568475,3852797⟩,
  ⟨3568438,3852763⟩,
  ⟨3568401,3852730⟩,
  ⟨3568363,3852696⟩,
  ⟨3568326,3852663⟩,
  ⟨3568288,3852629⟩,
  ⟨3568251,3852595⟩,
  ⟨3568213,3852562⟩,
  ⟨3568176,3852528⟩,
  ⟨3568139,3852495⟩,
  ⟨3568101,3852461⟩,
  ⟨3568064,3852428⟩,
  ⟨3568026,3852394⟩,
  ⟨3567989,3852360⟩,
  ⟨3567951,3852327⟩,
  ⟨3567914,3852293⟩,
  ⟨3567877,3852260⟩,
  ⟨3567839,3852226⟩
]

theorem screenB599700Block14560_14592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14560 screenB599700Boundary14592 screenB599700Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14560 screenB599700Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14592_14624 : List CellEndpoint := [
  ⟨3567802,3852193⟩,
  ⟨3567764,3852159⟩,
  ⟨3567727,3852126⟩,
  ⟨3567690,3852092⟩,
  ⟨3567652,3852058⟩,
  ⟨3567615,3852025⟩,
  ⟨3567577,3851991⟩,
  ⟨3567540,3851958⟩,
  ⟨3567503,3851924⟩,
  ⟨3567465,3851891⟩,
  ⟨3567428,3851857⟩,
  ⟨3567390,3851824⟩,
  ⟨3567353,3851790⟩,
  ⟨3567316,3851757⟩,
  ⟨3567278,3851723⟩,
  ⟨3567241,3851690⟩,
  ⟨3567203,3851656⟩,
  ⟨3567166,3851623⟩,
  ⟨3567129,3851589⟩,
  ⟨3567091,3851556⟩,
  ⟨3567054,3851522⟩,
  ⟨3567017,3851489⟩,
  ⟨3566979,3851455⟩,
  ⟨3566942,3851421⟩,
  ⟨3566904,3851388⟩,
  ⟨3566867,3851354⟩,
  ⟨3566830,3851321⟩,
  ⟨3566792,3851287⟩,
  ⟨3566755,3851254⟩,
  ⟨3566718,3851220⟩,
  ⟨3566680,3851187⟩,
  ⟨3566643,3851154⟩
]

theorem screenB599700Block14592_14624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14592 screenB599700Boundary14624 screenB599700Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14592 screenB599700Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14624_14656 : List CellEndpoint := [
  ⟨3566606,3851120⟩,
  ⟨3566568,3851087⟩,
  ⟨3566531,3851053⟩,
  ⟨3566494,3851020⟩,
  ⟨3566456,3850986⟩,
  ⟨3566419,3850953⟩,
  ⟨3566382,3850919⟩,
  ⟨3566344,3850886⟩,
  ⟨3566307,3850852⟩,
  ⟨3566270,3850819⟩,
  ⟨3566232,3850785⟩,
  ⟨3566195,3850752⟩,
  ⟨3566158,3850718⟩,
  ⟨3566120,3850685⟩,
  ⟨3566083,3850651⟩,
  ⟨3566046,3850618⟩,
  ⟨3566008,3850584⟩,
  ⟨3565971,3850551⟩,
  ⟨3565934,3850518⟩,
  ⟨3565896,3850484⟩,
  ⟨3565859,3850451⟩,
  ⟨3565822,3850417⟩,
  ⟨3565784,3850384⟩,
  ⟨3565747,3850350⟩,
  ⟨3565710,3850317⟩,
  ⟨3565673,3850283⟩,
  ⟨3565635,3850250⟩,
  ⟨3565598,3850217⟩,
  ⟨3565561,3850183⟩,
  ⟨3565523,3850150⟩,
  ⟨3565486,3850116⟩,
  ⟨3565449,3850083⟩
]

theorem screenB599700Block14624_14656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14624 screenB599700Boundary14656 screenB599700Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14624 screenB599700Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14656_14688 : List CellEndpoint := [
  ⟨3565411,3850049⟩,
  ⟨3565374,3850016⟩,
  ⟨3565337,3849983⟩,
  ⟨3565300,3849949⟩,
  ⟨3565262,3849916⟩,
  ⟨3565225,3849882⟩,
  ⟨3565188,3849849⟩,
  ⟨3565150,3849816⟩,
  ⟨3565113,3849782⟩,
  ⟨3565076,3849749⟩,
  ⟨3565039,3849715⟩,
  ⟨3565001,3849682⟩,
  ⟨3564964,3849648⟩,
  ⟨3564927,3849615⟩,
  ⟨3564890,3849582⟩,
  ⟨3564852,3849548⟩,
  ⟨3564815,3849515⟩,
  ⟨3564778,3849482⟩,
  ⟨3564741,3849448⟩,
  ⟨3564703,3849415⟩,
  ⟨3564666,3849381⟩,
  ⟨3564629,3849348⟩,
  ⟨3564592,3849315⟩,
  ⟨3564554,3849281⟩,
  ⟨3564517,3849248⟩,
  ⟨3564480,3849214⟩,
  ⟨3564443,3849181⟩,
  ⟨3564405,3849148⟩,
  ⟨3564368,3849114⟩,
  ⟨3564331,3849081⟩,
  ⟨3564294,3849048⟩,
  ⟨3564256,3849014⟩
]

theorem screenB599700Block14656_14688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14656 screenB599700Boundary14688 screenB599700Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14656 screenB599700Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14688_14720 : List CellEndpoint := [
  ⟨3564219,3848981⟩,
  ⟨3564182,3848948⟩,
  ⟨3564145,3848914⟩,
  ⟨3564108,3848881⟩,
  ⟨3564070,3848847⟩,
  ⟨3564033,3848814⟩,
  ⟨3563996,3848781⟩,
  ⟨3563959,3848747⟩,
  ⟨3563921,3848714⟩,
  ⟨3563884,3848681⟩,
  ⟨3563847,3848647⟩,
  ⟨3563810,3848614⟩,
  ⟨3563773,3848581⟩,
  ⟨3563735,3848547⟩,
  ⟨3563698,3848514⟩,
  ⟨3563661,3848481⟩,
  ⟨3563624,3848447⟩,
  ⟨3563587,3848414⟩,
  ⟨3563550,3848381⟩,
  ⟨3563512,3848347⟩,
  ⟨3563475,3848314⟩,
  ⟨3563438,3848281⟩,
  ⟨3563401,3848248⟩,
  ⟨3563364,3848214⟩,
  ⟨3563326,3848181⟩,
  ⟨3563289,3848148⟩,
  ⟨3563252,3848114⟩,
  ⟨3563215,3848081⟩,
  ⟨3563178,3848048⟩,
  ⟨3563141,3848014⟩,
  ⟨3563103,3847981⟩,
  ⟨3563066,3847948⟩
]

theorem screenB599700Block14688_14720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14688 screenB599700Boundary14720 screenB599700Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14688 screenB599700Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14720_14752 : List CellEndpoint := [
  ⟨3563029,3847914⟩,
  ⟨3562992,3847881⟩,
  ⟨3562955,3847848⟩,
  ⟨3562918,3847815⟩,
  ⟨3562880,3847781⟩,
  ⟨3562843,3847748⟩,
  ⟨3562806,3847715⟩,
  ⟨3562769,3847681⟩,
  ⟨3562732,3847648⟩,
  ⟨3562695,3847615⟩,
  ⟨3562658,3847582⟩,
  ⟨3562620,3847548⟩,
  ⟨3562583,3847515⟩,
  ⟨3562546,3847482⟩,
  ⟨3562509,3847449⟩,
  ⟨3562472,3847415⟩,
  ⟨3562435,3847382⟩,
  ⟨3562398,3847349⟩,
  ⟨3562361,3847315⟩,
  ⟨3562323,3847282⟩,
  ⟨3562286,3847249⟩,
  ⟨3562249,3847216⟩,
  ⟨3562212,3847182⟩,
  ⟨3562175,3847149⟩,
  ⟨3562138,3847116⟩,
  ⟨3562101,3847083⟩,
  ⟨3562064,3847049⟩,
  ⟨3562027,3847016⟩,
  ⟨3561989,3846983⟩,
  ⟨3561952,3846950⟩,
  ⟨3561915,3846917⟩,
  ⟨3561878,3846883⟩
]

theorem screenB599700Block14720_14752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14720 screenB599700Boundary14752 screenB599700Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14720 screenB599700Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14752_14784 : List CellEndpoint := [
  ⟨3561841,3846850⟩,
  ⟨3561804,3846817⟩,
  ⟨3561767,3846784⟩,
  ⟨3561730,3846750⟩,
  ⟨3561693,3846717⟩,
  ⟨3561656,3846684⟩,
  ⟨3561619,3846651⟩,
  ⟨3561581,3846617⟩,
  ⟨3561544,3846584⟩,
  ⟨3561507,3846551⟩,
  ⟨3561470,3846518⟩,
  ⟨3561433,3846485⟩,
  ⟨3561396,3846451⟩,
  ⟨3561359,3846418⟩,
  ⟨3561322,3846385⟩,
  ⟨3561285,3846352⟩,
  ⟨3561248,3846319⟩,
  ⟨3561211,3846285⟩,
  ⟨3561174,3846252⟩,
  ⟨3561137,3846219⟩,
  ⟨3561100,3846186⟩,
  ⟨3561063,3846153⟩,
  ⟨3561025,3846119⟩,
  ⟨3560988,3846086⟩,
  ⟨3560951,3846053⟩,
  ⟨3560914,3846020⟩,
  ⟨3560877,3845987⟩,
  ⟨3560840,3845954⟩,
  ⟨3560803,3845920⟩,
  ⟨3560766,3845887⟩,
  ⟨3560729,3845854⟩,
  ⟨3560692,3845821⟩
]

theorem screenB599700Block14752_14784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14752 screenB599700Boundary14784 screenB599700Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14752 screenB599700Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14784_14816 : List CellEndpoint := [
  ⟨3560655,3845788⟩,
  ⟨3560618,3845755⟩,
  ⟨3560581,3845721⟩,
  ⟨3560544,3845688⟩,
  ⟨3560507,3845655⟩,
  ⟨3560470,3845622⟩,
  ⟨3560433,3845589⟩,
  ⟨3560396,3845556⟩,
  ⟨3560359,3845522⟩,
  ⟨3560322,3845489⟩,
  ⟨3560285,3845456⟩,
  ⟨3560248,3845423⟩,
  ⟨3560211,3845390⟩,
  ⟨3560174,3845357⟩,
  ⟨3560137,3845324⟩,
  ⟨3560100,3845290⟩,
  ⟨3560063,3845257⟩,
  ⟨3560026,3845224⟩,
  ⟨3559989,3845191⟩,
  ⟨3559952,3845158⟩,
  ⟨3559915,3845125⟩,
  ⟨3559878,3845092⟩,
  ⟨3559841,3845059⟩,
  ⟨3559804,3845025⟩,
  ⟨3559767,3844992⟩,
  ⟨3559730,3844959⟩,
  ⟨3559693,3844926⟩,
  ⟨3559656,3844893⟩,
  ⟨3559619,3844860⟩,
  ⟨3559582,3844827⟩,
  ⟨3559545,3844794⟩,
  ⟨3559508,3844760⟩
]

theorem screenB599700Block14784_14816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14784 screenB599700Boundary14816 screenB599700Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14784 screenB599700Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14816_14848 : List CellEndpoint := [
  ⟨3559471,3844727⟩,
  ⟨3559434,3844694⟩,
  ⟨3559397,3844661⟩,
  ⟨3559360,3844628⟩,
  ⟨3559323,3844595⟩,
  ⟨3559286,3844562⟩,
  ⟨3559249,3844529⟩,
  ⟨3559212,3844496⟩,
  ⟨3559175,3844463⟩,
  ⟨3559138,3844430⟩,
  ⟨3559101,3844396⟩,
  ⟨3559064,3844363⟩,
  ⟨3559027,3844330⟩,
  ⟨3558991,3844297⟩,
  ⟨3558954,3844264⟩,
  ⟨3558917,3844231⟩,
  ⟨3558880,3844198⟩,
  ⟨3558843,3844165⟩,
  ⟨3558806,3844132⟩,
  ⟨3558769,3844099⟩,
  ⟨3558732,3844066⟩,
  ⟨3558695,3844033⟩,
  ⟨3558658,3844000⟩,
  ⟨3558621,3843967⟩,
  ⟨3558584,3843933⟩,
  ⟨3558547,3843900⟩,
  ⟨3558510,3843867⟩,
  ⟨3558473,3843834⟩,
  ⟨3558437,3843801⟩,
  ⟨3558400,3843768⟩,
  ⟨3558363,3843735⟩,
  ⟨3558326,3843702⟩
]

theorem screenB599700Block14816_14848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14816 screenB599700Boundary14848 screenB599700Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14816 screenB599700Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14848_14880 : List CellEndpoint := [
  ⟨3558289,3843669⟩,
  ⟨3558252,3843636⟩,
  ⟨3558215,3843603⟩,
  ⟨3558178,3843570⟩,
  ⟨3558141,3843537⟩,
  ⟨3558104,3843504⟩,
  ⟨3558067,3843471⟩,
  ⟨3558031,3843438⟩,
  ⟨3557994,3843405⟩,
  ⟨3557957,3843372⟩,
  ⟨3557920,3843339⟩,
  ⟨3557883,3843306⟩,
  ⟨3557846,3843273⟩,
  ⟨3557809,3843240⟩,
  ⟨3557772,3843207⟩,
  ⟨3557735,3843174⟩,
  ⟨3557699,3843141⟩,
  ⟨3557662,3843108⟩,
  ⟨3557625,3843075⟩,
  ⟨3557588,3843042⟩,
  ⟨3557551,3843009⟩,
  ⟨3557514,3842976⟩,
  ⟨3557477,3842943⟩,
  ⟨3557440,3842910⟩,
  ⟨3557404,3842877⟩,
  ⟨3557367,3842844⟩,
  ⟨3557330,3842811⟩,
  ⟨3557293,3842778⟩,
  ⟨3557256,3842745⟩,
  ⟨3557219,3842712⟩,
  ⟨3557182,3842679⟩,
  ⟨3557146,3842646⟩
]

theorem screenB599700Block14848_14880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14848 screenB599700Boundary14880 screenB599700Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14848 screenB599700Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14880_14912 : List CellEndpoint := [
  ⟨3557109,3842613⟩,
  ⟨3557072,3842580⟩,
  ⟨3557035,3842547⟩,
  ⟨3556998,3842514⟩,
  ⟨3556961,3842481⟩,
  ⟨3556925,3842448⟩,
  ⟨3556888,3842415⟩,
  ⟨3556851,3842382⟩,
  ⟨3556814,3842349⟩,
  ⟨3556777,3842316⟩,
  ⟨3556740,3842283⟩,
  ⟨3556704,3842250⟩,
  ⟨3556667,3842217⟩,
  ⟨3556630,3842184⟩,
  ⟨3556593,3842151⟩,
  ⟨3556556,3842118⟩,
  ⟨3556519,3842085⟩,
  ⟨3556483,3842052⟩,
  ⟨3556446,3842020⟩,
  ⟨3556409,3841987⟩,
  ⟨3556372,3841954⟩,
  ⟨3556335,3841921⟩,
  ⟨3556299,3841888⟩,
  ⟨3556262,3841855⟩,
  ⟨3556225,3841822⟩,
  ⟨3556188,3841789⟩,
  ⟨3556151,3841756⟩,
  ⟨3556115,3841723⟩,
  ⟨3556078,3841690⟩,
  ⟨3556041,3841657⟩,
  ⟨3556004,3841624⟩,
  ⟨3555967,3841591⟩
]

theorem screenB599700Block14880_14912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14880 screenB599700Boundary14912 screenB599700Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14880 screenB599700Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14912_14944 : List CellEndpoint := [
  ⟨3555931,3841559⟩,
  ⟨3555894,3841526⟩,
  ⟨3555857,3841493⟩,
  ⟨3555820,3841460⟩,
  ⟨3555783,3841427⟩,
  ⟨3555747,3841394⟩,
  ⟨3555710,3841361⟩,
  ⟨3555673,3841328⟩,
  ⟨3555636,3841295⟩,
  ⟨3555600,3841262⟩,
  ⟨3555563,3841229⟩,
  ⟨3555526,3841197⟩,
  ⟨3555489,3841164⟩,
  ⟨3555453,3841131⟩,
  ⟨3555416,3841098⟩,
  ⟨3555379,3841065⟩,
  ⟨3555342,3841032⟩,
  ⟨3555306,3840999⟩,
  ⟨3555269,3840966⟩,
  ⟨3555232,3840934⟩,
  ⟨3555195,3840901⟩,
  ⟨3555159,3840868⟩,
  ⟨3555122,3840835⟩,
  ⟨3555085,3840802⟩,
  ⟨3555048,3840769⟩,
  ⟨3555012,3840736⟩,
  ⟨3554975,3840703⟩,
  ⟨3554938,3840671⟩,
  ⟨3554901,3840638⟩,
  ⟨3554865,3840605⟩,
  ⟨3554828,3840572⟩,
  ⟨3554791,3840539⟩
]

theorem screenB599700Block14912_14944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14912 screenB599700Boundary14944 screenB599700Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14912 screenB599700Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14944_14976 : List CellEndpoint := [
  ⟨3554754,3840506⟩,
  ⟨3554718,3840473⟩,
  ⟨3554681,3840441⟩,
  ⟨3554644,3840408⟩,
  ⟨3554608,3840375⟩,
  ⟨3554571,3840342⟩,
  ⟨3554534,3840309⟩,
  ⟨3554497,3840276⟩,
  ⟨3554461,3840244⟩,
  ⟨3554424,3840211⟩,
  ⟨3554387,3840178⟩,
  ⟨3554351,3840145⟩,
  ⟨3554314,3840112⟩,
  ⟨3554277,3840079⟩,
  ⟨3554241,3840047⟩,
  ⟨3554204,3840014⟩,
  ⟨3554167,3839981⟩,
  ⟨3554130,3839948⟩,
  ⟨3554094,3839915⟩,
  ⟨3554057,3839882⟩,
  ⟨3554020,3839850⟩,
  ⟨3553984,3839817⟩,
  ⟨3553947,3839784⟩,
  ⟨3553910,3839751⟩,
  ⟨3553874,3839718⟩,
  ⟨3553837,3839686⟩,
  ⟨3553800,3839653⟩,
  ⟨3553764,3839620⟩,
  ⟨3553727,3839587⟩,
  ⟨3553690,3839554⟩,
  ⟨3553654,3839522⟩,
  ⟨3553617,3839489⟩
]

theorem screenB599700Block14944_14976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14944 screenB599700Boundary14976 screenB599700Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14944 screenB599700Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14976_15008 : List CellEndpoint := [
  ⟨3553580,3839456⟩,
  ⟨3553544,3839423⟩,
  ⟨3553507,3839390⟩,
  ⟨3553470,3839358⟩,
  ⟨3553434,3839325⟩,
  ⟨3553397,3839292⟩,
  ⟨3553360,3839259⟩,
  ⟨3553324,3839227⟩,
  ⟨3553287,3839194⟩,
  ⟨3553250,3839161⟩,
  ⟨3553214,3839128⟩,
  ⟨3553177,3839095⟩,
  ⟨3553141,3839063⟩,
  ⟨3553104,3839030⟩,
  ⟨3553067,3838997⟩,
  ⟨3553031,3838964⟩,
  ⟨3552994,3838932⟩,
  ⟨3552957,3838899⟩,
  ⟨3552921,3838866⟩,
  ⟨3552884,3838833⟩,
  ⟨3552847,3838801⟩,
  ⟨3552811,3838768⟩,
  ⟨3552774,3838735⟩,
  ⟨3552738,3838702⟩,
  ⟨3552701,3838670⟩,
  ⟨3552664,3838637⟩,
  ⟨3552628,3838604⟩,
  ⟨3552591,3838571⟩,
  ⟨3552555,3838539⟩,
  ⟨3552518,3838506⟩,
  ⟨3552481,3838473⟩,
  ⟨3552445,3838440⟩
]

theorem screenB599700Block14976_15008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14976 screenB599700Boundary15008 screenB599700Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14976 screenB599700Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15008_15040 : List CellEndpoint := [
  ⟨3552408,3838408⟩,
  ⟨3552372,3838375⟩,
  ⟨3552335,3838342⟩,
  ⟨3552298,3838310⟩,
  ⟨3552262,3838277⟩,
  ⟨3552225,3838244⟩,
  ⟨3552189,3838211⟩,
  ⟨3552152,3838179⟩,
  ⟨3552115,3838146⟩,
  ⟨3552079,3838113⟩,
  ⟨3552042,3838081⟩,
  ⟨3552006,3838048⟩,
  ⟨3551969,3838015⟩,
  ⟨3551932,3837982⟩,
  ⟨3551896,3837950⟩,
  ⟨3551859,3837917⟩,
  ⟨3551823,3837884⟩,
  ⟨3551786,3837852⟩,
  ⟨3551750,3837819⟩,
  ⟨3551713,3837786⟩,
  ⟨3551676,3837754⟩,
  ⟨3551640,3837721⟩,
  ⟨3551603,3837688⟩,
  ⟨3551567,3837655⟩,
  ⟨3551530,3837623⟩,
  ⟨3551494,3837590⟩,
  ⟨3551457,3837557⟩,
  ⟨3551421,3837525⟩,
  ⟨3551384,3837492⟩,
  ⟨3551347,3837459⟩,
  ⟨3551311,3837427⟩,
  ⟨3551274,3837394⟩
]

theorem screenB599700Block15008_15040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15008 screenB599700Boundary15040 screenB599700Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15008 screenB599700Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15040_15072 : List CellEndpoint := [
  ⟨3551238,3837361⟩,
  ⟨3551201,3837329⟩,
  ⟨3551165,3837296⟩,
  ⟨3551128,3837263⟩,
  ⟨3551092,3837231⟩,
  ⟨3551055,3837198⟩,
  ⟨3551019,3837165⟩,
  ⟨3550982,3837133⟩,
  ⟨3550946,3837100⟩,
  ⟨3550909,3837067⟩,
  ⟨3550873,3837035⟩,
  ⟨3550836,3837002⟩,
  ⟨3550799,3836970⟩,
  ⟨3550763,3836937⟩,
  ⟨3550726,3836904⟩,
  ⟨3550690,3836872⟩,
  ⟨3550653,3836839⟩,
  ⟨3550617,3836806⟩,
  ⟨3550580,3836774⟩,
  ⟨3550544,3836741⟩,
  ⟨3550507,3836708⟩,
  ⟨3550471,3836676⟩,
  ⟨3550434,3836643⟩,
  ⟨3550398,3836611⟩,
  ⟨3550361,3836578⟩,
  ⟨3550325,3836545⟩,
  ⟨3550288,3836513⟩,
  ⟨3550252,3836480⟩,
  ⟨3550215,3836447⟩,
  ⟨3550179,3836415⟩,
  ⟨3550142,3836382⟩,
  ⟨3550106,3836350⟩
]

theorem screenB599700Block15040_15072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15040 screenB599700Boundary15072 screenB599700Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15040 screenB599700Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15072_15104 : List CellEndpoint := [
  ⟨3550069,3836317⟩,
  ⟨3550033,3836284⟩,
  ⟨3549996,3836252⟩,
  ⟨3549960,3836219⟩,
  ⟨3549923,3836187⟩,
  ⟨3549887,3836154⟩,
  ⟨3549851,3836121⟩,
  ⟨3549814,3836089⟩,
  ⟨3549778,3836056⟩,
  ⟨3549741,3836024⟩,
  ⟨3549705,3835991⟩,
  ⟨3549668,3835958⟩,
  ⟨3549632,3835926⟩,
  ⟨3549595,3835893⟩,
  ⟨3549559,3835861⟩,
  ⟨3549522,3835828⟩,
  ⟨3549486,3835796⟩,
  ⟨3549449,3835763⟩,
  ⟨3549413,3835730⟩,
  ⟨3549377,3835698⟩,
  ⟨3549340,3835665⟩,
  ⟨3549304,3835633⟩,
  ⟨3549267,3835600⟩,
  ⟨3549231,3835568⟩,
  ⟨3549194,3835535⟩,
  ⟨3549158,3835503⟩,
  ⟨3549122,3835470⟩,
  ⟨3549085,3835437⟩,
  ⟨3549049,3835405⟩,
  ⟨3549012,3835372⟩,
  ⟨3548976,3835340⟩,
  ⟨3548939,3835307⟩
]

theorem screenB599700Block15072_15104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15072 screenB599700Boundary15104 screenB599700Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15072 screenB599700Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15104_15136 : List CellEndpoint := [
  ⟨3548903,3835275⟩,
  ⟨3548867,3835242⟩,
  ⟨3548830,3835210⟩,
  ⟨3548794,3835177⟩,
  ⟨3548757,3835144⟩,
  ⟨3548721,3835112⟩,
  ⟨3548684,3835079⟩,
  ⟨3548648,3835047⟩,
  ⟨3548612,3835014⟩,
  ⟨3548575,3834982⟩,
  ⟨3548539,3834949⟩,
  ⟨3548502,3834917⟩,
  ⟨3548466,3834884⟩,
  ⟨3548430,3834852⟩,
  ⟨3548393,3834819⟩,
  ⟨3548357,3834787⟩,
  ⟨3548321,3834754⟩,
  ⟨3548284,3834722⟩,
  ⟨3548248,3834689⟩,
  ⟨3548211,3834657⟩,
  ⟨3548175,3834624⟩,
  ⟨3548139,3834592⟩,
  ⟨3548102,3834559⟩,
  ⟨3548066,3834527⟩,
  ⟨3548029,3834494⟩,
  ⟨3547993,3834462⟩,
  ⟨3547957,3834429⟩,
  ⟨3547920,3834397⟩,
  ⟨3547884,3834364⟩,
  ⟨3547848,3834332⟩,
  ⟨3547811,3834299⟩,
  ⟨3547775,3834267⟩
]

theorem screenB599700Block15104_15136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15104 screenB599700Boundary15136 screenB599700Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15104 screenB599700Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15136_15168 : List CellEndpoint := [
  ⟨3547739,3834234⟩,
  ⟨3547702,3834202⟩,
  ⟨3547666,3834169⟩,
  ⟨3547630,3834137⟩,
  ⟨3547593,3834104⟩,
  ⟨3547557,3834072⟩,
  ⟨3547520,3834039⟩,
  ⟨3547484,3834007⟩,
  ⟨3547448,3833974⟩,
  ⟨3547411,3833942⟩,
  ⟨3547375,3833909⟩,
  ⟨3547339,3833877⟩,
  ⟨3547302,3833845⟩,
  ⟨3547266,3833812⟩,
  ⟨3547230,3833780⟩,
  ⟨3547193,3833747⟩,
  ⟨3547157,3833715⟩,
  ⟨3547121,3833682⟩,
  ⟨3547084,3833650⟩,
  ⟨3547048,3833617⟩,
  ⟨3547012,3833585⟩,
  ⟨3546975,3833552⟩,
  ⟨3546939,3833520⟩,
  ⟨3546903,3833488⟩,
  ⟨3546866,3833455⟩,
  ⟨3546830,3833423⟩,
  ⟨3546794,3833390⟩,
  ⟨3546758,3833358⟩,
  ⟨3546721,3833325⟩,
  ⟨3546685,3833293⟩,
  ⟨3546649,3833261⟩,
  ⟨3546612,3833228⟩
]

theorem screenB599700Block15136_15168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15136 screenB599700Boundary15168 screenB599700Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15136 screenB599700Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15168_15200 : List CellEndpoint := [
  ⟨3546576,3833196⟩,
  ⟨3546540,3833163⟩,
  ⟨3546503,3833131⟩,
  ⟨3546467,3833098⟩,
  ⟨3546431,3833066⟩,
  ⟨3546395,3833034⟩,
  ⟨3546358,3833001⟩,
  ⟨3546322,3832969⟩,
  ⟨3546286,3832936⟩,
  ⟨3546249,3832904⟩,
  ⟨3546213,3832872⟩,
  ⟨3546177,3832839⟩,
  ⟨3546140,3832807⟩,
  ⟨3546104,3832774⟩,
  ⟨3546068,3832742⟩,
  ⟨3546032,3832710⟩,
  ⟨3545995,3832677⟩,
  ⟨3545959,3832645⟩,
  ⟨3545923,3832612⟩,
  ⟨3545887,3832580⟩,
  ⟨3545850,3832548⟩,
  ⟨3545814,3832515⟩,
  ⟨3545778,3832483⟩,
  ⟨3545741,3832451⟩,
  ⟨3545705,3832418⟩,
  ⟨3545669,3832386⟩,
  ⟨3545633,3832353⟩,
  ⟨3545596,3832321⟩,
  ⟨3545560,3832289⟩,
  ⟨3545524,3832256⟩,
  ⟨3545488,3832224⟩,
  ⟨3545451,3832192⟩
]

theorem screenB599700Block15168_15200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15168 screenB599700Boundary15200 screenB599700Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15168 screenB599700Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15200_15232 : List CellEndpoint := [
  ⟨3545415,3832159⟩,
  ⟨3545379,3832127⟩,
  ⟨3545343,3832094⟩,
  ⟨3545306,3832062⟩,
  ⟨3545270,3832030⟩,
  ⟨3545234,3831997⟩,
  ⟨3545198,3831965⟩,
  ⟨3545162,3831933⟩,
  ⟨3545125,3831900⟩,
  ⟨3545089,3831868⟩,
  ⟨3545053,3831836⟩,
  ⟨3545017,3831803⟩,
  ⟨3544980,3831771⟩,
  ⟨3544944,3831739⟩,
  ⟨3544908,3831706⟩,
  ⟨3544872,3831674⟩,
  ⟨3544836,3831642⟩,
  ⟨3544799,3831609⟩,
  ⟨3544763,3831577⟩,
  ⟨3544727,3831545⟩,
  ⟨3544691,3831512⟩,
  ⟨3544655,3831480⟩,
  ⟨3544618,3831448⟩,
  ⟨3544582,3831415⟩,
  ⟨3544546,3831383⟩,
  ⟨3544510,3831351⟩,
  ⟨3544474,3831318⟩,
  ⟨3544437,3831286⟩,
  ⟨3544401,3831254⟩,
  ⟨3544365,3831221⟩,
  ⟨3544329,3831189⟩,
  ⟨3544293,3831157⟩
]

theorem screenB599700Block15200_15232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15200 screenB599700Boundary15232 screenB599700Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15200 screenB599700Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15232_15264 : List CellEndpoint := [
  ⟨3544256,3831125⟩,
  ⟨3544220,3831092⟩,
  ⟨3544184,3831060⟩,
  ⟨3544148,3831028⟩,
  ⟨3544112,3830995⟩,
  ⟨3544076,3830963⟩,
  ⟨3544039,3830931⟩,
  ⟨3544003,3830899⟩,
  ⟨3543967,3830866⟩,
  ⟨3543931,3830834⟩,
  ⟨3543895,3830802⟩,
  ⟨3543859,3830769⟩,
  ⟨3543822,3830737⟩,
  ⟨3543786,3830705⟩,
  ⟨3543750,3830673⟩,
  ⟨3543714,3830640⟩,
  ⟨3543678,3830608⟩,
  ⟨3543642,3830576⟩,
  ⟨3543605,3830543⟩,
  ⟨3543569,3830511⟩,
  ⟨3543533,3830479⟩,
  ⟨3543497,3830447⟩,
  ⟨3543461,3830414⟩,
  ⟨3543425,3830382⟩,
  ⟨3543389,3830350⟩,
  ⟨3543352,3830318⟩,
  ⟨3543316,3830285⟩,
  ⟨3543280,3830253⟩,
  ⟨3543244,3830221⟩,
  ⟨3543208,3830189⟩,
  ⟨3543172,3830156⟩,
  ⟨3543136,3830124⟩
]

theorem screenB599700Block15232_15264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15232 screenB599700Boundary15264 screenB599700Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15232 screenB599700Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15264_15296 : List CellEndpoint := [
  ⟨3543100,3830092⟩,
  ⟨3543063,3830060⟩,
  ⟨3543027,3830027⟩,
  ⟨3542991,3829995⟩,
  ⟨3542955,3829963⟩,
  ⟨3542919,3829931⟩,
  ⟨3542883,3829898⟩,
  ⟨3542847,3829866⟩,
  ⟨3542811,3829834⟩,
  ⟨3542775,3829802⟩,
  ⟨3542738,3829770⟩,
  ⟨3542702,3829737⟩,
  ⟨3542666,3829705⟩,
  ⟨3542630,3829673⟩,
  ⟨3542594,3829641⟩,
  ⟨3542558,3829608⟩,
  ⟨3542522,3829576⟩,
  ⟨3542486,3829544⟩,
  ⟨3542450,3829512⟩,
  ⟨3542414,3829480⟩,
  ⟨3542378,3829447⟩,
  ⟨3542341,3829415⟩,
  ⟨3542305,3829383⟩,
  ⟨3542269,3829351⟩,
  ⟨3542233,3829319⟩,
  ⟨3542197,3829286⟩,
  ⟨3542161,3829254⟩,
  ⟨3542125,3829222⟩,
  ⟨3542089,3829190⟩,
  ⟨3542053,3829158⟩,
  ⟨3542017,3829125⟩,
  ⟨3541981,3829093⟩
]

theorem screenB599700Block15264_15296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15264 screenB599700Boundary15296 screenB599700Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15264 screenB599700Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15296_15328 : List CellEndpoint := [
  ⟨3541945,3829061⟩,
  ⟨3541909,3829029⟩,
  ⟨3541873,3828997⟩,
  ⟨3541836,3828965⟩,
  ⟨3541800,3828932⟩,
  ⟨3541764,3828900⟩,
  ⟨3541728,3828868⟩,
  ⟨3541692,3828836⟩,
  ⟨3541656,3828804⟩,
  ⟨3541620,3828772⟩,
  ⟨3541584,3828739⟩,
  ⟨3541548,3828707⟩,
  ⟨3541512,3828675⟩,
  ⟨3541476,3828643⟩,
  ⟨3541440,3828611⟩,
  ⟨3541404,3828579⟩,
  ⟨3541368,3828546⟩,
  ⟨3541332,3828514⟩,
  ⟨3541296,3828482⟩,
  ⟨3541260,3828450⟩,
  ⟨3541224,3828418⟩,
  ⟨3541188,3828386⟩,
  ⟨3541152,3828354⟩,
  ⟨3541116,3828321⟩,
  ⟨3541080,3828289⟩,
  ⟨3541044,3828257⟩,
  ⟨3541008,3828225⟩,
  ⟨3540972,3828193⟩,
  ⟨3540936,3828161⟩,
  ⟨3540900,3828129⟩,
  ⟨3540864,3828096⟩,
  ⟨3540828,3828064⟩
]

theorem screenB599700Block15296_15328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15296 screenB599700Boundary15328 screenB599700Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15296 screenB599700Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15328_15360 : List CellEndpoint := [
  ⟨3540792,3828032⟩,
  ⟨3540756,3828000⟩,
  ⟨3540720,3827968⟩,
  ⟨3540684,3827936⟩,
  ⟨3540648,3827904⟩,
  ⟨3540612,3827872⟩,
  ⟨3540576,3827840⟩,
  ⟨3540540,3827807⟩,
  ⟨3540504,3827775⟩,
  ⟨3540468,3827743⟩,
  ⟨3540432,3827711⟩,
  ⟨3540396,3827679⟩,
  ⟨3540360,3827647⟩,
  ⟨3540324,3827615⟩,
  ⟨3540288,3827583⟩,
  ⟨3540252,3827551⟩,
  ⟨3540216,3827518⟩,
  ⟨3540180,3827486⟩,
  ⟨3540144,3827454⟩,
  ⟨3540108,3827422⟩,
  ⟨3540072,3827390⟩,
  ⟨3540036,3827358⟩,
  ⟨3540000,3827326⟩,
  ⟨3539964,3827294⟩,
  ⟨3539928,3827262⟩,
  ⟨3539892,3827230⟩,
  ⟨3539856,3827198⟩,
  ⟨3539820,3827166⟩,
  ⟨3539784,3827134⟩,
  ⟨3539748,3827101⟩,
  ⟨3539712,3827069⟩,
  ⟨3539676,3827037⟩
]

theorem screenB599700Block15328_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15328 screenB599700Boundary15360 screenB599700Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15328 screenB599700Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14336_14400 : List CellEndpoint := screenB599700Rows14336_14368++screenB599700Rows14368_14400
theorem screenB599700Block14336_14400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary14400 screenB599700Rows14336_14400 :=
  screenB599700Block14336_14368.append screenB599700Block14368_14400

def screenB599700Rows14400_14464 : List CellEndpoint := screenB599700Rows14400_14432++screenB599700Rows14432_14464
theorem screenB599700Block14400_14464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14400 screenB599700Boundary14464 screenB599700Rows14400_14464 :=
  screenB599700Block14400_14432.append screenB599700Block14432_14464

def screenB599700Rows14336_14464 : List CellEndpoint := screenB599700Rows14336_14400++screenB599700Rows14400_14464
theorem screenB599700Block14336_14464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary14464 screenB599700Rows14336_14464 :=
  screenB599700Block14336_14400.append screenB599700Block14400_14464

def screenB599700Rows14464_14528 : List CellEndpoint := screenB599700Rows14464_14496++screenB599700Rows14496_14528
theorem screenB599700Block14464_14528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14464 screenB599700Boundary14528 screenB599700Rows14464_14528 :=
  screenB599700Block14464_14496.append screenB599700Block14496_14528

def screenB599700Rows14528_14592 : List CellEndpoint := screenB599700Rows14528_14560++screenB599700Rows14560_14592
theorem screenB599700Block14528_14592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14528 screenB599700Boundary14592 screenB599700Rows14528_14592 :=
  screenB599700Block14528_14560.append screenB599700Block14560_14592

def screenB599700Rows14464_14592 : List CellEndpoint := screenB599700Rows14464_14528++screenB599700Rows14528_14592
theorem screenB599700Block14464_14592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14464 screenB599700Boundary14592 screenB599700Rows14464_14592 :=
  screenB599700Block14464_14528.append screenB599700Block14528_14592

def screenB599700Rows14336_14592 : List CellEndpoint := screenB599700Rows14336_14464++screenB599700Rows14464_14592
theorem screenB599700Block14336_14592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary14592 screenB599700Rows14336_14592 :=
  screenB599700Block14336_14464.append screenB599700Block14464_14592

def screenB599700Rows14592_14656 : List CellEndpoint := screenB599700Rows14592_14624++screenB599700Rows14624_14656
theorem screenB599700Block14592_14656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14592 screenB599700Boundary14656 screenB599700Rows14592_14656 :=
  screenB599700Block14592_14624.append screenB599700Block14624_14656

def screenB599700Rows14656_14720 : List CellEndpoint := screenB599700Rows14656_14688++screenB599700Rows14688_14720
theorem screenB599700Block14656_14720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14656 screenB599700Boundary14720 screenB599700Rows14656_14720 :=
  screenB599700Block14656_14688.append screenB599700Block14688_14720

def screenB599700Rows14592_14720 : List CellEndpoint := screenB599700Rows14592_14656++screenB599700Rows14656_14720
theorem screenB599700Block14592_14720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14592 screenB599700Boundary14720 screenB599700Rows14592_14720 :=
  screenB599700Block14592_14656.append screenB599700Block14656_14720

def screenB599700Rows14720_14784 : List CellEndpoint := screenB599700Rows14720_14752++screenB599700Rows14752_14784
theorem screenB599700Block14720_14784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14720 screenB599700Boundary14784 screenB599700Rows14720_14784 :=
  screenB599700Block14720_14752.append screenB599700Block14752_14784

def screenB599700Rows14784_14848 : List CellEndpoint := screenB599700Rows14784_14816++screenB599700Rows14816_14848
theorem screenB599700Block14784_14848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14784 screenB599700Boundary14848 screenB599700Rows14784_14848 :=
  screenB599700Block14784_14816.append screenB599700Block14816_14848

def screenB599700Rows14720_14848 : List CellEndpoint := screenB599700Rows14720_14784++screenB599700Rows14784_14848
theorem screenB599700Block14720_14848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14720 screenB599700Boundary14848 screenB599700Rows14720_14848 :=
  screenB599700Block14720_14784.append screenB599700Block14784_14848

def screenB599700Rows14592_14848 : List CellEndpoint := screenB599700Rows14592_14720++screenB599700Rows14720_14848
theorem screenB599700Block14592_14848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14592 screenB599700Boundary14848 screenB599700Rows14592_14848 :=
  screenB599700Block14592_14720.append screenB599700Block14720_14848

def screenB599700Rows14336_14848 : List CellEndpoint := screenB599700Rows14336_14592++screenB599700Rows14592_14848
theorem screenB599700Block14336_14848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary14848 screenB599700Rows14336_14848 :=
  screenB599700Block14336_14592.append screenB599700Block14592_14848

def screenB599700Rows14848_14912 : List CellEndpoint := screenB599700Rows14848_14880++screenB599700Rows14880_14912
theorem screenB599700Block14848_14912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14848 screenB599700Boundary14912 screenB599700Rows14848_14912 :=
  screenB599700Block14848_14880.append screenB599700Block14880_14912

def screenB599700Rows14912_14976 : List CellEndpoint := screenB599700Rows14912_14944++screenB599700Rows14944_14976
theorem screenB599700Block14912_14976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14912 screenB599700Boundary14976 screenB599700Rows14912_14976 :=
  screenB599700Block14912_14944.append screenB599700Block14944_14976

def screenB599700Rows14848_14976 : List CellEndpoint := screenB599700Rows14848_14912++screenB599700Rows14912_14976
theorem screenB599700Block14848_14976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14848 screenB599700Boundary14976 screenB599700Rows14848_14976 :=
  screenB599700Block14848_14912.append screenB599700Block14912_14976

def screenB599700Rows14976_15040 : List CellEndpoint := screenB599700Rows14976_15008++screenB599700Rows15008_15040
theorem screenB599700Block14976_15040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14976 screenB599700Boundary15040 screenB599700Rows14976_15040 :=
  screenB599700Block14976_15008.append screenB599700Block15008_15040

def screenB599700Rows15040_15104 : List CellEndpoint := screenB599700Rows15040_15072++screenB599700Rows15072_15104
theorem screenB599700Block15040_15104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15040 screenB599700Boundary15104 screenB599700Rows15040_15104 :=
  screenB599700Block15040_15072.append screenB599700Block15072_15104

def screenB599700Rows14976_15104 : List CellEndpoint := screenB599700Rows14976_15040++screenB599700Rows15040_15104
theorem screenB599700Block14976_15104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14976 screenB599700Boundary15104 screenB599700Rows14976_15104 :=
  screenB599700Block14976_15040.append screenB599700Block15040_15104

def screenB599700Rows14848_15104 : List CellEndpoint := screenB599700Rows14848_14976++screenB599700Rows14976_15104
theorem screenB599700Block14848_15104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14848 screenB599700Boundary15104 screenB599700Rows14848_15104 :=
  screenB599700Block14848_14976.append screenB599700Block14976_15104

def screenB599700Rows15104_15168 : List CellEndpoint := screenB599700Rows15104_15136++screenB599700Rows15136_15168
theorem screenB599700Block15104_15168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15104 screenB599700Boundary15168 screenB599700Rows15104_15168 :=
  screenB599700Block15104_15136.append screenB599700Block15136_15168

def screenB599700Rows15168_15232 : List CellEndpoint := screenB599700Rows15168_15200++screenB599700Rows15200_15232
theorem screenB599700Block15168_15232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15168 screenB599700Boundary15232 screenB599700Rows15168_15232 :=
  screenB599700Block15168_15200.append screenB599700Block15200_15232

def screenB599700Rows15104_15232 : List CellEndpoint := screenB599700Rows15104_15168++screenB599700Rows15168_15232
theorem screenB599700Block15104_15232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15104 screenB599700Boundary15232 screenB599700Rows15104_15232 :=
  screenB599700Block15104_15168.append screenB599700Block15168_15232

def screenB599700Rows15232_15296 : List CellEndpoint := screenB599700Rows15232_15264++screenB599700Rows15264_15296
theorem screenB599700Block15232_15296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15232 screenB599700Boundary15296 screenB599700Rows15232_15296 :=
  screenB599700Block15232_15264.append screenB599700Block15264_15296

def screenB599700Rows15296_15360 : List CellEndpoint := screenB599700Rows15296_15328++screenB599700Rows15328_15360
theorem screenB599700Block15296_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15296 screenB599700Boundary15360 screenB599700Rows15296_15360 :=
  screenB599700Block15296_15328.append screenB599700Block15328_15360

def screenB599700Rows15232_15360 : List CellEndpoint := screenB599700Rows15232_15296++screenB599700Rows15296_15360
theorem screenB599700Block15232_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15232 screenB599700Boundary15360 screenB599700Rows15232_15360 :=
  screenB599700Block15232_15296.append screenB599700Block15296_15360

def screenB599700Rows15104_15360 : List CellEndpoint := screenB599700Rows15104_15232++screenB599700Rows15232_15360
theorem screenB599700Block15104_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15104 screenB599700Boundary15360 screenB599700Rows15104_15360 :=
  screenB599700Block15104_15232.append screenB599700Block15232_15360

def screenB599700Rows14848_15360 : List CellEndpoint := screenB599700Rows14848_15104++screenB599700Rows15104_15360
theorem screenB599700Block14848_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14848 screenB599700Boundary15360 screenB599700Rows14848_15360 :=
  screenB599700Block14848_15104.append screenB599700Block15104_15360

def screenB599700Rows14336_15360 : List CellEndpoint := screenB599700Rows14336_14848++screenB599700Rows14848_15360
theorem screenB599700Block14336_15360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary15360 screenB599700Rows14336_15360 :=
  screenB599700Block14336_14848.append screenB599700Block14848_15360

end V8.RealModel.ScreenGrid
