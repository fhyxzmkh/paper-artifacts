import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows11264_11296 : List CellEndpoint := [
  ⟨3202506,3511964⟩,
  ⟨3202453,3511917⟩,
  ⟨3202400,3511869⟩,
  ⟨3202347,3511822⟩,
  ⟨3202294,3511775⟩,
  ⟨3202241,3511728⟩,
  ⟨3202188,3511681⟩,
  ⟨3202135,3511634⟩,
  ⟨3202082,3511586⟩,
  ⟨3202029,3511539⟩,
  ⟨3201977,3511492⟩,
  ⟨3201924,3511445⟩,
  ⟨3201871,3511398⟩,
  ⟨3201818,3511351⟩,
  ⟨3201765,3511304⟩,
  ⟨3201712,3511256⟩,
  ⟨3201659,3511209⟩,
  ⟨3201606,3511162⟩,
  ⟨3201553,3511115⟩,
  ⟨3201500,3511068⟩,
  ⟨3201447,3511021⟩,
  ⟨3201394,3510974⟩,
  ⟨3201341,3510927⟩,
  ⟨3201288,3510879⟩,
  ⟨3201235,3510832⟩,
  ⟨3201182,3510785⟩,
  ⟨3201129,3510738⟩,
  ⟨3201076,3510691⟩,
  ⟨3201024,3510644⟩,
  ⟨3200971,3510597⟩,
  ⟨3200918,3510550⟩,
  ⟨3200865,3510503⟩
]

theorem screenA104000Block11264_11296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary11296 screenA104000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11264 screenA104000Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11296_11328 : List CellEndpoint := [
  ⟨3200812,3510456⟩,
  ⟨3200759,3510409⟩,
  ⟨3200706,3510361⟩,
  ⟨3200653,3510314⟩,
  ⟨3200600,3510267⟩,
  ⟨3200547,3510220⟩,
  ⟨3200495,3510173⟩,
  ⟨3200442,3510126⟩,
  ⟨3200389,3510079⟩,
  ⟨3200336,3510032⟩,
  ⟨3200283,3509985⟩,
  ⟨3200230,3509938⟩,
  ⟨3200177,3509891⟩,
  ⟨3200125,3509844⟩,
  ⟨3200072,3509797⟩,
  ⟨3200019,3509750⟩,
  ⟨3199966,3509703⟩,
  ⟨3199913,3509656⟩,
  ⟨3199860,3509609⟩,
  ⟨3199807,3509562⟩,
  ⟨3199755,3509515⟩,
  ⟨3199702,3509468⟩,
  ⟨3199649,3509421⟩,
  ⟨3199596,3509374⟩,
  ⟨3199543,3509327⟩,
  ⟨3199491,3509280⟩,
  ⟨3199438,3509233⟩,
  ⟨3199385,3509186⟩,
  ⟨3199332,3509139⟩,
  ⟨3199279,3509092⟩,
  ⟨3199226,3509045⟩,
  ⟨3199174,3508998⟩
]

theorem screenA104000Block11296_11328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11296 screenA104000Boundary11328 screenA104000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11296 screenA104000Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11328_11360 : List CellEndpoint := [
  ⟨3199121,3508951⟩,
  ⟨3199068,3508904⟩,
  ⟨3199015,3508857⟩,
  ⟨3198963,3508810⟩,
  ⟨3198910,3508763⟩,
  ⟨3198857,3508716⟩,
  ⟨3198804,3508669⟩,
  ⟨3198751,3508623⟩,
  ⟨3198699,3508576⟩,
  ⟨3198646,3508529⟩,
  ⟨3198593,3508482⟩,
  ⟨3198540,3508435⟩,
  ⟨3198488,3508388⟩,
  ⟨3198435,3508341⟩,
  ⟨3198382,3508294⟩,
  ⟨3198330,3508247⟩,
  ⟨3198277,3508200⟩,
  ⟨3198224,3508153⟩,
  ⟨3198171,3508106⟩,
  ⟨3198119,3508060⟩,
  ⟨3198066,3508013⟩,
  ⟨3198013,3507966⟩,
  ⟨3197960,3507919⟩,
  ⟨3197908,3507872⟩,
  ⟨3197855,3507825⟩,
  ⟨3197802,3507778⟩,
  ⟨3197750,3507731⟩,
  ⟨3197697,3507685⟩,
  ⟨3197644,3507638⟩,
  ⟨3197592,3507591⟩,
  ⟨3197539,3507544⟩,
  ⟨3197486,3507497⟩
]

theorem screenA104000Block11328_11360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11328 screenA104000Boundary11360 screenA104000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11328 screenA104000Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11360_11392 : List CellEndpoint := [
  ⟨3197434,3507450⟩,
  ⟨3197381,3507403⟩,
  ⟨3197328,3507357⟩,
  ⟨3197276,3507310⟩,
  ⟨3197223,3507263⟩,
  ⟨3197170,3507216⟩,
  ⟨3197118,3507169⟩,
  ⟨3197065,3507122⟩,
  ⟨3197012,3507076⟩,
  ⟨3196960,3507029⟩,
  ⟨3196907,3506982⟩,
  ⟨3196854,3506935⟩,
  ⟨3196802,3506888⟩,
  ⟨3196749,3506842⟩,
  ⟨3196696,3506795⟩,
  ⟨3196644,3506748⟩,
  ⟨3196591,3506701⟩,
  ⟨3196539,3506654⟩,
  ⟨3196486,3506608⟩,
  ⟨3196433,3506561⟩,
  ⟨3196381,3506514⟩,
  ⟨3196328,3506467⟩,
  ⟨3196276,3506421⟩,
  ⟨3196223,3506374⟩,
  ⟨3196170,3506327⟩,
  ⟨3196118,3506280⟩,
  ⟨3196065,3506234⟩,
  ⟨3196013,3506187⟩,
  ⟨3195960,3506140⟩,
  ⟨3195907,3506093⟩,
  ⟨3195855,3506047⟩,
  ⟨3195802,3506000⟩
]

theorem screenA104000Block11360_11392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11360 screenA104000Boundary11392 screenA104000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11360 screenA104000Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11392_11424 : List CellEndpoint := [
  ⟨3195750,3505953⟩,
  ⟨3195697,3505906⟩,
  ⟨3195645,3505860⟩,
  ⟨3195592,3505813⟩,
  ⟨3195539,3505766⟩,
  ⟨3195487,3505720⟩,
  ⟨3195434,3505673⟩,
  ⟨3195382,3505626⟩,
  ⟨3195329,3505579⟩,
  ⟨3195277,3505533⟩,
  ⟨3195224,3505486⟩,
  ⟨3195172,3505439⟩,
  ⟨3195119,3505393⟩,
  ⟨3195067,3505346⟩,
  ⟨3195014,3505299⟩,
  ⟨3194962,3505253⟩,
  ⟨3194909,3505206⟩,
  ⟨3194857,3505159⟩,
  ⟨3194804,3505113⟩,
  ⟨3194752,3505066⟩,
  ⟨3194699,3505019⟩,
  ⟨3194647,3504973⟩,
  ⟨3194594,3504926⟩,
  ⟨3194542,3504879⟩,
  ⟨3194489,3504833⟩,
  ⟨3194437,3504786⟩,
  ⟨3194384,3504739⟩,
  ⟨3194332,3504693⟩,
  ⟨3194279,3504646⟩,
  ⟨3194227,3504599⟩,
  ⟨3194174,3504553⟩,
  ⟨3194122,3504506⟩
]

theorem screenA104000Block11392_11424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11392 screenA104000Boundary11424 screenA104000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11392 screenA104000Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11424_11456 : List CellEndpoint := [
  ⟨3194069,3504460⟩,
  ⟨3194017,3504413⟩,
  ⟨3193964,3504366⟩,
  ⟨3193912,3504320⟩,
  ⟨3193860,3504273⟩,
  ⟨3193807,3504227⟩,
  ⟨3193755,3504180⟩,
  ⟨3193702,3504133⟩,
  ⟨3193650,3504087⟩,
  ⟨3193597,3504040⟩,
  ⟨3193545,3503994⟩,
  ⟨3193493,3503947⟩,
  ⟨3193440,3503900⟩,
  ⟨3193388,3503854⟩,
  ⟨3193335,3503807⟩,
  ⟨3193283,3503761⟩,
  ⟨3193231,3503714⟩,
  ⟨3193178,3503668⟩,
  ⟨3193126,3503621⟩,
  ⟨3193073,3503575⟩,
  ⟨3193021,3503528⟩,
  ⟨3192969,3503481⟩,
  ⟨3192916,3503435⟩,
  ⟨3192864,3503388⟩,
  ⟨3192811,3503342⟩,
  ⟨3192759,3503295⟩,
  ⟨3192707,3503249⟩,
  ⟨3192654,3503202⟩,
  ⟨3192602,3503156⟩,
  ⟨3192550,3503109⟩,
  ⟨3192497,3503063⟩,
  ⟨3192445,3503016⟩
]

theorem screenA104000Block11424_11456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11424 screenA104000Boundary11456 screenA104000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11424 screenA104000Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11456_11488 : List CellEndpoint := [
  ⟨3192393,3502970⟩,
  ⟨3192340,3502923⟩,
  ⟨3192288,3502877⟩,
  ⟨3192236,3502830⟩,
  ⟨3192183,3502784⟩,
  ⟨3192131,3502737⟩,
  ⟨3192079,3502691⟩,
  ⟨3192026,3502644⟩,
  ⟨3191974,3502598⟩,
  ⟨3191922,3502551⟩,
  ⟨3191869,3502505⟩,
  ⟨3191817,3502458⟩,
  ⟨3191765,3502412⟩,
  ⟨3191712,3502365⟩,
  ⟨3191660,3502319⟩,
  ⟨3191608,3502273⟩,
  ⟨3191555,3502226⟩,
  ⟨3191503,3502180⟩,
  ⟨3191451,3502133⟩,
  ⟨3191399,3502087⟩,
  ⟨3191346,3502040⟩,
  ⟨3191294,3501994⟩,
  ⟨3191242,3501948⟩,
  ⟨3191190,3501901⟩,
  ⟨3191137,3501855⟩,
  ⟨3191085,3501808⟩,
  ⟨3191033,3501762⟩,
  ⟨3190980,3501715⟩,
  ⟨3190928,3501669⟩,
  ⟨3190876,3501623⟩,
  ⟨3190824,3501576⟩,
  ⟨3190771,3501530⟩
]

theorem screenA104000Block11456_11488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11456 screenA104000Boundary11488 screenA104000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11456 screenA104000Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11488_11520 : List CellEndpoint := [
  ⟨3190719,3501483⟩,
  ⟨3190667,3501437⟩,
  ⟨3190615,3501391⟩,
  ⟨3190563,3501344⟩,
  ⟨3190510,3501298⟩,
  ⟨3190458,3501252⟩,
  ⟨3190406,3501205⟩,
  ⟨3190354,3501159⟩,
  ⟨3190301,3501112⟩,
  ⟨3190249,3501066⟩,
  ⟨3190197,3501020⟩,
  ⟨3190145,3500973⟩,
  ⟨3190093,3500927⟩,
  ⟨3190040,3500881⟩,
  ⟨3189988,3500834⟩,
  ⟨3189936,3500788⟩,
  ⟨3189884,3500742⟩,
  ⟨3189832,3500695⟩,
  ⟨3189779,3500649⟩,
  ⟨3189727,3500603⟩,
  ⟨3189675,3500556⟩,
  ⟨3189623,3500510⟩,
  ⟨3189571,3500464⟩,
  ⟨3189519,3500417⟩,
  ⟨3189466,3500371⟩,
  ⟨3189414,3500325⟩,
  ⟨3189362,3500278⟩,
  ⟨3189310,3500232⟩,
  ⟨3189258,3500186⟩,
  ⟨3189206,3500140⟩,
  ⟨3189154,3500093⟩,
  ⟨3189101,3500047⟩
]

theorem screenA104000Block11488_11520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11488 screenA104000Boundary11520 screenA104000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11488 screenA104000Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11520_11552 : List CellEndpoint := [
  ⟨3189049,3500001⟩,
  ⟨3188997,3499954⟩,
  ⟨3188945,3499908⟩,
  ⟨3188893,3499862⟩,
  ⟨3188841,3499816⟩,
  ⟨3188789,3499769⟩,
  ⟨3188737,3499723⟩,
  ⟨3188684,3499677⟩,
  ⟨3188632,3499631⟩,
  ⟨3188580,3499584⟩,
  ⟨3188528,3499538⟩,
  ⟨3188476,3499492⟩,
  ⟨3188424,3499446⟩,
  ⟨3188372,3499399⟩,
  ⟨3188320,3499353⟩,
  ⟨3188268,3499307⟩,
  ⟨3188216,3499261⟩,
  ⟨3188164,3499214⟩,
  ⟨3188111,3499168⟩,
  ⟨3188059,3499122⟩,
  ⟨3188007,3499076⟩,
  ⟨3187955,3499030⟩,
  ⟨3187903,3498983⟩,
  ⟨3187851,3498937⟩,
  ⟨3187799,3498891⟩,
  ⟨3187747,3498845⟩,
  ⟨3187695,3498799⟩,
  ⟨3187643,3498752⟩,
  ⟨3187591,3498706⟩,
  ⟨3187539,3498660⟩,
  ⟨3187487,3498614⟩,
  ⟨3187435,3498568⟩
]

theorem screenA104000Block11520_11552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11520 screenA104000Boundary11552 screenA104000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11520 screenA104000Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11552_11584 : List CellEndpoint := [
  ⟨3187383,3498522⟩,
  ⟨3187331,3498475⟩,
  ⟨3187279,3498429⟩,
  ⟨3187227,3498383⟩,
  ⟨3187175,3498337⟩,
  ⟨3187123,3498291⟩,
  ⟨3187071,3498245⟩,
  ⟨3187019,3498198⟩,
  ⟨3186967,3498152⟩,
  ⟨3186915,3498106⟩,
  ⟨3186863,3498060⟩,
  ⟨3186811,3498014⟩,
  ⟨3186759,3497968⟩,
  ⟨3186707,3497922⟩,
  ⟨3186655,3497876⟩,
  ⟨3186603,3497829⟩,
  ⟨3186551,3497783⟩,
  ⟨3186499,3497737⟩,
  ⟨3186447,3497691⟩,
  ⟨3186395,3497645⟩,
  ⟨3186343,3497599⟩,
  ⟨3186291,3497553⟩,
  ⟨3186239,3497507⟩,
  ⟨3186187,3497461⟩,
  ⟨3186135,3497415⟩,
  ⟨3186083,3497368⟩,
  ⟨3186031,3497322⟩,
  ⟨3185980,3497276⟩,
  ⟨3185928,3497230⟩,
  ⟨3185876,3497184⟩,
  ⟨3185824,3497138⟩,
  ⟨3185772,3497092⟩
]

theorem screenA104000Block11552_11584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11552 screenA104000Boundary11584 screenA104000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11552 screenA104000Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11584_11616 : List CellEndpoint := [
  ⟨3185720,3497046⟩,
  ⟨3185668,3497000⟩,
  ⟨3185616,3496954⟩,
  ⟨3185564,3496908⟩,
  ⟨3185512,3496862⟩,
  ⟨3185460,3496816⟩,
  ⟨3185409,3496770⟩,
  ⟨3185357,3496724⟩,
  ⟨3185305,3496678⟩,
  ⟨3185253,3496632⟩,
  ⟨3185201,3496586⟩,
  ⟨3185149,3496540⟩,
  ⟨3185097,3496494⟩,
  ⟨3185045,3496447⟩,
  ⟨3184994,3496401⟩,
  ⟨3184942,3496355⟩,
  ⟨3184890,3496309⟩,
  ⟨3184838,3496263⟩,
  ⟨3184786,3496217⟩,
  ⟨3184734,3496171⟩,
  ⟨3184682,3496125⟩,
  ⟨3184630,3496080⟩,
  ⟨3184579,3496034⟩,
  ⟨3184527,3495988⟩,
  ⟨3184475,3495942⟩,
  ⟨3184423,3495896⟩,
  ⟨3184371,3495850⟩,
  ⟨3184319,3495804⟩,
  ⟨3184268,3495758⟩,
  ⟨3184216,3495712⟩,
  ⟨3184164,3495666⟩,
  ⟨3184112,3495620⟩
]

theorem screenA104000Block11584_11616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11584 screenA104000Boundary11616 screenA104000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11584 screenA104000Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11616_11648 : List CellEndpoint := [
  ⟨3184060,3495574⟩,
  ⟨3184009,3495528⟩,
  ⟨3183957,3495482⟩,
  ⟨3183905,3495436⟩,
  ⟨3183853,3495390⟩,
  ⟨3183801,3495344⟩,
  ⟨3183750,3495298⟩,
  ⟨3183698,3495252⟩,
  ⟨3183646,3495206⟩,
  ⟨3183594,3495160⟩,
  ⟨3183542,3495115⟩,
  ⟨3183491,3495069⟩,
  ⟨3183439,3495023⟩,
  ⟨3183387,3494977⟩,
  ⟨3183335,3494931⟩,
  ⟨3183284,3494885⟩,
  ⟨3183232,3494839⟩,
  ⟨3183180,3494793⟩,
  ⟨3183128,3494747⟩,
  ⟨3183077,3494701⟩,
  ⟨3183025,3494656⟩,
  ⟨3182973,3494610⟩,
  ⟨3182921,3494564⟩,
  ⟨3182870,3494518⟩,
  ⟨3182818,3494472⟩,
  ⟨3182766,3494426⟩,
  ⟨3182714,3494380⟩,
  ⟨3182663,3494335⟩,
  ⟨3182611,3494289⟩,
  ⟨3182559,3494243⟩,
  ⟨3182507,3494197⟩,
  ⟨3182456,3494151⟩
]

theorem screenA104000Block11616_11648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11616 screenA104000Boundary11648 screenA104000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11616 screenA104000Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11648_11680 : List CellEndpoint := [
  ⟨3182404,3494105⟩,
  ⟨3182352,3494059⟩,
  ⟨3182301,3494014⟩,
  ⟨3182249,3493968⟩,
  ⟨3182197,3493922⟩,
  ⟨3182146,3493876⟩,
  ⟨3182094,3493830⟩,
  ⟨3182042,3493785⟩,
  ⟨3181990,3493739⟩,
  ⟨3181939,3493693⟩,
  ⟨3181887,3493647⟩,
  ⟨3181835,3493601⟩,
  ⟨3181784,3493555⟩,
  ⟨3181732,3493510⟩,
  ⟨3181680,3493464⟩,
  ⟨3181629,3493418⟩,
  ⟨3181577,3493372⟩,
  ⟨3181525,3493327⟩,
  ⟨3181474,3493281⟩,
  ⟨3181422,3493235⟩,
  ⟨3181371,3493189⟩,
  ⟨3181319,3493143⟩,
  ⟨3181267,3493098⟩,
  ⟨3181216,3493052⟩,
  ⟨3181164,3493006⟩,
  ⟨3181112,3492960⟩,
  ⟨3181061,3492915⟩,
  ⟨3181009,3492869⟩,
  ⟨3180958,3492823⟩,
  ⟨3180906,3492777⟩,
  ⟨3180854,3492732⟩,
  ⟨3180803,3492686⟩
]

theorem screenA104000Block11648_11680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11648 screenA104000Boundary11680 screenA104000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11648 screenA104000Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11680_11712 : List CellEndpoint := [
  ⟨3180751,3492640⟩,
  ⟨3180700,3492594⟩,
  ⟨3180648,3492549⟩,
  ⟨3180596,3492503⟩,
  ⟨3180545,3492457⟩,
  ⟨3180493,3492412⟩,
  ⟨3180442,3492366⟩,
  ⟨3180390,3492320⟩,
  ⟨3180338,3492274⟩,
  ⟨3180287,3492229⟩,
  ⟨3180235,3492183⟩,
  ⟨3180184,3492137⟩,
  ⟨3180132,3492092⟩,
  ⟨3180081,3492046⟩,
  ⟨3180029,3492000⟩,
  ⟨3179978,3491955⟩,
  ⟨3179926,3491909⟩,
  ⟨3179874,3491863⟩,
  ⟨3179823,3491818⟩,
  ⟨3179771,3491772⟩,
  ⟨3179720,3491726⟩,
  ⟨3179668,3491681⟩,
  ⟨3179617,3491635⟩,
  ⟨3179565,3491589⟩,
  ⟨3179514,3491544⟩,
  ⟨3179462,3491498⟩,
  ⟨3179411,3491452⟩,
  ⟨3179359,3491407⟩,
  ⟨3179308,3491361⟩,
  ⟨3179256,3491315⟩,
  ⟨3179205,3491270⟩,
  ⟨3179153,3491224⟩
]

theorem screenA104000Block11680_11712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11680 screenA104000Boundary11712 screenA104000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11680 screenA104000Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11712_11744 : List CellEndpoint := [
  ⟨3179102,3491179⟩,
  ⟨3179050,3491133⟩,
  ⟨3178999,3491087⟩,
  ⟨3178947,3491042⟩,
  ⟨3178896,3490996⟩,
  ⟨3178844,3490951⟩,
  ⟨3178793,3490905⟩,
  ⟨3178741,3490859⟩,
  ⟨3178690,3490814⟩,
  ⟨3178639,3490768⟩,
  ⟨3178587,3490723⟩,
  ⟨3178536,3490677⟩,
  ⟨3178484,3490631⟩,
  ⟨3178433,3490586⟩,
  ⟨3178381,3490540⟩,
  ⟨3178330,3490495⟩,
  ⟨3178278,3490449⟩,
  ⟨3178227,3490403⟩,
  ⟨3178175,3490358⟩,
  ⟨3178124,3490312⟩,
  ⟨3178073,3490267⟩,
  ⟨3178021,3490221⟩,
  ⟨3177970,3490176⟩,
  ⟨3177918,3490130⟩,
  ⟨3177867,3490085⟩,
  ⟨3177815,3490039⟩,
  ⟨3177764,3489994⟩,
  ⟨3177713,3489948⟩,
  ⟨3177661,3489902⟩,
  ⟨3177610,3489857⟩,
  ⟨3177558,3489811⟩,
  ⟨3177507,3489766⟩
]

theorem screenA104000Block11712_11744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11712 screenA104000Boundary11744 screenA104000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11712 screenA104000Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11744_11776 : List CellEndpoint := [
  ⟨3177456,3489720⟩,
  ⟨3177404,3489675⟩,
  ⟨3177353,3489629⟩,
  ⟨3177301,3489584⟩,
  ⟨3177250,3489538⟩,
  ⟨3177199,3489493⟩,
  ⟨3177147,3489447⟩,
  ⟨3177096,3489402⟩,
  ⟨3177045,3489356⟩,
  ⟨3176993,3489311⟩,
  ⟨3176942,3489265⟩,
  ⟨3176891,3489220⟩,
  ⟨3176839,3489174⟩,
  ⟨3176788,3489129⟩,
  ⟨3176736,3489084⟩,
  ⟨3176685,3489038⟩,
  ⟨3176634,3488993⟩,
  ⟨3176582,3488947⟩,
  ⟨3176531,3488902⟩,
  ⟨3176480,3488856⟩,
  ⟨3176428,3488811⟩,
  ⟨3176377,3488765⟩,
  ⟨3176326,3488720⟩,
  ⟨3176274,3488674⟩,
  ⟨3176223,3488629⟩,
  ⟨3176172,3488584⟩,
  ⟨3176121,3488538⟩,
  ⟨3176069,3488493⟩,
  ⟨3176018,3488447⟩,
  ⟨3175967,3488402⟩,
  ⟨3175915,3488356⟩,
  ⟨3175864,3488311⟩
]

theorem screenA104000Block11744_11776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11744 screenA104000Boundary11776 screenA104000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11744 screenA104000Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11264_11328 : List CellEndpoint := screenA104000Rows11264_11296++screenA104000Rows11296_11328
theorem screenA104000Block11264_11328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary11328 screenA104000Rows11264_11328 :=
  screenA104000Block11264_11296.append screenA104000Block11296_11328

def screenA104000Rows11328_11392 : List CellEndpoint := screenA104000Rows11328_11360++screenA104000Rows11360_11392
theorem screenA104000Block11328_11392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11328 screenA104000Boundary11392 screenA104000Rows11328_11392 :=
  screenA104000Block11328_11360.append screenA104000Block11360_11392

def screenA104000Rows11264_11392 : List CellEndpoint := screenA104000Rows11264_11328++screenA104000Rows11328_11392
theorem screenA104000Block11264_11392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary11392 screenA104000Rows11264_11392 :=
  screenA104000Block11264_11328.append screenA104000Block11328_11392

def screenA104000Rows11392_11456 : List CellEndpoint := screenA104000Rows11392_11424++screenA104000Rows11424_11456
theorem screenA104000Block11392_11456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11392 screenA104000Boundary11456 screenA104000Rows11392_11456 :=
  screenA104000Block11392_11424.append screenA104000Block11424_11456

def screenA104000Rows11456_11520 : List CellEndpoint := screenA104000Rows11456_11488++screenA104000Rows11488_11520
theorem screenA104000Block11456_11520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11456 screenA104000Boundary11520 screenA104000Rows11456_11520 :=
  screenA104000Block11456_11488.append screenA104000Block11488_11520

def screenA104000Rows11392_11520 : List CellEndpoint := screenA104000Rows11392_11456++screenA104000Rows11456_11520
theorem screenA104000Block11392_11520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11392 screenA104000Boundary11520 screenA104000Rows11392_11520 :=
  screenA104000Block11392_11456.append screenA104000Block11456_11520

def screenA104000Rows11264_11520 : List CellEndpoint := screenA104000Rows11264_11392++screenA104000Rows11392_11520
theorem screenA104000Block11264_11520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary11520 screenA104000Rows11264_11520 :=
  screenA104000Block11264_11392.append screenA104000Block11392_11520

def screenA104000Rows11520_11584 : List CellEndpoint := screenA104000Rows11520_11552++screenA104000Rows11552_11584
theorem screenA104000Block11520_11584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11520 screenA104000Boundary11584 screenA104000Rows11520_11584 :=
  screenA104000Block11520_11552.append screenA104000Block11552_11584

def screenA104000Rows11584_11648 : List CellEndpoint := screenA104000Rows11584_11616++screenA104000Rows11616_11648
theorem screenA104000Block11584_11648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11584 screenA104000Boundary11648 screenA104000Rows11584_11648 :=
  screenA104000Block11584_11616.append screenA104000Block11616_11648

def screenA104000Rows11520_11648 : List CellEndpoint := screenA104000Rows11520_11584++screenA104000Rows11584_11648
theorem screenA104000Block11520_11648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11520 screenA104000Boundary11648 screenA104000Rows11520_11648 :=
  screenA104000Block11520_11584.append screenA104000Block11584_11648

def screenA104000Rows11648_11712 : List CellEndpoint := screenA104000Rows11648_11680++screenA104000Rows11680_11712
theorem screenA104000Block11648_11712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11648 screenA104000Boundary11712 screenA104000Rows11648_11712 :=
  screenA104000Block11648_11680.append screenA104000Block11680_11712

def screenA104000Rows11712_11776 : List CellEndpoint := screenA104000Rows11712_11744++screenA104000Rows11744_11776
theorem screenA104000Block11712_11776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11712 screenA104000Boundary11776 screenA104000Rows11712_11776 :=
  screenA104000Block11712_11744.append screenA104000Block11744_11776

def screenA104000Rows11648_11776 : List CellEndpoint := screenA104000Rows11648_11712++screenA104000Rows11712_11776
theorem screenA104000Block11648_11776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11648 screenA104000Boundary11776 screenA104000Rows11648_11776 :=
  screenA104000Block11648_11712.append screenA104000Block11712_11776

def screenA104000Rows11520_11776 : List CellEndpoint := screenA104000Rows11520_11648++screenA104000Rows11648_11776
theorem screenA104000Block11520_11776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11520 screenA104000Boundary11776 screenA104000Rows11520_11776 :=
  screenA104000Block11520_11648.append screenA104000Block11648_11776

def screenA104000Rows11264_11776 : List CellEndpoint := screenA104000Rows11264_11520++screenA104000Rows11520_11776
theorem screenA104000Block11264_11776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary11776 screenA104000Rows11264_11776 :=
  screenA104000Block11264_11520.append screenA104000Block11520_11776

end V8.RealModel.ScreenGrid
