import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows10240_10272 : List CellEndpoint := [
  ⟨3512505,3796653⟩,
  ⟨3512452,3796604⟩,
  ⟨3512399,3796556⟩,
  ⟨3512346,3796507⟩,
  ⟨3512293,3796459⟩,
  ⟨3512240,3796410⟩,
  ⟨3512187,3796362⟩,
  ⟨3512134,3796314⟩,
  ⟨3512081,3796265⟩,
  ⟨3512028,3796217⟩,
  ⟨3511976,3796168⟩,
  ⟨3511923,3796120⟩,
  ⟨3511870,3796072⟩,
  ⟨3511817,3796023⟩,
  ⟨3511764,3795975⟩,
  ⟨3511711,3795926⟩,
  ⟨3511658,3795878⟩,
  ⟨3511605,3795830⟩,
  ⟨3511552,3795781⟩,
  ⟨3511500,3795733⟩,
  ⟨3511447,3795685⟩,
  ⟨3511394,3795636⟩,
  ⟨3511341,3795588⟩,
  ⟨3511288,3795540⟩,
  ⟨3511235,3795491⟩,
  ⟨3511183,3795443⟩,
  ⟨3511130,3795394⟩,
  ⟨3511077,3795346⟩,
  ⟨3511024,3795298⟩,
  ⟨3510971,3795250⟩,
  ⟨3510918,3795201⟩,
  ⟨3510866,3795153⟩
]

theorem screenA247400Block10240_10272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary10272 screenA247400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10240 screenA247400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10272_10304 : List CellEndpoint := [
  ⟨3510813,3795105⟩,
  ⟨3510760,3795056⟩,
  ⟨3510707,3795008⟩,
  ⟨3510654,3794960⟩,
  ⟨3510601,3794911⟩,
  ⟨3510549,3794863⟩,
  ⟨3510496,3794815⟩,
  ⟨3510443,3794767⟩,
  ⟨3510390,3794718⟩,
  ⟨3510337,3794670⟩,
  ⟨3510285,3794622⟩,
  ⟨3510232,3794573⟩,
  ⟨3510179,3794525⟩,
  ⟨3510126,3794477⟩,
  ⟨3510074,3794429⟩,
  ⟨3510021,3794380⟩,
  ⟨3509968,3794332⟩,
  ⟨3509915,3794284⟩,
  ⟨3509863,3794236⟩,
  ⟨3509810,3794188⟩,
  ⟨3509757,3794139⟩,
  ⟨3509704,3794091⟩,
  ⟨3509652,3794043⟩,
  ⟨3509599,3793995⟩,
  ⟨3509546,3793946⟩,
  ⟨3509494,3793898⟩,
  ⟨3509441,3793850⟩,
  ⟨3509388,3793802⟩,
  ⟨3509335,3793754⟩,
  ⟨3509283,3793705⟩,
  ⟨3509230,3793657⟩,
  ⟨3509177,3793609⟩
]

theorem screenA247400Block10272_10304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10272 screenA247400Boundary10304 screenA247400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10272 screenA247400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10304_10336 : List CellEndpoint := [
  ⟨3509125,3793561⟩,
  ⟨3509072,3793513⟩,
  ⟨3509019,3793465⟩,
  ⟨3508967,3793416⟩,
  ⟨3508914,3793368⟩,
  ⟨3508861,3793320⟩,
  ⟨3508809,3793272⟩,
  ⟨3508756,3793224⟩,
  ⟨3508703,3793176⟩,
  ⟨3508651,3793128⟩,
  ⟨3508598,3793079⟩,
  ⟨3508545,3793031⟩,
  ⟨3508493,3792983⟩,
  ⟨3508440,3792935⟩,
  ⟨3508387,3792887⟩,
  ⟨3508335,3792839⟩,
  ⟨3508282,3792791⟩,
  ⟨3508230,3792743⟩,
  ⟨3508177,3792694⟩,
  ⟨3508124,3792646⟩,
  ⟨3508072,3792598⟩,
  ⟨3508019,3792550⟩,
  ⟨3507967,3792502⟩,
  ⟨3507914,3792454⟩,
  ⟨3507861,3792406⟩,
  ⟨3507809,3792358⟩,
  ⟨3507756,3792310⟩,
  ⟨3507704,3792262⟩,
  ⟨3507651,3792214⟩,
  ⟨3507598,3792166⟩,
  ⟨3507546,3792118⟩,
  ⟨3507493,3792070⟩
]

theorem screenA247400Block10304_10336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10304 screenA247400Boundary10336 screenA247400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10304 screenA247400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10336_10368 : List CellEndpoint := [
  ⟨3507441,3792021⟩,
  ⟨3507388,3791973⟩,
  ⟨3507336,3791925⟩,
  ⟨3507283,3791877⟩,
  ⟨3507231,3791829⟩,
  ⟨3507178,3791781⟩,
  ⟨3507126,3791733⟩,
  ⟨3507073,3791685⟩,
  ⟨3507021,3791637⟩,
  ⟨3506968,3791589⟩,
  ⟨3506916,3791541⟩,
  ⟨3506863,3791493⟩,
  ⟨3506811,3791445⟩,
  ⟨3506758,3791397⟩,
  ⟨3506706,3791349⟩,
  ⟨3506653,3791301⟩,
  ⟨3506601,3791253⟩,
  ⟨3506548,3791205⟩,
  ⟨3506496,3791157⟩,
  ⟨3506443,3791109⟩,
  ⟨3506391,3791061⟩,
  ⟨3506338,3791014⟩,
  ⟨3506286,3790966⟩,
  ⟨3506233,3790918⟩,
  ⟨3506181,3790870⟩,
  ⟨3506128,3790822⟩,
  ⟨3506076,3790774⟩,
  ⟨3506023,3790726⟩,
  ⟨3505971,3790678⟩,
  ⟨3505919,3790630⟩,
  ⟨3505866,3790582⟩,
  ⟨3505814,3790534⟩
]

theorem screenA247400Block10336_10368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10336 screenA247400Boundary10368 screenA247400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10336 screenA247400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10368_10400 : List CellEndpoint := [
  ⟨3505761,3790486⟩,
  ⟨3505709,3790438⟩,
  ⟨3505656,3790390⟩,
  ⟨3505604,3790343⟩,
  ⟨3505552,3790295⟩,
  ⟨3505499,3790247⟩,
  ⟨3505447,3790199⟩,
  ⟨3505394,3790151⟩,
  ⟨3505342,3790103⟩,
  ⟨3505290,3790055⟩,
  ⟨3505237,3790007⟩,
  ⟨3505185,3789959⟩,
  ⟨3505133,3789912⟩,
  ⟨3505080,3789864⟩,
  ⟨3505028,3789816⟩,
  ⟨3504975,3789768⟩,
  ⟨3504923,3789720⟩,
  ⟨3504871,3789672⟩,
  ⟨3504818,3789625⟩,
  ⟨3504766,3789577⟩,
  ⟨3504714,3789529⟩,
  ⟨3504661,3789481⟩,
  ⟨3504609,3789433⟩,
  ⟨3504557,3789385⟩,
  ⟨3504504,3789338⟩,
  ⟨3504452,3789290⟩,
  ⟨3504400,3789242⟩,
  ⟨3504347,3789194⟩,
  ⟨3504295,3789146⟩,
  ⟨3504243,3789099⟩,
  ⟨3504190,3789051⟩,
  ⟨3504138,3789003⟩
]

theorem screenA247400Block10368_10400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10368 screenA247400Boundary10400 screenA247400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10368 screenA247400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10400_10432 : List CellEndpoint := [
  ⟨3504086,3788955⟩,
  ⟨3504033,3788907⟩,
  ⟨3503981,3788860⟩,
  ⟨3503929,3788812⟩,
  ⟨3503877,3788764⟩,
  ⟨3503824,3788716⟩,
  ⟨3503772,3788669⟩,
  ⟨3503720,3788621⟩,
  ⟨3503667,3788573⟩,
  ⟨3503615,3788525⟩,
  ⟨3503563,3788478⟩,
  ⟨3503511,3788430⟩,
  ⟨3503458,3788382⟩,
  ⟨3503406,3788334⟩,
  ⟨3503354,3788287⟩,
  ⟨3503302,3788239⟩,
  ⟨3503249,3788191⟩,
  ⟨3503197,3788144⟩,
  ⟨3503145,3788096⟩,
  ⟨3503093,3788048⟩,
  ⟨3503040,3788000⟩,
  ⟨3502988,3787953⟩,
  ⟨3502936,3787905⟩,
  ⟨3502884,3787857⟩,
  ⟨3502832,3787810⟩,
  ⟨3502779,3787762⟩,
  ⟨3502727,3787714⟩,
  ⟨3502675,3787667⟩,
  ⟨3502623,3787619⟩,
  ⟨3502571,3787571⟩,
  ⟨3502518,3787524⟩,
  ⟨3502466,3787476⟩
]

theorem screenA247400Block10400_10432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10400 screenA247400Boundary10432 screenA247400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10400 screenA247400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10432_10464 : List CellEndpoint := [
  ⟨3502414,3787428⟩,
  ⟨3502362,3787381⟩,
  ⟨3502310,3787333⟩,
  ⟨3502258,3787285⟩,
  ⟨3502205,3787238⟩,
  ⟨3502153,3787190⟩,
  ⟨3502101,3787142⟩,
  ⟨3502049,3787095⟩,
  ⟨3501997,3787047⟩,
  ⟨3501945,3787000⟩,
  ⟨3501893,3786952⟩,
  ⟨3501840,3786904⟩,
  ⟨3501788,3786857⟩,
  ⟨3501736,3786809⟩,
  ⟨3501684,3786762⟩,
  ⟨3501632,3786714⟩,
  ⟨3501580,3786666⟩,
  ⟨3501528,3786619⟩,
  ⟨3501476,3786571⟩,
  ⟨3501424,3786524⟩,
  ⟨3501372,3786476⟩,
  ⟨3501319,3786429⟩,
  ⟨3501267,3786381⟩,
  ⟨3501215,3786333⟩,
  ⟨3501163,3786286⟩,
  ⟨3501111,3786238⟩,
  ⟨3501059,3786191⟩,
  ⟨3501007,3786143⟩,
  ⟨3500955,3786096⟩,
  ⟨3500903,3786048⟩,
  ⟨3500851,3786001⟩,
  ⟨3500799,3785953⟩
]

theorem screenA247400Block10432_10464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10432 screenA247400Boundary10464 screenA247400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10432 screenA247400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10464_10496 : List CellEndpoint := [
  ⟨3500747,3785906⟩,
  ⟨3500695,3785858⟩,
  ⟨3500643,3785811⟩,
  ⟨3500591,3785763⟩,
  ⟨3500539,3785715⟩,
  ⟨3500487,3785668⟩,
  ⟨3500435,3785620⟩,
  ⟨3500383,3785573⟩,
  ⟨3500331,3785525⟩,
  ⟨3500279,3785478⟩,
  ⟨3500227,3785431⟩,
  ⟨3500175,3785383⟩,
  ⟨3500123,3785336⟩,
  ⟨3500071,3785288⟩,
  ⟨3500019,3785241⟩,
  ⟨3499967,3785193⟩,
  ⟨3499915,3785146⟩,
  ⟨3499863,3785098⟩,
  ⟨3499811,3785051⟩,
  ⟨3499759,3785003⟩,
  ⟨3499707,3784956⟩,
  ⟨3499655,3784908⟩,
  ⟨3499603,3784861⟩,
  ⟨3499551,3784814⟩,
  ⟨3499499,3784766⟩,
  ⟨3499447,3784719⟩,
  ⟨3499395,3784671⟩,
  ⟨3499343,3784624⟩,
  ⟨3499291,3784576⟩,
  ⟨3499239,3784529⟩,
  ⟨3499187,3784482⟩,
  ⟨3499135,3784434⟩
]

theorem screenA247400Block10464_10496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10464 screenA247400Boundary10496 screenA247400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10464 screenA247400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10496_10528 : List CellEndpoint := [
  ⟨3499084,3784387⟩,
  ⟨3499032,3784339⟩,
  ⟨3498980,3784292⟩,
  ⟨3498928,3784245⟩,
  ⟨3498876,3784197⟩,
  ⟨3498824,3784150⟩,
  ⟨3498772,3784103⟩,
  ⟨3498720,3784055⟩,
  ⟨3498668,3784008⟩,
  ⟨3498616,3783960⟩,
  ⟨3498565,3783913⟩,
  ⟨3498513,3783866⟩,
  ⟨3498461,3783818⟩,
  ⟨3498409,3783771⟩,
  ⟨3498357,3783724⟩,
  ⟨3498305,3783676⟩,
  ⟨3498253,3783629⟩,
  ⟨3498202,3783582⟩,
  ⟨3498150,3783534⟩,
  ⟨3498098,3783487⟩,
  ⟨3498046,3783440⟩,
  ⟨3497994,3783392⟩,
  ⟨3497942,3783345⟩,
  ⟨3497890,3783298⟩,
  ⟨3497839,3783251⟩,
  ⟨3497787,3783203⟩,
  ⟨3497735,3783156⟩,
  ⟨3497683,3783109⟩,
  ⟨3497631,3783061⟩,
  ⟨3497579,3783014⟩,
  ⟨3497528,3782967⟩,
  ⟨3497476,3782920⟩
]

theorem screenA247400Block10496_10528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10496 screenA247400Boundary10528 screenA247400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10496 screenA247400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10528_10560 : List CellEndpoint := [
  ⟨3497424,3782872⟩,
  ⟨3497372,3782825⟩,
  ⟨3497320,3782778⟩,
  ⟨3497269,3782731⟩,
  ⟨3497217,3782683⟩,
  ⟨3497165,3782636⟩,
  ⟨3497113,3782589⟩,
  ⟨3497062,3782542⟩,
  ⟨3497010,3782494⟩,
  ⟨3496958,3782447⟩,
  ⟨3496906,3782400⟩,
  ⟨3496855,3782353⟩,
  ⟨3496803,3782305⟩,
  ⟨3496751,3782258⟩,
  ⟨3496699,3782211⟩,
  ⟨3496648,3782164⟩,
  ⟨3496596,3782117⟩,
  ⟨3496544,3782069⟩,
  ⟨3496492,3782022⟩,
  ⟨3496441,3781975⟩,
  ⟨3496389,3781928⟩,
  ⟨3496337,3781881⟩,
  ⟨3496285,3781833⟩,
  ⟨3496234,3781786⟩,
  ⟨3496182,3781739⟩,
  ⟨3496130,3781692⟩,
  ⟨3496079,3781645⟩,
  ⟨3496027,3781598⟩,
  ⟨3495975,3781550⟩,
  ⟨3495924,3781503⟩,
  ⟨3495872,3781456⟩,
  ⟨3495820,3781409⟩
]

theorem screenA247400Block10528_10560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10528 screenA247400Boundary10560 screenA247400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10528 screenA247400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10560_10592 : List CellEndpoint := [
  ⟨3495769,3781362⟩,
  ⟨3495717,3781315⟩,
  ⟨3495665,3781267⟩,
  ⟨3495614,3781220⟩,
  ⟨3495562,3781173⟩,
  ⟨3495510,3781126⟩,
  ⟨3495459,3781079⟩,
  ⟨3495407,3781032⟩,
  ⟨3495355,3780985⟩,
  ⟨3495304,3780938⟩,
  ⟨3495252,3780891⟩,
  ⟨3495200,3780843⟩,
  ⟨3495149,3780796⟩,
  ⟨3495097,3780749⟩,
  ⟨3495046,3780702⟩,
  ⟨3494994,3780655⟩,
  ⟨3494942,3780608⟩,
  ⟨3494891,3780561⟩,
  ⟨3494839,3780514⟩,
  ⟨3494788,3780467⟩,
  ⟨3494736,3780420⟩,
  ⟨3494684,3780373⟩,
  ⟨3494633,3780326⟩,
  ⟨3494581,3780279⟩,
  ⟨3494530,3780232⟩,
  ⟨3494478,3780184⟩,
  ⟨3494426,3780137⟩,
  ⟨3494375,3780090⟩,
  ⟨3494323,3780043⟩,
  ⟨3494272,3779996⟩,
  ⟨3494220,3779949⟩,
  ⟨3494169,3779902⟩
]

theorem screenA247400Block10560_10592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10560 screenA247400Boundary10592 screenA247400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10560 screenA247400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10592_10624 : List CellEndpoint := [
  ⟨3494117,3779855⟩,
  ⟨3494066,3779808⟩,
  ⟨3494014,3779761⟩,
  ⟨3493963,3779714⟩,
  ⟨3493911,3779667⟩,
  ⟨3493859,3779620⟩,
  ⟨3493808,3779573⟩,
  ⟨3493756,3779526⟩,
  ⟨3493705,3779479⟩,
  ⟨3493653,3779432⟩,
  ⟨3493602,3779385⟩,
  ⟨3493550,3779338⟩,
  ⟨3493499,3779291⟩,
  ⟨3493447,3779244⟩,
  ⟨3493396,3779197⟩,
  ⟨3493344,3779150⟩,
  ⟨3493293,3779104⟩,
  ⟨3493241,3779057⟩,
  ⟨3493190,3779010⟩,
  ⟨3493139,3778963⟩,
  ⟨3493087,3778916⟩,
  ⟨3493036,3778869⟩,
  ⟨3492984,3778822⟩,
  ⟨3492933,3778775⟩,
  ⟨3492881,3778728⟩,
  ⟨3492830,3778681⟩,
  ⟨3492778,3778634⟩,
  ⟨3492727,3778587⟩,
  ⟨3492675,3778540⟩,
  ⟨3492624,3778493⟩,
  ⟨3492573,3778447⟩,
  ⟨3492521,3778400⟩
]

theorem screenA247400Block10592_10624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10592 screenA247400Boundary10624 screenA247400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10592 screenA247400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10624_10656 : List CellEndpoint := [
  ⟨3492470,3778353⟩,
  ⟨3492418,3778306⟩,
  ⟨3492367,3778259⟩,
  ⟨3492315,3778212⟩,
  ⟨3492264,3778165⟩,
  ⟨3492213,3778118⟩,
  ⟨3492161,3778072⟩,
  ⟨3492110,3778025⟩,
  ⟨3492058,3777978⟩,
  ⟨3492007,3777931⟩,
  ⟨3491956,3777884⟩,
  ⟨3491904,3777837⟩,
  ⟨3491853,3777790⟩,
  ⟨3491802,3777744⟩,
  ⟨3491750,3777697⟩,
  ⟨3491699,3777650⟩,
  ⟨3491647,3777603⟩,
  ⟨3491596,3777556⟩,
  ⟨3491545,3777509⟩,
  ⟨3491493,3777463⟩,
  ⟨3491442,3777416⟩,
  ⟨3491391,3777369⟩,
  ⟨3491339,3777322⟩,
  ⟨3491288,3777275⟩,
  ⟨3491237,3777229⟩,
  ⟨3491185,3777182⟩,
  ⟨3491134,3777135⟩,
  ⟨3491083,3777088⟩,
  ⟨3491031,3777041⟩,
  ⟨3490980,3776995⟩,
  ⟨3490929,3776948⟩,
  ⟨3490877,3776901⟩
]

theorem screenA247400Block10624_10656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10624 screenA247400Boundary10656 screenA247400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10624 screenA247400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10656_10688 : List CellEndpoint := [
  ⟨3490826,3776854⟩,
  ⟨3490775,3776808⟩,
  ⟨3490724,3776761⟩,
  ⟨3490672,3776714⟩,
  ⟨3490621,3776667⟩,
  ⟨3490570,3776620⟩,
  ⟨3490518,3776574⟩,
  ⟨3490467,3776527⟩,
  ⟨3490416,3776480⟩,
  ⟨3490365,3776434⟩,
  ⟨3490313,3776387⟩,
  ⟨3490262,3776340⟩,
  ⟨3490211,3776293⟩,
  ⟨3490159,3776247⟩,
  ⟨3490108,3776200⟩,
  ⟨3490057,3776153⟩,
  ⟨3490006,3776107⟩,
  ⟨3489954,3776060⟩,
  ⟨3489903,3776013⟩,
  ⟨3489852,3775966⟩,
  ⟨3489801,3775920⟩,
  ⟨3489750,3775873⟩,
  ⟨3489698,3775826⟩,
  ⟨3489647,3775780⟩,
  ⟨3489596,3775733⟩,
  ⟨3489545,3775686⟩,
  ⟨3489493,3775640⟩,
  ⟨3489442,3775593⟩,
  ⟨3489391,3775546⟩,
  ⟨3489340,3775500⟩,
  ⟨3489289,3775453⟩,
  ⟨3489237,3775406⟩
]

theorem screenA247400Block10656_10688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10656 screenA247400Boundary10688 screenA247400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10656 screenA247400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10688_10720 : List CellEndpoint := [
  ⟨3489186,3775360⟩,
  ⟨3489135,3775313⟩,
  ⟨3489084,3775266⟩,
  ⟨3489033,3775220⟩,
  ⟨3488982,3775173⟩,
  ⟨3488930,3775127⟩,
  ⟨3488879,3775080⟩,
  ⟨3488828,3775033⟩,
  ⟨3488777,3774987⟩,
  ⟨3488726,3774940⟩,
  ⟨3488675,3774894⟩,
  ⟨3488624,3774847⟩,
  ⟨3488572,3774800⟩,
  ⟨3488521,3774754⟩,
  ⟨3488470,3774707⟩,
  ⟨3488419,3774661⟩,
  ⟨3488368,3774614⟩,
  ⟨3488317,3774567⟩,
  ⟨3488266,3774521⟩,
  ⟨3488215,3774474⟩,
  ⟨3488163,3774428⟩,
  ⟨3488112,3774381⟩,
  ⟨3488061,3774335⟩,
  ⟨3488010,3774288⟩,
  ⟨3487959,3774241⟩,
  ⟨3487908,3774195⟩,
  ⟨3487857,3774148⟩,
  ⟨3487806,3774102⟩,
  ⟨3487755,3774055⟩,
  ⟨3487704,3774009⟩,
  ⟨3487653,3773962⟩,
  ⟨3487602,3773916⟩
]

theorem screenA247400Block10688_10720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10688 screenA247400Boundary10720 screenA247400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10688 screenA247400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10720_10752 : List CellEndpoint := [
  ⟨3487551,3773869⟩,
  ⟨3487499,3773823⟩,
  ⟨3487448,3773776⟩,
  ⟨3487397,3773730⟩,
  ⟨3487346,3773683⟩,
  ⟨3487295,3773637⟩,
  ⟨3487244,3773590⟩,
  ⟨3487193,3773544⟩,
  ⟨3487142,3773497⟩,
  ⟨3487091,3773451⟩,
  ⟨3487040,3773404⟩,
  ⟨3486989,3773358⟩,
  ⟨3486938,3773311⟩,
  ⟨3486887,3773265⟩,
  ⟨3486836,3773218⟩,
  ⟨3486785,3773172⟩,
  ⟨3486734,3773125⟩,
  ⟨3486683,3773079⟩,
  ⟨3486632,3773032⟩,
  ⟨3486581,3772986⟩,
  ⟨3486530,3772940⟩,
  ⟨3486479,3772893⟩,
  ⟨3486428,3772847⟩,
  ⟨3486377,3772800⟩,
  ⟨3486326,3772754⟩,
  ⟨3486275,3772707⟩,
  ⟨3486224,3772661⟩,
  ⟨3486173,3772615⟩,
  ⟨3486122,3772568⟩,
  ⟨3486071,3772522⟩,
  ⟨3486020,3772475⟩,
  ⟨3485969,3772429⟩
]

theorem screenA247400Block10720_10752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10720 screenA247400Boundary10752 screenA247400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10720 screenA247400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10240_10304 : List CellEndpoint := screenA247400Rows10240_10272++screenA247400Rows10272_10304
theorem screenA247400Block10240_10304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary10304 screenA247400Rows10240_10304 :=
  screenA247400Block10240_10272.append screenA247400Block10272_10304

def screenA247400Rows10304_10368 : List CellEndpoint := screenA247400Rows10304_10336++screenA247400Rows10336_10368
theorem screenA247400Block10304_10368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10304 screenA247400Boundary10368 screenA247400Rows10304_10368 :=
  screenA247400Block10304_10336.append screenA247400Block10336_10368

def screenA247400Rows10240_10368 : List CellEndpoint := screenA247400Rows10240_10304++screenA247400Rows10304_10368
theorem screenA247400Block10240_10368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary10368 screenA247400Rows10240_10368 :=
  screenA247400Block10240_10304.append screenA247400Block10304_10368

def screenA247400Rows10368_10432 : List CellEndpoint := screenA247400Rows10368_10400++screenA247400Rows10400_10432
theorem screenA247400Block10368_10432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10368 screenA247400Boundary10432 screenA247400Rows10368_10432 :=
  screenA247400Block10368_10400.append screenA247400Block10400_10432

def screenA247400Rows10432_10496 : List CellEndpoint := screenA247400Rows10432_10464++screenA247400Rows10464_10496
theorem screenA247400Block10432_10496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10432 screenA247400Boundary10496 screenA247400Rows10432_10496 :=
  screenA247400Block10432_10464.append screenA247400Block10464_10496

def screenA247400Rows10368_10496 : List CellEndpoint := screenA247400Rows10368_10432++screenA247400Rows10432_10496
theorem screenA247400Block10368_10496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10368 screenA247400Boundary10496 screenA247400Rows10368_10496 :=
  screenA247400Block10368_10432.append screenA247400Block10432_10496

def screenA247400Rows10240_10496 : List CellEndpoint := screenA247400Rows10240_10368++screenA247400Rows10368_10496
theorem screenA247400Block10240_10496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary10496 screenA247400Rows10240_10496 :=
  screenA247400Block10240_10368.append screenA247400Block10368_10496

def screenA247400Rows10496_10560 : List CellEndpoint := screenA247400Rows10496_10528++screenA247400Rows10528_10560
theorem screenA247400Block10496_10560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10496 screenA247400Boundary10560 screenA247400Rows10496_10560 :=
  screenA247400Block10496_10528.append screenA247400Block10528_10560

def screenA247400Rows10560_10624 : List CellEndpoint := screenA247400Rows10560_10592++screenA247400Rows10592_10624
theorem screenA247400Block10560_10624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10560 screenA247400Boundary10624 screenA247400Rows10560_10624 :=
  screenA247400Block10560_10592.append screenA247400Block10592_10624

def screenA247400Rows10496_10624 : List CellEndpoint := screenA247400Rows10496_10560++screenA247400Rows10560_10624
theorem screenA247400Block10496_10624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10496 screenA247400Boundary10624 screenA247400Rows10496_10624 :=
  screenA247400Block10496_10560.append screenA247400Block10560_10624

def screenA247400Rows10624_10688 : List CellEndpoint := screenA247400Rows10624_10656++screenA247400Rows10656_10688
theorem screenA247400Block10624_10688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10624 screenA247400Boundary10688 screenA247400Rows10624_10688 :=
  screenA247400Block10624_10656.append screenA247400Block10656_10688

def screenA247400Rows10688_10752 : List CellEndpoint := screenA247400Rows10688_10720++screenA247400Rows10720_10752
theorem screenA247400Block10688_10752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10688 screenA247400Boundary10752 screenA247400Rows10688_10752 :=
  screenA247400Block10688_10720.append screenA247400Block10720_10752

def screenA247400Rows10624_10752 : List CellEndpoint := screenA247400Rows10624_10688++screenA247400Rows10688_10752
theorem screenA247400Block10624_10752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10624 screenA247400Boundary10752 screenA247400Rows10624_10752 :=
  screenA247400Block10624_10688.append screenA247400Block10688_10752

def screenA247400Rows10496_10752 : List CellEndpoint := screenA247400Rows10496_10624++screenA247400Rows10624_10752
theorem screenA247400Block10496_10752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10496 screenA247400Boundary10752 screenA247400Rows10496_10752 :=
  screenA247400Block10496_10624.append screenA247400Block10624_10752

def screenA247400Rows10240_10752 : List CellEndpoint := screenA247400Rows10240_10496++screenA247400Rows10496_10752
theorem screenA247400Block10240_10752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary10752 screenA247400Rows10240_10752 :=
  screenA247400Block10240_10496.append screenA247400Block10496_10752

end V8.RealModel.ScreenGrid
