import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows10240_10272 : List CellEndpoint := [
  ⟨3730223,4000068⟩,
  ⟨3730173,4000022⟩,
  ⟨3730123,3999975⟩,
  ⟨3730072,3999929⟩,
  ⟨3730022,3999883⟩,
  ⟨3729972,3999837⟩,
  ⟨3729922,3999791⟩,
  ⟨3729872,3999744⟩,
  ⟨3729822,3999698⟩,
  ⟨3729772,3999652⟩,
  ⟨3729722,3999606⟩,
  ⟨3729672,3999560⟩,
  ⟨3729622,3999513⟩,
  ⟨3729572,3999467⟩,
  ⟨3729522,3999421⟩,
  ⟨3729472,3999375⟩,
  ⟨3729422,3999329⟩,
  ⟨3729372,3999283⟩,
  ⟨3729322,3999236⟩,
  ⟨3729272,3999190⟩,
  ⟨3729222,3999144⟩,
  ⟨3729172,3999098⟩,
  ⟨3729122,3999052⟩,
  ⟨3729072,3999006⟩,
  ⟨3729022,3998960⟩,
  ⟨3728972,3998914⟩,
  ⟨3728922,3998867⟩,
  ⟨3728872,3998821⟩,
  ⟨3728822,3998775⟩,
  ⟨3728773,3998729⟩,
  ⟨3728723,3998683⟩,
  ⟨3728673,3998637⟩
]

theorem screenB546400Block10240_10272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary10272 screenB546400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10240 screenB546400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10272_10304 : List CellEndpoint := [
  ⟨3728623,3998591⟩,
  ⟨3728573,3998545⟩,
  ⟨3728523,3998499⟩,
  ⟨3728473,3998453⟩,
  ⟨3728423,3998406⟩,
  ⟨3728373,3998360⟩,
  ⟨3728323,3998314⟩,
  ⟨3728273,3998268⟩,
  ⟨3728223,3998222⟩,
  ⟨3728173,3998176⟩,
  ⟨3728124,3998130⟩,
  ⟨3728074,3998084⟩,
  ⟨3728024,3998038⟩,
  ⟨3727974,3997992⟩,
  ⟨3727924,3997946⟩,
  ⟨3727874,3997900⟩,
  ⟨3727824,3997854⟩,
  ⟨3727774,3997808⟩,
  ⟨3727725,3997762⟩,
  ⟨3727675,3997716⟩,
  ⟨3727625,3997670⟩,
  ⟨3727575,3997624⟩,
  ⟨3727525,3997578⟩,
  ⟨3727475,3997532⟩,
  ⟨3727425,3997486⟩,
  ⟨3727376,3997440⟩,
  ⟨3727326,3997394⟩,
  ⟨3727276,3997348⟩,
  ⟨3727226,3997302⟩,
  ⟨3727176,3997256⟩,
  ⟨3727127,3997210⟩,
  ⟨3727077,3997164⟩
]

theorem screenB546400Block10272_10304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10272 screenB546400Boundary10304 screenB546400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10272 screenB546400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10304_10336 : List CellEndpoint := [
  ⟨3727027,3997118⟩,
  ⟨3726977,3997072⟩,
  ⟨3726927,3997026⟩,
  ⟨3726878,3996980⟩,
  ⟨3726828,3996934⟩,
  ⟨3726778,3996888⟩,
  ⟨3726728,3996842⟩,
  ⟨3726678,3996796⟩,
  ⟨3726629,3996750⟩,
  ⟨3726579,3996704⟩,
  ⟨3726529,3996658⟩,
  ⟨3726479,3996613⟩,
  ⟨3726430,3996567⟩,
  ⟨3726380,3996521⟩,
  ⟨3726330,3996475⟩,
  ⟨3726280,3996429⟩,
  ⟨3726231,3996383⟩,
  ⟨3726181,3996337⟩,
  ⟨3726131,3996291⟩,
  ⟨3726081,3996245⟩,
  ⟨3726032,3996199⟩,
  ⟨3725982,3996154⟩,
  ⟨3725932,3996108⟩,
  ⟨3725882,3996062⟩,
  ⟨3725833,3996016⟩,
  ⟨3725783,3995970⟩,
  ⟨3725733,3995924⟩,
  ⟨3725684,3995878⟩,
  ⟨3725634,3995832⟩,
  ⟨3725584,3995787⟩,
  ⟨3725535,3995741⟩,
  ⟨3725485,3995695⟩
]

theorem screenB546400Block10304_10336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10304 screenB546400Boundary10336 screenB546400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10304 screenB546400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10336_10368 : List CellEndpoint := [
  ⟨3725435,3995649⟩,
  ⟨3725385,3995603⟩,
  ⟨3725336,3995557⟩,
  ⟨3725286,3995512⟩,
  ⟨3725236,3995466⟩,
  ⟨3725187,3995420⟩,
  ⟨3725137,3995374⟩,
  ⟨3725088,3995328⟩,
  ⟨3725038,3995283⟩,
  ⟨3724988,3995237⟩,
  ⟨3724939,3995191⟩,
  ⟨3724889,3995145⟩,
  ⟨3724839,3995099⟩,
  ⟨3724790,3995054⟩,
  ⟨3724740,3995008⟩,
  ⟨3724690,3994962⟩,
  ⟨3724641,3994916⟩,
  ⟨3724591,3994870⟩,
  ⟨3724542,3994825⟩,
  ⟨3724492,3994779⟩,
  ⟨3724442,3994733⟩,
  ⟨3724393,3994687⟩,
  ⟨3724343,3994642⟩,
  ⟨3724294,3994596⟩,
  ⟨3724244,3994550⟩,
  ⟨3724194,3994504⟩,
  ⟨3724145,3994459⟩,
  ⟨3724095,3994413⟩,
  ⟨3724046,3994367⟩,
  ⟨3723996,3994321⟩,
  ⟨3723946,3994276⟩,
  ⟨3723897,3994230⟩
]

theorem screenB546400Block10336_10368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10336 screenB546400Boundary10368 screenB546400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10336 screenB546400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10368_10400 : List CellEndpoint := [
  ⟨3723847,3994184⟩,
  ⟨3723798,3994139⟩,
  ⟨3723748,3994093⟩,
  ⟨3723699,3994047⟩,
  ⟨3723649,3994002⟩,
  ⟨3723600,3993956⟩,
  ⟨3723550,3993910⟩,
  ⟨3723501,3993864⟩,
  ⟨3723451,3993819⟩,
  ⟨3723402,3993773⟩,
  ⟨3723352,3993727⟩,
  ⟨3723303,3993682⟩,
  ⟨3723253,3993636⟩,
  ⟨3723203,3993590⟩,
  ⟨3723154,3993545⟩,
  ⟨3723104,3993499⟩,
  ⟨3723055,3993453⟩,
  ⟨3723005,3993408⟩,
  ⟨3722956,3993362⟩,
  ⟨3722907,3993317⟩,
  ⟨3722857,3993271⟩,
  ⟨3722808,3993225⟩,
  ⟨3722758,3993180⟩,
  ⟨3722709,3993134⟩,
  ⟨3722659,3993088⟩,
  ⟨3722610,3993043⟩,
  ⟨3722560,3992997⟩,
  ⟨3722511,3992952⟩,
  ⟨3722461,3992906⟩,
  ⟨3722412,3992860⟩,
  ⟨3722362,3992815⟩,
  ⟨3722313,3992769⟩
]

theorem screenB546400Block10368_10400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10368 screenB546400Boundary10400 screenB546400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10368 screenB546400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10400_10432 : List CellEndpoint := [
  ⟨3722264,3992724⟩,
  ⟨3722214,3992678⟩,
  ⟨3722165,3992632⟩,
  ⟨3722115,3992587⟩,
  ⟨3722066,3992541⟩,
  ⟨3722016,3992496⟩,
  ⟨3721967,3992450⟩,
  ⟨3721918,3992405⟩,
  ⟨3721868,3992359⟩,
  ⟨3721819,3992314⟩,
  ⟨3721769,3992268⟩,
  ⟨3721720,3992222⟩,
  ⟨3721671,3992177⟩,
  ⟨3721621,3992131⟩,
  ⟨3721572,3992086⟩,
  ⟨3721522,3992040⟩,
  ⟨3721473,3991995⟩,
  ⟨3721424,3991949⟩,
  ⟨3721374,3991904⟩,
  ⟨3721325,3991858⟩,
  ⟨3721276,3991813⟩,
  ⟨3721226,3991767⟩,
  ⟨3721177,3991722⟩,
  ⟨3721128,3991676⟩,
  ⟨3721078,3991631⟩,
  ⟨3721029,3991585⟩,
  ⟨3720980,3991540⟩,
  ⟨3720930,3991494⟩,
  ⟨3720881,3991449⟩,
  ⟨3720832,3991403⟩,
  ⟨3720782,3991358⟩,
  ⟨3720733,3991312⟩
]

theorem screenB546400Block10400_10432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10400 screenB546400Boundary10432 screenB546400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10400 screenB546400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10432_10464 : List CellEndpoint := [
  ⟨3720684,3991267⟩,
  ⟨3720634,3991221⟩,
  ⟨3720585,3991176⟩,
  ⟨3720536,3991131⟩,
  ⟨3720486,3991085⟩,
  ⟨3720437,3991040⟩,
  ⟨3720388,3990994⟩,
  ⟨3720339,3990949⟩,
  ⟨3720289,3990903⟩,
  ⟨3720240,3990858⟩,
  ⟨3720191,3990812⟩,
  ⟨3720141,3990767⟩,
  ⟨3720092,3990722⟩,
  ⟨3720043,3990676⟩,
  ⟨3719994,3990631⟩,
  ⟨3719944,3990585⟩,
  ⟨3719895,3990540⟩,
  ⟨3719846,3990495⟩,
  ⟨3719797,3990449⟩,
  ⟨3719747,3990404⟩,
  ⟨3719698,3990358⟩,
  ⟨3719649,3990313⟩,
  ⟨3719600,3990268⟩,
  ⟨3719550,3990222⟩,
  ⟨3719501,3990177⟩,
  ⟨3719452,3990132⟩,
  ⟨3719403,3990086⟩,
  ⟨3719354,3990041⟩,
  ⟨3719304,3989996⟩,
  ⟨3719255,3989950⟩,
  ⟨3719206,3989905⟩,
  ⟨3719157,3989860⟩
]

theorem screenB546400Block10432_10464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10432 screenB546400Boundary10464 screenB546400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10432 screenB546400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10464_10496 : List CellEndpoint := [
  ⟨3719108,3989814⟩,
  ⟨3719058,3989769⟩,
  ⟨3719009,3989724⟩,
  ⟨3718960,3989678⟩,
  ⟨3718911,3989633⟩,
  ⟨3718862,3989588⟩,
  ⟨3718813,3989542⟩,
  ⟨3718763,3989497⟩,
  ⟨3718714,3989452⟩,
  ⟨3718665,3989406⟩,
  ⟨3718616,3989361⟩,
  ⟨3718567,3989316⟩,
  ⟨3718518,3989270⟩,
  ⟨3718469,3989225⟩,
  ⟨3718419,3989180⟩,
  ⟨3718370,3989135⟩,
  ⟨3718321,3989089⟩,
  ⟨3718272,3989044⟩,
  ⟨3718223,3988999⟩,
  ⟨3718174,3988953⟩,
  ⟨3718125,3988908⟩,
  ⟨3718076,3988863⟩,
  ⟨3718027,3988818⟩,
  ⟨3717977,3988772⟩,
  ⟨3717928,3988727⟩,
  ⟨3717879,3988682⟩,
  ⟨3717830,3988637⟩,
  ⟨3717781,3988592⟩,
  ⟨3717732,3988546⟩,
  ⟨3717683,3988501⟩,
  ⟨3717634,3988456⟩,
  ⟨3717585,3988411⟩
]

theorem screenB546400Block10464_10496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10464 screenB546400Boundary10496 screenB546400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10464 screenB546400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10496_10528 : List CellEndpoint := [
  ⟨3717536,3988365⟩,
  ⟨3717487,3988320⟩,
  ⟨3717438,3988275⟩,
  ⟨3717388,3988230⟩,
  ⟨3717339,3988185⟩,
  ⟨3717290,3988139⟩,
  ⟨3717241,3988094⟩,
  ⟨3717192,3988049⟩,
  ⟨3717143,3988004⟩,
  ⟨3717094,3987959⟩,
  ⟨3717045,3987913⟩,
  ⟨3716996,3987868⟩,
  ⟨3716947,3987823⟩,
  ⟨3716898,3987778⟩,
  ⟨3716849,3987733⟩,
  ⟨3716800,3987688⟩,
  ⟨3716751,3987642⟩,
  ⟨3716702,3987597⟩,
  ⟨3716653,3987552⟩,
  ⟨3716604,3987507⟩,
  ⟨3716555,3987462⟩,
  ⟨3716506,3987417⟩,
  ⟨3716457,3987372⟩,
  ⟨3716408,3987327⟩,
  ⟨3716359,3987281⟩,
  ⟨3716310,3987236⟩,
  ⟨3716261,3987191⟩,
  ⟨3716212,3987146⟩,
  ⟨3716163,3987101⟩,
  ⟨3716114,3987056⟩,
  ⟨3716065,3987011⟩,
  ⟨3716016,3986966⟩
]

theorem screenB546400Block10496_10528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10496 screenB546400Boundary10528 screenB546400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10496 screenB546400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10528_10560 : List CellEndpoint := [
  ⟨3715967,3986921⟩,
  ⟨3715918,3986875⟩,
  ⟨3715870,3986830⟩,
  ⟨3715821,3986785⟩,
  ⟨3715772,3986740⟩,
  ⟨3715723,3986695⟩,
  ⟨3715674,3986650⟩,
  ⟨3715625,3986605⟩,
  ⟨3715576,3986560⟩,
  ⟨3715527,3986515⟩,
  ⟨3715478,3986470⟩,
  ⟨3715429,3986425⟩,
  ⟨3715380,3986380⟩,
  ⟨3715331,3986335⟩,
  ⟨3715283,3986290⟩,
  ⟨3715234,3986245⟩,
  ⟨3715185,3986200⟩,
  ⟨3715136,3986155⟩,
  ⟨3715087,3986110⟩,
  ⟨3715038,3986065⟩,
  ⟨3714989,3986020⟩,
  ⟨3714940,3985975⟩,
  ⟨3714892,3985930⟩,
  ⟨3714843,3985885⟩,
  ⟨3714794,3985840⟩,
  ⟨3714745,3985795⟩,
  ⟨3714696,3985750⟩,
  ⟨3714647,3985705⟩,
  ⟨3714598,3985660⟩,
  ⟨3714550,3985615⟩,
  ⟨3714501,3985570⟩,
  ⟨3714452,3985525⟩
]

theorem screenB546400Block10528_10560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10528 screenB546400Boundary10560 screenB546400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10528 screenB546400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10560_10592 : List CellEndpoint := [
  ⟨3714403,3985480⟩,
  ⟨3714354,3985435⟩,
  ⟨3714305,3985390⟩,
  ⟨3714257,3985345⟩,
  ⟨3714208,3985300⟩,
  ⟨3714159,3985255⟩,
  ⟨3714110,3985210⟩,
  ⟨3714061,3985165⟩,
  ⟨3714013,3985120⟩,
  ⟨3713964,3985075⟩,
  ⟨3713915,3985030⟩,
  ⟨3713866,3984985⟩,
  ⟨3713817,3984940⟩,
  ⟨3713769,3984895⟩,
  ⟨3713720,3984850⟩,
  ⟨3713671,3984806⟩,
  ⟨3713622,3984761⟩,
  ⟨3713574,3984716⟩,
  ⟨3713525,3984671⟩,
  ⟨3713476,3984626⟩,
  ⟨3713427,3984581⟩,
  ⟨3713378,3984536⟩,
  ⟨3713330,3984491⟩,
  ⟨3713281,3984446⟩,
  ⟨3713232,3984402⟩,
  ⟨3713184,3984357⟩,
  ⟨3713135,3984312⟩,
  ⟨3713086,3984267⟩,
  ⟨3713037,3984222⟩,
  ⟨3712989,3984177⟩,
  ⟨3712940,3984132⟩,
  ⟨3712891,3984087⟩
]

theorem screenB546400Block10560_10592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10560 screenB546400Boundary10592 screenB546400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10560 screenB546400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10592_10624 : List CellEndpoint := [
  ⟨3712843,3984043⟩,
  ⟨3712794,3983998⟩,
  ⟨3712745,3983953⟩,
  ⟨3712696,3983908⟩,
  ⟨3712648,3983863⟩,
  ⟨3712599,3983818⟩,
  ⟨3712550,3983774⟩,
  ⟨3712502,3983729⟩,
  ⟨3712453,3983684⟩,
  ⟨3712404,3983639⟩,
  ⟨3712356,3983594⟩,
  ⟨3712307,3983550⟩,
  ⟨3712258,3983505⟩,
  ⟨3712210,3983460⟩,
  ⟨3712161,3983415⟩,
  ⟨3712112,3983370⟩,
  ⟨3712064,3983326⟩,
  ⟨3712015,3983281⟩,
  ⟨3711966,3983236⟩,
  ⟨3711918,3983191⟩,
  ⟨3711869,3983146⟩,
  ⟨3711821,3983102⟩,
  ⟨3711772,3983057⟩,
  ⟨3711723,3983012⟩,
  ⟨3711675,3982967⟩,
  ⟨3711626,3982923⟩,
  ⟨3711578,3982878⟩,
  ⟨3711529,3982833⟩,
  ⟨3711480,3982788⟩,
  ⟨3711432,3982744⟩,
  ⟨3711383,3982699⟩,
  ⟨3711335,3982654⟩
]

theorem screenB546400Block10592_10624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10592 screenB546400Boundary10624 screenB546400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10592 screenB546400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10624_10656 : List CellEndpoint := [
  ⟨3711286,3982609⟩,
  ⟨3711237,3982565⟩,
  ⟨3711189,3982520⟩,
  ⟨3711140,3982475⟩,
  ⟨3711092,3982431⟩,
  ⟨3711043,3982386⟩,
  ⟨3710995,3982341⟩,
  ⟨3710946,3982296⟩,
  ⟨3710897,3982252⟩,
  ⟨3710849,3982207⟩,
  ⟨3710800,3982162⟩,
  ⟨3710752,3982118⟩,
  ⟨3710703,3982073⟩,
  ⟨3710655,3982028⟩,
  ⟨3710606,3981984⟩,
  ⟨3710557,3981939⟩,
  ⟨3710509,3981894⟩,
  ⟨3710460,3981850⟩,
  ⟨3710412,3981805⟩,
  ⟨3710363,3981760⟩,
  ⟨3710315,3981716⟩,
  ⟨3710266,3981671⟩,
  ⟨3710218,3981626⟩,
  ⟨3710169,3981582⟩,
  ⟨3710121,3981537⟩,
  ⟨3710072,3981492⟩,
  ⟨3710024,3981448⟩,
  ⟨3709975,3981403⟩,
  ⟨3709927,3981359⟩,
  ⟨3709878,3981314⟩,
  ⟨3709830,3981269⟩,
  ⟨3709781,3981225⟩
]

theorem screenB546400Block10624_10656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10624 screenB546400Boundary10656 screenB546400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10624 screenB546400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10656_10688 : List CellEndpoint := [
  ⟨3709733,3981180⟩,
  ⟨3709684,3981136⟩,
  ⟨3709636,3981091⟩,
  ⟨3709588,3981046⟩,
  ⟨3709539,3981002⟩,
  ⟨3709491,3980957⟩,
  ⟨3709442,3980913⟩,
  ⟨3709394,3980868⟩,
  ⟨3709345,3980823⟩,
  ⟨3709297,3980779⟩,
  ⟨3709248,3980734⟩,
  ⟨3709200,3980690⟩,
  ⟨3709152,3980645⟩,
  ⟨3709103,3980601⟩,
  ⟨3709055,3980556⟩,
  ⟨3709006,3980511⟩,
  ⟨3708958,3980467⟩,
  ⟨3708909,3980422⟩,
  ⟨3708861,3980378⟩,
  ⟨3708813,3980333⟩,
  ⟨3708764,3980289⟩,
  ⟨3708716,3980244⟩,
  ⟨3708667,3980200⟩,
  ⟨3708619,3980155⟩,
  ⟨3708571,3980111⟩,
  ⟨3708522,3980066⟩,
  ⟨3708474,3980022⟩,
  ⟨3708425,3979977⟩,
  ⟨3708377,3979933⟩,
  ⟨3708329,3979888⟩,
  ⟨3708280,3979844⟩,
  ⟨3708232,3979799⟩
]

theorem screenB546400Block10656_10688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10656 screenB546400Boundary10688 screenB546400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10656 screenB546400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10688_10720 : List CellEndpoint := [
  ⟨3708184,3979755⟩,
  ⟨3708135,3979710⟩,
  ⟨3708087,3979666⟩,
  ⟨3708039,3979621⟩,
  ⟨3707990,3979577⟩,
  ⟨3707942,3979532⟩,
  ⟨3707894,3979488⟩,
  ⟨3707845,3979443⟩,
  ⟨3707797,3979399⟩,
  ⟨3707749,3979354⟩,
  ⟨3707700,3979310⟩,
  ⟨3707652,3979266⟩,
  ⟨3707604,3979221⟩,
  ⟨3707555,3979177⟩,
  ⟨3707507,3979132⟩,
  ⟨3707459,3979088⟩,
  ⟨3707411,3979043⟩,
  ⟨3707362,3978999⟩,
  ⟨3707314,3978954⟩,
  ⟨3707266,3978910⟩,
  ⟨3707217,3978866⟩,
  ⟨3707169,3978821⟩,
  ⟨3707121,3978777⟩,
  ⟨3707073,3978732⟩,
  ⟨3707024,3978688⟩,
  ⟨3706976,3978644⟩,
  ⟨3706928,3978599⟩,
  ⟨3706880,3978555⟩,
  ⟨3706831,3978510⟩,
  ⟨3706783,3978466⟩,
  ⟨3706735,3978422⟩,
  ⟨3706687,3978377⟩
]

theorem screenB546400Block10688_10720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10688 screenB546400Boundary10720 screenB546400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10688 screenB546400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10720_10752 : List CellEndpoint := [
  ⟨3706638,3978333⟩,
  ⟨3706590,3978289⟩,
  ⟨3706542,3978244⟩,
  ⟨3706494,3978200⟩,
  ⟨3706445,3978156⟩,
  ⟨3706397,3978111⟩,
  ⟨3706349,3978067⟩,
  ⟨3706301,3978022⟩,
  ⟨3706253,3977978⟩,
  ⟨3706204,3977934⟩,
  ⟨3706156,3977889⟩,
  ⟨3706108,3977845⟩,
  ⟨3706060,3977801⟩,
  ⟨3706012,3977756⟩,
  ⟨3705963,3977712⟩,
  ⟨3705915,3977668⟩,
  ⟨3705867,3977624⟩,
  ⟨3705819,3977579⟩,
  ⟨3705771,3977535⟩,
  ⟨3705723,3977491⟩,
  ⟨3705674,3977446⟩,
  ⟨3705626,3977402⟩,
  ⟨3705578,3977358⟩,
  ⟨3705530,3977313⟩,
  ⟨3705482,3977269⟩,
  ⟨3705434,3977225⟩,
  ⟨3705386,3977181⟩,
  ⟨3705337,3977136⟩,
  ⟨3705289,3977092⟩,
  ⟨3705241,3977048⟩,
  ⟨3705193,3977004⟩,
  ⟨3705145,3976959⟩
]

theorem screenB546400Block10720_10752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10720 screenB546400Boundary10752 screenB546400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10720 screenB546400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10752_10784 : List CellEndpoint := [
  ⟨3705097,3976915⟩,
  ⟨3705049,3976871⟩,
  ⟨3705001,3976827⟩,
  ⟨3704952,3976782⟩,
  ⟨3704904,3976738⟩,
  ⟨3704856,3976694⟩,
  ⟨3704808,3976650⟩,
  ⟨3704760,3976605⟩,
  ⟨3704712,3976561⟩,
  ⟨3704664,3976517⟩,
  ⟨3704616,3976473⟩,
  ⟨3704568,3976429⟩,
  ⟨3704520,3976384⟩,
  ⟨3704471,3976340⟩,
  ⟨3704423,3976296⟩,
  ⟨3704375,3976252⟩,
  ⟨3704327,3976208⟩,
  ⟨3704279,3976163⟩,
  ⟨3704231,3976119⟩,
  ⟨3704183,3976075⟩,
  ⟨3704135,3976031⟩,
  ⟨3704087,3975987⟩,
  ⟨3704039,3975942⟩,
  ⟨3703991,3975898⟩,
  ⟨3703943,3975854⟩,
  ⟨3703895,3975810⟩,
  ⟨3703847,3975766⟩,
  ⟨3703799,3975722⟩,
  ⟨3703751,3975677⟩,
  ⟨3703703,3975633⟩,
  ⟨3703655,3975589⟩,
  ⟨3703607,3975545⟩
]

theorem screenB546400Block10752_10784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10752 screenB546400Boundary10784 screenB546400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10752 screenB546400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10784_10816 : List CellEndpoint := [
  ⟨3703559,3975501⟩,
  ⟨3703511,3975457⟩,
  ⟨3703463,3975413⟩,
  ⟨3703415,3975369⟩,
  ⟨3703367,3975324⟩,
  ⟨3703319,3975280⟩,
  ⟨3703271,3975236⟩,
  ⟨3703223,3975192⟩,
  ⟨3703175,3975148⟩,
  ⟨3703127,3975104⟩,
  ⟨3703079,3975060⟩,
  ⟨3703031,3975016⟩,
  ⟨3702983,3974972⟩,
  ⟨3702935,3974927⟩,
  ⟨3702887,3974883⟩,
  ⟨3702839,3974839⟩,
  ⟨3702791,3974795⟩,
  ⟨3702743,3974751⟩,
  ⟨3702695,3974707⟩,
  ⟨3702647,3974663⟩,
  ⟨3702599,3974619⟩,
  ⟨3702551,3974575⟩,
  ⟨3702503,3974531⟩,
  ⟨3702455,3974487⟩,
  ⟨3702407,3974443⟩,
  ⟨3702359,3974399⟩,
  ⟨3702312,3974355⟩,
  ⟨3702264,3974311⟩,
  ⟨3702216,3974267⟩,
  ⟨3702168,3974223⟩,
  ⟨3702120,3974179⟩,
  ⟨3702072,3974135⟩
]

theorem screenB546400Block10784_10816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10784 screenB546400Boundary10816 screenB546400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10784 screenB546400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10816_10848 : List CellEndpoint := [
  ⟨3702024,3974091⟩,
  ⟨3701976,3974047⟩,
  ⟨3701928,3974002⟩,
  ⟨3701881,3973958⟩,
  ⟨3701833,3973914⟩,
  ⟨3701785,3973870⟩,
  ⟨3701737,3973826⟩,
  ⟨3701689,3973782⟩,
  ⟨3701641,3973738⟩,
  ⟨3701593,3973695⟩,
  ⟨3701545,3973651⟩,
  ⟨3701498,3973607⟩,
  ⟨3701450,3973563⟩,
  ⟨3701402,3973519⟩,
  ⟨3701354,3973475⟩,
  ⟨3701306,3973431⟩,
  ⟨3701258,3973387⟩,
  ⟨3701211,3973343⟩,
  ⟨3701163,3973299⟩,
  ⟨3701115,3973255⟩,
  ⟨3701067,3973211⟩,
  ⟨3701019,3973167⟩,
  ⟨3700971,3973123⟩,
  ⟨3700924,3973079⟩,
  ⟨3700876,3973035⟩,
  ⟨3700828,3972991⟩,
  ⟨3700780,3972947⟩,
  ⟨3700732,3972903⟩,
  ⟨3700685,3972859⟩,
  ⟨3700637,3972816⟩,
  ⟨3700589,3972772⟩,
  ⟨3700541,3972728⟩
]

theorem screenB546400Block10816_10848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10816 screenB546400Boundary10848 screenB546400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10816 screenB546400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10848_10880 : List CellEndpoint := [
  ⟨3700494,3972684⟩,
  ⟨3700446,3972640⟩,
  ⟨3700398,3972596⟩,
  ⟨3700350,3972552⟩,
  ⟨3700302,3972508⟩,
  ⟨3700255,3972464⟩,
  ⟨3700207,3972420⟩,
  ⟨3700159,3972377⟩,
  ⟨3700111,3972333⟩,
  ⟨3700064,3972289⟩,
  ⟨3700016,3972245⟩,
  ⟨3699968,3972201⟩,
  ⟨3699921,3972157⟩,
  ⟨3699873,3972113⟩,
  ⟨3699825,3972070⟩,
  ⟨3699777,3972026⟩,
  ⟨3699730,3971982⟩,
  ⟨3699682,3971938⟩,
  ⟨3699634,3971894⟩,
  ⟨3699586,3971850⟩,
  ⟨3699539,3971807⟩,
  ⟨3699491,3971763⟩,
  ⟨3699443,3971719⟩,
  ⟨3699396,3971675⟩,
  ⟨3699348,3971631⟩,
  ⟨3699300,3971587⟩,
  ⟨3699253,3971544⟩,
  ⟨3699205,3971500⟩,
  ⟨3699157,3971456⟩,
  ⟨3699110,3971412⟩,
  ⟨3699062,3971368⟩,
  ⟨3699014,3971325⟩
]

theorem screenB546400Block10848_10880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10848 screenB546400Boundary10880 screenB546400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10848 screenB546400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10880_10912 : List CellEndpoint := [
  ⟨3698967,3971281⟩,
  ⟨3698919,3971237⟩,
  ⟨3698871,3971193⟩,
  ⟨3698824,3971149⟩,
  ⟨3698776,3971106⟩,
  ⟨3698728,3971062⟩,
  ⟨3698681,3971018⟩,
  ⟨3698633,3970974⟩,
  ⟨3698585,3970931⟩,
  ⟨3698538,3970887⟩,
  ⟨3698490,3970843⟩,
  ⟨3698443,3970799⟩,
  ⟨3698395,3970756⟩,
  ⟨3698347,3970712⟩,
  ⟨3698300,3970668⟩,
  ⟨3698252,3970624⟩,
  ⟨3698204,3970581⟩,
  ⟨3698157,3970537⟩,
  ⟨3698109,3970493⟩,
  ⟨3698062,3970450⟩,
  ⟨3698014,3970406⟩,
  ⟨3697966,3970362⟩,
  ⟨3697919,3970318⟩,
  ⟨3697871,3970275⟩,
  ⟨3697824,3970231⟩,
  ⟨3697776,3970187⟩,
  ⟨3697729,3970144⟩,
  ⟨3697681,3970100⟩,
  ⟨3697633,3970056⟩,
  ⟨3697586,3970013⟩,
  ⟨3697538,3969969⟩,
  ⟨3697491,3969925⟩
]

theorem screenB546400Block10880_10912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10880 screenB546400Boundary10912 screenB546400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10880 screenB546400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10912_10944 : List CellEndpoint := [
  ⟨3697443,3969882⟩,
  ⟨3697396,3969838⟩,
  ⟨3697348,3969794⟩,
  ⟨3697300,3969751⟩,
  ⟨3697253,3969707⟩,
  ⟨3697205,3969663⟩,
  ⟨3697158,3969620⟩,
  ⟨3697110,3969576⟩,
  ⟨3697063,3969532⟩,
  ⟨3697015,3969489⟩,
  ⟨3696968,3969445⟩,
  ⟨3696920,3969401⟩,
  ⟨3696873,3969358⟩,
  ⟨3696825,3969314⟩,
  ⟨3696778,3969270⟩,
  ⟨3696730,3969227⟩,
  ⟨3696683,3969183⟩,
  ⟨3696635,3969140⟩,
  ⟨3696588,3969096⟩,
  ⟨3696540,3969052⟩,
  ⟨3696493,3969009⟩,
  ⟨3696445,3968965⟩,
  ⟨3696398,3968922⟩,
  ⟨3696350,3968878⟩,
  ⟨3696303,3968834⟩,
  ⟨3696255,3968791⟩,
  ⟨3696208,3968747⟩,
  ⟨3696160,3968704⟩,
  ⟨3696113,3968660⟩,
  ⟨3696065,3968617⟩,
  ⟨3696018,3968573⟩,
  ⟨3695971,3968529⟩
]

theorem screenB546400Block10912_10944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10912 screenB546400Boundary10944 screenB546400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10912 screenB546400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10944_10976 : List CellEndpoint := [
  ⟨3695923,3968486⟩,
  ⟨3695876,3968442⟩,
  ⟨3695828,3968399⟩,
  ⟨3695781,3968355⟩,
  ⟨3695733,3968312⟩,
  ⟨3695686,3968268⟩,
  ⟨3695639,3968225⟩,
  ⟨3695591,3968181⟩,
  ⟨3695544,3968138⟩,
  ⟨3695496,3968094⟩,
  ⟨3695449,3968050⟩,
  ⟨3695401,3968007⟩,
  ⟨3695354,3967963⟩,
  ⟨3695307,3967920⟩,
  ⟨3695259,3967876⟩,
  ⟨3695212,3967833⟩,
  ⟨3695164,3967789⟩,
  ⟨3695117,3967746⟩,
  ⟨3695070,3967702⟩,
  ⟨3695022,3967659⟩,
  ⟨3694975,3967615⟩,
  ⟨3694928,3967572⟩,
  ⟨3694880,3967528⟩,
  ⟨3694833,3967485⟩,
  ⟨3694786,3967442⟩,
  ⟨3694738,3967398⟩,
  ⟨3694691,3967355⟩,
  ⟨3694643,3967311⟩,
  ⟨3694596,3967268⟩,
  ⟨3694549,3967224⟩,
  ⟨3694501,3967181⟩,
  ⟨3694454,3967137⟩
]

theorem screenB546400Block10944_10976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10944 screenB546400Boundary10976 screenB546400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10944 screenB546400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10976_11008 : List CellEndpoint := [
  ⟨3694407,3967094⟩,
  ⟨3694359,3967050⟩,
  ⟨3694312,3967007⟩,
  ⟨3694265,3966964⟩,
  ⟨3694218,3966920⟩,
  ⟨3694170,3966877⟩,
  ⟨3694123,3966833⟩,
  ⟨3694076,3966790⟩,
  ⟨3694028,3966746⟩,
  ⟨3693981,3966703⟩,
  ⟨3693934,3966660⟩,
  ⟨3693886,3966616⟩,
  ⟨3693839,3966573⟩,
  ⟨3693792,3966529⟩,
  ⟨3693745,3966486⟩,
  ⟨3693697,3966443⟩,
  ⟨3693650,3966399⟩,
  ⟨3693603,3966356⟩,
  ⟨3693556,3966312⟩,
  ⟨3693508,3966269⟩,
  ⟨3693461,3966226⟩,
  ⟨3693414,3966182⟩,
  ⟨3693367,3966139⟩,
  ⟨3693319,3966096⟩,
  ⟨3693272,3966052⟩,
  ⟨3693225,3966009⟩,
  ⟨3693178,3965965⟩,
  ⟨3693130,3965922⟩,
  ⟨3693083,3965879⟩,
  ⟨3693036,3965835⟩,
  ⟨3692989,3965792⟩,
  ⟨3692941,3965749⟩
]

theorem screenB546400Block10976_11008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10976 screenB546400Boundary11008 screenB546400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 10976 screenB546400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11008_11040 : List CellEndpoint := [
  ⟨3692894,3965705⟩,
  ⟨3692847,3965662⟩,
  ⟨3692800,3965619⟩,
  ⟨3692753,3965575⟩,
  ⟨3692705,3965532⟩,
  ⟨3692658,3965489⟩,
  ⟨3692611,3965446⟩,
  ⟨3692564,3965402⟩,
  ⟨3692517,3965359⟩,
  ⟨3692469,3965316⟩,
  ⟨3692422,3965272⟩,
  ⟨3692375,3965229⟩,
  ⟨3692328,3965186⟩,
  ⟨3692281,3965142⟩,
  ⟨3692233,3965099⟩,
  ⟨3692186,3965056⟩,
  ⟨3692139,3965013⟩,
  ⟨3692092,3964969⟩,
  ⟨3692045,3964926⟩,
  ⟨3691998,3964883⟩,
  ⟨3691951,3964839⟩,
  ⟨3691903,3964796⟩,
  ⟨3691856,3964753⟩,
  ⟨3691809,3964710⟩,
  ⟨3691762,3964666⟩,
  ⟨3691715,3964623⟩,
  ⟨3691668,3964580⟩,
  ⟨3691621,3964537⟩,
  ⟨3691573,3964494⟩,
  ⟨3691526,3964450⟩,
  ⟨3691479,3964407⟩,
  ⟨3691432,3964364⟩
]

theorem screenB546400Block11008_11040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11008 screenB546400Boundary11040 screenB546400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11008 screenB546400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11040_11072 : List CellEndpoint := [
  ⟨3691385,3964321⟩,
  ⟨3691338,3964277⟩,
  ⟨3691291,3964234⟩,
  ⟨3691244,3964191⟩,
  ⟨3691197,3964148⟩,
  ⟨3691150,3964105⟩,
  ⟨3691102,3964061⟩,
  ⟨3691055,3964018⟩,
  ⟨3691008,3963975⟩,
  ⟨3690961,3963932⟩,
  ⟨3690914,3963889⟩,
  ⟨3690867,3963845⟩,
  ⟨3690820,3963802⟩,
  ⟨3690773,3963759⟩,
  ⟨3690726,3963716⟩,
  ⟨3690679,3963673⟩,
  ⟨3690632,3963630⟩,
  ⟨3690585,3963586⟩,
  ⟨3690538,3963543⟩,
  ⟨3690491,3963500⟩,
  ⟨3690443,3963457⟩,
  ⟨3690396,3963414⟩,
  ⟨3690349,3963371⟩,
  ⟨3690302,3963327⟩,
  ⟨3690255,3963284⟩,
  ⟨3690208,3963241⟩,
  ⟨3690161,3963198⟩,
  ⟨3690114,3963155⟩,
  ⟨3690067,3963112⟩,
  ⟨3690020,3963069⟩,
  ⟨3689973,3963026⟩,
  ⟨3689926,3962982⟩
]

theorem screenB546400Block11040_11072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11040 screenB546400Boundary11072 screenB546400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11040 screenB546400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11072_11104 : List CellEndpoint := [
  ⟨3689879,3962939⟩,
  ⟨3689832,3962896⟩,
  ⟨3689785,3962853⟩,
  ⟨3689738,3962810⟩,
  ⟨3689691,3962767⟩,
  ⟨3689644,3962724⟩,
  ⟨3689597,3962681⟩,
  ⟨3689550,3962638⟩,
  ⟨3689503,3962595⟩,
  ⟨3689456,3962552⟩,
  ⟨3689409,3962508⟩,
  ⟨3689362,3962465⟩,
  ⟨3689315,3962422⟩,
  ⟨3689268,3962379⟩,
  ⟨3689221,3962336⟩,
  ⟨3689175,3962293⟩,
  ⟨3689128,3962250⟩,
  ⟨3689081,3962207⟩,
  ⟨3689034,3962164⟩,
  ⟨3688987,3962121⟩,
  ⟨3688940,3962078⟩,
  ⟨3688893,3962035⟩,
  ⟨3688846,3961992⟩,
  ⟨3688799,3961949⟩,
  ⟨3688752,3961906⟩,
  ⟨3688705,3961863⟩,
  ⟨3688658,3961820⟩,
  ⟨3688611,3961777⟩,
  ⟨3688564,3961734⟩,
  ⟨3688518,3961691⟩,
  ⟨3688471,3961648⟩,
  ⟨3688424,3961605⟩
]

theorem screenB546400Block11072_11104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11072 screenB546400Boundary11104 screenB546400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11072 screenB546400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11104_11136 : List CellEndpoint := [
  ⟨3688377,3961562⟩,
  ⟨3688330,3961519⟩,
  ⟨3688283,3961476⟩,
  ⟨3688236,3961433⟩,
  ⟨3688189,3961390⟩,
  ⟨3688143,3961347⟩,
  ⟨3688096,3961304⟩,
  ⟨3688049,3961261⟩,
  ⟨3688002,3961218⟩,
  ⟨3687955,3961175⟩,
  ⟨3687908,3961132⟩,
  ⟨3687861,3961089⟩,
  ⟨3687815,3961046⟩,
  ⟨3687768,3961003⟩,
  ⟨3687721,3960960⟩,
  ⟨3687674,3960917⟩,
  ⟨3687627,3960874⟩,
  ⟨3687580,3960831⟩,
  ⟨3687534,3960788⟩,
  ⟨3687487,3960745⟩,
  ⟨3687440,3960702⟩,
  ⟨3687393,3960659⟩,
  ⟨3687346,3960617⟩,
  ⟨3687299,3960574⟩,
  ⟨3687253,3960531⟩,
  ⟨3687206,3960488⟩,
  ⟨3687159,3960445⟩,
  ⟨3687112,3960402⟩,
  ⟨3687065,3960359⟩,
  ⟨3687019,3960316⟩,
  ⟨3686972,3960273⟩,
  ⟨3686925,3960230⟩
]

theorem screenB546400Block11104_11136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11104 screenB546400Boundary11136 screenB546400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11104 screenB546400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11136_11168 : List CellEndpoint := [
  ⟨3686878,3960188⟩,
  ⟨3686831,3960145⟩,
  ⟨3686785,3960102⟩,
  ⟨3686738,3960059⟩,
  ⟨3686691,3960016⟩,
  ⟨3686644,3959973⟩,
  ⟨3686598,3959930⟩,
  ⟨3686551,3959887⟩,
  ⟨3686504,3959845⟩,
  ⟨3686457,3959802⟩,
  ⟨3686411,3959759⟩,
  ⟨3686364,3959716⟩,
  ⟨3686317,3959673⟩,
  ⟨3686270,3959630⟩,
  ⟨3686224,3959587⟩,
  ⟨3686177,3959545⟩,
  ⟨3686130,3959502⟩,
  ⟨3686083,3959459⟩,
  ⟨3686037,3959416⟩,
  ⟨3685990,3959373⟩,
  ⟨3685943,3959330⟩,
  ⟨3685897,3959288⟩,
  ⟨3685850,3959245⟩,
  ⟨3685803,3959202⟩,
  ⟨3685756,3959159⟩,
  ⟨3685710,3959116⟩,
  ⟨3685663,3959074⟩,
  ⟨3685616,3959031⟩,
  ⟨3685570,3958988⟩,
  ⟨3685523,3958945⟩,
  ⟨3685476,3958902⟩,
  ⟨3685430,3958860⟩
]

theorem screenB546400Block11136_11168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11136 screenB546400Boundary11168 screenB546400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11136 screenB546400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11168_11200 : List CellEndpoint := [
  ⟨3685383,3958817⟩,
  ⟨3685336,3958774⟩,
  ⟨3685290,3958731⟩,
  ⟨3685243,3958689⟩,
  ⟨3685196,3958646⟩,
  ⟨3685150,3958603⟩,
  ⟨3685103,3958560⟩,
  ⟨3685056,3958518⟩,
  ⟨3685010,3958475⟩,
  ⟨3684963,3958432⟩,
  ⟨3684916,3958389⟩,
  ⟨3684870,3958347⟩,
  ⟨3684823,3958304⟩,
  ⟨3684776,3958261⟩,
  ⟨3684730,3958218⟩,
  ⟨3684683,3958176⟩,
  ⟨3684637,3958133⟩,
  ⟨3684590,3958090⟩,
  ⟨3684543,3958047⟩,
  ⟨3684497,3958005⟩,
  ⟨3684450,3957962⟩,
  ⟨3684403,3957919⟩,
  ⟨3684357,3957877⟩,
  ⟨3684310,3957834⟩,
  ⟨3684264,3957791⟩,
  ⟨3684217,3957749⟩,
  ⟨3684170,3957706⟩,
  ⟨3684124,3957663⟩,
  ⟨3684077,3957620⟩,
  ⟨3684031,3957578⟩,
  ⟨3683984,3957535⟩,
  ⟨3683938,3957492⟩
]

theorem screenB546400Block11168_11200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11168 screenB546400Boundary11200 screenB546400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11168 screenB546400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11200_11232 : List CellEndpoint := [
  ⟨3683891,3957450⟩,
  ⟨3683844,3957407⟩,
  ⟨3683798,3957364⟩,
  ⟨3683751,3957322⟩,
  ⟨3683705,3957279⟩,
  ⟨3683658,3957236⟩,
  ⟨3683612,3957194⟩,
  ⟨3683565,3957151⟩,
  ⟨3683519,3957108⟩,
  ⟨3683472,3957066⟩,
  ⟨3683426,3957023⟩,
  ⟨3683379,3956981⟩,
  ⟨3683332,3956938⟩,
  ⟨3683286,3956895⟩,
  ⟨3683239,3956853⟩,
  ⟨3683193,3956810⟩,
  ⟨3683146,3956767⟩,
  ⟨3683100,3956725⟩,
  ⟨3683053,3956682⟩,
  ⟨3683007,3956640⟩,
  ⟨3682960,3956597⟩,
  ⟨3682914,3956554⟩,
  ⟨3682867,3956512⟩,
  ⟨3682821,3956469⟩,
  ⟨3682774,3956427⟩,
  ⟨3682728,3956384⟩,
  ⟨3682681,3956341⟩,
  ⟨3682635,3956299⟩,
  ⟨3682588,3956256⟩,
  ⟨3682542,3956214⟩,
  ⟨3682496,3956171⟩,
  ⟨3682449,3956129⟩
]

theorem screenB546400Block11200_11232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11200 screenB546400Boundary11232 screenB546400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11200 screenB546400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11232_11264 : List CellEndpoint := [
  ⟨3682403,3956086⟩,
  ⟨3682356,3956044⟩,
  ⟨3682310,3956001⟩,
  ⟨3682263,3955958⟩,
  ⟨3682217,3955916⟩,
  ⟨3682170,3955873⟩,
  ⟨3682124,3955831⟩,
  ⟨3682077,3955788⟩,
  ⟨3682031,3955746⟩,
  ⟨3681985,3955703⟩,
  ⟨3681938,3955661⟩,
  ⟨3681892,3955618⟩,
  ⟨3681845,3955576⟩,
  ⟨3681799,3955533⟩,
  ⟨3681752,3955491⟩,
  ⟨3681706,3955448⟩,
  ⟨3681660,3955406⟩,
  ⟨3681613,3955363⟩,
  ⟨3681567,3955321⟩,
  ⟨3681520,3955278⟩,
  ⟨3681474,3955236⟩,
  ⟨3681428,3955193⟩,
  ⟨3681381,3955151⟩,
  ⟨3681335,3955108⟩,
  ⟨3681288,3955066⟩,
  ⟨3681242,3955023⟩,
  ⟨3681196,3954981⟩,
  ⟨3681149,3954938⟩,
  ⟨3681103,3954896⟩,
  ⟨3681057,3954853⟩,
  ⟨3681010,3954811⟩,
  ⟨3680964,3954768⟩
]

theorem screenB546400Block11232_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11232 screenB546400Boundary11264 screenB546400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11232 screenB546400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows10240_10304 : List CellEndpoint := screenB546400Rows10240_10272++screenB546400Rows10272_10304
theorem screenB546400Block10240_10304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary10304 screenB546400Rows10240_10304 :=
  screenB546400Block10240_10272.append screenB546400Block10272_10304

def screenB546400Rows10304_10368 : List CellEndpoint := screenB546400Rows10304_10336++screenB546400Rows10336_10368
theorem screenB546400Block10304_10368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10304 screenB546400Boundary10368 screenB546400Rows10304_10368 :=
  screenB546400Block10304_10336.append screenB546400Block10336_10368

def screenB546400Rows10240_10368 : List CellEndpoint := screenB546400Rows10240_10304++screenB546400Rows10304_10368
theorem screenB546400Block10240_10368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary10368 screenB546400Rows10240_10368 :=
  screenB546400Block10240_10304.append screenB546400Block10304_10368

def screenB546400Rows10368_10432 : List CellEndpoint := screenB546400Rows10368_10400++screenB546400Rows10400_10432
theorem screenB546400Block10368_10432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10368 screenB546400Boundary10432 screenB546400Rows10368_10432 :=
  screenB546400Block10368_10400.append screenB546400Block10400_10432

def screenB546400Rows10432_10496 : List CellEndpoint := screenB546400Rows10432_10464++screenB546400Rows10464_10496
theorem screenB546400Block10432_10496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10432 screenB546400Boundary10496 screenB546400Rows10432_10496 :=
  screenB546400Block10432_10464.append screenB546400Block10464_10496

def screenB546400Rows10368_10496 : List CellEndpoint := screenB546400Rows10368_10432++screenB546400Rows10432_10496
theorem screenB546400Block10368_10496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10368 screenB546400Boundary10496 screenB546400Rows10368_10496 :=
  screenB546400Block10368_10432.append screenB546400Block10432_10496

def screenB546400Rows10240_10496 : List CellEndpoint := screenB546400Rows10240_10368++screenB546400Rows10368_10496
theorem screenB546400Block10240_10496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary10496 screenB546400Rows10240_10496 :=
  screenB546400Block10240_10368.append screenB546400Block10368_10496

def screenB546400Rows10496_10560 : List CellEndpoint := screenB546400Rows10496_10528++screenB546400Rows10528_10560
theorem screenB546400Block10496_10560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10496 screenB546400Boundary10560 screenB546400Rows10496_10560 :=
  screenB546400Block10496_10528.append screenB546400Block10528_10560

def screenB546400Rows10560_10624 : List CellEndpoint := screenB546400Rows10560_10592++screenB546400Rows10592_10624
theorem screenB546400Block10560_10624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10560 screenB546400Boundary10624 screenB546400Rows10560_10624 :=
  screenB546400Block10560_10592.append screenB546400Block10592_10624

def screenB546400Rows10496_10624 : List CellEndpoint := screenB546400Rows10496_10560++screenB546400Rows10560_10624
theorem screenB546400Block10496_10624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10496 screenB546400Boundary10624 screenB546400Rows10496_10624 :=
  screenB546400Block10496_10560.append screenB546400Block10560_10624

def screenB546400Rows10624_10688 : List CellEndpoint := screenB546400Rows10624_10656++screenB546400Rows10656_10688
theorem screenB546400Block10624_10688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10624 screenB546400Boundary10688 screenB546400Rows10624_10688 :=
  screenB546400Block10624_10656.append screenB546400Block10656_10688

def screenB546400Rows10688_10752 : List CellEndpoint := screenB546400Rows10688_10720++screenB546400Rows10720_10752
theorem screenB546400Block10688_10752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10688 screenB546400Boundary10752 screenB546400Rows10688_10752 :=
  screenB546400Block10688_10720.append screenB546400Block10720_10752

def screenB546400Rows10624_10752 : List CellEndpoint := screenB546400Rows10624_10688++screenB546400Rows10688_10752
theorem screenB546400Block10624_10752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10624 screenB546400Boundary10752 screenB546400Rows10624_10752 :=
  screenB546400Block10624_10688.append screenB546400Block10688_10752

def screenB546400Rows10496_10752 : List CellEndpoint := screenB546400Rows10496_10624++screenB546400Rows10624_10752
theorem screenB546400Block10496_10752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10496 screenB546400Boundary10752 screenB546400Rows10496_10752 :=
  screenB546400Block10496_10624.append screenB546400Block10624_10752

def screenB546400Rows10240_10752 : List CellEndpoint := screenB546400Rows10240_10496++screenB546400Rows10496_10752
theorem screenB546400Block10240_10752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary10752 screenB546400Rows10240_10752 :=
  screenB546400Block10240_10496.append screenB546400Block10496_10752

def screenB546400Rows10752_10816 : List CellEndpoint := screenB546400Rows10752_10784++screenB546400Rows10784_10816
theorem screenB546400Block10752_10816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10752 screenB546400Boundary10816 screenB546400Rows10752_10816 :=
  screenB546400Block10752_10784.append screenB546400Block10784_10816

def screenB546400Rows10816_10880 : List CellEndpoint := screenB546400Rows10816_10848++screenB546400Rows10848_10880
theorem screenB546400Block10816_10880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10816 screenB546400Boundary10880 screenB546400Rows10816_10880 :=
  screenB546400Block10816_10848.append screenB546400Block10848_10880

def screenB546400Rows10752_10880 : List CellEndpoint := screenB546400Rows10752_10816++screenB546400Rows10816_10880
theorem screenB546400Block10752_10880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10752 screenB546400Boundary10880 screenB546400Rows10752_10880 :=
  screenB546400Block10752_10816.append screenB546400Block10816_10880

def screenB546400Rows10880_10944 : List CellEndpoint := screenB546400Rows10880_10912++screenB546400Rows10912_10944
theorem screenB546400Block10880_10944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10880 screenB546400Boundary10944 screenB546400Rows10880_10944 :=
  screenB546400Block10880_10912.append screenB546400Block10912_10944

def screenB546400Rows10944_11008 : List CellEndpoint := screenB546400Rows10944_10976++screenB546400Rows10976_11008
theorem screenB546400Block10944_11008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10944 screenB546400Boundary11008 screenB546400Rows10944_11008 :=
  screenB546400Block10944_10976.append screenB546400Block10976_11008

def screenB546400Rows10880_11008 : List CellEndpoint := screenB546400Rows10880_10944++screenB546400Rows10944_11008
theorem screenB546400Block10880_11008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10880 screenB546400Boundary11008 screenB546400Rows10880_11008 :=
  screenB546400Block10880_10944.append screenB546400Block10944_11008

def screenB546400Rows10752_11008 : List CellEndpoint := screenB546400Rows10752_10880++screenB546400Rows10880_11008
theorem screenB546400Block10752_11008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10752 screenB546400Boundary11008 screenB546400Rows10752_11008 :=
  screenB546400Block10752_10880.append screenB546400Block10880_11008

def screenB546400Rows11008_11072 : List CellEndpoint := screenB546400Rows11008_11040++screenB546400Rows11040_11072
theorem screenB546400Block11008_11072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11008 screenB546400Boundary11072 screenB546400Rows11008_11072 :=
  screenB546400Block11008_11040.append screenB546400Block11040_11072

def screenB546400Rows11072_11136 : List CellEndpoint := screenB546400Rows11072_11104++screenB546400Rows11104_11136
theorem screenB546400Block11072_11136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11072 screenB546400Boundary11136 screenB546400Rows11072_11136 :=
  screenB546400Block11072_11104.append screenB546400Block11104_11136

def screenB546400Rows11008_11136 : List CellEndpoint := screenB546400Rows11008_11072++screenB546400Rows11072_11136
theorem screenB546400Block11008_11136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11008 screenB546400Boundary11136 screenB546400Rows11008_11136 :=
  screenB546400Block11008_11072.append screenB546400Block11072_11136

def screenB546400Rows11136_11200 : List CellEndpoint := screenB546400Rows11136_11168++screenB546400Rows11168_11200
theorem screenB546400Block11136_11200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11136 screenB546400Boundary11200 screenB546400Rows11136_11200 :=
  screenB546400Block11136_11168.append screenB546400Block11168_11200

def screenB546400Rows11200_11264 : List CellEndpoint := screenB546400Rows11200_11232++screenB546400Rows11232_11264
theorem screenB546400Block11200_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11200 screenB546400Boundary11264 screenB546400Rows11200_11264 :=
  screenB546400Block11200_11232.append screenB546400Block11232_11264

def screenB546400Rows11136_11264 : List CellEndpoint := screenB546400Rows11136_11200++screenB546400Rows11200_11264
theorem screenB546400Block11136_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11136 screenB546400Boundary11264 screenB546400Rows11136_11264 :=
  screenB546400Block11136_11200.append screenB546400Block11200_11264

def screenB546400Rows11008_11264 : List CellEndpoint := screenB546400Rows11008_11136++screenB546400Rows11136_11264
theorem screenB546400Block11008_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11008 screenB546400Boundary11264 screenB546400Rows11008_11264 :=
  screenB546400Block11008_11136.append screenB546400Block11136_11264

def screenB546400Rows10752_11264 : List CellEndpoint := screenB546400Rows10752_11008++screenB546400Rows11008_11264
theorem screenB546400Block10752_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10752 screenB546400Boundary11264 screenB546400Rows10752_11264 :=
  screenB546400Block10752_11008.append screenB546400Block11008_11264

def screenB546400Rows10240_11264 : List CellEndpoint := screenB546400Rows10240_10752++screenB546400Rows10752_11264
theorem screenB546400Block10240_11264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary11264 screenB546400Rows10240_11264 :=
  screenB546400Block10240_10752.append screenB546400Block10752_11264

end V8.RealModel.ScreenGrid
