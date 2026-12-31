import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows12288_12320 : List CellEndpoint := [
  ⟨3663108,3938439⟩,
  ⟨3663065,3938400⟩,
  ⟨3663022,3938361⟩,
  ⟨3662980,3938322⟩,
  ⟨3662937,3938283⟩,
  ⟨3662894,3938244⟩,
  ⟨3662851,3938205⟩,
  ⟨3662808,3938166⟩,
  ⟨3662766,3938127⟩,
  ⟨3662723,3938088⟩,
  ⟨3662680,3938049⟩,
  ⟨3662637,3938010⟩,
  ⟨3662595,3937971⟩,
  ⟨3662552,3937932⟩,
  ⟨3662509,3937893⟩,
  ⟨3662466,3937854⟩,
  ⟨3662424,3937815⟩,
  ⟨3662381,3937776⟩,
  ⟨3662338,3937737⟩,
  ⟨3662295,3937698⟩,
  ⟨3662253,3937659⟩,
  ⟨3662210,3937620⟩,
  ⟨3662167,3937581⟩,
  ⟨3662125,3937542⟩,
  ⟨3662082,3937503⟩,
  ⟨3662039,3937464⟩,
  ⟨3661996,3937425⟩,
  ⟨3661954,3937386⟩,
  ⟨3661911,3937347⟩,
  ⟨3661868,3937308⟩,
  ⟨3661826,3937269⟩,
  ⟨3661783,3937230⟩
]

theorem screenA606900Block12288_12320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary12320 screenA606900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12288 screenA606900Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12320_12352 : List CellEndpoint := [
  ⟨3661740,3937191⟩,
  ⟨3661698,3937152⟩,
  ⟨3661655,3937113⟩,
  ⟨3661612,3937074⟩,
  ⟨3661569,3937035⟩,
  ⟨3661527,3936996⟩,
  ⟨3661484,3936957⟩,
  ⟨3661441,3936918⟩,
  ⟨3661399,3936879⟩,
  ⟨3661356,3936840⟩,
  ⟨3661313,3936801⟩,
  ⟨3661271,3936762⟩,
  ⟨3661228,3936723⟩,
  ⟨3661185,3936685⟩,
  ⟨3661143,3936646⟩,
  ⟨3661100,3936607⟩,
  ⟨3661058,3936568⟩,
  ⟨3661015,3936529⟩,
  ⟨3660972,3936490⟩,
  ⟨3660930,3936451⟩,
  ⟨3660887,3936412⟩,
  ⟨3660844,3936373⟩,
  ⟨3660802,3936334⟩,
  ⟨3660759,3936295⟩,
  ⟨3660716,3936256⟩,
  ⟨3660674,3936218⟩,
  ⟨3660631,3936179⟩,
  ⟨3660589,3936140⟩,
  ⟨3660546,3936101⟩,
  ⟨3660503,3936062⟩,
  ⟨3660461,3936023⟩,
  ⟨3660418,3935984⟩
]

theorem screenA606900Block12320_12352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12320 screenA606900Boundary12352 screenA606900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12320 screenA606900Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12352_12384 : List CellEndpoint := [
  ⟨3660375,3935945⟩,
  ⟨3660333,3935906⟩,
  ⟨3660290,3935868⟩,
  ⟨3660248,3935829⟩,
  ⟨3660205,3935790⟩,
  ⟨3660162,3935751⟩,
  ⟨3660120,3935712⟩,
  ⟨3660077,3935673⟩,
  ⟨3660035,3935634⟩,
  ⟨3659992,3935596⟩,
  ⟨3659950,3935557⟩,
  ⟨3659907,3935518⟩,
  ⟨3659864,3935479⟩,
  ⟨3659822,3935440⟩,
  ⟨3659779,3935401⟩,
  ⟨3659737,3935362⟩,
  ⟨3659694,3935324⟩,
  ⟨3659652,3935285⟩,
  ⟨3659609,3935246⟩,
  ⟨3659566,3935207⟩,
  ⟨3659524,3935168⟩,
  ⟨3659481,3935129⟩,
  ⟨3659439,3935091⟩,
  ⟨3659396,3935052⟩,
  ⟨3659354,3935013⟩,
  ⟨3659311,3934974⟩,
  ⟨3659269,3934935⟩,
  ⟨3659226,3934897⟩,
  ⟨3659183,3934858⟩,
  ⟨3659141,3934819⟩,
  ⟨3659098,3934780⟩,
  ⟨3659056,3934741⟩
]

theorem screenA606900Block12352_12384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12352 screenA606900Boundary12384 screenA606900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12352 screenA606900Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12384_12416 : List CellEndpoint := [
  ⟨3659013,3934703⟩,
  ⟨3658971,3934664⟩,
  ⟨3658928,3934625⟩,
  ⟨3658886,3934586⟩,
  ⟨3658843,3934547⟩,
  ⟨3658801,3934509⟩,
  ⟨3658758,3934470⟩,
  ⟨3658716,3934431⟩,
  ⟨3658673,3934392⟩,
  ⟨3658631,3934354⟩,
  ⟨3658588,3934315⟩,
  ⟨3658546,3934276⟩,
  ⟨3658503,3934237⟩,
  ⟨3658461,3934199⟩,
  ⟨3658418,3934160⟩,
  ⟨3658376,3934121⟩,
  ⟨3658333,3934082⟩,
  ⟨3658291,3934044⟩,
  ⟨3658248,3934005⟩,
  ⟨3658206,3933966⟩,
  ⟨3658163,3933927⟩,
  ⟨3658121,3933889⟩,
  ⟨3658078,3933850⟩,
  ⟨3658036,3933811⟩,
  ⟨3657993,3933772⟩,
  ⟨3657951,3933734⟩,
  ⟨3657909,3933695⟩,
  ⟨3657866,3933656⟩,
  ⟨3657824,3933618⟩,
  ⟨3657781,3933579⟩,
  ⟨3657739,3933540⟩,
  ⟨3657696,3933501⟩
]

theorem screenA606900Block12384_12416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12384 screenA606900Boundary12416 screenA606900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12384 screenA606900Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12416_12448 : List CellEndpoint := [
  ⟨3657654,3933463⟩,
  ⟨3657611,3933424⟩,
  ⟨3657569,3933385⟩,
  ⟨3657527,3933347⟩,
  ⟨3657484,3933308⟩,
  ⟨3657442,3933269⟩,
  ⟨3657399,3933231⟩,
  ⟨3657357,3933192⟩,
  ⟨3657314,3933153⟩,
  ⟨3657272,3933115⟩,
  ⟨3657230,3933076⟩,
  ⟨3657187,3933037⟩,
  ⟨3657145,3932999⟩,
  ⟨3657102,3932960⟩,
  ⟨3657060,3932921⟩,
  ⟨3657018,3932883⟩,
  ⟨3656975,3932844⟩,
  ⟨3656933,3932805⟩,
  ⟨3656890,3932767⟩,
  ⟨3656848,3932728⟩,
  ⟨3656806,3932689⟩,
  ⟨3656763,3932651⟩,
  ⟨3656721,3932612⟩,
  ⟨3656679,3932573⟩,
  ⟨3656636,3932535⟩,
  ⟨3656594,3932496⟩,
  ⟨3656551,3932457⟩,
  ⟨3656509,3932419⟩,
  ⟨3656467,3932380⟩,
  ⟨3656424,3932342⟩,
  ⟨3656382,3932303⟩,
  ⟨3656340,3932264⟩
]

theorem screenA606900Block12416_12448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12416 screenA606900Boundary12448 screenA606900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12416 screenA606900Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12448_12480 : List CellEndpoint := [
  ⟨3656297,3932226⟩,
  ⟨3656255,3932187⟩,
  ⟨3656213,3932149⟩,
  ⟨3656170,3932110⟩,
  ⟨3656128,3932071⟩,
  ⟨3656086,3932033⟩,
  ⟨3656043,3931994⟩,
  ⟨3656001,3931956⟩,
  ⟨3655959,3931917⟩,
  ⟨3655916,3931878⟩,
  ⟨3655874,3931840⟩,
  ⟨3655832,3931801⟩,
  ⟨3655789,3931763⟩,
  ⟨3655747,3931724⟩,
  ⟨3655705,3931685⟩,
  ⟨3655662,3931647⟩,
  ⟨3655620,3931608⟩,
  ⟨3655578,3931570⟩,
  ⟨3655536,3931531⟩,
  ⟨3655493,3931493⟩,
  ⟨3655451,3931454⟩,
  ⟨3655409,3931415⟩,
  ⟨3655366,3931377⟩,
  ⟨3655324,3931338⟩,
  ⟨3655282,3931300⟩,
  ⟨3655240,3931261⟩,
  ⟨3655197,3931223⟩,
  ⟨3655155,3931184⟩,
  ⟨3655113,3931146⟩,
  ⟨3655070,3931107⟩,
  ⟨3655028,3931069⟩,
  ⟨3654986,3931030⟩
]

theorem screenA606900Block12448_12480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12448 screenA606900Boundary12480 screenA606900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12448 screenA606900Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12480_12512 : List CellEndpoint := [
  ⟨3654944,3930992⟩,
  ⟨3654901,3930953⟩,
  ⟨3654859,3930914⟩,
  ⟨3654817,3930876⟩,
  ⟨3654775,3930837⟩,
  ⟨3654732,3930799⟩,
  ⟨3654690,3930760⟩,
  ⟨3654648,3930722⟩,
  ⟨3654606,3930683⟩,
  ⟨3654563,3930645⟩,
  ⟨3654521,3930606⟩,
  ⟨3654479,3930568⟩,
  ⟨3654437,3930529⟩,
  ⟨3654395,3930491⟩,
  ⟨3654352,3930452⟩,
  ⟨3654310,3930414⟩,
  ⟨3654268,3930376⟩,
  ⟨3654226,3930337⟩,
  ⟨3654184,3930299⟩,
  ⟨3654141,3930260⟩,
  ⟨3654099,3930222⟩,
  ⟨3654057,3930183⟩,
  ⟨3654015,3930145⟩,
  ⟨3653973,3930106⟩,
  ⟨3653930,3930068⟩,
  ⟨3653888,3930029⟩,
  ⟨3653846,3929991⟩,
  ⟨3653804,3929952⟩,
  ⟨3653762,3929914⟩,
  ⟨3653719,3929875⟩,
  ⟨3653677,3929837⟩,
  ⟨3653635,3929799⟩
]

theorem screenA606900Block12480_12512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12480 screenA606900Boundary12512 screenA606900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12480 screenA606900Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12512_12544 : List CellEndpoint := [
  ⟨3653593,3929760⟩,
  ⟨3653551,3929722⟩,
  ⟨3653509,3929683⟩,
  ⟨3653466,3929645⟩,
  ⟨3653424,3929606⟩,
  ⟨3653382,3929568⟩,
  ⟨3653340,3929530⟩,
  ⟨3653298,3929491⟩,
  ⟨3653256,3929453⟩,
  ⟨3653213,3929414⟩,
  ⟨3653171,3929376⟩,
  ⟨3653129,3929338⟩,
  ⟨3653087,3929299⟩,
  ⟨3653045,3929261⟩,
  ⟨3653003,3929222⟩,
  ⟨3652961,3929184⟩,
  ⟨3652918,3929146⟩,
  ⟨3652876,3929107⟩,
  ⟨3652834,3929069⟩,
  ⟨3652792,3929030⟩,
  ⟨3652750,3928992⟩,
  ⟨3652708,3928954⟩,
  ⟨3652666,3928915⟩,
  ⟨3652623,3928877⟩,
  ⟨3652581,3928838⟩,
  ⟨3652539,3928800⟩,
  ⟨3652497,3928762⟩,
  ⟨3652455,3928723⟩,
  ⟨3652413,3928685⟩,
  ⟨3652371,3928647⟩,
  ⟨3652329,3928608⟩,
  ⟨3652287,3928570⟩
]

theorem screenA606900Block12512_12544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12512 screenA606900Boundary12544 screenA606900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12512 screenA606900Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12544_12576 : List CellEndpoint := [
  ⟨3652245,3928532⟩,
  ⟨3652202,3928493⟩,
  ⟨3652160,3928455⟩,
  ⟨3652118,3928417⟩,
  ⟨3652076,3928378⟩,
  ⟨3652034,3928340⟩,
  ⟨3651992,3928302⟩,
  ⟨3651950,3928263⟩,
  ⟨3651908,3928225⟩,
  ⟨3651866,3928187⟩,
  ⟨3651824,3928148⟩,
  ⟨3651782,3928110⟩,
  ⟨3651740,3928072⟩,
  ⟨3651698,3928033⟩,
  ⟨3651655,3927995⟩,
  ⟨3651613,3927957⟩,
  ⟨3651571,3927918⟩,
  ⟨3651529,3927880⟩,
  ⟨3651487,3927842⟩,
  ⟨3651445,3927803⟩,
  ⟨3651403,3927765⟩,
  ⟨3651361,3927727⟩,
  ⟨3651319,3927689⟩,
  ⟨3651277,3927650⟩,
  ⟨3651235,3927612⟩,
  ⟨3651193,3927574⟩,
  ⟨3651151,3927535⟩,
  ⟨3651109,3927497⟩,
  ⟨3651067,3927459⟩,
  ⟨3651025,3927421⟩,
  ⟨3650983,3927382⟩,
  ⟨3650941,3927344⟩
]

theorem screenA606900Block12544_12576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12544 screenA606900Boundary12576 screenA606900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12544 screenA606900Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12576_12608 : List CellEndpoint := [
  ⟨3650899,3927306⟩,
  ⟨3650857,3927268⟩,
  ⟨3650815,3927229⟩,
  ⟨3650773,3927191⟩,
  ⟨3650731,3927153⟩,
  ⟨3650689,3927115⟩,
  ⟨3650647,3927076⟩,
  ⟨3650605,3927038⟩,
  ⟨3650563,3927000⟩,
  ⟨3650521,3926962⟩,
  ⟨3650479,3926923⟩,
  ⟨3650437,3926885⟩,
  ⟨3650395,3926847⟩,
  ⟨3650353,3926809⟩,
  ⟨3650311,3926770⟩,
  ⟨3650269,3926732⟩,
  ⟨3650227,3926694⟩,
  ⟨3650185,3926656⟩,
  ⟨3650143,3926617⟩,
  ⟨3650101,3926579⟩,
  ⟨3650059,3926541⟩,
  ⟨3650017,3926503⟩,
  ⟨3649975,3926465⟩,
  ⟨3649933,3926426⟩,
  ⟨3649892,3926388⟩,
  ⟨3649850,3926350⟩,
  ⟨3649808,3926312⟩,
  ⟨3649766,3926274⟩,
  ⟨3649724,3926235⟩,
  ⟨3649682,3926197⟩,
  ⟨3649640,3926159⟩,
  ⟨3649598,3926121⟩
]

theorem screenA606900Block12576_12608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12576 screenA606900Boundary12608 screenA606900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12576 screenA606900Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12608_12640 : List CellEndpoint := [
  ⟨3649556,3926083⟩,
  ⟨3649514,3926045⟩,
  ⟨3649472,3926006⟩,
  ⟨3649430,3925968⟩,
  ⟨3649388,3925930⟩,
  ⟨3649347,3925892⟩,
  ⟨3649305,3925854⟩,
  ⟨3649263,3925816⟩,
  ⟨3649221,3925777⟩,
  ⟨3649179,3925739⟩,
  ⟨3649137,3925701⟩,
  ⟨3649095,3925663⟩,
  ⟨3649053,3925625⟩,
  ⟨3649011,3925587⟩,
  ⟨3648970,3925549⟩,
  ⟨3648928,3925510⟩,
  ⟨3648886,3925472⟩,
  ⟨3648844,3925434⟩,
  ⟨3648802,3925396⟩,
  ⟨3648760,3925358⟩,
  ⟨3648718,3925320⟩,
  ⟨3648676,3925282⟩,
  ⟨3648635,3925244⟩,
  ⟨3648593,3925205⟩,
  ⟨3648551,3925167⟩,
  ⟨3648509,3925129⟩,
  ⟨3648467,3925091⟩,
  ⟨3648425,3925053⟩,
  ⟨3648383,3925015⟩,
  ⟨3648342,3924977⟩,
  ⟨3648300,3924939⟩,
  ⟨3648258,3924901⟩
]

theorem screenA606900Block12608_12640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12608 screenA606900Boundary12640 screenA606900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12608 screenA606900Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12640_12672 : List CellEndpoint := [
  ⟨3648216,3924863⟩,
  ⟨3648174,3924824⟩,
  ⟨3648132,3924786⟩,
  ⟨3648091,3924748⟩,
  ⟨3648049,3924710⟩,
  ⟨3648007,3924672⟩,
  ⟨3647965,3924634⟩,
  ⟨3647923,3924596⟩,
  ⟨3647882,3924558⟩,
  ⟨3647840,3924520⟩,
  ⟨3647798,3924482⟩,
  ⟨3647756,3924444⟩,
  ⟨3647714,3924406⟩,
  ⟨3647673,3924368⟩,
  ⟨3647631,3924330⟩,
  ⟨3647589,3924291⟩,
  ⟨3647547,3924253⟩,
  ⟨3647505,3924215⟩,
  ⟨3647464,3924177⟩,
  ⟨3647422,3924139⟩,
  ⟨3647380,3924101⟩,
  ⟨3647338,3924063⟩,
  ⟨3647296,3924025⟩,
  ⟨3647255,3923987⟩,
  ⟨3647213,3923949⟩,
  ⟨3647171,3923911⟩,
  ⟨3647129,3923873⟩,
  ⟨3647088,3923835⟩,
  ⟨3647046,3923797⟩,
  ⟨3647004,3923759⟩,
  ⟨3646962,3923721⟩,
  ⟨3646921,3923683⟩
]

theorem screenA606900Block12640_12672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12640 screenA606900Boundary12672 screenA606900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12640 screenA606900Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12672_12704 : List CellEndpoint := [
  ⟨3646879,3923645⟩,
  ⟨3646837,3923607⟩,
  ⟨3646795,3923569⟩,
  ⟨3646754,3923531⟩,
  ⟨3646712,3923493⟩,
  ⟨3646670,3923455⟩,
  ⟨3646628,3923417⟩,
  ⟨3646587,3923379⟩,
  ⟨3646545,3923341⟩,
  ⟨3646503,3923303⟩,
  ⟨3646461,3923265⟩,
  ⟨3646420,3923227⟩,
  ⟨3646378,3923189⟩,
  ⟨3646336,3923151⟩,
  ⟨3646295,3923113⟩,
  ⟨3646253,3923075⟩,
  ⟨3646211,3923037⟩,
  ⟨3646169,3922999⟩,
  ⟨3646128,3922961⟩,
  ⟨3646086,3922923⟩,
  ⟨3646044,3922885⟩,
  ⟨3646003,3922847⟩,
  ⟨3645961,3922810⟩,
  ⟨3645919,3922772⟩,
  ⟨3645877,3922734⟩,
  ⟨3645836,3922696⟩,
  ⟨3645794,3922658⟩,
  ⟨3645752,3922620⟩,
  ⟨3645711,3922582⟩,
  ⟨3645669,3922544⟩,
  ⟨3645627,3922506⟩,
  ⟨3645586,3922468⟩
]

theorem screenA606900Block12672_12704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12672 screenA606900Boundary12704 screenA606900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12672 screenA606900Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12704_12736 : List CellEndpoint := [
  ⟨3645544,3922430⟩,
  ⟨3645502,3922392⟩,
  ⟨3645461,3922354⟩,
  ⟨3645419,3922316⟩,
  ⟨3645377,3922279⟩,
  ⟨3645336,3922241⟩,
  ⟨3645294,3922203⟩,
  ⟨3645252,3922165⟩,
  ⟨3645211,3922127⟩,
  ⟨3645169,3922089⟩,
  ⟨3645127,3922051⟩,
  ⟨3645086,3922013⟩,
  ⟨3645044,3921975⟩,
  ⟨3645002,3921937⟩,
  ⟨3644961,3921900⟩,
  ⟨3644919,3921862⟩,
  ⟨3644878,3921824⟩,
  ⟨3644836,3921786⟩,
  ⟨3644794,3921748⟩,
  ⟨3644753,3921710⟩,
  ⟨3644711,3921672⟩,
  ⟨3644669,3921634⟩,
  ⟨3644628,3921597⟩,
  ⟨3644586,3921559⟩,
  ⟨3644545,3921521⟩,
  ⟨3644503,3921483⟩,
  ⟨3644461,3921445⟩,
  ⟨3644420,3921407⟩,
  ⟨3644378,3921369⟩,
  ⟨3644337,3921332⟩,
  ⟨3644295,3921294⟩,
  ⟨3644253,3921256⟩
]

theorem screenA606900Block12704_12736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12704 screenA606900Boundary12736 screenA606900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12704 screenA606900Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12736_12768 : List CellEndpoint := [
  ⟨3644212,3921218⟩,
  ⟨3644170,3921180⟩,
  ⟨3644129,3921142⟩,
  ⟨3644087,3921105⟩,
  ⟨3644046,3921067⟩,
  ⟨3644004,3921029⟩,
  ⟨3643962,3920991⟩,
  ⟨3643921,3920953⟩,
  ⟨3643879,3920916⟩,
  ⟨3643838,3920878⟩,
  ⟨3643796,3920840⟩,
  ⟨3643755,3920802⟩,
  ⟨3643713,3920764⟩,
  ⟨3643671,3920727⟩,
  ⟨3643630,3920689⟩,
  ⟨3643588,3920651⟩,
  ⟨3643547,3920613⟩,
  ⟨3643505,3920575⟩,
  ⟨3643464,3920538⟩,
  ⟨3643422,3920500⟩,
  ⟨3643381,3920462⟩,
  ⟨3643339,3920424⟩,
  ⟨3643298,3920386⟩,
  ⟨3643256,3920349⟩,
  ⟨3643215,3920311⟩,
  ⟨3643173,3920273⟩,
  ⟨3643132,3920235⟩,
  ⟨3643090,3920198⟩,
  ⟨3643048,3920160⟩,
  ⟨3643007,3920122⟩,
  ⟨3642965,3920084⟩,
  ⟨3642924,3920047⟩
]

theorem screenA606900Block12736_12768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12736 screenA606900Boundary12768 screenA606900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12736 screenA606900Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12768_12800 : List CellEndpoint := [
  ⟨3642882,3920009⟩,
  ⟨3642841,3919971⟩,
  ⟨3642799,3919933⟩,
  ⟨3642758,3919896⟩,
  ⟨3642717,3919858⟩,
  ⟨3642675,3919820⟩,
  ⟨3642634,3919782⟩,
  ⟨3642592,3919745⟩,
  ⟨3642551,3919707⟩,
  ⟨3642509,3919669⟩,
  ⟨3642468,3919631⟩,
  ⟨3642426,3919594⟩,
  ⟨3642385,3919556⟩,
  ⟨3642343,3919518⟩,
  ⟨3642302,3919481⟩,
  ⟨3642260,3919443⟩,
  ⟨3642219,3919405⟩,
  ⟨3642177,3919367⟩,
  ⟨3642136,3919330⟩,
  ⟨3642094,3919292⟩,
  ⟨3642053,3919254⟩,
  ⟨3642012,3919217⟩,
  ⟨3641970,3919179⟩,
  ⟨3641929,3919141⟩,
  ⟨3641887,3919104⟩,
  ⟨3641846,3919066⟩,
  ⟨3641804,3919028⟩,
  ⟨3641763,3918990⟩,
  ⟨3641721,3918953⟩,
  ⟨3641680,3918915⟩,
  ⟨3641639,3918877⟩,
  ⟨3641597,3918840⟩
]

theorem screenA606900Block12768_12800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12768 screenA606900Boundary12800 screenA606900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12768 screenA606900Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12288_12352 : List CellEndpoint := screenA606900Rows12288_12320++screenA606900Rows12320_12352
theorem screenA606900Block12288_12352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary12352 screenA606900Rows12288_12352 :=
  screenA606900Block12288_12320.append screenA606900Block12320_12352

def screenA606900Rows12352_12416 : List CellEndpoint := screenA606900Rows12352_12384++screenA606900Rows12384_12416
theorem screenA606900Block12352_12416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12352 screenA606900Boundary12416 screenA606900Rows12352_12416 :=
  screenA606900Block12352_12384.append screenA606900Block12384_12416

def screenA606900Rows12288_12416 : List CellEndpoint := screenA606900Rows12288_12352++screenA606900Rows12352_12416
theorem screenA606900Block12288_12416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary12416 screenA606900Rows12288_12416 :=
  screenA606900Block12288_12352.append screenA606900Block12352_12416

def screenA606900Rows12416_12480 : List CellEndpoint := screenA606900Rows12416_12448++screenA606900Rows12448_12480
theorem screenA606900Block12416_12480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12416 screenA606900Boundary12480 screenA606900Rows12416_12480 :=
  screenA606900Block12416_12448.append screenA606900Block12448_12480

def screenA606900Rows12480_12544 : List CellEndpoint := screenA606900Rows12480_12512++screenA606900Rows12512_12544
theorem screenA606900Block12480_12544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12480 screenA606900Boundary12544 screenA606900Rows12480_12544 :=
  screenA606900Block12480_12512.append screenA606900Block12512_12544

def screenA606900Rows12416_12544 : List CellEndpoint := screenA606900Rows12416_12480++screenA606900Rows12480_12544
theorem screenA606900Block12416_12544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12416 screenA606900Boundary12544 screenA606900Rows12416_12544 :=
  screenA606900Block12416_12480.append screenA606900Block12480_12544

def screenA606900Rows12288_12544 : List CellEndpoint := screenA606900Rows12288_12416++screenA606900Rows12416_12544
theorem screenA606900Block12288_12544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary12544 screenA606900Rows12288_12544 :=
  screenA606900Block12288_12416.append screenA606900Block12416_12544

def screenA606900Rows12544_12608 : List CellEndpoint := screenA606900Rows12544_12576++screenA606900Rows12576_12608
theorem screenA606900Block12544_12608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12544 screenA606900Boundary12608 screenA606900Rows12544_12608 :=
  screenA606900Block12544_12576.append screenA606900Block12576_12608

def screenA606900Rows12608_12672 : List CellEndpoint := screenA606900Rows12608_12640++screenA606900Rows12640_12672
theorem screenA606900Block12608_12672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12608 screenA606900Boundary12672 screenA606900Rows12608_12672 :=
  screenA606900Block12608_12640.append screenA606900Block12640_12672

def screenA606900Rows12544_12672 : List CellEndpoint := screenA606900Rows12544_12608++screenA606900Rows12608_12672
theorem screenA606900Block12544_12672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12544 screenA606900Boundary12672 screenA606900Rows12544_12672 :=
  screenA606900Block12544_12608.append screenA606900Block12608_12672

def screenA606900Rows12672_12736 : List CellEndpoint := screenA606900Rows12672_12704++screenA606900Rows12704_12736
theorem screenA606900Block12672_12736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12672 screenA606900Boundary12736 screenA606900Rows12672_12736 :=
  screenA606900Block12672_12704.append screenA606900Block12704_12736

def screenA606900Rows12736_12800 : List CellEndpoint := screenA606900Rows12736_12768++screenA606900Rows12768_12800
theorem screenA606900Block12736_12800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12736 screenA606900Boundary12800 screenA606900Rows12736_12800 :=
  screenA606900Block12736_12768.append screenA606900Block12768_12800

def screenA606900Rows12672_12800 : List CellEndpoint := screenA606900Rows12672_12736++screenA606900Rows12736_12800
theorem screenA606900Block12672_12800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12672 screenA606900Boundary12800 screenA606900Rows12672_12800 :=
  screenA606900Block12672_12736.append screenA606900Block12736_12800

def screenA606900Rows12544_12800 : List CellEndpoint := screenA606900Rows12544_12672++screenA606900Rows12672_12800
theorem screenA606900Block12544_12800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12544 screenA606900Boundary12800 screenA606900Rows12544_12800 :=
  screenA606900Block12544_12672.append screenA606900Block12672_12800

def screenA606900Rows12288_12800 : List CellEndpoint := screenA606900Rows12288_12544++screenA606900Rows12544_12800
theorem screenA606900Block12288_12800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary12800 screenA606900Rows12288_12800 :=
  screenA606900Block12288_12544.append screenA606900Block12544_12800

end V8.RealModel.ScreenGrid
