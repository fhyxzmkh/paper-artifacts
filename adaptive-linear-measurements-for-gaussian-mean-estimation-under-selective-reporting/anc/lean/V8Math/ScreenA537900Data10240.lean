import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows10240_10272 : List CellEndpoint := [
  ⟨3726174,3996331⟩,
  ⟨3726124,3996285⟩,
  ⟨3726074,3996238⟩,
  ⟨3726023,3996192⟩,
  ⟨3725973,3996146⟩,
  ⟨3725923,3996100⟩,
  ⟨3725873,3996054⟩,
  ⟨3725823,3996007⟩,
  ⟨3725773,3995961⟩,
  ⟨3725723,3995915⟩,
  ⟨3725673,3995869⟩,
  ⟨3725623,3995822⟩,
  ⟨3725572,3995776⟩,
  ⟨3725522,3995730⟩,
  ⟨3725472,3995684⟩,
  ⟨3725422,3995638⟩,
  ⟨3725372,3995591⟩,
  ⟨3725322,3995545⟩,
  ⟨3725272,3995499⟩,
  ⟨3725222,3995453⟩,
  ⟨3725172,3995407⟩,
  ⟨3725122,3995360⟩,
  ⟨3725072,3995314⟩,
  ⟨3725022,3995268⟩,
  ⟨3724972,3995222⟩,
  ⟨3724922,3995176⟩,
  ⟨3724872,3995130⟩,
  ⟨3724822,3995083⟩,
  ⟨3724772,3995037⟩,
  ⟨3724722,3994991⟩,
  ⟨3724672,3994945⟩,
  ⟨3724622,3994899⟩
]

theorem screenA537900Block10240_10272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary10272 screenA537900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10240 screenA537900Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10272_10304 : List CellEndpoint := [
  ⟨3724572,3994853⟩,
  ⟨3724522,3994807⟩,
  ⟨3724472,3994760⟩,
  ⟨3724422,3994714⟩,
  ⟨3724372,3994668⟩,
  ⟨3724322,3994622⟩,
  ⟨3724272,3994576⟩,
  ⟨3724222,3994530⟩,
  ⟨3724172,3994484⟩,
  ⟨3724122,3994438⟩,
  ⟨3724072,3994392⟩,
  ⟨3724022,3994346⟩,
  ⟨3723972,3994299⟩,
  ⟨3723922,3994253⟩,
  ⟨3723872,3994207⟩,
  ⟨3723822,3994161⟩,
  ⟨3723772,3994115⟩,
  ⟨3723722,3994069⟩,
  ⟨3723672,3994023⟩,
  ⟨3723622,3993977⟩,
  ⟨3723572,3993931⟩,
  ⟨3723522,3993885⟩,
  ⟨3723472,3993839⟩,
  ⟨3723423,3993793⟩,
  ⟨3723373,3993747⟩,
  ⟨3723323,3993701⟩,
  ⟨3723273,3993655⟩,
  ⟨3723223,3993609⟩,
  ⟨3723173,3993563⟩,
  ⟨3723123,3993517⟩,
  ⟨3723073,3993471⟩,
  ⟨3723023,3993425⟩
]

theorem screenA537900Block10272_10304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10272 screenA537900Boundary10304 screenA537900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10272 screenA537900Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10304_10336 : List CellEndpoint := [
  ⟨3722973,3993379⟩,
  ⟨3722924,3993333⟩,
  ⟨3722874,3993287⟩,
  ⟨3722824,3993241⟩,
  ⟨3722774,3993195⟩,
  ⟨3722724,3993149⟩,
  ⟨3722674,3993103⟩,
  ⟨3722624,3993057⟩,
  ⟨3722574,3993011⟩,
  ⟨3722525,3992965⟩,
  ⟨3722475,3992919⟩,
  ⟨3722425,3992873⟩,
  ⟨3722375,3992827⟩,
  ⟨3722325,3992781⟩,
  ⟨3722275,3992735⟩,
  ⟨3722226,3992689⟩,
  ⟨3722176,3992643⟩,
  ⟨3722126,3992597⟩,
  ⟨3722076,3992551⟩,
  ⟨3722026,3992505⟩,
  ⟨3721977,3992459⟩,
  ⟨3721927,3992413⟩,
  ⟨3721877,3992368⟩,
  ⟨3721827,3992322⟩,
  ⟨3721777,3992276⟩,
  ⟨3721728,3992230⟩,
  ⟨3721678,3992184⟩,
  ⟨3721628,3992138⟩,
  ⟨3721578,3992092⟩,
  ⟨3721528,3992046⟩,
  ⟨3721479,3992000⟩,
  ⟨3721429,3991954⟩
]

theorem screenA537900Block10304_10336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10304 screenA537900Boundary10336 screenA537900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10304 screenA537900Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10336_10368 : List CellEndpoint := [
  ⟨3721379,3991909⟩,
  ⟨3721329,3991863⟩,
  ⟨3721280,3991817⟩,
  ⟨3721230,3991771⟩,
  ⟨3721180,3991725⟩,
  ⟨3721130,3991679⟩,
  ⟨3721081,3991633⟩,
  ⟨3721031,3991588⟩,
  ⟨3720981,3991542⟩,
  ⟨3720932,3991496⟩,
  ⟨3720882,3991450⟩,
  ⟨3720832,3991404⟩,
  ⟨3720782,3991358⟩,
  ⟨3720733,3991313⟩,
  ⟨3720683,3991267⟩,
  ⟨3720633,3991221⟩,
  ⟨3720584,3991175⟩,
  ⟨3720534,3991129⟩,
  ⟨3720484,3991083⟩,
  ⟨3720435,3991038⟩,
  ⟨3720385,3990992⟩,
  ⟨3720335,3990946⟩,
  ⟨3720285,3990900⟩,
  ⟨3720236,3990854⟩,
  ⟨3720186,3990809⟩,
  ⟨3720136,3990763⟩,
  ⟨3720087,3990717⟩,
  ⟨3720037,3990671⟩,
  ⟨3719988,3990626⟩,
  ⟨3719938,3990580⟩,
  ⟨3719888,3990534⟩,
  ⟨3719839,3990488⟩
]

theorem screenA537900Block10336_10368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10336 screenA537900Boundary10368 screenA537900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10336 screenA537900Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10368_10400 : List CellEndpoint := [
  ⟨3719789,3990443⟩,
  ⟨3719739,3990397⟩,
  ⟨3719690,3990351⟩,
  ⟨3719640,3990305⟩,
  ⟨3719590,3990260⟩,
  ⟨3719541,3990214⟩,
  ⟨3719491,3990168⟩,
  ⟨3719442,3990122⟩,
  ⟨3719392,3990077⟩,
  ⟨3719342,3990031⟩,
  ⟨3719293,3989985⟩,
  ⟨3719243,3989940⟩,
  ⟨3719194,3989894⟩,
  ⟨3719144,3989848⟩,
  ⟨3719095,3989802⟩,
  ⟨3719045,3989757⟩,
  ⟨3718995,3989711⟩,
  ⟨3718946,3989665⟩,
  ⟨3718896,3989620⟩,
  ⟨3718847,3989574⟩,
  ⟨3718797,3989528⟩,
  ⟨3718748,3989483⟩,
  ⟨3718698,3989437⟩,
  ⟨3718649,3989391⟩,
  ⟨3718599,3989346⟩,
  ⟨3718549,3989300⟩,
  ⟨3718500,3989254⟩,
  ⟨3718450,3989209⟩,
  ⟨3718401,3989163⟩,
  ⟨3718351,3989117⟩,
  ⟨3718302,3989072⟩,
  ⟨3718252,3989026⟩
]

theorem screenA537900Block10368_10400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10368 screenA537900Boundary10400 screenA537900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10368 screenA537900Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10400_10432 : List CellEndpoint := [
  ⟨3718203,3988981⟩,
  ⟨3718153,3988935⟩,
  ⟨3718104,3988889⟩,
  ⟨3718054,3988844⟩,
  ⟨3718005,3988798⟩,
  ⟨3717955,3988753⟩,
  ⟨3717906,3988707⟩,
  ⟨3717856,3988661⟩,
  ⟨3717807,3988616⟩,
  ⟨3717757,3988570⟩,
  ⟨3717708,3988525⟩,
  ⟨3717659,3988479⟩,
  ⟨3717609,3988433⟩,
  ⟨3717560,3988388⟩,
  ⟨3717510,3988342⟩,
  ⟨3717461,3988297⟩,
  ⟨3717411,3988251⟩,
  ⟨3717362,3988206⟩,
  ⟨3717312,3988160⟩,
  ⟨3717263,3988114⟩,
  ⟨3717214,3988069⟩,
  ⟨3717164,3988023⟩,
  ⟨3717115,3987978⟩,
  ⟨3717065,3987932⟩,
  ⟨3717016,3987887⟩,
  ⟨3716966,3987841⟩,
  ⟨3716917,3987796⟩,
  ⟨3716868,3987750⟩,
  ⟨3716818,3987705⟩,
  ⟨3716769,3987659⟩,
  ⟨3716719,3987614⟩,
  ⟨3716670,3987568⟩
]

theorem screenA537900Block10400_10432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10400 screenA537900Boundary10432 screenA537900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10400 screenA537900Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10432_10464 : List CellEndpoint := [
  ⟨3716621,3987523⟩,
  ⟨3716571,3987477⟩,
  ⟨3716522,3987432⟩,
  ⟨3716472,3987386⟩,
  ⟨3716423,3987341⟩,
  ⟨3716374,3987295⟩,
  ⟨3716324,3987250⟩,
  ⟨3716275,3987204⟩,
  ⟨3716226,3987159⟩,
  ⟨3716176,3987113⟩,
  ⟨3716127,3987068⟩,
  ⟨3716078,3987022⟩,
  ⟨3716028,3986977⟩,
  ⟨3715979,3986931⟩,
  ⟨3715930,3986886⟩,
  ⟨3715880,3986841⟩,
  ⟨3715831,3986795⟩,
  ⟨3715782,3986750⟩,
  ⟨3715732,3986704⟩,
  ⟨3715683,3986659⟩,
  ⟨3715634,3986613⟩,
  ⟨3715584,3986568⟩,
  ⟨3715535,3986523⟩,
  ⟨3715486,3986477⟩,
  ⟨3715436,3986432⟩,
  ⟨3715387,3986386⟩,
  ⟨3715338,3986341⟩,
  ⟨3715289,3986296⟩,
  ⟨3715239,3986250⟩,
  ⟨3715190,3986205⟩,
  ⟨3715141,3986159⟩,
  ⟨3715091,3986114⟩
]

theorem screenA537900Block10432_10464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10432 screenA537900Boundary10464 screenA537900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10432 screenA537900Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10464_10496 : List CellEndpoint := [
  ⟨3715042,3986069⟩,
  ⟨3714993,3986023⟩,
  ⟨3714944,3985978⟩,
  ⟨3714894,3985933⟩,
  ⟨3714845,3985887⟩,
  ⟨3714796,3985842⟩,
  ⟨3714747,3985797⟩,
  ⟨3714697,3985751⟩,
  ⟨3714648,3985706⟩,
  ⟨3714599,3985660⟩,
  ⟨3714550,3985615⟩,
  ⟨3714501,3985570⟩,
  ⟨3714451,3985524⟩,
  ⟨3714402,3985479⟩,
  ⟨3714353,3985434⟩,
  ⟨3714304,3985389⟩,
  ⟨3714255,3985343⟩,
  ⟨3714205,3985298⟩,
  ⟨3714156,3985253⟩,
  ⟨3714107,3985207⟩,
  ⟨3714058,3985162⟩,
  ⟨3714009,3985117⟩,
  ⟨3713959,3985071⟩,
  ⟨3713910,3985026⟩,
  ⟨3713861,3984981⟩,
  ⟨3713812,3984936⟩,
  ⟨3713763,3984890⟩,
  ⟨3713713,3984845⟩,
  ⟨3713664,3984800⟩,
  ⟨3713615,3984754⟩,
  ⟨3713566,3984709⟩,
  ⟨3713517,3984664⟩
]

theorem screenA537900Block10464_10496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10464 screenA537900Boundary10496 screenA537900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10464 screenA537900Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10496_10528 : List CellEndpoint := [
  ⟨3713468,3984619⟩,
  ⟨3713419,3984573⟩,
  ⟨3713369,3984528⟩,
  ⟨3713320,3984483⟩,
  ⟨3713271,3984438⟩,
  ⟨3713222,3984392⟩,
  ⟨3713173,3984347⟩,
  ⟨3713124,3984302⟩,
  ⟨3713075,3984257⟩,
  ⟨3713026,3984212⟩,
  ⟨3712977,3984166⟩,
  ⟨3712927,3984121⟩,
  ⟨3712878,3984076⟩,
  ⟨3712829,3984031⟩,
  ⟨3712780,3983986⟩,
  ⟨3712731,3983940⟩,
  ⟨3712682,3983895⟩,
  ⟨3712633,3983850⟩,
  ⟨3712584,3983805⟩,
  ⟨3712535,3983760⟩,
  ⟨3712486,3983714⟩,
  ⟨3712437,3983669⟩,
  ⟨3712388,3983624⟩,
  ⟨3712339,3983579⟩,
  ⟨3712290,3983534⟩,
  ⟨3712240,3983489⟩,
  ⟨3712191,3983443⟩,
  ⟨3712142,3983398⟩,
  ⟨3712093,3983353⟩,
  ⟨3712044,3983308⟩,
  ⟨3711995,3983263⟩,
  ⟨3711946,3983218⟩
]

theorem screenA537900Block10496_10528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10496 screenA537900Boundary10528 screenA537900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10496 screenA537900Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10528_10560 : List CellEndpoint := [
  ⟨3711897,3983173⟩,
  ⟨3711848,3983127⟩,
  ⟨3711799,3983082⟩,
  ⟨3711750,3983037⟩,
  ⟨3711701,3982992⟩,
  ⟨3711652,3982947⟩,
  ⟨3711603,3982902⟩,
  ⟨3711554,3982857⟩,
  ⟨3711505,3982812⟩,
  ⟨3711456,3982767⟩,
  ⟨3711407,3982722⟩,
  ⟨3711358,3982676⟩,
  ⟨3711309,3982631⟩,
  ⟨3711260,3982586⟩,
  ⟨3711211,3982541⟩,
  ⟨3711163,3982496⟩,
  ⟨3711114,3982451⟩,
  ⟨3711065,3982406⟩,
  ⟨3711016,3982361⟩,
  ⟨3710967,3982316⟩,
  ⟨3710918,3982271⟩,
  ⟨3710869,3982226⟩,
  ⟨3710820,3982181⟩,
  ⟨3710771,3982136⟩,
  ⟨3710722,3982091⟩,
  ⟨3710673,3982046⟩,
  ⟨3710624,3982001⟩,
  ⟨3710575,3981956⟩,
  ⟨3710526,3981911⟩,
  ⟨3710477,3981866⟩,
  ⟨3710428,3981820⟩,
  ⟨3710379,3981775⟩
]

theorem screenA537900Block10528_10560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10528 screenA537900Boundary10560 screenA537900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10528 screenA537900Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10560_10592 : List CellEndpoint := [
  ⟨3710331,3981730⟩,
  ⟨3710282,3981685⟩,
  ⟨3710233,3981640⟩,
  ⟨3710184,3981595⟩,
  ⟨3710135,3981550⟩,
  ⟨3710086,3981505⟩,
  ⟨3710037,3981461⟩,
  ⟨3709988,3981416⟩,
  ⟨3709939,3981371⟩,
  ⟨3709891,3981326⟩,
  ⟨3709842,3981281⟩,
  ⟨3709793,3981236⟩,
  ⟨3709744,3981191⟩,
  ⟨3709695,3981146⟩,
  ⟨3709646,3981101⟩,
  ⟨3709597,3981056⟩,
  ⟨3709549,3981011⟩,
  ⟨3709500,3980966⟩,
  ⟨3709451,3980921⟩,
  ⟨3709402,3980876⟩,
  ⟨3709353,3980831⟩,
  ⟨3709304,3980786⟩,
  ⟨3709256,3980741⟩,
  ⟨3709207,3980696⟩,
  ⟨3709158,3980651⟩,
  ⟨3709109,3980607⟩,
  ⟨3709060,3980562⟩,
  ⟨3709012,3980517⟩,
  ⟨3708963,3980472⟩,
  ⟨3708914,3980427⟩,
  ⟨3708865,3980382⟩,
  ⟨3708816,3980337⟩
]

theorem screenA537900Block10560_10592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10560 screenA537900Boundary10592 screenA537900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10560 screenA537900Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10592_10624 : List CellEndpoint := [
  ⟨3708768,3980292⟩,
  ⟨3708719,3980247⟩,
  ⟨3708670,3980202⟩,
  ⟨3708621,3980158⟩,
  ⟨3708572,3980113⟩,
  ⟨3708524,3980068⟩,
  ⟨3708475,3980023⟩,
  ⟨3708426,3979978⟩,
  ⟨3708377,3979933⟩,
  ⟨3708329,3979888⟩,
  ⟨3708280,3979844⟩,
  ⟨3708231,3979799⟩,
  ⟨3708182,3979754⟩,
  ⟨3708134,3979709⟩,
  ⟨3708085,3979664⟩,
  ⟨3708036,3979619⟩,
  ⟨3707988,3979575⟩,
  ⟨3707939,3979530⟩,
  ⟨3707890,3979485⟩,
  ⟨3707841,3979440⟩,
  ⟨3707793,3979395⟩,
  ⟨3707744,3979350⟩,
  ⟨3707695,3979306⟩,
  ⟨3707647,3979261⟩,
  ⟨3707598,3979216⟩,
  ⟨3707549,3979171⟩,
  ⟨3707501,3979127⟩,
  ⟨3707452,3979082⟩,
  ⟨3707403,3979037⟩,
  ⟨3707355,3978992⟩,
  ⟨3707306,3978947⟩,
  ⟨3707257,3978903⟩
]

theorem screenA537900Block10592_10624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10592 screenA537900Boundary10624 screenA537900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10592 screenA537900Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10624_10656 : List CellEndpoint := [
  ⟨3707209,3978858⟩,
  ⟨3707160,3978813⟩,
  ⟨3707111,3978768⟩,
  ⟨3707063,3978724⟩,
  ⟨3707014,3978679⟩,
  ⟨3706965,3978634⟩,
  ⟨3706917,3978589⟩,
  ⟨3706868,3978545⟩,
  ⟨3706819,3978500⟩,
  ⟨3706771,3978455⟩,
  ⟨3706722,3978410⟩,
  ⟨3706674,3978366⟩,
  ⟨3706625,3978321⟩,
  ⟨3706576,3978276⟩,
  ⟨3706528,3978232⟩,
  ⟨3706479,3978187⟩,
  ⟨3706430,3978142⟩,
  ⟨3706382,3978097⟩,
  ⟨3706333,3978053⟩,
  ⟨3706285,3978008⟩,
  ⟨3706236,3977963⟩,
  ⟨3706188,3977919⟩,
  ⟨3706139,3977874⟩,
  ⟨3706090,3977829⟩,
  ⟨3706042,3977785⟩,
  ⟨3705993,3977740⟩,
  ⟨3705945,3977695⟩,
  ⟨3705896,3977651⟩,
  ⟨3705848,3977606⟩,
  ⟨3705799,3977561⟩,
  ⟨3705750,3977517⟩,
  ⟨3705702,3977472⟩
]

theorem screenA537900Block10624_10656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10624 screenA537900Boundary10656 screenA537900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10624 screenA537900Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10656_10688 : List CellEndpoint := [
  ⟨3705653,3977427⟩,
  ⟨3705605,3977383⟩,
  ⟨3705556,3977338⟩,
  ⟨3705508,3977293⟩,
  ⟨3705459,3977249⟩,
  ⟨3705411,3977204⟩,
  ⟨3705362,3977160⟩,
  ⟨3705314,3977115⟩,
  ⟨3705265,3977070⟩,
  ⟨3705217,3977026⟩,
  ⟨3705168,3976981⟩,
  ⟨3705120,3976936⟩,
  ⟨3705071,3976892⟩,
  ⟨3705023,3976847⟩,
  ⟨3704974,3976803⟩,
  ⟨3704926,3976758⟩,
  ⟨3704877,3976713⟩,
  ⟨3704829,3976669⟩,
  ⟨3704780,3976624⟩,
  ⟨3704732,3976580⟩,
  ⟨3704683,3976535⟩,
  ⟨3704635,3976491⟩,
  ⟨3704586,3976446⟩,
  ⟨3704538,3976402⟩,
  ⟨3704489,3976357⟩,
  ⟨3704441,3976312⟩,
  ⟨3704392,3976268⟩,
  ⟨3704344,3976223⟩,
  ⟨3704296,3976179⟩,
  ⟨3704247,3976134⟩,
  ⟨3704199,3976090⟩,
  ⟨3704150,3976045⟩
]

theorem screenA537900Block10656_10688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10656 screenA537900Boundary10688 screenA537900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10656 screenA537900Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10688_10720 : List CellEndpoint := [
  ⟨3704102,3976001⟩,
  ⟨3704053,3975956⟩,
  ⟨3704005,3975912⟩,
  ⟨3703957,3975867⟩,
  ⟨3703908,3975823⟩,
  ⟨3703860,3975778⟩,
  ⟨3703811,3975734⟩,
  ⟨3703763,3975689⟩,
  ⟨3703714,3975645⟩,
  ⟨3703666,3975600⟩,
  ⟨3703618,3975556⟩,
  ⟨3703569,3975511⟩,
  ⟨3703521,3975467⟩,
  ⟨3703473,3975422⟩,
  ⟨3703424,3975378⟩,
  ⟨3703376,3975333⟩,
  ⟨3703327,3975289⟩,
  ⟨3703279,3975244⟩,
  ⟨3703231,3975200⟩,
  ⟨3703182,3975155⟩,
  ⟨3703134,3975111⟩,
  ⟨3703086,3975066⟩,
  ⟨3703037,3975022⟩,
  ⟨3702989,3974978⟩,
  ⟨3702941,3974933⟩,
  ⟨3702892,3974889⟩,
  ⟨3702844,3974844⟩,
  ⟨3702795,3974800⟩,
  ⟨3702747,3974755⟩,
  ⟨3702699,3974711⟩,
  ⟨3702651,3974667⟩,
  ⟨3702602,3974622⟩
]

theorem screenA537900Block10688_10720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10688 screenA537900Boundary10720 screenA537900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10688 screenA537900Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10720_10752 : List CellEndpoint := [
  ⟨3702554,3974578⟩,
  ⟨3702506,3974533⟩,
  ⟨3702457,3974489⟩,
  ⟨3702409,3974445⟩,
  ⟨3702361,3974400⟩,
  ⟨3702312,3974356⟩,
  ⟨3702264,3974311⟩,
  ⟨3702216,3974267⟩,
  ⟨3702167,3974223⟩,
  ⟨3702119,3974178⟩,
  ⟨3702071,3974134⟩,
  ⟨3702023,3974089⟩,
  ⟨3701974,3974045⟩,
  ⟨3701926,3974001⟩,
  ⟨3701878,3973956⟩,
  ⟨3701830,3973912⟩,
  ⟨3701781,3973868⟩,
  ⟨3701733,3973823⟩,
  ⟨3701685,3973779⟩,
  ⟨3701637,3973735⟩,
  ⟨3701588,3973690⟩,
  ⟨3701540,3973646⟩,
  ⟨3701492,3973602⟩,
  ⟨3701444,3973557⟩,
  ⟨3701395,3973513⟩,
  ⟨3701347,3973469⟩,
  ⟨3701299,3973424⟩,
  ⟨3701251,3973380⟩,
  ⟨3701203,3973336⟩,
  ⟨3701154,3973292⟩,
  ⟨3701106,3973247⟩,
  ⟨3701058,3973203⟩
]

theorem screenA537900Block10720_10752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10720 screenA537900Boundary10752 screenA537900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10720 screenA537900Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10240_10304 : List CellEndpoint := screenA537900Rows10240_10272++screenA537900Rows10272_10304
theorem screenA537900Block10240_10304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary10304 screenA537900Rows10240_10304 :=
  screenA537900Block10240_10272.append screenA537900Block10272_10304

def screenA537900Rows10304_10368 : List CellEndpoint := screenA537900Rows10304_10336++screenA537900Rows10336_10368
theorem screenA537900Block10304_10368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10304 screenA537900Boundary10368 screenA537900Rows10304_10368 :=
  screenA537900Block10304_10336.append screenA537900Block10336_10368

def screenA537900Rows10240_10368 : List CellEndpoint := screenA537900Rows10240_10304++screenA537900Rows10304_10368
theorem screenA537900Block10240_10368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary10368 screenA537900Rows10240_10368 :=
  screenA537900Block10240_10304.append screenA537900Block10304_10368

def screenA537900Rows10368_10432 : List CellEndpoint := screenA537900Rows10368_10400++screenA537900Rows10400_10432
theorem screenA537900Block10368_10432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10368 screenA537900Boundary10432 screenA537900Rows10368_10432 :=
  screenA537900Block10368_10400.append screenA537900Block10400_10432

def screenA537900Rows10432_10496 : List CellEndpoint := screenA537900Rows10432_10464++screenA537900Rows10464_10496
theorem screenA537900Block10432_10496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10432 screenA537900Boundary10496 screenA537900Rows10432_10496 :=
  screenA537900Block10432_10464.append screenA537900Block10464_10496

def screenA537900Rows10368_10496 : List CellEndpoint := screenA537900Rows10368_10432++screenA537900Rows10432_10496
theorem screenA537900Block10368_10496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10368 screenA537900Boundary10496 screenA537900Rows10368_10496 :=
  screenA537900Block10368_10432.append screenA537900Block10432_10496

def screenA537900Rows10240_10496 : List CellEndpoint := screenA537900Rows10240_10368++screenA537900Rows10368_10496
theorem screenA537900Block10240_10496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary10496 screenA537900Rows10240_10496 :=
  screenA537900Block10240_10368.append screenA537900Block10368_10496

def screenA537900Rows10496_10560 : List CellEndpoint := screenA537900Rows10496_10528++screenA537900Rows10528_10560
theorem screenA537900Block10496_10560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10496 screenA537900Boundary10560 screenA537900Rows10496_10560 :=
  screenA537900Block10496_10528.append screenA537900Block10528_10560

def screenA537900Rows10560_10624 : List CellEndpoint := screenA537900Rows10560_10592++screenA537900Rows10592_10624
theorem screenA537900Block10560_10624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10560 screenA537900Boundary10624 screenA537900Rows10560_10624 :=
  screenA537900Block10560_10592.append screenA537900Block10592_10624

def screenA537900Rows10496_10624 : List CellEndpoint := screenA537900Rows10496_10560++screenA537900Rows10560_10624
theorem screenA537900Block10496_10624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10496 screenA537900Boundary10624 screenA537900Rows10496_10624 :=
  screenA537900Block10496_10560.append screenA537900Block10560_10624

def screenA537900Rows10624_10688 : List CellEndpoint := screenA537900Rows10624_10656++screenA537900Rows10656_10688
theorem screenA537900Block10624_10688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10624 screenA537900Boundary10688 screenA537900Rows10624_10688 :=
  screenA537900Block10624_10656.append screenA537900Block10656_10688

def screenA537900Rows10688_10752 : List CellEndpoint := screenA537900Rows10688_10720++screenA537900Rows10720_10752
theorem screenA537900Block10688_10752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10688 screenA537900Boundary10752 screenA537900Rows10688_10752 :=
  screenA537900Block10688_10720.append screenA537900Block10720_10752

def screenA537900Rows10624_10752 : List CellEndpoint := screenA537900Rows10624_10688++screenA537900Rows10688_10752
theorem screenA537900Block10624_10752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10624 screenA537900Boundary10752 screenA537900Rows10624_10752 :=
  screenA537900Block10624_10688.append screenA537900Block10688_10752

def screenA537900Rows10496_10752 : List CellEndpoint := screenA537900Rows10496_10624++screenA537900Rows10624_10752
theorem screenA537900Block10496_10752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10496 screenA537900Boundary10752 screenA537900Rows10496_10752 :=
  screenA537900Block10496_10624.append screenA537900Block10624_10752

def screenA537900Rows10240_10752 : List CellEndpoint := screenA537900Rows10240_10496++screenA537900Rows10496_10752
theorem screenA537900Block10240_10752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary10752 screenA537900Rows10240_10752 :=
  screenA537900Block10240_10496.append screenA537900Block10496_10752

end V8.RealModel.ScreenGrid
