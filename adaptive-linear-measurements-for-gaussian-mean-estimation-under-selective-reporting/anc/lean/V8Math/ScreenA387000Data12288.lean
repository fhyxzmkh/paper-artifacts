import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows12288_12320 : List CellEndpoint := [
  ⟨3539606,3823659⟩,
  ⟨3539562,3823619⟩,
  ⟨3539518,3823579⟩,
  ⟨3539474,3823538⟩,
  ⟨3539429,3823498⟩,
  ⟨3539385,3823458⟩,
  ⟨3539341,3823418⟩,
  ⟨3539297,3823378⟩,
  ⟨3539252,3823338⟩,
  ⟨3539208,3823298⟩,
  ⟨3539164,3823258⟩,
  ⟨3539120,3823218⟩,
  ⟨3539076,3823178⟩,
  ⟨3539031,3823138⟩,
  ⟨3538987,3823097⟩,
  ⟨3538943,3823057⟩,
  ⟨3538899,3823017⟩,
  ⟨3538855,3822977⟩,
  ⟨3538810,3822937⟩,
  ⟨3538766,3822897⟩,
  ⟨3538722,3822857⟩,
  ⟨3538678,3822817⟩,
  ⟨3538634,3822777⟩,
  ⟨3538589,3822737⟩,
  ⟨3538545,3822697⟩,
  ⟨3538501,3822657⟩,
  ⟨3538457,3822617⟩,
  ⟨3538413,3822577⟩,
  ⟨3538368,3822537⟩,
  ⟨3538324,3822497⟩,
  ⟨3538280,3822457⟩,
  ⟨3538236,3822417⟩
]

theorem screenA387000Block12288_12320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary12320 screenA387000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12288 screenA387000Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12320_12352 : List CellEndpoint := [
  ⟨3538192,3822377⟩,
  ⟨3538148,3822337⟩,
  ⟨3538103,3822297⟩,
  ⟨3538059,3822257⟩,
  ⟨3538015,3822217⟩,
  ⟨3537971,3822177⟩,
  ⟨3537927,3822137⟩,
  ⟨3537883,3822097⟩,
  ⟨3537838,3822057⟩,
  ⟨3537794,3822017⟩,
  ⟨3537750,3821977⟩,
  ⟨3537706,3821937⟩,
  ⟨3537662,3821897⟩,
  ⟨3537618,3821857⟩,
  ⟨3537574,3821817⟩,
  ⟨3537530,3821777⟩,
  ⟨3537485,3821737⟩,
  ⟨3537441,3821697⟩,
  ⟨3537397,3821657⟩,
  ⟨3537353,3821617⟩,
  ⟨3537309,3821577⟩,
  ⟨3537265,3821537⟩,
  ⟨3537221,3821497⟩,
  ⟨3537177,3821457⟩,
  ⟨3537133,3821417⟩,
  ⟨3537088,3821377⟩,
  ⟨3537044,3821337⟩,
  ⟨3537000,3821297⟩,
  ⟨3536956,3821257⟩,
  ⟨3536912,3821217⟩,
  ⟨3536868,3821177⟩,
  ⟨3536824,3821137⟩
]

theorem screenA387000Block12320_12352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12320 screenA387000Boundary12352 screenA387000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12320 screenA387000Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12352_12384 : List CellEndpoint := [
  ⟨3536780,3821098⟩,
  ⟨3536736,3821058⟩,
  ⟨3536692,3821018⟩,
  ⟨3536648,3820978⟩,
  ⟨3536604,3820938⟩,
  ⟨3536560,3820898⟩,
  ⟨3536515,3820858⟩,
  ⟨3536471,3820818⟩,
  ⟨3536427,3820778⟩,
  ⟨3536383,3820738⟩,
  ⟨3536339,3820698⟩,
  ⟨3536295,3820659⟩,
  ⟨3536251,3820619⟩,
  ⟨3536207,3820579⟩,
  ⟨3536163,3820539⟩,
  ⟨3536119,3820499⟩,
  ⟨3536075,3820459⟩,
  ⟨3536031,3820419⟩,
  ⟨3535987,3820379⟩,
  ⟨3535943,3820339⟩,
  ⟨3535899,3820300⟩,
  ⟨3535855,3820260⟩,
  ⟨3535811,3820220⟩,
  ⟨3535767,3820180⟩,
  ⟨3535723,3820140⟩,
  ⟨3535679,3820100⟩,
  ⟨3535635,3820060⟩,
  ⟨3535591,3820021⟩,
  ⟨3535547,3819981⟩,
  ⟨3535503,3819941⟩,
  ⟨3535459,3819901⟩,
  ⟨3535415,3819861⟩
]

theorem screenA387000Block12352_12384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12352 screenA387000Boundary12384 screenA387000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12352 screenA387000Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12384_12416 : List CellEndpoint := [
  ⟨3535371,3819821⟩,
  ⟨3535327,3819782⟩,
  ⟨3535283,3819742⟩,
  ⟨3535239,3819702⟩,
  ⟨3535195,3819662⟩,
  ⟨3535151,3819622⟩,
  ⟨3535107,3819582⟩,
  ⟨3535063,3819543⟩,
  ⟨3535019,3819503⟩,
  ⟨3534975,3819463⟩,
  ⟨3534931,3819423⟩,
  ⟨3534887,3819383⟩,
  ⟨3534843,3819344⟩,
  ⟨3534799,3819304⟩,
  ⟨3534755,3819264⟩,
  ⟨3534711,3819224⟩,
  ⟨3534668,3819184⟩,
  ⟨3534624,3819145⟩,
  ⟨3534580,3819105⟩,
  ⟨3534536,3819065⟩,
  ⟨3534492,3819025⟩,
  ⟨3534448,3818985⟩,
  ⟨3534404,3818946⟩,
  ⟨3534360,3818906⟩,
  ⟨3534316,3818866⟩,
  ⟨3534272,3818826⟩,
  ⟨3534228,3818787⟩,
  ⟨3534184,3818747⟩,
  ⟨3534140,3818707⟩,
  ⟨3534096,3818667⟩,
  ⟨3534053,3818628⟩,
  ⟨3534009,3818588⟩
]

theorem screenA387000Block12384_12416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12384 screenA387000Boundary12416 screenA387000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12384 screenA387000Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12416_12448 : List CellEndpoint := [
  ⟨3533965,3818548⟩,
  ⟨3533921,3818508⟩,
  ⟨3533877,3818469⟩,
  ⟨3533833,3818429⟩,
  ⟨3533789,3818389⟩,
  ⟨3533745,3818349⟩,
  ⟨3533701,3818310⟩,
  ⟨3533658,3818270⟩,
  ⟨3533614,3818230⟩,
  ⟨3533570,3818190⟩,
  ⟨3533526,3818151⟩,
  ⟨3533482,3818111⟩,
  ⟨3533438,3818071⟩,
  ⟨3533394,3818032⟩,
  ⟨3533351,3817992⟩,
  ⟨3533307,3817952⟩,
  ⟨3533263,3817913⟩,
  ⟨3533219,3817873⟩,
  ⟨3533175,3817833⟩,
  ⟨3533131,3817793⟩,
  ⟨3533087,3817754⟩,
  ⟨3533044,3817714⟩,
  ⟨3533000,3817674⟩,
  ⟨3532956,3817635⟩,
  ⟨3532912,3817595⟩,
  ⟨3532868,3817555⟩,
  ⟨3532824,3817516⟩,
  ⟨3532781,3817476⟩,
  ⟨3532737,3817436⟩,
  ⟨3532693,3817397⟩,
  ⟨3532649,3817357⟩,
  ⟨3532605,3817317⟩
]

theorem screenA387000Block12416_12448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12416 screenA387000Boundary12448 screenA387000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12416 screenA387000Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12448_12480 : List CellEndpoint := [
  ⟨3532562,3817278⟩,
  ⟨3532518,3817238⟩,
  ⟨3532474,3817198⟩,
  ⟨3532430,3817159⟩,
  ⟨3532386,3817119⟩,
  ⟨3532343,3817079⟩,
  ⟨3532299,3817040⟩,
  ⟨3532255,3817000⟩,
  ⟨3532211,3816961⟩,
  ⟨3532168,3816921⟩,
  ⟨3532124,3816881⟩,
  ⟨3532080,3816842⟩,
  ⟨3532036,3816802⟩,
  ⟨3531992,3816762⟩,
  ⟨3531949,3816723⟩,
  ⟨3531905,3816683⟩,
  ⟨3531861,3816644⟩,
  ⟨3531817,3816604⟩,
  ⟨3531774,3816564⟩,
  ⟨3531730,3816525⟩,
  ⟨3531686,3816485⟩,
  ⟨3531642,3816446⟩,
  ⟨3531599,3816406⟩,
  ⟨3531555,3816366⟩,
  ⟨3531511,3816327⟩,
  ⟨3531467,3816287⟩,
  ⟨3531424,3816248⟩,
  ⟨3531380,3816208⟩,
  ⟨3531336,3816168⟩,
  ⟨3531292,3816129⟩,
  ⟨3531249,3816089⟩,
  ⟨3531205,3816050⟩
]

theorem screenA387000Block12448_12480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12448 screenA387000Boundary12480 screenA387000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12448 screenA387000Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12480_12512 : List CellEndpoint := [
  ⟨3531161,3816010⟩,
  ⟨3531117,3815971⟩,
  ⟨3531074,3815931⟩,
  ⟨3531030,3815891⟩,
  ⟨3530986,3815852⟩,
  ⟨3530943,3815812⟩,
  ⟨3530899,3815773⟩,
  ⟨3530855,3815733⟩,
  ⟨3530812,3815694⟩,
  ⟨3530768,3815654⟩,
  ⟨3530724,3815615⟩,
  ⟨3530680,3815575⟩,
  ⟨3530637,3815536⟩,
  ⟨3530593,3815496⟩,
  ⟨3530549,3815457⟩,
  ⟨3530506,3815417⟩,
  ⟨3530462,3815378⟩,
  ⟨3530418,3815338⟩,
  ⟨3530375,3815298⟩,
  ⟨3530331,3815259⟩,
  ⟨3530287,3815219⟩,
  ⟨3530244,3815180⟩,
  ⟨3530200,3815140⟩,
  ⟨3530156,3815101⟩,
  ⟨3530113,3815061⟩,
  ⟨3530069,3815022⟩,
  ⟨3530025,3814982⟩,
  ⟨3529982,3814943⟩,
  ⟨3529938,3814903⟩,
  ⟨3529894,3814864⟩,
  ⟨3529851,3814825⟩,
  ⟨3529807,3814785⟩
]

theorem screenA387000Block12480_12512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12480 screenA387000Boundary12512 screenA387000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12480 screenA387000Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12512_12544 : List CellEndpoint := [
  ⟨3529764,3814746⟩,
  ⟨3529720,3814706⟩,
  ⟨3529676,3814667⟩,
  ⟨3529633,3814627⟩,
  ⟨3529589,3814588⟩,
  ⟨3529545,3814548⟩,
  ⟨3529502,3814509⟩,
  ⟨3529458,3814469⟩,
  ⟨3529415,3814430⟩,
  ⟨3529371,3814390⟩,
  ⟨3529327,3814351⟩,
  ⟨3529284,3814311⟩,
  ⟨3529240,3814272⟩,
  ⟨3529197,3814233⟩,
  ⟨3529153,3814193⟩,
  ⟨3529109,3814154⟩,
  ⟨3529066,3814114⟩,
  ⟨3529022,3814075⟩,
  ⟨3528979,3814035⟩,
  ⟨3528935,3813996⟩,
  ⟨3528891,3813957⟩,
  ⟨3528848,3813917⟩,
  ⟨3528804,3813878⟩,
  ⟨3528761,3813838⟩,
  ⟨3528717,3813799⟩,
  ⟨3528674,3813760⟩,
  ⟨3528630,3813720⟩,
  ⟨3528586,3813681⟩,
  ⟨3528543,3813641⟩,
  ⟨3528499,3813602⟩,
  ⟨3528456,3813563⟩,
  ⟨3528412,3813523⟩
]

theorem screenA387000Block12512_12544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12512 screenA387000Boundary12544 screenA387000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12512 screenA387000Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12544_12576 : List CellEndpoint := [
  ⟨3528369,3813484⟩,
  ⟨3528325,3813444⟩,
  ⟨3528282,3813405⟩,
  ⟨3528238,3813366⟩,
  ⟨3528194,3813326⟩,
  ⟨3528151,3813287⟩,
  ⟨3528107,3813248⟩,
  ⟨3528064,3813208⟩,
  ⟨3528020,3813169⟩,
  ⟨3527977,3813129⟩,
  ⟨3527933,3813090⟩,
  ⟨3527890,3813051⟩,
  ⟨3527846,3813011⟩,
  ⟨3527803,3812972⟩,
  ⟨3527759,3812933⟩,
  ⟨3527716,3812893⟩,
  ⟨3527672,3812854⟩,
  ⟨3527629,3812815⟩,
  ⟨3527585,3812775⟩,
  ⟨3527542,3812736⟩,
  ⟨3527498,3812697⟩,
  ⟨3527455,3812657⟩,
  ⟨3527411,3812618⟩,
  ⟨3527368,3812579⟩,
  ⟨3527324,3812539⟩,
  ⟨3527281,3812500⟩,
  ⟨3527237,3812461⟩,
  ⟨3527194,3812421⟩,
  ⟨3527150,3812382⟩,
  ⟨3527107,3812343⟩,
  ⟨3527064,3812303⟩,
  ⟨3527020,3812264⟩
]

theorem screenA387000Block12544_12576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12544 screenA387000Boundary12576 screenA387000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12544 screenA387000Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12576_12608 : List CellEndpoint := [
  ⟨3526977,3812225⟩,
  ⟨3526933,3812186⟩,
  ⟨3526890,3812146⟩,
  ⟨3526846,3812107⟩,
  ⟨3526803,3812068⟩,
  ⟨3526759,3812028⟩,
  ⟨3526716,3811989⟩,
  ⟨3526673,3811950⟩,
  ⟨3526629,3811911⟩,
  ⟨3526586,3811871⟩,
  ⟨3526542,3811832⟩,
  ⟨3526499,3811793⟩,
  ⟨3526455,3811753⟩,
  ⟨3526412,3811714⟩,
  ⟨3526368,3811675⟩,
  ⟨3526325,3811636⟩,
  ⟨3526282,3811596⟩,
  ⟨3526238,3811557⟩,
  ⟨3526195,3811518⟩,
  ⟨3526151,3811479⟩,
  ⟨3526108,3811439⟩,
  ⟨3526065,3811400⟩,
  ⟨3526021,3811361⟩,
  ⟨3525978,3811322⟩,
  ⟨3525934,3811283⟩,
  ⟨3525891,3811243⟩,
  ⟨3525848,3811204⟩,
  ⟨3525804,3811165⟩,
  ⟨3525761,3811126⟩,
  ⟨3525718,3811086⟩,
  ⟨3525674,3811047⟩,
  ⟨3525631,3811008⟩
]

theorem screenA387000Block12576_12608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12576 screenA387000Boundary12608 screenA387000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12576 screenA387000Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12608_12640 : List CellEndpoint := [
  ⟨3525587,3810969⟩,
  ⟨3525544,3810930⟩,
  ⟨3525501,3810890⟩,
  ⟨3525457,3810851⟩,
  ⟨3525414,3810812⟩,
  ⟨3525371,3810773⟩,
  ⟨3525327,3810734⟩,
  ⟨3525284,3810694⟩,
  ⟨3525241,3810655⟩,
  ⟨3525197,3810616⟩,
  ⟨3525154,3810577⟩,
  ⟨3525110,3810538⟩,
  ⟨3525067,3810498⟩,
  ⟨3525024,3810459⟩,
  ⟨3524980,3810420⟩,
  ⟨3524937,3810381⟩,
  ⟨3524894,3810342⟩,
  ⟨3524850,3810303⟩,
  ⟨3524807,3810263⟩,
  ⟨3524764,3810224⟩,
  ⟨3524721,3810185⟩,
  ⟨3524677,3810146⟩,
  ⟨3524634,3810107⟩,
  ⟨3524591,3810068⟩,
  ⟨3524547,3810029⟩,
  ⟨3524504,3809989⟩,
  ⟨3524461,3809950⟩,
  ⟨3524417,3809911⟩,
  ⟨3524374,3809872⟩,
  ⟨3524331,3809833⟩,
  ⟨3524287,3809794⟩,
  ⟨3524244,3809755⟩
]

theorem screenA387000Block12608_12640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12608 screenA387000Boundary12640 screenA387000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12608 screenA387000Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12640_12672 : List CellEndpoint := [
  ⟨3524201,3809715⟩,
  ⟨3524158,3809676⟩,
  ⟨3524114,3809637⟩,
  ⟨3524071,3809598⟩,
  ⟨3524028,3809559⟩,
  ⟨3523984,3809520⟩,
  ⟨3523941,3809481⟩,
  ⟨3523898,3809442⟩,
  ⟨3523855,3809403⟩,
  ⟨3523811,3809363⟩,
  ⟨3523768,3809324⟩,
  ⟨3523725,3809285⟩,
  ⟨3523682,3809246⟩,
  ⟨3523638,3809207⟩,
  ⟨3523595,3809168⟩,
  ⟨3523552,3809129⟩,
  ⟨3523509,3809090⟩,
  ⟨3523465,3809051⟩,
  ⟨3523422,3809012⟩,
  ⟨3523379,3808973⟩,
  ⟨3523336,3808934⟩,
  ⟨3523292,3808895⟩,
  ⟨3523249,3808855⟩,
  ⟨3523206,3808816⟩,
  ⟨3523163,3808777⟩,
  ⟨3523120,3808738⟩,
  ⟨3523076,3808699⟩,
  ⟨3523033,3808660⟩,
  ⟨3522990,3808621⟩,
  ⟨3522947,3808582⟩,
  ⟨3522903,3808543⟩,
  ⟨3522860,3808504⟩
]

theorem screenA387000Block12640_12672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12640 screenA387000Boundary12672 screenA387000Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12640 screenA387000Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12672_12704 : List CellEndpoint := [
  ⟨3522817,3808465⟩,
  ⟨3522774,3808426⟩,
  ⟨3522731,3808387⟩,
  ⟨3522687,3808348⟩,
  ⟨3522644,3808309⟩,
  ⟨3522601,3808270⟩,
  ⟨3522558,3808231⟩,
  ⟨3522515,3808192⟩,
  ⟨3522472,3808153⟩,
  ⟨3522428,3808114⟩,
  ⟨3522385,3808075⟩,
  ⟨3522342,3808036⟩,
  ⟨3522299,3807997⟩,
  ⟨3522256,3807958⟩,
  ⟨3522213,3807919⟩,
  ⟨3522169,3807880⟩,
  ⟨3522126,3807841⟩,
  ⟨3522083,3807802⟩,
  ⟨3522040,3807763⟩,
  ⟨3521997,3807724⟩,
  ⟨3521954,3807685⟩,
  ⟨3521910,3807646⟩,
  ⟨3521867,3807607⟩,
  ⟨3521824,3807568⟩,
  ⟨3521781,3807529⟩,
  ⟨3521738,3807490⟩,
  ⟨3521695,3807451⟩,
  ⟨3521652,3807412⟩,
  ⟨3521609,3807373⟩,
  ⟨3521565,3807334⟩,
  ⟨3521522,3807295⟩,
  ⟨3521479,3807256⟩
]

theorem screenA387000Block12672_12704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12672 screenA387000Boundary12704 screenA387000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12672 screenA387000Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12704_12736 : List CellEndpoint := [
  ⟨3521436,3807217⟩,
  ⟨3521393,3807178⟩,
  ⟨3521350,3807139⟩,
  ⟨3521307,3807100⟩,
  ⟨3521264,3807062⟩,
  ⟨3521220,3807023⟩,
  ⟨3521177,3806984⟩,
  ⟨3521134,3806945⟩,
  ⟨3521091,3806906⟩,
  ⟨3521048,3806867⟩,
  ⟨3521005,3806828⟩,
  ⟨3520962,3806789⟩,
  ⟨3520919,3806750⟩,
  ⟨3520876,3806711⟩,
  ⟨3520833,3806672⟩,
  ⟨3520790,3806633⟩,
  ⟨3520746,3806594⟩,
  ⟨3520703,3806556⟩,
  ⟨3520660,3806517⟩,
  ⟨3520617,3806478⟩,
  ⟨3520574,3806439⟩,
  ⟨3520531,3806400⟩,
  ⟨3520488,3806361⟩,
  ⟨3520445,3806322⟩,
  ⟨3520402,3806283⟩,
  ⟨3520359,3806244⟩,
  ⟨3520316,3806206⟩,
  ⟨3520273,3806167⟩,
  ⟨3520230,3806128⟩,
  ⟨3520187,3806089⟩,
  ⟨3520144,3806050⟩,
  ⟨3520101,3806011⟩
]

theorem screenA387000Block12704_12736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12704 screenA387000Boundary12736 screenA387000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12704 screenA387000Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12736_12768 : List CellEndpoint := [
  ⟨3520058,3805972⟩,
  ⟨3520015,3805933⟩,
  ⟨3519972,3805895⟩,
  ⟨3519929,3805856⟩,
  ⟨3519886,3805817⟩,
  ⟨3519842,3805778⟩,
  ⟨3519799,3805739⟩,
  ⟨3519756,3805700⟩,
  ⟨3519713,3805662⟩,
  ⟨3519670,3805623⟩,
  ⟨3519627,3805584⟩,
  ⟨3519584,3805545⟩,
  ⟨3519541,3805506⟩,
  ⟨3519498,3805467⟩,
  ⟨3519455,3805429⟩,
  ⟨3519412,3805390⟩,
  ⟨3519369,3805351⟩,
  ⟨3519326,3805312⟩,
  ⟨3519284,3805273⟩,
  ⟨3519241,3805234⟩,
  ⟨3519198,3805196⟩,
  ⟨3519155,3805157⟩,
  ⟨3519112,3805118⟩,
  ⟨3519069,3805079⟩,
  ⟨3519026,3805040⟩,
  ⟨3518983,3805002⟩,
  ⟨3518940,3804963⟩,
  ⟨3518897,3804924⟩,
  ⟨3518854,3804885⟩,
  ⟨3518811,3804847⟩,
  ⟨3518768,3804808⟩,
  ⟨3518725,3804769⟩
]

theorem screenA387000Block12736_12768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12736 screenA387000Boundary12768 screenA387000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12736 screenA387000Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12768_12800 : List CellEndpoint := [
  ⟨3518682,3804730⟩,
  ⟨3518639,3804691⟩,
  ⟨3518596,3804653⟩,
  ⟨3518553,3804614⟩,
  ⟨3518510,3804575⟩,
  ⟨3518467,3804536⟩,
  ⟨3518424,3804498⟩,
  ⟨3518382,3804459⟩,
  ⟨3518339,3804420⟩,
  ⟨3518296,3804381⟩,
  ⟨3518253,3804343⟩,
  ⟨3518210,3804304⟩,
  ⟨3518167,3804265⟩,
  ⟨3518124,3804226⟩,
  ⟨3518081,3804188⟩,
  ⟨3518038,3804149⟩,
  ⟨3517995,3804110⟩,
  ⟨3517952,3804071⟩,
  ⟨3517910,3804033⟩,
  ⟨3517867,3803994⟩,
  ⟨3517824,3803955⟩,
  ⟨3517781,3803917⟩,
  ⟨3517738,3803878⟩,
  ⟨3517695,3803839⟩,
  ⟨3517652,3803800⟩,
  ⟨3517609,3803762⟩,
  ⟨3517566,3803723⟩,
  ⟨3517524,3803684⟩,
  ⟨3517481,3803646⟩,
  ⟨3517438,3803607⟩,
  ⟨3517395,3803568⟩,
  ⟨3517352,3803529⟩
]

theorem screenA387000Block12768_12800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12768 screenA387000Boundary12800 screenA387000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12768 screenA387000Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12288_12352 : List CellEndpoint := screenA387000Rows12288_12320++screenA387000Rows12320_12352
theorem screenA387000Block12288_12352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary12352 screenA387000Rows12288_12352 :=
  screenA387000Block12288_12320.append screenA387000Block12320_12352

def screenA387000Rows12352_12416 : List CellEndpoint := screenA387000Rows12352_12384++screenA387000Rows12384_12416
theorem screenA387000Block12352_12416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12352 screenA387000Boundary12416 screenA387000Rows12352_12416 :=
  screenA387000Block12352_12384.append screenA387000Block12384_12416

def screenA387000Rows12288_12416 : List CellEndpoint := screenA387000Rows12288_12352++screenA387000Rows12352_12416
theorem screenA387000Block12288_12416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary12416 screenA387000Rows12288_12416 :=
  screenA387000Block12288_12352.append screenA387000Block12352_12416

def screenA387000Rows12416_12480 : List CellEndpoint := screenA387000Rows12416_12448++screenA387000Rows12448_12480
theorem screenA387000Block12416_12480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12416 screenA387000Boundary12480 screenA387000Rows12416_12480 :=
  screenA387000Block12416_12448.append screenA387000Block12448_12480

def screenA387000Rows12480_12544 : List CellEndpoint := screenA387000Rows12480_12512++screenA387000Rows12512_12544
theorem screenA387000Block12480_12544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12480 screenA387000Boundary12544 screenA387000Rows12480_12544 :=
  screenA387000Block12480_12512.append screenA387000Block12512_12544

def screenA387000Rows12416_12544 : List CellEndpoint := screenA387000Rows12416_12480++screenA387000Rows12480_12544
theorem screenA387000Block12416_12544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12416 screenA387000Boundary12544 screenA387000Rows12416_12544 :=
  screenA387000Block12416_12480.append screenA387000Block12480_12544

def screenA387000Rows12288_12544 : List CellEndpoint := screenA387000Rows12288_12416++screenA387000Rows12416_12544
theorem screenA387000Block12288_12544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary12544 screenA387000Rows12288_12544 :=
  screenA387000Block12288_12416.append screenA387000Block12416_12544

def screenA387000Rows12544_12608 : List CellEndpoint := screenA387000Rows12544_12576++screenA387000Rows12576_12608
theorem screenA387000Block12544_12608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12544 screenA387000Boundary12608 screenA387000Rows12544_12608 :=
  screenA387000Block12544_12576.append screenA387000Block12576_12608

def screenA387000Rows12608_12672 : List CellEndpoint := screenA387000Rows12608_12640++screenA387000Rows12640_12672
theorem screenA387000Block12608_12672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12608 screenA387000Boundary12672 screenA387000Rows12608_12672 :=
  screenA387000Block12608_12640.append screenA387000Block12640_12672

def screenA387000Rows12544_12672 : List CellEndpoint := screenA387000Rows12544_12608++screenA387000Rows12608_12672
theorem screenA387000Block12544_12672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12544 screenA387000Boundary12672 screenA387000Rows12544_12672 :=
  screenA387000Block12544_12608.append screenA387000Block12608_12672

def screenA387000Rows12672_12736 : List CellEndpoint := screenA387000Rows12672_12704++screenA387000Rows12704_12736
theorem screenA387000Block12672_12736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12672 screenA387000Boundary12736 screenA387000Rows12672_12736 :=
  screenA387000Block12672_12704.append screenA387000Block12704_12736

def screenA387000Rows12736_12800 : List CellEndpoint := screenA387000Rows12736_12768++screenA387000Rows12768_12800
theorem screenA387000Block12736_12800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12736 screenA387000Boundary12800 screenA387000Rows12736_12800 :=
  screenA387000Block12736_12768.append screenA387000Block12768_12800

def screenA387000Rows12672_12800 : List CellEndpoint := screenA387000Rows12672_12736++screenA387000Rows12736_12800
theorem screenA387000Block12672_12800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12672 screenA387000Boundary12800 screenA387000Rows12672_12800 :=
  screenA387000Block12672_12736.append screenA387000Block12736_12800

def screenA387000Rows12544_12800 : List CellEndpoint := screenA387000Rows12544_12672++screenA387000Rows12672_12800
theorem screenA387000Block12544_12800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12544 screenA387000Boundary12800 screenA387000Rows12544_12800 :=
  screenA387000Block12544_12672.append screenA387000Block12672_12800

def screenA387000Rows12288_12800 : List CellEndpoint := screenA387000Rows12288_12544++screenA387000Rows12544_12800
theorem screenA387000Block12288_12800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary12800 screenA387000Rows12288_12800 :=
  screenA387000Block12288_12544.append screenA387000Block12544_12800

end V8.RealModel.ScreenGrid
