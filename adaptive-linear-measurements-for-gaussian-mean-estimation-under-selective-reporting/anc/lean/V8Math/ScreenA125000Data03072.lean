import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows03072_03104 : List CellEndpoint := [
  ⟨3940360,4196548⟩,
  ⟨3940204,4196400⟩,
  ⟨3940048,4196253⟩,
  ⟨3939892,4196105⟩,
  ⟨3939736,4195958⟩,
  ⟨3939580,4195810⟩,
  ⟨3939424,4195663⟩,
  ⟨3939269,4195516⟩,
  ⟨3939113,4195369⟩,
  ⟨3938957,4195222⟩,
  ⟨3938801,4195074⟩,
  ⟨3938646,4194927⟩,
  ⟨3938490,4194780⟩,
  ⟨3938335,4194633⟩,
  ⟨3938179,4194486⟩,
  ⟨3938024,4194340⟩,
  ⟨3937868,4194193⟩,
  ⟨3937713,4194046⟩,
  ⟨3937557,4193899⟩,
  ⟨3937402,4193752⟩,
  ⟨3937247,4193606⟩,
  ⟨3937092,4193459⟩,
  ⟨3936937,4193313⟩,
  ⟨3936781,4193166⟩,
  ⟨3936626,4193019⟩,
  ⟨3936471,4192873⟩,
  ⟨3936316,4192727⟩,
  ⟨3936161,4192580⟩,
  ⟨3936007,4192434⟩,
  ⟨3935852,4192288⟩,
  ⟨3935697,4192141⟩,
  ⟨3935542,4191995⟩
]

theorem screenA125000Block03072_03104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary03104 screenA125000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3072 screenA125000Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03104_03136 : List CellEndpoint := [
  ⟨3935387,4191849⟩,
  ⟨3935233,4191703⟩,
  ⟨3935078,4191557⟩,
  ⟨3934924,4191411⟩,
  ⟨3934769,4191265⟩,
  ⟨3934614,4191119⟩,
  ⟨3934460,4190973⟩,
  ⟨3934306,4190827⟩,
  ⟨3934151,4190681⟩,
  ⟨3933997,4190535⟩,
  ⟨3933843,4190390⟩,
  ⟨3933688,4190244⟩,
  ⟨3933534,4190098⟩,
  ⟨3933380,4189953⟩,
  ⟨3933226,4189807⟩,
  ⟨3933072,4189662⟩,
  ⟨3932918,4189516⟩,
  ⟨3932764,4189371⟩,
  ⟨3932610,4189225⟩,
  ⟨3932456,4189080⟩,
  ⟨3932302,4188935⟩,
  ⟨3932149,4188789⟩,
  ⟨3931995,4188644⟩,
  ⟨3931841,4188499⟩,
  ⟨3931687,4188354⟩,
  ⟨3931534,4188209⟩,
  ⟨3931380,4188063⟩,
  ⟨3931227,4187918⟩,
  ⟨3931073,4187773⟩,
  ⟨3930920,4187628⟩,
  ⟨3930766,4187484⟩,
  ⟨3930613,4187339⟩
]

theorem screenA125000Block03104_03136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03104 screenA125000Boundary03136 screenA125000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3104 screenA125000Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03136_03168 : List CellEndpoint := [
  ⟨3930460,4187194⟩,
  ⟨3930307,4187049⟩,
  ⟨3930153,4186904⟩,
  ⟨3930000,4186760⟩,
  ⟨3929847,4186615⟩,
  ⟨3929694,4186470⟩,
  ⟨3929541,4186326⟩,
  ⟨3929388,4186181⟩,
  ⟨3929235,4186037⟩,
  ⟨3929082,4185892⟩,
  ⟨3928929,4185748⟩,
  ⟨3928776,4185604⟩,
  ⟨3928623,4185459⟩,
  ⟨3928471,4185315⟩,
  ⟨3928318,4185171⟩,
  ⟨3928165,4185027⟩,
  ⟨3928013,4184882⟩,
  ⟨3927860,4184738⟩,
  ⟨3927708,4184594⟩,
  ⟨3927555,4184450⟩,
  ⟨3927403,4184306⟩,
  ⟨3927250,4184162⟩,
  ⟨3927098,4184018⟩,
  ⟨3926946,4183874⟩,
  ⟨3926793,4183731⟩,
  ⟨3926641,4183587⟩,
  ⟨3926489,4183443⟩,
  ⟨3926337,4183299⟩,
  ⟨3926185,4183156⟩,
  ⟨3926033,4183012⟩,
  ⟨3925881,4182868⟩,
  ⟨3925729,4182725⟩
]

theorem screenA125000Block03136_03168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03136 screenA125000Boundary03168 screenA125000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3136 screenA125000Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03168_03200 : List CellEndpoint := [
  ⟨3925577,4182581⟩,
  ⟨3925425,4182438⟩,
  ⟨3925273,4182295⟩,
  ⟨3925121,4182151⟩,
  ⟨3924969,4182008⟩,
  ⟨3924818,4181865⟩,
  ⟨3924666,4181721⟩,
  ⟨3924514,4181578⟩,
  ⟨3924363,4181435⟩,
  ⟨3924211,4181292⟩,
  ⟨3924060,4181149⟩,
  ⟨3923908,4181006⟩,
  ⟨3923757,4180863⟩,
  ⟨3923606,4180720⟩,
  ⟨3923454,4180577⟩,
  ⟨3923303,4180434⟩,
  ⟨3923152,4180291⟩,
  ⟨3923000,4180148⟩,
  ⟨3922849,4180005⟩,
  ⟨3922698,4179863⟩,
  ⟨3922547,4179720⟩,
  ⟨3922396,4179577⟩,
  ⟨3922245,4179435⟩,
  ⟨3922094,4179292⟩,
  ⟨3921943,4179150⟩,
  ⟨3921792,4179007⟩,
  ⟨3921641,4178865⟩,
  ⟨3921491,4178722⟩,
  ⟨3921340,4178580⟩,
  ⟨3921189,4178438⟩,
  ⟨3921039,4178295⟩,
  ⟨3920888,4178153⟩
]

theorem screenA125000Block03168_03200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03168 screenA125000Boundary03200 screenA125000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3168 screenA125000Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03200_03232 : List CellEndpoint := [
  ⟨3920737,4178011⟩,
  ⟨3920587,4177869⟩,
  ⟨3920436,4177727⟩,
  ⟨3920286,4177584⟩,
  ⟨3920135,4177442⟩,
  ⟨3919985,4177300⟩,
  ⟨3919835,4177158⟩,
  ⟨3919684,4177016⟩,
  ⟨3919534,4176875⟩,
  ⟨3919384,4176733⟩,
  ⟨3919234,4176591⟩,
  ⟨3919084,4176449⟩,
  ⟨3918934,4176307⟩,
  ⟨3918784,4176166⟩,
  ⟨3918634,4176024⟩,
  ⟨3918484,4175882⟩,
  ⟨3918334,4175741⟩,
  ⟨3918184,4175599⟩,
  ⟨3918034,4175458⟩,
  ⟨3917884,4175316⟩,
  ⟨3917735,4175175⟩,
  ⟨3917585,4175034⟩,
  ⟨3917435,4174892⟩,
  ⟨3917286,4174751⟩,
  ⟨3917136,4174610⟩,
  ⟨3916986,4174469⟩,
  ⟨3916837,4174327⟩,
  ⟨3916687,4174186⟩,
  ⟨3916538,4174045⟩,
  ⟨3916389,4173904⟩,
  ⟨3916239,4173763⟩,
  ⟨3916090,4173622⟩
]

theorem screenA125000Block03200_03232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03200 screenA125000Boundary03232 screenA125000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3200 screenA125000Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03232_03264 : List CellEndpoint := [
  ⟨3915941,4173481⟩,
  ⟨3915792,4173340⟩,
  ⟨3915642,4173199⟩,
  ⟨3915493,4173059⟩,
  ⟨3915344,4172918⟩,
  ⟨3915195,4172777⟩,
  ⟨3915046,4172636⟩,
  ⟨3914897,4172496⟩,
  ⟨3914748,4172355⟩,
  ⟨3914599,4172214⟩,
  ⟨3914450,4172074⟩,
  ⟨3914302,4171933⟩,
  ⟨3914153,4171793⟩,
  ⟨3914004,4171653⟩,
  ⟨3913856,4171512⟩,
  ⟨3913707,4171372⟩,
  ⟨3913558,4171231⟩,
  ⟨3913410,4171091⟩,
  ⟨3913261,4170951⟩,
  ⟨3913113,4170811⟩,
  ⟨3912964,4170671⟩,
  ⟨3912816,4170530⟩,
  ⟨3912668,4170390⟩,
  ⟨3912519,4170250⟩,
  ⟨3912371,4170110⟩,
  ⟨3912223,4169970⟩,
  ⟨3912075,4169830⟩,
  ⟨3911926,4169691⟩,
  ⟨3911778,4169551⟩,
  ⟨3911630,4169411⟩,
  ⟨3911482,4169271⟩,
  ⟨3911334,4169131⟩
]

theorem screenA125000Block03232_03264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03232 screenA125000Boundary03264 screenA125000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3232 screenA125000Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03264_03296 : List CellEndpoint := [
  ⟨3911186,4168992⟩,
  ⟨3911038,4168852⟩,
  ⟨3910890,4168712⟩,
  ⟨3910743,4168573⟩,
  ⟨3910595,4168433⟩,
  ⟨3910447,4168294⟩,
  ⟨3910299,4168154⟩,
  ⟨3910152,4168015⟩,
  ⟨3910004,4167876⟩,
  ⟨3909856,4167736⟩,
  ⟨3909709,4167597⟩,
  ⟨3909561,4167458⟩,
  ⟨3909414,4167318⟩,
  ⟨3909266,4167179⟩,
  ⟨3909119,4167040⟩,
  ⟨3908972,4166901⟩,
  ⟨3908824,4166762⟩,
  ⟨3908677,4166623⟩,
  ⟨3908530,4166484⟩,
  ⟨3908383,4166345⟩,
  ⟨3908236,4166206⟩,
  ⟨3908088,4166067⟩,
  ⟨3907941,4165928⟩,
  ⟨3907794,4165789⟩,
  ⟨3907647,4165651⟩,
  ⟨3907500,4165512⟩,
  ⟨3907354,4165373⟩,
  ⟨3907207,4165234⟩,
  ⟨3907060,4165096⟩,
  ⟨3906913,4164957⟩,
  ⟨3906766,4164819⟩,
  ⟨3906620,4164680⟩
]

theorem screenA125000Block03264_03296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03264 screenA125000Boundary03296 screenA125000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3264 screenA125000Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03296_03328 : List CellEndpoint := [
  ⟨3906473,4164542⟩,
  ⟨3906326,4164403⟩,
  ⟨3906180,4164265⟩,
  ⟨3906033,4164127⟩,
  ⟨3905887,4163988⟩,
  ⟨3905740,4163850⟩,
  ⟨3905594,4163712⟩,
  ⟨3905447,4163573⟩,
  ⟨3905301,4163435⟩,
  ⟨3905155,4163297⟩,
  ⟨3905008,4163159⟩,
  ⟨3904862,4163021⟩,
  ⟨3904716,4162883⟩,
  ⟨3904570,4162745⟩,
  ⟨3904424,4162607⟩,
  ⟨3904277,4162469⟩,
  ⟨3904131,4162331⟩,
  ⟨3903985,4162193⟩,
  ⟨3903839,4162056⟩,
  ⟨3903694,4161918⟩,
  ⟨3903548,4161780⟩,
  ⟨3903402,4161643⟩,
  ⟨3903256,4161505⟩,
  ⟨3903110,4161367⟩,
  ⟨3902964,4161230⟩,
  ⟨3902819,4161092⟩,
  ⟨3902673,4160955⟩,
  ⟨3902528,4160817⟩,
  ⟨3902382,4160680⟩,
  ⟨3902236,4160542⟩,
  ⟨3902091,4160405⟩,
  ⟨3901945,4160268⟩
]

theorem screenA125000Block03296_03328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03296 screenA125000Boundary03328 screenA125000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3296 screenA125000Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03328_03360 : List CellEndpoint := [
  ⟨3901800,4160131⟩,
  ⟨3901655,4159993⟩,
  ⟨3901509,4159856⟩,
  ⟨3901364,4159719⟩,
  ⟨3901219,4159582⟩,
  ⟨3901073,4159445⟩,
  ⟨3900928,4159308⟩,
  ⟨3900783,4159171⟩,
  ⟨3900638,4159034⟩,
  ⟨3900493,4158897⟩,
  ⟨3900348,4158760⟩,
  ⟨3900203,4158623⟩,
  ⟨3900058,4158486⟩,
  ⟨3899913,4158349⟩,
  ⟨3899768,4158213⟩,
  ⟨3899623,4158076⟩,
  ⟨3899479,4157939⟩,
  ⟨3899334,4157803⟩,
  ⟨3899189,4157666⟩,
  ⟨3899044,4157529⟩,
  ⟨3898900,4157393⟩,
  ⟨3898755,4157256⟩,
  ⟨3898610,4157120⟩,
  ⟨3898466,4156983⟩,
  ⟨3898321,4156847⟩,
  ⟨3898177,4156711⟩,
  ⟨3898033,4156574⟩,
  ⟨3897888,4156438⟩,
  ⟨3897744,4156302⟩,
  ⟨3897600,4156166⟩,
  ⟨3897455,4156030⟩,
  ⟨3897311,4155893⟩
]

theorem screenA125000Block03328_03360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03328 screenA125000Boundary03360 screenA125000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3328 screenA125000Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03360_03392 : List CellEndpoint := [
  ⟨3897167,4155757⟩,
  ⟨3897023,4155621⟩,
  ⟨3896879,4155485⟩,
  ⟨3896735,4155349⟩,
  ⟨3896590,4155213⟩,
  ⟨3896446,4155077⟩,
  ⟨3896303,4154941⟩,
  ⟨3896159,4154806⟩,
  ⟨3896015,4154670⟩,
  ⟨3895871,4154534⟩,
  ⟨3895727,4154398⟩,
  ⟨3895583,4154263⟩,
  ⟨3895440,4154127⟩,
  ⟨3895296,4153991⟩,
  ⟨3895152,4153856⟩,
  ⟨3895009,4153720⟩,
  ⟨3894865,4153585⟩,
  ⟨3894721,4153449⟩,
  ⟨3894578,4153314⟩,
  ⟨3894434,4153178⟩,
  ⟨3894291,4153043⟩,
  ⟨3894148,4152908⟩,
  ⟨3894004,4152772⟩,
  ⟨3893861,4152637⟩,
  ⟨3893718,4152502⟩,
  ⟨3893574,4152367⟩,
  ⟨3893431,4152232⟩,
  ⟨3893288,4152096⟩,
  ⟨3893145,4151961⟩,
  ⟨3893002,4151826⟩,
  ⟨3892859,4151691⟩,
  ⟨3892716,4151556⟩
]

theorem screenA125000Block03360_03392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03360 screenA125000Boundary03392 screenA125000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3360 screenA125000Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03392_03424 : List CellEndpoint := [
  ⟨3892573,4151421⟩,
  ⟨3892430,4151287⟩,
  ⟨3892287,4151152⟩,
  ⟨3892144,4151017⟩,
  ⟨3892001,4150882⟩,
  ⟨3891858,4150747⟩,
  ⟨3891716,4150613⟩,
  ⟨3891573,4150478⟩,
  ⟨3891430,4150343⟩,
  ⟨3891288,4150209⟩,
  ⟨3891145,4150074⟩,
  ⟨3891002,4149939⟩,
  ⟨3890860,4149805⟩,
  ⟨3890717,4149670⟩,
  ⟨3890575,4149536⟩,
  ⟨3890432,4149402⟩,
  ⟨3890290,4149267⟩,
  ⟨3890148,4149133⟩,
  ⟨3890005,4148999⟩,
  ⟨3889863,4148864⟩,
  ⟨3889721,4148730⟩,
  ⟨3889579,4148596⟩,
  ⟨3889437,4148462⟩,
  ⟨3889294,4148328⟩,
  ⟨3889152,4148194⟩,
  ⟨3889010,4148060⟩,
  ⟨3888868,4147926⟩,
  ⟨3888726,4147792⟩,
  ⟨3888584,4147658⟩,
  ⟨3888442,4147524⟩,
  ⟨3888301,4147390⟩,
  ⟨3888159,4147256⟩
]

theorem screenA125000Block03392_03424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03392 screenA125000Boundary03424 screenA125000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3392 screenA125000Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03424_03456 : List CellEndpoint := [
  ⟨3888017,4147122⟩,
  ⟨3887875,4146988⟩,
  ⟨3887733,4146855⟩,
  ⟨3887592,4146721⟩,
  ⟨3887450,4146587⟩,
  ⟨3887308,4146454⟩,
  ⟨3887167,4146320⟩,
  ⟨3887025,4146187⟩,
  ⟨3886884,4146053⟩,
  ⟨3886742,4145920⟩,
  ⟨3886601,4145786⟩,
  ⟨3886460,4145653⟩,
  ⟨3886318,4145519⟩,
  ⟨3886177,4145386⟩,
  ⟨3886036,4145253⟩,
  ⟨3885894,4145119⟩,
  ⟨3885753,4144986⟩,
  ⟨3885612,4144853⟩,
  ⟨3885471,4144720⟩,
  ⟨3885330,4144587⟩,
  ⟨3885189,4144453⟩,
  ⟨3885048,4144320⟩,
  ⟨3884907,4144187⟩,
  ⟨3884766,4144054⟩,
  ⟨3884625,4143921⟩,
  ⟨3884484,4143788⟩,
  ⟨3884343,4143656⟩,
  ⟨3884202,4143523⟩,
  ⟨3884061,4143390⟩,
  ⟨3883921,4143257⟩,
  ⟨3883780,4143124⟩,
  ⟨3883639,4142992⟩
]

theorem screenA125000Block03424_03456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03424 screenA125000Boundary03456 screenA125000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3424 screenA125000Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03456_03488 : List CellEndpoint := [
  ⟨3883499,4142859⟩,
  ⟨3883358,4142726⟩,
  ⟨3883217,4142594⟩,
  ⟨3883077,4142461⟩,
  ⟨3882936,4142329⟩,
  ⟨3882796,4142196⟩,
  ⟨3882656,4142064⟩,
  ⟨3882515,4141931⟩,
  ⟨3882375,4141799⟩,
  ⟨3882235,4141666⟩,
  ⟨3882094,4141534⟩,
  ⟨3881954,4141402⟩,
  ⟨3881814,4141269⟩,
  ⟨3881674,4141137⟩,
  ⟨3881534,4141005⟩,
  ⟨3881393,4140873⟩,
  ⟨3881253,4140741⟩,
  ⟨3881113,4140609⟩,
  ⟨3880973,4140476⟩,
  ⟨3880833,4140344⟩,
  ⟨3880694,4140212⟩,
  ⟨3880554,4140080⟩,
  ⟨3880414,4139949⟩,
  ⟨3880274,4139817⟩,
  ⟨3880134,4139685⟩,
  ⟨3879995,4139553⟩,
  ⟨3879855,4139421⟩,
  ⟨3879715,4139289⟩,
  ⟨3879576,4139158⟩,
  ⟨3879436,4139026⟩,
  ⟨3879296,4138894⟩,
  ⟨3879157,4138763⟩
]

theorem screenA125000Block03456_03488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03456 screenA125000Boundary03488 screenA125000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3456 screenA125000Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03488_03520 : List CellEndpoint := [
  ⟨3879017,4138631⟩,
  ⟨3878878,4138500⟩,
  ⟨3878738,4138368⟩,
  ⟨3878599,4138237⟩,
  ⟨3878460,4138105⟩,
  ⟨3878320,4137974⟩,
  ⟨3878181,4137842⟩,
  ⟨3878042,4137711⟩,
  ⟨3877903,4137580⟩,
  ⟨3877764,4137448⟩,
  ⟨3877624,4137317⟩,
  ⟨3877485,4137186⟩,
  ⟨3877346,4137055⟩,
  ⟨3877207,4136923⟩,
  ⟨3877068,4136792⟩,
  ⟨3876929,4136661⟩,
  ⟨3876790,4136530⟩,
  ⟨3876651,4136399⟩,
  ⟨3876513,4136268⟩,
  ⟨3876374,4136137⟩,
  ⟨3876235,4136006⟩,
  ⟨3876096,4135875⟩,
  ⟨3875958,4135745⟩,
  ⟨3875819,4135614⟩,
  ⟨3875680,4135483⟩,
  ⟨3875542,4135352⟩,
  ⟨3875403,4135222⟩,
  ⟨3875265,4135091⟩,
  ⟨3875126,4134960⟩,
  ⟨3874988,4134830⟩,
  ⟨3874849,4134699⟩,
  ⟨3874711,4134568⟩
]

theorem screenA125000Block03488_03520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03488 screenA125000Boundary03520 screenA125000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3488 screenA125000Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03520_03552 : List CellEndpoint := [
  ⟨3874572,4134438⟩,
  ⟨3874434,4134307⟩,
  ⟨3874296,4134177⟩,
  ⟨3874157,4134047⟩,
  ⟨3874019,4133916⟩,
  ⟨3873881,4133786⟩,
  ⟨3873743,4133656⟩,
  ⟨3873605,4133525⟩,
  ⟨3873467,4133395⟩,
  ⟨3873329,4133265⟩,
  ⟨3873191,4133135⟩,
  ⟨3873053,4133004⟩,
  ⟨3872915,4132874⟩,
  ⟨3872777,4132744⟩,
  ⟨3872639,4132614⟩,
  ⟨3872501,4132484⟩,
  ⟨3872363,4132354⟩,
  ⟨3872226,4132224⟩,
  ⟨3872088,4132094⟩,
  ⟨3871950,4131964⟩,
  ⟨3871812,4131835⟩,
  ⟨3871675,4131705⟩,
  ⟨3871537,4131575⟩,
  ⟨3871400,4131445⟩,
  ⟨3871262,4131316⟩,
  ⟨3871125,4131186⟩,
  ⟨3870987,4131056⟩,
  ⟨3870850,4130927⟩,
  ⟨3870712,4130797⟩,
  ⟨3870575,4130667⟩,
  ⟨3870438,4130538⟩,
  ⟨3870300,4130408⟩
]

theorem screenA125000Block03520_03552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03520 screenA125000Boundary03552 screenA125000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3520 screenA125000Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03552_03584 : List CellEndpoint := [
  ⟨3870163,4130279⟩,
  ⟨3870026,4130150⟩,
  ⟨3869889,4130020⟩,
  ⟨3869751,4129891⟩,
  ⟨3869614,4129761⟩,
  ⟨3869477,4129632⟩,
  ⟨3869340,4129503⟩,
  ⟨3869203,4129374⟩,
  ⟨3869066,4129244⟩,
  ⟨3868929,4129115⟩,
  ⟨3868792,4128986⟩,
  ⟨3868655,4128857⟩,
  ⟨3868519,4128728⟩,
  ⟨3868382,4128599⟩,
  ⟨3868245,4128470⟩,
  ⟨3868108,4128341⟩,
  ⟨3867972,4128212⟩,
  ⟨3867835,4128083⟩,
  ⟨3867698,4127954⟩,
  ⟨3867562,4127825⟩,
  ⟨3867425,4127697⟩,
  ⟨3867289,4127568⟩,
  ⟨3867152,4127439⟩,
  ⟨3867016,4127310⟩,
  ⟨3866879,4127182⟩,
  ⟨3866743,4127053⟩,
  ⟨3866606,4126925⟩,
  ⟨3866470,4126796⟩,
  ⟨3866334,4126667⟩,
  ⟨3866197,4126539⟩,
  ⟨3866061,4126410⟩,
  ⟨3865925,4126282⟩
]

theorem screenA125000Block03552_03584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03552 screenA125000Boundary03584 screenA125000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3552 screenA125000Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03072_03136 : List CellEndpoint := screenA125000Rows03072_03104++screenA125000Rows03104_03136
theorem screenA125000Block03072_03136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary03136 screenA125000Rows03072_03136 :=
  screenA125000Block03072_03104.append screenA125000Block03104_03136

def screenA125000Rows03136_03200 : List CellEndpoint := screenA125000Rows03136_03168++screenA125000Rows03168_03200
theorem screenA125000Block03136_03200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03136 screenA125000Boundary03200 screenA125000Rows03136_03200 :=
  screenA125000Block03136_03168.append screenA125000Block03168_03200

def screenA125000Rows03072_03200 : List CellEndpoint := screenA125000Rows03072_03136++screenA125000Rows03136_03200
theorem screenA125000Block03072_03200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary03200 screenA125000Rows03072_03200 :=
  screenA125000Block03072_03136.append screenA125000Block03136_03200

def screenA125000Rows03200_03264 : List CellEndpoint := screenA125000Rows03200_03232++screenA125000Rows03232_03264
theorem screenA125000Block03200_03264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03200 screenA125000Boundary03264 screenA125000Rows03200_03264 :=
  screenA125000Block03200_03232.append screenA125000Block03232_03264

def screenA125000Rows03264_03328 : List CellEndpoint := screenA125000Rows03264_03296++screenA125000Rows03296_03328
theorem screenA125000Block03264_03328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03264 screenA125000Boundary03328 screenA125000Rows03264_03328 :=
  screenA125000Block03264_03296.append screenA125000Block03296_03328

def screenA125000Rows03200_03328 : List CellEndpoint := screenA125000Rows03200_03264++screenA125000Rows03264_03328
theorem screenA125000Block03200_03328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03200 screenA125000Boundary03328 screenA125000Rows03200_03328 :=
  screenA125000Block03200_03264.append screenA125000Block03264_03328

def screenA125000Rows03072_03328 : List CellEndpoint := screenA125000Rows03072_03200++screenA125000Rows03200_03328
theorem screenA125000Block03072_03328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary03328 screenA125000Rows03072_03328 :=
  screenA125000Block03072_03200.append screenA125000Block03200_03328

def screenA125000Rows03328_03392 : List CellEndpoint := screenA125000Rows03328_03360++screenA125000Rows03360_03392
theorem screenA125000Block03328_03392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03328 screenA125000Boundary03392 screenA125000Rows03328_03392 :=
  screenA125000Block03328_03360.append screenA125000Block03360_03392

def screenA125000Rows03392_03456 : List CellEndpoint := screenA125000Rows03392_03424++screenA125000Rows03424_03456
theorem screenA125000Block03392_03456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03392 screenA125000Boundary03456 screenA125000Rows03392_03456 :=
  screenA125000Block03392_03424.append screenA125000Block03424_03456

def screenA125000Rows03328_03456 : List CellEndpoint := screenA125000Rows03328_03392++screenA125000Rows03392_03456
theorem screenA125000Block03328_03456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03328 screenA125000Boundary03456 screenA125000Rows03328_03456 :=
  screenA125000Block03328_03392.append screenA125000Block03392_03456

def screenA125000Rows03456_03520 : List CellEndpoint := screenA125000Rows03456_03488++screenA125000Rows03488_03520
theorem screenA125000Block03456_03520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03456 screenA125000Boundary03520 screenA125000Rows03456_03520 :=
  screenA125000Block03456_03488.append screenA125000Block03488_03520

def screenA125000Rows03520_03584 : List CellEndpoint := screenA125000Rows03520_03552++screenA125000Rows03552_03584
theorem screenA125000Block03520_03584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03520 screenA125000Boundary03584 screenA125000Rows03520_03584 :=
  screenA125000Block03520_03552.append screenA125000Block03552_03584

def screenA125000Rows03456_03584 : List CellEndpoint := screenA125000Rows03456_03520++screenA125000Rows03520_03584
theorem screenA125000Block03456_03584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03456 screenA125000Boundary03584 screenA125000Rows03456_03584 :=
  screenA125000Block03456_03520.append screenA125000Block03520_03584

def screenA125000Rows03328_03584 : List CellEndpoint := screenA125000Rows03328_03456++screenA125000Rows03456_03584
theorem screenA125000Block03328_03584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03328 screenA125000Boundary03584 screenA125000Rows03328_03584 :=
  screenA125000Block03328_03456.append screenA125000Block03456_03584

def screenA125000Rows03072_03584 : List CellEndpoint := screenA125000Rows03072_03328++screenA125000Rows03328_03584
theorem screenA125000Block03072_03584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary03584 screenA125000Rows03072_03584 :=
  screenA125000Block03072_03328.append screenA125000Block03328_03584

end V8.RealModel.ScreenGrid
