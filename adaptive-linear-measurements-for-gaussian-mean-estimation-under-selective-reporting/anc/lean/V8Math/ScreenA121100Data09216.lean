import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows09216_09248 : List CellEndpoint := [
  ⟨3365743,3660265⟩,
  ⟨3365682,3660209⟩,
  ⟨3365621,3660154⟩,
  ⟨3365560,3660098⟩,
  ⟨3365499,3660043⟩,
  ⟨3365438,3659987⟩,
  ⟨3365377,3659932⟩,
  ⟨3365316,3659876⟩,
  ⟨3365255,3659820⟩,
  ⟨3365194,3659765⟩,
  ⟨3365133,3659709⟩,
  ⟨3365072,3659654⟩,
  ⟨3365011,3659598⟩,
  ⟨3364950,3659543⟩,
  ⟨3364889,3659487⟩,
  ⟨3364828,3659432⟩,
  ⟨3364767,3659376⟩,
  ⟨3364706,3659321⟩,
  ⟨3364645,3659265⟩,
  ⟨3364584,3659210⟩,
  ⟨3364523,3659154⟩,
  ⟨3364462,3659099⟩,
  ⟨3364401,3659043⟩,
  ⟨3364340,3658988⟩,
  ⟨3364279,3658932⟩,
  ⟨3364218,3658877⟩,
  ⟨3364157,3658821⟩,
  ⟨3364096,3658766⟩,
  ⟨3364035,3658710⟩,
  ⟨3363974,3658655⟩,
  ⟨3363913,3658599⟩,
  ⟨3363852,3658544⟩
]

theorem screenA121100Block09216_09248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary09248 screenA121100Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9216 screenA121100Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09248_09280 : List CellEndpoint := [
  ⟨3363791,3658488⟩,
  ⟨3363730,3658433⟩,
  ⟨3363669,3658378⟩,
  ⟨3363608,3658322⟩,
  ⟨3363547,3658267⟩,
  ⟨3363487,3658211⟩,
  ⟨3363426,3658156⟩,
  ⟨3363365,3658101⟩,
  ⟨3363304,3658045⟩,
  ⟨3363243,3657990⟩,
  ⟨3363182,3657934⟩,
  ⟨3363121,3657879⟩,
  ⟨3363060,3657824⟩,
  ⟨3363000,3657768⟩,
  ⟨3362939,3657713⟩,
  ⟨3362878,3657658⟩,
  ⟨3362817,3657602⟩,
  ⟨3362756,3657547⟩,
  ⟨3362695,3657491⟩,
  ⟨3362635,3657436⟩,
  ⟨3362574,3657381⟩,
  ⟨3362513,3657325⟩,
  ⟨3362452,3657270⟩,
  ⟨3362391,3657215⟩,
  ⟨3362331,3657160⟩,
  ⟨3362270,3657104⟩,
  ⟨3362209,3657049⟩,
  ⟨3362148,3656994⟩,
  ⟨3362087,3656938⟩,
  ⟨3362027,3656883⟩,
  ⟨3361966,3656828⟩,
  ⟨3361905,3656772⟩
]

theorem screenA121100Block09248_09280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09248 screenA121100Boundary09280 screenA121100Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9248 screenA121100Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09280_09312 : List CellEndpoint := [
  ⟨3361844,3656717⟩,
  ⟨3361784,3656662⟩,
  ⟨3361723,3656607⟩,
  ⟨3361662,3656551⟩,
  ⟨3361601,3656496⟩,
  ⟨3361541,3656441⟩,
  ⟨3361480,3656386⟩,
  ⟨3361419,3656330⟩,
  ⟨3361359,3656275⟩,
  ⟨3361298,3656220⟩,
  ⟨3361237,3656165⟩,
  ⟨3361176,3656110⟩,
  ⟨3361116,3656054⟩,
  ⟨3361055,3655999⟩,
  ⟨3360994,3655944⟩,
  ⟨3360934,3655889⟩,
  ⟨3360873,3655834⟩,
  ⟨3360812,3655778⟩,
  ⟨3360752,3655723⟩,
  ⟨3360691,3655668⟩,
  ⟨3360630,3655613⟩,
  ⟨3360570,3655558⟩,
  ⟨3360509,3655503⟩,
  ⟨3360448,3655447⟩,
  ⟨3360388,3655392⟩,
  ⟨3360327,3655337⟩,
  ⟨3360266,3655282⟩,
  ⟨3360206,3655227⟩,
  ⟨3360145,3655172⟩,
  ⟨3360085,3655117⟩,
  ⟨3360024,3655061⟩,
  ⟨3359963,3655006⟩
]

theorem screenA121100Block09280_09312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09280 screenA121100Boundary09312 screenA121100Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9280 screenA121100Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09312_09344 : List CellEndpoint := [
  ⟨3359903,3654951⟩,
  ⟨3359842,3654896⟩,
  ⟨3359782,3654841⟩,
  ⟨3359721,3654786⟩,
  ⟨3359660,3654731⟩,
  ⟨3359600,3654676⟩,
  ⟨3359539,3654621⟩,
  ⟨3359479,3654566⟩,
  ⟨3359418,3654511⟩,
  ⟨3359358,3654456⟩,
  ⟨3359297,3654400⟩,
  ⟨3359237,3654345⟩,
  ⟨3359176,3654290⟩,
  ⟨3359115,3654235⟩,
  ⟨3359055,3654180⟩,
  ⟨3358994,3654125⟩,
  ⟨3358934,3654070⟩,
  ⟨3358873,3654015⟩,
  ⟨3358813,3653960⟩,
  ⟨3358752,3653905⟩,
  ⟨3358692,3653850⟩,
  ⟨3358631,3653795⟩,
  ⟨3358571,3653740⟩,
  ⟨3358510,3653685⟩,
  ⟨3358450,3653630⟩,
  ⟨3358390,3653575⟩,
  ⟨3358329,3653520⟩,
  ⟨3358269,3653465⟩,
  ⟨3358208,3653410⟩,
  ⟨3358148,3653355⟩,
  ⟨3358087,3653301⟩,
  ⟨3358027,3653246⟩
]

theorem screenA121100Block09312_09344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09312 screenA121100Boundary09344 screenA121100Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9312 screenA121100Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09344_09376 : List CellEndpoint := [
  ⟨3357966,3653191⟩,
  ⟨3357906,3653136⟩,
  ⟨3357846,3653081⟩,
  ⟨3357785,3653026⟩,
  ⟨3357725,3652971⟩,
  ⟨3357664,3652916⟩,
  ⟨3357604,3652861⟩,
  ⟨3357544,3652806⟩,
  ⟨3357483,3652751⟩,
  ⟨3357423,3652696⟩,
  ⟨3357362,3652642⟩,
  ⟨3357302,3652587⟩,
  ⟨3357242,3652532⟩,
  ⟨3357181,3652477⟩,
  ⟨3357121,3652422⟩,
  ⟨3357061,3652367⟩,
  ⟨3357000,3652312⟩,
  ⟨3356940,3652257⟩,
  ⟨3356880,3652203⟩,
  ⟨3356819,3652148⟩,
  ⟨3356759,3652093⟩,
  ⟨3356699,3652038⟩,
  ⟨3356638,3651983⟩,
  ⟨3356578,3651928⟩,
  ⟨3356518,3651874⟩,
  ⟨3356457,3651819⟩,
  ⟨3356397,3651764⟩,
  ⟨3356337,3651709⟩,
  ⟨3356277,3651654⟩,
  ⟨3356216,3651600⟩,
  ⟨3356156,3651545⟩,
  ⟨3356096,3651490⟩
]

theorem screenA121100Block09344_09376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09344 screenA121100Boundary09376 screenA121100Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9344 screenA121100Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09376_09408 : List CellEndpoint := [
  ⟨3356035,3651435⟩,
  ⟨3355975,3651381⟩,
  ⟨3355915,3651326⟩,
  ⟨3355855,3651271⟩,
  ⟨3355794,3651216⟩,
  ⟨3355734,3651161⟩,
  ⟨3355674,3651107⟩,
  ⟨3355614,3651052⟩,
  ⟨3355553,3650997⟩,
  ⟨3355493,3650943⟩,
  ⟨3355433,3650888⟩,
  ⟨3355373,3650833⟩,
  ⟨3355313,3650778⟩,
  ⟨3355252,3650724⟩,
  ⟨3355192,3650669⟩,
  ⟨3355132,3650614⟩,
  ⟨3355072,3650560⟩,
  ⟨3355012,3650505⟩,
  ⟨3354951,3650450⟩,
  ⟨3354891,3650396⟩,
  ⟨3354831,3650341⟩,
  ⟨3354771,3650286⟩,
  ⟨3354711,3650232⟩,
  ⟨3354651,3650177⟩,
  ⟨3354591,3650122⟩,
  ⟨3354530,3650068⟩,
  ⟨3354470,3650013⟩,
  ⟨3354410,3649958⟩,
  ⟨3354350,3649904⟩,
  ⟨3354290,3649849⟩,
  ⟨3354230,3649794⟩,
  ⟨3354170,3649740⟩
]

theorem screenA121100Block09376_09408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09376 screenA121100Boundary09408 screenA121100Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9376 screenA121100Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09408_09440 : List CellEndpoint := [
  ⟨3354109,3649685⟩,
  ⟨3354049,3649631⟩,
  ⟨3353989,3649576⟩,
  ⟨3353929,3649521⟩,
  ⟨3353869,3649467⟩,
  ⟨3353809,3649412⟩,
  ⟨3353749,3649358⟩,
  ⟨3353689,3649303⟩,
  ⟨3353629,3649248⟩,
  ⟨3353569,3649194⟩,
  ⟨3353509,3649139⟩,
  ⟨3353449,3649085⟩,
  ⟨3353389,3649030⟩,
  ⟨3353328,3648976⟩,
  ⟨3353268,3648921⟩,
  ⟨3353208,3648867⟩,
  ⟨3353148,3648812⟩,
  ⟨3353088,3648758⟩,
  ⟨3353028,3648703⟩,
  ⟨3352968,3648649⟩,
  ⟨3352908,3648594⟩,
  ⟨3352848,3648539⟩,
  ⟨3352788,3648485⟩,
  ⟨3352728,3648430⟩,
  ⟨3352668,3648376⟩,
  ⟨3352608,3648322⟩,
  ⟨3352548,3648267⟩,
  ⟨3352488,3648213⟩,
  ⟨3352428,3648158⟩,
  ⟨3352368,3648104⟩,
  ⟨3352308,3648049⟩,
  ⟨3352248,3647995⟩
]

theorem screenA121100Block09408_09440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09408 screenA121100Boundary09440 screenA121100Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9408 screenA121100Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09440_09472 : List CellEndpoint := [
  ⟨3352189,3647940⟩,
  ⟨3352129,3647886⟩,
  ⟨3352069,3647831⟩,
  ⟨3352009,3647777⟩,
  ⟨3351949,3647723⟩,
  ⟨3351889,3647668⟩,
  ⟨3351829,3647614⟩,
  ⟨3351769,3647559⟩,
  ⟨3351709,3647505⟩,
  ⟨3351649,3647450⟩,
  ⟨3351589,3647396⟩,
  ⟨3351529,3647342⟩,
  ⟨3351470,3647287⟩,
  ⟨3351410,3647233⟩,
  ⟨3351350,3647178⟩,
  ⟨3351290,3647124⟩,
  ⟨3351230,3647070⟩,
  ⟨3351170,3647015⟩,
  ⟨3351110,3646961⟩,
  ⟨3351050,3646907⟩,
  ⟨3350991,3646852⟩,
  ⟨3350931,3646798⟩,
  ⟨3350871,3646744⟩,
  ⟨3350811,3646689⟩,
  ⟨3350751,3646635⟩,
  ⟨3350691,3646581⟩,
  ⟨3350632,3646526⟩,
  ⟨3350572,3646472⟩,
  ⟨3350512,3646418⟩,
  ⟨3350452,3646363⟩,
  ⟨3350392,3646309⟩,
  ⟨3350333,3646255⟩
]

theorem screenA121100Block09440_09472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09440 screenA121100Boundary09472 screenA121100Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9440 screenA121100Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09472_09504 : List CellEndpoint := [
  ⟨3350273,3646201⟩,
  ⟨3350213,3646146⟩,
  ⟨3350153,3646092⟩,
  ⟨3350094,3646038⟩,
  ⟨3350034,3645983⟩,
  ⟨3349974,3645929⟩,
  ⟨3349914,3645875⟩,
  ⟨3349854,3645821⟩,
  ⟨3349795,3645766⟩,
  ⟨3349735,3645712⟩,
  ⟨3349675,3645658⟩,
  ⟨3349616,3645604⟩,
  ⟨3349556,3645549⟩,
  ⟨3349496,3645495⟩,
  ⟨3349436,3645441⟩,
  ⟨3349377,3645387⟩,
  ⟨3349317,3645333⟩,
  ⟨3349257,3645278⟩,
  ⟨3349198,3645224⟩,
  ⟨3349138,3645170⟩,
  ⟨3349078,3645116⟩,
  ⟨3349018,3645062⟩,
  ⟨3348959,3645007⟩,
  ⟨3348899,3644953⟩,
  ⟨3348839,3644899⟩,
  ⟨3348780,3644845⟩,
  ⟨3348720,3644791⟩,
  ⟨3348661,3644737⟩,
  ⟨3348601,3644682⟩,
  ⟨3348541,3644628⟩,
  ⟨3348482,3644574⟩,
  ⟨3348422,3644520⟩
]

theorem screenA121100Block09472_09504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09472 screenA121100Boundary09504 screenA121100Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9472 screenA121100Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09504_09536 : List CellEndpoint := [
  ⟨3348362,3644466⟩,
  ⟨3348303,3644412⟩,
  ⟨3348243,3644358⟩,
  ⟨3348183,3644304⟩,
  ⟨3348124,3644249⟩,
  ⟨3348064,3644195⟩,
  ⟨3348005,3644141⟩,
  ⟨3347945,3644087⟩,
  ⟨3347885,3644033⟩,
  ⟨3347826,3643979⟩,
  ⟨3347766,3643925⟩,
  ⟨3347707,3643871⟩,
  ⟨3347647,3643817⟩,
  ⟨3347587,3643763⟩,
  ⟨3347528,3643709⟩,
  ⟨3347468,3643655⟩,
  ⟨3347409,3643601⟩,
  ⟨3347349,3643546⟩,
  ⟨3347290,3643492⟩,
  ⟨3347230,3643438⟩,
  ⟨3347171,3643384⟩,
  ⟨3347111,3643330⟩,
  ⟨3347052,3643276⟩,
  ⟨3346992,3643222⟩,
  ⟨3346932,3643168⟩,
  ⟨3346873,3643114⟩,
  ⟨3346813,3643060⟩,
  ⟨3346754,3643006⟩,
  ⟨3346694,3642952⟩,
  ⟨3346635,3642898⟩,
  ⟨3346575,3642844⟩,
  ⟨3346516,3642790⟩
]

theorem screenA121100Block09504_09536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09504 screenA121100Boundary09536 screenA121100Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9504 screenA121100Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09536_09568 : List CellEndpoint := [
  ⟨3346456,3642736⟩,
  ⟨3346397,3642682⟩,
  ⟨3346338,3642628⟩,
  ⟨3346278,3642575⟩,
  ⟨3346219,3642521⟩,
  ⟨3346159,3642467⟩,
  ⟨3346100,3642413⟩,
  ⟨3346040,3642359⟩,
  ⟨3345981,3642305⟩,
  ⟨3345921,3642251⟩,
  ⟨3345862,3642197⟩,
  ⟨3345803,3642143⟩,
  ⟨3345743,3642089⟩,
  ⟨3345684,3642035⟩,
  ⟨3345624,3641981⟩,
  ⟨3345565,3641927⟩,
  ⟨3345505,3641874⟩,
  ⟨3345446,3641820⟩,
  ⟨3345387,3641766⟩,
  ⟨3345327,3641712⟩,
  ⟨3345268,3641658⟩,
  ⟨3345209,3641604⟩,
  ⟨3345149,3641550⟩,
  ⟨3345090,3641496⟩,
  ⟨3345030,3641443⟩,
  ⟨3344971,3641389⟩,
  ⟨3344912,3641335⟩,
  ⟨3344852,3641281⟩,
  ⟨3344793,3641227⟩,
  ⟨3344734,3641173⟩,
  ⟨3344674,3641120⟩,
  ⟨3344615,3641066⟩
]

theorem screenA121100Block09536_09568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09536 screenA121100Boundary09568 screenA121100Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9536 screenA121100Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09568_09600 : List CellEndpoint := [
  ⟨3344556,3641012⟩,
  ⟨3344496,3640958⟩,
  ⟨3344437,3640904⟩,
  ⟨3344378,3640851⟩,
  ⟨3344319,3640797⟩,
  ⟨3344259,3640743⟩,
  ⟨3344200,3640689⟩,
  ⟨3344141,3640635⟩,
  ⟨3344081,3640582⟩,
  ⟨3344022,3640528⟩,
  ⟨3343963,3640474⟩,
  ⟨3343904,3640420⟩,
  ⟨3343844,3640367⟩,
  ⟨3343785,3640313⟩,
  ⟨3343726,3640259⟩,
  ⟨3343667,3640205⟩,
  ⟨3343607,3640152⟩,
  ⟨3343548,3640098⟩,
  ⟨3343489,3640044⟩,
  ⟨3343430,3639990⟩,
  ⟨3343370,3639937⟩,
  ⟨3343311,3639883⟩,
  ⟨3343252,3639829⟩,
  ⟨3343193,3639776⟩,
  ⟨3343134,3639722⟩,
  ⟨3343074,3639668⟩,
  ⟨3343015,3639615⟩,
  ⟨3342956,3639561⟩,
  ⟨3342897,3639507⟩,
  ⟨3342838,3639454⟩,
  ⟨3342779,3639400⟩,
  ⟨3342719,3639346⟩
]

theorem screenA121100Block09568_09600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09568 screenA121100Boundary09600 screenA121100Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9568 screenA121100Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09600_09632 : List CellEndpoint := [
  ⟨3342660,3639293⟩,
  ⟨3342601,3639239⟩,
  ⟨3342542,3639185⟩,
  ⟨3342483,3639132⟩,
  ⟨3342424,3639078⟩,
  ⟨3342364,3639024⟩,
  ⟨3342305,3638971⟩,
  ⟨3342246,3638917⟩,
  ⟨3342187,3638863⟩,
  ⟨3342128,3638810⟩,
  ⟨3342069,3638756⟩,
  ⟨3342010,3638703⟩,
  ⟨3341951,3638649⟩,
  ⟨3341892,3638595⟩,
  ⟨3341832,3638542⟩,
  ⟨3341773,3638488⟩,
  ⟨3341714,3638435⟩,
  ⟨3341655,3638381⟩,
  ⟨3341596,3638328⟩,
  ⟨3341537,3638274⟩,
  ⟨3341478,3638220⟩,
  ⟨3341419,3638167⟩,
  ⟨3341360,3638113⟩,
  ⟨3341301,3638060⟩,
  ⟨3341242,3638006⟩,
  ⟨3341183,3637953⟩,
  ⟨3341124,3637899⟩,
  ⟨3341065,3637846⟩,
  ⟨3341006,3637792⟩,
  ⟨3340947,3637739⟩,
  ⟨3340887,3637685⟩,
  ⟨3340828,3637632⟩
]

theorem screenA121100Block09600_09632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09600 screenA121100Boundary09632 screenA121100Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9600 screenA121100Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09632_09664 : List CellEndpoint := [
  ⟨3340769,3637578⟩,
  ⟨3340710,3637525⟩,
  ⟨3340651,3637471⟩,
  ⟨3340592,3637418⟩,
  ⟨3340533,3637364⟩,
  ⟨3340474,3637311⟩,
  ⟨3340415,3637257⟩,
  ⟨3340356,3637204⟩,
  ⟨3340297,3637150⟩,
  ⟨3340238,3637097⟩,
  ⟨3340180,3637043⟩,
  ⟨3340121,3636990⟩,
  ⟨3340062,3636937⟩,
  ⟨3340003,3636883⟩,
  ⟨3339944,3636830⟩,
  ⟨3339885,3636776⟩,
  ⟨3339826,3636723⟩,
  ⟨3339767,3636669⟩,
  ⟨3339708,3636616⟩,
  ⟨3339649,3636563⟩,
  ⟨3339590,3636509⟩,
  ⟨3339531,3636456⟩,
  ⟨3339472,3636402⟩,
  ⟨3339413,3636349⟩,
  ⟨3339354,3636296⟩,
  ⟨3339296,3636242⟩,
  ⟨3339237,3636189⟩,
  ⟨3339178,3636135⟩,
  ⟨3339119,3636082⟩,
  ⟨3339060,3636029⟩,
  ⟨3339001,3635975⟩,
  ⟨3338942,3635922⟩
]

theorem screenA121100Block09632_09664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09632 screenA121100Boundary09664 screenA121100Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9632 screenA121100Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09664_09696 : List CellEndpoint := [
  ⟨3338883,3635869⟩,
  ⟨3338825,3635815⟩,
  ⟨3338766,3635762⟩,
  ⟨3338707,3635709⟩,
  ⟨3338648,3635655⟩,
  ⟨3338589,3635602⟩,
  ⟨3338530,3635549⟩,
  ⟨3338472,3635495⟩,
  ⟨3338413,3635442⟩,
  ⟨3338354,3635389⟩,
  ⟨3338295,3635336⟩,
  ⟨3338236,3635282⟩,
  ⟨3338177,3635229⟩,
  ⟨3338119,3635176⟩,
  ⟨3338060,3635122⟩,
  ⟨3338001,3635069⟩,
  ⟨3337942,3635016⟩,
  ⟨3337884,3634963⟩,
  ⟨3337825,3634909⟩,
  ⟨3337766,3634856⟩,
  ⟨3337707,3634803⟩,
  ⟨3337648,3634750⟩,
  ⟨3337590,3634696⟩,
  ⟨3337531,3634643⟩,
  ⟨3337472,3634590⟩,
  ⟨3337413,3634537⟩,
  ⟨3337355,3634483⟩,
  ⟨3337296,3634430⟩,
  ⟨3337237,3634377⟩,
  ⟨3337179,3634324⟩,
  ⟨3337120,3634271⟩,
  ⟨3337061,3634217⟩
]

theorem screenA121100Block09664_09696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09664 screenA121100Boundary09696 screenA121100Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9664 screenA121100Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09696_09728 : List CellEndpoint := [
  ⟨3337002,3634164⟩,
  ⟨3336944,3634111⟩,
  ⟨3336885,3634058⟩,
  ⟨3336826,3634005⟩,
  ⟨3336768,3633952⟩,
  ⟨3336709,3633898⟩,
  ⟨3336650,3633845⟩,
  ⟨3336592,3633792⟩,
  ⟨3336533,3633739⟩,
  ⟨3336474,3633686⟩,
  ⟨3336416,3633633⟩,
  ⟨3336357,3633579⟩,
  ⟨3336298,3633526⟩,
  ⟨3336240,3633473⟩,
  ⟨3336181,3633420⟩,
  ⟨3336122,3633367⟩,
  ⟨3336064,3633314⟩,
  ⟨3336005,3633261⟩,
  ⟨3335946,3633208⟩,
  ⟨3335888,3633155⟩,
  ⟨3335829,3633101⟩,
  ⟨3335771,3633048⟩,
  ⟨3335712,3632995⟩,
  ⟨3335653,3632942⟩,
  ⟨3335595,3632889⟩,
  ⟨3335536,3632836⟩,
  ⟨3335478,3632783⟩,
  ⟨3335419,3632730⟩,
  ⟨3335360,3632677⟩,
  ⟨3335302,3632624⟩,
  ⟨3335243,3632571⟩,
  ⟨3335185,3632518⟩
]

theorem screenA121100Block09696_09728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09696 screenA121100Boundary09728 screenA121100Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9696 screenA121100Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09216_09280 : List CellEndpoint := screenA121100Rows09216_09248++screenA121100Rows09248_09280
theorem screenA121100Block09216_09280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary09280 screenA121100Rows09216_09280 :=
  screenA121100Block09216_09248.append screenA121100Block09248_09280

def screenA121100Rows09280_09344 : List CellEndpoint := screenA121100Rows09280_09312++screenA121100Rows09312_09344
theorem screenA121100Block09280_09344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09280 screenA121100Boundary09344 screenA121100Rows09280_09344 :=
  screenA121100Block09280_09312.append screenA121100Block09312_09344

def screenA121100Rows09216_09344 : List CellEndpoint := screenA121100Rows09216_09280++screenA121100Rows09280_09344
theorem screenA121100Block09216_09344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary09344 screenA121100Rows09216_09344 :=
  screenA121100Block09216_09280.append screenA121100Block09280_09344

def screenA121100Rows09344_09408 : List CellEndpoint := screenA121100Rows09344_09376++screenA121100Rows09376_09408
theorem screenA121100Block09344_09408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09344 screenA121100Boundary09408 screenA121100Rows09344_09408 :=
  screenA121100Block09344_09376.append screenA121100Block09376_09408

def screenA121100Rows09408_09472 : List CellEndpoint := screenA121100Rows09408_09440++screenA121100Rows09440_09472
theorem screenA121100Block09408_09472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09408 screenA121100Boundary09472 screenA121100Rows09408_09472 :=
  screenA121100Block09408_09440.append screenA121100Block09440_09472

def screenA121100Rows09344_09472 : List CellEndpoint := screenA121100Rows09344_09408++screenA121100Rows09408_09472
theorem screenA121100Block09344_09472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09344 screenA121100Boundary09472 screenA121100Rows09344_09472 :=
  screenA121100Block09344_09408.append screenA121100Block09408_09472

def screenA121100Rows09216_09472 : List CellEndpoint := screenA121100Rows09216_09344++screenA121100Rows09344_09472
theorem screenA121100Block09216_09472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary09472 screenA121100Rows09216_09472 :=
  screenA121100Block09216_09344.append screenA121100Block09344_09472

def screenA121100Rows09472_09536 : List CellEndpoint := screenA121100Rows09472_09504++screenA121100Rows09504_09536
theorem screenA121100Block09472_09536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09472 screenA121100Boundary09536 screenA121100Rows09472_09536 :=
  screenA121100Block09472_09504.append screenA121100Block09504_09536

def screenA121100Rows09536_09600 : List CellEndpoint := screenA121100Rows09536_09568++screenA121100Rows09568_09600
theorem screenA121100Block09536_09600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09536 screenA121100Boundary09600 screenA121100Rows09536_09600 :=
  screenA121100Block09536_09568.append screenA121100Block09568_09600

def screenA121100Rows09472_09600 : List CellEndpoint := screenA121100Rows09472_09536++screenA121100Rows09536_09600
theorem screenA121100Block09472_09600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09472 screenA121100Boundary09600 screenA121100Rows09472_09600 :=
  screenA121100Block09472_09536.append screenA121100Block09536_09600

def screenA121100Rows09600_09664 : List CellEndpoint := screenA121100Rows09600_09632++screenA121100Rows09632_09664
theorem screenA121100Block09600_09664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09600 screenA121100Boundary09664 screenA121100Rows09600_09664 :=
  screenA121100Block09600_09632.append screenA121100Block09632_09664

def screenA121100Rows09664_09728 : List CellEndpoint := screenA121100Rows09664_09696++screenA121100Rows09696_09728
theorem screenA121100Block09664_09728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09664 screenA121100Boundary09728 screenA121100Rows09664_09728 :=
  screenA121100Block09664_09696.append screenA121100Block09696_09728

def screenA121100Rows09600_09728 : List CellEndpoint := screenA121100Rows09600_09664++screenA121100Rows09664_09728
theorem screenA121100Block09600_09728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09600 screenA121100Boundary09728 screenA121100Rows09600_09728 :=
  screenA121100Block09600_09664.append screenA121100Block09664_09728

def screenA121100Rows09472_09728 : List CellEndpoint := screenA121100Rows09472_09600++screenA121100Rows09600_09728
theorem screenA121100Block09472_09728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09472 screenA121100Boundary09728 screenA121100Rows09472_09728 :=
  screenA121100Block09472_09600.append screenA121100Block09600_09728

def screenA121100Rows09216_09728 : List CellEndpoint := screenA121100Rows09216_09472++screenA121100Rows09472_09728
theorem screenA121100Block09216_09728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary09728 screenA121100Rows09216_09728 :=
  screenA121100Block09216_09472.append screenA121100Block09472_09728

end V8.RealModel.ScreenGrid
