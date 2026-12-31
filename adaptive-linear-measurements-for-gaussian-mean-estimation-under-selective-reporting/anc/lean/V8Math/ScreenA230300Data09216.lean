import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows09216_09248 : List CellEndpoint := [
  ⟨3547997,3828726⟩,
  ⟨3547939,3828673⟩,
  ⟨3547882,3828620⟩,
  ⟨3547824,3828566⟩,
  ⟨3547766,3828513⟩,
  ⟨3547708,3828459⟩,
  ⟨3547650,3828406⟩,
  ⟨3547593,3828353⟩,
  ⟨3547535,3828299⟩,
  ⟨3547477,3828246⟩,
  ⟨3547419,3828192⟩,
  ⟨3547362,3828139⟩,
  ⟨3547304,3828086⟩,
  ⟨3547246,3828032⟩,
  ⟨3547189,3827979⟩,
  ⟨3547131,3827926⟩,
  ⟨3547073,3827872⟩,
  ⟨3547015,3827819⟩,
  ⟨3546958,3827766⟩,
  ⟨3546900,3827712⟩,
  ⟨3546842,3827659⟩,
  ⟨3546785,3827606⟩,
  ⟨3546727,3827552⟩,
  ⟨3546669,3827499⟩,
  ⟨3546612,3827446⟩,
  ⟨3546554,3827392⟩,
  ⟨3546496,3827339⟩,
  ⟨3546439,3827286⟩,
  ⟨3546381,3827233⟩,
  ⟨3546323,3827179⟩,
  ⟨3546266,3827126⟩,
  ⟨3546208,3827073⟩
]

theorem screenA230300Block09216_09248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary09248 screenA230300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9216 screenA230300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09248_09280 : List CellEndpoint := [
  ⟨3546150,3827020⟩,
  ⟨3546093,3826966⟩,
  ⟨3546035,3826913⟩,
  ⟨3545978,3826860⟩,
  ⟨3545920,3826807⟩,
  ⟨3545862,3826753⟩,
  ⟨3545805,3826700⟩,
  ⟨3545747,3826647⟩,
  ⟨3545690,3826594⟩,
  ⟨3545632,3826541⟩,
  ⟨3545574,3826487⟩,
  ⟨3545517,3826434⟩,
  ⟨3545459,3826381⟩,
  ⟨3545402,3826328⟩,
  ⟨3545344,3826275⟩,
  ⟨3545287,3826221⟩,
  ⟨3545229,3826168⟩,
  ⟨3545172,3826115⟩,
  ⟨3545114,3826062⟩,
  ⟨3545056,3826009⟩,
  ⟨3544999,3825956⟩,
  ⟨3544941,3825902⟩,
  ⟨3544884,3825849⟩,
  ⟨3544826,3825796⟩,
  ⟨3544769,3825743⟩,
  ⟨3544711,3825690⟩,
  ⟨3544654,3825637⟩,
  ⟨3544596,3825584⟩,
  ⟨3544539,3825530⟩,
  ⟨3544481,3825477⟩,
  ⟨3544424,3825424⟩,
  ⟨3544366,3825371⟩
]

theorem screenA230300Block09248_09280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09248 screenA230300Boundary09280 screenA230300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9248 screenA230300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09280_09312 : List CellEndpoint := [
  ⟨3544309,3825318⟩,
  ⟨3544251,3825265⟩,
  ⟨3544194,3825212⟩,
  ⟨3544137,3825159⟩,
  ⟨3544079,3825106⟩,
  ⟨3544022,3825053⟩,
  ⟨3543964,3825000⟩,
  ⟨3543907,3824947⟩,
  ⟨3543849,3824893⟩,
  ⟨3543792,3824840⟩,
  ⟨3543735,3824787⟩,
  ⟨3543677,3824734⟩,
  ⟨3543620,3824681⟩,
  ⟨3543562,3824628⟩,
  ⟨3543505,3824575⟩,
  ⟨3543447,3824522⟩,
  ⟨3543390,3824469⟩,
  ⟨3543333,3824416⟩,
  ⟨3543275,3824363⟩,
  ⟨3543218,3824310⟩,
  ⟨3543161,3824257⟩,
  ⟨3543103,3824204⟩,
  ⟨3543046,3824151⟩,
  ⟨3542989,3824098⟩,
  ⟨3542931,3824045⟩,
  ⟨3542874,3823992⟩,
  ⟨3542817,3823939⟩,
  ⟨3542759,3823886⟩,
  ⟨3542702,3823833⟩,
  ⟨3542645,3823781⟩,
  ⟨3542587,3823728⟩,
  ⟨3542530,3823675⟩
]

theorem screenA230300Block09280_09312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09280 screenA230300Boundary09312 screenA230300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9280 screenA230300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09312_09344 : List CellEndpoint := [
  ⟨3542473,3823622⟩,
  ⟨3542415,3823569⟩,
  ⟨3542358,3823516⟩,
  ⟨3542301,3823463⟩,
  ⟨3542243,3823410⟩,
  ⟨3542186,3823357⟩,
  ⟨3542129,3823304⟩,
  ⟨3542072,3823251⟩,
  ⟨3542014,3823198⟩,
  ⟨3541957,3823146⟩,
  ⟨3541900,3823093⟩,
  ⟨3541843,3823040⟩,
  ⟨3541785,3822987⟩,
  ⟨3541728,3822934⟩,
  ⟨3541671,3822881⟩,
  ⟨3541614,3822828⟩,
  ⟨3541556,3822775⟩,
  ⟨3541499,3822723⟩,
  ⟨3541442,3822670⟩,
  ⟨3541385,3822617⟩,
  ⟨3541328,3822564⟩,
  ⟨3541270,3822511⟩,
  ⟨3541213,3822458⟩,
  ⟨3541156,3822406⟩,
  ⟨3541099,3822353⟩,
  ⟨3541042,3822300⟩,
  ⟨3540984,3822247⟩,
  ⟨3540927,3822194⟩,
  ⟨3540870,3822142⟩,
  ⟨3540813,3822089⟩,
  ⟨3540756,3822036⟩,
  ⟨3540699,3821983⟩
]

theorem screenA230300Block09312_09344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09312 screenA230300Boundary09344 screenA230300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9312 screenA230300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09344_09376 : List CellEndpoint := [
  ⟨3540642,3821931⟩,
  ⟨3540584,3821878⟩,
  ⟨3540527,3821825⟩,
  ⟨3540470,3821772⟩,
  ⟨3540413,3821719⟩,
  ⟨3540356,3821667⟩,
  ⟨3540299,3821614⟩,
  ⟨3540242,3821561⟩,
  ⟨3540185,3821509⟩,
  ⟨3540127,3821456⟩,
  ⟨3540070,3821403⟩,
  ⟨3540013,3821350⟩,
  ⟨3539956,3821298⟩,
  ⟨3539899,3821245⟩,
  ⟨3539842,3821192⟩,
  ⟨3539785,3821140⟩,
  ⟨3539728,3821087⟩,
  ⟨3539671,3821034⟩,
  ⟨3539614,3820981⟩,
  ⟨3539557,3820929⟩,
  ⟨3539500,3820876⟩,
  ⟨3539443,3820823⟩,
  ⟨3539386,3820771⟩,
  ⟨3539329,3820718⟩,
  ⟨3539272,3820665⟩,
  ⟨3539215,3820613⟩,
  ⟨3539158,3820560⟩,
  ⟨3539100,3820508⟩,
  ⟨3539043,3820455⟩,
  ⟨3538986,3820402⟩,
  ⟨3538929,3820350⟩,
  ⟨3538872,3820297⟩
]

theorem screenA230300Block09344_09376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09344 screenA230300Boundary09376 screenA230300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9344 screenA230300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09376_09408 : List CellEndpoint := [
  ⟨3538816,3820244⟩,
  ⟨3538759,3820192⟩,
  ⟨3538702,3820139⟩,
  ⟨3538645,3820087⟩,
  ⟨3538588,3820034⟩,
  ⟨3538531,3819981⟩,
  ⟨3538474,3819929⟩,
  ⟨3538417,3819876⟩,
  ⟨3538360,3819824⟩,
  ⟨3538303,3819771⟩,
  ⟨3538246,3819719⟩,
  ⟨3538189,3819666⟩,
  ⟨3538132,3819613⟩,
  ⟨3538075,3819561⟩,
  ⟨3538018,3819508⟩,
  ⟨3537961,3819456⟩,
  ⟨3537904,3819403⟩,
  ⟨3537847,3819351⟩,
  ⟨3537791,3819298⟩,
  ⟨3537734,3819246⟩,
  ⟨3537677,3819193⟩,
  ⟨3537620,3819141⟩,
  ⟨3537563,3819088⟩,
  ⟨3537506,3819036⟩,
  ⟨3537449,3818983⟩,
  ⟨3537392,3818931⟩,
  ⟨3537336,3818878⟩,
  ⟨3537279,3818826⟩,
  ⟨3537222,3818773⟩,
  ⟨3537165,3818721⟩,
  ⟨3537108,3818668⟩,
  ⟨3537051,3818616⟩
]

theorem screenA230300Block09376_09408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09376 screenA230300Boundary09408 screenA230300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9376 screenA230300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09408_09440 : List CellEndpoint := [
  ⟨3536995,3818563⟩,
  ⟨3536938,3818511⟩,
  ⟨3536881,3818459⟩,
  ⟨3536824,3818406⟩,
  ⟨3536767,3818354⟩,
  ⟨3536710,3818301⟩,
  ⟨3536654,3818249⟩,
  ⟨3536597,3818196⟩,
  ⟨3536540,3818144⟩,
  ⟨3536483,3818092⟩,
  ⟨3536427,3818039⟩,
  ⟨3536370,3817987⟩,
  ⟨3536313,3817934⟩,
  ⟨3536256,3817882⟩,
  ⟨3536199,3817830⟩,
  ⟨3536143,3817777⟩,
  ⟨3536086,3817725⟩,
  ⟨3536029,3817672⟩,
  ⟨3535972,3817620⟩,
  ⟨3535916,3817568⟩,
  ⟨3535859,3817515⟩,
  ⟨3535802,3817463⟩,
  ⟨3535746,3817411⟩,
  ⟨3535689,3817358⟩,
  ⟨3535632,3817306⟩,
  ⟨3535575,3817254⟩,
  ⟨3535519,3817201⟩,
  ⟨3535462,3817149⟩,
  ⟨3535405,3817097⟩,
  ⟨3535349,3817044⟩,
  ⟨3535292,3816992⟩,
  ⟨3535235,3816940⟩
]

theorem screenA230300Block09408_09440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09408 screenA230300Boundary09440 screenA230300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9408 screenA230300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09440_09472 : List CellEndpoint := [
  ⟨3535179,3816888⟩,
  ⟨3535122,3816835⟩,
  ⟨3535065,3816783⟩,
  ⟨3535009,3816731⟩,
  ⟨3534952,3816678⟩,
  ⟨3534895,3816626⟩,
  ⟨3534839,3816574⟩,
  ⟨3534782,3816522⟩,
  ⟨3534725,3816469⟩,
  ⟨3534669,3816417⟩,
  ⟨3534612,3816365⟩,
  ⟨3534556,3816313⟩,
  ⟨3534499,3816260⟩,
  ⟨3534442,3816208⟩,
  ⟨3534386,3816156⟩,
  ⟨3534329,3816104⟩,
  ⟨3534273,3816051⟩,
  ⟨3534216,3815999⟩,
  ⟨3534159,3815947⟩,
  ⟨3534103,3815895⟩,
  ⟨3534046,3815843⟩,
  ⟨3533990,3815790⟩,
  ⟨3533933,3815738⟩,
  ⟨3533877,3815686⟩,
  ⟨3533820,3815634⟩,
  ⟨3533764,3815582⟩,
  ⟨3533707,3815530⟩,
  ⟨3533651,3815477⟩,
  ⟨3533594,3815425⟩,
  ⟨3533537,3815373⟩,
  ⟨3533481,3815321⟩,
  ⟨3533424,3815269⟩
]

theorem screenA230300Block09440_09472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09440 screenA230300Boundary09472 screenA230300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9440 screenA230300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09472_09504 : List CellEndpoint := [
  ⟨3533368,3815217⟩,
  ⟨3533311,3815164⟩,
  ⟨3533255,3815112⟩,
  ⟨3533198,3815060⟩,
  ⟨3533142,3815008⟩,
  ⟨3533085,3814956⟩,
  ⟨3533029,3814904⟩,
  ⟨3532972,3814852⟩,
  ⟨3532916,3814800⟩,
  ⟨3532860,3814748⟩,
  ⟨3532803,3814695⟩,
  ⟨3532747,3814643⟩,
  ⟨3532690,3814591⟩,
  ⟨3532634,3814539⟩,
  ⟨3532577,3814487⟩,
  ⟨3532521,3814435⟩,
  ⟨3532464,3814383⟩,
  ⟨3532408,3814331⟩,
  ⟨3532351,3814279⟩,
  ⟨3532295,3814227⟩,
  ⟨3532239,3814175⟩,
  ⟨3532182,3814123⟩,
  ⟨3532126,3814071⟩,
  ⟨3532069,3814019⟩,
  ⟨3532013,3813967⟩,
  ⟨3531957,3813915⟩,
  ⟨3531900,3813863⟩,
  ⟨3531844,3813811⟩,
  ⟨3531787,3813759⟩,
  ⟨3531731,3813707⟩,
  ⟨3531675,3813655⟩,
  ⟨3531618,3813603⟩
]

theorem screenA230300Block09472_09504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09472 screenA230300Boundary09504 screenA230300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9472 screenA230300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09504_09536 : List CellEndpoint := [
  ⟨3531562,3813551⟩,
  ⟨3531506,3813499⟩,
  ⟨3531449,3813447⟩,
  ⟨3531393,3813395⟩,
  ⟨3531337,3813343⟩,
  ⟨3531280,3813291⟩,
  ⟨3531224,3813239⟩,
  ⟨3531168,3813187⟩,
  ⟨3531111,3813135⟩,
  ⟨3531055,3813083⟩,
  ⟨3530999,3813031⟩,
  ⟨3530942,3812979⟩,
  ⟨3530886,3812927⟩,
  ⟨3530830,3812875⟩,
  ⟨3530773,3812823⟩,
  ⟨3530717,3812771⟩,
  ⟨3530661,3812720⟩,
  ⟨3530605,3812668⟩,
  ⟨3530548,3812616⟩,
  ⟨3530492,3812564⟩,
  ⟨3530436,3812512⟩,
  ⟨3530380,3812460⟩,
  ⟨3530323,3812408⟩,
  ⟨3530267,3812356⟩,
  ⟨3530211,3812304⟩,
  ⟨3530155,3812253⟩,
  ⟨3530098,3812201⟩,
  ⟨3530042,3812149⟩,
  ⟨3529986,3812097⟩,
  ⟨3529930,3812045⟩,
  ⟨3529873,3811993⟩,
  ⟨3529817,3811941⟩
]

theorem screenA230300Block09504_09536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09504 screenA230300Boundary09536 screenA230300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9504 screenA230300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09536_09568 : List CellEndpoint := [
  ⟨3529761,3811890⟩,
  ⟨3529705,3811838⟩,
  ⟨3529649,3811786⟩,
  ⟨3529592,3811734⟩,
  ⟨3529536,3811682⟩,
  ⟨3529480,3811631⟩,
  ⟨3529424,3811579⟩,
  ⟨3529368,3811527⟩,
  ⟨3529312,3811475⟩,
  ⟨3529255,3811423⟩,
  ⟨3529199,3811372⟩,
  ⟨3529143,3811320⟩,
  ⟨3529087,3811268⟩,
  ⟨3529031,3811216⟩,
  ⟨3528975,3811165⟩,
  ⟨3528918,3811113⟩,
  ⟨3528862,3811061⟩,
  ⟨3528806,3811009⟩,
  ⟨3528750,3810957⟩,
  ⟨3528694,3810906⟩,
  ⟨3528638,3810854⟩,
  ⟨3528582,3810802⟩,
  ⟨3528526,3810751⟩,
  ⟨3528470,3810699⟩,
  ⟨3528414,3810647⟩,
  ⟨3528357,3810595⟩,
  ⟨3528301,3810544⟩,
  ⟨3528245,3810492⟩,
  ⟨3528189,3810440⟩,
  ⟨3528133,3810389⟩,
  ⟨3528077,3810337⟩,
  ⟨3528021,3810285⟩
]

theorem screenA230300Block09536_09568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09536 screenA230300Boundary09568 screenA230300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9536 screenA230300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09568_09600 : List CellEndpoint := [
  ⟨3527965,3810234⟩,
  ⟨3527909,3810182⟩,
  ⟨3527853,3810130⟩,
  ⟨3527797,3810079⟩,
  ⟨3527741,3810027⟩,
  ⟨3527685,3809975⟩,
  ⟨3527629,3809924⟩,
  ⟨3527573,3809872⟩,
  ⟨3527517,3809820⟩,
  ⟨3527461,3809769⟩,
  ⟨3527405,3809717⟩,
  ⟨3527349,3809665⟩,
  ⟨3527293,3809614⟩,
  ⟨3527237,3809562⟩,
  ⟨3527181,3809511⟩,
  ⟨3527125,3809459⟩,
  ⟨3527069,3809407⟩,
  ⟨3527013,3809356⟩,
  ⟨3526957,3809304⟩,
  ⟨3526901,3809253⟩,
  ⟨3526845,3809201⟩,
  ⟨3526789,3809149⟩,
  ⟨3526733,3809098⟩,
  ⟨3526677,3809046⟩,
  ⟨3526621,3808995⟩,
  ⟨3526565,3808943⟩,
  ⟨3526509,3808892⟩,
  ⟨3526453,3808840⟩,
  ⟨3526397,3808789⟩,
  ⟨3526342,3808737⟩,
  ⟨3526286,3808685⟩,
  ⟨3526230,3808634⟩
]

theorem screenA230300Block09568_09600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09568 screenA230300Boundary09600 screenA230300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9568 screenA230300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09600_09632 : List CellEndpoint := [
  ⟨3526174,3808582⟩,
  ⟨3526118,3808531⟩,
  ⟨3526062,3808479⟩,
  ⟨3526006,3808428⟩,
  ⟨3525950,3808376⟩,
  ⟨3525894,3808325⟩,
  ⟨3525839,3808273⟩,
  ⟨3525783,3808222⟩,
  ⟨3525727,3808170⟩,
  ⟨3525671,3808119⟩,
  ⟨3525615,3808067⟩,
  ⟨3525559,3808016⟩,
  ⟨3525504,3807964⟩,
  ⟨3525448,3807913⟩,
  ⟨3525392,3807862⟩,
  ⟨3525336,3807810⟩,
  ⟨3525280,3807759⟩,
  ⟨3525224,3807707⟩,
  ⟨3525169,3807656⟩,
  ⟨3525113,3807604⟩,
  ⟨3525057,3807553⟩,
  ⟨3525001,3807501⟩,
  ⟨3524945,3807450⟩,
  ⟨3524890,3807399⟩,
  ⟨3524834,3807347⟩,
  ⟨3524778,3807296⟩,
  ⟨3524722,3807244⟩,
  ⟨3524666,3807193⟩,
  ⟨3524611,3807142⟩,
  ⟨3524555,3807090⟩,
  ⟨3524499,3807039⟩,
  ⟨3524443,3806987⟩
]

theorem screenA230300Block09600_09632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09600 screenA230300Boundary09632 screenA230300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9600 screenA230300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09632_09664 : List CellEndpoint := [
  ⟨3524388,3806936⟩,
  ⟨3524332,3806885⟩,
  ⟨3524276,3806833⟩,
  ⟨3524220,3806782⟩,
  ⟨3524165,3806731⟩,
  ⟨3524109,3806679⟩,
  ⟨3524053,3806628⟩,
  ⟨3523998,3806577⟩,
  ⟨3523942,3806525⟩,
  ⟨3523886,3806474⟩,
  ⟨3523830,3806423⟩,
  ⟨3523775,3806371⟩,
  ⟨3523719,3806320⟩,
  ⟨3523663,3806269⟩,
  ⟨3523608,3806217⟩,
  ⟨3523552,3806166⟩,
  ⟨3523496,3806115⟩,
  ⟨3523441,3806063⟩,
  ⟨3523385,3806012⟩,
  ⟨3523329,3805961⟩,
  ⟨3523274,3805910⟩,
  ⟨3523218,3805858⟩,
  ⟨3523162,3805807⟩,
  ⟨3523107,3805756⟩,
  ⟨3523051,3805704⟩,
  ⟨3522995,3805653⟩,
  ⟨3522940,3805602⟩,
  ⟨3522884,3805551⟩,
  ⟨3522829,3805499⟩,
  ⟨3522773,3805448⟩,
  ⟨3522717,3805397⟩,
  ⟨3522662,3805346⟩
]

theorem screenA230300Block09632_09664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09632 screenA230300Boundary09664 screenA230300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9632 screenA230300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09664_09696 : List CellEndpoint := [
  ⟨3522606,3805295⟩,
  ⟨3522551,3805243⟩,
  ⟨3522495,3805192⟩,
  ⟨3522439,3805141⟩,
  ⟨3522384,3805090⟩,
  ⟨3522328,3805038⟩,
  ⟨3522273,3804987⟩,
  ⟨3522217,3804936⟩,
  ⟨3522162,3804885⟩,
  ⟨3522106,3804834⟩,
  ⟨3522050,3804783⟩,
  ⟨3521995,3804731⟩,
  ⟨3521939,3804680⟩,
  ⟨3521884,3804629⟩,
  ⟨3521828,3804578⟩,
  ⟨3521773,3804527⟩,
  ⟨3521717,3804476⟩,
  ⟨3521662,3804424⟩,
  ⟨3521606,3804373⟩,
  ⟨3521551,3804322⟩,
  ⟨3521495,3804271⟩,
  ⟨3521440,3804220⟩,
  ⟨3521384,3804169⟩,
  ⟨3521329,3804118⟩,
  ⟨3521273,3804067⟩,
  ⟨3521218,3804015⟩,
  ⟨3521162,3803964⟩,
  ⟨3521107,3803913⟩,
  ⟨3521051,3803862⟩,
  ⟨3520996,3803811⟩,
  ⟨3520940,3803760⟩,
  ⟨3520885,3803709⟩
]

theorem screenA230300Block09664_09696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09664 screenA230300Boundary09696 screenA230300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9664 screenA230300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09696_09728 : List CellEndpoint := [
  ⟨3520829,3803658⟩,
  ⟨3520774,3803607⟩,
  ⟨3520718,3803556⟩,
  ⟨3520663,3803505⟩,
  ⟨3520608,3803454⟩,
  ⟨3520552,3803403⟩,
  ⟨3520497,3803351⟩,
  ⟨3520441,3803300⟩,
  ⟨3520386,3803249⟩,
  ⟨3520331,3803198⟩,
  ⟨3520275,3803147⟩,
  ⟨3520220,3803096⟩,
  ⟨3520164,3803045⟩,
  ⟨3520109,3802994⟩,
  ⟨3520054,3802943⟩,
  ⟨3519998,3802892⟩,
  ⟨3519943,3802841⟩,
  ⟨3519887,3802790⟩,
  ⟨3519832,3802739⟩,
  ⟨3519777,3802688⟩,
  ⟨3519721,3802637⟩,
  ⟨3519666,3802586⟩,
  ⟨3519611,3802535⟩,
  ⟨3519555,3802484⟩,
  ⟨3519500,3802433⟩,
  ⟨3519445,3802382⟩,
  ⟨3519389,3802332⟩,
  ⟨3519334,3802281⟩,
  ⟨3519279,3802230⟩,
  ⟨3519223,3802179⟩,
  ⟨3519168,3802128⟩,
  ⟨3519113,3802077⟩
]

theorem screenA230300Block09696_09728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09696 screenA230300Boundary09728 screenA230300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9696 screenA230300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09216_09280 : List CellEndpoint := screenA230300Rows09216_09248++screenA230300Rows09248_09280
theorem screenA230300Block09216_09280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary09280 screenA230300Rows09216_09280 :=
  screenA230300Block09216_09248.append screenA230300Block09248_09280

def screenA230300Rows09280_09344 : List CellEndpoint := screenA230300Rows09280_09312++screenA230300Rows09312_09344
theorem screenA230300Block09280_09344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09280 screenA230300Boundary09344 screenA230300Rows09280_09344 :=
  screenA230300Block09280_09312.append screenA230300Block09312_09344

def screenA230300Rows09216_09344 : List CellEndpoint := screenA230300Rows09216_09280++screenA230300Rows09280_09344
theorem screenA230300Block09216_09344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary09344 screenA230300Rows09216_09344 :=
  screenA230300Block09216_09280.append screenA230300Block09280_09344

def screenA230300Rows09344_09408 : List CellEndpoint := screenA230300Rows09344_09376++screenA230300Rows09376_09408
theorem screenA230300Block09344_09408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09344 screenA230300Boundary09408 screenA230300Rows09344_09408 :=
  screenA230300Block09344_09376.append screenA230300Block09376_09408

def screenA230300Rows09408_09472 : List CellEndpoint := screenA230300Rows09408_09440++screenA230300Rows09440_09472
theorem screenA230300Block09408_09472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09408 screenA230300Boundary09472 screenA230300Rows09408_09472 :=
  screenA230300Block09408_09440.append screenA230300Block09440_09472

def screenA230300Rows09344_09472 : List CellEndpoint := screenA230300Rows09344_09408++screenA230300Rows09408_09472
theorem screenA230300Block09344_09472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09344 screenA230300Boundary09472 screenA230300Rows09344_09472 :=
  screenA230300Block09344_09408.append screenA230300Block09408_09472

def screenA230300Rows09216_09472 : List CellEndpoint := screenA230300Rows09216_09344++screenA230300Rows09344_09472
theorem screenA230300Block09216_09472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary09472 screenA230300Rows09216_09472 :=
  screenA230300Block09216_09344.append screenA230300Block09344_09472

def screenA230300Rows09472_09536 : List CellEndpoint := screenA230300Rows09472_09504++screenA230300Rows09504_09536
theorem screenA230300Block09472_09536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09472 screenA230300Boundary09536 screenA230300Rows09472_09536 :=
  screenA230300Block09472_09504.append screenA230300Block09504_09536

def screenA230300Rows09536_09600 : List CellEndpoint := screenA230300Rows09536_09568++screenA230300Rows09568_09600
theorem screenA230300Block09536_09600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09536 screenA230300Boundary09600 screenA230300Rows09536_09600 :=
  screenA230300Block09536_09568.append screenA230300Block09568_09600

def screenA230300Rows09472_09600 : List CellEndpoint := screenA230300Rows09472_09536++screenA230300Rows09536_09600
theorem screenA230300Block09472_09600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09472 screenA230300Boundary09600 screenA230300Rows09472_09600 :=
  screenA230300Block09472_09536.append screenA230300Block09536_09600

def screenA230300Rows09600_09664 : List CellEndpoint := screenA230300Rows09600_09632++screenA230300Rows09632_09664
theorem screenA230300Block09600_09664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09600 screenA230300Boundary09664 screenA230300Rows09600_09664 :=
  screenA230300Block09600_09632.append screenA230300Block09632_09664

def screenA230300Rows09664_09728 : List CellEndpoint := screenA230300Rows09664_09696++screenA230300Rows09696_09728
theorem screenA230300Block09664_09728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09664 screenA230300Boundary09728 screenA230300Rows09664_09728 :=
  screenA230300Block09664_09696.append screenA230300Block09696_09728

def screenA230300Rows09600_09728 : List CellEndpoint := screenA230300Rows09600_09664++screenA230300Rows09664_09728
theorem screenA230300Block09600_09728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09600 screenA230300Boundary09728 screenA230300Rows09600_09728 :=
  screenA230300Block09600_09664.append screenA230300Block09664_09728

def screenA230300Rows09472_09728 : List CellEndpoint := screenA230300Rows09472_09600++screenA230300Rows09600_09728
theorem screenA230300Block09472_09728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09472 screenA230300Boundary09728 screenA230300Rows09472_09728 :=
  screenA230300Block09472_09600.append screenA230300Block09600_09728

def screenA230300Rows09216_09728 : List CellEndpoint := screenA230300Rows09216_09472++screenA230300Rows09472_09728
theorem screenA230300Block09216_09728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary09728 screenA230300Rows09216_09728 :=
  screenA230300Block09216_09472.append screenA230300Block09472_09728

end V8.RealModel.ScreenGrid
