import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows09728_09760 : List CellEndpoint := [
  ⟨3540170,3822019⟩,
  ⟨3540114,3821968⟩,
  ⟨3540059,3821918⟩,
  ⟨3540004,3821867⟩,
  ⟨3539949,3821816⟩,
  ⟨3539894,3821766⟩,
  ⟨3539839,3821715⟩,
  ⟨3539784,3821664⟩,
  ⟨3539729,3821614⟩,
  ⟨3539673,3821563⟩,
  ⟨3539618,3821512⟩,
  ⟨3539563,3821462⟩,
  ⟨3539508,3821411⟩,
  ⟨3539453,3821360⟩,
  ⟨3539398,3821310⟩,
  ⟨3539343,3821259⟩,
  ⟨3539288,3821209⟩,
  ⟨3539233,3821158⟩,
  ⟨3539178,3821107⟩,
  ⟨3539123,3821057⟩,
  ⟨3539067,3821006⟩,
  ⟨3539012,3820956⟩,
  ⟨3538957,3820905⟩,
  ⟨3538902,3820854⟩,
  ⟨3538847,3820804⟩,
  ⟨3538792,3820753⟩,
  ⟨3538737,3820703⟩,
  ⟨3538682,3820652⟩,
  ⟨3538627,3820602⟩,
  ⟨3538572,3820551⟩,
  ⟨3538517,3820501⟩,
  ⟨3538462,3820450⟩
]

theorem screenA247400Block09728_09760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09728 screenA247400Boundary09760 screenA247400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9728 screenA247400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09760_09792 : List CellEndpoint := [
  ⟨3538407,3820399⟩,
  ⟨3538352,3820349⟩,
  ⟨3538297,3820298⟩,
  ⟨3538242,3820248⟩,
  ⟨3538187,3820197⟩,
  ⟨3538132,3820147⟩,
  ⟨3538077,3820096⟩,
  ⟨3538022,3820046⟩,
  ⟨3537967,3819995⟩,
  ⟨3537912,3819945⟩,
  ⟨3537857,3819894⟩,
  ⟨3537802,3819844⟩,
  ⟨3537747,3819793⟩,
  ⟨3537692,3819743⟩,
  ⟨3537637,3819692⟩,
  ⟨3537582,3819642⟩,
  ⟨3537527,3819591⟩,
  ⟨3537472,3819541⟩,
  ⟨3537417,3819490⟩,
  ⟨3537362,3819440⟩,
  ⟨3537308,3819390⟩,
  ⟨3537253,3819339⟩,
  ⟨3537198,3819289⟩,
  ⟨3537143,3819238⟩,
  ⟨3537088,3819188⟩,
  ⟨3537033,3819137⟩,
  ⟨3536978,3819087⟩,
  ⟨3536923,3819037⟩,
  ⟨3536868,3818986⟩,
  ⟨3536813,3818936⟩,
  ⟨3536758,3818885⟩,
  ⟨3536704,3818835⟩
]

theorem screenA247400Block09760_09792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09760 screenA247400Boundary09792 screenA247400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9760 screenA247400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09792_09824 : List CellEndpoint := [
  ⟨3536649,3818785⟩,
  ⟨3536594,3818734⟩,
  ⟨3536539,3818684⟩,
  ⟨3536484,3818633⟩,
  ⟨3536429,3818583⟩,
  ⟨3536374,3818533⟩,
  ⟨3536320,3818482⟩,
  ⟨3536265,3818432⟩,
  ⟨3536210,3818382⟩,
  ⟨3536155,3818331⟩,
  ⟨3536100,3818281⟩,
  ⟨3536045,3818230⟩,
  ⟨3535991,3818180⟩,
  ⟨3535936,3818130⟩,
  ⟨3535881,3818079⟩,
  ⟨3535826,3818029⟩,
  ⟨3535771,3817979⟩,
  ⟨3535717,3817929⟩,
  ⟨3535662,3817878⟩,
  ⟨3535607,3817828⟩,
  ⟨3535552,3817778⟩,
  ⟨3535497,3817727⟩,
  ⟨3535443,3817677⟩,
  ⟨3535388,3817627⟩,
  ⟨3535333,3817576⟩,
  ⟨3535278,3817526⟩,
  ⟨3535224,3817476⟩,
  ⟨3535169,3817426⟩,
  ⟨3535114,3817375⟩,
  ⟨3535059,3817325⟩,
  ⟨3535005,3817275⟩,
  ⟨3534950,3817225⟩
]

theorem screenA247400Block09792_09824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09792 screenA247400Boundary09824 screenA247400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9792 screenA247400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09824_09856 : List CellEndpoint := [
  ⟨3534895,3817174⟩,
  ⟨3534840,3817124⟩,
  ⟨3534786,3817074⟩,
  ⟨3534731,3817024⟩,
  ⟨3534676,3816973⟩,
  ⟨3534622,3816923⟩,
  ⟨3534567,3816873⟩,
  ⟨3534512,3816823⟩,
  ⟨3534457,3816772⟩,
  ⟨3534403,3816722⟩,
  ⟨3534348,3816672⟩,
  ⟨3534293,3816622⟩,
  ⟨3534239,3816572⟩,
  ⟨3534184,3816521⟩,
  ⟨3534129,3816471⟩,
  ⟨3534075,3816421⟩,
  ⟨3534020,3816371⟩,
  ⟨3533965,3816321⟩,
  ⟨3533911,3816271⟩,
  ⟨3533856,3816220⟩,
  ⟨3533801,3816170⟩,
  ⟨3533747,3816120⟩,
  ⟨3533692,3816070⟩,
  ⟨3533638,3816020⟩,
  ⟨3533583,3815970⟩,
  ⟨3533528,3815920⟩,
  ⟨3533474,3815869⟩,
  ⟨3533419,3815819⟩,
  ⟨3533365,3815769⟩,
  ⟨3533310,3815719⟩,
  ⟨3533255,3815669⟩,
  ⟨3533201,3815619⟩
]

theorem screenA247400Block09824_09856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09824 screenA247400Boundary09856 screenA247400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9824 screenA247400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09856_09888 : List CellEndpoint := [
  ⟨3533146,3815569⟩,
  ⟨3533092,3815519⟩,
  ⟨3533037,3815468⟩,
  ⟨3532982,3815418⟩,
  ⟨3532928,3815368⟩,
  ⟨3532873,3815318⟩,
  ⟨3532819,3815268⟩,
  ⟨3532764,3815218⟩,
  ⟨3532710,3815168⟩,
  ⟨3532655,3815118⟩,
  ⟨3532601,3815068⟩,
  ⟨3532546,3815018⟩,
  ⟨3532492,3814968⟩,
  ⟨3532437,3814918⟩,
  ⟨3532383,3814868⟩,
  ⟨3532328,3814818⟩,
  ⟨3532274,3814768⟩,
  ⟨3532219,3814718⟩,
  ⟨3532164,3814668⟩,
  ⟨3532110,3814618⟩,
  ⟨3532056,3814568⟩,
  ⟨3532001,3814518⟩,
  ⟨3531947,3814468⟩,
  ⟨3531892,3814417⟩,
  ⟨3531838,3814368⟩,
  ⟨3531783,3814318⟩,
  ⟨3531729,3814268⟩,
  ⟨3531674,3814218⟩,
  ⟨3531620,3814168⟩,
  ⟨3531565,3814118⟩,
  ⟨3531511,3814068⟩,
  ⟨3531456,3814018⟩
]

theorem screenA247400Block09856_09888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09856 screenA247400Boundary09888 screenA247400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9856 screenA247400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09888_09920 : List CellEndpoint := [
  ⟨3531402,3813968⟩,
  ⟨3531347,3813918⟩,
  ⟨3531293,3813868⟩,
  ⟨3531239,3813818⟩,
  ⟨3531184,3813768⟩,
  ⟨3531130,3813718⟩,
  ⟨3531075,3813668⟩,
  ⟨3531021,3813618⟩,
  ⟨3530966,3813568⟩,
  ⟨3530912,3813518⟩,
  ⟨3530858,3813468⟩,
  ⟨3530803,3813418⟩,
  ⟨3530749,3813368⟩,
  ⟨3530694,3813319⟩,
  ⟨3530640,3813269⟩,
  ⟨3530586,3813219⟩,
  ⟨3530531,3813169⟩,
  ⟨3530477,3813119⟩,
  ⟨3530423,3813069⟩,
  ⟨3530368,3813019⟩,
  ⟨3530314,3812969⟩,
  ⟨3530259,3812920⟩,
  ⟨3530205,3812870⟩,
  ⟨3530151,3812820⟩,
  ⟨3530096,3812770⟩,
  ⟨3530042,3812720⟩,
  ⟨3529988,3812670⟩,
  ⟨3529933,3812620⟩,
  ⟨3529879,3812571⟩,
  ⟨3529825,3812521⟩,
  ⟨3529770,3812471⟩,
  ⟨3529716,3812421⟩
]

theorem screenA247400Block09888_09920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09888 screenA247400Boundary09920 screenA247400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9888 screenA247400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09920_09952 : List CellEndpoint := [
  ⟨3529662,3812371⟩,
  ⟨3529608,3812321⟩,
  ⟨3529553,3812272⟩,
  ⟨3529499,3812222⟩,
  ⟨3529445,3812172⟩,
  ⟨3529390,3812122⟩,
  ⟨3529336,3812072⟩,
  ⟨3529282,3812023⟩,
  ⟨3529228,3811973⟩,
  ⟨3529173,3811923⟩,
  ⟨3529119,3811873⟩,
  ⟨3529065,3811824⟩,
  ⟨3529011,3811774⟩,
  ⟨3528956,3811724⟩,
  ⟨3528902,3811674⟩,
  ⟨3528848,3811624⟩,
  ⟨3528794,3811575⟩,
  ⟨3528739,3811525⟩,
  ⟨3528685,3811475⟩,
  ⟨3528631,3811426⟩,
  ⟨3528577,3811376⟩,
  ⟨3528522,3811326⟩,
  ⟨3528468,3811276⟩,
  ⟨3528414,3811227⟩,
  ⟨3528360,3811177⟩,
  ⟨3528306,3811127⟩,
  ⟨3528251,3811078⟩,
  ⟨3528197,3811028⟩,
  ⟨3528143,3810978⟩,
  ⟨3528089,3810928⟩,
  ⟨3528035,3810879⟩,
  ⟨3527981,3810829⟩
]

theorem screenA247400Block09920_09952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09920 screenA247400Boundary09952 screenA247400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9920 screenA247400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09952_09984 : List CellEndpoint := [
  ⟨3527926,3810779⟩,
  ⟨3527872,3810730⟩,
  ⟨3527818,3810680⟩,
  ⟨3527764,3810630⟩,
  ⟨3527710,3810581⟩,
  ⟨3527656,3810531⟩,
  ⟨3527601,3810481⟩,
  ⟨3527547,3810432⟩,
  ⟨3527493,3810382⟩,
  ⟨3527439,3810332⟩,
  ⟨3527385,3810283⟩,
  ⟨3527331,3810233⟩,
  ⟨3527277,3810184⟩,
  ⟨3527223,3810134⟩,
  ⟨3527169,3810084⟩,
  ⟨3527114,3810035⟩,
  ⟨3527060,3809985⟩,
  ⟨3527006,3809936⟩,
  ⟨3526952,3809886⟩,
  ⟨3526898,3809836⟩,
  ⟨3526844,3809787⟩,
  ⟨3526790,3809737⟩,
  ⟨3526736,3809688⟩,
  ⟨3526682,3809638⟩,
  ⟨3526628,3809588⟩,
  ⟨3526574,3809539⟩,
  ⟨3526520,3809489⟩,
  ⟨3526466,3809440⟩,
  ⟨3526412,3809390⟩,
  ⟨3526358,3809341⟩,
  ⟨3526304,3809291⟩,
  ⟨3526249,3809242⟩
]

theorem screenA247400Block09952_09984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09952 screenA247400Boundary09984 screenA247400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9952 screenA247400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09984_10016 : List CellEndpoint := [
  ⟨3526195,3809192⟩,
  ⟨3526141,3809142⟩,
  ⟨3526087,3809093⟩,
  ⟨3526033,3809043⟩,
  ⟨3525979,3808994⟩,
  ⟨3525925,3808944⟩,
  ⟨3525871,3808895⟩,
  ⟨3525817,3808845⟩,
  ⟨3525763,3808796⟩,
  ⟨3525709,3808746⟩,
  ⟨3525655,3808697⟩,
  ⟨3525601,3808647⟩,
  ⟨3525548,3808598⟩,
  ⟨3525494,3808548⟩,
  ⟨3525440,3808499⟩,
  ⟨3525386,3808449⟩,
  ⟨3525332,3808400⟩,
  ⟨3525278,3808351⟩,
  ⟨3525224,3808301⟩,
  ⟨3525170,3808252⟩,
  ⟨3525116,3808202⟩,
  ⟨3525062,3808153⟩,
  ⟨3525008,3808103⟩,
  ⟨3524954,3808054⟩,
  ⟨3524900,3808004⟩,
  ⟨3524846,3807955⟩,
  ⟨3524792,3807906⟩,
  ⟨3524738,3807856⟩,
  ⟨3524685,3807807⟩,
  ⟨3524631,3807757⟩,
  ⟨3524577,3807708⟩,
  ⟨3524523,3807659⟩
]

theorem screenA247400Block09984_10016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09984 screenA247400Boundary10016 screenA247400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9984 screenA247400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10016_10048 : List CellEndpoint := [
  ⟨3524469,3807609⟩,
  ⟨3524415,3807560⟩,
  ⟨3524361,3807510⟩,
  ⟨3524307,3807461⟩,
  ⟨3524253,3807412⟩,
  ⟨3524200,3807362⟩,
  ⟨3524146,3807313⟩,
  ⟨3524092,3807263⟩,
  ⟨3524038,3807214⟩,
  ⟨3523984,3807165⟩,
  ⟨3523930,3807115⟩,
  ⟨3523876,3807066⟩,
  ⟨3523823,3807017⟩,
  ⟨3523769,3806967⟩,
  ⟨3523715,3806918⟩,
  ⟨3523661,3806869⟩,
  ⟨3523607,3806819⟩,
  ⟨3523554,3806770⟩,
  ⟨3523500,3806721⟩,
  ⟨3523446,3806671⟩,
  ⟨3523392,3806622⟩,
  ⟨3523338,3806573⟩,
  ⟨3523285,3806524⟩,
  ⟨3523231,3806474⟩,
  ⟨3523177,3806425⟩,
  ⟨3523123,3806376⟩,
  ⟨3523069,3806326⟩,
  ⟨3523016,3806277⟩,
  ⟨3522962,3806228⟩,
  ⟨3522908,3806179⟩,
  ⟨3522854,3806129⟩,
  ⟨3522801,3806080⟩
]

theorem screenA247400Block10016_10048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10016 screenA247400Boundary10048 screenA247400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10016 screenA247400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10048_10080 : List CellEndpoint := [
  ⟨3522747,3806031⟩,
  ⟨3522693,3805981⟩,
  ⟨3522639,3805932⟩,
  ⟨3522586,3805883⟩,
  ⟨3522532,3805834⟩,
  ⟨3522478,3805785⟩,
  ⟨3522424,3805735⟩,
  ⟨3522371,3805686⟩,
  ⟨3522317,3805637⟩,
  ⟨3522263,3805588⟩,
  ⟨3522210,3805538⟩,
  ⟨3522156,3805489⟩,
  ⟨3522102,3805440⟩,
  ⟨3522048,3805391⟩,
  ⟨3521995,3805342⟩,
  ⟨3521941,3805292⟩,
  ⟨3521887,3805243⟩,
  ⟨3521834,3805194⟩,
  ⟨3521780,3805145⟩,
  ⟨3521726,3805096⟩,
  ⟨3521673,3805046⟩,
  ⟨3521619,3804997⟩,
  ⟨3521565,3804948⟩,
  ⟨3521512,3804899⟩,
  ⟨3521458,3804850⟩,
  ⟨3521404,3804801⟩,
  ⟨3521351,3804752⟩,
  ⟨3521297,3804702⟩,
  ⟨3521243,3804653⟩,
  ⟨3521190,3804604⟩,
  ⟨3521136,3804555⟩,
  ⟨3521083,3804506⟩
]

theorem screenA247400Block10048_10080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10048 screenA247400Boundary10080 screenA247400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10048 screenA247400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10080_10112 : List CellEndpoint := [
  ⟨3521029,3804457⟩,
  ⟨3520975,3804408⟩,
  ⟨3520922,3804359⟩,
  ⟨3520868,3804309⟩,
  ⟨3520815,3804260⟩,
  ⟨3520761,3804211⟩,
  ⟨3520707,3804162⟩,
  ⟨3520654,3804113⟩,
  ⟨3520600,3804064⟩,
  ⟨3520547,3804015⟩,
  ⟨3520493,3803966⟩,
  ⟨3520439,3803917⟩,
  ⟨3520386,3803868⟩,
  ⟨3520332,3803819⟩,
  ⟨3520279,3803770⟩,
  ⟨3520225,3803720⟩,
  ⟨3520172,3803671⟩,
  ⟨3520118,3803622⟩,
  ⟨3520065,3803573⟩,
  ⟨3520011,3803524⟩,
  ⟨3519958,3803475⟩,
  ⟨3519904,3803426⟩,
  ⟨3519851,3803377⟩,
  ⟨3519797,3803328⟩,
  ⟨3519743,3803279⟩,
  ⟨3519690,3803230⟩,
  ⟨3519636,3803181⟩,
  ⟨3519583,3803132⟩,
  ⟨3519529,3803083⟩,
  ⟨3519476,3803034⟩,
  ⟨3519422,3802985⟩,
  ⟨3519369,3802936⟩
]

theorem screenA247400Block10080_10112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10080 screenA247400Boundary10112 screenA247400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10080 screenA247400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10112_10144 : List CellEndpoint := [
  ⟨3519316,3802887⟩,
  ⟨3519262,3802838⟩,
  ⟨3519209,3802789⟩,
  ⟨3519155,3802740⟩,
  ⟨3519102,3802691⟩,
  ⟨3519048,3802642⟩,
  ⟨3518995,3802593⟩,
  ⟨3518941,3802544⟩,
  ⟨3518888,3802495⟩,
  ⟨3518834,3802447⟩,
  ⟨3518781,3802398⟩,
  ⟨3518728,3802349⟩,
  ⟨3518674,3802300⟩,
  ⟨3518621,3802251⟩,
  ⟨3518567,3802202⟩,
  ⟨3518514,3802153⟩,
  ⟨3518460,3802104⟩,
  ⟨3518407,3802055⟩,
  ⟨3518354,3802006⟩,
  ⟨3518300,3801957⟩,
  ⟨3518247,3801908⟩,
  ⟨3518194,3801860⟩,
  ⟨3518140,3801811⟩,
  ⟨3518087,3801762⟩,
  ⟨3518033,3801713⟩,
  ⟨3517980,3801664⟩,
  ⟨3517927,3801615⟩,
  ⟨3517873,3801566⟩,
  ⟨3517820,3801517⟩,
  ⟨3517767,3801469⟩,
  ⟨3517713,3801420⟩,
  ⟨3517660,3801371⟩
]

theorem screenA247400Block10112_10144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10112 screenA247400Boundary10144 screenA247400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10112 screenA247400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10144_10176 : List CellEndpoint := [
  ⟨3517607,3801322⟩,
  ⟨3517553,3801273⟩,
  ⟨3517500,3801224⟩,
  ⟨3517447,3801176⟩,
  ⟨3517393,3801127⟩,
  ⟨3517340,3801078⟩,
  ⟨3517287,3801029⟩,
  ⟨3517233,3800980⟩,
  ⟨3517180,3800931⟩,
  ⟨3517127,3800883⟩,
  ⟨3517073,3800834⟩,
  ⟨3517020,3800785⟩,
  ⟨3516967,3800736⟩,
  ⟨3516913,3800687⟩,
  ⟨3516860,3800639⟩,
  ⟨3516807,3800590⟩,
  ⟨3516754,3800541⟩,
  ⟨3516700,3800492⟩,
  ⟨3516647,3800444⟩,
  ⟨3516594,3800395⟩,
  ⟨3516540,3800346⟩,
  ⟨3516487,3800297⟩,
  ⟨3516434,3800248⟩,
  ⟨3516381,3800200⟩,
  ⟨3516327,3800151⟩,
  ⟨3516274,3800102⟩,
  ⟨3516221,3800054⟩,
  ⟨3516168,3800005⟩,
  ⟨3516115,3799956⟩,
  ⟨3516061,3799907⟩,
  ⟨3516008,3799859⟩,
  ⟨3515955,3799810⟩
]

theorem screenA247400Block10144_10176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10144 screenA247400Boundary10176 screenA247400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10144 screenA247400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10176_10208 : List CellEndpoint := [
  ⟨3515902,3799761⟩,
  ⟨3515848,3799712⟩,
  ⟨3515795,3799664⟩,
  ⟨3515742,3799615⟩,
  ⟨3515689,3799566⟩,
  ⟨3515636,3799518⟩,
  ⟨3515582,3799469⟩,
  ⟨3515529,3799420⟩,
  ⟨3515476,3799372⟩,
  ⟨3515423,3799323⟩,
  ⟨3515370,3799274⟩,
  ⟨3515317,3799226⟩,
  ⟨3515263,3799177⟩,
  ⟨3515210,3799128⟩,
  ⟨3515157,3799080⟩,
  ⟨3515104,3799031⟩,
  ⟨3515051,3798982⟩,
  ⟨3514998,3798934⟩,
  ⟨3514945,3798885⟩,
  ⟨3514891,3798837⟩,
  ⟨3514838,3798788⟩,
  ⟨3514785,3798739⟩,
  ⟨3514732,3798691⟩,
  ⟨3514679,3798642⟩,
  ⟨3514626,3798593⟩,
  ⟨3514573,3798545⟩,
  ⟨3514520,3798496⟩,
  ⟨3514467,3798448⟩,
  ⟨3514413,3798399⟩,
  ⟨3514360,3798350⟩,
  ⟨3514307,3798302⟩,
  ⟨3514254,3798253⟩
]

theorem screenA247400Block10176_10208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10176 screenA247400Boundary10208 screenA247400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10176 screenA247400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10208_10240 : List CellEndpoint := [
  ⟨3514201,3798205⟩,
  ⟨3514148,3798156⟩,
  ⟨3514095,3798108⟩,
  ⟨3514042,3798059⟩,
  ⟨3513989,3798010⟩,
  ⟨3513936,3797962⟩,
  ⟨3513883,3797913⟩,
  ⟨3513830,3797865⟩,
  ⟨3513777,3797816⟩,
  ⟨3513724,3797768⟩,
  ⟨3513670,3797719⟩,
  ⟨3513617,3797671⟩,
  ⟨3513564,3797622⟩,
  ⟨3513511,3797574⟩,
  ⟨3513458,3797525⟩,
  ⟨3513405,3797477⟩,
  ⟨3513352,3797428⟩,
  ⟨3513299,3797380⟩,
  ⟨3513246,3797331⟩,
  ⟨3513193,3797283⟩,
  ⟨3513140,3797234⟩,
  ⟨3513087,3797186⟩,
  ⟨3513034,3797137⟩,
  ⟨3512981,3797089⟩,
  ⟨3512928,3797040⟩,
  ⟨3512875,3796992⟩,
  ⟨3512822,3796943⟩,
  ⟨3512769,3796895⟩,
  ⟨3512717,3796846⟩,
  ⟨3512664,3796798⟩,
  ⟨3512611,3796749⟩,
  ⟨3512558,3796701⟩
]

theorem screenA247400Block10208_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10208 screenA247400Boundary10240 screenA247400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10208 screenA247400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09728_09792 : List CellEndpoint := screenA247400Rows09728_09760++screenA247400Rows09760_09792
theorem screenA247400Block09728_09792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09728 screenA247400Boundary09792 screenA247400Rows09728_09792 :=
  screenA247400Block09728_09760.append screenA247400Block09760_09792

def screenA247400Rows09792_09856 : List CellEndpoint := screenA247400Rows09792_09824++screenA247400Rows09824_09856
theorem screenA247400Block09792_09856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09792 screenA247400Boundary09856 screenA247400Rows09792_09856 :=
  screenA247400Block09792_09824.append screenA247400Block09824_09856

def screenA247400Rows09728_09856 : List CellEndpoint := screenA247400Rows09728_09792++screenA247400Rows09792_09856
theorem screenA247400Block09728_09856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09728 screenA247400Boundary09856 screenA247400Rows09728_09856 :=
  screenA247400Block09728_09792.append screenA247400Block09792_09856

def screenA247400Rows09856_09920 : List CellEndpoint := screenA247400Rows09856_09888++screenA247400Rows09888_09920
theorem screenA247400Block09856_09920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09856 screenA247400Boundary09920 screenA247400Rows09856_09920 :=
  screenA247400Block09856_09888.append screenA247400Block09888_09920

def screenA247400Rows09920_09984 : List CellEndpoint := screenA247400Rows09920_09952++screenA247400Rows09952_09984
theorem screenA247400Block09920_09984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09920 screenA247400Boundary09984 screenA247400Rows09920_09984 :=
  screenA247400Block09920_09952.append screenA247400Block09952_09984

def screenA247400Rows09856_09984 : List CellEndpoint := screenA247400Rows09856_09920++screenA247400Rows09920_09984
theorem screenA247400Block09856_09984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09856 screenA247400Boundary09984 screenA247400Rows09856_09984 :=
  screenA247400Block09856_09920.append screenA247400Block09920_09984

def screenA247400Rows09728_09984 : List CellEndpoint := screenA247400Rows09728_09856++screenA247400Rows09856_09984
theorem screenA247400Block09728_09984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09728 screenA247400Boundary09984 screenA247400Rows09728_09984 :=
  screenA247400Block09728_09856.append screenA247400Block09856_09984

def screenA247400Rows09984_10048 : List CellEndpoint := screenA247400Rows09984_10016++screenA247400Rows10016_10048
theorem screenA247400Block09984_10048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09984 screenA247400Boundary10048 screenA247400Rows09984_10048 :=
  screenA247400Block09984_10016.append screenA247400Block10016_10048

def screenA247400Rows10048_10112 : List CellEndpoint := screenA247400Rows10048_10080++screenA247400Rows10080_10112
theorem screenA247400Block10048_10112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10048 screenA247400Boundary10112 screenA247400Rows10048_10112 :=
  screenA247400Block10048_10080.append screenA247400Block10080_10112

def screenA247400Rows09984_10112 : List CellEndpoint := screenA247400Rows09984_10048++screenA247400Rows10048_10112
theorem screenA247400Block09984_10112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09984 screenA247400Boundary10112 screenA247400Rows09984_10112 :=
  screenA247400Block09984_10048.append screenA247400Block10048_10112

def screenA247400Rows10112_10176 : List CellEndpoint := screenA247400Rows10112_10144++screenA247400Rows10144_10176
theorem screenA247400Block10112_10176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10112 screenA247400Boundary10176 screenA247400Rows10112_10176 :=
  screenA247400Block10112_10144.append screenA247400Block10144_10176

def screenA247400Rows10176_10240 : List CellEndpoint := screenA247400Rows10176_10208++screenA247400Rows10208_10240
theorem screenA247400Block10176_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10176 screenA247400Boundary10240 screenA247400Rows10176_10240 :=
  screenA247400Block10176_10208.append screenA247400Block10208_10240

def screenA247400Rows10112_10240 : List CellEndpoint := screenA247400Rows10112_10176++screenA247400Rows10176_10240
theorem screenA247400Block10112_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10112 screenA247400Boundary10240 screenA247400Rows10112_10240 :=
  screenA247400Block10112_10176.append screenA247400Block10176_10240

def screenA247400Rows09984_10240 : List CellEndpoint := screenA247400Rows09984_10112++screenA247400Rows10112_10240
theorem screenA247400Block09984_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09984 screenA247400Boundary10240 screenA247400Rows09984_10240 :=
  screenA247400Block09984_10112.append screenA247400Block10112_10240

def screenA247400Rows09728_10240 : List CellEndpoint := screenA247400Rows09728_09984++screenA247400Rows09984_10240
theorem screenA247400Block09728_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09728 screenA247400Boundary10240 screenA247400Rows09728_10240 :=
  screenA247400Block09728_09984.append screenA247400Block09984_10240

end V8.RealModel.ScreenGrid
