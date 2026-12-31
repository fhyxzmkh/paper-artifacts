import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows09216_09248 : List CellEndpoint := [
  ⟨3374859,3668567⟩,
  ⟨3374798,3668512⟩,
  ⟨3374737,3668456⟩,
  ⟨3374676,3668401⟩,
  ⟨3374615,3668346⟩,
  ⟨3374554,3668290⟩,
  ⟨3374494,3668235⟩,
  ⟨3374433,3668179⟩,
  ⟨3374372,3668124⟩,
  ⟨3374311,3668068⟩,
  ⟨3374250,3668013⟩,
  ⟨3374189,3667957⟩,
  ⟨3374129,3667902⟩,
  ⟨3374068,3667846⟩,
  ⟨3374007,3667791⟩,
  ⟨3373946,3667736⟩,
  ⟨3373885,3667680⟩,
  ⟨3373825,3667625⟩,
  ⟨3373764,3667569⟩,
  ⟨3373703,3667514⟩,
  ⟨3373642,3667459⟩,
  ⟨3373582,3667403⟩,
  ⟨3373521,3667348⟩,
  ⟨3373460,3667293⟩,
  ⟨3373399,3667237⟩,
  ⟨3373339,3667182⟩,
  ⟨3373278,3667126⟩,
  ⟨3373217,3667071⟩,
  ⟨3373156,3667016⟩,
  ⟨3373096,3666960⟩,
  ⟨3373035,3666905⟩,
  ⟨3372974,3666850⟩
]

theorem screenA125000Block09216_09248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary09248 screenA125000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9216 screenA125000Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09248_09280 : List CellEndpoint := [
  ⟨3372913,3666794⟩,
  ⟨3372853,3666739⟩,
  ⟨3372792,3666684⟩,
  ⟨3372731,3666628⟩,
  ⟨3372671,3666573⟩,
  ⟨3372610,3666518⟩,
  ⟨3372549,3666463⟩,
  ⟨3372489,3666407⟩,
  ⟨3372428,3666352⟩,
  ⟨3372367,3666297⟩,
  ⟨3372307,3666241⟩,
  ⟨3372246,3666186⟩,
  ⟨3372185,3666131⟩,
  ⟨3372125,3666076⟩,
  ⟨3372064,3666020⟩,
  ⟨3372003,3665965⟩,
  ⟨3371943,3665910⟩,
  ⟨3371882,3665855⟩,
  ⟨3371821,3665799⟩,
  ⟨3371761,3665744⟩,
  ⟨3371700,3665689⟩,
  ⟨3371640,3665634⟩,
  ⟨3371579,3665579⟩,
  ⟨3371518,3665523⟩,
  ⟨3371458,3665468⟩,
  ⟨3371397,3665413⟩,
  ⟨3371337,3665358⟩,
  ⟨3371276,3665303⟩,
  ⟨3371215,3665247⟩,
  ⟨3371155,3665192⟩,
  ⟨3371094,3665137⟩,
  ⟨3371034,3665082⟩
]

theorem screenA125000Block09248_09280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09248 screenA125000Boundary09280 screenA125000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9248 screenA125000Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09280_09312 : List CellEndpoint := [
  ⟨3370973,3665027⟩,
  ⟨3370913,3664972⟩,
  ⟨3370852,3664916⟩,
  ⟨3370792,3664861⟩,
  ⟨3370731,3664806⟩,
  ⟨3370671,3664751⟩,
  ⟨3370610,3664696⟩,
  ⟨3370549,3664641⟩,
  ⟨3370489,3664586⟩,
  ⟨3370428,3664530⟩,
  ⟨3370368,3664475⟩,
  ⟨3370307,3664420⟩,
  ⟨3370247,3664365⟩,
  ⟨3370186,3664310⟩,
  ⟨3370126,3664255⟩,
  ⟨3370066,3664200⟩,
  ⟨3370005,3664145⟩,
  ⟨3369945,3664090⟩,
  ⟨3369884,3664035⟩,
  ⟨3369824,3663980⟩,
  ⟨3369763,3663925⟩,
  ⟨3369703,3663870⟩,
  ⟨3369642,3663814⟩,
  ⟨3369582,3663759⟩,
  ⟨3369522,3663704⟩,
  ⟨3369461,3663649⟩,
  ⟨3369401,3663594⟩,
  ⟨3369340,3663539⟩,
  ⟨3369280,3663484⟩,
  ⟨3369219,3663429⟩,
  ⟨3369159,3663374⟩,
  ⟨3369099,3663319⟩
]

theorem screenA125000Block09280_09312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09280 screenA125000Boundary09312 screenA125000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9280 screenA125000Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09312_09344 : List CellEndpoint := [
  ⟨3369038,3663264⟩,
  ⟨3368978,3663209⟩,
  ⟨3368918,3663154⟩,
  ⟨3368857,3663099⟩,
  ⟨3368797,3663044⟩,
  ⟨3368736,3662989⟩,
  ⟨3368676,3662934⟩,
  ⟨3368616,3662880⟩,
  ⟨3368555,3662825⟩,
  ⟨3368495,3662770⟩,
  ⟨3368435,3662715⟩,
  ⟨3368374,3662660⟩,
  ⟨3368314,3662605⟩,
  ⟨3368254,3662550⟩,
  ⟨3368194,3662495⟩,
  ⟨3368133,3662440⟩,
  ⟨3368073,3662385⟩,
  ⟨3368013,3662330⟩,
  ⟨3367952,3662275⟩,
  ⟨3367892,3662220⟩,
  ⟨3367832,3662166⟩,
  ⟨3367771,3662111⟩,
  ⟨3367711,3662056⟩,
  ⟨3367651,3662001⟩,
  ⟨3367591,3661946⟩,
  ⟨3367530,3661891⟩,
  ⟨3367470,3661836⟩,
  ⟨3367410,3661781⟩,
  ⟨3367350,3661727⟩,
  ⟨3367289,3661672⟩,
  ⟨3367229,3661617⟩,
  ⟨3367169,3661562⟩
]

theorem screenA125000Block09312_09344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09312 screenA125000Boundary09344 screenA125000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9312 screenA125000Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09344_09376 : List CellEndpoint := [
  ⟨3367109,3661507⟩,
  ⟨3367049,3661452⟩,
  ⟨3366988,3661398⟩,
  ⟨3366928,3661343⟩,
  ⟨3366868,3661288⟩,
  ⟨3366808,3661233⟩,
  ⟨3366748,3661178⟩,
  ⟨3366687,3661124⟩,
  ⟨3366627,3661069⟩,
  ⟨3366567,3661014⟩,
  ⟨3366507,3660959⟩,
  ⟨3366447,3660904⟩,
  ⟨3366386,3660850⟩,
  ⟨3366326,3660795⟩,
  ⟨3366266,3660740⟩,
  ⟨3366206,3660685⟩,
  ⟨3366146,3660631⟩,
  ⟨3366086,3660576⟩,
  ⟨3366026,3660521⟩,
  ⟨3365965,3660466⟩,
  ⟨3365905,3660412⟩,
  ⟨3365845,3660357⟩,
  ⟨3365785,3660302⟩,
  ⟨3365725,3660248⟩,
  ⟨3365665,3660193⟩,
  ⟨3365605,3660138⟩,
  ⟨3365545,3660083⟩,
  ⟨3365485,3660029⟩,
  ⟨3365425,3659974⟩,
  ⟨3365365,3659919⟩,
  ⟨3365304,3659865⟩,
  ⟨3365244,3659810⟩
]

theorem screenA125000Block09344_09376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09344 screenA125000Boundary09376 screenA125000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9344 screenA125000Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09376_09408 : List CellEndpoint := [
  ⟨3365184,3659755⟩,
  ⟨3365124,3659701⟩,
  ⟨3365064,3659646⟩,
  ⟨3365004,3659591⟩,
  ⟨3364944,3659537⟩,
  ⟨3364884,3659482⟩,
  ⟨3364824,3659428⟩,
  ⟨3364764,3659373⟩,
  ⟨3364704,3659318⟩,
  ⟨3364644,3659264⟩,
  ⟨3364584,3659209⟩,
  ⟨3364524,3659154⟩,
  ⟨3364464,3659100⟩,
  ⟨3364404,3659045⟩,
  ⟨3364344,3658991⟩,
  ⟨3364284,3658936⟩,
  ⟨3364224,3658881⟩,
  ⟨3364164,3658827⟩,
  ⟨3364104,3658772⟩,
  ⟨3364044,3658718⟩,
  ⟨3363984,3658663⟩,
  ⟨3363924,3658609⟩,
  ⟨3363864,3658554⟩,
  ⟨3363804,3658500⟩,
  ⟨3363744,3658445⟩,
  ⟨3363684,3658390⟩,
  ⟨3363625,3658336⟩,
  ⟨3363565,3658281⟩,
  ⟨3363505,3658227⟩,
  ⟨3363445,3658172⟩,
  ⟨3363385,3658118⟩,
  ⟨3363325,3658063⟩
]

theorem screenA125000Block09376_09408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09376 screenA125000Boundary09408 screenA125000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9376 screenA125000Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09408_09440 : List CellEndpoint := [
  ⟨3363265,3658009⟩,
  ⟨3363205,3657954⟩,
  ⟨3363145,3657900⟩,
  ⟨3363085,3657845⟩,
  ⟨3363025,3657791⟩,
  ⟨3362966,3657736⟩,
  ⟨3362906,3657682⟩,
  ⟨3362846,3657627⟩,
  ⟨3362786,3657573⟩,
  ⟨3362726,3657519⟩,
  ⟨3362666,3657464⟩,
  ⟨3362606,3657410⟩,
  ⟨3362547,3657355⟩,
  ⟨3362487,3657301⟩,
  ⟨3362427,3657246⟩,
  ⟨3362367,3657192⟩,
  ⟨3362307,3657138⟩,
  ⟨3362248,3657083⟩,
  ⟨3362188,3657029⟩,
  ⟨3362128,3656974⟩,
  ⟨3362068,3656920⟩,
  ⟨3362008,3656865⟩,
  ⟨3361949,3656811⟩,
  ⟨3361889,3656757⟩,
  ⟨3361829,3656702⟩,
  ⟨3361769,3656648⟩,
  ⟨3361709,3656594⟩,
  ⟨3361650,3656539⟩,
  ⟨3361590,3656485⟩,
  ⟨3361530,3656430⟩,
  ⟨3361470,3656376⟩,
  ⟨3361411,3656322⟩
]

theorem screenA125000Block09408_09440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09408 screenA125000Boundary09440 screenA125000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9408 screenA125000Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09440_09472 : List CellEndpoint := [
  ⟨3361351,3656267⟩,
  ⟨3361291,3656213⟩,
  ⟨3361232,3656159⟩,
  ⟨3361172,3656104⟩,
  ⟨3361112,3656050⟩,
  ⟨3361052,3655996⟩,
  ⟨3360993,3655942⟩,
  ⟨3360933,3655887⟩,
  ⟨3360873,3655833⟩,
  ⟨3360814,3655779⟩,
  ⟨3360754,3655724⟩,
  ⟨3360694,3655670⟩,
  ⟨3360634,3655616⟩,
  ⟨3360575,3655561⟩,
  ⟨3360515,3655507⟩,
  ⟨3360455,3655453⟩,
  ⟨3360396,3655399⟩,
  ⟨3360336,3655344⟩,
  ⟨3360276,3655290⟩,
  ⟨3360217,3655236⟩,
  ⟨3360157,3655182⟩,
  ⟨3360098,3655127⟩,
  ⟨3360038,3655073⟩,
  ⟨3359978,3655019⟩,
  ⟨3359919,3654965⟩,
  ⟨3359859,3654911⟩,
  ⟨3359799,3654856⟩,
  ⟨3359740,3654802⟩,
  ⟨3359680,3654748⟩,
  ⟨3359621,3654694⟩,
  ⟨3359561,3654640⟩,
  ⟨3359501,3654585⟩
]

theorem screenA125000Block09440_09472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09440 screenA125000Boundary09472 screenA125000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9440 screenA125000Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09472_09504 : List CellEndpoint := [
  ⟨3359442,3654531⟩,
  ⟨3359382,3654477⟩,
  ⟨3359323,3654423⟩,
  ⟨3359263,3654369⟩,
  ⟨3359204,3654315⟩,
  ⟨3359144,3654260⟩,
  ⟨3359084,3654206⟩,
  ⟨3359025,3654152⟩,
  ⟨3358965,3654098⟩,
  ⟨3358906,3654044⟩,
  ⟨3358846,3653990⟩,
  ⟨3358787,3653936⟩,
  ⟨3358727,3653881⟩,
  ⟨3358668,3653827⟩,
  ⟨3358608,3653773⟩,
  ⟨3358549,3653719⟩,
  ⟨3358489,3653665⟩,
  ⟨3358430,3653611⟩,
  ⟨3358370,3653557⟩,
  ⟨3358311,3653503⟩,
  ⟨3358251,3653449⟩,
  ⟨3358192,3653395⟩,
  ⟨3358132,3653341⟩,
  ⟨3358073,3653286⟩,
  ⟨3358013,3653232⟩,
  ⟨3357954,3653178⟩,
  ⟨3357894,3653124⟩,
  ⟨3357835,3653070⟩,
  ⟨3357776,3653016⟩,
  ⟨3357716,3652962⟩,
  ⟨3357657,3652908⟩,
  ⟨3357597,3652854⟩
]

theorem screenA125000Block09472_09504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09472 screenA125000Boundary09504 screenA125000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9472 screenA125000Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09504_09536 : List CellEndpoint := [
  ⟨3357538,3652800⟩,
  ⟨3357478,3652746⟩,
  ⟨3357419,3652692⟩,
  ⟨3357360,3652638⟩,
  ⟨3357300,3652584⟩,
  ⟨3357241,3652530⟩,
  ⟨3357181,3652476⟩,
  ⟨3357122,3652422⟩,
  ⟨3357063,3652368⟩,
  ⟨3357003,3652314⟩,
  ⟨3356944,3652260⟩,
  ⟨3356885,3652206⟩,
  ⟨3356825,3652152⟩,
  ⟨3356766,3652098⟩,
  ⟨3356707,3652044⟩,
  ⟨3356647,3651990⟩,
  ⟨3356588,3651936⟩,
  ⟨3356528,3651883⟩,
  ⟨3356469,3651829⟩,
  ⟨3356410,3651775⟩,
  ⟨3356351,3651721⟩,
  ⟨3356291,3651667⟩,
  ⟨3356232,3651613⟩,
  ⟨3356173,3651559⟩,
  ⟨3356113,3651505⟩,
  ⟨3356054,3651451⟩,
  ⟨3355995,3651397⟩,
  ⟨3355935,3651343⟩,
  ⟨3355876,3651290⟩,
  ⟨3355817,3651236⟩,
  ⟨3355758,3651182⟩,
  ⟨3355698,3651128⟩
]

theorem screenA125000Block09504_09536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09504 screenA125000Boundary09536 screenA125000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9504 screenA125000Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09536_09568 : List CellEndpoint := [
  ⟨3355639,3651074⟩,
  ⟨3355580,3651020⟩,
  ⟨3355521,3650966⟩,
  ⟨3355461,3650913⟩,
  ⟨3355402,3650859⟩,
  ⟨3355343,3650805⟩,
  ⟨3355284,3650751⟩,
  ⟨3355224,3650697⟩,
  ⟨3355165,3650643⟩,
  ⟨3355106,3650590⟩,
  ⟨3355047,3650536⟩,
  ⟨3354987,3650482⟩,
  ⟨3354928,3650428⟩,
  ⟨3354869,3650374⟩,
  ⟨3354810,3650321⟩,
  ⟨3354751,3650267⟩,
  ⟨3354691,3650213⟩,
  ⟨3354632,3650159⟩,
  ⟨3354573,3650105⟩,
  ⟨3354514,3650052⟩,
  ⟨3354455,3649998⟩,
  ⟨3354396,3649944⟩,
  ⟨3354336,3649890⟩,
  ⟨3354277,3649837⟩,
  ⟨3354218,3649783⟩,
  ⟨3354159,3649729⟩,
  ⟨3354100,3649675⟩,
  ⟨3354041,3649622⟩,
  ⟨3353981,3649568⟩,
  ⟨3353922,3649514⟩,
  ⟨3353863,3649461⟩,
  ⟨3353804,3649407⟩
]

theorem screenA125000Block09536_09568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09536 screenA125000Boundary09568 screenA125000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9536 screenA125000Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09568_09600 : List CellEndpoint := [
  ⟨3353745,3649353⟩,
  ⟨3353686,3649299⟩,
  ⟨3353627,3649246⟩,
  ⟨3353568,3649192⟩,
  ⟨3353509,3649138⟩,
  ⟨3353449,3649085⟩,
  ⟨3353390,3649031⟩,
  ⟨3353331,3648977⟩,
  ⟨3353272,3648924⟩,
  ⟨3353213,3648870⟩,
  ⟨3353154,3648816⟩,
  ⟨3353095,3648763⟩,
  ⟨3353036,3648709⟩,
  ⟨3352977,3648655⟩,
  ⟨3352918,3648602⟩,
  ⟨3352859,3648548⟩,
  ⟨3352800,3648495⟩,
  ⟨3352741,3648441⟩,
  ⟨3352682,3648387⟩,
  ⟨3352623,3648334⟩,
  ⟨3352564,3648280⟩,
  ⟨3352505,3648227⟩,
  ⟨3352446,3648173⟩,
  ⟨3352387,3648119⟩,
  ⟨3352328,3648066⟩,
  ⟨3352269,3648012⟩,
  ⟨3352210,3647959⟩,
  ⟨3352151,3647905⟩,
  ⟨3352092,3647851⟩,
  ⟨3352033,3647798⟩,
  ⟨3351974,3647744⟩,
  ⟨3351915,3647691⟩
]

theorem screenA125000Block09568_09600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09568 screenA125000Boundary09600 screenA125000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9568 screenA125000Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09600_09632 : List CellEndpoint := [
  ⟨3351856,3647637⟩,
  ⟨3351797,3647584⟩,
  ⟨3351738,3647530⟩,
  ⟨3351679,3647477⟩,
  ⟨3351620,3647423⟩,
  ⟨3351561,3647370⟩,
  ⟨3351502,3647316⟩,
  ⟨3351443,3647263⟩,
  ⟨3351384,3647209⟩,
  ⟨3351325,3647156⟩,
  ⟨3351267,3647102⟩,
  ⟨3351208,3647049⟩,
  ⟨3351149,3646995⟩,
  ⟨3351090,3646942⟩,
  ⟨3351031,3646888⟩,
  ⟨3350972,3646835⟩,
  ⟨3350913,3646781⟩,
  ⟨3350854,3646728⟩,
  ⟨3350795,3646674⟩,
  ⟨3350737,3646621⟩,
  ⟨3350678,3646567⟩,
  ⟨3350619,3646514⟩,
  ⟨3350560,3646460⟩,
  ⟨3350501,3646407⟩,
  ⟨3350442,3646354⟩,
  ⟨3350384,3646300⟩,
  ⟨3350325,3646247⟩,
  ⟨3350266,3646193⟩,
  ⟨3350207,3646140⟩,
  ⟨3350148,3646087⟩,
  ⟨3350089,3646033⟩,
  ⟨3350031,3645980⟩
]

theorem screenA125000Block09600_09632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09600 screenA125000Boundary09632 screenA125000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9600 screenA125000Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09632_09664 : List CellEndpoint := [
  ⟨3349972,3645926⟩,
  ⟨3349913,3645873⟩,
  ⟨3349854,3645820⟩,
  ⟨3349795,3645766⟩,
  ⟨3349737,3645713⟩,
  ⟨3349678,3645659⟩,
  ⟨3349619,3645606⟩,
  ⟨3349560,3645553⟩,
  ⟨3349502,3645499⟩,
  ⟨3349443,3645446⟩,
  ⟨3349384,3645393⟩,
  ⟨3349325,3645339⟩,
  ⟨3349267,3645286⟩,
  ⟨3349208,3645233⟩,
  ⟨3349149,3645179⟩,
  ⟨3349090,3645126⟩,
  ⟨3349032,3645073⟩,
  ⟨3348973,3645019⟩,
  ⟨3348914,3644966⟩,
  ⟨3348856,3644913⟩,
  ⟨3348797,3644860⟩,
  ⟨3348738,3644806⟩,
  ⟨3348680,3644753⟩,
  ⟨3348621,3644700⟩,
  ⟨3348562,3644646⟩,
  ⟨3348503,3644593⟩,
  ⟨3348445,3644540⟩,
  ⟨3348386,3644487⟩,
  ⟨3348327,3644433⟩,
  ⟨3348269,3644380⟩,
  ⟨3348210,3644327⟩,
  ⟨3348151,3644274⟩
]

theorem screenA125000Block09632_09664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09632 screenA125000Boundary09664 screenA125000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9632 screenA125000Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09664_09696 : List CellEndpoint := [
  ⟨3348093,3644220⟩,
  ⟨3348034,3644167⟩,
  ⟨3347975,3644114⟩,
  ⟨3347917,3644061⟩,
  ⟨3347858,3644007⟩,
  ⟨3347800,3643954⟩,
  ⟨3347741,3643901⟩,
  ⟨3347682,3643848⟩,
  ⟨3347624,3643795⟩,
  ⟨3347565,3643741⟩,
  ⟨3347506,3643688⟩,
  ⟨3347448,3643635⟩,
  ⟨3347389,3643582⟩,
  ⟨3347331,3643529⟩,
  ⟨3347272,3643476⟩,
  ⟨3347213,3643422⟩,
  ⟨3347155,3643369⟩,
  ⟨3347096,3643316⟩,
  ⟨3347038,3643263⟩,
  ⟨3346979,3643210⟩,
  ⟨3346921,3643157⟩,
  ⟨3346862,3643104⟩,
  ⟨3346804,3643050⟩,
  ⟨3346745,3642997⟩,
  ⟨3346686,3642944⟩,
  ⟨3346628,3642891⟩,
  ⟨3346569,3642838⟩,
  ⟨3346511,3642785⟩,
  ⟨3346452,3642732⟩,
  ⟨3346394,3642679⟩,
  ⟨3346335,3642626⟩,
  ⟨3346277,3642572⟩
]

theorem screenA125000Block09664_09696 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09664 screenA125000Boundary09696 screenA125000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9664 screenA125000Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09696_09728 : List CellEndpoint := [
  ⟨3346218,3642519⟩,
  ⟨3346160,3642466⟩,
  ⟨3346101,3642413⟩,
  ⟨3346043,3642360⟩,
  ⟨3345984,3642307⟩,
  ⟨3345926,3642254⟩,
  ⟨3345867,3642201⟩,
  ⟨3345809,3642148⟩,
  ⟨3345750,3642095⟩,
  ⟨3345692,3642042⟩,
  ⟨3345634,3641989⟩,
  ⟨3345575,3641936⟩,
  ⟨3345517,3641883⟩,
  ⟨3345458,3641830⟩,
  ⟨3345400,3641777⟩,
  ⟨3345341,3641724⟩,
  ⟨3345283,3641671⟩,
  ⟨3345224,3641618⟩,
  ⟨3345166,3641565⟩,
  ⟨3345108,3641512⟩,
  ⟨3345049,3641459⟩,
  ⟨3344991,3641406⟩,
  ⟨3344932,3641353⟩,
  ⟨3344874,3641300⟩,
  ⟨3344816,3641247⟩,
  ⟨3344757,3641194⟩,
  ⟨3344699,3641141⟩,
  ⟨3344641,3641088⟩,
  ⟨3344582,3641035⟩,
  ⟨3344524,3640982⟩,
  ⟨3344465,3640929⟩,
  ⟨3344407,3640876⟩
]

theorem screenA125000Block09696_09728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09696 screenA125000Boundary09728 screenA125000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9696 screenA125000Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09216_09280 : List CellEndpoint := screenA125000Rows09216_09248++screenA125000Rows09248_09280
theorem screenA125000Block09216_09280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary09280 screenA125000Rows09216_09280 :=
  screenA125000Block09216_09248.append screenA125000Block09248_09280

def screenA125000Rows09280_09344 : List CellEndpoint := screenA125000Rows09280_09312++screenA125000Rows09312_09344
theorem screenA125000Block09280_09344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09280 screenA125000Boundary09344 screenA125000Rows09280_09344 :=
  screenA125000Block09280_09312.append screenA125000Block09312_09344

def screenA125000Rows09216_09344 : List CellEndpoint := screenA125000Rows09216_09280++screenA125000Rows09280_09344
theorem screenA125000Block09216_09344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary09344 screenA125000Rows09216_09344 :=
  screenA125000Block09216_09280.append screenA125000Block09280_09344

def screenA125000Rows09344_09408 : List CellEndpoint := screenA125000Rows09344_09376++screenA125000Rows09376_09408
theorem screenA125000Block09344_09408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09344 screenA125000Boundary09408 screenA125000Rows09344_09408 :=
  screenA125000Block09344_09376.append screenA125000Block09376_09408

def screenA125000Rows09408_09472 : List CellEndpoint := screenA125000Rows09408_09440++screenA125000Rows09440_09472
theorem screenA125000Block09408_09472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09408 screenA125000Boundary09472 screenA125000Rows09408_09472 :=
  screenA125000Block09408_09440.append screenA125000Block09440_09472

def screenA125000Rows09344_09472 : List CellEndpoint := screenA125000Rows09344_09408++screenA125000Rows09408_09472
theorem screenA125000Block09344_09472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09344 screenA125000Boundary09472 screenA125000Rows09344_09472 :=
  screenA125000Block09344_09408.append screenA125000Block09408_09472

def screenA125000Rows09216_09472 : List CellEndpoint := screenA125000Rows09216_09344++screenA125000Rows09344_09472
theorem screenA125000Block09216_09472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary09472 screenA125000Rows09216_09472 :=
  screenA125000Block09216_09344.append screenA125000Block09344_09472

def screenA125000Rows09472_09536 : List CellEndpoint := screenA125000Rows09472_09504++screenA125000Rows09504_09536
theorem screenA125000Block09472_09536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09472 screenA125000Boundary09536 screenA125000Rows09472_09536 :=
  screenA125000Block09472_09504.append screenA125000Block09504_09536

def screenA125000Rows09536_09600 : List CellEndpoint := screenA125000Rows09536_09568++screenA125000Rows09568_09600
theorem screenA125000Block09536_09600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09536 screenA125000Boundary09600 screenA125000Rows09536_09600 :=
  screenA125000Block09536_09568.append screenA125000Block09568_09600

def screenA125000Rows09472_09600 : List CellEndpoint := screenA125000Rows09472_09536++screenA125000Rows09536_09600
theorem screenA125000Block09472_09600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09472 screenA125000Boundary09600 screenA125000Rows09472_09600 :=
  screenA125000Block09472_09536.append screenA125000Block09536_09600

def screenA125000Rows09600_09664 : List CellEndpoint := screenA125000Rows09600_09632++screenA125000Rows09632_09664
theorem screenA125000Block09600_09664 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09600 screenA125000Boundary09664 screenA125000Rows09600_09664 :=
  screenA125000Block09600_09632.append screenA125000Block09632_09664

def screenA125000Rows09664_09728 : List CellEndpoint := screenA125000Rows09664_09696++screenA125000Rows09696_09728
theorem screenA125000Block09664_09728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09664 screenA125000Boundary09728 screenA125000Rows09664_09728 :=
  screenA125000Block09664_09696.append screenA125000Block09696_09728

def screenA125000Rows09600_09728 : List CellEndpoint := screenA125000Rows09600_09664++screenA125000Rows09664_09728
theorem screenA125000Block09600_09728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09600 screenA125000Boundary09728 screenA125000Rows09600_09728 :=
  screenA125000Block09600_09664.append screenA125000Block09664_09728

def screenA125000Rows09472_09728 : List CellEndpoint := screenA125000Rows09472_09600++screenA125000Rows09600_09728
theorem screenA125000Block09472_09728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09472 screenA125000Boundary09728 screenA125000Rows09472_09728 :=
  screenA125000Block09472_09600.append screenA125000Block09600_09728

def screenA125000Rows09216_09728 : List CellEndpoint := screenA125000Rows09216_09472++screenA125000Rows09472_09728
theorem screenA125000Block09216_09728 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary09728 screenA125000Rows09216_09728 :=
  screenA125000Block09216_09472.append screenA125000Block09472_09728

end V8.RealModel.ScreenGrid
