import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows09216_09248 : List CellEndpoint := [
  ⟨3665880,3938815⟩,
  ⟨3665824,3938763⟩,
  ⟨3665768,3938710⟩,
  ⟨3665712,3938658⟩,
  ⟨3665656,3938606⟩,
  ⟨3665600,3938554⟩,
  ⟨3665544,3938502⟩,
  ⟨3665488,3938450⟩,
  ⟨3665432,3938398⟩,
  ⟨3665376,3938346⟩,
  ⟨3665320,3938294⟩,
  ⟨3665264,3938242⟩,
  ⟨3665208,3938190⟩,
  ⟨3665153,3938138⟩,
  ⟨3665097,3938086⟩,
  ⟨3665041,3938034⟩,
  ⟨3664985,3937982⟩,
  ⟨3664929,3937930⟩,
  ⟨3664873,3937878⟩,
  ⟨3664817,3937826⟩,
  ⟨3664761,3937774⟩,
  ⟨3664705,3937722⟩,
  ⟨3664649,3937670⟩,
  ⟨3664593,3937618⟩,
  ⟨3664537,3937566⟩,
  ⟨3664481,3937514⟩,
  ⟨3664426,3937462⟩,
  ⟨3664370,3937410⟩,
  ⟨3664314,3937358⟩,
  ⟨3664258,3937307⟩,
  ⟨3664202,3937255⟩,
  ⟨3664146,3937203⟩
]

theorem screenA353500Block09216_09248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary09248 screenA353500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9216 screenA353500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09248_09280 : List CellEndpoint := [
  ⟨3664090,3937151⟩,
  ⟨3664034,3937099⟩,
  ⟨3663979,3937047⟩,
  ⟨3663923,3936995⟩,
  ⟨3663867,3936943⟩,
  ⟨3663811,3936891⟩,
  ⟨3663755,3936839⟩,
  ⟨3663699,3936788⟩,
  ⟨3663643,3936736⟩,
  ⟨3663588,3936684⟩,
  ⟨3663532,3936632⟩,
  ⟨3663476,3936580⟩,
  ⟨3663420,3936528⟩,
  ⟨3663364,3936476⟩,
  ⟨3663309,3936424⟩,
  ⟨3663253,3936373⟩,
  ⟨3663197,3936321⟩,
  ⟨3663141,3936269⟩,
  ⟨3663085,3936217⟩,
  ⟨3663030,3936165⟩,
  ⟨3662974,3936113⟩,
  ⟨3662918,3936062⟩,
  ⟨3662862,3936010⟩,
  ⟨3662807,3935958⟩,
  ⟨3662751,3935906⟩,
  ⟨3662695,3935854⟩,
  ⟨3662639,3935803⟩,
  ⟨3662584,3935751⟩,
  ⟨3662528,3935699⟩,
  ⟨3662472,3935647⟩,
  ⟨3662417,3935596⟩,
  ⟨3662361,3935544⟩
]

theorem screenA353500Block09248_09280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09248 screenA353500Boundary09280 screenA353500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9248 screenA353500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09280_09312 : List CellEndpoint := [
  ⟨3662305,3935492⟩,
  ⟨3662249,3935440⟩,
  ⟨3662194,3935389⟩,
  ⟨3662138,3935337⟩,
  ⟨3662082,3935285⟩,
  ⟨3662027,3935233⟩,
  ⟨3661971,3935182⟩,
  ⟨3661915,3935130⟩,
  ⟨3661860,3935078⟩,
  ⟨3661804,3935026⟩,
  ⟨3661748,3934975⟩,
  ⟨3661693,3934923⟩,
  ⟨3661637,3934871⟩,
  ⟨3661581,3934820⟩,
  ⟨3661526,3934768⟩,
  ⟨3661470,3934716⟩,
  ⟨3661415,3934665⟩,
  ⟨3661359,3934613⟩,
  ⟨3661303,3934561⟩,
  ⟨3661248,3934510⟩,
  ⟨3661192,3934458⟩,
  ⟨3661136,3934406⟩,
  ⟨3661081,3934355⟩,
  ⟨3661025,3934303⟩,
  ⟨3660970,3934251⟩,
  ⟨3660914,3934200⟩,
  ⟨3660858,3934148⟩,
  ⟨3660803,3934096⟩,
  ⟨3660747,3934045⟩,
  ⟨3660692,3933993⟩,
  ⟨3660636,3933942⟩,
  ⟨3660581,3933890⟩
]

theorem screenA353500Block09280_09312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09280 screenA353500Boundary09312 screenA353500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9280 screenA353500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09312_09344 : List CellEndpoint := [
  ⟨3660525,3933838⟩,
  ⟨3660470,3933787⟩,
  ⟨3660414,3933735⟩,
  ⟨3660358,3933684⟩,
  ⟨3660303,3933632⟩,
  ⟨3660247,3933581⟩,
  ⟨3660192,3933529⟩,
  ⟨3660136,3933477⟩,
  ⟨3660081,3933426⟩,
  ⟨3660025,3933374⟩,
  ⟨3659970,3933323⟩,
  ⟨3659914,3933271⟩,
  ⟨3659859,3933220⟩,
  ⟨3659803,3933168⟩,
  ⟨3659748,3933117⟩,
  ⟨3659692,3933065⟩,
  ⟨3659637,3933014⟩,
  ⟨3659582,3932962⟩,
  ⟨3659526,3932910⟩,
  ⟨3659471,3932859⟩,
  ⟨3659415,3932807⟩,
  ⟨3659360,3932756⟩,
  ⟨3659304,3932704⟩,
  ⟨3659249,3932653⟩,
  ⟨3659193,3932602⟩,
  ⟨3659138,3932550⟩,
  ⟨3659083,3932499⟩,
  ⟨3659027,3932447⟩,
  ⟨3658972,3932396⟩,
  ⟨3658916,3932344⟩,
  ⟨3658861,3932293⟩,
  ⟨3658806,3932241⟩
]

theorem screenA353500Block09312_09344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09312 screenA353500Boundary09344 screenA353500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9312 screenA353500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09344_09376 : List CellEndpoint := [
  ⟨3658750,3932190⟩,
  ⟨3658695,3932138⟩,
  ⟨3658639,3932087⟩,
  ⟨3658584,3932036⟩,
  ⟨3658529,3931984⟩,
  ⟨3658473,3931933⟩,
  ⟨3658418,3931881⟩,
  ⟨3658363,3931830⟩,
  ⟨3658307,3931778⟩,
  ⟨3658252,3931727⟩,
  ⟨3658197,3931676⟩,
  ⟨3658141,3931624⟩,
  ⟨3658086,3931573⟩,
  ⟨3658031,3931522⟩,
  ⟨3657975,3931470⟩,
  ⟨3657920,3931419⟩,
  ⟨3657865,3931367⟩,
  ⟨3657809,3931316⟩,
  ⟨3657754,3931265⟩,
  ⟨3657699,3931213⟩,
  ⟨3657643,3931162⟩,
  ⟨3657588,3931111⟩,
  ⟨3657533,3931059⟩,
  ⟨3657478,3931008⟩,
  ⟨3657422,3930957⟩,
  ⟨3657367,3930905⟩,
  ⟨3657312,3930854⟩,
  ⟨3657257,3930803⟩,
  ⟨3657201,3930751⟩,
  ⟨3657146,3930700⟩,
  ⟨3657091,3930649⟩,
  ⟨3657036,3930598⟩
]

theorem screenA353500Block09344_09376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09344 screenA353500Boundary09376 screenA353500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9344 screenA353500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09376_09408 : List CellEndpoint := [
  ⟨3656980,3930546⟩,
  ⟨3656925,3930495⟩,
  ⟨3656870,3930444⟩,
  ⟨3656815,3930392⟩,
  ⟨3656760,3930341⟩,
  ⟨3656704,3930290⟩,
  ⟨3656649,3930239⟩,
  ⟨3656594,3930187⟩,
  ⟨3656539,3930136⟩,
  ⟨3656484,3930085⟩,
  ⟨3656428,3930034⟩,
  ⟨3656373,3929982⟩,
  ⟨3656318,3929931⟩,
  ⟨3656263,3929880⟩,
  ⟨3656208,3929829⟩,
  ⟨3656152,3929778⟩,
  ⟨3656097,3929726⟩,
  ⟨3656042,3929675⟩,
  ⟨3655987,3929624⟩,
  ⟨3655932,3929573⟩,
  ⟨3655877,3929522⟩,
  ⟨3655822,3929470⟩,
  ⟨3655766,3929419⟩,
  ⟨3655711,3929368⟩,
  ⟨3655656,3929317⟩,
  ⟨3655601,3929266⟩,
  ⟨3655546,3929215⟩,
  ⟨3655491,3929163⟩,
  ⟨3655436,3929112⟩,
  ⟨3655381,3929061⟩,
  ⟨3655326,3929010⟩,
  ⟨3655271,3928959⟩
]

theorem screenA353500Block09376_09408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09376 screenA353500Boundary09408 screenA353500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9376 screenA353500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09408_09440 : List CellEndpoint := [
  ⟨3655215,3928908⟩,
  ⟨3655160,3928857⟩,
  ⟨3655105,3928805⟩,
  ⟨3655050,3928754⟩,
  ⟨3654995,3928703⟩,
  ⟨3654940,3928652⟩,
  ⟨3654885,3928601⟩,
  ⟨3654830,3928550⟩,
  ⟨3654775,3928499⟩,
  ⟨3654720,3928448⟩,
  ⟨3654665,3928397⟩,
  ⟨3654610,3928346⟩,
  ⟨3654555,3928294⟩,
  ⟨3654500,3928243⟩,
  ⟨3654445,3928192⟩,
  ⟨3654390,3928141⟩,
  ⟨3654335,3928090⟩,
  ⟨3654280,3928039⟩,
  ⟨3654225,3927988⟩,
  ⟨3654170,3927937⟩,
  ⟨3654115,3927886⟩,
  ⟨3654060,3927835⟩,
  ⟨3654005,3927784⟩,
  ⟨3653950,3927733⟩,
  ⟨3653895,3927682⟩,
  ⟨3653840,3927631⟩,
  ⟨3653785,3927580⟩,
  ⟨3653730,3927529⟩,
  ⟨3653675,3927478⟩,
  ⟨3653620,3927427⟩,
  ⟨3653565,3927376⟩,
  ⟨3653510,3927325⟩
]

theorem screenA353500Block09408_09440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09408 screenA353500Boundary09440 screenA353500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9408 screenA353500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09440_09472 : List CellEndpoint := [
  ⟨3653456,3927274⟩,
  ⟨3653401,3927223⟩,
  ⟨3653346,3927172⟩,
  ⟨3653291,3927121⟩,
  ⟨3653236,3927070⟩,
  ⟨3653181,3927019⟩,
  ⟨3653126,3926968⟩,
  ⟨3653071,3926917⟩,
  ⟨3653016,3926866⟩,
  ⟨3652962,3926815⟩,
  ⟨3652907,3926765⟩,
  ⟨3652852,3926714⟩,
  ⟨3652797,3926663⟩,
  ⟨3652742,3926612⟩,
  ⟨3652687,3926561⟩,
  ⟨3652632,3926510⟩,
  ⟨3652578,3926459⟩,
  ⟨3652523,3926408⟩,
  ⟨3652468,3926357⟩,
  ⟨3652413,3926306⟩,
  ⟨3652358,3926256⟩,
  ⟨3652303,3926205⟩,
  ⟨3652249,3926154⟩,
  ⟨3652194,3926103⟩,
  ⟨3652139,3926052⟩,
  ⟨3652084,3926001⟩,
  ⟨3652029,3925950⟩,
  ⟨3651975,3925900⟩,
  ⟨3651920,3925849⟩,
  ⟨3651865,3925798⟩,
  ⟨3651810,3925747⟩,
  ⟨3651755,3925696⟩
]

theorem screenA353500Block09440_09472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09440 screenA353500Boundary09472 screenA353500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9440 screenA353500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09472_09504 : List CellEndpoint := [
  ⟨3651701,3925645⟩,
  ⟨3651646,3925595⟩,
  ⟨3651591,3925544⟩,
  ⟨3651536,3925493⟩,
  ⟨3651482,3925442⟩,
  ⟨3651427,3925391⟩,
  ⟨3651372,3925340⟩,
  ⟨3651317,3925290⟩,
  ⟨3651263,3925239⟩,
  ⟨3651208,3925188⟩,
  ⟨3651153,3925137⟩,
  ⟨3651099,3925087⟩,
  ⟨3651044,3925036⟩,
  ⟨3650989,3924985⟩,
  ⟨3650934,3924934⟩,
  ⟨3650880,3924884⟩,
  ⟨3650825,3924833⟩,
  ⟨3650770,3924782⟩,
  ⟨3650716,3924731⟩,
  ⟨3650661,3924681⟩,
  ⟨3650606,3924630⟩,
  ⟨3650552,3924579⟩,
  ⟨3650497,3924528⟩,
  ⟨3650442,3924478⟩,
  ⟨3650388,3924427⟩,
  ⟨3650333,3924376⟩,
  ⟨3650278,3924326⟩,
  ⟨3650224,3924275⟩,
  ⟨3650169,3924224⟩,
  ⟨3650114,3924174⟩,
  ⟨3650060,3924123⟩,
  ⟨3650005,3924072⟩
]

theorem screenA353500Block09472_09504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09472 screenA353500Boundary09504 screenA353500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9472 screenA353500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09504_09536 : List CellEndpoint := [
  ⟨3649951,3924022⟩,
  ⟨3649896,3923971⟩,
  ⟨3649841,3923920⟩,
  ⟨3649787,3923870⟩,
  ⟨3649732,3923819⟩,
  ⟨3649678,3923768⟩,
  ⟨3649623,3923718⟩,
  ⟨3649568,3923667⟩,
  ⟨3649514,3923616⟩,
  ⟨3649459,3923566⟩,
  ⟨3649405,3923515⟩,
  ⟨3649350,3923464⟩,
  ⟨3649296,3923414⟩,
  ⟨3649241,3923363⟩,
  ⟨3649186,3923313⟩,
  ⟨3649132,3923262⟩,
  ⟨3649077,3923211⟩,
  ⟨3649023,3923161⟩,
  ⟨3648968,3923110⟩,
  ⟨3648914,3923060⟩,
  ⟨3648859,3923009⟩,
  ⟨3648805,3922959⟩,
  ⟨3648750,3922908⟩,
  ⟨3648696,3922857⟩,
  ⟨3648641,3922807⟩,
  ⟨3648587,3922756⟩,
  ⟨3648532,3922706⟩,
  ⟨3648478,3922655⟩,
  ⟨3648423,3922605⟩,
  ⟨3648369,3922554⟩,
  ⟨3648314,3922504⟩,
  ⟨3648260,3922453⟩
]

theorem screenA353500Block09504_09536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09504 screenA353500Boundary09536 screenA353500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9504 screenA353500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09536_09568 : List CellEndpoint := [
  ⟨3648205,3922403⟩,
  ⟨3648151,3922352⟩,
  ⟨3648097,3922302⟩,
  ⟨3648042,3922251⟩,
  ⟨3647988,3922201⟩,
  ⟨3647933,3922150⟩,
  ⟨3647879,3922100⟩,
  ⟨3647824,3922049⟩,
  ⟨3647770,3921999⟩,
  ⟨3647715,3921948⟩,
  ⟨3647661,3921898⟩,
  ⟨3647607,3921847⟩,
  ⟨3647552,3921797⟩,
  ⟨3647498,3921746⟩,
  ⟨3647443,3921696⟩,
  ⟨3647389,3921645⟩,
  ⟨3647335,3921595⟩,
  ⟨3647280,3921544⟩,
  ⟨3647226,3921494⟩,
  ⟨3647171,3921444⟩,
  ⟨3647117,3921393⟩,
  ⟨3647063,3921343⟩,
  ⟨3647008,3921292⟩,
  ⟨3646954,3921242⟩,
  ⟨3646900,3921191⟩,
  ⟨3646845,3921141⟩,
  ⟨3646791,3921091⟩,
  ⟨3646737,3921040⟩,
  ⟨3646682,3920990⟩,
  ⟨3646628,3920940⟩,
  ⟨3646574,3920889⟩,
  ⟨3646519,3920839⟩
]

theorem screenA353500Block09536_09568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09536 screenA353500Boundary09568 screenA353500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9536 screenA353500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09568_09600 : List CellEndpoint := [
  ⟨3646465,3920788⟩,
  ⟨3646411,3920738⟩,
  ⟨3646356,3920688⟩,
  ⟨3646302,3920637⟩,
  ⟨3646248,3920587⟩,
  ⟨3646194,3920537⟩,
  ⟨3646139,3920486⟩,
  ⟨3646085,3920436⟩,
  ⟨3646031,3920386⟩,
  ⟨3645976,3920335⟩,
  ⟨3645922,3920285⟩,
  ⟨3645868,3920235⟩,
  ⟨3645814,3920184⟩,
  ⟨3645759,3920134⟩,
  ⟨3645705,3920084⟩,
  ⟨3645651,3920033⟩,
  ⟨3645597,3919983⟩,
  ⟨3645542,3919933⟩,
  ⟨3645488,3919883⟩,
  ⟨3645434,3919832⟩,
  ⟨3645380,3919782⟩,
  ⟨3645326,3919732⟩,
  ⟨3645271,3919681⟩,
  ⟨3645217,3919631⟩,
  ⟨3645163,3919581⟩,
  ⟨3645109,3919531⟩,
  ⟨3645055,3919480⟩,
  ⟨3645000,3919430⟩,
  ⟨3644946,3919380⟩,
  ⟨3644892,3919330⟩,
  ⟨3644838,3919279⟩,
  ⟨3644784,3919229⟩
]

theorem screenA353500Block09568_09600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09568 screenA353500Boundary09600 screenA353500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9568 screenA353500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09600_09632 : List CellEndpoint := [
  ⟨3644730,3919179⟩,
  ⟨3644675,3919129⟩,
  ⟨3644621,3919079⟩,
  ⟨3644567,3919028⟩,
  ⟨3644513,3918978⟩,
  ⟨3644459,3918928⟩,
  ⟨3644405,3918878⟩,
  ⟨3644351,3918828⟩,
  ⟨3644296,3918777⟩,
  ⟨3644242,3918727⟩,
  ⟨3644188,3918677⟩,
  ⟨3644134,3918627⟩,
  ⟨3644080,3918577⟩,
  ⟨3644026,3918527⟩,
  ⟨3643972,3918476⟩,
  ⟨3643918,3918426⟩,
  ⟨3643864,3918376⟩,
  ⟨3643809,3918326⟩,
  ⟨3643755,3918276⟩,
  ⟨3643701,3918226⟩,
  ⟨3643647,3918176⟩,
  ⟨3643593,3918126⟩,
  ⟨3643539,3918075⟩,
  ⟨3643485,3918025⟩,
  ⟨3643431,3917975⟩,
  ⟨3643377,3917925⟩,
  ⟨3643323,3917875⟩,
  ⟨3643269,3917825⟩,
  ⟨3643215,3917775⟩,
  ⟨3643161,3917725⟩,
  ⟨3643107,3917675⟩,
  ⟨3643053,3917625⟩
]

theorem screenA353500Block09600_09632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09600 screenA353500Boundary09632 screenA353500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9600 screenA353500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09632_09664 : List CellEndpoint := [
  ⟨3642999,3917574⟩,
  ⟨3642945,3917524⟩,
  ⟨3642891,3917474⟩,
  ⟨3642837,3917424⟩,
  ⟨3642783,3917374⟩,
  ⟨3642729,3917324⟩,
  ⟨3642675,3917274⟩,
  ⟨3642621,3917224⟩,
  ⟨3642567,3917174⟩,
  ⟨3642513,3917124⟩,
  ⟨3642459,3917074⟩,
  ⟨3642405,3917024⟩,
  ⟨3642351,3916974⟩,
  ⟨3642297,3916924⟩,
  ⟨3642243,3916874⟩,
  ⟨3642189,3916824⟩,
  ⟨3642135,3916774⟩,
  ⟨3642081,3916724⟩,
  ⟨3642027,3916674⟩,
  ⟨3641973,3916624⟩,
  ⟨3641919,3916574⟩,
  ⟨3641866,3916524⟩,
  ⟨3641812,3916474⟩,
  ⟨3641758,3916424⟩,
  ⟨3641704,3916374⟩,
  ⟨3641650,3916324⟩,
  ⟨3641596,3916274⟩,
  ⟨3641542,3916224⟩,
  ⟨3641488,3916174⟩,
  ⟨3641434,3916124⟩,
  ⟨3641380,3916074⟩,
  ⟨3641327,3916025⟩
]

theorem screenA353500Block09632_09664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09632 screenA353500Boundary09664 screenA353500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9632 screenA353500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09664_09696 : List CellEndpoint := [
  ⟨3641273,3915975⟩,
  ⟨3641219,3915925⟩,
  ⟨3641165,3915875⟩,
  ⟨3641111,3915825⟩,
  ⟨3641057,3915775⟩,
  ⟨3641003,3915725⟩,
  ⟨3640950,3915675⟩,
  ⟨3640896,3915625⟩,
  ⟨3640842,3915575⟩,
  ⟨3640788,3915526⟩,
  ⟨3640734,3915476⟩,
  ⟨3640680,3915426⟩,
  ⟨3640627,3915376⟩,
  ⟨3640573,3915326⟩,
  ⟨3640519,3915276⟩,
  ⟨3640465,3915226⟩,
  ⟨3640411,3915176⟩,
  ⟨3640358,3915127⟩,
  ⟨3640304,3915077⟩,
  ⟨3640250,3915027⟩,
  ⟨3640196,3914977⟩,
  ⟨3640143,3914927⟩,
  ⟨3640089,3914877⟩,
  ⟨3640035,3914828⟩,
  ⟨3639981,3914778⟩,
  ⟨3639928,3914728⟩,
  ⟨3639874,3914678⟩,
  ⟨3639820,3914628⟩,
  ⟨3639766,3914579⟩,
  ⟨3639713,3914529⟩,
  ⟨3639659,3914479⟩,
  ⟨3639605,3914429⟩
]

theorem screenA353500Block09664_09696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09664 screenA353500Boundary09696 screenA353500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9664 screenA353500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09696_09728 : List CellEndpoint := [
  ⟨3639551,3914379⟩,
  ⟨3639498,3914330⟩,
  ⟨3639444,3914280⟩,
  ⟨3639390,3914230⟩,
  ⟨3639337,3914180⟩,
  ⟨3639283,3914131⟩,
  ⟨3639229,3914081⟩,
  ⟨3639175,3914031⟩,
  ⟨3639122,3913981⟩,
  ⟨3639068,3913932⟩,
  ⟨3639014,3913882⟩,
  ⟨3638961,3913832⟩,
  ⟨3638907,3913782⟩,
  ⟨3638853,3913733⟩,
  ⟨3638800,3913683⟩,
  ⟨3638746,3913633⟩,
  ⟨3638692,3913584⟩,
  ⟨3638639,3913534⟩,
  ⟨3638585,3913484⟩,
  ⟨3638532,3913435⟩,
  ⟨3638478,3913385⟩,
  ⟨3638424,3913335⟩,
  ⟨3638371,3913286⟩,
  ⟨3638317,3913236⟩,
  ⟨3638263,3913186⟩,
  ⟨3638210,3913137⟩,
  ⟨3638156,3913087⟩,
  ⟨3638103,3913037⟩,
  ⟨3638049,3912988⟩,
  ⟨3637995,3912938⟩,
  ⟨3637942,3912888⟩,
  ⟨3637888,3912839⟩
]

theorem screenA353500Block09696_09728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09696 screenA353500Boundary09728 screenA353500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9696 screenA353500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09216_09280 : List CellEndpoint := screenA353500Rows09216_09248++screenA353500Rows09248_09280
theorem screenA353500Block09216_09280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary09280 screenA353500Rows09216_09280 :=
  screenA353500Block09216_09248.append screenA353500Block09248_09280

def screenA353500Rows09280_09344 : List CellEndpoint := screenA353500Rows09280_09312++screenA353500Rows09312_09344
theorem screenA353500Block09280_09344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09280 screenA353500Boundary09344 screenA353500Rows09280_09344 :=
  screenA353500Block09280_09312.append screenA353500Block09312_09344

def screenA353500Rows09216_09344 : List CellEndpoint := screenA353500Rows09216_09280++screenA353500Rows09280_09344
theorem screenA353500Block09216_09344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary09344 screenA353500Rows09216_09344 :=
  screenA353500Block09216_09280.append screenA353500Block09280_09344

def screenA353500Rows09344_09408 : List CellEndpoint := screenA353500Rows09344_09376++screenA353500Rows09376_09408
theorem screenA353500Block09344_09408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09344 screenA353500Boundary09408 screenA353500Rows09344_09408 :=
  screenA353500Block09344_09376.append screenA353500Block09376_09408

def screenA353500Rows09408_09472 : List CellEndpoint := screenA353500Rows09408_09440++screenA353500Rows09440_09472
theorem screenA353500Block09408_09472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09408 screenA353500Boundary09472 screenA353500Rows09408_09472 :=
  screenA353500Block09408_09440.append screenA353500Block09440_09472

def screenA353500Rows09344_09472 : List CellEndpoint := screenA353500Rows09344_09408++screenA353500Rows09408_09472
theorem screenA353500Block09344_09472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09344 screenA353500Boundary09472 screenA353500Rows09344_09472 :=
  screenA353500Block09344_09408.append screenA353500Block09408_09472

def screenA353500Rows09216_09472 : List CellEndpoint := screenA353500Rows09216_09344++screenA353500Rows09344_09472
theorem screenA353500Block09216_09472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary09472 screenA353500Rows09216_09472 :=
  screenA353500Block09216_09344.append screenA353500Block09344_09472

def screenA353500Rows09472_09536 : List CellEndpoint := screenA353500Rows09472_09504++screenA353500Rows09504_09536
theorem screenA353500Block09472_09536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09472 screenA353500Boundary09536 screenA353500Rows09472_09536 :=
  screenA353500Block09472_09504.append screenA353500Block09504_09536

def screenA353500Rows09536_09600 : List CellEndpoint := screenA353500Rows09536_09568++screenA353500Rows09568_09600
theorem screenA353500Block09536_09600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09536 screenA353500Boundary09600 screenA353500Rows09536_09600 :=
  screenA353500Block09536_09568.append screenA353500Block09568_09600

def screenA353500Rows09472_09600 : List CellEndpoint := screenA353500Rows09472_09536++screenA353500Rows09536_09600
theorem screenA353500Block09472_09600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09472 screenA353500Boundary09600 screenA353500Rows09472_09600 :=
  screenA353500Block09472_09536.append screenA353500Block09536_09600

def screenA353500Rows09600_09664 : List CellEndpoint := screenA353500Rows09600_09632++screenA353500Rows09632_09664
theorem screenA353500Block09600_09664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09600 screenA353500Boundary09664 screenA353500Rows09600_09664 :=
  screenA353500Block09600_09632.append screenA353500Block09632_09664

def screenA353500Rows09664_09728 : List CellEndpoint := screenA353500Rows09664_09696++screenA353500Rows09696_09728
theorem screenA353500Block09664_09728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09664 screenA353500Boundary09728 screenA353500Rows09664_09728 :=
  screenA353500Block09664_09696.append screenA353500Block09696_09728

def screenA353500Rows09600_09728 : List CellEndpoint := screenA353500Rows09600_09664++screenA353500Rows09664_09728
theorem screenA353500Block09600_09728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09600 screenA353500Boundary09728 screenA353500Rows09600_09728 :=
  screenA353500Block09600_09664.append screenA353500Block09664_09728

def screenA353500Rows09472_09728 : List CellEndpoint := screenA353500Rows09472_09600++screenA353500Rows09600_09728
theorem screenA353500Block09472_09728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09472 screenA353500Boundary09728 screenA353500Rows09472_09728 :=
  screenA353500Block09472_09600.append screenA353500Block09600_09728

def screenA353500Rows09216_09728 : List CellEndpoint := screenA353500Rows09216_09472++screenA353500Rows09472_09728
theorem screenA353500Block09216_09728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary09728 screenA353500Rows09216_09728 :=
  screenA353500Block09216_09472.append screenA353500Block09472_09728

end V8.RealModel.ScreenGrid
