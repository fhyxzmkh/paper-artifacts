import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows09728_09760 : List CellEndpoint := [
  ⟨3722318,3992056⟩,
  ⟨3722265,3992007⟩,
  ⟨3722213,3991958⟩,
  ⟨3722160,3991910⟩,
  ⟨3722107,3991861⟩,
  ⟨3722055,3991812⟩,
  ⟨3722002,3991763⟩,
  ⟨3721950,3991715⟩,
  ⟨3721897,3991666⟩,
  ⟨3721845,3991617⟩,
  ⟨3721792,3991569⟩,
  ⟨3721740,3991520⟩,
  ⟨3721687,3991471⟩,
  ⟨3721635,3991423⟩,
  ⟨3721583,3991374⟩,
  ⟨3721530,3991325⟩,
  ⟨3721478,3991277⟩,
  ⟨3721425,3991228⟩,
  ⟨3721373,3991179⟩,
  ⟨3721320,3991131⟩,
  ⟨3721268,3991082⟩,
  ⟨3721215,3991033⟩,
  ⟨3721163,3990985⟩,
  ⟨3721110,3990936⟩,
  ⟨3721058,3990887⟩,
  ⟨3721006,3990839⟩,
  ⟨3720953,3990790⟩,
  ⟨3720901,3990741⟩,
  ⟨3720848,3990693⟩,
  ⟨3720796,3990644⟩,
  ⟨3720743,3990596⟩,
  ⟨3720691,3990547⟩
]

theorem screenA482200Block09728_09760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09728 screenA482200Boundary09760 screenA482200Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9728 screenA482200Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09760_09792 : List CellEndpoint := [
  ⟨3720639,3990498⟩,
  ⟨3720586,3990450⟩,
  ⟨3720534,3990401⟩,
  ⟨3720481,3990353⟩,
  ⟨3720429,3990304⟩,
  ⟨3720377,3990255⟩,
  ⟨3720324,3990207⟩,
  ⟨3720272,3990158⟩,
  ⟨3720220,3990110⟩,
  ⟨3720167,3990061⟩,
  ⟨3720115,3990013⟩,
  ⟨3720063,3989964⟩,
  ⟨3720010,3989916⟩,
  ⟨3719958,3989867⟩,
  ⟨3719906,3989818⟩,
  ⟨3719853,3989770⟩,
  ⟨3719801,3989721⟩,
  ⟨3719749,3989673⟩,
  ⟨3719696,3989624⟩,
  ⟨3719644,3989576⟩,
  ⟨3719592,3989527⟩,
  ⟨3719539,3989479⟩,
  ⟨3719487,3989430⟩,
  ⟨3719435,3989382⟩,
  ⟨3719382,3989333⟩,
  ⟨3719330,3989285⟩,
  ⟨3719278,3989236⟩,
  ⟨3719226,3989188⟩,
  ⟨3719173,3989139⟩,
  ⟨3719121,3989091⟩,
  ⟨3719069,3989042⟩,
  ⟨3719017,3988994⟩
]

theorem screenA482200Block09760_09792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09760 screenA482200Boundary09792 screenA482200Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9760 screenA482200Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09792_09824 : List CellEndpoint := [
  ⟨3718964,3988946⟩,
  ⟨3718912,3988897⟩,
  ⟨3718860,3988849⟩,
  ⟨3718808,3988800⟩,
  ⟨3718755,3988752⟩,
  ⟨3718703,3988703⟩,
  ⟨3718651,3988655⟩,
  ⟨3718599,3988606⟩,
  ⟨3718546,3988558⟩,
  ⟨3718494,3988510⟩,
  ⟨3718442,3988461⟩,
  ⟨3718390,3988413⟩,
  ⟨3718338,3988364⟩,
  ⟨3718285,3988316⟩,
  ⟨3718233,3988268⟩,
  ⟨3718181,3988219⟩,
  ⟨3718129,3988171⟩,
  ⟨3718077,3988122⟩,
  ⟨3718025,3988074⟩,
  ⟨3717972,3988026⟩,
  ⟨3717920,3987977⟩,
  ⟨3717868,3987929⟩,
  ⟨3717816,3987881⟩,
  ⟨3717764,3987832⟩,
  ⟨3717712,3987784⟩,
  ⟨3717659,3987735⟩,
  ⟨3717607,3987687⟩,
  ⟨3717555,3987639⟩,
  ⟨3717503,3987590⟩,
  ⟨3717451,3987542⟩,
  ⟨3717399,3987494⟩,
  ⟨3717347,3987445⟩
]

theorem screenA482200Block09792_09824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09792 screenA482200Boundary09824 screenA482200Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9792 screenA482200Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09824_09856 : List CellEndpoint := [
  ⟨3717295,3987397⟩,
  ⟨3717242,3987349⟩,
  ⟨3717190,3987301⟩,
  ⟨3717138,3987252⟩,
  ⟨3717086,3987204⟩,
  ⟨3717034,3987156⟩,
  ⟨3716982,3987107⟩,
  ⟨3716930,3987059⟩,
  ⟨3716878,3987011⟩,
  ⟨3716826,3986963⟩,
  ⟨3716774,3986914⟩,
  ⟨3716722,3986866⟩,
  ⟨3716669,3986818⟩,
  ⟨3716617,3986769⟩,
  ⟨3716565,3986721⟩,
  ⟨3716513,3986673⟩,
  ⟨3716461,3986625⟩,
  ⟨3716409,3986576⟩,
  ⟨3716357,3986528⟩,
  ⟨3716305,3986480⟩,
  ⟨3716253,3986432⟩,
  ⟨3716201,3986384⟩,
  ⟨3716149,3986335⟩,
  ⟨3716097,3986287⟩,
  ⟨3716045,3986239⟩,
  ⟨3715993,3986191⟩,
  ⟨3715941,3986142⟩,
  ⟨3715889,3986094⟩,
  ⟨3715837,3986046⟩,
  ⟨3715785,3985998⟩,
  ⟨3715733,3985950⟩,
  ⟨3715681,3985901⟩
]

theorem screenA482200Block09824_09856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09824 screenA482200Boundary09856 screenA482200Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9824 screenA482200Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09856_09888 : List CellEndpoint := [
  ⟨3715629,3985853⟩,
  ⟨3715577,3985805⟩,
  ⟨3715525,3985757⟩,
  ⟨3715473,3985709⟩,
  ⟨3715421,3985661⟩,
  ⟨3715369,3985612⟩,
  ⟨3715317,3985564⟩,
  ⟨3715265,3985516⟩,
  ⟨3715213,3985468⟩,
  ⟨3715161,3985420⟩,
  ⟨3715109,3985372⟩,
  ⟨3715057,3985324⟩,
  ⟨3715006,3985276⟩,
  ⟨3714954,3985227⟩,
  ⟨3714902,3985179⟩,
  ⟨3714850,3985131⟩,
  ⟨3714798,3985083⟩,
  ⟨3714746,3985035⟩,
  ⟨3714694,3984987⟩,
  ⟨3714642,3984939⟩,
  ⟨3714590,3984891⟩,
  ⟨3714538,3984843⟩,
  ⟨3714486,3984794⟩,
  ⟨3714435,3984746⟩,
  ⟨3714383,3984698⟩,
  ⟨3714331,3984650⟩,
  ⟨3714279,3984602⟩,
  ⟨3714227,3984554⟩,
  ⟨3714175,3984506⟩,
  ⟨3714123,3984458⟩,
  ⟨3714072,3984410⟩,
  ⟨3714020,3984362⟩
]

theorem screenA482200Block09856_09888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09856 screenA482200Boundary09888 screenA482200Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9856 screenA482200Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09888_09920 : List CellEndpoint := [
  ⟨3713968,3984314⟩,
  ⟨3713916,3984266⟩,
  ⟨3713864,3984218⟩,
  ⟨3713812,3984170⟩,
  ⟨3713761,3984122⟩,
  ⟨3713709,3984074⟩,
  ⟨3713657,3984026⟩,
  ⟨3713605,3983978⟩,
  ⟨3713553,3983930⟩,
  ⟨3713502,3983882⟩,
  ⟨3713450,3983834⟩,
  ⟨3713398,3983786⟩,
  ⟨3713346,3983738⟩,
  ⟨3713294,3983690⟩,
  ⟨3713243,3983642⟩,
  ⟨3713191,3983594⟩,
  ⟨3713139,3983546⟩,
  ⟨3713087,3983498⟩,
  ⟨3713036,3983450⟩,
  ⟨3712984,3983402⟩,
  ⟨3712932,3983354⟩,
  ⟨3712880,3983306⟩,
  ⟨3712829,3983258⟩,
  ⟨3712777,3983210⟩,
  ⟨3712725,3983162⟩,
  ⟨3712673,3983114⟩,
  ⟨3712622,3983066⟩,
  ⟨3712570,3983019⟩,
  ⟨3712518,3982971⟩,
  ⟨3712466,3982923⟩,
  ⟨3712415,3982875⟩,
  ⟨3712363,3982827⟩
]

theorem screenA482200Block09888_09920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09888 screenA482200Boundary09920 screenA482200Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9888 screenA482200Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09920_09952 : List CellEndpoint := [
  ⟨3712311,3982779⟩,
  ⟨3712260,3982731⟩,
  ⟨3712208,3982683⟩,
  ⟨3712156,3982635⟩,
  ⟨3712105,3982587⟩,
  ⟨3712053,3982540⟩,
  ⟨3712001,3982492⟩,
  ⟨3711950,3982444⟩,
  ⟨3711898,3982396⟩,
  ⟨3711846,3982348⟩,
  ⟨3711795,3982300⟩,
  ⟨3711743,3982252⟩,
  ⟨3711691,3982204⟩,
  ⟨3711640,3982157⟩,
  ⟨3711588,3982109⟩,
  ⟨3711536,3982061⟩,
  ⟨3711485,3982013⟩,
  ⟨3711433,3981965⟩,
  ⟨3711382,3981917⟩,
  ⟨3711330,3981870⟩,
  ⟨3711278,3981822⟩,
  ⟨3711227,3981774⟩,
  ⟨3711175,3981726⟩,
  ⟨3711124,3981678⟩,
  ⟨3711072,3981631⟩,
  ⟨3711020,3981583⟩,
  ⟨3710969,3981535⟩,
  ⟨3710917,3981487⟩,
  ⟨3710866,3981439⟩,
  ⟨3710814,3981392⟩,
  ⟨3710762,3981344⟩,
  ⟨3710711,3981296⟩
]

theorem screenA482200Block09920_09952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09920 screenA482200Boundary09952 screenA482200Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9920 screenA482200Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09952_09984 : List CellEndpoint := [
  ⟨3710659,3981248⟩,
  ⟨3710608,3981201⟩,
  ⟨3710556,3981153⟩,
  ⟨3710505,3981105⟩,
  ⟨3710453,3981057⟩,
  ⟨3710402,3981010⟩,
  ⟨3710350,3980962⟩,
  ⟨3710298,3980914⟩,
  ⟨3710247,3980866⟩,
  ⟨3710195,3980819⟩,
  ⟨3710144,3980771⟩,
  ⟨3710092,3980723⟩,
  ⟨3710041,3980676⟩,
  ⟨3709989,3980628⟩,
  ⟨3709938,3980580⟩,
  ⟨3709886,3980532⟩,
  ⟨3709835,3980485⟩,
  ⟨3709783,3980437⟩,
  ⟨3709732,3980389⟩,
  ⟨3709680,3980342⟩,
  ⟨3709629,3980294⟩,
  ⟨3709577,3980246⟩,
  ⟨3709526,3980199⟩,
  ⟨3709474,3980151⟩,
  ⟨3709423,3980103⟩,
  ⟨3709371,3980056⟩,
  ⟨3709320,3980008⟩,
  ⟨3709268,3979960⟩,
  ⟨3709217,3979913⟩,
  ⟨3709165,3979865⟩,
  ⟨3709114,3979818⟩,
  ⟨3709063,3979770⟩
]

theorem screenA482200Block09952_09984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09952 screenA482200Boundary09984 screenA482200Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9952 screenA482200Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09984_10016 : List CellEndpoint := [
  ⟨3709011,3979722⟩,
  ⟨3708960,3979675⟩,
  ⟨3708908,3979627⟩,
  ⟨3708857,3979579⟩,
  ⟨3708805,3979532⟩,
  ⟨3708754,3979484⟩,
  ⟨3708703,3979437⟩,
  ⟨3708651,3979389⟩,
  ⟨3708600,3979341⟩,
  ⟨3708548,3979294⟩,
  ⟨3708497,3979246⟩,
  ⟨3708446,3979199⟩,
  ⟨3708394,3979151⟩,
  ⟨3708343,3979104⟩,
  ⟨3708292,3979056⟩,
  ⟨3708240,3979008⟩,
  ⟨3708189,3978961⟩,
  ⟨3708137,3978913⟩,
  ⟨3708086,3978866⟩,
  ⟨3708035,3978818⟩,
  ⟨3707983,3978771⟩,
  ⟨3707932,3978723⟩,
  ⟨3707881,3978676⟩,
  ⟨3707829,3978628⟩,
  ⟨3707778,3978581⟩,
  ⟨3707727,3978533⟩,
  ⟨3707675,3978485⟩,
  ⟨3707624,3978438⟩,
  ⟨3707573,3978390⟩,
  ⟨3707521,3978343⟩,
  ⟨3707470,3978295⟩,
  ⟨3707419,3978248⟩
]

theorem screenA482200Block09984_10016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09984 screenA482200Boundary10016 screenA482200Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9984 screenA482200Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10016_10048 : List CellEndpoint := [
  ⟨3707368,3978200⟩,
  ⟨3707316,3978153⟩,
  ⟨3707265,3978105⟩,
  ⟨3707214,3978058⟩,
  ⟨3707162,3978011⟩,
  ⟨3707111,3977963⟩,
  ⟨3707060,3977916⟩,
  ⟨3707009,3977868⟩,
  ⟨3706957,3977821⟩,
  ⟨3706906,3977773⟩,
  ⟨3706855,3977726⟩,
  ⟨3706804,3977678⟩,
  ⟨3706752,3977631⟩,
  ⟨3706701,3977583⟩,
  ⟨3706650,3977536⟩,
  ⟨3706599,3977489⟩,
  ⟨3706547,3977441⟩,
  ⟨3706496,3977394⟩,
  ⟨3706445,3977346⟩,
  ⟨3706394,3977299⟩,
  ⟨3706343,3977252⟩,
  ⟨3706291,3977204⟩,
  ⟨3706240,3977157⟩,
  ⟨3706189,3977109⟩,
  ⟨3706138,3977062⟩,
  ⟨3706087,3977015⟩,
  ⟨3706035,3976967⟩,
  ⟨3705984,3976920⟩,
  ⟨3705933,3976872⟩,
  ⟨3705882,3976825⟩,
  ⟨3705831,3976778⟩,
  ⟨3705780,3976730⟩
]

theorem screenA482200Block10016_10048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10016 screenA482200Boundary10048 screenA482200Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10016 screenA482200Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10048_10080 : List CellEndpoint := [
  ⟨3705728,3976683⟩,
  ⟨3705677,3976636⟩,
  ⟨3705626,3976588⟩,
  ⟨3705575,3976541⟩,
  ⟨3705524,3976494⟩,
  ⟨3705473,3976446⟩,
  ⟨3705422,3976399⟩,
  ⟨3705370,3976352⟩,
  ⟨3705319,3976304⟩,
  ⟨3705268,3976257⟩,
  ⟨3705217,3976210⟩,
  ⟨3705166,3976162⟩,
  ⟨3705115,3976115⟩,
  ⟨3705064,3976068⟩,
  ⟨3705013,3976020⟩,
  ⟨3704962,3975973⟩,
  ⟨3704911,3975926⟩,
  ⟨3704859,3975879⟩,
  ⟨3704808,3975831⟩,
  ⟨3704757,3975784⟩,
  ⟨3704706,3975737⟩,
  ⟨3704655,3975689⟩,
  ⟨3704604,3975642⟩,
  ⟨3704553,3975595⟩,
  ⟨3704502,3975548⟩,
  ⟨3704451,3975500⟩,
  ⟨3704400,3975453⟩,
  ⟨3704349,3975406⟩,
  ⟨3704298,3975359⟩,
  ⟨3704247,3975312⟩,
  ⟨3704196,3975264⟩,
  ⟨3704144,3975217⟩
]

theorem screenA482200Block10048_10080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10048 screenA482200Boundary10080 screenA482200Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10048 screenA482200Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10080_10112 : List CellEndpoint := [
  ⟨3704093,3975170⟩,
  ⟨3704042,3975123⟩,
  ⟨3703991,3975075⟩,
  ⟨3703940,3975028⟩,
  ⟨3703889,3974981⟩,
  ⟨3703838,3974934⟩,
  ⟨3703787,3974887⟩,
  ⟨3703736,3974839⟩,
  ⟨3703685,3974792⟩,
  ⟨3703634,3974745⟩,
  ⟨3703583,3974698⟩,
  ⟨3703532,3974651⟩,
  ⟨3703481,3974604⟩,
  ⟨3703430,3974556⟩,
  ⟨3703379,3974509⟩,
  ⟨3703328,3974462⟩,
  ⟨3703277,3974415⟩,
  ⟨3703226,3974368⟩,
  ⟨3703176,3974321⟩,
  ⟨3703125,3974273⟩,
  ⟨3703074,3974226⟩,
  ⟨3703023,3974179⟩,
  ⟨3702972,3974132⟩,
  ⟨3702921,3974085⟩,
  ⟨3702870,3974038⟩,
  ⟨3702819,3973991⟩,
  ⟨3702768,3973944⟩,
  ⟨3702717,3973896⟩,
  ⟨3702666,3973849⟩,
  ⟨3702615,3973802⟩,
  ⟨3702564,3973755⟩,
  ⟨3702513,3973708⟩
]

theorem screenA482200Block10080_10112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10080 screenA482200Boundary10112 screenA482200Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10080 screenA482200Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10112_10144 : List CellEndpoint := [
  ⟨3702462,3973661⟩,
  ⟨3702412,3973614⟩,
  ⟨3702361,3973567⟩,
  ⟨3702310,3973520⟩,
  ⟨3702259,3973473⟩,
  ⟨3702208,3973426⟩,
  ⟨3702157,3973379⟩,
  ⟨3702106,3973331⟩,
  ⟨3702055,3973284⟩,
  ⟨3702005,3973237⟩,
  ⟨3701954,3973190⟩,
  ⟨3701903,3973143⟩,
  ⟨3701852,3973096⟩,
  ⟨3701801,3973049⟩,
  ⟨3701750,3973002⟩,
  ⟨3701699,3972955⟩,
  ⟨3701649,3972908⟩,
  ⟨3701598,3972861⟩,
  ⟨3701547,3972814⟩,
  ⟨3701496,3972767⟩,
  ⟨3701445,3972720⟩,
  ⟨3701395,3972673⟩,
  ⟨3701344,3972626⟩,
  ⟨3701293,3972579⟩,
  ⟨3701242,3972532⟩,
  ⟨3701191,3972485⟩,
  ⟨3701141,3972438⟩,
  ⟨3701090,3972391⟩,
  ⟨3701039,3972344⟩,
  ⟨3700988,3972297⟩,
  ⟨3700937,3972250⟩,
  ⟨3700887,3972203⟩
]

theorem screenA482200Block10112_10144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10112 screenA482200Boundary10144 screenA482200Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10112 screenA482200Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10144_10176 : List CellEndpoint := [
  ⟨3700836,3972156⟩,
  ⟨3700785,3972109⟩,
  ⟨3700734,3972062⟩,
  ⟨3700684,3972015⟩,
  ⟨3700633,3971969⟩,
  ⟨3700582,3971922⟩,
  ⟨3700531,3971875⟩,
  ⟨3700481,3971828⟩,
  ⟨3700430,3971781⟩,
  ⟨3700379,3971734⟩,
  ⟨3700328,3971687⟩,
  ⟨3700278,3971640⟩,
  ⟨3700227,3971593⟩,
  ⟨3700176,3971546⟩,
  ⟨3700126,3971499⟩,
  ⟨3700075,3971452⟩,
  ⟨3700024,3971406⟩,
  ⟨3699974,3971359⟩,
  ⟨3699923,3971312⟩,
  ⟨3699872,3971265⟩,
  ⟨3699821,3971218⟩,
  ⟨3699771,3971171⟩,
  ⟨3699720,3971124⟩,
  ⟨3699669,3971077⟩,
  ⟨3699619,3971031⟩,
  ⟨3699568,3970984⟩,
  ⟨3699518,3970937⟩,
  ⟨3699467,3970890⟩,
  ⟨3699416,3970843⟩,
  ⟨3699366,3970796⟩,
  ⟨3699315,3970750⟩,
  ⟨3699264,3970703⟩
]

theorem screenA482200Block10144_10176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10144 screenA482200Boundary10176 screenA482200Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10144 screenA482200Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10176_10208 : List CellEndpoint := [
  ⟨3699214,3970656⟩,
  ⟨3699163,3970609⟩,
  ⟨3699112,3970562⟩,
  ⟨3699062,3970515⟩,
  ⟨3699011,3970469⟩,
  ⟨3698961,3970422⟩,
  ⟨3698910,3970375⟩,
  ⟨3698859,3970328⟩,
  ⟨3698809,3970281⟩,
  ⟨3698758,3970235⟩,
  ⟨3698708,3970188⟩,
  ⟨3698657,3970141⟩,
  ⟨3698606,3970094⟩,
  ⟨3698556,3970048⟩,
  ⟨3698505,3970001⟩,
  ⟨3698455,3969954⟩,
  ⟨3698404,3969907⟩,
  ⟨3698353,3969861⟩,
  ⟨3698303,3969814⟩,
  ⟨3698252,3969767⟩,
  ⟨3698202,3969720⟩,
  ⟨3698151,3969674⟩,
  ⟨3698101,3969627⟩,
  ⟨3698050,3969580⟩,
  ⟨3698000,3969533⟩,
  ⟨3697949,3969487⟩,
  ⟨3697898,3969440⟩,
  ⟨3697848,3969393⟩,
  ⟨3697797,3969347⟩,
  ⟨3697747,3969300⟩,
  ⟨3697696,3969253⟩,
  ⟨3697646,3969206⟩
]

theorem screenA482200Block10176_10208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10176 screenA482200Boundary10208 screenA482200Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10176 screenA482200Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10208_10240 : List CellEndpoint := [
  ⟨3697595,3969160⟩,
  ⟨3697545,3969113⟩,
  ⟨3697494,3969066⟩,
  ⟨3697444,3969020⟩,
  ⟨3697393,3968973⟩,
  ⟨3697343,3968926⟩,
  ⟨3697292,3968880⟩,
  ⟨3697242,3968833⟩,
  ⟨3697191,3968786⟩,
  ⟨3697141,3968740⟩,
  ⟨3697090,3968693⟩,
  ⟨3697040,3968646⟩,
  ⟨3696990,3968600⟩,
  ⟨3696939,3968553⟩,
  ⟨3696889,3968506⟩,
  ⟨3696838,3968460⟩,
  ⟨3696788,3968413⟩,
  ⟨3696737,3968367⟩,
  ⟨3696687,3968320⟩,
  ⟨3696636,3968273⟩,
  ⟨3696586,3968227⟩,
  ⟨3696536,3968180⟩,
  ⟨3696485,3968134⟩,
  ⟨3696435,3968087⟩,
  ⟨3696384,3968040⟩,
  ⟨3696334,3967994⟩,
  ⟨3696283,3967947⟩,
  ⟨3696233,3967901⟩,
  ⟨3696183,3967854⟩,
  ⟨3696132,3967807⟩,
  ⟨3696082,3967761⟩,
  ⟨3696032,3967714⟩
]

theorem screenA482200Block10208_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10208 screenA482200Boundary10240 screenA482200Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10208 screenA482200Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09728_09792 : List CellEndpoint := screenA482200Rows09728_09760++screenA482200Rows09760_09792
theorem screenA482200Block09728_09792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09728 screenA482200Boundary09792 screenA482200Rows09728_09792 :=
  screenA482200Block09728_09760.append screenA482200Block09760_09792

def screenA482200Rows09792_09856 : List CellEndpoint := screenA482200Rows09792_09824++screenA482200Rows09824_09856
theorem screenA482200Block09792_09856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09792 screenA482200Boundary09856 screenA482200Rows09792_09856 :=
  screenA482200Block09792_09824.append screenA482200Block09824_09856

def screenA482200Rows09728_09856 : List CellEndpoint := screenA482200Rows09728_09792++screenA482200Rows09792_09856
theorem screenA482200Block09728_09856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09728 screenA482200Boundary09856 screenA482200Rows09728_09856 :=
  screenA482200Block09728_09792.append screenA482200Block09792_09856

def screenA482200Rows09856_09920 : List CellEndpoint := screenA482200Rows09856_09888++screenA482200Rows09888_09920
theorem screenA482200Block09856_09920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09856 screenA482200Boundary09920 screenA482200Rows09856_09920 :=
  screenA482200Block09856_09888.append screenA482200Block09888_09920

def screenA482200Rows09920_09984 : List CellEndpoint := screenA482200Rows09920_09952++screenA482200Rows09952_09984
theorem screenA482200Block09920_09984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09920 screenA482200Boundary09984 screenA482200Rows09920_09984 :=
  screenA482200Block09920_09952.append screenA482200Block09952_09984

def screenA482200Rows09856_09984 : List CellEndpoint := screenA482200Rows09856_09920++screenA482200Rows09920_09984
theorem screenA482200Block09856_09984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09856 screenA482200Boundary09984 screenA482200Rows09856_09984 :=
  screenA482200Block09856_09920.append screenA482200Block09920_09984

def screenA482200Rows09728_09984 : List CellEndpoint := screenA482200Rows09728_09856++screenA482200Rows09856_09984
theorem screenA482200Block09728_09984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09728 screenA482200Boundary09984 screenA482200Rows09728_09984 :=
  screenA482200Block09728_09856.append screenA482200Block09856_09984

def screenA482200Rows09984_10048 : List CellEndpoint := screenA482200Rows09984_10016++screenA482200Rows10016_10048
theorem screenA482200Block09984_10048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09984 screenA482200Boundary10048 screenA482200Rows09984_10048 :=
  screenA482200Block09984_10016.append screenA482200Block10016_10048

def screenA482200Rows10048_10112 : List CellEndpoint := screenA482200Rows10048_10080++screenA482200Rows10080_10112
theorem screenA482200Block10048_10112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10048 screenA482200Boundary10112 screenA482200Rows10048_10112 :=
  screenA482200Block10048_10080.append screenA482200Block10080_10112

def screenA482200Rows09984_10112 : List CellEndpoint := screenA482200Rows09984_10048++screenA482200Rows10048_10112
theorem screenA482200Block09984_10112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09984 screenA482200Boundary10112 screenA482200Rows09984_10112 :=
  screenA482200Block09984_10048.append screenA482200Block10048_10112

def screenA482200Rows10112_10176 : List CellEndpoint := screenA482200Rows10112_10144++screenA482200Rows10144_10176
theorem screenA482200Block10112_10176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10112 screenA482200Boundary10176 screenA482200Rows10112_10176 :=
  screenA482200Block10112_10144.append screenA482200Block10144_10176

def screenA482200Rows10176_10240 : List CellEndpoint := screenA482200Rows10176_10208++screenA482200Rows10208_10240
theorem screenA482200Block10176_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10176 screenA482200Boundary10240 screenA482200Rows10176_10240 :=
  screenA482200Block10176_10208.append screenA482200Block10208_10240

def screenA482200Rows10112_10240 : List CellEndpoint := screenA482200Rows10112_10176++screenA482200Rows10176_10240
theorem screenA482200Block10112_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10112 screenA482200Boundary10240 screenA482200Rows10112_10240 :=
  screenA482200Block10112_10176.append screenA482200Block10176_10240

def screenA482200Rows09984_10240 : List CellEndpoint := screenA482200Rows09984_10112++screenA482200Rows10112_10240
theorem screenA482200Block09984_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09984 screenA482200Boundary10240 screenA482200Rows09984_10240 :=
  screenA482200Block09984_10112.append screenA482200Block10112_10240

def screenA482200Rows09728_10240 : List CellEndpoint := screenA482200Rows09728_09984++screenA482200Rows09984_10240
theorem screenA482200Block09728_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09728 screenA482200Boundary10240 screenA482200Rows09728_10240 :=
  screenA482200Block09728_09984.append screenA482200Block09984_10240

end V8.RealModel.ScreenGrid
