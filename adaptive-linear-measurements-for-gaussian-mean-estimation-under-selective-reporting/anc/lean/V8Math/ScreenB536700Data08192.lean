import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows08192_08224 : List CellEndpoint := [
  ⟨3837942,4100274⟩,
  ⟨3837882,4100218⟩,
  ⟨3837822,4100161⟩,
  ⟨3837761,4100105⟩,
  ⟨3837701,4100048⟩,
  ⟨3837641,4099992⟩,
  ⟨3837580,4099935⟩,
  ⟨3837520,4099879⟩,
  ⟨3837460,4099822⟩,
  ⟨3837399,4099766⟩,
  ⟨3837339,4099709⟩,
  ⟨3837279,4099653⟩,
  ⟨3837219,4099597⟩,
  ⟨3837158,4099540⟩,
  ⟨3837098,4099484⟩,
  ⟨3837038,4099427⟩,
  ⟨3836977,4099371⟩,
  ⟨3836917,4099315⟩,
  ⟨3836857,4099258⟩,
  ⟨3836797,4099202⟩,
  ⟨3836737,4099145⟩,
  ⟨3836676,4099089⟩,
  ⟨3836616,4099033⟩,
  ⟨3836556,4098976⟩,
  ⟨3836496,4098920⟩,
  ⟨3836435,4098864⟩,
  ⟨3836375,4098807⟩,
  ⟨3836315,4098751⟩,
  ⟨3836255,4098695⟩,
  ⟨3836195,4098638⟩,
  ⟨3836135,4098582⟩,
  ⟨3836074,4098526⟩
]

theorem screenB536700Block08192_08224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary08224 screenB536700Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8192 screenB536700Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08224_08256 : List CellEndpoint := [
  ⟨3836014,4098469⟩,
  ⟨3835954,4098413⟩,
  ⟨3835894,4098357⟩,
  ⟨3835834,4098300⟩,
  ⟨3835774,4098244⟩,
  ⟨3835714,4098188⟩,
  ⟨3835653,4098132⟩,
  ⟨3835593,4098075⟩,
  ⟨3835533,4098019⟩,
  ⟨3835473,4097963⟩,
  ⟨3835413,4097907⟩,
  ⟨3835353,4097850⟩,
  ⟨3835293,4097794⟩,
  ⟨3835233,4097738⟩,
  ⟨3835173,4097682⟩,
  ⟨3835113,4097626⟩,
  ⟨3835053,4097569⟩,
  ⟨3834993,4097513⟩,
  ⟨3834933,4097457⟩,
  ⟨3834873,4097401⟩,
  ⟨3834812,4097345⟩,
  ⟨3834752,4097288⟩,
  ⟨3834692,4097232⟩,
  ⟨3834632,4097176⟩,
  ⟨3834572,4097120⟩,
  ⟨3834512,4097064⟩,
  ⟨3834452,4097008⟩,
  ⟨3834392,4096951⟩,
  ⟨3834333,4096895⟩,
  ⟨3834273,4096839⟩,
  ⟨3834213,4096783⟩,
  ⟨3834153,4096727⟩
]

theorem screenB536700Block08224_08256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08224 screenB536700Boundary08256 screenB536700Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8224 screenB536700Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08256_08288 : List CellEndpoint := [
  ⟨3834093,4096671⟩,
  ⟨3834033,4096615⟩,
  ⟨3833973,4096559⟩,
  ⟨3833913,4096503⟩,
  ⟨3833853,4096446⟩,
  ⟨3833793,4096390⟩,
  ⟨3833733,4096334⟩,
  ⟨3833673,4096278⟩,
  ⟨3833613,4096222⟩,
  ⟨3833553,4096166⟩,
  ⟨3833494,4096110⟩,
  ⟨3833434,4096054⟩,
  ⟨3833374,4095998⟩,
  ⟨3833314,4095942⟩,
  ⟨3833254,4095886⟩,
  ⟨3833194,4095830⟩,
  ⟨3833134,4095774⟩,
  ⟨3833075,4095718⟩,
  ⟨3833015,4095662⟩,
  ⟨3832955,4095606⟩,
  ⟨3832895,4095550⟩,
  ⟨3832835,4095494⟩,
  ⟨3832775,4095438⟩,
  ⟨3832716,4095382⟩,
  ⟨3832656,4095326⟩,
  ⟨3832596,4095270⟩,
  ⟨3832536,4095214⟩,
  ⟨3832476,4095158⟩,
  ⟨3832417,4095102⟩,
  ⟨3832357,4095046⟩,
  ⟨3832297,4094990⟩,
  ⟨3832237,4094935⟩
]

theorem screenB536700Block08256_08288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08256 screenB536700Boundary08288 screenB536700Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8256 screenB536700Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08288_08320 : List CellEndpoint := [
  ⟨3832178,4094879⟩,
  ⟨3832118,4094823⟩,
  ⟨3832058,4094767⟩,
  ⟨3831998,4094711⟩,
  ⟨3831939,4094655⟩,
  ⟨3831879,4094599⟩,
  ⟨3831819,4094543⟩,
  ⟨3831760,4094487⟩,
  ⟨3831700,4094432⟩,
  ⟨3831640,4094376⟩,
  ⟨3831580,4094320⟩,
  ⟨3831521,4094264⟩,
  ⟨3831461,4094208⟩,
  ⟨3831401,4094152⟩,
  ⟨3831342,4094097⟩,
  ⟨3831282,4094041⟩,
  ⟨3831222,4093985⟩,
  ⟨3831163,4093929⟩,
  ⟨3831103,4093873⟩,
  ⟨3831044,4093817⟩,
  ⟨3830984,4093762⟩,
  ⟨3830924,4093706⟩,
  ⟨3830865,4093650⟩,
  ⟨3830805,4093594⟩,
  ⟨3830745,4093539⟩,
  ⟨3830686,4093483⟩,
  ⟨3830626,4093427⟩,
  ⟨3830567,4093371⟩,
  ⟨3830507,4093316⟩,
  ⟨3830447,4093260⟩,
  ⟨3830388,4093204⟩,
  ⟨3830328,4093148⟩
]

theorem screenB536700Block08288_08320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08288 screenB536700Boundary08320 screenB536700Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8288 screenB536700Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08320_08352 : List CellEndpoint := [
  ⟨3830269,4093093⟩,
  ⟨3830209,4093037⟩,
  ⟨3830150,4092981⟩,
  ⟨3830090,4092926⟩,
  ⟨3830030,4092870⟩,
  ⟨3829971,4092814⟩,
  ⟨3829911,4092758⟩,
  ⟨3829852,4092703⟩,
  ⟨3829792,4092647⟩,
  ⟨3829733,4092591⟩,
  ⟨3829673,4092536⟩,
  ⟨3829614,4092480⟩,
  ⟨3829554,4092424⟩,
  ⟨3829495,4092369⟩,
  ⟨3829435,4092313⟩,
  ⟨3829376,4092258⟩,
  ⟨3829316,4092202⟩,
  ⟨3829257,4092146⟩,
  ⟨3829198,4092091⟩,
  ⟨3829138,4092035⟩,
  ⟨3829079,4091980⟩,
  ⟨3829019,4091924⟩,
  ⟨3828960,4091868⟩,
  ⟨3828900,4091813⟩,
  ⟨3828841,4091757⟩,
  ⟨3828781,4091702⟩,
  ⟨3828722,4091646⟩,
  ⟨3828663,4091590⟩,
  ⟨3828603,4091535⟩,
  ⟨3828544,4091479⟩,
  ⟨3828485,4091424⟩,
  ⟨3828425,4091368⟩
]

theorem screenB536700Block08320_08352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08320 screenB536700Boundary08352 screenB536700Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8320 screenB536700Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08352_08384 : List CellEndpoint := [
  ⟨3828366,4091313⟩,
  ⟨3828306,4091257⟩,
  ⟨3828247,4091202⟩,
  ⟨3828188,4091146⟩,
  ⟨3828128,4091091⟩,
  ⟨3828069,4091035⟩,
  ⟨3828010,4090980⟩,
  ⟨3827950,4090924⟩,
  ⟨3827891,4090869⟩,
  ⟨3827832,4090813⟩,
  ⟨3827772,4090758⟩,
  ⟨3827713,4090702⟩,
  ⟨3827654,4090647⟩,
  ⟨3827595,4090591⟩,
  ⟨3827535,4090536⟩,
  ⟨3827476,4090481⟩,
  ⟨3827417,4090425⟩,
  ⟨3827357,4090370⟩,
  ⟨3827298,4090314⟩,
  ⟨3827239,4090259⟩,
  ⟨3827180,4090203⟩,
  ⟨3827120,4090148⟩,
  ⟨3827061,4090093⟩,
  ⟨3827002,4090037⟩,
  ⟨3826943,4089982⟩,
  ⟨3826884,4089927⟩,
  ⟨3826824,4089871⟩,
  ⟨3826765,4089816⟩,
  ⟨3826706,4089760⟩,
  ⟨3826647,4089705⟩,
  ⟨3826588,4089650⟩,
  ⟨3826528,4089594⟩
]

theorem screenB536700Block08352_08384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08352 screenB536700Boundary08384 screenB536700Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8352 screenB536700Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08384_08416 : List CellEndpoint := [
  ⟨3826469,4089539⟩,
  ⟨3826410,4089484⟩,
  ⟨3826351,4089428⟩,
  ⟨3826292,4089373⟩,
  ⟨3826233,4089318⟩,
  ⟨3826173,4089262⟩,
  ⟨3826114,4089207⟩,
  ⟨3826055,4089152⟩,
  ⟨3825996,4089097⟩,
  ⟨3825937,4089041⟩,
  ⟨3825878,4088986⟩,
  ⟨3825819,4088931⟩,
  ⟨3825760,4088875⟩,
  ⟨3825701,4088820⟩,
  ⟨3825641,4088765⟩,
  ⟨3825582,4088710⟩,
  ⟨3825523,4088654⟩,
  ⟨3825464,4088599⟩,
  ⟨3825405,4088544⟩,
  ⟨3825346,4088489⟩,
  ⟨3825287,4088434⟩,
  ⟨3825228,4088378⟩,
  ⟨3825169,4088323⟩,
  ⟨3825110,4088268⟩,
  ⟨3825051,4088213⟩,
  ⟨3824992,4088158⟩,
  ⟨3824933,4088102⟩,
  ⟨3824874,4088047⟩,
  ⟨3824815,4087992⟩,
  ⟨3824756,4087937⟩,
  ⟨3824697,4087882⟩,
  ⟨3824638,4087826⟩
]

theorem screenB536700Block08384_08416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08384 screenB536700Boundary08416 screenB536700Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8384 screenB536700Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08416_08448 : List CellEndpoint := [
  ⟨3824579,4087771⟩,
  ⟨3824520,4087716⟩,
  ⟨3824461,4087661⟩,
  ⟨3824402,4087606⟩,
  ⟨3824343,4087551⟩,
  ⟨3824284,4087496⟩,
  ⟨3824225,4087441⟩,
  ⟨3824166,4087385⟩,
  ⟨3824107,4087330⟩,
  ⟨3824048,4087275⟩,
  ⟨3823989,4087220⟩,
  ⟨3823930,4087165⟩,
  ⟨3823871,4087110⟩,
  ⟨3823813,4087055⟩,
  ⟨3823754,4087000⟩,
  ⟨3823695,4086945⟩,
  ⟨3823636,4086890⟩,
  ⟨3823577,4086835⟩,
  ⟨3823518,4086780⟩,
  ⟨3823459,4086725⟩,
  ⟨3823400,4086670⟩,
  ⟨3823341,4086615⟩,
  ⟨3823283,4086560⟩,
  ⟨3823224,4086505⟩,
  ⟨3823165,4086450⟩,
  ⟨3823106,4086395⟩,
  ⟨3823047,4086340⟩,
  ⟨3822988,4086285⟩,
  ⟨3822930,4086230⟩,
  ⟨3822871,4086175⟩,
  ⟨3822812,4086120⟩,
  ⟨3822753,4086065⟩
]

theorem screenB536700Block08416_08448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08416 screenB536700Boundary08448 screenB536700Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8416 screenB536700Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08448_08480 : List CellEndpoint := [
  ⟨3822694,4086010⟩,
  ⟨3822636,4085955⟩,
  ⟨3822577,4085900⟩,
  ⟨3822518,4085845⟩,
  ⟨3822459,4085790⟩,
  ⟨3822400,4085735⟩,
  ⟨3822342,4085680⟩,
  ⟨3822283,4085625⟩,
  ⟨3822224,4085570⟩,
  ⟨3822165,4085515⟩,
  ⟨3822107,4085460⟩,
  ⟨3822048,4085405⟩,
  ⟨3821989,4085351⟩,
  ⟨3821930,4085296⟩,
  ⟨3821872,4085241⟩,
  ⟨3821813,4085186⟩,
  ⟨3821754,4085131⟩,
  ⟨3821696,4085076⟩,
  ⟨3821637,4085021⟩,
  ⟨3821578,4084967⟩,
  ⟨3821520,4084912⟩,
  ⟨3821461,4084857⟩,
  ⟨3821402,4084802⟩,
  ⟨3821344,4084747⟩,
  ⟨3821285,4084692⟩,
  ⟨3821226,4084638⟩,
  ⟨3821168,4084583⟩,
  ⟨3821109,4084528⟩,
  ⟨3821050,4084473⟩,
  ⟨3820992,4084418⟩,
  ⟨3820933,4084364⟩,
  ⟨3820874,4084309⟩
]

theorem screenB536700Block08448_08480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08448 screenB536700Boundary08480 screenB536700Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8448 screenB536700Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08480_08512 : List CellEndpoint := [
  ⟨3820816,4084254⟩,
  ⟨3820757,4084199⟩,
  ⟨3820699,4084144⟩,
  ⟨3820640,4084090⟩,
  ⟨3820581,4084035⟩,
  ⟨3820523,4083980⟩,
  ⟨3820464,4083925⟩,
  ⟨3820406,4083871⟩,
  ⟨3820347,4083816⟩,
  ⟨3820289,4083761⟩,
  ⟨3820230,4083707⟩,
  ⟨3820172,4083652⟩,
  ⟨3820113,4083597⟩,
  ⟨3820054,4083542⟩,
  ⟨3819996,4083488⟩,
  ⟨3819937,4083433⟩,
  ⟨3819879,4083378⟩,
  ⟨3819820,4083324⟩,
  ⟨3819762,4083269⟩,
  ⟨3819703,4083214⟩,
  ⟨3819645,4083160⟩,
  ⟨3819586,4083105⟩,
  ⟨3819528,4083050⟩,
  ⟨3819469,4082996⟩,
  ⟨3819411,4082941⟩,
  ⟨3819353,4082886⟩,
  ⟨3819294,4082832⟩,
  ⟨3819236,4082777⟩,
  ⟨3819177,4082723⟩,
  ⟨3819119,4082668⟩,
  ⟨3819060,4082613⟩,
  ⟨3819002,4082559⟩
]

theorem screenB536700Block08480_08512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08480 screenB536700Boundary08512 screenB536700Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8480 screenB536700Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08512_08544 : List CellEndpoint := [
  ⟨3818943,4082504⟩,
  ⟨3818885,4082450⟩,
  ⟨3818827,4082395⟩,
  ⟨3818768,4082341⟩,
  ⟨3818710,4082286⟩,
  ⟨3818651,4082231⟩,
  ⟨3818593,4082177⟩,
  ⟨3818535,4082122⟩,
  ⟨3818476,4082068⟩,
  ⟨3818418,4082013⟩,
  ⟨3818360,4081959⟩,
  ⟨3818301,4081904⟩,
  ⟨3818243,4081850⟩,
  ⟨3818184,4081795⟩,
  ⟨3818126,4081741⟩,
  ⟨3818068,4081686⟩,
  ⟨3818009,4081632⟩,
  ⟨3817951,4081577⟩,
  ⟨3817893,4081523⟩,
  ⟨3817835,4081468⟩,
  ⟨3817776,4081414⟩,
  ⟨3817718,4081359⟩,
  ⟨3817660,4081305⟩,
  ⟨3817601,4081250⟩,
  ⟨3817543,4081196⟩,
  ⟨3817485,4081141⟩,
  ⟨3817426,4081087⟩,
  ⟨3817368,4081032⟩,
  ⟨3817310,4080978⟩,
  ⟨3817252,4080924⟩,
  ⟨3817193,4080869⟩,
  ⟨3817135,4080815⟩
]

theorem screenB536700Block08512_08544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08512 screenB536700Boundary08544 screenB536700Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8512 screenB536700Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08544_08576 : List CellEndpoint := [
  ⟨3817077,4080760⟩,
  ⟨3817019,4080706⟩,
  ⟨3816960,4080652⟩,
  ⟨3816902,4080597⟩,
  ⟨3816844,4080543⟩,
  ⟨3816786,4080488⟩,
  ⟨3816728,4080434⟩,
  ⟨3816669,4080380⟩,
  ⟨3816611,4080325⟩,
  ⟨3816553,4080271⟩,
  ⟨3816495,4080217⟩,
  ⟨3816437,4080162⟩,
  ⟨3816378,4080108⟩,
  ⟨3816320,4080054⟩,
  ⟨3816262,4079999⟩,
  ⟨3816204,4079945⟩,
  ⟨3816146,4079891⟩,
  ⟨3816088,4079836⟩,
  ⟨3816030,4079782⟩,
  ⟨3815971,4079728⟩,
  ⟨3815913,4079673⟩,
  ⟨3815855,4079619⟩,
  ⟨3815797,4079565⟩,
  ⟨3815739,4079511⟩,
  ⟨3815681,4079456⟩,
  ⟨3815623,4079402⟩,
  ⟨3815565,4079348⟩,
  ⟨3815507,4079294⟩,
  ⟨3815449,4079239⟩,
  ⟨3815390,4079185⟩,
  ⟨3815332,4079131⟩,
  ⟨3815274,4079077⟩
]

theorem screenB536700Block08544_08576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08544 screenB536700Boundary08576 screenB536700Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8544 screenB536700Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08576_08608 : List CellEndpoint := [
  ⟨3815216,4079022⟩,
  ⟨3815158,4078968⟩,
  ⟨3815100,4078914⟩,
  ⟨3815042,4078860⟩,
  ⟨3814984,4078806⟩,
  ⟨3814926,4078751⟩,
  ⟨3814868,4078697⟩,
  ⟨3814810,4078643⟩,
  ⟨3814752,4078589⟩,
  ⟨3814694,4078535⟩,
  ⟨3814636,4078480⟩,
  ⟨3814578,4078426⟩,
  ⟨3814520,4078372⟩,
  ⟨3814462,4078318⟩,
  ⟨3814404,4078264⟩,
  ⟨3814346,4078210⟩,
  ⟨3814288,4078156⟩,
  ⟨3814230,4078101⟩,
  ⟨3814172,4078047⟩,
  ⟨3814114,4077993⟩,
  ⟨3814056,4077939⟩,
  ⟨3813998,4077885⟩,
  ⟨3813940,4077831⟩,
  ⟨3813883,4077777⟩,
  ⟨3813825,4077723⟩,
  ⟨3813767,4077669⟩,
  ⟨3813709,4077614⟩,
  ⟨3813651,4077560⟩,
  ⟨3813593,4077506⟩,
  ⟨3813535,4077452⟩,
  ⟨3813477,4077398⟩,
  ⟨3813419,4077344⟩
]

theorem screenB536700Block08576_08608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08576 screenB536700Boundary08608 screenB536700Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8576 screenB536700Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08608_08640 : List CellEndpoint := [
  ⟨3813361,4077290⟩,
  ⟨3813304,4077236⟩,
  ⟨3813246,4077182⟩,
  ⟨3813188,4077128⟩,
  ⟨3813130,4077074⟩,
  ⟨3813072,4077020⟩,
  ⟨3813014,4076966⟩,
  ⟨3812956,4076912⟩,
  ⟨3812899,4076858⟩,
  ⟨3812841,4076804⟩,
  ⟨3812783,4076750⟩,
  ⟨3812725,4076696⟩,
  ⟨3812667,4076642⟩,
  ⟨3812610,4076588⟩,
  ⟨3812552,4076534⟩,
  ⟨3812494,4076480⟩,
  ⟨3812436,4076426⟩,
  ⟨3812378,4076372⟩,
  ⟨3812321,4076318⟩,
  ⟨3812263,4076264⟩,
  ⟨3812205,4076210⟩,
  ⟨3812147,4076157⟩,
  ⟨3812090,4076103⟩,
  ⟨3812032,4076049⟩,
  ⟨3811974,4075995⟩,
  ⟨3811916,4075941⟩,
  ⟨3811859,4075887⟩,
  ⟨3811801,4075833⟩,
  ⟨3811743,4075779⟩,
  ⟨3811685,4075725⟩,
  ⟨3811628,4075671⟩,
  ⟨3811570,4075618⟩
]

theorem screenB536700Block08608_08640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08608 screenB536700Boundary08640 screenB536700Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8608 screenB536700Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08640_08672 : List CellEndpoint := [
  ⟨3811512,4075564⟩,
  ⟨3811455,4075510⟩,
  ⟨3811397,4075456⟩,
  ⟨3811339,4075402⟩,
  ⟨3811282,4075348⟩,
  ⟨3811224,4075294⟩,
  ⟨3811166,4075241⟩,
  ⟨3811109,4075187⟩,
  ⟨3811051,4075133⟩,
  ⟨3810993,4075079⟩,
  ⟨3810936,4075025⟩,
  ⟨3810878,4074972⟩,
  ⟨3810820,4074918⟩,
  ⟨3810763,4074864⟩,
  ⟨3810705,4074810⟩,
  ⟨3810648,4074756⟩,
  ⟨3810590,4074703⟩,
  ⟨3810532,4074649⟩,
  ⟨3810475,4074595⟩,
  ⟨3810417,4074541⟩,
  ⟨3810360,4074488⟩,
  ⟨3810302,4074434⟩,
  ⟨3810244,4074380⟩,
  ⟨3810187,4074326⟩,
  ⟨3810129,4074273⟩,
  ⟨3810072,4074219⟩,
  ⟨3810014,4074165⟩,
  ⟨3809957,4074111⟩,
  ⟨3809899,4074058⟩,
  ⟨3809842,4074004⟩,
  ⟨3809784,4073950⟩,
  ⟨3809727,4073897⟩
]

theorem screenB536700Block08640_08672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08640 screenB536700Boundary08672 screenB536700Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8640 screenB536700Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08672_08704 : List CellEndpoint := [
  ⟨3809669,4073843⟩,
  ⟨3809612,4073789⟩,
  ⟨3809554,4073736⟩,
  ⟨3809497,4073682⟩,
  ⟨3809439,4073628⟩,
  ⟨3809382,4073575⟩,
  ⟨3809324,4073521⟩,
  ⟨3809267,4073467⟩,
  ⟨3809209,4073414⟩,
  ⟨3809152,4073360⟩,
  ⟨3809094,4073306⟩,
  ⟨3809037,4073253⟩,
  ⟨3808979,4073199⟩,
  ⟨3808922,4073146⟩,
  ⟨3808864,4073092⟩,
  ⟨3808807,4073038⟩,
  ⟨3808750,4072985⟩,
  ⟨3808692,4072931⟩,
  ⟨3808635,4072878⟩,
  ⟨3808577,4072824⟩,
  ⟨3808520,4072770⟩,
  ⟨3808463,4072717⟩,
  ⟨3808405,4072663⟩,
  ⟨3808348,4072610⟩,
  ⟨3808290,4072556⟩,
  ⟨3808233,4072503⟩,
  ⟨3808176,4072449⟩,
  ⟨3808118,4072396⟩,
  ⟨3808061,4072342⟩,
  ⟨3808004,4072288⟩,
  ⟨3807946,4072235⟩,
  ⟨3807889,4072181⟩
]

theorem screenB536700Block08672_08704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08672 screenB536700Boundary08704 screenB536700Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8672 screenB536700Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08704_08736 : List CellEndpoint := [
  ⟨3807832,4072128⟩,
  ⟨3807774,4072074⟩,
  ⟨3807717,4072021⟩,
  ⟨3807660,4071967⟩,
  ⟨3807602,4071914⟩,
  ⟨3807545,4071860⟩,
  ⟨3807488,4071807⟩,
  ⟨3807430,4071754⟩,
  ⟨3807373,4071700⟩,
  ⟨3807316,4071647⟩,
  ⟨3807258,4071593⟩,
  ⟨3807201,4071540⟩,
  ⟨3807144,4071486⟩,
  ⟨3807087,4071433⟩,
  ⟨3807029,4071379⟩,
  ⟨3806972,4071326⟩,
  ⟨3806915,4071273⟩,
  ⟨3806858,4071219⟩,
  ⟨3806800,4071166⟩,
  ⟨3806743,4071112⟩,
  ⟨3806686,4071059⟩,
  ⟨3806629,4071006⟩,
  ⟨3806571,4070952⟩,
  ⟨3806514,4070899⟩,
  ⟨3806457,4070845⟩,
  ⟨3806400,4070792⟩,
  ⟨3806343,4070739⟩,
  ⟨3806285,4070685⟩,
  ⟨3806228,4070632⟩,
  ⟨3806171,4070579⟩,
  ⟨3806114,4070525⟩,
  ⟨3806057,4070472⟩
]

theorem screenB536700Block08704_08736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08704 screenB536700Boundary08736 screenB536700Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8704 screenB536700Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08736_08768 : List CellEndpoint := [
  ⟨3806000,4070419⟩,
  ⟨3805942,4070365⟩,
  ⟨3805885,4070312⟩,
  ⟨3805828,4070259⟩,
  ⟨3805771,4070205⟩,
  ⟨3805714,4070152⟩,
  ⟨3805657,4070099⟩,
  ⟨3805600,4070045⟩,
  ⟨3805542,4069992⟩,
  ⟨3805485,4069939⟩,
  ⟨3805428,4069886⟩,
  ⟨3805371,4069832⟩,
  ⟨3805314,4069779⟩,
  ⟨3805257,4069726⟩,
  ⟨3805200,4069672⟩,
  ⟨3805143,4069619⟩,
  ⟨3805086,4069566⟩,
  ⟨3805029,4069513⟩,
  ⟨3804972,4069459⟩,
  ⟨3804914,4069406⟩,
  ⟨3804857,4069353⟩,
  ⟨3804800,4069300⟩,
  ⟨3804743,4069247⟩,
  ⟨3804686,4069193⟩,
  ⟨3804629,4069140⟩,
  ⟨3804572,4069087⟩,
  ⟨3804515,4069034⟩,
  ⟨3804458,4068981⟩,
  ⟨3804401,4068927⟩,
  ⟨3804344,4068874⟩,
  ⟨3804287,4068821⟩,
  ⟨3804230,4068768⟩
]

theorem screenB536700Block08736_08768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08736 screenB536700Boundary08768 screenB536700Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8736 screenB536700Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08768_08800 : List CellEndpoint := [
  ⟨3804173,4068715⟩,
  ⟨3804116,4068662⟩,
  ⟨3804059,4068608⟩,
  ⟨3804002,4068555⟩,
  ⟨3803945,4068502⟩,
  ⟨3803888,4068449⟩,
  ⟨3803831,4068396⟩,
  ⟨3803774,4068343⟩,
  ⟨3803717,4068290⟩,
  ⟨3803661,4068237⟩,
  ⟨3803604,4068183⟩,
  ⟨3803547,4068130⟩,
  ⟨3803490,4068077⟩,
  ⟨3803433,4068024⟩,
  ⟨3803376,4067971⟩,
  ⟨3803319,4067918⟩,
  ⟨3803262,4067865⟩,
  ⟨3803205,4067812⟩,
  ⟨3803148,4067759⟩,
  ⟨3803091,4067706⟩,
  ⟨3803035,4067653⟩,
  ⟨3802978,4067600⟩,
  ⟨3802921,4067547⟩,
  ⟨3802864,4067494⟩,
  ⟨3802807,4067441⟩,
  ⟨3802750,4067388⟩,
  ⟨3802693,4067335⟩,
  ⟨3802637,4067282⟩,
  ⟨3802580,4067228⟩,
  ⟨3802523,4067175⟩,
  ⟨3802466,4067123⟩,
  ⟨3802409,4067070⟩
]

theorem screenB536700Block08768_08800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08768 screenB536700Boundary08800 screenB536700Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8768 screenB536700Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08800_08832 : List CellEndpoint := [
  ⟨3802352,4067017⟩,
  ⟨3802296,4066964⟩,
  ⟨3802239,4066911⟩,
  ⟨3802182,4066858⟩,
  ⟨3802125,4066805⟩,
  ⟨3802069,4066752⟩,
  ⟨3802012,4066699⟩,
  ⟨3801955,4066646⟩,
  ⟨3801898,4066593⟩,
  ⟨3801841,4066540⟩,
  ⟨3801785,4066487⟩,
  ⟨3801728,4066434⟩,
  ⟨3801671,4066381⟩,
  ⟨3801614,4066328⟩,
  ⟨3801558,4066275⟩,
  ⟨3801501,4066222⟩,
  ⟨3801444,4066169⟩,
  ⟨3801388,4066117⟩,
  ⟨3801331,4066064⟩,
  ⟨3801274,4066011⟩,
  ⟨3801217,4065958⟩,
  ⟨3801161,4065905⟩,
  ⟨3801104,4065852⟩,
  ⟨3801047,4065799⟩,
  ⟨3800991,4065746⟩,
  ⟨3800934,4065694⟩,
  ⟨3800877,4065641⟩,
  ⟨3800821,4065588⟩,
  ⟨3800764,4065535⟩,
  ⟨3800707,4065482⟩,
  ⟨3800651,4065429⟩,
  ⟨3800594,4065377⟩
]

theorem screenB536700Block08800_08832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08800 screenB536700Boundary08832 screenB536700Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8800 screenB536700Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08832_08864 : List CellEndpoint := [
  ⟨3800537,4065324⟩,
  ⟨3800481,4065271⟩,
  ⟨3800424,4065218⟩,
  ⟨3800367,4065165⟩,
  ⟨3800311,4065113⟩,
  ⟨3800254,4065060⟩,
  ⟨3800197,4065007⟩,
  ⟨3800141,4064954⟩,
  ⟨3800084,4064902⟩,
  ⟨3800028,4064849⟩,
  ⟨3799971,4064796⟩,
  ⟨3799915,4064743⟩,
  ⟨3799858,4064690⟩,
  ⟨3799801,4064638⟩,
  ⟨3799745,4064585⟩,
  ⟨3799688,4064532⟩,
  ⟨3799632,4064480⟩,
  ⟨3799575,4064427⟩,
  ⟨3799519,4064374⟩,
  ⟨3799462,4064321⟩,
  ⟨3799406,4064269⟩,
  ⟨3799349,4064216⟩,
  ⟨3799292,4064163⟩,
  ⟨3799236,4064111⟩,
  ⟨3799179,4064058⟩,
  ⟨3799123,4064005⟩,
  ⟨3799066,4063953⟩,
  ⟨3799010,4063900⟩,
  ⟨3798953,4063847⟩,
  ⟨3798897,4063795⟩,
  ⟨3798840,4063742⟩,
  ⟨3798784,4063689⟩
]

theorem screenB536700Block08832_08864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08832 screenB536700Boundary08864 screenB536700Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8832 screenB536700Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08864_08896 : List CellEndpoint := [
  ⟨3798728,4063637⟩,
  ⟨3798671,4063584⟩,
  ⟨3798615,4063531⟩,
  ⟨3798558,4063479⟩,
  ⟨3798502,4063426⟩,
  ⟨3798445,4063373⟩,
  ⟨3798389,4063321⟩,
  ⟨3798332,4063268⟩,
  ⟨3798276,4063216⟩,
  ⟨3798220,4063163⟩,
  ⟨3798163,4063110⟩,
  ⟨3798107,4063058⟩,
  ⟨3798050,4063005⟩,
  ⟨3797994,4062953⟩,
  ⟨3797937,4062900⟩,
  ⟨3797881,4062848⟩,
  ⟨3797825,4062795⟩,
  ⟨3797768,4062742⟩,
  ⟨3797712,4062690⟩,
  ⟨3797656,4062637⟩,
  ⟨3797599,4062585⟩,
  ⟨3797543,4062532⟩,
  ⟨3797486,4062480⟩,
  ⟨3797430,4062427⟩,
  ⟨3797374,4062375⟩,
  ⟨3797317,4062322⟩,
  ⟨3797261,4062270⟩,
  ⟨3797205,4062217⟩,
  ⟨3797148,4062165⟩,
  ⟨3797092,4062112⟩,
  ⟨3797036,4062060⟩,
  ⟨3796979,4062007⟩
]

theorem screenB536700Block08864_08896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08864 screenB536700Boundary08896 screenB536700Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8864 screenB536700Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08896_08928 : List CellEndpoint := [
  ⟨3796923,4061955⟩,
  ⟨3796867,4061902⟩,
  ⟨3796811,4061850⟩,
  ⟨3796754,4061797⟩,
  ⟨3796698,4061745⟩,
  ⟨3796642,4061693⟩,
  ⟨3796585,4061640⟩,
  ⟨3796529,4061588⟩,
  ⟨3796473,4061535⟩,
  ⟨3796417,4061483⟩,
  ⟨3796360,4061430⟩,
  ⟨3796304,4061378⟩,
  ⟨3796248,4061326⟩,
  ⟨3796192,4061273⟩,
  ⟨3796136,4061221⟩,
  ⟨3796079,4061168⟩,
  ⟨3796023,4061116⟩,
  ⟨3795967,4061064⟩,
  ⟨3795911,4061011⟩,
  ⟨3795854,4060959⟩,
  ⟨3795798,4060906⟩,
  ⟨3795742,4060854⟩,
  ⟨3795686,4060802⟩,
  ⟨3795630,4060749⟩,
  ⟨3795574,4060697⟩,
  ⟨3795517,4060645⟩,
  ⟨3795461,4060592⟩,
  ⟨3795405,4060540⟩,
  ⟨3795349,4060488⟩,
  ⟨3795293,4060435⟩,
  ⟨3795237,4060383⟩,
  ⟨3795181,4060331⟩
]

theorem screenB536700Block08896_08928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08896 screenB536700Boundary08928 screenB536700Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8896 screenB536700Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08928_08960 : List CellEndpoint := [
  ⟨3795124,4060278⟩,
  ⟨3795068,4060226⟩,
  ⟨3795012,4060174⟩,
  ⟨3794956,4060122⟩,
  ⟨3794900,4060069⟩,
  ⟨3794844,4060017⟩,
  ⟨3794788,4059965⟩,
  ⟨3794732,4059913⟩,
  ⟨3794676,4059860⟩,
  ⟨3794619,4059808⟩,
  ⟨3794563,4059756⟩,
  ⟨3794507,4059703⟩,
  ⟨3794451,4059651⟩,
  ⟨3794395,4059599⟩,
  ⟨3794339,4059547⟩,
  ⟨3794283,4059495⟩,
  ⟨3794227,4059442⟩,
  ⟨3794171,4059390⟩,
  ⟨3794115,4059338⟩,
  ⟨3794059,4059286⟩,
  ⟨3794003,4059233⟩,
  ⟨3793947,4059181⟩,
  ⟨3793891,4059129⟩,
  ⟨3793835,4059077⟩,
  ⟨3793779,4059025⟩,
  ⟨3793723,4058973⟩,
  ⟨3793667,4058920⟩,
  ⟨3793611,4058868⟩,
  ⟨3793555,4058816⟩,
  ⟨3793499,4058764⟩,
  ⟨3793443,4058712⟩,
  ⟨3793387,4058660⟩
]

theorem screenB536700Block08928_08960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08928 screenB536700Boundary08960 screenB536700Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8928 screenB536700Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08960_08992 : List CellEndpoint := [
  ⟨3793331,4058608⟩,
  ⟨3793275,4058555⟩,
  ⟨3793219,4058503⟩,
  ⟨3793163,4058451⟩,
  ⟨3793107,4058399⟩,
  ⟨3793051,4058347⟩,
  ⟨3792995,4058295⟩,
  ⟨3792939,4058243⟩,
  ⟨3792883,4058191⟩,
  ⟨3792827,4058139⟩,
  ⟨3792771,4058086⟩,
  ⟨3792716,4058034⟩,
  ⟨3792660,4057982⟩,
  ⟨3792604,4057930⟩,
  ⟨3792548,4057878⟩,
  ⟨3792492,4057826⟩,
  ⟨3792436,4057774⟩,
  ⟨3792380,4057722⟩,
  ⟨3792324,4057670⟩,
  ⟨3792268,4057618⟩,
  ⟨3792213,4057566⟩,
  ⟨3792157,4057514⟩,
  ⟨3792101,4057462⟩,
  ⟨3792045,4057410⟩,
  ⟨3791989,4057358⟩,
  ⟨3791933,4057306⟩,
  ⟨3791878,4057254⟩,
  ⟨3791822,4057202⟩,
  ⟨3791766,4057150⟩,
  ⟨3791710,4057098⟩,
  ⟨3791654,4057046⟩,
  ⟨3791598,4056994⟩
]

theorem screenB536700Block08960_08992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08960 screenB536700Boundary08992 screenB536700Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8960 screenB536700Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08992_09024 : List CellEndpoint := [
  ⟨3791543,4056942⟩,
  ⟨3791487,4056890⟩,
  ⟨3791431,4056838⟩,
  ⟨3791375,4056786⟩,
  ⟨3791320,4056734⟩,
  ⟨3791264,4056682⟩,
  ⟨3791208,4056630⟩,
  ⟨3791152,4056578⟩,
  ⟨3791096,4056526⟩,
  ⟨3791041,4056474⟩,
  ⟨3790985,4056422⟩,
  ⟨3790929,4056371⟩,
  ⟨3790873,4056319⟩,
  ⟨3790818,4056267⟩,
  ⟨3790762,4056215⟩,
  ⟨3790706,4056163⟩,
  ⟨3790651,4056111⟩,
  ⟨3790595,4056059⟩,
  ⟨3790539,4056007⟩,
  ⟨3790483,4055955⟩,
  ⟨3790428,4055904⟩,
  ⟨3790372,4055852⟩,
  ⟨3790316,4055800⟩,
  ⟨3790261,4055748⟩,
  ⟨3790205,4055696⟩,
  ⟨3790149,4055644⟩,
  ⟨3790094,4055592⟩,
  ⟨3790038,4055541⟩,
  ⟨3789982,4055489⟩,
  ⟨3789927,4055437⟩,
  ⟨3789871,4055385⟩,
  ⟨3789815,4055333⟩
]

theorem screenB536700Block08992_09024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08992 screenB536700Boundary09024 screenB536700Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8992 screenB536700Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09024_09056 : List CellEndpoint := [
  ⟨3789760,4055282⟩,
  ⟨3789704,4055230⟩,
  ⟨3789649,4055178⟩,
  ⟨3789593,4055126⟩,
  ⟨3789537,4055074⟩,
  ⟨3789482,4055023⟩,
  ⟨3789426,4054971⟩,
  ⟨3789371,4054919⟩,
  ⟨3789315,4054867⟩,
  ⟨3789259,4054816⟩,
  ⟨3789204,4054764⟩,
  ⟨3789148,4054712⟩,
  ⟨3789093,4054660⟩,
  ⟨3789037,4054609⟩,
  ⟨3788981,4054557⟩,
  ⟨3788926,4054505⟩,
  ⟨3788870,4054453⟩,
  ⟨3788815,4054402⟩,
  ⟨3788759,4054350⟩,
  ⟨3788704,4054298⟩,
  ⟨3788648,4054246⟩,
  ⟨3788593,4054195⟩,
  ⟨3788537,4054143⟩,
  ⟨3788482,4054091⟩,
  ⟨3788426,4054040⟩,
  ⟨3788371,4053988⟩,
  ⟨3788315,4053936⟩,
  ⟨3788260,4053885⟩,
  ⟨3788204,4053833⟩,
  ⟨3788149,4053781⟩,
  ⟨3788093,4053730⟩,
  ⟨3788038,4053678⟩
]

theorem screenB536700Block09024_09056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09024 screenB536700Boundary09056 screenB536700Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9024 screenB536700Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09056_09088 : List CellEndpoint := [
  ⟨3787982,4053626⟩,
  ⟨3787927,4053575⟩,
  ⟨3787871,4053523⟩,
  ⟨3787816,4053472⟩,
  ⟨3787760,4053420⟩,
  ⟨3787705,4053368⟩,
  ⟨3787649,4053317⟩,
  ⟨3787594,4053265⟩,
  ⟨3787539,4053214⟩,
  ⟨3787483,4053162⟩,
  ⟨3787428,4053110⟩,
  ⟨3787372,4053059⟩,
  ⟨3787317,4053007⟩,
  ⟨3787261,4052956⟩,
  ⟨3787206,4052904⟩,
  ⟨3787151,4052852⟩,
  ⟨3787095,4052801⟩,
  ⟨3787040,4052749⟩,
  ⟨3786985,4052698⟩,
  ⟨3786929,4052646⟩,
  ⟨3786874,4052595⟩,
  ⟨3786818,4052543⟩,
  ⟨3786763,4052492⟩,
  ⟨3786708,4052440⟩,
  ⟨3786652,4052389⟩,
  ⟨3786597,4052337⟩,
  ⟨3786542,4052286⟩,
  ⟨3786486,4052234⟩,
  ⟨3786431,4052183⟩,
  ⟨3786376,4052131⟩,
  ⟨3786320,4052080⟩,
  ⟨3786265,4052028⟩
]

theorem screenB536700Block09056_09088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09056 screenB536700Boundary09088 screenB536700Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9056 screenB536700Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09088_09120 : List CellEndpoint := [
  ⟨3786210,4051977⟩,
  ⟨3786154,4051925⟩,
  ⟨3786099,4051874⟩,
  ⟨3786044,4051822⟩,
  ⟨3785989,4051771⟩,
  ⟨3785933,4051719⟩,
  ⟨3785878,4051668⟩,
  ⟨3785823,4051616⟩,
  ⟨3785767,4051565⟩,
  ⟨3785712,4051514⟩,
  ⟨3785657,4051462⟩,
  ⟨3785602,4051411⟩,
  ⟨3785546,4051359⟩,
  ⟨3785491,4051308⟩,
  ⟨3785436,4051256⟩,
  ⟨3785381,4051205⟩,
  ⟨3785325,4051154⟩,
  ⟨3785270,4051102⟩,
  ⟨3785215,4051051⟩,
  ⟨3785160,4050999⟩,
  ⟨3785105,4050948⟩,
  ⟨3785049,4050897⟩,
  ⟨3784994,4050845⟩,
  ⟨3784939,4050794⟩,
  ⟨3784884,4050743⟩,
  ⟨3784829,4050691⟩,
  ⟨3784773,4050640⟩,
  ⟨3784718,4050589⟩,
  ⟨3784663,4050537⟩,
  ⟨3784608,4050486⟩,
  ⟨3784553,4050435⟩,
  ⟨3784498,4050383⟩
]

theorem screenB536700Block09088_09120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09088 screenB536700Boundary09120 screenB536700Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9088 screenB536700Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09120_09152 : List CellEndpoint := [
  ⟨3784443,4050332⟩,
  ⟨3784387,4050281⟩,
  ⟨3784332,4050229⟩,
  ⟨3784277,4050178⟩,
  ⟨3784222,4050127⟩,
  ⟨3784167,4050075⟩,
  ⟨3784112,4050024⟩,
  ⟨3784057,4049973⟩,
  ⟨3784002,4049922⟩,
  ⟨3783946,4049870⟩,
  ⟨3783891,4049819⟩,
  ⟨3783836,4049768⟩,
  ⟨3783781,4049717⟩,
  ⟨3783726,4049665⟩,
  ⟨3783671,4049614⟩,
  ⟨3783616,4049563⟩,
  ⟨3783561,4049512⟩,
  ⟨3783506,4049460⟩,
  ⟨3783451,4049409⟩,
  ⟨3783396,4049358⟩,
  ⟨3783341,4049307⟩,
  ⟨3783286,4049255⟩,
  ⟨3783231,4049204⟩,
  ⟨3783176,4049153⟩,
  ⟨3783121,4049102⟩,
  ⟨3783066,4049051⟩,
  ⟨3783011,4048999⟩,
  ⟨3782956,4048948⟩,
  ⟨3782900,4048897⟩,
  ⟨3782845,4048846⟩,
  ⟨3782790,4048795⟩,
  ⟨3782735,4048744⟩
]

theorem screenB536700Block09120_09152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09120 screenB536700Boundary09152 screenB536700Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9120 screenB536700Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09152_09184 : List CellEndpoint := [
  ⟨3782680,4048692⟩,
  ⟨3782626,4048641⟩,
  ⟨3782571,4048590⟩,
  ⟨3782516,4048539⟩,
  ⟨3782461,4048488⟩,
  ⟨3782406,4048437⟩,
  ⟨3782351,4048386⟩,
  ⟨3782296,4048335⟩,
  ⟨3782241,4048283⟩,
  ⟨3782186,4048232⟩,
  ⟨3782131,4048181⟩,
  ⟨3782076,4048130⟩,
  ⟨3782021,4048079⟩,
  ⟨3781966,4048028⟩,
  ⟨3781911,4047977⟩,
  ⟨3781856,4047926⟩,
  ⟨3781801,4047875⟩,
  ⟨3781746,4047824⟩,
  ⟨3781692,4047773⟩,
  ⟨3781637,4047721⟩,
  ⟨3781582,4047670⟩,
  ⟨3781527,4047619⟩,
  ⟨3781472,4047568⟩,
  ⟨3781417,4047517⟩,
  ⟨3781362,4047466⟩,
  ⟨3781307,4047415⟩,
  ⟨3781253,4047364⟩,
  ⟨3781198,4047313⟩,
  ⟨3781143,4047262⟩,
  ⟨3781088,4047211⟩,
  ⟨3781033,4047160⟩,
  ⟨3780978,4047109⟩
]

theorem screenB536700Block09152_09184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09152 screenB536700Boundary09184 screenB536700Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9152 screenB536700Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09184_09216 : List CellEndpoint := [
  ⟨3780923,4047058⟩,
  ⟨3780869,4047007⟩,
  ⟨3780814,4046956⟩,
  ⟨3780759,4046905⟩,
  ⟨3780704,4046854⟩,
  ⟨3780649,4046803⟩,
  ⟨3780595,4046752⟩,
  ⟨3780540,4046701⟩,
  ⟨3780485,4046650⟩,
  ⟨3780430,4046599⟩,
  ⟨3780375,4046548⟩,
  ⟨3780321,4046497⟩,
  ⟨3780266,4046447⟩,
  ⟨3780211,4046396⟩,
  ⟨3780156,4046345⟩,
  ⟨3780102,4046294⟩,
  ⟨3780047,4046243⟩,
  ⟨3779992,4046192⟩,
  ⟨3779937,4046141⟩,
  ⟨3779883,4046090⟩,
  ⟨3779828,4046039⟩,
  ⟨3779773,4045988⟩,
  ⟨3779718,4045937⟩,
  ⟨3779664,4045887⟩,
  ⟨3779609,4045836⟩,
  ⟨3779554,4045785⟩,
  ⟨3779500,4045734⟩,
  ⟨3779445,4045683⟩,
  ⟨3779390,4045632⟩,
  ⟨3779336,4045581⟩,
  ⟨3779281,4045531⟩,
  ⟨3779226,4045480⟩
]

theorem screenB536700Block09184_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09184 screenB536700Boundary09216 screenB536700Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9184 screenB536700Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08192_08256 : List CellEndpoint := screenB536700Rows08192_08224++screenB536700Rows08224_08256
theorem screenB536700Block08192_08256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary08256 screenB536700Rows08192_08256 :=
  screenB536700Block08192_08224.append screenB536700Block08224_08256

def screenB536700Rows08256_08320 : List CellEndpoint := screenB536700Rows08256_08288++screenB536700Rows08288_08320
theorem screenB536700Block08256_08320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08256 screenB536700Boundary08320 screenB536700Rows08256_08320 :=
  screenB536700Block08256_08288.append screenB536700Block08288_08320

def screenB536700Rows08192_08320 : List CellEndpoint := screenB536700Rows08192_08256++screenB536700Rows08256_08320
theorem screenB536700Block08192_08320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary08320 screenB536700Rows08192_08320 :=
  screenB536700Block08192_08256.append screenB536700Block08256_08320

def screenB536700Rows08320_08384 : List CellEndpoint := screenB536700Rows08320_08352++screenB536700Rows08352_08384
theorem screenB536700Block08320_08384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08320 screenB536700Boundary08384 screenB536700Rows08320_08384 :=
  screenB536700Block08320_08352.append screenB536700Block08352_08384

def screenB536700Rows08384_08448 : List CellEndpoint := screenB536700Rows08384_08416++screenB536700Rows08416_08448
theorem screenB536700Block08384_08448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08384 screenB536700Boundary08448 screenB536700Rows08384_08448 :=
  screenB536700Block08384_08416.append screenB536700Block08416_08448

def screenB536700Rows08320_08448 : List CellEndpoint := screenB536700Rows08320_08384++screenB536700Rows08384_08448
theorem screenB536700Block08320_08448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08320 screenB536700Boundary08448 screenB536700Rows08320_08448 :=
  screenB536700Block08320_08384.append screenB536700Block08384_08448

def screenB536700Rows08192_08448 : List CellEndpoint := screenB536700Rows08192_08320++screenB536700Rows08320_08448
theorem screenB536700Block08192_08448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary08448 screenB536700Rows08192_08448 :=
  screenB536700Block08192_08320.append screenB536700Block08320_08448

def screenB536700Rows08448_08512 : List CellEndpoint := screenB536700Rows08448_08480++screenB536700Rows08480_08512
theorem screenB536700Block08448_08512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08448 screenB536700Boundary08512 screenB536700Rows08448_08512 :=
  screenB536700Block08448_08480.append screenB536700Block08480_08512

def screenB536700Rows08512_08576 : List CellEndpoint := screenB536700Rows08512_08544++screenB536700Rows08544_08576
theorem screenB536700Block08512_08576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08512 screenB536700Boundary08576 screenB536700Rows08512_08576 :=
  screenB536700Block08512_08544.append screenB536700Block08544_08576

def screenB536700Rows08448_08576 : List CellEndpoint := screenB536700Rows08448_08512++screenB536700Rows08512_08576
theorem screenB536700Block08448_08576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08448 screenB536700Boundary08576 screenB536700Rows08448_08576 :=
  screenB536700Block08448_08512.append screenB536700Block08512_08576

def screenB536700Rows08576_08640 : List CellEndpoint := screenB536700Rows08576_08608++screenB536700Rows08608_08640
theorem screenB536700Block08576_08640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08576 screenB536700Boundary08640 screenB536700Rows08576_08640 :=
  screenB536700Block08576_08608.append screenB536700Block08608_08640

def screenB536700Rows08640_08704 : List CellEndpoint := screenB536700Rows08640_08672++screenB536700Rows08672_08704
theorem screenB536700Block08640_08704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08640 screenB536700Boundary08704 screenB536700Rows08640_08704 :=
  screenB536700Block08640_08672.append screenB536700Block08672_08704

def screenB536700Rows08576_08704 : List CellEndpoint := screenB536700Rows08576_08640++screenB536700Rows08640_08704
theorem screenB536700Block08576_08704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08576 screenB536700Boundary08704 screenB536700Rows08576_08704 :=
  screenB536700Block08576_08640.append screenB536700Block08640_08704

def screenB536700Rows08448_08704 : List CellEndpoint := screenB536700Rows08448_08576++screenB536700Rows08576_08704
theorem screenB536700Block08448_08704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08448 screenB536700Boundary08704 screenB536700Rows08448_08704 :=
  screenB536700Block08448_08576.append screenB536700Block08576_08704

def screenB536700Rows08192_08704 : List CellEndpoint := screenB536700Rows08192_08448++screenB536700Rows08448_08704
theorem screenB536700Block08192_08704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary08704 screenB536700Rows08192_08704 :=
  screenB536700Block08192_08448.append screenB536700Block08448_08704

def screenB536700Rows08704_08768 : List CellEndpoint := screenB536700Rows08704_08736++screenB536700Rows08736_08768
theorem screenB536700Block08704_08768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08704 screenB536700Boundary08768 screenB536700Rows08704_08768 :=
  screenB536700Block08704_08736.append screenB536700Block08736_08768

def screenB536700Rows08768_08832 : List CellEndpoint := screenB536700Rows08768_08800++screenB536700Rows08800_08832
theorem screenB536700Block08768_08832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08768 screenB536700Boundary08832 screenB536700Rows08768_08832 :=
  screenB536700Block08768_08800.append screenB536700Block08800_08832

def screenB536700Rows08704_08832 : List CellEndpoint := screenB536700Rows08704_08768++screenB536700Rows08768_08832
theorem screenB536700Block08704_08832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08704 screenB536700Boundary08832 screenB536700Rows08704_08832 :=
  screenB536700Block08704_08768.append screenB536700Block08768_08832

def screenB536700Rows08832_08896 : List CellEndpoint := screenB536700Rows08832_08864++screenB536700Rows08864_08896
theorem screenB536700Block08832_08896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08832 screenB536700Boundary08896 screenB536700Rows08832_08896 :=
  screenB536700Block08832_08864.append screenB536700Block08864_08896

def screenB536700Rows08896_08960 : List CellEndpoint := screenB536700Rows08896_08928++screenB536700Rows08928_08960
theorem screenB536700Block08896_08960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08896 screenB536700Boundary08960 screenB536700Rows08896_08960 :=
  screenB536700Block08896_08928.append screenB536700Block08928_08960

def screenB536700Rows08832_08960 : List CellEndpoint := screenB536700Rows08832_08896++screenB536700Rows08896_08960
theorem screenB536700Block08832_08960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08832 screenB536700Boundary08960 screenB536700Rows08832_08960 :=
  screenB536700Block08832_08896.append screenB536700Block08896_08960

def screenB536700Rows08704_08960 : List CellEndpoint := screenB536700Rows08704_08832++screenB536700Rows08832_08960
theorem screenB536700Block08704_08960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08704 screenB536700Boundary08960 screenB536700Rows08704_08960 :=
  screenB536700Block08704_08832.append screenB536700Block08832_08960

def screenB536700Rows08960_09024 : List CellEndpoint := screenB536700Rows08960_08992++screenB536700Rows08992_09024
theorem screenB536700Block08960_09024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08960 screenB536700Boundary09024 screenB536700Rows08960_09024 :=
  screenB536700Block08960_08992.append screenB536700Block08992_09024

def screenB536700Rows09024_09088 : List CellEndpoint := screenB536700Rows09024_09056++screenB536700Rows09056_09088
theorem screenB536700Block09024_09088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09024 screenB536700Boundary09088 screenB536700Rows09024_09088 :=
  screenB536700Block09024_09056.append screenB536700Block09056_09088

def screenB536700Rows08960_09088 : List CellEndpoint := screenB536700Rows08960_09024++screenB536700Rows09024_09088
theorem screenB536700Block08960_09088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08960 screenB536700Boundary09088 screenB536700Rows08960_09088 :=
  screenB536700Block08960_09024.append screenB536700Block09024_09088

def screenB536700Rows09088_09152 : List CellEndpoint := screenB536700Rows09088_09120++screenB536700Rows09120_09152
theorem screenB536700Block09088_09152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09088 screenB536700Boundary09152 screenB536700Rows09088_09152 :=
  screenB536700Block09088_09120.append screenB536700Block09120_09152

def screenB536700Rows09152_09216 : List CellEndpoint := screenB536700Rows09152_09184++screenB536700Rows09184_09216
theorem screenB536700Block09152_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09152 screenB536700Boundary09216 screenB536700Rows09152_09216 :=
  screenB536700Block09152_09184.append screenB536700Block09184_09216

def screenB536700Rows09088_09216 : List CellEndpoint := screenB536700Rows09088_09152++screenB536700Rows09152_09216
theorem screenB536700Block09088_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09088 screenB536700Boundary09216 screenB536700Rows09088_09216 :=
  screenB536700Block09088_09152.append screenB536700Block09152_09216

def screenB536700Rows08960_09216 : List CellEndpoint := screenB536700Rows08960_09088++screenB536700Rows09088_09216
theorem screenB536700Block08960_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08960 screenB536700Boundary09216 screenB536700Rows08960_09216 :=
  screenB536700Block08960_09088.append screenB536700Block09088_09216

def screenB536700Rows08704_09216 : List CellEndpoint := screenB536700Rows08704_08960++screenB536700Rows08960_09216
theorem screenB536700Block08704_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08704 screenB536700Boundary09216 screenB536700Rows08704_09216 :=
  screenB536700Block08704_08960.append screenB536700Block08960_09216

def screenB536700Rows08192_09216 : List CellEndpoint := screenB536700Rows08192_08704++screenB536700Rows08704_09216
theorem screenB536700Block08192_09216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary09216 screenB536700Rows08192_09216 :=
  screenB536700Block08192_08704.append screenB536700Block08704_09216

end V8.RealModel.ScreenGrid
