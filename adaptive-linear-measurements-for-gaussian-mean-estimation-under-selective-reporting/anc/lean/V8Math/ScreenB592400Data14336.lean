import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows14336_14368 : List CellEndpoint := [
  ⟨3574100,3857845⟩,
  ⟨3574062,3857811⟩,
  ⟨3574024,3857777⟩,
  ⟨3573986,3857743⟩,
  ⟨3573948,3857708⟩,
  ⟨3573910,3857674⟩,
  ⟨3573872,3857640⟩,
  ⟨3573834,3857606⟩,
  ⟨3573796,3857572⟩,
  ⟨3573758,3857538⟩,
  ⟨3573720,3857504⟩,
  ⟨3573682,3857470⟩,
  ⟨3573644,3857436⟩,
  ⟨3573607,3857402⟩,
  ⟨3573569,3857368⟩,
  ⟨3573531,3857334⟩,
  ⟨3573493,3857299⟩,
  ⟨3573455,3857265⟩,
  ⟨3573417,3857231⟩,
  ⟨3573379,3857197⟩,
  ⟨3573341,3857163⟩,
  ⟨3573303,3857129⟩,
  ⟨3573265,3857095⟩,
  ⟨3573227,3857061⟩,
  ⟨3573189,3857027⟩,
  ⟨3573151,3856993⟩,
  ⟨3573113,3856959⟩,
  ⟨3573075,3856925⟩,
  ⟨3573037,3856891⟩,
  ⟨3572999,3856857⟩,
  ⟨3572962,3856823⟩,
  ⟨3572924,3856789⟩
]

theorem screenB592400Block14336_14368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary14368 screenB592400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14336 screenB592400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14368_14400 : List CellEndpoint := [
  ⟨3572886,3856755⟩,
  ⟨3572848,3856720⟩,
  ⟨3572810,3856686⟩,
  ⟨3572772,3856652⟩,
  ⟨3572734,3856618⟩,
  ⟨3572696,3856584⟩,
  ⟨3572658,3856550⟩,
  ⟨3572620,3856516⟩,
  ⟨3572582,3856482⟩,
  ⟨3572545,3856448⟩,
  ⟨3572507,3856414⟩,
  ⟨3572469,3856380⟩,
  ⟨3572431,3856346⟩,
  ⟨3572393,3856312⟩,
  ⟨3572355,3856278⟩,
  ⟨3572317,3856244⟩,
  ⟨3572279,3856210⟩,
  ⟨3572241,3856176⟩,
  ⟨3572204,3856142⟩,
  ⟨3572166,3856108⟩,
  ⟨3572128,3856074⟩,
  ⟨3572090,3856040⟩,
  ⟨3572052,3856006⟩,
  ⟨3572014,3855972⟩,
  ⟨3571976,3855938⟩,
  ⟨3571938,3855904⟩,
  ⟨3571901,3855870⟩,
  ⟨3571863,3855836⟩,
  ⟨3571825,3855802⟩,
  ⟨3571787,3855768⟩,
  ⟨3571749,3855734⟩,
  ⟨3571711,3855700⟩
]

theorem screenB592400Block14368_14400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14368 screenB592400Boundary14400 screenB592400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14368 screenB592400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14400_14432 : List CellEndpoint := [
  ⟨3571673,3855666⟩,
  ⟨3571636,3855632⟩,
  ⟨3571598,3855598⟩,
  ⟨3571560,3855564⟩,
  ⟨3571522,3855530⟩,
  ⟨3571484,3855496⟩,
  ⟨3571446,3855463⟩,
  ⟨3571408,3855429⟩,
  ⟨3571371,3855395⟩,
  ⟨3571333,3855361⟩,
  ⟨3571295,3855327⟩,
  ⟨3571257,3855293⟩,
  ⟨3571219,3855259⟩,
  ⟨3571181,3855225⟩,
  ⟨3571144,3855191⟩,
  ⟨3571106,3855157⟩,
  ⟨3571068,3855123⟩,
  ⟨3571030,3855089⟩,
  ⟨3570992,3855055⟩,
  ⟨3570954,3855021⟩,
  ⟨3570917,3854987⟩,
  ⟨3570879,3854953⟩,
  ⟨3570841,3854919⟩,
  ⟨3570803,3854885⟩,
  ⟨3570765,3854852⟩,
  ⟨3570728,3854818⟩,
  ⟨3570690,3854784⟩,
  ⟨3570652,3854750⟩,
  ⟨3570614,3854716⟩,
  ⟨3570576,3854682⟩,
  ⟨3570539,3854648⟩,
  ⟨3570501,3854614⟩
]

theorem screenB592400Block14400_14432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14400 screenB592400Boundary14432 screenB592400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14400 screenB592400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14432_14464 : List CellEndpoint := [
  ⟨3570463,3854580⟩,
  ⟨3570425,3854546⟩,
  ⟨3570387,3854512⟩,
  ⟨3570350,3854479⟩,
  ⟨3570312,3854445⟩,
  ⟨3570274,3854411⟩,
  ⟨3570236,3854377⟩,
  ⟨3570199,3854343⟩,
  ⟨3570161,3854309⟩,
  ⟨3570123,3854275⟩,
  ⟨3570085,3854241⟩,
  ⟨3570047,3854207⟩,
  ⟨3570010,3854174⟩,
  ⟨3569972,3854140⟩,
  ⟨3569934,3854106⟩,
  ⟨3569896,3854072⟩,
  ⟨3569859,3854038⟩,
  ⟨3569821,3854004⟩,
  ⟨3569783,3853970⟩,
  ⟨3569745,3853936⟩,
  ⟨3569708,3853903⟩,
  ⟨3569670,3853869⟩,
  ⟨3569632,3853835⟩,
  ⟨3569594,3853801⟩,
  ⟨3569557,3853767⟩,
  ⟨3569519,3853733⟩,
  ⟨3569481,3853699⟩,
  ⟨3569443,3853666⟩,
  ⟨3569406,3853632⟩,
  ⟨3569368,3853598⟩,
  ⟨3569330,3853564⟩,
  ⟨3569293,3853530⟩
]

theorem screenB592400Block14432_14464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14432 screenB592400Boundary14464 screenB592400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14432 screenB592400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14464_14496 : List CellEndpoint := [
  ⟨3569255,3853496⟩,
  ⟨3569217,3853462⟩,
  ⟨3569179,3853429⟩,
  ⟨3569142,3853395⟩,
  ⟨3569104,3853361⟩,
  ⟨3569066,3853327⟩,
  ⟨3569029,3853293⟩,
  ⟨3568991,3853259⟩,
  ⟨3568953,3853226⟩,
  ⟨3568915,3853192⟩,
  ⟨3568878,3853158⟩,
  ⟨3568840,3853124⟩,
  ⟨3568802,3853090⟩,
  ⟨3568765,3853057⟩,
  ⟨3568727,3853023⟩,
  ⟨3568689,3852989⟩,
  ⟨3568652,3852955⟩,
  ⟨3568614,3852921⟩,
  ⟨3568576,3852888⟩,
  ⟨3568539,3852854⟩,
  ⟨3568501,3852820⟩,
  ⟨3568463,3852786⟩,
  ⟨3568425,3852752⟩,
  ⟨3568388,3852719⟩,
  ⟨3568350,3852685⟩,
  ⟨3568312,3852651⟩,
  ⟨3568275,3852617⟩,
  ⟨3568237,3852583⟩,
  ⟨3568199,3852550⟩,
  ⟨3568162,3852516⟩,
  ⟨3568124,3852482⟩,
  ⟨3568086,3852448⟩
]

theorem screenB592400Block14464_14496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14464 screenB592400Boundary14496 screenB592400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14464 screenB592400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14496_14528 : List CellEndpoint := [
  ⟨3568049,3852414⟩,
  ⟨3568011,3852381⟩,
  ⟨3567974,3852347⟩,
  ⟨3567936,3852313⟩,
  ⟨3567898,3852279⟩,
  ⟨3567861,3852246⟩,
  ⟨3567823,3852212⟩,
  ⟨3567785,3852178⟩,
  ⟨3567748,3852144⟩,
  ⟨3567710,3852111⟩,
  ⟨3567672,3852077⟩,
  ⟨3567635,3852043⟩,
  ⟨3567597,3852009⟩,
  ⟨3567560,3851976⟩,
  ⟨3567522,3851942⟩,
  ⟨3567484,3851908⟩,
  ⟨3567447,3851874⟩,
  ⟨3567409,3851841⟩,
  ⟨3567371,3851807⟩,
  ⟨3567334,3851773⟩,
  ⟨3567296,3851739⟩,
  ⟨3567259,3851706⟩,
  ⟨3567221,3851672⟩,
  ⟨3567183,3851638⟩,
  ⟨3567146,3851605⟩,
  ⟨3567108,3851571⟩,
  ⟨3567071,3851537⟩,
  ⟨3567033,3851503⟩,
  ⟨3566995,3851470⟩,
  ⟨3566958,3851436⟩,
  ⟨3566920,3851402⟩,
  ⟨3566883,3851368⟩
]

theorem screenB592400Block14496_14528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14496 screenB592400Boundary14528 screenB592400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14496 screenB592400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14528_14560 : List CellEndpoint := [
  ⟨3566845,3851335⟩,
  ⟨3566807,3851301⟩,
  ⟨3566770,3851267⟩,
  ⟨3566732,3851234⟩,
  ⟨3566695,3851200⟩,
  ⟨3566657,3851166⟩,
  ⟨3566619,3851133⟩,
  ⟨3566582,3851099⟩,
  ⟨3566544,3851065⟩,
  ⟨3566507,3851032⟩,
  ⟨3566469,3850998⟩,
  ⟨3566432,3850964⟩,
  ⟨3566394,3850930⟩,
  ⟨3566356,3850897⟩,
  ⟨3566319,3850863⟩,
  ⟨3566281,3850829⟩,
  ⟨3566244,3850796⟩,
  ⟨3566206,3850762⟩,
  ⟨3566169,3850728⟩,
  ⟨3566131,3850695⟩,
  ⟨3566094,3850661⟩,
  ⟨3566056,3850627⟩,
  ⟨3566018,3850594⟩,
  ⟨3565981,3850560⟩,
  ⟨3565943,3850526⟩,
  ⟨3565906,3850493⟩,
  ⟨3565868,3850459⟩,
  ⟨3565831,3850425⟩,
  ⟨3565793,3850392⟩,
  ⟨3565756,3850358⟩,
  ⟨3565718,3850324⟩,
  ⟨3565681,3850291⟩
]

theorem screenB592400Block14528_14560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14528 screenB592400Boundary14560 screenB592400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14528 screenB592400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14560_14592 : List CellEndpoint := [
  ⟨3565643,3850257⟩,
  ⟨3565605,3850224⟩,
  ⟨3565568,3850190⟩,
  ⟨3565530,3850156⟩,
  ⟨3565493,3850123⟩,
  ⟨3565455,3850089⟩,
  ⟨3565418,3850055⟩,
  ⟨3565380,3850022⟩,
  ⟨3565343,3849988⟩,
  ⟨3565305,3849954⟩,
  ⟨3565268,3849921⟩,
  ⟨3565230,3849887⟩,
  ⟨3565193,3849854⟩,
  ⟨3565155,3849820⟩,
  ⟨3565118,3849786⟩,
  ⟨3565080,3849753⟩,
  ⟨3565043,3849719⟩,
  ⟨3565005,3849686⟩,
  ⟨3564968,3849652⟩,
  ⟨3564930,3849618⟩,
  ⟨3564893,3849585⟩,
  ⟨3564855,3849551⟩,
  ⟨3564818,3849518⟩,
  ⟨3564780,3849484⟩,
  ⟨3564743,3849450⟩,
  ⟨3564705,3849417⟩,
  ⟨3564668,3849383⟩,
  ⟨3564630,3849350⟩,
  ⟨3564593,3849316⟩,
  ⟨3564555,3849282⟩,
  ⟨3564518,3849249⟩,
  ⟨3564480,3849215⟩
]

theorem screenB592400Block14560_14592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14560 screenB592400Boundary14592 screenB592400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14560 screenB592400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14592_14624 : List CellEndpoint := [
  ⟨3564443,3849182⟩,
  ⟨3564406,3849148⟩,
  ⟨3564368,3849115⟩,
  ⟨3564331,3849081⟩,
  ⟨3564293,3849047⟩,
  ⟨3564256,3849014⟩,
  ⟨3564218,3848980⟩,
  ⟨3564181,3848947⟩,
  ⟨3564143,3848913⟩,
  ⟨3564106,3848880⟩,
  ⟨3564068,3848846⟩,
  ⟨3564031,3848812⟩,
  ⟨3563994,3848779⟩,
  ⟨3563956,3848745⟩,
  ⟨3563919,3848712⟩,
  ⟨3563881,3848678⟩,
  ⟨3563844,3848645⟩,
  ⟨3563806,3848611⟩,
  ⟨3563769,3848578⟩,
  ⟨3563732,3848544⟩,
  ⟨3563694,3848511⟩,
  ⟨3563657,3848477⟩,
  ⟨3563619,3848443⟩,
  ⟨3563582,3848410⟩,
  ⟨3563544,3848376⟩,
  ⟨3563507,3848343⟩,
  ⟨3563470,3848309⟩,
  ⟨3563432,3848276⟩,
  ⟨3563395,3848242⟩,
  ⟨3563357,3848209⟩,
  ⟨3563320,3848175⟩,
  ⟨3563283,3848142⟩
]

theorem screenB592400Block14592_14624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14592 screenB592400Boundary14624 screenB592400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14592 screenB592400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14624_14656 : List CellEndpoint := [
  ⟨3563245,3848108⟩,
  ⟨3563208,3848075⟩,
  ⟨3563170,3848041⟩,
  ⟨3563133,3848008⟩,
  ⟨3563096,3847974⟩,
  ⟨3563058,3847941⟩,
  ⟨3563021,3847907⟩,
  ⟨3562983,3847874⟩,
  ⟨3562946,3847840⟩,
  ⟨3562909,3847807⟩,
  ⟨3562871,3847773⟩,
  ⟨3562834,3847740⟩,
  ⟨3562797,3847706⟩,
  ⟨3562759,3847673⟩,
  ⟨3562722,3847639⟩,
  ⟨3562684,3847606⟩,
  ⟨3562647,3847572⟩,
  ⟨3562610,3847539⟩,
  ⟨3562572,3847505⟩,
  ⟨3562535,3847472⟩,
  ⟨3562498,3847438⟩,
  ⟨3562460,3847405⟩,
  ⟨3562423,3847372⟩,
  ⟨3562386,3847338⟩,
  ⟨3562348,3847305⟩,
  ⟨3562311,3847271⟩,
  ⟨3562274,3847238⟩,
  ⟨3562236,3847204⟩,
  ⟨3562199,3847171⟩,
  ⟨3562161,3847137⟩,
  ⟨3562124,3847104⟩,
  ⟨3562087,3847070⟩
]

theorem screenB592400Block14624_14656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14624 screenB592400Boundary14656 screenB592400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14624 screenB592400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14656_14688 : List CellEndpoint := [
  ⟨3562049,3847037⟩,
  ⟨3562012,3847003⟩,
  ⟨3561975,3846970⟩,
  ⟨3561937,3846937⟩,
  ⟨3561900,3846903⟩,
  ⟨3561863,3846870⟩,
  ⟨3561826,3846836⟩,
  ⟨3561788,3846803⟩,
  ⟨3561751,3846769⟩,
  ⟨3561714,3846736⟩,
  ⟨3561676,3846703⟩,
  ⟨3561639,3846669⟩,
  ⟨3561602,3846636⟩,
  ⟨3561564,3846602⟩,
  ⟨3561527,3846569⟩,
  ⟨3561490,3846535⟩,
  ⟨3561452,3846502⟩,
  ⟨3561415,3846469⟩,
  ⟨3561378,3846435⟩,
  ⟨3561340,3846402⟩,
  ⟨3561303,3846368⟩,
  ⟨3561266,3846335⟩,
  ⟨3561229,3846302⟩,
  ⟨3561191,3846268⟩,
  ⟨3561154,3846235⟩,
  ⟨3561117,3846201⟩,
  ⟨3561079,3846168⟩,
  ⟨3561042,3846135⟩,
  ⟨3561005,3846101⟩,
  ⟨3560968,3846068⟩,
  ⟨3560930,3846034⟩,
  ⟨3560893,3846001⟩
]

theorem screenB592400Block14656_14688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14656 screenB592400Boundary14688 screenB592400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14656 screenB592400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14688_14720 : List CellEndpoint := [
  ⟨3560856,3845968⟩,
  ⟨3560818,3845934⟩,
  ⟨3560781,3845901⟩,
  ⟨3560744,3845868⟩,
  ⟨3560707,3845834⟩,
  ⟨3560669,3845801⟩,
  ⟨3560632,3845767⟩,
  ⟨3560595,3845734⟩,
  ⟨3560558,3845701⟩,
  ⟨3560520,3845667⟩,
  ⟨3560483,3845634⟩,
  ⟨3560446,3845601⟩,
  ⟨3560409,3845567⟩,
  ⟨3560371,3845534⟩,
  ⟨3560334,3845501⟩,
  ⟨3560297,3845467⟩,
  ⟨3560260,3845434⟩,
  ⟨3560222,3845400⟩,
  ⟨3560185,3845367⟩,
  ⟨3560148,3845334⟩,
  ⟨3560111,3845300⟩,
  ⟨3560074,3845267⟩,
  ⟨3560036,3845234⟩,
  ⟨3559999,3845200⟩,
  ⟨3559962,3845167⟩,
  ⟨3559925,3845134⟩,
  ⟨3559887,3845100⟩,
  ⟨3559850,3845067⟩,
  ⟨3559813,3845034⟩,
  ⟨3559776,3845000⟩,
  ⟨3559739,3844967⟩,
  ⟨3559701,3844934⟩
]

theorem screenB592400Block14688_14720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14688 screenB592400Boundary14720 screenB592400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14688 screenB592400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14720_14752 : List CellEndpoint := [
  ⟨3559664,3844900⟩,
  ⟨3559627,3844867⟩,
  ⟨3559590,3844834⟩,
  ⟨3559553,3844801⟩,
  ⟨3559515,3844767⟩,
  ⟨3559478,3844734⟩,
  ⟨3559441,3844701⟩,
  ⟨3559404,3844667⟩,
  ⟨3559367,3844634⟩,
  ⟨3559329,3844601⟩,
  ⟨3559292,3844567⟩,
  ⟨3559255,3844534⟩,
  ⟨3559218,3844501⟩,
  ⟨3559181,3844468⟩,
  ⟨3559143,3844434⟩,
  ⟨3559106,3844401⟩,
  ⟨3559069,3844368⟩,
  ⟨3559032,3844334⟩,
  ⟨3558995,3844301⟩,
  ⟨3558957,3844268⟩,
  ⟨3558920,3844235⟩,
  ⟨3558883,3844201⟩,
  ⟨3558846,3844168⟩,
  ⟨3558809,3844135⟩,
  ⟨3558772,3844101⟩,
  ⟨3558734,3844068⟩,
  ⟨3558697,3844035⟩,
  ⟨3558660,3844002⟩,
  ⟨3558623,3843968⟩,
  ⟨3558586,3843935⟩,
  ⟨3558549,3843902⟩,
  ⟨3558512,3843869⟩
]

theorem screenB592400Block14720_14752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14720 screenB592400Boundary14752 screenB592400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14720 screenB592400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14752_14784 : List CellEndpoint := [
  ⟨3558474,3843835⟩,
  ⟨3558437,3843802⟩,
  ⟨3558400,3843769⟩,
  ⟨3558363,3843736⟩,
  ⟨3558326,3843702⟩,
  ⟨3558289,3843669⟩,
  ⟨3558252,3843636⟩,
  ⟨3558214,3843603⟩,
  ⟨3558177,3843569⟩,
  ⟨3558140,3843536⟩,
  ⟨3558103,3843503⟩,
  ⟨3558066,3843470⟩,
  ⟨3558029,3843436⟩,
  ⟨3557992,3843403⟩,
  ⟨3557954,3843370⟩,
  ⟨3557917,3843337⟩,
  ⟨3557880,3843304⟩,
  ⟨3557843,3843270⟩,
  ⟨3557806,3843237⟩,
  ⟨3557769,3843204⟩,
  ⟨3557732,3843171⟩,
  ⟨3557695,3843137⟩,
  ⟨3557658,3843104⟩,
  ⟨3557620,3843071⟩,
  ⟨3557583,3843038⟩,
  ⟨3557546,3843005⟩,
  ⟨3557509,3842971⟩,
  ⟨3557472,3842938⟩,
  ⟨3557435,3842905⟩,
  ⟨3557398,3842872⟩,
  ⟨3557361,3842839⟩,
  ⟨3557324,3842805⟩
]

theorem screenB592400Block14752_14784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14752 screenB592400Boundary14784 screenB592400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14752 screenB592400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14784_14816 : List CellEndpoint := [
  ⟨3557287,3842772⟩,
  ⟨3557250,3842739⟩,
  ⟨3557213,3842706⟩,
  ⟨3557175,3842673⟩,
  ⟨3557138,3842639⟩,
  ⟨3557101,3842606⟩,
  ⟨3557064,3842573⟩,
  ⟨3557027,3842540⟩,
  ⟨3556990,3842507⟩,
  ⟨3556953,3842474⟩,
  ⟨3556916,3842440⟩,
  ⟨3556879,3842407⟩,
  ⟨3556842,3842374⟩,
  ⟨3556805,3842341⟩,
  ⟨3556768,3842308⟩,
  ⟨3556731,3842275⟩,
  ⟨3556694,3842241⟩,
  ⟨3556657,3842208⟩,
  ⟨3556620,3842175⟩,
  ⟨3556582,3842142⟩,
  ⟨3556545,3842109⟩,
  ⟨3556508,3842076⟩,
  ⟨3556471,3842043⟩,
  ⟨3556434,3842009⟩,
  ⟨3556397,3841976⟩,
  ⟨3556360,3841943⟩,
  ⟨3556323,3841910⟩,
  ⟨3556286,3841877⟩,
  ⟨3556249,3841844⟩,
  ⟨3556212,3841811⟩,
  ⟨3556175,3841777⟩,
  ⟨3556138,3841744⟩
]

theorem screenB592400Block14784_14816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14784 screenB592400Boundary14816 screenB592400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14784 screenB592400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14816_14848 : List CellEndpoint := [
  ⟨3556101,3841711⟩,
  ⟨3556064,3841678⟩,
  ⟨3556027,3841645⟩,
  ⟨3555990,3841612⟩,
  ⟨3555953,3841579⟩,
  ⟨3555916,3841546⟩,
  ⟨3555879,3841512⟩,
  ⟨3555842,3841479⟩,
  ⟨3555805,3841446⟩,
  ⟨3555768,3841413⟩,
  ⟨3555731,3841380⟩,
  ⟨3555694,3841347⟩,
  ⟨3555657,3841314⟩,
  ⟨3555620,3841281⟩,
  ⟨3555583,3841248⟩,
  ⟨3555546,3841214⟩,
  ⟨3555509,3841181⟩,
  ⟨3555472,3841148⟩,
  ⟨3555435,3841115⟩,
  ⟨3555398,3841082⟩,
  ⟨3555361,3841049⟩,
  ⟨3555324,3841016⟩,
  ⟨3555287,3840983⟩,
  ⟨3555250,3840950⟩,
  ⟨3555213,3840917⟩,
  ⟨3555176,3840884⟩,
  ⟨3555139,3840851⟩,
  ⟨3555102,3840817⟩,
  ⟨3555065,3840784⟩,
  ⟨3555028,3840751⟩,
  ⟨3554991,3840718⟩,
  ⟨3554954,3840685⟩
]

theorem screenB592400Block14816_14848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14816 screenB592400Boundary14848 screenB592400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14816 screenB592400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14848_14880 : List CellEndpoint := [
  ⟨3554917,3840652⟩,
  ⟨3554880,3840619⟩,
  ⟨3554843,3840586⟩,
  ⟨3554806,3840553⟩,
  ⟨3554769,3840520⟩,
  ⟨3554732,3840487⟩,
  ⟨3554696,3840454⟩,
  ⟨3554659,3840421⟩,
  ⟨3554622,3840388⟩,
  ⟨3554585,3840355⟩,
  ⟨3554548,3840322⟩,
  ⟨3554511,3840289⟩,
  ⟨3554474,3840255⟩,
  ⟨3554437,3840222⟩,
  ⟨3554400,3840189⟩,
  ⟨3554363,3840156⟩,
  ⟨3554326,3840123⟩,
  ⟨3554289,3840090⟩,
  ⟨3554252,3840057⟩,
  ⟨3554215,3840024⟩,
  ⟨3554179,3839991⟩,
  ⟨3554142,3839958⟩,
  ⟨3554105,3839925⟩,
  ⟨3554068,3839892⟩,
  ⟨3554031,3839859⟩,
  ⟨3553994,3839826⟩,
  ⟨3553957,3839793⟩,
  ⟨3553920,3839760⟩,
  ⟨3553883,3839727⟩,
  ⟨3553846,3839694⟩,
  ⟨3553809,3839661⟩,
  ⟨3553773,3839628⟩
]

theorem screenB592400Block14848_14880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14848 screenB592400Boundary14880 screenB592400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14848 screenB592400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14880_14912 : List CellEndpoint := [
  ⟨3553736,3839595⟩,
  ⟨3553699,3839562⟩,
  ⟨3553662,3839529⟩,
  ⟨3553625,3839496⟩,
  ⟨3553588,3839463⟩,
  ⟨3553551,3839430⟩,
  ⟨3553514,3839397⟩,
  ⟨3553477,3839364⟩,
  ⟨3553441,3839331⟩,
  ⟨3553404,3839298⟩,
  ⟨3553367,3839265⟩,
  ⟨3553330,3839232⟩,
  ⟨3553293,3839199⟩,
  ⟨3553256,3839166⟩,
  ⟨3553219,3839133⟩,
  ⟨3553182,3839100⟩,
  ⟨3553146,3839067⟩,
  ⟨3553109,3839034⟩,
  ⟨3553072,3839001⟩,
  ⟨3553035,3838968⟩,
  ⟨3552998,3838935⟩,
  ⟨3552961,3838903⟩,
  ⟨3552924,3838870⟩,
  ⟨3552888,3838837⟩,
  ⟨3552851,3838804⟩,
  ⟨3552814,3838771⟩,
  ⟨3552777,3838738⟩,
  ⟨3552740,3838705⟩,
  ⟨3552703,3838672⟩,
  ⟨3552666,3838639⟩,
  ⟨3552630,3838606⟩,
  ⟨3552593,3838573⟩
]

theorem screenB592400Block14880_14912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14880 screenB592400Boundary14912 screenB592400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14880 screenB592400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14912_14944 : List CellEndpoint := [
  ⟨3552556,3838540⟩,
  ⟨3552519,3838507⟩,
  ⟨3552482,3838474⟩,
  ⟨3552445,3838441⟩,
  ⟨3552409,3838408⟩,
  ⟨3552372,3838375⟩,
  ⟨3552335,3838342⟩,
  ⟨3552298,3838310⟩,
  ⟨3552261,3838277⟩,
  ⟨3552225,3838244⟩,
  ⟨3552188,3838211⟩,
  ⟨3552151,3838178⟩,
  ⟨3552114,3838145⟩,
  ⟨3552077,3838112⟩,
  ⟨3552040,3838079⟩,
  ⟨3552004,3838046⟩,
  ⟨3551967,3838013⟩,
  ⟨3551930,3837980⟩,
  ⟨3551893,3837948⟩,
  ⟨3551856,3837915⟩,
  ⟨3551820,3837882⟩,
  ⟨3551783,3837849⟩,
  ⟨3551746,3837816⟩,
  ⟨3551709,3837783⟩,
  ⟨3551672,3837750⟩,
  ⟨3551636,3837717⟩,
  ⟨3551599,3837684⟩,
  ⟨3551562,3837651⟩,
  ⟨3551525,3837619⟩,
  ⟨3551489,3837586⟩,
  ⟨3551452,3837553⟩,
  ⟨3551415,3837520⟩
]

theorem screenB592400Block14912_14944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14912 screenB592400Boundary14944 screenB592400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14912 screenB592400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14944_14976 : List CellEndpoint := [
  ⟨3551378,3837487⟩,
  ⟨3551341,3837454⟩,
  ⟨3551305,3837421⟩,
  ⟨3551268,3837388⟩,
  ⟨3551231,3837356⟩,
  ⟨3551194,3837323⟩,
  ⟨3551158,3837290⟩,
  ⟨3551121,3837257⟩,
  ⟨3551084,3837224⟩,
  ⟨3551047,3837191⟩,
  ⟨3551011,3837158⟩,
  ⟨3550974,3837126⟩,
  ⟨3550937,3837093⟩,
  ⟨3550900,3837060⟩,
  ⟨3550864,3837027⟩,
  ⟨3550827,3836994⟩,
  ⟨3550790,3836961⟩,
  ⟨3550753,3836928⟩,
  ⟨3550717,3836896⟩,
  ⟨3550680,3836863⟩,
  ⟨3550643,3836830⟩,
  ⟨3550606,3836797⟩,
  ⟨3550570,3836764⟩,
  ⟨3550533,3836731⟩,
  ⟨3550496,3836699⟩,
  ⟨3550459,3836666⟩,
  ⟨3550423,3836633⟩,
  ⟨3550386,3836600⟩,
  ⟨3550349,3836567⟩,
  ⟨3550312,3836534⟩,
  ⟨3550276,3836502⟩,
  ⟨3550239,3836469⟩
]

theorem screenB592400Block14944_14976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14944 screenB592400Boundary14976 screenB592400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14944 screenB592400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14976_15008 : List CellEndpoint := [
  ⟨3550202,3836436⟩,
  ⟨3550166,3836403⟩,
  ⟨3550129,3836370⟩,
  ⟨3550092,3836338⟩,
  ⟨3550055,3836305⟩,
  ⟨3550019,3836272⟩,
  ⟨3549982,3836239⟩,
  ⟨3549945,3836206⟩,
  ⟨3549909,3836174⟩,
  ⟨3549872,3836141⟩,
  ⟨3549835,3836108⟩,
  ⟨3549799,3836075⟩,
  ⟨3549762,3836042⟩,
  ⟨3549725,3836010⟩,
  ⟨3549689,3835977⟩,
  ⟨3549652,3835944⟩,
  ⟨3549615,3835911⟩,
  ⟨3549578,3835879⟩,
  ⟨3549542,3835846⟩,
  ⟨3549505,3835813⟩,
  ⟨3549468,3835780⟩,
  ⟨3549432,3835747⟩,
  ⟨3549395,3835715⟩,
  ⟨3549358,3835682⟩,
  ⟨3549322,3835649⟩,
  ⟨3549285,3835616⟩,
  ⟨3549248,3835584⟩,
  ⟨3549212,3835551⟩,
  ⟨3549175,3835518⟩,
  ⟨3549138,3835485⟩,
  ⟨3549102,3835453⟩,
  ⟨3549065,3835420⟩
]

theorem screenB592400Block14976_15008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14976 screenB592400Boundary15008 screenB592400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14976 screenB592400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15008_15040 : List CellEndpoint := [
  ⟨3549028,3835387⟩,
  ⟨3548992,3835354⟩,
  ⟨3548955,3835322⟩,
  ⟨3548919,3835289⟩,
  ⟨3548882,3835256⟩,
  ⟨3548845,3835223⟩,
  ⟨3548809,3835191⟩,
  ⟨3548772,3835158⟩,
  ⟨3548735,3835125⟩,
  ⟨3548699,3835092⟩,
  ⟨3548662,3835060⟩,
  ⟨3548625,3835027⟩,
  ⟨3548589,3834994⟩,
  ⟨3548552,3834961⟩,
  ⟨3548516,3834929⟩,
  ⟨3548479,3834896⟩,
  ⟨3548442,3834863⟩,
  ⟨3548406,3834831⟩,
  ⟨3548369,3834798⟩,
  ⟨3548332,3834765⟩,
  ⟨3548296,3834732⟩,
  ⟨3548259,3834700⟩,
  ⟨3548223,3834667⟩,
  ⟨3548186,3834634⟩,
  ⟨3548149,3834602⟩,
  ⟨3548113,3834569⟩,
  ⟨3548076,3834536⟩,
  ⟨3548040,3834503⟩,
  ⟨3548003,3834471⟩,
  ⟨3547966,3834438⟩,
  ⟨3547930,3834405⟩,
  ⟨3547893,3834373⟩
]

theorem screenB592400Block15008_15040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15008 screenB592400Boundary15040 screenB592400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15008 screenB592400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15040_15072 : List CellEndpoint := [
  ⟨3547857,3834340⟩,
  ⟨3547820,3834307⟩,
  ⟨3547784,3834275⟩,
  ⟨3547747,3834242⟩,
  ⟨3547710,3834209⟩,
  ⟨3547674,3834177⟩,
  ⟨3547637,3834144⟩,
  ⟨3547601,3834111⟩,
  ⟨3547564,3834079⟩,
  ⟨3547527,3834046⟩,
  ⟨3547491,3834013⟩,
  ⟨3547454,3833980⟩,
  ⟨3547418,3833948⟩,
  ⟨3547381,3833915⟩,
  ⟨3547345,3833883⟩,
  ⟨3547308,3833850⟩,
  ⟨3547272,3833817⟩,
  ⟨3547235,3833785⟩,
  ⟨3547198,3833752⟩,
  ⟨3547162,3833719⟩,
  ⟨3547125,3833687⟩,
  ⟨3547089,3833654⟩,
  ⟨3547052,3833621⟩,
  ⟨3547016,3833589⟩,
  ⟨3546979,3833556⟩,
  ⟨3546943,3833523⟩,
  ⟨3546906,3833491⟩,
  ⟨3546869,3833458⟩,
  ⟨3546833,3833425⟩,
  ⟨3546796,3833393⟩,
  ⟨3546760,3833360⟩,
  ⟨3546723,3833328⟩
]

theorem screenB592400Block15040_15072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15040 screenB592400Boundary15072 screenB592400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15040 screenB592400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15072_15104 : List CellEndpoint := [
  ⟨3546687,3833295⟩,
  ⟨3546650,3833262⟩,
  ⟨3546614,3833230⟩,
  ⟨3546577,3833197⟩,
  ⟨3546541,3833164⟩,
  ⟨3546504,3833132⟩,
  ⟨3546468,3833099⟩,
  ⟨3546431,3833067⟩,
  ⟨3546395,3833034⟩,
  ⟨3546358,3833001⟩,
  ⟨3546322,3832969⟩,
  ⟨3546285,3832936⟩,
  ⟨3546249,3832903⟩,
  ⟨3546212,3832871⟩,
  ⟨3546176,3832838⟩,
  ⟨3546139,3832806⟩,
  ⟨3546102,3832773⟩,
  ⟨3546066,3832740⟩,
  ⟨3546029,3832708⟩,
  ⟨3545993,3832675⟩,
  ⟨3545956,3832643⟩,
  ⟨3545920,3832610⟩,
  ⟨3545884,3832578⟩,
  ⟨3545847,3832545⟩,
  ⟨3545811,3832512⟩,
  ⟨3545774,3832480⟩,
  ⟨3545738,3832447⟩,
  ⟨3545701,3832415⟩,
  ⟨3545665,3832382⟩,
  ⟨3545628,3832349⟩,
  ⟨3545592,3832317⟩,
  ⟨3545555,3832284⟩
]

theorem screenB592400Block15072_15104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15072 screenB592400Boundary15104 screenB592400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15072 screenB592400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15104_15136 : List CellEndpoint := [
  ⟨3545519,3832252⟩,
  ⟨3545482,3832219⟩,
  ⟨3545446,3832187⟩,
  ⟨3545409,3832154⟩,
  ⟨3545373,3832122⟩,
  ⟨3545336,3832089⟩,
  ⟨3545300,3832056⟩,
  ⟨3545263,3832024⟩,
  ⟨3545227,3831991⟩,
  ⟨3545190,3831959⟩,
  ⟨3545154,3831926⟩,
  ⟨3545118,3831894⟩,
  ⟨3545081,3831861⟩,
  ⟨3545045,3831829⟩,
  ⟨3545008,3831796⟩,
  ⟨3544972,3831763⟩,
  ⟨3544935,3831731⟩,
  ⟨3544899,3831698⟩,
  ⟨3544862,3831666⟩,
  ⟨3544826,3831633⟩,
  ⟨3544790,3831601⟩,
  ⟨3544753,3831568⟩,
  ⟨3544717,3831536⟩,
  ⟨3544680,3831503⟩,
  ⟨3544644,3831471⟩,
  ⟨3544607,3831438⟩,
  ⟨3544571,3831406⟩,
  ⟨3544535,3831373⟩,
  ⟨3544498,3831341⟩,
  ⟨3544462,3831308⟩,
  ⟨3544425,3831276⟩,
  ⟨3544389,3831243⟩
]

theorem screenB592400Block15104_15136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15104 screenB592400Boundary15136 screenB592400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15104 screenB592400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15136_15168 : List CellEndpoint := [
  ⟨3544353,3831211⟩,
  ⟨3544316,3831178⟩,
  ⟨3544280,3831146⟩,
  ⟨3544243,3831113⟩,
  ⟨3544207,3831081⟩,
  ⟨3544171,3831048⟩,
  ⟨3544134,3831016⟩,
  ⟨3544098,3830983⟩,
  ⟨3544061,3830951⟩,
  ⟨3544025,3830918⟩,
  ⟨3543989,3830886⟩,
  ⟨3543952,3830853⟩,
  ⟨3543916,3830821⟩,
  ⟨3543879,3830788⟩,
  ⟨3543843,3830756⟩,
  ⟨3543807,3830723⟩,
  ⟨3543770,3830691⟩,
  ⟨3543734,3830658⟩,
  ⟨3543697,3830626⟩,
  ⟨3543661,3830593⟩,
  ⟨3543625,3830561⟩,
  ⟨3543588,3830528⟩,
  ⟨3543552,3830496⟩,
  ⟨3543516,3830463⟩,
  ⟨3543479,3830431⟩,
  ⟨3543443,3830399⟩,
  ⟨3543407,3830366⟩,
  ⟨3543370,3830334⟩,
  ⟨3543334,3830301⟩,
  ⟨3543297,3830269⟩,
  ⟨3543261,3830236⟩,
  ⟨3543225,3830204⟩
]

theorem screenB592400Block15136_15168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15136 screenB592400Boundary15168 screenB592400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15136 screenB592400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15168_15200 : List CellEndpoint := [
  ⟨3543188,3830171⟩,
  ⟨3543152,3830139⟩,
  ⟨3543116,3830106⟩,
  ⟨3543079,3830074⟩,
  ⟨3543043,3830042⟩,
  ⟨3543007,3830009⟩,
  ⟨3542970,3829977⟩,
  ⟨3542934,3829944⟩,
  ⟨3542898,3829912⟩,
  ⟨3542861,3829879⟩,
  ⟨3542825,3829847⟩,
  ⟨3542789,3829815⟩,
  ⟨3542752,3829782⟩,
  ⟨3542716,3829750⟩,
  ⟨3542680,3829717⟩,
  ⟨3542643,3829685⟩,
  ⟨3542607,3829652⟩,
  ⟨3542571,3829620⟩,
  ⟨3542534,3829588⟩,
  ⟨3542498,3829555⟩,
  ⟨3542462,3829523⟩,
  ⟨3542426,3829490⟩,
  ⟨3542389,3829458⟩,
  ⟨3542353,3829426⟩,
  ⟨3542317,3829393⟩,
  ⟨3542280,3829361⟩,
  ⟨3542244,3829328⟩,
  ⟨3542208,3829296⟩,
  ⟨3542171,3829264⟩,
  ⟨3542135,3829231⟩,
  ⟨3542099,3829199⟩,
  ⟨3542063,3829166⟩
]

theorem screenB592400Block15168_15200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15168 screenB592400Boundary15200 screenB592400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15168 screenB592400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15200_15232 : List CellEndpoint := [
  ⟨3542026,3829134⟩,
  ⟨3541990,3829102⟩,
  ⟨3541954,3829069⟩,
  ⟨3541917,3829037⟩,
  ⟨3541881,3829005⟩,
  ⟨3541845,3828972⟩,
  ⟨3541809,3828940⟩,
  ⟨3541772,3828907⟩,
  ⟨3541736,3828875⟩,
  ⟨3541700,3828843⟩,
  ⟨3541663,3828810⟩,
  ⟨3541627,3828778⟩,
  ⟨3541591,3828746⟩,
  ⟨3541555,3828713⟩,
  ⟨3541518,3828681⟩,
  ⟨3541482,3828649⟩,
  ⟨3541446,3828616⟩,
  ⟨3541410,3828584⟩,
  ⟨3541373,3828551⟩,
  ⟨3541337,3828519⟩,
  ⟨3541301,3828487⟩,
  ⟨3541265,3828454⟩,
  ⟨3541228,3828422⟩,
  ⟨3541192,3828390⟩,
  ⟨3541156,3828357⟩,
  ⟨3541120,3828325⟩,
  ⟨3541083,3828293⟩,
  ⟨3541047,3828260⟩,
  ⟨3541011,3828228⟩,
  ⟨3540975,3828196⟩,
  ⟨3540938,3828163⟩,
  ⟨3540902,3828131⟩
]

theorem screenB592400Block15200_15232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15200 screenB592400Boundary15232 screenB592400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15200 screenB592400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15232_15264 : List CellEndpoint := [
  ⟨3540866,3828099⟩,
  ⟨3540830,3828066⟩,
  ⟨3540793,3828034⟩,
  ⟨3540757,3828002⟩,
  ⟨3540721,3827969⟩,
  ⟨3540685,3827937⟩,
  ⟨3540649,3827905⟩,
  ⟨3540612,3827873⟩,
  ⟨3540576,3827840⟩,
  ⟨3540540,3827808⟩,
  ⟨3540504,3827776⟩,
  ⟨3540467,3827743⟩,
  ⟨3540431,3827711⟩,
  ⟨3540395,3827679⟩,
  ⟨3540359,3827646⟩,
  ⟨3540323,3827614⟩,
  ⟨3540286,3827582⟩,
  ⟨3540250,3827550⟩,
  ⟨3540214,3827517⟩,
  ⟨3540178,3827485⟩,
  ⟨3540142,3827453⟩,
  ⟨3540105,3827420⟩,
  ⟨3540069,3827388⟩,
  ⟨3540033,3827356⟩,
  ⟨3539997,3827324⟩,
  ⟨3539961,3827291⟩,
  ⟨3539924,3827259⟩,
  ⟨3539888,3827227⟩,
  ⟨3539852,3827194⟩,
  ⟨3539816,3827162⟩,
  ⟨3539780,3827130⟩,
  ⟨3539743,3827098⟩
]

theorem screenB592400Block15232_15264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15232 screenB592400Boundary15264 screenB592400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15232 screenB592400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15264_15296 : List CellEndpoint := [
  ⟨3539707,3827065⟩,
  ⟨3539671,3827033⟩,
  ⟨3539635,3827001⟩,
  ⟨3539599,3826969⟩,
  ⟨3539563,3826936⟩,
  ⟨3539526,3826904⟩,
  ⟨3539490,3826872⟩,
  ⟨3539454,3826840⟩,
  ⟨3539418,3826807⟩,
  ⟨3539382,3826775⟩,
  ⟨3539346,3826743⟩,
  ⟨3539309,3826711⟩,
  ⟨3539273,3826678⟩,
  ⟨3539237,3826646⟩,
  ⟨3539201,3826614⟩,
  ⟨3539165,3826582⟩,
  ⟨3539129,3826549⟩,
  ⟨3539093,3826517⟩,
  ⟨3539056,3826485⟩,
  ⟨3539020,3826453⟩,
  ⟨3538984,3826420⟩,
  ⟨3538948,3826388⟩,
  ⟨3538912,3826356⟩,
  ⟨3538876,3826324⟩,
  ⟨3538840,3826292⟩,
  ⟨3538803,3826259⟩,
  ⟨3538767,3826227⟩,
  ⟨3538731,3826195⟩,
  ⟨3538695,3826163⟩,
  ⟨3538659,3826130⟩,
  ⟨3538623,3826098⟩,
  ⟨3538587,3826066⟩
]

theorem screenB592400Block15264_15296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15264 screenB592400Boundary15296 screenB592400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15264 screenB592400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15296_15328 : List CellEndpoint := [
  ⟨3538551,3826034⟩,
  ⟨3538515,3826002⟩,
  ⟨3538478,3825969⟩,
  ⟨3538442,3825937⟩,
  ⟨3538406,3825905⟩,
  ⟨3538370,3825873⟩,
  ⟨3538334,3825841⟩,
  ⟨3538298,3825808⟩,
  ⟨3538262,3825776⟩,
  ⟨3538226,3825744⟩,
  ⟨3538190,3825712⟩,
  ⟨3538154,3825680⟩,
  ⟨3538117,3825647⟩,
  ⟨3538081,3825615⟩,
  ⟨3538045,3825583⟩,
  ⟨3538009,3825551⟩,
  ⟨3537973,3825519⟩,
  ⟨3537937,3825487⟩,
  ⟨3537901,3825454⟩,
  ⟨3537865,3825422⟩,
  ⟨3537829,3825390⟩,
  ⟨3537793,3825358⟩,
  ⟨3537757,3825326⟩,
  ⟨3537721,3825294⟩,
  ⟨3537684,3825261⟩,
  ⟨3537648,3825229⟩,
  ⟨3537612,3825197⟩,
  ⟨3537576,3825165⟩,
  ⟨3537540,3825133⟩,
  ⟨3537504,3825101⟩,
  ⟨3537468,3825069⟩,
  ⟨3537432,3825036⟩
]

theorem screenB592400Block15296_15328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15296 screenB592400Boundary15328 screenB592400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15296 screenB592400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15328_15360 : List CellEndpoint := [
  ⟨3537396,3825004⟩,
  ⟨3537360,3824972⟩,
  ⟨3537324,3824940⟩,
  ⟨3537288,3824908⟩,
  ⟨3537252,3824876⟩,
  ⟨3537216,3824844⟩,
  ⟨3537180,3824811⟩,
  ⟨3537144,3824779⟩,
  ⟨3537108,3824747⟩,
  ⟨3537072,3824715⟩,
  ⟨3537036,3824683⟩,
  ⟨3536999,3824651⟩,
  ⟨3536963,3824619⟩,
  ⟨3536927,3824586⟩,
  ⟨3536891,3824554⟩,
  ⟨3536855,3824522⟩,
  ⟨3536819,3824490⟩,
  ⟨3536783,3824458⟩,
  ⟨3536747,3824426⟩,
  ⟨3536711,3824394⟩,
  ⟨3536675,3824362⟩,
  ⟨3536639,3824330⟩,
  ⟨3536603,3824297⟩,
  ⟨3536567,3824265⟩,
  ⟨3536531,3824233⟩,
  ⟨3536495,3824201⟩,
  ⟨3536459,3824169⟩,
  ⟨3536423,3824137⟩,
  ⟨3536387,3824105⟩,
  ⟨3536351,3824073⟩,
  ⟨3536315,3824041⟩,
  ⟨3536279,3824009⟩
]

theorem screenB592400Block15328_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15328 screenB592400Boundary15360 screenB592400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15328 screenB592400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14336_14400 : List CellEndpoint := screenB592400Rows14336_14368++screenB592400Rows14368_14400
theorem screenB592400Block14336_14400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary14400 screenB592400Rows14336_14400 :=
  screenB592400Block14336_14368.append screenB592400Block14368_14400

def screenB592400Rows14400_14464 : List CellEndpoint := screenB592400Rows14400_14432++screenB592400Rows14432_14464
theorem screenB592400Block14400_14464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14400 screenB592400Boundary14464 screenB592400Rows14400_14464 :=
  screenB592400Block14400_14432.append screenB592400Block14432_14464

def screenB592400Rows14336_14464 : List CellEndpoint := screenB592400Rows14336_14400++screenB592400Rows14400_14464
theorem screenB592400Block14336_14464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary14464 screenB592400Rows14336_14464 :=
  screenB592400Block14336_14400.append screenB592400Block14400_14464

def screenB592400Rows14464_14528 : List CellEndpoint := screenB592400Rows14464_14496++screenB592400Rows14496_14528
theorem screenB592400Block14464_14528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14464 screenB592400Boundary14528 screenB592400Rows14464_14528 :=
  screenB592400Block14464_14496.append screenB592400Block14496_14528

def screenB592400Rows14528_14592 : List CellEndpoint := screenB592400Rows14528_14560++screenB592400Rows14560_14592
theorem screenB592400Block14528_14592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14528 screenB592400Boundary14592 screenB592400Rows14528_14592 :=
  screenB592400Block14528_14560.append screenB592400Block14560_14592

def screenB592400Rows14464_14592 : List CellEndpoint := screenB592400Rows14464_14528++screenB592400Rows14528_14592
theorem screenB592400Block14464_14592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14464 screenB592400Boundary14592 screenB592400Rows14464_14592 :=
  screenB592400Block14464_14528.append screenB592400Block14528_14592

def screenB592400Rows14336_14592 : List CellEndpoint := screenB592400Rows14336_14464++screenB592400Rows14464_14592
theorem screenB592400Block14336_14592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary14592 screenB592400Rows14336_14592 :=
  screenB592400Block14336_14464.append screenB592400Block14464_14592

def screenB592400Rows14592_14656 : List CellEndpoint := screenB592400Rows14592_14624++screenB592400Rows14624_14656
theorem screenB592400Block14592_14656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14592 screenB592400Boundary14656 screenB592400Rows14592_14656 :=
  screenB592400Block14592_14624.append screenB592400Block14624_14656

def screenB592400Rows14656_14720 : List CellEndpoint := screenB592400Rows14656_14688++screenB592400Rows14688_14720
theorem screenB592400Block14656_14720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14656 screenB592400Boundary14720 screenB592400Rows14656_14720 :=
  screenB592400Block14656_14688.append screenB592400Block14688_14720

def screenB592400Rows14592_14720 : List CellEndpoint := screenB592400Rows14592_14656++screenB592400Rows14656_14720
theorem screenB592400Block14592_14720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14592 screenB592400Boundary14720 screenB592400Rows14592_14720 :=
  screenB592400Block14592_14656.append screenB592400Block14656_14720

def screenB592400Rows14720_14784 : List CellEndpoint := screenB592400Rows14720_14752++screenB592400Rows14752_14784
theorem screenB592400Block14720_14784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14720 screenB592400Boundary14784 screenB592400Rows14720_14784 :=
  screenB592400Block14720_14752.append screenB592400Block14752_14784

def screenB592400Rows14784_14848 : List CellEndpoint := screenB592400Rows14784_14816++screenB592400Rows14816_14848
theorem screenB592400Block14784_14848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14784 screenB592400Boundary14848 screenB592400Rows14784_14848 :=
  screenB592400Block14784_14816.append screenB592400Block14816_14848

def screenB592400Rows14720_14848 : List CellEndpoint := screenB592400Rows14720_14784++screenB592400Rows14784_14848
theorem screenB592400Block14720_14848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14720 screenB592400Boundary14848 screenB592400Rows14720_14848 :=
  screenB592400Block14720_14784.append screenB592400Block14784_14848

def screenB592400Rows14592_14848 : List CellEndpoint := screenB592400Rows14592_14720++screenB592400Rows14720_14848
theorem screenB592400Block14592_14848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14592 screenB592400Boundary14848 screenB592400Rows14592_14848 :=
  screenB592400Block14592_14720.append screenB592400Block14720_14848

def screenB592400Rows14336_14848 : List CellEndpoint := screenB592400Rows14336_14592++screenB592400Rows14592_14848
theorem screenB592400Block14336_14848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary14848 screenB592400Rows14336_14848 :=
  screenB592400Block14336_14592.append screenB592400Block14592_14848

def screenB592400Rows14848_14912 : List CellEndpoint := screenB592400Rows14848_14880++screenB592400Rows14880_14912
theorem screenB592400Block14848_14912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14848 screenB592400Boundary14912 screenB592400Rows14848_14912 :=
  screenB592400Block14848_14880.append screenB592400Block14880_14912

def screenB592400Rows14912_14976 : List CellEndpoint := screenB592400Rows14912_14944++screenB592400Rows14944_14976
theorem screenB592400Block14912_14976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14912 screenB592400Boundary14976 screenB592400Rows14912_14976 :=
  screenB592400Block14912_14944.append screenB592400Block14944_14976

def screenB592400Rows14848_14976 : List CellEndpoint := screenB592400Rows14848_14912++screenB592400Rows14912_14976
theorem screenB592400Block14848_14976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14848 screenB592400Boundary14976 screenB592400Rows14848_14976 :=
  screenB592400Block14848_14912.append screenB592400Block14912_14976

def screenB592400Rows14976_15040 : List CellEndpoint := screenB592400Rows14976_15008++screenB592400Rows15008_15040
theorem screenB592400Block14976_15040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14976 screenB592400Boundary15040 screenB592400Rows14976_15040 :=
  screenB592400Block14976_15008.append screenB592400Block15008_15040

def screenB592400Rows15040_15104 : List CellEndpoint := screenB592400Rows15040_15072++screenB592400Rows15072_15104
theorem screenB592400Block15040_15104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15040 screenB592400Boundary15104 screenB592400Rows15040_15104 :=
  screenB592400Block15040_15072.append screenB592400Block15072_15104

def screenB592400Rows14976_15104 : List CellEndpoint := screenB592400Rows14976_15040++screenB592400Rows15040_15104
theorem screenB592400Block14976_15104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14976 screenB592400Boundary15104 screenB592400Rows14976_15104 :=
  screenB592400Block14976_15040.append screenB592400Block15040_15104

def screenB592400Rows14848_15104 : List CellEndpoint := screenB592400Rows14848_14976++screenB592400Rows14976_15104
theorem screenB592400Block14848_15104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14848 screenB592400Boundary15104 screenB592400Rows14848_15104 :=
  screenB592400Block14848_14976.append screenB592400Block14976_15104

def screenB592400Rows15104_15168 : List CellEndpoint := screenB592400Rows15104_15136++screenB592400Rows15136_15168
theorem screenB592400Block15104_15168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15104 screenB592400Boundary15168 screenB592400Rows15104_15168 :=
  screenB592400Block15104_15136.append screenB592400Block15136_15168

def screenB592400Rows15168_15232 : List CellEndpoint := screenB592400Rows15168_15200++screenB592400Rows15200_15232
theorem screenB592400Block15168_15232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15168 screenB592400Boundary15232 screenB592400Rows15168_15232 :=
  screenB592400Block15168_15200.append screenB592400Block15200_15232

def screenB592400Rows15104_15232 : List CellEndpoint := screenB592400Rows15104_15168++screenB592400Rows15168_15232
theorem screenB592400Block15104_15232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15104 screenB592400Boundary15232 screenB592400Rows15104_15232 :=
  screenB592400Block15104_15168.append screenB592400Block15168_15232

def screenB592400Rows15232_15296 : List CellEndpoint := screenB592400Rows15232_15264++screenB592400Rows15264_15296
theorem screenB592400Block15232_15296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15232 screenB592400Boundary15296 screenB592400Rows15232_15296 :=
  screenB592400Block15232_15264.append screenB592400Block15264_15296

def screenB592400Rows15296_15360 : List CellEndpoint := screenB592400Rows15296_15328++screenB592400Rows15328_15360
theorem screenB592400Block15296_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15296 screenB592400Boundary15360 screenB592400Rows15296_15360 :=
  screenB592400Block15296_15328.append screenB592400Block15328_15360

def screenB592400Rows15232_15360 : List CellEndpoint := screenB592400Rows15232_15296++screenB592400Rows15296_15360
theorem screenB592400Block15232_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15232 screenB592400Boundary15360 screenB592400Rows15232_15360 :=
  screenB592400Block15232_15296.append screenB592400Block15296_15360

def screenB592400Rows15104_15360 : List CellEndpoint := screenB592400Rows15104_15232++screenB592400Rows15232_15360
theorem screenB592400Block15104_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15104 screenB592400Boundary15360 screenB592400Rows15104_15360 :=
  screenB592400Block15104_15232.append screenB592400Block15232_15360

def screenB592400Rows14848_15360 : List CellEndpoint := screenB592400Rows14848_15104++screenB592400Rows15104_15360
theorem screenB592400Block14848_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14848 screenB592400Boundary15360 screenB592400Rows14848_15360 :=
  screenB592400Block14848_15104.append screenB592400Block15104_15360

def screenB592400Rows14336_15360 : List CellEndpoint := screenB592400Rows14336_14848++screenB592400Rows14848_15360
theorem screenB592400Block14336_15360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary15360 screenB592400Rows14336_15360 :=
  screenB592400Block14336_14848.append screenB592400Block14848_15360

end V8.RealModel.ScreenGrid
