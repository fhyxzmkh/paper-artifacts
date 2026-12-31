import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows15360_15392 : List CellEndpoint := [
  ⟨3238179,3549481⟩,
  ⟨3238140,3549447⟩,
  ⟨3238100,3549413⟩,
  ⟨3238061,3549378⟩,
  ⟨3238022,3549344⟩,
  ⟨3237983,3549310⟩,
  ⟨3237944,3549276⟩,
  ⟨3237904,3549241⟩,
  ⟨3237865,3549207⟩,
  ⟨3237826,3549173⟩,
  ⟨3237787,3549139⟩,
  ⟨3237748,3549104⟩,
  ⟨3237708,3549070⟩,
  ⟨3237669,3549036⟩,
  ⟨3237630,3549002⟩,
  ⟨3237591,3548967⟩,
  ⟨3237552,3548933⟩,
  ⟨3237512,3548899⟩,
  ⟨3237473,3548865⟩,
  ⟨3237434,3548830⟩,
  ⟨3237395,3548796⟩,
  ⟨3237356,3548762⟩,
  ⟨3237317,3548728⟩,
  ⟨3237277,3548693⟩,
  ⟨3237238,3548659⟩,
  ⟨3237199,3548625⟩,
  ⟨3237160,3548591⟩,
  ⟨3237121,3548556⟩,
  ⟨3237082,3548522⟩,
  ⟨3237042,3548488⟩,
  ⟨3237003,3548454⟩,
  ⟨3236964,3548419⟩
]

theorem screenA213700Block15360_15392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary15392 screenA213700Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15360 screenA213700Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15392_15424 : List CellEndpoint := [
  ⟨3236925,3548385⟩,
  ⟨3236886,3548351⟩,
  ⟨3236847,3548317⟩,
  ⟨3236807,3548283⟩,
  ⟨3236768,3548248⟩,
  ⟨3236729,3548214⟩,
  ⟨3236690,3548180⟩,
  ⟨3236651,3548146⟩,
  ⟨3236612,3548112⟩,
  ⟨3236573,3548077⟩,
  ⟨3236533,3548043⟩,
  ⟨3236494,3548009⟩,
  ⟨3236455,3547975⟩,
  ⟨3236416,3547941⟩,
  ⟨3236377,3547906⟩,
  ⟨3236338,3547872⟩,
  ⟨3236299,3547838⟩,
  ⟨3236260,3547804⟩,
  ⟨3236220,3547770⟩,
  ⟨3236181,3547735⟩,
  ⟨3236142,3547701⟩,
  ⟨3236103,3547667⟩,
  ⟨3236064,3547633⟩,
  ⟨3236025,3547599⟩,
  ⟨3235986,3547565⟩,
  ⟨3235947,3547530⟩,
  ⟨3235908,3547496⟩,
  ⟨3235868,3547462⟩,
  ⟨3235829,3547428⟩,
  ⟨3235790,3547394⟩,
  ⟨3235751,3547359⟩,
  ⟨3235712,3547325⟩
]

theorem screenA213700Block15392_15424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15392 screenA213700Boundary15424 screenA213700Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15392 screenA213700Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15424_15456 : List CellEndpoint := [
  ⟨3235673,3547291⟩,
  ⟨3235634,3547257⟩,
  ⟨3235595,3547223⟩,
  ⟨3235556,3547189⟩,
  ⟨3235517,3547155⟩,
  ⟨3235477,3547120⟩,
  ⟨3235438,3547086⟩,
  ⟨3235399,3547052⟩,
  ⟨3235360,3547018⟩,
  ⟨3235321,3546984⟩,
  ⟨3235282,3546950⟩,
  ⟨3235243,3546916⟩,
  ⟨3235204,3546881⟩,
  ⟨3235165,3546847⟩,
  ⟨3235126,3546813⟩,
  ⟨3235087,3546779⟩,
  ⟨3235048,3546745⟩,
  ⟨3235009,3546711⟩,
  ⟨3234970,3546677⟩,
  ⟨3234931,3546642⟩,
  ⟨3234891,3546608⟩,
  ⟨3234852,3546574⟩,
  ⟨3234813,3546540⟩,
  ⟨3234774,3546506⟩,
  ⟨3234735,3546472⟩,
  ⟨3234696,3546438⟩,
  ⟨3234657,3546404⟩,
  ⟨3234618,3546370⟩,
  ⟨3234579,3546335⟩,
  ⟨3234540,3546301⟩,
  ⟨3234501,3546267⟩,
  ⟨3234462,3546233⟩
]

theorem screenA213700Block15424_15456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15424 screenA213700Boundary15456 screenA213700Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15424 screenA213700Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15456_15488 : List CellEndpoint := [
  ⟨3234423,3546199⟩,
  ⟨3234384,3546165⟩,
  ⟨3234345,3546131⟩,
  ⟨3234306,3546097⟩,
  ⟨3234267,3546063⟩,
  ⟨3234228,3546029⟩,
  ⟨3234189,3545995⟩,
  ⟨3234150,3545960⟩,
  ⟨3234111,3545926⟩,
  ⟨3234072,3545892⟩,
  ⟨3234033,3545858⟩,
  ⟨3233994,3545824⟩,
  ⟨3233955,3545790⟩,
  ⟨3233916,3545756⟩,
  ⟨3233877,3545722⟩,
  ⟨3233838,3545688⟩,
  ⟨3233799,3545654⟩,
  ⟨3233760,3545620⟩,
  ⟨3233721,3545586⟩,
  ⟨3233682,3545552⟩,
  ⟨3233643,3545517⟩,
  ⟨3233604,3545483⟩,
  ⟨3233565,3545449⟩,
  ⟨3233526,3545415⟩,
  ⟨3233487,3545381⟩,
  ⟨3233448,3545347⟩,
  ⟨3233409,3545313⟩,
  ⟨3233370,3545279⟩,
  ⟨3233331,3545245⟩,
  ⟨3233292,3545211⟩,
  ⟨3233253,3545177⟩,
  ⟨3233214,3545143⟩
]

theorem screenA213700Block15456_15488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15456 screenA213700Boundary15488 screenA213700Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15456 screenA213700Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15488_15520 : List CellEndpoint := [
  ⟨3233175,3545109⟩,
  ⟨3233136,3545075⟩,
  ⟨3233097,3545041⟩,
  ⟨3233058,3545007⟩,
  ⟨3233019,3544973⟩,
  ⟨3232980,3544939⟩,
  ⟨3232941,3544905⟩,
  ⟨3232902,3544871⟩,
  ⟨3232863,3544837⟩,
  ⟨3232824,3544803⟩,
  ⟨3232785,3544769⟩,
  ⟨3232746,3544735⟩,
  ⟨3232707,3544701⟩,
  ⟨3232668,3544667⟩,
  ⟨3232629,3544633⟩,
  ⟨3232591,3544599⟩,
  ⟨3232552,3544565⟩,
  ⟨3232513,3544531⟩,
  ⟨3232474,3544497⟩,
  ⟨3232435,3544463⟩,
  ⟨3232396,3544429⟩,
  ⟨3232357,3544395⟩,
  ⟨3232318,3544361⟩,
  ⟨3232279,3544327⟩,
  ⟨3232240,3544293⟩,
  ⟨3232201,3544259⟩,
  ⟨3232162,3544225⟩,
  ⟨3232123,3544191⟩,
  ⟨3232084,3544157⟩,
  ⟨3232045,3544123⟩,
  ⟨3232007,3544089⟩,
  ⟨3231968,3544055⟩
]

theorem screenA213700Block15488_15520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15488 screenA213700Boundary15520 screenA213700Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15488 screenA213700Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15520_15552 : List CellEndpoint := [
  ⟨3231929,3544021⟩,
  ⟨3231890,3543987⟩,
  ⟨3231851,3543953⟩,
  ⟨3231812,3543919⟩,
  ⟨3231773,3543885⟩,
  ⟨3231734,3543851⟩,
  ⟨3231695,3543817⟩,
  ⟨3231656,3543783⟩,
  ⟨3231617,3543749⟩,
  ⟨3231579,3543715⟩,
  ⟨3231540,3543681⟩,
  ⟨3231501,3543647⟩,
  ⟨3231462,3543613⟩,
  ⟨3231423,3543579⟩,
  ⟨3231384,3543545⟩,
  ⟨3231345,3543511⟩,
  ⟨3231306,3543477⟩,
  ⟨3231267,3543443⟩,
  ⟨3231229,3543409⟩,
  ⟨3231190,3543376⟩,
  ⟨3231151,3543342⟩,
  ⟨3231112,3543308⟩,
  ⟨3231073,3543274⟩,
  ⟨3231034,3543240⟩,
  ⟨3230995,3543206⟩,
  ⟨3230956,3543172⟩,
  ⟨3230918,3543138⟩,
  ⟨3230879,3543104⟩,
  ⟨3230840,3543070⟩,
  ⟨3230801,3543036⟩,
  ⟨3230762,3543002⟩,
  ⟨3230723,3542968⟩
]

theorem screenA213700Block15520_15552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15520 screenA213700Boundary15552 screenA213700Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15520 screenA213700Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15552_15584 : List CellEndpoint := [
  ⟨3230684,3542935⟩,
  ⟨3230646,3542901⟩,
  ⟨3230607,3542867⟩,
  ⟨3230568,3542833⟩,
  ⟨3230529,3542799⟩,
  ⟨3230490,3542765⟩,
  ⟨3230451,3542731⟩,
  ⟨3230413,3542697⟩,
  ⟨3230374,3542663⟩,
  ⟨3230335,3542629⟩,
  ⟨3230296,3542595⟩,
  ⟨3230257,3542562⟩,
  ⟨3230218,3542528⟩,
  ⟨3230180,3542494⟩,
  ⟨3230141,3542460⟩,
  ⟨3230102,3542426⟩,
  ⟨3230063,3542392⟩,
  ⟨3230024,3542358⟩,
  ⟨3229985,3542324⟩,
  ⟨3229947,3542290⟩,
  ⟨3229908,3542257⟩,
  ⟨3229869,3542223⟩,
  ⟨3229830,3542189⟩,
  ⟨3229791,3542155⟩,
  ⟨3229752,3542121⟩,
  ⟨3229714,3542087⟩,
  ⟨3229675,3542053⟩,
  ⟨3229636,3542019⟩,
  ⟨3229597,3541986⟩,
  ⟨3229558,3541952⟩,
  ⟨3229520,3541918⟩,
  ⟨3229481,3541884⟩
]

theorem screenA213700Block15552_15584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15552 screenA213700Boundary15584 screenA213700Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15552 screenA213700Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15584_15616 : List CellEndpoint := [
  ⟨3229442,3541850⟩,
  ⟨3229403,3541816⟩,
  ⟨3229364,3541782⟩,
  ⟨3229326,3541749⟩,
  ⟨3229287,3541715⟩,
  ⟨3229248,3541681⟩,
  ⟨3229209,3541647⟩,
  ⟨3229170,3541613⟩,
  ⟨3229132,3541579⟩,
  ⟨3229093,3541546⟩,
  ⟨3229054,3541512⟩,
  ⟨3229015,3541478⟩,
  ⟨3228977,3541444⟩,
  ⟨3228938,3541410⟩,
  ⟨3228899,3541376⟩,
  ⟨3228860,3541343⟩,
  ⟨3228822,3541309⟩,
  ⟨3228783,3541275⟩,
  ⟨3228744,3541241⟩,
  ⟨3228705,3541207⟩,
  ⟨3228666,3541173⟩,
  ⟨3228628,3541140⟩,
  ⟨3228589,3541106⟩,
  ⟨3228550,3541072⟩,
  ⟨3228511,3541038⟩,
  ⟨3228473,3541004⟩,
  ⟨3228434,3540971⟩,
  ⟨3228395,3540937⟩,
  ⟨3228356,3540903⟩,
  ⟨3228318,3540869⟩,
  ⟨3228279,3540835⟩,
  ⟨3228240,3540802⟩
]

theorem screenA213700Block15584_15616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15584 screenA213700Boundary15616 screenA213700Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15584 screenA213700Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15616_15648 : List CellEndpoint := [
  ⟨3228202,3540768⟩,
  ⟨3228163,3540734⟩,
  ⟨3228124,3540700⟩,
  ⟨3228085,3540666⟩,
  ⟨3228047,3540633⟩,
  ⟨3228008,3540599⟩,
  ⟨3227969,3540565⟩,
  ⟨3227930,3540531⟩,
  ⟨3227892,3540498⟩,
  ⟨3227853,3540464⟩,
  ⟨3227814,3540430⟩,
  ⟨3227775,3540396⟩,
  ⟨3227737,3540362⟩,
  ⟨3227698,3540329⟩,
  ⟨3227659,3540295⟩,
  ⟨3227621,3540261⟩,
  ⟨3227582,3540227⟩,
  ⟨3227543,3540194⟩,
  ⟨3227504,3540160⟩,
  ⟨3227466,3540126⟩,
  ⟨3227427,3540092⟩,
  ⟨3227388,3540059⟩,
  ⟨3227350,3540025⟩,
  ⟨3227311,3539991⟩,
  ⟨3227272,3539957⟩,
  ⟨3227234,3539924⟩,
  ⟨3227195,3539890⟩,
  ⟨3227156,3539856⟩,
  ⟨3227118,3539822⟩,
  ⟨3227079,3539789⟩,
  ⟨3227040,3539755⟩,
  ⟨3227001,3539721⟩
]

theorem screenA213700Block15616_15648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15616 screenA213700Boundary15648 screenA213700Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15616 screenA213700Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15648_15680 : List CellEndpoint := [
  ⟨3226963,3539687⟩,
  ⟨3226924,3539654⟩,
  ⟨3226885,3539620⟩,
  ⟨3226847,3539586⟩,
  ⟨3226808,3539552⟩,
  ⟨3226769,3539519⟩,
  ⟨3226731,3539485⟩,
  ⟨3226692,3539451⟩,
  ⟨3226653,3539418⟩,
  ⟨3226615,3539384⟩,
  ⟨3226576,3539350⟩,
  ⟨3226537,3539316⟩,
  ⟨3226499,3539283⟩,
  ⟨3226460,3539249⟩,
  ⟨3226421,3539215⟩,
  ⟨3226383,3539182⟩,
  ⟨3226344,3539148⟩,
  ⟨3226305,3539114⟩,
  ⟨3226267,3539080⟩,
  ⟨3226228,3539047⟩,
  ⟨3226190,3539013⟩,
  ⟨3226151,3538979⟩,
  ⟨3226112,3538946⟩,
  ⟨3226074,3538912⟩,
  ⟨3226035,3538878⟩,
  ⟨3225996,3538845⟩,
  ⟨3225958,3538811⟩,
  ⟨3225919,3538777⟩,
  ⟨3225880,3538744⟩,
  ⟨3225842,3538710⟩,
  ⟨3225803,3538676⟩,
  ⟨3225765,3538643⟩
]

theorem screenA213700Block15648_15680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15648 screenA213700Boundary15680 screenA213700Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15648 screenA213700Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15680_15712 : List CellEndpoint := [
  ⟨3225726,3538609⟩,
  ⟨3225687,3538575⟩,
  ⟨3225649,3538542⟩,
  ⟨3225610,3538508⟩,
  ⟨3225571,3538474⟩,
  ⟨3225533,3538441⟩,
  ⟨3225494,3538407⟩,
  ⟨3225456,3538373⟩,
  ⟨3225417,3538340⟩,
  ⟨3225378,3538306⟩,
  ⟨3225340,3538272⟩,
  ⟨3225301,3538239⟩,
  ⟨3225263,3538205⟩,
  ⟨3225224,3538171⟩,
  ⟨3225185,3538138⟩,
  ⟨3225147,3538104⟩,
  ⟨3225108,3538070⟩,
  ⟨3225070,3538037⟩,
  ⟨3225031,3538003⟩,
  ⟨3224992,3537969⟩,
  ⟨3224954,3537936⟩,
  ⟨3224915,3537902⟩,
  ⟨3224877,3537868⟩,
  ⟨3224838,3537835⟩,
  ⟨3224800,3537801⟩,
  ⟨3224761,3537768⟩,
  ⟨3224722,3537734⟩,
  ⟨3224684,3537700⟩,
  ⟨3224645,3537667⟩,
  ⟨3224607,3537633⟩,
  ⟨3224568,3537599⟩,
  ⟨3224530,3537566⟩
]

theorem screenA213700Block15680_15712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15680 screenA213700Boundary15712 screenA213700Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15680 screenA213700Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15712_15744 : List CellEndpoint := [
  ⟨3224491,3537532⟩,
  ⟨3224452,3537499⟩,
  ⟨3224414,3537465⟩,
  ⟨3224375,3537431⟩,
  ⟨3224337,3537398⟩,
  ⟨3224298,3537364⟩,
  ⟨3224260,3537331⟩,
  ⟨3224221,3537297⟩,
  ⟨3224183,3537263⟩,
  ⟨3224144,3537230⟩,
  ⟨3224105,3537196⟩,
  ⟨3224067,3537163⟩,
  ⟨3224028,3537129⟩,
  ⟨3223990,3537095⟩,
  ⟨3223951,3537062⟩,
  ⟨3223913,3537028⟩,
  ⟨3223874,3536995⟩,
  ⟨3223836,3536961⟩,
  ⟨3223797,3536927⟩,
  ⟨3223759,3536894⟩,
  ⟨3223720,3536860⟩,
  ⟨3223682,3536827⟩,
  ⟨3223643,3536793⟩,
  ⟨3223605,3536760⟩,
  ⟨3223566,3536726⟩,
  ⟨3223528,3536692⟩,
  ⟨3223489,3536659⟩,
  ⟨3223451,3536625⟩,
  ⟨3223412,3536592⟩,
  ⟨3223373,3536558⟩,
  ⟨3223335,3536525⟩,
  ⟨3223296,3536491⟩
]

theorem screenA213700Block15712_15744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15712 screenA213700Boundary15744 screenA213700Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15712 screenA213700Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15744_15776 : List CellEndpoint := [
  ⟨3223258,3536458⟩,
  ⟨3223219,3536424⟩,
  ⟨3223181,3536390⟩,
  ⟨3223142,3536357⟩,
  ⟨3223104,3536323⟩,
  ⟨3223065,3536290⟩,
  ⟨3223027,3536256⟩,
  ⟨3222988,3536223⟩,
  ⟨3222950,3536189⟩,
  ⟨3222912,3536156⟩,
  ⟨3222873,3536122⟩,
  ⟨3222835,3536089⟩,
  ⟨3222796,3536055⟩,
  ⟨3222758,3536021⟩,
  ⟨3222719,3535988⟩,
  ⟨3222681,3535954⟩,
  ⟨3222642,3535921⟩,
  ⟨3222604,3535887⟩,
  ⟨3222565,3535854⟩,
  ⟨3222527,3535820⟩,
  ⟨3222488,3535787⟩,
  ⟨3222450,3535753⟩,
  ⟨3222411,3535720⟩,
  ⟨3222373,3535686⟩,
  ⟨3222334,3535653⟩,
  ⟨3222296,3535619⟩,
  ⟨3222257,3535586⟩,
  ⟨3222219,3535552⟩,
  ⟨3222180,3535519⟩,
  ⟨3222142,3535485⟩,
  ⟨3222104,3535452⟩,
  ⟨3222065,3535418⟩
]

theorem screenA213700Block15744_15776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15744 screenA213700Boundary15776 screenA213700Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15744 screenA213700Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15776_15808 : List CellEndpoint := [
  ⟨3222027,3535385⟩,
  ⟨3221988,3535351⟩,
  ⟨3221950,3535318⟩,
  ⟨3221911,3535284⟩,
  ⟨3221873,3535251⟩,
  ⟨3221834,3535217⟩,
  ⟨3221796,3535184⟩,
  ⟨3221757,3535150⟩,
  ⟨3221719,3535117⟩,
  ⟨3221681,3535083⟩,
  ⟨3221642,3535050⟩,
  ⟨3221604,3535016⟩,
  ⟨3221565,3534983⟩,
  ⟨3221527,3534949⟩,
  ⟨3221488,3534916⟩,
  ⟨3221450,3534882⟩,
  ⟨3221412,3534849⟩,
  ⟨3221373,3534816⟩,
  ⟨3221335,3534782⟩,
  ⟨3221296,3534749⟩,
  ⟨3221258,3534715⟩,
  ⟨3221219,3534682⟩,
  ⟨3221181,3534648⟩,
  ⟨3221143,3534615⟩,
  ⟨3221104,3534581⟩,
  ⟨3221066,3534548⟩,
  ⟨3221027,3534514⟩,
  ⟨3220989,3534481⟩,
  ⟨3220951,3534448⟩,
  ⟨3220912,3534414⟩,
  ⟨3220874,3534381⟩,
  ⟨3220835,3534347⟩
]

theorem screenA213700Block15776_15808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15776 screenA213700Boundary15808 screenA213700Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15776 screenA213700Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15808_15840 : List CellEndpoint := [
  ⟨3220797,3534314⟩,
  ⟨3220759,3534280⟩,
  ⟨3220720,3534247⟩,
  ⟨3220682,3534213⟩,
  ⟨3220643,3534180⟩,
  ⟨3220605,3534147⟩,
  ⟨3220567,3534113⟩,
  ⟨3220528,3534080⟩,
  ⟨3220490,3534046⟩,
  ⟨3220452,3534013⟩,
  ⟨3220413,3533980⟩,
  ⟨3220375,3533946⟩,
  ⟨3220336,3533913⟩,
  ⟨3220298,3533879⟩,
  ⟨3220260,3533846⟩,
  ⟨3220221,3533812⟩,
  ⟨3220183,3533779⟩,
  ⟨3220145,3533746⟩,
  ⟨3220106,3533712⟩,
  ⟨3220068,3533679⟩,
  ⟨3220030,3533645⟩,
  ⟨3219991,3533612⟩,
  ⟨3219953,3533579⟩,
  ⟨3219914,3533545⟩,
  ⟨3219876,3533512⟩,
  ⟨3219838,3533478⟩,
  ⟨3219799,3533445⟩,
  ⟨3219761,3533412⟩,
  ⟨3219723,3533378⟩,
  ⟨3219684,3533345⟩,
  ⟨3219646,3533312⟩,
  ⟨3219608,3533278⟩
]

theorem screenA213700Block15808_15840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15808 screenA213700Boundary15840 screenA213700Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15808 screenA213700Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15840_15872 : List CellEndpoint := [
  ⟨3219569,3533245⟩,
  ⟨3219531,3533211⟩,
  ⟨3219493,3533178⟩,
  ⟨3219454,3533145⟩,
  ⟨3219416,3533111⟩,
  ⟨3219378,3533078⟩,
  ⟨3219339,3533045⟩,
  ⟨3219301,3533011⟩,
  ⟨3219263,3532978⟩,
  ⟨3219224,3532944⟩,
  ⟨3219186,3532911⟩,
  ⟨3219148,3532878⟩,
  ⟨3219109,3532844⟩,
  ⟨3219071,3532811⟩,
  ⟨3219033,3532778⟩,
  ⟨3218995,3532744⟩,
  ⟨3218956,3532711⟩,
  ⟨3218918,3532678⟩,
  ⟨3218880,3532644⟩,
  ⟨3218841,3532611⟩,
  ⟨3218803,3532578⟩,
  ⟨3218765,3532544⟩,
  ⟨3218726,3532511⟩,
  ⟨3218688,3532478⟩,
  ⟨3218650,3532444⟩,
  ⟨3218612,3532411⟩,
  ⟨3218573,3532378⟩,
  ⟨3218535,3532344⟩,
  ⟨3218497,3532311⟩,
  ⟨3218458,3532278⟩,
  ⟨3218420,3532244⟩,
  ⟨3218382,3532211⟩
]

theorem screenA213700Block15840_15872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15840 screenA213700Boundary15872 screenA213700Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15840 screenA213700Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15360_15424 : List CellEndpoint := screenA213700Rows15360_15392++screenA213700Rows15392_15424
theorem screenA213700Block15360_15424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary15424 screenA213700Rows15360_15424 :=
  screenA213700Block15360_15392.append screenA213700Block15392_15424

def screenA213700Rows15424_15488 : List CellEndpoint := screenA213700Rows15424_15456++screenA213700Rows15456_15488
theorem screenA213700Block15424_15488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15424 screenA213700Boundary15488 screenA213700Rows15424_15488 :=
  screenA213700Block15424_15456.append screenA213700Block15456_15488

def screenA213700Rows15360_15488 : List CellEndpoint := screenA213700Rows15360_15424++screenA213700Rows15424_15488
theorem screenA213700Block15360_15488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary15488 screenA213700Rows15360_15488 :=
  screenA213700Block15360_15424.append screenA213700Block15424_15488

def screenA213700Rows15488_15552 : List CellEndpoint := screenA213700Rows15488_15520++screenA213700Rows15520_15552
theorem screenA213700Block15488_15552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15488 screenA213700Boundary15552 screenA213700Rows15488_15552 :=
  screenA213700Block15488_15520.append screenA213700Block15520_15552

def screenA213700Rows15552_15616 : List CellEndpoint := screenA213700Rows15552_15584++screenA213700Rows15584_15616
theorem screenA213700Block15552_15616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15552 screenA213700Boundary15616 screenA213700Rows15552_15616 :=
  screenA213700Block15552_15584.append screenA213700Block15584_15616

def screenA213700Rows15488_15616 : List CellEndpoint := screenA213700Rows15488_15552++screenA213700Rows15552_15616
theorem screenA213700Block15488_15616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15488 screenA213700Boundary15616 screenA213700Rows15488_15616 :=
  screenA213700Block15488_15552.append screenA213700Block15552_15616

def screenA213700Rows15360_15616 : List CellEndpoint := screenA213700Rows15360_15488++screenA213700Rows15488_15616
theorem screenA213700Block15360_15616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary15616 screenA213700Rows15360_15616 :=
  screenA213700Block15360_15488.append screenA213700Block15488_15616

def screenA213700Rows15616_15680 : List CellEndpoint := screenA213700Rows15616_15648++screenA213700Rows15648_15680
theorem screenA213700Block15616_15680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15616 screenA213700Boundary15680 screenA213700Rows15616_15680 :=
  screenA213700Block15616_15648.append screenA213700Block15648_15680

def screenA213700Rows15680_15744 : List CellEndpoint := screenA213700Rows15680_15712++screenA213700Rows15712_15744
theorem screenA213700Block15680_15744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15680 screenA213700Boundary15744 screenA213700Rows15680_15744 :=
  screenA213700Block15680_15712.append screenA213700Block15712_15744

def screenA213700Rows15616_15744 : List CellEndpoint := screenA213700Rows15616_15680++screenA213700Rows15680_15744
theorem screenA213700Block15616_15744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15616 screenA213700Boundary15744 screenA213700Rows15616_15744 :=
  screenA213700Block15616_15680.append screenA213700Block15680_15744

def screenA213700Rows15744_15808 : List CellEndpoint := screenA213700Rows15744_15776++screenA213700Rows15776_15808
theorem screenA213700Block15744_15808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15744 screenA213700Boundary15808 screenA213700Rows15744_15808 :=
  screenA213700Block15744_15776.append screenA213700Block15776_15808

def screenA213700Rows15808_15872 : List CellEndpoint := screenA213700Rows15808_15840++screenA213700Rows15840_15872
theorem screenA213700Block15808_15872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15808 screenA213700Boundary15872 screenA213700Rows15808_15872 :=
  screenA213700Block15808_15840.append screenA213700Block15840_15872

def screenA213700Rows15744_15872 : List CellEndpoint := screenA213700Rows15744_15808++screenA213700Rows15808_15872
theorem screenA213700Block15744_15872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15744 screenA213700Boundary15872 screenA213700Rows15744_15872 :=
  screenA213700Block15744_15808.append screenA213700Block15808_15872

def screenA213700Rows15616_15872 : List CellEndpoint := screenA213700Rows15616_15744++screenA213700Rows15744_15872
theorem screenA213700Block15616_15872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15616 screenA213700Boundary15872 screenA213700Rows15616_15872 :=
  screenA213700Block15616_15744.append screenA213700Block15744_15872

def screenA213700Rows15360_15872 : List CellEndpoint := screenA213700Rows15360_15616++screenA213700Rows15616_15872
theorem screenA213700Block15360_15872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary15872 screenA213700Rows15360_15872 :=
  screenA213700Block15360_15616.append screenA213700Block15616_15872

end V8.RealModel.ScreenGrid
