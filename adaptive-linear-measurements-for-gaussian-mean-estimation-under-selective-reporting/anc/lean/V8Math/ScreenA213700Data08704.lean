import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows08704_08736 : List CellEndpoint := [
  ⟨3558224,3838187⟩,
  ⟨3558163,3838131⟩,
  ⟨3558102,3838074⟩,
  ⟨3558041,3838018⟩,
  ⟨3557981,3837962⟩,
  ⟨3557920,3837905⟩,
  ⟨3557859,3837849⟩,
  ⟨3557798,3837792⟩,
  ⟨3557737,3837736⟩,
  ⟨3557676,3837680⟩,
  ⟨3557615,3837623⟩,
  ⟨3557554,3837567⟩,
  ⟨3557493,3837511⟩,
  ⟨3557432,3837454⟩,
  ⟨3557371,3837398⟩,
  ⟨3557310,3837341⟩,
  ⟨3557249,3837285⟩,
  ⟨3557189,3837229⟩,
  ⟨3557128,3837172⟩,
  ⟨3557067,3837116⟩,
  ⟨3557006,3837060⟩,
  ⟨3556945,3837003⟩,
  ⟨3556884,3836947⟩,
  ⟨3556823,3836891⟩,
  ⟨3556763,3836835⟩,
  ⟨3556702,3836778⟩,
  ⟨3556641,3836722⟩,
  ⟨3556580,3836666⟩,
  ⟨3556519,3836609⟩,
  ⟨3556458,3836553⟩,
  ⟨3556398,3836497⟩,
  ⟨3556337,3836441⟩
]

theorem screenA213700Block08704_08736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08704 screenA213700Boundary08736 screenA213700Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8704 screenA213700Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08736_08768 : List CellEndpoint := [
  ⟨3556276,3836384⟩,
  ⟨3556215,3836328⟩,
  ⟨3556154,3836272⟩,
  ⟨3556094,3836216⟩,
  ⟨3556033,3836159⟩,
  ⟨3555972,3836103⟩,
  ⟨3555911,3836047⟩,
  ⟨3555850,3835991⟩,
  ⟨3555790,3835935⟩,
  ⟨3555729,3835878⟩,
  ⟨3555668,3835822⟩,
  ⟨3555607,3835766⟩,
  ⟨3555547,3835710⟩,
  ⟨3555486,3835654⟩,
  ⟨3555425,3835597⟩,
  ⟨3555365,3835541⟩,
  ⟨3555304,3835485⟩,
  ⟨3555243,3835429⟩,
  ⟨3555182,3835373⟩,
  ⟨3555122,3835317⟩,
  ⟨3555061,3835260⟩,
  ⟨3555000,3835204⟩,
  ⟨3554940,3835148⟩,
  ⟨3554879,3835092⟩,
  ⟨3554818,3835036⟩,
  ⟨3554758,3834980⟩,
  ⟨3554697,3834924⟩,
  ⟨3554636,3834868⟩,
  ⟨3554576,3834812⟩,
  ⟨3554515,3834755⟩,
  ⟨3554455,3834699⟩,
  ⟨3554394,3834643⟩
]

theorem screenA213700Block08736_08768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08736 screenA213700Boundary08768 screenA213700Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8736 screenA213700Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08768_08800 : List CellEndpoint := [
  ⟨3554333,3834587⟩,
  ⟨3554273,3834531⟩,
  ⟨3554212,3834475⟩,
  ⟨3554151,3834419⟩,
  ⟨3554091,3834363⟩,
  ⟨3554030,3834307⟩,
  ⟨3553970,3834251⟩,
  ⟨3553909,3834195⟩,
  ⟨3553849,3834139⟩,
  ⟨3553788,3834083⟩,
  ⟨3553727,3834027⟩,
  ⟨3553667,3833971⟩,
  ⟨3553606,3833915⟩,
  ⟨3553546,3833859⟩,
  ⟨3553485,3833803⟩,
  ⟨3553425,3833747⟩,
  ⟨3553364,3833691⟩,
  ⟨3553304,3833635⟩,
  ⟨3553243,3833579⟩,
  ⟨3553183,3833523⟩,
  ⟨3553122,3833467⟩,
  ⟨3553062,3833411⟩,
  ⟨3553001,3833355⟩,
  ⟨3552941,3833299⟩,
  ⟨3552880,3833243⟩,
  ⟨3552820,3833187⟩,
  ⟨3552759,3833131⟩,
  ⟨3552699,3833075⟩,
  ⟨3552638,3833019⟩,
  ⟨3552578,3832964⟩,
  ⟨3552517,3832908⟩,
  ⟨3552457,3832852⟩
]

theorem screenA213700Block08768_08800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08768 screenA213700Boundary08800 screenA213700Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8768 screenA213700Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08800_08832 : List CellEndpoint := [
  ⟨3552397,3832796⟩,
  ⟨3552336,3832740⟩,
  ⟨3552276,3832684⟩,
  ⟨3552215,3832628⟩,
  ⟨3552155,3832572⟩,
  ⟨3552094,3832516⟩,
  ⟨3552034,3832461⟩,
  ⟨3551974,3832405⟩,
  ⟨3551913,3832349⟩,
  ⟨3551853,3832293⟩,
  ⟨3551793,3832237⟩,
  ⟨3551732,3832181⟩,
  ⟨3551672,3832126⟩,
  ⟨3551611,3832070⟩,
  ⟨3551551,3832014⟩,
  ⟨3551491,3831958⟩,
  ⟨3551430,3831902⟩,
  ⟨3551370,3831847⟩,
  ⟨3551310,3831791⟩,
  ⟨3551249,3831735⟩,
  ⟨3551189,3831679⟩,
  ⟨3551129,3831623⟩,
  ⟨3551068,3831568⟩,
  ⟨3551008,3831512⟩,
  ⟨3550948,3831456⟩,
  ⟨3550887,3831400⟩,
  ⟨3550827,3831345⟩,
  ⟨3550767,3831289⟩,
  ⟨3550707,3831233⟩,
  ⟨3550646,3831177⟩,
  ⟨3550586,3831122⟩,
  ⟨3550526,3831066⟩
]

theorem screenA213700Block08800_08832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08800 screenA213700Boundary08832 screenA213700Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8800 screenA213700Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08832_08864 : List CellEndpoint := [
  ⟨3550466,3831010⟩,
  ⟨3550405,3830955⟩,
  ⟨3550345,3830899⟩,
  ⟨3550285,3830843⟩,
  ⟨3550225,3830787⟩,
  ⟨3550164,3830732⟩,
  ⟨3550104,3830676⟩,
  ⟨3550044,3830620⟩,
  ⟨3549984,3830565⟩,
  ⟨3549923,3830509⟩,
  ⟨3549863,3830453⟩,
  ⟨3549803,3830398⟩,
  ⟨3549743,3830342⟩,
  ⟨3549683,3830286⟩,
  ⟨3549622,3830231⟩,
  ⟨3549562,3830175⟩,
  ⟨3549502,3830120⟩,
  ⟨3549442,3830064⟩,
  ⟨3549382,3830008⟩,
  ⟨3549322,3829953⟩,
  ⟨3549262,3829897⟩,
  ⟨3549201,3829842⟩,
  ⟨3549141,3829786⟩,
  ⟨3549081,3829730⟩,
  ⟨3549021,3829675⟩,
  ⟨3548961,3829619⟩,
  ⟨3548901,3829564⟩,
  ⟨3548841,3829508⟩,
  ⟨3548781,3829453⟩,
  ⟨3548720,3829397⟩,
  ⟨3548660,3829341⟩,
  ⟨3548600,3829286⟩
]

theorem screenA213700Block08832_08864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08832 screenA213700Boundary08864 screenA213700Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8832 screenA213700Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08864_08896 : List CellEndpoint := [
  ⟨3548540,3829230⟩,
  ⟨3548480,3829175⟩,
  ⟨3548420,3829119⟩,
  ⟨3548360,3829064⟩,
  ⟨3548300,3829008⟩,
  ⟨3548240,3828953⟩,
  ⟨3548180,3828897⟩,
  ⟨3548120,3828842⟩,
  ⟨3548060,3828786⟩,
  ⟨3548000,3828731⟩,
  ⟨3547940,3828675⟩,
  ⟨3547880,3828620⟩,
  ⟨3547820,3828564⟩,
  ⟨3547760,3828509⟩,
  ⟨3547700,3828453⟩,
  ⟨3547640,3828398⟩,
  ⟨3547580,3828343⟩,
  ⟨3547520,3828287⟩,
  ⟨3547460,3828232⟩,
  ⟨3547400,3828176⟩,
  ⟨3547340,3828121⟩,
  ⟨3547280,3828065⟩,
  ⟨3547220,3828010⟩,
  ⟨3547160,3827955⟩,
  ⟨3547100,3827899⟩,
  ⟨3547040,3827844⟩,
  ⟨3546980,3827788⟩,
  ⟨3546920,3827733⟩,
  ⟨3546860,3827678⟩,
  ⟨3546800,3827622⟩,
  ⟨3546740,3827567⟩,
  ⟨3546680,3827512⟩
]

theorem screenA213700Block08864_08896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08864 screenA213700Boundary08896 screenA213700Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8864 screenA213700Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08896_08928 : List CellEndpoint := [
  ⟨3546621,3827456⟩,
  ⟨3546561,3827401⟩,
  ⟨3546501,3827345⟩,
  ⟨3546441,3827290⟩,
  ⟨3546381,3827235⟩,
  ⟨3546321,3827179⟩,
  ⟨3546261,3827124⟩,
  ⟨3546201,3827069⟩,
  ⟨3546142,3827014⟩,
  ⟨3546082,3826958⟩,
  ⟨3546022,3826903⟩,
  ⟨3545962,3826848⟩,
  ⟨3545902,3826792⟩,
  ⟨3545842,3826737⟩,
  ⟨3545783,3826682⟩,
  ⟨3545723,3826626⟩,
  ⟨3545663,3826571⟩,
  ⟨3545603,3826516⟩,
  ⟨3545543,3826461⟩,
  ⟨3545484,3826405⟩,
  ⟨3545424,3826350⟩,
  ⟨3545364,3826295⟩,
  ⟨3545304,3826240⟩,
  ⟨3545244,3826184⟩,
  ⟨3545185,3826129⟩,
  ⟨3545125,3826074⟩,
  ⟨3545065,3826019⟩,
  ⟨3545005,3825964⟩,
  ⟨3544946,3825908⟩,
  ⟨3544886,3825853⟩,
  ⟨3544826,3825798⟩,
  ⟨3544766,3825743⟩
]

theorem screenA213700Block08896_08928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08896 screenA213700Boundary08928 screenA213700Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8896 screenA213700Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08928_08960 : List CellEndpoint := [
  ⟨3544707,3825688⟩,
  ⟨3544647,3825632⟩,
  ⟨3544587,3825577⟩,
  ⟨3544528,3825522⟩,
  ⟨3544468,3825467⟩,
  ⟨3544408,3825412⟩,
  ⟨3544348,3825357⟩,
  ⟨3544289,3825301⟩,
  ⟨3544229,3825246⟩,
  ⟨3544169,3825191⟩,
  ⟨3544110,3825136⟩,
  ⟨3544050,3825081⟩,
  ⟨3543990,3825026⟩,
  ⟨3543931,3824971⟩,
  ⟨3543871,3824916⟩,
  ⟨3543811,3824861⟩,
  ⟨3543752,3824805⟩,
  ⟨3543692,3824750⟩,
  ⟨3543633,3824695⟩,
  ⟨3543573,3824640⟩,
  ⟨3543513,3824585⟩,
  ⟨3543454,3824530⟩,
  ⟨3543394,3824475⟩,
  ⟨3543334,3824420⟩,
  ⟨3543275,3824365⟩,
  ⟨3543215,3824310⟩,
  ⟨3543156,3824255⟩,
  ⟨3543096,3824200⟩,
  ⟨3543037,3824145⟩,
  ⟨3542977,3824090⟩,
  ⟨3542917,3824035⟩,
  ⟨3542858,3823980⟩
]

theorem screenA213700Block08928_08960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08928 screenA213700Boundary08960 screenA213700Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8928 screenA213700Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08960_08992 : List CellEndpoint := [
  ⟨3542798,3823925⟩,
  ⟨3542739,3823870⟩,
  ⟨3542679,3823815⟩,
  ⟨3542620,3823760⟩,
  ⟨3542560,3823705⟩,
  ⟨3542501,3823650⟩,
  ⟨3542441,3823595⟩,
  ⟨3542382,3823540⟩,
  ⟨3542322,3823485⟩,
  ⟨3542263,3823430⟩,
  ⟨3542203,3823375⟩,
  ⟨3542144,3823320⟩,
  ⟨3542084,3823265⟩,
  ⟨3542025,3823210⟩,
  ⟨3541965,3823155⟩,
  ⟨3541906,3823100⟩,
  ⟨3541846,3823045⟩,
  ⟨3541787,3822990⟩,
  ⟨3541727,3822935⟩,
  ⟨3541668,3822881⟩,
  ⟨3541609,3822826⟩,
  ⟨3541549,3822771⟩,
  ⟨3541490,3822716⟩,
  ⟨3541430,3822661⟩,
  ⟨3541371,3822606⟩,
  ⟨3541311,3822551⟩,
  ⟨3541252,3822496⟩,
  ⟨3541193,3822441⟩,
  ⟨3541133,3822387⟩,
  ⟨3541074,3822332⟩,
  ⟨3541014,3822277⟩,
  ⟨3540955,3822222⟩
]

theorem screenA213700Block08960_08992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08960 screenA213700Boundary08992 screenA213700Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8960 screenA213700Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08992_09024 : List CellEndpoint := [
  ⟨3540896,3822167⟩,
  ⟨3540836,3822112⟩,
  ⟨3540777,3822058⟩,
  ⟨3540718,3822003⟩,
  ⟨3540658,3821948⟩,
  ⟨3540599,3821893⟩,
  ⟨3540540,3821838⟩,
  ⟨3540480,3821784⟩,
  ⟨3540421,3821729⟩,
  ⟨3540361,3821674⟩,
  ⟨3540302,3821619⟩,
  ⟨3540243,3821564⟩,
  ⟨3540184,3821510⟩,
  ⟨3540124,3821455⟩,
  ⟨3540065,3821400⟩,
  ⟨3540006,3821345⟩,
  ⟨3539946,3821291⟩,
  ⟨3539887,3821236⟩,
  ⟨3539828,3821181⟩,
  ⟨3539769,3821126⟩,
  ⟨3539709,3821072⟩,
  ⟨3539650,3821017⟩,
  ⟨3539591,3820962⟩,
  ⟨3539531,3820908⟩,
  ⟨3539472,3820853⟩,
  ⟨3539413,3820798⟩,
  ⟨3539354,3820743⟩,
  ⟨3539295,3820689⟩,
  ⟨3539235,3820634⟩,
  ⟨3539176,3820579⟩,
  ⟨3539117,3820525⟩,
  ⟨3539058,3820470⟩
]

theorem screenA213700Block08992_09024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08992 screenA213700Boundary09024 screenA213700Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8992 screenA213700Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09024_09056 : List CellEndpoint := [
  ⟨3538998,3820415⟩,
  ⟨3538939,3820361⟩,
  ⟨3538880,3820306⟩,
  ⟨3538821,3820251⟩,
  ⟨3538762,3820197⟩,
  ⟨3538702,3820142⟩,
  ⟨3538643,3820088⟩,
  ⟨3538584,3820033⟩,
  ⟨3538525,3819978⟩,
  ⟨3538466,3819924⟩,
  ⟨3538407,3819869⟩,
  ⟨3538348,3819814⟩,
  ⟨3538288,3819760⟩,
  ⟨3538229,3819705⟩,
  ⟨3538170,3819651⟩,
  ⟨3538111,3819596⟩,
  ⟨3538052,3819541⟩,
  ⟨3537993,3819487⟩,
  ⟨3537934,3819432⟩,
  ⟨3537875,3819378⟩,
  ⟨3537815,3819323⟩,
  ⟨3537756,3819269⟩,
  ⟨3537697,3819214⟩,
  ⟨3537638,3819160⟩,
  ⟨3537579,3819105⟩,
  ⟨3537520,3819051⟩,
  ⟨3537461,3818996⟩,
  ⟨3537402,3818941⟩,
  ⟨3537343,3818887⟩,
  ⟨3537284,3818832⟩,
  ⟨3537225,3818778⟩,
  ⟨3537166,3818723⟩
]

theorem screenA213700Block09024_09056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09024 screenA213700Boundary09056 screenA213700Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9024 screenA213700Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09056_09088 : List CellEndpoint := [
  ⟨3537107,3818669⟩,
  ⟨3537048,3818614⟩,
  ⟨3536989,3818560⟩,
  ⟨3536930,3818506⟩,
  ⟨3536871,3818451⟩,
  ⟨3536812,3818397⟩,
  ⟨3536753,3818342⟩,
  ⟨3536694,3818288⟩,
  ⟨3536635,3818233⟩,
  ⟨3536576,3818179⟩,
  ⟨3536517,3818124⟩,
  ⟨3536458,3818070⟩,
  ⟨3536399,3818015⟩,
  ⟨3536340,3817961⟩,
  ⟨3536281,3817907⟩,
  ⟨3536222,3817852⟩,
  ⟨3536163,3817798⟩,
  ⟨3536104,3817743⟩,
  ⟨3536045,3817689⟩,
  ⟨3535986,3817635⟩,
  ⟨3535927,3817580⟩,
  ⟨3535868,3817526⟩,
  ⟨3535809,3817471⟩,
  ⟨3535750,3817417⟩,
  ⟨3535691,3817363⟩,
  ⟨3535633,3817308⟩,
  ⟨3535574,3817254⟩,
  ⟨3535515,3817200⟩,
  ⟨3535456,3817145⟩,
  ⟨3535397,3817091⟩,
  ⟨3535338,3817037⟩,
  ⟨3535279,3816982⟩
]

theorem screenA213700Block09056_09088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09056 screenA213700Boundary09088 screenA213700Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9056 screenA213700Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09088_09120 : List CellEndpoint := [
  ⟨3535220,3816928⟩,
  ⟨3535162,3816874⟩,
  ⟨3535103,3816819⟩,
  ⟨3535044,3816765⟩,
  ⟨3534985,3816711⟩,
  ⟨3534926,3816656⟩,
  ⟨3534867,3816602⟩,
  ⟨3534808,3816548⟩,
  ⟨3534750,3816494⟩,
  ⟨3534691,3816439⟩,
  ⟨3534632,3816385⟩,
  ⟨3534573,3816331⟩,
  ⟨3534514,3816277⟩,
  ⟨3534456,3816222⟩,
  ⟨3534397,3816168⟩,
  ⟨3534338,3816114⟩,
  ⟨3534279,3816060⟩,
  ⟨3534221,3816005⟩,
  ⟨3534162,3815951⟩,
  ⟨3534103,3815897⟩,
  ⟨3534044,3815843⟩,
  ⟨3533986,3815788⟩,
  ⟨3533927,3815734⟩,
  ⟨3533868,3815680⟩,
  ⟨3533809,3815626⟩,
  ⟨3533751,3815572⟩,
  ⟨3533692,3815518⟩,
  ⟨3533633,3815463⟩,
  ⟨3533574,3815409⟩,
  ⟨3533516,3815355⟩,
  ⟨3533457,3815301⟩,
  ⟨3533398,3815247⟩
]

theorem screenA213700Block09088_09120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09088 screenA213700Boundary09120 screenA213700Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9088 screenA213700Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09120_09152 : List CellEndpoint := [
  ⟨3533340,3815192⟩,
  ⟨3533281,3815138⟩,
  ⟨3533222,3815084⟩,
  ⟨3533164,3815030⟩,
  ⟨3533105,3814976⟩,
  ⟨3533046,3814922⟩,
  ⟨3532988,3814868⟩,
  ⟨3532929,3814814⟩,
  ⟨3532870,3814759⟩,
  ⟨3532812,3814705⟩,
  ⟨3532753,3814651⟩,
  ⟨3532694,3814597⟩,
  ⟨3532636,3814543⟩,
  ⟨3532577,3814489⟩,
  ⟨3532518,3814435⟩,
  ⟨3532460,3814381⟩,
  ⟨3532401,3814327⟩,
  ⟨3532343,3814273⟩,
  ⟨3532284,3814219⟩,
  ⟨3532225,3814165⟩,
  ⟨3532167,3814111⟩,
  ⟨3532108,3814056⟩,
  ⟨3532050,3814002⟩,
  ⟨3531991,3813948⟩,
  ⟨3531932,3813894⟩,
  ⟨3531874,3813840⟩,
  ⟨3531815,3813786⟩,
  ⟨3531757,3813732⟩,
  ⟨3531698,3813678⟩,
  ⟨3531640,3813624⟩,
  ⟨3531581,3813570⟩,
  ⟨3531523,3813516⟩
]

theorem screenA213700Block09120_09152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09120 screenA213700Boundary09152 screenA213700Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9120 screenA213700Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09152_09184 : List CellEndpoint := [
  ⟨3531464,3813462⟩,
  ⟨3531406,3813408⟩,
  ⟨3531347,3813354⟩,
  ⟨3531289,3813300⟩,
  ⟨3531230,3813246⟩,
  ⟨3531172,3813192⟩,
  ⟨3531113,3813139⟩,
  ⟨3531055,3813085⟩,
  ⟨3530996,3813031⟩,
  ⟨3530938,3812977⟩,
  ⟨3530879,3812923⟩,
  ⟨3530821,3812869⟩,
  ⟨3530762,3812815⟩,
  ⟨3530704,3812761⟩,
  ⟨3530645,3812707⟩,
  ⟨3530587,3812653⟩,
  ⟨3530528,3812599⟩,
  ⟨3530470,3812545⟩,
  ⟨3530411,3812491⟩,
  ⟨3530353,3812438⟩,
  ⟨3530295,3812384⟩,
  ⟨3530236,3812330⟩,
  ⟨3530178,3812276⟩,
  ⟨3530119,3812222⟩,
  ⟨3530061,3812168⟩,
  ⟨3530003,3812114⟩,
  ⟨3529944,3812061⟩,
  ⟨3529886,3812007⟩,
  ⟨3529827,3811953⟩,
  ⟨3529769,3811899⟩,
  ⟨3529711,3811845⟩,
  ⟨3529652,3811791⟩
]

theorem screenA213700Block09152_09184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09152 screenA213700Boundary09184 screenA213700Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9152 screenA213700Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09184_09216 : List CellEndpoint := [
  ⟨3529594,3811738⟩,
  ⟨3529536,3811684⟩,
  ⟨3529477,3811630⟩,
  ⟨3529419,3811576⟩,
  ⟨3529360,3811522⟩,
  ⟨3529302,3811469⟩,
  ⟨3529244,3811415⟩,
  ⟨3529185,3811361⟩,
  ⟨3529127,3811307⟩,
  ⟨3529069,3811253⟩,
  ⟨3529011,3811200⟩,
  ⟨3528952,3811146⟩,
  ⟨3528894,3811092⟩,
  ⟨3528836,3811038⟩,
  ⟨3528777,3810985⟩,
  ⟨3528719,3810931⟩,
  ⟨3528661,3810877⟩,
  ⟨3528602,3810823⟩,
  ⟨3528544,3810770⟩,
  ⟨3528486,3810716⟩,
  ⟨3528428,3810662⟩,
  ⟨3528369,3810608⟩,
  ⟨3528311,3810555⟩,
  ⟨3528253,3810501⟩,
  ⟨3528195,3810447⟩,
  ⟨3528136,3810394⟩,
  ⟨3528078,3810340⟩,
  ⟨3528020,3810286⟩,
  ⟨3527962,3810233⟩,
  ⟨3527904,3810179⟩,
  ⟨3527845,3810125⟩,
  ⟨3527787,3810072⟩
]

theorem screenA213700Block09184_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09184 screenA213700Boundary09216 screenA213700Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9184 screenA213700Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08704_08768 : List CellEndpoint := screenA213700Rows08704_08736++screenA213700Rows08736_08768
theorem screenA213700Block08704_08768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08704 screenA213700Boundary08768 screenA213700Rows08704_08768 :=
  screenA213700Block08704_08736.append screenA213700Block08736_08768

def screenA213700Rows08768_08832 : List CellEndpoint := screenA213700Rows08768_08800++screenA213700Rows08800_08832
theorem screenA213700Block08768_08832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08768 screenA213700Boundary08832 screenA213700Rows08768_08832 :=
  screenA213700Block08768_08800.append screenA213700Block08800_08832

def screenA213700Rows08704_08832 : List CellEndpoint := screenA213700Rows08704_08768++screenA213700Rows08768_08832
theorem screenA213700Block08704_08832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08704 screenA213700Boundary08832 screenA213700Rows08704_08832 :=
  screenA213700Block08704_08768.append screenA213700Block08768_08832

def screenA213700Rows08832_08896 : List CellEndpoint := screenA213700Rows08832_08864++screenA213700Rows08864_08896
theorem screenA213700Block08832_08896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08832 screenA213700Boundary08896 screenA213700Rows08832_08896 :=
  screenA213700Block08832_08864.append screenA213700Block08864_08896

def screenA213700Rows08896_08960 : List CellEndpoint := screenA213700Rows08896_08928++screenA213700Rows08928_08960
theorem screenA213700Block08896_08960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08896 screenA213700Boundary08960 screenA213700Rows08896_08960 :=
  screenA213700Block08896_08928.append screenA213700Block08928_08960

def screenA213700Rows08832_08960 : List CellEndpoint := screenA213700Rows08832_08896++screenA213700Rows08896_08960
theorem screenA213700Block08832_08960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08832 screenA213700Boundary08960 screenA213700Rows08832_08960 :=
  screenA213700Block08832_08896.append screenA213700Block08896_08960

def screenA213700Rows08704_08960 : List CellEndpoint := screenA213700Rows08704_08832++screenA213700Rows08832_08960
theorem screenA213700Block08704_08960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08704 screenA213700Boundary08960 screenA213700Rows08704_08960 :=
  screenA213700Block08704_08832.append screenA213700Block08832_08960

def screenA213700Rows08960_09024 : List CellEndpoint := screenA213700Rows08960_08992++screenA213700Rows08992_09024
theorem screenA213700Block08960_09024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08960 screenA213700Boundary09024 screenA213700Rows08960_09024 :=
  screenA213700Block08960_08992.append screenA213700Block08992_09024

def screenA213700Rows09024_09088 : List CellEndpoint := screenA213700Rows09024_09056++screenA213700Rows09056_09088
theorem screenA213700Block09024_09088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09024 screenA213700Boundary09088 screenA213700Rows09024_09088 :=
  screenA213700Block09024_09056.append screenA213700Block09056_09088

def screenA213700Rows08960_09088 : List CellEndpoint := screenA213700Rows08960_09024++screenA213700Rows09024_09088
theorem screenA213700Block08960_09088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08960 screenA213700Boundary09088 screenA213700Rows08960_09088 :=
  screenA213700Block08960_09024.append screenA213700Block09024_09088

def screenA213700Rows09088_09152 : List CellEndpoint := screenA213700Rows09088_09120++screenA213700Rows09120_09152
theorem screenA213700Block09088_09152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09088 screenA213700Boundary09152 screenA213700Rows09088_09152 :=
  screenA213700Block09088_09120.append screenA213700Block09120_09152

def screenA213700Rows09152_09216 : List CellEndpoint := screenA213700Rows09152_09184++screenA213700Rows09184_09216
theorem screenA213700Block09152_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09152 screenA213700Boundary09216 screenA213700Rows09152_09216 :=
  screenA213700Block09152_09184.append screenA213700Block09184_09216

def screenA213700Rows09088_09216 : List CellEndpoint := screenA213700Rows09088_09152++screenA213700Rows09152_09216
theorem screenA213700Block09088_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09088 screenA213700Boundary09216 screenA213700Rows09088_09216 :=
  screenA213700Block09088_09152.append screenA213700Block09152_09216

def screenA213700Rows08960_09216 : List CellEndpoint := screenA213700Rows08960_09088++screenA213700Rows09088_09216
theorem screenA213700Block08960_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08960 screenA213700Boundary09216 screenA213700Rows08960_09216 :=
  screenA213700Block08960_09088.append screenA213700Block09088_09216

def screenA213700Rows08704_09216 : List CellEndpoint := screenA213700Rows08704_08960++screenA213700Rows08960_09216
theorem screenA213700Block08704_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08704 screenA213700Boundary09216 screenA213700Rows08704_09216 :=
  screenA213700Block08704_08960.append screenA213700Block08960_09216

end V8.RealModel.ScreenGrid
