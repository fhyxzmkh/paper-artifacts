import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows11264_11296 : List CellEndpoint := [
  ⟨3705318,3977116⟩,
  ⟨3705272,3977074⟩,
  ⟨3705226,3977032⟩,
  ⟨3705180,3976990⟩,
  ⟨3705134,3976947⟩,
  ⟨3705088,3976905⟩,
  ⟨3705042,3976863⟩,
  ⟨3704996,3976821⟩,
  ⟨3704950,3976778⟩,
  ⟨3704904,3976736⟩,
  ⟨3704859,3976694⟩,
  ⟨3704813,3976652⟩,
  ⟨3704767,3976610⟩,
  ⟨3704721,3976567⟩,
  ⟨3704675,3976525⟩,
  ⟨3704629,3976483⟩,
  ⟨3704583,3976441⟩,
  ⟨3704537,3976399⟩,
  ⟨3704491,3976356⟩,
  ⟨3704446,3976314⟩,
  ⟨3704400,3976272⟩,
  ⟨3704354,3976230⟩,
  ⟨3704308,3976188⟩,
  ⟨3704262,3976146⟩,
  ⟨3704216,3976103⟩,
  ⟨3704170,3976061⟩,
  ⟨3704125,3976019⟩,
  ⟨3704079,3975977⟩,
  ⟨3704033,3975935⟩,
  ⟨3703987,3975893⟩,
  ⟨3703941,3975851⟩,
  ⟨3703895,3975808⟩
]

theorem screenB599700Block11264_11296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary11296 screenB599700Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11264 screenB599700Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11296_11328 : List CellEndpoint := [
  ⟨3703850,3975766⟩,
  ⟨3703804,3975724⟩,
  ⟨3703758,3975682⟩,
  ⟨3703712,3975640⟩,
  ⟨3703666,3975598⟩,
  ⟨3703620,3975556⟩,
  ⟨3703575,3975514⟩,
  ⟨3703529,3975471⟩,
  ⟨3703483,3975429⟩,
  ⟨3703437,3975387⟩,
  ⟨3703391,3975345⟩,
  ⟨3703346,3975303⟩,
  ⟨3703300,3975261⟩,
  ⟨3703254,3975219⟩,
  ⟨3703208,3975177⟩,
  ⟨3703162,3975135⟩,
  ⟨3703117,3975093⟩,
  ⟨3703071,3975051⟩,
  ⟨3703025,3975009⟩,
  ⟨3702979,3974966⟩,
  ⟨3702934,3974924⟩,
  ⟨3702888,3974882⟩,
  ⟨3702842,3974840⟩,
  ⟨3702796,3974798⟩,
  ⟨3702751,3974756⟩,
  ⟨3702705,3974714⟩,
  ⟨3702659,3974672⟩,
  ⟨3702613,3974630⟩,
  ⟨3702568,3974588⟩,
  ⟨3702522,3974546⟩,
  ⟨3702476,3974504⟩,
  ⟨3702430,3974462⟩
]

theorem screenB599700Block11296_11328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11296 screenB599700Boundary11328 screenB599700Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11296 screenB599700Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11328_11360 : List CellEndpoint := [
  ⟨3702385,3974420⟩,
  ⟨3702339,3974378⟩,
  ⟨3702293,3974336⟩,
  ⟨3702248,3974294⟩,
  ⟨3702202,3974252⟩,
  ⟨3702156,3974210⟩,
  ⟨3702110,3974168⟩,
  ⟨3702065,3974126⟩,
  ⟨3702019,3974084⟩,
  ⟨3701973,3974042⟩,
  ⟨3701928,3974000⟩,
  ⟨3701882,3973958⟩,
  ⟨3701836,3973916⟩,
  ⟨3701791,3973874⟩,
  ⟨3701745,3973832⟩,
  ⟨3701699,3973790⟩,
  ⟨3701654,3973748⟩,
  ⟨3701608,3973706⟩,
  ⟨3701562,3973664⟩,
  ⟨3701517,3973622⟩,
  ⟨3701471,3973580⟩,
  ⟨3701425,3973538⟩,
  ⟨3701380,3973496⟩,
  ⟨3701334,3973454⟩,
  ⟨3701288,3973412⟩,
  ⟨3701243,3973370⟩,
  ⟨3701197,3973328⟩,
  ⟨3701151,3973286⟩,
  ⟨3701106,3973244⟩,
  ⟨3701060,3973203⟩,
  ⟨3701015,3973161⟩,
  ⟨3700969,3973119⟩
]

theorem screenB599700Block11328_11360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11328 screenB599700Boundary11360 screenB599700Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11328 screenB599700Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11360_11392 : List CellEndpoint := [
  ⟨3700923,3973077⟩,
  ⟨3700878,3973035⟩,
  ⟨3700832,3972993⟩,
  ⟨3700786,3972951⟩,
  ⟨3700741,3972909⟩,
  ⟨3700695,3972867⟩,
  ⟨3700650,3972825⟩,
  ⟨3700604,3972783⟩,
  ⟨3700558,3972742⟩,
  ⟨3700513,3972700⟩,
  ⟨3700467,3972658⟩,
  ⟨3700422,3972616⟩,
  ⟨3700376,3972574⟩,
  ⟨3700331,3972532⟩,
  ⟨3700285,3972490⟩,
  ⟨3700239,3972448⟩,
  ⟨3700194,3972406⟩,
  ⟨3700148,3972365⟩,
  ⟨3700103,3972323⟩,
  ⟨3700057,3972281⟩,
  ⟨3700012,3972239⟩,
  ⟨3699966,3972197⟩,
  ⟨3699921,3972155⟩,
  ⟨3699875,3972113⟩,
  ⟨3699830,3972072⟩,
  ⟨3699784,3972030⟩,
  ⟨3699738,3971988⟩,
  ⟨3699693,3971946⟩,
  ⟨3699647,3971904⟩,
  ⟨3699602,3971862⟩,
  ⟨3699556,3971821⟩,
  ⟨3699511,3971779⟩
]

theorem screenB599700Block11360_11392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11360 screenB599700Boundary11392 screenB599700Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11360 screenB599700Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11392_11424 : List CellEndpoint := [
  ⟨3699465,3971737⟩,
  ⟨3699420,3971695⟩,
  ⟨3699374,3971653⟩,
  ⟨3699329,3971612⟩,
  ⟨3699283,3971570⟩,
  ⟨3699238,3971528⟩,
  ⟨3699192,3971486⟩,
  ⟨3699147,3971444⟩,
  ⟨3699101,3971403⟩,
  ⟨3699056,3971361⟩,
  ⟨3699010,3971319⟩,
  ⟨3698965,3971277⟩,
  ⟨3698919,3971236⟩,
  ⟨3698874,3971194⟩,
  ⟨3698829,3971152⟩,
  ⟨3698783,3971110⟩,
  ⟨3698738,3971068⟩,
  ⟨3698692,3971027⟩,
  ⟨3698647,3970985⟩,
  ⟨3698601,3970943⟩,
  ⟨3698556,3970901⟩,
  ⟨3698510,3970860⟩,
  ⟨3698465,3970818⟩,
  ⟨3698419,3970776⟩,
  ⟨3698374,3970734⟩,
  ⟨3698329,3970693⟩,
  ⟨3698283,3970651⟩,
  ⟨3698238,3970609⟩,
  ⟨3698192,3970568⟩,
  ⟨3698147,3970526⟩,
  ⟨3698101,3970484⟩,
  ⟨3698056,3970442⟩
]

theorem screenB599700Block11392_11424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11392 screenB599700Boundary11424 screenB599700Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11392 screenB599700Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11424_11456 : List CellEndpoint := [
  ⟨3698011,3970401⟩,
  ⟨3697965,3970359⟩,
  ⟨3697920,3970317⟩,
  ⟨3697874,3970276⟩,
  ⟨3697829,3970234⟩,
  ⟨3697784,3970192⟩,
  ⟨3697738,3970150⟩,
  ⟨3697693,3970109⟩,
  ⟨3697647,3970067⟩,
  ⟨3697602,3970025⟩,
  ⟨3697557,3969984⟩,
  ⟨3697511,3969942⟩,
  ⟨3697466,3969900⟩,
  ⟨3697420,3969859⟩,
  ⟨3697375,3969817⟩,
  ⟨3697330,3969775⟩,
  ⟨3697284,3969734⟩,
  ⟨3697239,3969692⟩,
  ⟨3697194,3969650⟩,
  ⟨3697148,3969609⟩,
  ⟨3697103,3969567⟩,
  ⟨3697058,3969525⟩,
  ⟨3697012,3969484⟩,
  ⟨3696967,3969442⟩,
  ⟨3696922,3969401⟩,
  ⟨3696876,3969359⟩,
  ⟨3696831,3969317⟩,
  ⟨3696786,3969276⟩,
  ⟨3696740,3969234⟩,
  ⟨3696695,3969192⟩,
  ⟨3696650,3969151⟩,
  ⟨3696604,3969109⟩
]

theorem screenB599700Block11424_11456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11424 screenB599700Boundary11456 screenB599700Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11424 screenB599700Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11456_11488 : List CellEndpoint := [
  ⟨3696559,3969068⟩,
  ⟨3696514,3969026⟩,
  ⟨3696468,3968984⟩,
  ⟨3696423,3968943⟩,
  ⟨3696378,3968901⟩,
  ⟨3696332,3968860⟩,
  ⟨3696287,3968818⟩,
  ⟨3696242,3968776⟩,
  ⟨3696197,3968735⟩,
  ⟨3696151,3968693⟩,
  ⟨3696106,3968652⟩,
  ⟨3696061,3968610⟩,
  ⟨3696015,3968569⟩,
  ⟨3695970,3968527⟩,
  ⟨3695925,3968485⟩,
  ⟨3695880,3968444⟩,
  ⟨3695834,3968402⟩,
  ⟨3695789,3968361⟩,
  ⟨3695744,3968319⟩,
  ⟨3695699,3968278⟩,
  ⟨3695653,3968236⟩,
  ⟨3695608,3968195⟩,
  ⟨3695563,3968153⟩,
  ⟨3695518,3968112⟩,
  ⟨3695472,3968070⟩,
  ⟨3695427,3968029⟩,
  ⟨3695382,3967987⟩,
  ⟨3695337,3967945⟩,
  ⟨3695291,3967904⟩,
  ⟨3695246,3967862⟩,
  ⟨3695201,3967821⟩,
  ⟨3695156,3967779⟩
]

theorem screenB599700Block11456_11488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11456 screenB599700Boundary11488 screenB599700Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11456 screenB599700Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11488_11520 : List CellEndpoint := [
  ⟨3695111,3967738⟩,
  ⟨3695065,3967696⟩,
  ⟨3695020,3967655⟩,
  ⟨3694975,3967613⟩,
  ⟨3694930,3967572⟩,
  ⟨3694885,3967530⟩,
  ⟨3694839,3967489⟩,
  ⟨3694794,3967447⟩,
  ⟨3694749,3967406⟩,
  ⟨3694704,3967365⟩,
  ⟨3694659,3967323⟩,
  ⟨3694614,3967282⟩,
  ⟨3694568,3967240⟩,
  ⟨3694523,3967199⟩,
  ⟨3694478,3967157⟩,
  ⟨3694433,3967116⟩,
  ⟨3694388,3967074⟩,
  ⟨3694343,3967033⟩,
  ⟨3694297,3966991⟩,
  ⟨3694252,3966950⟩,
  ⟨3694207,3966909⟩,
  ⟨3694162,3966867⟩,
  ⟨3694117,3966826⟩,
  ⟨3694072,3966784⟩,
  ⟨3694027,3966743⟩,
  ⟨3693981,3966701⟩,
  ⟨3693936,3966660⟩,
  ⟨3693891,3966619⟩,
  ⟨3693846,3966577⟩,
  ⟨3693801,3966536⟩,
  ⟨3693756,3966494⟩,
  ⟨3693711,3966453⟩
]

theorem screenB599700Block11488_11520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11488 screenB599700Boundary11520 screenB599700Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11488 screenB599700Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11520_11552 : List CellEndpoint := [
  ⟨3693666,3966412⟩,
  ⟨3693621,3966370⟩,
  ⟨3693575,3966329⟩,
  ⟨3693530,3966287⟩,
  ⟨3693485,3966246⟩,
  ⟨3693440,3966205⟩,
  ⟨3693395,3966163⟩,
  ⟨3693350,3966122⟩,
  ⟨3693305,3966080⟩,
  ⟨3693260,3966039⟩,
  ⟨3693215,3965998⟩,
  ⟨3693170,3965956⟩,
  ⟨3693125,3965915⟩,
  ⟨3693080,3965874⟩,
  ⟨3693035,3965832⟩,
  ⟨3692989,3965791⟩,
  ⟨3692944,3965750⟩,
  ⟨3692899,3965708⟩,
  ⟨3692854,3965667⟩,
  ⟨3692809,3965626⟩,
  ⟨3692764,3965584⟩,
  ⟨3692719,3965543⟩,
  ⟨3692674,3965502⟩,
  ⟨3692629,3965460⟩,
  ⟨3692584,3965419⟩,
  ⟨3692539,3965378⟩,
  ⟨3692494,3965336⟩,
  ⟨3692449,3965295⟩,
  ⟨3692404,3965254⟩,
  ⟨3692359,3965212⟩,
  ⟨3692314,3965171⟩,
  ⟨3692269,3965130⟩
]

theorem screenB599700Block11520_11552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11520 screenB599700Boundary11552 screenB599700Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11520 screenB599700Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11552_11584 : List CellEndpoint := [
  ⟨3692224,3965088⟩,
  ⟨3692179,3965047⟩,
  ⟨3692134,3965006⟩,
  ⟨3692089,3964965⟩,
  ⟨3692044,3964923⟩,
  ⟨3691999,3964882⟩,
  ⟨3691954,3964841⟩,
  ⟨3691909,3964799⟩,
  ⟨3691864,3964758⟩,
  ⟨3691819,3964717⟩,
  ⟨3691774,3964676⟩,
  ⟨3691729,3964634⟩,
  ⟨3691684,3964593⟩,
  ⟨3691639,3964552⟩,
  ⟨3691594,3964511⟩,
  ⟨3691549,3964469⟩,
  ⟨3691504,3964428⟩,
  ⟨3691459,3964387⟩,
  ⟨3691414,3964346⟩,
  ⟨3691369,3964304⟩,
  ⟨3691324,3964263⟩,
  ⟨3691280,3964222⟩,
  ⟨3691235,3964181⟩,
  ⟨3691190,3964139⟩,
  ⟨3691145,3964098⟩,
  ⟨3691100,3964057⟩,
  ⟨3691055,3964016⟩,
  ⟨3691010,3963975⟩,
  ⟨3690965,3963933⟩,
  ⟨3690920,3963892⟩,
  ⟨3690875,3963851⟩,
  ⟨3690830,3963810⟩
]

theorem screenB599700Block11552_11584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11552 screenB599700Boundary11584 screenB599700Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11552 screenB599700Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11584_11616 : List CellEndpoint := [
  ⟨3690785,3963769⟩,
  ⟨3690740,3963727⟩,
  ⟨3690696,3963686⟩,
  ⟨3690651,3963645⟩,
  ⟨3690606,3963604⟩,
  ⟨3690561,3963563⟩,
  ⟨3690516,3963521⟩,
  ⟨3690471,3963480⟩,
  ⟨3690426,3963439⟩,
  ⟨3690381,3963398⟩,
  ⟨3690336,3963357⟩,
  ⟨3690291,3963316⟩,
  ⟨3690247,3963274⟩,
  ⟨3690202,3963233⟩,
  ⟨3690157,3963192⟩,
  ⟨3690112,3963151⟩,
  ⟨3690067,3963110⟩,
  ⟨3690022,3963069⟩,
  ⟨3689977,3963028⟩,
  ⟨3689933,3962986⟩,
  ⟨3689888,3962945⟩,
  ⟨3689843,3962904⟩,
  ⟨3689798,3962863⟩,
  ⟨3689753,3962822⟩,
  ⟨3689708,3962781⟩,
  ⟨3689664,3962740⟩,
  ⟨3689619,3962699⟩,
  ⟨3689574,3962657⟩,
  ⟨3689529,3962616⟩,
  ⟨3689484,3962575⟩,
  ⟨3689439,3962534⟩,
  ⟨3689395,3962493⟩
]

theorem screenB599700Block11584_11616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11584 screenB599700Boundary11616 screenB599700Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11584 screenB599700Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11616_11648 : List CellEndpoint := [
  ⟨3689350,3962452⟩,
  ⟨3689305,3962411⟩,
  ⟨3689260,3962370⟩,
  ⟨3689215,3962329⟩,
  ⟨3689171,3962288⟩,
  ⟨3689126,3962246⟩,
  ⟨3689081,3962205⟩,
  ⟨3689036,3962164⟩,
  ⟨3688991,3962123⟩,
  ⟨3688947,3962082⟩,
  ⟨3688902,3962041⟩,
  ⟨3688857,3962000⟩,
  ⟨3688812,3961959⟩,
  ⟨3688768,3961918⟩,
  ⟨3688723,3961877⟩,
  ⟨3688678,3961836⟩,
  ⟨3688633,3961795⟩,
  ⟨3688589,3961754⟩,
  ⟨3688544,3961713⟩,
  ⟨3688499,3961672⟩,
  ⟨3688454,3961631⟩,
  ⟨3688410,3961590⟩,
  ⟨3688365,3961549⟩,
  ⟨3688320,3961508⟩,
  ⟨3688275,3961467⟩,
  ⟨3688231,3961426⟩,
  ⟨3688186,3961385⟩,
  ⟨3688141,3961343⟩,
  ⟨3688096,3961302⟩,
  ⟨3688052,3961261⟩,
  ⟨3688007,3961220⟩,
  ⟨3687962,3961179⟩
]

theorem screenB599700Block11616_11648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11616 screenB599700Boundary11648 screenB599700Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11616 screenB599700Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11648_11680 : List CellEndpoint := [
  ⟨3687918,3961138⟩,
  ⟨3687873,3961097⟩,
  ⟨3687828,3961057⟩,
  ⟨3687783,3961016⟩,
  ⟨3687739,3960975⟩,
  ⟨3687694,3960934⟩,
  ⟨3687649,3960893⟩,
  ⟨3687605,3960852⟩,
  ⟨3687560,3960811⟩,
  ⟨3687515,3960770⟩,
  ⟨3687471,3960729⟩,
  ⟨3687426,3960688⟩,
  ⟨3687381,3960647⟩,
  ⟨3687337,3960606⟩,
  ⟨3687292,3960565⟩,
  ⟨3687247,3960524⟩,
  ⟨3687203,3960483⟩,
  ⟨3687158,3960442⟩,
  ⟨3687113,3960401⟩,
  ⟨3687069,3960360⟩,
  ⟨3687024,3960319⟩,
  ⟨3686979,3960278⟩,
  ⟨3686935,3960237⟩,
  ⟨3686890,3960196⟩,
  ⟨3686845,3960156⟩,
  ⟨3686801,3960115⟩,
  ⟨3686756,3960074⟩,
  ⟨3686712,3960033⟩,
  ⟨3686667,3959992⟩,
  ⟨3686622,3959951⟩,
  ⟨3686578,3959910⟩,
  ⟨3686533,3959869⟩
]

theorem screenB599700Block11648_11680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11648 screenB599700Boundary11680 screenB599700Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11648 screenB599700Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11680_11712 : List CellEndpoint := [
  ⟨3686488,3959828⟩,
  ⟨3686444,3959787⟩,
  ⟨3686399,3959747⟩,
  ⟨3686355,3959706⟩,
  ⟨3686310,3959665⟩,
  ⟨3686265,3959624⟩,
  ⟨3686221,3959583⟩,
  ⟨3686176,3959542⟩,
  ⟨3686132,3959501⟩,
  ⟨3686087,3959460⟩,
  ⟨3686043,3959420⟩,
  ⟨3685998,3959379⟩,
  ⟨3685953,3959338⟩,
  ⟨3685909,3959297⟩,
  ⟨3685864,3959256⟩,
  ⟨3685820,3959215⟩,
  ⟨3685775,3959174⟩,
  ⟨3685731,3959134⟩,
  ⟨3685686,3959093⟩,
  ⟨3685641,3959052⟩,
  ⟨3685597,3959011⟩,
  ⟨3685552,3958970⟩,
  ⟨3685508,3958929⟩,
  ⟨3685463,3958889⟩,
  ⟨3685419,3958848⟩,
  ⟨3685374,3958807⟩,
  ⟨3685330,3958766⟩,
  ⟨3685285,3958725⟩,
  ⟨3685241,3958685⟩,
  ⟨3685196,3958644⟩,
  ⟨3685152,3958603⟩,
  ⟨3685107,3958562⟩
]

theorem screenB599700Block11680_11712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11680 screenB599700Boundary11712 screenB599700Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11680 screenB599700Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11712_11744 : List CellEndpoint := [
  ⟨3685063,3958521⟩,
  ⟨3685018,3958481⟩,
  ⟨3684974,3958440⟩,
  ⟨3684929,3958399⟩,
  ⟨3684885,3958358⟩,
  ⟨3684840,3958317⟩,
  ⟨3684796,3958277⟩,
  ⟨3684751,3958236⟩,
  ⟨3684707,3958195⟩,
  ⟨3684662,3958154⟩,
  ⟨3684618,3958114⟩,
  ⟨3684573,3958073⟩,
  ⟨3684529,3958032⟩,
  ⟨3684484,3957991⟩,
  ⟨3684440,3957951⟩,
  ⟨3684395,3957910⟩,
  ⟨3684351,3957869⟩,
  ⟨3684306,3957828⟩,
  ⟨3684262,3957788⟩,
  ⟨3684217,3957747⟩,
  ⟨3684173,3957706⟩,
  ⟨3684128,3957665⟩,
  ⟨3684084,3957625⟩,
  ⟨3684040,3957584⟩,
  ⟨3683995,3957543⟩,
  ⟨3683951,3957502⟩,
  ⟨3683906,3957462⟩,
  ⟨3683862,3957421⟩,
  ⟨3683817,3957380⟩,
  ⟨3683773,3957340⟩,
  ⟨3683729,3957299⟩,
  ⟨3683684,3957258⟩
]

theorem screenB599700Block11712_11744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11712 screenB599700Boundary11744 screenB599700Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11712 screenB599700Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11744_11776 : List CellEndpoint := [
  ⟨3683640,3957218⟩,
  ⟨3683595,3957177⟩,
  ⟨3683551,3957136⟩,
  ⟨3683506,3957095⟩,
  ⟨3683462,3957055⟩,
  ⟨3683418,3957014⟩,
  ⟨3683373,3956973⟩,
  ⟨3683329,3956933⟩,
  ⟨3683284,3956892⟩,
  ⟨3683240,3956851⟩,
  ⟨3683196,3956811⟩,
  ⟨3683151,3956770⟩,
  ⟨3683107,3956729⟩,
  ⟨3683063,3956689⟩,
  ⟨3683018,3956648⟩,
  ⟨3682974,3956607⟩,
  ⟨3682929,3956567⟩,
  ⟨3682885,3956526⟩,
  ⟨3682841,3956486⟩,
  ⟨3682796,3956445⟩,
  ⟨3682752,3956404⟩,
  ⟨3682708,3956364⟩,
  ⟨3682663,3956323⟩,
  ⟨3682619,3956282⟩,
  ⟨3682575,3956242⟩,
  ⟨3682530,3956201⟩,
  ⟨3682486,3956161⟩,
  ⟨3682442,3956120⟩,
  ⟨3682397,3956079⟩,
  ⟨3682353,3956039⟩,
  ⟨3682309,3955998⟩,
  ⟨3682264,3955957⟩
]

theorem screenB599700Block11744_11776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11744 screenB599700Boundary11776 screenB599700Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11744 screenB599700Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11776_11808 : List CellEndpoint := [
  ⟨3682220,3955917⟩,
  ⟨3682176,3955876⟩,
  ⟨3682131,3955836⟩,
  ⟨3682087,3955795⟩,
  ⟨3682043,3955755⟩,
  ⟨3681998,3955714⟩,
  ⟨3681954,3955673⟩,
  ⟨3681910,3955633⟩,
  ⟨3681866,3955592⟩,
  ⟨3681821,3955552⟩,
  ⟨3681777,3955511⟩,
  ⟨3681733,3955471⟩,
  ⟨3681688,3955430⟩,
  ⟨3681644,3955389⟩,
  ⟨3681600,3955349⟩,
  ⟨3681556,3955308⟩,
  ⟨3681511,3955268⟩,
  ⟨3681467,3955227⟩,
  ⟨3681423,3955187⟩,
  ⟨3681378,3955146⟩,
  ⟨3681334,3955106⟩,
  ⟨3681290,3955065⟩,
  ⟨3681246,3955025⟩,
  ⟨3681201,3954984⟩,
  ⟨3681157,3954943⟩,
  ⟨3681113,3954903⟩,
  ⟨3681069,3954862⟩,
  ⟨3681024,3954822⟩,
  ⟨3680980,3954781⟩,
  ⟨3680936,3954741⟩,
  ⟨3680892,3954700⟩,
  ⟨3680848,3954660⟩
]

theorem screenB599700Block11776_11808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11776 screenB599700Boundary11808 screenB599700Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11776 screenB599700Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11808_11840 : List CellEndpoint := [
  ⟨3680803,3954619⟩,
  ⟨3680759,3954579⟩,
  ⟨3680715,3954538⟩,
  ⟨3680671,3954498⟩,
  ⟨3680626,3954457⟩,
  ⟨3680582,3954417⟩,
  ⟨3680538,3954376⟩,
  ⟨3680494,3954336⟩,
  ⟨3680450,3954295⟩,
  ⟨3680405,3954255⟩,
  ⟨3680361,3954215⟩,
  ⟨3680317,3954174⟩,
  ⟨3680273,3954134⟩,
  ⟨3680229,3954093⟩,
  ⟨3680184,3954053⟩,
  ⟨3680140,3954012⟩,
  ⟨3680096,3953972⟩,
  ⟨3680052,3953931⟩,
  ⟨3680008,3953891⟩,
  ⟨3679964,3953850⟩,
  ⟨3679919,3953810⟩,
  ⟨3679875,3953770⟩,
  ⟨3679831,3953729⟩,
  ⟨3679787,3953689⟩,
  ⟨3679743,3953648⟩,
  ⟨3679699,3953608⟩,
  ⟨3679654,3953567⟩,
  ⟨3679610,3953527⟩,
  ⟨3679566,3953487⟩,
  ⟨3679522,3953446⟩,
  ⟨3679478,3953406⟩,
  ⟨3679434,3953365⟩
]

theorem screenB599700Block11808_11840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11808 screenB599700Boundary11840 screenB599700Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11808 screenB599700Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11840_11872 : List CellEndpoint := [
  ⟨3679390,3953325⟩,
  ⟨3679346,3953285⟩,
  ⟨3679301,3953244⟩,
  ⟨3679257,3953204⟩,
  ⟨3679213,3953163⟩,
  ⟨3679169,3953123⟩,
  ⟨3679125,3953083⟩,
  ⟨3679081,3953042⟩,
  ⟨3679037,3953002⟩,
  ⟨3678993,3952962⟩,
  ⟨3678949,3952921⟩,
  ⟨3678904,3952881⟩,
  ⟨3678860,3952840⟩,
  ⟨3678816,3952800⟩,
  ⟨3678772,3952760⟩,
  ⟨3678728,3952719⟩,
  ⟨3678684,3952679⟩,
  ⟨3678640,3952639⟩,
  ⟨3678596,3952598⟩,
  ⟨3678552,3952558⟩,
  ⟨3678508,3952518⟩,
  ⟨3678464,3952477⟩,
  ⟨3678420,3952437⟩,
  ⟨3678376,3952397⟩,
  ⟨3678332,3952356⟩,
  ⟨3678287,3952316⟩,
  ⟨3678243,3952276⟩,
  ⟨3678199,3952235⟩,
  ⟨3678155,3952195⟩,
  ⟨3678111,3952155⟩,
  ⟨3678067,3952114⟩,
  ⟨3678023,3952074⟩
]

theorem screenB599700Block11840_11872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11840 screenB599700Boundary11872 screenB599700Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11840 screenB599700Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11872_11904 : List CellEndpoint := [
  ⟨3677979,3952034⟩,
  ⟨3677935,3951993⟩,
  ⟨3677891,3951953⟩,
  ⟨3677847,3951913⟩,
  ⟨3677803,3951873⟩,
  ⟨3677759,3951832⟩,
  ⟨3677715,3951792⟩,
  ⟨3677671,3951752⟩,
  ⟨3677627,3951711⟩,
  ⟨3677583,3951671⟩,
  ⟨3677539,3951631⟩,
  ⟨3677495,3951591⟩,
  ⟨3677451,3951550⟩,
  ⟨3677407,3951510⟩,
  ⟨3677363,3951470⟩,
  ⟨3677319,3951430⟩,
  ⟨3677275,3951389⟩,
  ⟨3677231,3951349⟩,
  ⟨3677187,3951309⟩,
  ⟨3677143,3951269⟩,
  ⟨3677099,3951228⟩,
  ⟨3677055,3951188⟩,
  ⟨3677011,3951148⟩,
  ⟨3676967,3951108⟩,
  ⟨3676923,3951067⟩,
  ⟨3676879,3951027⟩,
  ⟨3676835,3950987⟩,
  ⟨3676791,3950947⟩,
  ⟨3676748,3950906⟩,
  ⟨3676704,3950866⟩,
  ⟨3676660,3950826⟩,
  ⟨3676616,3950786⟩
]

theorem screenB599700Block11872_11904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11872 screenB599700Boundary11904 screenB599700Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11872 screenB599700Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11904_11936 : List CellEndpoint := [
  ⟨3676572,3950746⟩,
  ⟨3676528,3950705⟩,
  ⟨3676484,3950665⟩,
  ⟨3676440,3950625⟩,
  ⟨3676396,3950585⟩,
  ⟨3676352,3950545⟩,
  ⟨3676308,3950504⟩,
  ⟨3676264,3950464⟩,
  ⟨3676220,3950424⟩,
  ⟨3676176,3950384⟩,
  ⟨3676133,3950344⟩,
  ⟨3676089,3950303⟩,
  ⟨3676045,3950263⟩,
  ⟨3676001,3950223⟩,
  ⟨3675957,3950183⟩,
  ⟨3675913,3950143⟩,
  ⟨3675869,3950103⟩,
  ⟨3675825,3950063⟩,
  ⟨3675781,3950022⟩,
  ⟨3675737,3949982⟩,
  ⟨3675694,3949942⟩,
  ⟨3675650,3949902⟩,
  ⟨3675606,3949862⟩,
  ⟨3675562,3949822⟩,
  ⟨3675518,3949781⟩,
  ⟨3675474,3949741⟩,
  ⟨3675430,3949701⟩,
  ⟨3675386,3949661⟩,
  ⟨3675343,3949621⟩,
  ⟨3675299,3949581⟩,
  ⟨3675255,3949541⟩,
  ⟨3675211,3949501⟩
]

theorem screenB599700Block11904_11936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11904 screenB599700Boundary11936 screenB599700Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11904 screenB599700Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11936_11968 : List CellEndpoint := [
  ⟨3675167,3949461⟩,
  ⟨3675123,3949420⟩,
  ⟨3675080,3949380⟩,
  ⟨3675036,3949340⟩,
  ⟨3674992,3949300⟩,
  ⟨3674948,3949260⟩,
  ⟨3674904,3949220⟩,
  ⟨3674860,3949180⟩,
  ⟨3674817,3949140⟩,
  ⟨3674773,3949100⟩,
  ⟨3674729,3949060⟩,
  ⟨3674685,3949019⟩,
  ⟨3674641,3948979⟩,
  ⟨3674597,3948939⟩,
  ⟨3674554,3948899⟩,
  ⟨3674510,3948859⟩,
  ⟨3674466,3948819⟩,
  ⟨3674422,3948779⟩,
  ⟨3674378,3948739⟩,
  ⟨3674335,3948699⟩,
  ⟨3674291,3948659⟩,
  ⟨3674247,3948619⟩,
  ⟨3674203,3948579⟩,
  ⟨3674159,3948539⟩,
  ⟨3674116,3948499⟩,
  ⟨3674072,3948459⟩,
  ⟨3674028,3948419⟩,
  ⟨3673984,3948379⟩,
  ⟨3673941,3948339⟩,
  ⟨3673897,3948299⟩,
  ⟨3673853,3948259⟩,
  ⟨3673809,3948219⟩
]

theorem screenB599700Block11936_11968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11936 screenB599700Boundary11968 screenB599700Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11936 screenB599700Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11968_12000 : List CellEndpoint := [
  ⟨3673766,3948178⟩,
  ⟨3673722,3948138⟩,
  ⟨3673678,3948098⟩,
  ⟨3673634,3948058⟩,
  ⟨3673591,3948018⟩,
  ⟨3673547,3947978⟩,
  ⟨3673503,3947938⟩,
  ⟨3673459,3947898⟩,
  ⟨3673416,3947858⟩,
  ⟨3673372,3947818⟩,
  ⟨3673328,3947778⟩,
  ⟨3673285,3947739⟩,
  ⟨3673241,3947699⟩,
  ⟨3673197,3947659⟩,
  ⟨3673153,3947619⟩,
  ⟨3673110,3947579⟩,
  ⟨3673066,3947539⟩,
  ⟨3673022,3947499⟩,
  ⟨3672979,3947459⟩,
  ⟨3672935,3947419⟩,
  ⟨3672891,3947379⟩,
  ⟨3672848,3947339⟩,
  ⟨3672804,3947299⟩,
  ⟨3672760,3947259⟩,
  ⟨3672717,3947219⟩,
  ⟨3672673,3947179⟩,
  ⟨3672629,3947139⟩,
  ⟨3672586,3947099⟩,
  ⟨3672542,3947059⟩,
  ⟨3672498,3947019⟩,
  ⟨3672455,3946979⟩,
  ⟨3672411,3946939⟩
]

theorem screenB599700Block11968_12000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11968 screenB599700Boundary12000 screenB599700Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11968 screenB599700Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12000_12032 : List CellEndpoint := [
  ⟨3672367,3946900⟩,
  ⟨3672324,3946860⟩,
  ⟨3672280,3946820⟩,
  ⟨3672236,3946780⟩,
  ⟨3672193,3946740⟩,
  ⟨3672149,3946700⟩,
  ⟨3672105,3946660⟩,
  ⟨3672062,3946620⟩,
  ⟨3672018,3946580⟩,
  ⟨3671974,3946540⟩,
  ⟨3671931,3946500⟩,
  ⟨3671887,3946461⟩,
  ⟨3671844,3946421⟩,
  ⟨3671800,3946381⟩,
  ⟨3671756,3946341⟩,
  ⟨3671713,3946301⟩,
  ⟨3671669,3946261⟩,
  ⟨3671626,3946221⟩,
  ⟨3671582,3946181⟩,
  ⟨3671538,3946142⟩,
  ⟨3671495,3946102⟩,
  ⟨3671451,3946062⟩,
  ⟨3671408,3946022⟩,
  ⟨3671364,3945982⟩,
  ⟨3671320,3945942⟩,
  ⟨3671277,3945902⟩,
  ⟨3671233,3945863⟩,
  ⟨3671190,3945823⟩,
  ⟨3671146,3945783⟩,
  ⟨3671102,3945743⟩,
  ⟨3671059,3945703⟩,
  ⟨3671015,3945663⟩
]

theorem screenB599700Block12000_12032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12000 screenB599700Boundary12032 screenB599700Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12000 screenB599700Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12032_12064 : List CellEndpoint := [
  ⟨3670972,3945624⟩,
  ⟨3670928,3945584⟩,
  ⟨3670885,3945544⟩,
  ⟨3670841,3945504⟩,
  ⟨3670798,3945464⟩,
  ⟨3670754,3945425⟩,
  ⟨3670710,3945385⟩,
  ⟨3670667,3945345⟩,
  ⟨3670623,3945305⟩,
  ⟨3670580,3945265⟩,
  ⟨3670536,3945225⟩,
  ⟨3670493,3945186⟩,
  ⟨3670449,3945146⟩,
  ⟨3670406,3945106⟩,
  ⟨3670362,3945066⟩,
  ⟨3670319,3945027⟩,
  ⟨3670275,3944987⟩,
  ⟨3670232,3944947⟩,
  ⟨3670188,3944907⟩,
  ⟨3670145,3944867⟩,
  ⟨3670101,3944828⟩,
  ⟨3670058,3944788⟩,
  ⟨3670014,3944748⟩,
  ⟨3669971,3944708⟩,
  ⟨3669927,3944669⟩,
  ⟨3669884,3944629⟩,
  ⟨3669840,3944589⟩,
  ⟨3669797,3944549⟩,
  ⟨3669753,3944510⟩,
  ⟨3669710,3944470⟩,
  ⟨3669666,3944430⟩,
  ⟨3669623,3944390⟩
]

theorem screenB599700Block12032_12064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12032 screenB599700Boundary12064 screenB599700Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12032 screenB599700Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12064_12096 : List CellEndpoint := [
  ⟨3669579,3944351⟩,
  ⟨3669536,3944311⟩,
  ⟨3669492,3944271⟩,
  ⟨3669449,3944232⟩,
  ⟨3669405,3944192⟩,
  ⟨3669362,3944152⟩,
  ⟨3669318,3944112⟩,
  ⟨3669275,3944073⟩,
  ⟨3669231,3944033⟩,
  ⟨3669188,3943993⟩,
  ⟨3669145,3943954⟩,
  ⟨3669101,3943914⟩,
  ⟨3669058,3943874⟩,
  ⟨3669014,3943834⟩,
  ⟨3668971,3943795⟩,
  ⟨3668927,3943755⟩,
  ⟨3668884,3943715⟩,
  ⟨3668840,3943676⟩,
  ⟨3668797,3943636⟩,
  ⟨3668754,3943596⟩,
  ⟨3668710,3943557⟩,
  ⟨3668667,3943517⟩,
  ⟨3668623,3943477⟩,
  ⟨3668580,3943438⟩,
  ⟨3668537,3943398⟩,
  ⟨3668493,3943358⟩,
  ⟨3668450,3943319⟩,
  ⟨3668406,3943279⟩,
  ⟨3668363,3943239⟩,
  ⟨3668320,3943200⟩,
  ⟨3668276,3943160⟩,
  ⟨3668233,3943120⟩
]

theorem screenB599700Block12064_12096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12064 screenB599700Boundary12096 screenB599700Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12064 screenB599700Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12096_12128 : List CellEndpoint := [
  ⟨3668190,3943081⟩,
  ⟨3668146,3943041⟩,
  ⟨3668103,3943002⟩,
  ⟨3668059,3942962⟩,
  ⟨3668016,3942922⟩,
  ⟨3667973,3942883⟩,
  ⟨3667929,3942843⟩,
  ⟨3667886,3942803⟩,
  ⟨3667843,3942764⟩,
  ⟨3667799,3942724⟩,
  ⟨3667756,3942685⟩,
  ⟨3667713,3942645⟩,
  ⟨3667669,3942605⟩,
  ⟨3667626,3942566⟩,
  ⟨3667582,3942526⟩,
  ⟨3667539,3942487⟩,
  ⟨3667496,3942447⟩,
  ⟨3667452,3942407⟩,
  ⟨3667409,3942368⟩,
  ⟨3667366,3942328⟩,
  ⟨3667323,3942289⟩,
  ⟨3667279,3942249⟩,
  ⟨3667236,3942209⟩,
  ⟨3667193,3942170⟩,
  ⟨3667149,3942130⟩,
  ⟨3667106,3942091⟩,
  ⟨3667063,3942051⟩,
  ⟨3667019,3942012⟩,
  ⟨3666976,3941972⟩,
  ⟨3666933,3941933⟩,
  ⟨3666889,3941893⟩,
  ⟨3666846,3941853⟩
]

theorem screenB599700Block12096_12128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12096 screenB599700Boundary12128 screenB599700Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12096 screenB599700Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12128_12160 : List CellEndpoint := [
  ⟨3666803,3941814⟩,
  ⟨3666760,3941774⟩,
  ⟨3666716,3941735⟩,
  ⟨3666673,3941695⟩,
  ⟨3666630,3941656⟩,
  ⟨3666587,3941616⟩,
  ⟨3666543,3941577⟩,
  ⟨3666500,3941537⟩,
  ⟨3666457,3941498⟩,
  ⟨3666413,3941458⟩,
  ⟨3666370,3941419⟩,
  ⟨3666327,3941379⟩,
  ⟨3666284,3941340⟩,
  ⟨3666240,3941300⟩,
  ⟨3666197,3941261⟩,
  ⟨3666154,3941221⟩,
  ⟨3666111,3941182⟩,
  ⟨3666067,3941142⟩,
  ⟨3666024,3941103⟩,
  ⟨3665981,3941063⟩,
  ⟨3665938,3941024⟩,
  ⟨3665895,3940984⟩,
  ⟨3665851,3940945⟩,
  ⟨3665808,3940905⟩,
  ⟨3665765,3940866⟩,
  ⟨3665722,3940826⟩,
  ⟨3665678,3940787⟩,
  ⟨3665635,3940747⟩,
  ⟨3665592,3940708⟩,
  ⟨3665549,3940668⟩,
  ⟨3665506,3940629⟩,
  ⟨3665462,3940589⟩
]

theorem screenB599700Block12128_12160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12128 screenB599700Boundary12160 screenB599700Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12128 screenB599700Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12160_12192 : List CellEndpoint := [
  ⟨3665419,3940550⟩,
  ⟨3665376,3940510⟩,
  ⟨3665333,3940471⟩,
  ⟨3665290,3940432⟩,
  ⟨3665246,3940392⟩,
  ⟨3665203,3940353⟩,
  ⟨3665160,3940313⟩,
  ⟨3665117,3940274⟩,
  ⟨3665074,3940234⟩,
  ⟨3665030,3940195⟩,
  ⟨3664987,3940156⟩,
  ⟨3664944,3940116⟩,
  ⟨3664901,3940077⟩,
  ⟨3664858,3940037⟩,
  ⟨3664815,3939998⟩,
  ⟨3664771,3939958⟩,
  ⟨3664728,3939919⟩,
  ⟨3664685,3939880⟩,
  ⟨3664642,3939840⟩,
  ⟨3664599,3939801⟩,
  ⟨3664556,3939761⟩,
  ⟨3664513,3939722⟩,
  ⟨3664469,3939683⟩,
  ⟨3664426,3939643⟩,
  ⟨3664383,3939604⟩,
  ⟨3664340,3939565⟩,
  ⟨3664297,3939525⟩,
  ⟨3664254,3939486⟩,
  ⟨3664211,3939446⟩,
  ⟨3664168,3939407⟩,
  ⟨3664124,3939368⟩,
  ⟨3664081,3939328⟩
]

theorem screenB599700Block12160_12192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12160 screenB599700Boundary12192 screenB599700Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12160 screenB599700Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12192_12224 : List CellEndpoint := [
  ⟨3664038,3939289⟩,
  ⟨3663995,3939250⟩,
  ⟨3663952,3939210⟩,
  ⟨3663909,3939171⟩,
  ⟨3663866,3939132⟩,
  ⟨3663823,3939092⟩,
  ⟨3663780,3939053⟩,
  ⟨3663736,3939013⟩,
  ⟨3663693,3938974⟩,
  ⟨3663650,3938935⟩,
  ⟨3663607,3938895⟩,
  ⟨3663564,3938856⟩,
  ⟨3663521,3938817⟩,
  ⟨3663478,3938778⟩,
  ⟨3663435,3938738⟩,
  ⟨3663392,3938699⟩,
  ⟨3663349,3938660⟩,
  ⟨3663306,3938620⟩,
  ⟨3663263,3938581⟩,
  ⟨3663220,3938542⟩,
  ⟨3663177,3938502⟩,
  ⟨3663133,3938463⟩,
  ⟨3663090,3938424⟩,
  ⟨3663047,3938384⟩,
  ⟨3663004,3938345⟩,
  ⟨3662961,3938306⟩,
  ⟨3662918,3938267⟩,
  ⟨3662875,3938227⟩,
  ⟨3662832,3938188⟩,
  ⟨3662789,3938149⟩,
  ⟨3662746,3938109⟩,
  ⟨3662703,3938070⟩
]

theorem screenB599700Block12192_12224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12192 screenB599700Boundary12224 screenB599700Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12192 screenB599700Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12224_12256 : List CellEndpoint := [
  ⟨3662660,3938031⟩,
  ⟨3662617,3937992⟩,
  ⟨3662574,3937952⟩,
  ⟨3662531,3937913⟩,
  ⟨3662488,3937874⟩,
  ⟨3662445,3937835⟩,
  ⟨3662402,3937795⟩,
  ⟨3662359,3937756⟩,
  ⟨3662316,3937717⟩,
  ⟨3662273,3937678⟩,
  ⟨3662230,3937638⟩,
  ⟨3662187,3937599⟩,
  ⟨3662144,3937560⟩,
  ⟨3662101,3937521⟩,
  ⟨3662058,3937481⟩,
  ⟨3662015,3937442⟩,
  ⟨3661972,3937403⟩,
  ⟨3661929,3937364⟩,
  ⟨3661886,3937325⟩,
  ⟨3661843,3937285⟩,
  ⟨3661800,3937246⟩,
  ⟨3661757,3937207⟩,
  ⟨3661715,3937168⟩,
  ⟨3661672,3937128⟩,
  ⟨3661629,3937089⟩,
  ⟨3661586,3937050⟩,
  ⟨3661543,3937011⟩,
  ⟨3661500,3936972⟩,
  ⟨3661457,3936933⟩,
  ⟨3661414,3936893⟩,
  ⟨3661371,3936854⟩,
  ⟨3661328,3936815⟩
]

theorem screenB599700Block12224_12256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12224 screenB599700Boundary12256 screenB599700Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12224 screenB599700Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12256_12288 : List CellEndpoint := [
  ⟨3661285,3936776⟩,
  ⟨3661242,3936737⟩,
  ⟨3661199,3936697⟩,
  ⟨3661156,3936658⟩,
  ⟨3661114,3936619⟩,
  ⟨3661071,3936580⟩,
  ⟨3661028,3936541⟩,
  ⟨3660985,3936502⟩,
  ⟨3660942,3936462⟩,
  ⟨3660899,3936423⟩,
  ⟨3660856,3936384⟩,
  ⟨3660813,3936345⟩,
  ⟨3660770,3936306⟩,
  ⟨3660727,3936267⟩,
  ⟨3660685,3936228⟩,
  ⟨3660642,3936188⟩,
  ⟨3660599,3936149⟩,
  ⟨3660556,3936110⟩,
  ⟨3660513,3936071⟩,
  ⟨3660470,3936032⟩,
  ⟨3660427,3935993⟩,
  ⟨3660384,3935954⟩,
  ⟨3660342,3935915⟩,
  ⟨3660299,3935875⟩,
  ⟨3660256,3935836⟩,
  ⟨3660213,3935797⟩,
  ⟨3660170,3935758⟩,
  ⟨3660127,3935719⟩,
  ⟨3660084,3935680⟩,
  ⟨3660042,3935641⟩,
  ⟨3659999,3935602⟩,
  ⟨3659956,3935563⟩
]

theorem screenB599700Block12256_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12256 screenB599700Boundary12288 screenB599700Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12256 screenB599700Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11264_11328 : List CellEndpoint := screenB599700Rows11264_11296++screenB599700Rows11296_11328
theorem screenB599700Block11264_11328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary11328 screenB599700Rows11264_11328 :=
  screenB599700Block11264_11296.append screenB599700Block11296_11328

def screenB599700Rows11328_11392 : List CellEndpoint := screenB599700Rows11328_11360++screenB599700Rows11360_11392
theorem screenB599700Block11328_11392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11328 screenB599700Boundary11392 screenB599700Rows11328_11392 :=
  screenB599700Block11328_11360.append screenB599700Block11360_11392

def screenB599700Rows11264_11392 : List CellEndpoint := screenB599700Rows11264_11328++screenB599700Rows11328_11392
theorem screenB599700Block11264_11392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary11392 screenB599700Rows11264_11392 :=
  screenB599700Block11264_11328.append screenB599700Block11328_11392

def screenB599700Rows11392_11456 : List CellEndpoint := screenB599700Rows11392_11424++screenB599700Rows11424_11456
theorem screenB599700Block11392_11456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11392 screenB599700Boundary11456 screenB599700Rows11392_11456 :=
  screenB599700Block11392_11424.append screenB599700Block11424_11456

def screenB599700Rows11456_11520 : List CellEndpoint := screenB599700Rows11456_11488++screenB599700Rows11488_11520
theorem screenB599700Block11456_11520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11456 screenB599700Boundary11520 screenB599700Rows11456_11520 :=
  screenB599700Block11456_11488.append screenB599700Block11488_11520

def screenB599700Rows11392_11520 : List CellEndpoint := screenB599700Rows11392_11456++screenB599700Rows11456_11520
theorem screenB599700Block11392_11520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11392 screenB599700Boundary11520 screenB599700Rows11392_11520 :=
  screenB599700Block11392_11456.append screenB599700Block11456_11520

def screenB599700Rows11264_11520 : List CellEndpoint := screenB599700Rows11264_11392++screenB599700Rows11392_11520
theorem screenB599700Block11264_11520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary11520 screenB599700Rows11264_11520 :=
  screenB599700Block11264_11392.append screenB599700Block11392_11520

def screenB599700Rows11520_11584 : List CellEndpoint := screenB599700Rows11520_11552++screenB599700Rows11552_11584
theorem screenB599700Block11520_11584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11520 screenB599700Boundary11584 screenB599700Rows11520_11584 :=
  screenB599700Block11520_11552.append screenB599700Block11552_11584

def screenB599700Rows11584_11648 : List CellEndpoint := screenB599700Rows11584_11616++screenB599700Rows11616_11648
theorem screenB599700Block11584_11648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11584 screenB599700Boundary11648 screenB599700Rows11584_11648 :=
  screenB599700Block11584_11616.append screenB599700Block11616_11648

def screenB599700Rows11520_11648 : List CellEndpoint := screenB599700Rows11520_11584++screenB599700Rows11584_11648
theorem screenB599700Block11520_11648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11520 screenB599700Boundary11648 screenB599700Rows11520_11648 :=
  screenB599700Block11520_11584.append screenB599700Block11584_11648

def screenB599700Rows11648_11712 : List CellEndpoint := screenB599700Rows11648_11680++screenB599700Rows11680_11712
theorem screenB599700Block11648_11712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11648 screenB599700Boundary11712 screenB599700Rows11648_11712 :=
  screenB599700Block11648_11680.append screenB599700Block11680_11712

def screenB599700Rows11712_11776 : List CellEndpoint := screenB599700Rows11712_11744++screenB599700Rows11744_11776
theorem screenB599700Block11712_11776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11712 screenB599700Boundary11776 screenB599700Rows11712_11776 :=
  screenB599700Block11712_11744.append screenB599700Block11744_11776

def screenB599700Rows11648_11776 : List CellEndpoint := screenB599700Rows11648_11712++screenB599700Rows11712_11776
theorem screenB599700Block11648_11776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11648 screenB599700Boundary11776 screenB599700Rows11648_11776 :=
  screenB599700Block11648_11712.append screenB599700Block11712_11776

def screenB599700Rows11520_11776 : List CellEndpoint := screenB599700Rows11520_11648++screenB599700Rows11648_11776
theorem screenB599700Block11520_11776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11520 screenB599700Boundary11776 screenB599700Rows11520_11776 :=
  screenB599700Block11520_11648.append screenB599700Block11648_11776

def screenB599700Rows11264_11776 : List CellEndpoint := screenB599700Rows11264_11520++screenB599700Rows11520_11776
theorem screenB599700Block11264_11776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary11776 screenB599700Rows11264_11776 :=
  screenB599700Block11264_11520.append screenB599700Block11520_11776

def screenB599700Rows11776_11840 : List CellEndpoint := screenB599700Rows11776_11808++screenB599700Rows11808_11840
theorem screenB599700Block11776_11840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11776 screenB599700Boundary11840 screenB599700Rows11776_11840 :=
  screenB599700Block11776_11808.append screenB599700Block11808_11840

def screenB599700Rows11840_11904 : List CellEndpoint := screenB599700Rows11840_11872++screenB599700Rows11872_11904
theorem screenB599700Block11840_11904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11840 screenB599700Boundary11904 screenB599700Rows11840_11904 :=
  screenB599700Block11840_11872.append screenB599700Block11872_11904

def screenB599700Rows11776_11904 : List CellEndpoint := screenB599700Rows11776_11840++screenB599700Rows11840_11904
theorem screenB599700Block11776_11904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11776 screenB599700Boundary11904 screenB599700Rows11776_11904 :=
  screenB599700Block11776_11840.append screenB599700Block11840_11904

def screenB599700Rows11904_11968 : List CellEndpoint := screenB599700Rows11904_11936++screenB599700Rows11936_11968
theorem screenB599700Block11904_11968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11904 screenB599700Boundary11968 screenB599700Rows11904_11968 :=
  screenB599700Block11904_11936.append screenB599700Block11936_11968

def screenB599700Rows11968_12032 : List CellEndpoint := screenB599700Rows11968_12000++screenB599700Rows12000_12032
theorem screenB599700Block11968_12032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11968 screenB599700Boundary12032 screenB599700Rows11968_12032 :=
  screenB599700Block11968_12000.append screenB599700Block12000_12032

def screenB599700Rows11904_12032 : List CellEndpoint := screenB599700Rows11904_11968++screenB599700Rows11968_12032
theorem screenB599700Block11904_12032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11904 screenB599700Boundary12032 screenB599700Rows11904_12032 :=
  screenB599700Block11904_11968.append screenB599700Block11968_12032

def screenB599700Rows11776_12032 : List CellEndpoint := screenB599700Rows11776_11904++screenB599700Rows11904_12032
theorem screenB599700Block11776_12032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11776 screenB599700Boundary12032 screenB599700Rows11776_12032 :=
  screenB599700Block11776_11904.append screenB599700Block11904_12032

def screenB599700Rows12032_12096 : List CellEndpoint := screenB599700Rows12032_12064++screenB599700Rows12064_12096
theorem screenB599700Block12032_12096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12032 screenB599700Boundary12096 screenB599700Rows12032_12096 :=
  screenB599700Block12032_12064.append screenB599700Block12064_12096

def screenB599700Rows12096_12160 : List CellEndpoint := screenB599700Rows12096_12128++screenB599700Rows12128_12160
theorem screenB599700Block12096_12160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12096 screenB599700Boundary12160 screenB599700Rows12096_12160 :=
  screenB599700Block12096_12128.append screenB599700Block12128_12160

def screenB599700Rows12032_12160 : List CellEndpoint := screenB599700Rows12032_12096++screenB599700Rows12096_12160
theorem screenB599700Block12032_12160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12032 screenB599700Boundary12160 screenB599700Rows12032_12160 :=
  screenB599700Block12032_12096.append screenB599700Block12096_12160

def screenB599700Rows12160_12224 : List CellEndpoint := screenB599700Rows12160_12192++screenB599700Rows12192_12224
theorem screenB599700Block12160_12224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12160 screenB599700Boundary12224 screenB599700Rows12160_12224 :=
  screenB599700Block12160_12192.append screenB599700Block12192_12224

def screenB599700Rows12224_12288 : List CellEndpoint := screenB599700Rows12224_12256++screenB599700Rows12256_12288
theorem screenB599700Block12224_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12224 screenB599700Boundary12288 screenB599700Rows12224_12288 :=
  screenB599700Block12224_12256.append screenB599700Block12256_12288

def screenB599700Rows12160_12288 : List CellEndpoint := screenB599700Rows12160_12224++screenB599700Rows12224_12288
theorem screenB599700Block12160_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12160 screenB599700Boundary12288 screenB599700Rows12160_12288 :=
  screenB599700Block12160_12224.append screenB599700Block12224_12288

def screenB599700Rows12032_12288 : List CellEndpoint := screenB599700Rows12032_12160++screenB599700Rows12160_12288
theorem screenB599700Block12032_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12032 screenB599700Boundary12288 screenB599700Rows12032_12288 :=
  screenB599700Block12032_12160.append screenB599700Block12160_12288

def screenB599700Rows11776_12288 : List CellEndpoint := screenB599700Rows11776_12032++screenB599700Rows12032_12288
theorem screenB599700Block11776_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11776 screenB599700Boundary12288 screenB599700Rows11776_12288 :=
  screenB599700Block11776_12032.append screenB599700Block12032_12288

def screenB599700Rows11264_12288 : List CellEndpoint := screenB599700Rows11264_11776++screenB599700Rows11776_12288
theorem screenB599700Block11264_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11264 screenB599700Boundary12288 screenB599700Rows11264_12288 :=
  screenB599700Block11264_11776.append screenB599700Block11776_12288

end V8.RealModel.ScreenGrid
