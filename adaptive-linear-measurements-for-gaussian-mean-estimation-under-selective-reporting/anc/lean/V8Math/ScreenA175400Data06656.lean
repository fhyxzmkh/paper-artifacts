import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows06656_06688 : List CellEndpoint := [
  ⟨3644290,3918104⟩,
  ⟨3644212,3918031⟩,
  ⟨3644135,3917959⟩,
  ⟨3644057,3917886⟩,
  ⟨3643980,3917814⟩,
  ⟨3643902,3917742⟩,
  ⟨3643825,3917669⟩,
  ⟨3643747,3917597⟩,
  ⟨3643670,3917524⟩,
  ⟨3643592,3917452⟩,
  ⟨3643515,3917380⟩,
  ⟨3643437,3917307⟩,
  ⟨3643360,3917235⟩,
  ⟨3643283,3917163⟩,
  ⟨3643205,3917090⟩,
  ⟨3643128,3917018⟩,
  ⟨3643050,3916946⟩,
  ⟨3642973,3916873⟩,
  ⟨3642896,3916801⟩,
  ⟨3642818,3916729⟩,
  ⟨3642741,3916657⟩,
  ⟨3642664,3916584⟩,
  ⟨3642586,3916512⟩,
  ⟨3642509,3916440⟩,
  ⟨3642432,3916368⟩,
  ⟨3642354,3916295⟩,
  ⟨3642277,3916223⟩,
  ⟨3642200,3916151⟩,
  ⟨3642123,3916079⟩,
  ⟨3642045,3916007⟩,
  ⟨3641968,3915935⟩,
  ⟨3641891,3915862⟩
]

theorem screenA175400Block06656_06688 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06656 screenA175400Boundary06688 screenA175400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6656 screenA175400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06688_06720 : List CellEndpoint := [
  ⟨3641814,3915790⟩,
  ⟨3641736,3915718⟩,
  ⟨3641659,3915646⟩,
  ⟨3641582,3915574⟩,
  ⟨3641505,3915502⟩,
  ⟨3641428,3915430⟩,
  ⟨3641351,3915358⟩,
  ⟨3641273,3915286⟩,
  ⟨3641196,3915213⟩,
  ⟨3641119,3915141⟩,
  ⟨3641042,3915069⟩,
  ⟨3640965,3914997⟩,
  ⟨3640888,3914925⟩,
  ⟨3640811,3914853⟩,
  ⟨3640734,3914781⟩,
  ⟨3640656,3914709⟩,
  ⟨3640579,3914637⟩,
  ⟨3640502,3914565⟩,
  ⟨3640425,3914493⟩,
  ⟨3640348,3914421⟩,
  ⟨3640271,3914349⟩,
  ⟨3640194,3914277⟩,
  ⟨3640117,3914206⟩,
  ⟨3640040,3914134⟩,
  ⟨3639963,3914062⟩,
  ⟨3639886,3913990⟩,
  ⟨3639809,3913918⟩,
  ⟨3639732,3913846⟩,
  ⟨3639655,3913774⟩,
  ⟨3639578,3913702⟩,
  ⟨3639501,3913630⟩,
  ⟨3639425,3913559⟩
]

theorem screenA175400Block06688_06720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06688 screenA175400Boundary06720 screenA175400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6688 screenA175400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06720_06752 : List CellEndpoint := [
  ⟨3639348,3913487⟩,
  ⟨3639271,3913415⟩,
  ⟨3639194,3913343⟩,
  ⟨3639117,3913271⟩,
  ⟨3639040,3913199⟩,
  ⟨3638963,3913128⟩,
  ⟨3638886,3913056⟩,
  ⟨3638810,3912984⟩,
  ⟨3638733,3912912⟩,
  ⟨3638656,3912841⟩,
  ⟨3638579,3912769⟩,
  ⟨3638502,3912697⟩,
  ⟨3638425,3912625⟩,
  ⟨3638349,3912554⟩,
  ⟨3638272,3912482⟩,
  ⟨3638195,3912410⟩,
  ⟨3638118,3912339⟩,
  ⟨3638042,3912267⟩,
  ⟨3637965,3912195⟩,
  ⟨3637888,3912124⟩,
  ⟨3637812,3912052⟩,
  ⟨3637735,3911980⟩,
  ⟨3637658,3911909⟩,
  ⟨3637581,3911837⟩,
  ⟨3637505,3911765⟩,
  ⟨3637428,3911694⟩,
  ⟨3637351,3911622⟩,
  ⟨3637275,3911551⟩,
  ⟨3637198,3911479⟩,
  ⟨3637122,3911408⟩,
  ⟨3637045,3911336⟩,
  ⟨3636968,3911264⟩
]

theorem screenA175400Block06720_06752 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06720 screenA175400Boundary06752 screenA175400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6720 screenA175400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06752_06784 : List CellEndpoint := [
  ⟨3636892,3911193⟩,
  ⟨3636815,3911121⟩,
  ⟨3636739,3911050⟩,
  ⟨3636662,3910978⟩,
  ⟨3636585,3910907⟩,
  ⟨3636509,3910835⟩,
  ⟨3636432,3910764⟩,
  ⟨3636356,3910692⟩,
  ⟨3636279,3910621⟩,
  ⟨3636203,3910550⟩,
  ⟨3636126,3910478⟩,
  ⟨3636050,3910407⟩,
  ⟨3635973,3910335⟩,
  ⟨3635897,3910264⟩,
  ⟨3635821,3910192⟩,
  ⟨3635744,3910121⟩,
  ⟨3635668,3910050⟩,
  ⟨3635591,3909978⟩,
  ⟨3635515,3909907⟩,
  ⟨3635438,3909836⟩,
  ⟨3635362,3909764⟩,
  ⟨3635286,3909693⟩,
  ⟨3635209,3909622⟩,
  ⟨3635133,3909550⟩,
  ⟨3635056,3909479⟩,
  ⟨3634980,3909408⟩,
  ⟨3634904,3909336⟩,
  ⟨3634827,3909265⟩,
  ⟨3634751,3909194⟩,
  ⟨3634675,3909122⟩,
  ⟨3634598,3909051⟩,
  ⟨3634522,3908980⟩
]

theorem screenA175400Block06752_06784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06752 screenA175400Boundary06784 screenA175400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6752 screenA175400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06784_06816 : List CellEndpoint := [
  ⟨3634446,3908909⟩,
  ⟨3634370,3908838⟩,
  ⟨3634293,3908766⟩,
  ⟨3634217,3908695⟩,
  ⟨3634141,3908624⟩,
  ⟨3634065,3908553⟩,
  ⟨3633988,3908482⟩,
  ⟨3633912,3908410⟩,
  ⟨3633836,3908339⟩,
  ⟨3633760,3908268⟩,
  ⟨3633684,3908197⟩,
  ⟨3633607,3908126⟩,
  ⟨3633531,3908055⟩,
  ⟨3633455,3907984⟩,
  ⟨3633379,3907912⟩,
  ⟨3633303,3907841⟩,
  ⟨3633227,3907770⟩,
  ⟨3633150,3907699⟩,
  ⟨3633074,3907628⟩,
  ⟨3632998,3907557⟩,
  ⟨3632922,3907486⟩,
  ⟨3632846,3907415⟩,
  ⟨3632770,3907344⟩,
  ⟨3632694,3907273⟩,
  ⟨3632618,3907202⟩,
  ⟨3632542,3907131⟩,
  ⟨3632466,3907060⟩,
  ⟨3632390,3906989⟩,
  ⟨3632314,3906918⟩,
  ⟨3632238,3906847⟩,
  ⟨3632162,3906776⟩,
  ⟨3632086,3906705⟩
]

theorem screenA175400Block06784_06816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06784 screenA175400Boundary06816 screenA175400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6784 screenA175400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06816_06848 : List CellEndpoint := [
  ⟨3632010,3906634⟩,
  ⟨3631934,3906563⟩,
  ⟨3631858,3906492⟩,
  ⟨3631782,3906421⟩,
  ⟨3631706,3906350⟩,
  ⟨3631630,3906280⟩,
  ⟨3631554,3906209⟩,
  ⟨3631478,3906138⟩,
  ⟨3631402,3906067⟩,
  ⟨3631326,3905996⟩,
  ⟨3631250,3905925⟩,
  ⟨3631175,3905854⟩,
  ⟨3631099,3905784⟩,
  ⟨3631023,3905713⟩,
  ⟨3630947,3905642⟩,
  ⟨3630871,3905571⟩,
  ⟨3630795,3905500⟩,
  ⟨3630719,3905430⟩,
  ⟨3630644,3905359⟩,
  ⟨3630568,3905288⟩,
  ⟨3630492,3905217⟩,
  ⟨3630416,3905147⟩,
  ⟨3630341,3905076⟩,
  ⟨3630265,3905005⟩,
  ⟨3630189,3904934⟩,
  ⟨3630113,3904864⟩,
  ⟨3630038,3904793⟩,
  ⟨3629962,3904722⟩,
  ⟨3629886,3904652⟩,
  ⟨3629810,3904581⟩,
  ⟨3629735,3904510⟩,
  ⟨3629659,3904440⟩
]

theorem screenA175400Block06816_06848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06816 screenA175400Boundary06848 screenA175400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6816 screenA175400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06848_06880 : List CellEndpoint := [
  ⟨3629583,3904369⟩,
  ⟨3629508,3904298⟩,
  ⟨3629432,3904228⟩,
  ⟨3629356,3904157⟩,
  ⟨3629281,3904087⟩,
  ⟨3629205,3904016⟩,
  ⟨3629129,3903945⟩,
  ⟨3629054,3903875⟩,
  ⟨3628978,3903804⟩,
  ⟨3628903,3903734⟩,
  ⟨3628827,3903663⟩,
  ⟨3628752,3903593⟩,
  ⟨3628676,3903522⟩,
  ⟨3628600,3903451⟩,
  ⟨3628525,3903381⟩,
  ⟨3628449,3903310⟩,
  ⟨3628374,3903240⟩,
  ⟨3628298,3903169⟩,
  ⟨3628223,3903099⟩,
  ⟨3628147,3903029⟩,
  ⟨3628072,3902958⟩,
  ⟨3627996,3902888⟩,
  ⟨3627921,3902817⟩,
  ⟨3627845,3902747⟩,
  ⟨3627770,3902676⟩,
  ⟨3627695,3902606⟩,
  ⟨3627619,3902535⟩,
  ⟨3627544,3902465⟩,
  ⟨3627468,3902395⟩,
  ⟨3627393,3902324⟩,
  ⟨3627317,3902254⟩,
  ⟨3627242,3902184⟩
]

theorem screenA175400Block06848_06880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06848 screenA175400Boundary06880 screenA175400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6848 screenA175400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06880_06912 : List CellEndpoint := [
  ⟨3627167,3902113⟩,
  ⟨3627091,3902043⟩,
  ⟨3627016,3901973⟩,
  ⟨3626941,3901902⟩,
  ⟨3626865,3901832⟩,
  ⟨3626790,3901762⟩,
  ⟨3626715,3901691⟩,
  ⟨3626639,3901621⟩,
  ⟨3626564,3901551⟩,
  ⟨3626489,3901480⟩,
  ⟨3626413,3901410⟩,
  ⟨3626338,3901340⟩,
  ⟨3626263,3901270⟩,
  ⟨3626188,3901200⟩,
  ⟨3626112,3901129⟩,
  ⟨3626037,3901059⟩,
  ⟨3625962,3900989⟩,
  ⟨3625887,3900919⟩,
  ⟨3625811,3900848⟩,
  ⟨3625736,3900778⟩,
  ⟨3625661,3900708⟩,
  ⟨3625586,3900638⟩,
  ⟨3625511,3900568⟩,
  ⟨3625436,3900498⟩,
  ⟨3625360,3900428⟩,
  ⟨3625285,3900357⟩,
  ⟨3625210,3900287⟩,
  ⟨3625135,3900217⟩,
  ⟨3625060,3900147⟩,
  ⟨3624985,3900077⟩,
  ⟨3624910,3900007⟩,
  ⟨3624835,3899937⟩
]

theorem screenA175400Block06880_06912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06880 screenA175400Boundary06912 screenA175400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6880 screenA175400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06912_06944 : List CellEndpoint := [
  ⟨3624759,3899867⟩,
  ⟨3624684,3899797⟩,
  ⟨3624609,3899727⟩,
  ⟨3624534,3899657⟩,
  ⟨3624459,3899587⟩,
  ⟨3624384,3899517⟩,
  ⟨3624309,3899447⟩,
  ⟨3624234,3899377⟩,
  ⟨3624159,3899307⟩,
  ⟨3624084,3899237⟩,
  ⟨3624009,3899167⟩,
  ⟨3623934,3899097⟩,
  ⟨3623859,3899027⟩,
  ⟨3623784,3898957⟩,
  ⟨3623709,3898887⟩,
  ⟨3623634,3898817⟩,
  ⟨3623559,3898747⟩,
  ⟨3623485,3898677⟩,
  ⟨3623410,3898607⟩,
  ⟨3623335,3898537⟩,
  ⟨3623260,3898467⟩,
  ⟨3623185,3898398⟩,
  ⟨3623110,3898328⟩,
  ⟨3623035,3898258⟩,
  ⟨3622960,3898188⟩,
  ⟨3622885,3898118⟩,
  ⟨3622811,3898048⟩,
  ⟨3622736,3897979⟩,
  ⟨3622661,3897909⟩,
  ⟨3622586,3897839⟩,
  ⟨3622511,3897769⟩,
  ⟨3622437,3897699⟩
]

theorem screenA175400Block06912_06944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06912 screenA175400Boundary06944 screenA175400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6912 screenA175400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06944_06976 : List CellEndpoint := [
  ⟨3622362,3897630⟩,
  ⟨3622287,3897560⟩,
  ⟨3622212,3897490⟩,
  ⟨3622138,3897420⟩,
  ⟨3622063,3897351⟩,
  ⟨3621988,3897281⟩,
  ⟨3621913,3897211⟩,
  ⟨3621839,3897141⟩,
  ⟨3621764,3897072⟩,
  ⟨3621689,3897002⟩,
  ⟨3621615,3896932⟩,
  ⟨3621540,3896863⟩,
  ⟨3621465,3896793⟩,
  ⟨3621391,3896723⟩,
  ⟨3621316,3896654⟩,
  ⟨3621241,3896584⟩,
  ⟨3621167,3896514⟩,
  ⟨3621092,3896445⟩,
  ⟨3621017,3896375⟩,
  ⟨3620943,3896306⟩,
  ⟨3620868,3896236⟩,
  ⟨3620794,3896166⟩,
  ⟨3620719,3896097⟩,
  ⟨3620644,3896027⟩,
  ⟨3620570,3895958⟩,
  ⟨3620495,3895888⟩,
  ⟨3620421,3895819⟩,
  ⟨3620346,3895749⟩,
  ⟨3620272,3895679⟩,
  ⟨3620197,3895610⟩,
  ⟨3620123,3895540⟩,
  ⟨3620048,3895471⟩
]

theorem screenA175400Block06944_06976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06944 screenA175400Boundary06976 screenA175400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6944 screenA175400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06976_07008 : List CellEndpoint := [
  ⟨3619974,3895401⟩,
  ⟨3619899,3895332⟩,
  ⟨3619825,3895263⟩,
  ⟨3619750,3895193⟩,
  ⟨3619676,3895124⟩,
  ⟨3619601,3895054⟩,
  ⟨3619527,3894985⟩,
  ⟨3619452,3894915⟩,
  ⟨3619378,3894846⟩,
  ⟨3619304,3894776⟩,
  ⟨3619229,3894707⟩,
  ⟨3619155,3894638⟩,
  ⟨3619080,3894568⟩,
  ⟨3619006,3894499⟩,
  ⟨3618932,3894430⟩,
  ⟨3618857,3894360⟩,
  ⟨3618783,3894291⟩,
  ⟨3618709,3894221⟩,
  ⟨3618634,3894152⟩,
  ⟨3618560,3894083⟩,
  ⟨3618486,3894014⟩,
  ⟨3618411,3893944⟩,
  ⟨3618337,3893875⟩,
  ⟨3618263,3893806⟩,
  ⟨3618189,3893736⟩,
  ⟨3618114,3893667⟩,
  ⟨3618040,3893598⟩,
  ⟨3617966,3893529⟩,
  ⟨3617892,3893459⟩,
  ⟨3617817,3893390⟩,
  ⟨3617743,3893321⟩,
  ⟨3617669,3893252⟩
]

theorem screenA175400Block06976_07008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06976 screenA175400Boundary07008 screenA175400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6976 screenA175400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07008_07040 : List CellEndpoint := [
  ⟨3617595,3893182⟩,
  ⟨3617521,3893113⟩,
  ⟨3617446,3893044⟩,
  ⟨3617372,3892975⟩,
  ⟨3617298,3892906⟩,
  ⟨3617224,3892837⟩,
  ⟨3617150,3892767⟩,
  ⟨3617076,3892698⟩,
  ⟨3617001,3892629⟩,
  ⟨3616927,3892560⟩,
  ⟨3616853,3892491⟩,
  ⟨3616779,3892422⟩,
  ⟨3616705,3892353⟩,
  ⟨3616631,3892284⟩,
  ⟨3616557,3892214⟩,
  ⟨3616483,3892145⟩,
  ⟨3616409,3892076⟩,
  ⟨3616335,3892007⟩,
  ⟨3616261,3891938⟩,
  ⟨3616187,3891869⟩,
  ⟨3616112,3891800⟩,
  ⟨3616038,3891731⟩,
  ⟨3615964,3891662⟩,
  ⟨3615890,3891593⟩,
  ⟨3615816,3891524⟩,
  ⟨3615742,3891455⟩,
  ⟨3615669,3891386⟩,
  ⟨3615595,3891317⟩,
  ⟨3615521,3891248⟩,
  ⟨3615447,3891179⟩,
  ⟨3615373,3891110⟩,
  ⟨3615299,3891041⟩
]

theorem screenA175400Block07008_07040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07008 screenA175400Boundary07040 screenA175400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7008 screenA175400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07040_07072 : List CellEndpoint := [
  ⟨3615225,3890972⟩,
  ⟨3615151,3890903⟩,
  ⟨3615077,3890835⟩,
  ⟨3615003,3890766⟩,
  ⟨3614929,3890697⟩,
  ⟨3614855,3890628⟩,
  ⟨3614782,3890559⟩,
  ⟨3614708,3890490⟩,
  ⟨3614634,3890421⟩,
  ⟨3614560,3890352⟩,
  ⟨3614486,3890284⟩,
  ⟨3614412,3890215⟩,
  ⟨3614339,3890146⟩,
  ⟨3614265,3890077⟩,
  ⟨3614191,3890008⟩,
  ⟨3614117,3889940⟩,
  ⟨3614043,3889871⟩,
  ⟨3613970,3889802⟩,
  ⟨3613896,3889733⟩,
  ⟨3613822,3889664⟩,
  ⟨3613748,3889596⟩,
  ⟨3613675,3889527⟩,
  ⟨3613601,3889458⟩,
  ⟨3613527,3889389⟩,
  ⟨3613454,3889321⟩,
  ⟨3613380,3889252⟩,
  ⟨3613306,3889183⟩,
  ⟨3613233,3889115⟩,
  ⟨3613159,3889046⟩,
  ⟨3613085,3888977⟩,
  ⟨3613012,3888909⟩,
  ⟨3612938,3888840⟩
]

theorem screenA175400Block07040_07072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07040 screenA175400Boundary07072 screenA175400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7040 screenA175400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07072_07104 : List CellEndpoint := [
  ⟨3612864,3888771⟩,
  ⟨3612791,3888703⟩,
  ⟨3612717,3888634⟩,
  ⟨3612644,3888565⟩,
  ⟨3612570,3888497⟩,
  ⟨3612496,3888428⟩,
  ⟨3612423,3888360⟩,
  ⟨3612349,3888291⟩,
  ⟨3612276,3888222⟩,
  ⟨3612202,3888154⟩,
  ⟨3612129,3888085⟩,
  ⟨3612055,3888017⟩,
  ⟨3611982,3887948⟩,
  ⟨3611908,3887880⟩,
  ⟨3611834,3887811⟩,
  ⟨3611761,3887743⟩,
  ⟨3611688,3887674⟩,
  ⟨3611614,3887606⟩,
  ⟨3611541,3887537⟩,
  ⟨3611467,3887469⟩,
  ⟨3611394,3887400⟩,
  ⟨3611320,3887332⟩,
  ⟨3611247,3887263⟩,
  ⟨3611173,3887195⟩,
  ⟨3611100,3887126⟩,
  ⟨3611027,3887058⟩,
  ⟨3610953,3886989⟩,
  ⟨3610880,3886921⟩,
  ⟨3610806,3886853⟩,
  ⟨3610733,3886784⟩,
  ⟨3610660,3886716⟩,
  ⟨3610586,3886647⟩
]

theorem screenA175400Block07072_07104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07072 screenA175400Boundary07104 screenA175400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7072 screenA175400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07104_07136 : List CellEndpoint := [
  ⟨3610513,3886579⟩,
  ⟨3610440,3886511⟩,
  ⟨3610366,3886442⟩,
  ⟨3610293,3886374⟩,
  ⟨3610220,3886306⟩,
  ⟨3610146,3886237⟩,
  ⟨3610073,3886169⟩,
  ⟨3610000,3886101⟩,
  ⟨3609926,3886032⟩,
  ⟨3609853,3885964⟩,
  ⟨3609780,3885896⟩,
  ⟨3609707,3885827⟩,
  ⟨3609633,3885759⟩,
  ⟨3609560,3885691⟩,
  ⟨3609487,3885623⟩,
  ⟨3609414,3885554⟩,
  ⟨3609340,3885486⟩,
  ⟨3609267,3885418⟩,
  ⟨3609194,3885350⟩,
  ⟨3609121,3885281⟩,
  ⟨3609048,3885213⟩,
  ⟨3608975,3885145⟩,
  ⟨3608901,3885077⟩,
  ⟨3608828,3885009⟩,
  ⟨3608755,3884940⟩,
  ⟨3608682,3884872⟩,
  ⟨3608609,3884804⟩,
  ⟨3608536,3884736⟩,
  ⟨3608463,3884668⟩,
  ⟨3608390,3884600⟩,
  ⟨3608316,3884532⟩,
  ⟨3608243,3884463⟩
]

theorem screenA175400Block07104_07136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07104 screenA175400Boundary07136 screenA175400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7104 screenA175400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07136_07168 : List CellEndpoint := [
  ⟨3608170,3884395⟩,
  ⟨3608097,3884327⟩,
  ⟨3608024,3884259⟩,
  ⟨3607951,3884191⟩,
  ⟨3607878,3884123⟩,
  ⟨3607805,3884055⟩,
  ⟨3607732,3883987⟩,
  ⟨3607659,3883919⟩,
  ⟨3607586,3883851⟩,
  ⟨3607513,3883783⟩,
  ⟨3607440,3883715⟩,
  ⟨3607367,3883647⟩,
  ⟨3607294,3883579⟩,
  ⟨3607221,3883511⟩,
  ⟨3607148,3883443⟩,
  ⟨3607075,3883375⟩,
  ⟨3607002,3883307⟩,
  ⟨3606929,3883239⟩,
  ⟨3606857,3883171⟩,
  ⟨3606784,3883103⟩,
  ⟨3606711,3883035⟩,
  ⟨3606638,3882967⟩,
  ⟨3606565,3882899⟩,
  ⟨3606492,3882831⟩,
  ⟨3606419,3882763⟩,
  ⟨3606346,3882696⟩,
  ⟨3606274,3882628⟩,
  ⟨3606201,3882560⟩,
  ⟨3606128,3882492⟩,
  ⟨3606055,3882424⟩,
  ⟨3605982,3882356⟩,
  ⟨3605909,3882288⟩
]

theorem screenA175400Block07136_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07136 screenA175400Boundary07168 screenA175400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7136 screenA175400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06656_06720 : List CellEndpoint := screenA175400Rows06656_06688++screenA175400Rows06688_06720
theorem screenA175400Block06656_06720 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06656 screenA175400Boundary06720 screenA175400Rows06656_06720 :=
  screenA175400Block06656_06688.append screenA175400Block06688_06720

def screenA175400Rows06720_06784 : List CellEndpoint := screenA175400Rows06720_06752++screenA175400Rows06752_06784
theorem screenA175400Block06720_06784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06720 screenA175400Boundary06784 screenA175400Rows06720_06784 :=
  screenA175400Block06720_06752.append screenA175400Block06752_06784

def screenA175400Rows06656_06784 : List CellEndpoint := screenA175400Rows06656_06720++screenA175400Rows06720_06784
theorem screenA175400Block06656_06784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06656 screenA175400Boundary06784 screenA175400Rows06656_06784 :=
  screenA175400Block06656_06720.append screenA175400Block06720_06784

def screenA175400Rows06784_06848 : List CellEndpoint := screenA175400Rows06784_06816++screenA175400Rows06816_06848
theorem screenA175400Block06784_06848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06784 screenA175400Boundary06848 screenA175400Rows06784_06848 :=
  screenA175400Block06784_06816.append screenA175400Block06816_06848

def screenA175400Rows06848_06912 : List CellEndpoint := screenA175400Rows06848_06880++screenA175400Rows06880_06912
theorem screenA175400Block06848_06912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06848 screenA175400Boundary06912 screenA175400Rows06848_06912 :=
  screenA175400Block06848_06880.append screenA175400Block06880_06912

def screenA175400Rows06784_06912 : List CellEndpoint := screenA175400Rows06784_06848++screenA175400Rows06848_06912
theorem screenA175400Block06784_06912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06784 screenA175400Boundary06912 screenA175400Rows06784_06912 :=
  screenA175400Block06784_06848.append screenA175400Block06848_06912

def screenA175400Rows06656_06912 : List CellEndpoint := screenA175400Rows06656_06784++screenA175400Rows06784_06912
theorem screenA175400Block06656_06912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06656 screenA175400Boundary06912 screenA175400Rows06656_06912 :=
  screenA175400Block06656_06784.append screenA175400Block06784_06912

def screenA175400Rows06912_06976 : List CellEndpoint := screenA175400Rows06912_06944++screenA175400Rows06944_06976
theorem screenA175400Block06912_06976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06912 screenA175400Boundary06976 screenA175400Rows06912_06976 :=
  screenA175400Block06912_06944.append screenA175400Block06944_06976

def screenA175400Rows06976_07040 : List CellEndpoint := screenA175400Rows06976_07008++screenA175400Rows07008_07040
theorem screenA175400Block06976_07040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06976 screenA175400Boundary07040 screenA175400Rows06976_07040 :=
  screenA175400Block06976_07008.append screenA175400Block07008_07040

def screenA175400Rows06912_07040 : List CellEndpoint := screenA175400Rows06912_06976++screenA175400Rows06976_07040
theorem screenA175400Block06912_07040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06912 screenA175400Boundary07040 screenA175400Rows06912_07040 :=
  screenA175400Block06912_06976.append screenA175400Block06976_07040

def screenA175400Rows07040_07104 : List CellEndpoint := screenA175400Rows07040_07072++screenA175400Rows07072_07104
theorem screenA175400Block07040_07104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07040 screenA175400Boundary07104 screenA175400Rows07040_07104 :=
  screenA175400Block07040_07072.append screenA175400Block07072_07104

def screenA175400Rows07104_07168 : List CellEndpoint := screenA175400Rows07104_07136++screenA175400Rows07136_07168
theorem screenA175400Block07104_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07104 screenA175400Boundary07168 screenA175400Rows07104_07168 :=
  screenA175400Block07104_07136.append screenA175400Block07136_07168

def screenA175400Rows07040_07168 : List CellEndpoint := screenA175400Rows07040_07104++screenA175400Rows07104_07168
theorem screenA175400Block07040_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07040 screenA175400Boundary07168 screenA175400Rows07040_07168 :=
  screenA175400Block07040_07104.append screenA175400Block07104_07168

def screenA175400Rows06912_07168 : List CellEndpoint := screenA175400Rows06912_07040++screenA175400Rows07040_07168
theorem screenA175400Block06912_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06912 screenA175400Boundary07168 screenA175400Rows06912_07168 :=
  screenA175400Block06912_07040.append screenA175400Block07040_07168

def screenA175400Rows06656_07168 : List CellEndpoint := screenA175400Rows06656_06912++screenA175400Rows06912_07168
theorem screenA175400Block06656_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06656 screenA175400Boundary07168 screenA175400Rows06656_07168 :=
  screenA175400Block06656_06912.append screenA175400Block06912_07168

end V8.RealModel.ScreenGrid
