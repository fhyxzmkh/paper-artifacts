import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows11776_11808 : List CellEndpoint := [
  ⟨3435596,3726753⟩,
  ⟨3435549,3726711⟩,
  ⟨3435501,3726668⟩,
  ⟨3435454,3726625⟩,
  ⟨3435407,3726582⟩,
  ⟨3435359,3726539⟩,
  ⟨3435312,3726497⟩,
  ⟨3435264,3726454⟩,
  ⟨3435217,3726411⟩,
  ⟨3435169,3726368⟩,
  ⟨3435122,3726325⟩,
  ⟨3435075,3726283⟩,
  ⟨3435027,3726240⟩,
  ⟨3434980,3726197⟩,
  ⟨3434932,3726154⟩,
  ⟨3434885,3726111⟩,
  ⟨3434837,3726069⟩,
  ⟨3434790,3726026⟩,
  ⟨3434743,3725983⟩,
  ⟨3434695,3725940⟩,
  ⟨3434648,3725898⟩,
  ⟨3434601,3725855⟩,
  ⟨3434553,3725812⟩,
  ⟨3434506,3725769⟩,
  ⟨3434458,3725727⟩,
  ⟨3434411,3725684⟩,
  ⟨3434364,3725641⟩,
  ⟨3434316,3725598⟩,
  ⟨3434269,3725556⟩,
  ⟨3434222,3725513⟩,
  ⟨3434174,3725470⟩,
  ⟨3434127,3725427⟩
]

theorem screenA247400Block11776_11808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11776 screenA247400Boundary11808 screenA247400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11776 screenA247400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11808_11840 : List CellEndpoint := [
  ⟨3434079,3725385⟩,
  ⟨3434032,3725342⟩,
  ⟨3433985,3725299⟩,
  ⟨3433937,3725257⟩,
  ⟨3433890,3725214⟩,
  ⟨3433843,3725171⟩,
  ⟨3433795,3725128⟩,
  ⟨3433748,3725086⟩,
  ⟨3433701,3725043⟩,
  ⟨3433653,3725000⟩,
  ⟨3433606,3724958⟩,
  ⟨3433559,3724915⟩,
  ⟨3433512,3724872⟩,
  ⟨3433464,3724830⟩,
  ⟨3433417,3724787⟩,
  ⟨3433370,3724744⟩,
  ⟨3433322,3724701⟩,
  ⟨3433275,3724659⟩,
  ⟨3433228,3724616⟩,
  ⟨3433180,3724573⟩,
  ⟨3433133,3724531⟩,
  ⟨3433086,3724488⟩,
  ⟨3433039,3724446⟩,
  ⟨3432991,3724403⟩,
  ⟨3432944,3724360⟩,
  ⟨3432897,3724318⟩,
  ⟨3432849,3724275⟩,
  ⟨3432802,3724232⟩,
  ⟨3432755,3724190⟩,
  ⟨3432708,3724147⟩,
  ⟨3432660,3724104⟩,
  ⟨3432613,3724062⟩
]

theorem screenA247400Block11808_11840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11808 screenA247400Boundary11840 screenA247400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11808 screenA247400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11840_11872 : List CellEndpoint := [
  ⟨3432566,3724019⟩,
  ⟨3432519,3723977⟩,
  ⟨3432471,3723934⟩,
  ⟨3432424,3723891⟩,
  ⟨3432377,3723849⟩,
  ⟨3432330,3723806⟩,
  ⟨3432283,3723763⟩,
  ⟨3432235,3723721⟩,
  ⟨3432188,3723678⟩,
  ⟨3432141,3723636⟩,
  ⟨3432094,3723593⟩,
  ⟨3432046,3723550⟩,
  ⟨3431999,3723508⟩,
  ⟨3431952,3723465⟩,
  ⟨3431905,3723423⟩,
  ⟨3431858,3723380⟩,
  ⟨3431810,3723338⟩,
  ⟨3431763,3723295⟩,
  ⟨3431716,3723252⟩,
  ⟨3431669,3723210⟩,
  ⟨3431622,3723167⟩,
  ⟨3431574,3723125⟩,
  ⟨3431527,3723082⟩,
  ⟨3431480,3723040⟩,
  ⟨3431433,3722997⟩,
  ⟨3431386,3722955⟩,
  ⟨3431339,3722912⟩,
  ⟨3431291,3722870⟩,
  ⟨3431244,3722827⟩,
  ⟨3431197,3722784⟩,
  ⟨3431150,3722742⟩,
  ⟨3431103,3722699⟩
]

theorem screenA247400Block11840_11872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11840 screenA247400Boundary11872 screenA247400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11840 screenA247400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11872_11904 : List CellEndpoint := [
  ⟨3431056,3722657⟩,
  ⟨3431008,3722614⟩,
  ⟨3430961,3722572⟩,
  ⟨3430914,3722529⟩,
  ⟨3430867,3722487⟩,
  ⟨3430820,3722444⟩,
  ⟨3430773,3722402⟩,
  ⟨3430726,3722359⟩,
  ⟨3430678,3722317⟩,
  ⟨3430631,3722274⟩,
  ⟨3430584,3722232⟩,
  ⟨3430537,3722189⟩,
  ⟨3430490,3722147⟩,
  ⟨3430443,3722104⟩,
  ⟨3430396,3722062⟩,
  ⟨3430349,3722019⟩,
  ⟨3430301,3721977⟩,
  ⟨3430254,3721934⟩,
  ⟨3430207,3721892⟩,
  ⟨3430160,3721850⟩,
  ⟨3430113,3721807⟩,
  ⟨3430066,3721765⟩,
  ⟨3430019,3721722⟩,
  ⟨3429972,3721680⟩,
  ⟨3429925,3721637⟩,
  ⟨3429878,3721595⟩,
  ⟨3429831,3721552⟩,
  ⟨3429784,3721510⟩,
  ⟨3429736,3721468⟩,
  ⟨3429689,3721425⟩,
  ⟨3429642,3721383⟩,
  ⟨3429595,3721340⟩
]

theorem screenA247400Block11872_11904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11872 screenA247400Boundary11904 screenA247400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11872 screenA247400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11904_11936 : List CellEndpoint := [
  ⟨3429548,3721298⟩,
  ⟨3429501,3721255⟩,
  ⟨3429454,3721213⟩,
  ⟨3429407,3721171⟩,
  ⟨3429360,3721128⟩,
  ⟨3429313,3721086⟩,
  ⟨3429266,3721043⟩,
  ⟨3429219,3721001⟩,
  ⟨3429172,3720959⟩,
  ⟨3429125,3720916⟩,
  ⟨3429078,3720874⟩,
  ⟨3429031,3720831⟩,
  ⟨3428984,3720789⟩,
  ⟨3428937,3720747⟩,
  ⟨3428890,3720704⟩,
  ⟨3428843,3720662⟩,
  ⟨3428796,3720619⟩,
  ⟨3428749,3720577⟩,
  ⟨3428702,3720535⟩,
  ⟨3428655,3720492⟩,
  ⟨3428608,3720450⟩,
  ⟨3428561,3720408⟩,
  ⟨3428514,3720365⟩,
  ⟨3428467,3720323⟩,
  ⟨3428420,3720281⟩,
  ⟨3428373,3720238⟩,
  ⟨3428326,3720196⟩,
  ⟨3428279,3720154⟩,
  ⟨3428232,3720111⟩,
  ⟨3428185,3720069⟩,
  ⟨3428138,3720027⟩,
  ⟨3428091,3719984⟩
]

theorem screenA247400Block11904_11936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11904 screenA247400Boundary11936 screenA247400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11904 screenA247400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11936_11968 : List CellEndpoint := [
  ⟨3428044,3719942⟩,
  ⟨3427997,3719900⟩,
  ⟨3427950,3719857⟩,
  ⟨3427903,3719815⟩,
  ⟨3427856,3719773⟩,
  ⟨3427809,3719730⟩,
  ⟨3427762,3719688⟩,
  ⟨3427715,3719646⟩,
  ⟨3427668,3719604⟩,
  ⟨3427622,3719561⟩,
  ⟨3427575,3719519⟩,
  ⟨3427528,3719477⟩,
  ⟨3427481,3719434⟩,
  ⟨3427434,3719392⟩,
  ⟨3427387,3719350⟩,
  ⟨3427340,3719308⟩,
  ⟨3427293,3719265⟩,
  ⟨3427246,3719223⟩,
  ⟨3427199,3719181⟩,
  ⟨3427152,3719138⟩,
  ⟨3427106,3719096⟩,
  ⟨3427059,3719054⟩,
  ⟨3427012,3719012⟩,
  ⟨3426965,3718969⟩,
  ⟨3426918,3718927⟩,
  ⟨3426871,3718885⟩,
  ⟨3426824,3718843⟩,
  ⟨3426777,3718800⟩,
  ⟨3426730,3718758⟩,
  ⟨3426684,3718716⟩,
  ⟨3426637,3718674⟩,
  ⟨3426590,3718632⟩
]

theorem screenA247400Block11936_11968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11936 screenA247400Boundary11968 screenA247400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11936 screenA247400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11968_12000 : List CellEndpoint := [
  ⟨3426543,3718589⟩,
  ⟨3426496,3718547⟩,
  ⟨3426449,3718505⟩,
  ⟨3426402,3718463⟩,
  ⟨3426356,3718420⟩,
  ⟨3426309,3718378⟩,
  ⟨3426262,3718336⟩,
  ⟨3426215,3718294⟩,
  ⟨3426168,3718252⟩,
  ⟨3426121,3718209⟩,
  ⟨3426075,3718167⟩,
  ⟨3426028,3718125⟩,
  ⟨3425981,3718083⟩,
  ⟨3425934,3718041⟩,
  ⟨3425887,3717999⟩,
  ⟨3425840,3717956⟩,
  ⟨3425794,3717914⟩,
  ⟨3425747,3717872⟩,
  ⟨3425700,3717830⟩,
  ⟨3425653,3717788⟩,
  ⟨3425606,3717746⟩,
  ⟨3425560,3717703⟩,
  ⟨3425513,3717661⟩,
  ⟨3425466,3717619⟩,
  ⟨3425419,3717577⟩,
  ⟨3425372,3717535⟩,
  ⟨3425326,3717493⟩,
  ⟨3425279,3717450⟩,
  ⟨3425232,3717408⟩,
  ⟨3425185,3717366⟩,
  ⟨3425139,3717324⟩,
  ⟨3425092,3717282⟩
]

theorem screenA247400Block11968_12000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11968 screenA247400Boundary12000 screenA247400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11968 screenA247400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12000_12032 : List CellEndpoint := [
  ⟨3425045,3717240⟩,
  ⟨3424998,3717198⟩,
  ⟨3424952,3717156⟩,
  ⟨3424905,3717113⟩,
  ⟨3424858,3717071⟩,
  ⟨3424811,3717029⟩,
  ⟨3424765,3716987⟩,
  ⟨3424718,3716945⟩,
  ⟨3424671,3716903⟩,
  ⟨3424624,3716861⟩,
  ⟨3424578,3716819⟩,
  ⟨3424531,3716777⟩,
  ⟨3424484,3716735⟩,
  ⟨3424437,3716693⟩,
  ⟨3424391,3716650⟩,
  ⟨3424344,3716608⟩,
  ⟨3424297,3716566⟩,
  ⟨3424251,3716524⟩,
  ⟨3424204,3716482⟩,
  ⟨3424157,3716440⟩,
  ⟨3424110,3716398⟩,
  ⟨3424064,3716356⟩,
  ⟨3424017,3716314⟩,
  ⟨3423970,3716272⟩,
  ⟨3423924,3716230⟩,
  ⟨3423877,3716188⟩,
  ⟨3423830,3716146⟩,
  ⟨3423784,3716104⟩,
  ⟨3423737,3716062⟩,
  ⟨3423690,3716020⟩,
  ⟨3423644,3715978⟩,
  ⟨3423597,3715936⟩
]

theorem screenA247400Block12000_12032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12000 screenA247400Boundary12032 screenA247400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12000 screenA247400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12032_12064 : List CellEndpoint := [
  ⟨3423550,3715894⟩,
  ⟨3423504,3715852⟩,
  ⟨3423457,3715809⟩,
  ⟨3423410,3715767⟩,
  ⟨3423364,3715725⟩,
  ⟨3423317,3715683⟩,
  ⟨3423270,3715641⟩,
  ⟨3423224,3715599⟩,
  ⟨3423177,3715557⟩,
  ⟨3423130,3715515⟩,
  ⟨3423084,3715473⟩,
  ⟨3423037,3715431⟩,
  ⟨3422990,3715389⟩,
  ⟨3422944,3715347⟩,
  ⟨3422897,3715306⟩,
  ⟨3422851,3715264⟩,
  ⟨3422804,3715222⟩,
  ⟨3422757,3715180⟩,
  ⟨3422711,3715138⟩,
  ⟨3422664,3715096⟩,
  ⟨3422617,3715054⟩,
  ⟨3422571,3715012⟩,
  ⟨3422524,3714970⟩,
  ⟨3422478,3714928⟩,
  ⟨3422431,3714886⟩,
  ⟨3422384,3714844⟩,
  ⟨3422338,3714802⟩,
  ⟨3422291,3714760⟩,
  ⟨3422245,3714718⟩,
  ⟨3422198,3714676⟩,
  ⟨3422152,3714634⟩,
  ⟨3422105,3714592⟩
]

theorem screenA247400Block12032_12064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12032 screenA247400Boundary12064 screenA247400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12032 screenA247400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12064_12096 : List CellEndpoint := [
  ⟨3422058,3714550⟩,
  ⟨3422012,3714508⟩,
  ⟨3421965,3714467⟩,
  ⟨3421919,3714425⟩,
  ⟨3421872,3714383⟩,
  ⟨3421826,3714341⟩,
  ⟨3421779,3714299⟩,
  ⟨3421732,3714257⟩,
  ⟨3421686,3714215⟩,
  ⟨3421639,3714173⟩,
  ⟨3421593,3714131⟩,
  ⟨3421546,3714089⟩,
  ⟨3421500,3714047⟩,
  ⟨3421453,3714006⟩,
  ⟨3421407,3713964⟩,
  ⟨3421360,3713922⟩,
  ⟨3421314,3713880⟩,
  ⟨3421267,3713838⟩,
  ⟨3421221,3713796⟩,
  ⟨3421174,3713754⟩,
  ⟨3421128,3713712⟩,
  ⟨3421081,3713671⟩,
  ⟨3421035,3713629⟩,
  ⟨3420988,3713587⟩,
  ⟨3420942,3713545⟩,
  ⟨3420895,3713503⟩,
  ⟨3420849,3713461⟩,
  ⟨3420802,3713419⟩,
  ⟨3420756,3713378⟩,
  ⟨3420709,3713336⟩,
  ⟨3420663,3713294⟩,
  ⟨3420616,3713252⟩
]

theorem screenA247400Block12064_12096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12064 screenA247400Boundary12096 screenA247400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12064 screenA247400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12096_12128 : List CellEndpoint := [
  ⟨3420570,3713210⟩,
  ⟨3420523,3713168⟩,
  ⟨3420477,3713127⟩,
  ⟨3420430,3713085⟩,
  ⟨3420384,3713043⟩,
  ⟨3420337,3713001⟩,
  ⟨3420291,3712959⟩,
  ⟨3420244,3712918⟩,
  ⟨3420198,3712876⟩,
  ⟨3420151,3712834⟩,
  ⟨3420105,3712792⟩,
  ⟨3420059,3712750⟩,
  ⟨3420012,3712709⟩,
  ⟨3419966,3712667⟩,
  ⟨3419919,3712625⟩,
  ⟨3419873,3712583⟩,
  ⟨3419826,3712541⟩,
  ⟨3419780,3712500⟩,
  ⟨3419733,3712458⟩,
  ⟨3419687,3712416⟩,
  ⟨3419641,3712374⟩,
  ⟨3419594,3712333⟩,
  ⟨3419548,3712291⟩,
  ⟨3419501,3712249⟩,
  ⟨3419455,3712207⟩,
  ⟨3419409,3712166⟩,
  ⟨3419362,3712124⟩,
  ⟨3419316,3712082⟩,
  ⟨3419269,3712040⟩,
  ⟨3419223,3711999⟩,
  ⟨3419177,3711957⟩,
  ⟨3419130,3711915⟩
]

theorem screenA247400Block12096_12128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12096 screenA247400Boundary12128 screenA247400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12096 screenA247400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12128_12160 : List CellEndpoint := [
  ⟨3419084,3711873⟩,
  ⟨3419037,3711832⟩,
  ⟨3418991,3711790⟩,
  ⟨3418945,3711748⟩,
  ⟨3418898,3711706⟩,
  ⟨3418852,3711665⟩,
  ⟨3418806,3711623⟩,
  ⟨3418759,3711581⟩,
  ⟨3418713,3711540⟩,
  ⟨3418667,3711498⟩,
  ⟨3418620,3711456⟩,
  ⟨3418574,3711415⟩,
  ⟨3418528,3711373⟩,
  ⟨3418481,3711331⟩,
  ⟨3418435,3711289⟩,
  ⟨3418389,3711248⟩,
  ⟨3418342,3711206⟩,
  ⟨3418296,3711164⟩,
  ⟨3418250,3711123⟩,
  ⟨3418203,3711081⟩,
  ⟨3418157,3711039⟩,
  ⟨3418111,3710998⟩,
  ⟨3418064,3710956⟩,
  ⟨3418018,3710914⟩,
  ⟨3417972,3710873⟩,
  ⟨3417925,3710831⟩,
  ⟨3417879,3710789⟩,
  ⟨3417833,3710748⟩,
  ⟨3417786,3710706⟩,
  ⟨3417740,3710664⟩,
  ⟨3417694,3710623⟩,
  ⟨3417648,3710581⟩
]

theorem screenA247400Block12128_12160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12128 screenA247400Boundary12160 screenA247400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12128 screenA247400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12160_12192 : List CellEndpoint := [
  ⟨3417601,3710540⟩,
  ⟨3417555,3710498⟩,
  ⟨3417509,3710456⟩,
  ⟨3417462,3710415⟩,
  ⟨3417416,3710373⟩,
  ⟨3417370,3710331⟩,
  ⟨3417324,3710290⟩,
  ⟨3417277,3710248⟩,
  ⟨3417231,3710207⟩,
  ⟨3417185,3710165⟩,
  ⟨3417139,3710123⟩,
  ⟨3417092,3710082⟩,
  ⟨3417046,3710040⟩,
  ⟨3417000,3709999⟩,
  ⟨3416953,3709957⟩,
  ⟨3416907,3709915⟩,
  ⟨3416861,3709874⟩,
  ⟨3416815,3709832⟩,
  ⟨3416769,3709791⟩,
  ⟨3416722,3709749⟩,
  ⟨3416676,3709707⟩,
  ⟨3416630,3709666⟩,
  ⟨3416584,3709624⟩,
  ⟨3416537,3709583⟩,
  ⟨3416491,3709541⟩,
  ⟨3416445,3709500⟩,
  ⟨3416399,3709458⟩,
  ⟨3416353,3709417⟩,
  ⟨3416306,3709375⟩,
  ⟨3416260,3709333⟩,
  ⟨3416214,3709292⟩,
  ⟨3416168,3709250⟩
]

theorem screenA247400Block12160_12192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12160 screenA247400Boundary12192 screenA247400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12160 screenA247400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12192_12224 : List CellEndpoint := [
  ⟨3416121,3709209⟩,
  ⟨3416075,3709167⟩,
  ⟨3416029,3709126⟩,
  ⟨3415983,3709084⟩,
  ⟨3415937,3709043⟩,
  ⟨3415891,3709001⟩,
  ⟨3415844,3708960⟩,
  ⟨3415798,3708918⟩,
  ⟨3415752,3708877⟩,
  ⟨3415706,3708835⟩,
  ⟨3415660,3708794⟩,
  ⟨3415613,3708752⟩,
  ⟨3415567,3708711⟩,
  ⟨3415521,3708669⟩,
  ⟨3415475,3708628⟩,
  ⟨3415429,3708586⟩,
  ⟨3415383,3708545⟩,
  ⟨3415337,3708503⟩,
  ⟨3415290,3708462⟩,
  ⟨3415244,3708420⟩,
  ⟨3415198,3708379⟩,
  ⟨3415152,3708337⟩,
  ⟨3415106,3708296⟩,
  ⟨3415060,3708254⟩,
  ⟨3415014,3708213⟩,
  ⟨3414967,3708171⟩,
  ⟨3414921,3708130⟩,
  ⟨3414875,3708088⟩,
  ⟨3414829,3708047⟩,
  ⟨3414783,3708005⟩,
  ⟨3414737,3707964⟩,
  ⟨3414691,3707923⟩
]

theorem screenA247400Block12192_12224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12192 screenA247400Boundary12224 screenA247400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12192 screenA247400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12224_12256 : List CellEndpoint := [
  ⟨3414645,3707881⟩,
  ⟨3414599,3707840⟩,
  ⟨3414552,3707798⟩,
  ⟨3414506,3707757⟩,
  ⟨3414460,3707715⟩,
  ⟨3414414,3707674⟩,
  ⟨3414368,3707632⟩,
  ⟨3414322,3707591⟩,
  ⟨3414276,3707550⟩,
  ⟨3414230,3707508⟩,
  ⟨3414184,3707467⟩,
  ⟨3414138,3707425⟩,
  ⟨3414092,3707384⟩,
  ⟨3414046,3707343⟩,
  ⟨3414000,3707301⟩,
  ⟨3413953,3707260⟩,
  ⟨3413907,3707218⟩,
  ⟨3413861,3707177⟩,
  ⟨3413815,3707136⟩,
  ⟨3413769,3707094⟩,
  ⟨3413723,3707053⟩,
  ⟨3413677,3707011⟩,
  ⟨3413631,3706970⟩,
  ⟨3413585,3706929⟩,
  ⟨3413539,3706887⟩,
  ⟨3413493,3706846⟩,
  ⟨3413447,3706805⟩,
  ⟨3413401,3706763⟩,
  ⟨3413355,3706722⟩,
  ⟨3413309,3706681⟩,
  ⟨3413263,3706639⟩,
  ⟨3413217,3706598⟩
]

theorem screenA247400Block12224_12256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12224 screenA247400Boundary12256 screenA247400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12224 screenA247400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12256_12288 : List CellEndpoint := [
  ⟨3413171,3706556⟩,
  ⟨3413125,3706515⟩,
  ⟨3413079,3706474⟩,
  ⟨3413033,3706432⟩,
  ⟨3412987,3706391⟩,
  ⟨3412941,3706350⟩,
  ⟨3412895,3706308⟩,
  ⟨3412849,3706267⟩,
  ⟨3412803,3706226⟩,
  ⟨3412757,3706184⟩,
  ⟨3412711,3706143⟩,
  ⟨3412665,3706102⟩,
  ⟨3412619,3706060⟩,
  ⟨3412573,3706019⟩,
  ⟨3412527,3705978⟩,
  ⟨3412481,3705937⟩,
  ⟨3412435,3705895⟩,
  ⟨3412389,3705854⟩,
  ⟨3412343,3705813⟩,
  ⟨3412297,3705771⟩,
  ⟨3412252,3705730⟩,
  ⟨3412206,3705689⟩,
  ⟨3412160,3705648⟩,
  ⟨3412114,3705606⟩,
  ⟨3412068,3705565⟩,
  ⟨3412022,3705524⟩,
  ⟨3411976,3705482⟩,
  ⟨3411930,3705441⟩,
  ⟨3411884,3705400⟩,
  ⟨3411838,3705359⟩,
  ⟨3411792,3705317⟩,
  ⟨3411746,3705276⟩
]

theorem screenA247400Block12256_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12256 screenA247400Boundary12288 screenA247400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12256 screenA247400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11776_11840 : List CellEndpoint := screenA247400Rows11776_11808++screenA247400Rows11808_11840
theorem screenA247400Block11776_11840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11776 screenA247400Boundary11840 screenA247400Rows11776_11840 :=
  screenA247400Block11776_11808.append screenA247400Block11808_11840

def screenA247400Rows11840_11904 : List CellEndpoint := screenA247400Rows11840_11872++screenA247400Rows11872_11904
theorem screenA247400Block11840_11904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11840 screenA247400Boundary11904 screenA247400Rows11840_11904 :=
  screenA247400Block11840_11872.append screenA247400Block11872_11904

def screenA247400Rows11776_11904 : List CellEndpoint := screenA247400Rows11776_11840++screenA247400Rows11840_11904
theorem screenA247400Block11776_11904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11776 screenA247400Boundary11904 screenA247400Rows11776_11904 :=
  screenA247400Block11776_11840.append screenA247400Block11840_11904

def screenA247400Rows11904_11968 : List CellEndpoint := screenA247400Rows11904_11936++screenA247400Rows11936_11968
theorem screenA247400Block11904_11968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11904 screenA247400Boundary11968 screenA247400Rows11904_11968 :=
  screenA247400Block11904_11936.append screenA247400Block11936_11968

def screenA247400Rows11968_12032 : List CellEndpoint := screenA247400Rows11968_12000++screenA247400Rows12000_12032
theorem screenA247400Block11968_12032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11968 screenA247400Boundary12032 screenA247400Rows11968_12032 :=
  screenA247400Block11968_12000.append screenA247400Block12000_12032

def screenA247400Rows11904_12032 : List CellEndpoint := screenA247400Rows11904_11968++screenA247400Rows11968_12032
theorem screenA247400Block11904_12032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11904 screenA247400Boundary12032 screenA247400Rows11904_12032 :=
  screenA247400Block11904_11968.append screenA247400Block11968_12032

def screenA247400Rows11776_12032 : List CellEndpoint := screenA247400Rows11776_11904++screenA247400Rows11904_12032
theorem screenA247400Block11776_12032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11776 screenA247400Boundary12032 screenA247400Rows11776_12032 :=
  screenA247400Block11776_11904.append screenA247400Block11904_12032

def screenA247400Rows12032_12096 : List CellEndpoint := screenA247400Rows12032_12064++screenA247400Rows12064_12096
theorem screenA247400Block12032_12096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12032 screenA247400Boundary12096 screenA247400Rows12032_12096 :=
  screenA247400Block12032_12064.append screenA247400Block12064_12096

def screenA247400Rows12096_12160 : List CellEndpoint := screenA247400Rows12096_12128++screenA247400Rows12128_12160
theorem screenA247400Block12096_12160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12096 screenA247400Boundary12160 screenA247400Rows12096_12160 :=
  screenA247400Block12096_12128.append screenA247400Block12128_12160

def screenA247400Rows12032_12160 : List CellEndpoint := screenA247400Rows12032_12096++screenA247400Rows12096_12160
theorem screenA247400Block12032_12160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12032 screenA247400Boundary12160 screenA247400Rows12032_12160 :=
  screenA247400Block12032_12096.append screenA247400Block12096_12160

def screenA247400Rows12160_12224 : List CellEndpoint := screenA247400Rows12160_12192++screenA247400Rows12192_12224
theorem screenA247400Block12160_12224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12160 screenA247400Boundary12224 screenA247400Rows12160_12224 :=
  screenA247400Block12160_12192.append screenA247400Block12192_12224

def screenA247400Rows12224_12288 : List CellEndpoint := screenA247400Rows12224_12256++screenA247400Rows12256_12288
theorem screenA247400Block12224_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12224 screenA247400Boundary12288 screenA247400Rows12224_12288 :=
  screenA247400Block12224_12256.append screenA247400Block12256_12288

def screenA247400Rows12160_12288 : List CellEndpoint := screenA247400Rows12160_12224++screenA247400Rows12224_12288
theorem screenA247400Block12160_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12160 screenA247400Boundary12288 screenA247400Rows12160_12288 :=
  screenA247400Block12160_12224.append screenA247400Block12224_12288

def screenA247400Rows12032_12288 : List CellEndpoint := screenA247400Rows12032_12160++screenA247400Rows12160_12288
theorem screenA247400Block12032_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12032 screenA247400Boundary12288 screenA247400Rows12032_12288 :=
  screenA247400Block12032_12160.append screenA247400Block12160_12288

def screenA247400Rows11776_12288 : List CellEndpoint := screenA247400Rows11776_12032++screenA247400Rows12032_12288
theorem screenA247400Block11776_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11776 screenA247400Boundary12288 screenA247400Rows11776_12288 :=
  screenA247400Block11776_12032.append screenA247400Block12032_12288

end V8.RealModel.ScreenGrid
