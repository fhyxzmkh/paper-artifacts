import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows12288_12320 : List CellEndpoint := [
  ⟨3179957,3491934⟩,
  ⟨3179908,3491890⟩,
  ⟨3179859,3491847⟩,
  ⟨3179809,3491803⟩,
  ⟨3179760,3491760⟩,
  ⟨3179711,3491717⟩,
  ⟨3179662,3491673⟩,
  ⟨3179613,3491630⟩,
  ⟨3179564,3491586⟩,
  ⟨3179515,3491543⟩,
  ⟨3179466,3491499⟩,
  ⟨3179417,3491456⟩,
  ⟨3179368,3491412⟩,
  ⟨3179319,3491369⟩,
  ⟨3179270,3491326⟩,
  ⟨3179221,3491282⟩,
  ⟨3179172,3491239⟩,
  ⟨3179123,3491195⟩,
  ⟨3179074,3491152⟩,
  ⟨3179025,3491108⟩,
  ⟨3178976,3491065⟩,
  ⟨3178927,3491022⟩,
  ⟨3178878,3490978⟩,
  ⟨3178829,3490935⟩,
  ⟨3178780,3490891⟩,
  ⟨3178731,3490848⟩,
  ⟨3178682,3490805⟩,
  ⟨3178633,3490761⟩,
  ⟨3178584,3490718⟩,
  ⟨3178535,3490674⟩,
  ⟨3178486,3490631⟩,
  ⟨3178437,3490588⟩
]

theorem screenA114500Block12288_12320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary12320 screenA114500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12288 screenA114500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12320_12352 : List CellEndpoint := [
  ⟨3178388,3490544⟩,
  ⟨3178339,3490501⟩,
  ⟨3178290,3490457⟩,
  ⟨3178241,3490414⟩,
  ⟨3178192,3490371⟩,
  ⟨3178143,3490327⟩,
  ⟨3178095,3490284⟩,
  ⟨3178046,3490241⟩,
  ⟨3177997,3490197⟩,
  ⟨3177948,3490154⟩,
  ⟨3177899,3490111⟩,
  ⟨3177850,3490067⟩,
  ⟨3177801,3490024⟩,
  ⟨3177752,3489981⟩,
  ⟨3177703,3489937⟩,
  ⟨3177654,3489894⟩,
  ⟨3177605,3489851⟩,
  ⟨3177556,3489807⟩,
  ⟨3177507,3489764⟩,
  ⟨3177458,3489721⟩,
  ⟨3177409,3489677⟩,
  ⟨3177361,3489634⟩,
  ⟨3177312,3489591⟩,
  ⟨3177263,3489547⟩,
  ⟨3177214,3489504⟩,
  ⟨3177165,3489461⟩,
  ⟨3177116,3489417⟩,
  ⟨3177067,3489374⟩,
  ⟨3177018,3489331⟩,
  ⟨3176969,3489288⟩,
  ⟨3176920,3489244⟩,
  ⟨3176872,3489201⟩
]

theorem screenA114500Block12320_12352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12320 screenA114500Boundary12352 screenA114500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12320 screenA114500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12352_12384 : List CellEndpoint := [
  ⟨3176823,3489158⟩,
  ⟨3176774,3489114⟩,
  ⟨3176725,3489071⟩,
  ⟨3176676,3489028⟩,
  ⟨3176627,3488985⟩,
  ⟨3176578,3488941⟩,
  ⟨3176530,3488898⟩,
  ⟨3176481,3488855⟩,
  ⟨3176432,3488812⟩,
  ⟨3176383,3488768⟩,
  ⟨3176334,3488725⟩,
  ⟨3176285,3488682⟩,
  ⟨3176236,3488639⟩,
  ⟨3176188,3488595⟩,
  ⟨3176139,3488552⟩,
  ⟨3176090,3488509⟩,
  ⟨3176041,3488466⟩,
  ⟨3175992,3488422⟩,
  ⟨3175943,3488379⟩,
  ⟨3175895,3488336⟩,
  ⟨3175846,3488293⟩,
  ⟨3175797,3488250⟩,
  ⟨3175748,3488206⟩,
  ⟨3175699,3488163⟩,
  ⟨3175651,3488120⟩,
  ⟨3175602,3488077⟩,
  ⟨3175553,3488033⟩,
  ⟨3175504,3487990⟩,
  ⟨3175455,3487947⟩,
  ⟨3175407,3487904⟩,
  ⟨3175358,3487861⟩,
  ⟨3175309,3487818⟩
]

theorem screenA114500Block12352_12384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12352 screenA114500Boundary12384 screenA114500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12352 screenA114500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12384_12416 : List CellEndpoint := [
  ⟨3175260,3487774⟩,
  ⟨3175211,3487731⟩,
  ⟨3175163,3487688⟩,
  ⟨3175114,3487645⟩,
  ⟨3175065,3487602⟩,
  ⟨3175016,3487558⟩,
  ⟨3174968,3487515⟩,
  ⟨3174919,3487472⟩,
  ⟨3174870,3487429⟩,
  ⟨3174821,3487386⟩,
  ⟨3174773,3487343⟩,
  ⟨3174724,3487299⟩,
  ⟨3174675,3487256⟩,
  ⟨3174626,3487213⟩,
  ⟨3174578,3487170⟩,
  ⟨3174529,3487127⟩,
  ⟨3174480,3487084⟩,
  ⟨3174431,3487041⟩,
  ⟨3174383,3486998⟩,
  ⟨3174334,3486954⟩,
  ⟨3174285,3486911⟩,
  ⟨3174236,3486868⟩,
  ⟨3174188,3486825⟩,
  ⟨3174139,3486782⟩,
  ⟨3174090,3486739⟩,
  ⟨3174042,3486696⟩,
  ⟨3173993,3486653⟩,
  ⟨3173944,3486609⟩,
  ⟨3173895,3486566⟩,
  ⟨3173847,3486523⟩,
  ⟨3173798,3486480⟩,
  ⟨3173749,3486437⟩
]

theorem screenA114500Block12384_12416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12384 screenA114500Boundary12416 screenA114500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12384 screenA114500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12416_12448 : List CellEndpoint := [
  ⟨3173701,3486394⟩,
  ⟨3173652,3486351⟩,
  ⟨3173603,3486308⟩,
  ⟨3173555,3486265⟩,
  ⟨3173506,3486222⟩,
  ⟨3173457,3486179⟩,
  ⟨3173409,3486136⟩,
  ⟨3173360,3486092⟩,
  ⟨3173311,3486049⟩,
  ⟨3173263,3486006⟩,
  ⟨3173214,3485963⟩,
  ⟨3173165,3485920⟩,
  ⟨3173117,3485877⟩,
  ⟨3173068,3485834⟩,
  ⟨3173019,3485791⟩,
  ⟨3172971,3485748⟩,
  ⟨3172922,3485705⟩,
  ⟨3172873,3485662⟩,
  ⟨3172825,3485619⟩,
  ⟨3172776,3485576⟩,
  ⟨3172728,3485533⟩,
  ⟨3172679,3485490⟩,
  ⟨3172630,3485447⟩,
  ⟨3172582,3485404⟩,
  ⟨3172533,3485361⟩,
  ⟨3172484,3485318⟩,
  ⟨3172436,3485275⟩,
  ⟨3172387,3485232⟩,
  ⟨3172339,3485189⟩,
  ⟨3172290,3485146⟩,
  ⟨3172241,3485103⟩,
  ⟨3172193,3485060⟩
]

theorem screenA114500Block12416_12448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12416 screenA114500Boundary12448 screenA114500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12416 screenA114500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12448_12480 : List CellEndpoint := [
  ⟨3172144,3485017⟩,
  ⟨3172096,3484974⟩,
  ⟨3172047,3484931⟩,
  ⟨3171998,3484888⟩,
  ⟨3171950,3484845⟩,
  ⟨3171901,3484802⟩,
  ⟨3171853,3484759⟩,
  ⟨3171804,3484716⟩,
  ⟨3171756,3484673⟩,
  ⟨3171707,3484630⟩,
  ⟨3171658,3484587⟩,
  ⟨3171610,3484544⟩,
  ⟨3171561,3484501⟩,
  ⟨3171513,3484458⟩,
  ⟨3171464,3484415⟩,
  ⟨3171416,3484372⟩,
  ⟨3171367,3484329⟩,
  ⟨3171319,3484286⟩,
  ⟨3171270,3484243⟩,
  ⟨3171221,3484200⟩,
  ⟨3171173,3484158⟩,
  ⟨3171124,3484115⟩,
  ⟨3171076,3484072⟩,
  ⟨3171027,3484029⟩,
  ⟨3170979,3483986⟩,
  ⟨3170930,3483943⟩,
  ⟨3170882,3483900⟩,
  ⟨3170833,3483857⟩,
  ⟨3170785,3483814⟩,
  ⟨3170736,3483771⟩,
  ⟨3170688,3483728⟩,
  ⟨3170639,3483685⟩
]

theorem screenA114500Block12448_12480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12448 screenA114500Boundary12480 screenA114500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12448 screenA114500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12480_12512 : List CellEndpoint := [
  ⟨3170591,3483643⟩,
  ⟨3170542,3483600⟩,
  ⟨3170494,3483557⟩,
  ⟨3170445,3483514⟩,
  ⟨3170397,3483471⟩,
  ⟨3170348,3483428⟩,
  ⟨3170300,3483385⟩,
  ⟨3170251,3483342⟩,
  ⟨3170203,3483300⟩,
  ⟨3170154,3483257⟩,
  ⟨3170106,3483214⟩,
  ⟨3170057,3483171⟩,
  ⟨3170009,3483128⟩,
  ⟨3169960,3483085⟩,
  ⟨3169912,3483042⟩,
  ⟨3169863,3482999⟩,
  ⟨3169815,3482957⟩,
  ⟨3169766,3482914⟩,
  ⟨3169718,3482871⟩,
  ⟨3169670,3482828⟩,
  ⟨3169621,3482785⟩,
  ⟨3169573,3482742⟩,
  ⟨3169524,3482700⟩,
  ⟨3169476,3482657⟩,
  ⟨3169427,3482614⟩,
  ⟨3169379,3482571⟩,
  ⟨3169330,3482528⟩,
  ⟨3169282,3482485⟩,
  ⟨3169234,3482443⟩,
  ⟨3169185,3482400⟩,
  ⟨3169137,3482357⟩,
  ⟨3169088,3482314⟩
]

theorem screenA114500Block12480_12512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12480 screenA114500Boundary12512 screenA114500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12480 screenA114500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12512_12544 : List CellEndpoint := [
  ⟨3169040,3482271⟩,
  ⟨3168992,3482229⟩,
  ⟨3168943,3482186⟩,
  ⟨3168895,3482143⟩,
  ⟨3168846,3482100⟩,
  ⟨3168798,3482057⟩,
  ⟨3168750,3482015⟩,
  ⟨3168701,3481972⟩,
  ⟨3168653,3481929⟩,
  ⟨3168604,3481886⟩,
  ⟨3168556,3481844⟩,
  ⟨3168508,3481801⟩,
  ⟨3168459,3481758⟩,
  ⟨3168411,3481715⟩,
  ⟨3168362,3481673⟩,
  ⟨3168314,3481630⟩,
  ⟨3168266,3481587⟩,
  ⟨3168217,3481544⟩,
  ⟨3168169,3481502⟩,
  ⟨3168121,3481459⟩,
  ⟨3168072,3481416⟩,
  ⟨3168024,3481373⟩,
  ⟨3167976,3481331⟩,
  ⟨3167927,3481288⟩,
  ⟨3167879,3481245⟩,
  ⟨3167831,3481202⟩,
  ⟨3167782,3481160⟩,
  ⟨3167734,3481117⟩,
  ⟨3167686,3481074⟩,
  ⟨3167637,3481031⟩,
  ⟨3167589,3480989⟩,
  ⟨3167541,3480946⟩
]

theorem screenA114500Block12512_12544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12512 screenA114500Boundary12544 screenA114500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12512 screenA114500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12544_12576 : List CellEndpoint := [
  ⟨3167492,3480903⟩,
  ⟨3167444,3480861⟩,
  ⟨3167396,3480818⟩,
  ⟨3167347,3480775⟩,
  ⟨3167299,3480733⟩,
  ⟨3167251,3480690⟩,
  ⟨3167202,3480647⟩,
  ⟨3167154,3480604⟩,
  ⟨3167106,3480562⟩,
  ⟨3167058,3480519⟩,
  ⟨3167009,3480476⟩,
  ⟨3166961,3480434⟩,
  ⟨3166913,3480391⟩,
  ⟨3166864,3480348⟩,
  ⟨3166816,3480306⟩,
  ⟨3166768,3480263⟩,
  ⟨3166720,3480220⟩,
  ⟨3166671,3480178⟩,
  ⟨3166623,3480135⟩,
  ⟨3166575,3480092⟩,
  ⟨3166527,3480050⟩,
  ⟨3166478,3480007⟩,
  ⟨3166430,3479965⟩,
  ⟨3166382,3479922⟩,
  ⟨3166333,3479879⟩,
  ⟨3166285,3479837⟩,
  ⟨3166237,3479794⟩,
  ⟨3166189,3479751⟩,
  ⟨3166141,3479709⟩,
  ⟨3166092,3479666⟩,
  ⟨3166044,3479623⟩,
  ⟨3165996,3479581⟩
]

theorem screenA114500Block12544_12576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12544 screenA114500Boundary12576 screenA114500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12544 screenA114500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12576_12608 : List CellEndpoint := [
  ⟨3165948,3479538⟩,
  ⟨3165899,3479496⟩,
  ⟨3165851,3479453⟩,
  ⟨3165803,3479410⟩,
  ⟨3165755,3479368⟩,
  ⟨3165706,3479325⟩,
  ⟨3165658,3479283⟩,
  ⟨3165610,3479240⟩,
  ⟨3165562,3479197⟩,
  ⟨3165514,3479155⟩,
  ⟨3165465,3479112⟩,
  ⟨3165417,3479070⟩,
  ⟨3165369,3479027⟩,
  ⟨3165321,3478985⟩,
  ⟨3165273,3478942⟩,
  ⟨3165224,3478899⟩,
  ⟨3165176,3478857⟩,
  ⟨3165128,3478814⟩,
  ⟨3165080,3478772⟩,
  ⟨3165032,3478729⟩,
  ⟨3164983,3478687⟩,
  ⟨3164935,3478644⟩,
  ⟨3164887,3478601⟩,
  ⟨3164839,3478559⟩,
  ⟨3164791,3478516⟩,
  ⟨3164743,3478474⟩,
  ⟨3164694,3478431⟩,
  ⟨3164646,3478389⟩,
  ⟨3164598,3478346⟩,
  ⟨3164550,3478304⟩,
  ⟨3164502,3478261⟩,
  ⟨3164454,3478219⟩
]

theorem screenA114500Block12576_12608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12576 screenA114500Boundary12608 screenA114500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12576 screenA114500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12608_12640 : List CellEndpoint := [
  ⟨3164405,3478176⟩,
  ⟨3164357,3478134⟩,
  ⟨3164309,3478091⟩,
  ⟨3164261,3478049⟩,
  ⟨3164213,3478006⟩,
  ⟨3164165,3477964⟩,
  ⟨3164117,3477921⟩,
  ⟨3164069,3477879⟩,
  ⟨3164020,3477836⟩,
  ⟨3163972,3477794⟩,
  ⟨3163924,3477751⟩,
  ⟨3163876,3477709⟩,
  ⟨3163828,3477666⟩,
  ⟨3163780,3477624⟩,
  ⟨3163732,3477581⟩,
  ⟨3163684,3477539⟩,
  ⟨3163636,3477496⟩,
  ⟨3163587,3477454⟩,
  ⟨3163539,3477411⟩,
  ⟨3163491,3477369⟩,
  ⟨3163443,3477326⟩,
  ⟨3163395,3477284⟩,
  ⟨3163347,3477241⟩,
  ⟨3163299,3477199⟩,
  ⟨3163251,3477157⟩,
  ⟨3163203,3477114⟩,
  ⟨3163155,3477072⟩,
  ⟨3163107,3477029⟩,
  ⟨3163059,3476987⟩,
  ⟨3163011,3476944⟩,
  ⟨3162963,3476902⟩,
  ⟨3162914,3476859⟩
]

theorem screenA114500Block12608_12640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12608 screenA114500Boundary12640 screenA114500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12608 screenA114500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12640_12672 : List CellEndpoint := [
  ⟨3162866,3476817⟩,
  ⟨3162818,3476775⟩,
  ⟨3162770,3476732⟩,
  ⟨3162722,3476690⟩,
  ⟨3162674,3476647⟩,
  ⟨3162626,3476605⟩,
  ⟨3162578,3476563⟩,
  ⟨3162530,3476520⟩,
  ⟨3162482,3476478⟩,
  ⟨3162434,3476435⟩,
  ⟨3162386,3476393⟩,
  ⟨3162338,3476351⟩,
  ⟨3162290,3476308⟩,
  ⟨3162242,3476266⟩,
  ⟨3162194,3476223⟩,
  ⟨3162146,3476181⟩,
  ⟨3162098,3476139⟩,
  ⟨3162050,3476096⟩,
  ⟨3162002,3476054⟩,
  ⟨3161954,3476011⟩,
  ⟨3161906,3475969⟩,
  ⟨3161858,3475927⟩,
  ⟨3161810,3475884⟩,
  ⟨3161762,3475842⟩,
  ⟨3161714,3475800⟩,
  ⟨3161666,3475757⟩,
  ⟨3161618,3475715⟩,
  ⟨3161570,3475673⟩,
  ⟨3161522,3475630⟩,
  ⟨3161474,3475588⟩,
  ⟨3161426,3475546⟩,
  ⟨3161378,3475503⟩
]

theorem screenA114500Block12640_12672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12640 screenA114500Boundary12672 screenA114500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12640 screenA114500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12672_12704 : List CellEndpoint := [
  ⟨3161330,3475461⟩,
  ⟨3161282,3475419⟩,
  ⟨3161234,3475376⟩,
  ⟨3161187,3475334⟩,
  ⟨3161139,3475292⟩,
  ⟨3161091,3475249⟩,
  ⟨3161043,3475207⟩,
  ⟨3160995,3475165⟩,
  ⟨3160947,3475122⟩,
  ⟨3160899,3475080⟩,
  ⟨3160851,3475038⟩,
  ⟨3160803,3474995⟩,
  ⟨3160755,3474953⟩,
  ⟨3160707,3474911⟩,
  ⟨3160659,3474869⟩,
  ⟨3160611,3474826⟩,
  ⟨3160563,3474784⟩,
  ⟨3160515,3474742⟩,
  ⟨3160468,3474699⟩,
  ⟨3160420,3474657⟩,
  ⟨3160372,3474615⟩,
  ⟨3160324,3474573⟩,
  ⟨3160276,3474530⟩,
  ⟨3160228,3474488⟩,
  ⟨3160180,3474446⟩,
  ⟨3160132,3474403⟩,
  ⟨3160084,3474361⟩,
  ⟨3160036,3474319⟩,
  ⟨3159989,3474277⟩,
  ⟨3159941,3474234⟩,
  ⟨3159893,3474192⟩,
  ⟨3159845,3474150⟩
]

theorem screenA114500Block12672_12704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12672 screenA114500Boundary12704 screenA114500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12672 screenA114500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12704_12736 : List CellEndpoint := [
  ⟨3159797,3474108⟩,
  ⟨3159749,3474065⟩,
  ⟨3159701,3474023⟩,
  ⟨3159654,3473981⟩,
  ⟨3159606,3473939⟩,
  ⟨3159558,3473897⟩,
  ⟨3159510,3473854⟩,
  ⟨3159462,3473812⟩,
  ⟨3159414,3473770⟩,
  ⟨3159366,3473728⟩,
  ⟨3159319,3473685⟩,
  ⟨3159271,3473643⟩,
  ⟨3159223,3473601⟩,
  ⟨3159175,3473559⟩,
  ⟨3159127,3473517⟩,
  ⟨3159079,3473474⟩,
  ⟨3159032,3473432⟩,
  ⟨3158984,3473390⟩,
  ⟨3158936,3473348⟩,
  ⟨3158888,3473306⟩,
  ⟨3158840,3473263⟩,
  ⟨3158792,3473221⟩,
  ⟨3158745,3473179⟩,
  ⟨3158697,3473137⟩,
  ⟨3158649,3473095⟩,
  ⟨3158601,3473053⟩,
  ⟨3158553,3473010⟩,
  ⟨3158506,3472968⟩,
  ⟨3158458,3472926⟩,
  ⟨3158410,3472884⟩,
  ⟨3158362,3472842⟩,
  ⟨3158314,3472800⟩
]

theorem screenA114500Block12704_12736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12704 screenA114500Boundary12736 screenA114500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12704 screenA114500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12736_12768 : List CellEndpoint := [
  ⟨3158267,3472757⟩,
  ⟨3158219,3472715⟩,
  ⟨3158171,3472673⟩,
  ⟨3158123,3472631⟩,
  ⟨3158075,3472589⟩,
  ⟨3158028,3472547⟩,
  ⟨3157980,3472505⟩,
  ⟨3157932,3472463⟩,
  ⟨3157884,3472420⟩,
  ⟨3157837,3472378⟩,
  ⟨3157789,3472336⟩,
  ⟨3157741,3472294⟩,
  ⟨3157693,3472252⟩,
  ⟨3157646,3472210⟩,
  ⟨3157598,3472168⟩,
  ⟨3157550,3472126⟩,
  ⟨3157502,3472083⟩,
  ⟨3157455,3472041⟩,
  ⟨3157407,3471999⟩,
  ⟨3157359,3471957⟩,
  ⟨3157311,3471915⟩,
  ⟨3157264,3471873⟩,
  ⟨3157216,3471831⟩,
  ⟨3157168,3471789⟩,
  ⟨3157121,3471747⟩,
  ⟨3157073,3471705⟩,
  ⟨3157025,3471663⟩,
  ⟨3156977,3471621⟩,
  ⟨3156930,3471578⟩,
  ⟨3156882,3471536⟩,
  ⟨3156834,3471494⟩,
  ⟨3156787,3471452⟩
]

theorem screenA114500Block12736_12768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12736 screenA114500Boundary12768 screenA114500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12736 screenA114500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12768_12800 : List CellEndpoint := [
  ⟨3156739,3471410⟩,
  ⟨3156691,3471368⟩,
  ⟨3156644,3471326⟩,
  ⟨3156596,3471284⟩,
  ⟨3156548,3471242⟩,
  ⟨3156500,3471200⟩,
  ⟨3156453,3471158⟩,
  ⟨3156405,3471116⟩,
  ⟨3156357,3471074⟩,
  ⟨3156310,3471032⟩,
  ⟨3156262,3470990⟩,
  ⟨3156214,3470948⟩,
  ⟨3156167,3470906⟩,
  ⟨3156119,3470864⟩,
  ⟨3156071,3470822⟩,
  ⟨3156024,3470780⟩,
  ⟨3155976,3470738⟩,
  ⟨3155928,3470696⟩,
  ⟨3155881,3470654⟩,
  ⟨3155833,3470612⟩,
  ⟨3155786,3470570⟩,
  ⟨3155738,3470528⟩,
  ⟨3155690,3470486⟩,
  ⟨3155643,3470444⟩,
  ⟨3155595,3470402⟩,
  ⟨3155547,3470360⟩,
  ⟨3155500,3470318⟩,
  ⟨3155452,3470276⟩,
  ⟨3155404,3470234⟩,
  ⟨3155357,3470192⟩,
  ⟨3155309,3470150⟩,
  ⟨3155262,3470108⟩
]

theorem screenA114500Block12768_12800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12768 screenA114500Boundary12800 screenA114500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12768 screenA114500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12288_12352 : List CellEndpoint := screenA114500Rows12288_12320++screenA114500Rows12320_12352
theorem screenA114500Block12288_12352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary12352 screenA114500Rows12288_12352 :=
  screenA114500Block12288_12320.append screenA114500Block12320_12352

def screenA114500Rows12352_12416 : List CellEndpoint := screenA114500Rows12352_12384++screenA114500Rows12384_12416
theorem screenA114500Block12352_12416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12352 screenA114500Boundary12416 screenA114500Rows12352_12416 :=
  screenA114500Block12352_12384.append screenA114500Block12384_12416

def screenA114500Rows12288_12416 : List CellEndpoint := screenA114500Rows12288_12352++screenA114500Rows12352_12416
theorem screenA114500Block12288_12416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary12416 screenA114500Rows12288_12416 :=
  screenA114500Block12288_12352.append screenA114500Block12352_12416

def screenA114500Rows12416_12480 : List CellEndpoint := screenA114500Rows12416_12448++screenA114500Rows12448_12480
theorem screenA114500Block12416_12480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12416 screenA114500Boundary12480 screenA114500Rows12416_12480 :=
  screenA114500Block12416_12448.append screenA114500Block12448_12480

def screenA114500Rows12480_12544 : List CellEndpoint := screenA114500Rows12480_12512++screenA114500Rows12512_12544
theorem screenA114500Block12480_12544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12480 screenA114500Boundary12544 screenA114500Rows12480_12544 :=
  screenA114500Block12480_12512.append screenA114500Block12512_12544

def screenA114500Rows12416_12544 : List CellEndpoint := screenA114500Rows12416_12480++screenA114500Rows12480_12544
theorem screenA114500Block12416_12544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12416 screenA114500Boundary12544 screenA114500Rows12416_12544 :=
  screenA114500Block12416_12480.append screenA114500Block12480_12544

def screenA114500Rows12288_12544 : List CellEndpoint := screenA114500Rows12288_12416++screenA114500Rows12416_12544
theorem screenA114500Block12288_12544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary12544 screenA114500Rows12288_12544 :=
  screenA114500Block12288_12416.append screenA114500Block12416_12544

def screenA114500Rows12544_12608 : List CellEndpoint := screenA114500Rows12544_12576++screenA114500Rows12576_12608
theorem screenA114500Block12544_12608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12544 screenA114500Boundary12608 screenA114500Rows12544_12608 :=
  screenA114500Block12544_12576.append screenA114500Block12576_12608

def screenA114500Rows12608_12672 : List CellEndpoint := screenA114500Rows12608_12640++screenA114500Rows12640_12672
theorem screenA114500Block12608_12672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12608 screenA114500Boundary12672 screenA114500Rows12608_12672 :=
  screenA114500Block12608_12640.append screenA114500Block12640_12672

def screenA114500Rows12544_12672 : List CellEndpoint := screenA114500Rows12544_12608++screenA114500Rows12608_12672
theorem screenA114500Block12544_12672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12544 screenA114500Boundary12672 screenA114500Rows12544_12672 :=
  screenA114500Block12544_12608.append screenA114500Block12608_12672

def screenA114500Rows12672_12736 : List CellEndpoint := screenA114500Rows12672_12704++screenA114500Rows12704_12736
theorem screenA114500Block12672_12736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12672 screenA114500Boundary12736 screenA114500Rows12672_12736 :=
  screenA114500Block12672_12704.append screenA114500Block12704_12736

def screenA114500Rows12736_12800 : List CellEndpoint := screenA114500Rows12736_12768++screenA114500Rows12768_12800
theorem screenA114500Block12736_12800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12736 screenA114500Boundary12800 screenA114500Rows12736_12800 :=
  screenA114500Block12736_12768.append screenA114500Block12768_12800

def screenA114500Rows12672_12800 : List CellEndpoint := screenA114500Rows12672_12736++screenA114500Rows12736_12800
theorem screenA114500Block12672_12800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12672 screenA114500Boundary12800 screenA114500Rows12672_12800 :=
  screenA114500Block12672_12736.append screenA114500Block12736_12800

def screenA114500Rows12544_12800 : List CellEndpoint := screenA114500Rows12544_12672++screenA114500Rows12672_12800
theorem screenA114500Block12544_12800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12544 screenA114500Boundary12800 screenA114500Rows12544_12800 :=
  screenA114500Block12544_12672.append screenA114500Block12672_12800

def screenA114500Rows12288_12800 : List CellEndpoint := screenA114500Rows12288_12544++screenA114500Rows12544_12800
theorem screenA114500Block12288_12800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary12800 screenA114500Rows12288_12800 :=
  screenA114500Block12288_12544.append screenA114500Block12544_12800

end V8.RealModel.ScreenGrid
