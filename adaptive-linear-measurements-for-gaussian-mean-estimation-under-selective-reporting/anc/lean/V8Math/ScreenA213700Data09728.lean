import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows09728_09760 : List CellEndpoint := [
  ⟨3498583,3783200⟩,
  ⟨3498527,3783148⟩,
  ⟨3498472,3783097⟩,
  ⟨3498416,3783046⟩,
  ⟨3498360,3782995⟩,
  ⟨3498304,3782944⟩,
  ⟨3498249,3782893⟩,
  ⟨3498193,3782842⟩,
  ⟨3498137,3782791⟩,
  ⟨3498082,3782739⟩,
  ⟨3498026,3782688⟩,
  ⟨3497970,3782637⟩,
  ⟨3497915,3782586⟩,
  ⟨3497859,3782535⟩,
  ⟨3497803,3782484⟩,
  ⟨3497748,3782433⟩,
  ⟨3497692,3782382⟩,
  ⟨3497637,3782331⟩,
  ⟨3497581,3782280⟩,
  ⟨3497525,3782229⟩,
  ⟨3497470,3782177⟩,
  ⟨3497414,3782126⟩,
  ⟨3497358,3782075⟩,
  ⟨3497303,3782024⟩,
  ⟨3497247,3781973⟩,
  ⟨3497192,3781922⟩,
  ⟨3497136,3781871⟩,
  ⟨3497081,3781820⟩,
  ⟨3497025,3781769⟩,
  ⟨3496969,3781718⟩,
  ⟨3496914,3781667⟩,
  ⟨3496858,3781616⟩
]

theorem screenA213700Block09728_09760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09728 screenA213700Boundary09760 screenA213700Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9728 screenA213700Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09760_09792 : List CellEndpoint := [
  ⟨3496803,3781565⟩,
  ⟨3496747,3781514⟩,
  ⟨3496692,3781463⟩,
  ⟨3496636,3781412⟩,
  ⟨3496580,3781361⟩,
  ⟨3496525,3781310⟩,
  ⟨3496469,3781259⟩,
  ⟨3496414,3781208⟩,
  ⟨3496358,3781157⟩,
  ⟨3496303,3781106⟩,
  ⟨3496247,3781055⟩,
  ⟨3496192,3781004⟩,
  ⟨3496136,3780953⟩,
  ⟨3496081,3780902⟩,
  ⟨3496025,3780852⟩,
  ⟨3495970,3780801⟩,
  ⟨3495914,3780750⟩,
  ⟨3495859,3780699⟩,
  ⟨3495803,3780648⟩,
  ⟨3495748,3780597⟩,
  ⟨3495692,3780546⟩,
  ⟨3495637,3780495⟩,
  ⟨3495581,3780444⟩,
  ⟨3495526,3780393⟩,
  ⟨3495471,3780342⟩,
  ⟨3495415,3780291⟩,
  ⟨3495360,3780241⟩,
  ⟨3495304,3780190⟩,
  ⟨3495249,3780139⟩,
  ⟨3495193,3780088⟩,
  ⟨3495138,3780037⟩,
  ⟨3495083,3779986⟩
]

theorem screenA213700Block09760_09792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09760 screenA213700Boundary09792 screenA213700Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9760 screenA213700Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09792_09824 : List CellEndpoint := [
  ⟨3495027,3779935⟩,
  ⟨3494972,3779885⟩,
  ⟨3494916,3779834⟩,
  ⟨3494861,3779783⟩,
  ⟨3494806,3779732⟩,
  ⟨3494750,3779681⟩,
  ⟨3494695,3779630⟩,
  ⟨3494639,3779580⟩,
  ⟨3494584,3779529⟩,
  ⟨3494529,3779478⟩,
  ⟨3494473,3779427⟩,
  ⟨3494418,3779376⟩,
  ⟨3494363,3779325⟩,
  ⟨3494307,3779275⟩,
  ⟨3494252,3779224⟩,
  ⟨3494196,3779173⟩,
  ⟨3494141,3779122⟩,
  ⟨3494086,3779072⟩,
  ⟨3494031,3779021⟩,
  ⟨3493975,3778970⟩,
  ⟨3493920,3778919⟩,
  ⟨3493865,3778868⟩,
  ⟨3493809,3778818⟩,
  ⟨3493754,3778767⟩,
  ⟨3493699,3778716⟩,
  ⟨3493643,3778665⟩,
  ⟨3493588,3778615⟩,
  ⟨3493533,3778564⟩,
  ⟨3493477,3778513⟩,
  ⟨3493422,3778463⟩,
  ⟨3493367,3778412⟩,
  ⟨3493312,3778361⟩
]

theorem screenA213700Block09792_09824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09792 screenA213700Boundary09824 screenA213700Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9792 screenA213700Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09824_09856 : List CellEndpoint := [
  ⟨3493256,3778310⟩,
  ⟨3493201,3778260⟩,
  ⟨3493146,3778209⟩,
  ⟨3493091,3778158⟩,
  ⟨3493035,3778108⟩,
  ⟨3492980,3778057⟩,
  ⟨3492925,3778006⟩,
  ⟨3492870,3777956⟩,
  ⟨3492814,3777905⟩,
  ⟨3492759,3777854⟩,
  ⟨3492704,3777804⟩,
  ⟨3492649,3777753⟩,
  ⟨3492593,3777702⟩,
  ⟨3492538,3777652⟩,
  ⟨3492483,3777601⟩,
  ⟨3492428,3777550⟩,
  ⟨3492373,3777500⟩,
  ⟨3492317,3777449⟩,
  ⟨3492262,3777398⟩,
  ⟨3492207,3777348⟩,
  ⟨3492152,3777297⟩,
  ⟨3492097,3777246⟩,
  ⟨3492042,3777196⟩,
  ⟨3491986,3777145⟩,
  ⟨3491931,3777095⟩,
  ⟨3491876,3777044⟩,
  ⟨3491821,3776993⟩,
  ⟨3491766,3776943⟩,
  ⟨3491711,3776892⟩,
  ⟨3491655,3776842⟩,
  ⟨3491600,3776791⟩,
  ⟨3491545,3776741⟩
]

theorem screenA213700Block09824_09856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09824 screenA213700Boundary09856 screenA213700Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9824 screenA213700Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09856_09888 : List CellEndpoint := [
  ⟨3491490,3776690⟩,
  ⟨3491435,3776639⟩,
  ⟨3491380,3776589⟩,
  ⟨3491325,3776538⟩,
  ⟨3491270,3776488⟩,
  ⟨3491215,3776437⟩,
  ⟨3491159,3776387⟩,
  ⟨3491104,3776336⟩,
  ⟨3491049,3776286⟩,
  ⟨3490994,3776235⟩,
  ⟨3490939,3776185⟩,
  ⟨3490884,3776134⟩,
  ⟨3490829,3776084⟩,
  ⟨3490774,3776033⟩,
  ⟨3490719,3775983⟩,
  ⟨3490664,3775932⟩,
  ⟨3490609,3775882⟩,
  ⟨3490554,3775831⟩,
  ⟨3490499,3775781⟩,
  ⟨3490444,3775730⟩,
  ⟨3490389,3775680⟩,
  ⟨3490334,3775629⟩,
  ⟨3490278,3775579⟩,
  ⟨3490223,3775528⟩,
  ⟨3490168,3775478⟩,
  ⟨3490113,3775427⟩,
  ⟨3490058,3775377⟩,
  ⟨3490003,3775326⟩,
  ⟨3489948,3775276⟩,
  ⟨3489893,3775226⟩,
  ⟨3489838,3775175⟩,
  ⟨3489784,3775125⟩
]

theorem screenA213700Block09856_09888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09856 screenA213700Boundary09888 screenA213700Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9856 screenA213700Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09888_09920 : List CellEndpoint := [
  ⟨3489729,3775074⟩,
  ⟨3489674,3775024⟩,
  ⟨3489619,3774973⟩,
  ⟨3489564,3774923⟩,
  ⟨3489509,3774873⟩,
  ⟨3489454,3774822⟩,
  ⟨3489399,3774772⟩,
  ⟨3489344,3774721⟩,
  ⟨3489289,3774671⟩,
  ⟨3489234,3774621⟩,
  ⟨3489179,3774570⟩,
  ⟨3489124,3774520⟩,
  ⟨3489069,3774470⟩,
  ⟨3489014,3774419⟩,
  ⟨3488959,3774369⟩,
  ⟨3488904,3774318⟩,
  ⟨3488850,3774268⟩,
  ⟨3488795,3774218⟩,
  ⟨3488740,3774167⟩,
  ⟨3488685,3774117⟩,
  ⟨3488630,3774067⟩,
  ⟨3488575,3774016⟩,
  ⟨3488520,3773966⟩,
  ⟨3488465,3773916⟩,
  ⟨3488410,3773865⟩,
  ⟨3488356,3773815⟩,
  ⟨3488301,3773765⟩,
  ⟨3488246,3773715⟩,
  ⟨3488191,3773664⟩,
  ⟨3488136,3773614⟩,
  ⟨3488081,3773564⟩,
  ⟨3488026,3773513⟩
]

theorem screenA213700Block09888_09920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09888 screenA213700Boundary09920 screenA213700Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9888 screenA213700Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09920_09952 : List CellEndpoint := [
  ⟨3487972,3773463⟩,
  ⟨3487917,3773413⟩,
  ⟨3487862,3773363⟩,
  ⟨3487807,3773312⟩,
  ⟨3487752,3773262⟩,
  ⟨3487697,3773212⟩,
  ⟨3487643,3773162⟩,
  ⟨3487588,3773111⟩,
  ⟨3487533,3773061⟩,
  ⟨3487478,3773011⟩,
  ⟨3487423,3772961⟩,
  ⟨3487369,3772910⟩,
  ⟨3487314,3772860⟩,
  ⟨3487259,3772810⟩,
  ⟨3487204,3772760⟩,
  ⟨3487149,3772710⟩,
  ⟨3487095,3772659⟩,
  ⟨3487040,3772609⟩,
  ⟨3486985,3772559⟩,
  ⟨3486930,3772509⟩,
  ⟨3486876,3772459⟩,
  ⟨3486821,3772408⟩,
  ⟨3486766,3772358⟩,
  ⟨3486711,3772308⟩,
  ⟨3486657,3772258⟩,
  ⟨3486602,3772208⟩,
  ⟨3486547,3772157⟩,
  ⟨3486492,3772107⟩,
  ⟨3486438,3772057⟩,
  ⟨3486383,3772007⟩,
  ⟨3486328,3771957⟩,
  ⟨3486274,3771907⟩
]

theorem screenA213700Block09920_09952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09920 screenA213700Boundary09952 screenA213700Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9920 screenA213700Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09952_09984 : List CellEndpoint := [
  ⟨3486219,3771857⟩,
  ⟨3486164,3771806⟩,
  ⟨3486110,3771756⟩,
  ⟨3486055,3771706⟩,
  ⟨3486000,3771656⟩,
  ⟨3485946,3771606⟩,
  ⟨3485891,3771556⟩,
  ⟨3485836,3771506⟩,
  ⟨3485782,3771456⟩,
  ⟨3485727,3771406⟩,
  ⟨3485672,3771355⟩,
  ⟨3485618,3771305⟩,
  ⟨3485563,3771255⟩,
  ⟨3485508,3771205⟩,
  ⟨3485454,3771155⟩,
  ⟨3485399,3771105⟩,
  ⟨3485344,3771055⟩,
  ⟨3485290,3771005⟩,
  ⟨3485235,3770955⟩,
  ⟨3485180,3770905⟩,
  ⟨3485126,3770855⟩,
  ⟨3485071,3770805⟩,
  ⟨3485017,3770755⟩,
  ⟨3484962,3770705⟩,
  ⟨3484907,3770655⟩,
  ⟨3484853,3770605⟩,
  ⟨3484798,3770555⟩,
  ⟨3484744,3770505⟩,
  ⟨3484689,3770455⟩,
  ⟨3484635,3770405⟩,
  ⟨3484580,3770355⟩,
  ⟨3484525,3770305⟩
]

theorem screenA213700Block09952_09984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09952 screenA213700Boundary09984 screenA213700Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9952 screenA213700Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09984_10016 : List CellEndpoint := [
  ⟨3484471,3770255⟩,
  ⟨3484416,3770205⟩,
  ⟨3484362,3770155⟩,
  ⟨3484307,3770105⟩,
  ⟨3484253,3770055⟩,
  ⟨3484198,3770005⟩,
  ⟨3484144,3769955⟩,
  ⟨3484089,3769905⟩,
  ⟨3484035,3769855⟩,
  ⟨3483980,3769805⟩,
  ⟨3483926,3769755⟩,
  ⟨3483871,3769705⟩,
  ⟨3483817,3769655⟩,
  ⟨3483762,3769605⟩,
  ⟨3483708,3769555⟩,
  ⟨3483653,3769505⟩,
  ⟨3483599,3769455⟩,
  ⟨3483544,3769405⟩,
  ⟨3483490,3769355⟩,
  ⟨3483435,3769306⟩,
  ⟨3483381,3769256⟩,
  ⟨3483326,3769206⟩,
  ⟨3483272,3769156⟩,
  ⟨3483217,3769106⟩,
  ⟨3483163,3769056⟩,
  ⟨3483108,3769006⟩,
  ⟨3483054,3768956⟩,
  ⟨3483000,3768906⟩,
  ⟨3482945,3768857⟩,
  ⟨3482891,3768807⟩,
  ⟨3482836,3768757⟩,
  ⟨3482782,3768707⟩
]

theorem screenA213700Block09984_10016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09984 screenA213700Boundary10016 screenA213700Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9984 screenA213700Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10016_10048 : List CellEndpoint := [
  ⟨3482727,3768657⟩,
  ⟨3482673,3768607⟩,
  ⟨3482619,3768557⟩,
  ⟨3482564,3768508⟩,
  ⟨3482510,3768458⟩,
  ⟨3482455,3768408⟩,
  ⟨3482401,3768358⟩,
  ⟨3482347,3768308⟩,
  ⟨3482292,3768258⟩,
  ⟨3482238,3768209⟩,
  ⟨3482184,3768159⟩,
  ⟨3482129,3768109⟩,
  ⟨3482075,3768059⟩,
  ⟨3482020,3768009⟩,
  ⟨3481966,3767960⟩,
  ⟨3481912,3767910⟩,
  ⟨3481857,3767860⟩,
  ⟨3481803,3767810⟩,
  ⟨3481749,3767761⟩,
  ⟨3481694,3767711⟩,
  ⟨3481640,3767661⟩,
  ⟨3481586,3767611⟩,
  ⟨3481531,3767561⟩,
  ⟨3481477,3767512⟩,
  ⟨3481423,3767462⟩,
  ⟨3481368,3767412⟩,
  ⟨3481314,3767362⟩,
  ⟨3481260,3767313⟩,
  ⟨3481206,3767263⟩,
  ⟨3481151,3767213⟩,
  ⟨3481097,3767164⟩,
  ⟨3481043,3767114⟩
]

theorem screenA213700Block10016_10048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10016 screenA213700Boundary10048 screenA213700Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10016 screenA213700Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10048_10080 : List CellEndpoint := [
  ⟨3480988,3767064⟩,
  ⟨3480934,3767014⟩,
  ⟨3480880,3766965⟩,
  ⟨3480826,3766915⟩,
  ⟨3480771,3766865⟩,
  ⟨3480717,3766816⟩,
  ⟨3480663,3766766⟩,
  ⟨3480609,3766716⟩,
  ⟨3480554,3766667⟩,
  ⟨3480500,3766617⟩,
  ⟨3480446,3766567⟩,
  ⟨3480392,3766518⟩,
  ⟨3480337,3766468⟩,
  ⟨3480283,3766418⟩,
  ⟨3480229,3766369⟩,
  ⟨3480175,3766319⟩,
  ⟨3480120,3766269⟩,
  ⟨3480066,3766220⟩,
  ⟨3480012,3766170⟩,
  ⟨3479958,3766120⟩,
  ⟨3479904,3766071⟩,
  ⟨3479849,3766021⟩,
  ⟨3479795,3765972⟩,
  ⟨3479741,3765922⟩,
  ⟨3479687,3765872⟩,
  ⟨3479633,3765823⟩,
  ⟨3479579,3765773⟩,
  ⟨3479524,3765724⟩,
  ⟨3479470,3765674⟩,
  ⟨3479416,3765624⟩,
  ⟨3479362,3765575⟩,
  ⟨3479308,3765525⟩
]

theorem screenA213700Block10048_10080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10048 screenA213700Boundary10080 screenA213700Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10048 screenA213700Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10080_10112 : List CellEndpoint := [
  ⟨3479254,3765476⟩,
  ⟨3479199,3765426⟩,
  ⟨3479145,3765376⟩,
  ⟨3479091,3765327⟩,
  ⟨3479037,3765277⟩,
  ⟨3478983,3765228⟩,
  ⟨3478929,3765178⟩,
  ⟨3478875,3765129⟩,
  ⟨3478821,3765079⟩,
  ⟨3478766,3765030⟩,
  ⟨3478712,3764980⟩,
  ⟨3478658,3764931⟩,
  ⟨3478604,3764881⟩,
  ⟨3478550,3764832⟩,
  ⟨3478496,3764782⟩,
  ⟨3478442,3764733⟩,
  ⟨3478388,3764683⟩,
  ⟨3478334,3764634⟩,
  ⟨3478280,3764584⟩,
  ⟨3478226,3764535⟩,
  ⟨3478172,3764485⟩,
  ⟨3478118,3764436⟩,
  ⟨3478064,3764386⟩,
  ⟨3478009,3764337⟩,
  ⟨3477955,3764287⟩,
  ⟨3477901,3764238⟩,
  ⟨3477847,3764188⟩,
  ⟨3477793,3764139⟩,
  ⟨3477739,3764089⟩,
  ⟨3477685,3764040⟩,
  ⟨3477631,3763990⟩,
  ⟨3477577,3763941⟩
]

theorem screenA213700Block10080_10112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10080 screenA213700Boundary10112 screenA213700Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10080 screenA213700Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10112_10144 : List CellEndpoint := [
  ⟨3477523,3763892⟩,
  ⟨3477469,3763842⟩,
  ⟨3477415,3763793⟩,
  ⟨3477361,3763743⟩,
  ⟨3477307,3763694⟩,
  ⟨3477253,3763644⟩,
  ⟨3477199,3763595⟩,
  ⟨3477145,3763546⟩,
  ⟨3477091,3763496⟩,
  ⟨3477037,3763447⟩,
  ⟨3476983,3763397⟩,
  ⟨3476930,3763348⟩,
  ⟨3476876,3763299⟩,
  ⟨3476822,3763249⟩,
  ⟨3476768,3763200⟩,
  ⟨3476714,3763151⟩,
  ⟨3476660,3763101⟩,
  ⟨3476606,3763052⟩,
  ⟨3476552,3763002⟩,
  ⟨3476498,3762953⟩,
  ⟨3476444,3762904⟩,
  ⟨3476390,3762854⟩,
  ⟨3476336,3762805⟩,
  ⟨3476282,3762756⟩,
  ⟨3476228,3762706⟩,
  ⟨3476175,3762657⟩,
  ⟨3476121,3762608⟩,
  ⟨3476067,3762558⟩,
  ⟨3476013,3762509⟩,
  ⟨3475959,3762460⟩,
  ⟨3475905,3762410⟩,
  ⟨3475851,3762361⟩
]

theorem screenA213700Block10112_10144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10112 screenA213700Boundary10144 screenA213700Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10112 screenA213700Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10144_10176 : List CellEndpoint := [
  ⟨3475797,3762312⟩,
  ⟨3475744,3762263⟩,
  ⟨3475690,3762213⟩,
  ⟨3475636,3762164⟩,
  ⟨3475582,3762115⟩,
  ⟨3475528,3762065⟩,
  ⟨3475474,3762016⟩,
  ⟨3475420,3761967⟩,
  ⟨3475367,3761918⟩,
  ⟨3475313,3761868⟩,
  ⟨3475259,3761819⟩,
  ⟨3475205,3761770⟩,
  ⟨3475151,3761721⟩,
  ⟨3475098,3761671⟩,
  ⟨3475044,3761622⟩,
  ⟨3474990,3761573⟩,
  ⟨3474936,3761524⟩,
  ⟨3474882,3761474⟩,
  ⟨3474829,3761425⟩,
  ⟨3474775,3761376⟩,
  ⟨3474721,3761327⟩,
  ⟨3474667,3761278⟩,
  ⟨3474613,3761228⟩,
  ⟨3474560,3761179⟩,
  ⟨3474506,3761130⟩,
  ⟨3474452,3761081⟩,
  ⟨3474398,3761032⟩,
  ⟨3474345,3760982⟩,
  ⟨3474291,3760933⟩,
  ⟨3474237,3760884⟩,
  ⟨3474183,3760835⟩,
  ⟨3474130,3760786⟩
]

theorem screenA213700Block10144_10176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10144 screenA213700Boundary10176 screenA213700Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10144 screenA213700Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10176_10208 : List CellEndpoint := [
  ⟨3474076,3760737⟩,
  ⟨3474022,3760687⟩,
  ⟨3473968,3760638⟩,
  ⟨3473915,3760589⟩,
  ⟨3473861,3760540⟩,
  ⟨3473807,3760491⟩,
  ⟨3473754,3760442⟩,
  ⟨3473700,3760393⟩,
  ⟨3473646,3760343⟩,
  ⟨3473592,3760294⟩,
  ⟨3473539,3760245⟩,
  ⟨3473485,3760196⟩,
  ⟨3473431,3760147⟩,
  ⟨3473378,3760098⟩,
  ⟨3473324,3760049⟩,
  ⟨3473270,3760000⟩,
  ⟨3473217,3759951⟩,
  ⟨3473163,3759901⟩,
  ⟨3473109,3759852⟩,
  ⟨3473056,3759803⟩,
  ⟨3473002,3759754⟩,
  ⟨3472948,3759705⟩,
  ⟨3472895,3759656⟩,
  ⟨3472841,3759607⟩,
  ⟨3472787,3759558⟩,
  ⟨3472734,3759509⟩,
  ⟨3472680,3759460⟩,
  ⟨3472627,3759411⟩,
  ⟨3472573,3759362⟩,
  ⟨3472519,3759313⟩,
  ⟨3472466,3759264⟩,
  ⟨3472412,3759215⟩
]

theorem screenA213700Block10176_10208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10176 screenA213700Boundary10208 screenA213700Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10176 screenA213700Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10208_10240 : List CellEndpoint := [
  ⟨3472359,3759166⟩,
  ⟨3472305,3759117⟩,
  ⟨3472251,3759068⟩,
  ⟨3472198,3759019⟩,
  ⟨3472144,3758970⟩,
  ⟨3472091,3758921⟩,
  ⟨3472037,3758872⟩,
  ⟨3471983,3758823⟩,
  ⟨3471930,3758774⟩,
  ⟨3471876,3758725⟩,
  ⟨3471823,3758676⟩,
  ⟨3471769,3758627⟩,
  ⟨3471716,3758578⟩,
  ⟨3471662,3758529⟩,
  ⟨3471609,3758480⟩,
  ⟨3471555,3758431⟩,
  ⟨3471501,3758382⟩,
  ⟨3471448,3758333⟩,
  ⟨3471394,3758284⟩,
  ⟨3471341,3758235⟩,
  ⟨3471287,3758186⟩,
  ⟨3471234,3758137⟩,
  ⟨3471180,3758088⟩,
  ⟨3471127,3758039⟩,
  ⟨3471073,3757990⟩,
  ⟨3471020,3757941⟩,
  ⟨3470966,3757892⟩,
  ⟨3470913,3757844⟩,
  ⟨3470859,3757795⟩,
  ⟨3470806,3757746⟩,
  ⟨3470752,3757697⟩,
  ⟨3470699,3757648⟩
]

theorem screenA213700Block10208_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10208 screenA213700Boundary10240 screenA213700Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10208 screenA213700Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09728_09792 : List CellEndpoint := screenA213700Rows09728_09760++screenA213700Rows09760_09792
theorem screenA213700Block09728_09792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09728 screenA213700Boundary09792 screenA213700Rows09728_09792 :=
  screenA213700Block09728_09760.append screenA213700Block09760_09792

def screenA213700Rows09792_09856 : List CellEndpoint := screenA213700Rows09792_09824++screenA213700Rows09824_09856
theorem screenA213700Block09792_09856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09792 screenA213700Boundary09856 screenA213700Rows09792_09856 :=
  screenA213700Block09792_09824.append screenA213700Block09824_09856

def screenA213700Rows09728_09856 : List CellEndpoint := screenA213700Rows09728_09792++screenA213700Rows09792_09856
theorem screenA213700Block09728_09856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09728 screenA213700Boundary09856 screenA213700Rows09728_09856 :=
  screenA213700Block09728_09792.append screenA213700Block09792_09856

def screenA213700Rows09856_09920 : List CellEndpoint := screenA213700Rows09856_09888++screenA213700Rows09888_09920
theorem screenA213700Block09856_09920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09856 screenA213700Boundary09920 screenA213700Rows09856_09920 :=
  screenA213700Block09856_09888.append screenA213700Block09888_09920

def screenA213700Rows09920_09984 : List CellEndpoint := screenA213700Rows09920_09952++screenA213700Rows09952_09984
theorem screenA213700Block09920_09984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09920 screenA213700Boundary09984 screenA213700Rows09920_09984 :=
  screenA213700Block09920_09952.append screenA213700Block09952_09984

def screenA213700Rows09856_09984 : List CellEndpoint := screenA213700Rows09856_09920++screenA213700Rows09920_09984
theorem screenA213700Block09856_09984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09856 screenA213700Boundary09984 screenA213700Rows09856_09984 :=
  screenA213700Block09856_09920.append screenA213700Block09920_09984

def screenA213700Rows09728_09984 : List CellEndpoint := screenA213700Rows09728_09856++screenA213700Rows09856_09984
theorem screenA213700Block09728_09984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09728 screenA213700Boundary09984 screenA213700Rows09728_09984 :=
  screenA213700Block09728_09856.append screenA213700Block09856_09984

def screenA213700Rows09984_10048 : List CellEndpoint := screenA213700Rows09984_10016++screenA213700Rows10016_10048
theorem screenA213700Block09984_10048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09984 screenA213700Boundary10048 screenA213700Rows09984_10048 :=
  screenA213700Block09984_10016.append screenA213700Block10016_10048

def screenA213700Rows10048_10112 : List CellEndpoint := screenA213700Rows10048_10080++screenA213700Rows10080_10112
theorem screenA213700Block10048_10112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10048 screenA213700Boundary10112 screenA213700Rows10048_10112 :=
  screenA213700Block10048_10080.append screenA213700Block10080_10112

def screenA213700Rows09984_10112 : List CellEndpoint := screenA213700Rows09984_10048++screenA213700Rows10048_10112
theorem screenA213700Block09984_10112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09984 screenA213700Boundary10112 screenA213700Rows09984_10112 :=
  screenA213700Block09984_10048.append screenA213700Block10048_10112

def screenA213700Rows10112_10176 : List CellEndpoint := screenA213700Rows10112_10144++screenA213700Rows10144_10176
theorem screenA213700Block10112_10176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10112 screenA213700Boundary10176 screenA213700Rows10112_10176 :=
  screenA213700Block10112_10144.append screenA213700Block10144_10176

def screenA213700Rows10176_10240 : List CellEndpoint := screenA213700Rows10176_10208++screenA213700Rows10208_10240
theorem screenA213700Block10176_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10176 screenA213700Boundary10240 screenA213700Rows10176_10240 :=
  screenA213700Block10176_10208.append screenA213700Block10208_10240

def screenA213700Rows10112_10240 : List CellEndpoint := screenA213700Rows10112_10176++screenA213700Rows10176_10240
theorem screenA213700Block10112_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10112 screenA213700Boundary10240 screenA213700Rows10112_10240 :=
  screenA213700Block10112_10176.append screenA213700Block10176_10240

def screenA213700Rows09984_10240 : List CellEndpoint := screenA213700Rows09984_10112++screenA213700Rows10112_10240
theorem screenA213700Block09984_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09984 screenA213700Boundary10240 screenA213700Rows09984_10240 :=
  screenA213700Block09984_10112.append screenA213700Block10112_10240

def screenA213700Rows09728_10240 : List CellEndpoint := screenA213700Rows09728_09984++screenA213700Rows09984_10240
theorem screenA213700Block09728_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09728 screenA213700Boundary10240 screenA213700Rows09728_10240 :=
  screenA213700Block09728_09984.append screenA213700Block09984_10240

end V8.RealModel.ScreenGrid
