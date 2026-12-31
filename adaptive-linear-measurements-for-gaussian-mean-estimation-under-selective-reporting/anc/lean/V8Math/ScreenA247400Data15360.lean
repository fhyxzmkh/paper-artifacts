import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows15360_15392 : List CellEndpoint := [
  ⟨3282368,3590541⟩,
  ⟨3282330,3590507⟩,
  ⟨3282291,3590473⟩,
  ⟨3282252,3590439⟩,
  ⟨3282213,3590405⟩,
  ⟨3282174,3590371⟩,
  ⟨3282136,3590338⟩,
  ⟨3282097,3590304⟩,
  ⟨3282058,3590270⟩,
  ⟨3282019,3590236⟩,
  ⟨3281981,3590202⟩,
  ⟨3281942,3590168⟩,
  ⟨3281903,3590134⟩,
  ⟨3281864,3590100⟩,
  ⟨3281826,3590066⟩,
  ⟨3281787,3590032⟩,
  ⟨3281748,3589998⟩,
  ⟨3281709,3589964⟩,
  ⟨3281670,3589931⟩,
  ⟨3281632,3589897⟩,
  ⟨3281593,3589863⟩,
  ⟨3281554,3589829⟩,
  ⟨3281515,3589795⟩,
  ⟨3281477,3589761⟩,
  ⟨3281438,3589727⟩,
  ⟨3281399,3589693⟩,
  ⟨3281361,3589659⟩,
  ⟨3281322,3589626⟩,
  ⟨3281283,3589592⟩,
  ⟨3281244,3589558⟩,
  ⟨3281206,3589524⟩,
  ⟨3281167,3589490⟩
]

theorem screenA247400Block15360_15392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary15392 screenA247400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15360 screenA247400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15392_15424 : List CellEndpoint := [
  ⟨3281128,3589456⟩,
  ⟨3281089,3589422⟩,
  ⟨3281051,3589388⟩,
  ⟨3281012,3589355⟩,
  ⟨3280973,3589321⟩,
  ⟨3280934,3589287⟩,
  ⟨3280896,3589253⟩,
  ⟨3280857,3589219⟩,
  ⟨3280818,3589185⟩,
  ⟨3280780,3589151⟩,
  ⟨3280741,3589117⟩,
  ⟨3280702,3589084⟩,
  ⟨3280663,3589050⟩,
  ⟨3280625,3589016⟩,
  ⟨3280586,3588982⟩,
  ⟨3280547,3588948⟩,
  ⟨3280509,3588914⟩,
  ⟨3280470,3588881⟩,
  ⟨3280431,3588847⟩,
  ⟨3280393,3588813⟩,
  ⟨3280354,3588779⟩,
  ⟨3280315,3588745⟩,
  ⟨3280276,3588711⟩,
  ⟨3280238,3588678⟩,
  ⟨3280199,3588644⟩,
  ⟨3280160,3588610⟩,
  ⟨3280122,3588576⟩,
  ⟨3280083,3588542⟩,
  ⟨3280044,3588508⟩,
  ⟨3280006,3588475⟩,
  ⟨3279967,3588441⟩,
  ⟨3279928,3588407⟩
]

theorem screenA247400Block15392_15424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15392 screenA247400Boundary15424 screenA247400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15392 screenA247400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15424_15456 : List CellEndpoint := [
  ⟨3279890,3588373⟩,
  ⟨3279851,3588339⟩,
  ⟨3279812,3588306⟩,
  ⟨3279774,3588272⟩,
  ⟨3279735,3588238⟩,
  ⟨3279696,3588204⟩,
  ⟨3279658,3588170⟩,
  ⟨3279619,3588136⟩,
  ⟨3279580,3588103⟩,
  ⟨3279542,3588069⟩,
  ⟨3279503,3588035⟩,
  ⟨3279464,3588001⟩,
  ⟨3279426,3587968⟩,
  ⟨3279387,3587934⟩,
  ⟨3279348,3587900⟩,
  ⟨3279310,3587866⟩,
  ⟨3279271,3587832⟩,
  ⟨3279233,3587799⟩,
  ⟨3279194,3587765⟩,
  ⟨3279155,3587731⟩,
  ⟨3279117,3587697⟩,
  ⟨3279078,3587663⟩,
  ⟨3279039,3587630⟩,
  ⟨3279001,3587596⟩,
  ⟨3278962,3587562⟩,
  ⟨3278923,3587528⟩,
  ⟨3278885,3587495⟩,
  ⟨3278846,3587461⟩,
  ⟨3278808,3587427⟩,
  ⟨3278769,3587393⟩,
  ⟨3278730,3587360⟩,
  ⟨3278692,3587326⟩
]

theorem screenA247400Block15424_15456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15424 screenA247400Boundary15456 screenA247400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15424 screenA247400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15456_15488 : List CellEndpoint := [
  ⟨3278653,3587292⟩,
  ⟨3278615,3587258⟩,
  ⟨3278576,3587225⟩,
  ⟨3278537,3587191⟩,
  ⟨3278499,3587157⟩,
  ⟨3278460,3587123⟩,
  ⟨3278422,3587090⟩,
  ⟨3278383,3587056⟩,
  ⟨3278344,3587022⟩,
  ⟨3278306,3586988⟩,
  ⟨3278267,3586955⟩,
  ⟨3278229,3586921⟩,
  ⟨3278190,3586887⟩,
  ⟨3278151,3586853⟩,
  ⟨3278113,3586820⟩,
  ⟨3278074,3586786⟩,
  ⟨3278036,3586752⟩,
  ⟨3277997,3586719⟩,
  ⟨3277958,3586685⟩,
  ⟨3277920,3586651⟩,
  ⟨3277881,3586617⟩,
  ⟨3277843,3586584⟩,
  ⟨3277804,3586550⟩,
  ⟨3277766,3586516⟩,
  ⟨3277727,3586483⟩,
  ⟨3277688,3586449⟩,
  ⟨3277650,3586415⟩,
  ⟨3277611,3586381⟩,
  ⟨3277573,3586348⟩,
  ⟨3277534,3586314⟩,
  ⟨3277496,3586280⟩,
  ⟨3277457,3586247⟩
]

theorem screenA247400Block15456_15488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15456 screenA247400Boundary15488 screenA247400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15456 screenA247400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15488_15520 : List CellEndpoint := [
  ⟨3277418,3586213⟩,
  ⟨3277380,3586179⟩,
  ⟨3277341,3586146⟩,
  ⟨3277303,3586112⟩,
  ⟨3277264,3586078⟩,
  ⟨3277226,3586045⟩,
  ⟨3277187,3586011⟩,
  ⟨3277149,3585977⟩,
  ⟨3277110,3585944⟩,
  ⟨3277072,3585910⟩,
  ⟨3277033,3585876⟩,
  ⟨3276995,3585842⟩,
  ⟨3276956,3585809⟩,
  ⟨3276917,3585775⟩,
  ⟨3276879,3585741⟩,
  ⟨3276840,3585708⟩,
  ⟨3276802,3585674⟩,
  ⟨3276763,3585640⟩,
  ⟨3276725,3585607⟩,
  ⟨3276686,3585573⟩,
  ⟨3276648,3585540⟩,
  ⟨3276609,3585506⟩,
  ⟨3276571,3585472⟩,
  ⟨3276532,3585439⟩,
  ⟨3276494,3585405⟩,
  ⟨3276455,3585371⟩,
  ⟨3276417,3585338⟩,
  ⟨3276378,3585304⟩,
  ⟨3276340,3585270⟩,
  ⟨3276301,3585237⟩,
  ⟨3276263,3585203⟩,
  ⟨3276224,3585169⟩
]

theorem screenA247400Block15488_15520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15488 screenA247400Boundary15520 screenA247400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15488 screenA247400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15520_15552 : List CellEndpoint := [
  ⟨3276186,3585136⟩,
  ⟨3276147,3585102⟩,
  ⟨3276109,3585069⟩,
  ⟨3276070,3585035⟩,
  ⟨3276032,3585001⟩,
  ⟨3275993,3584968⟩,
  ⟨3275955,3584934⟩,
  ⟨3275916,3584900⟩,
  ⟨3275878,3584867⟩,
  ⟨3275839,3584833⟩,
  ⟨3275801,3584800⟩,
  ⟨3275762,3584766⟩,
  ⟨3275724,3584732⟩,
  ⟨3275685,3584699⟩,
  ⟨3275647,3584665⟩,
  ⟨3275608,3584632⟩,
  ⟨3275570,3584598⟩,
  ⟨3275532,3584564⟩,
  ⟨3275493,3584531⟩,
  ⟨3275455,3584497⟩,
  ⟨3275416,3584464⟩,
  ⟨3275378,3584430⟩,
  ⟨3275339,3584396⟩,
  ⟨3275301,3584363⟩,
  ⟨3275262,3584329⟩,
  ⟨3275224,3584296⟩,
  ⟨3275185,3584262⟩,
  ⟨3275147,3584228⟩,
  ⟨3275109,3584195⟩,
  ⟨3275070,3584161⟩,
  ⟨3275032,3584128⟩,
  ⟨3274993,3584094⟩
]

theorem screenA247400Block15520_15552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15520 screenA247400Boundary15552 screenA247400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15520 screenA247400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15552_15584 : List CellEndpoint := [
  ⟨3274955,3584061⟩,
  ⟨3274916,3584027⟩,
  ⟨3274878,3583993⟩,
  ⟨3274840,3583960⟩,
  ⟨3274801,3583926⟩,
  ⟨3274763,3583893⟩,
  ⟨3274724,3583859⟩,
  ⟨3274686,3583826⟩,
  ⟨3274647,3583792⟩,
  ⟨3274609,3583759⟩,
  ⟨3274571,3583725⟩,
  ⟨3274532,3583691⟩,
  ⟨3274494,3583658⟩,
  ⟨3274455,3583624⟩,
  ⟨3274417,3583591⟩,
  ⟨3274379,3583557⟩,
  ⟨3274340,3583524⟩,
  ⟨3274302,3583490⟩,
  ⟨3274263,3583457⟩,
  ⟨3274225,3583423⟩,
  ⟨3274187,3583390⟩,
  ⟨3274148,3583356⟩,
  ⟨3274110,3583322⟩,
  ⟨3274071,3583289⟩,
  ⟨3274033,3583255⟩,
  ⟨3273995,3583222⟩,
  ⟨3273956,3583188⟩,
  ⟨3273918,3583155⟩,
  ⟨3273879,3583121⟩,
  ⟨3273841,3583088⟩,
  ⟨3273803,3583054⟩,
  ⟨3273764,3583021⟩
]

theorem screenA247400Block15552_15584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15552 screenA247400Boundary15584 screenA247400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15552 screenA247400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15584_15616 : List CellEndpoint := [
  ⟨3273726,3582987⟩,
  ⟨3273688,3582954⟩,
  ⟨3273649,3582920⟩,
  ⟨3273611,3582887⟩,
  ⟨3273573,3582853⟩,
  ⟨3273534,3582820⟩,
  ⟨3273496,3582786⟩,
  ⟨3273457,3582753⟩,
  ⟨3273419,3582719⟩,
  ⟨3273381,3582686⟩,
  ⟨3273342,3582652⟩,
  ⟨3273304,3582619⟩,
  ⟨3273266,3582585⟩,
  ⟨3273227,3582552⟩,
  ⟨3273189,3582518⟩,
  ⟨3273151,3582485⟩,
  ⟨3273112,3582451⟩,
  ⟨3273074,3582418⟩,
  ⟨3273036,3582384⟩,
  ⟨3272997,3582351⟩,
  ⟨3272959,3582317⟩,
  ⟨3272921,3582284⟩,
  ⟨3272882,3582251⟩,
  ⟨3272844,3582217⟩,
  ⟨3272806,3582184⟩,
  ⟨3272767,3582150⟩,
  ⟨3272729,3582117⟩,
  ⟨3272691,3582083⟩,
  ⟨3272652,3582050⟩,
  ⟨3272614,3582016⟩,
  ⟨3272576,3581983⟩,
  ⟨3272537,3581949⟩
]

theorem screenA247400Block15584_15616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15584 screenA247400Boundary15616 screenA247400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15584 screenA247400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15616_15648 : List CellEndpoint := [
  ⟨3272499,3581916⟩,
  ⟨3272461,3581882⟩,
  ⟨3272422,3581849⟩,
  ⟨3272384,3581816⟩,
  ⟨3272346,3581782⟩,
  ⟨3272307,3581749⟩,
  ⟨3272269,3581715⟩,
  ⟨3272231,3581682⟩,
  ⟨3272192,3581648⟩,
  ⟨3272154,3581615⟩,
  ⟨3272116,3581581⟩,
  ⟨3272077,3581548⟩,
  ⟨3272039,3581515⟩,
  ⟨3272001,3581481⟩,
  ⟨3271963,3581448⟩,
  ⟨3271924,3581414⟩,
  ⟨3271886,3581381⟩,
  ⟨3271848,3581348⟩,
  ⟨3271809,3581314⟩,
  ⟨3271771,3581281⟩,
  ⟨3271733,3581247⟩,
  ⟨3271695,3581214⟩,
  ⟨3271656,3581180⟩,
  ⟨3271618,3581147⟩,
  ⟨3271580,3581114⟩,
  ⟨3271541,3581080⟩,
  ⟨3271503,3581047⟩,
  ⟨3271465,3581013⟩,
  ⟨3271427,3580980⟩,
  ⟨3271388,3580947⟩,
  ⟨3271350,3580913⟩,
  ⟨3271312,3580880⟩
]

theorem screenA247400Block15616_15648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15616 screenA247400Boundary15648 screenA247400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15616 screenA247400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15648_15680 : List CellEndpoint := [
  ⟨3271274,3580846⟩,
  ⟨3271235,3580813⟩,
  ⟨3271197,3580780⟩,
  ⟨3271159,3580746⟩,
  ⟨3271120,3580713⟩,
  ⟨3271082,3580680⟩,
  ⟨3271044,3580646⟩,
  ⟨3271006,3580613⟩,
  ⟨3270967,3580579⟩,
  ⟨3270929,3580546⟩,
  ⟨3270891,3580513⟩,
  ⟨3270853,3580479⟩,
  ⟨3270814,3580446⟩,
  ⟨3270776,3580413⟩,
  ⟨3270738,3580379⟩,
  ⟨3270700,3580346⟩,
  ⟨3270662,3580312⟩,
  ⟨3270623,3580279⟩,
  ⟨3270585,3580246⟩,
  ⟨3270547,3580212⟩,
  ⟨3270509,3580179⟩,
  ⟨3270470,3580146⟩,
  ⟨3270432,3580112⟩,
  ⟨3270394,3580079⟩,
  ⟨3270356,3580046⟩,
  ⟨3270318,3580012⟩,
  ⟨3270279,3579979⟩,
  ⟨3270241,3579946⟩,
  ⟨3270203,3579912⟩,
  ⟨3270165,3579879⟩,
  ⟨3270126,3579846⟩,
  ⟨3270088,3579812⟩
]

theorem screenA247400Block15648_15680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15648 screenA247400Boundary15680 screenA247400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15648 screenA247400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15680_15712 : List CellEndpoint := [
  ⟨3270050,3579779⟩,
  ⟨3270012,3579746⟩,
  ⟨3269974,3579712⟩,
  ⟨3269935,3579679⟩,
  ⟨3269897,3579646⟩,
  ⟨3269859,3579612⟩,
  ⟨3269821,3579579⟩,
  ⟨3269783,3579546⟩,
  ⟨3269744,3579512⟩,
  ⟨3269706,3579479⟩,
  ⟨3269668,3579446⟩,
  ⟨3269630,3579412⟩,
  ⟨3269592,3579379⟩,
  ⟨3269554,3579346⟩,
  ⟨3269515,3579312⟩,
  ⟨3269477,3579279⟩,
  ⟨3269439,3579246⟩,
  ⟨3269401,3579212⟩,
  ⟨3269363,3579179⟩,
  ⟨3269325,3579146⟩,
  ⟨3269286,3579113⟩,
  ⟨3269248,3579079⟩,
  ⟨3269210,3579046⟩,
  ⟨3269172,3579013⟩,
  ⟨3269134,3578979⟩,
  ⟨3269096,3578946⟩,
  ⟨3269057,3578913⟩,
  ⟨3269019,3578880⟩,
  ⟨3268981,3578846⟩,
  ⟨3268943,3578813⟩,
  ⟨3268905,3578780⟩,
  ⟨3268867,3578746⟩
]

theorem screenA247400Block15680_15712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15680 screenA247400Boundary15712 screenA247400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15680 screenA247400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15712_15744 : List CellEndpoint := [
  ⟨3268829,3578713⟩,
  ⟨3268790,3578680⟩,
  ⟨3268752,3578647⟩,
  ⟨3268714,3578613⟩,
  ⟨3268676,3578580⟩,
  ⟨3268638,3578547⟩,
  ⟨3268600,3578514⟩,
  ⟨3268562,3578480⟩,
  ⟨3268523,3578447⟩,
  ⟨3268485,3578414⟩,
  ⟨3268447,3578381⟩,
  ⟨3268409,3578347⟩,
  ⟨3268371,3578314⟩,
  ⟨3268333,3578281⟩,
  ⟨3268295,3578248⟩,
  ⟨3268257,3578214⟩,
  ⟨3268218,3578181⟩,
  ⟨3268180,3578148⟩,
  ⟨3268142,3578115⟩,
  ⟨3268104,3578081⟩,
  ⟨3268066,3578048⟩,
  ⟨3268028,3578015⟩,
  ⟨3267990,3577982⟩,
  ⟨3267952,3577948⟩,
  ⟨3267914,3577915⟩,
  ⟨3267876,3577882⟩,
  ⟨3267837,3577849⟩,
  ⟨3267799,3577816⟩,
  ⟨3267761,3577782⟩,
  ⟨3267723,3577749⟩,
  ⟨3267685,3577716⟩,
  ⟨3267647,3577683⟩
]

theorem screenA247400Block15712_15744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15712 screenA247400Boundary15744 screenA247400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15712 screenA247400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15744_15776 : List CellEndpoint := [
  ⟨3267609,3577649⟩,
  ⟨3267571,3577616⟩,
  ⟨3267533,3577583⟩,
  ⟨3267495,3577550⟩,
  ⟨3267457,3577517⟩,
  ⟨3267419,3577483⟩,
  ⟨3267380,3577450⟩,
  ⟨3267342,3577417⟩,
  ⟨3267304,3577384⟩,
  ⟨3267266,3577351⟩,
  ⟨3267228,3577317⟩,
  ⟨3267190,3577284⟩,
  ⟨3267152,3577251⟩,
  ⟨3267114,3577218⟩,
  ⟨3267076,3577185⟩,
  ⟨3267038,3577151⟩,
  ⟨3267000,3577118⟩,
  ⟨3266962,3577085⟩,
  ⟨3266924,3577052⟩,
  ⟨3266886,3577019⟩,
  ⟨3266848,3576985⟩,
  ⟨3266809,3576952⟩,
  ⟨3266771,3576919⟩,
  ⟨3266733,3576886⟩,
  ⟨3266695,3576853⟩,
  ⟨3266657,3576820⟩,
  ⟨3266619,3576786⟩,
  ⟨3266581,3576753⟩,
  ⟨3266543,3576720⟩,
  ⟨3266505,3576687⟩,
  ⟨3266467,3576654⟩,
  ⟨3266429,3576621⟩
]

theorem screenA247400Block15744_15776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15744 screenA247400Boundary15776 screenA247400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15744 screenA247400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15776_15808 : List CellEndpoint := [
  ⟨3266391,3576588⟩,
  ⟨3266353,3576554⟩,
  ⟨3266315,3576521⟩,
  ⟨3266277,3576488⟩,
  ⟨3266239,3576455⟩,
  ⟨3266201,3576422⟩,
  ⟨3266163,3576389⟩,
  ⟨3266125,3576355⟩,
  ⟨3266087,3576322⟩,
  ⟨3266049,3576289⟩,
  ⟨3266011,3576256⟩,
  ⟨3265973,3576223⟩,
  ⟨3265935,3576190⟩,
  ⟨3265897,3576157⟩,
  ⟨3265859,3576124⟩,
  ⟨3265821,3576090⟩,
  ⟨3265783,3576057⟩,
  ⟨3265745,3576024⟩,
  ⟨3265707,3575991⟩,
  ⟨3265669,3575958⟩,
  ⟨3265631,3575925⟩,
  ⟨3265593,3575892⟩,
  ⟨3265555,3575859⟩,
  ⟨3265517,3575825⟩,
  ⟨3265479,3575792⟩,
  ⟨3265441,3575759⟩,
  ⟨3265403,3575726⟩,
  ⟨3265365,3575693⟩,
  ⟨3265327,3575660⟩,
  ⟨3265289,3575627⟩,
  ⟨3265251,3575594⟩,
  ⟨3265213,3575561⟩
]

theorem screenA247400Block15776_15808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15776 screenA247400Boundary15808 screenA247400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15776 screenA247400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15808_15840 : List CellEndpoint := [
  ⟨3265175,3575527⟩,
  ⟨3265137,3575494⟩,
  ⟨3265099,3575461⟩,
  ⟨3265061,3575428⟩,
  ⟨3265023,3575395⟩,
  ⟨3264985,3575362⟩,
  ⟨3264947,3575329⟩,
  ⟨3264909,3575296⟩,
  ⟨3264871,3575263⟩,
  ⟨3264833,3575230⟩,
  ⟨3264795,3575197⟩,
  ⟨3264757,3575164⟩,
  ⟨3264719,3575130⟩,
  ⟨3264681,3575097⟩,
  ⟨3264643,3575064⟩,
  ⟨3264605,3575031⟩,
  ⟨3264567,3574998⟩,
  ⟨3264530,3574965⟩,
  ⟨3264492,3574932⟩,
  ⟨3264454,3574899⟩,
  ⟨3264416,3574866⟩,
  ⟨3264378,3574833⟩,
  ⟨3264340,3574800⟩,
  ⟨3264302,3574767⟩,
  ⟨3264264,3574734⟩,
  ⟨3264226,3574701⟩,
  ⟨3264188,3574668⟩,
  ⟨3264150,3574635⟩,
  ⟨3264112,3574601⟩,
  ⟨3264074,3574568⟩,
  ⟨3264036,3574535⟩,
  ⟨3263998,3574502⟩
]

theorem screenA247400Block15808_15840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15808 screenA247400Boundary15840 screenA247400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15808 screenA247400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15840_15872 : List CellEndpoint := [
  ⟨3263961,3574469⟩,
  ⟨3263923,3574436⟩,
  ⟨3263885,3574403⟩,
  ⟨3263847,3574370⟩,
  ⟨3263809,3574337⟩,
  ⟨3263771,3574304⟩,
  ⟨3263733,3574271⟩,
  ⟨3263695,3574238⟩,
  ⟨3263657,3574205⟩,
  ⟨3263619,3574172⟩,
  ⟨3263582,3574139⟩,
  ⟨3263544,3574106⟩,
  ⟨3263506,3574073⟩,
  ⟨3263468,3574040⟩,
  ⟨3263430,3574007⟩,
  ⟨3263392,3573974⟩,
  ⟨3263354,3573941⟩,
  ⟨3263316,3573908⟩,
  ⟨3263278,3573875⟩,
  ⟨3263240,3573842⟩,
  ⟨3263203,3573809⟩,
  ⟨3263165,3573776⟩,
  ⟨3263127,3573743⟩,
  ⟨3263089,3573710⟩,
  ⟨3263051,3573677⟩,
  ⟨3263013,3573644⟩,
  ⟨3262975,3573611⟩,
  ⟨3262937,3573578⟩,
  ⟨3262900,3573545⟩,
  ⟨3262862,3573512⟩,
  ⟨3262824,3573479⟩,
  ⟨3262786,3573446⟩
]

theorem screenA247400Block15840_15872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15840 screenA247400Boundary15872 screenA247400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15840 screenA247400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15360_15424 : List CellEndpoint := screenA247400Rows15360_15392++screenA247400Rows15392_15424
theorem screenA247400Block15360_15424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary15424 screenA247400Rows15360_15424 :=
  screenA247400Block15360_15392.append screenA247400Block15392_15424

def screenA247400Rows15424_15488 : List CellEndpoint := screenA247400Rows15424_15456++screenA247400Rows15456_15488
theorem screenA247400Block15424_15488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15424 screenA247400Boundary15488 screenA247400Rows15424_15488 :=
  screenA247400Block15424_15456.append screenA247400Block15456_15488

def screenA247400Rows15360_15488 : List CellEndpoint := screenA247400Rows15360_15424++screenA247400Rows15424_15488
theorem screenA247400Block15360_15488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary15488 screenA247400Rows15360_15488 :=
  screenA247400Block15360_15424.append screenA247400Block15424_15488

def screenA247400Rows15488_15552 : List CellEndpoint := screenA247400Rows15488_15520++screenA247400Rows15520_15552
theorem screenA247400Block15488_15552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15488 screenA247400Boundary15552 screenA247400Rows15488_15552 :=
  screenA247400Block15488_15520.append screenA247400Block15520_15552

def screenA247400Rows15552_15616 : List CellEndpoint := screenA247400Rows15552_15584++screenA247400Rows15584_15616
theorem screenA247400Block15552_15616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15552 screenA247400Boundary15616 screenA247400Rows15552_15616 :=
  screenA247400Block15552_15584.append screenA247400Block15584_15616

def screenA247400Rows15488_15616 : List CellEndpoint := screenA247400Rows15488_15552++screenA247400Rows15552_15616
theorem screenA247400Block15488_15616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15488 screenA247400Boundary15616 screenA247400Rows15488_15616 :=
  screenA247400Block15488_15552.append screenA247400Block15552_15616

def screenA247400Rows15360_15616 : List CellEndpoint := screenA247400Rows15360_15488++screenA247400Rows15488_15616
theorem screenA247400Block15360_15616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary15616 screenA247400Rows15360_15616 :=
  screenA247400Block15360_15488.append screenA247400Block15488_15616

def screenA247400Rows15616_15680 : List CellEndpoint := screenA247400Rows15616_15648++screenA247400Rows15648_15680
theorem screenA247400Block15616_15680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15616 screenA247400Boundary15680 screenA247400Rows15616_15680 :=
  screenA247400Block15616_15648.append screenA247400Block15648_15680

def screenA247400Rows15680_15744 : List CellEndpoint := screenA247400Rows15680_15712++screenA247400Rows15712_15744
theorem screenA247400Block15680_15744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15680 screenA247400Boundary15744 screenA247400Rows15680_15744 :=
  screenA247400Block15680_15712.append screenA247400Block15712_15744

def screenA247400Rows15616_15744 : List CellEndpoint := screenA247400Rows15616_15680++screenA247400Rows15680_15744
theorem screenA247400Block15616_15744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15616 screenA247400Boundary15744 screenA247400Rows15616_15744 :=
  screenA247400Block15616_15680.append screenA247400Block15680_15744

def screenA247400Rows15744_15808 : List CellEndpoint := screenA247400Rows15744_15776++screenA247400Rows15776_15808
theorem screenA247400Block15744_15808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15744 screenA247400Boundary15808 screenA247400Rows15744_15808 :=
  screenA247400Block15744_15776.append screenA247400Block15776_15808

def screenA247400Rows15808_15872 : List CellEndpoint := screenA247400Rows15808_15840++screenA247400Rows15840_15872
theorem screenA247400Block15808_15872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15808 screenA247400Boundary15872 screenA247400Rows15808_15872 :=
  screenA247400Block15808_15840.append screenA247400Block15840_15872

def screenA247400Rows15744_15872 : List CellEndpoint := screenA247400Rows15744_15808++screenA247400Rows15808_15872
theorem screenA247400Block15744_15872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15744 screenA247400Boundary15872 screenA247400Rows15744_15872 :=
  screenA247400Block15744_15808.append screenA247400Block15808_15872

def screenA247400Rows15616_15872 : List CellEndpoint := screenA247400Rows15616_15744++screenA247400Rows15744_15872
theorem screenA247400Block15616_15872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15616 screenA247400Boundary15872 screenA247400Rows15616_15872 :=
  screenA247400Block15616_15744.append screenA247400Block15744_15872

def screenA247400Rows15360_15872 : List CellEndpoint := screenA247400Rows15360_15616++screenA247400Rows15616_15872
theorem screenA247400Block15360_15872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary15872 screenA247400Rows15360_15872 :=
  screenA247400Block15360_15616.append screenA247400Block15616_15872

end V8.RealModel.ScreenGrid
