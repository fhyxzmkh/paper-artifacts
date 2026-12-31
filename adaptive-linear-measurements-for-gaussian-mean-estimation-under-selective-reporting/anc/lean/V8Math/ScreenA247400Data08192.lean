import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows08192_08224 : List CellEndpoint := [
  ⟨3630922,3905928⟩,
  ⟨3630859,3905869⟩,
  ⟨3630795,3905810⟩,
  ⟨3630732,3905751⟩,
  ⟨3630668,3905692⟩,
  ⟨3630605,3905633⟩,
  ⟨3630542,3905574⟩,
  ⟨3630478,3905515⟩,
  ⟨3630415,3905456⟩,
  ⟨3630351,3905397⟩,
  ⟨3630288,3905338⟩,
  ⟨3630224,3905279⟩,
  ⟨3630161,3905220⟩,
  ⟨3630097,3905161⟩,
  ⟨3630034,3905102⟩,
  ⟨3629971,3905043⟩,
  ⟨3629907,3904985⟩,
  ⟨3629844,3904926⟩,
  ⟨3629780,3904867⟩,
  ⟨3629717,3904808⟩,
  ⟨3629654,3904749⟩,
  ⟨3629590,3904690⟩,
  ⟨3629527,3904631⟩,
  ⟨3629464,3904572⟩,
  ⟨3629400,3904513⟩,
  ⟨3629337,3904454⟩,
  ⟨3629274,3904396⟩,
  ⟨3629210,3904337⟩,
  ⟨3629147,3904278⟩,
  ⟨3629084,3904219⟩,
  ⟨3629020,3904160⟩,
  ⟨3628957,3904101⟩
]

theorem screenA247400Block08192_08224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary08224 screenA247400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8192 screenA247400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08224_08256 : List CellEndpoint := [
  ⟨3628894,3904043⟩,
  ⟨3628830,3903984⟩,
  ⟨3628767,3903925⟩,
  ⟨3628704,3903866⟩,
  ⟨3628641,3903807⟩,
  ⟨3628577,3903748⟩,
  ⟨3628514,3903690⟩,
  ⟨3628451,3903631⟩,
  ⟨3628388,3903572⟩,
  ⟨3628324,3903513⟩,
  ⟨3628261,3903455⟩,
  ⟨3628198,3903396⟩,
  ⟨3628135,3903337⟩,
  ⟨3628071,3903278⟩,
  ⟨3628008,3903220⟩,
  ⟨3627945,3903161⟩,
  ⟨3627882,3903102⟩,
  ⟨3627819,3903043⟩,
  ⟨3627755,3902985⟩,
  ⟨3627692,3902926⟩,
  ⟨3627629,3902867⟩,
  ⟨3627566,3902809⟩,
  ⟨3627503,3902750⟩,
  ⟨3627440,3902691⟩,
  ⟨3627377,3902633⟩,
  ⟨3627313,3902574⟩,
  ⟨3627250,3902515⟩,
  ⟨3627187,3902457⟩,
  ⟨3627124,3902398⟩,
  ⟨3627061,3902339⟩,
  ⟨3626998,3902281⟩,
  ⟨3626935,3902222⟩
]

theorem screenA247400Block08224_08256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08224 screenA247400Boundary08256 screenA247400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8224 screenA247400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08256_08288 : List CellEndpoint := [
  ⟨3626872,3902163⟩,
  ⟨3626809,3902105⟩,
  ⟨3626746,3902046⟩,
  ⟨3626683,3901988⟩,
  ⟨3626619,3901929⟩,
  ⟨3626556,3901870⟩,
  ⟨3626493,3901812⟩,
  ⟨3626430,3901753⟩,
  ⟨3626367,3901695⟩,
  ⟨3626304,3901636⟩,
  ⟨3626241,3901577⟩,
  ⟨3626178,3901519⟩,
  ⟨3626115,3901460⟩,
  ⟨3626052,3901402⟩,
  ⟨3625989,3901343⟩,
  ⟨3625926,3901285⟩,
  ⟨3625863,3901226⟩,
  ⟨3625800,3901168⟩,
  ⟨3625737,3901109⟩,
  ⟨3625674,3901051⟩,
  ⟨3625611,3900992⟩,
  ⟨3625548,3900934⟩,
  ⟨3625486,3900875⟩,
  ⟨3625423,3900817⟩,
  ⟨3625360,3900758⟩,
  ⟨3625297,3900700⟩,
  ⟨3625234,3900641⟩,
  ⟨3625171,3900583⟩,
  ⟨3625108,3900524⟩,
  ⟨3625045,3900466⟩,
  ⟨3624982,3900408⟩,
  ⟨3624919,3900349⟩
]

theorem screenA247400Block08256_08288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08256 screenA247400Boundary08288 screenA247400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8256 screenA247400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08288_08320 : List CellEndpoint := [
  ⟨3624856,3900291⟩,
  ⟨3624794,3900232⟩,
  ⟨3624731,3900174⟩,
  ⟨3624668,3900116⟩,
  ⟨3624605,3900057⟩,
  ⟨3624542,3899999⟩,
  ⟨3624479,3899940⟩,
  ⟨3624416,3899882⟩,
  ⟨3624354,3899824⟩,
  ⟨3624291,3899765⟩,
  ⟨3624228,3899707⟩,
  ⟨3624165,3899648⟩,
  ⟨3624102,3899590⟩,
  ⟨3624040,3899532⟩,
  ⟨3623977,3899473⟩,
  ⟨3623914,3899415⟩,
  ⟨3623851,3899357⟩,
  ⟨3623788,3899298⟩,
  ⟨3623726,3899240⟩,
  ⟨3623663,3899182⟩,
  ⟨3623600,3899124⟩,
  ⟨3623537,3899065⟩,
  ⟨3623475,3899007⟩,
  ⟨3623412,3898949⟩,
  ⟨3623349,3898890⟩,
  ⟨3623286,3898832⟩,
  ⟨3623224,3898774⟩,
  ⟨3623161,3898716⟩,
  ⟨3623098,3898657⟩,
  ⟨3623036,3898599⟩,
  ⟨3622973,3898541⟩,
  ⟨3622910,3898483⟩
]

theorem screenA247400Block08288_08320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08288 screenA247400Boundary08320 screenA247400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8288 screenA247400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08320_08352 : List CellEndpoint := [
  ⟨3622847,3898424⟩,
  ⟨3622785,3898366⟩,
  ⟨3622722,3898308⟩,
  ⟨3622659,3898250⟩,
  ⟨3622597,3898192⟩,
  ⟨3622534,3898133⟩,
  ⟨3622472,3898075⟩,
  ⟨3622409,3898017⟩,
  ⟨3622346,3897959⟩,
  ⟨3622284,3897901⟩,
  ⟨3622221,3897843⟩,
  ⟨3622158,3897784⟩,
  ⟨3622096,3897726⟩,
  ⟨3622033,3897668⟩,
  ⟨3621971,3897610⟩,
  ⟨3621908,3897552⟩,
  ⟨3621845,3897494⟩,
  ⟨3621783,3897436⟩,
  ⟨3621720,3897378⟩,
  ⟨3621658,3897319⟩,
  ⟨3621595,3897261⟩,
  ⟨3621533,3897203⟩,
  ⟨3621470,3897145⟩,
  ⟨3621407,3897087⟩,
  ⟨3621345,3897029⟩,
  ⟨3621282,3896971⟩,
  ⟨3621220,3896913⟩,
  ⟨3621157,3896855⟩,
  ⟨3621095,3896797⟩,
  ⟨3621032,3896739⟩,
  ⟨3620970,3896681⟩,
  ⟨3620907,3896623⟩
]

theorem screenA247400Block08320_08352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08320 screenA247400Boundary08352 screenA247400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8320 screenA247400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08352_08384 : List CellEndpoint := [
  ⟨3620845,3896565⟩,
  ⟨3620782,3896507⟩,
  ⟨3620720,3896449⟩,
  ⟨3620657,3896391⟩,
  ⟨3620595,3896333⟩,
  ⟨3620533,3896275⟩,
  ⟨3620470,3896217⟩,
  ⟨3620408,3896159⟩,
  ⟨3620345,3896101⟩,
  ⟨3620283,3896043⟩,
  ⟨3620220,3895985⟩,
  ⟨3620158,3895927⟩,
  ⟨3620096,3895869⟩,
  ⟨3620033,3895811⟩,
  ⟨3619971,3895753⟩,
  ⟨3619908,3895695⟩,
  ⟨3619846,3895637⟩,
  ⟨3619784,3895579⟩,
  ⟨3619721,3895521⟩,
  ⟨3619659,3895463⟩,
  ⟨3619597,3895405⟩,
  ⟨3619534,3895347⟩,
  ⟨3619472,3895290⟩,
  ⟨3619410,3895232⟩,
  ⟨3619347,3895174⟩,
  ⟨3619285,3895116⟩,
  ⟨3619223,3895058⟩,
  ⟨3619160,3895000⟩,
  ⟨3619098,3894942⟩,
  ⟨3619036,3894885⟩,
  ⟨3618973,3894827⟩,
  ⟨3618911,3894769⟩
]

theorem screenA247400Block08352_08384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08352 screenA247400Boundary08384 screenA247400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8352 screenA247400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08384_08416 : List CellEndpoint := [
  ⟨3618849,3894711⟩,
  ⟨3618786,3894653⟩,
  ⟨3618724,3894595⟩,
  ⟨3618662,3894538⟩,
  ⟨3618600,3894480⟩,
  ⟨3618537,3894422⟩,
  ⟨3618475,3894364⟩,
  ⟨3618413,3894306⟩,
  ⟨3618351,3894249⟩,
  ⟨3618288,3894191⟩,
  ⟨3618226,3894133⟩,
  ⟨3618164,3894075⟩,
  ⟨3618102,3894018⟩,
  ⟨3618040,3893960⟩,
  ⟨3617977,3893902⟩,
  ⟨3617915,3893844⟩,
  ⟨3617853,3893787⟩,
  ⟨3617791,3893729⟩,
  ⟨3617729,3893671⟩,
  ⟨3617667,3893613⟩,
  ⟨3617604,3893556⟩,
  ⟨3617542,3893498⟩,
  ⟨3617480,3893440⟩,
  ⟨3617418,3893383⟩,
  ⟨3617356,3893325⟩,
  ⟨3617294,3893267⟩,
  ⟨3617232,3893210⟩,
  ⟨3617169,3893152⟩,
  ⟨3617107,3893094⟩,
  ⟨3617045,3893037⟩,
  ⟨3616983,3892979⟩,
  ⟨3616921,3892921⟩
]

theorem screenA247400Block08384_08416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08384 screenA247400Boundary08416 screenA247400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8384 screenA247400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08416_08448 : List CellEndpoint := [
  ⟨3616859,3892864⟩,
  ⟨3616797,3892806⟩,
  ⟨3616735,3892749⟩,
  ⟨3616673,3892691⟩,
  ⟨3616611,3892633⟩,
  ⟨3616549,3892576⟩,
  ⟨3616486,3892518⟩,
  ⟨3616424,3892460⟩,
  ⟨3616362,3892403⟩,
  ⟨3616300,3892345⟩,
  ⟨3616238,3892288⟩,
  ⟨3616176,3892230⟩,
  ⟨3616114,3892173⟩,
  ⟨3616052,3892115⟩,
  ⟨3615990,3892058⟩,
  ⟨3615928,3892000⟩,
  ⟨3615866,3891942⟩,
  ⟨3615804,3891885⟩,
  ⟨3615742,3891827⟩,
  ⟨3615680,3891770⟩,
  ⟨3615618,3891712⟩,
  ⟨3615556,3891655⟩,
  ⟨3615495,3891597⟩,
  ⟨3615433,3891540⟩,
  ⟨3615371,3891482⟩,
  ⟨3615309,3891425⟩,
  ⟨3615247,3891367⟩,
  ⟨3615185,3891310⟩,
  ⟨3615123,3891252⟩,
  ⟨3615061,3891195⟩,
  ⟨3614999,3891138⟩,
  ⟨3614937,3891080⟩
]

theorem screenA247400Block08416_08448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08416 screenA247400Boundary08448 screenA247400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8416 screenA247400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08448_08480 : List CellEndpoint := [
  ⟨3614875,3891023⟩,
  ⟨3614813,3890965⟩,
  ⟨3614752,3890908⟩,
  ⟨3614690,3890850⟩,
  ⟨3614628,3890793⟩,
  ⟨3614566,3890736⟩,
  ⟨3614504,3890678⟩,
  ⟨3614442,3890621⟩,
  ⟨3614380,3890563⟩,
  ⟨3614319,3890506⟩,
  ⟨3614257,3890449⟩,
  ⟨3614195,3890391⟩,
  ⟨3614133,3890334⟩,
  ⟨3614071,3890277⟩,
  ⟨3614009,3890219⟩,
  ⟨3613948,3890162⟩,
  ⟨3613886,3890104⟩,
  ⟨3613824,3890047⟩,
  ⟨3613762,3889990⟩,
  ⟨3613701,3889932⟩,
  ⟨3613639,3889875⟩,
  ⟨3613577,3889818⟩,
  ⟨3613515,3889761⟩,
  ⟨3613453,3889703⟩,
  ⟨3613392,3889646⟩,
  ⟨3613330,3889589⟩,
  ⟨3613268,3889531⟩,
  ⟨3613207,3889474⟩,
  ⟨3613145,3889417⟩,
  ⟨3613083,3889360⟩,
  ⟨3613021,3889302⟩,
  ⟨3612960,3889245⟩
]

theorem screenA247400Block08448_08480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08448 screenA247400Boundary08480 screenA247400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8448 screenA247400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08480_08512 : List CellEndpoint := [
  ⟨3612898,3889188⟩,
  ⟨3612836,3889131⟩,
  ⟨3612775,3889073⟩,
  ⟨3612713,3889016⟩,
  ⟨3612651,3888959⟩,
  ⟨3612590,3888902⟩,
  ⟨3612528,3888844⟩,
  ⟨3612466,3888787⟩,
  ⟨3612405,3888730⟩,
  ⟨3612343,3888673⟩,
  ⟨3612281,3888616⟩,
  ⟨3612220,3888558⟩,
  ⟨3612158,3888501⟩,
  ⟨3612096,3888444⟩,
  ⟨3612035,3888387⟩,
  ⟨3611973,3888330⟩,
  ⟨3611912,3888273⟩,
  ⟨3611850,3888216⟩,
  ⟨3611788,3888158⟩,
  ⟨3611727,3888101⟩,
  ⟨3611665,3888044⟩,
  ⟨3611604,3887987⟩,
  ⟨3611542,3887930⟩,
  ⟨3611481,3887873⟩,
  ⟨3611419,3887816⟩,
  ⟨3611357,3887759⟩,
  ⟨3611296,3887701⟩,
  ⟨3611234,3887644⟩,
  ⟨3611173,3887587⟩,
  ⟨3611111,3887530⟩,
  ⟨3611050,3887473⟩,
  ⟨3610988,3887416⟩
]

theorem screenA247400Block08480_08512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08480 screenA247400Boundary08512 screenA247400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8480 screenA247400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08512_08544 : List CellEndpoint := [
  ⟨3610927,3887359⟩,
  ⟨3610865,3887302⟩,
  ⟨3610804,3887245⟩,
  ⟨3610742,3887188⟩,
  ⟨3610681,3887131⟩,
  ⟨3610619,3887074⟩,
  ⟨3610558,3887017⟩,
  ⟨3610496,3886960⟩,
  ⟨3610435,3886903⟩,
  ⟨3610373,3886846⟩,
  ⟨3610312,3886789⟩,
  ⟨3610251,3886732⟩,
  ⟨3610189,3886675⟩,
  ⟨3610128,3886618⟩,
  ⟨3610066,3886561⟩,
  ⟨3610005,3886504⟩,
  ⟨3609943,3886447⟩,
  ⟨3609882,3886390⟩,
  ⟨3609821,3886333⟩,
  ⟨3609759,3886276⟩,
  ⟨3609698,3886219⟩,
  ⟨3609636,3886162⟩,
  ⟨3609575,3886105⟩,
  ⟨3609514,3886048⟩,
  ⟨3609452,3885992⟩,
  ⟨3609391,3885935⟩,
  ⟨3609330,3885878⟩,
  ⟨3609268,3885821⟩,
  ⟨3609207,3885764⟩,
  ⟨3609146,3885707⟩,
  ⟨3609084,3885650⟩,
  ⟨3609023,3885593⟩
]

theorem screenA247400Block08512_08544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08512 screenA247400Boundary08544 screenA247400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8512 screenA247400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08544_08576 : List CellEndpoint := [
  ⟨3608962,3885536⟩,
  ⟨3608900,3885480⟩,
  ⟨3608839,3885423⟩,
  ⟨3608778,3885366⟩,
  ⟨3608716,3885309⟩,
  ⟨3608655,3885252⟩,
  ⟨3608594,3885195⟩,
  ⟨3608533,3885139⟩,
  ⟨3608471,3885082⟩,
  ⟨3608410,3885025⟩,
  ⟨3608349,3884968⟩,
  ⟨3608288,3884911⟩,
  ⟨3608226,3884854⟩,
  ⟨3608165,3884798⟩,
  ⟨3608104,3884741⟩,
  ⟨3608043,3884684⟩,
  ⟨3607981,3884627⟩,
  ⟨3607920,3884571⟩,
  ⟨3607859,3884514⟩,
  ⟨3607798,3884457⟩,
  ⟨3607737,3884400⟩,
  ⟨3607675,3884344⟩,
  ⟨3607614,3884287⟩,
  ⟨3607553,3884230⟩,
  ⟨3607492,3884173⟩,
  ⟨3607431,3884117⟩,
  ⟨3607370,3884060⟩,
  ⟨3607308,3884003⟩,
  ⟨3607247,3883947⟩,
  ⟨3607186,3883890⟩,
  ⟨3607125,3883833⟩,
  ⟨3607064,3883777⟩
]

theorem screenA247400Block08544_08576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08544 screenA247400Boundary08576 screenA247400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8544 screenA247400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08576_08608 : List CellEndpoint := [
  ⟨3607003,3883720⟩,
  ⟨3606942,3883663⟩,
  ⟨3606880,3883606⟩,
  ⟨3606819,3883550⟩,
  ⟨3606758,3883493⟩,
  ⟨3606697,3883437⟩,
  ⟨3606636,3883380⟩,
  ⟨3606575,3883323⟩,
  ⟨3606514,3883267⟩,
  ⟨3606453,3883210⟩,
  ⟨3606392,3883153⟩,
  ⟨3606331,3883097⟩,
  ⟨3606270,3883040⟩,
  ⟨3606209,3882984⟩,
  ⟨3606147,3882927⟩,
  ⟨3606086,3882870⟩,
  ⟨3606025,3882814⟩,
  ⟨3605964,3882757⟩,
  ⟨3605903,3882701⟩,
  ⟨3605842,3882644⟩,
  ⟨3605781,3882588⟩,
  ⟨3605720,3882531⟩,
  ⟨3605659,3882474⟩,
  ⟨3605598,3882418⟩,
  ⟨3605537,3882361⟩,
  ⟨3605476,3882305⟩,
  ⟨3605415,3882248⟩,
  ⟨3605354,3882192⟩,
  ⟨3605293,3882135⟩,
  ⟨3605232,3882079⟩,
  ⟨3605172,3882022⟩,
  ⟨3605111,3881966⟩
]

theorem screenA247400Block08576_08608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08576 screenA247400Boundary08608 screenA247400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8576 screenA247400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08608_08640 : List CellEndpoint := [
  ⟨3605050,3881909⟩,
  ⟨3604989,3881853⟩,
  ⟨3604928,3881796⟩,
  ⟨3604867,3881740⟩,
  ⟨3604806,3881683⟩,
  ⟨3604745,3881627⟩,
  ⟨3604684,3881570⟩,
  ⟨3604623,3881514⟩,
  ⟨3604562,3881458⟩,
  ⟨3604501,3881401⟩,
  ⟨3604441,3881345⟩,
  ⟨3604380,3881288⟩,
  ⟨3604319,3881232⟩,
  ⟨3604258,3881175⟩,
  ⟨3604197,3881119⟩,
  ⟨3604136,3881063⟩,
  ⟨3604075,3881006⟩,
  ⟨3604015,3880950⟩,
  ⟨3603954,3880893⟩,
  ⟨3603893,3880837⟩,
  ⟨3603832,3880781⟩,
  ⟨3603771,3880724⟩,
  ⟨3603710,3880668⟩,
  ⟨3603650,3880612⟩,
  ⟨3603589,3880555⟩,
  ⟨3603528,3880499⟩,
  ⟨3603467,3880443⟩,
  ⟨3603406,3880386⟩,
  ⟨3603346,3880330⟩,
  ⟨3603285,3880274⟩,
  ⟨3603224,3880217⟩,
  ⟨3603163,3880161⟩
]

theorem screenA247400Block08608_08640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08608 screenA247400Boundary08640 screenA247400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8608 screenA247400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08640_08672 : List CellEndpoint := [
  ⟨3603103,3880105⟩,
  ⟨3603042,3880048⟩,
  ⟨3602981,3879992⟩,
  ⟨3602920,3879936⟩,
  ⟨3602860,3879879⟩,
  ⟨3602799,3879823⟩,
  ⟨3602738,3879767⟩,
  ⟨3602678,3879711⟩,
  ⟨3602617,3879654⟩,
  ⟨3602556,3879598⟩,
  ⟨3602495,3879542⟩,
  ⟨3602435,3879486⟩,
  ⟨3602374,3879429⟩,
  ⟨3602313,3879373⟩,
  ⟨3602253,3879317⟩,
  ⟨3602192,3879261⟩,
  ⟨3602131,3879205⟩,
  ⟨3602071,3879148⟩,
  ⟨3602010,3879092⟩,
  ⟨3601949,3879036⟩,
  ⟨3601889,3878980⟩,
  ⟨3601828,3878924⟩,
  ⟨3601768,3878867⟩,
  ⟨3601707,3878811⟩,
  ⟨3601646,3878755⟩,
  ⟨3601586,3878699⟩,
  ⟨3601525,3878643⟩,
  ⟨3601465,3878587⟩,
  ⟨3601404,3878530⟩,
  ⟨3601343,3878474⟩,
  ⟨3601283,3878418⟩,
  ⟨3601222,3878362⟩
]

theorem screenA247400Block08640_08672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08640 screenA247400Boundary08672 screenA247400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8640 screenA247400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08672_08704 : List CellEndpoint := [
  ⟨3601162,3878306⟩,
  ⟨3601101,3878250⟩,
  ⟨3601041,3878194⟩,
  ⟨3600980,3878138⟩,
  ⟨3600919,3878081⟩,
  ⟨3600859,3878025⟩,
  ⟨3600798,3877969⟩,
  ⟨3600738,3877913⟩,
  ⟨3600677,3877857⟩,
  ⟨3600617,3877801⟩,
  ⟨3600556,3877745⟩,
  ⟨3600496,3877689⟩,
  ⟨3600435,3877633⟩,
  ⟨3600375,3877577⟩,
  ⟨3600314,3877521⟩,
  ⟨3600254,3877465⟩,
  ⟨3600193,3877409⟩,
  ⟨3600133,3877353⟩,
  ⟨3600072,3877297⟩,
  ⟨3600012,3877241⟩,
  ⟨3599951,3877185⟩,
  ⟨3599891,3877129⟩,
  ⟨3599831,3877073⟩,
  ⟨3599770,3877017⟩,
  ⟨3599710,3876961⟩,
  ⟨3599649,3876905⟩,
  ⟨3599589,3876849⟩,
  ⟨3599528,3876793⟩,
  ⟨3599468,3876737⟩,
  ⟨3599408,3876681⟩,
  ⟨3599347,3876625⟩,
  ⟨3599287,3876569⟩
]

theorem screenA247400Block08672_08704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08672 screenA247400Boundary08704 screenA247400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8672 screenA247400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08192_08256 : List CellEndpoint := screenA247400Rows08192_08224++screenA247400Rows08224_08256
theorem screenA247400Block08192_08256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary08256 screenA247400Rows08192_08256 :=
  screenA247400Block08192_08224.append screenA247400Block08224_08256

def screenA247400Rows08256_08320 : List CellEndpoint := screenA247400Rows08256_08288++screenA247400Rows08288_08320
theorem screenA247400Block08256_08320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08256 screenA247400Boundary08320 screenA247400Rows08256_08320 :=
  screenA247400Block08256_08288.append screenA247400Block08288_08320

def screenA247400Rows08192_08320 : List CellEndpoint := screenA247400Rows08192_08256++screenA247400Rows08256_08320
theorem screenA247400Block08192_08320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary08320 screenA247400Rows08192_08320 :=
  screenA247400Block08192_08256.append screenA247400Block08256_08320

def screenA247400Rows08320_08384 : List CellEndpoint := screenA247400Rows08320_08352++screenA247400Rows08352_08384
theorem screenA247400Block08320_08384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08320 screenA247400Boundary08384 screenA247400Rows08320_08384 :=
  screenA247400Block08320_08352.append screenA247400Block08352_08384

def screenA247400Rows08384_08448 : List CellEndpoint := screenA247400Rows08384_08416++screenA247400Rows08416_08448
theorem screenA247400Block08384_08448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08384 screenA247400Boundary08448 screenA247400Rows08384_08448 :=
  screenA247400Block08384_08416.append screenA247400Block08416_08448

def screenA247400Rows08320_08448 : List CellEndpoint := screenA247400Rows08320_08384++screenA247400Rows08384_08448
theorem screenA247400Block08320_08448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08320 screenA247400Boundary08448 screenA247400Rows08320_08448 :=
  screenA247400Block08320_08384.append screenA247400Block08384_08448

def screenA247400Rows08192_08448 : List CellEndpoint := screenA247400Rows08192_08320++screenA247400Rows08320_08448
theorem screenA247400Block08192_08448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary08448 screenA247400Rows08192_08448 :=
  screenA247400Block08192_08320.append screenA247400Block08320_08448

def screenA247400Rows08448_08512 : List CellEndpoint := screenA247400Rows08448_08480++screenA247400Rows08480_08512
theorem screenA247400Block08448_08512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08448 screenA247400Boundary08512 screenA247400Rows08448_08512 :=
  screenA247400Block08448_08480.append screenA247400Block08480_08512

def screenA247400Rows08512_08576 : List CellEndpoint := screenA247400Rows08512_08544++screenA247400Rows08544_08576
theorem screenA247400Block08512_08576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08512 screenA247400Boundary08576 screenA247400Rows08512_08576 :=
  screenA247400Block08512_08544.append screenA247400Block08544_08576

def screenA247400Rows08448_08576 : List CellEndpoint := screenA247400Rows08448_08512++screenA247400Rows08512_08576
theorem screenA247400Block08448_08576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08448 screenA247400Boundary08576 screenA247400Rows08448_08576 :=
  screenA247400Block08448_08512.append screenA247400Block08512_08576

def screenA247400Rows08576_08640 : List CellEndpoint := screenA247400Rows08576_08608++screenA247400Rows08608_08640
theorem screenA247400Block08576_08640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08576 screenA247400Boundary08640 screenA247400Rows08576_08640 :=
  screenA247400Block08576_08608.append screenA247400Block08608_08640

def screenA247400Rows08640_08704 : List CellEndpoint := screenA247400Rows08640_08672++screenA247400Rows08672_08704
theorem screenA247400Block08640_08704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08640 screenA247400Boundary08704 screenA247400Rows08640_08704 :=
  screenA247400Block08640_08672.append screenA247400Block08672_08704

def screenA247400Rows08576_08704 : List CellEndpoint := screenA247400Rows08576_08640++screenA247400Rows08640_08704
theorem screenA247400Block08576_08704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08576 screenA247400Boundary08704 screenA247400Rows08576_08704 :=
  screenA247400Block08576_08640.append screenA247400Block08640_08704

def screenA247400Rows08448_08704 : List CellEndpoint := screenA247400Rows08448_08576++screenA247400Rows08576_08704
theorem screenA247400Block08448_08704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08448 screenA247400Boundary08704 screenA247400Rows08448_08704 :=
  screenA247400Block08448_08576.append screenA247400Block08576_08704

def screenA247400Rows08192_08704 : List CellEndpoint := screenA247400Rows08192_08448++screenA247400Rows08448_08704
theorem screenA247400Block08192_08704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary08704 screenA247400Rows08192_08704 :=
  screenA247400Block08192_08448.append screenA247400Block08448_08704

end V8.RealModel.ScreenGrid
