import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows10240_10272 : List CellEndpoint := [
  ⟨3636906,3912595⟩,
  ⟨3636855,3912548⟩,
  ⟨3636804,3912501⟩,
  ⟨3636752,3912454⟩,
  ⟨3636701,3912406⟩,
  ⟨3636650,3912359⟩,
  ⟨3636599,3912312⟩,
  ⟨3636548,3912265⟩,
  ⟨3636497,3912218⟩,
  ⟨3636445,3912171⟩,
  ⟨3636394,3912124⟩,
  ⟨3636343,3912077⟩,
  ⟨3636292,3912029⟩,
  ⟨3636241,3911982⟩,
  ⟨3636190,3911935⟩,
  ⟨3636139,3911888⟩,
  ⟨3636088,3911841⟩,
  ⟨3636036,3911794⟩,
  ⟨3635985,3911747⟩,
  ⟨3635934,3911700⟩,
  ⟨3635883,3911653⟩,
  ⟨3635832,3911606⟩,
  ⟨3635781,3911559⟩,
  ⟨3635730,3911512⟩,
  ⟨3635679,3911465⟩,
  ⟨3635628,3911417⟩,
  ⟨3635577,3911370⟩,
  ⟨3635525,3911323⟩,
  ⟨3635474,3911276⟩,
  ⟨3635423,3911229⟩,
  ⟨3635372,3911182⟩,
  ⟨3635321,3911135⟩
]

theorem screenA387000Block10240_10272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary10272 screenA387000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10240 screenA387000Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10272_10304 : List CellEndpoint := [
  ⟨3635270,3911088⟩,
  ⟨3635219,3911041⟩,
  ⟨3635168,3910994⟩,
  ⟨3635117,3910947⟩,
  ⟨3635066,3910900⟩,
  ⟨3635015,3910853⟩,
  ⟨3634964,3910806⟩,
  ⟨3634913,3910759⟩,
  ⟨3634862,3910712⟩,
  ⟨3634811,3910665⟩,
  ⟨3634760,3910618⟩,
  ⟨3634709,3910571⟩,
  ⟨3634658,3910524⟩,
  ⟨3634607,3910477⟩,
  ⟨3634556,3910430⟩,
  ⟨3634505,3910383⟩,
  ⟨3634454,3910336⟩,
  ⟨3634403,3910289⟩,
  ⟨3634352,3910243⟩,
  ⟨3634301,3910196⟩,
  ⟨3634250,3910149⟩,
  ⟨3634199,3910102⟩,
  ⟨3634148,3910055⟩,
  ⟨3634097,3910008⟩,
  ⟨3634046,3909961⟩,
  ⟨3633995,3909914⟩,
  ⟨3633944,3909867⟩,
  ⟨3633893,3909820⟩,
  ⟨3633842,3909773⟩,
  ⟨3633791,3909726⟩,
  ⟨3633740,3909679⟩,
  ⟨3633690,3909633⟩
]

theorem screenA387000Block10272_10304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10272 screenA387000Boundary10304 screenA387000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10272 screenA387000Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10304_10336 : List CellEndpoint := [
  ⟨3633639,3909586⟩,
  ⟨3633588,3909539⟩,
  ⟨3633537,3909492⟩,
  ⟨3633486,3909445⟩,
  ⟨3633435,3909398⟩,
  ⟨3633384,3909351⟩,
  ⟨3633333,3909304⟩,
  ⟨3633282,3909258⟩,
  ⟨3633231,3909211⟩,
  ⟨3633181,3909164⟩,
  ⟨3633130,3909117⟩,
  ⟨3633079,3909070⟩,
  ⟨3633028,3909023⟩,
  ⟨3632977,3908976⟩,
  ⟨3632926,3908930⟩,
  ⟨3632875,3908883⟩,
  ⟨3632824,3908836⟩,
  ⟨3632774,3908789⟩,
  ⟨3632723,3908742⟩,
  ⟨3632672,3908695⟩,
  ⟨3632621,3908649⟩,
  ⟨3632570,3908602⟩,
  ⟨3632519,3908555⟩,
  ⟨3632469,3908508⟩,
  ⟨3632418,3908461⟩,
  ⟨3632367,3908415⟩,
  ⟨3632316,3908368⟩,
  ⟨3632265,3908321⟩,
  ⟨3632215,3908274⟩,
  ⟨3632164,3908228⟩,
  ⟨3632113,3908181⟩,
  ⟨3632062,3908134⟩
]

theorem screenA387000Block10304_10336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10304 screenA387000Boundary10336 screenA387000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10304 screenA387000Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10336_10368 : List CellEndpoint := [
  ⟨3632011,3908087⟩,
  ⟨3631961,3908041⟩,
  ⟨3631910,3907994⟩,
  ⟨3631859,3907947⟩,
  ⟨3631808,3907900⟩,
  ⟨3631757,3907854⟩,
  ⟨3631707,3907807⟩,
  ⟨3631656,3907760⟩,
  ⟨3631605,3907713⟩,
  ⟨3631554,3907667⟩,
  ⟨3631504,3907620⟩,
  ⟨3631453,3907573⟩,
  ⟨3631402,3907526⟩,
  ⟨3631351,3907480⟩,
  ⟨3631301,3907433⟩,
  ⟨3631250,3907386⟩,
  ⟨3631199,3907340⟩,
  ⟨3631148,3907293⟩,
  ⟨3631098,3907246⟩,
  ⟨3631047,3907200⟩,
  ⟨3630996,3907153⟩,
  ⟨3630945,3907106⟩,
  ⟨3630895,3907060⟩,
  ⟨3630844,3907013⟩,
  ⟨3630793,3906966⟩,
  ⟨3630743,3906920⟩,
  ⟨3630692,3906873⟩,
  ⟨3630641,3906826⟩,
  ⟨3630591,3906780⟩,
  ⟨3630540,3906733⟩,
  ⟨3630489,3906686⟩,
  ⟨3630439,3906640⟩
]

theorem screenA387000Block10336_10368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10336 screenA387000Boundary10368 screenA387000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10336 screenA387000Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10368_10400 : List CellEndpoint := [
  ⟨3630388,3906593⟩,
  ⟨3630337,3906546⟩,
  ⟨3630287,3906500⟩,
  ⟨3630236,3906453⟩,
  ⟨3630185,3906406⟩,
  ⟨3630135,3906360⟩,
  ⟨3630084,3906313⟩,
  ⟨3630033,3906267⟩,
  ⟨3629983,3906220⟩,
  ⟨3629932,3906173⟩,
  ⟨3629881,3906127⟩,
  ⟨3629831,3906080⟩,
  ⟨3629780,3906034⟩,
  ⟨3629730,3905987⟩,
  ⟨3629679,3905941⟩,
  ⟨3629628,3905894⟩,
  ⟨3629578,3905847⟩,
  ⟨3629527,3905801⟩,
  ⟨3629477,3905754⟩,
  ⟨3629426,3905708⟩,
  ⟨3629375,3905661⟩,
  ⟨3629325,3905615⟩,
  ⟨3629274,3905568⟩,
  ⟨3629224,3905521⟩,
  ⟨3629173,3905475⟩,
  ⟨3629122,3905428⟩,
  ⟨3629072,3905382⟩,
  ⟨3629021,3905335⟩,
  ⟨3628971,3905289⟩,
  ⟨3628920,3905242⟩,
  ⟨3628870,3905196⟩,
  ⟨3628819,3905149⟩
]

theorem screenA387000Block10368_10400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10368 screenA387000Boundary10400 screenA387000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10368 screenA387000Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10400_10432 : List CellEndpoint := [
  ⟨3628768,3905103⟩,
  ⟨3628718,3905056⟩,
  ⟨3628667,3905010⟩,
  ⟨3628617,3904963⟩,
  ⟨3628566,3904917⟩,
  ⟨3628516,3904870⟩,
  ⟨3628465,3904824⟩,
  ⟨3628415,3904777⟩,
  ⟨3628364,3904731⟩,
  ⟨3628314,3904684⟩,
  ⟨3628263,3904638⟩,
  ⟨3628213,3904591⟩,
  ⟨3628162,3904545⟩,
  ⟨3628112,3904499⟩,
  ⟨3628061,3904452⟩,
  ⟨3628011,3904406⟩,
  ⟨3627960,3904359⟩,
  ⟨3627910,3904313⟩,
  ⟨3627859,3904266⟩,
  ⟨3627809,3904220⟩,
  ⟨3627758,3904173⟩,
  ⟨3627708,3904127⟩,
  ⟨3627658,3904081⟩,
  ⟨3627607,3904034⟩,
  ⟨3627557,3903988⟩,
  ⟨3627506,3903941⟩,
  ⟨3627456,3903895⟩,
  ⟨3627405,3903849⟩,
  ⟨3627355,3903802⟩,
  ⟨3627304,3903756⟩,
  ⟨3627254,3903709⟩,
  ⟨3627204,3903663⟩
]

theorem screenA387000Block10400_10432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10400 screenA387000Boundary10432 screenA387000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10400 screenA387000Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10432_10464 : List CellEndpoint := [
  ⟨3627153,3903617⟩,
  ⟨3627103,3903570⟩,
  ⟨3627052,3903524⟩,
  ⟨3627002,3903478⟩,
  ⟨3626952,3903431⟩,
  ⟨3626901,3903385⟩,
  ⟨3626851,3903338⟩,
  ⟨3626800,3903292⟩,
  ⟨3626750,3903246⟩,
  ⟨3626700,3903199⟩,
  ⟨3626649,3903153⟩,
  ⟨3626599,3903107⟩,
  ⟨3626548,3903060⟩,
  ⟨3626498,3903014⟩,
  ⟨3626448,3902968⟩,
  ⟨3626397,3902921⟩,
  ⟨3626347,3902875⟩,
  ⟨3626297,3902829⟩,
  ⟨3626246,3902782⟩,
  ⟨3626196,3902736⟩,
  ⟨3626146,3902690⟩,
  ⟨3626095,3902644⟩,
  ⟨3626045,3902597⟩,
  ⟨3625995,3902551⟩,
  ⟨3625944,3902505⟩,
  ⟨3625894,3902458⟩,
  ⟨3625844,3902412⟩,
  ⟨3625793,3902366⟩,
  ⟨3625743,3902320⟩,
  ⟨3625693,3902273⟩,
  ⟨3625643,3902227⟩,
  ⟨3625592,3902181⟩
]

theorem screenA387000Block10432_10464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10432 screenA387000Boundary10464 screenA387000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10432 screenA387000Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10464_10496 : List CellEndpoint := [
  ⟨3625542,3902135⟩,
  ⟨3625492,3902088⟩,
  ⟨3625441,3902042⟩,
  ⟨3625391,3901996⟩,
  ⟨3625341,3901950⟩,
  ⟨3625291,3901903⟩,
  ⟨3625240,3901857⟩,
  ⟨3625190,3901811⟩,
  ⟨3625140,3901765⟩,
  ⟨3625089,3901718⟩,
  ⟨3625039,3901672⟩,
  ⟨3624989,3901626⟩,
  ⟨3624939,3901580⟩,
  ⟨3624889,3901534⟩,
  ⟨3624838,3901487⟩,
  ⟨3624788,3901441⟩,
  ⟨3624738,3901395⟩,
  ⟨3624688,3901349⟩,
  ⟨3624637,3901303⟩,
  ⟨3624587,3901257⟩,
  ⟨3624537,3901210⟩,
  ⟨3624487,3901164⟩,
  ⟨3624436,3901118⟩,
  ⟨3624386,3901072⟩,
  ⟨3624336,3901026⟩,
  ⟨3624286,3900980⟩,
  ⟨3624236,3900933⟩,
  ⟨3624185,3900887⟩,
  ⟨3624135,3900841⟩,
  ⟨3624085,3900795⟩,
  ⟨3624035,3900749⟩,
  ⟨3623985,3900703⟩
]

theorem screenA387000Block10464_10496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10464 screenA387000Boundary10496 screenA387000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10464 screenA387000Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10496_10528 : List CellEndpoint := [
  ⟨3623935,3900657⟩,
  ⟨3623884,3900610⟩,
  ⟨3623834,3900564⟩,
  ⟨3623784,3900518⟩,
  ⟨3623734,3900472⟩,
  ⟨3623684,3900426⟩,
  ⟨3623634,3900380⟩,
  ⟨3623584,3900334⟩,
  ⟨3623533,3900288⟩,
  ⟨3623483,3900242⟩,
  ⟨3623433,3900195⟩,
  ⟨3623383,3900149⟩,
  ⟨3623333,3900103⟩,
  ⟨3623283,3900057⟩,
  ⟨3623233,3900011⟩,
  ⟨3623183,3899965⟩,
  ⟨3623132,3899919⟩,
  ⟨3623082,3899873⟩,
  ⟨3623032,3899827⟩,
  ⟨3622982,3899781⟩,
  ⟨3622932,3899735⟩,
  ⟨3622882,3899689⟩,
  ⟨3622832,3899643⟩,
  ⟨3622782,3899597⟩,
  ⟨3622732,3899551⟩,
  ⟨3622682,3899505⟩,
  ⟨3622632,3899459⟩,
  ⟨3622582,3899413⟩,
  ⟨3622531,3899367⟩,
  ⟨3622481,3899320⟩,
  ⟨3622431,3899274⟩,
  ⟨3622381,3899228⟩
]

theorem screenA387000Block10496_10528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10496 screenA387000Boundary10528 screenA387000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10496 screenA387000Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10528_10560 : List CellEndpoint := [
  ⟨3622331,3899182⟩,
  ⟨3622281,3899136⟩,
  ⟨3622231,3899090⟩,
  ⟨3622181,3899044⟩,
  ⟨3622131,3898998⟩,
  ⟨3622081,3898953⟩,
  ⟨3622031,3898907⟩,
  ⟨3621981,3898861⟩,
  ⟨3621931,3898815⟩,
  ⟨3621881,3898769⟩,
  ⟨3621831,3898723⟩,
  ⟨3621781,3898677⟩,
  ⟨3621731,3898631⟩,
  ⟨3621681,3898585⟩,
  ⟨3621631,3898539⟩,
  ⟨3621581,3898493⟩,
  ⟨3621531,3898447⟩,
  ⟨3621481,3898401⟩,
  ⟨3621431,3898355⟩,
  ⟨3621381,3898309⟩,
  ⟨3621331,3898263⟩,
  ⟨3621281,3898217⟩,
  ⟨3621231,3898171⟩,
  ⟨3621181,3898125⟩,
  ⟨3621131,3898080⟩,
  ⟨3621081,3898034⟩,
  ⟨3621031,3897988⟩,
  ⟨3620981,3897942⟩,
  ⟨3620931,3897896⟩,
  ⟨3620881,3897850⟩,
  ⟨3620832,3897804⟩,
  ⟨3620782,3897758⟩
]

theorem screenA387000Block10528_10560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10528 screenA387000Boundary10560 screenA387000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10528 screenA387000Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10560_10592 : List CellEndpoint := [
  ⟨3620732,3897712⟩,
  ⟨3620682,3897667⟩,
  ⟨3620632,3897621⟩,
  ⟨3620582,3897575⟩,
  ⟨3620532,3897529⟩,
  ⟨3620482,3897483⟩,
  ⟨3620432,3897437⟩,
  ⟨3620382,3897391⟩,
  ⟨3620332,3897345⟩,
  ⟨3620283,3897300⟩,
  ⟨3620233,3897254⟩,
  ⟨3620183,3897208⟩,
  ⟨3620133,3897162⟩,
  ⟨3620083,3897116⟩,
  ⟨3620033,3897070⟩,
  ⟨3619983,3897025⟩,
  ⟨3619933,3896979⟩,
  ⟨3619884,3896933⟩,
  ⟨3619834,3896887⟩,
  ⟨3619784,3896841⟩,
  ⟨3619734,3896796⟩,
  ⟨3619684,3896750⟩,
  ⟨3619634,3896704⟩,
  ⟨3619584,3896658⟩,
  ⟨3619535,3896612⟩,
  ⟨3619485,3896567⟩,
  ⟨3619435,3896521⟩,
  ⟨3619385,3896475⟩,
  ⟨3619335,3896429⟩,
  ⟨3619286,3896384⟩,
  ⟨3619236,3896338⟩,
  ⟨3619186,3896292⟩
]

theorem screenA387000Block10560_10592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10560 screenA387000Boundary10592 screenA387000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10560 screenA387000Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10592_10624 : List CellEndpoint := [
  ⟨3619136,3896246⟩,
  ⟨3619086,3896201⟩,
  ⟨3619037,3896155⟩,
  ⟨3618987,3896109⟩,
  ⟨3618937,3896063⟩,
  ⟨3618887,3896018⟩,
  ⟨3618837,3895972⟩,
  ⟨3618788,3895926⟩,
  ⟨3618738,3895880⟩,
  ⟨3618688,3895835⟩,
  ⟨3618638,3895789⟩,
  ⟨3618589,3895743⟩,
  ⟨3618539,3895697⟩,
  ⟨3618489,3895652⟩,
  ⟨3618439,3895606⟩,
  ⟨3618390,3895560⟩,
  ⟨3618340,3895515⟩,
  ⟨3618290,3895469⟩,
  ⟨3618240,3895423⟩,
  ⟨3618191,3895378⟩,
  ⟨3618141,3895332⟩,
  ⟨3618091,3895286⟩,
  ⟨3618042,3895241⟩,
  ⟨3617992,3895195⟩,
  ⟨3617942,3895149⟩,
  ⟨3617892,3895104⟩,
  ⟨3617843,3895058⟩,
  ⟨3617793,3895012⟩,
  ⟨3617743,3894967⟩,
  ⟨3617694,3894921⟩,
  ⟨3617644,3894875⟩,
  ⟨3617594,3894830⟩
]

theorem screenA387000Block10592_10624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10592 screenA387000Boundary10624 screenA387000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10592 screenA387000Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10624_10656 : List CellEndpoint := [
  ⟨3617545,3894784⟩,
  ⟨3617495,3894738⟩,
  ⟨3617445,3894693⟩,
  ⟨3617396,3894647⟩,
  ⟨3617346,3894602⟩,
  ⟨3617296,3894556⟩,
  ⟨3617247,3894510⟩,
  ⟨3617197,3894465⟩,
  ⟨3617147,3894419⟩,
  ⟨3617098,3894374⟩,
  ⟨3617048,3894328⟩,
  ⟨3616998,3894282⟩,
  ⟨3616949,3894237⟩,
  ⟨3616899,3894191⟩,
  ⟨3616849,3894146⟩,
  ⟨3616800,3894100⟩,
  ⟨3616750,3894054⟩,
  ⟨3616701,3894009⟩,
  ⟨3616651,3893963⟩,
  ⟨3616601,3893918⟩,
  ⟨3616552,3893872⟩,
  ⟨3616502,3893827⟩,
  ⟨3616452,3893781⟩,
  ⟨3616403,3893736⟩,
  ⟨3616353,3893690⟩,
  ⟨3616304,3893644⟩,
  ⟨3616254,3893599⟩,
  ⟨3616205,3893553⟩,
  ⟨3616155,3893508⟩,
  ⟨3616105,3893462⟩,
  ⟨3616056,3893417⟩,
  ⟨3616006,3893371⟩
]

theorem screenA387000Block10624_10656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10624 screenA387000Boundary10656 screenA387000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10624 screenA387000Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10656_10688 : List CellEndpoint := [
  ⟨3615957,3893326⟩,
  ⟨3615907,3893280⟩,
  ⟨3615858,3893235⟩,
  ⟨3615808,3893189⟩,
  ⟨3615758,3893144⟩,
  ⟨3615709,3893098⟩,
  ⟨3615659,3893053⟩,
  ⟨3615610,3893007⟩,
  ⟨3615560,3892962⟩,
  ⟨3615511,3892916⟩,
  ⟨3615461,3892871⟩,
  ⟨3615412,3892825⟩,
  ⟨3615362,3892780⟩,
  ⟨3615313,3892734⟩,
  ⟨3615263,3892689⟩,
  ⟨3615214,3892644⟩,
  ⟨3615164,3892598⟩,
  ⟨3615115,3892553⟩,
  ⟨3615065,3892507⟩,
  ⟨3615016,3892462⟩,
  ⟨3614966,3892416⟩,
  ⟨3614917,3892371⟩,
  ⟨3614867,3892325⟩,
  ⟨3614818,3892280⟩,
  ⟨3614768,3892235⟩,
  ⟨3614719,3892189⟩,
  ⟨3614669,3892144⟩,
  ⟨3614620,3892098⟩,
  ⟨3614570,3892053⟩,
  ⟨3614521,3892008⟩,
  ⟨3614472,3891962⟩,
  ⟨3614422,3891917⟩
]

theorem screenA387000Block10656_10688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10656 screenA387000Boundary10688 screenA387000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10656 screenA387000Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10688_10720 : List CellEndpoint := [
  ⟨3614373,3891871⟩,
  ⟨3614323,3891826⟩,
  ⟨3614274,3891781⟩,
  ⟨3614224,3891735⟩,
  ⟨3614175,3891690⟩,
  ⟨3614126,3891644⟩,
  ⟨3614076,3891599⟩,
  ⟨3614027,3891554⟩,
  ⟨3613977,3891508⟩,
  ⟨3613928,3891463⟩,
  ⟨3613878,3891418⟩,
  ⟨3613829,3891372⟩,
  ⟨3613780,3891327⟩,
  ⟨3613730,3891282⟩,
  ⟨3613681,3891236⟩,
  ⟨3613631,3891191⟩,
  ⟨3613582,3891146⟩,
  ⟨3613533,3891100⟩,
  ⟨3613483,3891055⟩,
  ⟨3613434,3891010⟩,
  ⟨3613385,3890964⟩,
  ⟨3613335,3890919⟩,
  ⟨3613286,3890874⟩,
  ⟨3613237,3890828⟩,
  ⟨3613187,3890783⟩,
  ⟨3613138,3890738⟩,
  ⟨3613088,3890692⟩,
  ⟨3613039,3890647⟩,
  ⟨3612990,3890602⟩,
  ⟨3612940,3890557⟩,
  ⟨3612891,3890511⟩,
  ⟨3612842,3890466⟩
]

theorem screenA387000Block10688_10720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10688 screenA387000Boundary10720 screenA387000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10688 screenA387000Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10720_10752 : List CellEndpoint := [
  ⟨3612792,3890421⟩,
  ⟨3612743,3890376⟩,
  ⟨3612694,3890330⟩,
  ⟨3612645,3890285⟩,
  ⟨3612595,3890240⟩,
  ⟨3612546,3890194⟩,
  ⟨3612497,3890149⟩,
  ⟨3612447,3890104⟩,
  ⟨3612398,3890059⟩,
  ⟨3612349,3890014⟩,
  ⟨3612299,3889968⟩,
  ⟨3612250,3889923⟩,
  ⟨3612201,3889878⟩,
  ⟨3612152,3889833⟩,
  ⟨3612102,3889787⟩,
  ⟨3612053,3889742⟩,
  ⟨3612004,3889697⟩,
  ⟨3611955,3889652⟩,
  ⟨3611905,3889607⟩,
  ⟨3611856,3889561⟩,
  ⟨3611807,3889516⟩,
  ⟨3611758,3889471⟩,
  ⟨3611708,3889426⟩,
  ⟨3611659,3889381⟩,
  ⟨3611610,3889335⟩,
  ⟨3611561,3889290⟩,
  ⟨3611512,3889245⟩,
  ⟨3611462,3889200⟩,
  ⟨3611413,3889155⟩,
  ⟨3611364,3889110⟩,
  ⟨3611315,3889064⟩,
  ⟨3611265,3889019⟩
]

theorem screenA387000Block10720_10752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10720 screenA387000Boundary10752 screenA387000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10720 screenA387000Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10240_10304 : List CellEndpoint := screenA387000Rows10240_10272++screenA387000Rows10272_10304
theorem screenA387000Block10240_10304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary10304 screenA387000Rows10240_10304 :=
  screenA387000Block10240_10272.append screenA387000Block10272_10304

def screenA387000Rows10304_10368 : List CellEndpoint := screenA387000Rows10304_10336++screenA387000Rows10336_10368
theorem screenA387000Block10304_10368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10304 screenA387000Boundary10368 screenA387000Rows10304_10368 :=
  screenA387000Block10304_10336.append screenA387000Block10336_10368

def screenA387000Rows10240_10368 : List CellEndpoint := screenA387000Rows10240_10304++screenA387000Rows10304_10368
theorem screenA387000Block10240_10368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary10368 screenA387000Rows10240_10368 :=
  screenA387000Block10240_10304.append screenA387000Block10304_10368

def screenA387000Rows10368_10432 : List CellEndpoint := screenA387000Rows10368_10400++screenA387000Rows10400_10432
theorem screenA387000Block10368_10432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10368 screenA387000Boundary10432 screenA387000Rows10368_10432 :=
  screenA387000Block10368_10400.append screenA387000Block10400_10432

def screenA387000Rows10432_10496 : List CellEndpoint := screenA387000Rows10432_10464++screenA387000Rows10464_10496
theorem screenA387000Block10432_10496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10432 screenA387000Boundary10496 screenA387000Rows10432_10496 :=
  screenA387000Block10432_10464.append screenA387000Block10464_10496

def screenA387000Rows10368_10496 : List CellEndpoint := screenA387000Rows10368_10432++screenA387000Rows10432_10496
theorem screenA387000Block10368_10496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10368 screenA387000Boundary10496 screenA387000Rows10368_10496 :=
  screenA387000Block10368_10432.append screenA387000Block10432_10496

def screenA387000Rows10240_10496 : List CellEndpoint := screenA387000Rows10240_10368++screenA387000Rows10368_10496
theorem screenA387000Block10240_10496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary10496 screenA387000Rows10240_10496 :=
  screenA387000Block10240_10368.append screenA387000Block10368_10496

def screenA387000Rows10496_10560 : List CellEndpoint := screenA387000Rows10496_10528++screenA387000Rows10528_10560
theorem screenA387000Block10496_10560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10496 screenA387000Boundary10560 screenA387000Rows10496_10560 :=
  screenA387000Block10496_10528.append screenA387000Block10528_10560

def screenA387000Rows10560_10624 : List CellEndpoint := screenA387000Rows10560_10592++screenA387000Rows10592_10624
theorem screenA387000Block10560_10624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10560 screenA387000Boundary10624 screenA387000Rows10560_10624 :=
  screenA387000Block10560_10592.append screenA387000Block10592_10624

def screenA387000Rows10496_10624 : List CellEndpoint := screenA387000Rows10496_10560++screenA387000Rows10560_10624
theorem screenA387000Block10496_10624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10496 screenA387000Boundary10624 screenA387000Rows10496_10624 :=
  screenA387000Block10496_10560.append screenA387000Block10560_10624

def screenA387000Rows10624_10688 : List CellEndpoint := screenA387000Rows10624_10656++screenA387000Rows10656_10688
theorem screenA387000Block10624_10688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10624 screenA387000Boundary10688 screenA387000Rows10624_10688 :=
  screenA387000Block10624_10656.append screenA387000Block10656_10688

def screenA387000Rows10688_10752 : List CellEndpoint := screenA387000Rows10688_10720++screenA387000Rows10720_10752
theorem screenA387000Block10688_10752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10688 screenA387000Boundary10752 screenA387000Rows10688_10752 :=
  screenA387000Block10688_10720.append screenA387000Block10720_10752

def screenA387000Rows10624_10752 : List CellEndpoint := screenA387000Rows10624_10688++screenA387000Rows10688_10752
theorem screenA387000Block10624_10752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10624 screenA387000Boundary10752 screenA387000Rows10624_10752 :=
  screenA387000Block10624_10688.append screenA387000Block10688_10752

def screenA387000Rows10496_10752 : List CellEndpoint := screenA387000Rows10496_10624++screenA387000Rows10624_10752
theorem screenA387000Block10496_10752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10496 screenA387000Boundary10752 screenA387000Rows10496_10752 :=
  screenA387000Block10496_10624.append screenA387000Block10624_10752

def screenA387000Rows10240_10752 : List CellEndpoint := screenA387000Rows10240_10496++screenA387000Rows10496_10752
theorem screenA387000Block10240_10752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary10752 screenA387000Rows10240_10752 :=
  screenA387000Block10240_10496.append screenA387000Block10496_10752

end V8.RealModel.ScreenGrid
