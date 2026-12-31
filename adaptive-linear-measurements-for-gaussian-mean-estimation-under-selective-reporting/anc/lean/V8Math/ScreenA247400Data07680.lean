import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows07680_07712 : List CellEndpoint := [
  ⟨3664316,3937025⟩,
  ⟨3664249,3936963⟩,
  ⟨3664182,3936900⟩,
  ⟨3664115,3936838⟩,
  ⟨3664048,3936775⟩,
  ⟨3663981,3936713⟩,
  ⟨3663914,3936650⟩,
  ⟨3663847,3936588⟩,
  ⟨3663780,3936525⟩,
  ⟨3663713,3936463⟩,
  ⟨3663646,3936400⟩,
  ⟨3663579,3936338⟩,
  ⟨3663512,3936275⟩,
  ⟨3663445,3936213⟩,
  ⟨3663378,3936151⟩,
  ⟨3663311,3936088⟩,
  ⟨3663244,3936026⟩,
  ⟨3663177,3935963⟩,
  ⟨3663111,3935901⟩,
  ⟨3663044,3935839⟩,
  ⟨3662977,3935776⟩,
  ⟨3662910,3935714⟩,
  ⟨3662843,3935651⟩,
  ⟨3662776,3935589⟩,
  ⟨3662709,3935527⟩,
  ⟨3662642,3935464⟩,
  ⟨3662576,3935402⟩,
  ⟨3662509,3935340⟩,
  ⟨3662442,3935277⟩,
  ⟨3662375,3935215⟩,
  ⟨3662308,3935153⟩,
  ⟨3662242,3935091⟩
]

theorem screenA247400Block07680_07712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07680 screenA247400Boundary07712 screenA247400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7680 screenA247400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07712_07744 : List CellEndpoint := [
  ⟨3662175,3935028⟩,
  ⟨3662108,3934966⟩,
  ⟨3662041,3934904⟩,
  ⟨3661974,3934841⟩,
  ⟨3661908,3934779⟩,
  ⟨3661841,3934717⟩,
  ⟨3661774,3934655⟩,
  ⟨3661707,3934592⟩,
  ⟨3661641,3934530⟩,
  ⟨3661574,3934468⟩,
  ⟨3661507,3934406⟩,
  ⟨3661440,3934344⟩,
  ⟨3661374,3934281⟩,
  ⟨3661307,3934219⟩,
  ⟨3661240,3934157⟩,
  ⟨3661174,3934095⟩,
  ⟨3661107,3934033⟩,
  ⟨3661040,3933970⟩,
  ⟨3660974,3933908⟩,
  ⟨3660907,3933846⟩,
  ⟨3660840,3933784⟩,
  ⟨3660774,3933722⟩,
  ⟨3660707,3933660⟩,
  ⟨3660640,3933598⟩,
  ⟨3660574,3933535⟩,
  ⟨3660507,3933473⟩,
  ⟨3660441,3933411⟩,
  ⟨3660374,3933349⟩,
  ⟨3660307,3933287⟩,
  ⟨3660241,3933225⟩,
  ⟨3660174,3933163⟩,
  ⟨3660108,3933101⟩
]

theorem screenA247400Block07712_07744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07712 screenA247400Boundary07744 screenA247400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7712 screenA247400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07744_07776 : List CellEndpoint := [
  ⟨3660041,3933039⟩,
  ⟨3659975,3932977⟩,
  ⟨3659908,3932915⟩,
  ⟨3659842,3932853⟩,
  ⟨3659775,3932791⟩,
  ⟨3659708,3932729⟩,
  ⟨3659642,3932667⟩,
  ⟨3659575,3932605⟩,
  ⟨3659509,3932543⟩,
  ⟨3659442,3932481⟩,
  ⟨3659376,3932419⟩,
  ⟨3659309,3932357⟩,
  ⟨3659243,3932295⟩,
  ⟨3659177,3932233⟩,
  ⟨3659110,3932171⟩,
  ⟨3659044,3932109⟩,
  ⟨3658977,3932047⟩,
  ⟨3658911,3931985⟩,
  ⟨3658844,3931923⟩,
  ⟨3658778,3931861⟩,
  ⟨3658711,3931799⟩,
  ⟨3658645,3931737⟩,
  ⟨3658579,3931675⟩,
  ⟨3658512,3931613⟩,
  ⟨3658446,3931551⟩,
  ⟨3658379,3931490⟩,
  ⟨3658313,3931428⟩,
  ⟨3658247,3931366⟩,
  ⟨3658180,3931304⟩,
  ⟨3658114,3931242⟩,
  ⟨3658048,3931180⟩,
  ⟨3657981,3931118⟩
]

theorem screenA247400Block07744_07776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07744 screenA247400Boundary07776 screenA247400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7744 screenA247400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07776_07808 : List CellEndpoint := [
  ⟨3657915,3931057⟩,
  ⟨3657849,3930995⟩,
  ⟨3657782,3930933⟩,
  ⟨3657716,3930871⟩,
  ⟨3657650,3930809⟩,
  ⟨3657583,3930748⟩,
  ⟨3657517,3930686⟩,
  ⟨3657451,3930624⟩,
  ⟨3657385,3930562⟩,
  ⟨3657318,3930500⟩,
  ⟨3657252,3930439⟩,
  ⟨3657186,3930377⟩,
  ⟨3657119,3930315⟩,
  ⟨3657053,3930253⟩,
  ⟨3656987,3930192⟩,
  ⟨3656921,3930130⟩,
  ⟨3656855,3930068⟩,
  ⟨3656788,3930007⟩,
  ⟨3656722,3929945⟩,
  ⟨3656656,3929883⟩,
  ⟨3656590,3929821⟩,
  ⟨3656524,3929760⟩,
  ⟨3656457,3929698⟩,
  ⟨3656391,3929636⟩,
  ⟨3656325,3929575⟩,
  ⟨3656259,3929513⟩,
  ⟨3656193,3929451⟩,
  ⟨3656127,3929390⟩,
  ⟨3656060,3929328⟩,
  ⟨3655994,3929267⟩,
  ⟨3655928,3929205⟩,
  ⟨3655862,3929143⟩
]

theorem screenA247400Block07776_07808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07776 screenA247400Boundary07808 screenA247400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7776 screenA247400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07808_07840 : List CellEndpoint := [
  ⟨3655796,3929082⟩,
  ⟨3655730,3929020⟩,
  ⟨3655664,3928959⟩,
  ⟨3655598,3928897⟩,
  ⟨3655532,3928835⟩,
  ⟨3655466,3928774⟩,
  ⟨3655400,3928712⟩,
  ⟨3655333,3928651⟩,
  ⟨3655267,3928589⟩,
  ⟨3655201,3928528⟩,
  ⟨3655135,3928466⟩,
  ⟨3655069,3928405⟩,
  ⟨3655003,3928343⟩,
  ⟨3654937,3928281⟩,
  ⟨3654871,3928220⟩,
  ⟨3654805,3928158⟩,
  ⟨3654739,3928097⟩,
  ⟨3654673,3928035⟩,
  ⟨3654607,3927974⟩,
  ⟨3654541,3927913⟩,
  ⟨3654475,3927851⟩,
  ⟨3654409,3927790⟩,
  ⟨3654344,3927728⟩,
  ⟨3654278,3927667⟩,
  ⟨3654212,3927605⟩,
  ⟨3654146,3927544⟩,
  ⟨3654080,3927482⟩,
  ⟨3654014,3927421⟩,
  ⟨3653948,3927360⟩,
  ⟨3653882,3927298⟩,
  ⟨3653816,3927237⟩,
  ⟨3653750,3927175⟩
]

theorem screenA247400Block07808_07840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07808 screenA247400Boundary07840 screenA247400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7808 screenA247400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07840_07872 : List CellEndpoint := [
  ⟨3653684,3927114⟩,
  ⟨3653619,3927053⟩,
  ⟨3653553,3926991⟩,
  ⟨3653487,3926930⟩,
  ⟨3653421,3926869⟩,
  ⟨3653355,3926807⟩,
  ⟨3653289,3926746⟩,
  ⟨3653224,3926685⟩,
  ⟨3653158,3926623⟩,
  ⟨3653092,3926562⟩,
  ⟨3653026,3926501⟩,
  ⟨3652960,3926439⟩,
  ⟨3652895,3926378⟩,
  ⟨3652829,3926317⟩,
  ⟨3652763,3926255⟩,
  ⟨3652697,3926194⟩,
  ⟨3652631,3926133⟩,
  ⟨3652566,3926072⟩,
  ⟨3652500,3926010⟩,
  ⟨3652434,3925949⟩,
  ⟨3652369,3925888⟩,
  ⟨3652303,3925827⟩,
  ⟨3652237,3925765⟩,
  ⟨3652171,3925704⟩,
  ⟨3652106,3925643⟩,
  ⟨3652040,3925582⟩,
  ⟨3651974,3925521⟩,
  ⟨3651909,3925459⟩,
  ⟨3651843,3925398⟩,
  ⟨3651777,3925337⟩,
  ⟨3651712,3925276⟩,
  ⟨3651646,3925215⟩
]

theorem screenA247400Block07840_07872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07840 screenA247400Boundary07872 screenA247400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7840 screenA247400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07872_07904 : List CellEndpoint := [
  ⟨3651580,3925153⟩,
  ⟨3651515,3925092⟩,
  ⟨3651449,3925031⟩,
  ⟨3651383,3924970⟩,
  ⟨3651318,3924909⟩,
  ⟨3651252,3924848⟩,
  ⟨3651186,3924787⟩,
  ⟨3651121,3924726⟩,
  ⟨3651055,3924664⟩,
  ⟨3650990,3924603⟩,
  ⟨3650924,3924542⟩,
  ⟨3650858,3924481⟩,
  ⟨3650793,3924420⟩,
  ⟨3650727,3924359⟩,
  ⟨3650662,3924298⟩,
  ⟨3650596,3924237⟩,
  ⟨3650531,3924176⟩,
  ⟨3650465,3924115⟩,
  ⟨3650400,3924054⟩,
  ⟨3650334,3923993⟩,
  ⟨3650269,3923932⟩,
  ⟨3650203,3923871⟩,
  ⟨3650138,3923810⟩,
  ⟨3650072,3923749⟩,
  ⟨3650007,3923688⟩,
  ⟨3649941,3923627⟩,
  ⟨3649876,3923566⟩,
  ⟨3649810,3923505⟩,
  ⟨3649745,3923444⟩,
  ⟨3649679,3923383⟩,
  ⟨3649614,3923322⟩,
  ⟨3649548,3923261⟩
]

theorem screenA247400Block07872_07904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07872 screenA247400Boundary07904 screenA247400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7872 screenA247400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07904_07936 : List CellEndpoint := [
  ⟨3649483,3923200⟩,
  ⟨3649418,3923139⟩,
  ⟨3649352,3923078⟩,
  ⟨3649287,3923017⟩,
  ⟨3649221,3922956⟩,
  ⟨3649156,3922895⟩,
  ⟨3649091,3922834⟩,
  ⟨3649025,3922774⟩,
  ⟨3648960,3922713⟩,
  ⟨3648894,3922652⟩,
  ⟨3648829,3922591⟩,
  ⟨3648764,3922530⟩,
  ⟨3648698,3922469⟩,
  ⟨3648633,3922408⟩,
  ⟨3648568,3922348⟩,
  ⟨3648502,3922287⟩,
  ⟨3648437,3922226⟩,
  ⟨3648372,3922165⟩,
  ⟨3648306,3922104⟩,
  ⟨3648241,3922043⟩,
  ⟨3648176,3921983⟩,
  ⟨3648111,3921922⟩,
  ⟨3648045,3921861⟩,
  ⟨3647980,3921800⟩,
  ⟨3647915,3921739⟩,
  ⟨3647850,3921679⟩,
  ⟨3647784,3921618⟩,
  ⟨3647719,3921557⟩,
  ⟨3647654,3921496⟩,
  ⟨3647589,3921436⟩,
  ⟨3647523,3921375⟩,
  ⟨3647458,3921314⟩
]

theorem screenA247400Block07904_07936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07904 screenA247400Boundary07936 screenA247400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7904 screenA247400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07936_07968 : List CellEndpoint := [
  ⟨3647393,3921253⟩,
  ⟨3647328,3921193⟩,
  ⟨3647263,3921132⟩,
  ⟨3647197,3921071⟩,
  ⟨3647132,3921011⟩,
  ⟨3647067,3920950⟩,
  ⟨3647002,3920889⟩,
  ⟨3646937,3920829⟩,
  ⟨3646872,3920768⟩,
  ⟨3646806,3920707⟩,
  ⟨3646741,3920647⟩,
  ⟨3646676,3920586⟩,
  ⟨3646611,3920525⟩,
  ⟨3646546,3920465⟩,
  ⟨3646481,3920404⟩,
  ⟨3646416,3920343⟩,
  ⟨3646351,3920283⟩,
  ⟨3646286,3920222⟩,
  ⟨3646220,3920162⟩,
  ⟨3646155,3920101⟩,
  ⟨3646090,3920040⟩,
  ⟨3646025,3919980⟩,
  ⟨3645960,3919919⟩,
  ⟨3645895,3919859⟩,
  ⟨3645830,3919798⟩,
  ⟨3645765,3919738⟩,
  ⟨3645700,3919677⟩,
  ⟨3645635,3919617⟩,
  ⟨3645570,3919556⟩,
  ⟨3645505,3919496⟩,
  ⟨3645440,3919435⟩,
  ⟨3645375,3919374⟩
]

theorem screenA247400Block07936_07968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07936 screenA247400Boundary07968 screenA247400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7936 screenA247400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07968_08000 : List CellEndpoint := [
  ⟨3645310,3919314⟩,
  ⟨3645245,3919253⟩,
  ⟨3645180,3919193⟩,
  ⟨3645115,3919132⟩,
  ⟨3645050,3919072⟩,
  ⟨3644985,3919012⟩,
  ⟨3644920,3918951⟩,
  ⟨3644855,3918891⟩,
  ⟨3644791,3918830⟩,
  ⟨3644726,3918770⟩,
  ⟨3644661,3918709⟩,
  ⟨3644596,3918649⟩,
  ⟨3644531,3918588⟩,
  ⟨3644466,3918528⟩,
  ⟨3644401,3918468⟩,
  ⟨3644336,3918407⟩,
  ⟨3644271,3918347⟩,
  ⟨3644206,3918286⟩,
  ⟨3644141,3918226⟩,
  ⟨3644077,3918166⟩,
  ⟨3644012,3918105⟩,
  ⟨3643947,3918045⟩,
  ⟨3643882,3917985⟩,
  ⟨3643817,3917924⟩,
  ⟨3643752,3917864⟩,
  ⟨3643688,3917804⟩,
  ⟨3643623,3917743⟩,
  ⟨3643558,3917683⟩,
  ⟨3643493,3917623⟩,
  ⟨3643428,3917562⟩,
  ⟨3643364,3917502⟩,
  ⟨3643299,3917442⟩
]

theorem screenA247400Block07968_08000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07968 screenA247400Boundary08000 screenA247400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7968 screenA247400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08000_08032 : List CellEndpoint := [
  ⟨3643234,3917381⟩,
  ⟨3643169,3917321⟩,
  ⟨3643104,3917261⟩,
  ⟨3643040,3917201⟩,
  ⟨3642975,3917140⟩,
  ⟨3642910,3917080⟩,
  ⟨3642846,3917020⟩,
  ⟨3642781,3916960⟩,
  ⟨3642716,3916899⟩,
  ⟨3642651,3916839⟩,
  ⟨3642587,3916779⟩,
  ⟨3642522,3916719⟩,
  ⟨3642457,3916658⟩,
  ⟨3642393,3916598⟩,
  ⟨3642328,3916538⟩,
  ⟨3642263,3916478⟩,
  ⟨3642199,3916418⟩,
  ⟨3642134,3916357⟩,
  ⟨3642069,3916297⟩,
  ⟨3642005,3916237⟩,
  ⟨3641940,3916177⟩,
  ⟨3641875,3916117⟩,
  ⟨3641811,3916057⟩,
  ⟨3641746,3915997⟩,
  ⟨3641682,3915936⟩,
  ⟨3641617,3915876⟩,
  ⟨3641552,3915816⟩,
  ⟨3641488,3915756⟩,
  ⟨3641423,3915696⟩,
  ⟨3641359,3915636⟩,
  ⟨3641294,3915576⟩,
  ⟨3641230,3915516⟩
]

theorem screenA247400Block08000_08032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08000 screenA247400Boundary08032 screenA247400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8000 screenA247400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08032_08064 : List CellEndpoint := [
  ⟨3641165,3915456⟩,
  ⟨3641100,3915396⟩,
  ⟨3641036,3915336⟩,
  ⟨3640971,3915275⟩,
  ⟨3640907,3915215⟩,
  ⟨3640842,3915155⟩,
  ⟨3640778,3915095⟩,
  ⟨3640713,3915035⟩,
  ⟨3640649,3914975⟩,
  ⟨3640584,3914915⟩,
  ⟨3640520,3914855⟩,
  ⟨3640455,3914795⟩,
  ⟨3640391,3914735⟩,
  ⟨3640326,3914675⟩,
  ⟨3640262,3914615⟩,
  ⟨3640198,3914555⟩,
  ⟨3640133,3914495⟩,
  ⟨3640069,3914435⟩,
  ⟨3640004,3914375⟩,
  ⟨3639940,3914315⟩,
  ⟨3639875,3914256⟩,
  ⟨3639811,3914196⟩,
  ⟨3639747,3914136⟩,
  ⟨3639682,3914076⟩,
  ⟨3639618,3914016⟩,
  ⟨3639553,3913956⟩,
  ⟨3639489,3913896⟩,
  ⟨3639425,3913836⟩,
  ⟨3639360,3913776⟩,
  ⟨3639296,3913716⟩,
  ⟨3639232,3913656⟩,
  ⟨3639167,3913597⟩
]

theorem screenA247400Block08032_08064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08032 screenA247400Boundary08064 screenA247400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8032 screenA247400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08064_08096 : List CellEndpoint := [
  ⟨3639103,3913537⟩,
  ⟨3639039,3913477⟩,
  ⟨3638974,3913417⟩,
  ⟨3638910,3913357⟩,
  ⟨3638846,3913297⟩,
  ⟨3638781,3913238⟩,
  ⟨3638717,3913178⟩,
  ⟨3638653,3913118⟩,
  ⟨3638589,3913058⟩,
  ⟨3638524,3912998⟩,
  ⟨3638460,3912938⟩,
  ⟨3638396,3912879⟩,
  ⟨3638332,3912819⟩,
  ⟨3638267,3912759⟩,
  ⟨3638203,3912699⟩,
  ⟨3638139,3912640⟩,
  ⟨3638075,3912580⟩,
  ⟨3638010,3912520⟩,
  ⟨3637946,3912460⟩,
  ⟨3637882,3912401⟩,
  ⟨3637818,3912341⟩,
  ⟨3637753,3912281⟩,
  ⟨3637689,3912221⟩,
  ⟨3637625,3912162⟩,
  ⟨3637561,3912102⟩,
  ⟨3637497,3912042⟩,
  ⟨3637433,3911983⟩,
  ⟨3637368,3911923⟩,
  ⟨3637304,3911863⟩,
  ⟨3637240,3911804⟩,
  ⟨3637176,3911744⟩,
  ⟨3637112,3911684⟩
]

theorem screenA247400Block08064_08096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08064 screenA247400Boundary08096 screenA247400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8064 screenA247400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08096_08128 : List CellEndpoint := [
  ⟨3637048,3911625⟩,
  ⟨3636984,3911565⟩,
  ⟨3636919,3911505⟩,
  ⟨3636855,3911446⟩,
  ⟨3636791,3911386⟩,
  ⟨3636727,3911326⟩,
  ⟨3636663,3911267⟩,
  ⟨3636599,3911207⟩,
  ⟨3636535,3911148⟩,
  ⟨3636471,3911088⟩,
  ⟨3636407,3911028⟩,
  ⟨3636343,3910969⟩,
  ⟨3636279,3910909⟩,
  ⟨3636215,3910850⟩,
  ⟨3636151,3910790⟩,
  ⟨3636086,3910731⟩,
  ⟨3636022,3910671⟩,
  ⟨3635958,3910611⟩,
  ⟨3635894,3910552⟩,
  ⟨3635830,3910492⟩,
  ⟨3635766,3910433⟩,
  ⟨3635702,3910373⟩,
  ⟨3635638,3910314⟩,
  ⟨3635574,3910254⟩,
  ⟨3635511,3910195⟩,
  ⟨3635447,3910135⟩,
  ⟨3635383,3910076⟩,
  ⟨3635319,3910016⟩,
  ⟨3635255,3909957⟩,
  ⟨3635191,3909897⟩,
  ⟨3635127,3909838⟩,
  ⟨3635063,3909779⟩
]

theorem screenA247400Block08096_08128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08096 screenA247400Boundary08128 screenA247400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8096 screenA247400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08128_08160 : List CellEndpoint := [
  ⟨3634999,3909719⟩,
  ⟨3634935,3909660⟩,
  ⟨3634871,3909600⟩,
  ⟨3634807,3909541⟩,
  ⟨3634743,3909481⟩,
  ⟨3634680,3909422⟩,
  ⟨3634616,3909363⟩,
  ⟨3634552,3909303⟩,
  ⟨3634488,3909244⟩,
  ⟨3634424,3909184⟩,
  ⟨3634360,3909125⟩,
  ⟨3634296,3909066⟩,
  ⟨3634233,3909006⟩,
  ⟨3634169,3908947⟩,
  ⟨3634105,3908888⟩,
  ⟨3634041,3908828⟩,
  ⟨3633977,3908769⟩,
  ⟨3633913,3908710⟩,
  ⟨3633850,3908650⟩,
  ⟨3633786,3908591⟩,
  ⟨3633722,3908532⟩,
  ⟨3633658,3908472⟩,
  ⟨3633595,3908413⟩,
  ⟨3633531,3908354⟩,
  ⟨3633467,3908294⟩,
  ⟨3633403,3908235⟩,
  ⟨3633340,3908176⟩,
  ⟨3633276,3908117⟩,
  ⟨3633212,3908057⟩,
  ⟨3633148,3907998⟩,
  ⟨3633085,3907939⟩,
  ⟨3633021,3907880⟩
]

theorem screenA247400Block08128_08160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08128 screenA247400Boundary08160 screenA247400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8128 screenA247400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08160_08192 : List CellEndpoint := [
  ⟨3632957,3907820⟩,
  ⟨3632894,3907761⟩,
  ⟨3632830,3907702⟩,
  ⟨3632766,3907643⟩,
  ⟨3632703,3907583⟩,
  ⟨3632639,3907524⟩,
  ⟨3632575,3907465⟩,
  ⟨3632512,3907406⟩,
  ⟨3632448,3907347⟩,
  ⟨3632384,3907287⟩,
  ⟨3632321,3907228⟩,
  ⟨3632257,3907169⟩,
  ⟨3632193,3907110⟩,
  ⟨3632130,3907051⟩,
  ⟨3632066,3906992⟩,
  ⟨3632003,3906933⟩,
  ⟨3631939,3906873⟩,
  ⟨3631875,3906814⟩,
  ⟨3631812,3906755⟩,
  ⟨3631748,3906696⟩,
  ⟨3631685,3906637⟩,
  ⟨3631621,3906578⟩,
  ⟨3631558,3906519⟩,
  ⟨3631494,3906460⟩,
  ⟨3631431,3906401⟩,
  ⟨3631367,3906342⟩,
  ⟨3631303,3906282⟩,
  ⟨3631240,3906223⟩,
  ⟨3631176,3906164⟩,
  ⟨3631113,3906105⟩,
  ⟨3631049,3906046⟩,
  ⟨3630986,3905987⟩
]

theorem screenA247400Block08160_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08160 screenA247400Boundary08192 screenA247400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8160 screenA247400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07680_07744 : List CellEndpoint := screenA247400Rows07680_07712++screenA247400Rows07712_07744
theorem screenA247400Block07680_07744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07680 screenA247400Boundary07744 screenA247400Rows07680_07744 :=
  screenA247400Block07680_07712.append screenA247400Block07712_07744

def screenA247400Rows07744_07808 : List CellEndpoint := screenA247400Rows07744_07776++screenA247400Rows07776_07808
theorem screenA247400Block07744_07808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07744 screenA247400Boundary07808 screenA247400Rows07744_07808 :=
  screenA247400Block07744_07776.append screenA247400Block07776_07808

def screenA247400Rows07680_07808 : List CellEndpoint := screenA247400Rows07680_07744++screenA247400Rows07744_07808
theorem screenA247400Block07680_07808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07680 screenA247400Boundary07808 screenA247400Rows07680_07808 :=
  screenA247400Block07680_07744.append screenA247400Block07744_07808

def screenA247400Rows07808_07872 : List CellEndpoint := screenA247400Rows07808_07840++screenA247400Rows07840_07872
theorem screenA247400Block07808_07872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07808 screenA247400Boundary07872 screenA247400Rows07808_07872 :=
  screenA247400Block07808_07840.append screenA247400Block07840_07872

def screenA247400Rows07872_07936 : List CellEndpoint := screenA247400Rows07872_07904++screenA247400Rows07904_07936
theorem screenA247400Block07872_07936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07872 screenA247400Boundary07936 screenA247400Rows07872_07936 :=
  screenA247400Block07872_07904.append screenA247400Block07904_07936

def screenA247400Rows07808_07936 : List CellEndpoint := screenA247400Rows07808_07872++screenA247400Rows07872_07936
theorem screenA247400Block07808_07936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07808 screenA247400Boundary07936 screenA247400Rows07808_07936 :=
  screenA247400Block07808_07872.append screenA247400Block07872_07936

def screenA247400Rows07680_07936 : List CellEndpoint := screenA247400Rows07680_07808++screenA247400Rows07808_07936
theorem screenA247400Block07680_07936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07680 screenA247400Boundary07936 screenA247400Rows07680_07936 :=
  screenA247400Block07680_07808.append screenA247400Block07808_07936

def screenA247400Rows07936_08000 : List CellEndpoint := screenA247400Rows07936_07968++screenA247400Rows07968_08000
theorem screenA247400Block07936_08000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07936 screenA247400Boundary08000 screenA247400Rows07936_08000 :=
  screenA247400Block07936_07968.append screenA247400Block07968_08000

def screenA247400Rows08000_08064 : List CellEndpoint := screenA247400Rows08000_08032++screenA247400Rows08032_08064
theorem screenA247400Block08000_08064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08000 screenA247400Boundary08064 screenA247400Rows08000_08064 :=
  screenA247400Block08000_08032.append screenA247400Block08032_08064

def screenA247400Rows07936_08064 : List CellEndpoint := screenA247400Rows07936_08000++screenA247400Rows08000_08064
theorem screenA247400Block07936_08064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07936 screenA247400Boundary08064 screenA247400Rows07936_08064 :=
  screenA247400Block07936_08000.append screenA247400Block08000_08064

def screenA247400Rows08064_08128 : List CellEndpoint := screenA247400Rows08064_08096++screenA247400Rows08096_08128
theorem screenA247400Block08064_08128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08064 screenA247400Boundary08128 screenA247400Rows08064_08128 :=
  screenA247400Block08064_08096.append screenA247400Block08096_08128

def screenA247400Rows08128_08192 : List CellEndpoint := screenA247400Rows08128_08160++screenA247400Rows08160_08192
theorem screenA247400Block08128_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08128 screenA247400Boundary08192 screenA247400Rows08128_08192 :=
  screenA247400Block08128_08160.append screenA247400Block08160_08192

def screenA247400Rows08064_08192 : List CellEndpoint := screenA247400Rows08064_08128++screenA247400Rows08128_08192
theorem screenA247400Block08064_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08064 screenA247400Boundary08192 screenA247400Rows08064_08192 :=
  screenA247400Block08064_08128.append screenA247400Block08128_08192

def screenA247400Rows07936_08192 : List CellEndpoint := screenA247400Rows07936_08064++screenA247400Rows08064_08192
theorem screenA247400Block07936_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07936 screenA247400Boundary08192 screenA247400Rows07936_08192 :=
  screenA247400Block07936_08064.append screenA247400Block08064_08192

def screenA247400Rows07680_08192 : List CellEndpoint := screenA247400Rows07680_07936++screenA247400Rows07936_08192
theorem screenA247400Block07680_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07680 screenA247400Boundary08192 screenA247400Rows07680_08192 :=
  screenA247400Block07680_07936.append screenA247400Block07936_08192

end V8.RealModel.ScreenGrid
