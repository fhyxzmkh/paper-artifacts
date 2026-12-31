import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows06144_06176 : List CellEndpoint := [
  ⟨3576840,3854857⟩,
  ⟨3576755,3854778⟩,
  ⟨3576670,3854698⟩,
  ⟨3576585,3854618⟩,
  ⟨3576499,3854539⟩,
  ⟨3576414,3854459⟩,
  ⟨3576329,3854380⟩,
  ⟨3576244,3854300⟩,
  ⟨3576158,3854220⟩,
  ⟨3576073,3854141⟩,
  ⟨3575988,3854061⟩,
  ⟨3575903,3853982⟩,
  ⟨3575817,3853902⟩,
  ⟨3575732,3853823⟩,
  ⟨3575647,3853743⟩,
  ⟨3575562,3853664⟩,
  ⟨3575477,3853584⟩,
  ⟨3575392,3853505⟩,
  ⟨3575307,3853426⟩,
  ⟨3575222,3853346⟩,
  ⟨3575136,3853267⟩,
  ⟨3575051,3853187⟩,
  ⟨3574966,3853108⟩,
  ⟨3574881,3853028⟩,
  ⟨3574796,3852949⟩,
  ⟨3574711,3852870⟩,
  ⟨3574626,3852790⟩,
  ⟨3574541,3852711⟩,
  ⟨3574456,3852632⟩,
  ⟨3574371,3852552⟩,
  ⟨3574286,3852473⟩,
  ⟨3574201,3852394⟩
]

theorem screenA118500Block06144_06176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary06176 screenA118500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6144 screenA118500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06176_06208 : List CellEndpoint := [
  ⟨3574116,3852315⟩,
  ⟨3574031,3852235⟩,
  ⟨3573947,3852156⟩,
  ⟨3573862,3852077⟩,
  ⟨3573777,3851998⟩,
  ⟨3573692,3851918⟩,
  ⟨3573607,3851839⟩,
  ⟨3573522,3851760⟩,
  ⟨3573437,3851681⟩,
  ⟨3573352,3851602⟩,
  ⟨3573268,3851522⟩,
  ⟨3573183,3851443⟩,
  ⟨3573098,3851364⟩,
  ⟨3573013,3851285⟩,
  ⟨3572928,3851206⟩,
  ⟨3572844,3851127⟩,
  ⟨3572759,3851048⟩,
  ⟨3572674,3850969⟩,
  ⟨3572589,3850889⟩,
  ⟨3572505,3850810⟩,
  ⟨3572420,3850731⟩,
  ⟨3572335,3850652⟩,
  ⟨3572251,3850573⟩,
  ⟨3572166,3850494⟩,
  ⟨3572081,3850415⟩,
  ⟨3571997,3850336⟩,
  ⟨3571912,3850257⟩,
  ⟨3571827,3850178⟩,
  ⟨3571743,3850099⟩,
  ⟨3571658,3850020⟩,
  ⟨3571574,3849941⟩,
  ⟨3571489,3849863⟩
]

theorem screenA118500Block06176_06208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06176 screenA118500Boundary06208 screenA118500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6176 screenA118500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06208_06240 : List CellEndpoint := [
  ⟨3571404,3849784⟩,
  ⟨3571320,3849705⟩,
  ⟨3571235,3849626⟩,
  ⟨3571151,3849547⟩,
  ⟨3571066,3849468⟩,
  ⟨3570982,3849389⟩,
  ⟨3570897,3849310⟩,
  ⟨3570813,3849232⟩,
  ⟨3570728,3849153⟩,
  ⟨3570644,3849074⟩,
  ⟨3570559,3848995⟩,
  ⟨3570475,3848916⟩,
  ⟨3570390,3848837⟩,
  ⟨3570306,3848759⟩,
  ⟨3570222,3848680⟩,
  ⟨3570137,3848601⟩,
  ⟨3570053,3848522⟩,
  ⟨3569968,3848444⟩,
  ⟨3569884,3848365⟩,
  ⟨3569800,3848286⟩,
  ⟨3569715,3848208⟩,
  ⟨3569631,3848129⟩,
  ⟨3569547,3848050⟩,
  ⟨3569462,3847972⟩,
  ⟨3569378,3847893⟩,
  ⟨3569294,3847814⟩,
  ⟨3569210,3847736⟩,
  ⟨3569125,3847657⟩,
  ⟨3569041,3847578⟩,
  ⟨3568957,3847500⟩,
  ⟨3568873,3847421⟩,
  ⟨3568789,3847343⟩
]

theorem screenA118500Block06208_06240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06208 screenA118500Boundary06240 screenA118500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6208 screenA118500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06240_06272 : List CellEndpoint := [
  ⟨3568704,3847264⟩,
  ⟨3568620,3847186⟩,
  ⟨3568536,3847107⟩,
  ⟨3568452,3847029⟩,
  ⟨3568368,3846950⟩,
  ⟨3568284,3846872⟩,
  ⟨3568199,3846793⟩,
  ⟨3568115,3846715⟩,
  ⟨3568031,3846636⟩,
  ⟨3567947,3846558⟩,
  ⟨3567863,3846479⟩,
  ⟨3567779,3846401⟩,
  ⟨3567695,3846322⟩,
  ⟨3567611,3846244⟩,
  ⟨3567527,3846166⟩,
  ⟨3567443,3846087⟩,
  ⟨3567359,3846009⟩,
  ⟨3567275,3845930⟩,
  ⟨3567191,3845852⟩,
  ⟨3567107,3845774⟩,
  ⟨3567023,3845695⟩,
  ⟨3566939,3845617⟩,
  ⟨3566855,3845539⟩,
  ⟨3566771,3845460⟩,
  ⟨3566687,3845382⟩,
  ⟨3566603,3845304⟩,
  ⟨3566519,3845226⟩,
  ⟨3566435,3845147⟩,
  ⟨3566351,3845069⟩,
  ⟨3566268,3844991⟩,
  ⟨3566184,3844913⟩,
  ⟨3566100,3844834⟩
]

theorem screenA118500Block06240_06272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06240 screenA118500Boundary06272 screenA118500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6240 screenA118500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06272_06304 : List CellEndpoint := [
  ⟨3566016,3844756⟩,
  ⟨3565932,3844678⟩,
  ⟨3565848,3844600⟩,
  ⟨3565765,3844522⟩,
  ⟨3565681,3844443⟩,
  ⟨3565597,3844365⟩,
  ⟨3565513,3844287⟩,
  ⟨3565430,3844209⟩,
  ⟨3565346,3844131⟩,
  ⟨3565262,3844053⟩,
  ⟨3565178,3843975⟩,
  ⟨3565095,3843897⟩,
  ⟨3565011,3843819⟩,
  ⟨3564927,3843741⟩,
  ⟨3564844,3843662⟩,
  ⟨3564760,3843584⟩,
  ⟨3564676,3843506⟩,
  ⟨3564593,3843428⟩,
  ⟨3564509,3843350⟩,
  ⟨3564425,3843272⟩,
  ⟨3564342,3843194⟩,
  ⟨3564258,3843116⟩,
  ⟨3564175,3843038⟩,
  ⟨3564091,3842961⟩,
  ⟨3564008,3842883⟩,
  ⟨3563924,3842805⟩,
  ⟨3563840,3842727⟩,
  ⟨3563757,3842649⟩,
  ⟨3563673,3842571⟩,
  ⟨3563590,3842493⟩,
  ⟨3563506,3842415⟩,
  ⟨3563423,3842337⟩
]

theorem screenA118500Block06272_06304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06272 screenA118500Boundary06304 screenA118500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6272 screenA118500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06304_06336 : List CellEndpoint := [
  ⟨3563340,3842259⟩,
  ⟨3563256,3842182⟩,
  ⟨3563173,3842104⟩,
  ⟨3563089,3842026⟩,
  ⟨3563006,3841948⟩,
  ⟨3562922,3841870⟩,
  ⟨3562839,3841793⟩,
  ⟨3562756,3841715⟩,
  ⟨3562672,3841637⟩,
  ⟨3562589,3841559⟩,
  ⟨3562505,3841482⟩,
  ⟨3562422,3841404⟩,
  ⟨3562339,3841326⟩,
  ⟨3562256,3841248⟩,
  ⟨3562172,3841171⟩,
  ⟨3562089,3841093⟩,
  ⟨3562006,3841015⟩,
  ⟨3561922,3840938⟩,
  ⟨3561839,3840860⟩,
  ⟨3561756,3840782⟩,
  ⟨3561673,3840705⟩,
  ⟨3561589,3840627⟩,
  ⟨3561506,3840550⟩,
  ⟨3561423,3840472⟩,
  ⟨3561340,3840394⟩,
  ⟨3561257,3840317⟩,
  ⟨3561173,3840239⟩,
  ⟨3561090,3840162⟩,
  ⟨3561007,3840084⟩,
  ⟨3560924,3840007⟩,
  ⟨3560841,3839929⟩,
  ⟨3560758,3839851⟩
]

theorem screenA118500Block06304_06336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06304 screenA118500Boundary06336 screenA118500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6304 screenA118500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06336_06368 : List CellEndpoint := [
  ⟨3560675,3839774⟩,
  ⟨3560591,3839696⟩,
  ⟨3560508,3839619⟩,
  ⟨3560425,3839542⟩,
  ⟨3560342,3839464⟩,
  ⟨3560259,3839387⟩,
  ⟨3560176,3839309⟩,
  ⟨3560093,3839232⟩,
  ⟨3560010,3839154⟩,
  ⟨3559927,3839077⟩,
  ⟨3559844,3839000⟩,
  ⟨3559761,3838922⟩,
  ⟨3559678,3838845⟩,
  ⟨3559595,3838767⟩,
  ⟨3559512,3838690⟩,
  ⟨3559429,3838613⟩,
  ⟨3559346,3838535⟩,
  ⟨3559264,3838458⟩,
  ⟨3559181,3838381⟩,
  ⟨3559098,3838303⟩,
  ⟨3559015,3838226⟩,
  ⟨3558932,3838149⟩,
  ⟨3558849,3838072⟩,
  ⟨3558766,3837994⟩,
  ⟨3558683,3837917⟩,
  ⟨3558601,3837840⟩,
  ⟨3558518,3837763⟩,
  ⟨3558435,3837685⟩,
  ⟨3558352,3837608⟩,
  ⟨3558269,3837531⟩,
  ⟨3558187,3837454⟩,
  ⟨3558104,3837377⟩
]

theorem screenA118500Block06336_06368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06336 screenA118500Boundary06368 screenA118500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6336 screenA118500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06368_06400 : List CellEndpoint := [
  ⟨3558021,3837300⟩,
  ⟨3557938,3837222⟩,
  ⟨3557856,3837145⟩,
  ⟨3557773,3837068⟩,
  ⟨3557690,3836991⟩,
  ⟨3557607,3836914⟩,
  ⟨3557525,3836837⟩,
  ⟨3557442,3836760⟩,
  ⟨3557359,3836683⟩,
  ⟨3557277,3836606⟩,
  ⟨3557194,3836529⟩,
  ⟨3557112,3836452⟩,
  ⟨3557029,3836375⟩,
  ⟨3556946,3836297⟩,
  ⟨3556864,3836220⟩,
  ⟨3556781,3836143⟩,
  ⟨3556699,3836067⟩,
  ⟨3556616,3835990⟩,
  ⟨3556533,3835913⟩,
  ⟨3556451,3835836⟩,
  ⟨3556368,3835759⟩,
  ⟨3556286,3835682⟩,
  ⟨3556203,3835605⟩,
  ⟨3556121,3835528⟩,
  ⟨3556038,3835451⟩,
  ⟨3555956,3835374⟩,
  ⟨3555873,3835297⟩,
  ⟨3555791,3835220⟩,
  ⟨3555709,3835143⟩,
  ⟨3555626,3835067⟩,
  ⟨3555544,3834990⟩,
  ⟨3555461,3834913⟩
]

theorem screenA118500Block06368_06400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06368 screenA118500Boundary06400 screenA118500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6368 screenA118500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06400_06432 : List CellEndpoint := [
  ⟨3555379,3834836⟩,
  ⟨3555296,3834759⟩,
  ⟨3555214,3834683⟩,
  ⟨3555132,3834606⟩,
  ⟨3555049,3834529⟩,
  ⟨3554967,3834452⟩,
  ⟨3554885,3834375⟩,
  ⟨3554802,3834299⟩,
  ⟨3554720,3834222⟩,
  ⟨3554638,3834145⟩,
  ⟨3554556,3834069⟩,
  ⟨3554473,3833992⟩,
  ⟨3554391,3833915⟩,
  ⟨3554309,3833839⟩,
  ⟨3554227,3833762⟩,
  ⟨3554144,3833685⟩,
  ⟨3554062,3833609⟩,
  ⟨3553980,3833532⟩,
  ⟨3553898,3833455⟩,
  ⟨3553815,3833379⟩,
  ⟨3553733,3833302⟩,
  ⟨3553651,3833225⟩,
  ⟨3553569,3833149⟩,
  ⟨3553487,3833072⟩,
  ⟨3553405,3832996⟩,
  ⟨3553323,3832919⟩,
  ⟨3553240,3832843⟩,
  ⟨3553158,3832766⟩,
  ⟨3553076,3832690⟩,
  ⟨3552994,3832613⟩,
  ⟨3552912,3832537⟩,
  ⟨3552830,3832460⟩
]

theorem screenA118500Block06400_06432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06400 screenA118500Boundary06432 screenA118500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6400 screenA118500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06432_06464 : List CellEndpoint := [
  ⟨3552748,3832384⟩,
  ⟨3552666,3832307⟩,
  ⟨3552584,3832231⟩,
  ⟨3552502,3832154⟩,
  ⟨3552420,3832078⟩,
  ⟨3552338,3832001⟩,
  ⟨3552256,3831925⟩,
  ⟨3552174,3831849⟩,
  ⟨3552092,3831772⟩,
  ⟨3552010,3831696⟩,
  ⟨3551928,3831619⟩,
  ⟨3551846,3831543⟩,
  ⟨3551764,3831467⟩,
  ⟨3551682,3831390⟩,
  ⟨3551601,3831314⟩,
  ⟨3551519,3831238⟩,
  ⟨3551437,3831161⟩,
  ⟨3551355,3831085⟩,
  ⟨3551273,3831009⟩,
  ⟨3551191,3830933⟩,
  ⟨3551109,3830856⟩,
  ⟨3551028,3830780⟩,
  ⟨3550946,3830704⟩,
  ⟨3550864,3830628⟩,
  ⟨3550782,3830551⟩,
  ⟨3550700,3830475⟩,
  ⟨3550619,3830399⟩,
  ⟨3550537,3830323⟩,
  ⟨3550455,3830246⟩,
  ⟨3550373,3830170⟩,
  ⟨3550292,3830094⟩,
  ⟨3550210,3830018⟩
]

theorem screenA118500Block06432_06464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06432 screenA118500Boundary06464 screenA118500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6432 screenA118500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06464_06496 : List CellEndpoint := [
  ⟨3550128,3829942⟩,
  ⟨3550047,3829866⟩,
  ⟨3549965,3829790⟩,
  ⟨3549883,3829713⟩,
  ⟨3549802,3829637⟩,
  ⟨3549720,3829561⟩,
  ⟨3549638,3829485⟩,
  ⟨3549557,3829409⟩,
  ⟨3549475,3829333⟩,
  ⟨3549393,3829257⟩,
  ⟨3549312,3829181⟩,
  ⟨3549230,3829105⟩,
  ⟨3549149,3829029⟩,
  ⟨3549067,3828953⟩,
  ⟨3548986,3828877⟩,
  ⟨3548904,3828801⟩,
  ⟨3548822,3828725⟩,
  ⟨3548741,3828649⟩,
  ⟨3548659,3828573⟩,
  ⟨3548578,3828497⟩,
  ⟨3548496,3828421⟩,
  ⟨3548415,3828345⟩,
  ⟨3548333,3828269⟩,
  ⟨3548252,3828193⟩,
  ⟨3548171,3828118⟩,
  ⟨3548089,3828042⟩,
  ⟨3548008,3827966⟩,
  ⟨3547926,3827890⟩,
  ⟨3547845,3827814⟩,
  ⟨3547764,3827738⟩,
  ⟨3547682,3827662⟩,
  ⟨3547601,3827587⟩
]

theorem screenA118500Block06464_06496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06464 screenA118500Boundary06496 screenA118500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6464 screenA118500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06496_06528 : List CellEndpoint := [
  ⟨3547519,3827511⟩,
  ⟨3547438,3827435⟩,
  ⟨3547357,3827359⟩,
  ⟨3547275,3827283⟩,
  ⟨3547194,3827208⟩,
  ⟨3547113,3827132⟩,
  ⟨3547031,3827056⟩,
  ⟨3546950,3826980⟩,
  ⟨3546869,3826905⟩,
  ⟨3546788,3826829⟩,
  ⟨3546706,3826753⟩,
  ⟨3546625,3826678⟩,
  ⟨3546544,3826602⟩,
  ⟨3546463,3826526⟩,
  ⟨3546382,3826450⟩,
  ⟨3546300,3826375⟩,
  ⟨3546219,3826299⟩,
  ⟨3546138,3826224⟩,
  ⟨3546057,3826148⟩,
  ⟨3545976,3826072⟩,
  ⟨3545895,3825997⟩,
  ⟨3545813,3825921⟩,
  ⟨3545732,3825846⟩,
  ⟨3545651,3825770⟩,
  ⟨3545570,3825694⟩,
  ⟨3545489,3825619⟩,
  ⟨3545408,3825543⟩,
  ⟨3545327,3825468⟩,
  ⟨3545246,3825392⟩,
  ⟨3545165,3825317⟩,
  ⟨3545084,3825241⟩,
  ⟨3545003,3825166⟩
]

theorem screenA118500Block06496_06528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06496 screenA118500Boundary06528 screenA118500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6496 screenA118500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06528_06560 : List CellEndpoint := [
  ⟨3544922,3825090⟩,
  ⟨3544841,3825015⟩,
  ⟨3544760,3824939⟩,
  ⟨3544679,3824864⟩,
  ⟨3544598,3824788⟩,
  ⟨3544517,3824713⟩,
  ⟨3544436,3824638⟩,
  ⟨3544355,3824562⟩,
  ⟨3544274,3824487⟩,
  ⟨3544193,3824411⟩,
  ⟨3544112,3824336⟩,
  ⟨3544031,3824261⟩,
  ⟨3543950,3824185⟩,
  ⟨3543869,3824110⟩,
  ⟨3543789,3824035⟩,
  ⟨3543708,3823959⟩,
  ⟨3543627,3823884⟩,
  ⟨3543546,3823809⟩,
  ⟨3543465,3823733⟩,
  ⟨3543384,3823658⟩,
  ⟨3543304,3823583⟩,
  ⟨3543223,3823507⟩,
  ⟨3543142,3823432⟩,
  ⟨3543061,3823357⟩,
  ⟨3542980,3823282⟩,
  ⟨3542900,3823206⟩,
  ⟨3542819,3823131⟩,
  ⟨3542738,3823056⟩,
  ⟨3542657,3822981⟩,
  ⟨3542577,3822906⟩,
  ⟨3542496,3822830⟩,
  ⟨3542415,3822755⟩
]

theorem screenA118500Block06528_06560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06528 screenA118500Boundary06560 screenA118500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6528 screenA118500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06560_06592 : List CellEndpoint := [
  ⟨3542335,3822680⟩,
  ⟨3542254,3822605⟩,
  ⟨3542173,3822530⟩,
  ⟨3542093,3822455⟩,
  ⟨3542012,3822380⟩,
  ⟨3541931,3822305⟩,
  ⟨3541851,3822229⟩,
  ⟨3541770,3822154⟩,
  ⟨3541690,3822079⟩,
  ⟨3541609,3822004⟩,
  ⟨3541528,3821929⟩,
  ⟨3541448,3821854⟩,
  ⟨3541367,3821779⟩,
  ⟨3541287,3821704⟩,
  ⟨3541206,3821629⟩,
  ⟨3541126,3821554⟩,
  ⟨3541045,3821479⟩,
  ⟨3540965,3821404⟩,
  ⟨3540884,3821329⟩,
  ⟨3540804,3821254⟩,
  ⟨3540723,3821179⟩,
  ⟨3540643,3821104⟩,
  ⟨3540562,3821029⟩,
  ⟨3540482,3820954⟩,
  ⟨3540401,3820879⟩,
  ⟨3540321,3820805⟩,
  ⟨3540241,3820730⟩,
  ⟨3540160,3820655⟩,
  ⟨3540080,3820580⟩,
  ⟨3539999,3820505⟩,
  ⟨3539919,3820430⟩,
  ⟨3539839,3820355⟩
]

theorem screenA118500Block06560_06592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06560 screenA118500Boundary06592 screenA118500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6560 screenA118500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06592_06624 : List CellEndpoint := [
  ⟨3539758,3820280⟩,
  ⟨3539678,3820206⟩,
  ⟨3539598,3820131⟩,
  ⟨3539517,3820056⟩,
  ⟨3539437,3819981⟩,
  ⟨3539357,3819906⟩,
  ⟨3539276,3819832⟩,
  ⟨3539196,3819757⟩,
  ⟨3539116,3819682⟩,
  ⟨3539036,3819607⟩,
  ⟨3538955,3819533⟩,
  ⟨3538875,3819458⟩,
  ⟨3538795,3819383⟩,
  ⟨3538715,3819309⟩,
  ⟨3538634,3819234⟩,
  ⟨3538554,3819159⟩,
  ⟨3538474,3819085⟩,
  ⟨3538394,3819010⟩,
  ⟨3538314,3818935⟩,
  ⟨3538234,3818861⟩,
  ⟨3538153,3818786⟩,
  ⟨3538073,3818711⟩,
  ⟨3537993,3818637⟩,
  ⟨3537913,3818562⟩,
  ⟨3537833,3818487⟩,
  ⟨3537753,3818413⟩,
  ⟨3537673,3818338⟩,
  ⟨3537593,3818264⟩,
  ⟨3537513,3818189⟩,
  ⟨3537433,3818115⟩,
  ⟨3537353,3818040⟩,
  ⟨3537273,3817966⟩
]

theorem screenA118500Block06592_06624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06592 screenA118500Boundary06624 screenA118500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6592 screenA118500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06624_06656 : List CellEndpoint := [
  ⟨3537192,3817891⟩,
  ⟨3537112,3817817⟩,
  ⟨3537032,3817742⟩,
  ⟨3536953,3817668⟩,
  ⟨3536873,3817593⟩,
  ⟨3536793,3817519⟩,
  ⟨3536713,3817444⟩,
  ⟨3536633,3817370⟩,
  ⟨3536553,3817295⟩,
  ⟨3536473,3817221⟩,
  ⟨3536393,3817147⟩,
  ⟨3536313,3817072⟩,
  ⟨3536233,3816998⟩,
  ⟨3536153,3816923⟩,
  ⟨3536073,3816849⟩,
  ⟨3535993,3816775⟩,
  ⟨3535914,3816700⟩,
  ⟨3535834,3816626⟩,
  ⟨3535754,3816552⟩,
  ⟨3535674,3816477⟩,
  ⟨3535594,3816403⟩,
  ⟨3535515,3816329⟩,
  ⟨3535435,3816254⟩,
  ⟨3535355,3816180⟩,
  ⟨3535275,3816106⟩,
  ⟨3535195,3816031⟩,
  ⟨3535116,3815957⟩,
  ⟨3535036,3815883⟩,
  ⟨3534956,3815809⟩,
  ⟨3534876,3815735⟩,
  ⟨3534797,3815660⟩,
  ⟨3534717,3815586⟩
]

theorem screenA118500Block06624_06656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06624 screenA118500Boundary06656 screenA118500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6624 screenA118500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06144_06208 : List CellEndpoint := screenA118500Rows06144_06176++screenA118500Rows06176_06208
theorem screenA118500Block06144_06208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary06208 screenA118500Rows06144_06208 :=
  screenA118500Block06144_06176.append screenA118500Block06176_06208

def screenA118500Rows06208_06272 : List CellEndpoint := screenA118500Rows06208_06240++screenA118500Rows06240_06272
theorem screenA118500Block06208_06272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06208 screenA118500Boundary06272 screenA118500Rows06208_06272 :=
  screenA118500Block06208_06240.append screenA118500Block06240_06272

def screenA118500Rows06144_06272 : List CellEndpoint := screenA118500Rows06144_06208++screenA118500Rows06208_06272
theorem screenA118500Block06144_06272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary06272 screenA118500Rows06144_06272 :=
  screenA118500Block06144_06208.append screenA118500Block06208_06272

def screenA118500Rows06272_06336 : List CellEndpoint := screenA118500Rows06272_06304++screenA118500Rows06304_06336
theorem screenA118500Block06272_06336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06272 screenA118500Boundary06336 screenA118500Rows06272_06336 :=
  screenA118500Block06272_06304.append screenA118500Block06304_06336

def screenA118500Rows06336_06400 : List CellEndpoint := screenA118500Rows06336_06368++screenA118500Rows06368_06400
theorem screenA118500Block06336_06400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06336 screenA118500Boundary06400 screenA118500Rows06336_06400 :=
  screenA118500Block06336_06368.append screenA118500Block06368_06400

def screenA118500Rows06272_06400 : List CellEndpoint := screenA118500Rows06272_06336++screenA118500Rows06336_06400
theorem screenA118500Block06272_06400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06272 screenA118500Boundary06400 screenA118500Rows06272_06400 :=
  screenA118500Block06272_06336.append screenA118500Block06336_06400

def screenA118500Rows06144_06400 : List CellEndpoint := screenA118500Rows06144_06272++screenA118500Rows06272_06400
theorem screenA118500Block06144_06400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary06400 screenA118500Rows06144_06400 :=
  screenA118500Block06144_06272.append screenA118500Block06272_06400

def screenA118500Rows06400_06464 : List CellEndpoint := screenA118500Rows06400_06432++screenA118500Rows06432_06464
theorem screenA118500Block06400_06464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06400 screenA118500Boundary06464 screenA118500Rows06400_06464 :=
  screenA118500Block06400_06432.append screenA118500Block06432_06464

def screenA118500Rows06464_06528 : List CellEndpoint := screenA118500Rows06464_06496++screenA118500Rows06496_06528
theorem screenA118500Block06464_06528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06464 screenA118500Boundary06528 screenA118500Rows06464_06528 :=
  screenA118500Block06464_06496.append screenA118500Block06496_06528

def screenA118500Rows06400_06528 : List CellEndpoint := screenA118500Rows06400_06464++screenA118500Rows06464_06528
theorem screenA118500Block06400_06528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06400 screenA118500Boundary06528 screenA118500Rows06400_06528 :=
  screenA118500Block06400_06464.append screenA118500Block06464_06528

def screenA118500Rows06528_06592 : List CellEndpoint := screenA118500Rows06528_06560++screenA118500Rows06560_06592
theorem screenA118500Block06528_06592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06528 screenA118500Boundary06592 screenA118500Rows06528_06592 :=
  screenA118500Block06528_06560.append screenA118500Block06560_06592

def screenA118500Rows06592_06656 : List CellEndpoint := screenA118500Rows06592_06624++screenA118500Rows06624_06656
theorem screenA118500Block06592_06656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06592 screenA118500Boundary06656 screenA118500Rows06592_06656 :=
  screenA118500Block06592_06624.append screenA118500Block06624_06656

def screenA118500Rows06528_06656 : List CellEndpoint := screenA118500Rows06528_06592++screenA118500Rows06592_06656
theorem screenA118500Block06528_06656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06528 screenA118500Boundary06656 screenA118500Rows06528_06656 :=
  screenA118500Block06528_06592.append screenA118500Block06592_06656

def screenA118500Rows06400_06656 : List CellEndpoint := screenA118500Rows06400_06528++screenA118500Rows06528_06656
theorem screenA118500Block06400_06656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06400 screenA118500Boundary06656 screenA118500Rows06400_06656 :=
  screenA118500Block06400_06528.append screenA118500Block06528_06656

def screenA118500Rows06144_06656 : List CellEndpoint := screenA118500Rows06144_06400++screenA118500Rows06400_06656
theorem screenA118500Block06144_06656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary06656 screenA118500Rows06144_06656 :=
  screenA118500Block06144_06400.append screenA118500Block06400_06656

end V8.RealModel.ScreenGrid
