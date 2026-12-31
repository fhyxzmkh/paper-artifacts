import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows05632_05664 : List CellEndpoint := [
  ⟨3594128,3871007⟩,
  ⟨3594035,3870920⟩,
  ⟨3593943,3870834⟩,
  ⟨3593850,3870747⟩,
  ⟨3593758,3870661⟩,
  ⟨3593665,3870574⟩,
  ⟨3593573,3870488⟩,
  ⟨3593480,3870401⟩,
  ⟨3593387,3870315⟩,
  ⟨3593295,3870228⟩,
  ⟨3593202,3870142⟩,
  ⟨3593110,3870055⟩,
  ⟨3593017,3869969⟩,
  ⟨3592925,3869883⟩,
  ⟨3592833,3869796⟩,
  ⟨3592740,3869710⟩,
  ⟨3592648,3869624⟩,
  ⟨3592555,3869537⟩,
  ⟨3592463,3869451⟩,
  ⟨3592371,3869365⟩,
  ⟨3592278,3869278⟩,
  ⟨3592186,3869192⟩,
  ⟨3592093,3869106⟩,
  ⟨3592001,3869019⟩,
  ⟨3591909,3868933⟩,
  ⟨3591817,3868847⟩,
  ⟨3591724,3868761⟩,
  ⟨3591632,3868675⟩,
  ⟨3591540,3868588⟩,
  ⟨3591448,3868502⟩,
  ⟨3591355,3868416⟩,
  ⟨3591263,3868330⟩
]

theorem screenA106600Block05632_05664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05632 screenA106600Boundary05664 screenA106600Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5632 screenA106600Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05664_05696 : List CellEndpoint := [
  ⟨3591171,3868244⟩,
  ⟨3591079,3868158⟩,
  ⟨3590987,3868072⟩,
  ⟨3590894,3867986⟩,
  ⟨3590802,3867899⟩,
  ⟨3590710,3867813⟩,
  ⟨3590618,3867727⟩,
  ⟨3590526,3867641⟩,
  ⟨3590434,3867555⟩,
  ⟨3590342,3867469⟩,
  ⟨3590250,3867383⟩,
  ⟨3590158,3867297⟩,
  ⟨3590066,3867211⟩,
  ⟨3589974,3867125⟩,
  ⟨3589882,3867039⟩,
  ⟨3589790,3866954⟩,
  ⟨3589698,3866868⟩,
  ⟨3589606,3866782⟩,
  ⟨3589514,3866696⟩,
  ⟨3589422,3866610⟩,
  ⟨3589330,3866524⟩,
  ⟨3589238,3866438⟩,
  ⟨3589146,3866352⟩,
  ⟨3589054,3866267⟩,
  ⟨3588962,3866181⟩,
  ⟨3588871,3866095⟩,
  ⟨3588779,3866009⟩,
  ⟨3588687,3865923⟩,
  ⟨3588595,3865838⟩,
  ⟨3588503,3865752⟩,
  ⟨3588412,3865666⟩,
  ⟨3588320,3865581⟩
]

theorem screenA106600Block05664_05696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05664 screenA106600Boundary05696 screenA106600Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5664 screenA106600Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05696_05728 : List CellEndpoint := [
  ⟨3588228,3865495⟩,
  ⟨3588136,3865409⟩,
  ⟨3588045,3865324⟩,
  ⟨3587953,3865238⟩,
  ⟨3587861,3865152⟩,
  ⟨3587769,3865067⟩,
  ⟨3587678,3864981⟩,
  ⟨3587586,3864895⟩,
  ⟨3587494,3864810⟩,
  ⟨3587403,3864724⟩,
  ⟨3587311,3864639⟩,
  ⟨3587220,3864553⟩,
  ⟨3587128,3864468⟩,
  ⟨3587037,3864382⟩,
  ⟨3586945,3864297⟩,
  ⟨3586853,3864211⟩,
  ⟨3586762,3864126⟩,
  ⟨3586670,3864040⟩,
  ⟨3586579,3863955⟩,
  ⟨3586487,3863869⟩,
  ⟨3586396,3863784⟩,
  ⟨3586304,3863698⟩,
  ⟨3586213,3863613⟩,
  ⟨3586122,3863527⟩,
  ⟨3586030,3863442⟩,
  ⟨3585939,3863357⟩,
  ⟨3585847,3863271⟩,
  ⟨3585756,3863186⟩,
  ⟨3585665,3863101⟩,
  ⟨3585573,3863015⟩,
  ⟨3585482,3862930⟩,
  ⟨3585391,3862845⟩
]

theorem screenA106600Block05696_05728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05696 screenA106600Boundary05728 screenA106600Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5696 screenA106600Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05728_05760 : List CellEndpoint := [
  ⟨3585299,3862760⟩,
  ⟨3585208,3862674⟩,
  ⟨3585117,3862589⟩,
  ⟨3585026,3862504⟩,
  ⟨3584934,3862419⟩,
  ⟨3584843,3862333⟩,
  ⟨3584752,3862248⟩,
  ⟨3584661,3862163⟩,
  ⟨3584569,3862078⟩,
  ⟨3584478,3861993⟩,
  ⟨3584387,3861908⟩,
  ⟨3584296,3861822⟩,
  ⟨3584205,3861737⟩,
  ⟨3584114,3861652⟩,
  ⟨3584022,3861567⟩,
  ⟨3583931,3861482⟩,
  ⟨3583840,3861397⟩,
  ⟨3583749,3861312⟩,
  ⟨3583658,3861227⟩,
  ⟨3583567,3861142⟩,
  ⟨3583476,3861057⟩,
  ⟨3583385,3860972⟩,
  ⟨3583294,3860887⟩,
  ⟨3583203,3860802⟩,
  ⟨3583112,3860717⟩,
  ⟨3583021,3860632⟩,
  ⟨3582930,3860547⟩,
  ⟨3582839,3860462⟩,
  ⟨3582748,3860377⟩,
  ⟨3582657,3860292⟩,
  ⟨3582567,3860207⟩,
  ⟨3582476,3860123⟩
]

theorem screenA106600Block05728_05760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05728 screenA106600Boundary05760 screenA106600Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5728 screenA106600Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05760_05792 : List CellEndpoint := [
  ⟨3582385,3860038⟩,
  ⟨3582294,3859953⟩,
  ⟨3582203,3859868⟩,
  ⟨3582112,3859783⟩,
  ⟨3582021,3859698⟩,
  ⟨3581931,3859614⟩,
  ⟨3581840,3859529⟩,
  ⟨3581749,3859444⟩,
  ⟨3581658,3859359⟩,
  ⟨3581567,3859275⟩,
  ⟨3581477,3859190⟩,
  ⟨3581386,3859105⟩,
  ⟨3581295,3859021⟩,
  ⟨3581205,3858936⟩,
  ⟨3581114,3858851⟩,
  ⟨3581023,3858767⟩,
  ⟨3580933,3858682⟩,
  ⟨3580842,3858597⟩,
  ⟨3580751,3858513⟩,
  ⟨3580661,3858428⟩,
  ⟨3580570,3858343⟩,
  ⟨3580479,3858259⟩,
  ⟨3580389,3858174⟩,
  ⟨3580298,3858090⟩,
  ⟨3580208,3858005⟩,
  ⟨3580117,3857921⟩,
  ⟨3580027,3857836⟩,
  ⟨3579936,3857752⟩,
  ⟨3579846,3857667⟩,
  ⟨3579755,3857583⟩,
  ⟨3579665,3857498⟩,
  ⟨3579574,3857414⟩
]

theorem screenA106600Block05760_05792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05760 screenA106600Boundary05792 screenA106600Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5760 screenA106600Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05792_05824 : List CellEndpoint := [
  ⟨3579484,3857329⟩,
  ⟨3579393,3857245⟩,
  ⟨3579303,3857160⟩,
  ⟨3579213,3857076⟩,
  ⟨3579122,3856992⟩,
  ⟨3579032,3856907⟩,
  ⟨3578941,3856823⟩,
  ⟨3578851,3856739⟩,
  ⟨3578761,3856654⟩,
  ⟨3578670,3856570⟩,
  ⟨3578580,3856486⟩,
  ⟨3578490,3856401⟩,
  ⟨3578400,3856317⟩,
  ⟨3578309,3856233⟩,
  ⟨3578219,3856149⟩,
  ⟨3578129,3856064⟩,
  ⟨3578039,3855980⟩,
  ⟨3577948,3855896⟩,
  ⟨3577858,3855812⟩,
  ⟨3577768,3855727⟩,
  ⟨3577678,3855643⟩,
  ⟨3577588,3855559⟩,
  ⟨3577497,3855475⟩,
  ⟨3577407,3855391⟩,
  ⟨3577317,3855307⟩,
  ⟨3577227,3855223⟩,
  ⟨3577137,3855138⟩,
  ⟨3577047,3855054⟩,
  ⟨3576957,3854970⟩,
  ⟨3576867,3854886⟩,
  ⟨3576777,3854802⟩,
  ⟨3576687,3854718⟩
]

theorem screenA106600Block05792_05824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05792 screenA106600Boundary05824 screenA106600Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5792 screenA106600Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05824_05856 : List CellEndpoint := [
  ⟨3576597,3854634⟩,
  ⟨3576507,3854550⟩,
  ⟨3576417,3854466⟩,
  ⟨3576327,3854382⟩,
  ⟨3576237,3854298⟩,
  ⟨3576147,3854214⟩,
  ⟨3576057,3854130⟩,
  ⟨3575967,3854046⟩,
  ⟨3575877,3853962⟩,
  ⟨3575787,3853878⟩,
  ⟨3575697,3853795⟩,
  ⟨3575607,3853711⟩,
  ⟨3575518,3853627⟩,
  ⟨3575428,3853543⟩,
  ⟨3575338,3853459⟩,
  ⟨3575248,3853375⟩,
  ⟨3575158,3853291⟩,
  ⟨3575069,3853208⟩,
  ⟨3574979,3853124⟩,
  ⟨3574889,3853040⟩,
  ⟨3574799,3852956⟩,
  ⟨3574710,3852873⟩,
  ⟨3574620,3852789⟩,
  ⟨3574530,3852705⟩,
  ⟨3574440,3852621⟩,
  ⟨3574351,3852538⟩,
  ⟨3574261,3852454⟩,
  ⟨3574171,3852370⟩,
  ⟨3574082,3852287⟩,
  ⟨3573992,3852203⟩,
  ⟨3573902,3852119⟩,
  ⟨3573813,3852036⟩
]

theorem screenA106600Block05824_05856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05824 screenA106600Boundary05856 screenA106600Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5824 screenA106600Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05856_05888 : List CellEndpoint := [
  ⟨3573723,3851952⟩,
  ⟨3573634,3851868⟩,
  ⟨3573544,3851785⟩,
  ⟨3573455,3851701⟩,
  ⟨3573365,3851618⟩,
  ⟨3573275,3851534⟩,
  ⟨3573186,3851451⟩,
  ⟨3573096,3851367⟩,
  ⟨3573007,3851284⟩,
  ⟨3572917,3851200⟩,
  ⟨3572828,3851117⟩,
  ⟨3572739,3851033⟩,
  ⟨3572649,3850950⟩,
  ⟨3572560,3850866⟩,
  ⟨3572470,3850783⟩,
  ⟨3572381,3850699⟩,
  ⟨3572292,3850616⟩,
  ⟨3572202,3850532⟩,
  ⟨3572113,3850449⟩,
  ⟨3572023,3850366⟩,
  ⟨3571934,3850282⟩,
  ⟨3571845,3850199⟩,
  ⟨3571755,3850116⟩,
  ⟨3571666,3850032⟩,
  ⟨3571577,3849949⟩,
  ⟨3571488,3849866⟩,
  ⟨3571398,3849782⟩,
  ⟨3571309,3849699⟩,
  ⟨3571220,3849616⟩,
  ⟨3571131,3849533⟩,
  ⟨3571041,3849449⟩,
  ⟨3570952,3849366⟩
]

theorem screenA106600Block05856_05888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05856 screenA106600Boundary05888 screenA106600Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5856 screenA106600Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05888_05920 : List CellEndpoint := [
  ⟨3570863,3849283⟩,
  ⟨3570774,3849200⟩,
  ⟨3570685,3849116⟩,
  ⟨3570596,3849033⟩,
  ⟨3570507,3848950⟩,
  ⟨3570417,3848867⟩,
  ⟨3570328,3848784⟩,
  ⟨3570239,3848701⟩,
  ⟨3570150,3848618⟩,
  ⟨3570061,3848534⟩,
  ⟨3569972,3848451⟩,
  ⟨3569883,3848368⟩,
  ⟨3569794,3848285⟩,
  ⟨3569705,3848202⟩,
  ⟨3569616,3848119⟩,
  ⟨3569527,3848036⟩,
  ⟨3569438,3847953⟩,
  ⟨3569349,3847870⟩,
  ⟨3569260,3847787⟩,
  ⟨3569171,3847704⟩,
  ⟨3569082,3847621⟩,
  ⟨3568993,3847538⟩,
  ⟨3568904,3847455⟩,
  ⟨3568816,3847372⟩,
  ⟨3568727,3847289⟩,
  ⟨3568638,3847207⟩,
  ⟨3568549,3847124⟩,
  ⟨3568460,3847041⟩,
  ⟨3568371,3846958⟩,
  ⟨3568283,3846875⟩,
  ⟨3568194,3846792⟩,
  ⟨3568105,3846709⟩
]

theorem screenA106600Block05888_05920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05888 screenA106600Boundary05920 screenA106600Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5888 screenA106600Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05920_05952 : List CellEndpoint := [
  ⟨3568016,3846627⟩,
  ⟨3567928,3846544⟩,
  ⟨3567839,3846461⟩,
  ⟨3567750,3846378⟩,
  ⟨3567661,3846295⟩,
  ⟨3567573,3846213⟩,
  ⟨3567484,3846130⟩,
  ⟨3567395,3846047⟩,
  ⟨3567307,3845964⟩,
  ⟨3567218,3845882⟩,
  ⟨3567129,3845799⟩,
  ⟨3567041,3845716⟩,
  ⟨3566952,3845634⟩,
  ⟨3566863,3845551⟩,
  ⟨3566775,3845468⟩,
  ⟨3566686,3845386⟩,
  ⟨3566598,3845303⟩,
  ⟨3566509,3845221⟩,
  ⟨3566421,3845138⟩,
  ⟨3566332,3845055⟩,
  ⟨3566244,3844973⟩,
  ⟨3566155,3844890⟩,
  ⟨3566067,3844808⟩,
  ⟨3565978,3844725⟩,
  ⟨3565890,3844643⟩,
  ⟨3565801,3844560⟩,
  ⟨3565713,3844478⟩,
  ⟨3565624,3844395⟩,
  ⟨3565536,3844313⟩,
  ⟨3565448,3844230⟩,
  ⟨3565359,3844148⟩,
  ⟨3565271,3844065⟩
]

theorem screenA106600Block05920_05952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05920 screenA106600Boundary05952 screenA106600Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5920 screenA106600Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05952_05984 : List CellEndpoint := [
  ⟨3565182,3843983⟩,
  ⟨3565094,3843900⟩,
  ⟨3565006,3843818⟩,
  ⟨3564917,3843736⟩,
  ⟨3564829,3843653⟩,
  ⟨3564741,3843571⟩,
  ⟨3564653,3843489⟩,
  ⟨3564564,3843406⟩,
  ⟨3564476,3843324⟩,
  ⟨3564388,3843242⟩,
  ⟨3564300,3843159⟩,
  ⟨3564211,3843077⟩,
  ⟨3564123,3842995⟩,
  ⟨3564035,3842913⟩,
  ⟨3563947,3842830⟩,
  ⟨3563859,3842748⟩,
  ⟨3563770,3842666⟩,
  ⟨3563682,3842584⟩,
  ⟨3563594,3842501⟩,
  ⟨3563506,3842419⟩,
  ⟨3563418,3842337⟩,
  ⟨3563330,3842255⟩,
  ⟨3563242,3842173⟩,
  ⟨3563154,3842091⟩,
  ⟨3563066,3842008⟩,
  ⟨3562978,3841926⟩,
  ⟨3562890,3841844⟩,
  ⟨3562802,3841762⟩,
  ⟨3562714,3841680⟩,
  ⟨3562626,3841598⟩,
  ⟨3562538,3841516⟩,
  ⟨3562450,3841434⟩
]

theorem screenA106600Block05952_05984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05952 screenA106600Boundary05984 screenA106600Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5952 screenA106600Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05984_06016 : List CellEndpoint := [
  ⟨3562362,3841352⟩,
  ⟨3562274,3841270⟩,
  ⟨3562186,3841188⟩,
  ⟨3562098,3841106⟩,
  ⟨3562010,3841024⟩,
  ⟨3561922,3840942⟩,
  ⟨3561834,3840860⟩,
  ⟨3561746,3840778⟩,
  ⟨3561659,3840696⟩,
  ⟨3561571,3840614⟩,
  ⟨3561483,3840532⟩,
  ⟨3561395,3840450⟩,
  ⟨3561307,3840368⟩,
  ⟨3561220,3840287⟩,
  ⟨3561132,3840205⟩,
  ⟨3561044,3840123⟩,
  ⟨3560956,3840041⟩,
  ⟨3560868,3839959⟩,
  ⟨3560781,3839877⟩,
  ⟨3560693,3839796⟩,
  ⟨3560605,3839714⟩,
  ⟨3560518,3839632⟩,
  ⟨3560430,3839550⟩,
  ⟨3560342,3839468⟩,
  ⟨3560255,3839387⟩,
  ⟨3560167,3839305⟩,
  ⟨3560079,3839223⟩,
  ⟨3559992,3839142⟩,
  ⟨3559904,3839060⟩,
  ⟨3559817,3838978⟩,
  ⟨3559729,3838896⟩,
  ⟨3559641,3838815⟩
]

theorem screenA106600Block05984_06016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05984 screenA106600Boundary06016 screenA106600Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5984 screenA106600Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06016_06048 : List CellEndpoint := [
  ⟨3559554,3838733⟩,
  ⟨3559466,3838652⟩,
  ⟨3559379,3838570⟩,
  ⟨3559291,3838488⟩,
  ⟨3559204,3838407⟩,
  ⟨3559116,3838325⟩,
  ⟨3559029,3838244⟩,
  ⟨3558941,3838162⟩,
  ⟨3558854,3838080⟩,
  ⟨3558767,3837999⟩,
  ⟨3558679,3837917⟩,
  ⟨3558592,3837836⟩,
  ⟨3558504,3837754⟩,
  ⟨3558417,3837673⟩,
  ⟨3558329,3837591⟩,
  ⟨3558242,3837510⟩,
  ⟨3558155,3837428⟩,
  ⟨3558067,3837347⟩,
  ⟨3557980,3837266⟩,
  ⟨3557893,3837184⟩,
  ⟨3557805,3837103⟩,
  ⟨3557718,3837021⟩,
  ⟨3557631,3836940⟩,
  ⟨3557544,3836859⟩,
  ⟨3557456,3836777⟩,
  ⟨3557369,3836696⟩,
  ⟨3557282,3836615⟩,
  ⟨3557195,3836533⟩,
  ⟨3557107,3836452⟩,
  ⟨3557020,3836371⟩,
  ⟨3556933,3836289⟩,
  ⟨3556846,3836208⟩
]

theorem screenA106600Block06016_06048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06016 screenA106600Boundary06048 screenA106600Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6016 screenA106600Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06048_06080 : List CellEndpoint := [
  ⟨3556759,3836127⟩,
  ⟨3556672,3836046⟩,
  ⟨3556584,3835964⟩,
  ⟨3556497,3835883⟩,
  ⟨3556410,3835802⟩,
  ⟨3556323,3835721⟩,
  ⟨3556236,3835639⟩,
  ⟨3556149,3835558⟩,
  ⟨3556062,3835477⟩,
  ⟨3555975,3835396⟩,
  ⟨3555888,3835315⟩,
  ⟨3555801,3835234⟩,
  ⟨3555714,3835153⟩,
  ⟨3555627,3835071⟩,
  ⟨3555540,3834990⟩,
  ⟨3555453,3834909⟩,
  ⟨3555366,3834828⟩,
  ⟨3555279,3834747⟩,
  ⟨3555192,3834666⟩,
  ⟨3555105,3834585⟩,
  ⟨3555018,3834504⟩,
  ⟨3554931,3834423⟩,
  ⟨3554844,3834342⟩,
  ⟨3554757,3834261⟩,
  ⟨3554671,3834180⟩,
  ⟨3554584,3834099⟩,
  ⟨3554497,3834018⟩,
  ⟨3554410,3833937⟩,
  ⟨3554323,3833856⟩,
  ⟨3554236,3833775⟩,
  ⟨3554150,3833694⟩,
  ⟨3554063,3833614⟩
]

theorem screenA106600Block06048_06080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06048 screenA106600Boundary06080 screenA106600Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6048 screenA106600Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06080_06112 : List CellEndpoint := [
  ⟨3553976,3833533⟩,
  ⟨3553889,3833452⟩,
  ⟨3553803,3833371⟩,
  ⟨3553716,3833290⟩,
  ⟨3553629,3833209⟩,
  ⟨3553542,3833128⟩,
  ⟨3553456,3833048⟩,
  ⟨3553369,3832967⟩,
  ⟨3553282,3832886⟩,
  ⟨3553196,3832805⟩,
  ⟨3553109,3832724⟩,
  ⟨3553023,3832644⟩,
  ⟨3552936,3832563⟩,
  ⟨3552849,3832482⟩,
  ⟨3552763,3832401⟩,
  ⟨3552676,3832321⟩,
  ⟨3552590,3832240⟩,
  ⟨3552503,3832159⟩,
  ⟨3552416,3832079⟩,
  ⟨3552330,3831998⟩,
  ⟨3552243,3831917⟩,
  ⟨3552157,3831837⟩,
  ⟨3552070,3831756⟩,
  ⟨3551984,3831676⟩,
  ⟨3551897,3831595⟩,
  ⟨3551811,3831514⟩,
  ⟨3551725,3831434⟩,
  ⟨3551638,3831353⟩,
  ⟨3551552,3831273⟩,
  ⟨3551465,3831192⟩,
  ⟨3551379,3831112⟩,
  ⟨3551292,3831031⟩
]

theorem screenA106600Block06080_06112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06080 screenA106600Boundary06112 screenA106600Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6080 screenA106600Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06112_06144 : List CellEndpoint := [
  ⟨3551206,3830951⟩,
  ⟨3551120,3830870⟩,
  ⟨3551033,3830790⟩,
  ⟨3550947,3830709⟩,
  ⟨3550861,3830629⟩,
  ⟨3550774,3830548⟩,
  ⟨3550688,3830468⟩,
  ⟨3550602,3830387⟩,
  ⟨3550515,3830307⟩,
  ⟨3550429,3830226⟩,
  ⟨3550343,3830146⟩,
  ⟨3550257,3830066⟩,
  ⟨3550170,3829985⟩,
  ⟨3550084,3829905⟩,
  ⟨3549998,3829825⟩,
  ⟨3549912,3829744⟩,
  ⟨3549826,3829664⟩,
  ⟨3549739,3829584⟩,
  ⟨3549653,3829503⟩,
  ⟨3549567,3829423⟩,
  ⟨3549481,3829343⟩,
  ⟨3549395,3829263⟩,
  ⟨3549309,3829182⟩,
  ⟨3549223,3829102⟩,
  ⟨3549136,3829022⟩,
  ⟨3549050,3828942⟩,
  ⟨3548964,3828861⟩,
  ⟨3548878,3828781⟩,
  ⟨3548792,3828701⟩,
  ⟨3548706,3828621⟩,
  ⟨3548620,3828541⟩,
  ⟨3548534,3828460⟩
]

theorem screenA106600Block06112_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06112 screenA106600Boundary06144 screenA106600Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6112 screenA106600Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05632_05696 : List CellEndpoint := screenA106600Rows05632_05664++screenA106600Rows05664_05696
theorem screenA106600Block05632_05696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05632 screenA106600Boundary05696 screenA106600Rows05632_05696 :=
  screenA106600Block05632_05664.append screenA106600Block05664_05696

def screenA106600Rows05696_05760 : List CellEndpoint := screenA106600Rows05696_05728++screenA106600Rows05728_05760
theorem screenA106600Block05696_05760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05696 screenA106600Boundary05760 screenA106600Rows05696_05760 :=
  screenA106600Block05696_05728.append screenA106600Block05728_05760

def screenA106600Rows05632_05760 : List CellEndpoint := screenA106600Rows05632_05696++screenA106600Rows05696_05760
theorem screenA106600Block05632_05760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05632 screenA106600Boundary05760 screenA106600Rows05632_05760 :=
  screenA106600Block05632_05696.append screenA106600Block05696_05760

def screenA106600Rows05760_05824 : List CellEndpoint := screenA106600Rows05760_05792++screenA106600Rows05792_05824
theorem screenA106600Block05760_05824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05760 screenA106600Boundary05824 screenA106600Rows05760_05824 :=
  screenA106600Block05760_05792.append screenA106600Block05792_05824

def screenA106600Rows05824_05888 : List CellEndpoint := screenA106600Rows05824_05856++screenA106600Rows05856_05888
theorem screenA106600Block05824_05888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05824 screenA106600Boundary05888 screenA106600Rows05824_05888 :=
  screenA106600Block05824_05856.append screenA106600Block05856_05888

def screenA106600Rows05760_05888 : List CellEndpoint := screenA106600Rows05760_05824++screenA106600Rows05824_05888
theorem screenA106600Block05760_05888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05760 screenA106600Boundary05888 screenA106600Rows05760_05888 :=
  screenA106600Block05760_05824.append screenA106600Block05824_05888

def screenA106600Rows05632_05888 : List CellEndpoint := screenA106600Rows05632_05760++screenA106600Rows05760_05888
theorem screenA106600Block05632_05888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05632 screenA106600Boundary05888 screenA106600Rows05632_05888 :=
  screenA106600Block05632_05760.append screenA106600Block05760_05888

def screenA106600Rows05888_05952 : List CellEndpoint := screenA106600Rows05888_05920++screenA106600Rows05920_05952
theorem screenA106600Block05888_05952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05888 screenA106600Boundary05952 screenA106600Rows05888_05952 :=
  screenA106600Block05888_05920.append screenA106600Block05920_05952

def screenA106600Rows05952_06016 : List CellEndpoint := screenA106600Rows05952_05984++screenA106600Rows05984_06016
theorem screenA106600Block05952_06016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05952 screenA106600Boundary06016 screenA106600Rows05952_06016 :=
  screenA106600Block05952_05984.append screenA106600Block05984_06016

def screenA106600Rows05888_06016 : List CellEndpoint := screenA106600Rows05888_05952++screenA106600Rows05952_06016
theorem screenA106600Block05888_06016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05888 screenA106600Boundary06016 screenA106600Rows05888_06016 :=
  screenA106600Block05888_05952.append screenA106600Block05952_06016

def screenA106600Rows06016_06080 : List CellEndpoint := screenA106600Rows06016_06048++screenA106600Rows06048_06080
theorem screenA106600Block06016_06080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06016 screenA106600Boundary06080 screenA106600Rows06016_06080 :=
  screenA106600Block06016_06048.append screenA106600Block06048_06080

def screenA106600Rows06080_06144 : List CellEndpoint := screenA106600Rows06080_06112++screenA106600Rows06112_06144
theorem screenA106600Block06080_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06080 screenA106600Boundary06144 screenA106600Rows06080_06144 :=
  screenA106600Block06080_06112.append screenA106600Block06112_06144

def screenA106600Rows06016_06144 : List CellEndpoint := screenA106600Rows06016_06080++screenA106600Rows06080_06144
theorem screenA106600Block06016_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06016 screenA106600Boundary06144 screenA106600Rows06016_06144 :=
  screenA106600Block06016_06080.append screenA106600Block06080_06144

def screenA106600Rows05888_06144 : List CellEndpoint := screenA106600Rows05888_06016++screenA106600Rows06016_06144
theorem screenA106600Block05888_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05888 screenA106600Boundary06144 screenA106600Rows05888_06144 :=
  screenA106600Block05888_06016.append screenA106600Block06016_06144

def screenA106600Rows05632_06144 : List CellEndpoint := screenA106600Rows05632_05888++screenA106600Rows05888_06144
theorem screenA106600Block05632_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05632 screenA106600Boundary06144 screenA106600Rows05632_06144 :=
  screenA106600Block05632_05888.append screenA106600Block05888_06144

end V8.RealModel.ScreenGrid
