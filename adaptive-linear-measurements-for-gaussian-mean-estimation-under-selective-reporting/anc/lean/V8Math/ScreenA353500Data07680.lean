import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows07680_07712 : List CellEndpoint := [
  ⟨3758680,4025457⟩,
  ⟨3758615,4025396⟩,
  ⟨3758549,4025335⟩,
  ⟨3758484,4025274⟩,
  ⟨3758419,4025212⟩,
  ⟨3758353,4025151⟩,
  ⟨3758288,4025090⟩,
  ⟨3758223,4025029⟩,
  ⟨3758157,4024967⟩,
  ⟨3758092,4024906⟩,
  ⟨3758027,4024845⟩,
  ⟨3757961,4024784⟩,
  ⟨3757896,4024723⟩,
  ⟨3757831,4024661⟩,
  ⟨3757766,4024600⟩,
  ⟨3757700,4024539⟩,
  ⟨3757635,4024478⟩,
  ⟨3757570,4024417⟩,
  ⟨3757505,4024356⟩,
  ⟨3757439,4024294⟩,
  ⟨3757374,4024233⟩,
  ⟨3757309,4024172⟩,
  ⟨3757244,4024111⟩,
  ⟨3757178,4024050⟩,
  ⟨3757113,4023989⟩,
  ⟨3757048,4023928⟩,
  ⟨3756983,4023867⟩,
  ⟨3756918,4023805⟩,
  ⟨3756852,4023744⟩,
  ⟨3756787,4023683⟩,
  ⟨3756722,4023622⟩,
  ⟨3756657,4023561⟩
]

theorem screenA353500Block07680_07712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07680 screenA353500Boundary07712 screenA353500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7680 screenA353500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07712_07744 : List CellEndpoint := [
  ⟨3756592,4023500⟩,
  ⟨3756527,4023439⟩,
  ⟨3756461,4023378⟩,
  ⟨3756396,4023317⟩,
  ⟨3756331,4023256⟩,
  ⟨3756266,4023195⟩,
  ⟨3756201,4023134⟩,
  ⟨3756136,4023073⟩,
  ⟨3756071,4023012⟩,
  ⟨3756006,4022951⟩,
  ⟨3755941,4022890⟩,
  ⟨3755876,4022829⟩,
  ⟨3755810,4022768⟩,
  ⟨3755745,4022707⟩,
  ⟨3755680,4022646⟩,
  ⟨3755615,4022585⟩,
  ⟨3755550,4022524⟩,
  ⟨3755485,4022463⟩,
  ⟨3755420,4022402⟩,
  ⟨3755355,4022341⟩,
  ⟨3755290,4022281⟩,
  ⟨3755225,4022220⟩,
  ⟨3755160,4022159⟩,
  ⟨3755095,4022098⟩,
  ⟨3755030,4022037⟩,
  ⟨3754965,4021976⟩,
  ⟨3754900,4021915⟩,
  ⟨3754835,4021854⟩,
  ⟨3754770,4021794⟩,
  ⟨3754705,4021733⟩,
  ⟨3754640,4021672⟩,
  ⟨3754576,4021611⟩
]

theorem screenA353500Block07712_07744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07712 screenA353500Boundary07744 screenA353500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7712 screenA353500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07744_07776 : List CellEndpoint := [
  ⟨3754511,4021550⟩,
  ⟨3754446,4021489⟩,
  ⟨3754381,4021429⟩,
  ⟨3754316,4021368⟩,
  ⟨3754251,4021307⟩,
  ⟨3754186,4021246⟩,
  ⟨3754121,4021185⟩,
  ⟨3754056,4021125⟩,
  ⟨3753992,4021064⟩,
  ⟨3753927,4021003⟩,
  ⟨3753862,4020942⟩,
  ⟨3753797,4020882⟩,
  ⟨3753732,4020821⟩,
  ⟨3753667,4020760⟩,
  ⟨3753603,4020699⟩,
  ⟨3753538,4020639⟩,
  ⟨3753473,4020578⟩,
  ⟨3753408,4020517⟩,
  ⟨3753343,4020457⟩,
  ⟨3753279,4020396⟩,
  ⟨3753214,4020335⟩,
  ⟨3753149,4020274⟩,
  ⟨3753084,4020214⟩,
  ⟨3753019,4020153⟩,
  ⟨3752955,4020092⟩,
  ⟨3752890,4020032⟩,
  ⟨3752825,4019971⟩,
  ⟨3752761,4019911⟩,
  ⟨3752696,4019850⟩,
  ⟨3752631,4019789⟩,
  ⟨3752566,4019729⟩,
  ⟨3752502,4019668⟩
]

theorem screenA353500Block07744_07776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07744 screenA353500Boundary07776 screenA353500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7744 screenA353500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07776_07808 : List CellEndpoint := [
  ⟨3752437,4019607⟩,
  ⟨3752372,4019547⟩,
  ⟨3752308,4019486⟩,
  ⟨3752243,4019426⟩,
  ⟨3752178,4019365⟩,
  ⟨3752114,4019305⟩,
  ⟨3752049,4019244⟩,
  ⟨3751984,4019183⟩,
  ⟨3751920,4019123⟩,
  ⟨3751855,4019062⟩,
  ⟨3751790,4019002⟩,
  ⟨3751726,4018941⟩,
  ⟨3751661,4018881⟩,
  ⟨3751597,4018820⟩,
  ⟨3751532,4018760⟩,
  ⟨3751467,4018699⟩,
  ⟨3751403,4018639⟩,
  ⟨3751338,4018578⟩,
  ⟨3751274,4018518⟩,
  ⟨3751209,4018457⟩,
  ⟨3751145,4018397⟩,
  ⟨3751080,4018336⟩,
  ⟨3751016,4018276⟩,
  ⟨3750951,4018215⟩,
  ⟨3750887,4018155⟩,
  ⟨3750822,4018095⟩,
  ⟨3750757,4018034⟩,
  ⟨3750693,4017974⟩,
  ⟨3750628,4017913⟩,
  ⟨3750564,4017853⟩,
  ⟨3750500,4017793⟩,
  ⟨3750435,4017732⟩
]

theorem screenA353500Block07776_07808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07776 screenA353500Boundary07808 screenA353500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7776 screenA353500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07808_07840 : List CellEndpoint := [
  ⟨3750371,4017672⟩,
  ⟨3750306,4017611⟩,
  ⟨3750242,4017551⟩,
  ⟨3750177,4017491⟩,
  ⟨3750113,4017430⟩,
  ⟨3750048,4017370⟩,
  ⟨3749984,4017310⟩,
  ⟨3749920,4017249⟩,
  ⟨3749855,4017189⟩,
  ⟨3749791,4017129⟩,
  ⟨3749726,4017068⟩,
  ⟨3749662,4017008⟩,
  ⟨3749598,4016948⟩,
  ⟨3749533,4016888⟩,
  ⟨3749469,4016827⟩,
  ⟨3749404,4016767⟩,
  ⟨3749340,4016707⟩,
  ⟨3749276,4016646⟩,
  ⟨3749211,4016586⟩,
  ⟨3749147,4016526⟩,
  ⟨3749083,4016466⟩,
  ⟨3749018,4016405⟩,
  ⟨3748954,4016345⟩,
  ⟨3748890,4016285⟩,
  ⟨3748826,4016225⟩,
  ⟨3748761,4016165⟩,
  ⟨3748697,4016104⟩,
  ⟨3748633,4016044⟩,
  ⟨3748568,4015984⟩,
  ⟨3748504,4015924⟩,
  ⟨3748440,4015864⟩,
  ⟨3748376,4015803⟩
]

theorem screenA353500Block07808_07840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07808 screenA353500Boundary07840 screenA353500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7808 screenA353500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07840_07872 : List CellEndpoint := [
  ⟨3748311,4015743⟩,
  ⟨3748247,4015683⟩,
  ⟨3748183,4015623⟩,
  ⟨3748119,4015563⟩,
  ⟨3748055,4015503⟩,
  ⟨3747990,4015443⟩,
  ⟨3747926,4015382⟩,
  ⟨3747862,4015322⟩,
  ⟨3747798,4015262⟩,
  ⟨3747734,4015202⟩,
  ⟨3747669,4015142⟩,
  ⟨3747605,4015082⟩,
  ⟨3747541,4015022⟩,
  ⟨3747477,4014962⟩,
  ⟨3747413,4014902⟩,
  ⟨3747349,4014842⟩,
  ⟨3747285,4014782⟩,
  ⟨3747220,4014722⟩,
  ⟨3747156,4014662⟩,
  ⟨3747092,4014602⟩,
  ⟨3747028,4014542⟩,
  ⟨3746964,4014481⟩,
  ⟨3746900,4014421⟩,
  ⟨3746836,4014361⟩,
  ⟨3746772,4014301⟩,
  ⟨3746708,4014242⟩,
  ⟨3746644,4014182⟩,
  ⟨3746580,4014122⟩,
  ⟨3746516,4014062⟩,
  ⟨3746452,4014002⟩,
  ⟨3746387,4013942⟩,
  ⟨3746323,4013882⟩
]

theorem screenA353500Block07840_07872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07840 screenA353500Boundary07872 screenA353500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7840 screenA353500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07872_07904 : List CellEndpoint := [
  ⟨3746259,4013822⟩,
  ⟨3746195,4013762⟩,
  ⟨3746131,4013702⟩,
  ⟨3746067,4013642⟩,
  ⟨3746003,4013582⟩,
  ⟨3745940,4013522⟩,
  ⟨3745876,4013462⟩,
  ⟨3745812,4013402⟩,
  ⟨3745748,4013342⟩,
  ⟨3745684,4013283⟩,
  ⟨3745620,4013223⟩,
  ⟨3745556,4013163⟩,
  ⟨3745492,4013103⟩,
  ⟨3745428,4013043⟩,
  ⟨3745364,4012983⟩,
  ⟨3745300,4012923⟩,
  ⟨3745236,4012864⟩,
  ⟨3745172,4012804⟩,
  ⟨3745108,4012744⟩,
  ⟨3745045,4012684⟩,
  ⟨3744981,4012624⟩,
  ⟨3744917,4012565⟩,
  ⟨3744853,4012505⟩,
  ⟨3744789,4012445⟩,
  ⟨3744725,4012385⟩,
  ⟨3744661,4012325⟩,
  ⟨3744598,4012266⟩,
  ⟨3744534,4012206⟩,
  ⟨3744470,4012146⟩,
  ⟨3744406,4012086⟩,
  ⟨3744342,4012027⟩,
  ⟨3744278,4011967⟩
]

theorem screenA353500Block07872_07904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07872 screenA353500Boundary07904 screenA353500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7872 screenA353500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07904_07936 : List CellEndpoint := [
  ⟨3744215,4011907⟩,
  ⟨3744151,4011848⟩,
  ⟨3744087,4011788⟩,
  ⟨3744023,4011728⟩,
  ⟨3743960,4011668⟩,
  ⟨3743896,4011609⟩,
  ⟨3743832,4011549⟩,
  ⟨3743768,4011489⟩,
  ⟨3743705,4011430⟩,
  ⟨3743641,4011370⟩,
  ⟨3743577,4011310⟩,
  ⟨3743513,4011251⟩,
  ⟨3743450,4011191⟩,
  ⟨3743386,4011131⟩,
  ⟨3743322,4011072⟩,
  ⟨3743259,4011012⟩,
  ⟨3743195,4010953⟩,
  ⟨3743131,4010893⟩,
  ⟨3743068,4010833⟩,
  ⟨3743004,4010774⟩,
  ⟨3742940,4010714⟩,
  ⟨3742877,4010655⟩,
  ⟨3742813,4010595⟩,
  ⟨3742749,4010535⟩,
  ⟨3742686,4010476⟩,
  ⟨3742622,4010416⟩,
  ⟨3742559,4010357⟩,
  ⟨3742495,4010297⟩,
  ⟨3742431,4010238⟩,
  ⟨3742368,4010178⟩,
  ⟨3742304,4010119⟩,
  ⟨3742241,4010059⟩
]

theorem screenA353500Block07904_07936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07904 screenA353500Boundary07936 screenA353500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7904 screenA353500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07936_07968 : List CellEndpoint := [
  ⟨3742177,4010000⟩,
  ⟨3742113,4009940⟩,
  ⟨3742050,4009881⟩,
  ⟨3741986,4009821⟩,
  ⟨3741923,4009762⟩,
  ⟨3741859,4009702⟩,
  ⟨3741796,4009643⟩,
  ⟨3741732,4009583⟩,
  ⟨3741669,4009524⟩,
  ⟨3741605,4009464⟩,
  ⟨3741542,4009405⟩,
  ⟨3741478,4009345⟩,
  ⟨3741415,4009286⟩,
  ⟨3741351,4009227⟩,
  ⟨3741288,4009167⟩,
  ⟨3741224,4009108⟩,
  ⟨3741161,4009048⟩,
  ⟨3741097,4008989⟩,
  ⟨3741034,4008930⟩,
  ⟨3740970,4008870⟩,
  ⟨3740907,4008811⟩,
  ⟨3740844,4008751⟩,
  ⟨3740780,4008692⟩,
  ⟨3740717,4008633⟩,
  ⟨3740653,4008573⟩,
  ⟨3740590,4008514⟩,
  ⟨3740526,4008455⟩,
  ⟨3740463,4008395⟩,
  ⟨3740400,4008336⟩,
  ⟨3740336,4008277⟩,
  ⟨3740273,4008217⟩,
  ⟨3740210,4008158⟩
]

theorem screenA353500Block07936_07968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07936 screenA353500Boundary07968 screenA353500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7936 screenA353500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07968_08000 : List CellEndpoint := [
  ⟨3740146,4008099⟩,
  ⟨3740083,4008040⟩,
  ⟨3740020,4007980⟩,
  ⟨3739956,4007921⟩,
  ⟨3739893,4007862⟩,
  ⟨3739830,4007802⟩,
  ⟨3739766,4007743⟩,
  ⟨3739703,4007684⟩,
  ⟨3739640,4007625⟩,
  ⟨3739576,4007565⟩,
  ⟨3739513,4007506⟩,
  ⟨3739450,4007447⟩,
  ⟨3739387,4007388⟩,
  ⟨3739323,4007329⟩,
  ⟨3739260,4007269⟩,
  ⟨3739197,4007210⟩,
  ⟨3739133,4007151⟩,
  ⟨3739070,4007092⟩,
  ⟨3739007,4007033⟩,
  ⟨3738944,4006973⟩,
  ⟨3738881,4006914⟩,
  ⟨3738817,4006855⟩,
  ⟨3738754,4006796⟩,
  ⟨3738691,4006737⟩,
  ⟨3738628,4006678⟩,
  ⟨3738565,4006619⟩,
  ⟨3738501,4006559⟩,
  ⟨3738438,4006500⟩,
  ⟨3738375,4006441⟩,
  ⟨3738312,4006382⟩,
  ⟨3738249,4006323⟩,
  ⟨3738186,4006264⟩
]

theorem screenA353500Block07968_08000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07968 screenA353500Boundary08000 screenA353500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7968 screenA353500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08000_08032 : List CellEndpoint := [
  ⟨3738123,4006205⟩,
  ⟨3738059,4006146⟩,
  ⟨3737996,4006087⟩,
  ⟨3737933,4006028⟩,
  ⟨3737870,4005969⟩,
  ⟨3737807,4005910⟩,
  ⟨3737744,4005850⟩,
  ⟨3737681,4005791⟩,
  ⟨3737618,4005732⟩,
  ⟨3737555,4005673⟩,
  ⟨3737492,4005614⟩,
  ⟨3737428,4005555⟩,
  ⟨3737365,4005496⟩,
  ⟨3737302,4005437⟩,
  ⟨3737239,4005378⟩,
  ⟨3737176,4005319⟩,
  ⟨3737113,4005260⟩,
  ⟨3737050,4005201⟩,
  ⟨3736987,4005142⟩,
  ⟨3736924,4005084⟩,
  ⟨3736861,4005025⟩,
  ⟨3736798,4004966⟩,
  ⟨3736735,4004907⟩,
  ⟨3736672,4004848⟩,
  ⟨3736609,4004789⟩,
  ⟨3736546,4004730⟩,
  ⟨3736483,4004671⟩,
  ⟨3736420,4004612⟩,
  ⟨3736357,4004553⟩,
  ⟨3736294,4004494⟩,
  ⟨3736232,4004435⟩,
  ⟨3736169,4004377⟩
]

theorem screenA353500Block08000_08032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08000 screenA353500Boundary08032 screenA353500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8000 screenA353500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08032_08064 : List CellEndpoint := [
  ⟨3736106,4004318⟩,
  ⟨3736043,4004259⟩,
  ⟨3735980,4004200⟩,
  ⟨3735917,4004141⟩,
  ⟨3735854,4004082⟩,
  ⟨3735791,4004023⟩,
  ⟨3735728,4003965⟩,
  ⟨3735665,4003906⟩,
  ⟨3735603,4003847⟩,
  ⟨3735540,4003788⟩,
  ⟨3735477,4003729⟩,
  ⟨3735414,4003670⟩,
  ⟨3735351,4003612⟩,
  ⟨3735288,4003553⟩,
  ⟨3735226,4003494⟩,
  ⟨3735163,4003435⟩,
  ⟨3735100,4003377⟩,
  ⟨3735037,4003318⟩,
  ⟨3734974,4003259⟩,
  ⟨3734912,4003200⟩,
  ⟨3734849,4003142⟩,
  ⟨3734786,4003083⟩,
  ⟨3734723,4003024⟩,
  ⟨3734660,4002965⟩,
  ⟨3734598,4002907⟩,
  ⟨3734535,4002848⟩,
  ⟨3734472,4002789⟩,
  ⟨3734409,4002731⟩,
  ⟨3734347,4002672⟩,
  ⟨3734284,4002613⟩,
  ⟨3734221,4002554⟩,
  ⟨3734158,4002496⟩
]

theorem screenA353500Block08032_08064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08032 screenA353500Boundary08064 screenA353500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8032 screenA353500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08064_08096 : List CellEndpoint := [
  ⟨3734096,4002437⟩,
  ⟨3734033,4002379⟩,
  ⟨3733970,4002320⟩,
  ⟨3733908,4002261⟩,
  ⟨3733845,4002203⟩,
  ⟨3733782,4002144⟩,
  ⟨3733720,4002085⟩,
  ⟨3733657,4002027⟩,
  ⟨3733594,4001968⟩,
  ⟨3733532,4001909⟩,
  ⟨3733469,4001851⟩,
  ⟨3733406,4001792⟩,
  ⟨3733344,4001734⟩,
  ⟨3733281,4001675⟩,
  ⟨3733219,4001617⟩,
  ⟨3733156,4001558⟩,
  ⟨3733093,4001499⟩,
  ⟨3733031,4001441⟩,
  ⟨3732968,4001382⟩,
  ⟨3732906,4001324⟩,
  ⟨3732843,4001265⟩,
  ⟨3732780,4001207⟩,
  ⟨3732718,4001148⟩,
  ⟨3732655,4001090⟩,
  ⟨3732593,4001031⟩,
  ⟨3732530,4000973⟩,
  ⟨3732468,4000914⟩,
  ⟨3732405,4000856⟩,
  ⟨3732343,4000797⟩,
  ⟨3732280,4000739⟩,
  ⟨3732218,4000680⟩,
  ⟨3732155,4000622⟩
]

theorem screenA353500Block08064_08096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08064 screenA353500Boundary08096 screenA353500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8064 screenA353500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08096_08128 : List CellEndpoint := [
  ⟨3732093,4000563⟩,
  ⟨3732030,4000505⟩,
  ⟨3731968,4000446⟩,
  ⟨3731905,4000388⟩,
  ⟨3731843,4000330⟩,
  ⟨3731780,4000271⟩,
  ⟨3731718,4000213⟩,
  ⟨3731655,4000154⟩,
  ⟨3731593,4000096⟩,
  ⟨3731530,4000037⟩,
  ⟨3731468,3999979⟩,
  ⟨3731405,3999921⟩,
  ⟨3731343,3999862⟩,
  ⟨3731281,3999804⟩,
  ⟨3731218,3999746⟩,
  ⟨3731156,3999687⟩,
  ⟨3731093,3999629⟩,
  ⟨3731031,3999571⟩,
  ⟨3730969,3999512⟩,
  ⟨3730906,3999454⟩,
  ⟨3730844,3999396⟩,
  ⟨3730782,3999337⟩,
  ⟨3730719,3999279⟩,
  ⟨3730657,3999221⟩,
  ⟨3730595,3999162⟩,
  ⟨3730532,3999104⟩,
  ⟨3730470,3999046⟩,
  ⟨3730408,3998987⟩,
  ⟨3730345,3998929⟩,
  ⟨3730283,3998871⟩,
  ⟨3730221,3998813⟩,
  ⟨3730158,3998754⟩
]

theorem screenA353500Block08096_08128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08096 screenA353500Boundary08128 screenA353500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8096 screenA353500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08128_08160 : List CellEndpoint := [
  ⟨3730096,3998696⟩,
  ⟨3730034,3998638⟩,
  ⟨3729972,3998580⟩,
  ⟨3729909,3998521⟩,
  ⟨3729847,3998463⟩,
  ⟨3729785,3998405⟩,
  ⟨3729722,3998347⟩,
  ⟨3729660,3998288⟩,
  ⟨3729598,3998230⟩,
  ⟨3729536,3998172⟩,
  ⟨3729474,3998114⟩,
  ⟨3729411,3998056⟩,
  ⟨3729349,3997998⟩,
  ⟨3729287,3997939⟩,
  ⟨3729225,3997881⟩,
  ⟨3729163,3997823⟩,
  ⟨3729100,3997765⟩,
  ⟨3729038,3997707⟩,
  ⟨3728976,3997649⟩,
  ⟨3728914,3997591⟩,
  ⟨3728852,3997532⟩,
  ⟨3728790,3997474⟩,
  ⟨3728727,3997416⟩,
  ⟨3728665,3997358⟩,
  ⟨3728603,3997300⟩,
  ⟨3728541,3997242⟩,
  ⟨3728479,3997184⟩,
  ⟨3728417,3997126⟩,
  ⟨3728355,3997068⟩,
  ⟨3728293,3997010⟩,
  ⟨3728231,3996951⟩,
  ⟨3728168,3996893⟩
]

theorem screenA353500Block08128_08160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08128 screenA353500Boundary08160 screenA353500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8128 screenA353500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08160_08192 : List CellEndpoint := [
  ⟨3728106,3996835⟩,
  ⟨3728044,3996777⟩,
  ⟨3727982,3996719⟩,
  ⟨3727920,3996661⟩,
  ⟨3727858,3996603⟩,
  ⟨3727796,3996545⟩,
  ⟨3727734,3996487⟩,
  ⟨3727672,3996429⟩,
  ⟨3727610,3996371⟩,
  ⟨3727548,3996313⟩,
  ⟨3727486,3996255⟩,
  ⟨3727424,3996197⟩,
  ⟨3727362,3996139⟩,
  ⟨3727300,3996081⟩,
  ⟨3727238,3996023⟩,
  ⟨3727176,3995965⟩,
  ⟨3727114,3995907⟩,
  ⟨3727052,3995850⟩,
  ⟨3726990,3995792⟩,
  ⟨3726928,3995734⟩,
  ⟨3726866,3995676⟩,
  ⟨3726804,3995618⟩,
  ⟨3726742,3995560⟩,
  ⟨3726680,3995502⟩,
  ⟨3726618,3995444⟩,
  ⟨3726556,3995386⟩,
  ⟨3726495,3995328⟩,
  ⟨3726433,3995271⟩,
  ⟨3726371,3995213⟩,
  ⟨3726309,3995155⟩,
  ⟨3726247,3995097⟩,
  ⟨3726185,3995039⟩
]

theorem screenA353500Block08160_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08160 screenA353500Boundary08192 screenA353500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8160 screenA353500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07680_07744 : List CellEndpoint := screenA353500Rows07680_07712++screenA353500Rows07712_07744
theorem screenA353500Block07680_07744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07680 screenA353500Boundary07744 screenA353500Rows07680_07744 :=
  screenA353500Block07680_07712.append screenA353500Block07712_07744

def screenA353500Rows07744_07808 : List CellEndpoint := screenA353500Rows07744_07776++screenA353500Rows07776_07808
theorem screenA353500Block07744_07808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07744 screenA353500Boundary07808 screenA353500Rows07744_07808 :=
  screenA353500Block07744_07776.append screenA353500Block07776_07808

def screenA353500Rows07680_07808 : List CellEndpoint := screenA353500Rows07680_07744++screenA353500Rows07744_07808
theorem screenA353500Block07680_07808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07680 screenA353500Boundary07808 screenA353500Rows07680_07808 :=
  screenA353500Block07680_07744.append screenA353500Block07744_07808

def screenA353500Rows07808_07872 : List CellEndpoint := screenA353500Rows07808_07840++screenA353500Rows07840_07872
theorem screenA353500Block07808_07872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07808 screenA353500Boundary07872 screenA353500Rows07808_07872 :=
  screenA353500Block07808_07840.append screenA353500Block07840_07872

def screenA353500Rows07872_07936 : List CellEndpoint := screenA353500Rows07872_07904++screenA353500Rows07904_07936
theorem screenA353500Block07872_07936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07872 screenA353500Boundary07936 screenA353500Rows07872_07936 :=
  screenA353500Block07872_07904.append screenA353500Block07904_07936

def screenA353500Rows07808_07936 : List CellEndpoint := screenA353500Rows07808_07872++screenA353500Rows07872_07936
theorem screenA353500Block07808_07936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07808 screenA353500Boundary07936 screenA353500Rows07808_07936 :=
  screenA353500Block07808_07872.append screenA353500Block07872_07936

def screenA353500Rows07680_07936 : List CellEndpoint := screenA353500Rows07680_07808++screenA353500Rows07808_07936
theorem screenA353500Block07680_07936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07680 screenA353500Boundary07936 screenA353500Rows07680_07936 :=
  screenA353500Block07680_07808.append screenA353500Block07808_07936

def screenA353500Rows07936_08000 : List CellEndpoint := screenA353500Rows07936_07968++screenA353500Rows07968_08000
theorem screenA353500Block07936_08000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07936 screenA353500Boundary08000 screenA353500Rows07936_08000 :=
  screenA353500Block07936_07968.append screenA353500Block07968_08000

def screenA353500Rows08000_08064 : List CellEndpoint := screenA353500Rows08000_08032++screenA353500Rows08032_08064
theorem screenA353500Block08000_08064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08000 screenA353500Boundary08064 screenA353500Rows08000_08064 :=
  screenA353500Block08000_08032.append screenA353500Block08032_08064

def screenA353500Rows07936_08064 : List CellEndpoint := screenA353500Rows07936_08000++screenA353500Rows08000_08064
theorem screenA353500Block07936_08064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07936 screenA353500Boundary08064 screenA353500Rows07936_08064 :=
  screenA353500Block07936_08000.append screenA353500Block08000_08064

def screenA353500Rows08064_08128 : List CellEndpoint := screenA353500Rows08064_08096++screenA353500Rows08096_08128
theorem screenA353500Block08064_08128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08064 screenA353500Boundary08128 screenA353500Rows08064_08128 :=
  screenA353500Block08064_08096.append screenA353500Block08096_08128

def screenA353500Rows08128_08192 : List CellEndpoint := screenA353500Rows08128_08160++screenA353500Rows08160_08192
theorem screenA353500Block08128_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08128 screenA353500Boundary08192 screenA353500Rows08128_08192 :=
  screenA353500Block08128_08160.append screenA353500Block08160_08192

def screenA353500Rows08064_08192 : List CellEndpoint := screenA353500Rows08064_08128++screenA353500Rows08128_08192
theorem screenA353500Block08064_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08064 screenA353500Boundary08192 screenA353500Rows08064_08192 :=
  screenA353500Block08064_08128.append screenA353500Block08128_08192

def screenA353500Rows07936_08192 : List CellEndpoint := screenA353500Rows07936_08064++screenA353500Rows08064_08192
theorem screenA353500Block07936_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07936 screenA353500Boundary08192 screenA353500Rows07936_08192 :=
  screenA353500Block07936_08064.append screenA353500Block08064_08192

def screenA353500Rows07680_08192 : List CellEndpoint := screenA353500Rows07680_07936++screenA353500Rows07936_08192
theorem screenA353500Block07680_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07680 screenA353500Boundary08192 screenA353500Rows07680_08192 :=
  screenA353500Block07680_07936.append screenA353500Block07936_08192

end V8.RealModel.ScreenGrid
