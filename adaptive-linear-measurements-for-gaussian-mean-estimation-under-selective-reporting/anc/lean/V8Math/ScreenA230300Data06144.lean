import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows06144_06176 : List CellEndpoint := [
  ⟨3757148,4023876⟩,
  ⟨3757067,4023799⟩,
  ⟨3756985,4023723⟩,
  ⟨3756904,4023646⟩,
  ⟨3756822,4023570⟩,
  ⟨3756741,4023493⟩,
  ⟨3756659,4023417⟩,
  ⟨3756578,4023340⟩,
  ⟨3756496,4023263⟩,
  ⟨3756415,4023187⟩,
  ⟨3756333,4023110⟩,
  ⟨3756252,4023034⟩,
  ⟨3756170,4022957⟩,
  ⟨3756089,4022881⟩,
  ⟨3756007,4022804⟩,
  ⟨3755926,4022728⟩,
  ⟨3755845,4022652⟩,
  ⟨3755763,4022575⟩,
  ⟨3755682,4022499⟩,
  ⟨3755601,4022422⟩,
  ⟨3755519,4022346⟩,
  ⟨3755438,4022269⟩,
  ⟨3755357,4022193⟩,
  ⟨3755275,4022117⟩,
  ⟨3755194,4022040⟩,
  ⟨3755113,4021964⟩,
  ⟨3755031,4021888⟩,
  ⟨3754950,4021811⟩,
  ⟨3754869,4021735⟩,
  ⟨3754788,4021659⟩,
  ⟨3754706,4021582⟩,
  ⟨3754625,4021506⟩
]

theorem screenA230300Block06144_06176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary06176 screenA230300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6144 screenA230300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06176_06208 : List CellEndpoint := [
  ⟨3754544,4021430⟩,
  ⟨3754463,4021354⟩,
  ⟨3754381,4021277⟩,
  ⟨3754300,4021201⟩,
  ⟨3754219,4021125⟩,
  ⟨3754138,4021049⟩,
  ⟨3754057,4020972⟩,
  ⟨3753976,4020896⟩,
  ⟨3753895,4020820⟩,
  ⟨3753813,4020744⟩,
  ⟨3753732,4020668⟩,
  ⟨3753651,4020592⟩,
  ⟨3753570,4020515⟩,
  ⟨3753489,4020439⟩,
  ⟨3753408,4020363⟩,
  ⟨3753327,4020287⟩,
  ⟨3753246,4020211⟩,
  ⟨3753165,4020135⟩,
  ⟨3753084,4020059⟩,
  ⟨3753003,4019983⟩,
  ⟨3752922,4019907⟩,
  ⟨3752841,4019831⟩,
  ⟨3752760,4019755⟩,
  ⟨3752679,4019679⟩,
  ⟨3752598,4019603⟩,
  ⟨3752517,4019527⟩,
  ⟨3752436,4019451⟩,
  ⟨3752355,4019375⟩,
  ⟨3752275,4019299⟩,
  ⟨3752194,4019223⟩,
  ⟨3752113,4019147⟩,
  ⟨3752032,4019071⟩
]

theorem screenA230300Block06176_06208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06176 screenA230300Boundary06208 screenA230300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6176 screenA230300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06208_06240 : List CellEndpoint := [
  ⟨3751951,4018995⟩,
  ⟨3751870,4018919⟩,
  ⟨3751789,4018843⟩,
  ⟨3751709,4018767⟩,
  ⟨3751628,4018691⟩,
  ⟨3751547,4018615⟩,
  ⟨3751466,4018540⟩,
  ⟨3751386,4018464⟩,
  ⟨3751305,4018388⟩,
  ⟨3751224,4018312⟩,
  ⟨3751143,4018236⟩,
  ⟨3751063,4018161⟩,
  ⟨3750982,4018085⟩,
  ⟨3750901,4018009⟩,
  ⟨3750820,4017933⟩,
  ⟨3750740,4017857⟩,
  ⟨3750659,4017782⟩,
  ⟨3750578,4017706⟩,
  ⟨3750498,4017630⟩,
  ⟨3750417,4017555⟩,
  ⟨3750337,4017479⟩,
  ⟨3750256,4017403⟩,
  ⟨3750175,4017327⟩,
  ⟨3750095,4017252⟩,
  ⟨3750014,4017176⟩,
  ⟨3749934,4017100⟩,
  ⟨3749853,4017025⟩,
  ⟨3749773,4016949⟩,
  ⟨3749692,4016874⟩,
  ⟨3749611,4016798⟩,
  ⟨3749531,4016722⟩,
  ⟨3749450,4016647⟩
]

theorem screenA230300Block06208_06240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06208 screenA230300Boundary06240 screenA230300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6208 screenA230300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06240_06272 : List CellEndpoint := [
  ⟨3749370,4016571⟩,
  ⟨3749290,4016496⟩,
  ⟨3749209,4016420⟩,
  ⟨3749129,4016345⟩,
  ⟨3749048,4016269⟩,
  ⟨3748968,4016194⟩,
  ⟨3748887,4016118⟩,
  ⟨3748807,4016043⟩,
  ⟨3748726,4015967⟩,
  ⟨3748646,4015892⟩,
  ⟨3748566,4015816⟩,
  ⟨3748485,4015741⟩,
  ⟨3748405,4015665⟩,
  ⟨3748325,4015590⟩,
  ⟨3748244,4015514⟩,
  ⟨3748164,4015439⟩,
  ⟨3748084,4015364⟩,
  ⟨3748003,4015288⟩,
  ⟨3747923,4015213⟩,
  ⟨3747843,4015137⟩,
  ⟨3747763,4015062⟩,
  ⟨3747682,4014987⟩,
  ⟨3747602,4014911⟩,
  ⟨3747522,4014836⟩,
  ⟨3747442,4014761⟩,
  ⟨3747361,4014685⟩,
  ⟨3747281,4014610⟩,
  ⟨3747201,4014535⟩,
  ⟨3747121,4014460⟩,
  ⟨3747041,4014384⟩,
  ⟨3746961,4014309⟩,
  ⟨3746880,4014234⟩
]

theorem screenA230300Block06240_06272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06240 screenA230300Boundary06272 screenA230300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6240 screenA230300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06272_06304 : List CellEndpoint := [
  ⟨3746800,4014159⟩,
  ⟨3746720,4014083⟩,
  ⟨3746640,4014008⟩,
  ⟨3746560,4013933⟩,
  ⟨3746480,4013858⟩,
  ⟨3746400,4013783⟩,
  ⟨3746320,4013707⟩,
  ⟨3746240,4013632⟩,
  ⟨3746160,4013557⟩,
  ⟨3746080,4013482⟩,
  ⟨3746000,4013407⟩,
  ⟨3745920,4013332⟩,
  ⟨3745840,4013257⟩,
  ⟨3745760,4013182⟩,
  ⟨3745680,4013107⟩,
  ⟨3745600,4013031⟩,
  ⟨3745520,4012956⟩,
  ⟨3745440,4012881⟩,
  ⟨3745360,4012806⟩,
  ⟨3745280,4012731⟩,
  ⟨3745200,4012656⟩,
  ⟨3745120,4012581⟩,
  ⟨3745040,4012506⟩,
  ⟨3744960,4012431⟩,
  ⟨3744881,4012356⟩,
  ⟨3744801,4012281⟩,
  ⟨3744721,4012206⟩,
  ⟨3744641,4012131⟩,
  ⟨3744561,4012057⟩,
  ⟨3744481,4011982⟩,
  ⟨3744402,4011907⟩,
  ⟨3744322,4011832⟩
]

theorem screenA230300Block06272_06304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06272 screenA230300Boundary06304 screenA230300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6272 screenA230300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06304_06336 : List CellEndpoint := [
  ⟨3744242,4011757⟩,
  ⟨3744162,4011682⟩,
  ⟨3744083,4011607⟩,
  ⟨3744003,4011532⟩,
  ⟨3743923,4011457⟩,
  ⟨3743843,4011383⟩,
  ⟨3743764,4011308⟩,
  ⟨3743684,4011233⟩,
  ⟨3743604,4011158⟩,
  ⟨3743525,4011083⟩,
  ⟨3743445,4011009⟩,
  ⟨3743365,4010934⟩,
  ⟨3743286,4010859⟩,
  ⟨3743206,4010784⟩,
  ⟨3743126,4010710⟩,
  ⟨3743047,4010635⟩,
  ⟨3742967,4010560⟩,
  ⟨3742888,4010485⟩,
  ⟨3742808,4010411⟩,
  ⟨3742728,4010336⟩,
  ⟨3742649,4010261⟩,
  ⟨3742569,4010187⟩,
  ⟨3742490,4010112⟩,
  ⟨3742410,4010037⟩,
  ⟨3742331,4009963⟩,
  ⟨3742251,4009888⟩,
  ⟨3742172,4009814⟩,
  ⟨3742092,4009739⟩,
  ⟨3742013,4009664⟩,
  ⟨3741933,4009590⟩,
  ⟨3741854,4009515⟩,
  ⟨3741775,4009441⟩
]

theorem screenA230300Block06304_06336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06304 screenA230300Boundary06336 screenA230300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6304 screenA230300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06336_06368 : List CellEndpoint := [
  ⟨3741695,4009366⟩,
  ⟨3741616,4009292⟩,
  ⟨3741536,4009217⟩,
  ⟨3741457,4009143⟩,
  ⟨3741378,4009068⟩,
  ⟨3741298,4008994⟩,
  ⟨3741219,4008919⟩,
  ⟨3741139,4008845⟩,
  ⟨3741060,4008770⟩,
  ⟨3740981,4008696⟩,
  ⟨3740902,4008621⟩,
  ⟨3740822,4008547⟩,
  ⟨3740743,4008472⟩,
  ⟨3740664,4008398⟩,
  ⟨3740584,4008324⟩,
  ⟨3740505,4008249⟩,
  ⟨3740426,4008175⟩,
  ⟨3740347,4008100⟩,
  ⟨3740267,4008026⟩,
  ⟨3740188,4007952⟩,
  ⟨3740109,4007877⟩,
  ⟨3740030,4007803⟩,
  ⟨3739951,4007729⟩,
  ⟨3739871,4007654⟩,
  ⟨3739792,4007580⟩,
  ⟨3739713,4007506⟩,
  ⟨3739634,4007432⟩,
  ⟨3739555,4007357⟩,
  ⟨3739476,4007283⟩,
  ⟨3739397,4007209⟩,
  ⟨3739317,4007135⟩,
  ⟨3739238,4007060⟩
]

theorem screenA230300Block06336_06368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06336 screenA230300Boundary06368 screenA230300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6336 screenA230300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06368_06400 : List CellEndpoint := [
  ⟨3739159,4006986⟩,
  ⟨3739080,4006912⟩,
  ⟨3739001,4006838⟩,
  ⟨3738922,4006764⟩,
  ⟨3738843,4006689⟩,
  ⟨3738764,4006615⟩,
  ⟨3738685,4006541⟩,
  ⟨3738606,4006467⟩,
  ⟨3738527,4006393⟩,
  ⟨3738448,4006319⟩,
  ⟨3738369,4006245⟩,
  ⟨3738290,4006170⟩,
  ⟨3738211,4006096⟩,
  ⟨3738132,4006022⟩,
  ⟨3738053,4005948⟩,
  ⟨3737974,4005874⟩,
  ⟨3737896,4005800⟩,
  ⟨3737817,4005726⟩,
  ⟨3737738,4005652⟩,
  ⟨3737659,4005578⟩,
  ⟨3737580,4005504⟩,
  ⟨3737501,4005430⟩,
  ⟨3737422,4005356⟩,
  ⟨3737343,4005282⟩,
  ⟨3737265,4005208⟩,
  ⟨3737186,4005134⟩,
  ⟨3737107,4005060⟩,
  ⟨3737028,4004986⟩,
  ⟨3736949,4004912⟩,
  ⟨3736871,4004838⟩,
  ⟨3736792,4004765⟩,
  ⟨3736713,4004691⟩
]

theorem screenA230300Block06368_06400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06368 screenA230300Boundary06400 screenA230300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6368 screenA230300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06400_06432 : List CellEndpoint := [
  ⟨3736635,4004617⟩,
  ⟨3736556,4004543⟩,
  ⟨3736477,4004469⟩,
  ⟨3736398,4004395⟩,
  ⟨3736320,4004321⟩,
  ⟨3736241,4004247⟩,
  ⟨3736162,4004174⟩,
  ⟨3736084,4004100⟩,
  ⟨3736005,4004026⟩,
  ⟨3735926,4003952⟩,
  ⟨3735848,4003878⟩,
  ⟨3735769,4003805⟩,
  ⟨3735691,4003731⟩,
  ⟨3735612,4003657⟩,
  ⟨3735533,4003583⟩,
  ⟨3735455,4003510⟩,
  ⟨3735376,4003436⟩,
  ⟨3735298,4003362⟩,
  ⟨3735219,4003289⟩,
  ⟨3735141,4003215⟩,
  ⟨3735062,4003141⟩,
  ⟨3734984,4003068⟩,
  ⟨3734905,4002994⟩,
  ⟨3734827,4002920⟩,
  ⟨3734748,4002847⟩,
  ⟨3734670,4002773⟩,
  ⟨3734591,4002699⟩,
  ⟨3734513,4002626⟩,
  ⟨3734434,4002552⟩,
  ⟨3734356,4002479⟩,
  ⟨3734278,4002405⟩,
  ⟨3734199,4002331⟩
]

theorem screenA230300Block06400_06432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06400 screenA230300Boundary06432 screenA230300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6400 screenA230300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06432_06464 : List CellEndpoint := [
  ⟨3734121,4002258⟩,
  ⟨3734042,4002184⟩,
  ⟨3733964,4002111⟩,
  ⟨3733886,4002037⟩,
  ⟨3733807,4001964⟩,
  ⟨3733729,4001890⟩,
  ⟨3733651,4001817⟩,
  ⟨3733572,4001743⟩,
  ⟨3733494,4001670⟩,
  ⟨3733416,4001596⟩,
  ⟨3733337,4001523⟩,
  ⟨3733259,4001450⟩,
  ⟨3733181,4001376⟩,
  ⟨3733103,4001303⟩,
  ⟨3733024,4001229⟩,
  ⟨3732946,4001156⟩,
  ⟨3732868,4001082⟩,
  ⟨3732790,4001009⟩,
  ⟨3732712,4000936⟩,
  ⟨3732633,4000862⟩,
  ⟨3732555,4000789⟩,
  ⟨3732477,4000716⟩,
  ⟨3732399,4000642⟩,
  ⟨3732321,4000569⟩,
  ⟨3732243,4000496⟩,
  ⟨3732164,4000422⟩,
  ⟨3732086,4000349⟩,
  ⟨3732008,4000276⟩,
  ⟨3731930,4000203⟩,
  ⟨3731852,4000129⟩,
  ⟨3731774,4000056⟩,
  ⟨3731696,3999983⟩
]

theorem screenA230300Block06432_06464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06432 screenA230300Boundary06464 screenA230300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6432 screenA230300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06464_06496 : List CellEndpoint := [
  ⟨3731618,3999910⟩,
  ⟨3731540,3999836⟩,
  ⟨3731462,3999763⟩,
  ⟨3731384,3999690⟩,
  ⟨3731306,3999617⟩,
  ⟨3731228,3999544⟩,
  ⟨3731150,3999470⟩,
  ⟨3731072,3999397⟩,
  ⟨3730994,3999324⟩,
  ⟨3730916,3999251⟩,
  ⟨3730838,3999178⟩,
  ⟨3730760,3999105⟩,
  ⟨3730682,3999032⟩,
  ⟨3730604,3998959⟩,
  ⟨3730526,3998885⟩,
  ⟨3730448,3998812⟩,
  ⟨3730370,3998739⟩,
  ⟨3730292,3998666⟩,
  ⟨3730215,3998593⟩,
  ⟨3730137,3998520⟩,
  ⟨3730059,3998447⟩,
  ⟨3729981,3998374⟩,
  ⟨3729903,3998301⟩,
  ⟨3729825,3998228⟩,
  ⟨3729748,3998155⟩,
  ⟨3729670,3998082⟩,
  ⟨3729592,3998009⟩,
  ⟨3729514,3997936⟩,
  ⟨3729437,3997863⟩,
  ⟨3729359,3997790⟩,
  ⟨3729281,3997717⟩,
  ⟨3729203,3997645⟩
]

theorem screenA230300Block06464_06496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06464 screenA230300Boundary06496 screenA230300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6464 screenA230300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06496_06528 : List CellEndpoint := [
  ⟨3729126,3997572⟩,
  ⟨3729048,3997499⟩,
  ⟨3728970,3997426⟩,
  ⟨3728892,3997353⟩,
  ⟨3728815,3997280⟩,
  ⟨3728737,3997207⟩,
  ⟨3728659,3997134⟩,
  ⟨3728582,3997062⟩,
  ⟨3728504,3996989⟩,
  ⟨3728427,3996916⟩,
  ⟨3728349,3996843⟩,
  ⟨3728271,3996770⟩,
  ⟨3728194,3996698⟩,
  ⟨3728116,3996625⟩,
  ⟨3728039,3996552⟩,
  ⟨3727961,3996479⟩,
  ⟨3727883,3996406⟩,
  ⟨3727806,3996334⟩,
  ⟨3727728,3996261⟩,
  ⟨3727651,3996188⟩,
  ⟨3727573,3996116⟩,
  ⟨3727496,3996043⟩,
  ⟨3727418,3995970⟩,
  ⟨3727341,3995898⟩,
  ⟨3727263,3995825⟩,
  ⟨3727186,3995752⟩,
  ⟨3727108,3995680⟩,
  ⟨3727031,3995607⟩,
  ⟨3726954,3995534⟩,
  ⟨3726876,3995462⟩,
  ⟨3726799,3995389⟩,
  ⟨3726721,3995317⟩
]

theorem screenA230300Block06496_06528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06496 screenA230300Boundary06528 screenA230300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6496 screenA230300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06528_06560 : List CellEndpoint := [
  ⟨3726644,3995244⟩,
  ⟨3726567,3995171⟩,
  ⟨3726489,3995099⟩,
  ⟨3726412,3995026⟩,
  ⟨3726335,3994954⟩,
  ⟨3726257,3994881⟩,
  ⟨3726180,3994809⟩,
  ⟨3726103,3994736⟩,
  ⟨3726025,3994664⟩,
  ⟨3725948,3994591⟩,
  ⟨3725871,3994519⟩,
  ⟨3725793,3994446⟩,
  ⟨3725716,3994374⟩,
  ⟨3725639,3994301⟩,
  ⟨3725562,3994229⟩,
  ⟨3725484,3994156⟩,
  ⟨3725407,3994084⟩,
  ⟨3725330,3994011⟩,
  ⟨3725253,3993939⟩,
  ⟨3725176,3993867⟩,
  ⟨3725098,3993794⟩,
  ⟨3725021,3993722⟩,
  ⟨3724944,3993650⟩,
  ⟨3724867,3993577⟩,
  ⟨3724790,3993505⟩,
  ⟨3724713,3993432⟩,
  ⟨3724636,3993360⟩,
  ⟨3724558,3993288⟩,
  ⟨3724481,3993216⟩,
  ⟨3724404,3993143⟩,
  ⟨3724327,3993071⟩,
  ⟨3724250,3992999⟩
]

theorem screenA230300Block06528_06560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06528 screenA230300Boundary06560 screenA230300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6528 screenA230300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06560_06592 : List CellEndpoint := [
  ⟨3724173,3992926⟩,
  ⟨3724096,3992854⟩,
  ⟨3724019,3992782⟩,
  ⟨3723942,3992710⟩,
  ⟨3723865,3992637⟩,
  ⟨3723788,3992565⟩,
  ⟨3723711,3992493⟩,
  ⟨3723634,3992421⟩,
  ⟨3723557,3992349⟩,
  ⟨3723480,3992276⟩,
  ⟨3723403,3992204⟩,
  ⟨3723326,3992132⟩,
  ⟨3723249,3992060⟩,
  ⟨3723172,3991988⟩,
  ⟨3723095,3991916⟩,
  ⟨3723018,3991843⟩,
  ⟨3722941,3991771⟩,
  ⟨3722865,3991699⟩,
  ⟨3722788,3991627⟩,
  ⟨3722711,3991555⟩,
  ⟨3722634,3991483⟩,
  ⟨3722557,3991411⟩,
  ⟨3722480,3991339⟩,
  ⟨3722403,3991267⟩,
  ⟨3722327,3991195⟩,
  ⟨3722250,3991123⟩,
  ⟨3722173,3991051⟩,
  ⟨3722096,3990979⟩,
  ⟨3722019,3990907⟩,
  ⟨3721943,3990835⟩,
  ⟨3721866,3990763⟩,
  ⟨3721789,3990691⟩
]

theorem screenA230300Block06560_06592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06560 screenA230300Boundary06592 screenA230300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6560 screenA230300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06592_06624 : List CellEndpoint := [
  ⟨3721712,3990619⟩,
  ⟨3721636,3990547⟩,
  ⟨3721559,3990475⟩,
  ⟨3721482,3990403⟩,
  ⟨3721406,3990331⟩,
  ⟨3721329,3990259⟩,
  ⟨3721252,3990187⟩,
  ⟨3721175,3990115⟩,
  ⟨3721099,3990044⟩,
  ⟨3721022,3989972⟩,
  ⟨3720946,3989900⟩,
  ⟨3720869,3989828⟩,
  ⟨3720792,3989756⟩,
  ⟨3720716,3989684⟩,
  ⟨3720639,3989613⟩,
  ⟨3720563,3989541⟩,
  ⟨3720486,3989469⟩,
  ⟨3720409,3989397⟩,
  ⟨3720333,3989325⟩,
  ⟨3720256,3989254⟩,
  ⟨3720180,3989182⟩,
  ⟨3720103,3989110⟩,
  ⟨3720027,3989038⟩,
  ⟨3719950,3988967⟩,
  ⟨3719874,3988895⟩,
  ⟨3719797,3988823⟩,
  ⟨3719721,3988751⟩,
  ⟨3719644,3988680⟩,
  ⟨3719568,3988608⟩,
  ⟨3719491,3988536⟩,
  ⟨3719415,3988465⟩,
  ⟨3719338,3988393⟩
]

theorem screenA230300Block06592_06624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06592 screenA230300Boundary06624 screenA230300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6592 screenA230300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06624_06656 : List CellEndpoint := [
  ⟨3719262,3988321⟩,
  ⟨3719186,3988250⟩,
  ⟨3719109,3988178⟩,
  ⟨3719033,3988107⟩,
  ⟨3718957,3988035⟩,
  ⟨3718880,3987963⟩,
  ⟨3718804,3987892⟩,
  ⟨3718727,3987820⟩,
  ⟨3718651,3987749⟩,
  ⟨3718575,3987677⟩,
  ⟨3718498,3987605⟩,
  ⟨3718422,3987534⟩,
  ⟨3718346,3987462⟩,
  ⟨3718270,3987391⟩,
  ⟨3718193,3987319⟩,
  ⟨3718117,3987248⟩,
  ⟨3718041,3987176⟩,
  ⟨3717965,3987105⟩,
  ⟨3717888,3987033⟩,
  ⟨3717812,3986962⟩,
  ⟨3717736,3986890⟩,
  ⟨3717660,3986819⟩,
  ⟨3717584,3986748⟩,
  ⟨3717507,3986676⟩,
  ⟨3717431,3986605⟩,
  ⟨3717355,3986533⟩,
  ⟨3717279,3986462⟩,
  ⟨3717203,3986391⟩,
  ⟨3717127,3986319⟩,
  ⟨3717050,3986248⟩,
  ⟨3716974,3986176⟩,
  ⟨3716898,3986105⟩
]

theorem screenA230300Block06624_06656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06624 screenA230300Boundary06656 screenA230300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6624 screenA230300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06144_06208 : List CellEndpoint := screenA230300Rows06144_06176++screenA230300Rows06176_06208
theorem screenA230300Block06144_06208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary06208 screenA230300Rows06144_06208 :=
  screenA230300Block06144_06176.append screenA230300Block06176_06208

def screenA230300Rows06208_06272 : List CellEndpoint := screenA230300Rows06208_06240++screenA230300Rows06240_06272
theorem screenA230300Block06208_06272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06208 screenA230300Boundary06272 screenA230300Rows06208_06272 :=
  screenA230300Block06208_06240.append screenA230300Block06240_06272

def screenA230300Rows06144_06272 : List CellEndpoint := screenA230300Rows06144_06208++screenA230300Rows06208_06272
theorem screenA230300Block06144_06272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary06272 screenA230300Rows06144_06272 :=
  screenA230300Block06144_06208.append screenA230300Block06208_06272

def screenA230300Rows06272_06336 : List CellEndpoint := screenA230300Rows06272_06304++screenA230300Rows06304_06336
theorem screenA230300Block06272_06336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06272 screenA230300Boundary06336 screenA230300Rows06272_06336 :=
  screenA230300Block06272_06304.append screenA230300Block06304_06336

def screenA230300Rows06336_06400 : List CellEndpoint := screenA230300Rows06336_06368++screenA230300Rows06368_06400
theorem screenA230300Block06336_06400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06336 screenA230300Boundary06400 screenA230300Rows06336_06400 :=
  screenA230300Block06336_06368.append screenA230300Block06368_06400

def screenA230300Rows06272_06400 : List CellEndpoint := screenA230300Rows06272_06336++screenA230300Rows06336_06400
theorem screenA230300Block06272_06400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06272 screenA230300Boundary06400 screenA230300Rows06272_06400 :=
  screenA230300Block06272_06336.append screenA230300Block06336_06400

def screenA230300Rows06144_06400 : List CellEndpoint := screenA230300Rows06144_06272++screenA230300Rows06272_06400
theorem screenA230300Block06144_06400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary06400 screenA230300Rows06144_06400 :=
  screenA230300Block06144_06272.append screenA230300Block06272_06400

def screenA230300Rows06400_06464 : List CellEndpoint := screenA230300Rows06400_06432++screenA230300Rows06432_06464
theorem screenA230300Block06400_06464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06400 screenA230300Boundary06464 screenA230300Rows06400_06464 :=
  screenA230300Block06400_06432.append screenA230300Block06432_06464

def screenA230300Rows06464_06528 : List CellEndpoint := screenA230300Rows06464_06496++screenA230300Rows06496_06528
theorem screenA230300Block06464_06528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06464 screenA230300Boundary06528 screenA230300Rows06464_06528 :=
  screenA230300Block06464_06496.append screenA230300Block06496_06528

def screenA230300Rows06400_06528 : List CellEndpoint := screenA230300Rows06400_06464++screenA230300Rows06464_06528
theorem screenA230300Block06400_06528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06400 screenA230300Boundary06528 screenA230300Rows06400_06528 :=
  screenA230300Block06400_06464.append screenA230300Block06464_06528

def screenA230300Rows06528_06592 : List CellEndpoint := screenA230300Rows06528_06560++screenA230300Rows06560_06592
theorem screenA230300Block06528_06592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06528 screenA230300Boundary06592 screenA230300Rows06528_06592 :=
  screenA230300Block06528_06560.append screenA230300Block06560_06592

def screenA230300Rows06592_06656 : List CellEndpoint := screenA230300Rows06592_06624++screenA230300Rows06624_06656
theorem screenA230300Block06592_06656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06592 screenA230300Boundary06656 screenA230300Rows06592_06656 :=
  screenA230300Block06592_06624.append screenA230300Block06624_06656

def screenA230300Rows06528_06656 : List CellEndpoint := screenA230300Rows06528_06592++screenA230300Rows06592_06656
theorem screenA230300Block06528_06656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06528 screenA230300Boundary06656 screenA230300Rows06528_06656 :=
  screenA230300Block06528_06592.append screenA230300Block06592_06656

def screenA230300Rows06400_06656 : List CellEndpoint := screenA230300Rows06400_06528++screenA230300Rows06528_06656
theorem screenA230300Block06400_06656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06400 screenA230300Boundary06656 screenA230300Rows06400_06656 :=
  screenA230300Block06400_06528.append screenA230300Block06528_06656

def screenA230300Rows06144_06656 : List CellEndpoint := screenA230300Rows06144_06400++screenA230300Rows06400_06656
theorem screenA230300Block06144_06656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary06656 screenA230300Rows06144_06656 :=
  screenA230300Block06144_06400.append screenA230300Block06400_06656

end V8.RealModel.ScreenGrid
