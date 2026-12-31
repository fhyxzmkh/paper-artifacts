import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows13312_13344 : List CellEndpoint := [
  ⟨3469289,3758629⟩,
  ⟨3469248,3758592⟩,
  ⟨3469206,3758554⟩,
  ⟨3469164,3758516⟩,
  ⟨3469123,3758479⟩,
  ⟨3469081,3758441⟩,
  ⟨3469039,3758404⟩,
  ⟨3468998,3758366⟩,
  ⟨3468956,3758328⟩,
  ⟨3468914,3758291⟩,
  ⟨3468873,3758253⟩,
  ⟨3468831,3758216⟩,
  ⟨3468789,3758178⟩,
  ⟨3468747,3758141⟩,
  ⟨3468706,3758103⟩,
  ⟨3468664,3758065⟩,
  ⟨3468622,3758028⟩,
  ⟨3468581,3757990⟩,
  ⟨3468539,3757953⟩,
  ⟨3468497,3757915⟩,
  ⟨3468456,3757878⟩,
  ⟨3468414,3757840⟩,
  ⟨3468373,3757803⟩,
  ⟨3468331,3757765⟩,
  ⟨3468289,3757727⟩,
  ⟨3468248,3757690⟩,
  ⟨3468206,3757652⟩,
  ⟨3468164,3757615⟩,
  ⟨3468123,3757577⟩,
  ⟨3468081,3757540⟩,
  ⟨3468039,3757502⟩,
  ⟨3467998,3757465⟩
]

theorem screenA353500Block13312_13344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary13344 screenA353500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13312 screenA353500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13344_13376 : List CellEndpoint := [
  ⟨3467956,3757427⟩,
  ⟨3467914,3757390⟩,
  ⟨3467873,3757352⟩,
  ⟨3467831,3757315⟩,
  ⟨3467790,3757277⟩,
  ⟨3467748,3757240⟩,
  ⟨3467706,3757202⟩,
  ⟨3467665,3757165⟩,
  ⟨3467623,3757127⟩,
  ⟨3467581,3757090⟩,
  ⟨3467540,3757052⟩,
  ⟨3467498,3757015⟩,
  ⟨3467457,3756977⟩,
  ⟨3467415,3756940⟩,
  ⟨3467373,3756902⟩,
  ⟨3467332,3756865⟩,
  ⟨3467290,3756827⟩,
  ⟨3467249,3756790⟩,
  ⟨3467207,3756752⟩,
  ⟨3467165,3756715⟩,
  ⟨3467124,3756677⟩,
  ⟨3467082,3756640⟩,
  ⟨3467041,3756602⟩,
  ⟨3466999,3756565⟩,
  ⟨3466958,3756528⟩,
  ⟨3466916,3756490⟩,
  ⟨3466874,3756453⟩,
  ⟨3466833,3756415⟩,
  ⟨3466791,3756378⟩,
  ⟨3466750,3756340⟩,
  ⟨3466708,3756303⟩,
  ⟨3466667,3756265⟩
]

theorem screenA353500Block13344_13376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13344 screenA353500Boundary13376 screenA353500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13344 screenA353500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13376_13408 : List CellEndpoint := [
  ⟨3466625,3756228⟩,
  ⟨3466583,3756191⟩,
  ⟨3466542,3756153⟩,
  ⟨3466500,3756116⟩,
  ⟨3466459,3756078⟩,
  ⟨3466417,3756041⟩,
  ⟨3466376,3756003⟩,
  ⟨3466334,3755966⟩,
  ⟨3466293,3755929⟩,
  ⟨3466251,3755891⟩,
  ⟨3466210,3755854⟩,
  ⟨3466168,3755816⟩,
  ⟨3466126,3755779⟩,
  ⟨3466085,3755741⟩,
  ⟨3466043,3755704⟩,
  ⟨3466002,3755667⟩,
  ⟨3465960,3755629⟩,
  ⟨3465919,3755592⟩,
  ⟨3465877,3755554⟩,
  ⟨3465836,3755517⟩,
  ⟨3465794,3755480⟩,
  ⟨3465753,3755442⟩,
  ⟨3465711,3755405⟩,
  ⟨3465670,3755368⟩,
  ⟨3465628,3755330⟩,
  ⟨3465587,3755293⟩,
  ⟨3465545,3755255⟩,
  ⟨3465504,3755218⟩,
  ⟨3465462,3755181⟩,
  ⟨3465421,3755143⟩,
  ⟨3465379,3755106⟩,
  ⟨3465338,3755069⟩
]

theorem screenA353500Block13376_13408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13376 screenA353500Boundary13408 screenA353500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13376 screenA353500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13408_13440 : List CellEndpoint := [
  ⟨3465296,3755031⟩,
  ⟨3465255,3754994⟩,
  ⟨3465213,3754956⟩,
  ⟨3465172,3754919⟩,
  ⟨3465130,3754882⟩,
  ⟨3465089,3754844⟩,
  ⟨3465047,3754807⟩,
  ⟨3465006,3754770⟩,
  ⟨3464965,3754732⟩,
  ⟨3464923,3754695⟩,
  ⟨3464882,3754658⟩,
  ⟨3464840,3754620⟩,
  ⟨3464799,3754583⟩,
  ⟨3464757,3754546⟩,
  ⟨3464716,3754508⟩,
  ⟨3464674,3754471⟩,
  ⟨3464633,3754434⟩,
  ⟨3464592,3754396⟩,
  ⟨3464550,3754359⟩,
  ⟨3464509,3754322⟩,
  ⟨3464467,3754284⟩,
  ⟨3464426,3754247⟩,
  ⟨3464384,3754210⟩,
  ⟨3464343,3754173⟩,
  ⟨3464302,3754135⟩,
  ⟨3464260,3754098⟩,
  ⟨3464219,3754061⟩,
  ⟨3464177,3754023⟩,
  ⟨3464136,3753986⟩,
  ⟨3464094,3753949⟩,
  ⟨3464053,3753911⟩,
  ⟨3464012,3753874⟩
]

theorem screenA353500Block13408_13440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13408 screenA353500Boundary13440 screenA353500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13408 screenA353500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13440_13472 : List CellEndpoint := [
  ⟨3463970,3753837⟩,
  ⟨3463929,3753800⟩,
  ⟨3463887,3753762⟩,
  ⟨3463846,3753725⟩,
  ⟨3463805,3753688⟩,
  ⟨3463763,3753651⟩,
  ⟨3463722,3753613⟩,
  ⟨3463680,3753576⟩,
  ⟨3463639,3753539⟩,
  ⟨3463598,3753501⟩,
  ⟨3463556,3753464⟩,
  ⟨3463515,3753427⟩,
  ⟨3463474,3753390⟩,
  ⟨3463432,3753352⟩,
  ⟨3463391,3753315⟩,
  ⟨3463349,3753278⟩,
  ⟨3463308,3753241⟩,
  ⟨3463267,3753203⟩,
  ⟨3463225,3753166⟩,
  ⟨3463184,3753129⟩,
  ⟨3463143,3753092⟩,
  ⟨3463101,3753055⟩,
  ⟨3463060,3753017⟩,
  ⟨3463019,3752980⟩,
  ⟨3462977,3752943⟩,
  ⟨3462936,3752906⟩,
  ⟨3462895,3752868⟩,
  ⟨3462853,3752831⟩,
  ⟨3462812,3752794⟩,
  ⟨3462771,3752757⟩,
  ⟨3462729,3752720⟩,
  ⟨3462688,3752682⟩
]

theorem screenA353500Block13440_13472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13440 screenA353500Boundary13472 screenA353500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13440 screenA353500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13472_13504 : List CellEndpoint := [
  ⟨3462647,3752645⟩,
  ⟨3462605,3752608⟩,
  ⟨3462564,3752571⟩,
  ⟨3462523,3752534⟩,
  ⟨3462481,3752496⟩,
  ⟨3462440,3752459⟩,
  ⟨3462399,3752422⟩,
  ⟨3462357,3752385⟩,
  ⟨3462316,3752348⟩,
  ⟨3462275,3752310⟩,
  ⟨3462234,3752273⟩,
  ⟨3462192,3752236⟩,
  ⟨3462151,3752199⟩,
  ⟨3462110,3752162⟩,
  ⟨3462068,3752125⟩,
  ⟨3462027,3752087⟩,
  ⟨3461986,3752050⟩,
  ⟨3461945,3752013⟩,
  ⟨3461903,3751976⟩,
  ⟨3461862,3751939⟩,
  ⟨3461821,3751902⟩,
  ⟨3461779,3751864⟩,
  ⟨3461738,3751827⟩,
  ⟨3461697,3751790⟩,
  ⟨3461656,3751753⟩,
  ⟨3461614,3751716⟩,
  ⟨3461573,3751679⟩,
  ⟨3461532,3751642⟩,
  ⟨3461491,3751604⟩,
  ⟨3461449,3751567⟩,
  ⟨3461408,3751530⟩,
  ⟨3461367,3751493⟩
]

theorem screenA353500Block13472_13504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13472 screenA353500Boundary13504 screenA353500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13472 screenA353500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13504_13536 : List CellEndpoint := [
  ⟨3461326,3751456⟩,
  ⟨3461284,3751419⟩,
  ⟨3461243,3751382⟩,
  ⟨3461202,3751345⟩,
  ⟨3461161,3751307⟩,
  ⟨3461119,3751270⟩,
  ⟨3461078,3751233⟩,
  ⟨3461037,3751196⟩,
  ⟨3460996,3751159⟩,
  ⟨3460954,3751122⟩,
  ⟨3460913,3751085⟩,
  ⟨3460872,3751048⟩,
  ⟨3460831,3751011⟩,
  ⟨3460789,3750973⟩,
  ⟨3460748,3750936⟩,
  ⟨3460707,3750899⟩,
  ⟨3460666,3750862⟩,
  ⟨3460625,3750825⟩,
  ⟨3460583,3750788⟩,
  ⟨3460542,3750751⟩,
  ⟨3460501,3750714⟩,
  ⟨3460460,3750677⟩,
  ⟨3460419,3750640⟩,
  ⟨3460377,3750603⟩,
  ⟨3460336,3750566⟩,
  ⟨3460295,3750529⟩,
  ⟨3460254,3750491⟩,
  ⟨3460213,3750454⟩,
  ⟨3460171,3750417⟩,
  ⟨3460130,3750380⟩,
  ⟨3460089,3750343⟩,
  ⟨3460048,3750306⟩
]

theorem screenA353500Block13504_13536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13504 screenA353500Boundary13536 screenA353500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13504 screenA353500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13536_13568 : List CellEndpoint := [
  ⟨3460007,3750269⟩,
  ⟨3459965,3750232⟩,
  ⟨3459924,3750195⟩,
  ⟨3459883,3750158⟩,
  ⟨3459842,3750121⟩,
  ⟨3459801,3750084⟩,
  ⟨3459760,3750047⟩,
  ⟨3459718,3750010⟩,
  ⟨3459677,3749973⟩,
  ⟨3459636,3749936⟩,
  ⟨3459595,3749899⟩,
  ⟨3459554,3749862⟩,
  ⟨3459513,3749825⟩,
  ⟨3459471,3749788⟩,
  ⟨3459430,3749751⟩,
  ⟨3459389,3749714⟩,
  ⟨3459348,3749677⟩,
  ⟨3459307,3749640⟩,
  ⟨3459266,3749603⟩,
  ⟨3459225,3749566⟩,
  ⟨3459183,3749529⟩,
  ⟨3459142,3749492⟩,
  ⟨3459101,3749455⟩,
  ⟨3459060,3749418⟩,
  ⟨3459019,3749381⟩,
  ⟨3458978,3749344⟩,
  ⟨3458937,3749307⟩,
  ⟨3458896,3749270⟩,
  ⟨3458855,3749233⟩,
  ⟨3458813,3749196⟩,
  ⟨3458772,3749159⟩,
  ⟨3458731,3749122⟩
]

theorem screenA353500Block13536_13568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13536 screenA353500Boundary13568 screenA353500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13536 screenA353500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13568_13600 : List CellEndpoint := [
  ⟨3458690,3749085⟩,
  ⟨3458649,3749048⟩,
  ⟨3458608,3749011⟩,
  ⟨3458567,3748974⟩,
  ⟨3458526,3748937⟩,
  ⟨3458485,3748900⟩,
  ⟨3458444,3748863⟩,
  ⟨3458402,3748826⟩,
  ⟨3458361,3748789⟩,
  ⟨3458320,3748752⟩,
  ⟨3458279,3748715⟩,
  ⟨3458238,3748678⟩,
  ⟨3458197,3748641⟩,
  ⟨3458156,3748604⟩,
  ⟨3458115,3748567⟩,
  ⟨3458074,3748530⟩,
  ⟨3458033,3748494⟩,
  ⟨3457992,3748457⟩,
  ⟨3457951,3748420⟩,
  ⟨3457910,3748383⟩,
  ⟨3457869,3748346⟩,
  ⟨3457828,3748309⟩,
  ⟨3457786,3748272⟩,
  ⟨3457745,3748235⟩,
  ⟨3457704,3748198⟩,
  ⟨3457663,3748161⟩,
  ⟨3457622,3748124⟩,
  ⟨3457581,3748087⟩,
  ⟨3457540,3748051⟩,
  ⟨3457499,3748014⟩,
  ⟨3457458,3747977⟩,
  ⟨3457417,3747940⟩
]

theorem screenA353500Block13568_13600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13568 screenA353500Boundary13600 screenA353500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13568 screenA353500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13600_13632 : List CellEndpoint := [
  ⟨3457376,3747903⟩,
  ⟨3457335,3747866⟩,
  ⟨3457294,3747829⟩,
  ⟨3457253,3747792⟩,
  ⟨3457212,3747755⟩,
  ⟨3457171,3747718⟩,
  ⟨3457130,3747682⟩,
  ⟨3457089,3747645⟩,
  ⟨3457048,3747608⟩,
  ⟨3457007,3747571⟩,
  ⟨3456966,3747534⟩,
  ⟨3456925,3747497⟩,
  ⟨3456884,3747460⟩,
  ⟨3456843,3747423⟩,
  ⟨3456802,3747387⟩,
  ⟨3456761,3747350⟩,
  ⟨3456720,3747313⟩,
  ⟨3456679,3747276⟩,
  ⟨3456638,3747239⟩,
  ⟨3456597,3747202⟩,
  ⟨3456556,3747165⟩,
  ⟨3456515,3747129⟩,
  ⟨3456474,3747092⟩,
  ⟨3456433,3747055⟩,
  ⟨3456392,3747018⟩,
  ⟨3456351,3746981⟩,
  ⟨3456310,3746944⟩,
  ⟨3456269,3746908⟩,
  ⟨3456228,3746871⟩,
  ⟨3456188,3746834⟩,
  ⟨3456147,3746797⟩,
  ⟨3456106,3746760⟩
]

theorem screenA353500Block13600_13632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13600 screenA353500Boundary13632 screenA353500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13600 screenA353500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13632_13664 : List CellEndpoint := [
  ⟨3456065,3746723⟩,
  ⟨3456024,3746687⟩,
  ⟨3455983,3746650⟩,
  ⟨3455942,3746613⟩,
  ⟨3455901,3746576⟩,
  ⟨3455860,3746539⟩,
  ⟨3455819,3746503⟩,
  ⟨3455778,3746466⟩,
  ⟨3455737,3746429⟩,
  ⟨3455696,3746392⟩,
  ⟨3455655,3746355⟩,
  ⟨3455614,3746319⟩,
  ⟨3455573,3746282⟩,
  ⟨3455533,3746245⟩,
  ⟨3455492,3746208⟩,
  ⟨3455451,3746171⟩,
  ⟨3455410,3746135⟩,
  ⟨3455369,3746098⟩,
  ⟨3455328,3746061⟩,
  ⟨3455287,3746024⟩,
  ⟨3455246,3745988⟩,
  ⟨3455205,3745951⟩,
  ⟨3455164,3745914⟩,
  ⟨3455123,3745877⟩,
  ⟨3455083,3745841⟩,
  ⟨3455042,3745804⟩,
  ⟨3455001,3745767⟩,
  ⟨3454960,3745730⟩,
  ⟨3454919,3745693⟩,
  ⟨3454878,3745657⟩,
  ⟨3454837,3745620⟩,
  ⟨3454796,3745583⟩
]

theorem screenA353500Block13632_13664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13632 screenA353500Boundary13664 screenA353500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13632 screenA353500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13664_13696 : List CellEndpoint := [
  ⟨3454755,3745547⟩,
  ⟨3454715,3745510⟩,
  ⟨3454674,3745473⟩,
  ⟨3454633,3745436⟩,
  ⟨3454592,3745400⟩,
  ⟨3454551,3745363⟩,
  ⟨3454510,3745326⟩,
  ⟨3454469,3745289⟩,
  ⟨3454428,3745253⟩,
  ⟨3454388,3745216⟩,
  ⟨3454347,3745179⟩,
  ⟨3454306,3745142⟩,
  ⟨3454265,3745106⟩,
  ⟨3454224,3745069⟩,
  ⟨3454183,3745032⟩,
  ⟨3454142,3744996⟩,
  ⟨3454102,3744959⟩,
  ⟨3454061,3744922⟩,
  ⟨3454020,3744886⟩,
  ⟨3453979,3744849⟩,
  ⟨3453938,3744812⟩,
  ⟨3453897,3744775⟩,
  ⟨3453857,3744739⟩,
  ⟨3453816,3744702⟩,
  ⟨3453775,3744665⟩,
  ⟨3453734,3744629⟩,
  ⟨3453693,3744592⟩,
  ⟨3453653,3744555⟩,
  ⟨3453612,3744519⟩,
  ⟨3453571,3744482⟩,
  ⟨3453530,3744445⟩,
  ⟨3453489,3744409⟩
]

theorem screenA353500Block13664_13696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13664 screenA353500Boundary13696 screenA353500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13664 screenA353500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13696_13728 : List CellEndpoint := [
  ⟨3453448,3744372⟩,
  ⟨3453408,3744335⟩,
  ⟨3453367,3744299⟩,
  ⟨3453326,3744262⟩,
  ⟨3453285,3744225⟩,
  ⟨3453244,3744189⟩,
  ⟨3453204,3744152⟩,
  ⟨3453163,3744115⟩,
  ⟨3453122,3744079⟩,
  ⟨3453081,3744042⟩,
  ⟨3453041,3744005⟩,
  ⟨3453000,3743969⟩,
  ⟨3452959,3743932⟩,
  ⟨3452918,3743895⟩,
  ⟨3452877,3743859⟩,
  ⟨3452837,3743822⟩,
  ⟨3452796,3743786⟩,
  ⟨3452755,3743749⟩,
  ⟨3452714,3743712⟩,
  ⟨3452674,3743676⟩,
  ⟨3452633,3743639⟩,
  ⟨3452592,3743602⟩,
  ⟨3452551,3743566⟩,
  ⟨3452511,3743529⟩,
  ⟨3452470,3743493⟩,
  ⟨3452429,3743456⟩,
  ⟨3452388,3743419⟩,
  ⟨3452348,3743383⟩,
  ⟨3452307,3743346⟩,
  ⟨3452266,3743310⟩,
  ⟨3452225,3743273⟩,
  ⟨3452185,3743236⟩
]

theorem screenA353500Block13696_13728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13696 screenA353500Boundary13728 screenA353500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13696 screenA353500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13728_13760 : List CellEndpoint := [
  ⟨3452144,3743200⟩,
  ⟨3452103,3743163⟩,
  ⟨3452063,3743127⟩,
  ⟨3452022,3743090⟩,
  ⟨3451981,3743053⟩,
  ⟨3451940,3743017⟩,
  ⟨3451900,3742980⟩,
  ⟨3451859,3742944⟩,
  ⟨3451818,3742907⟩,
  ⟨3451777,3742871⟩,
  ⟨3451737,3742834⟩,
  ⟨3451696,3742797⟩,
  ⟨3451655,3742761⟩,
  ⟨3451615,3742724⟩,
  ⟨3451574,3742688⟩,
  ⟨3451533,3742651⟩,
  ⟨3451493,3742615⟩,
  ⟨3451452,3742578⟩,
  ⟨3451411,3742542⟩,
  ⟨3451371,3742505⟩,
  ⟨3451330,3742468⟩,
  ⟨3451289,3742432⟩,
  ⟨3451249,3742395⟩,
  ⟨3451208,3742359⟩,
  ⟨3451167,3742322⟩,
  ⟨3451126,3742286⟩,
  ⟨3451086,3742249⟩,
  ⟨3451045,3742213⟩,
  ⟨3451004,3742176⟩,
  ⟨3450964,3742140⟩,
  ⟨3450923,3742103⟩,
  ⟨3450883,3742067⟩
]

theorem screenA353500Block13728_13760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13728 screenA353500Boundary13760 screenA353500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13728 screenA353500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13760_13792 : List CellEndpoint := [
  ⟨3450842,3742030⟩,
  ⟨3450801,3741994⟩,
  ⟨3450761,3741957⟩,
  ⟨3450720,3741921⟩,
  ⟨3450679,3741884⟩,
  ⟨3450639,3741847⟩,
  ⟨3450598,3741811⟩,
  ⟨3450557,3741774⟩,
  ⟨3450517,3741738⟩,
  ⟨3450476,3741701⟩,
  ⟨3450435,3741665⟩,
  ⟨3450395,3741629⟩,
  ⟨3450354,3741592⟩,
  ⟨3450314,3741556⟩,
  ⟨3450273,3741519⟩,
  ⟨3450232,3741483⟩,
  ⟨3450192,3741446⟩,
  ⟨3450151,3741410⟩,
  ⟨3450110,3741373⟩,
  ⟨3450070,3741337⟩,
  ⟨3450029,3741300⟩,
  ⟨3449989,3741264⟩,
  ⟨3449948,3741227⟩,
  ⟨3449907,3741191⟩,
  ⟨3449867,3741154⟩,
  ⟨3449826,3741118⟩,
  ⟨3449786,3741081⟩,
  ⟨3449745,3741045⟩,
  ⟨3449704,3741008⟩,
  ⟨3449664,3740972⟩,
  ⟨3449623,3740936⟩,
  ⟨3449583,3740899⟩
]

theorem screenA353500Block13760_13792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13760 screenA353500Boundary13792 screenA353500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13760 screenA353500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13792_13824 : List CellEndpoint := [
  ⟨3449542,3740863⟩,
  ⟨3449501,3740826⟩,
  ⟨3449461,3740790⟩,
  ⟨3449420,3740753⟩,
  ⟨3449380,3740717⟩,
  ⟨3449339,3740681⟩,
  ⟨3449299,3740644⟩,
  ⟨3449258,3740608⟩,
  ⟨3449217,3740571⟩,
  ⟨3449177,3740535⟩,
  ⟨3449136,3740498⟩,
  ⟨3449096,3740462⟩,
  ⟨3449055,3740426⟩,
  ⟨3449015,3740389⟩,
  ⟨3448974,3740353⟩,
  ⟨3448933,3740316⟩,
  ⟨3448893,3740280⟩,
  ⟨3448852,3740244⟩,
  ⟨3448812,3740207⟩,
  ⟨3448771,3740171⟩,
  ⟨3448731,3740134⟩,
  ⟨3448690,3740098⟩,
  ⟨3448650,3740062⟩,
  ⟨3448609,3740025⟩,
  ⟨3448569,3739989⟩,
  ⟨3448528,3739952⟩,
  ⟨3448488,3739916⟩,
  ⟨3448447,3739880⟩,
  ⟨3448407,3739843⟩,
  ⟨3448366,3739807⟩,
  ⟨3448326,3739770⟩,
  ⟨3448285,3739734⟩
]

theorem screenA353500Block13792_13824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13792 screenA353500Boundary13824 screenA353500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13792 screenA353500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13312_13376 : List CellEndpoint := screenA353500Rows13312_13344++screenA353500Rows13344_13376
theorem screenA353500Block13312_13376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary13376 screenA353500Rows13312_13376 :=
  screenA353500Block13312_13344.append screenA353500Block13344_13376

def screenA353500Rows13376_13440 : List CellEndpoint := screenA353500Rows13376_13408++screenA353500Rows13408_13440
theorem screenA353500Block13376_13440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13376 screenA353500Boundary13440 screenA353500Rows13376_13440 :=
  screenA353500Block13376_13408.append screenA353500Block13408_13440

def screenA353500Rows13312_13440 : List CellEndpoint := screenA353500Rows13312_13376++screenA353500Rows13376_13440
theorem screenA353500Block13312_13440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary13440 screenA353500Rows13312_13440 :=
  screenA353500Block13312_13376.append screenA353500Block13376_13440

def screenA353500Rows13440_13504 : List CellEndpoint := screenA353500Rows13440_13472++screenA353500Rows13472_13504
theorem screenA353500Block13440_13504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13440 screenA353500Boundary13504 screenA353500Rows13440_13504 :=
  screenA353500Block13440_13472.append screenA353500Block13472_13504

def screenA353500Rows13504_13568 : List CellEndpoint := screenA353500Rows13504_13536++screenA353500Rows13536_13568
theorem screenA353500Block13504_13568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13504 screenA353500Boundary13568 screenA353500Rows13504_13568 :=
  screenA353500Block13504_13536.append screenA353500Block13536_13568

def screenA353500Rows13440_13568 : List CellEndpoint := screenA353500Rows13440_13504++screenA353500Rows13504_13568
theorem screenA353500Block13440_13568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13440 screenA353500Boundary13568 screenA353500Rows13440_13568 :=
  screenA353500Block13440_13504.append screenA353500Block13504_13568

def screenA353500Rows13312_13568 : List CellEndpoint := screenA353500Rows13312_13440++screenA353500Rows13440_13568
theorem screenA353500Block13312_13568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary13568 screenA353500Rows13312_13568 :=
  screenA353500Block13312_13440.append screenA353500Block13440_13568

def screenA353500Rows13568_13632 : List CellEndpoint := screenA353500Rows13568_13600++screenA353500Rows13600_13632
theorem screenA353500Block13568_13632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13568 screenA353500Boundary13632 screenA353500Rows13568_13632 :=
  screenA353500Block13568_13600.append screenA353500Block13600_13632

def screenA353500Rows13632_13696 : List CellEndpoint := screenA353500Rows13632_13664++screenA353500Rows13664_13696
theorem screenA353500Block13632_13696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13632 screenA353500Boundary13696 screenA353500Rows13632_13696 :=
  screenA353500Block13632_13664.append screenA353500Block13664_13696

def screenA353500Rows13568_13696 : List CellEndpoint := screenA353500Rows13568_13632++screenA353500Rows13632_13696
theorem screenA353500Block13568_13696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13568 screenA353500Boundary13696 screenA353500Rows13568_13696 :=
  screenA353500Block13568_13632.append screenA353500Block13632_13696

def screenA353500Rows13696_13760 : List CellEndpoint := screenA353500Rows13696_13728++screenA353500Rows13728_13760
theorem screenA353500Block13696_13760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13696 screenA353500Boundary13760 screenA353500Rows13696_13760 :=
  screenA353500Block13696_13728.append screenA353500Block13728_13760

def screenA353500Rows13760_13824 : List CellEndpoint := screenA353500Rows13760_13792++screenA353500Rows13792_13824
theorem screenA353500Block13760_13824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13760 screenA353500Boundary13824 screenA353500Rows13760_13824 :=
  screenA353500Block13760_13792.append screenA353500Block13792_13824

def screenA353500Rows13696_13824 : List CellEndpoint := screenA353500Rows13696_13760++screenA353500Rows13760_13824
theorem screenA353500Block13696_13824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13696 screenA353500Boundary13824 screenA353500Rows13696_13824 :=
  screenA353500Block13696_13760.append screenA353500Block13760_13824

def screenA353500Rows13568_13824 : List CellEndpoint := screenA353500Rows13568_13696++screenA353500Rows13696_13824
theorem screenA353500Block13568_13824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13568 screenA353500Boundary13824 screenA353500Rows13568_13824 :=
  screenA353500Block13568_13696.append screenA353500Block13696_13824

def screenA353500Rows13312_13824 : List CellEndpoint := screenA353500Rows13312_13568++screenA353500Rows13568_13824
theorem screenA353500Block13312_13824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary13824 screenA353500Rows13312_13824 :=
  screenA353500Block13312_13568.append screenA353500Block13568_13824

end V8.RealModel.ScreenGrid
