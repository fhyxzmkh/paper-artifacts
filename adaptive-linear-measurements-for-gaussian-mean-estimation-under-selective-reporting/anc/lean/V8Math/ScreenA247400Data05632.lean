import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows05632_05664 : List CellEndpoint := [
  ⟨3820521,4083483⟩,
  ⟨3820433,4083401⟩,
  ⟨3820346,4083319⟩,
  ⟨3820258,4083236⟩,
  ⟨3820171,4083154⟩,
  ⟨3820083,4083071⟩,
  ⟨3819995,4082989⟩,
  ⟨3819908,4082906⟩,
  ⟨3819820,4082824⟩,
  ⟨3819733,4082742⟩,
  ⟨3819645,4082659⟩,
  ⟨3819558,4082577⟩,
  ⟨3819470,4082495⟩,
  ⟨3819383,4082412⟩,
  ⟨3819295,4082330⟩,
  ⟨3819208,4082248⟩,
  ⟨3819121,4082165⟩,
  ⟨3819033,4082083⟩,
  ⟨3818946,4082001⟩,
  ⟨3818858,4081919⟩,
  ⟨3818771,4081836⟩,
  ⟨3818684,4081754⟩,
  ⟨3818596,4081672⟩,
  ⟨3818509,4081590⟩,
  ⟨3818422,4081508⟩,
  ⟨3818334,4081425⟩,
  ⟨3818247,4081343⟩,
  ⟨3818160,4081261⟩,
  ⟨3818073,4081179⟩,
  ⟨3817985,4081097⟩,
  ⟨3817898,4081015⟩,
  ⟨3817811,4080933⟩
]

theorem screenA247400Block05632_05664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05632 screenA247400Boundary05664 screenA247400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5632 screenA247400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05664_05696 : List CellEndpoint := [
  ⟨3817724,4080851⟩,
  ⟨3817637,4080769⟩,
  ⟨3817549,4080687⟩,
  ⟨3817462,4080605⟩,
  ⟨3817375,4080523⟩,
  ⟨3817288,4080441⟩,
  ⟨3817201,4080359⟩,
  ⟨3817114,4080277⟩,
  ⟨3817027,4080195⟩,
  ⟨3816940,4080113⟩,
  ⟨3816853,4080031⟩,
  ⟨3816765,4079949⟩,
  ⟨3816678,4079867⟩,
  ⟨3816591,4079785⟩,
  ⟨3816504,4079703⟩,
  ⟨3816417,4079621⟩,
  ⟨3816330,4079539⟩,
  ⟨3816243,4079457⟩,
  ⟨3816157,4079376⟩,
  ⟨3816070,4079294⟩,
  ⟨3815983,4079212⟩,
  ⟨3815896,4079130⟩,
  ⟨3815809,4079048⟩,
  ⟨3815722,4078967⟩,
  ⟨3815635,4078885⟩,
  ⟨3815548,4078803⟩,
  ⟨3815461,4078721⟩,
  ⟨3815374,4078640⟩,
  ⟨3815288,4078558⟩,
  ⟨3815201,4078476⟩,
  ⟨3815114,4078395⟩,
  ⟨3815027,4078313⟩
]

theorem screenA247400Block05664_05696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05664 screenA247400Boundary05696 screenA247400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5664 screenA247400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05696_05728 : List CellEndpoint := [
  ⟨3814940,4078231⟩,
  ⟨3814854,4078150⟩,
  ⟨3814767,4078068⟩,
  ⟨3814680,4077986⟩,
  ⟨3814594,4077905⟩,
  ⟨3814507,4077823⟩,
  ⟨3814420,4077742⟩,
  ⟨3814333,4077660⟩,
  ⟨3814247,4077578⟩,
  ⟨3814160,4077497⟩,
  ⟨3814074,4077415⟩,
  ⟨3813987,4077334⟩,
  ⟨3813900,4077252⟩,
  ⟨3813814,4077171⟩,
  ⟨3813727,4077089⟩,
  ⟨3813641,4077008⟩,
  ⟨3813554,4076926⟩,
  ⟨3813467,4076845⟩,
  ⟨3813381,4076764⟩,
  ⟨3813294,4076682⟩,
  ⟨3813208,4076601⟩,
  ⟨3813121,4076519⟩,
  ⟨3813035,4076438⟩,
  ⟨3812948,4076357⟩,
  ⟨3812862,4076275⟩,
  ⟨3812776,4076194⟩,
  ⟨3812689,4076113⟩,
  ⟨3812603,4076031⟩,
  ⟨3812516,4075950⟩,
  ⟨3812430,4075869⟩,
  ⟨3812344,4075787⟩,
  ⟨3812257,4075706⟩
]

theorem screenA247400Block05696_05728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05696 screenA247400Boundary05728 screenA247400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5696 screenA247400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05728_05760 : List CellEndpoint := [
  ⟨3812171,4075625⟩,
  ⟨3812085,4075544⟩,
  ⟨3811998,4075462⟩,
  ⟨3811912,4075381⟩,
  ⟨3811826,4075300⟩,
  ⟨3811739,4075219⟩,
  ⟨3811653,4075138⟩,
  ⟨3811567,4075057⟩,
  ⟨3811481,4074975⟩,
  ⟨3811394,4074894⟩,
  ⟨3811308,4074813⟩,
  ⟨3811222,4074732⟩,
  ⟨3811136,4074651⟩,
  ⟨3811050,4074570⟩,
  ⟨3810963,4074489⟩,
  ⟨3810877,4074408⟩,
  ⟨3810791,4074327⟩,
  ⟨3810705,4074246⟩,
  ⟨3810619,4074165⟩,
  ⟨3810533,4074084⟩,
  ⟨3810447,4074003⟩,
  ⟨3810361,4073922⟩,
  ⟨3810275,4073841⟩,
  ⟨3810189,4073760⟩,
  ⟨3810103,4073679⟩,
  ⟨3810017,4073598⟩,
  ⟨3809931,4073517⟩,
  ⟨3809845,4073436⟩,
  ⟨3809759,4073355⟩,
  ⟨3809673,4073274⟩,
  ⟨3809587,4073193⟩,
  ⟨3809501,4073112⟩
]

theorem screenA247400Block05728_05760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05728 screenA247400Boundary05760 screenA247400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5728 screenA247400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05760_05792 : List CellEndpoint := [
  ⟨3809415,4073032⟩,
  ⟨3809329,4072951⟩,
  ⟨3809243,4072870⟩,
  ⟨3809157,4072789⟩,
  ⟨3809071,4072708⟩,
  ⟨3808985,4072628⟩,
  ⟨3808900,4072547⟩,
  ⟨3808814,4072466⟩,
  ⟨3808728,4072385⟩,
  ⟨3808642,4072305⟩,
  ⟨3808556,4072224⟩,
  ⟨3808471,4072143⟩,
  ⟨3808385,4072062⟩,
  ⟨3808299,4071982⟩,
  ⟨3808213,4071901⟩,
  ⟨3808128,4071820⟩,
  ⟨3808042,4071740⟩,
  ⟨3807956,4071659⟩,
  ⟨3807870,4071579⟩,
  ⟨3807785,4071498⟩,
  ⟨3807699,4071417⟩,
  ⟨3807613,4071337⟩,
  ⟨3807528,4071256⟩,
  ⟨3807442,4071176⟩,
  ⟨3807357,4071095⟩,
  ⟨3807271,4071015⟩,
  ⟨3807185,4070934⟩,
  ⟨3807100,4070854⟩,
  ⟨3807014,4070773⟩,
  ⟨3806929,4070693⟩,
  ⟨3806843,4070612⟩,
  ⟨3806758,4070532⟩
]

theorem screenA247400Block05760_05792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05760 screenA247400Boundary05792 screenA247400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5760 screenA247400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05792_05824 : List CellEndpoint := [
  ⟨3806672,4070451⟩,
  ⟨3806587,4070371⟩,
  ⟨3806501,4070290⟩,
  ⟨3806416,4070210⟩,
  ⟨3806330,4070130⟩,
  ⟨3806245,4070049⟩,
  ⟨3806159,4069969⟩,
  ⟨3806074,4069888⟩,
  ⟨3805989,4069808⟩,
  ⟨3805903,4069728⟩,
  ⟨3805818,4069647⟩,
  ⟨3805732,4069567⟩,
  ⟨3805647,4069487⟩,
  ⟨3805562,4069407⟩,
  ⟨3805476,4069326⟩,
  ⟨3805391,4069246⟩,
  ⟨3805306,4069166⟩,
  ⟨3805221,4069086⟩,
  ⟨3805135,4069005⟩,
  ⟨3805050,4068925⟩,
  ⟨3804965,4068845⟩,
  ⟨3804879,4068765⟩,
  ⟨3804794,4068685⟩,
  ⟨3804709,4068604⟩,
  ⟨3804624,4068524⟩,
  ⟨3804539,4068444⟩,
  ⟨3804454,4068364⟩,
  ⟨3804368,4068284⟩,
  ⟨3804283,4068204⟩,
  ⟨3804198,4068124⟩,
  ⟨3804113,4068044⟩,
  ⟨3804028,4067964⟩
]

theorem screenA247400Block05792_05824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05792 screenA247400Boundary05824 screenA247400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5792 screenA247400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05824_05856 : List CellEndpoint := [
  ⟨3803943,4067884⟩,
  ⟨3803858,4067804⟩,
  ⟨3803773,4067724⟩,
  ⟨3803688,4067644⟩,
  ⟨3803602,4067564⟩,
  ⟨3803517,4067484⟩,
  ⟨3803432,4067404⟩,
  ⟨3803347,4067324⟩,
  ⟨3803262,4067244⟩,
  ⟨3803177,4067164⟩,
  ⟨3803093,4067084⟩,
  ⟨3803008,4067004⟩,
  ⟨3802923,4066924⟩,
  ⟨3802838,4066844⟩,
  ⟨3802753,4066764⟩,
  ⟨3802668,4066684⟩,
  ⟨3802583,4066604⟩,
  ⟨3802498,4066525⟩,
  ⟨3802413,4066445⟩,
  ⟨3802328,4066365⟩,
  ⟨3802244,4066285⟩,
  ⟨3802159,4066205⟩,
  ⟨3802074,4066126⟩,
  ⟨3801989,4066046⟩,
  ⟨3801904,4065966⟩,
  ⟨3801820,4065886⟩,
  ⟨3801735,4065807⟩,
  ⟨3801650,4065727⟩,
  ⟨3801565,4065647⟩,
  ⟨3801481,4065568⟩,
  ⟨3801396,4065488⟩,
  ⟨3801311,4065408⟩
]

theorem screenA247400Block05824_05856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05824 screenA247400Boundary05856 screenA247400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5824 screenA247400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05856_05888 : List CellEndpoint := [
  ⟨3801226,4065329⟩,
  ⟨3801142,4065249⟩,
  ⟨3801057,4065169⟩,
  ⟨3800972,4065090⟩,
  ⟨3800888,4065010⟩,
  ⟨3800803,4064930⟩,
  ⟨3800719,4064851⟩,
  ⟨3800634,4064771⟩,
  ⟨3800549,4064692⟩,
  ⟨3800465,4064612⟩,
  ⟨3800380,4064533⟩,
  ⟨3800296,4064453⟩,
  ⟨3800211,4064374⟩,
  ⟨3800127,4064294⟩,
  ⟨3800042,4064215⟩,
  ⟨3799958,4064135⟩,
  ⟨3799873,4064056⟩,
  ⟨3799789,4063976⟩,
  ⟨3799704,4063897⟩,
  ⟨3799620,4063817⟩,
  ⟨3799535,4063738⟩,
  ⟨3799451,4063659⟩,
  ⟨3799367,4063579⟩,
  ⟨3799282,4063500⟩,
  ⟨3799198,4063420⟩,
  ⟨3799113,4063341⟩,
  ⟨3799029,4063262⟩,
  ⟨3798945,4063182⟩,
  ⟨3798860,4063103⟩,
  ⟨3798776,4063024⟩,
  ⟨3798692,4062945⟩,
  ⟨3798607,4062865⟩
]

theorem screenA247400Block05856_05888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05856 screenA247400Boundary05888 screenA247400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5856 screenA247400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05888_05920 : List CellEndpoint := [
  ⟨3798523,4062786⟩,
  ⟨3798439,4062707⟩,
  ⟨3798355,4062627⟩,
  ⟨3798270,4062548⟩,
  ⟨3798186,4062469⟩,
  ⟨3798102,4062390⟩,
  ⟨3798018,4062311⟩,
  ⟨3797933,4062231⟩,
  ⟨3797849,4062152⟩,
  ⟨3797765,4062073⟩,
  ⟨3797681,4061994⟩,
  ⟨3797597,4061915⟩,
  ⟨3797513,4061836⟩,
  ⟨3797429,4061757⟩,
  ⟨3797344,4061677⟩,
  ⟨3797260,4061598⟩,
  ⟨3797176,4061519⟩,
  ⟨3797092,4061440⟩,
  ⟨3797008,4061361⟩,
  ⟨3796924,4061282⟩,
  ⟨3796840,4061203⟩,
  ⟨3796756,4061124⟩,
  ⟨3796672,4061045⟩,
  ⟨3796588,4060966⟩,
  ⟨3796504,4060887⟩,
  ⟨3796420,4060808⟩,
  ⟨3796336,4060729⟩,
  ⟨3796252,4060650⟩,
  ⟨3796168,4060571⟩,
  ⟨3796084,4060492⟩,
  ⟨3796000,4060414⟩,
  ⟨3795916,4060335⟩
]

theorem screenA247400Block05888_05920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05888 screenA247400Boundary05920 screenA247400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5888 screenA247400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05920_05952 : List CellEndpoint := [
  ⟨3795833,4060256⟩,
  ⟨3795749,4060177⟩,
  ⟨3795665,4060098⟩,
  ⟨3795581,4060019⟩,
  ⟨3795497,4059940⟩,
  ⟨3795413,4059862⟩,
  ⟨3795330,4059783⟩,
  ⟨3795246,4059704⟩,
  ⟨3795162,4059625⟩,
  ⟨3795078,4059546⟩,
  ⟨3794994,4059468⟩,
  ⟨3794911,4059389⟩,
  ⟨3794827,4059310⟩,
  ⟨3794743,4059231⟩,
  ⟨3794660,4059153⟩,
  ⟨3794576,4059074⟩,
  ⟨3794492,4058995⟩,
  ⟨3794408,4058917⟩,
  ⟨3794325,4058838⟩,
  ⟨3794241,4058759⟩,
  ⟨3794158,4058681⟩,
  ⟨3794074,4058602⟩,
  ⟨3793990,4058523⟩,
  ⟨3793907,4058445⟩,
  ⟨3793823,4058366⟩,
  ⟨3793740,4058288⟩,
  ⟨3793656,4058209⟩,
  ⟨3793572,4058130⟩,
  ⟨3793489,4058052⟩,
  ⟨3793405,4057973⟩,
  ⟨3793322,4057895⟩,
  ⟨3793238,4057816⟩
]

theorem screenA247400Block05920_05952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05920 screenA247400Boundary05952 screenA247400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5920 screenA247400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05952_05984 : List CellEndpoint := [
  ⟨3793155,4057738⟩,
  ⟨3793071,4057659⟩,
  ⟨3792988,4057581⟩,
  ⟨3792904,4057502⟩,
  ⟨3792821,4057424⟩,
  ⟨3792738,4057345⟩,
  ⟨3792654,4057267⟩,
  ⟨3792571,4057189⟩,
  ⟨3792487,4057110⟩,
  ⟨3792404,4057032⟩,
  ⟨3792321,4056953⟩,
  ⟨3792237,4056875⟩,
  ⟨3792154,4056797⟩,
  ⟨3792071,4056718⟩,
  ⟨3791987,4056640⟩,
  ⟨3791904,4056562⟩,
  ⟨3791821,4056483⟩,
  ⟨3791737,4056405⟩,
  ⟨3791654,4056327⟩,
  ⟨3791571,4056248⟩,
  ⟨3791488,4056170⟩,
  ⟨3791404,4056092⟩,
  ⟨3791321,4056014⟩,
  ⟨3791238,4055935⟩,
  ⟨3791155,4055857⟩,
  ⟨3791072,4055779⟩,
  ⟨3790988,4055701⟩,
  ⟨3790905,4055623⟩,
  ⟨3790822,4055544⟩,
  ⟨3790739,4055466⟩,
  ⟨3790656,4055388⟩,
  ⟨3790573,4055310⟩
]

theorem screenA247400Block05952_05984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05952 screenA247400Boundary05984 screenA247400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5952 screenA247400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05984_06016 : List CellEndpoint := [
  ⟨3790490,4055232⟩,
  ⟨3790406,4055154⟩,
  ⟨3790323,4055076⟩,
  ⟨3790240,4054998⟩,
  ⟨3790157,4054920⟩,
  ⟨3790074,4054841⟩,
  ⟨3789991,4054763⟩,
  ⟨3789908,4054685⟩,
  ⟨3789825,4054607⟩,
  ⟨3789742,4054529⟩,
  ⟨3789659,4054451⟩,
  ⟨3789576,4054373⟩,
  ⟨3789493,4054295⟩,
  ⟨3789410,4054217⟩,
  ⟨3789327,4054139⟩,
  ⟨3789244,4054061⟩,
  ⟨3789162,4053983⟩,
  ⟨3789079,4053906⟩,
  ⟨3788996,4053828⟩,
  ⟨3788913,4053750⟩,
  ⟨3788830,4053672⟩,
  ⟨3788747,4053594⟩,
  ⟨3788664,4053516⟩,
  ⟨3788582,4053438⟩,
  ⟨3788499,4053360⟩,
  ⟨3788416,4053283⟩,
  ⟨3788333,4053205⟩,
  ⟨3788250,4053127⟩,
  ⟨3788168,4053049⟩,
  ⟨3788085,4052971⟩,
  ⟨3788002,4052894⟩,
  ⟨3787919,4052816⟩
]

theorem screenA247400Block05984_06016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05984 screenA247400Boundary06016 screenA247400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5984 screenA247400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06016_06048 : List CellEndpoint := [
  ⟨3787837,4052738⟩,
  ⟨3787754,4052660⟩,
  ⟨3787671,4052583⟩,
  ⟨3787589,4052505⟩,
  ⟨3787506,4052427⟩,
  ⟨3787423,4052349⟩,
  ⟨3787341,4052272⟩,
  ⟨3787258,4052194⟩,
  ⟨3787175,4052116⟩,
  ⟨3787093,4052039⟩,
  ⟨3787010,4051961⟩,
  ⟨3786928,4051883⟩,
  ⟨3786845,4051806⟩,
  ⟨3786763,4051728⟩,
  ⟨3786680,4051651⟩,
  ⟨3786597,4051573⟩,
  ⟨3786515,4051495⟩,
  ⟨3786432,4051418⟩,
  ⟨3786350,4051340⟩,
  ⟨3786267,4051263⟩,
  ⟨3786185,4051185⟩,
  ⟨3786102,4051108⟩,
  ⟨3786020,4051030⟩,
  ⟨3785938,4050953⟩,
  ⟨3785855,4050875⟩,
  ⟨3785773,4050798⟩,
  ⟨3785690,4050720⟩,
  ⟨3785608,4050643⟩,
  ⟨3785526,4050566⟩,
  ⟨3785443,4050488⟩,
  ⟨3785361,4050411⟩,
  ⟨3785279,4050333⟩
]

theorem screenA247400Block06016_06048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06016 screenA247400Boundary06048 screenA247400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6016 screenA247400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06048_06080 : List CellEndpoint := [
  ⟨3785196,4050256⟩,
  ⟨3785114,4050179⟩,
  ⟨3785032,4050101⟩,
  ⟨3784949,4050024⟩,
  ⟨3784867,4049947⟩,
  ⟨3784785,4049869⟩,
  ⟨3784702,4049792⟩,
  ⟨3784620,4049715⟩,
  ⟨3784538,4049637⟩,
  ⟨3784456,4049560⟩,
  ⟨3784374,4049483⟩,
  ⟨3784291,4049405⟩,
  ⟨3784209,4049328⟩,
  ⟨3784127,4049251⟩,
  ⟨3784045,4049174⟩,
  ⟨3783963,4049097⟩,
  ⟨3783881,4049019⟩,
  ⟨3783798,4048942⟩,
  ⟨3783716,4048865⟩,
  ⟨3783634,4048788⟩,
  ⟨3783552,4048711⟩,
  ⟨3783470,4048633⟩,
  ⟨3783388,4048556⟩,
  ⟨3783306,4048479⟩,
  ⟨3783224,4048402⟩,
  ⟨3783142,4048325⟩,
  ⟨3783060,4048248⟩,
  ⟨3782978,4048171⟩,
  ⟨3782896,4048094⟩,
  ⟨3782814,4048017⟩,
  ⟨3782732,4047940⟩,
  ⟨3782650,4047863⟩
]

theorem screenA247400Block06048_06080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06048 screenA247400Boundary06080 screenA247400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6048 screenA247400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06080_06112 : List CellEndpoint := [
  ⟨3782568,4047786⟩,
  ⟨3782486,4047709⟩,
  ⟨3782404,4047632⟩,
  ⟨3782322,4047555⟩,
  ⟨3782240,4047478⟩,
  ⟨3782158,4047401⟩,
  ⟨3782076,4047324⟩,
  ⟨3781995,4047247⟩,
  ⟨3781913,4047170⟩,
  ⟨3781831,4047093⟩,
  ⟨3781749,4047016⟩,
  ⟨3781667,4046939⟩,
  ⟨3781585,4046862⟩,
  ⟨3781504,4046785⟩,
  ⟨3781422,4046709⟩,
  ⟨3781340,4046632⟩,
  ⟨3781258,4046555⟩,
  ⟨3781176,4046478⟩,
  ⟨3781095,4046401⟩,
  ⟨3781013,4046324⟩,
  ⟨3780931,4046248⟩,
  ⟨3780850,4046171⟩,
  ⟨3780768,4046094⟩,
  ⟨3780686,4046017⟩,
  ⟨3780605,4045940⟩,
  ⟨3780523,4045864⟩,
  ⟨3780441,4045787⟩,
  ⟨3780360,4045710⟩,
  ⟨3780278,4045634⟩,
  ⟨3780196,4045557⟩,
  ⟨3780115,4045480⟩,
  ⟨3780033,4045404⟩
]

theorem screenA247400Block06080_06112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06080 screenA247400Boundary06112 screenA247400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6080 screenA247400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06112_06144 : List CellEndpoint := [
  ⟨3779952,4045327⟩,
  ⟨3779870,4045250⟩,
  ⟨3779788,4045174⟩,
  ⟨3779707,4045097⟩,
  ⟨3779625,4045020⟩,
  ⟨3779544,4044944⟩,
  ⟨3779462,4044867⟩,
  ⟨3779381,4044791⟩,
  ⟨3779299,4044714⟩,
  ⟨3779218,4044637⟩,
  ⟨3779136,4044561⟩,
  ⟨3779055,4044484⟩,
  ⟨3778974,4044408⟩,
  ⟨3778892,4044331⟩,
  ⟨3778811,4044255⟩,
  ⟨3778729,4044178⟩,
  ⟨3778648,4044102⟩,
  ⟨3778566,4044025⟩,
  ⟨3778485,4043949⟩,
  ⟨3778404,4043872⟩,
  ⟨3778322,4043796⟩,
  ⟨3778241,4043720⟩,
  ⟨3778160,4043643⟩,
  ⟨3778078,4043567⟩,
  ⟨3777997,4043490⟩,
  ⟨3777916,4043414⟩,
  ⟨3777835,4043338⟩,
  ⟨3777753,4043261⟩,
  ⟨3777672,4043185⟩,
  ⟨3777591,4043109⟩,
  ⟨3777510,4043032⟩,
  ⟨3777428,4042956⟩
]

theorem screenA247400Block06112_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06112 screenA247400Boundary06144 screenA247400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6112 screenA247400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05632_05696 : List CellEndpoint := screenA247400Rows05632_05664++screenA247400Rows05664_05696
theorem screenA247400Block05632_05696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05632 screenA247400Boundary05696 screenA247400Rows05632_05696 :=
  screenA247400Block05632_05664.append screenA247400Block05664_05696

def screenA247400Rows05696_05760 : List CellEndpoint := screenA247400Rows05696_05728++screenA247400Rows05728_05760
theorem screenA247400Block05696_05760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05696 screenA247400Boundary05760 screenA247400Rows05696_05760 :=
  screenA247400Block05696_05728.append screenA247400Block05728_05760

def screenA247400Rows05632_05760 : List CellEndpoint := screenA247400Rows05632_05696++screenA247400Rows05696_05760
theorem screenA247400Block05632_05760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05632 screenA247400Boundary05760 screenA247400Rows05632_05760 :=
  screenA247400Block05632_05696.append screenA247400Block05696_05760

def screenA247400Rows05760_05824 : List CellEndpoint := screenA247400Rows05760_05792++screenA247400Rows05792_05824
theorem screenA247400Block05760_05824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05760 screenA247400Boundary05824 screenA247400Rows05760_05824 :=
  screenA247400Block05760_05792.append screenA247400Block05792_05824

def screenA247400Rows05824_05888 : List CellEndpoint := screenA247400Rows05824_05856++screenA247400Rows05856_05888
theorem screenA247400Block05824_05888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05824 screenA247400Boundary05888 screenA247400Rows05824_05888 :=
  screenA247400Block05824_05856.append screenA247400Block05856_05888

def screenA247400Rows05760_05888 : List CellEndpoint := screenA247400Rows05760_05824++screenA247400Rows05824_05888
theorem screenA247400Block05760_05888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05760 screenA247400Boundary05888 screenA247400Rows05760_05888 :=
  screenA247400Block05760_05824.append screenA247400Block05824_05888

def screenA247400Rows05632_05888 : List CellEndpoint := screenA247400Rows05632_05760++screenA247400Rows05760_05888
theorem screenA247400Block05632_05888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05632 screenA247400Boundary05888 screenA247400Rows05632_05888 :=
  screenA247400Block05632_05760.append screenA247400Block05760_05888

def screenA247400Rows05888_05952 : List CellEndpoint := screenA247400Rows05888_05920++screenA247400Rows05920_05952
theorem screenA247400Block05888_05952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05888 screenA247400Boundary05952 screenA247400Rows05888_05952 :=
  screenA247400Block05888_05920.append screenA247400Block05920_05952

def screenA247400Rows05952_06016 : List CellEndpoint := screenA247400Rows05952_05984++screenA247400Rows05984_06016
theorem screenA247400Block05952_06016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05952 screenA247400Boundary06016 screenA247400Rows05952_06016 :=
  screenA247400Block05952_05984.append screenA247400Block05984_06016

def screenA247400Rows05888_06016 : List CellEndpoint := screenA247400Rows05888_05952++screenA247400Rows05952_06016
theorem screenA247400Block05888_06016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05888 screenA247400Boundary06016 screenA247400Rows05888_06016 :=
  screenA247400Block05888_05952.append screenA247400Block05952_06016

def screenA247400Rows06016_06080 : List CellEndpoint := screenA247400Rows06016_06048++screenA247400Rows06048_06080
theorem screenA247400Block06016_06080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06016 screenA247400Boundary06080 screenA247400Rows06016_06080 :=
  screenA247400Block06016_06048.append screenA247400Block06048_06080

def screenA247400Rows06080_06144 : List CellEndpoint := screenA247400Rows06080_06112++screenA247400Rows06112_06144
theorem screenA247400Block06080_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06080 screenA247400Boundary06144 screenA247400Rows06080_06144 :=
  screenA247400Block06080_06112.append screenA247400Block06112_06144

def screenA247400Rows06016_06144 : List CellEndpoint := screenA247400Rows06016_06080++screenA247400Rows06080_06144
theorem screenA247400Block06016_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06016 screenA247400Boundary06144 screenA247400Rows06016_06144 :=
  screenA247400Block06016_06080.append screenA247400Block06080_06144

def screenA247400Rows05888_06144 : List CellEndpoint := screenA247400Rows05888_06016++screenA247400Rows06016_06144
theorem screenA247400Block05888_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05888 screenA247400Boundary06144 screenA247400Rows05888_06144 :=
  screenA247400Block05888_06016.append screenA247400Block06016_06144

def screenA247400Rows05632_06144 : List CellEndpoint := screenA247400Rows05632_05888++screenA247400Rows05888_06144
theorem screenA247400Block05632_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05632 screenA247400Boundary06144 screenA247400Rows05632_06144 :=
  screenA247400Block05632_05888.append screenA247400Block05888_06144

end V8.RealModel.ScreenGrid
