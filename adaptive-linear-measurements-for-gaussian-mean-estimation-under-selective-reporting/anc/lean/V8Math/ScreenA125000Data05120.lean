import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows05120_05152 : List CellEndpoint := [
  ⟨3688008,3958944⟩,
  ⟨3687908,3958851⟩,
  ⟨3687809,3958757⟩,
  ⟨3687709,3958664⟩,
  ⟨3687610,3958571⟩,
  ⟨3687510,3958478⟩,
  ⟨3687411,3958385⟩,
  ⟨3687311,3958291⟩,
  ⟨3687212,3958198⟩,
  ⟨3687113,3958105⟩,
  ⟨3687013,3958012⟩,
  ⟨3686914,3957919⟩,
  ⟨3686815,3957826⟩,
  ⟨3686715,3957732⟩,
  ⟨3686616,3957639⟩,
  ⟨3686517,3957546⟩,
  ⟨3686417,3957453⟩,
  ⟨3686318,3957360⟩,
  ⟨3686219,3957267⟩,
  ⟨3686120,3957174⟩,
  ⟨3686021,3957081⟩,
  ⟨3685921,3956988⟩,
  ⟨3685822,3956895⟩,
  ⟨3685723,3956802⟩,
  ⟨3685624,3956709⟩,
  ⟨3685525,3956616⟩,
  ⟨3685426,3956524⟩,
  ⟨3685327,3956431⟩,
  ⟨3685228,3956338⟩,
  ⟨3685129,3956245⟩,
  ⟨3685030,3956152⟩,
  ⟨3684931,3956059⟩
]

theorem screenA125000Block05120_05152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary05152 screenA125000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5120 screenA125000Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05152_05184 : List CellEndpoint := [
  ⟨3684832,3955967⟩,
  ⟨3684733,3955874⟩,
  ⟨3684634,3955781⟩,
  ⟨3684535,3955688⟩,
  ⟨3684436,3955596⟩,
  ⟨3684337,3955503⟩,
  ⟨3684238,3955410⟩,
  ⟨3684139,3955317⟩,
  ⟨3684040,3955225⟩,
  ⟨3683942,3955132⟩,
  ⟨3683843,3955039⟩,
  ⟨3683744,3954947⟩,
  ⟨3683645,3954854⟩,
  ⟨3683546,3954762⟩,
  ⟨3683448,3954669⟩,
  ⟨3683349,3954576⟩,
  ⟨3683250,3954484⟩,
  ⟨3683152,3954391⟩,
  ⟨3683053,3954299⟩,
  ⟨3682954,3954206⟩,
  ⟨3682855,3954114⟩,
  ⟨3682757,3954021⟩,
  ⟨3682658,3953929⟩,
  ⟨3682560,3953837⟩,
  ⟨3682461,3953744⟩,
  ⟨3682362,3953652⟩,
  ⟨3682264,3953559⟩,
  ⟨3682165,3953467⟩,
  ⟨3682067,3953375⟩,
  ⟨3681968,3953282⟩,
  ⟨3681870,3953190⟩,
  ⟨3681771,3953098⟩
]

theorem screenA125000Block05152_05184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05152 screenA125000Boundary05184 screenA125000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5152 screenA125000Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05184_05216 : List CellEndpoint := [
  ⟨3681673,3953005⟩,
  ⟨3681575,3952913⟩,
  ⟨3681476,3952821⟩,
  ⟨3681378,3952729⟩,
  ⟨3681279,3952636⟩,
  ⟨3681181,3952544⟩,
  ⟨3681083,3952452⟩,
  ⟨3680984,3952360⟩,
  ⟨3680886,3952268⟩,
  ⟨3680788,3952176⟩,
  ⟨3680689,3952083⟩,
  ⟨3680591,3951991⟩,
  ⟨3680493,3951899⟩,
  ⟨3680395,3951807⟩,
  ⟨3680296,3951715⟩,
  ⟨3680198,3951623⟩,
  ⟨3680100,3951531⟩,
  ⟨3680002,3951439⟩,
  ⟨3679904,3951347⟩,
  ⟨3679805,3951255⟩,
  ⟨3679707,3951163⟩,
  ⟨3679609,3951071⟩,
  ⟨3679511,3950979⟩,
  ⟨3679413,3950887⟩,
  ⟨3679315,3950795⟩,
  ⟨3679217,3950703⟩,
  ⟨3679119,3950612⟩,
  ⟨3679021,3950520⟩,
  ⟨3678923,3950428⟩,
  ⟨3678825,3950336⟩,
  ⟨3678727,3950244⟩,
  ⟨3678629,3950152⟩
]

theorem screenA125000Block05184_05216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05184 screenA125000Boundary05216 screenA125000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5184 screenA125000Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05216_05248 : List CellEndpoint := [
  ⟨3678531,3950061⟩,
  ⟨3678433,3949969⟩,
  ⟨3678335,3949877⟩,
  ⟨3678237,3949785⟩,
  ⟨3678139,3949694⟩,
  ⟨3678042,3949602⟩,
  ⟨3677944,3949510⟩,
  ⟨3677846,3949419⟩,
  ⟨3677748,3949327⟩,
  ⟨3677650,3949235⟩,
  ⟨3677553,3949144⟩,
  ⟨3677455,3949052⟩,
  ⟨3677357,3948960⟩,
  ⟨3677259,3948869⟩,
  ⟨3677162,3948777⟩,
  ⟨3677064,3948686⟩,
  ⟨3676966,3948594⟩,
  ⟨3676869,3948503⟩,
  ⟨3676771,3948411⟩,
  ⟨3676673,3948320⟩,
  ⟨3676576,3948228⟩,
  ⟨3676478,3948137⟩,
  ⟨3676381,3948045⟩,
  ⟨3676283,3947954⟩,
  ⟨3676186,3947863⟩,
  ⟨3676088,3947771⟩,
  ⟨3675990,3947680⟩,
  ⟨3675893,3947588⟩,
  ⟨3675796,3947497⟩,
  ⟨3675698,3947406⟩,
  ⟨3675601,3947314⟩,
  ⟨3675503,3947223⟩
]

theorem screenA125000Block05216_05248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05216 screenA125000Boundary05248 screenA125000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5216 screenA125000Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05248_05280 : List CellEndpoint := [
  ⟨3675406,3947132⟩,
  ⟨3675308,3947041⟩,
  ⟨3675211,3946949⟩,
  ⟨3675114,3946858⟩,
  ⟨3675016,3946767⟩,
  ⟨3674919,3946676⟩,
  ⟨3674822,3946584⟩,
  ⟨3674724,3946493⟩,
  ⟨3674627,3946402⟩,
  ⟨3674530,3946311⟩,
  ⟨3674433,3946220⟩,
  ⟨3674335,3946129⟩,
  ⟨3674238,3946038⟩,
  ⟨3674141,3945947⟩,
  ⟨3674044,3945855⟩,
  ⟨3673947,3945764⟩,
  ⟨3673849,3945673⟩,
  ⟨3673752,3945582⟩,
  ⟨3673655,3945491⟩,
  ⟨3673558,3945400⟩,
  ⟨3673461,3945309⟩,
  ⟨3673364,3945218⟩,
  ⟨3673267,3945127⟩,
  ⟨3673170,3945037⟩,
  ⟨3673073,3944946⟩,
  ⟨3672976,3944855⟩,
  ⟨3672879,3944764⟩,
  ⟨3672782,3944673⟩,
  ⟨3672685,3944582⟩,
  ⟨3672588,3944491⟩,
  ⟨3672491,3944400⟩,
  ⟨3672394,3944310⟩
]

theorem screenA125000Block05248_05280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05248 screenA125000Boundary05280 screenA125000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5248 screenA125000Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05280_05312 : List CellEndpoint := [
  ⟨3672297,3944219⟩,
  ⟨3672200,3944128⟩,
  ⟨3672103,3944037⟩,
  ⟨3672006,3943947⟩,
  ⟨3671910,3943856⟩,
  ⟨3671813,3943765⟩,
  ⟨3671716,3943674⟩,
  ⟨3671619,3943584⟩,
  ⟨3671522,3943493⟩,
  ⟨3671426,3943402⟩,
  ⟨3671329,3943312⟩,
  ⟨3671232,3943221⟩,
  ⟨3671136,3943131⟩,
  ⟨3671039,3943040⟩,
  ⟨3670942,3942949⟩,
  ⟨3670846,3942859⟩,
  ⟨3670749,3942768⟩,
  ⟨3670652,3942678⟩,
  ⟨3670556,3942587⟩,
  ⟨3670459,3942497⟩,
  ⟨3670362,3942406⟩,
  ⟨3670266,3942316⟩,
  ⟨3670169,3942225⟩,
  ⟨3670073,3942135⟩,
  ⟨3669976,3942045⟩,
  ⟨3669880,3941954⟩,
  ⟨3669783,3941864⟩,
  ⟨3669687,3941773⟩,
  ⟨3669590,3941683⟩,
  ⟨3669494,3941593⟩,
  ⟨3669397,3941502⟩,
  ⟨3669301,3941412⟩
]

theorem screenA125000Block05280_05312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05280 screenA125000Boundary05312 screenA125000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5280 screenA125000Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05312_05344 : List CellEndpoint := [
  ⟨3669205,3941322⟩,
  ⟨3669108,3941231⟩,
  ⟨3669012,3941141⟩,
  ⟨3668916,3941051⟩,
  ⟨3668819,3940961⟩,
  ⟨3668723,3940870⟩,
  ⟨3668627,3940780⟩,
  ⟨3668530,3940690⟩,
  ⟨3668434,3940600⟩,
  ⟨3668338,3940510⟩,
  ⟨3668242,3940419⟩,
  ⟨3668145,3940329⟩,
  ⟨3668049,3940239⟩,
  ⟨3667953,3940149⟩,
  ⟨3667857,3940059⟩,
  ⟨3667761,3939969⟩,
  ⟨3667665,3939879⟩,
  ⟨3667568,3939789⟩,
  ⟨3667472,3939699⟩,
  ⟨3667376,3939609⟩,
  ⟨3667280,3939519⟩,
  ⟨3667184,3939429⟩,
  ⟨3667088,3939339⟩,
  ⟨3666992,3939249⟩,
  ⟨3666896,3939159⟩,
  ⟨3666800,3939069⟩,
  ⟨3666704,3938979⟩,
  ⟨3666608,3938889⟩,
  ⟨3666512,3938799⟩,
  ⟨3666416,3938709⟩,
  ⟨3666320,3938620⟩,
  ⟨3666224,3938530⟩
]

theorem screenA125000Block05312_05344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05312 screenA125000Boundary05344 screenA125000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5312 screenA125000Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05344_05376 : List CellEndpoint := [
  ⟨3666128,3938440⟩,
  ⟨3666032,3938350⟩,
  ⟨3665937,3938260⟩,
  ⟨3665841,3938171⟩,
  ⟨3665745,3938081⟩,
  ⟨3665649,3937991⟩,
  ⟨3665553,3937901⟩,
  ⟨3665458,3937812⟩,
  ⟨3665362,3937722⟩,
  ⟨3665266,3937632⟩,
  ⟨3665170,3937543⟩,
  ⟨3665075,3937453⟩,
  ⟨3664979,3937363⟩,
  ⟨3664883,3937274⟩,
  ⟨3664787,3937184⟩,
  ⟨3664692,3937094⟩,
  ⟨3664596,3937005⟩,
  ⟨3664501,3936915⟩,
  ⟨3664405,3936826⟩,
  ⟨3664309,3936736⟩,
  ⟨3664214,3936647⟩,
  ⟨3664118,3936557⟩,
  ⟨3664023,3936468⟩,
  ⟨3663927,3936378⟩,
  ⟨3663832,3936289⟩,
  ⟨3663736,3936199⟩,
  ⟨3663641,3936110⟩,
  ⟨3663545,3936020⟩,
  ⟨3663450,3935931⟩,
  ⟨3663354,3935842⟩,
  ⟨3663259,3935752⟩,
  ⟨3663163,3935663⟩
]

theorem screenA125000Block05344_05376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05344 screenA125000Boundary05376 screenA125000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5344 screenA125000Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05376_05408 : List CellEndpoint := [
  ⟨3663068,3935573⟩,
  ⟨3662973,3935484⟩,
  ⟨3662877,3935395⟩,
  ⟨3662782,3935306⟩,
  ⟨3662687,3935216⟩,
  ⟨3662591,3935127⟩,
  ⟨3662496,3935038⟩,
  ⟨3662401,3934948⟩,
  ⟨3662305,3934859⟩,
  ⟨3662210,3934770⟩,
  ⟨3662115,3934681⟩,
  ⟨3662020,3934592⟩,
  ⟨3661924,3934502⟩,
  ⟨3661829,3934413⟩,
  ⟨3661734,3934324⟩,
  ⟨3661639,3934235⟩,
  ⟨3661544,3934146⟩,
  ⟨3661449,3934057⟩,
  ⟨3661353,3933968⟩,
  ⟨3661258,3933879⟩,
  ⟨3661163,3933790⟩,
  ⟨3661068,3933701⟩,
  ⟨3660973,3933612⟩,
  ⟨3660878,3933523⟩,
  ⟨3660783,3933434⟩,
  ⟨3660688,3933345⟩,
  ⟨3660593,3933256⟩,
  ⟨3660498,3933167⟩,
  ⟨3660403,3933078⟩,
  ⟨3660308,3932989⟩,
  ⟨3660213,3932900⟩,
  ⟨3660118,3932811⟩
]

theorem screenA125000Block05376_05408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05376 screenA125000Boundary05408 screenA125000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5376 screenA125000Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05408_05440 : List CellEndpoint := [
  ⟨3660023,3932722⟩,
  ⟨3659928,3932633⟩,
  ⟨3659834,3932545⟩,
  ⟨3659739,3932456⟩,
  ⟨3659644,3932367⟩,
  ⟨3659549,3932278⟩,
  ⟨3659454,3932189⟩,
  ⟨3659359,3932101⟩,
  ⟨3659265,3932012⟩,
  ⟨3659170,3931923⟩,
  ⟨3659075,3931834⟩,
  ⟨3658980,3931746⟩,
  ⟨3658886,3931657⟩,
  ⟨3658791,3931568⟩,
  ⟨3658696,3931480⟩,
  ⟨3658602,3931391⟩,
  ⟨3658507,3931302⟩,
  ⟨3658412,3931214⟩,
  ⟨3658318,3931125⟩,
  ⟨3658223,3931036⟩,
  ⟨3658128,3930948⟩,
  ⟨3658034,3930859⟩,
  ⟨3657939,3930771⟩,
  ⟨3657845,3930682⟩,
  ⟨3657750,3930594⟩,
  ⟨3657656,3930505⟩,
  ⟨3657561,3930417⟩,
  ⟨3657467,3930328⟩,
  ⟨3657372,3930240⟩,
  ⟨3657278,3930151⟩,
  ⟨3657183,3930063⟩,
  ⟨3657089,3929974⟩
]

theorem screenA125000Block05408_05440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05408 screenA125000Boundary05440 screenA125000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5408 screenA125000Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05440_05472 : List CellEndpoint := [
  ⟨3656994,3929886⟩,
  ⟨3656900,3929798⟩,
  ⟨3656805,3929709⟩,
  ⟨3656711,3929621⟩,
  ⟨3656617,3929532⟩,
  ⟨3656522,3929444⟩,
  ⟨3656428,3929356⟩,
  ⟨3656334,3929267⟩,
  ⟨3656239,3929179⟩,
  ⟨3656145,3929091⟩,
  ⟨3656051,3929003⟩,
  ⟨3655957,3928914⟩,
  ⟨3655862,3928826⟩,
  ⟨3655768,3928738⟩,
  ⟨3655674,3928650⟩,
  ⟨3655580,3928562⟩,
  ⟨3655485,3928473⟩,
  ⟨3655391,3928385⟩,
  ⟨3655297,3928297⟩,
  ⟨3655203,3928209⟩,
  ⟨3655109,3928121⟩,
  ⟨3655015,3928033⟩,
  ⟨3654921,3927945⟩,
  ⟨3654827,3927856⟩,
  ⟨3654733,3927768⟩,
  ⟨3654638,3927680⟩,
  ⟨3654544,3927592⟩,
  ⟨3654450,3927504⟩,
  ⟨3654356,3927416⟩,
  ⟨3654262,3927328⟩,
  ⟨3654168,3927240⟩,
  ⟨3654074,3927152⟩
]

theorem screenA125000Block05440_05472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05440 screenA125000Boundary05472 screenA125000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5440 screenA125000Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05472_05504 : List CellEndpoint := [
  ⟨3653981,3927064⟩,
  ⟨3653887,3926976⟩,
  ⟨3653793,3926889⟩,
  ⟨3653699,3926801⟩,
  ⟨3653605,3926713⟩,
  ⟨3653511,3926625⟩,
  ⟨3653417,3926537⟩,
  ⟨3653323,3926449⟩,
  ⟨3653229,3926361⟩,
  ⟨3653136,3926274⟩,
  ⟨3653042,3926186⟩,
  ⟨3652948,3926098⟩,
  ⟨3652854,3926010⟩,
  ⟨3652761,3925922⟩,
  ⟨3652667,3925835⟩,
  ⟨3652573,3925747⟩,
  ⟨3652479,3925659⟩,
  ⟨3652386,3925571⟩,
  ⟨3652292,3925484⟩,
  ⟨3652198,3925396⟩,
  ⟨3652105,3925308⟩,
  ⟨3652011,3925221⟩,
  ⟨3651917,3925133⟩,
  ⟨3651824,3925046⟩,
  ⟨3651730,3924958⟩,
  ⟨3651637,3924870⟩,
  ⟨3651543,3924783⟩,
  ⟨3651450,3924695⟩,
  ⟨3651356,3924608⟩,
  ⟨3651262,3924520⟩,
  ⟨3651169,3924433⟩,
  ⟨3651076,3924345⟩
]

theorem screenA125000Block05472_05504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05472 screenA125000Boundary05504 screenA125000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5472 screenA125000Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05504_05536 : List CellEndpoint := [
  ⟨3650982,3924258⟩,
  ⟨3650889,3924170⟩,
  ⟨3650795,3924083⟩,
  ⟨3650702,3923995⟩,
  ⟨3650608,3923908⟩,
  ⟨3650515,3923820⟩,
  ⟨3650421,3923733⟩,
  ⟨3650328,3923646⟩,
  ⟨3650235,3923558⟩,
  ⟨3650141,3923471⟩,
  ⟨3650048,3923383⟩,
  ⟨3649955,3923296⟩,
  ⟨3649861,3923209⟩,
  ⟨3649768,3923121⟩,
  ⟨3649675,3923034⟩,
  ⟨3649582,3922947⟩,
  ⟨3649488,3922860⟩,
  ⟨3649395,3922772⟩,
  ⟨3649302,3922685⟩,
  ⟨3649209,3922598⟩,
  ⟨3649116,3922511⟩,
  ⟨3649022,3922423⟩,
  ⟨3648929,3922336⟩,
  ⟨3648836,3922249⟩,
  ⟨3648743,3922162⟩,
  ⟨3648650,3922075⟩,
  ⟨3648557,3921988⟩,
  ⟨3648464,3921901⟩,
  ⟨3648371,3921813⟩,
  ⟨3648278,3921726⟩,
  ⟨3648185,3921639⟩,
  ⟨3648092,3921552⟩
]

theorem screenA125000Block05504_05536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05504 screenA125000Boundary05536 screenA125000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5504 screenA125000Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05536_05568 : List CellEndpoint := [
  ⟨3647999,3921465⟩,
  ⟨3647906,3921378⟩,
  ⟨3647813,3921291⟩,
  ⟨3647720,3921204⟩,
  ⟨3647627,3921117⟩,
  ⟨3647534,3921030⟩,
  ⟨3647441,3920943⟩,
  ⟨3647348,3920856⟩,
  ⟨3647255,3920769⟩,
  ⟨3647162,3920682⟩,
  ⟨3647069,3920596⟩,
  ⟨3646976,3920509⟩,
  ⟨3646884,3920422⟩,
  ⟨3646791,3920335⟩,
  ⟨3646698,3920248⟩,
  ⟨3646605,3920161⟩,
  ⟨3646512,3920074⟩,
  ⟨3646420,3919988⟩,
  ⟨3646327,3919901⟩,
  ⟨3646234,3919814⟩,
  ⟨3646141,3919727⟩,
  ⟨3646049,3919641⟩,
  ⟨3645956,3919554⟩,
  ⟨3645863,3919467⟩,
  ⟨3645771,3919380⟩,
  ⟨3645678,3919294⟩,
  ⟨3645585,3919207⟩,
  ⟨3645493,3919120⟩,
  ⟨3645400,3919034⟩,
  ⟨3645308,3918947⟩,
  ⟨3645215,3918860⟩,
  ⟨3645122,3918774⟩
]

theorem screenA125000Block05536_05568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05536 screenA125000Boundary05568 screenA125000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5536 screenA125000Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05568_05600 : List CellEndpoint := [
  ⟨3645030,3918687⟩,
  ⟨3644937,3918601⟩,
  ⟨3644845,3918514⟩,
  ⟨3644752,3918427⟩,
  ⟨3644660,3918341⟩,
  ⟨3644567,3918254⟩,
  ⟨3644475,3918168⟩,
  ⟨3644383,3918081⟩,
  ⟨3644290,3917995⟩,
  ⟨3644198,3917908⟩,
  ⟨3644105,3917822⟩,
  ⟨3644013,3917736⟩,
  ⟨3643921,3917649⟩,
  ⟨3643828,3917563⟩,
  ⟨3643736,3917476⟩,
  ⟨3643643,3917390⟩,
  ⟨3643551,3917303⟩,
  ⟨3643459,3917217⟩,
  ⟨3643367,3917131⟩,
  ⟨3643274,3917044⟩,
  ⟨3643182,3916958⟩,
  ⟨3643090,3916872⟩,
  ⟨3642998,3916786⟩,
  ⟨3642905,3916699⟩,
  ⟨3642813,3916613⟩,
  ⟨3642721,3916527⟩,
  ⟨3642629,3916440⟩,
  ⟨3642537,3916354⟩,
  ⟨3642444,3916268⟩,
  ⟨3642352,3916182⟩,
  ⟨3642260,3916096⟩,
  ⟨3642168,3916009⟩
]

theorem screenA125000Block05568_05600 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05568 screenA125000Boundary05600 screenA125000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5568 screenA125000Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05600_05632 : List CellEndpoint := [
  ⟨3642076,3915923⟩,
  ⟨3641984,3915837⟩,
  ⟨3641892,3915751⟩,
  ⟨3641800,3915665⟩,
  ⟨3641708,3915579⟩,
  ⟨3641616,3915493⟩,
  ⟨3641524,3915407⟩,
  ⟨3641432,3915321⟩,
  ⟨3641340,3915235⟩,
  ⟨3641248,3915148⟩,
  ⟨3641156,3915062⟩,
  ⟨3641064,3914976⟩,
  ⟨3640972,3914890⟩,
  ⟨3640880,3914804⟩,
  ⟨3640788,3914719⟩,
  ⟨3640696,3914633⟩,
  ⟨3640605,3914547⟩,
  ⟨3640513,3914461⟩,
  ⟨3640421,3914375⟩,
  ⟨3640329,3914289⟩,
  ⟨3640237,3914203⟩,
  ⟨3640145,3914117⟩,
  ⟨3640054,3914031⟩,
  ⟨3639962,3913945⟩,
  ⟨3639870,3913860⟩,
  ⟨3639778,3913774⟩,
  ⟨3639687,3913688⟩,
  ⟨3639595,3913602⟩,
  ⟨3639503,3913516⟩,
  ⟨3639412,3913431⟩,
  ⟨3639320,3913345⟩,
  ⟨3639228,3913259⟩
]

theorem screenA125000Block05600_05632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05600 screenA125000Boundary05632 screenA125000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5600 screenA125000Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05120_05184 : List CellEndpoint := screenA125000Rows05120_05152++screenA125000Rows05152_05184
theorem screenA125000Block05120_05184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary05184 screenA125000Rows05120_05184 :=
  screenA125000Block05120_05152.append screenA125000Block05152_05184

def screenA125000Rows05184_05248 : List CellEndpoint := screenA125000Rows05184_05216++screenA125000Rows05216_05248
theorem screenA125000Block05184_05248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05184 screenA125000Boundary05248 screenA125000Rows05184_05248 :=
  screenA125000Block05184_05216.append screenA125000Block05216_05248

def screenA125000Rows05120_05248 : List CellEndpoint := screenA125000Rows05120_05184++screenA125000Rows05184_05248
theorem screenA125000Block05120_05248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary05248 screenA125000Rows05120_05248 :=
  screenA125000Block05120_05184.append screenA125000Block05184_05248

def screenA125000Rows05248_05312 : List CellEndpoint := screenA125000Rows05248_05280++screenA125000Rows05280_05312
theorem screenA125000Block05248_05312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05248 screenA125000Boundary05312 screenA125000Rows05248_05312 :=
  screenA125000Block05248_05280.append screenA125000Block05280_05312

def screenA125000Rows05312_05376 : List CellEndpoint := screenA125000Rows05312_05344++screenA125000Rows05344_05376
theorem screenA125000Block05312_05376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05312 screenA125000Boundary05376 screenA125000Rows05312_05376 :=
  screenA125000Block05312_05344.append screenA125000Block05344_05376

def screenA125000Rows05248_05376 : List CellEndpoint := screenA125000Rows05248_05312++screenA125000Rows05312_05376
theorem screenA125000Block05248_05376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05248 screenA125000Boundary05376 screenA125000Rows05248_05376 :=
  screenA125000Block05248_05312.append screenA125000Block05312_05376

def screenA125000Rows05120_05376 : List CellEndpoint := screenA125000Rows05120_05248++screenA125000Rows05248_05376
theorem screenA125000Block05120_05376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary05376 screenA125000Rows05120_05376 :=
  screenA125000Block05120_05248.append screenA125000Block05248_05376

def screenA125000Rows05376_05440 : List CellEndpoint := screenA125000Rows05376_05408++screenA125000Rows05408_05440
theorem screenA125000Block05376_05440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05376 screenA125000Boundary05440 screenA125000Rows05376_05440 :=
  screenA125000Block05376_05408.append screenA125000Block05408_05440

def screenA125000Rows05440_05504 : List CellEndpoint := screenA125000Rows05440_05472++screenA125000Rows05472_05504
theorem screenA125000Block05440_05504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05440 screenA125000Boundary05504 screenA125000Rows05440_05504 :=
  screenA125000Block05440_05472.append screenA125000Block05472_05504

def screenA125000Rows05376_05504 : List CellEndpoint := screenA125000Rows05376_05440++screenA125000Rows05440_05504
theorem screenA125000Block05376_05504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05376 screenA125000Boundary05504 screenA125000Rows05376_05504 :=
  screenA125000Block05376_05440.append screenA125000Block05440_05504

def screenA125000Rows05504_05568 : List CellEndpoint := screenA125000Rows05504_05536++screenA125000Rows05536_05568
theorem screenA125000Block05504_05568 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05504 screenA125000Boundary05568 screenA125000Rows05504_05568 :=
  screenA125000Block05504_05536.append screenA125000Block05536_05568

def screenA125000Rows05568_05632 : List CellEndpoint := screenA125000Rows05568_05600++screenA125000Rows05600_05632
theorem screenA125000Block05568_05632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05568 screenA125000Boundary05632 screenA125000Rows05568_05632 :=
  screenA125000Block05568_05600.append screenA125000Block05600_05632

def screenA125000Rows05504_05632 : List CellEndpoint := screenA125000Rows05504_05568++screenA125000Rows05568_05632
theorem screenA125000Block05504_05632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05504 screenA125000Boundary05632 screenA125000Rows05504_05632 :=
  screenA125000Block05504_05568.append screenA125000Block05568_05632

def screenA125000Rows05376_05632 : List CellEndpoint := screenA125000Rows05376_05504++screenA125000Rows05504_05632
theorem screenA125000Block05376_05632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05376 screenA125000Boundary05632 screenA125000Rows05376_05632 :=
  screenA125000Block05376_05504.append screenA125000Block05504_05632

def screenA125000Rows05120_05632 : List CellEndpoint := screenA125000Rows05120_05376++screenA125000Rows05376_05632
theorem screenA125000Block05120_05632 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary05632 screenA125000Rows05120_05632 :=
  screenA125000Block05120_05376.append screenA125000Block05376_05632

end V8.RealModel.ScreenGrid
