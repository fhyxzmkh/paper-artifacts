import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows03584_03616 : List CellEndpoint := [
  ⟨3823155,4085975⟩,
  ⟨3823017,4085845⟩,
  ⟨3822880,4085716⟩,
  ⟨3822742,4085586⟩,
  ⟨3822605,4085457⟩,
  ⟨3822467,4085327⟩,
  ⟨3822330,4085198⟩,
  ⟨3822193,4085069⟩,
  ⟨3822056,4084939⟩,
  ⟨3821918,4084810⟩,
  ⟨3821781,4084681⟩,
  ⟨3821644,4084552⟩,
  ⟨3821507,4084422⟩,
  ⟨3821370,4084293⟩,
  ⟨3821233,4084164⟩,
  ⟨3821096,4084035⟩,
  ⟨3820959,4083906⟩,
  ⟨3820822,4083777⟩,
  ⟨3820685,4083648⟩,
  ⟨3820548,4083519⟩,
  ⟨3820411,4083390⟩,
  ⟨3820274,4083261⟩,
  ⟨3820137,4083132⟩,
  ⟨3820001,4083004⟩,
  ⟨3819864,4082875⟩,
  ⟨3819727,4082746⟩,
  ⟨3819591,4082617⟩,
  ⟨3819454,4082489⟩,
  ⟨3819317,4082360⟩,
  ⟨3819181,4082231⟩,
  ⟨3819044,4082103⟩,
  ⟨3818908,4081974⟩
]

theorem screenA106600Block03584_03616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03584 screenA106600Boundary03616 screenA106600Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3584 screenA106600Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03616_03648 : List CellEndpoint := [
  ⟨3818771,4081846⟩,
  ⟨3818635,4081717⟩,
  ⟨3818499,4081589⟩,
  ⟨3818362,4081460⟩,
  ⟨3818226,4081332⟩,
  ⟨3818090,4081203⟩,
  ⟨3817953,4081075⟩,
  ⟨3817817,4080947⟩,
  ⟨3817681,4080819⟩,
  ⟨3817545,4080690⟩,
  ⟨3817409,4080562⟩,
  ⟨3817273,4080434⟩,
  ⟨3817137,4080306⟩,
  ⟨3817001,4080178⟩,
  ⟨3816865,4080050⟩,
  ⟨3816729,4079921⟩,
  ⟨3816593,4079793⟩,
  ⟨3816457,4079665⟩,
  ⟨3816321,4079537⟩,
  ⟨3816185,4079410⟩,
  ⟨3816049,4079282⟩,
  ⟨3815914,4079154⟩,
  ⟨3815778,4079026⟩,
  ⟨3815642,4078898⟩,
  ⟨3815506,4078770⟩,
  ⟨3815371,4078643⟩,
  ⟨3815235,4078515⟩,
  ⟨3815100,4078387⟩,
  ⟨3814964,4078260⟩,
  ⟨3814829,4078132⟩,
  ⟨3814693,4078004⟩,
  ⟨3814558,4077877⟩
]

theorem screenA106600Block03616_03648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03616 screenA106600Boundary03648 screenA106600Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3616 screenA106600Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03648_03680 : List CellEndpoint := [
  ⟨3814422,4077749⟩,
  ⟨3814287,4077622⟩,
  ⟨3814152,4077494⟩,
  ⟨3814016,4077367⟩,
  ⟨3813881,4077240⟩,
  ⟨3813746,4077112⟩,
  ⟨3813611,4076985⟩,
  ⟨3813476,4076858⟩,
  ⟨3813340,4076730⟩,
  ⟨3813205,4076603⟩,
  ⟨3813070,4076476⟩,
  ⟨3812935,4076349⟩,
  ⟨3812800,4076222⟩,
  ⟨3812665,4076094⟩,
  ⟨3812530,4075967⟩,
  ⟨3812395,4075840⟩,
  ⟨3812261,4075713⟩,
  ⟨3812126,4075586⟩,
  ⟨3811991,4075459⟩,
  ⟨3811856,4075332⟩,
  ⟨3811721,4075205⟩,
  ⟨3811587,4075079⟩,
  ⟨3811452,4074952⟩,
  ⟨3811317,4074825⟩,
  ⟨3811183,4074698⟩,
  ⟨3811048,4074571⟩,
  ⟨3810914,4074445⟩,
  ⟨3810779,4074318⟩,
  ⟨3810645,4074191⟩,
  ⟨3810510,4074065⟩,
  ⟨3810376,4073938⟩,
  ⟨3810241,4073812⟩
]

theorem screenA106600Block03648_03680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03648 screenA106600Boundary03680 screenA106600Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3648 screenA106600Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03680_03712 : List CellEndpoint := [
  ⟨3810107,4073685⟩,
  ⟨3809973,4073559⟩,
  ⟨3809838,4073432⟩,
  ⟨3809704,4073306⟩,
  ⟨3809570,4073179⟩,
  ⟨3809436,4073053⟩,
  ⟨3809301,4072927⟩,
  ⟨3809167,4072800⟩,
  ⟨3809033,4072674⟩,
  ⟨3808899,4072548⟩,
  ⟨3808765,4072422⟩,
  ⟨3808631,4072295⟩,
  ⟨3808497,4072169⟩,
  ⟨3808363,4072043⟩,
  ⟨3808229,4071917⟩,
  ⟨3808095,4071791⟩,
  ⟨3807962,4071665⟩,
  ⟨3807828,4071539⟩,
  ⟨3807694,4071413⟩,
  ⟨3807560,4071287⟩,
  ⟨3807427,4071161⟩,
  ⟨3807293,4071035⟩,
  ⟨3807159,4070909⟩,
  ⟨3807026,4070783⟩,
  ⟨3806892,4070658⟩,
  ⟨3806758,4070532⟩,
  ⟨3806625,4070406⟩,
  ⟨3806491,4070281⟩,
  ⟨3806358,4070155⟩,
  ⟨3806225,4070029⟩,
  ⟨3806091,4069904⟩,
  ⟨3805958,4069778⟩
]

theorem screenA106600Block03680_03712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03680 screenA106600Boundary03712 screenA106600Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3680 screenA106600Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03712_03744 : List CellEndpoint := [
  ⟨3805824,4069652⟩,
  ⟨3805691,4069527⟩,
  ⟨3805558,4069401⟩,
  ⟨3805425,4069276⟩,
  ⟨3805291,4069151⟩,
  ⟨3805158,4069025⟩,
  ⟨3805025,4068900⟩,
  ⟨3804892,4068774⟩,
  ⟨3804759,4068649⟩,
  ⟨3804626,4068524⟩,
  ⟨3804493,4068399⟩,
  ⟨3804360,4068273⟩,
  ⟨3804227,4068148⟩,
  ⟨3804094,4068023⟩,
  ⟨3803961,4067898⟩,
  ⟨3803828,4067773⟩,
  ⟨3803695,4067648⟩,
  ⟨3803563,4067523⟩,
  ⟨3803430,4067398⟩,
  ⟨3803297,4067273⟩,
  ⟨3803164,4067148⟩,
  ⟨3803032,4067023⟩,
  ⟨3802899,4066898⟩,
  ⟨3802767,4066773⟩,
  ⟨3802634,4066648⟩,
  ⟨3802501,4066524⟩,
  ⟨3802369,4066399⟩,
  ⟨3802236,4066274⟩,
  ⟨3802104,4066149⟩,
  ⟨3801972,4066025⟩,
  ⟨3801839,4065900⟩,
  ⟨3801707,4065775⟩
]

theorem screenA106600Block03712_03744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03712 screenA106600Boundary03744 screenA106600Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3712 screenA106600Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03744_03776 : List CellEndpoint := [
  ⟨3801575,4065651⟩,
  ⟨3801442,4065526⟩,
  ⟨3801310,4065402⟩,
  ⟨3801178,4065277⟩,
  ⟨3801046,4065153⟩,
  ⟨3800913,4065028⟩,
  ⟨3800781,4064904⟩,
  ⟨3800649,4064780⟩,
  ⟨3800517,4064655⟩,
  ⟨3800385,4064531⟩,
  ⟨3800253,4064407⟩,
  ⟨3800121,4064282⟩,
  ⟨3799989,4064158⟩,
  ⟨3799857,4064034⟩,
  ⟨3799725,4063910⟩,
  ⟨3799593,4063786⟩,
  ⟨3799462,4063662⟩,
  ⟨3799330,4063537⟩,
  ⟨3799198,4063413⟩,
  ⟨3799066,4063289⟩,
  ⟨3798934,4063165⟩,
  ⟨3798803,4063041⟩,
  ⟨3798671,4062917⟩,
  ⟨3798540,4062794⟩,
  ⟨3798408,4062670⟩,
  ⟨3798276,4062546⟩,
  ⟨3798145,4062422⟩,
  ⟨3798013,4062298⟩,
  ⟨3797882,4062174⟩,
  ⟨3797751,4062051⟩,
  ⟨3797619,4061927⟩,
  ⟨3797488,4061803⟩
]

theorem screenA106600Block03744_03776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03744 screenA106600Boundary03776 screenA106600Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3744 screenA106600Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03776_03808 : List CellEndpoint := [
  ⟨3797356,4061680⟩,
  ⟨3797225,4061556⟩,
  ⟨3797094,4061433⟩,
  ⟨3796963,4061309⟩,
  ⟨3796831,4061186⟩,
  ⟨3796700,4061062⟩,
  ⟨3796569,4060939⟩,
  ⟨3796438,4060815⟩,
  ⟨3796307,4060692⟩,
  ⟨3796176,4060568⟩,
  ⟨3796045,4060445⟩,
  ⟨3795914,4060322⟩,
  ⟨3795783,4060198⟩,
  ⟨3795652,4060075⟩,
  ⟨3795521,4059952⟩,
  ⟨3795390,4059829⟩,
  ⟨3795259,4059706⟩,
  ⟨3795128,4059582⟩,
  ⟨3794998,4059459⟩,
  ⟨3794867,4059336⟩,
  ⟨3794736,4059213⟩,
  ⟨3794605,4059090⟩,
  ⟨3794475,4058967⟩,
  ⟨3794344,4058844⟩,
  ⟨3794214,4058721⟩,
  ⟨3794083,4058598⟩,
  ⟨3793952,4058475⟩,
  ⟨3793822,4058353⟩,
  ⟨3793691,4058230⟩,
  ⟨3793561,4058107⟩,
  ⟨3793431,4057984⟩,
  ⟨3793300,4057861⟩
]

theorem screenA106600Block03776_03808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03776 screenA106600Boundary03808 screenA106600Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3776 screenA106600Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03808_03840 : List CellEndpoint := [
  ⟨3793170,4057739⟩,
  ⟨3793039,4057616⟩,
  ⟨3792909,4057493⟩,
  ⟨3792779,4057371⟩,
  ⟨3792649,4057248⟩,
  ⟨3792518,4057126⟩,
  ⟨3792388,4057003⟩,
  ⟨3792258,4056881⟩,
  ⟨3792128,4056758⟩,
  ⟨3791998,4056636⟩,
  ⟨3791868,4056513⟩,
  ⟨3791738,4056391⟩,
  ⟨3791608,4056268⟩,
  ⟨3791478,4056146⟩,
  ⟨3791348,4056024⟩,
  ⟨3791218,4055902⟩,
  ⟨3791088,4055779⟩,
  ⟨3790958,4055657⟩,
  ⟨3790828,4055535⟩,
  ⟨3790699,4055413⟩,
  ⟨3790569,4055291⟩,
  ⟨3790439,4055169⟩,
  ⟨3790309,4055046⟩,
  ⟨3790180,4054924⟩,
  ⟨3790050,4054802⟩,
  ⟨3789920,4054680⟩,
  ⟨3789791,4054558⟩,
  ⟨3789661,4054436⟩,
  ⟨3789532,4054315⟩,
  ⟨3789402,4054193⟩,
  ⟨3789273,4054071⟩,
  ⟨3789143,4053949⟩
]

theorem screenA106600Block03808_03840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03808 screenA106600Boundary03840 screenA106600Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3808 screenA106600Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03840_03872 : List CellEndpoint := [
  ⟨3789014,4053827⟩,
  ⟨3788885,4053705⟩,
  ⟨3788755,4053584⟩,
  ⟨3788626,4053462⟩,
  ⟨3788497,4053340⟩,
  ⟨3788367,4053219⟩,
  ⟨3788238,4053097⟩,
  ⟨3788109,4052976⟩,
  ⟨3787980,4052854⟩,
  ⟨3787851,4052732⟩,
  ⟨3787722,4052611⟩,
  ⟨3787593,4052489⟩,
  ⟨3787463,4052368⟩,
  ⟨3787334,4052247⟩,
  ⟨3787205,4052125⟩,
  ⟨3787077,4052004⟩,
  ⟨3786948,4051882⟩,
  ⟨3786819,4051761⟩,
  ⟨3786690,4051640⟩,
  ⟨3786561,4051519⟩,
  ⟨3786432,4051397⟩,
  ⟨3786303,4051276⟩,
  ⟨3786175,4051155⟩,
  ⟨3786046,4051034⟩,
  ⟨3785917,4050913⟩,
  ⟨3785789,4050792⟩,
  ⟨3785660,4050671⟩,
  ⟨3785531,4050550⟩,
  ⟨3785403,4050429⟩,
  ⟨3785274,4050308⟩,
  ⟨3785146,4050187⟩,
  ⟨3785017,4050066⟩
]

theorem screenA106600Block03840_03872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03840 screenA106600Boundary03872 screenA106600Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3840 screenA106600Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03872_03904 : List CellEndpoint := [
  ⟨3784889,4049945⟩,
  ⟨3784760,4049824⟩,
  ⟨3784632,4049703⟩,
  ⟨3784503,4049582⟩,
  ⟨3784375,4049462⟩,
  ⟨3784247,4049341⟩,
  ⟨3784119,4049220⟩,
  ⟨3783990,4049099⟩,
  ⟨3783862,4048979⟩,
  ⟨3783734,4048858⟩,
  ⟨3783606,4048737⟩,
  ⟨3783478,4048617⟩,
  ⟨3783349,4048496⟩,
  ⟨3783221,4048376⟩,
  ⟨3783093,4048255⟩,
  ⟨3782965,4048135⟩,
  ⟨3782837,4048014⟩,
  ⟨3782709,4047894⟩,
  ⟨3782581,4047774⟩,
  ⟨3782453,4047653⟩,
  ⟨3782326,4047533⟩,
  ⟨3782198,4047413⟩,
  ⟨3782070,4047292⟩,
  ⟨3781942,4047172⟩,
  ⟨3781814,4047052⟩,
  ⟨3781687,4046932⟩,
  ⟨3781559,4046812⟩,
  ⟨3781431,4046691⟩,
  ⟨3781304,4046571⟩,
  ⟨3781176,4046451⟩,
  ⟨3781048,4046331⟩,
  ⟨3780921,4046211⟩
]

theorem screenA106600Block03872_03904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03872 screenA106600Boundary03904 screenA106600Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3872 screenA106600Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03904_03936 : List CellEndpoint := [
  ⟨3780793,4046091⟩,
  ⟨3780666,4045971⟩,
  ⟨3780538,4045851⟩,
  ⟨3780411,4045731⟩,
  ⟨3780283,4045611⟩,
  ⟨3780156,4045491⟩,
  ⟨3780029,4045372⟩,
  ⟨3779901,4045252⟩,
  ⟨3779774,4045132⟩,
  ⟨3779647,4045012⟩,
  ⟨3779520,4044893⟩,
  ⟨3779392,4044773⟩,
  ⟨3779265,4044653⟩,
  ⟨3779138,4044534⟩,
  ⟨3779011,4044414⟩,
  ⟨3778884,4044294⟩,
  ⟨3778757,4044175⟩,
  ⟨3778630,4044055⟩,
  ⟨3778503,4043936⟩,
  ⟨3778376,4043816⟩,
  ⟨3778249,4043697⟩,
  ⟨3778122,4043577⟩,
  ⟨3777995,4043458⟩,
  ⟨3777868,4043339⟩,
  ⟨3777741,4043219⟩,
  ⟨3777614,4043100⟩,
  ⟨3777488,4042981⟩,
  ⟨3777361,4042861⟩,
  ⟨3777234,4042742⟩,
  ⟨3777107,4042623⟩,
  ⟨3776981,4042504⟩,
  ⟨3776854,4042385⟩
]

theorem screenA106600Block03904_03936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03904 screenA106600Boundary03936 screenA106600Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3904 screenA106600Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03936_03968 : List CellEndpoint := [
  ⟨3776727,4042265⟩,
  ⟨3776601,4042146⟩,
  ⟨3776474,4042027⟩,
  ⟨3776348,4041908⟩,
  ⟨3776221,4041789⟩,
  ⟨3776095,4041670⟩,
  ⟨3775968,4041551⟩,
  ⟨3775842,4041432⟩,
  ⟨3775715,4041313⟩,
  ⟨3775589,4041195⟩,
  ⟨3775463,4041076⟩,
  ⟨3775336,4040957⟩,
  ⟨3775210,4040838⟩,
  ⟨3775084,4040719⟩,
  ⟨3774958,4040601⟩,
  ⟨3774831,4040482⟩,
  ⟨3774705,4040363⟩,
  ⟨3774579,4040244⟩,
  ⟨3774453,4040126⟩,
  ⟨3774327,4040007⟩,
  ⟨3774201,4039889⟩,
  ⟨3774075,4039770⟩,
  ⟨3773949,4039652⟩,
  ⟨3773823,4039533⟩,
  ⟨3773697,4039415⟩,
  ⟨3773571,4039296⟩,
  ⟨3773445,4039178⟩,
  ⟨3773319,4039059⟩,
  ⟨3773193,4038941⟩,
  ⟨3773068,4038823⟩,
  ⟨3772942,4038704⟩,
  ⟨3772816,4038586⟩
]

theorem screenA106600Block03936_03968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03936 screenA106600Boundary03968 screenA106600Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3936 screenA106600Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03968_04000 : List CellEndpoint := [
  ⟨3772690,4038468⟩,
  ⟨3772565,4038349⟩,
  ⟨3772439,4038231⟩,
  ⟨3772313,4038113⟩,
  ⟨3772188,4037995⟩,
  ⟨3772062,4037877⟩,
  ⟨3771937,4037759⟩,
  ⟨3771811,4037641⟩,
  ⟨3771686,4037522⟩,
  ⟨3771560,4037404⟩,
  ⟨3771435,4037286⟩,
  ⟨3771309,4037168⟩,
  ⟨3771184,4037051⟩,
  ⟨3771059,4036933⟩,
  ⟨3770933,4036815⟩,
  ⟨3770808,4036697⟩,
  ⟨3770683,4036579⟩,
  ⟨3770557,4036461⟩,
  ⟨3770432,4036343⟩,
  ⟨3770307,4036226⟩,
  ⟨3770182,4036108⟩,
  ⟨3770057,4035990⟩,
  ⟨3769932,4035872⟩,
  ⟨3769807,4035755⟩,
  ⟨3769681,4035637⟩,
  ⟨3769556,4035520⟩,
  ⟨3769431,4035402⟩,
  ⟨3769306,4035284⟩,
  ⟨3769182,4035167⟩,
  ⟨3769057,4035049⟩,
  ⟨3768932,4034932⟩,
  ⟨3768807,4034815⟩
]

theorem screenA106600Block03968_04000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03968 screenA106600Boundary04000 screenA106600Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3968 screenA106600Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04000_04032 : List CellEndpoint := [
  ⟨3768682,4034697⟩,
  ⟨3768557,4034580⟩,
  ⟨3768432,4034462⟩,
  ⟨3768308,4034345⟩,
  ⟨3768183,4034228⟩,
  ⟨3768058,4034110⟩,
  ⟨3767934,4033993⟩,
  ⟨3767809,4033876⟩,
  ⟨3767684,4033759⟩,
  ⟨3767560,4033642⟩,
  ⟨3767435,4033524⟩,
  ⟨3767311,4033407⟩,
  ⟨3767186,4033290⟩,
  ⟨3767062,4033173⟩,
  ⟨3766937,4033056⟩,
  ⟨3766813,4032939⟩,
  ⟨3766688,4032822⟩,
  ⟨3766564,4032705⟩,
  ⟨3766440,4032588⟩,
  ⟨3766315,4032471⟩,
  ⟨3766191,4032354⟩,
  ⟨3766067,4032237⟩,
  ⟨3765943,4032120⟩,
  ⟨3765818,4032004⟩,
  ⟨3765694,4031887⟩,
  ⟨3765570,4031770⟩,
  ⟨3765446,4031653⟩,
  ⟨3765322,4031537⟩,
  ⟨3765198,4031420⟩,
  ⟨3765074,4031303⟩,
  ⟨3764950,4031187⟩,
  ⟨3764826,4031070⟩
]

theorem screenA106600Block04000_04032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04000 screenA106600Boundary04032 screenA106600Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4000 screenA106600Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04032_04064 : List CellEndpoint := [
  ⟨3764702,4030953⟩,
  ⟨3764578,4030837⟩,
  ⟨3764454,4030720⟩,
  ⟨3764330,4030604⟩,
  ⟨3764206,4030487⟩,
  ⟨3764082,4030371⟩,
  ⟨3763959,4030254⟩,
  ⟨3763835,4030138⟩,
  ⟨3763711,4030022⟩,
  ⟨3763587,4029905⟩,
  ⟨3763464,4029789⟩,
  ⟨3763340,4029673⟩,
  ⟨3763216,4029556⟩,
  ⟨3763093,4029440⟩,
  ⟨3762969,4029324⟩,
  ⟨3762846,4029208⟩,
  ⟨3762722,4029092⟩,
  ⟨3762599,4028975⟩,
  ⟨3762475,4028859⟩,
  ⟨3762352,4028743⟩,
  ⟨3762228,4028627⟩,
  ⟨3762105,4028511⟩,
  ⟨3761981,4028395⟩,
  ⟨3761858,4028279⟩,
  ⟨3761735,4028163⟩,
  ⟨3761611,4028047⟩,
  ⟨3761488,4027931⟩,
  ⟨3761365,4027815⟩,
  ⟨3761242,4027700⟩,
  ⟨3761119,4027584⟩,
  ⟨3760995,4027468⟩,
  ⟨3760872,4027352⟩
]

theorem screenA106600Block04032_04064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04032 screenA106600Boundary04064 screenA106600Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4032 screenA106600Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04064_04096 : List CellEndpoint := [
  ⟨3760749,4027236⟩,
  ⟨3760626,4027121⟩,
  ⟨3760503,4027005⟩,
  ⟨3760380,4026889⟩,
  ⟨3760257,4026774⟩,
  ⟨3760134,4026658⟩,
  ⟨3760011,4026542⟩,
  ⟨3759888,4026427⟩,
  ⟨3759765,4026311⟩,
  ⟨3759642,4026196⟩,
  ⟨3759520,4026080⟩,
  ⟨3759397,4025965⟩,
  ⟨3759274,4025849⟩,
  ⟨3759151,4025734⟩,
  ⟨3759029,4025618⟩,
  ⟨3758906,4025503⟩,
  ⟨3758783,4025388⟩,
  ⟨3758661,4025272⟩,
  ⟨3758538,4025157⟩,
  ⟨3758415,4025042⟩,
  ⟨3758293,4024926⟩,
  ⟨3758170,4024811⟩,
  ⟨3758048,4024696⟩,
  ⟨3757925,4024581⟩,
  ⟨3757803,4024466⟩,
  ⟨3757680,4024350⟩,
  ⟨3757558,4024235⟩,
  ⟨3757435,4024120⟩,
  ⟨3757313,4024005⟩,
  ⟨3757191,4023890⟩,
  ⟨3757068,4023775⟩,
  ⟨3756946,4023660⟩
]

theorem screenA106600Block04064_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04064 screenA106600Boundary04096 screenA106600Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4064 screenA106600Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03584_03648 : List CellEndpoint := screenA106600Rows03584_03616++screenA106600Rows03616_03648
theorem screenA106600Block03584_03648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03584 screenA106600Boundary03648 screenA106600Rows03584_03648 :=
  screenA106600Block03584_03616.append screenA106600Block03616_03648

def screenA106600Rows03648_03712 : List CellEndpoint := screenA106600Rows03648_03680++screenA106600Rows03680_03712
theorem screenA106600Block03648_03712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03648 screenA106600Boundary03712 screenA106600Rows03648_03712 :=
  screenA106600Block03648_03680.append screenA106600Block03680_03712

def screenA106600Rows03584_03712 : List CellEndpoint := screenA106600Rows03584_03648++screenA106600Rows03648_03712
theorem screenA106600Block03584_03712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03584 screenA106600Boundary03712 screenA106600Rows03584_03712 :=
  screenA106600Block03584_03648.append screenA106600Block03648_03712

def screenA106600Rows03712_03776 : List CellEndpoint := screenA106600Rows03712_03744++screenA106600Rows03744_03776
theorem screenA106600Block03712_03776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03712 screenA106600Boundary03776 screenA106600Rows03712_03776 :=
  screenA106600Block03712_03744.append screenA106600Block03744_03776

def screenA106600Rows03776_03840 : List CellEndpoint := screenA106600Rows03776_03808++screenA106600Rows03808_03840
theorem screenA106600Block03776_03840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03776 screenA106600Boundary03840 screenA106600Rows03776_03840 :=
  screenA106600Block03776_03808.append screenA106600Block03808_03840

def screenA106600Rows03712_03840 : List CellEndpoint := screenA106600Rows03712_03776++screenA106600Rows03776_03840
theorem screenA106600Block03712_03840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03712 screenA106600Boundary03840 screenA106600Rows03712_03840 :=
  screenA106600Block03712_03776.append screenA106600Block03776_03840

def screenA106600Rows03584_03840 : List CellEndpoint := screenA106600Rows03584_03712++screenA106600Rows03712_03840
theorem screenA106600Block03584_03840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03584 screenA106600Boundary03840 screenA106600Rows03584_03840 :=
  screenA106600Block03584_03712.append screenA106600Block03712_03840

def screenA106600Rows03840_03904 : List CellEndpoint := screenA106600Rows03840_03872++screenA106600Rows03872_03904
theorem screenA106600Block03840_03904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03840 screenA106600Boundary03904 screenA106600Rows03840_03904 :=
  screenA106600Block03840_03872.append screenA106600Block03872_03904

def screenA106600Rows03904_03968 : List CellEndpoint := screenA106600Rows03904_03936++screenA106600Rows03936_03968
theorem screenA106600Block03904_03968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03904 screenA106600Boundary03968 screenA106600Rows03904_03968 :=
  screenA106600Block03904_03936.append screenA106600Block03936_03968

def screenA106600Rows03840_03968 : List CellEndpoint := screenA106600Rows03840_03904++screenA106600Rows03904_03968
theorem screenA106600Block03840_03968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03840 screenA106600Boundary03968 screenA106600Rows03840_03968 :=
  screenA106600Block03840_03904.append screenA106600Block03904_03968

def screenA106600Rows03968_04032 : List CellEndpoint := screenA106600Rows03968_04000++screenA106600Rows04000_04032
theorem screenA106600Block03968_04032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03968 screenA106600Boundary04032 screenA106600Rows03968_04032 :=
  screenA106600Block03968_04000.append screenA106600Block04000_04032

def screenA106600Rows04032_04096 : List CellEndpoint := screenA106600Rows04032_04064++screenA106600Rows04064_04096
theorem screenA106600Block04032_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04032 screenA106600Boundary04096 screenA106600Rows04032_04096 :=
  screenA106600Block04032_04064.append screenA106600Block04064_04096

def screenA106600Rows03968_04096 : List CellEndpoint := screenA106600Rows03968_04032++screenA106600Rows04032_04096
theorem screenA106600Block03968_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03968 screenA106600Boundary04096 screenA106600Rows03968_04096 :=
  screenA106600Block03968_04032.append screenA106600Block04032_04096

def screenA106600Rows03840_04096 : List CellEndpoint := screenA106600Rows03840_03968++screenA106600Rows03968_04096
theorem screenA106600Block03840_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03840 screenA106600Boundary04096 screenA106600Rows03840_04096 :=
  screenA106600Block03840_03968.append screenA106600Block03968_04096

def screenA106600Rows03584_04096 : List CellEndpoint := screenA106600Rows03584_03840++screenA106600Rows03840_04096
theorem screenA106600Block03584_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03584 screenA106600Boundary04096 screenA106600Rows03584_04096 :=
  screenA106600Block03584_03840.append screenA106600Block03840_04096

end V8.RealModel.ScreenGrid
