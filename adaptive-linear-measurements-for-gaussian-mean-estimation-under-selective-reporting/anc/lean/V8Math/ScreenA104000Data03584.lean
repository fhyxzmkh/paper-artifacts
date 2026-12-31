import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows03584_03616 : List CellEndpoint := [
  ⟨3816829,4080018⟩,
  ⟨3816691,4079888⟩,
  ⟨3816554,4079759⟩,
  ⟨3816416,4079629⟩,
  ⟨3816279,4079499⟩,
  ⟨3816141,4079370⟩,
  ⟨3816003,4079240⟩,
  ⟨3815866,4079111⟩,
  ⟨3815729,4078981⟩,
  ⟨3815591,4078852⟩,
  ⟨3815454,4078722⟩,
  ⟨3815316,4078593⟩,
  ⟨3815179,4078464⟩,
  ⟨3815042,4078334⟩,
  ⟨3814904,4078205⟩,
  ⟨3814767,4078076⟩,
  ⟨3814630,4077947⟩,
  ⟨3814493,4077817⟩,
  ⟨3814356,4077688⟩,
  ⟨3814219,4077559⟩,
  ⟨3814082,4077430⟩,
  ⟨3813945,4077301⟩,
  ⟨3813808,4077172⟩,
  ⟨3813671,4077043⟩,
  ⟨3813534,4076914⟩,
  ⟨3813397,4076785⟩,
  ⟨3813260,4076656⟩,
  ⟨3813123,4076527⟩,
  ⟨3812986,4076398⟩,
  ⟨3812850,4076270⟩,
  ⟨3812713,4076141⟩,
  ⟨3812576,4076012⟩
]

theorem screenA104000Block03584_03616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03584 screenA104000Boundary03616 screenA104000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3584 screenA104000Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03616_03648 : List CellEndpoint := [
  ⟨3812439,4075883⟩,
  ⟨3812303,4075755⟩,
  ⟨3812166,4075626⟩,
  ⟨3812030,4075498⟩,
  ⟨3811893,4075369⟩,
  ⟨3811757,4075240⟩,
  ⟨3811620,4075112⟩,
  ⟨3811484,4074983⟩,
  ⟨3811347,4074855⟩,
  ⟨3811211,4074727⟩,
  ⟨3811075,4074598⟩,
  ⟨3810938,4074470⟩,
  ⟨3810802,4074342⟩,
  ⟨3810666,4074213⟩,
  ⟨3810530,4074085⟩,
  ⟨3810394,4073957⟩,
  ⟨3810257,4073829⟩,
  ⟨3810121,4073700⟩,
  ⟨3809985,4073572⟩,
  ⟨3809849,4073444⟩,
  ⟨3809713,4073316⟩,
  ⟨3809577,4073188⟩,
  ⟨3809441,4073060⟩,
  ⟨3809306,4072932⟩,
  ⟨3809170,4072804⟩,
  ⟨3809034,4072676⟩,
  ⟨3808898,4072548⟩,
  ⟨3808762,4072420⟩,
  ⟨3808627,4072293⟩,
  ⟨3808491,4072165⟩,
  ⟨3808355,4072037⟩,
  ⟨3808220,4071909⟩
]

theorem screenA104000Block03616_03648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03616 screenA104000Boundary03648 screenA104000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3616 screenA104000Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03648_03680 : List CellEndpoint := [
  ⟨3808084,4071782⟩,
  ⟨3807948,4071654⟩,
  ⟨3807813,4071526⟩,
  ⟨3807677,4071399⟩,
  ⟨3807542,4071271⟩,
  ⟨3807406,4071144⟩,
  ⟨3807271,4071016⟩,
  ⟨3807136,4070889⟩,
  ⟨3807000,4070761⟩,
  ⟨3806865,4070634⟩,
  ⟨3806730,4070507⟩,
  ⟨3806595,4070379⟩,
  ⟨3806459,4070252⟩,
  ⟨3806324,4070125⟩,
  ⟨3806189,4069997⟩,
  ⟨3806054,4069870⟩,
  ⟨3805919,4069743⟩,
  ⟨3805784,4069616⟩,
  ⟨3805649,4069489⟩,
  ⟨3805514,4069362⟩,
  ⟨3805379,4069234⟩,
  ⟨3805244,4069107⟩,
  ⟨3805109,4068980⟩,
  ⟨3804974,4068853⟩,
  ⟨3804839,4068727⟩,
  ⟨3804705,4068600⟩,
  ⟨3804570,4068473⟩,
  ⟨3804435,4068346⟩,
  ⟨3804300,4068219⟩,
  ⟨3804166,4068092⟩,
  ⟨3804031,4067966⟩,
  ⟨3803897,4067839⟩
]

theorem screenA104000Block03648_03680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03648 screenA104000Boundary03680 screenA104000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3648 screenA104000Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03680_03712 : List CellEndpoint := [
  ⟨3803762,4067712⟩,
  ⟨3803628,4067585⟩,
  ⟨3803493,4067459⟩,
  ⟨3803359,4067332⟩,
  ⟨3803224,4067206⟩,
  ⟨3803090,4067079⟩,
  ⟨3802955,4066953⟩,
  ⟨3802821,4066826⟩,
  ⟨3802687,4066700⟩,
  ⟨3802552,4066573⟩,
  ⟨3802418,4066447⟩,
  ⟨3802284,4066320⟩,
  ⟨3802150,4066194⟩,
  ⟨3802016,4066068⟩,
  ⟨3801882,4065942⟩,
  ⟨3801748,4065815⟩,
  ⟨3801614,4065689⟩,
  ⟨3801479,4065563⟩,
  ⟨3801346,4065437⟩,
  ⟨3801212,4065311⟩,
  ⟨3801078,4065185⟩,
  ⟨3800944,4065059⟩,
  ⟨3800810,4064933⟩,
  ⟨3800676,4064807⟩,
  ⟨3800542,4064681⟩,
  ⟨3800409,4064555⟩,
  ⟨3800275,4064429⟩,
  ⟨3800141,4064303⟩,
  ⟨3800007,4064177⟩,
  ⟨3799874,4064051⟩,
  ⟨3799740,4063926⟩,
  ⟨3799607,4063800⟩
]

theorem screenA104000Block03680_03712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03680 screenA104000Boundary03712 screenA104000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3680 screenA104000Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03712_03744 : List CellEndpoint := [
  ⟨3799473,4063674⟩,
  ⟨3799340,4063548⟩,
  ⟨3799206,4063423⟩,
  ⟨3799073,4063297⟩,
  ⟨3798939,4063172⟩,
  ⟨3798806,4063046⟩,
  ⟨3798673,4062920⟩,
  ⟨3798539,4062795⟩,
  ⟨3798406,4062669⟩,
  ⟨3798273,4062544⟩,
  ⟨3798140,4062419⟩,
  ⟨3798006,4062293⟩,
  ⟨3797873,4062168⟩,
  ⟨3797740,4062043⟩,
  ⟨3797607,4061917⟩,
  ⟨3797474,4061792⟩,
  ⟨3797341,4061667⟩,
  ⟨3797208,4061542⟩,
  ⟨3797075,4061416⟩,
  ⟨3796942,4061291⟩,
  ⟨3796809,4061166⟩,
  ⟨3796676,4061041⟩,
  ⟨3796543,4060916⟩,
  ⟨3796411,4060791⟩,
  ⟨3796278,4060666⟩,
  ⟨3796145,4060541⟩,
  ⟨3796012,4060416⟩,
  ⟨3795880,4060291⟩,
  ⟨3795747,4060166⟩,
  ⟨3795614,4060041⟩,
  ⟨3795482,4059917⟩,
  ⟨3795349,4059792⟩
]

theorem screenA104000Block03712_03744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03712 screenA104000Boundary03744 screenA104000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3712 screenA104000Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03744_03776 : List CellEndpoint := [
  ⟨3795217,4059667⟩,
  ⟨3795084,4059542⟩,
  ⟨3794952,4059418⟩,
  ⟨3794819,4059293⟩,
  ⟨3794687,4059168⟩,
  ⟨3794555,4059044⟩,
  ⟨3794422,4058919⟩,
  ⟨3794290,4058795⟩,
  ⟨3794158,4058670⟩,
  ⟨3794025,4058546⟩,
  ⟨3793893,4058421⟩,
  ⟨3793761,4058297⟩,
  ⟨3793629,4058172⟩,
  ⟨3793497,4058048⟩,
  ⟨3793365,4057924⟩,
  ⟨3793233,4057799⟩,
  ⟨3793101,4057675⟩,
  ⟨3792969,4057551⟩,
  ⟨3792837,4057427⟩,
  ⟨3792705,4057303⟩,
  ⟨3792573,4057178⟩,
  ⟨3792441,4057054⟩,
  ⟨3792309,4056930⟩,
  ⟨3792177,4056806⟩,
  ⟨3792045,4056682⟩,
  ⟨3791914,4056558⟩,
  ⟨3791782,4056434⟩,
  ⟨3791650,4056310⟩,
  ⟨3791519,4056186⟩,
  ⟨3791387,4056062⟩,
  ⟨3791255,4055938⟩,
  ⟨3791124,4055815⟩
]

theorem screenA104000Block03744_03776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03744 screenA104000Boundary03776 screenA104000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3744 screenA104000Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03776_03808 : List CellEndpoint := [
  ⟨3790992,4055691⟩,
  ⟨3790861,4055567⟩,
  ⟨3790729,4055443⟩,
  ⟨3790598,4055320⟩,
  ⟨3790466,4055196⟩,
  ⟨3790335,4055072⟩,
  ⟨3790204,4054949⟩,
  ⟨3790072,4054825⟩,
  ⟨3789941,4054701⟩,
  ⟨3789810,4054578⟩,
  ⟨3789679,4054454⟩,
  ⟨3789547,4054331⟩,
  ⟨3789416,4054207⟩,
  ⟨3789285,4054084⟩,
  ⟨3789154,4053961⟩,
  ⟨3789023,4053837⟩,
  ⟨3788892,4053714⟩,
  ⟨3788761,4053591⟩,
  ⟨3788630,4053467⟩,
  ⟨3788499,4053344⟩,
  ⟨3788368,4053221⟩,
  ⟨3788237,4053098⟩,
  ⟨3788106,4052974⟩,
  ⟨3787975,4052851⟩,
  ⟨3787845,4052728⟩,
  ⟨3787714,4052605⟩,
  ⟨3787583,4052482⟩,
  ⟨3787452,4052359⟩,
  ⟨3787322,4052236⟩,
  ⟨3787191,4052113⟩,
  ⟨3787060,4051990⟩,
  ⟨3786930,4051867⟩
]

theorem screenA104000Block03776_03808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03776 screenA104000Boundary03808 screenA104000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3776 screenA104000Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03808_03840 : List CellEndpoint := [
  ⟨3786799,4051744⟩,
  ⟨3786669,4051622⟩,
  ⟨3786538,4051499⟩,
  ⟨3786408,4051376⟩,
  ⟨3786277,4051253⟩,
  ⟨3786147,4051131⟩,
  ⟨3786017,4051008⟩,
  ⟨3785886,4050885⟩,
  ⟨3785756,4050763⟩,
  ⟨3785626,4050640⟩,
  ⟨3785495,4050517⟩,
  ⟨3785365,4050395⟩,
  ⟨3785235,4050272⟩,
  ⟨3785105,4050150⟩,
  ⟨3784975,4050027⟩,
  ⟨3784845,4049905⟩,
  ⟨3784714,4049782⟩,
  ⟨3784584,4049660⟩,
  ⟨3784454,4049538⟩,
  ⟨3784324,4049415⟩,
  ⟨3784194,4049293⟩,
  ⟨3784064,4049171⟩,
  ⟨3783935,4049049⟩,
  ⟨3783805,4048926⟩,
  ⟨3783675,4048804⟩,
  ⟨3783545,4048682⟩,
  ⟨3783415,4048560⟩,
  ⟨3783286,4048438⟩,
  ⟨3783156,4048316⟩,
  ⟨3783026,4048194⟩,
  ⟨3782896,4048072⟩,
  ⟨3782767,4047950⟩
]

theorem screenA104000Block03808_03840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03808 screenA104000Boundary03840 screenA104000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3808 screenA104000Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03840_03872 : List CellEndpoint := [
  ⟨3782637,4047828⟩,
  ⟨3782508,4047706⟩,
  ⟨3782378,4047584⟩,
  ⟨3782249,4047462⟩,
  ⟨3782119,4047340⟩,
  ⟨3781990,4047218⟩,
  ⟨3781860,4047097⟩,
  ⟨3781731,4046975⟩,
  ⟨3781601,4046853⟩,
  ⟨3781472,4046731⟩,
  ⟨3781343,4046610⟩,
  ⟨3781214,4046488⟩,
  ⟨3781084,4046366⟩,
  ⟨3780955,4046245⟩,
  ⟨3780826,4046123⟩,
  ⟨3780697,4046002⟩,
  ⟨3780568,4045880⟩,
  ⟨3780439,4045759⟩,
  ⟨3780309,4045637⟩,
  ⟨3780180,4045516⟩,
  ⟨3780051,4045395⟩,
  ⟨3779922,4045273⟩,
  ⟨3779794,4045152⟩,
  ⟨3779665,4045031⟩,
  ⟨3779536,4044909⟩,
  ⟨3779407,4044788⟩,
  ⟨3779278,4044667⟩,
  ⟨3779149,4044546⟩,
  ⟨3779020,4044424⟩,
  ⟨3778892,4044303⟩,
  ⟨3778763,4044182⟩,
  ⟨3778634,4044061⟩
]

theorem screenA104000Block03840_03872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03840 screenA104000Boundary03872 screenA104000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3840 screenA104000Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03872_03904 : List CellEndpoint := [
  ⟨3778506,4043940⟩,
  ⟨3778377,4043819⟩,
  ⟨3778248,4043698⟩,
  ⟨3778120,4043577⟩,
  ⟨3777991,4043456⟩,
  ⟨3777863,4043335⟩,
  ⟨3777734,4043214⟩,
  ⟨3777606,4043094⟩,
  ⟨3777477,4042973⟩,
  ⟨3777349,4042852⟩,
  ⟨3777221,4042731⟩,
  ⟨3777092,4042610⟩,
  ⟨3776964,4042490⟩,
  ⟨3776836,4042369⟩,
  ⟨3776707,4042248⟩,
  ⟨3776579,4042128⟩,
  ⟨3776451,4042007⟩,
  ⟨3776323,4041887⟩,
  ⟨3776195,4041766⟩,
  ⟨3776067,4041645⟩,
  ⟨3775939,4041525⟩,
  ⟨3775811,4041404⟩,
  ⟨3775683,4041284⟩,
  ⟨3775555,4041164⟩,
  ⟨3775427,4041043⟩,
  ⟨3775299,4040923⟩,
  ⟨3775171,4040803⟩,
  ⟨3775043,4040682⟩,
  ⟨3774915,4040562⟩,
  ⟨3774787,4040442⟩,
  ⟨3774659,4040322⟩,
  ⟨3774532,4040201⟩
]

theorem screenA104000Block03872_03904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03872 screenA104000Boundary03904 screenA104000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3872 screenA104000Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03904_03936 : List CellEndpoint := [
  ⟨3774404,4040081⟩,
  ⟨3774276,4039961⟩,
  ⟨3774149,4039841⟩,
  ⟨3774021,4039721⟩,
  ⟨3773893,4039601⟩,
  ⟨3773766,4039481⟩,
  ⟨3773638,4039361⟩,
  ⟨3773511,4039241⟩,
  ⟨3773383,4039121⟩,
  ⟨3773256,4039001⟩,
  ⟨3773128,4038881⟩,
  ⟨3773001,4038761⟩,
  ⟨3772873,4038641⟩,
  ⟨3772746,4038522⟩,
  ⟨3772619,4038402⟩,
  ⟨3772491,4038282⟩,
  ⟨3772364,4038162⟩,
  ⟨3772237,4038043⟩,
  ⟨3772110,4037923⟩,
  ⟨3771983,4037803⟩,
  ⟨3771855,4037684⟩,
  ⟨3771728,4037564⟩,
  ⟨3771601,4037445⟩,
  ⟨3771474,4037325⟩,
  ⟨3771347,4037206⟩,
  ⟨3771220,4037086⟩,
  ⟨3771093,4036967⟩,
  ⟨3770966,4036847⟩,
  ⟨3770839,4036728⟩,
  ⟨3770712,4036608⟩,
  ⟨3770585,4036489⟩,
  ⟨3770459,4036370⟩
]

theorem screenA104000Block03904_03936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03904 screenA104000Boundary03936 screenA104000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3904 screenA104000Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03936_03968 : List CellEndpoint := [
  ⟨3770332,4036250⟩,
  ⟨3770205,4036131⟩,
  ⟨3770078,4036012⟩,
  ⟨3769952,4035893⟩,
  ⟨3769825,4035774⟩,
  ⟨3769698,4035654⟩,
  ⟨3769571,4035535⟩,
  ⟨3769445,4035416⟩,
  ⟨3769318,4035297⟩,
  ⟨3769192,4035178⟩,
  ⟨3769065,4035059⟩,
  ⟨3768939,4034940⟩,
  ⟨3768812,4034821⟩,
  ⟨3768686,4034702⟩,
  ⟨3768559,4034583⟩,
  ⟨3768433,4034464⟩,
  ⟨3768307,4034346⟩,
  ⟨3768180,4034227⟩,
  ⟨3768054,4034108⟩,
  ⟨3767928,4033989⟩,
  ⟨3767801,4033870⟩,
  ⟨3767675,4033752⟩,
  ⟨3767549,4033633⟩,
  ⟨3767423,4033514⟩,
  ⟨3767297,4033396⟩,
  ⟨3767171,4033277⟩,
  ⟨3767045,4033158⟩,
  ⟨3766919,4033040⟩,
  ⟨3766792,4032921⟩,
  ⟨3766666,4032803⟩,
  ⟨3766541,4032684⟩,
  ⟨3766415,4032566⟩
]

theorem screenA104000Block03936_03968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03936 screenA104000Boundary03968 screenA104000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3936 screenA104000Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03968_04000 : List CellEndpoint := [
  ⟨3766289,4032447⟩,
  ⟨3766163,4032329⟩,
  ⟨3766037,4032211⟩,
  ⟨3765911,4032092⟩,
  ⟨3765785,4031974⟩,
  ⟨3765660,4031856⟩,
  ⟨3765534,4031737⟩,
  ⟨3765408,4031619⟩,
  ⟨3765282,4031501⟩,
  ⟨3765157,4031383⟩,
  ⟨3765031,4031265⟩,
  ⟨3764905,4031147⟩,
  ⟨3764780,4031028⟩,
  ⟨3764654,4030910⟩,
  ⟨3764529,4030792⟩,
  ⟨3764403,4030674⟩,
  ⟨3764278,4030556⟩,
  ⟨3764152,4030438⟩,
  ⟨3764027,4030320⟩,
  ⟨3763902,4030202⟩,
  ⟨3763776,4030085⟩,
  ⟨3763651,4029967⟩,
  ⟨3763526,4029849⟩,
  ⟨3763400,4029731⟩,
  ⟨3763275,4029613⟩,
  ⟨3763150,4029495⟩,
  ⟨3763025,4029378⟩,
  ⟨3762900,4029260⟩,
  ⟨3762774,4029142⟩,
  ⟨3762649,4029025⟩,
  ⟨3762524,4028907⟩,
  ⟨3762399,4028789⟩
]

theorem screenA104000Block03968_04000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03968 screenA104000Boundary04000 screenA104000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3968 screenA104000Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04000_04032 : List CellEndpoint := [
  ⟨3762274,4028672⟩,
  ⟨3762149,4028554⟩,
  ⟨3762024,4028437⟩,
  ⟨3761899,4028319⟩,
  ⟨3761774,4028202⟩,
  ⟨3761649,4028084⟩,
  ⟨3761525,4027967⟩,
  ⟨3761400,4027850⟩,
  ⟨3761275,4027732⟩,
  ⟨3761150,4027615⟩,
  ⟨3761025,4027497⟩,
  ⟨3760901,4027380⟩,
  ⟨3760776,4027263⟩,
  ⟨3760651,4027146⟩,
  ⟨3760527,4027028⟩,
  ⟨3760402,4026911⟩,
  ⟨3760277,4026794⟩,
  ⟨3760153,4026677⟩,
  ⟨3760028,4026560⟩,
  ⟨3759904,4026443⟩,
  ⟨3759779,4026326⟩,
  ⟨3759655,4026209⟩,
  ⟨3759530,4026092⟩,
  ⟨3759406,4025975⟩,
  ⟨3759282,4025858⟩,
  ⟨3759157,4025741⟩,
  ⟨3759033,4025624⟩,
  ⟨3758909,4025507⟩,
  ⟨3758784,4025390⟩,
  ⟨3758660,4025273⟩,
  ⟨3758536,4025157⟩,
  ⟨3758412,4025040⟩
]

theorem screenA104000Block04000_04032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04000 screenA104000Boundary04032 screenA104000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4000 screenA104000Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04032_04064 : List CellEndpoint := [
  ⟨3758288,4024923⟩,
  ⟨3758164,4024806⟩,
  ⟨3758039,4024690⟩,
  ⟨3757915,4024573⟩,
  ⟨3757791,4024456⟩,
  ⟨3757667,4024340⟩,
  ⟨3757543,4024223⟩,
  ⟨3757419,4024107⟩,
  ⟨3757295,4023990⟩,
  ⟨3757172,4023874⟩,
  ⟨3757048,4023757⟩,
  ⟨3756924,4023641⟩,
  ⟨3756800,4023524⟩,
  ⟨3756676,4023408⟩,
  ⟨3756552,4023291⟩,
  ⟨3756429,4023175⟩,
  ⟨3756305,4023059⟩,
  ⟨3756181,4022942⟩,
  ⟨3756058,4022826⟩,
  ⟨3755934,4022710⟩,
  ⟨3755810,4022594⟩,
  ⟨3755687,4022477⟩,
  ⟨3755563,4022361⟩,
  ⟨3755440,4022245⟩,
  ⟨3755316,4022129⟩,
  ⟨3755193,4022013⟩,
  ⟨3755069,4021897⟩,
  ⟨3754946,4021781⟩,
  ⟨3754822,4021665⟩,
  ⟨3754699,4021549⟩,
  ⟨3754576,4021433⟩,
  ⟨3754452,4021317⟩
]

theorem screenA104000Block04032_04064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04032 screenA104000Boundary04064 screenA104000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4032 screenA104000Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04064_04096 : List CellEndpoint := [
  ⟨3754329,4021201⟩,
  ⟨3754206,4021085⟩,
  ⟨3754083,4020969⟩,
  ⟨3753959,4020853⟩,
  ⟨3753836,4020738⟩,
  ⟨3753713,4020622⟩,
  ⟨3753590,4020506⟩,
  ⟨3753467,4020390⟩,
  ⟨3753344,4020274⟩,
  ⟨3753221,4020159⟩,
  ⟨3753098,4020043⟩,
  ⟨3752975,4019927⟩,
  ⟨3752852,4019812⟩,
  ⟨3752729,4019696⟩,
  ⟨3752606,4019581⟩,
  ⟨3752483,4019465⟩,
  ⟨3752360,4019350⟩,
  ⟨3752237,4019234⟩,
  ⟨3752114,4019119⟩,
  ⟨3751992,4019003⟩,
  ⟨3751869,4018888⟩,
  ⟨3751746,4018772⟩,
  ⟨3751623,4018657⟩,
  ⟨3751501,4018542⟩,
  ⟨3751378,4018426⟩,
  ⟨3751255,4018311⟩,
  ⟨3751133,4018196⟩,
  ⟨3751010,4018081⟩,
  ⟨3750888,4017965⟩,
  ⟨3750765,4017850⟩,
  ⟨3750643,4017735⟩,
  ⟨3750520,4017620⟩
]

theorem screenA104000Block04064_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04064 screenA104000Boundary04096 screenA104000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4064 screenA104000Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03584_03648 : List CellEndpoint := screenA104000Rows03584_03616++screenA104000Rows03616_03648
theorem screenA104000Block03584_03648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03584 screenA104000Boundary03648 screenA104000Rows03584_03648 :=
  screenA104000Block03584_03616.append screenA104000Block03616_03648

def screenA104000Rows03648_03712 : List CellEndpoint := screenA104000Rows03648_03680++screenA104000Rows03680_03712
theorem screenA104000Block03648_03712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03648 screenA104000Boundary03712 screenA104000Rows03648_03712 :=
  screenA104000Block03648_03680.append screenA104000Block03680_03712

def screenA104000Rows03584_03712 : List CellEndpoint := screenA104000Rows03584_03648++screenA104000Rows03648_03712
theorem screenA104000Block03584_03712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03584 screenA104000Boundary03712 screenA104000Rows03584_03712 :=
  screenA104000Block03584_03648.append screenA104000Block03648_03712

def screenA104000Rows03712_03776 : List CellEndpoint := screenA104000Rows03712_03744++screenA104000Rows03744_03776
theorem screenA104000Block03712_03776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03712 screenA104000Boundary03776 screenA104000Rows03712_03776 :=
  screenA104000Block03712_03744.append screenA104000Block03744_03776

def screenA104000Rows03776_03840 : List CellEndpoint := screenA104000Rows03776_03808++screenA104000Rows03808_03840
theorem screenA104000Block03776_03840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03776 screenA104000Boundary03840 screenA104000Rows03776_03840 :=
  screenA104000Block03776_03808.append screenA104000Block03808_03840

def screenA104000Rows03712_03840 : List CellEndpoint := screenA104000Rows03712_03776++screenA104000Rows03776_03840
theorem screenA104000Block03712_03840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03712 screenA104000Boundary03840 screenA104000Rows03712_03840 :=
  screenA104000Block03712_03776.append screenA104000Block03776_03840

def screenA104000Rows03584_03840 : List CellEndpoint := screenA104000Rows03584_03712++screenA104000Rows03712_03840
theorem screenA104000Block03584_03840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03584 screenA104000Boundary03840 screenA104000Rows03584_03840 :=
  screenA104000Block03584_03712.append screenA104000Block03712_03840

def screenA104000Rows03840_03904 : List CellEndpoint := screenA104000Rows03840_03872++screenA104000Rows03872_03904
theorem screenA104000Block03840_03904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03840 screenA104000Boundary03904 screenA104000Rows03840_03904 :=
  screenA104000Block03840_03872.append screenA104000Block03872_03904

def screenA104000Rows03904_03968 : List CellEndpoint := screenA104000Rows03904_03936++screenA104000Rows03936_03968
theorem screenA104000Block03904_03968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03904 screenA104000Boundary03968 screenA104000Rows03904_03968 :=
  screenA104000Block03904_03936.append screenA104000Block03936_03968

def screenA104000Rows03840_03968 : List CellEndpoint := screenA104000Rows03840_03904++screenA104000Rows03904_03968
theorem screenA104000Block03840_03968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03840 screenA104000Boundary03968 screenA104000Rows03840_03968 :=
  screenA104000Block03840_03904.append screenA104000Block03904_03968

def screenA104000Rows03968_04032 : List CellEndpoint := screenA104000Rows03968_04000++screenA104000Rows04000_04032
theorem screenA104000Block03968_04032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03968 screenA104000Boundary04032 screenA104000Rows03968_04032 :=
  screenA104000Block03968_04000.append screenA104000Block04000_04032

def screenA104000Rows04032_04096 : List CellEndpoint := screenA104000Rows04032_04064++screenA104000Rows04064_04096
theorem screenA104000Block04032_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04032 screenA104000Boundary04096 screenA104000Rows04032_04096 :=
  screenA104000Block04032_04064.append screenA104000Block04064_04096

def screenA104000Rows03968_04096 : List CellEndpoint := screenA104000Rows03968_04032++screenA104000Rows04032_04096
theorem screenA104000Block03968_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03968 screenA104000Boundary04096 screenA104000Rows03968_04096 :=
  screenA104000Block03968_04032.append screenA104000Block04032_04096

def screenA104000Rows03840_04096 : List CellEndpoint := screenA104000Rows03840_03968++screenA104000Rows03968_04096
theorem screenA104000Block03840_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03840 screenA104000Boundary04096 screenA104000Rows03840_04096 :=
  screenA104000Block03840_03968.append screenA104000Block03968_04096

def screenA104000Rows03584_04096 : List CellEndpoint := screenA104000Rows03584_03840++screenA104000Rows03840_04096
theorem screenA104000Block03584_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03584 screenA104000Boundary04096 screenA104000Rows03584_04096 :=
  screenA104000Block03584_03840.append screenA104000Block03840_04096

end V8.RealModel.ScreenGrid
