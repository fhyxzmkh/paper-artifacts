import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows03584_03616 : List CellEndpoint := [
  ⟨3829313,4091775⟩,
  ⟨3829175,4091645⟩,
  ⟨3829038,4091516⟩,
  ⟨3828901,4091387⟩,
  ⟨3828764,4091258⟩,
  ⟨3828627,4091128⟩,
  ⟨3828489,4090999⟩,
  ⟨3828352,4090870⟩,
  ⟨3828215,4090741⟩,
  ⟨3828078,4090612⟩,
  ⟨3827941,4090483⟩,
  ⟨3827804,4090354⟩,
  ⟨3827667,4090225⟩,
  ⟨3827530,4090096⟩,
  ⟨3827394,4089967⟩,
  ⟨3827257,4089838⟩,
  ⟨3827120,4089709⟩,
  ⟨3826983,4089580⟩,
  ⟨3826847,4089451⟩,
  ⟨3826710,4089322⟩,
  ⟨3826573,4089194⟩,
  ⟨3826437,4089065⟩,
  ⟨3826300,4088936⟩,
  ⟨3826163,4088808⟩,
  ⟨3826027,4088679⟩,
  ⟨3825890,4088550⟩,
  ⟨3825754,4088422⟩,
  ⟨3825617,4088293⟩,
  ⟨3825481,4088165⟩,
  ⟨3825345,4088036⟩,
  ⟨3825208,4087908⟩,
  ⟨3825072,4087780⟩
]

theorem screenA109300Block03584_03616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03584 screenA109300Boundary03616 screenA109300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3584 screenA109300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03616_03648 : List CellEndpoint := [
  ⟨3824936,4087651⟩,
  ⟨3824800,4087523⟩,
  ⟨3824663,4087395⟩,
  ⟨3824527,4087266⟩,
  ⟨3824391,4087138⟩,
  ⟨3824255,4087010⟩,
  ⟨3824119,4086882⟩,
  ⟨3823983,4086753⟩,
  ⟨3823847,4086625⟩,
  ⟨3823711,4086497⟩,
  ⟨3823575,4086369⟩,
  ⟨3823439,4086241⟩,
  ⟨3823303,4086113⟩,
  ⟨3823168,4085985⟩,
  ⟨3823032,4085857⟩,
  ⟨3822896,4085729⟩,
  ⟨3822760,4085602⟩,
  ⟨3822625,4085474⟩,
  ⟨3822489,4085346⟩,
  ⟨3822353,4085218⟩,
  ⟨3822218,4085090⟩,
  ⟨3822082,4084963⟩,
  ⟨3821947,4084835⟩,
  ⟨3821811,4084707⟩,
  ⟨3821676,4084580⟩,
  ⟨3821540,4084452⟩,
  ⟨3821405,4084325⟩,
  ⟨3821270,4084197⟩,
  ⟨3821134,4084070⟩,
  ⟨3820999,4083942⟩,
  ⟨3820864,4083815⟩,
  ⟨3820728,4083687⟩
]

theorem screenA109300Block03616_03648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03616 screenA109300Boundary03648 screenA109300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3616 screenA109300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03648_03680 : List CellEndpoint := [
  ⟨3820593,4083560⟩,
  ⟨3820458,4083433⟩,
  ⟨3820323,4083306⟩,
  ⟨3820188,4083178⟩,
  ⟨3820053,4083051⟩,
  ⟨3819918,4082924⟩,
  ⟨3819783,4082797⟩,
  ⟨3819648,4082670⟩,
  ⟨3819513,4082542⟩,
  ⟨3819378,4082415⟩,
  ⟨3819243,4082288⟩,
  ⟨3819108,4082161⟩,
  ⟨3818973,4082034⟩,
  ⟨3818839,4081907⟩,
  ⟨3818704,4081780⟩,
  ⟨3818569,4081654⟩,
  ⟨3818434,4081527⟩,
  ⟨3818300,4081400⟩,
  ⟨3818165,4081273⟩,
  ⟨3818031,4081146⟩,
  ⟨3817896,4081020⟩,
  ⟨3817762,4080893⟩,
  ⟨3817627,4080766⟩,
  ⟨3817493,4080640⟩,
  ⟨3817358,4080513⟩,
  ⟨3817224,4080386⟩,
  ⟨3817089,4080260⟩,
  ⟨3816955,4080133⟩,
  ⟨3816821,4080007⟩,
  ⟨3816687,4079880⟩,
  ⟨3816552,4079754⟩,
  ⟨3816418,4079628⟩
]

theorem screenA109300Block03648_03680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03648 screenA109300Boundary03680 screenA109300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3648 screenA109300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03680_03712 : List CellEndpoint := [
  ⟨3816284,4079501⟩,
  ⟨3816150,4079375⟩,
  ⟨3816016,4079249⟩,
  ⟨3815882,4079122⟩,
  ⟨3815748,4078996⟩,
  ⟨3815614,4078870⟩,
  ⟨3815480,4078744⟩,
  ⟨3815346,4078617⟩,
  ⟨3815212,4078491⟩,
  ⟨3815078,4078365⟩,
  ⟨3814944,4078239⟩,
  ⟨3814810,4078113⟩,
  ⟨3814677,4077987⟩,
  ⟨3814543,4077861⟩,
  ⟨3814409,4077735⟩,
  ⟨3814276,4077609⟩,
  ⟨3814142,4077484⟩,
  ⟨3814008,4077358⟩,
  ⟨3813875,4077232⟩,
  ⟨3813741,4077106⟩,
  ⟨3813608,4076980⟩,
  ⟨3813474,4076855⟩,
  ⟨3813341,4076729⟩,
  ⟨3813207,4076603⟩,
  ⟨3813074,4076478⟩,
  ⟨3812940,4076352⟩,
  ⟨3812807,4076226⟩,
  ⟨3812674,4076101⟩,
  ⟨3812541,4075975⟩,
  ⟨3812407,4075850⟩,
  ⟨3812274,4075725⟩,
  ⟨3812141,4075599⟩
]

theorem screenA109300Block03680_03712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03680 screenA109300Boundary03712 screenA109300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3680 screenA109300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03712_03744 : List CellEndpoint := [
  ⟨3812008,4075474⟩,
  ⟨3811875,4075348⟩,
  ⟨3811742,4075223⟩,
  ⟨3811609,4075098⟩,
  ⟨3811476,4074972⟩,
  ⟨3811343,4074847⟩,
  ⟨3811210,4074722⟩,
  ⟨3811077,4074597⟩,
  ⟨3810944,4074472⟩,
  ⟨3810811,4074347⟩,
  ⟨3810678,4074222⟩,
  ⟨3810545,4074096⟩,
  ⟨3810413,4073971⟩,
  ⟨3810280,4073846⟩,
  ⟨3810147,4073721⟩,
  ⟨3810015,4073597⟩,
  ⟨3809882,4073472⟩,
  ⟨3809749,4073347⟩,
  ⟨3809617,4073222⟩,
  ⟨3809484,4073097⟩,
  ⟨3809352,4072972⟩,
  ⟨3809219,4072848⟩,
  ⟨3809087,4072723⟩,
  ⟨3808954,4072598⟩,
  ⟨3808822,4072474⟩,
  ⟨3808690,4072349⟩,
  ⟨3808557,4072224⟩,
  ⟨3808425,4072100⟩,
  ⟨3808293,4071975⟩,
  ⟨3808161,4071851⟩,
  ⟨3808028,4071726⟩,
  ⟨3807896,4071602⟩
]

theorem screenA109300Block03712_03744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03712 screenA109300Boundary03744 screenA109300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3712 screenA109300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03744_03776 : List CellEndpoint := [
  ⟨3807764,4071477⟩,
  ⟨3807632,4071353⟩,
  ⟨3807500,4071229⟩,
  ⟨3807368,4071104⟩,
  ⟨3807236,4070980⟩,
  ⟨3807104,4070856⟩,
  ⟨3806972,4070731⟩,
  ⟨3806840,4070607⟩,
  ⟨3806708,4070483⟩,
  ⟨3806576,4070359⟩,
  ⟨3806444,4070235⟩,
  ⟨3806313,4070111⟩,
  ⟨3806181,4069987⟩,
  ⟨3806049,4069862⟩,
  ⟨3805917,4069738⟩,
  ⟨3805786,4069614⟩,
  ⟨3805654,4069491⟩,
  ⟨3805523,4069367⟩,
  ⟨3805391,4069243⟩,
  ⟨3805259,4069119⟩,
  ⟨3805128,4068995⟩,
  ⟨3804996,4068871⟩,
  ⟨3804865,4068747⟩,
  ⟨3804734,4068624⟩,
  ⟨3804602,4068500⟩,
  ⟨3804471,4068376⟩,
  ⟨3804340,4068253⟩,
  ⟨3804208,4068129⟩,
  ⟨3804077,4068005⟩,
  ⟨3803946,4067882⟩,
  ⟨3803815,4067758⟩,
  ⟨3803683,4067635⟩
]

theorem screenA109300Block03744_03776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03744 screenA109300Boundary03776 screenA109300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3744 screenA109300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03776_03808 : List CellEndpoint := [
  ⟨3803552,4067511⟩,
  ⟨3803421,4067388⟩,
  ⟨3803290,4067264⟩,
  ⟨3803159,4067141⟩,
  ⟨3803028,4067018⟩,
  ⟨3802897,4066894⟩,
  ⟨3802766,4066771⟩,
  ⟨3802635,4066648⟩,
  ⟨3802504,4066525⟩,
  ⟨3802373,4066401⟩,
  ⟨3802242,4066278⟩,
  ⟨3802112,4066155⟩,
  ⟨3801981,4066032⟩,
  ⟨3801850,4065909⟩,
  ⟨3801719,4065786⟩,
  ⟨3801589,4065663⟩,
  ⟨3801458,4065540⟩,
  ⟨3801327,4065417⟩,
  ⟨3801197,4065294⟩,
  ⟨3801066,4065171⟩,
  ⟨3800936,4065048⟩,
  ⟨3800805,4064925⟩,
  ⟨3800675,4064802⟩,
  ⟨3800544,4064679⟩,
  ⟨3800414,4064557⟩,
  ⟨3800284,4064434⟩,
  ⟨3800153,4064311⟩,
  ⟨3800023,4064188⟩,
  ⟨3799893,4064066⟩,
  ⟨3799762,4063943⟩,
  ⟨3799632,4063821⟩,
  ⟨3799502,4063698⟩
]

theorem screenA109300Block03776_03808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03776 screenA109300Boundary03808 screenA109300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3776 screenA109300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03808_03840 : List CellEndpoint := [
  ⟨3799372,4063575⟩,
  ⟨3799242,4063453⟩,
  ⟨3799111,4063330⟩,
  ⟨3798981,4063208⟩,
  ⟨3798851,4063086⟩,
  ⟨3798721,4062963⟩,
  ⟨3798591,4062841⟩,
  ⟨3798461,4062718⟩,
  ⟨3798331,4062596⟩,
  ⟨3798202,4062474⟩,
  ⟨3798072,4062352⟩,
  ⟨3797942,4062229⟩,
  ⟨3797812,4062107⟩,
  ⟨3797682,4061985⟩,
  ⟨3797552,4061863⟩,
  ⟨3797423,4061741⟩,
  ⟨3797293,4061619⟩,
  ⟨3797163,4061497⟩,
  ⟨3797034,4061374⟩,
  ⟨3796904,4061252⟩,
  ⟨3796775,4061131⟩,
  ⟨3796645,4061009⟩,
  ⟨3796516,4060887⟩,
  ⟨3796386,4060765⟩,
  ⟨3796257,4060643⟩,
  ⟨3796127,4060521⟩,
  ⟨3795998,4060399⟩,
  ⟨3795868,4060277⟩,
  ⟨3795739,4060156⟩,
  ⟨3795610,4060034⟩,
  ⟨3795481,4059912⟩,
  ⟨3795351,4059791⟩
]

theorem screenA109300Block03808_03840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03808 screenA109300Boundary03840 screenA109300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3808 screenA109300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03840_03872 : List CellEndpoint := [
  ⟨3795222,4059669⟩,
  ⟨3795093,4059547⟩,
  ⟨3794964,4059426⟩,
  ⟨3794835,4059304⟩,
  ⟨3794706,4059183⟩,
  ⟨3794576,4059061⟩,
  ⟨3794447,4058940⟩,
  ⟨3794318,4058818⟩,
  ⟨3794189,4058697⟩,
  ⟨3794060,4058576⟩,
  ⟨3793932,4058454⟩,
  ⟨3793803,4058333⟩,
  ⟨3793674,4058212⟩,
  ⟨3793545,4058090⟩,
  ⟨3793416,4057969⟩,
  ⟨3793287,4057848⟩,
  ⟨3793159,4057727⟩,
  ⟨3793030,4057606⟩,
  ⟨3792901,4057484⟩,
  ⟨3792773,4057363⟩,
  ⟨3792644,4057242⟩,
  ⟨3792515,4057121⟩,
  ⟨3792387,4057000⟩,
  ⟨3792258,4056879⟩,
  ⟨3792130,4056758⟩,
  ⟨3792001,4056637⟩,
  ⟨3791873,4056517⟩,
  ⟨3791744,4056396⟩,
  ⟨3791616,4056275⟩,
  ⟨3791488,4056154⟩,
  ⟨3791359,4056033⟩,
  ⟨3791231,4055912⟩
]

theorem screenA109300Block03840_03872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03840 screenA109300Boundary03872 screenA109300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3840 screenA109300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03872_03904 : List CellEndpoint := [
  ⟨3791103,4055792⟩,
  ⟨3790975,4055671⟩,
  ⟨3790846,4055550⟩,
  ⟨3790718,4055430⟩,
  ⟨3790590,4055309⟩,
  ⟨3790462,4055188⟩,
  ⟨3790334,4055068⟩,
  ⟨3790206,4054947⟩,
  ⟨3790078,4054827⟩,
  ⟨3789950,4054706⟩,
  ⟨3789822,4054586⟩,
  ⟨3789694,4054465⟩,
  ⟨3789566,4054345⟩,
  ⟨3789438,4054225⟩,
  ⟨3789310,4054104⟩,
  ⟨3789182,4053984⟩,
  ⟨3789054,4053864⟩,
  ⟨3788927,4053744⟩,
  ⟨3788799,4053623⟩,
  ⟨3788671,4053503⟩,
  ⟨3788544,4053383⟩,
  ⟨3788416,4053263⟩,
  ⟨3788288,4053143⟩,
  ⟨3788161,4053023⟩,
  ⟨3788033,4052902⟩,
  ⟨3787906,4052782⟩,
  ⟨3787778,4052662⟩,
  ⟨3787651,4052542⟩,
  ⟨3787523,4052423⟩,
  ⟨3787396,4052303⟩,
  ⟨3787268,4052183⟩,
  ⟨3787141,4052063⟩
]

theorem screenA109300Block03872_03904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03872 screenA109300Boundary03904 screenA109300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3872 screenA109300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03904_03936 : List CellEndpoint := [
  ⟨3787013,4051943⟩,
  ⟨3786886,4051823⟩,
  ⟨3786759,4051703⟩,
  ⟨3786632,4051584⟩,
  ⟨3786504,4051464⟩,
  ⟨3786377,4051344⟩,
  ⟨3786250,4051224⟩,
  ⟨3786123,4051105⟩,
  ⟨3785996,4050985⟩,
  ⟨3785869,4050866⟩,
  ⟨3785742,4050746⟩,
  ⟨3785615,4050626⟩,
  ⟨3785488,4050507⟩,
  ⟨3785361,4050387⟩,
  ⟨3785234,4050268⟩,
  ⟨3785107,4050149⟩,
  ⟨3784980,4050029⟩,
  ⟨3784853,4049910⟩,
  ⟨3784726,4049790⟩,
  ⟨3784599,4049671⟩,
  ⟨3784473,4049552⟩,
  ⟨3784346,4049433⟩,
  ⟨3784219,4049313⟩,
  ⟨3784092,4049194⟩,
  ⟨3783966,4049075⟩,
  ⟨3783839,4048956⟩,
  ⟨3783713,4048837⟩,
  ⟨3783586,4048717⟩,
  ⟨3783459,4048598⟩,
  ⟨3783333,4048479⟩,
  ⟨3783206,4048360⟩,
  ⟨3783080,4048241⟩
]

theorem screenA109300Block03904_03936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03904 screenA109300Boundary03936 screenA109300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3904 screenA109300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03936_03968 : List CellEndpoint := [
  ⟨3782954,4048122⟩,
  ⟨3782827,4048003⟩,
  ⟨3782701,4047885⟩,
  ⟨3782574,4047766⟩,
  ⟨3782448,4047647⟩,
  ⟨3782322,4047528⟩,
  ⟨3782196,4047409⟩,
  ⟨3782069,4047290⟩,
  ⟨3781943,4047172⟩,
  ⟨3781817,4047053⟩,
  ⟨3781691,4046934⟩,
  ⟨3781565,4046815⟩,
  ⟨3781439,4046697⟩,
  ⟨3781313,4046578⟩,
  ⟨3781187,4046460⟩,
  ⟨3781061,4046341⟩,
  ⟨3780935,4046222⟩,
  ⟨3780809,4046104⟩,
  ⟨3780683,4045985⟩,
  ⟨3780557,4045867⟩,
  ⟨3780431,4045749⟩,
  ⟨3780305,4045630⟩,
  ⟨3780179,4045512⟩,
  ⟨3780053,4045393⟩,
  ⟨3779928,4045275⟩,
  ⟨3779802,4045157⟩,
  ⟨3779676,4045039⟩,
  ⟨3779551,4044920⟩,
  ⟨3779425,4044802⟩,
  ⟨3779299,4044684⟩,
  ⟨3779174,4044566⟩,
  ⟨3779048,4044448⟩
]

theorem screenA109300Block03936_03968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03936 screenA109300Boundary03968 screenA109300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3936 screenA109300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03968_04000 : List CellEndpoint := [
  ⟨3778923,4044329⟩,
  ⟨3778797,4044211⟩,
  ⟨3778672,4044093⟩,
  ⟨3778546,4043975⟩,
  ⟨3778421,4043857⟩,
  ⟨3778295,4043739⟩,
  ⟨3778170,4043621⟩,
  ⟨3778045,4043503⟩,
  ⟨3777919,4043386⟩,
  ⟨3777794,4043268⟩,
  ⟨3777669,4043150⟩,
  ⟨3777544,4043032⟩,
  ⟨3777418,4042914⟩,
  ⟨3777293,4042796⟩,
  ⟨3777168,4042679⟩,
  ⟨3777043,4042561⟩,
  ⟨3776918,4042443⟩,
  ⟨3776793,4042326⟩,
  ⟨3776668,4042208⟩,
  ⟨3776543,4042090⟩,
  ⟨3776418,4041973⟩,
  ⟨3776293,4041855⟩,
  ⟨3776168,4041738⟩,
  ⟨3776043,4041620⟩,
  ⟨3775918,4041503⟩,
  ⟨3775793,4041385⟩,
  ⟨3775669,4041268⟩,
  ⟨3775544,4041150⟩,
  ⟨3775419,4041033⟩,
  ⟨3775294,4040916⟩,
  ⟨3775170,4040798⟩,
  ⟨3775045,4040681⟩
]

theorem screenA109300Block03968_04000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03968 screenA109300Boundary04000 screenA109300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3968 screenA109300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04000_04032 : List CellEndpoint := [
  ⟨3774920,4040564⟩,
  ⟨3774796,4040447⟩,
  ⟨3774671,4040329⟩,
  ⟨3774546,4040212⟩,
  ⟨3774422,4040095⟩,
  ⟨3774297,4039978⟩,
  ⟨3774173,4039861⟩,
  ⟨3774048,4039744⟩,
  ⟨3773924,4039627⟩,
  ⟨3773800,4039510⟩,
  ⟨3773675,4039393⟩,
  ⟨3773551,4039276⟩,
  ⟨3773427,4039159⟩,
  ⟨3773302,4039042⟩,
  ⟨3773178,4038925⟩,
  ⟨3773054,4038808⟩,
  ⟨3772930,4038691⟩,
  ⟨3772805,4038574⟩,
  ⟨3772681,4038458⟩,
  ⟨3772557,4038341⟩,
  ⟨3772433,4038224⟩,
  ⟨3772309,4038107⟩,
  ⟨3772185,4037991⟩,
  ⟨3772061,4037874⟩,
  ⟨3771937,4037757⟩,
  ⟨3771813,4037641⟩,
  ⟨3771689,4037524⟩,
  ⟨3771565,4037408⟩,
  ⟨3771441,4037291⟩,
  ⟨3771317,4037175⟩,
  ⟨3771194,4037058⟩,
  ⟨3771070,4036942⟩
]

theorem screenA109300Block04000_04032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04000 screenA109300Boundary04032 screenA109300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4000 screenA109300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04032_04064 : List CellEndpoint := [
  ⟨3770946,4036825⟩,
  ⟨3770822,4036709⟩,
  ⟨3770698,4036592⟩,
  ⟨3770575,4036476⟩,
  ⟨3770451,4036360⟩,
  ⟨3770327,4036243⟩,
  ⟨3770204,4036127⟩,
  ⟨3770080,4036011⟩,
  ⟨3769957,4035895⟩,
  ⟨3769833,4035778⟩,
  ⟨3769710,4035662⟩,
  ⟨3769586,4035546⟩,
  ⟨3769463,4035430⟩,
  ⟨3769339,4035314⟩,
  ⟨3769216,4035198⟩,
  ⟨3769093,4035082⟩,
  ⟨3768969,4034966⟩,
  ⟨3768846,4034850⟩,
  ⟨3768723,4034734⟩,
  ⟨3768599,4034618⟩,
  ⟨3768476,4034502⟩,
  ⟨3768353,4034386⟩,
  ⟨3768230,4034270⟩,
  ⟨3768107,4034154⟩,
  ⟨3767983,4034039⟩,
  ⟨3767860,4033923⟩,
  ⟨3767737,4033807⟩,
  ⟨3767614,4033691⟩,
  ⟨3767491,4033576⟩,
  ⟨3767368,4033460⟩,
  ⟨3767245,4033344⟩,
  ⟨3767122,4033229⟩
]

theorem screenA109300Block04032_04064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04032 screenA109300Boundary04064 screenA109300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4032 screenA109300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04064_04096 : List CellEndpoint := [
  ⟨3766999,4033113⟩,
  ⟨3766876,4032997⟩,
  ⟨3766754,4032882⟩,
  ⟨3766631,4032766⟩,
  ⟨3766508,4032651⟩,
  ⟨3766385,4032535⟩,
  ⟨3766262,4032420⟩,
  ⟨3766140,4032304⟩,
  ⟨3766017,4032189⟩,
  ⟨3765894,4032074⟩,
  ⟨3765772,4031958⟩,
  ⟨3765649,4031843⟩,
  ⟨3765526,4031728⟩,
  ⟨3765404,4031612⟩,
  ⟨3765281,4031497⟩,
  ⟨3765159,4031382⟩,
  ⟨3765036,4031267⟩,
  ⟨3764914,4031151⟩,
  ⟨3764791,4031036⟩,
  ⟨3764669,4030921⟩,
  ⟨3764547,4030806⟩,
  ⟨3764424,4030691⟩,
  ⟨3764302,4030576⟩,
  ⟨3764180,4030461⟩,
  ⟨3764057,4030346⟩,
  ⟨3763935,4030231⟩,
  ⟨3763813,4030116⟩,
  ⟨3763691,4030001⟩,
  ⟨3763568,4029886⟩,
  ⟨3763446,4029771⟩,
  ⟨3763324,4029656⟩,
  ⟨3763202,4029542⟩
]

theorem screenA109300Block04064_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04064 screenA109300Boundary04096 screenA109300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4064 screenA109300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03584_03648 : List CellEndpoint := screenA109300Rows03584_03616++screenA109300Rows03616_03648
theorem screenA109300Block03584_03648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03584 screenA109300Boundary03648 screenA109300Rows03584_03648 :=
  screenA109300Block03584_03616.append screenA109300Block03616_03648

def screenA109300Rows03648_03712 : List CellEndpoint := screenA109300Rows03648_03680++screenA109300Rows03680_03712
theorem screenA109300Block03648_03712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03648 screenA109300Boundary03712 screenA109300Rows03648_03712 :=
  screenA109300Block03648_03680.append screenA109300Block03680_03712

def screenA109300Rows03584_03712 : List CellEndpoint := screenA109300Rows03584_03648++screenA109300Rows03648_03712
theorem screenA109300Block03584_03712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03584 screenA109300Boundary03712 screenA109300Rows03584_03712 :=
  screenA109300Block03584_03648.append screenA109300Block03648_03712

def screenA109300Rows03712_03776 : List CellEndpoint := screenA109300Rows03712_03744++screenA109300Rows03744_03776
theorem screenA109300Block03712_03776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03712 screenA109300Boundary03776 screenA109300Rows03712_03776 :=
  screenA109300Block03712_03744.append screenA109300Block03744_03776

def screenA109300Rows03776_03840 : List CellEndpoint := screenA109300Rows03776_03808++screenA109300Rows03808_03840
theorem screenA109300Block03776_03840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03776 screenA109300Boundary03840 screenA109300Rows03776_03840 :=
  screenA109300Block03776_03808.append screenA109300Block03808_03840

def screenA109300Rows03712_03840 : List CellEndpoint := screenA109300Rows03712_03776++screenA109300Rows03776_03840
theorem screenA109300Block03712_03840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03712 screenA109300Boundary03840 screenA109300Rows03712_03840 :=
  screenA109300Block03712_03776.append screenA109300Block03776_03840

def screenA109300Rows03584_03840 : List CellEndpoint := screenA109300Rows03584_03712++screenA109300Rows03712_03840
theorem screenA109300Block03584_03840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03584 screenA109300Boundary03840 screenA109300Rows03584_03840 :=
  screenA109300Block03584_03712.append screenA109300Block03712_03840

def screenA109300Rows03840_03904 : List CellEndpoint := screenA109300Rows03840_03872++screenA109300Rows03872_03904
theorem screenA109300Block03840_03904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03840 screenA109300Boundary03904 screenA109300Rows03840_03904 :=
  screenA109300Block03840_03872.append screenA109300Block03872_03904

def screenA109300Rows03904_03968 : List CellEndpoint := screenA109300Rows03904_03936++screenA109300Rows03936_03968
theorem screenA109300Block03904_03968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03904 screenA109300Boundary03968 screenA109300Rows03904_03968 :=
  screenA109300Block03904_03936.append screenA109300Block03936_03968

def screenA109300Rows03840_03968 : List CellEndpoint := screenA109300Rows03840_03904++screenA109300Rows03904_03968
theorem screenA109300Block03840_03968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03840 screenA109300Boundary03968 screenA109300Rows03840_03968 :=
  screenA109300Block03840_03904.append screenA109300Block03904_03968

def screenA109300Rows03968_04032 : List CellEndpoint := screenA109300Rows03968_04000++screenA109300Rows04000_04032
theorem screenA109300Block03968_04032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03968 screenA109300Boundary04032 screenA109300Rows03968_04032 :=
  screenA109300Block03968_04000.append screenA109300Block04000_04032

def screenA109300Rows04032_04096 : List CellEndpoint := screenA109300Rows04032_04064++screenA109300Rows04064_04096
theorem screenA109300Block04032_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04032 screenA109300Boundary04096 screenA109300Rows04032_04096 :=
  screenA109300Block04032_04064.append screenA109300Block04064_04096

def screenA109300Rows03968_04096 : List CellEndpoint := screenA109300Rows03968_04032++screenA109300Rows04032_04096
theorem screenA109300Block03968_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03968 screenA109300Boundary04096 screenA109300Rows03968_04096 :=
  screenA109300Block03968_04032.append screenA109300Block04032_04096

def screenA109300Rows03840_04096 : List CellEndpoint := screenA109300Rows03840_03968++screenA109300Rows03968_04096
theorem screenA109300Block03840_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03840 screenA109300Boundary04096 screenA109300Rows03840_04096 :=
  screenA109300Block03840_03968.append screenA109300Block03968_04096

def screenA109300Rows03584_04096 : List CellEndpoint := screenA109300Rows03584_03840++screenA109300Rows03840_04096
theorem screenA109300Block03584_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03584 screenA109300Boundary04096 screenA109300Rows03584_04096 :=
  screenA109300Block03584_03840.append screenA109300Block03840_04096

end V8.RealModel.ScreenGrid
