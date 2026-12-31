import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows04608_04640 : List CellEndpoint := [
  ⟨3814329,4077657⟩,
  ⟨3814222,4077556⟩,
  ⟨3814114,4077455⟩,
  ⟨3814007,4077355⟩,
  ⟨3813900,4077254⟩,
  ⟨3813793,4077153⟩,
  ⟨3813686,4077052⟩,
  ⟨3813579,4076951⟩,
  ⟨3813472,4076850⟩,
  ⟨3813365,4076750⟩,
  ⟨3813258,4076649⟩,
  ⟨3813151,4076548⟩,
  ⟨3813044,4076447⟩,
  ⟨3812937,4076347⟩,
  ⟨3812830,4076246⟩,
  ⟨3812723,4076145⟩,
  ⟨3812616,4076045⟩,
  ⟨3812509,4075944⟩,
  ⟨3812402,4075844⟩,
  ⟨3812295,4075743⟩,
  ⟨3812189,4075642⟩,
  ⟨3812082,4075542⟩,
  ⟨3811975,4075441⟩,
  ⟨3811868,4075341⟩,
  ⟨3811761,4075240⟩,
  ⟨3811655,4075140⟩,
  ⟨3811548,4075039⟩,
  ⟨3811441,4074939⟩,
  ⟨3811335,4074839⟩,
  ⟨3811228,4074738⟩,
  ⟨3811121,4074638⟩,
  ⟨3811015,4074537⟩
]

theorem screenA165100Block04608_04640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04608 screenA165100Boundary04640 screenA165100Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4608 screenA165100Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04640_04672 : List CellEndpoint := [
  ⟨3810908,4074437⟩,
  ⟨3810802,4074337⟩,
  ⟨3810695,4074237⟩,
  ⟨3810589,4074136⟩,
  ⟨3810482,4074036⟩,
  ⟨3810376,4073936⟩,
  ⟨3810269,4073836⟩,
  ⟨3810163,4073735⟩,
  ⟨3810056,4073635⟩,
  ⟨3809950,4073535⟩,
  ⟨3809844,4073435⟩,
  ⟨3809737,4073335⟩,
  ⟨3809631,4073235⟩,
  ⟨3809525,4073135⟩,
  ⟨3809418,4073035⟩,
  ⟨3809312,4072935⟩,
  ⟨3809206,4072834⟩,
  ⟨3809100,4072734⟩,
  ⟨3808993,4072635⟩,
  ⟨3808887,4072535⟩,
  ⟨3808781,4072435⟩,
  ⟨3808675,4072335⟩,
  ⟨3808569,4072235⟩,
  ⟨3808463,4072135⟩,
  ⟨3808356,4072035⟩,
  ⟨3808250,4071935⟩,
  ⟨3808144,4071835⟩,
  ⟨3808038,4071736⟩,
  ⟨3807932,4071636⟩,
  ⟨3807826,4071536⟩,
  ⟨3807720,4071436⟩,
  ⟨3807614,4071336⟩
]

theorem screenA165100Block04640_04672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04640 screenA165100Boundary04672 screenA165100Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4640 screenA165100Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04672_04704 : List CellEndpoint := [
  ⟨3807508,4071237⟩,
  ⟨3807402,4071137⟩,
  ⟨3807297,4071037⟩,
  ⟨3807191,4070938⟩,
  ⟨3807085,4070838⟩,
  ⟨3806979,4070739⟩,
  ⟨3806873,4070639⟩,
  ⟨3806767,4070539⟩,
  ⟨3806662,4070440⟩,
  ⟨3806556,4070340⟩,
  ⟨3806450,4070241⟩,
  ⟨3806344,4070141⟩,
  ⟨3806239,4070042⟩,
  ⟨3806133,4069942⟩,
  ⟨3806027,4069843⟩,
  ⟨3805922,4069743⟩,
  ⟨3805816,4069644⟩,
  ⟨3805711,4069545⟩,
  ⟨3805605,4069445⟩,
  ⟨3805499,4069346⟩,
  ⟨3805394,4069247⟩,
  ⟨3805288,4069147⟩,
  ⟨3805183,4069048⟩,
  ⟨3805077,4068949⟩,
  ⟨3804972,4068849⟩,
  ⟨3804866,4068750⟩,
  ⟨3804761,4068651⟩,
  ⟨3804656,4068552⟩,
  ⟨3804550,4068453⟩,
  ⟨3804445,4068353⟩,
  ⟨3804340,4068254⟩,
  ⟨3804234,4068155⟩
]

theorem screenA165100Block04672_04704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04672 screenA165100Boundary04704 screenA165100Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4672 screenA165100Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04704_04736 : List CellEndpoint := [
  ⟨3804129,4068056⟩,
  ⟨3804024,4067957⟩,
  ⟨3803918,4067858⟩,
  ⟨3803813,4067759⟩,
  ⟨3803708,4067660⟩,
  ⟨3803603,4067561⟩,
  ⟨3803498,4067462⟩,
  ⟨3803392,4067363⟩,
  ⟨3803287,4067264⟩,
  ⟨3803182,4067165⟩,
  ⟨3803077,4067066⟩,
  ⟨3802972,4066967⟩,
  ⟨3802867,4066868⟩,
  ⟨3802762,4066769⟩,
  ⟨3802657,4066671⟩,
  ⟨3802552,4066572⟩,
  ⟨3802447,4066473⟩,
  ⟨3802342,4066374⟩,
  ⟨3802237,4066275⟩,
  ⟨3802132,4066177⟩,
  ⟨3802027,4066078⟩,
  ⟨3801922,4065979⟩,
  ⟨3801817,4065880⟩,
  ⟨3801712,4065782⟩,
  ⟨3801608,4065683⟩,
  ⟨3801503,4065585⟩,
  ⟨3801398,4065486⟩,
  ⟨3801293,4065387⟩,
  ⟨3801189,4065289⟩,
  ⟨3801084,4065190⟩,
  ⟨3800979,4065092⟩,
  ⟨3800874,4064993⟩
]

theorem screenA165100Block04704_04736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04704 screenA165100Boundary04736 screenA165100Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4704 screenA165100Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04736_04768 : List CellEndpoint := [
  ⟨3800770,4064895⟩,
  ⟨3800665,4064796⟩,
  ⟨3800560,4064698⟩,
  ⟨3800456,4064599⟩,
  ⟨3800351,4064501⟩,
  ⟨3800247,4064402⟩,
  ⟨3800142,4064304⟩,
  ⟨3800038,4064206⟩,
  ⟨3799933,4064107⟩,
  ⟨3799828,4064009⟩,
  ⟨3799724,4063911⟩,
  ⟨3799620,4063812⟩,
  ⟨3799515,4063714⟩,
  ⟨3799411,4063616⟩,
  ⟨3799306,4063518⟩,
  ⟨3799202,4063419⟩,
  ⟨3799098,4063321⟩,
  ⟨3798993,4063223⟩,
  ⟨3798889,4063125⟩,
  ⟨3798785,4063027⟩,
  ⟨3798680,4062928⟩,
  ⟨3798576,4062830⟩,
  ⟨3798472,4062732⟩,
  ⟨3798367,4062634⟩,
  ⟨3798263,4062536⟩,
  ⟨3798159,4062438⟩,
  ⟨3798055,4062340⟩,
  ⟨3797951,4062242⟩,
  ⟨3797847,4062144⟩,
  ⟨3797743,4062046⟩,
  ⟨3797638,4061948⟩,
  ⟨3797534,4061850⟩
]

theorem screenA165100Block04736_04768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04736 screenA165100Boundary04768 screenA165100Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4736 screenA165100Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04768_04800 : List CellEndpoint := [
  ⟨3797430,4061752⟩,
  ⟨3797326,4061654⟩,
  ⟨3797222,4061557⟩,
  ⟨3797118,4061459⟩,
  ⟨3797014,4061361⟩,
  ⟨3796910,4061263⟩,
  ⟨3796806,4061165⟩,
  ⟨3796702,4061067⟩,
  ⟨3796599,4060970⟩,
  ⟨3796495,4060872⟩,
  ⟨3796391,4060774⟩,
  ⟨3796287,4060676⟩,
  ⟨3796183,4060579⟩,
  ⟨3796079,4060481⟩,
  ⟨3795976,4060383⟩,
  ⟨3795872,4060286⟩,
  ⟨3795768,4060188⟩,
  ⟨3795664,4060091⟩,
  ⟨3795561,4059993⟩,
  ⟨3795457,4059895⟩,
  ⟨3795353,4059798⟩,
  ⟨3795250,4059700⟩,
  ⟨3795146,4059603⟩,
  ⟨3795042,4059505⟩,
  ⟨3794939,4059408⟩,
  ⟨3794835,4059310⟩,
  ⟨3794732,4059213⟩,
  ⟨3794628,4059116⟩,
  ⟨3794524,4059018⟩,
  ⟨3794421,4058921⟩,
  ⟨3794317,4058823⟩,
  ⟨3794214,4058726⟩
]

theorem screenA165100Block04768_04800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04768 screenA165100Boundary04800 screenA165100Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4768 screenA165100Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04800_04832 : List CellEndpoint := [
  ⟨3794111,4058629⟩,
  ⟨3794007,4058531⟩,
  ⟨3793904,4058434⟩,
  ⟨3793800,4058337⟩,
  ⟨3793697,4058240⟩,
  ⟨3793594,4058142⟩,
  ⟨3793490,4058045⟩,
  ⟨3793387,4057948⟩,
  ⟨3793284,4057851⟩,
  ⟨3793180,4057754⟩,
  ⟨3793077,4057657⟩,
  ⟨3792974,4057559⟩,
  ⟨3792871,4057462⟩,
  ⟨3792768,4057365⟩,
  ⟨3792664,4057268⟩,
  ⟨3792561,4057171⟩,
  ⟨3792458,4057074⟩,
  ⟨3792355,4056977⟩,
  ⟨3792252,4056880⟩,
  ⟨3792149,4056783⟩,
  ⟨3792046,4056686⟩,
  ⟨3791943,4056589⟩,
  ⟨3791840,4056492⟩,
  ⟨3791737,4056395⟩,
  ⟨3791634,4056298⟩,
  ⟨3791531,4056202⟩,
  ⟨3791428,4056105⟩,
  ⟨3791325,4056008⟩,
  ⟨3791222,4055911⟩,
  ⟨3791119,4055814⟩,
  ⟨3791016,4055717⟩,
  ⟨3790913,4055621⟩
]

theorem screenA165100Block04800_04832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04800 screenA165100Boundary04832 screenA165100Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4800 screenA165100Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04832_04864 : List CellEndpoint := [
  ⟨3790810,4055524⟩,
  ⟨3790707,4055427⟩,
  ⟨3790605,4055330⟩,
  ⟨3790502,4055234⟩,
  ⟨3790399,4055137⟩,
  ⟨3790296,4055040⟩,
  ⟨3790194,4054944⟩,
  ⟨3790091,4054847⟩,
  ⟨3789988,4054751⟩,
  ⟨3789886,4054654⟩,
  ⟨3789783,4054557⟩,
  ⟨3789680,4054461⟩,
  ⟨3789578,4054364⟩,
  ⟨3789475,4054268⟩,
  ⟨3789372,4054171⟩,
  ⟨3789270,4054075⟩,
  ⟨3789167,4053978⟩,
  ⟨3789065,4053882⟩,
  ⟨3788962,4053785⟩,
  ⟨3788860,4053689⟩,
  ⟨3788757,4053593⟩,
  ⟨3788655,4053496⟩,
  ⟨3788552,4053400⟩,
  ⟨3788450,4053304⟩,
  ⟨3788348,4053207⟩,
  ⟨3788245,4053111⟩,
  ⟨3788143,4053015⟩,
  ⟨3788041,4052918⟩,
  ⟨3787938,4052822⟩,
  ⟨3787836,4052726⟩,
  ⟨3787734,4052630⟩,
  ⟨3787631,4052534⟩
]

theorem screenA165100Block04832_04864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04832 screenA165100Boundary04864 screenA165100Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4832 screenA165100Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04864_04896 : List CellEndpoint := [
  ⟨3787529,4052437⟩,
  ⟨3787427,4052341⟩,
  ⟨3787325,4052245⟩,
  ⟨3787222,4052149⟩,
  ⟨3787120,4052053⟩,
  ⟨3787018,4051957⟩,
  ⟨3786916,4051861⟩,
  ⟨3786814,4051765⟩,
  ⟨3786712,4051669⟩,
  ⟨3786610,4051573⟩,
  ⟨3786508,4051477⟩,
  ⟨3786406,4051381⟩,
  ⟨3786304,4051285⟩,
  ⟨3786202,4051189⟩,
  ⟨3786100,4051093⟩,
  ⟨3785998,4050997⟩,
  ⟨3785896,4050901⟩,
  ⟨3785794,4050805⟩,
  ⟨3785692,4050709⟩,
  ⟨3785590,4050613⟩,
  ⟨3785488,4050518⟩,
  ⟨3785386,4050422⟩,
  ⟨3785284,4050326⟩,
  ⟨3785182,4050230⟩,
  ⟨3785081,4050134⟩,
  ⟨3784979,4050039⟩,
  ⟨3784877,4049943⟩,
  ⟨3784775,4049847⟩,
  ⟨3784674,4049752⟩,
  ⟨3784572,4049656⟩,
  ⟨3784470,4049560⟩,
  ⟨3784368,4049465⟩
]

theorem screenA165100Block04864_04896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04864 screenA165100Boundary04896 screenA165100Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4864 screenA165100Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04896_04928 : List CellEndpoint := [
  ⟨3784267,4049369⟩,
  ⟨3784165,4049273⟩,
  ⟨3784064,4049178⟩,
  ⟨3783962,4049082⟩,
  ⟨3783860,4048987⟩,
  ⟨3783759,4048891⟩,
  ⟨3783657,4048796⟩,
  ⟨3783556,4048700⟩,
  ⟨3783454,4048605⟩,
  ⟨3783353,4048509⟩,
  ⟨3783251,4048414⟩,
  ⟨3783150,4048318⟩,
  ⟨3783048,4048223⟩,
  ⟨3782947,4048128⟩,
  ⟨3782845,4048032⟩,
  ⟨3782744,4047937⟩,
  ⟨3782643,4047842⟩,
  ⟨3782541,4047746⟩,
  ⟨3782440,4047651⟩,
  ⟨3782339,4047556⟩,
  ⟨3782237,4047460⟩,
  ⟨3782136,4047365⟩,
  ⟨3782035,4047270⟩,
  ⟨3781934,4047175⟩,
  ⟨3781832,4047079⟩,
  ⟨3781731,4046984⟩,
  ⟨3781630,4046889⟩,
  ⟨3781529,4046794⟩,
  ⟨3781428,4046699⟩,
  ⟨3781327,4046604⟩,
  ⟨3781225,4046509⟩,
  ⟨3781124,4046414⟩
]

theorem screenA165100Block04896_04928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04896 screenA165100Boundary04928 screenA165100Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4896 screenA165100Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04928_04960 : List CellEndpoint := [
  ⟨3781023,4046318⟩,
  ⟨3780922,4046223⟩,
  ⟨3780821,4046128⟩,
  ⟨3780720,4046033⟩,
  ⟨3780619,4045938⟩,
  ⟨3780518,4045843⟩,
  ⟨3780417,4045748⟩,
  ⟨3780316,4045654⟩,
  ⟨3780215,4045559⟩,
  ⟨3780114,4045464⟩,
  ⟨3780013,4045369⟩,
  ⟨3779913,4045274⟩,
  ⟨3779812,4045179⟩,
  ⟨3779711,4045084⟩,
  ⟨3779610,4044989⟩,
  ⟨3779509,4044895⟩,
  ⟨3779408,4044800⟩,
  ⟨3779308,4044705⟩,
  ⟨3779207,4044610⟩,
  ⟨3779106,4044516⟩,
  ⟨3779005,4044421⟩,
  ⟨3778905,4044326⟩,
  ⟨3778804,4044232⟩,
  ⟨3778703,4044137⟩,
  ⟨3778603,4044042⟩,
  ⟨3778502,4043948⟩,
  ⟨3778401,4043853⟩,
  ⟨3778301,4043758⟩,
  ⟨3778200,4043664⟩,
  ⟨3778100,4043569⟩,
  ⟨3777999,4043475⟩,
  ⟨3777899,4043380⟩
]

theorem screenA165100Block04928_04960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04928 screenA165100Boundary04960 screenA165100Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4928 screenA165100Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04960_04992 : List CellEndpoint := [
  ⟨3777798,4043286⟩,
  ⟨3777698,4043191⟩,
  ⟨3777597,4043097⟩,
  ⟨3777497,4043002⟩,
  ⟨3777396,4042908⟩,
  ⟨3777296,4042813⟩,
  ⟨3777195,4042719⟩,
  ⟨3777095,4042625⟩,
  ⟨3776995,4042530⟩,
  ⟨3776894,4042436⟩,
  ⟨3776794,4042342⟩,
  ⟨3776694,4042247⟩,
  ⟨3776593,4042153⟩,
  ⟨3776493,4042059⟩,
  ⟨3776393,4041964⟩,
  ⟨3776293,4041870⟩,
  ⟨3776192,4041776⟩,
  ⟨3776092,4041682⟩,
  ⟨3775992,4041587⟩,
  ⟨3775892,4041493⟩,
  ⟨3775792,4041399⟩,
  ⟨3775691,4041305⟩,
  ⟨3775591,4041211⟩,
  ⟨3775491,4041117⟩,
  ⟨3775391,4041023⟩,
  ⟨3775291,4040928⟩,
  ⟨3775191,4040834⟩,
  ⟨3775091,4040740⟩,
  ⟨3774991,4040646⟩,
  ⟨3774891,4040552⟩,
  ⟨3774791,4040458⟩,
  ⟨3774691,4040364⟩
]

theorem screenA165100Block04960_04992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04960 screenA165100Boundary04992 screenA165100Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4960 screenA165100Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04992_05024 : List CellEndpoint := [
  ⟨3774591,4040270⟩,
  ⟨3774491,4040176⟩,
  ⟨3774391,4040082⟩,
  ⟨3774291,4039989⟩,
  ⟨3774191,4039895⟩,
  ⟨3774092,4039801⟩,
  ⟨3773992,4039707⟩,
  ⟨3773892,4039613⟩,
  ⟨3773792,4039519⟩,
  ⟨3773692,4039425⟩,
  ⟨3773593,4039332⟩,
  ⟨3773493,4039238⟩,
  ⟨3773393,4039144⟩,
  ⟨3773293,4039050⟩,
  ⟨3773194,4038957⟩,
  ⟨3773094,4038863⟩,
  ⟨3772994,4038769⟩,
  ⟨3772895,4038675⟩,
  ⟨3772795,4038582⟩,
  ⟨3772696,4038488⟩,
  ⟨3772596,4038395⟩,
  ⟨3772496,4038301⟩,
  ⟨3772397,4038207⟩,
  ⟨3772297,4038114⟩,
  ⟨3772198,4038020⟩,
  ⟨3772098,4037927⟩,
  ⟨3771999,4037833⟩,
  ⟨3771899,4037740⟩,
  ⟨3771800,4037646⟩,
  ⟨3771700,4037553⟩,
  ⟨3771601,4037459⟩,
  ⟨3771502,4037366⟩
]

theorem screenA165100Block04992_05024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04992 screenA165100Boundary05024 screenA165100Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4992 screenA165100Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05024_05056 : List CellEndpoint := [
  ⟨3771402,4037272⟩,
  ⟨3771303,4037179⟩,
  ⟨3771203,4037085⟩,
  ⟨3771104,4036992⟩,
  ⟨3771005,4036899⟩,
  ⟨3770906,4036805⟩,
  ⟨3770806,4036712⟩,
  ⟨3770707,4036619⟩,
  ⟨3770608,4036525⟩,
  ⟨3770508,4036432⟩,
  ⟨3770409,4036339⟩,
  ⟨3770310,4036246⟩,
  ⟨3770211,4036152⟩,
  ⟨3770112,4036059⟩,
  ⟨3770013,4035966⟩,
  ⟨3769913,4035873⟩,
  ⟨3769814,4035780⟩,
  ⟨3769715,4035686⟩,
  ⟨3769616,4035593⟩,
  ⟨3769517,4035500⟩,
  ⟨3769418,4035407⟩,
  ⟨3769319,4035314⟩,
  ⟨3769220,4035221⟩,
  ⟨3769121,4035128⟩,
  ⟨3769022,4035035⟩,
  ⟨3768923,4034942⟩,
  ⟨3768824,4034849⟩,
  ⟨3768725,4034756⟩,
  ⟨3768626,4034663⟩,
  ⟨3768527,4034570⟩,
  ⟨3768429,4034477⟩,
  ⟨3768330,4034384⟩
]

theorem screenA165100Block05024_05056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05024 screenA165100Boundary05056 screenA165100Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5024 screenA165100Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05056_05088 : List CellEndpoint := [
  ⟨3768231,4034291⟩,
  ⟨3768132,4034198⟩,
  ⟨3768033,4034105⟩,
  ⟨3767934,4034013⟩,
  ⟨3767836,4033920⟩,
  ⟨3767737,4033827⟩,
  ⟨3767638,4033734⟩,
  ⟨3767540,4033641⟩,
  ⟨3767441,4033549⟩,
  ⟨3767342,4033456⟩,
  ⟨3767243,4033363⟩,
  ⟨3767145,4033270⟩,
  ⟨3767046,4033178⟩,
  ⟨3766948,4033085⟩,
  ⟨3766849,4032992⟩,
  ⟨3766750,4032900⟩,
  ⟨3766652,4032807⟩,
  ⟨3766553,4032714⟩,
  ⟨3766455,4032622⟩,
  ⟨3766356,4032529⟩,
  ⟨3766258,4032437⟩,
  ⟨3766159,4032344⟩,
  ⟨3766061,4032252⟩,
  ⟨3765962,4032159⟩,
  ⟨3765864,4032066⟩,
  ⟨3765766,4031974⟩,
  ⟨3765667,4031882⟩,
  ⟨3765569,4031789⟩,
  ⟨3765470,4031697⟩,
  ⟨3765372,4031604⟩,
  ⟨3765274,4031512⟩,
  ⟨3765176,4031419⟩
]

theorem screenA165100Block05056_05088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05056 screenA165100Boundary05088 screenA165100Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5056 screenA165100Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05088_05120 : List CellEndpoint := [
  ⟨3765077,4031327⟩,
  ⟨3764979,4031235⟩,
  ⟨3764881,4031142⟩,
  ⟨3764782,4031050⟩,
  ⟨3764684,4030958⟩,
  ⟨3764586,4030865⟩,
  ⟨3764488,4030773⟩,
  ⟨3764390,4030681⟩,
  ⟨3764292,4030589⟩,
  ⟨3764193,4030496⟩,
  ⟨3764095,4030404⟩,
  ⟨3763997,4030312⟩,
  ⟨3763899,4030220⟩,
  ⟨3763801,4030128⟩,
  ⟨3763703,4030035⟩,
  ⟨3763605,4029943⟩,
  ⟨3763507,4029851⟩,
  ⟨3763409,4029759⟩,
  ⟨3763311,4029667⟩,
  ⟨3763213,4029575⟩,
  ⟨3763115,4029483⟩,
  ⟨3763017,4029391⟩,
  ⟨3762919,4029299⟩,
  ⟨3762821,4029207⟩,
  ⟨3762723,4029115⟩,
  ⟨3762625,4029023⟩,
  ⟨3762528,4028931⟩,
  ⟨3762430,4028839⟩,
  ⟨3762332,4028747⟩,
  ⟨3762234,4028655⟩,
  ⟨3762136,4028563⟩,
  ⟨3762039,4028471⟩
]

theorem screenA165100Block05088_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05088 screenA165100Boundary05120 screenA165100Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5088 screenA165100Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04608_04672 : List CellEndpoint := screenA165100Rows04608_04640++screenA165100Rows04640_04672
theorem screenA165100Block04608_04672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04608 screenA165100Boundary04672 screenA165100Rows04608_04672 :=
  screenA165100Block04608_04640.append screenA165100Block04640_04672

def screenA165100Rows04672_04736 : List CellEndpoint := screenA165100Rows04672_04704++screenA165100Rows04704_04736
theorem screenA165100Block04672_04736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04672 screenA165100Boundary04736 screenA165100Rows04672_04736 :=
  screenA165100Block04672_04704.append screenA165100Block04704_04736

def screenA165100Rows04608_04736 : List CellEndpoint := screenA165100Rows04608_04672++screenA165100Rows04672_04736
theorem screenA165100Block04608_04736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04608 screenA165100Boundary04736 screenA165100Rows04608_04736 :=
  screenA165100Block04608_04672.append screenA165100Block04672_04736

def screenA165100Rows04736_04800 : List CellEndpoint := screenA165100Rows04736_04768++screenA165100Rows04768_04800
theorem screenA165100Block04736_04800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04736 screenA165100Boundary04800 screenA165100Rows04736_04800 :=
  screenA165100Block04736_04768.append screenA165100Block04768_04800

def screenA165100Rows04800_04864 : List CellEndpoint := screenA165100Rows04800_04832++screenA165100Rows04832_04864
theorem screenA165100Block04800_04864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04800 screenA165100Boundary04864 screenA165100Rows04800_04864 :=
  screenA165100Block04800_04832.append screenA165100Block04832_04864

def screenA165100Rows04736_04864 : List CellEndpoint := screenA165100Rows04736_04800++screenA165100Rows04800_04864
theorem screenA165100Block04736_04864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04736 screenA165100Boundary04864 screenA165100Rows04736_04864 :=
  screenA165100Block04736_04800.append screenA165100Block04800_04864

def screenA165100Rows04608_04864 : List CellEndpoint := screenA165100Rows04608_04736++screenA165100Rows04736_04864
theorem screenA165100Block04608_04864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04608 screenA165100Boundary04864 screenA165100Rows04608_04864 :=
  screenA165100Block04608_04736.append screenA165100Block04736_04864

def screenA165100Rows04864_04928 : List CellEndpoint := screenA165100Rows04864_04896++screenA165100Rows04896_04928
theorem screenA165100Block04864_04928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04864 screenA165100Boundary04928 screenA165100Rows04864_04928 :=
  screenA165100Block04864_04896.append screenA165100Block04896_04928

def screenA165100Rows04928_04992 : List CellEndpoint := screenA165100Rows04928_04960++screenA165100Rows04960_04992
theorem screenA165100Block04928_04992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04928 screenA165100Boundary04992 screenA165100Rows04928_04992 :=
  screenA165100Block04928_04960.append screenA165100Block04960_04992

def screenA165100Rows04864_04992 : List CellEndpoint := screenA165100Rows04864_04928++screenA165100Rows04928_04992
theorem screenA165100Block04864_04992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04864 screenA165100Boundary04992 screenA165100Rows04864_04992 :=
  screenA165100Block04864_04928.append screenA165100Block04928_04992

def screenA165100Rows04992_05056 : List CellEndpoint := screenA165100Rows04992_05024++screenA165100Rows05024_05056
theorem screenA165100Block04992_05056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04992 screenA165100Boundary05056 screenA165100Rows04992_05056 :=
  screenA165100Block04992_05024.append screenA165100Block05024_05056

def screenA165100Rows05056_05120 : List CellEndpoint := screenA165100Rows05056_05088++screenA165100Rows05088_05120
theorem screenA165100Block05056_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05056 screenA165100Boundary05120 screenA165100Rows05056_05120 :=
  screenA165100Block05056_05088.append screenA165100Block05088_05120

def screenA165100Rows04992_05120 : List CellEndpoint := screenA165100Rows04992_05056++screenA165100Rows05056_05120
theorem screenA165100Block04992_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04992 screenA165100Boundary05120 screenA165100Rows04992_05120 :=
  screenA165100Block04992_05056.append screenA165100Block05056_05120

def screenA165100Rows04864_05120 : List CellEndpoint := screenA165100Rows04864_04992++screenA165100Rows04992_05120
theorem screenA165100Block04864_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04864 screenA165100Boundary05120 screenA165100Rows04864_05120 :=
  screenA165100Block04864_04992.append screenA165100Block04992_05120

def screenA165100Rows04608_05120 : List CellEndpoint := screenA165100Rows04608_04864++screenA165100Rows04864_05120
theorem screenA165100Block04608_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04608 screenA165100Boundary05120 screenA165100Rows04608_05120 :=
  screenA165100Block04608_04864.append screenA165100Block04864_05120

end V8.RealModel.ScreenGrid
