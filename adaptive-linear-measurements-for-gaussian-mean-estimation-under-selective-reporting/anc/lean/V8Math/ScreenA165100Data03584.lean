import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows03584_03616 : List CellEndpoint := [
  ⟨3936705,4193076⟩,
  ⟨3936571,4192950⟩,
  ⟨3936437,4192823⟩,
  ⟨3936303,4192697⟩,
  ⟨3936169,4192570⟩,
  ⟨3936036,4192444⟩,
  ⟨3935902,4192318⟩,
  ⟨3935768,4192191⟩,
  ⟨3935634,4192065⟩,
  ⟨3935501,4191939⟩,
  ⟨3935367,4191812⟩,
  ⟨3935234,4191686⟩,
  ⟨3935100,4191560⟩,
  ⟨3934966,4191434⟩,
  ⟨3934833,4191308⟩,
  ⟨3934700,4191182⟩,
  ⟨3934566,4191056⟩,
  ⟨3934433,4190930⟩,
  ⟨3934299,4190804⟩,
  ⟨3934166,4190678⟩,
  ⟨3934033,4190552⟩,
  ⟨3933899,4190426⟩,
  ⟨3933766,4190300⟩,
  ⟨3933633,4190174⟩,
  ⟨3933500,4190048⟩,
  ⟨3933367,4189923⟩,
  ⟨3933234,4189797⟩,
  ⟨3933101,4189671⟩,
  ⟨3932967,4189546⟩,
  ⟨3932834,4189420⟩,
  ⟨3932702,4189294⟩,
  ⟨3932569,4189169⟩
]

theorem screenA165100Block03584_03616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03584 screenA165100Boundary03616 screenA165100Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3584 screenA165100Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03616_03648 : List CellEndpoint := [
  ⟨3932436,4189043⟩,
  ⟨3932303,4188918⟩,
  ⟨3932170,4188792⟩,
  ⟨3932037,4188667⟩,
  ⟨3931904,4188541⟩,
  ⟨3931772,4188416⟩,
  ⟨3931639,4188291⟩,
  ⟨3931506,4188165⟩,
  ⟨3931374,4188040⟩,
  ⟨3931241,4187915⟩,
  ⟨3931108,4187789⟩,
  ⟨3930976,4187664⟩,
  ⟨3930843,4187539⟩,
  ⟨3930711,4187414⟩,
  ⟨3930578,4187289⟩,
  ⟨3930446,4187164⟩,
  ⟨3930314,4187039⟩,
  ⟨3930181,4186914⟩,
  ⟨3930049,4186789⟩,
  ⟨3929917,4186664⟩,
  ⟨3929784,4186539⟩,
  ⟨3929652,4186414⟩,
  ⟨3929520,4186289⟩,
  ⟨3929388,4186164⟩,
  ⟨3929256,4186039⟩,
  ⟨3929124,4185915⟩,
  ⟨3928992,4185790⟩,
  ⟨3928859,4185665⟩,
  ⟨3928727,4185541⟩,
  ⟨3928596,4185416⟩,
  ⟨3928464,4185291⟩,
  ⟨3928332,4185167⟩
]

theorem screenA165100Block03616_03648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03616 screenA165100Boundary03648 screenA165100Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3616 screenA165100Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03648_03680 : List CellEndpoint := [
  ⟨3928200,4185042⟩,
  ⟨3928068,4184918⟩,
  ⟨3927936,4184793⟩,
  ⟨3927804,4184669⟩,
  ⟨3927673,4184544⟩,
  ⟨3927541,4184420⟩,
  ⟨3927409,4184296⟩,
  ⟨3927278,4184171⟩,
  ⟨3927146,4184047⟩,
  ⟨3927014,4183923⟩,
  ⟨3926883,4183798⟩,
  ⟨3926751,4183674⟩,
  ⟨3926620,4183550⟩,
  ⟨3926488,4183426⟩,
  ⟨3926357,4183302⟩,
  ⟨3926226,4183178⟩,
  ⟨3926094,4183054⟩,
  ⟨3925963,4182929⟩,
  ⟨3925832,4182805⟩,
  ⟨3925700,4182682⟩,
  ⟨3925569,4182558⟩,
  ⟨3925438,4182434⟩,
  ⟨3925307,4182310⟩,
  ⟨3925176,4182186⟩,
  ⟨3925045,4182062⟩,
  ⟨3924913,4181938⟩,
  ⟨3924782,4181815⟩,
  ⟨3924651,4181691⟩,
  ⟨3924520,4181567⟩,
  ⟨3924390,4181443⟩,
  ⟨3924259,4181320⟩,
  ⟨3924128,4181196⟩
]

theorem screenA165100Block03648_03680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03648 screenA165100Boundary03680 screenA165100Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3648 screenA165100Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03680_03712 : List CellEndpoint := [
  ⟨3923997,4181073⟩,
  ⟨3923866,4180949⟩,
  ⟨3923735,4180826⟩,
  ⟨3923605,4180702⟩,
  ⟨3923474,4180579⟩,
  ⟨3923343,4180455⟩,
  ⟨3923212,4180332⟩,
  ⟨3923082,4180209⟩,
  ⟨3922951,4180085⟩,
  ⟨3922821,4179962⟩,
  ⟨3922690,4179839⟩,
  ⟨3922560,4179715⟩,
  ⟨3922429,4179592⟩,
  ⟨3922299,4179469⟩,
  ⟨3922168,4179346⟩,
  ⟨3922038,4179223⟩,
  ⟨3921908,4179100⟩,
  ⟨3921777,4178977⟩,
  ⟨3921647,4178853⟩,
  ⟨3921517,4178730⟩,
  ⟨3921387,4178608⟩,
  ⟨3921256,4178485⟩,
  ⟨3921126,4178362⟩,
  ⟨3920996,4178239⟩,
  ⟨3920866,4178116⟩,
  ⟨3920736,4177993⟩,
  ⟨3920606,4177870⟩,
  ⟨3920476,4177748⟩,
  ⟨3920346,4177625⟩,
  ⟨3920216,4177502⟩,
  ⟨3920086,4177379⟩,
  ⟨3919956,4177257⟩
]

theorem screenA165100Block03680_03712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03680 screenA165100Boundary03712 screenA165100Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3680 screenA165100Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03712_03744 : List CellEndpoint := [
  ⟨3919826,4177134⟩,
  ⟨3919696,4177012⟩,
  ⟨3919567,4176889⟩,
  ⟨3919437,4176767⟩,
  ⟨3919307,4176644⟩,
  ⟨3919178,4176522⟩,
  ⟨3919048,4176399⟩,
  ⟨3918918,4176277⟩,
  ⟨3918789,4176154⟩,
  ⟨3918659,4176032⟩,
  ⟨3918530,4175910⟩,
  ⟨3918400,4175787⟩,
  ⟨3918271,4175665⟩,
  ⟨3918141,4175543⟩,
  ⟨3918012,4175421⟩,
  ⟨3917882,4175299⟩,
  ⟨3917753,4175176⟩,
  ⟨3917624,4175054⟩,
  ⟨3917494,4174932⟩,
  ⟨3917365,4174810⟩,
  ⟨3917236,4174688⟩,
  ⟨3917107,4174566⟩,
  ⟨3916978,4174444⟩,
  ⟨3916848,4174322⟩,
  ⟨3916719,4174200⟩,
  ⟨3916590,4174078⟩,
  ⟨3916461,4173957⟩,
  ⟨3916332,4173835⟩,
  ⟨3916203,4173713⟩,
  ⟨3916074,4173591⟩,
  ⟨3915945,4173470⟩,
  ⟨3915816,4173348⟩
]

theorem screenA165100Block03712_03744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03712 screenA165100Boundary03744 screenA165100Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3712 screenA165100Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03744_03776 : List CellEndpoint := [
  ⟨3915688,4173226⟩,
  ⟨3915559,4173105⟩,
  ⟨3915430,4172983⟩,
  ⟨3915301,4172861⟩,
  ⟨3915172,4172740⟩,
  ⟨3915044,4172618⟩,
  ⟨3914915,4172497⟩,
  ⟨3914786,4172375⟩,
  ⟨3914658,4172254⟩,
  ⟨3914529,4172132⟩,
  ⟨3914401,4172011⟩,
  ⟨3914272,4171890⟩,
  ⟨3914144,4171768⟩,
  ⟨3914015,4171647⟩,
  ⟨3913887,4171526⟩,
  ⟨3913758,4171405⟩,
  ⟨3913630,4171283⟩,
  ⟨3913502,4171162⟩,
  ⟨3913373,4171041⟩,
  ⟨3913245,4170920⟩,
  ⟨3913117,4170799⟩,
  ⟨3912989,4170678⟩,
  ⟨3912860,4170557⟩,
  ⟨3912732,4170436⟩,
  ⟨3912604,4170315⟩,
  ⟨3912476,4170194⟩,
  ⟨3912348,4170073⟩,
  ⟨3912220,4169952⟩,
  ⟨3912092,4169831⟩,
  ⟨3911964,4169710⟩,
  ⟨3911836,4169590⟩,
  ⟨3911708,4169469⟩
]

theorem screenA165100Block03744_03776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03744 screenA165100Boundary03776 screenA165100Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3744 screenA165100Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03776_03808 : List CellEndpoint := [
  ⟨3911580,4169348⟩,
  ⟨3911452,4169227⟩,
  ⟨3911324,4169107⟩,
  ⟨3911197,4168986⟩,
  ⟨3911069,4168865⟩,
  ⟨3910941,4168745⟩,
  ⟨3910813,4168624⟩,
  ⟨3910686,4168504⟩,
  ⟨3910558,4168383⟩,
  ⟨3910430,4168263⟩,
  ⟨3910303,4168142⟩,
  ⟨3910175,4168022⟩,
  ⟨3910048,4167901⟩,
  ⟨3909920,4167781⟩,
  ⟨3909793,4167661⟩,
  ⟨3909665,4167540⟩,
  ⟨3909538,4167420⟩,
  ⟨3909411,4167300⟩,
  ⟨3909283,4167180⟩,
  ⟨3909156,4167059⟩,
  ⟨3909029,4166939⟩,
  ⟨3908901,4166819⟩,
  ⟨3908774,4166699⟩,
  ⟨3908647,4166579⟩,
  ⟨3908520,4166459⟩,
  ⟨3908393,4166339⟩,
  ⟨3908265,4166219⟩,
  ⟨3908138,4166099⟩,
  ⟨3908011,4165979⟩,
  ⟨3907884,4165859⟩,
  ⟨3907757,4165739⟩,
  ⟨3907630,4165619⟩
]

theorem screenA165100Block03776_03808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03776 screenA165100Boundary03808 screenA165100Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3776 screenA165100Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03808_03840 : List CellEndpoint := [
  ⟨3907503,4165500⟩,
  ⟨3907376,4165380⟩,
  ⟨3907250,4165260⟩,
  ⟨3907123,4165140⟩,
  ⟨3906996,4165021⟩,
  ⟨3906869,4164901⟩,
  ⟨3906742,4164781⟩,
  ⟨3906616,4164662⟩,
  ⟨3906489,4164542⟩,
  ⟨3906362,4164422⟩,
  ⟨3906236,4164303⟩,
  ⟨3906109,4164183⟩,
  ⟨3905982,4164064⟩,
  ⟨3905856,4163944⟩,
  ⟨3905729,4163825⟩,
  ⟨3905603,4163706⟩,
  ⟨3905476,4163586⟩,
  ⟨3905350,4163467⟩,
  ⟨3905224,4163347⟩,
  ⟨3905097,4163228⟩,
  ⟨3904971,4163109⟩,
  ⟨3904845,4162990⟩,
  ⟨3904718,4162870⟩,
  ⟨3904592,4162751⟩,
  ⟨3904466,4162632⟩,
  ⟨3904340,4162513⟩,
  ⟨3904213,4162394⟩,
  ⟨3904087,4162275⟩,
  ⟨3903961,4162156⟩,
  ⟨3903835,4162037⟩,
  ⟨3903709,4161918⟩,
  ⟨3903583,4161799⟩
]

theorem screenA165100Block03808_03840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03808 screenA165100Boundary03840 screenA165100Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3808 screenA165100Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03840_03872 : List CellEndpoint := [
  ⟨3903457,4161680⟩,
  ⟨3903331,4161561⟩,
  ⟨3903205,4161442⟩,
  ⟨3903079,4161323⟩,
  ⟨3902953,4161205⟩,
  ⟨3902827,4161086⟩,
  ⟨3902702,4160967⟩,
  ⟨3902576,4160848⟩,
  ⟨3902450,4160730⟩,
  ⟨3902324,4160611⟩,
  ⟨3902199,4160492⟩,
  ⟨3902073,4160374⟩,
  ⟨3901947,4160255⟩,
  ⟨3901822,4160136⟩,
  ⟨3901696,4160018⟩,
  ⟨3901571,4159899⟩,
  ⟨3901445,4159781⟩,
  ⟨3901320,4159662⟩,
  ⟨3901194,4159544⟩,
  ⟨3901069,4159426⟩,
  ⟨3900943,4159307⟩,
  ⟨3900818,4159189⟩,
  ⟨3900692,4159071⟩,
  ⟨3900567,4158952⟩,
  ⟨3900442,4158834⟩,
  ⟨3900317,4158716⟩,
  ⟨3900191,4158598⟩,
  ⟨3900066,4158479⟩,
  ⟨3899941,4158361⟩,
  ⟨3899816,4158243⟩,
  ⟨3899691,4158125⟩,
  ⟨3899566,4158007⟩
]

theorem screenA165100Block03840_03872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03840 screenA165100Boundary03872 screenA165100Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3840 screenA165100Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03872_03904 : List CellEndpoint := [
  ⟨3899440,4157889⟩,
  ⟨3899315,4157771⟩,
  ⟨3899190,4157653⟩,
  ⟨3899065,4157535⟩,
  ⟨3898940,4157417⟩,
  ⟨3898816,4157299⟩,
  ⟨3898691,4157181⟩,
  ⟨3898566,4157063⟩,
  ⟨3898441,4156946⟩,
  ⟨3898316,4156828⟩,
  ⟨3898191,4156710⟩,
  ⟨3898067,4156592⟩,
  ⟨3897942,4156475⟩,
  ⟨3897817,4156357⟩,
  ⟨3897692,4156239⟩,
  ⟨3897568,4156122⟩,
  ⟨3897443,4156004⟩,
  ⟨3897319,4155886⟩,
  ⟨3897194,4155769⟩,
  ⟨3897070,4155651⟩,
  ⟨3896945,4155534⟩,
  ⟨3896821,4155416⟩,
  ⟨3896696,4155299⟩,
  ⟨3896572,4155182⟩,
  ⟨3896447,4155064⟩,
  ⟨3896323,4154947⟩,
  ⟨3896199,4154829⟩,
  ⟨3896074,4154712⟩,
  ⟨3895950,4154595⟩,
  ⟨3895826,4154478⟩,
  ⟨3895702,4154360⟩,
  ⟨3895577,4154243⟩
]

theorem screenA165100Block03872_03904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03872 screenA165100Boundary03904 screenA165100Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3872 screenA165100Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03904_03936 : List CellEndpoint := [
  ⟨3895453,4154126⟩,
  ⟨3895329,4154009⟩,
  ⟨3895205,4153892⟩,
  ⟨3895081,4153775⟩,
  ⟨3894957,4153658⟩,
  ⟨3894833,4153541⟩,
  ⟨3894709,4153424⟩,
  ⟨3894585,4153307⟩,
  ⟨3894461,4153190⟩,
  ⟨3894337,4153073⟩,
  ⟨3894213,4152956⟩,
  ⟨3894089,4152839⟩,
  ⟨3893966,4152722⟩,
  ⟨3893842,4152605⟩,
  ⟨3893718,4152489⟩,
  ⟨3893594,4152372⟩,
  ⟨3893470,4152255⟩,
  ⟨3893347,4152138⟩,
  ⟨3893223,4152022⟩,
  ⟨3893100,4151905⟩,
  ⟨3892976,4151788⟩,
  ⟨3892852,4151672⟩,
  ⟨3892729,4151555⟩,
  ⟨3892605,4151439⟩,
  ⟨3892482,4151322⟩,
  ⟨3892358,4151206⟩,
  ⟨3892235,4151089⟩,
  ⟨3892112,4150973⟩,
  ⟨3891988,4150856⟩,
  ⟨3891865,4150740⟩,
  ⟨3891741,4150623⟩,
  ⟨3891618,4150507⟩
]

theorem screenA165100Block03904_03936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03904 screenA165100Boundary03936 screenA165100Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3904 screenA165100Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03936_03968 : List CellEndpoint := [
  ⟨3891495,4150391⟩,
  ⟨3891372,4150275⟩,
  ⟨3891248,4150158⟩,
  ⟨3891125,4150042⟩,
  ⟨3891002,4149926⟩,
  ⟨3890879,4149810⟩,
  ⟨3890756,4149693⟩,
  ⟨3890633,4149577⟩,
  ⟨3890510,4149461⟩,
  ⟨3890387,4149345⟩,
  ⟨3890264,4149229⟩,
  ⟨3890141,4149113⟩,
  ⟨3890018,4148997⟩,
  ⟨3889895,4148881⟩,
  ⟨3889772,4148765⟩,
  ⟨3889649,4148649⟩,
  ⟨3889526,4148533⟩,
  ⟨3889404,4148418⟩,
  ⟨3889281,4148302⟩,
  ⟨3889158,4148186⟩,
  ⟨3889035,4148070⟩,
  ⟨3888913,4147954⟩,
  ⟨3888790,4147839⟩,
  ⟨3888667,4147723⟩,
  ⟨3888545,4147607⟩,
  ⟨3888422,4147492⟩,
  ⟨3888300,4147376⟩,
  ⟨3888177,4147260⟩,
  ⟨3888055,4147145⟩,
  ⟨3887932,4147029⟩,
  ⟨3887810,4146914⟩,
  ⟨3887687,4146798⟩
]

theorem screenA165100Block03936_03968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03936 screenA165100Boundary03968 screenA165100Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3936 screenA165100Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03968_04000 : List CellEndpoint := [
  ⟨3887565,4146683⟩,
  ⟨3887443,4146567⟩,
  ⟨3887320,4146452⟩,
  ⟨3887198,4146337⟩,
  ⟨3887076,4146221⟩,
  ⟨3886954,4146106⟩,
  ⟨3886831,4145991⟩,
  ⟨3886709,4145875⟩,
  ⟨3886587,4145760⟩,
  ⟨3886465,4145645⟩,
  ⟨3886343,4145530⟩,
  ⟨3886221,4145414⟩,
  ⟨3886099,4145299⟩,
  ⟨3885977,4145184⟩,
  ⟨3885855,4145069⟩,
  ⟨3885733,4144954⟩,
  ⟨3885611,4144839⟩,
  ⟨3885489,4144724⟩,
  ⟨3885367,4144609⟩,
  ⟨3885245,4144494⟩,
  ⟨3885123,4144379⟩,
  ⟨3885001,4144264⟩,
  ⟨3884879,4144149⟩,
  ⟨3884758,4144034⟩,
  ⟨3884636,4143919⟩,
  ⟨3884514,4143805⟩,
  ⟨3884393,4143690⟩,
  ⟨3884271,4143575⟩,
  ⟨3884149,4143460⟩,
  ⟨3884028,4143346⟩,
  ⟨3883906,4143231⟩,
  ⟨3883785,4143116⟩
]

theorem screenA165100Block03968_04000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03968 screenA165100Boundary04000 screenA165100Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3968 screenA165100Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04000_04032 : List CellEndpoint := [
  ⟨3883663,4143002⟩,
  ⟨3883542,4142887⟩,
  ⟨3883420,4142772⟩,
  ⟨3883299,4142658⟩,
  ⟨3883177,4142543⟩,
  ⟨3883056,4142429⟩,
  ⟨3882935,4142314⟩,
  ⟨3882813,4142200⟩,
  ⟨3882692,4142085⟩,
  ⟨3882571,4141971⟩,
  ⟨3882449,4141857⟩,
  ⟨3882328,4141742⟩,
  ⟨3882207,4141628⟩,
  ⟨3882086,4141514⟩,
  ⟨3881965,4141399⟩,
  ⟨3881844,4141285⟩,
  ⟨3881723,4141171⟩,
  ⟨3881601,4141057⟩,
  ⟨3881480,4140943⟩,
  ⟨3881359,4140828⟩,
  ⟨3881238,4140714⟩,
  ⟨3881118,4140600⟩,
  ⟨3880997,4140486⟩,
  ⟨3880876,4140372⟩,
  ⟨3880755,4140258⟩,
  ⟨3880634,4140144⟩,
  ⟨3880513,4140030⟩,
  ⟨3880392,4139916⟩,
  ⟨3880272,4139802⟩,
  ⟨3880151,4139688⟩,
  ⟨3880030,4139574⟩,
  ⟨3879909,4139461⟩
]

theorem screenA165100Block04000_04032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04000 screenA165100Boundary04032 screenA165100Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4000 screenA165100Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04032_04064 : List CellEndpoint := [
  ⟨3879789,4139347⟩,
  ⟨3879668,4139233⟩,
  ⟨3879548,4139119⟩,
  ⟨3879427,4139005⟩,
  ⟨3879306,4138892⟩,
  ⟨3879186,4138778⟩,
  ⟨3879065,4138664⟩,
  ⟨3878945,4138551⟩,
  ⟨3878824,4138437⟩,
  ⟨3878704,4138324⟩,
  ⟨3878584,4138210⟩,
  ⟨3878463,4138096⟩,
  ⟨3878343,4137983⟩,
  ⟨3878223,4137869⟩,
  ⟨3878102,4137756⟩,
  ⟨3877982,4137643⟩,
  ⟨3877862,4137529⟩,
  ⟨3877742,4137416⟩,
  ⟨3877621,4137302⟩,
  ⟨3877501,4137189⟩,
  ⟨3877381,4137076⟩,
  ⟨3877261,4136962⟩,
  ⟨3877141,4136849⟩,
  ⟨3877021,4136736⟩,
  ⟨3876901,4136623⟩,
  ⟨3876781,4136510⟩,
  ⟨3876661,4136396⟩,
  ⟨3876541,4136283⟩,
  ⟨3876421,4136170⟩,
  ⟨3876301,4136057⟩,
  ⟨3876181,4135944⟩,
  ⟨3876061,4135831⟩
]

theorem screenA165100Block04032_04064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04032 screenA165100Boundary04064 screenA165100Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4032 screenA165100Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04064_04096 : List CellEndpoint := [
  ⟨3875942,4135718⟩,
  ⟨3875822,4135605⟩,
  ⟨3875702,4135492⟩,
  ⟨3875582,4135379⟩,
  ⟨3875463,4135266⟩,
  ⟨3875343,4135153⟩,
  ⟨3875223,4135040⟩,
  ⟨3875104,4134928⟩,
  ⟨3874984,4134815⟩,
  ⟨3874864,4134702⟩,
  ⟨3874745,4134589⟩,
  ⟨3874625,4134476⟩,
  ⟨3874506,4134364⟩,
  ⟨3874386,4134251⟩,
  ⟨3874267,4134138⟩,
  ⟨3874147,4134026⟩,
  ⟨3874028,4133913⟩,
  ⟨3873909,4133801⟩,
  ⟨3873789,4133688⟩,
  ⟨3873670,4133575⟩,
  ⟨3873551,4133463⟩,
  ⟨3873431,4133350⟩,
  ⟨3873312,4133238⟩,
  ⟨3873193,4133126⟩,
  ⟨3873074,4133013⟩,
  ⟨3872955,4132901⟩,
  ⟨3872835,4132788⟩,
  ⟨3872716,4132676⟩,
  ⟨3872597,4132564⟩,
  ⟨3872478,4132451⟩,
  ⟨3872359,4132339⟩,
  ⟨3872240,4132227⟩
]

theorem screenA165100Block04064_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04064 screenA165100Boundary04096 screenA165100Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4064 screenA165100Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03584_03648 : List CellEndpoint := screenA165100Rows03584_03616++screenA165100Rows03616_03648
theorem screenA165100Block03584_03648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03584 screenA165100Boundary03648 screenA165100Rows03584_03648 :=
  screenA165100Block03584_03616.append screenA165100Block03616_03648

def screenA165100Rows03648_03712 : List CellEndpoint := screenA165100Rows03648_03680++screenA165100Rows03680_03712
theorem screenA165100Block03648_03712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03648 screenA165100Boundary03712 screenA165100Rows03648_03712 :=
  screenA165100Block03648_03680.append screenA165100Block03680_03712

def screenA165100Rows03584_03712 : List CellEndpoint := screenA165100Rows03584_03648++screenA165100Rows03648_03712
theorem screenA165100Block03584_03712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03584 screenA165100Boundary03712 screenA165100Rows03584_03712 :=
  screenA165100Block03584_03648.append screenA165100Block03648_03712

def screenA165100Rows03712_03776 : List CellEndpoint := screenA165100Rows03712_03744++screenA165100Rows03744_03776
theorem screenA165100Block03712_03776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03712 screenA165100Boundary03776 screenA165100Rows03712_03776 :=
  screenA165100Block03712_03744.append screenA165100Block03744_03776

def screenA165100Rows03776_03840 : List CellEndpoint := screenA165100Rows03776_03808++screenA165100Rows03808_03840
theorem screenA165100Block03776_03840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03776 screenA165100Boundary03840 screenA165100Rows03776_03840 :=
  screenA165100Block03776_03808.append screenA165100Block03808_03840

def screenA165100Rows03712_03840 : List CellEndpoint := screenA165100Rows03712_03776++screenA165100Rows03776_03840
theorem screenA165100Block03712_03840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03712 screenA165100Boundary03840 screenA165100Rows03712_03840 :=
  screenA165100Block03712_03776.append screenA165100Block03776_03840

def screenA165100Rows03584_03840 : List CellEndpoint := screenA165100Rows03584_03712++screenA165100Rows03712_03840
theorem screenA165100Block03584_03840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03584 screenA165100Boundary03840 screenA165100Rows03584_03840 :=
  screenA165100Block03584_03712.append screenA165100Block03712_03840

def screenA165100Rows03840_03904 : List CellEndpoint := screenA165100Rows03840_03872++screenA165100Rows03872_03904
theorem screenA165100Block03840_03904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03840 screenA165100Boundary03904 screenA165100Rows03840_03904 :=
  screenA165100Block03840_03872.append screenA165100Block03872_03904

def screenA165100Rows03904_03968 : List CellEndpoint := screenA165100Rows03904_03936++screenA165100Rows03936_03968
theorem screenA165100Block03904_03968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03904 screenA165100Boundary03968 screenA165100Rows03904_03968 :=
  screenA165100Block03904_03936.append screenA165100Block03936_03968

def screenA165100Rows03840_03968 : List CellEndpoint := screenA165100Rows03840_03904++screenA165100Rows03904_03968
theorem screenA165100Block03840_03968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03840 screenA165100Boundary03968 screenA165100Rows03840_03968 :=
  screenA165100Block03840_03904.append screenA165100Block03904_03968

def screenA165100Rows03968_04032 : List CellEndpoint := screenA165100Rows03968_04000++screenA165100Rows04000_04032
theorem screenA165100Block03968_04032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03968 screenA165100Boundary04032 screenA165100Rows03968_04032 :=
  screenA165100Block03968_04000.append screenA165100Block04000_04032

def screenA165100Rows04032_04096 : List CellEndpoint := screenA165100Rows04032_04064++screenA165100Rows04064_04096
theorem screenA165100Block04032_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04032 screenA165100Boundary04096 screenA165100Rows04032_04096 :=
  screenA165100Block04032_04064.append screenA165100Block04064_04096

def screenA165100Rows03968_04096 : List CellEndpoint := screenA165100Rows03968_04032++screenA165100Rows04032_04096
theorem screenA165100Block03968_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03968 screenA165100Boundary04096 screenA165100Rows03968_04096 :=
  screenA165100Block03968_04032.append screenA165100Block04032_04096

def screenA165100Rows03840_04096 : List CellEndpoint := screenA165100Rows03840_03968++screenA165100Rows03968_04096
theorem screenA165100Block03840_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03840 screenA165100Boundary04096 screenA165100Rows03840_04096 :=
  screenA165100Block03840_03968.append screenA165100Block03968_04096

def screenA165100Rows03584_04096 : List CellEndpoint := screenA165100Rows03584_03840++screenA165100Rows03840_04096
theorem screenA165100Block03584_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03584 screenA165100Boundary04096 screenA165100Rows03584_04096 :=
  screenA165100Block03584_03840.append screenA165100Block03840_04096

end V8.RealModel.ScreenGrid
