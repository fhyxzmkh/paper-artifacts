import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows05632_05664 : List CellEndpoint := [
  ⟨3686270,3957385⟩,
  ⟨3686180,3957300⟩,
  ⟨3686089,3957215⟩,
  ⟨3685999,3957130⟩,
  ⟨3685908,3957045⟩,
  ⟨3685817,3956961⟩,
  ⟨3685727,3956876⟩,
  ⟨3685636,3956791⟩,
  ⟨3685546,3956706⟩,
  ⟨3685455,3956621⟩,
  ⟨3685365,3956537⟩,
  ⟨3685275,3956452⟩,
  ⟨3685184,3956367⟩,
  ⟨3685094,3956283⟩,
  ⟨3685003,3956198⟩,
  ⟨3684913,3956113⟩,
  ⟨3684823,3956029⟩,
  ⟨3684732,3955944⟩,
  ⟨3684642,3955859⟩,
  ⟨3684552,3955775⟩,
  ⟨3684461,3955690⟩,
  ⟨3684371,3955606⟩,
  ⟨3684281,3955521⟩,
  ⟨3684190,3955437⟩,
  ⟨3684100,3955352⟩,
  ⟨3684010,3955267⟩,
  ⟨3683920,3955183⟩,
  ⟨3683829,3955098⟩,
  ⟨3683739,3955014⟩,
  ⟨3683649,3954929⟩,
  ⟨3683559,3954845⟩,
  ⟨3683469,3954761⟩
]

theorem screenA148300Block05632_05664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05632 screenA148300Boundary05664 screenA148300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5632 screenA148300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05664_05696 : List CellEndpoint := [
  ⟨3683378,3954676⟩,
  ⟨3683288,3954592⟩,
  ⟨3683198,3954507⟩,
  ⟨3683108,3954423⟩,
  ⟨3683018,3954339⟩,
  ⟨3682928,3954254⟩,
  ⟨3682838,3954170⟩,
  ⟨3682748,3954085⟩,
  ⟨3682658,3954001⟩,
  ⟨3682568,3953917⟩,
  ⟨3682478,3953833⟩,
  ⟨3682388,3953748⟩,
  ⟨3682298,3953664⟩,
  ⟨3682208,3953580⟩,
  ⟨3682118,3953495⟩,
  ⟨3682028,3953411⟩,
  ⟨3681938,3953327⟩,
  ⟨3681848,3953243⟩,
  ⟨3681758,3953159⟩,
  ⟨3681668,3953074⟩,
  ⟨3681578,3952990⟩,
  ⟨3681488,3952906⟩,
  ⟨3681398,3952822⟩,
  ⟨3681308,3952738⟩,
  ⟨3681219,3952654⟩,
  ⟨3681129,3952570⟩,
  ⟨3681039,3952486⟩,
  ⟨3680949,3952401⟩,
  ⟨3680859,3952317⟩,
  ⟨3680770,3952233⟩,
  ⟨3680680,3952149⟩,
  ⟨3680590,3952065⟩
]

theorem screenA148300Block05664_05696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05664 screenA148300Boundary05696 screenA148300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5664 screenA148300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05696_05728 : List CellEndpoint := [
  ⟨3680500,3951981⟩,
  ⟨3680411,3951897⟩,
  ⟨3680321,3951813⟩,
  ⟨3680231,3951729⟩,
  ⟨3680142,3951645⟩,
  ⟨3680052,3951561⟩,
  ⟨3679962,3951477⟩,
  ⟨3679873,3951394⟩,
  ⟨3679783,3951310⟩,
  ⟨3679694,3951226⟩,
  ⟨3679604,3951142⟩,
  ⟨3679514,3951058⟩,
  ⟨3679425,3950974⟩,
  ⟨3679335,3950890⟩,
  ⟨3679246,3950807⟩,
  ⟨3679156,3950723⟩,
  ⟨3679067,3950639⟩,
  ⟨3678977,3950555⟩,
  ⟨3678888,3950471⟩,
  ⟨3678798,3950388⟩,
  ⟨3678709,3950304⟩,
  ⟨3678619,3950220⟩,
  ⟨3678530,3950136⟩,
  ⟨3678441,3950053⟩,
  ⟨3678351,3949969⟩,
  ⟨3678262,3949885⟩,
  ⟨3678172,3949802⟩,
  ⟨3678083,3949718⟩,
  ⟨3677994,3949634⟩,
  ⟨3677904,3949551⟩,
  ⟨3677815,3949467⟩,
  ⟨3677726,3949383⟩
]

theorem screenA148300Block05696_05728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05696 screenA148300Boundary05728 screenA148300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5696 screenA148300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05728_05760 : List CellEndpoint := [
  ⟨3677637,3949300⟩,
  ⟨3677547,3949216⟩,
  ⟨3677458,3949133⟩,
  ⟨3677369,3949049⟩,
  ⟨3677279,3948966⟩,
  ⟨3677190,3948882⟩,
  ⟨3677101,3948799⟩,
  ⟨3677012,3948715⟩,
  ⟨3676923,3948632⟩,
  ⟨3676834,3948548⟩,
  ⟨3676744,3948465⟩,
  ⟨3676655,3948381⟩,
  ⟨3676566,3948298⟩,
  ⟨3676477,3948214⟩,
  ⟨3676388,3948131⟩,
  ⟨3676299,3948048⟩,
  ⟨3676210,3947964⟩,
  ⟨3676121,3947881⟩,
  ⟨3676032,3947797⟩,
  ⟨3675943,3947714⟩,
  ⟨3675854,3947631⟩,
  ⟨3675765,3947547⟩,
  ⟨3675676,3947464⟩,
  ⟨3675587,3947381⟩,
  ⟨3675498,3947298⟩,
  ⟨3675409,3947214⟩,
  ⟨3675320,3947131⟩,
  ⟨3675231,3947048⟩,
  ⟨3675142,3946965⟩,
  ⟨3675053,3946881⟩,
  ⟨3674964,3946798⟩,
  ⟨3674875,3946715⟩
]

theorem screenA148300Block05728_05760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05728 screenA148300Boundary05760 screenA148300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5728 screenA148300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05760_05792 : List CellEndpoint := [
  ⟨3674786,3946632⟩,
  ⟨3674698,3946549⟩,
  ⟨3674609,3946465⟩,
  ⟨3674520,3946382⟩,
  ⟨3674431,3946299⟩,
  ⟨3674342,3946216⟩,
  ⟨3674254,3946133⟩,
  ⟨3674165,3946050⟩,
  ⟨3674076,3945967⟩,
  ⟨3673987,3945884⟩,
  ⟨3673899,3945801⟩,
  ⟨3673810,3945718⟩,
  ⟨3673721,3945635⟩,
  ⟨3673632,3945552⟩,
  ⟨3673544,3945469⟩,
  ⟨3673455,3945386⟩,
  ⟨3673366,3945303⟩,
  ⟨3673278,3945220⟩,
  ⟨3673189,3945137⟩,
  ⟨3673101,3945054⟩,
  ⟨3673012,3944971⟩,
  ⟨3672923,3944888⟩,
  ⟨3672835,3944805⟩,
  ⟨3672746,3944722⟩,
  ⟨3672658,3944639⟩,
  ⟨3672569,3944556⟩,
  ⟨3672481,3944474⟩,
  ⟨3672392,3944391⟩,
  ⟨3672304,3944308⟩,
  ⟨3672215,3944225⟩,
  ⟨3672127,3944142⟩,
  ⟨3672038,3944060⟩
]

theorem screenA148300Block05760_05792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05760 screenA148300Boundary05792 screenA148300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5760 screenA148300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05792_05824 : List CellEndpoint := [
  ⟨3671950,3943977⟩,
  ⟨3671861,3943894⟩,
  ⟨3671773,3943811⟩,
  ⟨3671685,3943729⟩,
  ⟨3671596,3943646⟩,
  ⟨3671508,3943563⟩,
  ⟨3671420,3943480⟩,
  ⟨3671331,3943398⟩,
  ⟨3671243,3943315⟩,
  ⟨3671155,3943232⟩,
  ⟨3671066,3943150⟩,
  ⟨3670978,3943067⟩,
  ⟨3670890,3942985⟩,
  ⟨3670801,3942902⟩,
  ⟨3670713,3942819⟩,
  ⟨3670625,3942737⟩,
  ⟨3670537,3942654⟩,
  ⟨3670448,3942572⟩,
  ⟨3670360,3942489⟩,
  ⟨3670272,3942407⟩,
  ⟨3670184,3942324⟩,
  ⟨3670096,3942242⟩,
  ⟨3670008,3942159⟩,
  ⟨3669919,3942077⟩,
  ⟨3669831,3941994⟩,
  ⟨3669743,3941912⟩,
  ⟨3669655,3941829⟩,
  ⟨3669567,3941747⟩,
  ⟨3669479,3941664⟩,
  ⟨3669391,3941582⟩,
  ⟨3669303,3941500⟩,
  ⟨3669215,3941417⟩
]

theorem screenA148300Block05792_05824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05792 screenA148300Boundary05824 screenA148300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5792 screenA148300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05824_05856 : List CellEndpoint := [
  ⟨3669127,3941335⟩,
  ⟨3669039,3941253⟩,
  ⟨3668951,3941170⟩,
  ⟨3668863,3941088⟩,
  ⟨3668775,3941006⟩,
  ⟨3668687,3940923⟩,
  ⟨3668599,3940841⟩,
  ⟨3668511,3940759⟩,
  ⟨3668423,3940676⟩,
  ⟨3668335,3940594⟩,
  ⟨3668247,3940512⟩,
  ⟨3668159,3940430⟩,
  ⟨3668072,3940348⟩,
  ⟨3667984,3940265⟩,
  ⟨3667896,3940183⟩,
  ⟨3667808,3940101⟩,
  ⟨3667720,3940019⟩,
  ⟨3667633,3939937⟩,
  ⟨3667545,3939855⟩,
  ⟨3667457,3939772⟩,
  ⟨3667369,3939690⟩,
  ⟨3667281,3939608⟩,
  ⟨3667194,3939526⟩,
  ⟨3667106,3939444⟩,
  ⟨3667018,3939362⟩,
  ⟨3666931,3939280⟩,
  ⟨3666843,3939198⟩,
  ⟨3666755,3939116⟩,
  ⟨3666668,3939034⟩,
  ⟨3666580,3938952⟩,
  ⟨3666492,3938870⟩,
  ⟨3666405,3938788⟩
]

theorem screenA148300Block05824_05856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05824 screenA148300Boundary05856 screenA148300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5824 screenA148300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05856_05888 : List CellEndpoint := [
  ⟨3666317,3938706⟩,
  ⟨3666230,3938624⟩,
  ⟨3666142,3938542⟩,
  ⟨3666054,3938460⟩,
  ⟨3665967,3938378⟩,
  ⟨3665879,3938296⟩,
  ⟨3665792,3938214⟩,
  ⟨3665704,3938133⟩,
  ⟨3665617,3938051⟩,
  ⟨3665529,3937969⟩,
  ⟨3665442,3937887⟩,
  ⟨3665354,3937805⟩,
  ⟨3665267,3937723⟩,
  ⟨3665179,3937642⟩,
  ⟨3665092,3937560⟩,
  ⟨3665005,3937478⟩,
  ⟨3664917,3937396⟩,
  ⟨3664830,3937314⟩,
  ⟨3664742,3937233⟩,
  ⟨3664655,3937151⟩,
  ⟨3664568,3937069⟩,
  ⟨3664480,3936988⟩,
  ⟨3664393,3936906⟩,
  ⟨3664306,3936824⟩,
  ⟨3664218,3936743⟩,
  ⟨3664131,3936661⟩,
  ⟨3664044,3936579⟩,
  ⟨3663957,3936498⟩,
  ⟨3663869,3936416⟩,
  ⟨3663782,3936334⟩,
  ⟨3663695,3936253⟩,
  ⟨3663608,3936171⟩
]

theorem screenA148300Block05856_05888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05856 screenA148300Boundary05888 screenA148300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5856 screenA148300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05888_05920 : List CellEndpoint := [
  ⟨3663521,3936090⟩,
  ⟨3663433,3936008⟩,
  ⟨3663346,3935927⟩,
  ⟨3663259,3935845⟩,
  ⟨3663172,3935763⟩,
  ⟨3663085,3935682⟩,
  ⟨3662998,3935601⟩,
  ⟨3662911,3935519⟩,
  ⟨3662823,3935438⟩,
  ⟨3662736,3935356⟩,
  ⟨3662649,3935275⟩,
  ⟨3662562,3935193⟩,
  ⟨3662475,3935112⟩,
  ⟨3662388,3935030⟩,
  ⟨3662301,3934949⟩,
  ⟨3662214,3934868⟩,
  ⟨3662127,3934786⟩,
  ⟨3662040,3934705⟩,
  ⟨3661953,3934624⟩,
  ⟨3661866,3934542⟩,
  ⟨3661779,3934461⟩,
  ⟨3661692,3934380⟩,
  ⟨3661606,3934298⟩,
  ⟨3661519,3934217⟩,
  ⟨3661432,3934136⟩,
  ⟨3661345,3934054⟩,
  ⟨3661258,3933973⟩,
  ⟨3661171,3933892⟩,
  ⟨3661084,3933811⟩,
  ⟨3660998,3933730⟩,
  ⟨3660911,3933648⟩,
  ⟨3660824,3933567⟩
]

theorem screenA148300Block05888_05920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05888 screenA148300Boundary05920 screenA148300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5888 screenA148300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05920_05952 : List CellEndpoint := [
  ⟨3660737,3933486⟩,
  ⟨3660650,3933405⟩,
  ⟨3660564,3933324⟩,
  ⟨3660477,3933243⟩,
  ⟨3660390,3933161⟩,
  ⟨3660303,3933080⟩,
  ⟨3660217,3932999⟩,
  ⟨3660130,3932918⟩,
  ⟨3660043,3932837⟩,
  ⟨3659957,3932756⟩,
  ⟨3659870,3932675⟩,
  ⟨3659783,3932594⟩,
  ⟨3659697,3932513⟩,
  ⟨3659610,3932432⟩,
  ⟨3659523,3932351⟩,
  ⟨3659437,3932270⟩,
  ⟨3659350,3932189⟩,
  ⟨3659264,3932108⟩,
  ⟨3659177,3932027⟩,
  ⟨3659091,3931946⟩,
  ⟨3659004,3931865⟩,
  ⟨3658918,3931784⟩,
  ⟨3658831,3931703⟩,
  ⟨3658745,3931622⟩,
  ⟨3658658,3931542⟩,
  ⟨3658572,3931461⟩,
  ⟨3658485,3931380⟩,
  ⟨3658399,3931299⟩,
  ⟨3658312,3931218⟩,
  ⟨3658226,3931137⟩,
  ⟨3658139,3931056⟩,
  ⟨3658053,3930976⟩
]

theorem screenA148300Block05920_05952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05920 screenA148300Boundary05952 screenA148300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5920 screenA148300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05952_05984 : List CellEndpoint := [
  ⟨3657967,3930895⟩,
  ⟨3657880,3930814⟩,
  ⟨3657794,3930733⟩,
  ⟨3657707,3930653⟩,
  ⟨3657621,3930572⟩,
  ⟨3657535,3930491⟩,
  ⟨3657448,3930410⟩,
  ⟨3657362,3930330⟩,
  ⟨3657276,3930249⟩,
  ⟨3657190,3930168⟩,
  ⟨3657103,3930088⟩,
  ⟨3657017,3930007⟩,
  ⟨3656931,3929926⟩,
  ⟨3656845,3929846⟩,
  ⟨3656758,3929765⟩,
  ⟨3656672,3929685⟩,
  ⟨3656586,3929604⟩,
  ⟨3656500,3929523⟩,
  ⟨3656414,3929443⟩,
  ⟨3656328,3929362⟩,
  ⟨3656241,3929282⟩,
  ⟨3656155,3929201⟩,
  ⟨3656069,3929121⟩,
  ⟨3655983,3929040⟩,
  ⟨3655897,3928960⟩,
  ⟨3655811,3928879⟩,
  ⟨3655725,3928799⟩,
  ⟨3655639,3928718⟩,
  ⟨3655553,3928638⟩,
  ⟨3655467,3928557⟩,
  ⟨3655381,3928477⟩,
  ⟨3655295,3928397⟩
]

theorem screenA148300Block05952_05984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05952 screenA148300Boundary05984 screenA148300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5952 screenA148300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05984_06016 : List CellEndpoint := [
  ⟨3655209,3928316⟩,
  ⟨3655123,3928236⟩,
  ⟨3655037,3928155⟩,
  ⟨3654951,3928075⟩,
  ⟨3654865,3927995⟩,
  ⟨3654779,3927914⟩,
  ⟨3654693,3927834⟩,
  ⟨3654607,3927754⟩,
  ⟨3654521,3927673⟩,
  ⟨3654435,3927593⟩,
  ⟨3654350,3927513⟩,
  ⟨3654264,3927433⟩,
  ⟨3654178,3927352⟩,
  ⟨3654092,3927272⟩,
  ⟨3654006,3927192⟩,
  ⟨3653920,3927112⟩,
  ⟨3653835,3927031⟩,
  ⟨3653749,3926951⟩,
  ⟨3653663,3926871⟩,
  ⟨3653577,3926791⟩,
  ⟨3653492,3926711⟩,
  ⟨3653406,3926630⟩,
  ⟨3653320,3926550⟩,
  ⟨3653234,3926470⟩,
  ⟨3653149,3926390⟩,
  ⟨3653063,3926310⟩,
  ⟨3652977,3926230⟩,
  ⟨3652892,3926150⟩,
  ⟨3652806,3926070⟩,
  ⟨3652720,3925990⟩,
  ⟨3652635,3925910⟩,
  ⟨3652549,3925830⟩
]

theorem screenA148300Block05984_06016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05984 screenA148300Boundary06016 screenA148300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5984 screenA148300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06016_06048 : List CellEndpoint := [
  ⟨3652464,3925750⟩,
  ⟨3652378,3925670⟩,
  ⟨3652292,3925590⟩,
  ⟨3652207,3925510⟩,
  ⟨3652121,3925430⟩,
  ⟨3652036,3925350⟩,
  ⟨3651950,3925270⟩,
  ⟨3651865,3925190⟩,
  ⟨3651779,3925110⟩,
  ⟨3651694,3925030⟩,
  ⟨3651608,3924950⟩,
  ⟨3651523,3924870⟩,
  ⟨3651437,3924790⟩,
  ⟨3651352,3924710⟩,
  ⟨3651267,3924631⟩,
  ⟨3651181,3924551⟩,
  ⟨3651096,3924471⟩,
  ⟨3651010,3924391⟩,
  ⟨3650925,3924311⟩,
  ⟨3650840,3924231⟩,
  ⟨3650754,3924152⟩,
  ⟨3650669,3924072⟩,
  ⟨3650584,3923992⟩,
  ⟨3650498,3923912⟩,
  ⟨3650413,3923833⟩,
  ⟨3650328,3923753⟩,
  ⟨3650242,3923673⟩,
  ⟨3650157,3923594⟩,
  ⟨3650072,3923514⟩,
  ⟨3649987,3923434⟩,
  ⟨3649901,3923354⟩,
  ⟨3649816,3923275⟩
]

theorem screenA148300Block06016_06048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06016 screenA148300Boundary06048 screenA148300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6016 screenA148300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06048_06080 : List CellEndpoint := [
  ⟨3649731,3923195⟩,
  ⟨3649646,3923116⟩,
  ⟨3649561,3923036⟩,
  ⟨3649475,3922956⟩,
  ⟨3649390,3922877⟩,
  ⟨3649305,3922797⟩,
  ⟨3649220,3922718⟩,
  ⟨3649135,3922638⟩,
  ⟨3649050,3922558⟩,
  ⟨3648965,3922479⟩,
  ⟨3648880,3922399⟩,
  ⟨3648794,3922320⟩,
  ⟨3648709,3922240⟩,
  ⟨3648624,3922161⟩,
  ⟨3648539,3922081⟩,
  ⟨3648454,3922002⟩,
  ⟨3648369,3921923⟩,
  ⟨3648284,3921843⟩,
  ⟨3648199,3921764⟩,
  ⟨3648114,3921684⟩,
  ⟨3648029,3921605⟩,
  ⟨3647944,3921525⟩,
  ⟨3647859,3921446⟩,
  ⟨3647774,3921367⟩,
  ⟨3647690,3921287⟩,
  ⟨3647605,3921208⟩,
  ⟨3647520,3921129⟩,
  ⟨3647435,3921049⟩,
  ⟨3647350,3920970⟩,
  ⟨3647265,3920891⟩,
  ⟨3647180,3920811⟩,
  ⟨3647095,3920732⟩
]

theorem screenA148300Block06048_06080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06048 screenA148300Boundary06080 screenA148300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6048 screenA148300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06080_06112 : List CellEndpoint := [
  ⟨3647011,3920653⟩,
  ⟨3646926,3920574⟩,
  ⟨3646841,3920494⟩,
  ⟨3646756,3920415⟩,
  ⟨3646671,3920336⟩,
  ⟨3646587,3920257⟩,
  ⟨3646502,3920177⟩,
  ⟨3646417,3920098⟩,
  ⟨3646333,3920019⟩,
  ⟨3646248,3919940⟩,
  ⟨3646163,3919861⟩,
  ⟨3646078,3919782⟩,
  ⟨3645994,3919702⟩,
  ⟨3645909,3919623⟩,
  ⟨3645824,3919544⟩,
  ⟨3645740,3919465⟩,
  ⟨3645655,3919386⟩,
  ⟨3645571,3919307⟩,
  ⟨3645486,3919228⟩,
  ⟨3645401,3919149⟩,
  ⟨3645317,3919070⟩,
  ⟨3645232,3918991⟩,
  ⟨3645148,3918912⟩,
  ⟨3645063,3918833⟩,
  ⟨3644979,3918754⟩,
  ⟨3644894,3918675⟩,
  ⟨3644810,3918596⟩,
  ⟨3644725,3918517⟩,
  ⟨3644641,3918438⟩,
  ⟨3644556,3918359⟩,
  ⟨3644472,3918280⟩,
  ⟨3644387,3918201⟩
]

theorem screenA148300Block06080_06112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06080 screenA148300Boundary06112 screenA148300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6080 screenA148300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06112_06144 : List CellEndpoint := [
  ⟨3644303,3918122⟩,
  ⟨3644218,3918043⟩,
  ⟨3644134,3917964⟩,
  ⟨3644050,3917886⟩,
  ⟨3643965,3917807⟩,
  ⟨3643881,3917728⟩,
  ⟨3643796,3917649⟩,
  ⟨3643712,3917570⟩,
  ⟨3643628,3917491⟩,
  ⟨3643543,3917413⟩,
  ⟨3643459,3917334⟩,
  ⟨3643375,3917255⟩,
  ⟨3643290,3917176⟩,
  ⟨3643206,3917098⟩,
  ⟨3643122,3917019⟩,
  ⟨3643038,3916940⟩,
  ⟨3642953,3916861⟩,
  ⟨3642869,3916783⟩,
  ⟨3642785,3916704⟩,
  ⟨3642701,3916625⟩,
  ⟨3642616,3916547⟩,
  ⟨3642532,3916468⟩,
  ⟨3642448,3916389⟩,
  ⟨3642364,3916311⟩,
  ⟨3642280,3916232⟩,
  ⟨3642196,3916153⟩,
  ⟨3642111,3916075⟩,
  ⟨3642027,3915996⟩,
  ⟨3641943,3915918⟩,
  ⟨3641859,3915839⟩,
  ⟨3641775,3915761⟩,
  ⟨3641691,3915682⟩
]

theorem screenA148300Block06112_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06112 screenA148300Boundary06144 screenA148300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6112 screenA148300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05632_05696 : List CellEndpoint := screenA148300Rows05632_05664++screenA148300Rows05664_05696
theorem screenA148300Block05632_05696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05632 screenA148300Boundary05696 screenA148300Rows05632_05696 :=
  screenA148300Block05632_05664.append screenA148300Block05664_05696

def screenA148300Rows05696_05760 : List CellEndpoint := screenA148300Rows05696_05728++screenA148300Rows05728_05760
theorem screenA148300Block05696_05760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05696 screenA148300Boundary05760 screenA148300Rows05696_05760 :=
  screenA148300Block05696_05728.append screenA148300Block05728_05760

def screenA148300Rows05632_05760 : List CellEndpoint := screenA148300Rows05632_05696++screenA148300Rows05696_05760
theorem screenA148300Block05632_05760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05632 screenA148300Boundary05760 screenA148300Rows05632_05760 :=
  screenA148300Block05632_05696.append screenA148300Block05696_05760

def screenA148300Rows05760_05824 : List CellEndpoint := screenA148300Rows05760_05792++screenA148300Rows05792_05824
theorem screenA148300Block05760_05824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05760 screenA148300Boundary05824 screenA148300Rows05760_05824 :=
  screenA148300Block05760_05792.append screenA148300Block05792_05824

def screenA148300Rows05824_05888 : List CellEndpoint := screenA148300Rows05824_05856++screenA148300Rows05856_05888
theorem screenA148300Block05824_05888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05824 screenA148300Boundary05888 screenA148300Rows05824_05888 :=
  screenA148300Block05824_05856.append screenA148300Block05856_05888

def screenA148300Rows05760_05888 : List CellEndpoint := screenA148300Rows05760_05824++screenA148300Rows05824_05888
theorem screenA148300Block05760_05888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05760 screenA148300Boundary05888 screenA148300Rows05760_05888 :=
  screenA148300Block05760_05824.append screenA148300Block05824_05888

def screenA148300Rows05632_05888 : List CellEndpoint := screenA148300Rows05632_05760++screenA148300Rows05760_05888
theorem screenA148300Block05632_05888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05632 screenA148300Boundary05888 screenA148300Rows05632_05888 :=
  screenA148300Block05632_05760.append screenA148300Block05760_05888

def screenA148300Rows05888_05952 : List CellEndpoint := screenA148300Rows05888_05920++screenA148300Rows05920_05952
theorem screenA148300Block05888_05952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05888 screenA148300Boundary05952 screenA148300Rows05888_05952 :=
  screenA148300Block05888_05920.append screenA148300Block05920_05952

def screenA148300Rows05952_06016 : List CellEndpoint := screenA148300Rows05952_05984++screenA148300Rows05984_06016
theorem screenA148300Block05952_06016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05952 screenA148300Boundary06016 screenA148300Rows05952_06016 :=
  screenA148300Block05952_05984.append screenA148300Block05984_06016

def screenA148300Rows05888_06016 : List CellEndpoint := screenA148300Rows05888_05952++screenA148300Rows05952_06016
theorem screenA148300Block05888_06016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05888 screenA148300Boundary06016 screenA148300Rows05888_06016 :=
  screenA148300Block05888_05952.append screenA148300Block05952_06016

def screenA148300Rows06016_06080 : List CellEndpoint := screenA148300Rows06016_06048++screenA148300Rows06048_06080
theorem screenA148300Block06016_06080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06016 screenA148300Boundary06080 screenA148300Rows06016_06080 :=
  screenA148300Block06016_06048.append screenA148300Block06048_06080

def screenA148300Rows06080_06144 : List CellEndpoint := screenA148300Rows06080_06112++screenA148300Rows06112_06144
theorem screenA148300Block06080_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06080 screenA148300Boundary06144 screenA148300Rows06080_06144 :=
  screenA148300Block06080_06112.append screenA148300Block06112_06144

def screenA148300Rows06016_06144 : List CellEndpoint := screenA148300Rows06016_06080++screenA148300Rows06080_06144
theorem screenA148300Block06016_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06016 screenA148300Boundary06144 screenA148300Rows06016_06144 :=
  screenA148300Block06016_06080.append screenA148300Block06080_06144

def screenA148300Rows05888_06144 : List CellEndpoint := screenA148300Rows05888_06016++screenA148300Rows06016_06144
theorem screenA148300Block05888_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05888 screenA148300Boundary06144 screenA148300Rows05888_06144 :=
  screenA148300Block05888_06016.append screenA148300Block06016_06144

def screenA148300Rows05632_06144 : List CellEndpoint := screenA148300Rows05632_05888++screenA148300Rows05888_06144
theorem screenA148300Block05632_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05632 screenA148300Boundary06144 screenA148300Rows05632_06144 :=
  screenA148300Block05632_05888.append screenA148300Block05888_06144

end V8.RealModel.ScreenGrid
