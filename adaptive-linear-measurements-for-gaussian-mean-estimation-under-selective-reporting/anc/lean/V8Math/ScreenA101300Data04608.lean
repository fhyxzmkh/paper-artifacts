import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows04608_04640 : List CellEndpoint := [
  ⟨3684198,3955339⟩,
  ⟨3684087,3955235⟩,
  ⟨3683976,3955132⟩,
  ⟨3683866,3955028⟩,
  ⟨3683755,3954924⟩,
  ⟨3683645,3954821⟩,
  ⟨3683534,3954717⟩,
  ⟨3683424,3954613⟩,
  ⟨3683313,3954510⟩,
  ⟨3683203,3954406⟩,
  ⟨3683092,3954303⟩,
  ⟨3682982,3954199⟩,
  ⟨3682872,3954095⟩,
  ⟨3682761,3953992⟩,
  ⟨3682651,3953889⟩,
  ⟨3682541,3953785⟩,
  ⟨3682430,3953682⟩,
  ⟨3682320,3953578⟩,
  ⟨3682210,3953475⟩,
  ⟨3682100,3953371⟩,
  ⟨3681989,3953268⟩,
  ⟨3681879,3953165⟩,
  ⟨3681769,3953061⟩,
  ⟨3681659,3952958⟩,
  ⟨3681549,3952855⟩,
  ⟨3681439,3952751⟩,
  ⟨3681329,3952648⟩,
  ⟨3681219,3952545⟩,
  ⟨3681108,3952442⟩,
  ⟨3680998,3952339⟩,
  ⟨3680888,3952235⟩,
  ⟨3680778,3952132⟩
]

theorem screenA101300Block04608_04640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04608 screenA101300Boundary04640 screenA101300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4608 screenA101300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04640_04672 : List CellEndpoint := [
  ⟨3680669,3952029⟩,
  ⟨3680559,3951926⟩,
  ⟨3680449,3951823⟩,
  ⟨3680339,3951720⟩,
  ⟨3680229,3951617⟩,
  ⟨3680119,3951514⟩,
  ⟨3680009,3951411⟩,
  ⟨3679899,3951308⟩,
  ⟨3679790,3951205⟩,
  ⟨3679680,3951102⟩,
  ⟨3679570,3950999⟩,
  ⟨3679460,3950896⟩,
  ⟨3679351,3950793⟩,
  ⟨3679241,3950690⟩,
  ⟨3679131,3950587⟩,
  ⟨3679022,3950485⟩,
  ⟨3678912,3950382⟩,
  ⟨3678802,3950279⟩,
  ⟨3678693,3950176⟩,
  ⟨3678583,3950073⟩,
  ⟨3678474,3949971⟩,
  ⟨3678364,3949868⟩,
  ⟨3678255,3949765⟩,
  ⟨3678145,3949663⟩,
  ⟨3678036,3949560⟩,
  ⟨3677926,3949457⟩,
  ⟨3677817,3949355⟩,
  ⟨3677707,3949252⟩,
  ⟨3677598,3949149⟩,
  ⟨3677489,3949047⟩,
  ⟨3677379,3948944⟩,
  ⟨3677270,3948842⟩
]

theorem screenA101300Block04640_04672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04640 screenA101300Boundary04672 screenA101300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4640 screenA101300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04672_04704 : List CellEndpoint := [
  ⟨3677161,3948739⟩,
  ⟨3677051,3948637⟩,
  ⟨3676942,3948534⟩,
  ⟨3676833,3948432⟩,
  ⟨3676724,3948330⟩,
  ⟨3676614,3948227⟩,
  ⟨3676505,3948125⟩,
  ⟨3676396,3948022⟩,
  ⟨3676287,3947920⟩,
  ⟨3676178,3947818⟩,
  ⟨3676069,3947715⟩,
  ⟨3675960,3947613⟩,
  ⟨3675851,3947511⟩,
  ⟨3675742,3947409⟩,
  ⟨3675632,3947306⟩,
  ⟨3675523,3947204⟩,
  ⟨3675415,3947102⟩,
  ⟨3675306,3947000⟩,
  ⟨3675197,3946898⟩,
  ⟨3675088,3946796⟩,
  ⟨3674979,3946693⟩,
  ⟨3674870,3946591⟩,
  ⟨3674761,3946489⟩,
  ⟨3674652,3946387⟩,
  ⟨3674543,3946285⟩,
  ⟨3674435,3946183⟩,
  ⟨3674326,3946081⟩,
  ⟨3674217,3945979⟩,
  ⟨3674108,3945877⟩,
  ⟨3674000,3945775⟩,
  ⟨3673891,3945673⟩,
  ⟨3673782,3945571⟩
]

theorem screenA101300Block04672_04704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04672 screenA101300Boundary04704 screenA101300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4672 screenA101300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04704_04736 : List CellEndpoint := [
  ⟨3673674,3945470⟩,
  ⟨3673565,3945368⟩,
  ⟨3673456,3945266⟩,
  ⟨3673348,3945164⟩,
  ⟨3673239,3945062⟩,
  ⟨3673131,3944960⟩,
  ⟨3673022,3944859⟩,
  ⟨3672914,3944757⟩,
  ⟨3672805,3944655⟩,
  ⟨3672697,3944554⟩,
  ⟨3672588,3944452⟩,
  ⟨3672480,3944350⟩,
  ⟨3672371,3944249⟩,
  ⟨3672263,3944147⟩,
  ⟨3672155,3944045⟩,
  ⟨3672046,3943944⟩,
  ⟨3671938,3943842⟩,
  ⟨3671830,3943741⟩,
  ⟨3671721,3943639⟩,
  ⟨3671613,3943538⟩,
  ⟨3671505,3943436⟩,
  ⟨3671397,3943335⟩,
  ⟨3671288,3943233⟩,
  ⟨3671180,3943132⟩,
  ⟨3671072,3943030⟩,
  ⟨3670964,3942929⟩,
  ⟨3670856,3942827⟩,
  ⟨3670748,3942726⟩,
  ⟨3670639,3942625⟩,
  ⟨3670531,3942523⟩,
  ⟨3670423,3942422⟩,
  ⟨3670315,3942321⟩
]

theorem screenA101300Block04704_04736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04704 screenA101300Boundary04736 screenA101300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4704 screenA101300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04736_04768 : List CellEndpoint := [
  ⟨3670207,3942220⟩,
  ⟨3670099,3942118⟩,
  ⟨3669991,3942017⟩,
  ⟨3669883,3941916⟩,
  ⟨3669775,3941815⟩,
  ⟨3669667,3941714⟩,
  ⟨3669560,3941612⟩,
  ⟨3669452,3941511⟩,
  ⟨3669344,3941410⟩,
  ⟨3669236,3941309⟩,
  ⟨3669128,3941208⟩,
  ⟨3669020,3941107⟩,
  ⟨3668913,3941006⟩,
  ⟨3668805,3940905⟩,
  ⟨3668697,3940804⟩,
  ⟨3668589,3940703⟩,
  ⟨3668482,3940602⟩,
  ⟨3668374,3940501⟩,
  ⟨3668266,3940400⟩,
  ⟨3668159,3940299⟩,
  ⟨3668051,3940198⟩,
  ⟨3667943,3940097⟩,
  ⟨3667836,3939997⟩,
  ⟨3667728,3939896⟩,
  ⟨3667621,3939795⟩,
  ⟨3667513,3939694⟩,
  ⟨3667406,3939593⟩,
  ⟨3667298,3939493⟩,
  ⟨3667191,3939392⟩,
  ⟨3667083,3939291⟩,
  ⟨3666976,3939190⟩,
  ⟨3666869,3939090⟩
]

theorem screenA101300Block04736_04768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04736 screenA101300Boundary04768 screenA101300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4736 screenA101300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04768_04800 : List CellEndpoint := [
  ⟨3666761,3938989⟩,
  ⟨3666654,3938888⟩,
  ⟨3666546,3938788⟩,
  ⟨3666439,3938687⟩,
  ⟨3666332,3938587⟩,
  ⟨3666225,3938486⟩,
  ⟨3666117,3938385⟩,
  ⟨3666010,3938285⟩,
  ⟨3665903,3938184⟩,
  ⟨3665796,3938084⟩,
  ⟨3665688,3937983⟩,
  ⟨3665581,3937883⟩,
  ⟨3665474,3937783⟩,
  ⟨3665367,3937682⟩,
  ⟨3665260,3937582⟩,
  ⟨3665153,3937481⟩,
  ⟨3665046,3937381⟩,
  ⟨3664939,3937281⟩,
  ⟨3664832,3937180⟩,
  ⟨3664725,3937080⟩,
  ⟨3664618,3936980⟩,
  ⟨3664511,3936879⟩,
  ⟨3664404,3936779⟩,
  ⟨3664297,3936679⟩,
  ⟨3664190,3936579⟩,
  ⟨3664083,3936479⟩,
  ⟨3663976,3936378⟩,
  ⟨3663869,3936278⟩,
  ⟨3663762,3936178⟩,
  ⟨3663656,3936078⟩,
  ⟨3663549,3935978⟩,
  ⟨3663442,3935878⟩
]

theorem screenA101300Block04768_04800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04768 screenA101300Boundary04800 screenA101300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4768 screenA101300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04800_04832 : List CellEndpoint := [
  ⟨3663335,3935778⟩,
  ⟨3663228,3935678⟩,
  ⟨3663122,3935578⟩,
  ⟨3663015,3935478⟩,
  ⟨3662908,3935378⟩,
  ⟨3662802,3935278⟩,
  ⟨3662695,3935178⟩,
  ⟨3662588,3935078⟩,
  ⟨3662482,3934978⟩,
  ⟨3662375,3934878⟩,
  ⟨3662269,3934778⟩,
  ⟨3662162,3934678⟩,
  ⟨3662056,3934578⟩,
  ⟨3661949,3934479⟩,
  ⟨3661843,3934379⟩,
  ⟨3661736,3934279⟩,
  ⟨3661630,3934179⟩,
  ⟨3661523,3934080⟩,
  ⟨3661417,3933980⟩,
  ⟨3661310,3933880⟩,
  ⟨3661204,3933780⟩,
  ⟨3661098,3933681⟩,
  ⟨3660991,3933581⟩,
  ⟨3660885,3933481⟩,
  ⟨3660779,3933382⟩,
  ⟨3660672,3933282⟩,
  ⟨3660566,3933183⟩,
  ⟨3660460,3933083⟩,
  ⟨3660354,3932984⟩,
  ⟨3660248,3932884⟩,
  ⟨3660141,3932784⟩,
  ⟨3660035,3932685⟩
]

theorem screenA101300Block04800_04832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04800 screenA101300Boundary04832 screenA101300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4800 screenA101300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04832_04864 : List CellEndpoint := [
  ⟨3659929,3932586⟩,
  ⟨3659823,3932486⟩,
  ⟨3659717,3932387⟩,
  ⟨3659611,3932287⟩,
  ⟨3659505,3932188⟩,
  ⟨3659399,3932088⟩,
  ⟨3659293,3931989⟩,
  ⟨3659187,3931890⟩,
  ⟨3659081,3931790⟩,
  ⟨3658975,3931691⟩,
  ⟨3658869,3931592⟩,
  ⟨3658763,3931493⟩,
  ⟨3658657,3931393⟩,
  ⟨3658551,3931294⟩,
  ⟨3658445,3931195⟩,
  ⟨3658339,3931096⟩,
  ⟨3658233,3930996⟩,
  ⟨3658127,3930897⟩,
  ⟨3658022,3930798⟩,
  ⟨3657916,3930699⟩,
  ⟨3657810,3930600⟩,
  ⟨3657704,3930501⟩,
  ⟨3657599,3930402⟩,
  ⟨3657493,3930303⟩,
  ⟨3657387,3930204⟩,
  ⟨3657282,3930105⟩,
  ⟨3657176,3930006⟩,
  ⟨3657070,3929907⟩,
  ⟨3656965,3929808⟩,
  ⟨3656859,3929709⟩,
  ⟨3656753,3929610⟩,
  ⟨3656648,3929511⟩
]

theorem screenA101300Block04832_04864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04832 screenA101300Boundary04864 screenA101300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4832 screenA101300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04864_04896 : List CellEndpoint := [
  ⟨3656542,3929412⟩,
  ⟨3656437,3929313⟩,
  ⟨3656331,3929214⟩,
  ⟨3656226,3929115⟩,
  ⟨3656120,3929017⟩,
  ⟨3656015,3928918⟩,
  ⟨3655910,3928819⟩,
  ⟨3655804,3928720⟩,
  ⟨3655699,3928622⟩,
  ⟨3655593,3928523⟩,
  ⟨3655488,3928424⟩,
  ⟨3655383,3928325⟩,
  ⟨3655277,3928227⟩,
  ⟨3655172,3928128⟩,
  ⟨3655067,3928029⟩,
  ⟨3654962,3927931⟩,
  ⟨3654856,3927832⟩,
  ⟨3654751,3927734⟩,
  ⟨3654646,3927635⟩,
  ⟨3654541,3927537⟩,
  ⟨3654436,3927438⟩,
  ⟨3654330,3927339⟩,
  ⟨3654225,3927241⟩,
  ⟨3654120,3927142⟩,
  ⟨3654015,3927044⟩,
  ⟨3653910,3926946⟩,
  ⟨3653805,3926847⟩,
  ⟨3653700,3926749⟩,
  ⟨3653595,3926650⟩,
  ⟨3653490,3926552⟩,
  ⟨3653385,3926454⟩,
  ⟨3653280,3926355⟩
]

theorem screenA101300Block04864_04896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04864 screenA101300Boundary04896 screenA101300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4864 screenA101300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04896_04928 : List CellEndpoint := [
  ⟨3653175,3926257⟩,
  ⟨3653070,3926159⟩,
  ⟨3652965,3926060⟩,
  ⟨3652860,3925962⟩,
  ⟨3652756,3925864⟩,
  ⟨3652651,3925766⟩,
  ⟨3652546,3925668⟩,
  ⟨3652441,3925569⟩,
  ⟨3652336,3925471⟩,
  ⟨3652232,3925373⟩,
  ⟨3652127,3925275⟩,
  ⟨3652022,3925177⟩,
  ⟨3651917,3925079⟩,
  ⟨3651813,3924981⟩,
  ⟨3651708,3924882⟩,
  ⟨3651603,3924784⟩,
  ⟨3651499,3924686⟩,
  ⟨3651394,3924588⟩,
  ⟨3651289,3924490⟩,
  ⟨3651185,3924392⟩,
  ⟨3651080,3924294⟩,
  ⟨3650976,3924197⟩,
  ⟨3650871,3924099⟩,
  ⟨3650767,3924001⟩,
  ⟨3650662,3923903⟩,
  ⟨3650558,3923805⟩,
  ⟨3650453,3923707⟩,
  ⟨3650349,3923609⟩,
  ⟨3650244,3923511⟩,
  ⟨3650140,3923414⟩,
  ⟨3650036,3923316⟩,
  ⟨3649931,3923218⟩
]

theorem screenA101300Block04896_04928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04896 screenA101300Boundary04928 screenA101300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4896 screenA101300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04928_04960 : List CellEndpoint := [
  ⟨3649827,3923120⟩,
  ⟨3649723,3923023⟩,
  ⟨3649618,3922925⟩,
  ⟨3649514,3922827⟩,
  ⟨3649410,3922730⟩,
  ⟨3649305,3922632⟩,
  ⟨3649201,3922534⟩,
  ⟨3649097,3922437⟩,
  ⟨3648993,3922339⟩,
  ⟨3648889,3922241⟩,
  ⟨3648784,3922144⟩,
  ⟨3648680,3922046⟩,
  ⟨3648576,3921949⟩,
  ⟨3648472,3921851⟩,
  ⟨3648368,3921754⟩,
  ⟨3648264,3921656⟩,
  ⟨3648160,3921559⟩,
  ⟨3648056,3921461⟩,
  ⟨3647952,3921364⟩,
  ⟨3647848,3921266⟩,
  ⟨3647744,3921169⟩,
  ⟨3647640,3921072⟩,
  ⟨3647536,3920974⟩,
  ⟨3647432,3920877⟩,
  ⟨3647328,3920780⟩,
  ⟨3647224,3920682⟩,
  ⟨3647120,3920585⟩,
  ⟨3647016,3920488⟩,
  ⟨3646913,3920391⟩,
  ⟨3646809,3920293⟩,
  ⟨3646705,3920196⟩,
  ⟨3646601,3920099⟩
]

theorem screenA101300Block04928_04960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04928 screenA101300Boundary04960 screenA101300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4928 screenA101300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04960_04992 : List CellEndpoint := [
  ⟨3646497,3920002⟩,
  ⟨3646394,3919905⟩,
  ⟨3646290,3919807⟩,
  ⟨3646186,3919710⟩,
  ⟨3646083,3919613⟩,
  ⟨3645979,3919516⟩,
  ⟨3645875,3919419⟩,
  ⟨3645772,3919322⟩,
  ⟨3645668,3919225⟩,
  ⟨3645564,3919128⟩,
  ⟨3645461,3919031⟩,
  ⟨3645357,3918934⟩,
  ⟨3645254,3918837⟩,
  ⟨3645150,3918740⟩,
  ⟨3645047,3918643⟩,
  ⟨3644943,3918546⟩,
  ⟨3644840,3918449⟩,
  ⟨3644736,3918352⟩,
  ⟨3644633,3918255⟩,
  ⟨3644529,3918158⟩,
  ⟨3644426,3918062⟩,
  ⟨3644323,3917965⟩,
  ⟨3644219,3917868⟩,
  ⟨3644116,3917771⟩,
  ⟨3644013,3917674⟩,
  ⟨3643909,3917578⟩,
  ⟨3643806,3917481⟩,
  ⟨3643703,3917384⟩,
  ⟨3643600,3917288⟩,
  ⟨3643496,3917191⟩,
  ⟨3643393,3917094⟩,
  ⟨3643290,3916998⟩
]

theorem screenA101300Block04960_04992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04960 screenA101300Boundary04992 screenA101300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4960 screenA101300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04992_05024 : List CellEndpoint := [
  ⟨3643187,3916901⟩,
  ⟨3643084,3916804⟩,
  ⟨3642980,3916708⟩,
  ⟨3642877,3916611⟩,
  ⟨3642774,3916515⟩,
  ⟨3642671,3916418⟩,
  ⟨3642568,3916322⟩,
  ⟨3642465,3916225⟩,
  ⟨3642362,3916129⟩,
  ⟨3642259,3916032⟩,
  ⟨3642156,3915936⟩,
  ⟨3642053,3915839⟩,
  ⟨3641950,3915743⟩,
  ⟨3641847,3915646⟩,
  ⟨3641744,3915550⟩,
  ⟨3641641,3915454⟩,
  ⟨3641538,3915357⟩,
  ⟨3641435,3915261⟩,
  ⟨3641332,3915165⟩,
  ⟨3641230,3915068⟩,
  ⟨3641127,3914972⟩,
  ⟨3641024,3914876⟩,
  ⟨3640921,3914779⟩,
  ⟨3640818,3914683⟩,
  ⟨3640716,3914587⟩,
  ⟨3640613,3914491⟩,
  ⟨3640510,3914395⟩,
  ⟨3640407,3914298⟩,
  ⟨3640305,3914202⟩,
  ⟨3640202,3914106⟩,
  ⟨3640099,3914010⟩,
  ⟨3639997,3913914⟩
]

theorem screenA101300Block04992_05024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04992 screenA101300Boundary05024 screenA101300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4992 screenA101300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05024_05056 : List CellEndpoint := [
  ⟨3639894,3913818⟩,
  ⟨3639792,3913722⟩,
  ⟨3639689,3913626⟩,
  ⟨3639586,3913530⟩,
  ⟨3639484,3913434⟩,
  ⟨3639381,3913338⟩,
  ⟨3639279,3913242⟩,
  ⟨3639176,3913146⟩,
  ⟨3639074,3913050⟩,
  ⟨3638971,3912954⟩,
  ⟨3638869,3912858⟩,
  ⟨3638767,3912762⟩,
  ⟨3638664,3912666⟩,
  ⟨3638562,3912570⟩,
  ⟨3638459,3912474⟩,
  ⟨3638357,3912379⟩,
  ⟨3638255,3912283⟩,
  ⟨3638152,3912187⟩,
  ⟨3638050,3912091⟩,
  ⟨3637948,3911995⟩,
  ⟨3637846,3911900⟩,
  ⟨3637743,3911804⟩,
  ⟨3637641,3911708⟩,
  ⟨3637539,3911613⟩,
  ⟨3637437,3911517⟩,
  ⟨3637335,3911421⟩,
  ⟨3637232,3911326⟩,
  ⟨3637130,3911230⟩,
  ⟨3637028,3911134⟩,
  ⟨3636926,3911039⟩,
  ⟨3636824,3910943⟩,
  ⟨3636722,3910848⟩
]

theorem screenA101300Block05024_05056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05024 screenA101300Boundary05056 screenA101300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5024 screenA101300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05056_05088 : List CellEndpoint := [
  ⟨3636620,3910752⟩,
  ⟨3636518,3910657⟩,
  ⟨3636416,3910561⟩,
  ⟨3636314,3910466⟩,
  ⟨3636212,3910370⟩,
  ⟨3636110,3910275⟩,
  ⟨3636008,3910179⟩,
  ⟨3635906,3910084⟩,
  ⟨3635804,3909988⟩,
  ⟨3635702,3909893⟩,
  ⟨3635600,3909798⟩,
  ⟨3635498,3909702⟩,
  ⟨3635397,3909607⟩,
  ⟨3635295,3909512⟩,
  ⟨3635193,3909416⟩,
  ⟨3635091,3909321⟩,
  ⟨3634989,3909226⟩,
  ⟨3634888,3909130⟩,
  ⟨3634786,3909035⟩,
  ⟨3634684,3908940⟩,
  ⟨3634583,3908845⟩,
  ⟨3634481,3908750⟩,
  ⟨3634379,3908654⟩,
  ⟨3634278,3908559⟩,
  ⟨3634176,3908464⟩,
  ⟨3634074,3908369⟩,
  ⟨3633973,3908274⟩,
  ⟨3633871,3908179⟩,
  ⟨3633770,3908084⟩,
  ⟨3633668,3907989⟩,
  ⟨3633566,3907894⟩,
  ⟨3633465,3907799⟩
]

theorem screenA101300Block05056_05088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05056 screenA101300Boundary05088 screenA101300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5056 screenA101300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05088_05120 : List CellEndpoint := [
  ⟨3633363,3907704⟩,
  ⟨3633262,3907609⟩,
  ⟨3633161,3907514⟩,
  ⟨3633059,3907419⟩,
  ⟨3632958,3907324⟩,
  ⟨3632856,3907229⟩,
  ⟨3632755,3907134⟩,
  ⟨3632653,3907039⟩,
  ⟨3632552,3906944⟩,
  ⟨3632451,3906849⟩,
  ⟨3632349,3906754⟩,
  ⟨3632248,3906660⟩,
  ⟨3632147,3906565⟩,
  ⟨3632046,3906470⟩,
  ⟨3631944,3906375⟩,
  ⟨3631843,3906280⟩,
  ⟨3631742,3906186⟩,
  ⟨3631641,3906091⟩,
  ⟨3631540,3905996⟩,
  ⟨3631438,3905901⟩,
  ⟨3631337,3905807⟩,
  ⟨3631236,3905712⟩,
  ⟨3631135,3905618⟩,
  ⟨3631034,3905523⟩,
  ⟨3630933,3905428⟩,
  ⟨3630832,3905334⟩,
  ⟨3630731,3905239⟩,
  ⟨3630630,3905145⟩,
  ⟨3630529,3905050⟩,
  ⟨3630428,3904955⟩,
  ⟨3630327,3904861⟩,
  ⟨3630226,3904766⟩
]

theorem screenA101300Block05088_05120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05088 screenA101300Boundary05120 screenA101300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5088 screenA101300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04608_04672 : List CellEndpoint := screenA101300Rows04608_04640++screenA101300Rows04640_04672
theorem screenA101300Block04608_04672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04608 screenA101300Boundary04672 screenA101300Rows04608_04672 :=
  screenA101300Block04608_04640.append screenA101300Block04640_04672

def screenA101300Rows04672_04736 : List CellEndpoint := screenA101300Rows04672_04704++screenA101300Rows04704_04736
theorem screenA101300Block04672_04736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04672 screenA101300Boundary04736 screenA101300Rows04672_04736 :=
  screenA101300Block04672_04704.append screenA101300Block04704_04736

def screenA101300Rows04608_04736 : List CellEndpoint := screenA101300Rows04608_04672++screenA101300Rows04672_04736
theorem screenA101300Block04608_04736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04608 screenA101300Boundary04736 screenA101300Rows04608_04736 :=
  screenA101300Block04608_04672.append screenA101300Block04672_04736

def screenA101300Rows04736_04800 : List CellEndpoint := screenA101300Rows04736_04768++screenA101300Rows04768_04800
theorem screenA101300Block04736_04800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04736 screenA101300Boundary04800 screenA101300Rows04736_04800 :=
  screenA101300Block04736_04768.append screenA101300Block04768_04800

def screenA101300Rows04800_04864 : List CellEndpoint := screenA101300Rows04800_04832++screenA101300Rows04832_04864
theorem screenA101300Block04800_04864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04800 screenA101300Boundary04864 screenA101300Rows04800_04864 :=
  screenA101300Block04800_04832.append screenA101300Block04832_04864

def screenA101300Rows04736_04864 : List CellEndpoint := screenA101300Rows04736_04800++screenA101300Rows04800_04864
theorem screenA101300Block04736_04864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04736 screenA101300Boundary04864 screenA101300Rows04736_04864 :=
  screenA101300Block04736_04800.append screenA101300Block04800_04864

def screenA101300Rows04608_04864 : List CellEndpoint := screenA101300Rows04608_04736++screenA101300Rows04736_04864
theorem screenA101300Block04608_04864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04608 screenA101300Boundary04864 screenA101300Rows04608_04864 :=
  screenA101300Block04608_04736.append screenA101300Block04736_04864

def screenA101300Rows04864_04928 : List CellEndpoint := screenA101300Rows04864_04896++screenA101300Rows04896_04928
theorem screenA101300Block04864_04928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04864 screenA101300Boundary04928 screenA101300Rows04864_04928 :=
  screenA101300Block04864_04896.append screenA101300Block04896_04928

def screenA101300Rows04928_04992 : List CellEndpoint := screenA101300Rows04928_04960++screenA101300Rows04960_04992
theorem screenA101300Block04928_04992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04928 screenA101300Boundary04992 screenA101300Rows04928_04992 :=
  screenA101300Block04928_04960.append screenA101300Block04960_04992

def screenA101300Rows04864_04992 : List CellEndpoint := screenA101300Rows04864_04928++screenA101300Rows04928_04992
theorem screenA101300Block04864_04992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04864 screenA101300Boundary04992 screenA101300Rows04864_04992 :=
  screenA101300Block04864_04928.append screenA101300Block04928_04992

def screenA101300Rows04992_05056 : List CellEndpoint := screenA101300Rows04992_05024++screenA101300Rows05024_05056
theorem screenA101300Block04992_05056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04992 screenA101300Boundary05056 screenA101300Rows04992_05056 :=
  screenA101300Block04992_05024.append screenA101300Block05024_05056

def screenA101300Rows05056_05120 : List CellEndpoint := screenA101300Rows05056_05088++screenA101300Rows05088_05120
theorem screenA101300Block05056_05120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05056 screenA101300Boundary05120 screenA101300Rows05056_05120 :=
  screenA101300Block05056_05088.append screenA101300Block05088_05120

def screenA101300Rows04992_05120 : List CellEndpoint := screenA101300Rows04992_05056++screenA101300Rows05056_05120
theorem screenA101300Block04992_05120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04992 screenA101300Boundary05120 screenA101300Rows04992_05120 :=
  screenA101300Block04992_05056.append screenA101300Block05056_05120

def screenA101300Rows04864_05120 : List CellEndpoint := screenA101300Rows04864_04992++screenA101300Rows04992_05120
theorem screenA101300Block04864_05120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04864 screenA101300Boundary05120 screenA101300Rows04864_05120 :=
  screenA101300Block04864_04992.append screenA101300Block04992_05120

def screenA101300Rows04608_05120 : List CellEndpoint := screenA101300Rows04608_04864++screenA101300Rows04864_05120
theorem screenA101300Block04608_05120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04608 screenA101300Boundary05120 screenA101300Rows04608_05120 :=
  screenA101300Block04608_04864.append screenA101300Block04864_05120

end V8.RealModel.ScreenGrid
