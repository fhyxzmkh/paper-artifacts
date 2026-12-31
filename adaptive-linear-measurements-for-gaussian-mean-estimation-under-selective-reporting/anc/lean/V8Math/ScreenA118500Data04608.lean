import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows04608_04640 : List CellEndpoint := [
  ⟨3724741,3993388⟩,
  ⟨3724631,3993285⟩,
  ⟨3724522,3993182⟩,
  ⟨3724412,3993079⟩,
  ⟨3724303,3992976⟩,
  ⟨3724193,3992874⟩,
  ⟨3724084,3992771⟩,
  ⟨3723975,3992668⟩,
  ⟨3723865,3992565⟩,
  ⟨3723756,3992463⟩,
  ⟨3723647,3992360⟩,
  ⟨3723537,3992257⟩,
  ⟨3723428,3992155⟩,
  ⟨3723319,3992052⟩,
  ⟨3723210,3991950⟩,
  ⟨3723100,3991847⟩,
  ⟨3722991,3991744⟩,
  ⟨3722882,3991642⟩,
  ⟨3722773,3991539⟩,
  ⟨3722664,3991437⟩,
  ⟨3722555,3991334⟩,
  ⟨3722446,3991232⟩,
  ⟨3722337,3991129⟩,
  ⟨3722227,3991027⟩,
  ⟨3722118,3990925⟩,
  ⟨3722009,3990822⟩,
  ⟨3721900,3990720⟩,
  ⟨3721792,3990618⟩,
  ⟨3721683,3990515⟩,
  ⟨3721574,3990413⟩,
  ⟨3721465,3990311⟩,
  ⟨3721356,3990208⟩
]

theorem screenA118500Block04608_04640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04608 screenA118500Boundary04640 screenA118500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4608 screenA118500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04640_04672 : List CellEndpoint := [
  ⟨3721247,3990106⟩,
  ⟨3721138,3990004⟩,
  ⟨3721029,3989902⟩,
  ⟨3720921,3989800⟩,
  ⟨3720812,3989697⟩,
  ⟨3720703,3989595⟩,
  ⟨3720594,3989493⟩,
  ⟨3720486,3989391⟩,
  ⟨3720377,3989289⟩,
  ⟨3720268,3989187⟩,
  ⟨3720159,3989085⟩,
  ⟨3720051,3988983⟩,
  ⟨3719942,3988881⟩,
  ⟨3719834,3988779⟩,
  ⟨3719725,3988677⟩,
  ⟨3719617,3988575⟩,
  ⟨3719508,3988473⟩,
  ⟨3719399,3988371⟩,
  ⟨3719291,3988269⟩,
  ⟨3719182,3988167⟩,
  ⟨3719074,3988065⟩,
  ⟨3718966,3987964⟩,
  ⟨3718857,3987862⟩,
  ⟨3718749,3987760⟩,
  ⟨3718640,3987658⟩,
  ⟨3718532,3987556⟩,
  ⟨3718424,3987455⟩,
  ⟨3718315,3987353⟩,
  ⟨3718207,3987251⟩,
  ⟨3718099,3987150⟩,
  ⟨3717991,3987048⟩,
  ⟨3717882,3986946⟩
]

theorem screenA118500Block04640_04672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04640 screenA118500Boundary04672 screenA118500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4640 screenA118500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04672_04704 : List CellEndpoint := [
  ⟨3717774,3986845⟩,
  ⟨3717666,3986743⟩,
  ⟨3717558,3986642⟩,
  ⟨3717450,3986540⟩,
  ⟨3717342,3986438⟩,
  ⟨3717233,3986337⟩,
  ⟨3717125,3986235⟩,
  ⟨3717017,3986134⟩,
  ⟨3716909,3986032⟩,
  ⟨3716801,3985931⟩,
  ⟨3716693,3985830⟩,
  ⟨3716585,3985728⟩,
  ⟨3716477,3985627⟩,
  ⟨3716369,3985525⟩,
  ⟨3716261,3985424⟩,
  ⟨3716154,3985323⟩,
  ⟨3716046,3985221⟩,
  ⟨3715938,3985120⟩,
  ⟨3715830,3985019⟩,
  ⟨3715722,3984918⟩,
  ⟨3715614,3984816⟩,
  ⟨3715507,3984715⟩,
  ⟨3715399,3984614⟩,
  ⟨3715291,3984513⟩,
  ⟨3715183,3984412⟩,
  ⟨3715076,3984311⟩,
  ⟨3714968,3984209⟩,
  ⟨3714860,3984108⟩,
  ⟨3714753,3984007⟩,
  ⟨3714645,3983906⟩,
  ⟨3714537,3983805⟩,
  ⟨3714430,3983704⟩
]

theorem screenA118500Block04672_04704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04672 screenA118500Boundary04704 screenA118500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4672 screenA118500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04704_04736 : List CellEndpoint := [
  ⟨3714322,3983603⟩,
  ⟨3714215,3983502⟩,
  ⟨3714107,3983401⟩,
  ⟨3714000,3983300⟩,
  ⟨3713892,3983199⟩,
  ⟨3713785,3983098⟩,
  ⟨3713677,3982998⟩,
  ⟨3713570,3982897⟩,
  ⟨3713462,3982796⟩,
  ⟨3713355,3982695⟩,
  ⟨3713248,3982594⟩,
  ⟨3713140,3982493⟩,
  ⟨3713033,3982393⟩,
  ⟨3712926,3982292⟩,
  ⟨3712818,3982191⟩,
  ⟨3712711,3982090⟩,
  ⟨3712604,3981990⟩,
  ⟨3712497,3981889⟩,
  ⟨3712390,3981788⟩,
  ⟨3712282,3981688⟩,
  ⟨3712175,3981587⟩,
  ⟨3712068,3981487⟩,
  ⟨3711961,3981386⟩,
  ⟨3711854,3981285⟩,
  ⟨3711747,3981185⟩,
  ⟨3711640,3981084⟩,
  ⟨3711533,3980984⟩,
  ⟨3711426,3980883⟩,
  ⟨3711319,3980783⟩,
  ⟨3711212,3980682⟩,
  ⟨3711105,3980582⟩,
  ⟨3710998,3980482⟩
]

theorem screenA118500Block04704_04736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04704 screenA118500Boundary04736 screenA118500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4704 screenA118500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04736_04768 : List CellEndpoint := [
  ⟨3710891,3980381⟩,
  ⟨3710784,3980281⟩,
  ⟨3710677,3980180⟩,
  ⟨3710570,3980080⟩,
  ⟨3710463,3979980⟩,
  ⟨3710356,3979880⟩,
  ⟨3710250,3979779⟩,
  ⟨3710143,3979679⟩,
  ⟨3710036,3979579⟩,
  ⟨3709929,3979479⟩,
  ⟨3709823,3979378⟩,
  ⟨3709716,3979278⟩,
  ⟨3709609,3979178⟩,
  ⟨3709502,3979078⟩,
  ⟨3709396,3978978⟩,
  ⟨3709289,3978878⟩,
  ⟨3709183,3978778⟩,
  ⟨3709076,3978677⟩,
  ⟨3708969,3978577⟩,
  ⟨3708863,3978477⟩,
  ⟨3708756,3978377⟩,
  ⟨3708650,3978277⟩,
  ⟨3708543,3978177⟩,
  ⟨3708437,3978077⟩,
  ⟨3708330,3977977⟩,
  ⟨3708224,3977878⟩,
  ⟨3708118,3977778⟩,
  ⟨3708011,3977678⟩,
  ⟨3707905,3977578⟩,
  ⟨3707798,3977478⟩,
  ⟨3707692,3977378⟩,
  ⟨3707586,3977278⟩
]

theorem screenA118500Block04736_04768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04736 screenA118500Boundary04768 screenA118500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4736 screenA118500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04768_04800 : List CellEndpoint := [
  ⟨3707479,3977179⟩,
  ⟨3707373,3977079⟩,
  ⟨3707267,3976979⟩,
  ⟨3707161,3976879⟩,
  ⟨3707054,3976780⟩,
  ⟨3706948,3976680⟩,
  ⟨3706842,3976580⟩,
  ⟨3706736,3976481⟩,
  ⟨3706630,3976381⟩,
  ⟨3706524,3976281⟩,
  ⟨3706418,3976182⟩,
  ⟨3706311,3976082⟩,
  ⟨3706205,3975983⟩,
  ⟨3706099,3975883⟩,
  ⟨3705993,3975784⟩,
  ⟨3705887,3975684⟩,
  ⟨3705781,3975585⟩,
  ⟨3705675,3975485⟩,
  ⟨3705569,3975386⟩,
  ⟨3705463,3975286⟩,
  ⟨3705358,3975187⟩,
  ⟨3705252,3975087⟩,
  ⟨3705146,3974988⟩,
  ⟨3705040,3974889⟩,
  ⟨3704934,3974789⟩,
  ⟨3704828,3974690⟩,
  ⟨3704722,3974591⟩,
  ⟨3704617,3974491⟩,
  ⟨3704511,3974392⟩,
  ⟨3704405,3974293⟩,
  ⟨3704300,3974194⟩,
  ⟨3704194,3974094⟩
]

theorem screenA118500Block04768_04800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04768 screenA118500Boundary04800 screenA118500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4768 screenA118500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04800_04832 : List CellEndpoint := [
  ⟨3704088,3973995⟩,
  ⟨3703982,3973896⟩,
  ⟨3703877,3973797⟩,
  ⟨3703771,3973698⟩,
  ⟨3703666,3973599⟩,
  ⟨3703560,3973499⟩,
  ⟨3703454,3973400⟩,
  ⟨3703349,3973301⟩,
  ⟨3703243,3973202⟩,
  ⟨3703138,3973103⟩,
  ⟨3703032,3973004⟩,
  ⟨3702927,3972905⟩,
  ⟨3702822,3972806⟩,
  ⟨3702716,3972707⟩,
  ⟨3702611,3972608⟩,
  ⟨3702505,3972509⟩,
  ⟨3702400,3972411⟩,
  ⟨3702295,3972312⟩,
  ⟨3702189,3972213⟩,
  ⟨3702084,3972114⟩,
  ⟨3701979,3972015⟩,
  ⟨3701873,3971916⟩,
  ⟨3701768,3971817⟩,
  ⟨3701663,3971719⟩,
  ⟨3701558,3971620⟩,
  ⟨3701452,3971521⟩,
  ⟨3701347,3971423⟩,
  ⟨3701242,3971324⟩,
  ⟨3701137,3971225⟩,
  ⟨3701032,3971126⟩,
  ⟨3700927,3971028⟩,
  ⟨3700822,3970929⟩
]

theorem screenA118500Block04800_04832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04800 screenA118500Boundary04832 screenA118500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4800 screenA118500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04832_04864 : List CellEndpoint := [
  ⟨3700717,3970831⟩,
  ⟨3700612,3970732⟩,
  ⟨3700507,3970633⟩,
  ⟨3700401,3970535⟩,
  ⟨3700297,3970436⟩,
  ⟨3700192,3970338⟩,
  ⟨3700087,3970239⟩,
  ⟨3699982,3970141⟩,
  ⟨3699877,3970042⟩,
  ⟨3699772,3969944⟩,
  ⟨3699667,3969845⟩,
  ⟨3699562,3969747⟩,
  ⟨3699457,3969649⟩,
  ⟨3699352,3969550⟩,
  ⟨3699248,3969452⟩,
  ⟨3699143,3969354⟩,
  ⟨3699038,3969255⟩,
  ⟨3698933,3969157⟩,
  ⟨3698829,3969059⟩,
  ⟨3698724,3968960⟩,
  ⟨3698619,3968862⟩,
  ⟨3698515,3968764⟩,
  ⟨3698410,3968666⟩,
  ⟨3698305,3968568⟩,
  ⟨3698201,3968469⟩,
  ⟨3698096,3968371⟩,
  ⟨3697991,3968273⟩,
  ⟨3697887,3968175⟩,
  ⟨3697782,3968077⟩,
  ⟨3697678,3967979⟩,
  ⟨3697573,3967881⟩,
  ⟨3697469,3967783⟩
]

theorem screenA118500Block04832_04864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04832 screenA118500Boundary04864 screenA118500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4832 screenA118500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04864_04896 : List CellEndpoint := [
  ⟨3697364,3967685⟩,
  ⟨3697260,3967587⟩,
  ⟨3697156,3967489⟩,
  ⟨3697051,3967391⟩,
  ⟨3696947,3967293⟩,
  ⟨3696842,3967195⟩,
  ⟨3696738,3967097⟩,
  ⟨3696634,3966999⟩,
  ⟨3696529,3966901⟩,
  ⟨3696425,3966803⟩,
  ⟨3696321,3966705⟩,
  ⟨3696217,3966607⟩,
  ⟨3696112,3966510⟩,
  ⟨3696008,3966412⟩,
  ⟨3695904,3966314⟩,
  ⟨3695800,3966216⟩,
  ⟨3695696,3966119⟩,
  ⟨3695591,3966021⟩,
  ⟨3695487,3965923⟩,
  ⟨3695383,3965825⟩,
  ⟨3695279,3965728⟩,
  ⟨3695175,3965630⟩,
  ⟨3695071,3965532⟩,
  ⟨3694967,3965435⟩,
  ⟨3694863,3965337⟩,
  ⟨3694759,3965240⟩,
  ⟨3694655,3965142⟩,
  ⟨3694551,3965045⟩,
  ⟨3694447,3964947⟩,
  ⟨3694343,3964850⟩,
  ⟨3694239,3964752⟩,
  ⟨3694135,3964655⟩
]

theorem screenA118500Block04864_04896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04864 screenA118500Boundary04896 screenA118500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4864 screenA118500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04896_04928 : List CellEndpoint := [
  ⟨3694032,3964557⟩,
  ⟨3693928,3964460⟩,
  ⟨3693824,3964362⟩,
  ⟨3693720,3964265⟩,
  ⟨3693616,3964167⟩,
  ⟨3693512,3964070⟩,
  ⟨3693409,3963973⟩,
  ⟨3693305,3963875⟩,
  ⟨3693201,3963778⟩,
  ⟨3693098,3963681⟩,
  ⟨3692994,3963583⟩,
  ⟨3692890,3963486⟩,
  ⟨3692787,3963389⟩,
  ⟨3692683,3963292⟩,
  ⟨3692579,3963195⟩,
  ⟨3692476,3963097⟩,
  ⟨3692372,3963000⟩,
  ⟨3692269,3962903⟩,
  ⟨3692165,3962806⟩,
  ⟨3692062,3962709⟩,
  ⟨3691958,3962612⟩,
  ⟨3691855,3962515⟩,
  ⟨3691751,3962417⟩,
  ⟨3691648,3962320⟩,
  ⟨3691544,3962223⟩,
  ⟨3691441,3962126⟩,
  ⟨3691338,3962029⟩,
  ⟨3691234,3961932⟩,
  ⟨3691131,3961835⟩,
  ⟨3691027,3961738⟩,
  ⟨3690924,3961642⟩,
  ⟨3690821,3961545⟩
]

theorem screenA118500Block04896_04928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04896 screenA118500Boundary04928 screenA118500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4896 screenA118500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04928_04960 : List CellEndpoint := [
  ⟨3690718,3961448⟩,
  ⟨3690614,3961351⟩,
  ⟨3690511,3961254⟩,
  ⟨3690408,3961157⟩,
  ⟨3690305,3961060⟩,
  ⟨3690202,3960963⟩,
  ⟨3690098,3960867⟩,
  ⟨3689995,3960770⟩,
  ⟨3689892,3960673⟩,
  ⟨3689789,3960576⟩,
  ⟨3689686,3960480⟩,
  ⟨3689583,3960383⟩,
  ⟨3689480,3960286⟩,
  ⟨3689377,3960190⟩,
  ⟨3689274,3960093⟩,
  ⟨3689171,3959996⟩,
  ⟨3689068,3959900⟩,
  ⟨3688965,3959803⟩,
  ⟨3688862,3959707⟩,
  ⟨3688759,3959610⟩,
  ⟨3688656,3959513⟩,
  ⟨3688553,3959417⟩,
  ⟨3688450,3959320⟩,
  ⟨3688347,3959224⟩,
  ⟨3688244,3959127⟩,
  ⟨3688142,3959031⟩,
  ⟨3688039,3958935⟩,
  ⟨3687936,3958838⟩,
  ⟨3687833,3958742⟩,
  ⟨3687731,3958645⟩,
  ⟨3687628,3958549⟩,
  ⟨3687525,3958453⟩
]

theorem screenA118500Block04928_04960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04928 screenA118500Boundary04960 screenA118500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4928 screenA118500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04960_04992 : List CellEndpoint := [
  ⟨3687422,3958356⟩,
  ⟨3687320,3958260⟩,
  ⟨3687217,3958164⟩,
  ⟨3687114,3958067⟩,
  ⟨3687012,3957971⟩,
  ⟨3686909,3957875⟩,
  ⟨3686807,3957779⟩,
  ⟨3686704,3957682⟩,
  ⟨3686601,3957586⟩,
  ⟨3686499,3957490⟩,
  ⟨3686396,3957394⟩,
  ⟨3686294,3957298⟩,
  ⟨3686191,3957202⟩,
  ⟨3686089,3957105⟩,
  ⟨3685987,3957009⟩,
  ⟨3685884,3956913⟩,
  ⟨3685782,3956817⟩,
  ⟨3685679,3956721⟩,
  ⟨3685577,3956625⟩,
  ⟨3685475,3956529⟩,
  ⟨3685372,3956433⟩,
  ⟨3685270,3956337⟩,
  ⟨3685168,3956241⟩,
  ⟨3685065,3956145⟩,
  ⟨3684963,3956049⟩,
  ⟨3684861,3955953⟩,
  ⟨3684759,3955858⟩,
  ⟨3684656,3955762⟩,
  ⟨3684554,3955666⟩,
  ⟨3684452,3955570⟩,
  ⟨3684350,3955474⟩,
  ⟨3684248,3955378⟩
]

theorem screenA118500Block04960_04992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04960 screenA118500Boundary04992 screenA118500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4960 screenA118500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04992_05024 : List CellEndpoint := [
  ⟨3684146,3955283⟩,
  ⟨3684044,3955187⟩,
  ⟨3683941,3955091⟩,
  ⟨3683839,3954995⟩,
  ⟨3683737,3954900⟩,
  ⟨3683635,3954804⟩,
  ⟨3683533,3954708⟩,
  ⟨3683431,3954613⟩,
  ⟨3683329,3954517⟩,
  ⟨3683227,3954421⟩,
  ⟨3683125,3954326⟩,
  ⟨3683024,3954230⟩,
  ⟨3682922,3954134⟩,
  ⟨3682820,3954039⟩,
  ⟨3682718,3953943⟩,
  ⟨3682616,3953848⟩,
  ⟨3682514,3953752⟩,
  ⟨3682412,3953657⟩,
  ⟨3682311,3953561⟩,
  ⟨3682209,3953466⟩,
  ⟨3682107,3953370⟩,
  ⟨3682005,3953275⟩,
  ⟨3681904,3953180⟩,
  ⟨3681802,3953084⟩,
  ⟨3681700,3952989⟩,
  ⟨3681599,3952893⟩,
  ⟨3681497,3952798⟩,
  ⟨3681395,3952703⟩,
  ⟨3681294,3952607⟩,
  ⟨3681192,3952512⟩,
  ⟨3681090,3952417⟩,
  ⟨3680989,3952322⟩
]

theorem screenA118500Block04992_05024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04992 screenA118500Boundary05024 screenA118500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4992 screenA118500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05024_05056 : List CellEndpoint := [
  ⟨3680887,3952226⟩,
  ⟨3680786,3952131⟩,
  ⟨3680684,3952036⟩,
  ⟨3680583,3951941⟩,
  ⟨3680481,3951846⟩,
  ⟨3680380,3951750⟩,
  ⟨3680278,3951655⟩,
  ⟨3680177,3951560⟩,
  ⟨3680076,3951465⟩,
  ⟨3679974,3951370⟩,
  ⟨3679873,3951275⟩,
  ⟨3679771,3951180⟩,
  ⟨3679670,3951085⟩,
  ⟨3679569,3950990⟩,
  ⟨3679467,3950895⟩,
  ⟨3679366,3950800⟩,
  ⟨3679265,3950705⟩,
  ⟨3679164,3950610⟩,
  ⟨3679062,3950515⟩,
  ⟨3678961,3950420⟩,
  ⟨3678860,3950325⟩,
  ⟨3678759,3950230⟩,
  ⟨3678658,3950135⟩,
  ⟨3678556,3950040⟩,
  ⟨3678455,3949946⟩,
  ⟨3678354,3949851⟩,
  ⟨3678253,3949756⟩,
  ⟨3678152,3949661⟩,
  ⟨3678051,3949566⟩,
  ⟨3677950,3949472⟩,
  ⟨3677849,3949377⟩,
  ⟨3677748,3949282⟩
]

theorem screenA118500Block05024_05056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05024 screenA118500Boundary05056 screenA118500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5024 screenA118500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05056_05088 : List CellEndpoint := [
  ⟨3677647,3949187⟩,
  ⟨3677546,3949093⟩,
  ⟨3677445,3948998⟩,
  ⟨3677344,3948903⟩,
  ⟨3677243,3948809⟩,
  ⟨3677142,3948714⟩,
  ⟨3677041,3948620⟩,
  ⟨3676940,3948525⟩,
  ⟨3676840,3948430⟩,
  ⟨3676739,3948336⟩,
  ⟨3676638,3948241⟩,
  ⟨3676537,3948147⟩,
  ⟨3676436,3948052⟩,
  ⟨3676336,3947958⟩,
  ⟨3676235,3947863⟩,
  ⟨3676134,3947769⟩,
  ⟨3676033,3947674⟩,
  ⟨3675933,3947580⟩,
  ⟨3675832,3947486⟩,
  ⟨3675731,3947391⟩,
  ⟨3675631,3947297⟩,
  ⟨3675530,3947202⟩,
  ⟨3675429,3947108⟩,
  ⟨3675329,3947014⟩,
  ⟨3675228,3946920⟩,
  ⟨3675128,3946825⟩,
  ⟨3675027,3946731⟩,
  ⟨3674927,3946637⟩,
  ⟨3674826,3946542⟩,
  ⟨3674726,3946448⟩,
  ⟨3674625,3946354⟩,
  ⟨3674525,3946260⟩
]

theorem screenA118500Block05056_05088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05056 screenA118500Boundary05088 screenA118500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5056 screenA118500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05088_05120 : List CellEndpoint := [
  ⟨3674424,3946166⟩,
  ⟨3674324,3946072⟩,
  ⟨3674224,3945977⟩,
  ⟨3674123,3945883⟩,
  ⟨3674023,3945789⟩,
  ⟨3673922,3945695⟩,
  ⟨3673822,3945601⟩,
  ⟨3673722,3945507⟩,
  ⟨3673621,3945413⟩,
  ⟨3673521,3945319⟩,
  ⟨3673421,3945225⟩,
  ⟨3673321,3945131⟩,
  ⟨3673220,3945037⟩,
  ⟨3673120,3944943⟩,
  ⟨3673020,3944849⟩,
  ⟨3672920,3944755⟩,
  ⟨3672820,3944661⟩,
  ⟨3672720,3944567⟩,
  ⟨3672619,3944473⟩,
  ⟨3672519,3944379⟩,
  ⟨3672419,3944286⟩,
  ⟨3672319,3944192⟩,
  ⟨3672219,3944098⟩,
  ⟨3672119,3944004⟩,
  ⟨3672019,3943910⟩,
  ⟨3671919,3943817⟩,
  ⟨3671819,3943723⟩,
  ⟨3671719,3943629⟩,
  ⟨3671619,3943535⟩,
  ⟨3671519,3943442⟩,
  ⟨3671419,3943348⟩,
  ⟨3671319,3943254⟩
]

theorem screenA118500Block05088_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05088 screenA118500Boundary05120 screenA118500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5088 screenA118500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04608_04672 : List CellEndpoint := screenA118500Rows04608_04640++screenA118500Rows04640_04672
theorem screenA118500Block04608_04672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04608 screenA118500Boundary04672 screenA118500Rows04608_04672 :=
  screenA118500Block04608_04640.append screenA118500Block04640_04672

def screenA118500Rows04672_04736 : List CellEndpoint := screenA118500Rows04672_04704++screenA118500Rows04704_04736
theorem screenA118500Block04672_04736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04672 screenA118500Boundary04736 screenA118500Rows04672_04736 :=
  screenA118500Block04672_04704.append screenA118500Block04704_04736

def screenA118500Rows04608_04736 : List CellEndpoint := screenA118500Rows04608_04672++screenA118500Rows04672_04736
theorem screenA118500Block04608_04736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04608 screenA118500Boundary04736 screenA118500Rows04608_04736 :=
  screenA118500Block04608_04672.append screenA118500Block04672_04736

def screenA118500Rows04736_04800 : List CellEndpoint := screenA118500Rows04736_04768++screenA118500Rows04768_04800
theorem screenA118500Block04736_04800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04736 screenA118500Boundary04800 screenA118500Rows04736_04800 :=
  screenA118500Block04736_04768.append screenA118500Block04768_04800

def screenA118500Rows04800_04864 : List CellEndpoint := screenA118500Rows04800_04832++screenA118500Rows04832_04864
theorem screenA118500Block04800_04864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04800 screenA118500Boundary04864 screenA118500Rows04800_04864 :=
  screenA118500Block04800_04832.append screenA118500Block04832_04864

def screenA118500Rows04736_04864 : List CellEndpoint := screenA118500Rows04736_04800++screenA118500Rows04800_04864
theorem screenA118500Block04736_04864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04736 screenA118500Boundary04864 screenA118500Rows04736_04864 :=
  screenA118500Block04736_04800.append screenA118500Block04800_04864

def screenA118500Rows04608_04864 : List CellEndpoint := screenA118500Rows04608_04736++screenA118500Rows04736_04864
theorem screenA118500Block04608_04864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04608 screenA118500Boundary04864 screenA118500Rows04608_04864 :=
  screenA118500Block04608_04736.append screenA118500Block04736_04864

def screenA118500Rows04864_04928 : List CellEndpoint := screenA118500Rows04864_04896++screenA118500Rows04896_04928
theorem screenA118500Block04864_04928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04864 screenA118500Boundary04928 screenA118500Rows04864_04928 :=
  screenA118500Block04864_04896.append screenA118500Block04896_04928

def screenA118500Rows04928_04992 : List CellEndpoint := screenA118500Rows04928_04960++screenA118500Rows04960_04992
theorem screenA118500Block04928_04992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04928 screenA118500Boundary04992 screenA118500Rows04928_04992 :=
  screenA118500Block04928_04960.append screenA118500Block04960_04992

def screenA118500Rows04864_04992 : List CellEndpoint := screenA118500Rows04864_04928++screenA118500Rows04928_04992
theorem screenA118500Block04864_04992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04864 screenA118500Boundary04992 screenA118500Rows04864_04992 :=
  screenA118500Block04864_04928.append screenA118500Block04928_04992

def screenA118500Rows04992_05056 : List CellEndpoint := screenA118500Rows04992_05024++screenA118500Rows05024_05056
theorem screenA118500Block04992_05056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04992 screenA118500Boundary05056 screenA118500Rows04992_05056 :=
  screenA118500Block04992_05024.append screenA118500Block05024_05056

def screenA118500Rows05056_05120 : List CellEndpoint := screenA118500Rows05056_05088++screenA118500Rows05088_05120
theorem screenA118500Block05056_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05056 screenA118500Boundary05120 screenA118500Rows05056_05120 :=
  screenA118500Block05056_05088.append screenA118500Block05088_05120

def screenA118500Rows04992_05120 : List CellEndpoint := screenA118500Rows04992_05056++screenA118500Rows05056_05120
theorem screenA118500Block04992_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04992 screenA118500Boundary05120 screenA118500Rows04992_05120 :=
  screenA118500Block04992_05056.append screenA118500Block05056_05120

def screenA118500Rows04864_05120 : List CellEndpoint := screenA118500Rows04864_04992++screenA118500Rows04992_05120
theorem screenA118500Block04864_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04864 screenA118500Boundary05120 screenA118500Rows04864_05120 :=
  screenA118500Block04864_04992.append screenA118500Block04992_05120

def screenA118500Rows04608_05120 : List CellEndpoint := screenA118500Rows04608_04864++screenA118500Rows04864_05120
theorem screenA118500Block04608_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04608 screenA118500Boundary05120 screenA118500Rows04608_05120 :=
  screenA118500Block04608_04864.append screenA118500Block04864_05120

end V8.RealModel.ScreenGrid
