import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows04608_04640 : List CellEndpoint := [
  ⟨3787334,4052260⟩,
  ⟨3787227,4052158⟩,
  ⟨3787119,4052057⟩,
  ⟨3787011,4051955⟩,
  ⟨3786903,4051854⟩,
  ⟨3786795,4051752⟩,
  ⟨3786687,4051651⟩,
  ⟨3786580,4051550⟩,
  ⟨3786472,4051448⟩,
  ⟨3786364,4051347⟩,
  ⟨3786256,4051246⟩,
  ⟨3786149,4051144⟩,
  ⟨3786041,4051043⟩,
  ⟨3785933,4050942⟩,
  ⟨3785826,4050840⟩,
  ⟨3785718,4050739⟩,
  ⟨3785610,4050638⟩,
  ⟨3785503,4050537⟩,
  ⟨3785395,4050436⟩,
  ⟨3785288,4050334⟩,
  ⟨3785180,4050233⟩,
  ⟨3785073,4050132⟩,
  ⟨3784965,4050031⟩,
  ⟨3784858,4049930⟩,
  ⟨3784750,4049829⟩,
  ⟨3784643,4049728⟩,
  ⟨3784535,4049627⟩,
  ⟨3784428,4049526⟩,
  ⟨3784321,4049425⟩,
  ⟨3784213,4049324⟩,
  ⟨3784106,4049223⟩,
  ⟨3783999,4049122⟩
]

theorem screenA148300Block04608_04640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04608 screenA148300Boundary04640 screenA148300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4608 screenA148300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04640_04672 : List CellEndpoint := [
  ⟨3783891,4049021⟩,
  ⟨3783784,4048920⟩,
  ⟨3783677,4048819⟩,
  ⟨3783570,4048719⟩,
  ⟨3783462,4048618⟩,
  ⟨3783355,4048517⟩,
  ⟨3783248,4048416⟩,
  ⟨3783141,4048315⟩,
  ⟨3783034,4048215⟩,
  ⟨3782927,4048114⟩,
  ⟨3782820,4048013⟩,
  ⟨3782713,4047913⟩,
  ⟨3782606,4047812⟩,
  ⟨3782499,4047711⟩,
  ⟨3782392,4047611⟩,
  ⟨3782285,4047510⟩,
  ⟨3782178,4047409⟩,
  ⟨3782071,4047309⟩,
  ⟨3781964,4047208⟩,
  ⟨3781857,4047108⟩,
  ⟨3781750,4047007⟩,
  ⟨3781643,4046907⟩,
  ⟨3781536,4046806⟩,
  ⟨3781430,4046706⟩,
  ⟨3781323,4046605⟩,
  ⟨3781216,4046505⟩,
  ⟨3781109,4046405⟩,
  ⟨3781003,4046304⟩,
  ⟨3780896,4046204⟩,
  ⟨3780789,4046104⟩,
  ⟨3780682,4046003⟩,
  ⟨3780576,4045903⟩
]

theorem screenA148300Block04640_04672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04640 screenA148300Boundary04672 screenA148300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4640 screenA148300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04672_04704 : List CellEndpoint := [
  ⟨3780469,4045803⟩,
  ⟨3780363,4045702⟩,
  ⟨3780256,4045602⟩,
  ⟨3780149,4045502⟩,
  ⟨3780043,4045402⟩,
  ⟨3779936,4045302⟩,
  ⟨3779830,4045201⟩,
  ⟨3779723,4045101⟩,
  ⟨3779617,4045001⟩,
  ⟨3779510,4044901⟩,
  ⟨3779404,4044801⟩,
  ⟨3779297,4044701⟩,
  ⟨3779191,4044601⟩,
  ⟨3779085,4044501⟩,
  ⟨3778978,4044401⟩,
  ⟨3778872,4044301⟩,
  ⟨3778766,4044201⟩,
  ⟨3778659,4044101⟩,
  ⟨3778553,4044001⟩,
  ⟨3778447,4043901⟩,
  ⟨3778341,4043801⟩,
  ⟨3778234,4043701⟩,
  ⟨3778128,4043601⟩,
  ⟨3778022,4043502⟩,
  ⟨3777916,4043402⟩,
  ⟨3777810,4043302⟩,
  ⟨3777704,4043202⟩,
  ⟨3777598,4043102⟩,
  ⟨3777491,4043003⟩,
  ⟨3777385,4042903⟩,
  ⟨3777279,4042803⟩,
  ⟨3777173,4042704⟩
]

theorem screenA148300Block04672_04704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04672 screenA148300Boundary04704 screenA148300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4672 screenA148300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04704_04736 : List CellEndpoint := [
  ⟨3777067,4042604⟩,
  ⟨3776961,4042504⟩,
  ⟨3776855,4042405⟩,
  ⟨3776749,4042305⟩,
  ⟨3776644,4042205⟩,
  ⟨3776538,4042106⟩,
  ⟨3776432,4042006⟩,
  ⟨3776326,4041907⟩,
  ⟨3776220,4041807⟩,
  ⟨3776114,4041708⟩,
  ⟨3776008,4041608⟩,
  ⟨3775903,4041509⟩,
  ⟨3775797,4041409⟩,
  ⟨3775691,4041310⟩,
  ⟨3775585,4041210⟩,
  ⟨3775480,4041111⟩,
  ⟨3775374,4041012⟩,
  ⟨3775268,4040912⟩,
  ⟨3775163,4040813⟩,
  ⟨3775057,4040714⟩,
  ⟨3774952,4040614⟩,
  ⟨3774846,4040515⟩,
  ⟨3774740,4040416⟩,
  ⟨3774635,4040317⟩,
  ⟨3774529,4040217⟩,
  ⟨3774424,4040118⟩,
  ⟨3774318,4040019⟩,
  ⟨3774213,4039920⟩,
  ⟨3774107,4039821⟩,
  ⟨3774002,4039722⟩,
  ⟨3773897,4039623⟩,
  ⟨3773791,4039523⟩
]

theorem screenA148300Block04704_04736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04704 screenA148300Boundary04736 screenA148300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4704 screenA148300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04736_04768 : List CellEndpoint := [
  ⟨3773686,4039424⟩,
  ⟨3773580,4039325⟩,
  ⟨3773475,4039226⟩,
  ⟨3773370,4039127⟩,
  ⟨3773265,4039028⟩,
  ⟨3773159,4038929⟩,
  ⟨3773054,4038830⟩,
  ⟨3772949,4038731⟩,
  ⟨3772844,4038633⟩,
  ⟨3772738,4038534⟩,
  ⟨3772633,4038435⟩,
  ⟨3772528,4038336⟩,
  ⟨3772423,4038237⟩,
  ⟨3772318,4038138⟩,
  ⟨3772213,4038039⟩,
  ⟨3772108,4037941⟩,
  ⟨3772003,4037842⟩,
  ⟨3771898,4037743⟩,
  ⟨3771792,4037644⟩,
  ⟨3771688,4037546⟩,
  ⟨3771583,4037447⟩,
  ⟨3771478,4037348⟩,
  ⟨3771373,4037250⟩,
  ⟨3771268,4037151⟩,
  ⟨3771163,4037052⟩,
  ⟨3771058,4036954⟩,
  ⟨3770953,4036855⟩,
  ⟨3770848,4036757⟩,
  ⟨3770743,4036658⟩,
  ⟨3770639,4036560⟩,
  ⟨3770534,4036461⟩,
  ⟨3770429,4036363⟩
]

theorem screenA148300Block04736_04768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04736 screenA148300Boundary04768 screenA148300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4736 screenA148300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04768_04800 : List CellEndpoint := [
  ⟨3770324,4036264⟩,
  ⟨3770220,4036166⟩,
  ⟨3770115,4036067⟩,
  ⟨3770010,4035969⟩,
  ⟨3769905,4035870⟩,
  ⟨3769801,4035772⟩,
  ⟨3769696,4035674⟩,
  ⟨3769592,4035575⟩,
  ⟨3769487,4035477⟩,
  ⟨3769382,4035379⟩,
  ⟨3769278,4035280⟩,
  ⟨3769173,4035182⟩,
  ⟨3769069,4035084⟩,
  ⟨3768964,4034986⟩,
  ⟨3768860,4034888⟩,
  ⟨3768755,4034789⟩,
  ⟨3768651,4034691⟩,
  ⟨3768546,4034593⟩,
  ⟨3768442,4034495⟩,
  ⟨3768338,4034397⟩,
  ⟨3768233,4034299⟩,
  ⟨3768129,4034201⟩,
  ⟨3768025,4034102⟩,
  ⟨3767920,4034004⟩,
  ⟨3767816,4033906⟩,
  ⟨3767712,4033808⟩,
  ⟨3767607,4033710⟩,
  ⟨3767503,4033612⟩,
  ⟨3767399,4033514⟩,
  ⟨3767295,4033417⟩,
  ⟨3767191,4033319⟩,
  ⟨3767087,4033221⟩
]

theorem screenA148300Block04768_04800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04768 screenA148300Boundary04800 screenA148300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4768 screenA148300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04800_04832 : List CellEndpoint := [
  ⟨3766982,4033123⟩,
  ⟨3766878,4033025⟩,
  ⟨3766774,4032927⟩,
  ⟨3766670,4032829⟩,
  ⟨3766566,4032731⟩,
  ⟨3766462,4032634⟩,
  ⟨3766358,4032536⟩,
  ⟨3766254,4032438⟩,
  ⟨3766150,4032340⟩,
  ⟨3766046,4032243⟩,
  ⟨3765942,4032145⟩,
  ⟨3765838,4032047⟩,
  ⟨3765734,4031950⟩,
  ⟨3765630,4031852⟩,
  ⟨3765526,4031754⟩,
  ⟨3765423,4031657⟩,
  ⟨3765319,4031559⟩,
  ⟨3765215,4031462⟩,
  ⟨3765111,4031364⟩,
  ⟨3765007,4031267⟩,
  ⟨3764904,4031169⟩,
  ⟨3764800,4031072⟩,
  ⟨3764696,4030974⟩,
  ⟨3764592,4030877⟩,
  ⟨3764489,4030779⟩,
  ⟨3764385,4030682⟩,
  ⟨3764281,4030584⟩,
  ⟨3764178,4030487⟩,
  ⟨3764074,4030389⟩,
  ⟨3763971,4030292⟩,
  ⟨3763867,4030195⟩,
  ⟨3763764,4030097⟩
]

theorem screenA148300Block04800_04832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04800 screenA148300Boundary04832 screenA148300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4800 screenA148300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04832_04864 : List CellEndpoint := [
  ⟨3763660,4030000⟩,
  ⟨3763556,4029903⟩,
  ⟨3763453,4029806⟩,
  ⟨3763350,4029708⟩,
  ⟨3763246,4029611⟩,
  ⟨3763143,4029514⟩,
  ⟨3763039,4029417⟩,
  ⟨3762936,4029320⟩,
  ⟨3762832,4029222⟩,
  ⟨3762729,4029125⟩,
  ⟨3762626,4029028⟩,
  ⟨3762522,4028931⟩,
  ⟨3762419,4028834⟩,
  ⟨3762316,4028737⟩,
  ⟨3762213,4028640⟩,
  ⟨3762109,4028543⟩,
  ⟨3762006,4028446⟩,
  ⟨3761903,4028349⟩,
  ⟨3761800,4028252⟩,
  ⟨3761696,4028155⟩,
  ⟨3761593,4028058⟩,
  ⟨3761490,4027961⟩,
  ⟨3761387,4027864⟩,
  ⟨3761284,4027767⟩,
  ⟨3761181,4027670⟩,
  ⟨3761078,4027573⟩,
  ⟨3760975,4027477⟩,
  ⟨3760872,4027380⟩,
  ⟨3760769,4027283⟩,
  ⟨3760666,4027186⟩,
  ⟨3760563,4027089⟩,
  ⟨3760460,4026993⟩
]

theorem screenA148300Block04832_04864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04832 screenA148300Boundary04864 screenA148300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4832 screenA148300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04864_04896 : List CellEndpoint := [
  ⟨3760357,4026896⟩,
  ⟨3760254,4026799⟩,
  ⟨3760151,4026703⟩,
  ⟨3760048,4026606⟩,
  ⟨3759945,4026509⟩,
  ⟨3759842,4026413⟩,
  ⟨3759740,4026316⟩,
  ⟨3759637,4026219⟩,
  ⟨3759534,4026123⟩,
  ⟨3759431,4026026⟩,
  ⟨3759328,4025930⟩,
  ⟨3759226,4025833⟩,
  ⟨3759123,4025737⟩,
  ⟨3759020,4025640⟩,
  ⟨3758918,4025544⟩,
  ⟨3758815,4025447⟩,
  ⟨3758712,4025351⟩,
  ⟨3758610,4025254⟩,
  ⟨3758507,4025158⟩,
  ⟨3758405,4025061⟩,
  ⟨3758302,4024965⟩,
  ⟨3758199,4024869⟩,
  ⟨3758097,4024772⟩,
  ⟨3757994,4024676⟩,
  ⟨3757892,4024580⟩,
  ⟨3757789,4024483⟩,
  ⟨3757687,4024387⟩,
  ⟨3757585,4024291⟩,
  ⟨3757482,4024195⟩,
  ⟨3757380,4024099⟩,
  ⟨3757277,4024002⟩,
  ⟨3757175,4023906⟩
]

theorem screenA148300Block04864_04896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04864 screenA148300Boundary04896 screenA148300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4864 screenA148300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04896_04928 : List CellEndpoint := [
  ⟨3757073,4023810⟩,
  ⟨3756970,4023714⟩,
  ⟨3756868,4023618⟩,
  ⟨3756766,4023522⟩,
  ⟨3756663,4023425⟩,
  ⟨3756561,4023329⟩,
  ⟨3756459,4023233⟩,
  ⟨3756357,4023137⟩,
  ⟨3756254,4023041⟩,
  ⟨3756152,4022945⟩,
  ⟨3756050,4022849⟩,
  ⟨3755948,4022753⟩,
  ⟨3755846,4022657⟩,
  ⟨3755744,4022561⟩,
  ⟨3755642,4022466⟩,
  ⟨3755540,4022370⟩,
  ⟨3755438,4022274⟩,
  ⟨3755336,4022178⟩,
  ⟨3755234,4022082⟩,
  ⟨3755132,4021986⟩,
  ⟨3755030,4021890⟩,
  ⟨3754928,4021795⟩,
  ⟨3754826,4021699⟩,
  ⟨3754724,4021603⟩,
  ⟨3754622,4021507⟩,
  ⟨3754520,4021412⟩,
  ⟨3754418,4021316⟩,
  ⟨3754316,4021220⟩,
  ⟨3754214,4021124⟩,
  ⟨3754113,4021029⟩,
  ⟨3754011,4020933⟩,
  ⟨3753909,4020838⟩
]

theorem screenA148300Block04896_04928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04896 screenA148300Boundary04928 screenA148300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4896 screenA148300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04928_04960 : List CellEndpoint := [
  ⟨3753807,4020742⟩,
  ⟨3753705,4020646⟩,
  ⟨3753604,4020551⟩,
  ⟨3753502,4020455⟩,
  ⟨3753400,4020360⟩,
  ⟨3753299,4020264⟩,
  ⟨3753197,4020169⟩,
  ⟨3753095,4020073⟩,
  ⟨3752994,4019978⟩,
  ⟨3752892,4019882⟩,
  ⟨3752791,4019787⟩,
  ⟨3752689,4019691⟩,
  ⟨3752587,4019596⟩,
  ⟨3752486,4019501⟩,
  ⟨3752384,4019405⟩,
  ⟨3752283,4019310⟩,
  ⟨3752181,4019215⟩,
  ⟨3752080,4019119⟩,
  ⟨3751979,4019024⟩,
  ⟨3751877,4018929⟩,
  ⟨3751776,4018833⟩,
  ⟨3751674,4018738⟩,
  ⟨3751573,4018643⟩,
  ⟨3751472,4018548⟩,
  ⟨3751370,4018453⟩,
  ⟨3751269,4018357⟩,
  ⟨3751168,4018262⟩,
  ⟨3751066,4018167⟩,
  ⟨3750965,4018072⟩,
  ⟨3750864,4017977⟩,
  ⟨3750763,4017882⟩,
  ⟨3750661,4017787⟩
]

theorem screenA148300Block04928_04960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04928 screenA148300Boundary04960 screenA148300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4928 screenA148300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04960_04992 : List CellEndpoint := [
  ⟨3750560,4017692⟩,
  ⟨3750459,4017597⟩,
  ⟨3750358,4017502⟩,
  ⟨3750257,4017407⟩,
  ⟨3750156,4017312⟩,
  ⟨3750055,4017217⟩,
  ⟨3749953,4017122⟩,
  ⟨3749852,4017027⟩,
  ⟨3749751,4016932⟩,
  ⟨3749650,4016837⟩,
  ⟨3749549,4016742⟩,
  ⟨3749448,4016647⟩,
  ⟨3749347,4016552⟩,
  ⟨3749246,4016458⟩,
  ⟨3749145,4016363⟩,
  ⟨3749044,4016268⟩,
  ⟨3748944,4016173⟩,
  ⟨3748843,4016078⟩,
  ⟨3748742,4015984⟩,
  ⟨3748641,4015889⟩,
  ⟨3748540,4015794⟩,
  ⟨3748439,4015700⟩,
  ⟨3748338,4015605⟩,
  ⟨3748238,4015510⟩,
  ⟨3748137,4015416⟩,
  ⟨3748036,4015321⟩,
  ⟨3747935,4015226⟩,
  ⟨3747835,4015132⟩,
  ⟨3747734,4015037⟩,
  ⟨3747633,4014943⟩,
  ⟨3747533,4014848⟩,
  ⟨3747432,4014754⟩
]

theorem screenA148300Block04960_04992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04960 screenA148300Boundary04992 screenA148300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4960 screenA148300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04992_05024 : List CellEndpoint := [
  ⟨3747331,4014659⟩,
  ⟨3747231,4014565⟩,
  ⟨3747130,4014470⟩,
  ⟨3747030,4014376⟩,
  ⟨3746929,4014281⟩,
  ⟨3746829,4014187⟩,
  ⟨3746728,4014092⟩,
  ⟨3746628,4013998⟩,
  ⟨3746527,4013904⟩,
  ⟨3746427,4013809⟩,
  ⟨3746326,4013715⟩,
  ⟨3746226,4013621⟩,
  ⟨3746125,4013526⟩,
  ⟨3746025,4013432⟩,
  ⟨3745925,4013338⟩,
  ⟨3745824,4013243⟩,
  ⟨3745724,4013149⟩,
  ⟨3745624,4013055⟩,
  ⟨3745523,4012961⟩,
  ⟨3745423,4012867⟩,
  ⟨3745323,4012772⟩,
  ⟨3745222,4012678⟩,
  ⟨3745122,4012584⟩,
  ⟨3745022,4012490⟩,
  ⟨3744922,4012396⟩,
  ⟨3744822,4012302⟩,
  ⟨3744721,4012208⟩,
  ⟨3744621,4012114⟩,
  ⟨3744521,4012020⟩,
  ⟨3744421,4011926⟩,
  ⟨3744321,4011832⟩,
  ⟨3744221,4011738⟩
]

theorem screenA148300Block04992_05024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04992 screenA148300Boundary05024 screenA148300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4992 screenA148300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05024_05056 : List CellEndpoint := [
  ⟨3744121,4011644⟩,
  ⟨3744021,4011550⟩,
  ⟨3743921,4011456⟩,
  ⟨3743821,4011362⟩,
  ⟨3743721,4011268⟩,
  ⟨3743621,4011174⟩,
  ⟨3743521,4011080⟩,
  ⟨3743421,4010986⟩,
  ⟨3743321,4010892⟩,
  ⟨3743221,4010799⟩,
  ⟨3743121,4010705⟩,
  ⟨3743021,4010611⟩,
  ⟨3742921,4010517⟩,
  ⟨3742822,4010424⟩,
  ⟨3742722,4010330⟩,
  ⟨3742622,4010236⟩,
  ⟨3742522,4010142⟩,
  ⟨3742422,4010049⟩,
  ⟨3742323,4009955⟩,
  ⟨3742223,4009861⟩,
  ⟨3742123,4009768⟩,
  ⟨3742024,4009674⟩,
  ⟨3741924,4009581⟩,
  ⟨3741824,4009487⟩,
  ⟨3741725,4009393⟩,
  ⟨3741625,4009300⟩,
  ⟨3741525,4009206⟩,
  ⟨3741426,4009113⟩,
  ⟨3741326,4009019⟩,
  ⟨3741227,4008926⟩,
  ⟨3741127,4008832⟩,
  ⟨3741027,4008739⟩
]

theorem screenA148300Block05024_05056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05024 screenA148300Boundary05056 screenA148300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5024 screenA148300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05056_05088 : List CellEndpoint := [
  ⟨3740928,4008645⟩,
  ⟨3740828,4008552⟩,
  ⟨3740729,4008459⟩,
  ⟨3740630,4008365⟩,
  ⟨3740530,4008272⟩,
  ⟨3740431,4008178⟩,
  ⟨3740331,4008085⟩,
  ⟨3740232,4007992⟩,
  ⟨3740132,4007898⟩,
  ⟨3740033,4007805⟩,
  ⟨3739934,4007712⟩,
  ⟨3739834,4007619⟩,
  ⟨3739735,4007525⟩,
  ⟨3739636,4007432⟩,
  ⟨3739537,4007339⟩,
  ⟨3739437,4007246⟩,
  ⟨3739338,4007153⟩,
  ⟨3739239,4007059⟩,
  ⟨3739140,4006966⟩,
  ⟨3739040,4006873⟩,
  ⟨3738941,4006780⟩,
  ⟨3738842,4006687⟩,
  ⟨3738743,4006594⟩,
  ⟨3738644,4006501⟩,
  ⟨3738545,4006408⟩,
  ⟨3738446,4006315⟩,
  ⟨3738347,4006222⟩,
  ⟨3738248,4006129⟩,
  ⟨3738149,4006036⟩,
  ⟨3738050,4005943⟩,
  ⟨3737951,4005850⟩,
  ⟨3737852,4005757⟩
]

theorem screenA148300Block05056_05088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05056 screenA148300Boundary05088 screenA148300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5056 screenA148300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows05088_05120 : List CellEndpoint := [
  ⟨3737753,4005664⟩,
  ⟨3737654,4005571⟩,
  ⟨3737555,4005478⟩,
  ⟨3737456,4005385⟩,
  ⟨3737357,4005293⟩,
  ⟨3737258,4005200⟩,
  ⟨3737159,4005107⟩,
  ⟨3737060,4005014⟩,
  ⟨3736962,4004921⟩,
  ⟨3736863,4004829⟩,
  ⟨3736764,4004736⟩,
  ⟨3736665,4004643⟩,
  ⟨3736566,4004550⟩,
  ⟨3736468,4004458⟩,
  ⟨3736369,4004365⟩,
  ⟨3736270,4004272⟩,
  ⟨3736171,4004180⟩,
  ⟨3736073,4004087⟩,
  ⟨3735974,4003994⟩,
  ⟨3735876,4003902⟩,
  ⟨3735777,4003809⟩,
  ⟨3735678,4003717⟩,
  ⟨3735580,4003624⟩,
  ⟨3735481,4003532⟩,
  ⟨3735383,4003439⟩,
  ⟨3735284,4003346⟩,
  ⟨3735186,4003254⟩,
  ⟨3735087,4003162⟩,
  ⟨3734989,4003069⟩,
  ⟨3734890,4002977⟩,
  ⟨3734792,4002884⟩,
  ⟨3734693,4002792⟩
]

theorem screenA148300Block05088_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05088 screenA148300Boundary05120 screenA148300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 5088 screenA148300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04608_04672 : List CellEndpoint := screenA148300Rows04608_04640++screenA148300Rows04640_04672
theorem screenA148300Block04608_04672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04608 screenA148300Boundary04672 screenA148300Rows04608_04672 :=
  screenA148300Block04608_04640.append screenA148300Block04640_04672

def screenA148300Rows04672_04736 : List CellEndpoint := screenA148300Rows04672_04704++screenA148300Rows04704_04736
theorem screenA148300Block04672_04736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04672 screenA148300Boundary04736 screenA148300Rows04672_04736 :=
  screenA148300Block04672_04704.append screenA148300Block04704_04736

def screenA148300Rows04608_04736 : List CellEndpoint := screenA148300Rows04608_04672++screenA148300Rows04672_04736
theorem screenA148300Block04608_04736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04608 screenA148300Boundary04736 screenA148300Rows04608_04736 :=
  screenA148300Block04608_04672.append screenA148300Block04672_04736

def screenA148300Rows04736_04800 : List CellEndpoint := screenA148300Rows04736_04768++screenA148300Rows04768_04800
theorem screenA148300Block04736_04800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04736 screenA148300Boundary04800 screenA148300Rows04736_04800 :=
  screenA148300Block04736_04768.append screenA148300Block04768_04800

def screenA148300Rows04800_04864 : List CellEndpoint := screenA148300Rows04800_04832++screenA148300Rows04832_04864
theorem screenA148300Block04800_04864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04800 screenA148300Boundary04864 screenA148300Rows04800_04864 :=
  screenA148300Block04800_04832.append screenA148300Block04832_04864

def screenA148300Rows04736_04864 : List CellEndpoint := screenA148300Rows04736_04800++screenA148300Rows04800_04864
theorem screenA148300Block04736_04864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04736 screenA148300Boundary04864 screenA148300Rows04736_04864 :=
  screenA148300Block04736_04800.append screenA148300Block04800_04864

def screenA148300Rows04608_04864 : List CellEndpoint := screenA148300Rows04608_04736++screenA148300Rows04736_04864
theorem screenA148300Block04608_04864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04608 screenA148300Boundary04864 screenA148300Rows04608_04864 :=
  screenA148300Block04608_04736.append screenA148300Block04736_04864

def screenA148300Rows04864_04928 : List CellEndpoint := screenA148300Rows04864_04896++screenA148300Rows04896_04928
theorem screenA148300Block04864_04928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04864 screenA148300Boundary04928 screenA148300Rows04864_04928 :=
  screenA148300Block04864_04896.append screenA148300Block04896_04928

def screenA148300Rows04928_04992 : List CellEndpoint := screenA148300Rows04928_04960++screenA148300Rows04960_04992
theorem screenA148300Block04928_04992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04928 screenA148300Boundary04992 screenA148300Rows04928_04992 :=
  screenA148300Block04928_04960.append screenA148300Block04960_04992

def screenA148300Rows04864_04992 : List CellEndpoint := screenA148300Rows04864_04928++screenA148300Rows04928_04992
theorem screenA148300Block04864_04992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04864 screenA148300Boundary04992 screenA148300Rows04864_04992 :=
  screenA148300Block04864_04928.append screenA148300Block04928_04992

def screenA148300Rows04992_05056 : List CellEndpoint := screenA148300Rows04992_05024++screenA148300Rows05024_05056
theorem screenA148300Block04992_05056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04992 screenA148300Boundary05056 screenA148300Rows04992_05056 :=
  screenA148300Block04992_05024.append screenA148300Block05024_05056

def screenA148300Rows05056_05120 : List CellEndpoint := screenA148300Rows05056_05088++screenA148300Rows05088_05120
theorem screenA148300Block05056_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05056 screenA148300Boundary05120 screenA148300Rows05056_05120 :=
  screenA148300Block05056_05088.append screenA148300Block05088_05120

def screenA148300Rows04992_05120 : List CellEndpoint := screenA148300Rows04992_05056++screenA148300Rows05056_05120
theorem screenA148300Block04992_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04992 screenA148300Boundary05120 screenA148300Rows04992_05120 :=
  screenA148300Block04992_05056.append screenA148300Block05056_05120

def screenA148300Rows04864_05120 : List CellEndpoint := screenA148300Rows04864_04992++screenA148300Rows04992_05120
theorem screenA148300Block04864_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04864 screenA148300Boundary05120 screenA148300Rows04864_05120 :=
  screenA148300Block04864_04992.append screenA148300Block04992_05120

def screenA148300Rows04608_05120 : List CellEndpoint := screenA148300Rows04608_04864++screenA148300Rows04864_05120
theorem screenA148300Block04608_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04608 screenA148300Boundary05120 screenA148300Rows04608_05120 :=
  screenA148300Block04608_04864.append screenA148300Block04864_05120

end V8.RealModel.ScreenGrid
