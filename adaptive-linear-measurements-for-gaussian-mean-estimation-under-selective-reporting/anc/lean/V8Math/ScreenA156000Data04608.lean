import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows04608_04640 : List CellEndpoint := [
  ⟨3800182,4064344⟩,
  ⟨3800074,4064243⟩,
  ⟨3799966,4064142⟩,
  ⟨3799859,4064040⟩,
  ⟨3799751,4063939⟩,
  ⟨3799644,4063838⟩,
  ⟨3799536,4063737⟩,
  ⟨3799429,4063636⟩,
  ⟨3799322,4063535⟩,
  ⟨3799214,4063434⟩,
  ⟨3799107,4063333⟩,
  ⟨3798999,4063232⟩,
  ⟨3798892,4063131⟩,
  ⟨3798785,4063030⟩,
  ⟨3798677,4062929⟩,
  ⟨3798570,4062828⟩,
  ⟨3798463,4062727⟩,
  ⟨3798356,4062626⟩,
  ⟨3798248,4062525⟩,
  ⟨3798141,4062424⟩,
  ⟨3798034,4062323⟩,
  ⟨3797927,4062222⟩,
  ⟨3797820,4062121⟩,
  ⟨3797712,4062021⟩,
  ⟨3797605,4061920⟩,
  ⟨3797498,4061819⟩,
  ⟨3797391,4061718⟩,
  ⟨3797284,4061618⟩,
  ⟨3797177,4061517⟩,
  ⟨3797070,4061416⟩,
  ⟨3796963,4061316⟩,
  ⟨3796856,4061215⟩
]

theorem screenA156000Block04608_04640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04608 screenA156000Boundary04640 screenA156000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4608 screenA156000Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04640_04672 : List CellEndpoint := [
  ⟨3796749,4061114⟩,
  ⟨3796642,4061014⟩,
  ⟨3796535,4060913⟩,
  ⟨3796429,4060813⟩,
  ⟨3796322,4060712⟩,
  ⟨3796215,4060611⟩,
  ⟨3796108,4060511⟩,
  ⟨3796001,4060410⟩,
  ⟨3795894,4060310⟩,
  ⟨3795788,4060210⟩,
  ⟨3795681,4060109⟩,
  ⟨3795574,4060009⟩,
  ⟨3795467,4059908⟩,
  ⟨3795361,4059808⟩,
  ⟨3795254,4059708⟩,
  ⟨3795147,4059607⟩,
  ⟨3795041,4059507⟩,
  ⟨3794934,4059407⟩,
  ⟨3794828,4059306⟩,
  ⟨3794721,4059206⟩,
  ⟨3794615,4059106⟩,
  ⟨3794508,4059006⟩,
  ⟨3794402,4058905⟩,
  ⟨3794295,4058805⟩,
  ⟨3794189,4058705⟩,
  ⟨3794082,4058605⟩,
  ⟨3793976,4058505⟩,
  ⟨3793869,4058405⟩,
  ⟨3793763,4058305⟩,
  ⟨3793657,4058205⟩,
  ⟨3793550,4058104⟩,
  ⟨3793444,4058004⟩
]

theorem screenA156000Block04640_04672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04640 screenA156000Boundary04672 screenA156000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4640 screenA156000Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04672_04704 : List CellEndpoint := [
  ⟨3793338,4057904⟩,
  ⟨3793231,4057804⟩,
  ⟨3793125,4057704⟩,
  ⟨3793019,4057605⟩,
  ⟨3792913,4057505⟩,
  ⟨3792806,4057405⟩,
  ⟨3792700,4057305⟩,
  ⟨3792594,4057205⟩,
  ⟨3792488,4057105⟩,
  ⟨3792382,4057005⟩,
  ⟨3792276,4056905⟩,
  ⟨3792170,4056806⟩,
  ⟨3792064,4056706⟩,
  ⟨3791958,4056606⟩,
  ⟨3791852,4056506⟩,
  ⟨3791746,4056407⟩,
  ⟨3791640,4056307⟩,
  ⟨3791534,4056207⟩,
  ⟨3791428,4056108⟩,
  ⟨3791322,4056008⟩,
  ⟨3791216,4055908⟩,
  ⟨3791110,4055809⟩,
  ⟨3791004,4055709⟩,
  ⟨3790898,4055610⟩,
  ⟨3790792,4055510⟩,
  ⟨3790687,4055410⟩,
  ⟨3790581,4055311⟩,
  ⟨3790475,4055211⟩,
  ⟨3790369,4055112⟩,
  ⟨3790264,4055012⟩,
  ⟨3790158,4054913⟩,
  ⟨3790052,4054814⟩
]

theorem screenA156000Block04672_04704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04672 screenA156000Boundary04704 screenA156000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4672 screenA156000Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04704_04736 : List CellEndpoint := [
  ⟨3789947,4054714⟩,
  ⟨3789841,4054615⟩,
  ⟨3789735,4054515⟩,
  ⟨3789630,4054416⟩,
  ⟨3789524,4054317⟩,
  ⟨3789419,4054218⟩,
  ⟨3789313,4054118⟩,
  ⟨3789207,4054019⟩,
  ⟨3789102,4053920⟩,
  ⟨3788997,4053820⟩,
  ⟨3788891,4053721⟩,
  ⟨3788786,4053622⟩,
  ⟨3788680,4053523⟩,
  ⟨3788575,4053424⟩,
  ⟨3788469,4053325⟩,
  ⟨3788364,4053226⟩,
  ⟨3788259,4053126⟩,
  ⟨3788153,4053027⟩,
  ⟨3788048,4052928⟩,
  ⟨3787943,4052829⟩,
  ⟨3787837,4052730⟩,
  ⟨3787732,4052631⟩,
  ⟨3787627,4052532⟩,
  ⟨3787522,4052433⟩,
  ⟨3787417,4052334⟩,
  ⟨3787311,4052235⟩,
  ⟨3787206,4052136⟩,
  ⟨3787101,4052038⟩,
  ⟨3786996,4051939⟩,
  ⟨3786891,4051840⟩,
  ⟨3786786,4051741⟩,
  ⟨3786681,4051642⟩
]

theorem screenA156000Block04704_04736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04704 screenA156000Boundary04736 screenA156000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4704 screenA156000Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04736_04768 : List CellEndpoint := [
  ⟨3786576,4051543⟩,
  ⟨3786471,4051445⟩,
  ⟨3786366,4051346⟩,
  ⟨3786261,4051247⟩,
  ⟨3786156,4051148⟩,
  ⟨3786051,4051050⟩,
  ⟨3785946,4050951⟩,
  ⟨3785841,4050852⟩,
  ⟨3785736,4050754⟩,
  ⟨3785631,4050655⟩,
  ⟨3785526,4050556⟩,
  ⟨3785422,4050458⟩,
  ⟨3785317,4050359⟩,
  ⟨3785212,4050261⟩,
  ⟨3785107,4050162⟩,
  ⟨3785002,4050064⟩,
  ⟨3784898,4049965⟩,
  ⟨3784793,4049867⟩,
  ⟨3784688,4049768⟩,
  ⟨3784584,4049670⟩,
  ⟨3784479,4049571⟩,
  ⟨3784374,4049473⟩,
  ⟨3784270,4049375⟩,
  ⟨3784165,4049276⟩,
  ⟨3784061,4049178⟩,
  ⟨3783956,4049080⟩,
  ⟨3783852,4048981⟩,
  ⟨3783747,4048883⟩,
  ⟨3783643,4048785⟩,
  ⟨3783538,4048686⟩,
  ⟨3783434,4048588⟩,
  ⟨3783329,4048490⟩
]

theorem screenA156000Block04736_04768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04736 screenA156000Boundary04768 screenA156000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4736 screenA156000Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04768_04800 : List CellEndpoint := [
  ⟨3783225,4048392⟩,
  ⟨3783120,4048294⟩,
  ⟨3783016,4048195⟩,
  ⟨3782912,4048097⟩,
  ⟨3782807,4047999⟩,
  ⟨3782703,4047901⟩,
  ⟨3782599,4047803⟩,
  ⟨3782494,4047705⟩,
  ⟨3782390,4047607⟩,
  ⟨3782286,4047509⟩,
  ⟨3782182,4047411⟩,
  ⟨3782077,4047313⟩,
  ⟨3781973,4047215⟩,
  ⟨3781869,4047117⟩,
  ⟨3781765,4047019⟩,
  ⟨3781661,4046921⟩,
  ⟨3781557,4046823⟩,
  ⟨3781453,4046725⟩,
  ⟨3781349,4046627⟩,
  ⟨3781245,4046529⟩,
  ⟨3781140,4046431⟩,
  ⟨3781036,4046334⟩,
  ⟨3780932,4046236⟩,
  ⟨3780829,4046138⟩,
  ⟨3780725,4046040⟩,
  ⟨3780621,4045943⟩,
  ⟨3780517,4045845⟩,
  ⟨3780413,4045747⟩,
  ⟨3780309,4045649⟩,
  ⟨3780205,4045552⟩,
  ⟨3780101,4045454⟩,
  ⟨3779997,4045356⟩
]

theorem screenA156000Block04768_04800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04768 screenA156000Boundary04800 screenA156000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4768 screenA156000Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04800_04832 : List CellEndpoint := [
  ⟨3779894,4045259⟩,
  ⟨3779790,4045161⟩,
  ⟨3779686,4045064⟩,
  ⟨3779582,4044966⟩,
  ⟨3779479,4044869⟩,
  ⟨3779375,4044771⟩,
  ⟨3779271,4044674⟩,
  ⟨3779167,4044576⟩,
  ⟨3779064,4044479⟩,
  ⟨3778960,4044381⟩,
  ⟨3778857,4044284⟩,
  ⟨3778753,4044186⟩,
  ⟨3778649,4044089⟩,
  ⟨3778546,4043991⟩,
  ⟨3778442,4043894⟩,
  ⟨3778339,4043797⟩,
  ⟨3778235,4043699⟩,
  ⟨3778132,4043602⟩,
  ⟨3778028,4043505⟩,
  ⟨3777925,4043408⟩,
  ⟨3777821,4043310⟩,
  ⟨3777718,4043213⟩,
  ⟨3777615,4043116⟩,
  ⟨3777511,4043019⟩,
  ⟨3777408,4042921⟩,
  ⟨3777305,4042824⟩,
  ⟨3777201,4042727⟩,
  ⟨3777098,4042630⟩,
  ⟨3776995,4042533⟩,
  ⟨3776891,4042436⟩,
  ⟨3776788,4042339⟩,
  ⟨3776685,4042242⟩
]

theorem screenA156000Block04800_04832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04800 screenA156000Boundary04832 screenA156000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4800 screenA156000Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04832_04864 : List CellEndpoint := [
  ⟨3776582,4042145⟩,
  ⟨3776479,4042048⟩,
  ⟨3776375,4041951⟩,
  ⟨3776272,4041854⟩,
  ⟨3776169,4041757⟩,
  ⟨3776066,4041660⟩,
  ⟨3775963,4041563⟩,
  ⟨3775860,4041466⟩,
  ⟨3775757,4041369⟩,
  ⟨3775654,4041272⟩,
  ⟨3775551,4041175⟩,
  ⟨3775448,4041078⟩,
  ⟨3775345,4040982⟩,
  ⟨3775242,4040885⟩,
  ⟨3775139,4040788⟩,
  ⟨3775036,4040691⟩,
  ⟨3774933,4040595⟩,
  ⟨3774830,4040498⟩,
  ⟨3774727,4040401⟩,
  ⟨3774624,4040304⟩,
  ⟨3774522,4040208⟩,
  ⟨3774419,4040111⟩,
  ⟨3774316,4040014⟩,
  ⟨3774213,4039918⟩,
  ⟨3774110,4039821⟩,
  ⟨3774008,4039725⟩,
  ⟨3773905,4039628⟩,
  ⟨3773802,4039531⟩,
  ⟨3773700,4039435⟩,
  ⟨3773597,4039338⟩,
  ⟨3773494,4039242⟩,
  ⟨3773392,4039145⟩
]

theorem screenA156000Block04832_04864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04832 screenA156000Boundary04864 screenA156000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4832 screenA156000Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04864_04896 : List CellEndpoint := [
  ⟨3773289,4039049⟩,
  ⟨3773186,4038952⟩,
  ⟨3773084,4038856⟩,
  ⟨3772981,4038760⟩,
  ⟨3772879,4038663⟩,
  ⟨3772776,4038567⟩,
  ⟨3772674,4038470⟩,
  ⟨3772571,4038374⟩,
  ⟨3772469,4038278⟩,
  ⟨3772366,4038182⟩,
  ⟨3772264,4038085⟩,
  ⟨3772162,4037989⟩,
  ⟨3772059,4037893⟩,
  ⟨3771957,4037796⟩,
  ⟨3771855,4037700⟩,
  ⟨3771752,4037604⟩,
  ⟨3771650,4037508⟩,
  ⟨3771548,4037412⟩,
  ⟨3771445,4037316⟩,
  ⟨3771343,4037219⟩,
  ⟨3771241,4037123⟩,
  ⟨3771139,4037027⟩,
  ⟨3771036,4036931⟩,
  ⟨3770934,4036835⟩,
  ⟨3770832,4036739⟩,
  ⟨3770730,4036643⟩,
  ⟨3770628,4036547⟩,
  ⟨3770526,4036451⟩,
  ⟨3770424,4036355⟩,
  ⟨3770322,4036259⟩,
  ⟨3770219,4036163⟩,
  ⟨3770117,4036067⟩
]

theorem screenA156000Block04864_04896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04864 screenA156000Boundary04896 screenA156000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4864 screenA156000Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04896_04928 : List CellEndpoint := [
  ⟨3770015,4035971⟩,
  ⟨3769913,4035875⟩,
  ⟨3769811,4035780⟩,
  ⟨3769709,4035684⟩,
  ⟨3769607,4035588⟩,
  ⟨3769506,4035492⟩,
  ⟨3769404,4035396⟩,
  ⟨3769302,4035300⟩,
  ⟨3769200,4035205⟩,
  ⟨3769098,4035109⟩,
  ⟨3768996,4035013⟩,
  ⟨3768894,4034918⟩,
  ⟨3768793,4034822⟩,
  ⟨3768691,4034726⟩,
  ⟨3768589,4034631⟩,
  ⟨3768487,4034535⟩,
  ⟨3768386,4034439⟩,
  ⟨3768284,4034344⟩,
  ⟨3768182,4034248⟩,
  ⟨3768080,4034153⟩,
  ⟨3767979,4034057⟩,
  ⟨3767877,4033961⟩,
  ⟨3767776,4033866⟩,
  ⟨3767674,4033770⟩,
  ⟨3767572,4033675⟩,
  ⟨3767471,4033579⟩,
  ⟨3767369,4033484⟩,
  ⟨3767268,4033389⟩,
  ⟨3767166,4033293⟩,
  ⟨3767065,4033198⟩,
  ⟨3766963,4033102⟩,
  ⟨3766862,4033007⟩
]

theorem screenA156000Block04896_04928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04896 screenA156000Boundary04928 screenA156000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4896 screenA156000Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04928_04960 : List CellEndpoint := [
  ⟨3766760,4032912⟩,
  ⟨3766659,4032816⟩,
  ⟨3766558,4032721⟩,
  ⟨3766456,4032626⟩,
  ⟨3766355,4032530⟩,
  ⟨3766253,4032435⟩,
  ⟨3766152,4032340⟩,
  ⟨3766051,4032245⟩,
  ⟨3765950,4032150⟩,
  ⟨3765848,4032054⟩,
  ⟨3765747,4031959⟩,
  ⟨3765646,4031864⟩,
  ⟨3765545,4031769⟩,
  ⟨3765443,4031674⟩,
  ⟨3765342,4031579⟩,
  ⟨3765241,4031484⟩,
  ⟨3765140,4031389⟩,
  ⟨3765039,4031293⟩,
  ⟨3764938,4031198⟩,
  ⟨3764836,4031103⟩,
  ⟨3764735,4031008⟩,
  ⟨3764634,4030913⟩,
  ⟨3764533,4030818⟩,
  ⟨3764432,4030724⟩,
  ⟨3764331,4030629⟩,
  ⟨3764230,4030534⟩,
  ⟨3764129,4030439⟩,
  ⟨3764028,4030344⟩,
  ⟨3763927,4030249⟩,
  ⟨3763827,4030154⟩,
  ⟨3763726,4030059⟩,
  ⟨3763625,4029965⟩
]

theorem screenA156000Block04928_04960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04928 screenA156000Boundary04960 screenA156000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4928 screenA156000Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04960_04992 : List CellEndpoint := [
  ⟨3763524,4029870⟩,
  ⟨3763423,4029775⟩,
  ⟨3763322,4029680⟩,
  ⟨3763221,4029585⟩,
  ⟨3763121,4029491⟩,
  ⟨3763020,4029396⟩,
  ⟨3762919,4029301⟩,
  ⟨3762818,4029207⟩,
  ⟨3762718,4029112⟩,
  ⟨3762617,4029017⟩,
  ⟨3762516,4028923⟩,
  ⟨3762416,4028828⟩,
  ⟨3762315,4028734⟩,
  ⟨3762214,4028639⟩,
  ⟨3762114,4028544⟩,
  ⟨3762013,4028450⟩,
  ⟨3761912,4028355⟩,
  ⟨3761812,4028261⟩,
  ⟨3761711,4028166⟩,
  ⟨3761611,4028072⟩,
  ⟨3761510,4027977⟩,
  ⟨3761410,4027883⟩,
  ⟨3761309,4027789⟩,
  ⟨3761209,4027694⟩,
  ⟨3761108,4027600⟩,
  ⟨3761008,4027505⟩,
  ⟨3760908,4027411⟩,
  ⟨3760807,4027317⟩,
  ⟨3760707,4027222⟩,
  ⟨3760607,4027128⟩,
  ⟨3760506,4027034⟩,
  ⟨3760406,4026940⟩
]

theorem screenA156000Block04960_04992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04960 screenA156000Boundary04992 screenA156000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4960 screenA156000Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04992_05024 : List CellEndpoint := [
  ⟨3760306,4026845⟩,
  ⟨3760205,4026751⟩,
  ⟨3760105,4026657⟩,
  ⟨3760005,4026563⟩,
  ⟨3759905,4026468⟩,
  ⟨3759804,4026374⟩,
  ⟨3759704,4026280⟩,
  ⟨3759604,4026186⟩,
  ⟨3759504,4026092⟩,
  ⟨3759404,4025998⟩,
  ⟨3759304,4025904⟩,
  ⟨3759203,4025810⟩,
  ⟨3759103,4025716⟩,
  ⟨3759003,4025622⟩,
  ⟨3758903,4025528⟩,
  ⟨3758803,4025434⟩,
  ⟨3758703,4025340⟩,
  ⟨3758603,4025246⟩,
  ⟨3758503,4025152⟩,
  ⟨3758403,4025058⟩,
  ⟨3758303,4024964⟩,
  ⟨3758203,4024870⟩,
  ⟨3758103,4024776⟩,
  ⟨3758004,4024682⟩,
  ⟨3757904,4024588⟩,
  ⟨3757804,4024495⟩,
  ⟨3757704,4024401⟩,
  ⟨3757604,4024307⟩,
  ⟨3757504,4024213⟩,
  ⟨3757405,4024119⟩,
  ⟨3757305,4024026⟩,
  ⟨3757205,4023932⟩
]

theorem screenA156000Block04992_05024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04992 screenA156000Boundary05024 screenA156000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4992 screenA156000Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05024_05056 : List CellEndpoint := [
  ⟨3757105,4023838⟩,
  ⟨3757006,4023745⟩,
  ⟨3756906,4023651⟩,
  ⟨3756806,4023557⟩,
  ⟨3756706,4023464⟩,
  ⟨3756607,4023370⟩,
  ⟨3756507,4023276⟩,
  ⟨3756408,4023183⟩,
  ⟨3756308,4023089⟩,
  ⟨3756208,4022996⟩,
  ⟨3756109,4022902⟩,
  ⟨3756009,4022808⟩,
  ⟨3755910,4022715⟩,
  ⟨3755810,4022621⟩,
  ⟨3755711,4022528⟩,
  ⟨3755611,4022435⟩,
  ⟨3755512,4022341⟩,
  ⟨3755412,4022248⟩,
  ⟨3755313,4022154⟩,
  ⟨3755214,4022061⟩,
  ⟨3755114,4021967⟩,
  ⟨3755015,4021874⟩,
  ⟨3754915,4021781⟩,
  ⟨3754816,4021687⟩,
  ⟨3754717,4021594⟩,
  ⟨3754617,4021501⟩,
  ⟨3754518,4021407⟩,
  ⟨3754419,4021314⟩,
  ⟨3754320,4021221⟩,
  ⟨3754220,4021128⟩,
  ⟨3754121,4021035⟩,
  ⟨3754022,4020941⟩
]

theorem screenA156000Block05024_05056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05024 screenA156000Boundary05056 screenA156000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5024 screenA156000Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05056_05088 : List CellEndpoint := [
  ⟨3753923,4020848⟩,
  ⟨3753824,4020755⟩,
  ⟨3753724,4020662⟩,
  ⟨3753625,4020569⟩,
  ⟨3753526,4020476⟩,
  ⟨3753427,4020382⟩,
  ⟨3753328,4020289⟩,
  ⟨3753229,4020196⟩,
  ⟨3753130,4020103⟩,
  ⟨3753031,4020010⟩,
  ⟨3752932,4019917⟩,
  ⟨3752833,4019824⟩,
  ⟨3752734,4019731⟩,
  ⟨3752635,4019638⟩,
  ⟨3752536,4019545⟩,
  ⟨3752437,4019452⟩,
  ⟨3752338,4019359⟩,
  ⟨3752239,4019267⟩,
  ⟨3752140,4019174⟩,
  ⟨3752042,4019081⟩,
  ⟨3751943,4018988⟩,
  ⟨3751844,4018895⟩,
  ⟨3751745,4018802⟩,
  ⟨3751646,4018709⟩,
  ⟨3751548,4018617⟩,
  ⟨3751449,4018524⟩,
  ⟨3751350,4018431⟩,
  ⟨3751251,4018338⟩,
  ⟨3751153,4018246⟩,
  ⟨3751054,4018153⟩,
  ⟨3750955,4018060⟩,
  ⟨3750857,4017968⟩
]

theorem screenA156000Block05056_05088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05056 screenA156000Boundary05088 screenA156000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5056 screenA156000Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05088_05120 : List CellEndpoint := [
  ⟨3750758,4017875⟩,
  ⟨3750659,4017782⟩,
  ⟨3750561,4017690⟩,
  ⟨3750462,4017597⟩,
  ⟨3750363,4017505⟩,
  ⟨3750265,4017412⟩,
  ⟨3750166,4017319⟩,
  ⟨3750068,4017227⟩,
  ⟨3749969,4017134⟩,
  ⟨3749871,4017042⟩,
  ⟨3749772,4016949⟩,
  ⟨3749674,4016857⟩,
  ⟨3749575,4016764⟩,
  ⟨3749477,4016672⟩,
  ⟨3749379,4016579⟩,
  ⟨3749280,4016487⟩,
  ⟨3749182,4016395⟩,
  ⟨3749084,4016302⟩,
  ⟨3748985,4016210⟩,
  ⟨3748887,4016118⟩,
  ⟨3748789,4016025⟩,
  ⟨3748690,4015933⟩,
  ⟨3748592,4015841⟩,
  ⟨3748494,4015748⟩,
  ⟨3748396,4015656⟩,
  ⟨3748297,4015564⟩,
  ⟨3748199,4015472⟩,
  ⟨3748101,4015379⟩,
  ⟨3748003,4015287⟩,
  ⟨3747905,4015195⟩,
  ⟨3747806,4015103⟩,
  ⟨3747708,4015011⟩
]

theorem screenA156000Block05088_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05088 screenA156000Boundary05120 screenA156000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5088 screenA156000Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04608_04672 : List CellEndpoint := screenA156000Rows04608_04640++screenA156000Rows04640_04672
theorem screenA156000Block04608_04672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04608 screenA156000Boundary04672 screenA156000Rows04608_04672 :=
  screenA156000Block04608_04640.append screenA156000Block04640_04672

def screenA156000Rows04672_04736 : List CellEndpoint := screenA156000Rows04672_04704++screenA156000Rows04704_04736
theorem screenA156000Block04672_04736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04672 screenA156000Boundary04736 screenA156000Rows04672_04736 :=
  screenA156000Block04672_04704.append screenA156000Block04704_04736

def screenA156000Rows04608_04736 : List CellEndpoint := screenA156000Rows04608_04672++screenA156000Rows04672_04736
theorem screenA156000Block04608_04736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04608 screenA156000Boundary04736 screenA156000Rows04608_04736 :=
  screenA156000Block04608_04672.append screenA156000Block04672_04736

def screenA156000Rows04736_04800 : List CellEndpoint := screenA156000Rows04736_04768++screenA156000Rows04768_04800
theorem screenA156000Block04736_04800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04736 screenA156000Boundary04800 screenA156000Rows04736_04800 :=
  screenA156000Block04736_04768.append screenA156000Block04768_04800

def screenA156000Rows04800_04864 : List CellEndpoint := screenA156000Rows04800_04832++screenA156000Rows04832_04864
theorem screenA156000Block04800_04864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04800 screenA156000Boundary04864 screenA156000Rows04800_04864 :=
  screenA156000Block04800_04832.append screenA156000Block04832_04864

def screenA156000Rows04736_04864 : List CellEndpoint := screenA156000Rows04736_04800++screenA156000Rows04800_04864
theorem screenA156000Block04736_04864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04736 screenA156000Boundary04864 screenA156000Rows04736_04864 :=
  screenA156000Block04736_04800.append screenA156000Block04800_04864

def screenA156000Rows04608_04864 : List CellEndpoint := screenA156000Rows04608_04736++screenA156000Rows04736_04864
theorem screenA156000Block04608_04864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04608 screenA156000Boundary04864 screenA156000Rows04608_04864 :=
  screenA156000Block04608_04736.append screenA156000Block04736_04864

def screenA156000Rows04864_04928 : List CellEndpoint := screenA156000Rows04864_04896++screenA156000Rows04896_04928
theorem screenA156000Block04864_04928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04864 screenA156000Boundary04928 screenA156000Rows04864_04928 :=
  screenA156000Block04864_04896.append screenA156000Block04896_04928

def screenA156000Rows04928_04992 : List CellEndpoint := screenA156000Rows04928_04960++screenA156000Rows04960_04992
theorem screenA156000Block04928_04992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04928 screenA156000Boundary04992 screenA156000Rows04928_04992 :=
  screenA156000Block04928_04960.append screenA156000Block04960_04992

def screenA156000Rows04864_04992 : List CellEndpoint := screenA156000Rows04864_04928++screenA156000Rows04928_04992
theorem screenA156000Block04864_04992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04864 screenA156000Boundary04992 screenA156000Rows04864_04992 :=
  screenA156000Block04864_04928.append screenA156000Block04928_04992

def screenA156000Rows04992_05056 : List CellEndpoint := screenA156000Rows04992_05024++screenA156000Rows05024_05056
theorem screenA156000Block04992_05056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04992 screenA156000Boundary05056 screenA156000Rows04992_05056 :=
  screenA156000Block04992_05024.append screenA156000Block05024_05056

def screenA156000Rows05056_05120 : List CellEndpoint := screenA156000Rows05056_05088++screenA156000Rows05088_05120
theorem screenA156000Block05056_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05056 screenA156000Boundary05120 screenA156000Rows05056_05120 :=
  screenA156000Block05056_05088.append screenA156000Block05088_05120

def screenA156000Rows04992_05120 : List CellEndpoint := screenA156000Rows04992_05056++screenA156000Rows05056_05120
theorem screenA156000Block04992_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04992 screenA156000Boundary05120 screenA156000Rows04992_05120 :=
  screenA156000Block04992_05056.append screenA156000Block05056_05120

def screenA156000Rows04864_05120 : List CellEndpoint := screenA156000Rows04864_04992++screenA156000Rows04992_05120
theorem screenA156000Block04864_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04864 screenA156000Boundary05120 screenA156000Rows04864_05120 :=
  screenA156000Block04864_04992.append screenA156000Block04992_05120

def screenA156000Rows04608_05120 : List CellEndpoint := screenA156000Rows04608_04864++screenA156000Rows04864_05120
theorem screenA156000Block04608_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04608 screenA156000Boundary05120 screenA156000Rows04608_05120 :=
  screenA156000Block04608_04864.append screenA156000Block04864_05120

end V8.RealModel.ScreenGrid
