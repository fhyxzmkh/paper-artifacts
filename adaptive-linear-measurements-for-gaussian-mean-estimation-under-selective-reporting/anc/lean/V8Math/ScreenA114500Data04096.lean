import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows04096_04128 : List CellEndpoint := [
  ⟨3775115,4040744⟩,
  ⟨3774993,4040630⟩,
  ⟨3774872,4040515⟩,
  ⟨3774750,4040401⟩,
  ⟨3774628,4040286⟩,
  ⟨3774507,4040172⟩,
  ⟨3774385,4040058⟩,
  ⟨3774264,4039943⟩,
  ⟨3774142,4039829⟩,
  ⟨3774021,4039715⟩,
  ⟨3773899,4039600⟩,
  ⟨3773778,4039486⟩,
  ⟨3773656,4039372⟩,
  ⟨3773535,4039258⟩,
  ⟨3773414,4039144⟩,
  ⟨3773292,4039030⟩,
  ⟨3773171,4038915⟩,
  ⟨3773050,4038801⟩,
  ⟨3772928,4038687⟩,
  ⟨3772807,4038573⟩,
  ⟨3772686,4038459⟩,
  ⟨3772565,4038345⟩,
  ⟨3772444,4038231⟩,
  ⟨3772323,4038117⟩,
  ⟨3772201,4038003⟩,
  ⟨3772080,4037890⟩,
  ⟨3771959,4037776⟩,
  ⟨3771838,4037662⟩,
  ⟨3771717,4037548⟩,
  ⟨3771596,4037434⟩,
  ⟨3771475,4037320⟩,
  ⟨3771354,4037207⟩
]

theorem screenA114500Block04096_04128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary04128 screenA114500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4096 screenA114500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04128_04160 : List CellEndpoint := [
  ⟨3771234,4037093⟩,
  ⟨3771113,4036979⟩,
  ⟨3770992,4036866⟩,
  ⟨3770871,4036752⟩,
  ⟨3770750,4036638⟩,
  ⟨3770630,4036525⟩,
  ⟨3770509,4036411⟩,
  ⟨3770388,4036298⟩,
  ⟨3770267,4036184⟩,
  ⟨3770147,4036071⟩,
  ⟨3770026,4035957⟩,
  ⟨3769906,4035844⟩,
  ⟨3769785,4035730⟩,
  ⟨3769664,4035617⟩,
  ⟨3769544,4035504⟩,
  ⟨3769423,4035390⟩,
  ⟨3769303,4035277⟩,
  ⟨3769182,4035164⟩,
  ⟨3769062,4035050⟩,
  ⟨3768942,4034937⟩,
  ⟨3768821,4034824⟩,
  ⟨3768701,4034711⟩,
  ⟨3768581,4034597⟩,
  ⟨3768460,4034484⟩,
  ⟨3768340,4034371⟩,
  ⟨3768220,4034258⟩,
  ⟨3768099,4034145⟩,
  ⟨3767979,4034032⟩,
  ⟨3767859,4033919⟩,
  ⟨3767739,4033806⟩,
  ⟨3767619,4033693⟩,
  ⟨3767499,4033580⟩
]

theorem screenA114500Block04128_04160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04128 screenA114500Boundary04160 screenA114500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4128 screenA114500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04160_04192 : List CellEndpoint := [
  ⟨3767379,4033467⟩,
  ⟨3767259,4033354⟩,
  ⟨3767139,4033241⟩,
  ⟨3767019,4033128⟩,
  ⟨3766899,4033015⟩,
  ⟨3766779,4032903⟩,
  ⟨3766659,4032790⟩,
  ⟨3766539,4032677⟩,
  ⟨3766419,4032564⟩,
  ⟨3766299,4032452⟩,
  ⟨3766179,4032339⟩,
  ⟨3766060,4032226⟩,
  ⟨3765940,4032114⟩,
  ⟨3765820,4032001⟩,
  ⟨3765700,4031888⟩,
  ⟨3765581,4031776⟩,
  ⟨3765461,4031663⟩,
  ⟨3765341,4031551⟩,
  ⟨3765222,4031438⟩,
  ⟨3765102,4031326⟩,
  ⟨3764983,4031213⟩,
  ⟨3764863,4031101⟩,
  ⟨3764744,4030989⟩,
  ⟨3764624,4030876⟩,
  ⟨3764505,4030764⟩,
  ⟨3764385,4030651⟩,
  ⟨3764266,4030539⟩,
  ⟨3764146,4030427⟩,
  ⟨3764027,4030315⟩,
  ⟨3763908,4030202⟩,
  ⟨3763788,4030090⟩,
  ⟨3763669,4029978⟩
]

theorem screenA114500Block04160_04192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04160 screenA114500Boundary04192 screenA114500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4160 screenA114500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04192_04224 : List CellEndpoint := [
  ⟨3763550,4029866⟩,
  ⟨3763431,4029754⟩,
  ⟨3763311,4029642⟩,
  ⟨3763192,4029529⟩,
  ⟨3763073,4029417⟩,
  ⟨3762954,4029305⟩,
  ⟨3762835,4029193⟩,
  ⟨3762716,4029081⟩,
  ⟨3762597,4028969⟩,
  ⟨3762478,4028857⟩,
  ⟨3762358,4028746⟩,
  ⟨3762239,4028634⟩,
  ⟨3762121,4028522⟩,
  ⟨3762002,4028410⟩,
  ⟨3761883,4028298⟩,
  ⟨3761764,4028186⟩,
  ⟨3761645,4028074⟩,
  ⟨3761526,4027963⟩,
  ⟨3761407,4027851⟩,
  ⟨3761288,4027739⟩,
  ⟨3761170,4027628⟩,
  ⟨3761051,4027516⟩,
  ⟨3760932,4027404⟩,
  ⟨3760814,4027293⟩,
  ⟨3760695,4027181⟩,
  ⟨3760576,4027070⟩,
  ⟨3760458,4026958⟩,
  ⟨3760339,4026846⟩,
  ⟨3760220,4026735⟩,
  ⟨3760102,4026623⟩,
  ⟨3759983,4026512⟩,
  ⟨3759865,4026401⟩
]

theorem screenA114500Block04192_04224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04192 screenA114500Boundary04224 screenA114500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4192 screenA114500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04224_04256 : List CellEndpoint := [
  ⟨3759746,4026289⟩,
  ⟨3759628,4026178⟩,
  ⟨3759510,4026066⟩,
  ⟨3759391,4025955⟩,
  ⟨3759273,4025844⟩,
  ⟨3759154,4025733⟩,
  ⟨3759036,4025621⟩,
  ⟨3758918,4025510⟩,
  ⟨3758800,4025399⟩,
  ⟨3758681,4025288⟩,
  ⟨3758563,4025176⟩,
  ⟨3758445,4025065⟩,
  ⟨3758327,4024954⟩,
  ⟨3758209,4024843⟩,
  ⟨3758090,4024732⟩,
  ⟨3757972,4024621⟩,
  ⟨3757854,4024510⟩,
  ⟨3757736,4024399⟩,
  ⟨3757618,4024288⟩,
  ⟨3757500,4024177⟩,
  ⟨3757382,4024066⟩,
  ⟨3757264,4023955⟩,
  ⟨3757146,4023844⟩,
  ⟨3757028,4023733⟩,
  ⟨3756911,4023623⟩,
  ⟨3756793,4023512⟩,
  ⟨3756675,4023401⟩,
  ⟨3756557,4023290⟩,
  ⟨3756439,4023179⟩,
  ⟨3756322,4023069⟩,
  ⟨3756204,4022958⟩,
  ⟨3756086,4022847⟩
]

theorem screenA114500Block04224_04256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04224 screenA114500Boundary04256 screenA114500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4224 screenA114500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04256_04288 : List CellEndpoint := [
  ⟨3755968,4022737⟩,
  ⟨3755851,4022626⟩,
  ⟨3755733,4022515⟩,
  ⟨3755615,4022405⟩,
  ⟨3755498,4022294⟩,
  ⟨3755380,4022184⟩,
  ⟨3755263,4022073⟩,
  ⟨3755145,4021963⟩,
  ⟨3755028,4021852⟩,
  ⟨3754910,4021742⟩,
  ⟨3754793,4021631⟩,
  ⟨3754675,4021521⟩,
  ⟨3754558,4021411⟩,
  ⟨3754441,4021300⟩,
  ⟨3754323,4021190⟩,
  ⟨3754206,4021080⟩,
  ⟨3754089,4020969⟩,
  ⟨3753971,4020859⟩,
  ⟨3753854,4020749⟩,
  ⟨3753737,4020639⟩,
  ⟨3753620,4020529⟩,
  ⟨3753503,4020418⟩,
  ⟨3753385,4020308⟩,
  ⟨3753268,4020198⟩,
  ⟨3753151,4020088⟩,
  ⟨3753034,4019978⟩,
  ⟨3752917,4019868⟩,
  ⟨3752800,4019758⟩,
  ⟨3752683,4019648⟩,
  ⟨3752566,4019538⟩,
  ⟨3752449,4019428⟩,
  ⟨3752332,4019318⟩
]

theorem screenA114500Block04256_04288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04256 screenA114500Boundary04288 screenA114500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4256 screenA114500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04288_04320 : List CellEndpoint := [
  ⟨3752215,4019208⟩,
  ⟨3752098,4019098⟩,
  ⟨3751981,4018988⟩,
  ⟨3751865,4018878⟩,
  ⟨3751748,4018769⟩,
  ⟨3751631,4018659⟩,
  ⟨3751514,4018549⟩,
  ⟨3751398,4018439⟩,
  ⟨3751281,4018330⟩,
  ⟨3751164,4018220⟩,
  ⟨3751047,4018110⟩,
  ⟨3750931,4018001⟩,
  ⟨3750814,4017891⟩,
  ⟨3750698,4017781⟩,
  ⟨3750581,4017672⟩,
  ⟨3750464,4017562⟩,
  ⟨3750348,4017453⟩,
  ⟨3750231,4017343⟩,
  ⟨3750115,4017234⟩,
  ⟨3749998,4017124⟩,
  ⟨3749882,4017015⟩,
  ⟨3749766,4016905⟩,
  ⟨3749649,4016796⟩,
  ⟨3749533,4016686⟩,
  ⟨3749416,4016577⟩,
  ⟨3749300,4016468⟩,
  ⟨3749184,4016358⟩,
  ⟨3749068,4016249⟩,
  ⟨3748951,4016140⟩,
  ⟨3748835,4016030⟩,
  ⟨3748719,4015921⟩,
  ⟨3748603,4015812⟩
]

theorem screenA114500Block04288_04320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04288 screenA114500Boundary04320 screenA114500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4288 screenA114500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04320_04352 : List CellEndpoint := [
  ⟨3748487,4015703⟩,
  ⟨3748370,4015594⟩,
  ⟨3748254,4015485⟩,
  ⟨3748138,4015375⟩,
  ⟨3748022,4015266⟩,
  ⟨3747906,4015157⟩,
  ⟨3747790,4015048⟩,
  ⟨3747674,4014939⟩,
  ⟨3747558,4014830⟩,
  ⟨3747442,4014721⟩,
  ⟨3747326,4014612⟩,
  ⟨3747210,4014503⟩,
  ⟨3747095,4014394⟩,
  ⟨3746979,4014285⟩,
  ⟨3746863,4014177⟩,
  ⟨3746747,4014068⟩,
  ⟨3746631,4013959⟩,
  ⟨3746516,4013850⟩,
  ⟨3746400,4013741⟩,
  ⟨3746284,4013633⟩,
  ⟨3746169,4013524⟩,
  ⟨3746053,4013415⟩,
  ⟨3745937,4013306⟩,
  ⟨3745822,4013198⟩,
  ⟨3745706,4013089⟩,
  ⟨3745590,4012981⟩,
  ⟨3745475,4012872⟩,
  ⟨3745359,4012763⟩,
  ⟨3745244,4012655⟩,
  ⟨3745128,4012546⟩,
  ⟨3745013,4012438⟩,
  ⟨3744898,4012329⟩
]

theorem screenA114500Block04320_04352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04320 screenA114500Boundary04352 screenA114500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4320 screenA114500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04352_04384 : List CellEndpoint := [
  ⟨3744782,4012221⟩,
  ⟨3744667,4012112⟩,
  ⟨3744551,4012004⟩,
  ⟨3744436,4011896⟩,
  ⟨3744321,4011787⟩,
  ⟨3744205,4011679⟩,
  ⟨3744090,4011570⟩,
  ⟨3743975,4011462⟩,
  ⟨3743860,4011354⟩,
  ⟨3743745,4011246⟩,
  ⟨3743629,4011137⟩,
  ⟨3743514,4011029⟩,
  ⟨3743399,4010921⟩,
  ⟨3743284,4010813⟩,
  ⟨3743169,4010705⟩,
  ⟨3743054,4010596⟩,
  ⟨3742939,4010488⟩,
  ⟨3742824,4010380⟩,
  ⟨3742709,4010272⟩,
  ⟨3742594,4010164⟩,
  ⟨3742479,4010056⟩,
  ⟨3742364,4009948⟩,
  ⟨3742249,4009840⟩,
  ⟨3742134,4009732⟩,
  ⟨3742019,4009624⟩,
  ⟨3741905,4009516⟩,
  ⟨3741790,4009408⟩,
  ⟨3741675,4009301⟩,
  ⟨3741560,4009193⟩,
  ⟨3741446,4009085⟩,
  ⟨3741331,4008977⟩,
  ⟨3741216,4008869⟩
]

theorem screenA114500Block04352_04384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04352 screenA114500Boundary04384 screenA114500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4352 screenA114500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04384_04416 : List CellEndpoint := [
  ⟨3741102,4008762⟩,
  ⟨3740987,4008654⟩,
  ⟨3740872,4008546⟩,
  ⟨3740758,4008438⟩,
  ⟨3740643,4008331⟩,
  ⟨3740529,4008223⟩,
  ⟨3740414,4008115⟩,
  ⟨3740300,4008008⟩,
  ⟨3740185,4007900⟩,
  ⟨3740071,4007793⟩,
  ⟨3739956,4007685⟩,
  ⟨3739842,4007578⟩,
  ⟨3739727,4007470⟩,
  ⟨3739613,4007363⟩,
  ⟨3739499,4007255⟩,
  ⟨3739384,4007148⟩,
  ⟨3739270,4007040⟩,
  ⟨3739156,4006933⟩,
  ⟨3739042,4006826⟩,
  ⟨3738927,4006718⟩,
  ⟨3738813,4006611⟩,
  ⟨3738699,4006504⟩,
  ⟨3738585,4006396⟩,
  ⟨3738471,4006289⟩,
  ⟨3738357,4006182⟩,
  ⟨3738242,4006075⟩,
  ⟨3738128,4005967⟩,
  ⟨3738014,4005860⟩,
  ⟨3737900,4005753⟩,
  ⟨3737786,4005646⟩,
  ⟨3737672,4005539⟩,
  ⟨3737558,4005432⟩
]

theorem screenA114500Block04384_04416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04384 screenA114500Boundary04416 screenA114500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4384 screenA114500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04416_04448 : List CellEndpoint := [
  ⟨3737444,4005325⟩,
  ⟨3737331,4005218⟩,
  ⟨3737217,4005111⟩,
  ⟨3737103,4005004⟩,
  ⟨3736989,4004897⟩,
  ⟨3736875,4004790⟩,
  ⟨3736761,4004683⟩,
  ⟨3736648,4004576⟩,
  ⟨3736534,4004469⟩,
  ⟨3736420,4004362⟩,
  ⟨3736306,4004255⟩,
  ⟨3736193,4004148⟩,
  ⟨3736079,4004042⟩,
  ⟨3735965,4003935⟩,
  ⟨3735852,4003828⟩,
  ⟨3735738,4003721⟩,
  ⟨3735625,4003615⟩,
  ⟨3735511,4003508⟩,
  ⟨3735398,4003401⟩,
  ⟨3735284,4003295⟩,
  ⟨3735171,4003188⟩,
  ⟨3735057,4003081⟩,
  ⟨3734944,4002975⟩,
  ⟨3734830,4002868⟩,
  ⟨3734717,4002762⟩,
  ⟨3734603,4002655⟩,
  ⟨3734490,4002549⟩,
  ⟨3734377,4002442⟩,
  ⟨3734264,4002336⟩,
  ⟨3734150,4002229⟩,
  ⟨3734037,4002123⟩,
  ⟨3733924,4002017⟩
]

theorem screenA114500Block04416_04448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04416 screenA114500Boundary04448 screenA114500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4416 screenA114500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04448_04480 : List CellEndpoint := [
  ⟨3733811,4001910⟩,
  ⟨3733697,4001804⟩,
  ⟨3733584,4001697⟩,
  ⟨3733471,4001591⟩,
  ⟨3733358,4001485⟩,
  ⟨3733245,4001379⟩,
  ⟨3733132,4001272⟩,
  ⟨3733019,4001166⟩,
  ⟨3732906,4001060⟩,
  ⟨3732793,4000954⟩,
  ⟨3732680,4000848⟩,
  ⟨3732567,4000741⟩,
  ⟨3732454,4000635⟩,
  ⟨3732341,4000529⟩,
  ⟨3732228,4000423⟩,
  ⟨3732115,4000317⟩,
  ⟨3732002,4000211⟩,
  ⟨3731889,4000105⟩,
  ⟨3731777,3999999⟩,
  ⟨3731664,3999893⟩,
  ⟨3731551,3999787⟩,
  ⟨3731438,3999681⟩,
  ⟨3731325,3999575⟩,
  ⟨3731213,3999469⟩,
  ⟨3731100,3999364⟩,
  ⟨3730987,3999258⟩,
  ⟨3730875,3999152⟩,
  ⟨3730762,3999046⟩,
  ⟨3730650,3998940⟩,
  ⟨3730537,3998835⟩,
  ⟨3730424,3998729⟩,
  ⟨3730312,3998623⟩
]

theorem screenA114500Block04448_04480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04448 screenA114500Boundary04480 screenA114500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4448 screenA114500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04480_04512 : List CellEndpoint := [
  ⟨3730199,3998517⟩,
  ⟨3730087,3998412⟩,
  ⟨3729975,3998306⟩,
  ⟨3729862,3998200⟩,
  ⟨3729750,3998095⟩,
  ⟨3729637,3997989⟩,
  ⟨3729525,3997884⟩,
  ⟨3729413,3997778⟩,
  ⟨3729300,3997673⟩,
  ⟨3729188,3997567⟩,
  ⟨3729076,3997462⟩,
  ⟨3728963,3997356⟩,
  ⟨3728851,3997251⟩,
  ⟨3728739,3997145⟩,
  ⟨3728627,3997040⟩,
  ⟨3728515,3996935⟩,
  ⟨3728402,3996829⟩,
  ⟨3728290,3996724⟩,
  ⟨3728178,3996619⟩,
  ⟨3728066,3996513⟩,
  ⟨3727954,3996408⟩,
  ⟨3727842,3996303⟩,
  ⟨3727730,3996197⟩,
  ⟨3727618,3996092⟩,
  ⟨3727506,3995987⟩,
  ⟨3727394,3995882⟩,
  ⟨3727282,3995777⟩,
  ⟨3727170,3995672⟩,
  ⟨3727058,3995567⟩,
  ⟨3726946,3995461⟩,
  ⟨3726835,3995356⟩,
  ⟨3726723,3995251⟩
]

theorem screenA114500Block04480_04512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04480 screenA114500Boundary04512 screenA114500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4480 screenA114500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04512_04544 : List CellEndpoint := [
  ⟨3726611,3995146⟩,
  ⟨3726499,3995041⟩,
  ⟨3726387,3994936⟩,
  ⟨3726276,3994831⟩,
  ⟨3726164,3994726⟩,
  ⟨3726052,3994621⟩,
  ⟨3725941,3994517⟩,
  ⟨3725829,3994412⟩,
  ⟨3725717,3994307⟩,
  ⟨3725606,3994202⟩,
  ⟨3725494,3994097⟩,
  ⟨3725383,3993992⟩,
  ⟨3725271,3993888⟩,
  ⟨3725160,3993783⟩,
  ⟨3725048,3993678⟩,
  ⟨3724937,3993573⟩,
  ⟨3724825,3993469⟩,
  ⟨3724714,3993364⟩,
  ⟨3724602,3993259⟩,
  ⟨3724491,3993155⟩,
  ⟨3724379,3993050⟩,
  ⟨3724268,3992946⟩,
  ⟨3724157,3992841⟩,
  ⟨3724045,3992736⟩,
  ⟨3723934,3992632⟩,
  ⟨3723823,3992527⟩,
  ⟨3723712,3992423⟩,
  ⟨3723600,3992318⟩,
  ⟨3723489,3992214⟩,
  ⟨3723378,3992110⟩,
  ⟨3723267,3992005⟩,
  ⟨3723156,3991901⟩
]

theorem screenA114500Block04512_04544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04512 screenA114500Boundary04544 screenA114500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4512 screenA114500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04544_04576 : List CellEndpoint := [
  ⟨3723045,3991796⟩,
  ⟨3722934,3991692⟩,
  ⟨3722823,3991588⟩,
  ⟨3722711,3991483⟩,
  ⟨3722600,3991379⟩,
  ⟨3722489,3991275⟩,
  ⟨3722378,3991171⟩,
  ⟨3722268,3991066⟩,
  ⟨3722157,3990962⟩,
  ⟨3722046,3990858⟩,
  ⟨3721935,3990754⟩,
  ⟨3721824,3990650⟩,
  ⟨3721713,3990546⟩,
  ⟨3721602,3990442⟩,
  ⟨3721491,3990337⟩,
  ⟨3721381,3990233⟩,
  ⟨3721270,3990129⟩,
  ⟨3721159,3990025⟩,
  ⟨3721048,3989921⟩,
  ⟨3720938,3989817⟩,
  ⟨3720827,3989713⟩,
  ⟨3720716,3989610⟩,
  ⟨3720606,3989506⟩,
  ⟨3720495,3989402⟩,
  ⟨3720384,3989298⟩,
  ⟨3720274,3989194⟩,
  ⟨3720163,3989090⟩,
  ⟨3720053,3988986⟩,
  ⟨3719942,3988883⟩,
  ⟨3719832,3988779⟩,
  ⟨3719721,3988675⟩,
  ⟨3719611,3988571⟩
]

theorem screenA114500Block04544_04576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04544 screenA114500Boundary04576 screenA114500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4544 screenA114500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04576_04608 : List CellEndpoint := [
  ⟨3719500,3988468⟩,
  ⟨3719390,3988364⟩,
  ⟨3719280,3988260⟩,
  ⟨3719169,3988157⟩,
  ⟨3719059,3988053⟩,
  ⟨3718949,3987949⟩,
  ⟨3718838,3987846⟩,
  ⟨3718728,3987742⟩,
  ⟨3718618,3987639⟩,
  ⟨3718507,3987535⟩,
  ⟨3718397,3987432⟩,
  ⟨3718287,3987328⟩,
  ⟨3718177,3987225⟩,
  ⟨3718067,3987121⟩,
  ⟨3717957,3987018⟩,
  ⟨3717846,3986914⟩,
  ⟨3717736,3986811⟩,
  ⟨3717626,3986708⟩,
  ⟨3717516,3986604⟩,
  ⟨3717406,3986501⟩,
  ⟨3717296,3986398⟩,
  ⟨3717186,3986294⟩,
  ⟨3717076,3986191⟩,
  ⟨3716966,3986088⟩,
  ⟨3716856,3985985⟩,
  ⟨3716746,3985881⟩,
  ⟨3716637,3985778⟩,
  ⟨3716527,3985675⟩,
  ⟨3716417,3985572⟩,
  ⟨3716307,3985469⟩,
  ⟨3716197,3985366⟩,
  ⟨3716087,3985262⟩
]

theorem screenA114500Block04576_04608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04576 screenA114500Boundary04608 screenA114500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4576 screenA114500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04096_04160 : List CellEndpoint := screenA114500Rows04096_04128++screenA114500Rows04128_04160
theorem screenA114500Block04096_04160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary04160 screenA114500Rows04096_04160 :=
  screenA114500Block04096_04128.append screenA114500Block04128_04160

def screenA114500Rows04160_04224 : List CellEndpoint := screenA114500Rows04160_04192++screenA114500Rows04192_04224
theorem screenA114500Block04160_04224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04160 screenA114500Boundary04224 screenA114500Rows04160_04224 :=
  screenA114500Block04160_04192.append screenA114500Block04192_04224

def screenA114500Rows04096_04224 : List CellEndpoint := screenA114500Rows04096_04160++screenA114500Rows04160_04224
theorem screenA114500Block04096_04224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary04224 screenA114500Rows04096_04224 :=
  screenA114500Block04096_04160.append screenA114500Block04160_04224

def screenA114500Rows04224_04288 : List CellEndpoint := screenA114500Rows04224_04256++screenA114500Rows04256_04288
theorem screenA114500Block04224_04288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04224 screenA114500Boundary04288 screenA114500Rows04224_04288 :=
  screenA114500Block04224_04256.append screenA114500Block04256_04288

def screenA114500Rows04288_04352 : List CellEndpoint := screenA114500Rows04288_04320++screenA114500Rows04320_04352
theorem screenA114500Block04288_04352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04288 screenA114500Boundary04352 screenA114500Rows04288_04352 :=
  screenA114500Block04288_04320.append screenA114500Block04320_04352

def screenA114500Rows04224_04352 : List CellEndpoint := screenA114500Rows04224_04288++screenA114500Rows04288_04352
theorem screenA114500Block04224_04352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04224 screenA114500Boundary04352 screenA114500Rows04224_04352 :=
  screenA114500Block04224_04288.append screenA114500Block04288_04352

def screenA114500Rows04096_04352 : List CellEndpoint := screenA114500Rows04096_04224++screenA114500Rows04224_04352
theorem screenA114500Block04096_04352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary04352 screenA114500Rows04096_04352 :=
  screenA114500Block04096_04224.append screenA114500Block04224_04352

def screenA114500Rows04352_04416 : List CellEndpoint := screenA114500Rows04352_04384++screenA114500Rows04384_04416
theorem screenA114500Block04352_04416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04352 screenA114500Boundary04416 screenA114500Rows04352_04416 :=
  screenA114500Block04352_04384.append screenA114500Block04384_04416

def screenA114500Rows04416_04480 : List CellEndpoint := screenA114500Rows04416_04448++screenA114500Rows04448_04480
theorem screenA114500Block04416_04480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04416 screenA114500Boundary04480 screenA114500Rows04416_04480 :=
  screenA114500Block04416_04448.append screenA114500Block04448_04480

def screenA114500Rows04352_04480 : List CellEndpoint := screenA114500Rows04352_04416++screenA114500Rows04416_04480
theorem screenA114500Block04352_04480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04352 screenA114500Boundary04480 screenA114500Rows04352_04480 :=
  screenA114500Block04352_04416.append screenA114500Block04416_04480

def screenA114500Rows04480_04544 : List CellEndpoint := screenA114500Rows04480_04512++screenA114500Rows04512_04544
theorem screenA114500Block04480_04544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04480 screenA114500Boundary04544 screenA114500Rows04480_04544 :=
  screenA114500Block04480_04512.append screenA114500Block04512_04544

def screenA114500Rows04544_04608 : List CellEndpoint := screenA114500Rows04544_04576++screenA114500Rows04576_04608
theorem screenA114500Block04544_04608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04544 screenA114500Boundary04608 screenA114500Rows04544_04608 :=
  screenA114500Block04544_04576.append screenA114500Block04576_04608

def screenA114500Rows04480_04608 : List CellEndpoint := screenA114500Rows04480_04544++screenA114500Rows04544_04608
theorem screenA114500Block04480_04608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04480 screenA114500Boundary04608 screenA114500Rows04480_04608 :=
  screenA114500Block04480_04544.append screenA114500Block04544_04608

def screenA114500Rows04352_04608 : List CellEndpoint := screenA114500Rows04352_04480++screenA114500Rows04480_04608
theorem screenA114500Block04352_04608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04352 screenA114500Boundary04608 screenA114500Rows04352_04608 :=
  screenA114500Block04352_04480.append screenA114500Block04480_04608

def screenA114500Rows04096_04608 : List CellEndpoint := screenA114500Rows04096_04352++screenA114500Rows04352_04608
theorem screenA114500Block04096_04608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary04608 screenA114500Rows04096_04608 :=
  screenA114500Block04096_04352.append screenA114500Block04352_04608

end V8.RealModel.ScreenGrid
