import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows04096_04128 : List CellEndpoint := [
  ⟨3769174,4035157⟩,
  ⟨3769052,4035043⟩,
  ⟨3768931,4034928⟩,
  ⟨3768809,4034813⟩,
  ⟨3768687,4034699⟩,
  ⟨3768565,4034584⟩,
  ⟨3768443,4034470⟩,
  ⟨3768322,4034355⟩,
  ⟨3768200,4034241⟩,
  ⟨3768078,4034126⟩,
  ⟨3767957,4034012⟩,
  ⟨3767835,4033898⟩,
  ⟨3767714,4033783⟩,
  ⟨3767592,4033669⟩,
  ⟨3767470,4033555⟩,
  ⟨3767349,4033440⟩,
  ⟨3767228,4033326⟩,
  ⟨3767106,4033212⟩,
  ⟨3766985,4033098⟩,
  ⟨3766863,4032984⟩,
  ⟨3766742,4032869⟩,
  ⟨3766621,4032755⟩,
  ⟨3766499,4032641⟩,
  ⟨3766378,4032527⟩,
  ⟨3766257,4032413⟩,
  ⟨3766135,4032299⟩,
  ⟨3766014,4032185⟩,
  ⟨3765893,4032071⟩,
  ⟨3765772,4031957⟩,
  ⟨3765651,4031843⟩,
  ⟨3765530,4031729⟩,
  ⟨3765408,4031615⟩
]

theorem screenA111900Block04096_04128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04096 screenA111900Boundary04128 screenA111900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4096 screenA111900Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04128_04160 : List CellEndpoint := [
  ⟨3765287,4031501⟩,
  ⟨3765166,4031388⟩,
  ⟨3765045,4031274⟩,
  ⟨3764924,4031160⟩,
  ⟨3764803,4031046⟩,
  ⟨3764682,4030932⟩,
  ⟨3764562,4030819⟩,
  ⟨3764441,4030705⟩,
  ⟨3764320,4030591⟩,
  ⟨3764199,4030478⟩,
  ⟨3764078,4030364⟩,
  ⟨3763957,4030251⟩,
  ⟨3763837,4030137⟩,
  ⟨3763716,4030023⟩,
  ⟨3763595,4029910⟩,
  ⟨3763475,4029796⟩,
  ⟨3763354,4029683⟩,
  ⟨3763233,4029570⟩,
  ⟨3763113,4029456⟩,
  ⟨3762992,4029343⟩,
  ⟨3762872,4029229⟩,
  ⟨3762751,4029116⟩,
  ⟨3762631,4029003⟩,
  ⟨3762510,4028889⟩,
  ⟨3762390,4028776⟩,
  ⟨3762269,4028663⟩,
  ⟨3762149,4028550⟩,
  ⟨3762028,4028436⟩,
  ⟨3761908,4028323⟩,
  ⟨3761788,4028210⟩,
  ⟨3761667,4028097⟩,
  ⟨3761547,4027984⟩
]

theorem screenA111900Block04128_04160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04128 screenA111900Boundary04160 screenA111900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4128 screenA111900Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04160_04192 : List CellEndpoint := [
  ⟨3761427,4027871⟩,
  ⟨3761307,4027758⟩,
  ⟨3761187,4027645⟩,
  ⟨3761066,4027532⟩,
  ⟨3760946,4027419⟩,
  ⟨3760826,4027306⟩,
  ⟨3760706,4027193⟩,
  ⟨3760586,4027080⟩,
  ⟨3760466,4026967⟩,
  ⟨3760346,4026854⟩,
  ⟨3760226,4026741⟩,
  ⟨3760106,4026629⟩,
  ⟨3759986,4026516⟩,
  ⟨3759866,4026403⟩,
  ⟨3759746,4026290⟩,
  ⟨3759626,4026178⟩,
  ⟨3759507,4026065⟩,
  ⟨3759387,4025952⟩,
  ⟨3759267,4025840⟩,
  ⟨3759147,4025727⟩,
  ⟨3759027,4025614⟩,
  ⟨3758908,4025502⟩,
  ⟨3758788,4025389⟩,
  ⟨3758668,4025277⟩,
  ⟨3758549,4025164⟩,
  ⟨3758429,4025052⟩,
  ⟨3758310,4024939⟩,
  ⟨3758190,4024827⟩,
  ⟨3758070,4024715⟩,
  ⟨3757951,4024602⟩,
  ⟨3757831,4024490⟩,
  ⟨3757712,4024377⟩
]

theorem screenA111900Block04160_04192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04160 screenA111900Boundary04192 screenA111900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4160 screenA111900Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04192_04224 : List CellEndpoint := [
  ⟨3757593,4024265⟩,
  ⟨3757473,4024153⟩,
  ⟨3757354,4024041⟩,
  ⟨3757234,4023928⟩,
  ⟨3757115,4023816⟩,
  ⟨3756996,4023704⟩,
  ⟨3756876,4023592⟩,
  ⟨3756757,4023480⟩,
  ⟨3756638,4023368⟩,
  ⟨3756519,4023256⟩,
  ⟨3756400,4023143⟩,
  ⟨3756280,4023031⟩,
  ⟨3756161,4022919⟩,
  ⟨3756042,4022807⟩,
  ⟨3755923,4022695⟩,
  ⟨3755804,4022584⟩,
  ⟨3755685,4022472⟩,
  ⟨3755566,4022360⟩,
  ⟨3755447,4022248⟩,
  ⟨3755328,4022136⟩,
  ⟨3755209,4022024⟩,
  ⟨3755090,4021912⟩,
  ⟨3754971,4021801⟩,
  ⟨3754852,4021689⟩,
  ⟨3754734,4021577⟩,
  ⟨3754615,4021465⟩,
  ⟨3754496,4021354⟩,
  ⟨3754377,4021242⟩,
  ⟨3754259,4021130⟩,
  ⟨3754140,4021019⟩,
  ⟨3754021,4020907⟩,
  ⟨3753902,4020796⟩
]

theorem screenA111900Block04192_04224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04192 screenA111900Boundary04224 screenA111900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4192 screenA111900Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04224_04256 : List CellEndpoint := [
  ⟨3753784,4020684⟩,
  ⟨3753665,4020573⟩,
  ⟨3753547,4020461⟩,
  ⟨3753428,4020350⟩,
  ⟨3753309,4020238⟩,
  ⟨3753191,4020127⟩,
  ⟨3753072,4020015⟩,
  ⟨3752954,4019904⟩,
  ⟨3752836,4019793⟩,
  ⟨3752717,4019681⟩,
  ⟨3752599,4019570⟩,
  ⟨3752480,4019459⟩,
  ⟨3752362,4019347⟩,
  ⟨3752244,4019236⟩,
  ⟨3752125,4019125⟩,
  ⟨3752007,4019014⟩,
  ⟨3751889,4018903⟩,
  ⟨3751771,4018791⟩,
  ⟨3751653,4018680⟩,
  ⟨3751534,4018569⟩,
  ⟨3751416,4018458⟩,
  ⟨3751298,4018347⟩,
  ⟨3751180,4018236⟩,
  ⟨3751062,4018125⟩,
  ⟨3750944,4018014⟩,
  ⟨3750826,4017903⟩,
  ⟨3750708,4017792⟩,
  ⟨3750590,4017681⟩,
  ⟨3750472,4017570⟩,
  ⟨3750354,4017460⟩,
  ⟨3750236,4017349⟩,
  ⟨3750118,4017238⟩
]

theorem screenA111900Block04224_04256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04224 screenA111900Boundary04256 screenA111900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4224 screenA111900Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04256_04288 : List CellEndpoint := [
  ⟨3750000,4017127⟩,
  ⟨3749882,4017016⟩,
  ⟨3749765,4016906⟩,
  ⟨3749647,4016795⟩,
  ⟨3749529,4016684⟩,
  ⟨3749411,4016573⟩,
  ⟨3749294,4016463⟩,
  ⟨3749176,4016352⟩,
  ⟨3749058,4016242⟩,
  ⟨3748941,4016131⟩,
  ⟨3748823,4016020⟩,
  ⟨3748706,4015910⟩,
  ⟨3748588,4015799⟩,
  ⟨3748470,4015689⟩,
  ⟨3748353,4015578⟩,
  ⟨3748235,4015468⟩,
  ⟨3748118,4015358⟩,
  ⟨3748000,4015247⟩,
  ⟨3747883,4015137⟩,
  ⟨3747766,4015026⟩,
  ⟨3747648,4014916⟩,
  ⟨3747531,4014806⟩,
  ⟨3747414,4014696⟩,
  ⟨3747296,4014585⟩,
  ⟨3747179,4014475⟩,
  ⟨3747062,4014365⟩,
  ⟨3746945,4014255⟩,
  ⟨3746827,4014144⟩,
  ⟨3746710,4014034⟩,
  ⟨3746593,4013924⟩,
  ⟨3746476,4013814⟩,
  ⟨3746359,4013704⟩
]

theorem screenA111900Block04256_04288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04256 screenA111900Boundary04288 screenA111900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4256 screenA111900Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04288_04320 : List CellEndpoint := [
  ⟨3746242,4013594⟩,
  ⟨3746125,4013484⟩,
  ⟨3746008,4013374⟩,
  ⟨3745891,4013264⟩,
  ⟨3745774,4013154⟩,
  ⟨3745657,4013044⟩,
  ⟨3745540,4012934⟩,
  ⟨3745423,4012824⟩,
  ⟨3745306,4012714⟩,
  ⟨3745189,4012605⟩,
  ⟨3745072,4012495⟩,
  ⟨3744955,4012385⟩,
  ⟨3744839,4012275⟩,
  ⟨3744722,4012165⟩,
  ⟨3744605,4012056⟩,
  ⟨3744488,4011946⟩,
  ⟨3744372,4011836⟩,
  ⟨3744255,4011727⟩,
  ⟨3744138,4011617⟩,
  ⟨3744022,4011507⟩,
  ⟨3743905,4011398⟩,
  ⟨3743789,4011288⟩,
  ⟨3743672,4011179⟩,
  ⟨3743555,4011069⟩,
  ⟨3743439,4010960⟩,
  ⟨3743322,4010850⟩,
  ⟨3743206,4010741⟩,
  ⟨3743090,4010631⟩,
  ⟨3742973,4010522⟩,
  ⟨3742857,4010412⟩,
  ⟨3742740,4010303⟩,
  ⟨3742624,4010194⟩
]

theorem screenA111900Block04288_04320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04288 screenA111900Boundary04320 screenA111900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4288 screenA111900Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04320_04352 : List CellEndpoint := [
  ⟨3742508,4010084⟩,
  ⟨3742391,4009975⟩,
  ⟨3742275,4009866⟩,
  ⟨3742159,4009757⟩,
  ⟨3742043,4009647⟩,
  ⟨3741926,4009538⟩,
  ⟨3741810,4009429⟩,
  ⟨3741694,4009320⟩,
  ⟨3741578,4009211⟩,
  ⟨3741462,4009101⟩,
  ⟨3741346,4008992⟩,
  ⟨3741230,4008883⟩,
  ⟨3741114,4008774⟩,
  ⟨3740998,4008665⟩,
  ⟨3740882,4008556⟩,
  ⟨3740766,4008447⟩,
  ⟨3740650,4008338⟩,
  ⟨3740534,4008229⟩,
  ⟨3740418,4008120⟩,
  ⟨3740302,4008011⟩,
  ⟨3740186,4007903⟩,
  ⟨3740070,4007794⟩,
  ⟨3739955,4007685⟩,
  ⟨3739839,4007576⟩,
  ⟨3739723,4007467⟩,
  ⟨3739607,4007359⟩,
  ⟨3739492,4007250⟩,
  ⟨3739376,4007141⟩,
  ⟨3739260,4007032⟩,
  ⟨3739145,4006924⟩,
  ⟨3739029,4006815⟩,
  ⟨3738913,4006706⟩
]

theorem screenA111900Block04320_04352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04320 screenA111900Boundary04352 screenA111900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4320 screenA111900Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04352_04384 : List CellEndpoint := [
  ⟨3738798,4006598⟩,
  ⟨3738682,4006489⟩,
  ⟨3738567,4006381⟩,
  ⟨3738451,4006272⟩,
  ⟨3738336,4006164⟩,
  ⟨3738220,4006055⟩,
  ⟨3738105,4005947⟩,
  ⟨3737990,4005838⟩,
  ⟨3737874,4005730⟩,
  ⟨3737759,4005621⟩,
  ⟨3737643,4005513⟩,
  ⟨3737528,4005405⟩,
  ⟨3737413,4005296⟩,
  ⟨3737298,4005188⟩,
  ⟨3737182,4005080⟩,
  ⟨3737067,4004971⟩,
  ⟨3736952,4004863⟩,
  ⟨3736837,4004755⟩,
  ⟨3736722,4004647⟩,
  ⟨3736606,4004539⟩,
  ⟨3736491,4004430⟩,
  ⟨3736376,4004322⟩,
  ⟨3736261,4004214⟩,
  ⟨3736146,4004106⟩,
  ⟨3736031,4003998⟩,
  ⟨3735916,4003890⟩,
  ⟨3735801,4003782⟩,
  ⟨3735686,4003674⟩,
  ⟨3735571,4003566⟩,
  ⟨3735456,4003458⟩,
  ⟨3735342,4003350⟩,
  ⟨3735227,4003242⟩
]

theorem screenA111900Block04352_04384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04352 screenA111900Boundary04384 screenA111900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4352 screenA111900Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04384_04416 : List CellEndpoint := [
  ⟨3735112,4003134⟩,
  ⟨3734997,4003026⟩,
  ⟨3734882,4002918⟩,
  ⟨3734768,4002811⟩,
  ⟨3734653,4002703⟩,
  ⟨3734538,4002595⟩,
  ⟨3734423,4002487⟩,
  ⟨3734309,4002380⟩,
  ⟨3734194,4002272⟩,
  ⟨3734079,4002164⟩,
  ⟨3733965,4002056⟩,
  ⟨3733850,4001949⟩,
  ⟨3733736,4001841⟩,
  ⟨3733621,4001734⟩,
  ⟨3733507,4001626⟩,
  ⟨3733392,4001518⟩,
  ⟨3733278,4001411⟩,
  ⟨3733163,4001303⟩,
  ⟨3733049,4001196⟩,
  ⟨3732935,4001088⟩,
  ⟨3732820,4000981⟩,
  ⟨3732706,4000873⟩,
  ⟨3732591,4000766⟩,
  ⟨3732477,4000659⟩,
  ⟨3732363,4000551⟩,
  ⟨3732249,4000444⟩,
  ⟨3732134,4000337⟩,
  ⟨3732020,4000229⟩,
  ⟨3731906,4000122⟩,
  ⟨3731792,4000015⟩,
  ⟨3731678,3999907⟩,
  ⟨3731564,3999800⟩
]

theorem screenA111900Block04384_04416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04384 screenA111900Boundary04416 screenA111900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4384 screenA111900Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04416_04448 : List CellEndpoint := [
  ⟨3731449,3999693⟩,
  ⟨3731335,3999586⟩,
  ⟨3731221,3999479⟩,
  ⟨3731107,3999372⟩,
  ⟨3730993,3999265⟩,
  ⟨3730879,3999157⟩,
  ⟨3730765,3999050⟩,
  ⟨3730651,3998943⟩,
  ⟨3730537,3998836⟩,
  ⟨3730424,3998729⟩,
  ⟨3730310,3998622⟩,
  ⟨3730196,3998515⟩,
  ⟨3730082,3998408⟩,
  ⟨3729968,3998301⟩,
  ⟨3729854,3998195⟩,
  ⟨3729741,3998088⟩,
  ⟨3729627,3997981⟩,
  ⟨3729513,3997874⟩,
  ⟨3729400,3997767⟩,
  ⟨3729286,3997660⟩,
  ⟨3729172,3997554⟩,
  ⟨3729059,3997447⟩,
  ⟨3728945,3997340⟩,
  ⟨3728831,3997233⟩,
  ⟨3728718,3997127⟩,
  ⟨3728604,3997020⟩,
  ⟨3728491,3996914⟩,
  ⟨3728377,3996807⟩,
  ⟨3728264,3996700⟩,
  ⟨3728150,3996594⟩,
  ⟨3728037,3996487⟩,
  ⟨3727924,3996381⟩
]

theorem screenA111900Block04416_04448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04416 screenA111900Boundary04448 screenA111900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4416 screenA111900Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04448_04480 : List CellEndpoint := [
  ⟨3727810,3996274⟩,
  ⟨3727697,3996168⟩,
  ⟨3727584,3996061⟩,
  ⟨3727470,3995955⟩,
  ⟨3727357,3995848⟩,
  ⟨3727244,3995742⟩,
  ⟨3727130,3995636⟩,
  ⟨3727017,3995529⟩,
  ⟨3726904,3995423⟩,
  ⟨3726791,3995317⟩,
  ⟨3726678,3995210⟩,
  ⟨3726565,3995104⟩,
  ⟨3726451,3994998⟩,
  ⟨3726338,3994891⟩,
  ⟨3726225,3994785⟩,
  ⟨3726112,3994679⟩,
  ⟨3725999,3994573⟩,
  ⟨3725886,3994467⟩,
  ⟨3725773,3994361⟩,
  ⟨3725660,3994255⟩,
  ⟨3725547,3994148⟩,
  ⟨3725434,3994042⟩,
  ⟨3725322,3993936⟩,
  ⟨3725209,3993830⟩,
  ⟨3725096,3993724⟩,
  ⟨3724983,3993618⟩,
  ⟨3724870,3993512⟩,
  ⟨3724757,3993406⟩,
  ⟨3724645,3993301⟩,
  ⟨3724532,3993195⟩,
  ⟨3724419,3993089⟩,
  ⟨3724307,3992983⟩
]

theorem screenA111900Block04448_04480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04448 screenA111900Boundary04480 screenA111900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4448 screenA111900Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04480_04512 : List CellEndpoint := [
  ⟨3724194,3992877⟩,
  ⟨3724081,3992771⟩,
  ⟨3723969,3992666⟩,
  ⟨3723856,3992560⟩,
  ⟨3723743,3992454⟩,
  ⟨3723631,3992348⟩,
  ⟨3723518,3992243⟩,
  ⟨3723406,3992137⟩,
  ⟨3723293,3992031⟩,
  ⟨3723181,3991926⟩,
  ⟨3723068,3991820⟩,
  ⟨3722956,3991714⟩,
  ⟨3722844,3991609⟩,
  ⟨3722731,3991503⟩,
  ⟨3722619,3991398⟩,
  ⟨3722507,3991292⟩,
  ⟨3722394,3991187⟩,
  ⟨3722282,3991081⟩,
  ⟨3722170,3990976⟩,
  ⟨3722057,3990870⟩,
  ⟨3721945,3990765⟩,
  ⟨3721833,3990660⟩,
  ⟨3721721,3990554⟩,
  ⟨3721609,3990449⟩,
  ⟨3721496,3990344⟩,
  ⟨3721384,3990238⟩,
  ⟨3721272,3990133⟩,
  ⟨3721160,3990028⟩,
  ⟨3721048,3989922⟩,
  ⟨3720936,3989817⟩,
  ⟨3720824,3989712⟩,
  ⟨3720712,3989607⟩
]

theorem screenA111900Block04480_04512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04480 screenA111900Boundary04512 screenA111900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4480 screenA111900Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04512_04544 : List CellEndpoint := [
  ⟨3720600,3989502⟩,
  ⟨3720488,3989397⟩,
  ⟨3720376,3989291⟩,
  ⟨3720264,3989186⟩,
  ⟨3720152,3989081⟩,
  ⟨3720041,3988976⟩,
  ⟨3719929,3988871⟩,
  ⟨3719817,3988766⟩,
  ⟨3719705,3988661⟩,
  ⟨3719593,3988556⟩,
  ⟨3719482,3988451⟩,
  ⟨3719370,3988346⟩,
  ⟨3719258,3988241⟩,
  ⟨3719147,3988136⟩,
  ⟨3719035,3988032⟩,
  ⟨3718923,3987927⟩,
  ⟨3718812,3987822⟩,
  ⟨3718700,3987717⟩,
  ⟨3718588,3987612⟩,
  ⟨3718477,3987508⟩,
  ⟨3718365,3987403⟩,
  ⟨3718254,3987298⟩,
  ⟨3718142,3987193⟩,
  ⟨3718031,3987089⟩,
  ⟨3717919,3986984⟩,
  ⟨3717808,3986879⟩,
  ⟨3717697,3986775⟩,
  ⟨3717585,3986670⟩,
  ⟨3717474,3986566⟩,
  ⟨3717362,3986461⟩,
  ⟨3717251,3986357⟩,
  ⟨3717140,3986252⟩
]

theorem screenA111900Block04512_04544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04512 screenA111900Boundary04544 screenA111900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4512 screenA111900Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04544_04576 : List CellEndpoint := [
  ⟨3717029,3986148⟩,
  ⟨3716917,3986043⟩,
  ⟨3716806,3985939⟩,
  ⟨3716695,3985834⟩,
  ⟨3716584,3985730⟩,
  ⟨3716473,3985625⟩,
  ⟨3716361,3985521⟩,
  ⟨3716250,3985417⟩,
  ⟨3716139,3985312⟩,
  ⟨3716028,3985208⟩,
  ⟨3715917,3985104⟩,
  ⟨3715806,3984999⟩,
  ⟨3715695,3984895⟩,
  ⟨3715584,3984791⟩,
  ⟨3715473,3984687⟩,
  ⟨3715362,3984583⟩,
  ⟨3715251,3984478⟩,
  ⟨3715140,3984374⟩,
  ⟨3715029,3984270⟩,
  ⟨3714918,3984166⟩,
  ⟨3714808,3984062⟩,
  ⟨3714697,3983958⟩,
  ⟨3714586,3983854⟩,
  ⟨3714475,3983750⟩,
  ⟨3714364,3983646⟩,
  ⟨3714254,3983542⟩,
  ⟨3714143,3983438⟩,
  ⟨3714032,3983334⟩,
  ⟨3713922,3983230⟩,
  ⟨3713811,3983126⟩,
  ⟨3713700,3983022⟩,
  ⟨3713590,3982918⟩
]

theorem screenA111900Block04544_04576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04544 screenA111900Boundary04576 screenA111900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4544 screenA111900Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04576_04608 : List CellEndpoint := [
  ⟨3713479,3982814⟩,
  ⟨3713368,3982711⟩,
  ⟨3713258,3982607⟩,
  ⟨3713147,3982503⟩,
  ⟨3713037,3982399⟩,
  ⟨3712926,3982295⟩,
  ⟨3712816,3982192⟩,
  ⟨3712705,3982088⟩,
  ⟨3712595,3981984⟩,
  ⟨3712485,3981881⟩,
  ⟨3712374,3981777⟩,
  ⟨3712264,3981673⟩,
  ⟨3712154,3981570⟩,
  ⟨3712043,3981466⟩,
  ⟨3711933,3981363⟩,
  ⟨3711823,3981259⟩,
  ⟨3711712,3981156⟩,
  ⟨3711602,3981052⟩,
  ⟨3711492,3980949⟩,
  ⟨3711382,3980845⟩,
  ⟨3711272,3980742⟩,
  ⟨3711161,3980638⟩,
  ⟨3711051,3980535⟩,
  ⟨3710941,3980432⟩,
  ⟨3710831,3980328⟩,
  ⟨3710721,3980225⟩,
  ⟨3710611,3980122⟩,
  ⟨3710501,3980018⟩,
  ⟨3710391,3979915⟩,
  ⟨3710281,3979812⟩,
  ⟨3710171,3979708⟩,
  ⟨3710061,3979605⟩
]

theorem screenA111900Block04576_04608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04576 screenA111900Boundary04608 screenA111900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4576 screenA111900Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04096_04160 : List CellEndpoint := screenA111900Rows04096_04128++screenA111900Rows04128_04160
theorem screenA111900Block04096_04160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04096 screenA111900Boundary04160 screenA111900Rows04096_04160 :=
  screenA111900Block04096_04128.append screenA111900Block04128_04160

def screenA111900Rows04160_04224 : List CellEndpoint := screenA111900Rows04160_04192++screenA111900Rows04192_04224
theorem screenA111900Block04160_04224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04160 screenA111900Boundary04224 screenA111900Rows04160_04224 :=
  screenA111900Block04160_04192.append screenA111900Block04192_04224

def screenA111900Rows04096_04224 : List CellEndpoint := screenA111900Rows04096_04160++screenA111900Rows04160_04224
theorem screenA111900Block04096_04224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04096 screenA111900Boundary04224 screenA111900Rows04096_04224 :=
  screenA111900Block04096_04160.append screenA111900Block04160_04224

def screenA111900Rows04224_04288 : List CellEndpoint := screenA111900Rows04224_04256++screenA111900Rows04256_04288
theorem screenA111900Block04224_04288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04224 screenA111900Boundary04288 screenA111900Rows04224_04288 :=
  screenA111900Block04224_04256.append screenA111900Block04256_04288

def screenA111900Rows04288_04352 : List CellEndpoint := screenA111900Rows04288_04320++screenA111900Rows04320_04352
theorem screenA111900Block04288_04352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04288 screenA111900Boundary04352 screenA111900Rows04288_04352 :=
  screenA111900Block04288_04320.append screenA111900Block04320_04352

def screenA111900Rows04224_04352 : List CellEndpoint := screenA111900Rows04224_04288++screenA111900Rows04288_04352
theorem screenA111900Block04224_04352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04224 screenA111900Boundary04352 screenA111900Rows04224_04352 :=
  screenA111900Block04224_04288.append screenA111900Block04288_04352

def screenA111900Rows04096_04352 : List CellEndpoint := screenA111900Rows04096_04224++screenA111900Rows04224_04352
theorem screenA111900Block04096_04352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04096 screenA111900Boundary04352 screenA111900Rows04096_04352 :=
  screenA111900Block04096_04224.append screenA111900Block04224_04352

def screenA111900Rows04352_04416 : List CellEndpoint := screenA111900Rows04352_04384++screenA111900Rows04384_04416
theorem screenA111900Block04352_04416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04352 screenA111900Boundary04416 screenA111900Rows04352_04416 :=
  screenA111900Block04352_04384.append screenA111900Block04384_04416

def screenA111900Rows04416_04480 : List CellEndpoint := screenA111900Rows04416_04448++screenA111900Rows04448_04480
theorem screenA111900Block04416_04480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04416 screenA111900Boundary04480 screenA111900Rows04416_04480 :=
  screenA111900Block04416_04448.append screenA111900Block04448_04480

def screenA111900Rows04352_04480 : List CellEndpoint := screenA111900Rows04352_04416++screenA111900Rows04416_04480
theorem screenA111900Block04352_04480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04352 screenA111900Boundary04480 screenA111900Rows04352_04480 :=
  screenA111900Block04352_04416.append screenA111900Block04416_04480

def screenA111900Rows04480_04544 : List CellEndpoint := screenA111900Rows04480_04512++screenA111900Rows04512_04544
theorem screenA111900Block04480_04544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04480 screenA111900Boundary04544 screenA111900Rows04480_04544 :=
  screenA111900Block04480_04512.append screenA111900Block04512_04544

def screenA111900Rows04544_04608 : List CellEndpoint := screenA111900Rows04544_04576++screenA111900Rows04576_04608
theorem screenA111900Block04544_04608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04544 screenA111900Boundary04608 screenA111900Rows04544_04608 :=
  screenA111900Block04544_04576.append screenA111900Block04576_04608

def screenA111900Rows04480_04608 : List CellEndpoint := screenA111900Rows04480_04544++screenA111900Rows04544_04608
theorem screenA111900Block04480_04608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04480 screenA111900Boundary04608 screenA111900Rows04480_04608 :=
  screenA111900Block04480_04544.append screenA111900Block04544_04608

def screenA111900Rows04352_04608 : List CellEndpoint := screenA111900Rows04352_04480++screenA111900Rows04480_04608
theorem screenA111900Block04352_04608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04352 screenA111900Boundary04608 screenA111900Rows04352_04608 :=
  screenA111900Block04352_04480.append screenA111900Block04480_04608

def screenA111900Rows04096_04608 : List CellEndpoint := screenA111900Rows04096_04352++screenA111900Rows04352_04608
theorem screenA111900Block04096_04608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04096 screenA111900Boundary04608 screenA111900Rows04096_04608 :=
  screenA111900Block04096_04352.append screenA111900Block04352_04608

end V8.RealModel.ScreenGrid
