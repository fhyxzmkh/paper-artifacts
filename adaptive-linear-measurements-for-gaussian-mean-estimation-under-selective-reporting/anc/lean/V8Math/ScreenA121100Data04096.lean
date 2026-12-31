import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows04096_04128 : List CellEndpoint := [
  ⟨3792075,4056710⟩,
  ⟨3791954,4056596⟩,
  ⟨3791833,4056482⟩,
  ⟨3791712,4056368⟩,
  ⟨3791590,4056254⟩,
  ⟨3791469,4056140⟩,
  ⟨3791348,4056026⟩,
  ⟨3791227,4055912⟩,
  ⟨3791106,4055798⟩,
  ⟨3790985,4055684⟩,
  ⟨3790864,4055571⟩,
  ⟨3790743,4055457⟩,
  ⟨3790622,4055343⟩,
  ⟨3790501,4055229⟩,
  ⟨3790380,4055115⟩,
  ⟨3790260,4055002⟩,
  ⟨3790139,4054888⟩,
  ⟨3790018,4054774⟩,
  ⟨3789897,4054661⟩,
  ⟨3789776,4054547⟩,
  ⟨3789656,4054433⟩,
  ⟨3789535,4054320⟩,
  ⟨3789414,4054206⟩,
  ⟨3789294,4054093⟩,
  ⟨3789173,4053979⟩,
  ⟨3789052,4053866⟩,
  ⟨3788932,4053752⟩,
  ⟨3788811,4053639⟩,
  ⟨3788691,4053525⟩,
  ⟨3788570,4053412⟩,
  ⟨3788450,4053299⟩,
  ⟨3788329,4053185⟩
]

theorem screenA121100Block04096_04128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary04128 screenA121100Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4096 screenA121100Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04128_04160 : List CellEndpoint := [
  ⟨3788209,4053072⟩,
  ⟨3788089,4052959⟩,
  ⟨3787968,4052845⟩,
  ⟨3787848,4052732⟩,
  ⟨3787727,4052619⟩,
  ⟨3787607,4052506⟩,
  ⟨3787487,4052393⟩,
  ⟨3787367,4052280⟩,
  ⟨3787246,4052166⟩,
  ⟨3787126,4052053⟩,
  ⟨3787006,4051940⟩,
  ⟨3786886,4051827⟩,
  ⟨3786766,4051714⟩,
  ⟨3786646,4051601⟩,
  ⟨3786526,4051488⟩,
  ⟨3786406,4051375⟩,
  ⟨3786286,4051262⟩,
  ⟨3786166,4051149⟩,
  ⟨3786046,4051037⟩,
  ⟨3785926,4050924⟩,
  ⟨3785806,4050811⟩,
  ⟨3785686,4050698⟩,
  ⟨3785566,4050585⟩,
  ⟨3785446,4050473⟩,
  ⟨3785326,4050360⟩,
  ⟨3785207,4050247⟩,
  ⟨3785087,4050135⟩,
  ⟨3784967,4050022⟩,
  ⟨3784848,4049909⟩,
  ⟨3784728,4049797⟩,
  ⟨3784608,4049684⟩,
  ⟨3784489,4049572⟩
]

theorem screenA121100Block04128_04160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04128 screenA121100Boundary04160 screenA121100Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4128 screenA121100Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04160_04192 : List CellEndpoint := [
  ⟨3784369,4049459⟩,
  ⟨3784249,4049346⟩,
  ⟨3784130,4049234⟩,
  ⟨3784010,4049122⟩,
  ⟨3783891,4049009⟩,
  ⟨3783771,4048897⟩,
  ⟨3783652,4048784⟩,
  ⟨3783532,4048672⟩,
  ⟨3783413,4048560⟩,
  ⟨3783294,4048447⟩,
  ⟨3783174,4048335⟩,
  ⟨3783055,4048223⟩,
  ⟨3782936,4048110⟩,
  ⟨3782816,4047998⟩,
  ⟨3782697,4047886⟩,
  ⟨3782578,4047774⟩,
  ⟨3782459,4047662⟩,
  ⟨3782340,4047550⟩,
  ⟨3782220,4047438⟩,
  ⟨3782101,4047325⟩,
  ⟨3781982,4047213⟩,
  ⟨3781863,4047101⟩,
  ⟨3781744,4046989⟩,
  ⟨3781625,4046877⟩,
  ⟨3781506,4046765⟩,
  ⟨3781387,4046654⟩,
  ⟨3781268,4046542⟩,
  ⟨3781149,4046430⟩,
  ⟨3781030,4046318⟩,
  ⟨3780911,4046206⟩,
  ⟨3780793,4046094⟩,
  ⟨3780674,4045982⟩
]

theorem screenA121100Block04160_04192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04160 screenA121100Boundary04192 screenA121100Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4160 screenA121100Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04192_04224 : List CellEndpoint := [
  ⟨3780555,4045871⟩,
  ⟨3780436,4045759⟩,
  ⟨3780317,4045647⟩,
  ⟨3780199,4045536⟩,
  ⟨3780080,4045424⟩,
  ⟨3779961,4045312⟩,
  ⟨3779843,4045201⟩,
  ⟨3779724,4045089⟩,
  ⟨3779605,4044977⟩,
  ⟨3779487,4044866⟩,
  ⟨3779368,4044754⟩,
  ⟨3779250,4044643⟩,
  ⟨3779131,4044531⟩,
  ⟨3779013,4044420⟩,
  ⟨3778894,4044309⟩,
  ⟨3778776,4044197⟩,
  ⟨3778657,4044086⟩,
  ⟨3778539,4043974⟩,
  ⟨3778421,4043863⟩,
  ⟨3778302,4043752⟩,
  ⟨3778184,4043640⟩,
  ⟨3778066,4043529⟩,
  ⟨3777948,4043418⟩,
  ⟨3777829,4043307⟩,
  ⟨3777711,4043196⟩,
  ⟨3777593,4043084⟩,
  ⟨3777475,4042973⟩,
  ⟨3777357,4042862⟩,
  ⟨3777239,4042751⟩,
  ⟨3777120,4042640⟩,
  ⟨3777002,4042529⟩,
  ⟨3776884,4042418⟩
]

theorem screenA121100Block04192_04224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04192 screenA121100Boundary04224 screenA121100Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4192 screenA121100Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04224_04256 : List CellEndpoint := [
  ⟨3776766,4042307⟩,
  ⟨3776648,4042196⟩,
  ⟨3776530,4042085⟩,
  ⟨3776412,4041974⟩,
  ⟨3776295,4041863⟩,
  ⟨3776177,4041752⟩,
  ⟨3776059,4041641⟩,
  ⟨3775941,4041531⟩,
  ⟨3775823,4041420⟩,
  ⟨3775705,4041309⟩,
  ⟨3775588,4041198⟩,
  ⟨3775470,4041087⟩,
  ⟨3775352,4040977⟩,
  ⟨3775235,4040866⟩,
  ⟨3775117,4040755⟩,
  ⟨3774999,4040645⟩,
  ⟨3774882,4040534⟩,
  ⟨3774764,4040423⟩,
  ⟨3774646,4040313⟩,
  ⟨3774529,4040202⟩,
  ⟨3774411,4040092⟩,
  ⟨3774294,4039981⟩,
  ⟨3774176,4039871⟩,
  ⟨3774059,4039760⟩,
  ⟨3773942,4039650⟩,
  ⟨3773824,4039539⟩,
  ⟨3773707,4039429⟩,
  ⟨3773589,4039319⟩,
  ⟨3773472,4039208⟩,
  ⟨3773355,4039098⟩,
  ⟨3773238,4038988⟩,
  ⟨3773120,4038877⟩
]

theorem screenA121100Block04224_04256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04224 screenA121100Boundary04256 screenA121100Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4224 screenA121100Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04256_04288 : List CellEndpoint := [
  ⟨3773003,4038767⟩,
  ⟨3772886,4038657⟩,
  ⟨3772769,4038547⟩,
  ⟨3772651,4038436⟩,
  ⟨3772534,4038326⟩,
  ⟨3772417,4038216⟩,
  ⟨3772300,4038106⟩,
  ⟨3772183,4037996⟩,
  ⟨3772066,4037886⟩,
  ⟨3771949,4037776⟩,
  ⟨3771832,4037666⟩,
  ⟨3771715,4037556⟩,
  ⟨3771598,4037446⟩,
  ⟨3771481,4037336⟩,
  ⟨3771364,4037226⟩,
  ⟨3771247,4037116⟩,
  ⟨3771131,4037006⟩,
  ⟨3771014,4036896⟩,
  ⟨3770897,4036786⟩,
  ⟨3770780,4036677⟩,
  ⟨3770664,4036567⟩,
  ⟨3770547,4036457⟩,
  ⟨3770430,4036347⟩,
  ⟨3770313,4036238⟩,
  ⟨3770197,4036128⟩,
  ⟨3770080,4036018⟩,
  ⟨3769964,4035909⟩,
  ⟨3769847,4035799⟩,
  ⟨3769730,4035689⟩,
  ⟨3769614,4035580⟩,
  ⟨3769497,4035470⟩,
  ⟨3769381,4035361⟩
]

theorem screenA121100Block04256_04288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04256 screenA121100Boundary04288 screenA121100Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4256 screenA121100Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04288_04320 : List CellEndpoint := [
  ⟨3769264,4035251⟩,
  ⟨3769148,4035142⟩,
  ⟨3769032,4035032⟩,
  ⟨3768915,4034923⟩,
  ⟨3768799,4034813⟩,
  ⟨3768682,4034704⟩,
  ⟨3768566,4034594⟩,
  ⟨3768450,4034485⟩,
  ⟨3768334,4034376⟩,
  ⟨3768217,4034266⟩,
  ⟨3768101,4034157⟩,
  ⟨3767985,4034048⟩,
  ⟨3767869,4033939⟩,
  ⟨3767753,4033829⟩,
  ⟨3767636,4033720⟩,
  ⟨3767520,4033611⟩,
  ⟨3767404,4033502⟩,
  ⟨3767288,4033393⟩,
  ⟨3767172,4033284⟩,
  ⟨3767056,4033175⟩,
  ⟨3766940,4033066⟩,
  ⟨3766824,4032956⟩,
  ⟨3766708,4032847⟩,
  ⟨3766592,4032738⟩,
  ⟨3766477,4032629⟩,
  ⟨3766361,4032521⟩,
  ⟨3766245,4032412⟩,
  ⟨3766129,4032303⟩,
  ⟨3766013,4032194⟩,
  ⟨3765897,4032085⟩,
  ⟨3765782,4031976⟩,
  ⟨3765666,4031867⟩
]

theorem screenA121100Block04288_04320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04288 screenA121100Boundary04320 screenA121100Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4288 screenA121100Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04320_04352 : List CellEndpoint := [
  ⟨3765550,4031759⟩,
  ⟨3765435,4031650⟩,
  ⟨3765319,4031541⟩,
  ⟨3765203,4031432⟩,
  ⟨3765088,4031324⟩,
  ⟨3764972,4031215⟩,
  ⟨3764857,4031106⟩,
  ⟨3764741,4030998⟩,
  ⟨3764626,4030889⟩,
  ⟨3764510,4030780⟩,
  ⟨3764395,4030672⟩,
  ⟨3764279,4030563⟩,
  ⟨3764164,4030455⟩,
  ⟨3764048,4030346⟩,
  ⟨3763933,4030238⟩,
  ⟨3763818,4030129⟩,
  ⟨3763702,4030021⟩,
  ⟨3763587,4029912⟩,
  ⟨3763472,4029804⟩,
  ⟨3763356,4029696⟩,
  ⟨3763241,4029587⟩,
  ⟨3763126,4029479⟩,
  ⟨3763011,4029371⟩,
  ⟨3762896,4029262⟩,
  ⟨3762781,4029154⟩,
  ⟨3762665,4029046⟩,
  ⟨3762550,4028938⟩,
  ⟨3762435,4028830⟩,
  ⟨3762320,4028721⟩,
  ⟨3762205,4028613⟩,
  ⟨3762090,4028505⟩,
  ⟨3761975,4028397⟩
]

theorem screenA121100Block04320_04352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04320 screenA121100Boundary04352 screenA121100Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4320 screenA121100Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04352_04384 : List CellEndpoint := [
  ⟨3761860,4028289⟩,
  ⟨3761745,4028181⟩,
  ⟨3761630,4028073⟩,
  ⟨3761516,4027965⟩,
  ⟨3761401,4027857⟩,
  ⟨3761286,4027749⟩,
  ⟨3761171,4027641⟩,
  ⟨3761056,4027533⟩,
  ⟨3760941,4027425⟩,
  ⟨3760827,4027317⟩,
  ⟨3760712,4027209⟩,
  ⟨3760597,4027102⟩,
  ⟨3760483,4026994⟩,
  ⟨3760368,4026886⟩,
  ⟨3760253,4026778⟩,
  ⟨3760139,4026670⟩,
  ⟨3760024,4026563⟩,
  ⟨3759910,4026455⟩,
  ⟨3759795,4026347⟩,
  ⟨3759681,4026240⟩,
  ⟨3759566,4026132⟩,
  ⟨3759452,4026024⟩,
  ⟨3759337,4025917⟩,
  ⟨3759223,4025809⟩,
  ⟨3759108,4025702⟩,
  ⟨3758994,4025594⟩,
  ⟨3758880,4025487⟩,
  ⟨3758765,4025379⟩,
  ⟨3758651,4025272⟩,
  ⟨3758537,4025164⟩,
  ⟨3758422,4025057⟩,
  ⟨3758308,4024950⟩
]

theorem screenA121100Block04352_04384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04352 screenA121100Boundary04384 screenA121100Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4352 screenA121100Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04384_04416 : List CellEndpoint := [
  ⟨3758194,4024842⟩,
  ⟨3758080,4024735⟩,
  ⟨3757966,4024628⟩,
  ⟨3757851,4024520⟩,
  ⟨3757737,4024413⟩,
  ⟨3757623,4024306⟩,
  ⟨3757509,4024198⟩,
  ⟨3757395,4024091⟩,
  ⟨3757281,4023984⟩,
  ⟨3757167,4023877⟩,
  ⟨3757053,4023770⟩,
  ⟨3756939,4023663⟩,
  ⟨3756825,4023555⟩,
  ⟨3756711,4023448⟩,
  ⟨3756597,4023341⟩,
  ⟨3756483,4023234⟩,
  ⟨3756370,4023127⟩,
  ⟨3756256,4023020⟩,
  ⟨3756142,4022913⟩,
  ⟨3756028,4022806⟩,
  ⟨3755914,4022699⟩,
  ⟨3755801,4022592⟩,
  ⟨3755687,4022486⟩,
  ⟨3755573,4022379⟩,
  ⟨3755460,4022272⟩,
  ⟨3755346,4022165⟩,
  ⟨3755232,4022058⟩,
  ⟨3755119,4021951⟩,
  ⟨3755005,4021845⟩,
  ⟨3754892,4021738⟩,
  ⟨3754778,4021631⟩,
  ⟨3754664,4021525⟩
]

theorem screenA121100Block04384_04416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04384 screenA121100Boundary04416 screenA121100Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4384 screenA121100Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04416_04448 : List CellEndpoint := [
  ⟨3754551,4021418⟩,
  ⟨3754438,4021311⟩,
  ⟨3754324,4021205⟩,
  ⟨3754211,4021098⟩,
  ⟨3754097,4020991⟩,
  ⟨3753984,4020885⟩,
  ⟨3753871,4020778⟩,
  ⟨3753757,4020672⟩,
  ⟨3753644,4020565⟩,
  ⟨3753531,4020459⟩,
  ⟨3753417,4020352⟩,
  ⟨3753304,4020246⟩,
  ⟨3753191,4020139⟩,
  ⟨3753078,4020033⟩,
  ⟨3752965,4019927⟩,
  ⟨3752851,4019820⟩,
  ⟨3752738,4019714⟩,
  ⟨3752625,4019608⟩,
  ⟨3752512,4019501⟩,
  ⟨3752399,4019395⟩,
  ⟨3752286,4019289⟩,
  ⟨3752173,4019183⟩,
  ⟨3752060,4019076⟩,
  ⟨3751947,4018970⟩,
  ⟨3751834,4018864⟩,
  ⟨3751721,4018758⟩,
  ⟨3751608,4018652⟩,
  ⟨3751495,4018546⟩,
  ⟨3751382,4018440⟩,
  ⟨3751270,4018334⟩,
  ⟨3751157,4018228⟩,
  ⟨3751044,4018122⟩
]

theorem screenA121100Block04416_04448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04416 screenA121100Boundary04448 screenA121100Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4416 screenA121100Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04448_04480 : List CellEndpoint := [
  ⟨3750931,4018016⟩,
  ⟨3750818,4017910⟩,
  ⟨3750706,4017804⟩,
  ⟨3750593,4017698⟩,
  ⟨3750480,4017592⟩,
  ⟨3750368,4017486⟩,
  ⟨3750255,4017380⟩,
  ⟨3750142,4017274⟩,
  ⟨3750030,4017168⟩,
  ⟨3749917,4017063⟩,
  ⟨3749805,4016957⟩,
  ⟨3749692,4016851⟩,
  ⟨3749580,4016745⟩,
  ⟨3749467,4016640⟩,
  ⟨3749355,4016534⟩,
  ⟨3749242,4016428⟩,
  ⟨3749130,4016323⟩,
  ⟨3749017,4016217⟩,
  ⟨3748905,4016111⟩,
  ⟨3748793,4016006⟩,
  ⟨3748680,4015900⟩,
  ⟨3748568,4015795⟩,
  ⟨3748456,4015689⟩,
  ⟨3748344,4015584⟩,
  ⟨3748231,4015478⟩,
  ⟨3748119,4015373⟩,
  ⟨3748007,4015267⟩,
  ⟨3747895,4015162⟩,
  ⟨3747783,4015057⟩,
  ⟨3747670,4014951⟩,
  ⟨3747558,4014846⟩,
  ⟨3747446,4014740⟩
]

theorem screenA121100Block04448_04480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04448 screenA121100Boundary04480 screenA121100Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4448 screenA121100Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04480_04512 : List CellEndpoint := [
  ⟨3747334,4014635⟩,
  ⟨3747222,4014530⟩,
  ⟨3747110,4014425⟩,
  ⟨3746998,4014319⟩,
  ⟨3746886,4014214⟩,
  ⟨3746774,4014109⟩,
  ⟨3746662,4014004⟩,
  ⟨3746550,4013899⟩,
  ⟨3746438,4013793⟩,
  ⟨3746327,4013688⟩,
  ⟨3746215,4013583⟩,
  ⟨3746103,4013478⟩,
  ⟨3745991,4013373⟩,
  ⟨3745879,4013268⟩,
  ⟨3745768,4013163⟩,
  ⟨3745656,4013058⟩,
  ⟨3745544,4012953⟩,
  ⟨3745432,4012848⟩,
  ⟨3745321,4012743⟩,
  ⟨3745209,4012638⟩,
  ⟨3745097,4012533⟩,
  ⟨3744986,4012428⟩,
  ⟨3744874,4012324⟩,
  ⟨3744763,4012219⟩,
  ⟨3744651,4012114⟩,
  ⟨3744540,4012009⟩,
  ⟨3744428,4011904⟩,
  ⟨3744317,4011800⟩,
  ⟨3744205,4011695⟩,
  ⟨3744094,4011590⟩,
  ⟨3743982,4011486⟩,
  ⟨3743871,4011381⟩
]

theorem screenA121100Block04480_04512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04480 screenA121100Boundary04512 screenA121100Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4480 screenA121100Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04512_04544 : List CellEndpoint := [
  ⟨3743760,4011276⟩,
  ⟨3743648,4011172⟩,
  ⟨3743537,4011067⟩,
  ⟨3743426,4010962⟩,
  ⟨3743314,4010858⟩,
  ⟨3743203,4010753⟩,
  ⟨3743092,4010649⟩,
  ⟨3742981,4010544⟩,
  ⟨3742869,4010440⟩,
  ⟨3742758,4010335⟩,
  ⟨3742647,4010231⟩,
  ⟨3742536,4010127⟩,
  ⟨3742425,4010022⟩,
  ⟨3742314,4009918⟩,
  ⟨3742203,4009813⟩,
  ⟨3742092,4009709⟩,
  ⟨3741981,4009605⟩,
  ⟨3741870,4009500⟩,
  ⟨3741759,4009396⟩,
  ⟨3741648,4009292⟩,
  ⟨3741537,4009188⟩,
  ⟨3741426,4009084⟩,
  ⟨3741315,4008979⟩,
  ⟨3741204,4008875⟩,
  ⟨3741093,4008771⟩,
  ⟨3740982,4008667⟩,
  ⟨3740872,4008563⟩,
  ⟨3740761,4008459⟩,
  ⟨3740650,4008355⟩,
  ⟨3740539,4008251⟩,
  ⟨3740429,4008147⟩,
  ⟨3740318,4008043⟩
]

theorem screenA121100Block04512_04544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04512 screenA121100Boundary04544 screenA121100Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4512 screenA121100Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04544_04576 : List CellEndpoint := [
  ⟨3740207,4007939⟩,
  ⟨3740096,4007835⟩,
  ⟨3739986,4007731⟩,
  ⟨3739875,4007627⟩,
  ⟨3739765,4007523⟩,
  ⟨3739654,4007419⟩,
  ⟨3739543,4007315⟩,
  ⟨3739433,4007211⟩,
  ⟨3739322,4007107⟩,
  ⟨3739212,4007004⟩,
  ⟨3739101,4006900⟩,
  ⟨3738991,4006796⟩,
  ⟨3738881,4006692⟩,
  ⟨3738770,4006589⟩,
  ⟨3738660,4006485⟩,
  ⟨3738549,4006381⟩,
  ⟨3738439,4006278⟩,
  ⟨3738329,4006174⟩,
  ⟨3738218,4006070⟩,
  ⟨3738108,4005967⟩,
  ⟨3737998,4005863⟩,
  ⟨3737888,4005760⟩,
  ⟨3737777,4005656⟩,
  ⟨3737667,4005553⟩,
  ⟨3737557,4005449⟩,
  ⟨3737447,4005346⟩,
  ⟨3737337,4005242⟩,
  ⟨3737227,4005139⟩,
  ⟨3737117,4005035⟩,
  ⟨3737007,4004932⟩,
  ⟨3736897,4004828⟩,
  ⟨3736786,4004725⟩
]

theorem screenA121100Block04544_04576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04544 screenA121100Boundary04576 screenA121100Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4544 screenA121100Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04576_04608 : List CellEndpoint := [
  ⟨3736676,4004622⟩,
  ⟨3736567,4004518⟩,
  ⟨3736457,4004415⟩,
  ⟨3736347,4004312⟩,
  ⟨3736237,4004209⟩,
  ⟨3736127,4004105⟩,
  ⟨3736017,4004002⟩,
  ⟨3735907,4003899⟩,
  ⟨3735797,4003796⟩,
  ⟨3735687,4003693⟩,
  ⟨3735578,4003590⟩,
  ⟨3735468,4003486⟩,
  ⟨3735358,4003383⟩,
  ⟨3735248,4003280⟩,
  ⟨3735139,4003177⟩,
  ⟨3735029,4003074⟩,
  ⟨3734919,4002971⟩,
  ⟨3734810,4002868⟩,
  ⟨3734700,4002765⟩,
  ⟨3734590,4002662⟩,
  ⟨3734481,4002559⟩,
  ⟨3734371,4002456⟩,
  ⟨3734262,4002354⟩,
  ⟨3734152,4002251⟩,
  ⟨3734043,4002148⟩,
  ⟨3733933,4002045⟩,
  ⟨3733824,4001942⟩,
  ⟨3733714,4001839⟩,
  ⟨3733605,4001737⟩,
  ⟨3733496,4001634⟩,
  ⟨3733386,4001531⟩,
  ⟨3733277,4001428⟩
]

theorem screenA121100Block04576_04608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04576 screenA121100Boundary04608 screenA121100Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4576 screenA121100Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04096_04160 : List CellEndpoint := screenA121100Rows04096_04128++screenA121100Rows04128_04160
theorem screenA121100Block04096_04160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary04160 screenA121100Rows04096_04160 :=
  screenA121100Block04096_04128.append screenA121100Block04128_04160

def screenA121100Rows04160_04224 : List CellEndpoint := screenA121100Rows04160_04192++screenA121100Rows04192_04224
theorem screenA121100Block04160_04224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04160 screenA121100Boundary04224 screenA121100Rows04160_04224 :=
  screenA121100Block04160_04192.append screenA121100Block04192_04224

def screenA121100Rows04096_04224 : List CellEndpoint := screenA121100Rows04096_04160++screenA121100Rows04160_04224
theorem screenA121100Block04096_04224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary04224 screenA121100Rows04096_04224 :=
  screenA121100Block04096_04160.append screenA121100Block04160_04224

def screenA121100Rows04224_04288 : List CellEndpoint := screenA121100Rows04224_04256++screenA121100Rows04256_04288
theorem screenA121100Block04224_04288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04224 screenA121100Boundary04288 screenA121100Rows04224_04288 :=
  screenA121100Block04224_04256.append screenA121100Block04256_04288

def screenA121100Rows04288_04352 : List CellEndpoint := screenA121100Rows04288_04320++screenA121100Rows04320_04352
theorem screenA121100Block04288_04352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04288 screenA121100Boundary04352 screenA121100Rows04288_04352 :=
  screenA121100Block04288_04320.append screenA121100Block04320_04352

def screenA121100Rows04224_04352 : List CellEndpoint := screenA121100Rows04224_04288++screenA121100Rows04288_04352
theorem screenA121100Block04224_04352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04224 screenA121100Boundary04352 screenA121100Rows04224_04352 :=
  screenA121100Block04224_04288.append screenA121100Block04288_04352

def screenA121100Rows04096_04352 : List CellEndpoint := screenA121100Rows04096_04224++screenA121100Rows04224_04352
theorem screenA121100Block04096_04352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary04352 screenA121100Rows04096_04352 :=
  screenA121100Block04096_04224.append screenA121100Block04224_04352

def screenA121100Rows04352_04416 : List CellEndpoint := screenA121100Rows04352_04384++screenA121100Rows04384_04416
theorem screenA121100Block04352_04416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04352 screenA121100Boundary04416 screenA121100Rows04352_04416 :=
  screenA121100Block04352_04384.append screenA121100Block04384_04416

def screenA121100Rows04416_04480 : List CellEndpoint := screenA121100Rows04416_04448++screenA121100Rows04448_04480
theorem screenA121100Block04416_04480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04416 screenA121100Boundary04480 screenA121100Rows04416_04480 :=
  screenA121100Block04416_04448.append screenA121100Block04448_04480

def screenA121100Rows04352_04480 : List CellEndpoint := screenA121100Rows04352_04416++screenA121100Rows04416_04480
theorem screenA121100Block04352_04480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04352 screenA121100Boundary04480 screenA121100Rows04352_04480 :=
  screenA121100Block04352_04416.append screenA121100Block04416_04480

def screenA121100Rows04480_04544 : List CellEndpoint := screenA121100Rows04480_04512++screenA121100Rows04512_04544
theorem screenA121100Block04480_04544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04480 screenA121100Boundary04544 screenA121100Rows04480_04544 :=
  screenA121100Block04480_04512.append screenA121100Block04512_04544

def screenA121100Rows04544_04608 : List CellEndpoint := screenA121100Rows04544_04576++screenA121100Rows04576_04608
theorem screenA121100Block04544_04608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04544 screenA121100Boundary04608 screenA121100Rows04544_04608 :=
  screenA121100Block04544_04576.append screenA121100Block04576_04608

def screenA121100Rows04480_04608 : List CellEndpoint := screenA121100Rows04480_04544++screenA121100Rows04544_04608
theorem screenA121100Block04480_04608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04480 screenA121100Boundary04608 screenA121100Rows04480_04608 :=
  screenA121100Block04480_04544.append screenA121100Block04544_04608

def screenA121100Rows04352_04608 : List CellEndpoint := screenA121100Rows04352_04480++screenA121100Rows04480_04608
theorem screenA121100Block04352_04608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04352 screenA121100Boundary04608 screenA121100Rows04352_04608 :=
  screenA121100Block04352_04480.append screenA121100Block04480_04608

def screenA121100Rows04096_04608 : List CellEndpoint := screenA121100Rows04096_04352++screenA121100Rows04352_04608
theorem screenA121100Block04096_04608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary04608 screenA121100Rows04096_04608 :=
  screenA121100Block04096_04352.append screenA121100Block04352_04608

end V8.RealModel.ScreenGrid
