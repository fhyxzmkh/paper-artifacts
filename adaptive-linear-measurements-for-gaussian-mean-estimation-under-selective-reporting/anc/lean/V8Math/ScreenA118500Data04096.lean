import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows04096_04128 : List CellEndpoint := [
  ⟨3783754,4048870⟩,
  ⟨3783632,4048756⟩,
  ⟨3783511,4048642⟩,
  ⟨3783389,4048528⟩,
  ⟨3783268,4048414⟩,
  ⟨3783147,4048299⟩,
  ⟨3783025,4048185⟩,
  ⟨3782904,4048071⟩,
  ⟨3782783,4047957⟩,
  ⟨3782662,4047843⟩,
  ⟨3782540,4047729⟩,
  ⟨3782419,4047615⟩,
  ⟨3782298,4047501⟩,
  ⟨3782177,4047387⟩,
  ⟨3782056,4047273⟩,
  ⟨3781935,4047159⟩,
  ⟨3781814,4047045⟩,
  ⟨3781693,4046931⟩,
  ⟨3781572,4046817⟩,
  ⟨3781451,4046703⟩,
  ⟨3781330,4046590⟩,
  ⟨3781209,4046476⟩,
  ⟨3781088,4046362⟩,
  ⟨3780967,4046248⟩,
  ⟨3780846,4046135⟩,
  ⟨3780725,4046021⟩,
  ⟨3780605,4045907⟩,
  ⟨3780484,4045794⟩,
  ⟨3780363,4045680⟩,
  ⟨3780242,4045566⟩,
  ⟨3780122,4045453⟩,
  ⟨3780001,4045339⟩
]

theorem screenA118500Block04096_04128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary04128 screenA118500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4096 screenA118500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04128_04160 : List CellEndpoint := [
  ⟨3779880,4045226⟩,
  ⟨3779760,4045112⟩,
  ⟨3779639,4044999⟩,
  ⟨3779519,4044885⟩,
  ⟨3779398,4044772⟩,
  ⟨3779278,4044659⟩,
  ⟨3779157,4044545⟩,
  ⟨3779037,4044432⟩,
  ⟨3778916,4044319⟩,
  ⟨3778796,4044205⟩,
  ⟨3778675,4044092⟩,
  ⟨3778555,4043979⟩,
  ⟨3778435,4043866⟩,
  ⟨3778314,4043752⟩,
  ⟨3778194,4043639⟩,
  ⟨3778074,4043526⟩,
  ⟨3777954,4043413⟩,
  ⟨3777833,4043300⟩,
  ⟨3777713,4043187⟩,
  ⟨3777593,4043074⟩,
  ⟨3777473,4042961⟩,
  ⟨3777353,4042848⟩,
  ⟨3777233,4042735⟩,
  ⟨3777113,4042622⟩,
  ⟨3776993,4042509⟩,
  ⟨3776873,4042396⟩,
  ⟨3776753,4042283⟩,
  ⟨3776633,4042170⟩,
  ⟨3776513,4042058⟩,
  ⟨3776393,4041945⟩,
  ⟨3776273,4041832⟩,
  ⟨3776153,4041719⟩
]

theorem screenA118500Block04128_04160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04128 screenA118500Boundary04160 screenA118500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4128 screenA118500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04160_04192 : List CellEndpoint := [
  ⟨3776033,4041606⟩,
  ⟨3775914,4041494⟩,
  ⟨3775794,4041381⟩,
  ⟨3775674,4041268⟩,
  ⟨3775554,4041156⟩,
  ⟨3775435,4041043⟩,
  ⟨3775315,4040931⟩,
  ⟨3775195,4040818⟩,
  ⟨3775076,4040705⟩,
  ⟨3774956,4040593⟩,
  ⟨3774837,4040480⟩,
  ⟨3774717,4040368⟩,
  ⟨3774598,4040256⟩,
  ⟨3774478,4040143⟩,
  ⟨3774359,4040031⟩,
  ⟨3774239,4039918⟩,
  ⟨3774120,4039806⟩,
  ⟨3774000,4039694⟩,
  ⟨3773881,4039581⟩,
  ⟨3773762,4039469⟩,
  ⟨3773642,4039357⟩,
  ⟨3773523,4039245⟩,
  ⟨3773404,4039133⟩,
  ⟨3773285,4039020⟩,
  ⟨3773165,4038908⟩,
  ⟨3773046,4038796⟩,
  ⟨3772927,4038684⟩,
  ⟨3772808,4038572⟩,
  ⟨3772689,4038460⟩,
  ⟨3772570,4038348⟩,
  ⟨3772451,4038236⟩,
  ⟨3772332,4038124⟩
]

theorem screenA118500Block04160_04192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04160 screenA118500Boundary04192 screenA118500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4160 screenA118500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04192_04224 : List CellEndpoint := [
  ⟨3772212,4038012⟩,
  ⟨3772094,4037900⟩,
  ⟨3771975,4037788⟩,
  ⟨3771856,4037676⟩,
  ⟨3771737,4037564⟩,
  ⟨3771618,4037452⟩,
  ⟨3771499,4037341⟩,
  ⟨3771380,4037229⟩,
  ⟨3771261,4037117⟩,
  ⟨3771142,4037005⟩,
  ⟨3771024,4036894⟩,
  ⟨3770905,4036782⟩,
  ⟨3770786,4036670⟩,
  ⟨3770668,4036559⟩,
  ⟨3770549,4036447⟩,
  ⟨3770430,4036335⟩,
  ⟨3770312,4036224⟩,
  ⟨3770193,4036112⟩,
  ⟨3770074,4036001⟩,
  ⟨3769956,4035889⟩,
  ⟨3769837,4035778⟩,
  ⟨3769719,4035666⟩,
  ⟨3769600,4035555⟩,
  ⟨3769482,4035443⟩,
  ⟨3769364,4035332⟩,
  ⟨3769245,4035221⟩,
  ⟨3769127,4035109⟩,
  ⟨3769008,4034998⟩,
  ⟨3768890,4034887⟩,
  ⟨3768772,4034775⟩,
  ⟨3768654,4034664⟩,
  ⟨3768535,4034553⟩
]

theorem screenA118500Block04192_04224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04192 screenA118500Boundary04224 screenA118500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4192 screenA118500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04224_04256 : List CellEndpoint := [
  ⟨3768417,4034442⟩,
  ⟨3768299,4034331⟩,
  ⟨3768181,4034219⟩,
  ⟨3768063,4034108⟩,
  ⟨3767944,4033997⟩,
  ⟨3767826,4033886⟩,
  ⟨3767708,4033775⟩,
  ⟨3767590,4033664⟩,
  ⟨3767472,4033553⟩,
  ⟨3767354,4033442⟩,
  ⟨3767236,4033331⟩,
  ⟨3767118,4033220⟩,
  ⟨3767000,4033109⟩,
  ⟨3766882,4032998⟩,
  ⟨3766765,4032887⟩,
  ⟨3766647,4032777⟩,
  ⟨3766529,4032666⟩,
  ⟨3766411,4032555⟩,
  ⟨3766293,4032444⟩,
  ⟨3766176,4032333⟩,
  ⟨3766058,4032223⟩,
  ⟨3765940,4032112⟩,
  ⟨3765822,4032001⟩,
  ⟨3765705,4031891⟩,
  ⟨3765587,4031780⟩,
  ⟨3765470,4031669⟩,
  ⟨3765352,4031559⟩,
  ⟨3765234,4031448⟩,
  ⟨3765117,4031338⟩,
  ⟨3764999,4031227⟩,
  ⟨3764882,4031117⟩,
  ⟨3764764,4031006⟩
]

theorem screenA118500Block04224_04256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04224 screenA118500Boundary04256 screenA118500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4224 screenA118500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04256_04288 : List CellEndpoint := [
  ⟨3764647,4030896⟩,
  ⟨3764530,4030785⟩,
  ⟨3764412,4030675⟩,
  ⟨3764295,4030565⟩,
  ⟨3764177,4030454⟩,
  ⟨3764060,4030344⟩,
  ⟨3763943,4030234⟩,
  ⟨3763826,4030123⟩,
  ⟨3763708,4030013⟩,
  ⟨3763591,4029903⟩,
  ⟨3763474,4029793⟩,
  ⟨3763357,4029682⟩,
  ⟨3763240,4029572⟩,
  ⟨3763122,4029462⟩,
  ⟨3763005,4029352⟩,
  ⟨3762888,4029242⟩,
  ⟨3762771,4029132⟩,
  ⟨3762654,4029022⟩,
  ⟨3762537,4028912⟩,
  ⟨3762420,4028802⟩,
  ⟨3762303,4028692⟩,
  ⟨3762186,4028582⟩,
  ⟨3762069,4028472⟩,
  ⟨3761952,4028362⟩,
  ⟨3761836,4028252⟩,
  ⟨3761719,4028142⟩,
  ⟨3761602,4028032⟩,
  ⟨3761485,4027922⟩,
  ⟨3761368,4027813⟩,
  ⟨3761252,4027703⟩,
  ⟨3761135,4027593⟩,
  ⟨3761018,4027483⟩
]

theorem screenA118500Block04256_04288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04256 screenA118500Boundary04288 screenA118500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4256 screenA118500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04288_04320 : List CellEndpoint := [
  ⟨3760902,4027374⟩,
  ⟨3760785,4027264⟩,
  ⟨3760668,4027154⟩,
  ⟨3760552,4027045⟩,
  ⟨3760435,4026935⟩,
  ⟨3760319,4026825⟩,
  ⟨3760202,4026716⟩,
  ⟨3760086,4026606⟩,
  ⟨3759969,4026497⟩,
  ⟨3759853,4026387⟩,
  ⟨3759736,4026278⟩,
  ⟨3759620,4026168⟩,
  ⟨3759503,4026059⟩,
  ⟨3759387,4025949⟩,
  ⟨3759271,4025840⟩,
  ⟨3759154,4025731⟩,
  ⟨3759038,4025621⟩,
  ⟨3758922,4025512⟩,
  ⟨3758806,4025403⟩,
  ⟨3758689,4025293⟩,
  ⟨3758573,4025184⟩,
  ⟨3758457,4025075⟩,
  ⟨3758341,4024966⟩,
  ⟨3758225,4024856⟩,
  ⟨3758109,4024747⟩,
  ⟨3757993,4024638⟩,
  ⟨3757877,4024529⟩,
  ⟨3757761,4024420⟩,
  ⟨3757645,4024311⟩,
  ⟨3757529,4024202⟩,
  ⟨3757413,4024093⟩,
  ⟨3757297,4023984⟩
]

theorem screenA118500Block04288_04320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04288 screenA118500Boundary04320 screenA118500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4288 screenA118500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04320_04352 : List CellEndpoint := [
  ⟨3757181,4023875⟩,
  ⟨3757065,4023766⟩,
  ⟨3756949,4023657⟩,
  ⟨3756833,4023548⟩,
  ⟨3756717,4023439⟩,
  ⟨3756602,4023330⟩,
  ⟨3756486,4023221⟩,
  ⟨3756370,4023113⟩,
  ⟨3756254,4023004⟩,
  ⟨3756139,4022895⟩,
  ⟨3756023,4022786⟩,
  ⟨3755907,4022677⟩,
  ⟨3755792,4022569⟩,
  ⟨3755676,4022460⟩,
  ⟨3755561,4022351⟩,
  ⟨3755445,4022243⟩,
  ⟨3755329,4022134⟩,
  ⟨3755214,4022025⟩,
  ⟨3755098,4021917⟩,
  ⟨3754983,4021808⟩,
  ⟨3754868,4021700⟩,
  ⟨3754752,4021591⟩,
  ⟨3754637,4021483⟩,
  ⟨3754521,4021374⟩,
  ⟨3754406,4021266⟩,
  ⟨3754291,4021157⟩,
  ⟨3754175,4021049⟩,
  ⟨3754060,4020941⟩,
  ⟨3753945,4020832⟩,
  ⟨3753830,4020724⟩,
  ⟨3753714,4020616⟩,
  ⟨3753599,4020507⟩
]

theorem screenA118500Block04320_04352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04320 screenA118500Boundary04352 screenA118500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4320 screenA118500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04352_04384 : List CellEndpoint := [
  ⟨3753484,4020399⟩,
  ⟨3753369,4020291⟩,
  ⟨3753254,4020183⟩,
  ⟨3753139,4020074⟩,
  ⟨3753024,4019966⟩,
  ⟨3752909,4019858⟩,
  ⟨3752794,4019750⟩,
  ⟨3752679,4019642⟩,
  ⟨3752564,4019534⟩,
  ⟨3752449,4019426⟩,
  ⟨3752334,4019318⟩,
  ⟨3752219,4019210⟩,
  ⟨3752104,4019102⟩,
  ⟨3751989,4018994⟩,
  ⟨3751874,4018886⟩,
  ⟨3751760,4018778⟩,
  ⟨3751645,4018670⟩,
  ⟨3751530,4018562⟩,
  ⟨3751415,4018454⟩,
  ⟨3751301,4018346⟩,
  ⟨3751186,4018238⟩,
  ⟨3751071,4018131⟩,
  ⟨3750956,4018023⟩,
  ⟨3750842,4017915⟩,
  ⟨3750727,4017807⟩,
  ⟨3750613,4017700⟩,
  ⟨3750498,4017592⟩,
  ⟨3750384,4017484⟩,
  ⟨3750269,4017377⟩,
  ⟨3750155,4017269⟩,
  ⟨3750040,4017161⟩,
  ⟨3749926,4017054⟩
]

theorem screenA118500Block04352_04384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04352 screenA118500Boundary04384 screenA118500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4352 screenA118500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04384_04416 : List CellEndpoint := [
  ⟨3749811,4016946⟩,
  ⟨3749697,4016839⟩,
  ⟨3749582,4016731⟩,
  ⟨3749468,4016624⟩,
  ⟨3749354,4016516⟩,
  ⟨3749240,4016409⟩,
  ⟨3749125,4016301⟩,
  ⟨3749011,4016194⟩,
  ⟨3748897,4016086⟩,
  ⟨3748783,4015979⟩,
  ⟨3748668,4015872⟩,
  ⟨3748554,4015764⟩,
  ⟨3748440,4015657⟩,
  ⟨3748326,4015550⟩,
  ⟨3748212,4015443⟩,
  ⟨3748098,4015335⟩,
  ⟨3747984,4015228⟩,
  ⟨3747870,4015121⟩,
  ⟨3747756,4015014⟩,
  ⟨3747642,4014907⟩,
  ⟨3747528,4014800⟩,
  ⟨3747414,4014692⟩,
  ⟨3747300,4014585⟩,
  ⟨3747186,4014478⟩,
  ⟨3747072,4014371⟩,
  ⟨3746958,4014264⟩,
  ⟨3746844,4014157⟩,
  ⟨3746731,4014050⟩,
  ⟨3746617,4013943⟩,
  ⟨3746503,4013836⟩,
  ⟨3746389,4013730⟩,
  ⟨3746276,4013623⟩
]

theorem screenA118500Block04384_04416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04384 screenA118500Boundary04416 screenA118500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4384 screenA118500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04416_04448 : List CellEndpoint := [
  ⟨3746162,4013516⟩,
  ⟨3746048,4013409⟩,
  ⟨3745935,4013302⟩,
  ⟨3745821,4013195⟩,
  ⟨3745707,4013089⟩,
  ⟨3745594,4012982⟩,
  ⟨3745480,4012875⟩,
  ⟨3745367,4012768⟩,
  ⟨3745253,4012662⟩,
  ⟨3745140,4012555⟩,
  ⟨3745026,4012448⟩,
  ⟨3744913,4012342⟩,
  ⟨3744799,4012235⟩,
  ⟨3744686,4012128⟩,
  ⟨3744573,4012022⟩,
  ⟨3744459,4011915⟩,
  ⟨3744346,4011809⟩,
  ⟨3744233,4011702⟩,
  ⟨3744119,4011596⟩,
  ⟨3744006,4011489⟩,
  ⟨3743893,4011383⟩,
  ⟨3743780,4011277⟩,
  ⟨3743666,4011170⟩,
  ⟨3743553,4011064⟩,
  ⟨3743440,4010957⟩,
  ⟨3743327,4010851⟩,
  ⟨3743214,4010745⟩,
  ⟨3743101,4010639⟩,
  ⟨3742988,4010532⟩,
  ⟨3742875,4010426⟩,
  ⟨3742762,4010320⟩,
  ⟨3742649,4010214⟩
]

theorem screenA118500Block04416_04448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04416 screenA118500Boundary04448 screenA118500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4416 screenA118500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04448_04480 : List CellEndpoint := [
  ⟨3742536,4010107⟩,
  ⟨3742423,4010001⟩,
  ⟨3742310,4009895⟩,
  ⟨3742197,4009789⟩,
  ⟨3742084,4009683⟩,
  ⟨3741971,4009577⟩,
  ⟨3741858,4009471⟩,
  ⟨3741745,4009365⟩,
  ⟨3741633,4009259⟩,
  ⟨3741520,4009153⟩,
  ⟨3741407,4009047⟩,
  ⟨3741294,4008941⟩,
  ⟨3741182,4008835⟩,
  ⟨3741069,4008729⟩,
  ⟨3740956,4008623⟩,
  ⟨3740844,4008517⟩,
  ⟨3740731,4008412⟩,
  ⟨3740619,4008306⟩,
  ⟨3740506,4008200⟩,
  ⟨3740393,4008094⟩,
  ⟨3740281,4007988⟩,
  ⟨3740168,4007883⟩,
  ⟨3740056,4007777⟩,
  ⟨3739943,4007671⟩,
  ⟨3739831,4007566⟩,
  ⟨3739719,4007460⟩,
  ⟨3739606,4007354⟩,
  ⟨3739494,4007249⟩,
  ⟨3739381,4007143⟩,
  ⟨3739269,4007038⟩,
  ⟨3739157,4006932⟩,
  ⟨3739045,4006827⟩
]

theorem screenA118500Block04448_04480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04448 screenA118500Boundary04480 screenA118500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4448 screenA118500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04480_04512 : List CellEndpoint := [
  ⟨3738932,4006721⟩,
  ⟨3738820,4006616⟩,
  ⟨3738708,4006510⟩,
  ⟨3738596,4006405⟩,
  ⟨3738483,4006299⟩,
  ⟨3738371,4006194⟩,
  ⟨3738259,4006088⟩,
  ⟨3738147,4005983⟩,
  ⟨3738035,4005878⟩,
  ⟨3737923,4005772⟩,
  ⟨3737811,4005667⟩,
  ⟨3737699,4005562⟩,
  ⟨3737587,4005457⟩,
  ⟨3737475,4005351⟩,
  ⟨3737363,4005246⟩,
  ⟨3737251,4005141⟩,
  ⟨3737139,4005036⟩,
  ⟨3737027,4004931⟩,
  ⟨3736915,4004826⟩,
  ⟨3736803,4004721⟩,
  ⟨3736692,4004615⟩,
  ⟨3736580,4004510⟩,
  ⟨3736468,4004405⟩,
  ⟨3736356,4004300⟩,
  ⟨3736244,4004195⟩,
  ⟨3736133,4004090⟩,
  ⟨3736021,4003985⟩,
  ⟨3735909,4003880⟩,
  ⟨3735798,4003776⟩,
  ⟨3735686,4003671⟩,
  ⟨3735575,4003566⟩,
  ⟨3735463,4003461⟩
]

theorem screenA118500Block04480_04512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04480 screenA118500Boundary04512 screenA118500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4480 screenA118500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04512_04544 : List CellEndpoint := [
  ⟨3735351,4003356⟩,
  ⟨3735240,4003251⟩,
  ⟨3735128,4003146⟩,
  ⟨3735017,4003042⟩,
  ⟨3734905,4002937⟩,
  ⟨3734794,4002832⟩,
  ⟨3734682,4002728⟩,
  ⟨3734571,4002623⟩,
  ⟨3734460,4002518⟩,
  ⟨3734348,4002414⟩,
  ⟨3734237,4002309⟩,
  ⟨3734126,4002204⟩,
  ⟨3734014,4002100⟩,
  ⟨3733903,4001995⟩,
  ⟨3733792,4001891⟩,
  ⟨3733680,4001786⟩,
  ⟨3733569,4001682⟩,
  ⟨3733458,4001577⟩,
  ⟨3733347,4001473⟩,
  ⟨3733236,4001368⟩,
  ⟨3733125,4001264⟩,
  ⟨3733013,4001159⟩,
  ⟨3732902,4001055⟩,
  ⟨3732791,4000951⟩,
  ⟨3732680,4000846⟩,
  ⟨3732569,4000742⟩,
  ⟨3732458,4000638⟩,
  ⟨3732347,4000533⟩,
  ⟨3732236,4000429⟩,
  ⟨3732125,4000325⟩,
  ⟨3732014,4000221⟩,
  ⟨3731904,4000117⟩
]

theorem screenA118500Block04512_04544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04512 screenA118500Boundary04544 screenA118500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4512 screenA118500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04544_04576 : List CellEndpoint := [
  ⟨3731793,4000012⟩,
  ⟨3731682,3999908⟩,
  ⟨3731571,3999804⟩,
  ⟨3731460,3999700⟩,
  ⟨3731349,3999596⟩,
  ⟨3731239,3999492⟩,
  ⟨3731128,3999388⟩,
  ⟨3731017,3999284⟩,
  ⟨3730906,3999180⟩,
  ⟨3730796,3999076⟩,
  ⟨3730685,3998972⟩,
  ⟨3730574,3998868⟩,
  ⟨3730464,3998764⟩,
  ⟨3730353,3998660⟩,
  ⟨3730243,3998556⟩,
  ⟨3730132,3998452⟩,
  ⟨3730022,3998348⟩,
  ⟨3729911,3998245⟩,
  ⟨3729801,3998141⟩,
  ⟨3729690,3998037⟩,
  ⟨3729580,3997933⟩,
  ⟨3729469,3997830⟩,
  ⟨3729359,3997726⟩,
  ⟨3729248,3997622⟩,
  ⟨3729138,3997518⟩,
  ⟨3729028,3997415⟩,
  ⟨3728917,3997311⟩,
  ⟨3728807,3997208⟩,
  ⟨3728697,3997104⟩,
  ⟨3728587,3997000⟩,
  ⟨3728476,3996897⟩,
  ⟨3728366,3996793⟩
]

theorem screenA118500Block04544_04576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04544 screenA118500Boundary04576 screenA118500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4544 screenA118500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04576_04608 : List CellEndpoint := [
  ⟨3728256,3996690⟩,
  ⟨3728146,3996586⟩,
  ⟨3728036,3996483⟩,
  ⟨3727925,3996379⟩,
  ⟨3727815,3996276⟩,
  ⟨3727705,3996172⟩,
  ⟨3727595,3996069⟩,
  ⟨3727485,3995966⟩,
  ⟨3727375,3995862⟩,
  ⟨3727265,3995759⟩,
  ⟨3727155,3995656⟩,
  ⟨3727045,3995552⟩,
  ⟨3726935,3995449⟩,
  ⟨3726825,3995346⟩,
  ⟨3726715,3995243⟩,
  ⟨3726606,3995139⟩,
  ⟨3726496,3995036⟩,
  ⟨3726386,3994933⟩,
  ⟨3726276,3994830⟩,
  ⟨3726166,3994727⟩,
  ⟨3726056,3994624⟩,
  ⟨3725947,3994520⟩,
  ⟨3725837,3994417⟩,
  ⟨3725727,3994314⟩,
  ⟨3725618,3994211⟩,
  ⟨3725508,3994108⟩,
  ⟨3725398,3994005⟩,
  ⟨3725289,3993902⟩,
  ⟨3725179,3993799⟩,
  ⟨3725069,3993696⟩,
  ⟨3724960,3993594⟩,
  ⟨3724850,3993491⟩
]

theorem screenA118500Block04576_04608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04576 screenA118500Boundary04608 screenA118500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 4576 screenA118500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows04096_04160 : List CellEndpoint := screenA118500Rows04096_04128++screenA118500Rows04128_04160
theorem screenA118500Block04096_04160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary04160 screenA118500Rows04096_04160 :=
  screenA118500Block04096_04128.append screenA118500Block04128_04160

def screenA118500Rows04160_04224 : List CellEndpoint := screenA118500Rows04160_04192++screenA118500Rows04192_04224
theorem screenA118500Block04160_04224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04160 screenA118500Boundary04224 screenA118500Rows04160_04224 :=
  screenA118500Block04160_04192.append screenA118500Block04192_04224

def screenA118500Rows04096_04224 : List CellEndpoint := screenA118500Rows04096_04160++screenA118500Rows04160_04224
theorem screenA118500Block04096_04224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary04224 screenA118500Rows04096_04224 :=
  screenA118500Block04096_04160.append screenA118500Block04160_04224

def screenA118500Rows04224_04288 : List CellEndpoint := screenA118500Rows04224_04256++screenA118500Rows04256_04288
theorem screenA118500Block04224_04288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04224 screenA118500Boundary04288 screenA118500Rows04224_04288 :=
  screenA118500Block04224_04256.append screenA118500Block04256_04288

def screenA118500Rows04288_04352 : List CellEndpoint := screenA118500Rows04288_04320++screenA118500Rows04320_04352
theorem screenA118500Block04288_04352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04288 screenA118500Boundary04352 screenA118500Rows04288_04352 :=
  screenA118500Block04288_04320.append screenA118500Block04320_04352

def screenA118500Rows04224_04352 : List CellEndpoint := screenA118500Rows04224_04288++screenA118500Rows04288_04352
theorem screenA118500Block04224_04352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04224 screenA118500Boundary04352 screenA118500Rows04224_04352 :=
  screenA118500Block04224_04288.append screenA118500Block04288_04352

def screenA118500Rows04096_04352 : List CellEndpoint := screenA118500Rows04096_04224++screenA118500Rows04224_04352
theorem screenA118500Block04096_04352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary04352 screenA118500Rows04096_04352 :=
  screenA118500Block04096_04224.append screenA118500Block04224_04352

def screenA118500Rows04352_04416 : List CellEndpoint := screenA118500Rows04352_04384++screenA118500Rows04384_04416
theorem screenA118500Block04352_04416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04352 screenA118500Boundary04416 screenA118500Rows04352_04416 :=
  screenA118500Block04352_04384.append screenA118500Block04384_04416

def screenA118500Rows04416_04480 : List CellEndpoint := screenA118500Rows04416_04448++screenA118500Rows04448_04480
theorem screenA118500Block04416_04480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04416 screenA118500Boundary04480 screenA118500Rows04416_04480 :=
  screenA118500Block04416_04448.append screenA118500Block04448_04480

def screenA118500Rows04352_04480 : List CellEndpoint := screenA118500Rows04352_04416++screenA118500Rows04416_04480
theorem screenA118500Block04352_04480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04352 screenA118500Boundary04480 screenA118500Rows04352_04480 :=
  screenA118500Block04352_04416.append screenA118500Block04416_04480

def screenA118500Rows04480_04544 : List CellEndpoint := screenA118500Rows04480_04512++screenA118500Rows04512_04544
theorem screenA118500Block04480_04544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04480 screenA118500Boundary04544 screenA118500Rows04480_04544 :=
  screenA118500Block04480_04512.append screenA118500Block04512_04544

def screenA118500Rows04544_04608 : List CellEndpoint := screenA118500Rows04544_04576++screenA118500Rows04576_04608
theorem screenA118500Block04544_04608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04544 screenA118500Boundary04608 screenA118500Rows04544_04608 :=
  screenA118500Block04544_04576.append screenA118500Block04576_04608

def screenA118500Rows04480_04608 : List CellEndpoint := screenA118500Rows04480_04544++screenA118500Rows04544_04608
theorem screenA118500Block04480_04608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04480 screenA118500Boundary04608 screenA118500Rows04480_04608 :=
  screenA118500Block04480_04544.append screenA118500Block04544_04608

def screenA118500Rows04352_04608 : List CellEndpoint := screenA118500Rows04352_04480++screenA118500Rows04480_04608
theorem screenA118500Block04352_04608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04352 screenA118500Boundary04608 screenA118500Rows04352_04608 :=
  screenA118500Block04352_04480.append screenA118500Block04480_04608

def screenA118500Rows04096_04608 : List CellEndpoint := screenA118500Rows04096_04352++screenA118500Rows04352_04608
theorem screenA118500Block04096_04608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary04608 screenA118500Rows04096_04608 :=
  screenA118500Block04096_04352.append screenA118500Block04352_04608

end V8.RealModel.ScreenGrid
