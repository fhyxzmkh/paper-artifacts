import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows09216_09248 : List CellEndpoint := [
  ⟨3439470,3728437⟩,
  ⟨3439410,3728382⟩,
  ⟨3439350,3728328⟩,
  ⟨3439291,3728273⟩,
  ⟨3439231,3728218⟩,
  ⟨3439171,3728164⟩,
  ⟨3439112,3728109⟩,
  ⟨3439052,3728054⟩,
  ⟨3438992,3728000⟩,
  ⟨3438932,3727945⟩,
  ⟨3438873,3727890⟩,
  ⟨3438813,3727836⟩,
  ⟨3438753,3727781⟩,
  ⟨3438693,3727726⟩,
  ⟨3438634,3727672⟩,
  ⟨3438574,3727617⟩,
  ⟨3438514,3727563⟩,
  ⟨3438455,3727508⟩,
  ⟨3438395,3727453⟩,
  ⟨3438335,3727399⟩,
  ⟨3438276,3727344⟩,
  ⟨3438216,3727290⟩,
  ⟨3438156,3727235⟩,
  ⟨3438097,3727180⟩,
  ⟨3438037,3727126⟩,
  ⟨3437977,3727071⟩,
  ⟨3437918,3727017⟩,
  ⟨3437858,3726962⟩,
  ⟨3437798,3726908⟩,
  ⟨3437739,3726853⟩,
  ⟨3437679,3726798⟩,
  ⟨3437620,3726744⟩
]

theorem screenA156000Block09216_09248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary09248 screenA156000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9216 screenA156000Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09248_09280 : List CellEndpoint := [
  ⟨3437560,3726689⟩,
  ⟨3437500,3726635⟩,
  ⟨3437441,3726580⟩,
  ⟨3437381,3726526⟩,
  ⟨3437322,3726471⟩,
  ⟨3437262,3726417⟩,
  ⟨3437202,3726362⟩,
  ⟨3437143,3726308⟩,
  ⟨3437083,3726253⟩,
  ⟨3437024,3726199⟩,
  ⟨3436964,3726144⟩,
  ⟨3436905,3726090⟩,
  ⟨3436845,3726035⟩,
  ⟨3436785,3725981⟩,
  ⟨3436726,3725926⟩,
  ⟨3436666,3725872⟩,
  ⟨3436607,3725817⟩,
  ⟨3436547,3725763⟩,
  ⟨3436488,3725709⟩,
  ⟨3436428,3725654⟩,
  ⟨3436369,3725600⟩,
  ⟨3436309,3725545⟩,
  ⟨3436250,3725491⟩,
  ⟨3436190,3725436⟩,
  ⟨3436131,3725382⟩,
  ⟨3436071,3725328⟩,
  ⟨3436012,3725273⟩,
  ⟨3435952,3725219⟩,
  ⟨3435893,3725164⟩,
  ⟨3435833,3725110⟩,
  ⟨3435774,3725056⟩,
  ⟨3435714,3725001⟩
]

theorem screenA156000Block09248_09280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09248 screenA156000Boundary09280 screenA156000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9248 screenA156000Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09280_09312 : List CellEndpoint := [
  ⟨3435655,3724947⟩,
  ⟨3435596,3724893⟩,
  ⟨3435536,3724838⟩,
  ⟨3435477,3724784⟩,
  ⟨3435417,3724730⟩,
  ⟨3435358,3724675⟩,
  ⟨3435298,3724621⟩,
  ⟨3435239,3724566⟩,
  ⟨3435180,3724512⟩,
  ⟨3435120,3724458⟩,
  ⟨3435061,3724404⟩,
  ⟨3435001,3724349⟩,
  ⟨3434942,3724295⟩,
  ⟨3434883,3724241⟩,
  ⟨3434823,3724186⟩,
  ⟨3434764,3724132⟩,
  ⟨3434705,3724078⟩,
  ⟨3434645,3724023⟩,
  ⟨3434586,3723969⟩,
  ⟨3434526,3723915⟩,
  ⟨3434467,3723861⟩,
  ⟨3434408,3723806⟩,
  ⟨3434348,3723752⟩,
  ⟨3434289,3723698⟩,
  ⟨3434230,3723644⟩,
  ⟨3434170,3723589⟩,
  ⟨3434111,3723535⟩,
  ⟨3434052,3723481⟩,
  ⟨3433993,3723427⟩,
  ⟨3433933,3723372⟩,
  ⟨3433874,3723318⟩,
  ⟨3433815,3723264⟩
]

theorem screenA156000Block09280_09312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09280 screenA156000Boundary09312 screenA156000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9280 screenA156000Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09312_09344 : List CellEndpoint := [
  ⟨3433755,3723210⟩,
  ⟨3433696,3723156⟩,
  ⟨3433637,3723101⟩,
  ⟨3433578,3723047⟩,
  ⟨3433518,3722993⟩,
  ⟨3433459,3722939⟩,
  ⟨3433400,3722885⟩,
  ⟨3433341,3722831⟩,
  ⟨3433281,3722776⟩,
  ⟨3433222,3722722⟩,
  ⟨3433163,3722668⟩,
  ⟨3433104,3722614⟩,
  ⟨3433044,3722560⟩,
  ⟨3432985,3722506⟩,
  ⟨3432926,3722451⟩,
  ⟨3432867,3722397⟩,
  ⟨3432808,3722343⟩,
  ⟨3432748,3722289⟩,
  ⟨3432689,3722235⟩,
  ⟨3432630,3722181⟩,
  ⟨3432571,3722127⟩,
  ⟨3432512,3722073⟩,
  ⟨3432453,3722019⟩,
  ⟨3432393,3721965⟩,
  ⟨3432334,3721910⟩,
  ⟨3432275,3721856⟩,
  ⟨3432216,3721802⟩,
  ⟨3432157,3721748⟩,
  ⟨3432098,3721694⟩,
  ⟨3432039,3721640⟩,
  ⟨3431979,3721586⟩,
  ⟨3431920,3721532⟩
]

theorem screenA156000Block09312_09344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09312 screenA156000Boundary09344 screenA156000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9312 screenA156000Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09344_09376 : List CellEndpoint := [
  ⟨3431861,3721478⟩,
  ⟨3431802,3721424⟩,
  ⟨3431743,3721370⟩,
  ⟨3431684,3721316⟩,
  ⟨3431625,3721262⟩,
  ⟨3431566,3721208⟩,
  ⟨3431507,3721154⟩,
  ⟨3431447,3721100⟩,
  ⟨3431388,3721046⟩,
  ⟨3431329,3720992⟩,
  ⟨3431270,3720938⟩,
  ⟨3431211,3720884⟩,
  ⟨3431152,3720830⟩,
  ⟨3431093,3720776⟩,
  ⟨3431034,3720722⟩,
  ⟨3430975,3720668⟩,
  ⟨3430916,3720614⟩,
  ⟨3430857,3720560⟩,
  ⟨3430798,3720506⟩,
  ⟨3430739,3720452⟩,
  ⟨3430680,3720398⟩,
  ⟨3430621,3720344⟩,
  ⟨3430562,3720290⟩,
  ⟨3430503,3720236⟩,
  ⟨3430444,3720182⟩,
  ⟨3430385,3720129⟩,
  ⟨3430326,3720075⟩,
  ⟨3430267,3720021⟩,
  ⟨3430208,3719967⟩,
  ⟨3430149,3719913⟩,
  ⟨3430090,3719859⟩,
  ⟨3430031,3719805⟩
]

theorem screenA156000Block09344_09376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09344 screenA156000Boundary09376 screenA156000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9344 screenA156000Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09376_09408 : List CellEndpoint := [
  ⟨3429972,3719751⟩,
  ⟨3429913,3719697⟩,
  ⟨3429854,3719644⟩,
  ⟨3429795,3719590⟩,
  ⟨3429736,3719536⟩,
  ⟨3429677,3719482⟩,
  ⟨3429618,3719428⟩,
  ⟨3429559,3719374⟩,
  ⟨3429500,3719320⟩,
  ⟨3429441,3719267⟩,
  ⟨3429383,3719213⟩,
  ⟨3429324,3719159⟩,
  ⟨3429265,3719105⟩,
  ⟨3429206,3719051⟩,
  ⟨3429147,3718997⟩,
  ⟨3429088,3718944⟩,
  ⟨3429029,3718890⟩,
  ⟨3428970,3718836⟩,
  ⟨3428911,3718782⟩,
  ⟨3428853,3718729⟩,
  ⟨3428794,3718675⟩,
  ⟨3428735,3718621⟩,
  ⟨3428676,3718567⟩,
  ⟨3428617,3718513⟩,
  ⟨3428558,3718460⟩,
  ⟨3428499,3718406⟩,
  ⟨3428441,3718352⟩,
  ⟨3428382,3718298⟩,
  ⟨3428323,3718245⟩,
  ⟨3428264,3718191⟩,
  ⟨3428205,3718137⟩,
  ⟨3428147,3718083⟩
]

theorem screenA156000Block09376_09408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09376 screenA156000Boundary09408 screenA156000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9376 screenA156000Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09408_09440 : List CellEndpoint := [
  ⟨3428088,3718030⟩,
  ⟨3428029,3717976⟩,
  ⟨3427970,3717922⟩,
  ⟨3427911,3717869⟩,
  ⟨3427853,3717815⟩,
  ⟨3427794,3717761⟩,
  ⟨3427735,3717708⟩,
  ⟨3427676,3717654⟩,
  ⟨3427618,3717600⟩,
  ⟨3427559,3717547⟩,
  ⟨3427500,3717493⟩,
  ⟨3427441,3717439⟩,
  ⟨3427383,3717386⟩,
  ⟨3427324,3717332⟩,
  ⟨3427265,3717278⟩,
  ⟨3427206,3717225⟩,
  ⟨3427148,3717171⟩,
  ⟨3427089,3717117⟩,
  ⟨3427030,3717064⟩,
  ⟨3426972,3717010⟩,
  ⟨3426913,3716956⟩,
  ⟨3426854,3716903⟩,
  ⟨3426795,3716849⟩,
  ⟨3426737,3716796⟩,
  ⟨3426678,3716742⟩,
  ⟨3426619,3716688⟩,
  ⟨3426561,3716635⟩,
  ⟨3426502,3716581⟩,
  ⟨3426443,3716528⟩,
  ⟨3426385,3716474⟩,
  ⟨3426326,3716421⟩,
  ⟨3426267,3716367⟩
]

theorem screenA156000Block09408_09440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09408 screenA156000Boundary09440 screenA156000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9408 screenA156000Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09440_09472 : List CellEndpoint := [
  ⟨3426209,3716313⟩,
  ⟨3426150,3716260⟩,
  ⟨3426092,3716206⟩,
  ⟨3426033,3716153⟩,
  ⟨3425974,3716099⟩,
  ⟨3425916,3716046⟩,
  ⟨3425857,3715992⟩,
  ⟨3425798,3715939⟩,
  ⟨3425740,3715885⟩,
  ⟨3425681,3715832⟩,
  ⟨3425623,3715778⟩,
  ⟨3425564,3715725⟩,
  ⟨3425506,3715671⟩,
  ⟨3425447,3715618⟩,
  ⟨3425388,3715564⟩,
  ⟨3425330,3715511⟩,
  ⟨3425271,3715457⟩,
  ⟨3425213,3715404⟩,
  ⟨3425154,3715350⟩,
  ⟨3425096,3715297⟩,
  ⟨3425037,3715243⟩,
  ⟨3424979,3715190⟩,
  ⟨3424920,3715136⟩,
  ⟨3424861,3715083⟩,
  ⟨3424803,3715029⟩,
  ⟨3424744,3714976⟩,
  ⟨3424686,3714923⟩,
  ⟨3424627,3714869⟩,
  ⟨3424569,3714816⟩,
  ⟨3424510,3714762⟩,
  ⟨3424452,3714709⟩,
  ⟨3424393,3714656⟩
]

theorem screenA156000Block09440_09472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09440 screenA156000Boundary09472 screenA156000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9440 screenA156000Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09472_09504 : List CellEndpoint := [
  ⟨3424335,3714602⟩,
  ⟨3424276,3714549⟩,
  ⟨3424218,3714495⟩,
  ⟨3424159,3714442⟩,
  ⟨3424101,3714389⟩,
  ⟨3424043,3714335⟩,
  ⟨3423984,3714282⟩,
  ⟨3423926,3714228⟩,
  ⟨3423867,3714175⟩,
  ⟨3423809,3714122⟩,
  ⟨3423750,3714068⟩,
  ⟨3423692,3714015⟩,
  ⟨3423634,3713962⟩,
  ⟨3423575,3713908⟩,
  ⟨3423517,3713855⟩,
  ⟨3423458,3713802⟩,
  ⟨3423400,3713748⟩,
  ⟨3423341,3713695⟩,
  ⟨3423283,3713642⟩,
  ⟨3423225,3713588⟩,
  ⟨3423166,3713535⟩,
  ⟨3423108,3713482⟩,
  ⟨3423050,3713429⟩,
  ⟨3422991,3713375⟩,
  ⟨3422933,3713322⟩,
  ⟨3422874,3713269⟩,
  ⟨3422816,3713215⟩,
  ⟨3422758,3713162⟩,
  ⟨3422699,3713109⟩,
  ⟨3422641,3713056⟩,
  ⟨3422583,3713002⟩,
  ⟨3422524,3712949⟩
]

theorem screenA156000Block09472_09504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09472 screenA156000Boundary09504 screenA156000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9472 screenA156000Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09504_09536 : List CellEndpoint := [
  ⟨3422466,3712896⟩,
  ⟨3422408,3712843⟩,
  ⟨3422349,3712789⟩,
  ⟨3422291,3712736⟩,
  ⟨3422233,3712683⟩,
  ⟨3422174,3712630⟩,
  ⟨3422116,3712577⟩,
  ⟨3422058,3712523⟩,
  ⟨3422000,3712470⟩,
  ⟨3421941,3712417⟩,
  ⟨3421883,3712364⟩,
  ⟨3421825,3712311⟩,
  ⟨3421766,3712257⟩,
  ⟨3421708,3712204⟩,
  ⟨3421650,3712151⟩,
  ⟨3421592,3712098⟩,
  ⟨3421533,3712045⟩,
  ⟨3421475,3711992⟩,
  ⟨3421417,3711938⟩,
  ⟨3421359,3711885⟩,
  ⟨3421300,3711832⟩,
  ⟨3421242,3711779⟩,
  ⟨3421184,3711726⟩,
  ⟨3421126,3711673⟩,
  ⟨3421068,3711620⟩,
  ⟨3421009,3711567⟩,
  ⟨3420951,3711513⟩,
  ⟨3420893,3711460⟩,
  ⟨3420835,3711407⟩,
  ⟨3420777,3711354⟩,
  ⟨3420718,3711301⟩,
  ⟨3420660,3711248⟩
]

theorem screenA156000Block09504_09536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09504 screenA156000Boundary09536 screenA156000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9504 screenA156000Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09536_09568 : List CellEndpoint := [
  ⟨3420602,3711195⟩,
  ⟨3420544,3711142⟩,
  ⟨3420486,3711089⟩,
  ⟨3420428,3711036⟩,
  ⟨3420369,3710983⟩,
  ⟨3420311,3710929⟩,
  ⟨3420253,3710876⟩,
  ⟨3420195,3710823⟩,
  ⟨3420137,3710770⟩,
  ⟨3420079,3710717⟩,
  ⟨3420021,3710664⟩,
  ⟨3419962,3710611⟩,
  ⟨3419904,3710558⟩,
  ⟨3419846,3710505⟩,
  ⟨3419788,3710452⟩,
  ⟨3419730,3710399⟩,
  ⟨3419672,3710346⟩,
  ⟨3419614,3710293⟩,
  ⟨3419556,3710240⟩,
  ⟨3419498,3710187⟩,
  ⟨3419440,3710134⟩,
  ⟨3419382,3710081⟩,
  ⟨3419323,3710028⟩,
  ⟨3419265,3709975⟩,
  ⟨3419207,3709922⟩,
  ⟨3419149,3709869⟩,
  ⟨3419091,3709816⟩,
  ⟨3419033,3709763⟩,
  ⟨3418975,3709710⟩,
  ⟨3418917,3709657⟩,
  ⟨3418859,3709605⟩,
  ⟨3418801,3709552⟩
]

theorem screenA156000Block09536_09568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09536 screenA156000Boundary09568 screenA156000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9536 screenA156000Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09568_09600 : List CellEndpoint := [
  ⟨3418743,3709499⟩,
  ⟨3418685,3709446⟩,
  ⟨3418627,3709393⟩,
  ⟨3418569,3709340⟩,
  ⟨3418511,3709287⟩,
  ⟨3418453,3709234⟩,
  ⟨3418395,3709181⟩,
  ⟨3418337,3709128⟩,
  ⟨3418279,3709075⟩,
  ⟨3418221,3709023⟩,
  ⟨3418163,3708970⟩,
  ⟨3418105,3708917⟩,
  ⟨3418047,3708864⟩,
  ⟨3417989,3708811⟩,
  ⟨3417931,3708758⟩,
  ⟨3417873,3708705⟩,
  ⟨3417816,3708652⟩,
  ⟨3417758,3708600⟩,
  ⟨3417700,3708547⟩,
  ⟨3417642,3708494⟩,
  ⟨3417584,3708441⟩,
  ⟨3417526,3708388⟩,
  ⟨3417468,3708335⟩,
  ⟨3417410,3708283⟩,
  ⟨3417352,3708230⟩,
  ⟨3417294,3708177⟩,
  ⟨3417236,3708124⟩,
  ⟨3417178,3708071⟩,
  ⟨3417121,3708019⟩,
  ⟨3417063,3707966⟩,
  ⟨3417005,3707913⟩,
  ⟨3416947,3707860⟩
]

theorem screenA156000Block09568_09600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09568 screenA156000Boundary09600 screenA156000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9568 screenA156000Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09600_09632 : List CellEndpoint := [
  ⟨3416889,3707808⟩,
  ⟨3416831,3707755⟩,
  ⟨3416773,3707702⟩,
  ⟨3416716,3707649⟩,
  ⟨3416658,3707596⟩,
  ⟨3416600,3707544⟩,
  ⟨3416542,3707491⟩,
  ⟨3416484,3707438⟩,
  ⟨3416426,3707386⟩,
  ⟨3416369,3707333⟩,
  ⟨3416311,3707280⟩,
  ⟨3416253,3707227⟩,
  ⟨3416195,3707175⟩,
  ⟨3416137,3707122⟩,
  ⟨3416079,3707069⟩,
  ⟨3416022,3707017⟩,
  ⟨3415964,3706964⟩,
  ⟨3415906,3706911⟩,
  ⟨3415848,3706858⟩,
  ⟨3415791,3706806⟩,
  ⟨3415733,3706753⟩,
  ⟨3415675,3706700⟩,
  ⟨3415617,3706648⟩,
  ⟨3415560,3706595⟩,
  ⟨3415502,3706542⟩,
  ⟨3415444,3706490⟩,
  ⟨3415386,3706437⟩,
  ⟨3415329,3706384⟩,
  ⟨3415271,3706332⟩,
  ⟨3415213,3706279⟩,
  ⟨3415155,3706227⟩,
  ⟨3415098,3706174⟩
]

theorem screenA156000Block09600_09632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09600 screenA156000Boundary09632 screenA156000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9600 screenA156000Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09632_09664 : List CellEndpoint := [
  ⟨3415040,3706121⟩,
  ⟨3414982,3706069⟩,
  ⟨3414925,3706016⟩,
  ⟨3414867,3705963⟩,
  ⟨3414809,3705911⟩,
  ⟨3414751,3705858⟩,
  ⟨3414694,3705806⟩,
  ⟨3414636,3705753⟩,
  ⟨3414578,3705701⟩,
  ⟨3414521,3705648⟩,
  ⟨3414463,3705595⟩,
  ⟨3414405,3705543⟩,
  ⟨3414348,3705490⟩,
  ⟨3414290,3705438⟩,
  ⟨3414232,3705385⟩,
  ⟨3414175,3705333⟩,
  ⟨3414117,3705280⟩,
  ⟨3414060,3705228⟩,
  ⟨3414002,3705175⟩,
  ⟨3413944,3705122⟩,
  ⟨3413887,3705070⟩,
  ⟨3413829,3705017⟩,
  ⟨3413771,3704965⟩,
  ⟨3413714,3704912⟩,
  ⟨3413656,3704860⟩,
  ⟨3413599,3704807⟩,
  ⟨3413541,3704755⟩,
  ⟨3413483,3704702⟩,
  ⟨3413426,3704650⟩,
  ⟨3413368,3704597⟩,
  ⟨3413311,3704545⟩,
  ⟨3413253,3704492⟩
]

theorem screenA156000Block09632_09664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09632 screenA156000Boundary09664 screenA156000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9632 screenA156000Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09664_09696 : List CellEndpoint := [
  ⟨3413196,3704440⟩,
  ⟨3413138,3704388⟩,
  ⟨3413081,3704335⟩,
  ⟨3413023,3704283⟩,
  ⟨3412965,3704230⟩,
  ⟨3412908,3704178⟩,
  ⟨3412850,3704125⟩,
  ⟨3412793,3704073⟩,
  ⟨3412735,3704020⟩,
  ⟨3412678,3703968⟩,
  ⟨3412620,3703916⟩,
  ⟨3412563,3703863⟩,
  ⟨3412505,3703811⟩,
  ⟨3412448,3703758⟩,
  ⟨3412390,3703706⟩,
  ⟨3412333,3703654⟩,
  ⟨3412275,3703601⟩,
  ⟨3412218,3703549⟩,
  ⟨3412160,3703496⟩,
  ⟨3412103,3703444⟩,
  ⟨3412045,3703392⟩,
  ⟨3411988,3703339⟩,
  ⟨3411931,3703287⟩,
  ⟨3411873,3703235⟩,
  ⟨3411816,3703182⟩,
  ⟨3411758,3703130⟩,
  ⟨3411701,3703078⟩,
  ⟨3411643,3703025⟩,
  ⟨3411586,3702973⟩,
  ⟨3411529,3702921⟩,
  ⟨3411471,3702868⟩,
  ⟨3411414,3702816⟩
]

theorem screenA156000Block09664_09696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09664 screenA156000Boundary09696 screenA156000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9664 screenA156000Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09696_09728 : List CellEndpoint := [
  ⟨3411356,3702764⟩,
  ⟨3411299,3702711⟩,
  ⟨3411241,3702659⟩,
  ⟨3411184,3702607⟩,
  ⟨3411127,3702554⟩,
  ⟨3411069,3702502⟩,
  ⟨3411012,3702450⟩,
  ⟨3410955,3702398⟩,
  ⟨3410897,3702345⟩,
  ⟨3410840,3702293⟩,
  ⟨3410782,3702241⟩,
  ⟨3410725,3702188⟩,
  ⟨3410668,3702136⟩,
  ⟨3410610,3702084⟩,
  ⟨3410553,3702032⟩,
  ⟨3410496,3701979⟩,
  ⟨3410438,3701927⟩,
  ⟨3410381,3701875⟩,
  ⟨3410324,3701823⟩,
  ⟨3410266,3701771⟩,
  ⟨3410209,3701718⟩,
  ⟨3410152,3701666⟩,
  ⟨3410094,3701614⟩,
  ⟨3410037,3701562⟩,
  ⟨3409980,3701509⟩,
  ⟨3409922,3701457⟩,
  ⟨3409865,3701405⟩,
  ⟨3409808,3701353⟩,
  ⟨3409751,3701301⟩,
  ⟨3409693,3701249⟩,
  ⟨3409636,3701196⟩,
  ⟨3409579,3701144⟩
]

theorem screenA156000Block09696_09728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09696 screenA156000Boundary09728 screenA156000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9696 screenA156000Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09216_09280 : List CellEndpoint := screenA156000Rows09216_09248++screenA156000Rows09248_09280
theorem screenA156000Block09216_09280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary09280 screenA156000Rows09216_09280 :=
  screenA156000Block09216_09248.append screenA156000Block09248_09280

def screenA156000Rows09280_09344 : List CellEndpoint := screenA156000Rows09280_09312++screenA156000Rows09312_09344
theorem screenA156000Block09280_09344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09280 screenA156000Boundary09344 screenA156000Rows09280_09344 :=
  screenA156000Block09280_09312.append screenA156000Block09312_09344

def screenA156000Rows09216_09344 : List CellEndpoint := screenA156000Rows09216_09280++screenA156000Rows09280_09344
theorem screenA156000Block09216_09344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary09344 screenA156000Rows09216_09344 :=
  screenA156000Block09216_09280.append screenA156000Block09280_09344

def screenA156000Rows09344_09408 : List CellEndpoint := screenA156000Rows09344_09376++screenA156000Rows09376_09408
theorem screenA156000Block09344_09408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09344 screenA156000Boundary09408 screenA156000Rows09344_09408 :=
  screenA156000Block09344_09376.append screenA156000Block09376_09408

def screenA156000Rows09408_09472 : List CellEndpoint := screenA156000Rows09408_09440++screenA156000Rows09440_09472
theorem screenA156000Block09408_09472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09408 screenA156000Boundary09472 screenA156000Rows09408_09472 :=
  screenA156000Block09408_09440.append screenA156000Block09440_09472

def screenA156000Rows09344_09472 : List CellEndpoint := screenA156000Rows09344_09408++screenA156000Rows09408_09472
theorem screenA156000Block09344_09472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09344 screenA156000Boundary09472 screenA156000Rows09344_09472 :=
  screenA156000Block09344_09408.append screenA156000Block09408_09472

def screenA156000Rows09216_09472 : List CellEndpoint := screenA156000Rows09216_09344++screenA156000Rows09344_09472
theorem screenA156000Block09216_09472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary09472 screenA156000Rows09216_09472 :=
  screenA156000Block09216_09344.append screenA156000Block09344_09472

def screenA156000Rows09472_09536 : List CellEndpoint := screenA156000Rows09472_09504++screenA156000Rows09504_09536
theorem screenA156000Block09472_09536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09472 screenA156000Boundary09536 screenA156000Rows09472_09536 :=
  screenA156000Block09472_09504.append screenA156000Block09504_09536

def screenA156000Rows09536_09600 : List CellEndpoint := screenA156000Rows09536_09568++screenA156000Rows09568_09600
theorem screenA156000Block09536_09600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09536 screenA156000Boundary09600 screenA156000Rows09536_09600 :=
  screenA156000Block09536_09568.append screenA156000Block09568_09600

def screenA156000Rows09472_09600 : List CellEndpoint := screenA156000Rows09472_09536++screenA156000Rows09536_09600
theorem screenA156000Block09472_09600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09472 screenA156000Boundary09600 screenA156000Rows09472_09600 :=
  screenA156000Block09472_09536.append screenA156000Block09536_09600

def screenA156000Rows09600_09664 : List CellEndpoint := screenA156000Rows09600_09632++screenA156000Rows09632_09664
theorem screenA156000Block09600_09664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09600 screenA156000Boundary09664 screenA156000Rows09600_09664 :=
  screenA156000Block09600_09632.append screenA156000Block09632_09664

def screenA156000Rows09664_09728 : List CellEndpoint := screenA156000Rows09664_09696++screenA156000Rows09696_09728
theorem screenA156000Block09664_09728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09664 screenA156000Boundary09728 screenA156000Rows09664_09728 :=
  screenA156000Block09664_09696.append screenA156000Block09696_09728

def screenA156000Rows09600_09728 : List CellEndpoint := screenA156000Rows09600_09664++screenA156000Rows09664_09728
theorem screenA156000Block09600_09728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09600 screenA156000Boundary09728 screenA156000Rows09600_09728 :=
  screenA156000Block09600_09664.append screenA156000Block09664_09728

def screenA156000Rows09472_09728 : List CellEndpoint := screenA156000Rows09472_09600++screenA156000Rows09600_09728
theorem screenA156000Block09472_09728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09472 screenA156000Boundary09728 screenA156000Rows09472_09728 :=
  screenA156000Block09472_09600.append screenA156000Block09600_09728

def screenA156000Rows09216_09728 : List CellEndpoint := screenA156000Rows09216_09472++screenA156000Rows09472_09728
theorem screenA156000Block09216_09728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary09728 screenA156000Rows09216_09728 :=
  screenA156000Block09216_09472.append screenA156000Block09472_09728

end V8.RealModel.ScreenGrid
