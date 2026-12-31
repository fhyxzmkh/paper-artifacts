import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows07168_07200 : List CellEndpoint := [
  ⟨3512461,3795153⟩,
  ⟨3512386,3795084⟩,
  ⟨3512312,3795014⟩,
  ⟨3512237,3794945⟩,
  ⟨3512162,3794876⟩,
  ⟨3512088,3794807⟩,
  ⟨3512013,3794738⟩,
  ⟨3511939,3794669⟩,
  ⟨3511864,3794599⟩,
  ⟨3511789,3794530⟩,
  ⟨3511715,3794461⟩,
  ⟨3511640,3794392⟩,
  ⟨3511566,3794323⟩,
  ⟨3511491,3794254⟩,
  ⟨3511417,3794185⟩,
  ⟨3511342,3794116⟩,
  ⟨3511267,3794046⟩,
  ⟨3511193,3793977⟩,
  ⟨3511118,3793908⟩,
  ⟨3511044,3793839⟩,
  ⟨3510969,3793770⟩,
  ⟨3510895,3793701⟩,
  ⟨3510820,3793632⟩,
  ⟨3510746,3793563⟩,
  ⟨3510672,3793494⟩,
  ⟨3510597,3793425⟩,
  ⟨3510523,3793356⟩,
  ⟨3510448,3793287⟩,
  ⟨3510374,3793218⟩,
  ⟨3510299,3793149⟩,
  ⟨3510225,3793080⟩,
  ⟨3510151,3793011⟩
]

theorem screenA125000Block07168_07200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary07200 screenA125000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7168 screenA125000Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07200_07232 : List CellEndpoint := [
  ⟨3510076,3792942⟩,
  ⟨3510002,3792873⟩,
  ⟨3509927,3792804⟩,
  ⟨3509853,3792735⟩,
  ⟨3509779,3792666⟩,
  ⟨3509704,3792597⟩,
  ⟨3509630,3792529⟩,
  ⟨3509556,3792460⟩,
  ⟨3509481,3792391⟩,
  ⟨3509407,3792322⟩,
  ⟨3509333,3792253⟩,
  ⟨3509258,3792184⟩,
  ⟨3509184,3792115⟩,
  ⟨3509110,3792046⟩,
  ⟨3509036,3791978⟩,
  ⟨3508961,3791909⟩,
  ⟨3508887,3791840⟩,
  ⟨3508813,3791771⟩,
  ⟨3508739,3791702⟩,
  ⟨3508664,3791634⟩,
  ⟨3508590,3791565⟩,
  ⟨3508516,3791496⟩,
  ⟨3508442,3791427⟩,
  ⟨3508367,3791358⟩,
  ⟨3508293,3791290⟩,
  ⟨3508219,3791221⟩,
  ⟨3508145,3791152⟩,
  ⟨3508071,3791084⟩,
  ⟨3507997,3791015⟩,
  ⟨3507922,3790946⟩,
  ⟨3507848,3790877⟩,
  ⟨3507774,3790809⟩
]

theorem screenA125000Block07200_07232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07200 screenA125000Boundary07232 screenA125000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7200 screenA125000Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07232_07264 : List CellEndpoint := [
  ⟨3507700,3790740⟩,
  ⟨3507626,3790671⟩,
  ⟨3507552,3790603⟩,
  ⟨3507478,3790534⟩,
  ⟨3507404,3790465⟩,
  ⟨3507330,3790397⟩,
  ⟨3507256,3790328⟩,
  ⟨3507181,3790259⟩,
  ⟨3507107,3790191⟩,
  ⟨3507033,3790122⟩,
  ⟨3506959,3790054⟩,
  ⟨3506885,3789985⟩,
  ⟨3506811,3789916⟩,
  ⟨3506737,3789848⟩,
  ⟨3506663,3789779⟩,
  ⟨3506589,3789711⟩,
  ⟨3506515,3789642⟩,
  ⟨3506441,3789574⟩,
  ⟨3506367,3789505⟩,
  ⟨3506293,3789437⟩,
  ⟨3506219,3789368⟩,
  ⟨3506145,3789300⟩,
  ⟨3506072,3789231⟩,
  ⟨3505998,3789163⟩,
  ⟨3505924,3789094⟩,
  ⟨3505850,3789026⟩,
  ⟨3505776,3788957⟩,
  ⟨3505702,3788889⟩,
  ⟨3505628,3788820⟩,
  ⟨3505554,3788752⟩,
  ⟨3505480,3788683⟩,
  ⟨3505407,3788615⟩
]

theorem screenA125000Block07232_07264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07232 screenA125000Boundary07264 screenA125000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7232 screenA125000Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07264_07296 : List CellEndpoint := [
  ⟨3505333,3788546⟩,
  ⟨3505259,3788478⟩,
  ⟨3505185,3788410⟩,
  ⟨3505111,3788341⟩,
  ⟨3505037,3788273⟩,
  ⟨3504964,3788204⟩,
  ⟨3504890,3788136⟩,
  ⟨3504816,3788068⟩,
  ⟨3504742,3787999⟩,
  ⟨3504668,3787931⟩,
  ⟨3504595,3787863⟩,
  ⟨3504521,3787794⟩,
  ⟨3504447,3787726⟩,
  ⟨3504373,3787658⟩,
  ⟨3504300,3787589⟩,
  ⟨3504226,3787521⟩,
  ⟨3504152,3787453⟩,
  ⟨3504079,3787385⟩,
  ⟨3504005,3787316⟩,
  ⟨3503931,3787248⟩,
  ⟨3503858,3787180⟩,
  ⟨3503784,3787112⟩,
  ⟨3503710,3787043⟩,
  ⟨3503637,3786975⟩,
  ⟨3503563,3786907⟩,
  ⟨3503489,3786839⟩,
  ⟨3503416,3786770⟩,
  ⟨3503342,3786702⟩,
  ⟨3503268,3786634⟩,
  ⟨3503195,3786566⟩,
  ⟨3503121,3786498⟩,
  ⟨3503048,3786430⟩
]

theorem screenA125000Block07264_07296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07264 screenA125000Boundary07296 screenA125000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7264 screenA125000Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07296_07328 : List CellEndpoint := [
  ⟨3502974,3786361⟩,
  ⟨3502901,3786293⟩,
  ⟨3502827,3786225⟩,
  ⟨3502753,3786157⟩,
  ⟨3502680,3786089⟩,
  ⟨3502606,3786021⟩,
  ⟨3502533,3785953⟩,
  ⟨3502459,3785885⟩,
  ⟨3502386,3785817⟩,
  ⟨3502312,3785748⟩,
  ⟨3502239,3785680⟩,
  ⟨3502165,3785612⟩,
  ⟨3502092,3785544⟩,
  ⟨3502018,3785476⟩,
  ⟨3501945,3785408⟩,
  ⟨3501871,3785340⟩,
  ⟨3501798,3785272⟩,
  ⟨3501725,3785204⟩,
  ⟨3501651,3785136⟩,
  ⟨3501578,3785068⟩,
  ⟨3501504,3785000⟩,
  ⟨3501431,3784932⟩,
  ⟨3501357,3784864⟩,
  ⟨3501284,3784796⟩,
  ⟨3501211,3784728⟩,
  ⟨3501137,3784660⟩,
  ⟨3501064,3784592⟩,
  ⟨3500991,3784524⟩,
  ⟨3500917,3784456⟩,
  ⟨3500844,3784389⟩,
  ⟨3500771,3784321⟩,
  ⟨3500697,3784253⟩
]

theorem screenA125000Block07296_07328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07296 screenA125000Boundary07328 screenA125000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7296 screenA125000Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07328_07360 : List CellEndpoint := [
  ⟨3500624,3784185⟩,
  ⟨3500551,3784117⟩,
  ⟨3500477,3784049⟩,
  ⟨3500404,3783981⟩,
  ⟨3500331,3783913⟩,
  ⟨3500257,3783846⟩,
  ⟨3500184,3783778⟩,
  ⟨3500111,3783710⟩,
  ⟨3500038,3783642⟩,
  ⟨3499964,3783574⟩,
  ⟨3499891,3783506⟩,
  ⟨3499818,3783439⟩,
  ⟨3499745,3783371⟩,
  ⟨3499672,3783303⟩,
  ⟨3499598,3783235⟩,
  ⟨3499525,3783167⟩,
  ⟨3499452,3783100⟩,
  ⟨3499379,3783032⟩,
  ⟨3499306,3782964⟩,
  ⟨3499233,3782896⟩,
  ⟨3499159,3782829⟩,
  ⟨3499086,3782761⟩,
  ⟨3499013,3782693⟩,
  ⟨3498940,3782626⟩,
  ⟨3498867,3782558⟩,
  ⟨3498794,3782490⟩,
  ⟨3498721,3782423⟩,
  ⟨3498648,3782355⟩,
  ⟨3498574,3782287⟩,
  ⟨3498501,3782220⟩,
  ⟨3498428,3782152⟩,
  ⟨3498355,3782084⟩
]

theorem screenA125000Block07328_07360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07328 screenA125000Boundary07360 screenA125000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7328 screenA125000Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07360_07392 : List CellEndpoint := [
  ⟨3498282,3782017⟩,
  ⟨3498209,3781949⟩,
  ⟨3498136,3781881⟩,
  ⟨3498063,3781814⟩,
  ⟨3497990,3781746⟩,
  ⟨3497917,3781679⟩,
  ⟨3497844,3781611⟩,
  ⟨3497771,3781543⟩,
  ⟨3497698,3781476⟩,
  ⟨3497625,3781408⟩,
  ⟨3497552,3781341⟩,
  ⟨3497479,3781273⟩,
  ⟨3497406,3781206⟩,
  ⟨3497333,3781138⟩,
  ⟨3497260,3781071⟩,
  ⟨3497188,3781003⟩,
  ⟨3497115,3780936⟩,
  ⟨3497042,3780868⟩,
  ⟨3496969,3780801⟩,
  ⟨3496896,3780733⟩,
  ⟨3496823,3780666⟩,
  ⟨3496750,3780598⟩,
  ⟨3496677,3780531⟩,
  ⟨3496604,3780463⟩,
  ⟨3496532,3780396⟩,
  ⟨3496459,3780329⟩,
  ⟨3496386,3780261⟩,
  ⟨3496313,3780194⟩,
  ⟨3496240,3780126⟩,
  ⟨3496168,3780059⟩,
  ⟨3496095,3779991⟩,
  ⟨3496022,3779924⟩
]

theorem screenA125000Block07360_07392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07360 screenA125000Boundary07392 screenA125000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7360 screenA125000Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07392_07424 : List CellEndpoint := [
  ⟨3495949,3779857⟩,
  ⟨3495876,3779789⟩,
  ⟨3495804,3779722⟩,
  ⟨3495731,3779655⟩,
  ⟨3495658,3779587⟩,
  ⟨3495585,3779520⟩,
  ⟨3495513,3779453⟩,
  ⟨3495440,3779385⟩,
  ⟨3495367,3779318⟩,
  ⟨3495295,3779251⟩,
  ⟨3495222,3779183⟩,
  ⟨3495149,3779116⟩,
  ⟨3495076,3779049⟩,
  ⟨3495004,3778982⟩,
  ⟨3494931,3778914⟩,
  ⟨3494858,3778847⟩,
  ⟨3494786,3778780⟩,
  ⟨3494713,3778713⟩,
  ⟨3494640,3778645⟩,
  ⟨3494568,3778578⟩,
  ⟨3494495,3778511⟩,
  ⟨3494423,3778444⟩,
  ⟨3494350,3778377⟩,
  ⟨3494277,3778309⟩,
  ⟨3494205,3778242⟩,
  ⟨3494132,3778175⟩,
  ⟨3494060,3778108⟩,
  ⟨3493987,3778041⟩,
  ⟨3493914,3777974⟩,
  ⟨3493842,3777906⟩,
  ⟨3493769,3777839⟩,
  ⟨3493697,3777772⟩
]

theorem screenA125000Block07392_07424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07392 screenA125000Boundary07424 screenA125000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7392 screenA125000Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07424_07456 : List CellEndpoint := [
  ⟨3493624,3777705⟩,
  ⟨3493552,3777638⟩,
  ⟨3493479,3777571⟩,
  ⟨3493407,3777504⟩,
  ⟨3493334,3777437⟩,
  ⟨3493262,3777370⟩,
  ⟨3493189,3777303⟩,
  ⟨3493117,3777235⟩,
  ⟨3493044,3777168⟩,
  ⟨3492972,3777101⟩,
  ⟨3492899,3777034⟩,
  ⟨3492827,3776967⟩,
  ⟨3492755,3776900⟩,
  ⟨3492682,3776833⟩,
  ⟨3492610,3776766⟩,
  ⟨3492537,3776699⟩,
  ⟨3492465,3776632⟩,
  ⟨3492393,3776565⟩,
  ⟨3492320,3776498⟩,
  ⟨3492248,3776431⟩,
  ⟨3492175,3776364⟩,
  ⟨3492103,3776297⟩,
  ⟨3492031,3776231⟩,
  ⟨3491958,3776164⟩,
  ⟨3491886,3776097⟩,
  ⟨3491814,3776030⟩,
  ⟨3491741,3775963⟩,
  ⟨3491669,3775896⟩,
  ⟨3491597,3775829⟩,
  ⟨3491524,3775762⟩,
  ⟨3491452,3775695⟩,
  ⟨3491380,3775628⟩
]

theorem screenA125000Block07424_07456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07424 screenA125000Boundary07456 screenA125000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7424 screenA125000Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07456_07488 : List CellEndpoint := [
  ⟨3491308,3775562⟩,
  ⟨3491235,3775495⟩,
  ⟨3491163,3775428⟩,
  ⟨3491091,3775361⟩,
  ⟨3491019,3775294⟩,
  ⟨3490946,3775227⟩,
  ⟨3490874,3775161⟩,
  ⟨3490802,3775094⟩,
  ⟨3490730,3775027⟩,
  ⟨3490658,3774960⟩,
  ⟨3490585,3774893⟩,
  ⟨3490513,3774827⟩,
  ⟨3490441,3774760⟩,
  ⟨3490369,3774693⟩,
  ⟨3490297,3774626⟩,
  ⟨3490225,3774560⟩,
  ⟨3490153,3774493⟩,
  ⟨3490080,3774426⟩,
  ⟨3490008,3774359⟩,
  ⟨3489936,3774293⟩,
  ⟨3489864,3774226⟩,
  ⟨3489792,3774159⟩,
  ⟨3489720,3774093⟩,
  ⟨3489648,3774026⟩,
  ⟨3489576,3773959⟩,
  ⟨3489504,3773893⟩,
  ⟨3489432,3773826⟩,
  ⟨3489360,3773759⟩,
  ⟨3489288,3773693⟩,
  ⟨3489216,3773626⟩,
  ⟨3489144,3773559⟩,
  ⟨3489072,3773493⟩
]

theorem screenA125000Block07456_07488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07456 screenA125000Boundary07488 screenA125000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7456 screenA125000Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07488_07520 : List CellEndpoint := [
  ⟨3489000,3773426⟩,
  ⟨3488928,3773360⟩,
  ⟨3488856,3773293⟩,
  ⟨3488784,3773226⟩,
  ⟨3488712,3773160⟩,
  ⟨3488640,3773093⟩,
  ⟨3488568,3773027⟩,
  ⟨3488496,3772960⟩,
  ⟨3488424,3772894⟩,
  ⟨3488352,3772827⟩,
  ⟨3488280,3772760⟩,
  ⟨3488208,3772694⟩,
  ⟨3488136,3772627⟩,
  ⟨3488064,3772561⟩,
  ⟨3487992,3772494⟩,
  ⟨3487920,3772428⟩,
  ⟨3487848,3772361⟩,
  ⟨3487777,3772295⟩,
  ⟨3487705,3772229⟩,
  ⟨3487633,3772162⟩,
  ⟨3487561,3772096⟩,
  ⟨3487489,3772029⟩,
  ⟨3487417,3771963⟩,
  ⟨3487345,3771896⟩,
  ⟨3487274,3771830⟩,
  ⟨3487202,3771763⟩,
  ⟨3487130,3771697⟩,
  ⟨3487058,3771631⟩,
  ⟨3486986,3771564⟩,
  ⟨3486914,3771498⟩,
  ⟨3486843,3771432⟩,
  ⟨3486771,3771365⟩
]

theorem screenA125000Block07488_07520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07488 screenA125000Boundary07520 screenA125000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7488 screenA125000Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07520_07552 : List CellEndpoint := [
  ⟨3486699,3771299⟩,
  ⟨3486627,3771232⟩,
  ⟨3486556,3771166⟩,
  ⟨3486484,3771100⟩,
  ⟨3486412,3771033⟩,
  ⟨3486340,3770967⟩,
  ⟨3486269,3770901⟩,
  ⟨3486197,3770834⟩,
  ⟨3486125,3770768⟩,
  ⟨3486054,3770702⟩,
  ⟨3485982,3770636⟩,
  ⟨3485910,3770569⟩,
  ⟨3485839,3770503⟩,
  ⟨3485767,3770437⟩,
  ⟨3485695,3770371⟩,
  ⟨3485624,3770304⟩,
  ⟨3485552,3770238⟩,
  ⟨3485480,3770172⟩,
  ⟨3485409,3770106⟩,
  ⟨3485337,3770039⟩,
  ⟨3485266,3769973⟩,
  ⟨3485194,3769907⟩,
  ⟨3485122,3769841⟩,
  ⟨3485051,3769775⟩,
  ⟨3484979,3769708⟩,
  ⟨3484908,3769642⟩,
  ⟨3484836,3769576⟩,
  ⟨3484765,3769510⟩,
  ⟨3484693,3769444⟩,
  ⟨3484621,3769378⟩,
  ⟨3484550,3769312⟩,
  ⟨3484478,3769245⟩
]

theorem screenA125000Block07520_07552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07520 screenA125000Boundary07552 screenA125000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7520 screenA125000Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07552_07584 : List CellEndpoint := [
  ⟨3484407,3769179⟩,
  ⟨3484335,3769113⟩,
  ⟨3484264,3769047⟩,
  ⟨3484192,3768981⟩,
  ⟨3484121,3768915⟩,
  ⟨3484050,3768849⟩,
  ⟨3483978,3768783⟩,
  ⟨3483907,3768717⟩,
  ⟨3483835,3768651⟩,
  ⟨3483764,3768585⟩,
  ⟨3483692,3768519⟩,
  ⟨3483621,3768453⟩,
  ⟨3483550,3768387⟩,
  ⟨3483478,3768321⟩,
  ⟨3483407,3768255⟩,
  ⟨3483335,3768189⟩,
  ⟨3483264,3768123⟩,
  ⟨3483193,3768057⟩,
  ⟨3483121,3767991⟩,
  ⟨3483050,3767925⟩,
  ⟨3482979,3767859⟩,
  ⟨3482907,3767793⟩,
  ⟨3482836,3767727⟩,
  ⟨3482765,3767661⟩,
  ⟨3482693,3767595⟩,
  ⟨3482622,3767529⟩,
  ⟨3482551,3767463⟩,
  ⟨3482479,3767397⟩,
  ⟨3482408,3767331⟩,
  ⟨3482337,3767265⟩,
  ⟨3482266,3767200⟩,
  ⟨3482194,3767134⟩
]

theorem screenA125000Block07552_07584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07552 screenA125000Boundary07584 screenA125000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7552 screenA125000Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07584_07616 : List CellEndpoint := [
  ⟨3482123,3767068⟩,
  ⟨3482052,3767002⟩,
  ⟨3481981,3766936⟩,
  ⟨3481909,3766870⟩,
  ⟨3481838,3766804⟩,
  ⟨3481767,3766739⟩,
  ⟨3481696,3766673⟩,
  ⟨3481624,3766607⟩,
  ⟨3481553,3766541⟩,
  ⟨3481482,3766475⟩,
  ⟨3481411,3766410⟩,
  ⟨3481340,3766344⟩,
  ⟨3481269,3766278⟩,
  ⟨3481197,3766212⟩,
  ⟨3481126,3766147⟩,
  ⟨3481055,3766081⟩,
  ⟨3480984,3766015⟩,
  ⟨3480913,3765949⟩,
  ⟨3480842,3765884⟩,
  ⟨3480771,3765818⟩,
  ⟨3480700,3765752⟩,
  ⟨3480628,3765686⟩,
  ⟨3480557,3765621⟩,
  ⟨3480486,3765555⟩,
  ⟨3480415,3765489⟩,
  ⟨3480344,3765424⟩,
  ⟨3480273,3765358⟩,
  ⟨3480202,3765292⟩,
  ⟨3480131,3765227⟩,
  ⟨3480060,3765161⟩,
  ⟨3479989,3765095⟩,
  ⟨3479918,3765030⟩
]

theorem screenA125000Block07584_07616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07584 screenA125000Boundary07616 screenA125000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7584 screenA125000Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07616_07648 : List CellEndpoint := [
  ⟨3479847,3764964⟩,
  ⟨3479776,3764899⟩,
  ⟨3479705,3764833⟩,
  ⟨3479634,3764767⟩,
  ⟨3479563,3764702⟩,
  ⟨3479492,3764636⟩,
  ⟨3479421,3764571⟩,
  ⟨3479350,3764505⟩,
  ⟨3479279,3764440⟩,
  ⟨3479208,3764374⟩,
  ⟨3479137,3764308⟩,
  ⟨3479066,3764243⟩,
  ⟨3478995,3764177⟩,
  ⟨3478924,3764112⟩,
  ⟨3478853,3764046⟩,
  ⟨3478782,3763981⟩,
  ⟨3478712,3763915⟩,
  ⟨3478641,3763850⟩,
  ⟨3478570,3763784⟩,
  ⟨3478499,3763719⟩,
  ⟨3478428,3763653⟩,
  ⟨3478357,3763588⟩,
  ⟨3478286,3763522⟩,
  ⟨3478215,3763457⟩,
  ⟨3478145,3763392⟩,
  ⟨3478074,3763326⟩,
  ⟨3478003,3763261⟩,
  ⟨3477932,3763195⟩,
  ⟨3477861,3763130⟩,
  ⟨3477791,3763064⟩,
  ⟨3477720,3762999⟩,
  ⟨3477649,3762934⟩
]

theorem screenA125000Block07616_07648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07616 screenA125000Boundary07648 screenA125000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7616 screenA125000Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07648_07680 : List CellEndpoint := [
  ⟨3477578,3762868⟩,
  ⟨3477508,3762803⟩,
  ⟨3477437,3762738⟩,
  ⟨3477366,3762672⟩,
  ⟨3477295,3762607⟩,
  ⟨3477225,3762542⟩,
  ⟨3477154,3762476⟩,
  ⟨3477083,3762411⟩,
  ⟨3477012,3762346⟩,
  ⟨3476942,3762280⟩,
  ⟨3476871,3762215⟩,
  ⟨3476800,3762150⟩,
  ⟨3476730,3762084⟩,
  ⟨3476659,3762019⟩,
  ⟨3476588,3761954⟩,
  ⟨3476518,3761889⟩,
  ⟨3476447,3761823⟩,
  ⟨3476376,3761758⟩,
  ⟨3476306,3761693⟩,
  ⟨3476235,3761628⟩,
  ⟨3476165,3761562⟩,
  ⟨3476094,3761497⟩,
  ⟨3476023,3761432⟩,
  ⟨3475953,3761367⟩,
  ⟨3475882,3761301⟩,
  ⟨3475812,3761236⟩,
  ⟨3475741,3761171⟩,
  ⟨3475671,3761106⟩,
  ⟨3475600,3761041⟩,
  ⟨3475529,3760976⟩,
  ⟨3475459,3760910⟩,
  ⟨3475388,3760845⟩
]

theorem screenA125000Block07648_07680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07648 screenA125000Boundary07680 screenA125000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7648 screenA125000Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07168_07232 : List CellEndpoint := screenA125000Rows07168_07200++screenA125000Rows07200_07232
theorem screenA125000Block07168_07232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary07232 screenA125000Rows07168_07232 :=
  screenA125000Block07168_07200.append screenA125000Block07200_07232

def screenA125000Rows07232_07296 : List CellEndpoint := screenA125000Rows07232_07264++screenA125000Rows07264_07296
theorem screenA125000Block07232_07296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07232 screenA125000Boundary07296 screenA125000Rows07232_07296 :=
  screenA125000Block07232_07264.append screenA125000Block07264_07296

def screenA125000Rows07168_07296 : List CellEndpoint := screenA125000Rows07168_07232++screenA125000Rows07232_07296
theorem screenA125000Block07168_07296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary07296 screenA125000Rows07168_07296 :=
  screenA125000Block07168_07232.append screenA125000Block07232_07296

def screenA125000Rows07296_07360 : List CellEndpoint := screenA125000Rows07296_07328++screenA125000Rows07328_07360
theorem screenA125000Block07296_07360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07296 screenA125000Boundary07360 screenA125000Rows07296_07360 :=
  screenA125000Block07296_07328.append screenA125000Block07328_07360

def screenA125000Rows07360_07424 : List CellEndpoint := screenA125000Rows07360_07392++screenA125000Rows07392_07424
theorem screenA125000Block07360_07424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07360 screenA125000Boundary07424 screenA125000Rows07360_07424 :=
  screenA125000Block07360_07392.append screenA125000Block07392_07424

def screenA125000Rows07296_07424 : List CellEndpoint := screenA125000Rows07296_07360++screenA125000Rows07360_07424
theorem screenA125000Block07296_07424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07296 screenA125000Boundary07424 screenA125000Rows07296_07424 :=
  screenA125000Block07296_07360.append screenA125000Block07360_07424

def screenA125000Rows07168_07424 : List CellEndpoint := screenA125000Rows07168_07296++screenA125000Rows07296_07424
theorem screenA125000Block07168_07424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary07424 screenA125000Rows07168_07424 :=
  screenA125000Block07168_07296.append screenA125000Block07296_07424

def screenA125000Rows07424_07488 : List CellEndpoint := screenA125000Rows07424_07456++screenA125000Rows07456_07488
theorem screenA125000Block07424_07488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07424 screenA125000Boundary07488 screenA125000Rows07424_07488 :=
  screenA125000Block07424_07456.append screenA125000Block07456_07488

def screenA125000Rows07488_07552 : List CellEndpoint := screenA125000Rows07488_07520++screenA125000Rows07520_07552
theorem screenA125000Block07488_07552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07488 screenA125000Boundary07552 screenA125000Rows07488_07552 :=
  screenA125000Block07488_07520.append screenA125000Block07520_07552

def screenA125000Rows07424_07552 : List CellEndpoint := screenA125000Rows07424_07488++screenA125000Rows07488_07552
theorem screenA125000Block07424_07552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07424 screenA125000Boundary07552 screenA125000Rows07424_07552 :=
  screenA125000Block07424_07488.append screenA125000Block07488_07552

def screenA125000Rows07552_07616 : List CellEndpoint := screenA125000Rows07552_07584++screenA125000Rows07584_07616
theorem screenA125000Block07552_07616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07552 screenA125000Boundary07616 screenA125000Rows07552_07616 :=
  screenA125000Block07552_07584.append screenA125000Block07584_07616

def screenA125000Rows07616_07680 : List CellEndpoint := screenA125000Rows07616_07648++screenA125000Rows07648_07680
theorem screenA125000Block07616_07680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07616 screenA125000Boundary07680 screenA125000Rows07616_07680 :=
  screenA125000Block07616_07648.append screenA125000Block07648_07680

def screenA125000Rows07552_07680 : List CellEndpoint := screenA125000Rows07552_07616++screenA125000Rows07616_07680
theorem screenA125000Block07552_07680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07552 screenA125000Boundary07680 screenA125000Rows07552_07680 :=
  screenA125000Block07552_07616.append screenA125000Block07616_07680

def screenA125000Rows07424_07680 : List CellEndpoint := screenA125000Rows07424_07552++screenA125000Rows07552_07680
theorem screenA125000Block07424_07680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07424 screenA125000Boundary07680 screenA125000Rows07424_07680 :=
  screenA125000Block07424_07552.append screenA125000Block07552_07680

def screenA125000Rows07168_07680 : List CellEndpoint := screenA125000Rows07168_07424++screenA125000Rows07424_07680
theorem screenA125000Block07168_07680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary07680 screenA125000Rows07168_07680 :=
  screenA125000Block07168_07424.append screenA125000Block07424_07680

end V8.RealModel.ScreenGrid
