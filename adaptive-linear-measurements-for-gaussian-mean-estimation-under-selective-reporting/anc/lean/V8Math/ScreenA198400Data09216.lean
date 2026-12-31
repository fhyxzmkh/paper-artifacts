import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows09216_09248 : List CellEndpoint := [
  ⟨3507407,3791309⟩,
  ⟨3507348,3791255⟩,
  ⟨3507289,3791201⟩,
  ⟨3507231,3791148⟩,
  ⟨3507172,3791094⟩,
  ⟨3507114,3791040⟩,
  ⟨3507055,3790986⟩,
  ⟨3506996,3790932⟩,
  ⟨3506938,3790878⟩,
  ⟨3506879,3790824⟩,
  ⟨3506821,3790771⟩,
  ⟨3506762,3790717⟩,
  ⟨3506704,3790663⟩,
  ⟨3506645,3790609⟩,
  ⟨3506587,3790555⟩,
  ⟨3506528,3790501⟩,
  ⟨3506469,3790448⟩,
  ⟨3506411,3790394⟩,
  ⟨3506352,3790340⟩,
  ⟨3506294,3790286⟩,
  ⟨3506235,3790232⟩,
  ⟨3506177,3790179⟩,
  ⟨3506118,3790125⟩,
  ⟨3506060,3790071⟩,
  ⟨3506001,3790017⟩,
  ⟨3505943,3789964⟩,
  ⟨3505885,3789910⟩,
  ⟨3505826,3789856⟩,
  ⟨3505768,3789802⟩,
  ⟨3505709,3789749⟩,
  ⟨3505651,3789695⟩,
  ⟨3505592,3789641⟩
]

theorem screenA198400Block09216_09248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary09248 screenA198400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9216 screenA198400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09248_09280 : List CellEndpoint := [
  ⟨3505534,3789587⟩,
  ⟨3505475,3789534⟩,
  ⟨3505417,3789480⟩,
  ⟨3505358,3789426⟩,
  ⟨3505300,3789373⟩,
  ⟨3505242,3789319⟩,
  ⟨3505183,3789265⟩,
  ⟨3505125,3789211⟩,
  ⟨3505066,3789158⟩,
  ⟨3505008,3789104⟩,
  ⟨3504950,3789050⟩,
  ⟨3504891,3788997⟩,
  ⟨3504833,3788943⟩,
  ⟨3504774,3788889⟩,
  ⟨3504716,3788836⟩,
  ⟨3504658,3788782⟩,
  ⟨3504599,3788728⟩,
  ⟨3504541,3788675⟩,
  ⟨3504483,3788621⟩,
  ⟨3504424,3788568⟩,
  ⟨3504366,3788514⟩,
  ⟨3504307,3788460⟩,
  ⟨3504249,3788407⟩,
  ⟨3504191,3788353⟩,
  ⟨3504132,3788300⟩,
  ⟨3504074,3788246⟩,
  ⟨3504016,3788192⟩,
  ⟨3503957,3788139⟩,
  ⟨3503899,3788085⟩,
  ⟨3503841,3788032⟩,
  ⟨3503783,3787978⟩,
  ⟨3503724,3787924⟩
]

theorem screenA198400Block09248_09280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09248 screenA198400Boundary09280 screenA198400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9248 screenA198400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09280_09312 : List CellEndpoint := [
  ⟨3503666,3787871⟩,
  ⟨3503608,3787817⟩,
  ⟨3503549,3787764⟩,
  ⟨3503491,3787710⟩,
  ⟨3503433,3787657⟩,
  ⟨3503375,3787603⟩,
  ⟨3503316,3787550⟩,
  ⟨3503258,3787496⟩,
  ⟨3503200,3787443⟩,
  ⟨3503142,3787389⟩,
  ⟨3503083,3787336⟩,
  ⟨3503025,3787282⟩,
  ⟨3502967,3787229⟩,
  ⟨3502909,3787175⟩,
  ⟨3502850,3787122⟩,
  ⟨3502792,3787068⟩,
  ⟨3502734,3787015⟩,
  ⟨3502676,3786961⟩,
  ⟨3502618,3786908⟩,
  ⟨3502559,3786854⟩,
  ⟨3502501,3786801⟩,
  ⟨3502443,3786747⟩,
  ⟨3502385,3786694⟩,
  ⟨3502327,3786640⟩,
  ⟨3502268,3786587⟩,
  ⟨3502210,3786533⟩,
  ⟨3502152,3786480⟩,
  ⟨3502094,3786427⟩,
  ⟨3502036,3786373⟩,
  ⟨3501978,3786320⟩,
  ⟨3501920,3786266⟩,
  ⟨3501861,3786213⟩
]

theorem screenA198400Block09280_09312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09280 screenA198400Boundary09312 screenA198400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9280 screenA198400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09312_09344 : List CellEndpoint := [
  ⟨3501803,3786160⟩,
  ⟨3501745,3786106⟩,
  ⟨3501687,3786053⟩,
  ⟨3501629,3785999⟩,
  ⟨3501571,3785946⟩,
  ⟨3501513,3785893⟩,
  ⟨3501455,3785839⟩,
  ⟨3501397,3785786⟩,
  ⟨3501338,3785733⟩,
  ⟨3501280,3785679⟩,
  ⟨3501222,3785626⟩,
  ⟨3501164,3785572⟩,
  ⟨3501106,3785519⟩,
  ⟨3501048,3785466⟩,
  ⟨3500990,3785412⟩,
  ⟨3500932,3785359⟩,
  ⟨3500874,3785306⟩,
  ⟨3500816,3785252⟩,
  ⟨3500758,3785199⟩,
  ⟨3500700,3785146⟩,
  ⟨3500642,3785093⟩,
  ⟨3500584,3785039⟩,
  ⟨3500526,3784986⟩,
  ⟨3500468,3784933⟩,
  ⟨3500410,3784879⟩,
  ⟨3500352,3784826⟩,
  ⟨3500294,3784773⟩,
  ⟨3500236,3784720⟩,
  ⟨3500178,3784666⟩,
  ⟨3500120,3784613⟩,
  ⟨3500062,3784560⟩,
  ⟨3500004,3784507⟩
]

theorem screenA198400Block09312_09344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09312 screenA198400Boundary09344 screenA198400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9312 screenA198400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09344_09376 : List CellEndpoint := [
  ⟨3499946,3784453⟩,
  ⟨3499888,3784400⟩,
  ⟨3499830,3784347⟩,
  ⟨3499772,3784294⟩,
  ⟨3499714,3784240⟩,
  ⟨3499656,3784187⟩,
  ⟨3499598,3784134⟩,
  ⟨3499540,3784081⟩,
  ⟨3499482,3784028⟩,
  ⟨3499425,3783974⟩,
  ⟨3499367,3783921⟩,
  ⟨3499309,3783868⟩,
  ⟨3499251,3783815⟩,
  ⟨3499193,3783762⟩,
  ⟨3499135,3783709⟩,
  ⟨3499077,3783655⟩,
  ⟨3499019,3783602⟩,
  ⟨3498961,3783549⟩,
  ⟨3498904,3783496⟩,
  ⟨3498846,3783443⟩,
  ⟨3498788,3783390⟩,
  ⟨3498730,3783337⟩,
  ⟨3498672,3783283⟩,
  ⟨3498614,3783230⟩,
  ⟨3498556,3783177⟩,
  ⟨3498499,3783124⟩,
  ⟨3498441,3783071⟩,
  ⟨3498383,3783018⟩,
  ⟨3498325,3782965⟩,
  ⟨3498267,3782912⟩,
  ⟨3498209,3782859⟩,
  ⟨3498152,3782805⟩
]

theorem screenA198400Block09344_09376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09344 screenA198400Boundary09376 screenA198400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9344 screenA198400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09376_09408 : List CellEndpoint := [
  ⟨3498094,3782752⟩,
  ⟨3498036,3782699⟩,
  ⟨3497978,3782646⟩,
  ⟨3497920,3782593⟩,
  ⟨3497863,3782540⟩,
  ⟨3497805,3782487⟩,
  ⟨3497747,3782434⟩,
  ⟨3497689,3782381⟩,
  ⟨3497631,3782328⟩,
  ⟨3497574,3782275⟩,
  ⟨3497516,3782222⟩,
  ⟨3497458,3782169⟩,
  ⟨3497400,3782116⟩,
  ⟨3497343,3782063⟩,
  ⟨3497285,3782010⟩,
  ⟨3497227,3781957⟩,
  ⟨3497169,3781904⟩,
  ⟨3497112,3781851⟩,
  ⟨3497054,3781798⟩,
  ⟨3496996,3781745⟩,
  ⟨3496939,3781692⟩,
  ⟨3496881,3781639⟩,
  ⟨3496823,3781586⟩,
  ⟨3496765,3781533⟩,
  ⟨3496708,3781480⟩,
  ⟨3496650,3781427⟩,
  ⟨3496592,3781374⟩,
  ⟨3496535,3781321⟩,
  ⟨3496477,3781268⟩,
  ⟨3496419,3781215⟩,
  ⟨3496362,3781162⟩,
  ⟨3496304,3781109⟩
]

theorem screenA198400Block09376_09408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09376 screenA198400Boundary09408 screenA198400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9376 screenA198400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09408_09440 : List CellEndpoint := [
  ⟨3496246,3781056⟩,
  ⟨3496189,3781004⟩,
  ⟨3496131,3780951⟩,
  ⟨3496074,3780898⟩,
  ⟨3496016,3780845⟩,
  ⟨3495958,3780792⟩,
  ⟨3495901,3780739⟩,
  ⟨3495843,3780686⟩,
  ⟨3495785,3780633⟩,
  ⟨3495728,3780580⟩,
  ⟨3495670,3780528⟩,
  ⟨3495613,3780475⟩,
  ⟨3495555,3780422⟩,
  ⟨3495497,3780369⟩,
  ⟨3495440,3780316⟩,
  ⟨3495382,3780263⟩,
  ⟨3495325,3780210⟩,
  ⟨3495267,3780158⟩,
  ⟨3495210,3780105⟩,
  ⟨3495152,3780052⟩,
  ⟨3495094,3779999⟩,
  ⟨3495037,3779946⟩,
  ⟨3494979,3779893⟩,
  ⟨3494922,3779841⟩,
  ⟨3494864,3779788⟩,
  ⟨3494807,3779735⟩,
  ⟨3494749,3779682⟩,
  ⟨3494692,3779630⟩,
  ⟨3494634,3779577⟩,
  ⟨3494577,3779524⟩,
  ⟨3494519,3779471⟩,
  ⟨3494462,3779418⟩
]

theorem screenA198400Block09408_09440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09408 screenA198400Boundary09440 screenA198400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9408 screenA198400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09440_09472 : List CellEndpoint := [
  ⟨3494404,3779366⟩,
  ⟨3494347,3779313⟩,
  ⟨3494289,3779260⟩,
  ⟨3494232,3779207⟩,
  ⟨3494174,3779155⟩,
  ⟨3494117,3779102⟩,
  ⟨3494059,3779049⟩,
  ⟨3494002,3778996⟩,
  ⟨3493944,3778944⟩,
  ⟨3493887,3778891⟩,
  ⟨3493830,3778838⟩,
  ⟨3493772,3778786⟩,
  ⟨3493715,3778733⟩,
  ⟨3493657,3778680⟩,
  ⟨3493600,3778628⟩,
  ⟨3493542,3778575⟩,
  ⟨3493485,3778522⟩,
  ⟨3493428,3778469⟩,
  ⟨3493370,3778417⟩,
  ⟨3493313,3778364⟩,
  ⟨3493255,3778311⟩,
  ⟨3493198,3778259⟩,
  ⟨3493141,3778206⟩,
  ⟨3493083,3778154⟩,
  ⟨3493026,3778101⟩,
  ⟨3492969,3778048⟩,
  ⟨3492911,3777996⟩,
  ⟨3492854,3777943⟩,
  ⟨3492796,3777890⟩,
  ⟨3492739,3777838⟩,
  ⟨3492682,3777785⟩,
  ⟨3492624,3777733⟩
]

theorem screenA198400Block09440_09472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09440 screenA198400Boundary09472 screenA198400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9440 screenA198400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09472_09504 : List CellEndpoint := [
  ⟨3492567,3777680⟩,
  ⟨3492510,3777627⟩,
  ⟨3492452,3777575⟩,
  ⟨3492395,3777522⟩,
  ⟨3492338,3777470⟩,
  ⟨3492280,3777417⟩,
  ⟨3492223,3777364⟩,
  ⟨3492166,3777312⟩,
  ⟨3492109,3777259⟩,
  ⟨3492051,3777207⟩,
  ⟨3491994,3777154⟩,
  ⟨3491937,3777102⟩,
  ⟨3491879,3777049⟩,
  ⟨3491822,3776996⟩,
  ⟨3491765,3776944⟩,
  ⟨3491708,3776891⟩,
  ⟨3491650,3776839⟩,
  ⟨3491593,3776786⟩,
  ⟨3491536,3776734⟩,
  ⟨3491479,3776681⟩,
  ⟨3491421,3776629⟩,
  ⟨3491364,3776576⟩,
  ⟨3491307,3776524⟩,
  ⟨3491250,3776471⟩,
  ⟨3491192,3776419⟩,
  ⟨3491135,3776366⟩,
  ⟨3491078,3776314⟩,
  ⟨3491021,3776261⟩,
  ⟨3490964,3776209⟩,
  ⟨3490906,3776157⟩,
  ⟨3490849,3776104⟩,
  ⟨3490792,3776052⟩
]

theorem screenA198400Block09472_09504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09472 screenA198400Boundary09504 screenA198400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9472 screenA198400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09504_09536 : List CellEndpoint := [
  ⟨3490735,3775999⟩,
  ⟨3490678,3775947⟩,
  ⟨3490620,3775894⟩,
  ⟨3490563,3775842⟩,
  ⟨3490506,3775789⟩,
  ⟨3490449,3775737⟩,
  ⟨3490392,3775685⟩,
  ⟨3490335,3775632⟩,
  ⟨3490278,3775580⟩,
  ⟨3490220,3775527⟩,
  ⟨3490163,3775475⟩,
  ⟨3490106,3775423⟩,
  ⟨3490049,3775370⟩,
  ⟨3489992,3775318⟩,
  ⟨3489935,3775265⟩,
  ⟨3489878,3775213⟩,
  ⟨3489821,3775161⟩,
  ⟨3489764,3775108⟩,
  ⟨3489706,3775056⟩,
  ⟨3489649,3775004⟩,
  ⟨3489592,3774951⟩,
  ⟨3489535,3774899⟩,
  ⟨3489478,3774847⟩,
  ⟨3489421,3774794⟩,
  ⟨3489364,3774742⟩,
  ⟨3489307,3774690⟩,
  ⟨3489250,3774637⟩,
  ⟨3489193,3774585⟩,
  ⟨3489136,3774533⟩,
  ⟨3489079,3774480⟩,
  ⟨3489022,3774428⟩,
  ⟨3488965,3774376⟩
]

theorem screenA198400Block09504_09536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09504 screenA198400Boundary09536 screenA198400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9504 screenA198400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09536_09568 : List CellEndpoint := [
  ⟨3488908,3774323⟩,
  ⟨3488851,3774271⟩,
  ⟨3488794,3774219⟩,
  ⟨3488737,3774167⟩,
  ⟨3488680,3774114⟩,
  ⟨3488623,3774062⟩,
  ⟨3488566,3774010⟩,
  ⟨3488509,3773957⟩,
  ⟨3488452,3773905⟩,
  ⟨3488395,3773853⟩,
  ⟨3488338,3773801⟩,
  ⟨3488281,3773748⟩,
  ⟨3488224,3773696⟩,
  ⟨3488167,3773644⟩,
  ⟨3488110,3773592⟩,
  ⟨3488053,3773540⟩,
  ⟨3487996,3773487⟩,
  ⟨3487939,3773435⟩,
  ⟨3487882,3773383⟩,
  ⟨3487825,3773331⟩,
  ⟨3487768,3773279⟩,
  ⟨3487711,3773226⟩,
  ⟨3487654,3773174⟩,
  ⟨3487597,3773122⟩,
  ⟨3487540,3773070⟩,
  ⟨3487484,3773018⟩,
  ⟨3487427,3772965⟩,
  ⟨3487370,3772913⟩,
  ⟨3487313,3772861⟩,
  ⟨3487256,3772809⟩,
  ⟨3487199,3772757⟩,
  ⟨3487142,3772705⟩
]

theorem screenA198400Block09536_09568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09536 screenA198400Boundary09568 screenA198400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9536 screenA198400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09568_09600 : List CellEndpoint := [
  ⟨3487085,3772653⟩,
  ⟨3487028,3772600⟩,
  ⟨3486972,3772548⟩,
  ⟨3486915,3772496⟩,
  ⟨3486858,3772444⟩,
  ⟨3486801,3772392⟩,
  ⟨3486744,3772340⟩,
  ⟨3486687,3772288⟩,
  ⟨3486630,3772236⟩,
  ⟨3486574,3772184⟩,
  ⟨3486517,3772131⟩,
  ⟨3486460,3772079⟩,
  ⟨3486403,3772027⟩,
  ⟨3486346,3771975⟩,
  ⟨3486289,3771923⟩,
  ⟨3486233,3771871⟩,
  ⟨3486176,3771819⟩,
  ⟨3486119,3771767⟩,
  ⟨3486062,3771715⟩,
  ⟨3486005,3771663⟩,
  ⟨3485949,3771611⟩,
  ⟨3485892,3771559⟩,
  ⟨3485835,3771507⟩,
  ⟨3485778,3771455⟩,
  ⟨3485722,3771403⟩,
  ⟨3485665,3771351⟩,
  ⟨3485608,3771299⟩,
  ⟨3485551,3771247⟩,
  ⟨3485495,3771195⟩,
  ⟨3485438,3771143⟩,
  ⟨3485381,3771091⟩,
  ⟨3485324,3771039⟩
]

theorem screenA198400Block09568_09600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09568 screenA198400Boundary09600 screenA198400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9568 screenA198400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09600_09632 : List CellEndpoint := [
  ⟨3485268,3770987⟩,
  ⟨3485211,3770935⟩,
  ⟨3485154,3770883⟩,
  ⟨3485098,3770831⟩,
  ⟨3485041,3770779⟩,
  ⟨3484984,3770727⟩,
  ⟨3484927,3770675⟩,
  ⟨3484871,3770623⟩,
  ⟨3484814,3770571⟩,
  ⟨3484757,3770519⟩,
  ⟨3484701,3770467⟩,
  ⟨3484644,3770415⟩,
  ⟨3484587,3770363⟩,
  ⟨3484531,3770311⟩,
  ⟨3484474,3770259⟩,
  ⟨3484417,3770208⟩,
  ⟨3484361,3770156⟩,
  ⟨3484304,3770104⟩,
  ⟨3484247,3770052⟩,
  ⟨3484191,3770000⟩,
  ⟨3484134,3769948⟩,
  ⟨3484078,3769896⟩,
  ⟨3484021,3769844⟩,
  ⟨3483964,3769792⟩,
  ⟨3483908,3769740⟩,
  ⟨3483851,3769689⟩,
  ⟨3483795,3769637⟩,
  ⟨3483738,3769585⟩,
  ⟨3483681,3769533⟩,
  ⟨3483625,3769481⟩,
  ⟨3483568,3769429⟩,
  ⟨3483512,3769378⟩
]

theorem screenA198400Block09600_09632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09600 screenA198400Boundary09632 screenA198400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9600 screenA198400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09632_09664 : List CellEndpoint := [
  ⟨3483455,3769326⟩,
  ⟨3483398,3769274⟩,
  ⟨3483342,3769222⟩,
  ⟨3483285,3769170⟩,
  ⟨3483229,3769118⟩,
  ⟨3483172,3769067⟩,
  ⟨3483116,3769015⟩,
  ⟨3483059,3768963⟩,
  ⟨3483003,3768911⟩,
  ⟨3482946,3768859⟩,
  ⟨3482890,3768808⟩,
  ⟨3482833,3768756⟩,
  ⟨3482777,3768704⟩,
  ⟨3482720,3768652⟩,
  ⟨3482664,3768601⟩,
  ⟨3482607,3768549⟩,
  ⟨3482551,3768497⟩,
  ⟨3482494,3768445⟩,
  ⟨3482438,3768394⟩,
  ⟨3482381,3768342⟩,
  ⟨3482325,3768290⟩,
  ⟨3482268,3768238⟩,
  ⟨3482212,3768187⟩,
  ⟨3482155,3768135⟩,
  ⟨3482099,3768083⟩,
  ⟨3482042,3768031⟩,
  ⟨3481986,3767980⟩,
  ⟨3481929,3767928⟩,
  ⟨3481873,3767876⟩,
  ⟨3481817,3767825⟩,
  ⟨3481760,3767773⟩,
  ⟨3481704,3767721⟩
]

theorem screenA198400Block09632_09664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09632 screenA198400Boundary09664 screenA198400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9632 screenA198400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09664_09696 : List CellEndpoint := [
  ⟨3481647,3767670⟩,
  ⟨3481591,3767618⟩,
  ⟨3481534,3767566⟩,
  ⟨3481478,3767515⟩,
  ⟨3481422,3767463⟩,
  ⟨3481365,3767411⟩,
  ⟨3481309,3767360⟩,
  ⟨3481252,3767308⟩,
  ⟨3481196,3767256⟩,
  ⟨3481140,3767205⟩,
  ⟨3481083,3767153⟩,
  ⟨3481027,3767101⟩,
  ⟨3480971,3767050⟩,
  ⟨3480914,3766998⟩,
  ⟨3480858,3766947⟩,
  ⟨3480802,3766895⟩,
  ⟨3480745,3766843⟩,
  ⟨3480689,3766792⟩,
  ⟨3480632,3766740⟩,
  ⟨3480576,3766689⟩,
  ⟨3480520,3766637⟩,
  ⟨3480463,3766585⟩,
  ⟨3480407,3766534⟩,
  ⟨3480351,3766482⟩,
  ⟨3480295,3766431⟩,
  ⟨3480238,3766379⟩,
  ⟨3480182,3766328⟩,
  ⟨3480126,3766276⟩,
  ⟨3480069,3766224⟩,
  ⟨3480013,3766173⟩,
  ⟨3479957,3766121⟩,
  ⟨3479900,3766070⟩
]

theorem screenA198400Block09664_09696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09664 screenA198400Boundary09696 screenA198400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9664 screenA198400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09696_09728 : List CellEndpoint := [
  ⟨3479844,3766018⟩,
  ⟨3479788,3765967⟩,
  ⟨3479732,3765915⟩,
  ⟨3479675,3765864⟩,
  ⟨3479619,3765812⟩,
  ⟨3479563,3765761⟩,
  ⟨3479507,3765709⟩,
  ⟨3479450,3765658⟩,
  ⟨3479394,3765606⟩,
  ⟨3479338,3765555⟩,
  ⟨3479282,3765503⟩,
  ⟨3479225,3765452⟩,
  ⟨3479169,3765400⟩,
  ⟨3479113,3765349⟩,
  ⟨3479057,3765297⟩,
  ⟨3479001,3765246⟩,
  ⟨3478944,3765194⟩,
  ⟨3478888,3765143⟩,
  ⟨3478832,3765092⟩,
  ⟨3478776,3765040⟩,
  ⟨3478720,3764989⟩,
  ⟨3478663,3764937⟩,
  ⟨3478607,3764886⟩,
  ⟨3478551,3764834⟩,
  ⟨3478495,3764783⟩,
  ⟨3478439,3764732⟩,
  ⟨3478383,3764680⟩,
  ⟨3478326,3764629⟩,
  ⟨3478270,3764577⟩,
  ⟨3478214,3764526⟩,
  ⟨3478158,3764475⟩,
  ⟨3478102,3764423⟩
]

theorem screenA198400Block09696_09728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09696 screenA198400Boundary09728 screenA198400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9696 screenA198400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09216_09280 : List CellEndpoint := screenA198400Rows09216_09248++screenA198400Rows09248_09280
theorem screenA198400Block09216_09280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary09280 screenA198400Rows09216_09280 :=
  screenA198400Block09216_09248.append screenA198400Block09248_09280

def screenA198400Rows09280_09344 : List CellEndpoint := screenA198400Rows09280_09312++screenA198400Rows09312_09344
theorem screenA198400Block09280_09344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09280 screenA198400Boundary09344 screenA198400Rows09280_09344 :=
  screenA198400Block09280_09312.append screenA198400Block09312_09344

def screenA198400Rows09216_09344 : List CellEndpoint := screenA198400Rows09216_09280++screenA198400Rows09280_09344
theorem screenA198400Block09216_09344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary09344 screenA198400Rows09216_09344 :=
  screenA198400Block09216_09280.append screenA198400Block09280_09344

def screenA198400Rows09344_09408 : List CellEndpoint := screenA198400Rows09344_09376++screenA198400Rows09376_09408
theorem screenA198400Block09344_09408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09344 screenA198400Boundary09408 screenA198400Rows09344_09408 :=
  screenA198400Block09344_09376.append screenA198400Block09376_09408

def screenA198400Rows09408_09472 : List CellEndpoint := screenA198400Rows09408_09440++screenA198400Rows09440_09472
theorem screenA198400Block09408_09472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09408 screenA198400Boundary09472 screenA198400Rows09408_09472 :=
  screenA198400Block09408_09440.append screenA198400Block09440_09472

def screenA198400Rows09344_09472 : List CellEndpoint := screenA198400Rows09344_09408++screenA198400Rows09408_09472
theorem screenA198400Block09344_09472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09344 screenA198400Boundary09472 screenA198400Rows09344_09472 :=
  screenA198400Block09344_09408.append screenA198400Block09408_09472

def screenA198400Rows09216_09472 : List CellEndpoint := screenA198400Rows09216_09344++screenA198400Rows09344_09472
theorem screenA198400Block09216_09472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary09472 screenA198400Rows09216_09472 :=
  screenA198400Block09216_09344.append screenA198400Block09344_09472

def screenA198400Rows09472_09536 : List CellEndpoint := screenA198400Rows09472_09504++screenA198400Rows09504_09536
theorem screenA198400Block09472_09536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09472 screenA198400Boundary09536 screenA198400Rows09472_09536 :=
  screenA198400Block09472_09504.append screenA198400Block09504_09536

def screenA198400Rows09536_09600 : List CellEndpoint := screenA198400Rows09536_09568++screenA198400Rows09568_09600
theorem screenA198400Block09536_09600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09536 screenA198400Boundary09600 screenA198400Rows09536_09600 :=
  screenA198400Block09536_09568.append screenA198400Block09568_09600

def screenA198400Rows09472_09600 : List CellEndpoint := screenA198400Rows09472_09536++screenA198400Rows09536_09600
theorem screenA198400Block09472_09600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09472 screenA198400Boundary09600 screenA198400Rows09472_09600 :=
  screenA198400Block09472_09536.append screenA198400Block09536_09600

def screenA198400Rows09600_09664 : List CellEndpoint := screenA198400Rows09600_09632++screenA198400Rows09632_09664
theorem screenA198400Block09600_09664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09600 screenA198400Boundary09664 screenA198400Rows09600_09664 :=
  screenA198400Block09600_09632.append screenA198400Block09632_09664

def screenA198400Rows09664_09728 : List CellEndpoint := screenA198400Rows09664_09696++screenA198400Rows09696_09728
theorem screenA198400Block09664_09728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09664 screenA198400Boundary09728 screenA198400Rows09664_09728 :=
  screenA198400Block09664_09696.append screenA198400Block09696_09728

def screenA198400Rows09600_09728 : List CellEndpoint := screenA198400Rows09600_09664++screenA198400Rows09664_09728
theorem screenA198400Block09600_09728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09600 screenA198400Boundary09728 screenA198400Rows09600_09728 :=
  screenA198400Block09600_09664.append screenA198400Block09664_09728

def screenA198400Rows09472_09728 : List CellEndpoint := screenA198400Rows09472_09600++screenA198400Rows09600_09728
theorem screenA198400Block09472_09728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09472 screenA198400Boundary09728 screenA198400Rows09472_09728 :=
  screenA198400Block09472_09600.append screenA198400Block09600_09728

def screenA198400Rows09216_09728 : List CellEndpoint := screenA198400Rows09216_09472++screenA198400Rows09472_09728
theorem screenA198400Block09216_09728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary09728 screenA198400Rows09216_09728 :=
  screenA198400Block09216_09472.append screenA198400Block09472_09728

end V8.RealModel.ScreenGrid
