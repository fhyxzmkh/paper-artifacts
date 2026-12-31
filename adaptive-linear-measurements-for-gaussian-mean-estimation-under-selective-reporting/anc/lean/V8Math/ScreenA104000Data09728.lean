import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows09728_09760 : List CellEndpoint := [
  ⟨3288496,3589142⟩,
  ⟨3288437,3589088⟩,
  ⟨3288378,3589035⟩,
  ⟨3288319,3588981⟩,
  ⟨3288259,3588927⟩,
  ⟨3288200,3588874⟩,
  ⟨3288141,3588820⟩,
  ⟨3288082,3588767⟩,
  ⟨3288022,3588713⟩,
  ⟨3287963,3588660⟩,
  ⟨3287904,3588606⟩,
  ⟨3287845,3588552⟩,
  ⟨3287786,3588499⟩,
  ⟨3287726,3588445⟩,
  ⟨3287667,3588392⟩,
  ⟨3287608,3588338⟩,
  ⟨3287549,3588285⟩,
  ⟨3287490,3588231⟩,
  ⟨3287430,3588178⟩,
  ⟨3287371,3588124⟩,
  ⟨3287312,3588071⟩,
  ⟨3287253,3588017⟩,
  ⟨3287194,3587964⟩,
  ⟨3287135,3587910⟩,
  ⟨3287075,3587857⟩,
  ⟨3287016,3587803⟩,
  ⟨3286957,3587750⟩,
  ⟨3286898,3587696⟩,
  ⟨3286839,3587643⟩,
  ⟨3286780,3587589⟩,
  ⟨3286721,3587536⟩,
  ⟨3286662,3587482⟩
]

theorem screenA104000Block09728_09760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09728 screenA104000Boundary09760 screenA104000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9728 screenA104000Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09760_09792 : List CellEndpoint := [
  ⟨3286602,3587429⟩,
  ⟨3286543,3587376⟩,
  ⟨3286484,3587322⟩,
  ⟨3286425,3587269⟩,
  ⟨3286366,3587215⟩,
  ⟨3286307,3587162⟩,
  ⟨3286248,3587108⟩,
  ⟨3286189,3587055⟩,
  ⟨3286130,3587002⟩,
  ⟨3286071,3586948⟩,
  ⟨3286012,3586895⟩,
  ⟨3285953,3586841⟩,
  ⟨3285893,3586788⟩,
  ⟨3285834,3586735⟩,
  ⟨3285775,3586681⟩,
  ⟨3285716,3586628⟩,
  ⟨3285657,3586574⟩,
  ⟨3285598,3586521⟩,
  ⟨3285539,3586468⟩,
  ⟨3285480,3586414⟩,
  ⟨3285421,3586361⟩,
  ⟨3285362,3586308⟩,
  ⟨3285303,3586254⟩,
  ⟨3285244,3586201⟩,
  ⟨3285185,3586148⟩,
  ⟨3285126,3586094⟩,
  ⟨3285067,3586041⟩,
  ⟨3285008,3585988⟩,
  ⟨3284949,3585934⟩,
  ⟨3284890,3585881⟩,
  ⟨3284831,3585828⟩,
  ⟨3284772,3585774⟩
]

theorem screenA104000Block09760_09792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09760 screenA104000Boundary09792 screenA104000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9760 screenA104000Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09792_09824 : List CellEndpoint := [
  ⟨3284713,3585721⟩,
  ⟨3284654,3585668⟩,
  ⟨3284595,3585615⟩,
  ⟨3284536,3585561⟩,
  ⟨3284478,3585508⟩,
  ⟨3284419,3585455⟩,
  ⟨3284360,3585401⟩,
  ⟨3284301,3585348⟩,
  ⟨3284242,3585295⟩,
  ⟨3284183,3585242⟩,
  ⟨3284124,3585188⟩,
  ⟨3284065,3585135⟩,
  ⟨3284006,3585082⟩,
  ⟨3283947,3585029⟩,
  ⟨3283888,3584975⟩,
  ⟨3283829,3584922⟩,
  ⟨3283771,3584869⟩,
  ⟨3283712,3584816⟩,
  ⟨3283653,3584763⟩,
  ⟨3283594,3584709⟩,
  ⟨3283535,3584656⟩,
  ⟨3283476,3584603⟩,
  ⟨3283417,3584550⟩,
  ⟨3283359,3584497⟩,
  ⟨3283300,3584443⟩,
  ⟨3283241,3584390⟩,
  ⟨3283182,3584337⟩,
  ⟨3283123,3584284⟩,
  ⟨3283064,3584231⟩,
  ⟨3283006,3584177⟩,
  ⟨3282947,3584124⟩,
  ⟨3282888,3584071⟩
]

theorem screenA104000Block09792_09824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09792 screenA104000Boundary09824 screenA104000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9792 screenA104000Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09824_09856 : List CellEndpoint := [
  ⟨3282829,3584018⟩,
  ⟨3282770,3583965⟩,
  ⟨3282711,3583912⟩,
  ⟨3282653,3583859⟩,
  ⟨3282594,3583805⟩,
  ⟨3282535,3583752⟩,
  ⟨3282476,3583699⟩,
  ⟨3282417,3583646⟩,
  ⟨3282359,3583593⟩,
  ⟨3282300,3583540⟩,
  ⟨3282241,3583487⟩,
  ⟨3282182,3583434⟩,
  ⟨3282124,3583381⟩,
  ⟨3282065,3583328⟩,
  ⟨3282006,3583274⟩,
  ⟨3281947,3583221⟩,
  ⟨3281889,3583168⟩,
  ⟨3281830,3583115⟩,
  ⟨3281771,3583062⟩,
  ⟨3281712,3583009⟩,
  ⟨3281654,3582956⟩,
  ⟨3281595,3582903⟩,
  ⟨3281536,3582850⟩,
  ⟨3281478,3582797⟩,
  ⟨3281419,3582744⟩,
  ⟨3281360,3582691⟩,
  ⟨3281301,3582638⟩,
  ⟨3281243,3582585⟩,
  ⟨3281184,3582532⟩,
  ⟨3281125,3582479⟩,
  ⟨3281067,3582426⟩,
  ⟨3281008,3582373⟩
]

theorem screenA104000Block09824_09856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09824 screenA104000Boundary09856 screenA104000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9824 screenA104000Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09856_09888 : List CellEndpoint := [
  ⟨3280949,3582320⟩,
  ⟨3280891,3582267⟩,
  ⟨3280832,3582214⟩,
  ⟨3280773,3582161⟩,
  ⟨3280715,3582108⟩,
  ⟨3280656,3582055⟩,
  ⟨3280597,3582002⟩,
  ⟨3280539,3581949⟩,
  ⟨3280480,3581896⟩,
  ⟨3280422,3581843⟩,
  ⟨3280363,3581790⟩,
  ⟨3280304,3581737⟩,
  ⟨3280246,3581684⟩,
  ⟨3280187,3581631⟩,
  ⟨3280128,3581578⟩,
  ⟨3280070,3581525⟩,
  ⟨3280011,3581472⟩,
  ⟨3279953,3581420⟩,
  ⟨3279894,3581367⟩,
  ⟨3279835,3581314⟩,
  ⟨3279777,3581261⟩,
  ⟨3279718,3581208⟩,
  ⟨3279660,3581155⟩,
  ⟨3279601,3581102⟩,
  ⟨3279543,3581049⟩,
  ⟨3279484,3580996⟩,
  ⟨3279426,3580944⟩,
  ⟨3279367,3580891⟩,
  ⟨3279308,3580838⟩,
  ⟨3279250,3580785⟩,
  ⟨3279191,3580732⟩,
  ⟨3279133,3580679⟩
]

theorem screenA104000Block09856_09888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09856 screenA104000Boundary09888 screenA104000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9856 screenA104000Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09888_09920 : List CellEndpoint := [
  ⟨3279074,3580626⟩,
  ⟨3279016,3580574⟩,
  ⟨3278957,3580521⟩,
  ⟨3278899,3580468⟩,
  ⟨3278840,3580415⟩,
  ⟨3278782,3580362⟩,
  ⟨3278723,3580309⟩,
  ⟨3278665,3580257⟩,
  ⟨3278606,3580204⟩,
  ⟨3278548,3580151⟩,
  ⟨3278489,3580098⟩,
  ⟨3278431,3580045⟩,
  ⟨3278373,3579993⟩,
  ⟨3278314,3579940⟩,
  ⟨3278256,3579887⟩,
  ⟨3278197,3579834⟩,
  ⟨3278139,3579781⟩,
  ⟨3278080,3579729⟩,
  ⟨3278022,3579676⟩,
  ⟨3277963,3579623⟩,
  ⟨3277905,3579570⟩,
  ⟨3277847,3579518⟩,
  ⟨3277788,3579465⟩,
  ⟨3277730,3579412⟩,
  ⟨3277671,3579359⟩,
  ⟨3277613,3579307⟩,
  ⟨3277554,3579254⟩,
  ⟨3277496,3579201⟩,
  ⟨3277438,3579149⟩,
  ⟨3277379,3579096⟩,
  ⟨3277321,3579043⟩,
  ⟨3277263,3578990⟩
]

theorem screenA104000Block09888_09920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09888 screenA104000Boundary09920 screenA104000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9888 screenA104000Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09920_09952 : List CellEndpoint := [
  ⟨3277204,3578938⟩,
  ⟨3277146,3578885⟩,
  ⟨3277087,3578832⟩,
  ⟨3277029,3578780⟩,
  ⟨3276971,3578727⟩,
  ⟨3276912,3578674⟩,
  ⟨3276854,3578622⟩,
  ⟨3276796,3578569⟩,
  ⟨3276737,3578516⟩,
  ⟨3276679,3578464⟩,
  ⟨3276621,3578411⟩,
  ⟨3276562,3578358⟩,
  ⟨3276504,3578306⟩,
  ⟨3276446,3578253⟩,
  ⟨3276387,3578200⟩,
  ⟨3276329,3578148⟩,
  ⟨3276271,3578095⟩,
  ⟨3276213,3578043⟩,
  ⟨3276154,3577990⟩,
  ⟨3276096,3577937⟩,
  ⟨3276038,3577885⟩,
  ⟨3275979,3577832⟩,
  ⟨3275921,3577779⟩,
  ⟨3275863,3577727⟩,
  ⟨3275805,3577674⟩,
  ⟨3275746,3577622⟩,
  ⟨3275688,3577569⟩,
  ⟨3275630,3577517⟩,
  ⟨3275572,3577464⟩,
  ⟨3275513,3577411⟩,
  ⟨3275455,3577359⟩,
  ⟨3275397,3577306⟩
]

theorem screenA104000Block09920_09952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09920 screenA104000Boundary09952 screenA104000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9920 screenA104000Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09952_09984 : List CellEndpoint := [
  ⟨3275339,3577254⟩,
  ⟨3275280,3577201⟩,
  ⟨3275222,3577149⟩,
  ⟨3275164,3577096⟩,
  ⟨3275106,3577044⟩,
  ⟨3275047,3576991⟩,
  ⟨3274989,3576939⟩,
  ⟨3274931,3576886⟩,
  ⟨3274873,3576834⟩,
  ⟨3274815,3576781⟩,
  ⟨3274756,3576728⟩,
  ⟨3274698,3576676⟩,
  ⟨3274640,3576624⟩,
  ⟨3274582,3576571⟩,
  ⟨3274524,3576519⟩,
  ⟨3274466,3576466⟩,
  ⟨3274407,3576414⟩,
  ⟨3274349,3576361⟩,
  ⟨3274291,3576309⟩,
  ⟨3274233,3576256⟩,
  ⟨3274175,3576204⟩,
  ⟨3274117,3576151⟩,
  ⟨3274059,3576099⟩,
  ⟨3274000,3576046⟩,
  ⟨3273942,3575994⟩,
  ⟨3273884,3575941⟩,
  ⟨3273826,3575889⟩,
  ⟨3273768,3575837⟩,
  ⟨3273710,3575784⟩,
  ⟨3273652,3575732⟩,
  ⟨3273594,3575679⟩,
  ⟨3273536,3575627⟩
]

theorem screenA104000Block09952_09984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09952 screenA104000Boundary09984 screenA104000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9952 screenA104000Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09984_10016 : List CellEndpoint := [
  ⟨3273477,3575575⟩,
  ⟨3273419,3575522⟩,
  ⟨3273361,3575470⟩,
  ⟨3273303,3575417⟩,
  ⟨3273245,3575365⟩,
  ⟨3273187,3575313⟩,
  ⟨3273129,3575260⟩,
  ⟨3273071,3575208⟩,
  ⟨3273013,3575155⟩,
  ⟨3272955,3575103⟩,
  ⟨3272897,3575051⟩,
  ⟨3272839,3574998⟩,
  ⟨3272781,3574946⟩,
  ⟨3272723,3574894⟩,
  ⟨3272665,3574841⟩,
  ⟨3272607,3574789⟩,
  ⟨3272549,3574737⟩,
  ⟨3272491,3574684⟩,
  ⟨3272433,3574632⟩,
  ⟨3272375,3574580⟩,
  ⟨3272317,3574527⟩,
  ⟨3272259,3574475⟩,
  ⟨3272201,3574423⟩,
  ⟨3272143,3574370⟩,
  ⟨3272085,3574318⟩,
  ⟨3272027,3574266⟩,
  ⟨3271969,3574214⟩,
  ⟨3271911,3574161⟩,
  ⟨3271853,3574109⟩,
  ⟨3271795,3574057⟩,
  ⟨3271737,3574005⟩,
  ⟨3271679,3573952⟩
]

theorem screenA104000Block09984_10016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09984 screenA104000Boundary10016 screenA104000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9984 screenA104000Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10016_10048 : List CellEndpoint := [
  ⟨3271621,3573900⟩,
  ⟨3271563,3573848⟩,
  ⟨3271505,3573795⟩,
  ⟨3271447,3573743⟩,
  ⟨3271389,3573691⟩,
  ⟨3271332,3573639⟩,
  ⟨3271274,3573587⟩,
  ⟨3271216,3573534⟩,
  ⟨3271158,3573482⟩,
  ⟨3271100,3573430⟩,
  ⟨3271042,3573378⟩,
  ⟨3270984,3573325⟩,
  ⟨3270926,3573273⟩,
  ⟨3270868,3573221⟩,
  ⟨3270810,3573169⟩,
  ⟨3270753,3573117⟩,
  ⟨3270695,3573064⟩,
  ⟨3270637,3573012⟩,
  ⟨3270579,3572960⟩,
  ⟨3270521,3572908⟩,
  ⟨3270463,3572856⟩,
  ⟨3270405,3572804⟩,
  ⟨3270347,3572751⟩,
  ⟨3270290,3572699⟩,
  ⟨3270232,3572647⟩,
  ⟨3270174,3572595⟩,
  ⟨3270116,3572543⟩,
  ⟨3270058,3572491⟩,
  ⟨3270000,3572439⟩,
  ⟨3269943,3572386⟩,
  ⟨3269885,3572334⟩,
  ⟨3269827,3572282⟩
]

theorem screenA104000Block10016_10048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10016 screenA104000Boundary10048 screenA104000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10016 screenA104000Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10048_10080 : List CellEndpoint := [
  ⟨3269769,3572230⟩,
  ⟨3269711,3572178⟩,
  ⟨3269654,3572126⟩,
  ⟨3269596,3572074⟩,
  ⟨3269538,3572022⟩,
  ⟨3269480,3571970⟩,
  ⟨3269422,3571918⟩,
  ⟨3269365,3571865⟩,
  ⟨3269307,3571813⟩,
  ⟨3269249,3571761⟩,
  ⟨3269191,3571709⟩,
  ⟨3269134,3571657⟩,
  ⟨3269076,3571605⟩,
  ⟨3269018,3571553⟩,
  ⟨3268960,3571501⟩,
  ⟨3268903,3571449⟩,
  ⟨3268845,3571397⟩,
  ⟨3268787,3571345⟩,
  ⟨3268729,3571293⟩,
  ⟨3268672,3571241⟩,
  ⟨3268614,3571189⟩,
  ⟨3268556,3571137⟩,
  ⟨3268499,3571085⟩,
  ⟨3268441,3571033⟩,
  ⟨3268383,3570981⟩,
  ⟨3268326,3570929⟩,
  ⟨3268268,3570877⟩,
  ⟨3268210,3570825⟩,
  ⟨3268153,3570773⟩,
  ⟨3268095,3570721⟩,
  ⟨3268037,3570669⟩,
  ⟨3267980,3570617⟩
]

theorem screenA104000Block10048_10080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10048 screenA104000Boundary10080 screenA104000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10048 screenA104000Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10080_10112 : List CellEndpoint := [
  ⟨3267922,3570565⟩,
  ⟨3267864,3570513⟩,
  ⟨3267807,3570461⟩,
  ⟨3267749,3570409⟩,
  ⟨3267691,3570357⟩,
  ⟨3267634,3570305⟩,
  ⟨3267576,3570253⟩,
  ⟨3267518,3570201⟩,
  ⟨3267461,3570149⟩,
  ⟨3267403,3570097⟩,
  ⟨3267345,3570045⟩,
  ⟨3267288,3569993⟩,
  ⟨3267230,3569942⟩,
  ⟨3267173,3569890⟩,
  ⟨3267115,3569838⟩,
  ⟨3267057,3569786⟩,
  ⟨3267000,3569734⟩,
  ⟨3266942,3569682⟩,
  ⟨3266885,3569630⟩,
  ⟨3266827,3569578⟩,
  ⟨3266770,3569526⟩,
  ⟨3266712,3569474⟩,
  ⟨3266654,3569423⟩,
  ⟨3266597,3569371⟩,
  ⟨3266539,3569319⟩,
  ⟨3266482,3569267⟩,
  ⟨3266424,3569215⟩,
  ⟨3266367,3569163⟩,
  ⟨3266309,3569111⟩,
  ⟨3266252,3569060⟩,
  ⟨3266194,3569008⟩,
  ⟨3266137,3568956⟩
]

theorem screenA104000Block10080_10112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10080 screenA104000Boundary10112 screenA104000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10080 screenA104000Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10112_10144 : List CellEndpoint := [
  ⟨3266079,3568904⟩,
  ⟨3266022,3568852⟩,
  ⟨3265964,3568801⟩,
  ⟨3265907,3568749⟩,
  ⟨3265849,3568697⟩,
  ⟨3265792,3568645⟩,
  ⟨3265734,3568593⟩,
  ⟨3265677,3568541⟩,
  ⟨3265619,3568490⟩,
  ⟨3265562,3568438⟩,
  ⟨3265504,3568386⟩,
  ⟨3265447,3568334⟩,
  ⟨3265389,3568283⟩,
  ⟨3265332,3568231⟩,
  ⟨3265274,3568179⟩,
  ⟨3265217,3568127⟩,
  ⟨3265159,3568076⟩,
  ⟨3265102,3568024⟩,
  ⟨3265044,3567972⟩,
  ⟨3264987,3567920⟩,
  ⟨3264929,3567869⟩,
  ⟨3264872,3567817⟩,
  ⟨3264815,3567765⟩,
  ⟨3264757,3567713⟩,
  ⟨3264700,3567662⟩,
  ⟨3264642,3567610⟩,
  ⟨3264585,3567558⟩,
  ⟨3264528,3567507⟩,
  ⟨3264470,3567455⟩,
  ⟨3264413,3567403⟩,
  ⟨3264355,3567351⟩,
  ⟨3264298,3567300⟩
]

theorem screenA104000Block10112_10144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10112 screenA104000Boundary10144 screenA104000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10112 screenA104000Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10144_10176 : List CellEndpoint := [
  ⟨3264241,3567248⟩,
  ⟨3264183,3567196⟩,
  ⟨3264126,3567145⟩,
  ⟨3264068,3567093⟩,
  ⟨3264011,3567041⟩,
  ⟨3263954,3566990⟩,
  ⟨3263896,3566938⟩,
  ⟨3263839,3566886⟩,
  ⟨3263782,3566835⟩,
  ⟨3263724,3566783⟩,
  ⟨3263667,3566731⟩,
  ⟨3263610,3566680⟩,
  ⟨3263552,3566628⟩,
  ⟨3263495,3566577⟩,
  ⟨3263438,3566525⟩,
  ⟨3263380,3566473⟩,
  ⟨3263323,3566422⟩,
  ⟨3263266,3566370⟩,
  ⟨3263208,3566318⟩,
  ⟨3263151,3566267⟩,
  ⟨3263094,3566215⟩,
  ⟨3263036,3566164⟩,
  ⟨3262979,3566112⟩,
  ⟨3262922,3566061⟩,
  ⟨3262865,3566009⟩,
  ⟨3262807,3565957⟩,
  ⟨3262750,3565906⟩,
  ⟨3262693,3565854⟩,
  ⟨3262636,3565803⟩,
  ⟨3262578,3565751⟩,
  ⟨3262521,3565700⟩,
  ⟨3262464,3565648⟩
]

theorem screenA104000Block10144_10176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10144 screenA104000Boundary10176 screenA104000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10144 screenA104000Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10176_10208 : List CellEndpoint := [
  ⟨3262407,3565596⟩,
  ⟨3262349,3565545⟩,
  ⟨3262292,3565493⟩,
  ⟨3262235,3565442⟩,
  ⟨3262178,3565390⟩,
  ⟨3262120,3565339⟩,
  ⟨3262063,3565287⟩,
  ⟨3262006,3565236⟩,
  ⟨3261949,3565184⟩,
  ⟨3261892,3565133⟩,
  ⟨3261834,3565081⟩,
  ⟨3261777,3565030⟩,
  ⟨3261720,3564978⟩,
  ⟨3261663,3564927⟩,
  ⟨3261606,3564875⟩,
  ⟨3261548,3564824⟩,
  ⟨3261491,3564772⟩,
  ⟨3261434,3564721⟩,
  ⟨3261377,3564669⟩,
  ⟨3261320,3564618⟩,
  ⟨3261263,3564567⟩,
  ⟨3261206,3564515⟩,
  ⟨3261148,3564464⟩,
  ⟨3261091,3564412⟩,
  ⟨3261034,3564361⟩,
  ⟨3260977,3564309⟩,
  ⟨3260920,3564258⟩,
  ⟨3260863,3564206⟩,
  ⟨3260806,3564155⟩,
  ⟨3260749,3564104⟩,
  ⟨3260691,3564052⟩,
  ⟨3260634,3564001⟩
]

theorem screenA104000Block10176_10208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10176 screenA104000Boundary10208 screenA104000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10176 screenA104000Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10208_10240 : List CellEndpoint := [
  ⟨3260577,3563949⟩,
  ⟨3260520,3563898⟩,
  ⟨3260463,3563847⟩,
  ⟨3260406,3563795⟩,
  ⟨3260349,3563744⟩,
  ⟨3260292,3563692⟩,
  ⟨3260235,3563641⟩,
  ⟨3260178,3563590⟩,
  ⟨3260120,3563538⟩,
  ⟨3260063,3563487⟩,
  ⟨3260006,3563436⟩,
  ⟨3259949,3563384⟩,
  ⟨3259892,3563333⟩,
  ⟨3259835,3563282⟩,
  ⟨3259778,3563230⟩,
  ⟨3259721,3563179⟩,
  ⟨3259664,3563128⟩,
  ⟨3259607,3563076⟩,
  ⟨3259550,3563025⟩,
  ⟨3259493,3562974⟩,
  ⟨3259436,3562922⟩,
  ⟨3259379,3562871⟩,
  ⟨3259322,3562820⟩,
  ⟨3259265,3562768⟩,
  ⟨3259208,3562717⟩,
  ⟨3259151,3562666⟩,
  ⟨3259094,3562614⟩,
  ⟨3259037,3562563⟩,
  ⟨3258980,3562512⟩,
  ⟨3258923,3562461⟩,
  ⟨3258866,3562409⟩,
  ⟨3258809,3562358⟩
]

theorem screenA104000Block10208_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10208 screenA104000Boundary10240 screenA104000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10208 screenA104000Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09728_09792 : List CellEndpoint := screenA104000Rows09728_09760++screenA104000Rows09760_09792
theorem screenA104000Block09728_09792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09728 screenA104000Boundary09792 screenA104000Rows09728_09792 :=
  screenA104000Block09728_09760.append screenA104000Block09760_09792

def screenA104000Rows09792_09856 : List CellEndpoint := screenA104000Rows09792_09824++screenA104000Rows09824_09856
theorem screenA104000Block09792_09856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09792 screenA104000Boundary09856 screenA104000Rows09792_09856 :=
  screenA104000Block09792_09824.append screenA104000Block09824_09856

def screenA104000Rows09728_09856 : List CellEndpoint := screenA104000Rows09728_09792++screenA104000Rows09792_09856
theorem screenA104000Block09728_09856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09728 screenA104000Boundary09856 screenA104000Rows09728_09856 :=
  screenA104000Block09728_09792.append screenA104000Block09792_09856

def screenA104000Rows09856_09920 : List CellEndpoint := screenA104000Rows09856_09888++screenA104000Rows09888_09920
theorem screenA104000Block09856_09920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09856 screenA104000Boundary09920 screenA104000Rows09856_09920 :=
  screenA104000Block09856_09888.append screenA104000Block09888_09920

def screenA104000Rows09920_09984 : List CellEndpoint := screenA104000Rows09920_09952++screenA104000Rows09952_09984
theorem screenA104000Block09920_09984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09920 screenA104000Boundary09984 screenA104000Rows09920_09984 :=
  screenA104000Block09920_09952.append screenA104000Block09952_09984

def screenA104000Rows09856_09984 : List CellEndpoint := screenA104000Rows09856_09920++screenA104000Rows09920_09984
theorem screenA104000Block09856_09984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09856 screenA104000Boundary09984 screenA104000Rows09856_09984 :=
  screenA104000Block09856_09920.append screenA104000Block09920_09984

def screenA104000Rows09728_09984 : List CellEndpoint := screenA104000Rows09728_09856++screenA104000Rows09856_09984
theorem screenA104000Block09728_09984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09728 screenA104000Boundary09984 screenA104000Rows09728_09984 :=
  screenA104000Block09728_09856.append screenA104000Block09856_09984

def screenA104000Rows09984_10048 : List CellEndpoint := screenA104000Rows09984_10016++screenA104000Rows10016_10048
theorem screenA104000Block09984_10048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09984 screenA104000Boundary10048 screenA104000Rows09984_10048 :=
  screenA104000Block09984_10016.append screenA104000Block10016_10048

def screenA104000Rows10048_10112 : List CellEndpoint := screenA104000Rows10048_10080++screenA104000Rows10080_10112
theorem screenA104000Block10048_10112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10048 screenA104000Boundary10112 screenA104000Rows10048_10112 :=
  screenA104000Block10048_10080.append screenA104000Block10080_10112

def screenA104000Rows09984_10112 : List CellEndpoint := screenA104000Rows09984_10048++screenA104000Rows10048_10112
theorem screenA104000Block09984_10112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09984 screenA104000Boundary10112 screenA104000Rows09984_10112 :=
  screenA104000Block09984_10048.append screenA104000Block10048_10112

def screenA104000Rows10112_10176 : List CellEndpoint := screenA104000Rows10112_10144++screenA104000Rows10144_10176
theorem screenA104000Block10112_10176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10112 screenA104000Boundary10176 screenA104000Rows10112_10176 :=
  screenA104000Block10112_10144.append screenA104000Block10144_10176

def screenA104000Rows10176_10240 : List CellEndpoint := screenA104000Rows10176_10208++screenA104000Rows10208_10240
theorem screenA104000Block10176_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10176 screenA104000Boundary10240 screenA104000Rows10176_10240 :=
  screenA104000Block10176_10208.append screenA104000Block10208_10240

def screenA104000Rows10112_10240 : List CellEndpoint := screenA104000Rows10112_10176++screenA104000Rows10176_10240
theorem screenA104000Block10112_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10112 screenA104000Boundary10240 screenA104000Rows10112_10240 :=
  screenA104000Block10112_10176.append screenA104000Block10176_10240

def screenA104000Rows09984_10240 : List CellEndpoint := screenA104000Rows09984_10112++screenA104000Rows10112_10240
theorem screenA104000Block09984_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09984 screenA104000Boundary10240 screenA104000Rows09984_10240 :=
  screenA104000Block09984_10112.append screenA104000Block10112_10240

def screenA104000Rows09728_10240 : List CellEndpoint := screenA104000Rows09728_09984++screenA104000Rows09984_10240
theorem screenA104000Block09728_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09728 screenA104000Boundary10240 screenA104000Rows09728_10240 :=
  screenA104000Block09728_09984.append screenA104000Block09984_10240

end V8.RealModel.ScreenGrid
