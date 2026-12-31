import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows09216_09248 : List CellEndpoint := [
  ⟨3615238,3891354⟩,
  ⟨3615181,3891302⟩,
  ⟨3615124,3891249⟩,
  ⟨3615068,3891196⟩,
  ⟨3615011,3891144⟩,
  ⟨3614954,3891091⟩,
  ⟨3614897,3891038⟩,
  ⟨3614841,3890986⟩,
  ⟨3614784,3890933⟩,
  ⟨3614727,3890881⟩,
  ⟨3614671,3890828⟩,
  ⟨3614614,3890775⟩,
  ⟨3614557,3890723⟩,
  ⟨3614501,3890670⟩,
  ⟨3614444,3890618⟩,
  ⟨3614387,3890565⟩,
  ⟨3614331,3890512⟩,
  ⟨3614274,3890460⟩,
  ⟨3614217,3890407⟩,
  ⟨3614161,3890355⟩,
  ⟨3614104,3890302⟩,
  ⟨3614048,3890250⟩,
  ⟨3613991,3890197⟩,
  ⟨3613934,3890145⟩,
  ⟨3613878,3890092⟩,
  ⟨3613821,3890040⟩,
  ⟨3613765,3889987⟩,
  ⟨3613708,3889935⟩,
  ⟨3613651,3889882⟩,
  ⟨3613595,3889830⟩,
  ⟨3613538,3889777⟩,
  ⟨3613482,3889725⟩
]

theorem screenA294200Block09216_09248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary09248 screenA294200Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9216 screenA294200Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09248_09280 : List CellEndpoint := [
  ⟨3613425,3889672⟩,
  ⟨3613369,3889620⟩,
  ⟨3613312,3889567⟩,
  ⟨3613255,3889515⟩,
  ⟨3613199,3889462⟩,
  ⟨3613142,3889410⟩,
  ⟨3613086,3889357⟩,
  ⟨3613029,3889305⟩,
  ⟨3612973,3889252⟩,
  ⟨3612916,3889200⟩,
  ⟨3612860,3889148⟩,
  ⟨3612803,3889095⟩,
  ⟨3612747,3889043⟩,
  ⟨3612690,3888990⟩,
  ⟨3612634,3888938⟩,
  ⟨3612577,3888885⟩,
  ⟨3612521,3888833⟩,
  ⟨3612464,3888781⟩,
  ⟨3612408,3888728⟩,
  ⟨3612351,3888676⟩,
  ⟨3612295,3888623⟩,
  ⟨3612238,3888571⟩,
  ⟨3612182,3888519⟩,
  ⟨3612125,3888466⟩,
  ⟨3612069,3888414⟩,
  ⟨3612013,3888362⟩,
  ⟨3611956,3888309⟩,
  ⟨3611900,3888257⟩,
  ⟨3611843,3888205⟩,
  ⟨3611787,3888152⟩,
  ⟨3611730,3888100⟩,
  ⟨3611674,3888048⟩
]

theorem screenA294200Block09248_09280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09248 screenA294200Boundary09280 screenA294200Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9248 screenA294200Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09280_09312 : List CellEndpoint := [
  ⟨3611618,3887995⟩,
  ⟨3611561,3887943⟩,
  ⟨3611505,3887891⟩,
  ⟨3611448,3887838⟩,
  ⟨3611392,3887786⟩,
  ⟨3611336,3887734⟩,
  ⟨3611279,3887681⟩,
  ⟨3611223,3887629⟩,
  ⟨3611167,3887577⟩,
  ⟨3611110,3887524⟩,
  ⟨3611054,3887472⟩,
  ⟨3610997,3887420⟩,
  ⟨3610941,3887368⟩,
  ⟨3610885,3887315⟩,
  ⟨3610828,3887263⟩,
  ⟨3610772,3887211⟩,
  ⟨3610716,3887159⟩,
  ⟨3610659,3887106⟩,
  ⟨3610603,3887054⟩,
  ⟨3610547,3887002⟩,
  ⟨3610491,3886950⟩,
  ⟨3610434,3886897⟩,
  ⟨3610378,3886845⟩,
  ⟨3610322,3886793⟩,
  ⟨3610265,3886741⟩,
  ⟨3610209,3886689⟩,
  ⟨3610153,3886636⟩,
  ⟨3610097,3886584⟩,
  ⟨3610040,3886532⟩,
  ⟨3609984,3886480⟩,
  ⟨3609928,3886428⟩,
  ⟨3609872,3886376⟩
]

theorem screenA294200Block09280_09312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09280 screenA294200Boundary09312 screenA294200Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9280 screenA294200Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09312_09344 : List CellEndpoint := [
  ⟨3609815,3886323⟩,
  ⟨3609759,3886271⟩,
  ⟨3609703,3886219⟩,
  ⟨3609647,3886167⟩,
  ⟨3609590,3886115⟩,
  ⟨3609534,3886063⟩,
  ⟨3609478,3886010⟩,
  ⟨3609422,3885958⟩,
  ⟨3609366,3885906⟩,
  ⟨3609309,3885854⟩,
  ⟨3609253,3885802⟩,
  ⟨3609197,3885750⟩,
  ⟨3609141,3885698⟩,
  ⟨3609085,3885646⟩,
  ⟨3609028,3885594⟩,
  ⟨3608972,3885541⟩,
  ⟨3608916,3885489⟩,
  ⟨3608860,3885437⟩,
  ⟨3608804,3885385⟩,
  ⟨3608748,3885333⟩,
  ⟨3608691,3885281⟩,
  ⟨3608635,3885229⟩,
  ⟨3608579,3885177⟩,
  ⟨3608523,3885125⟩,
  ⟨3608467,3885073⟩,
  ⟨3608411,3885021⟩,
  ⟨3608355,3884969⟩,
  ⟨3608299,3884917⟩,
  ⟨3608243,3884865⟩,
  ⟨3608186,3884813⟩,
  ⟨3608130,3884761⟩,
  ⟨3608074,3884709⟩
]

theorem screenA294200Block09312_09344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09312 screenA294200Boundary09344 screenA294200Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9312 screenA294200Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09344_09376 : List CellEndpoint := [
  ⟨3608018,3884657⟩,
  ⟨3607962,3884605⟩,
  ⟨3607906,3884553⟩,
  ⟨3607850,3884501⟩,
  ⟨3607794,3884449⟩,
  ⟨3607738,3884397⟩,
  ⟨3607682,3884345⟩,
  ⟨3607626,3884293⟩,
  ⟨3607570,3884241⟩,
  ⟨3607514,3884189⟩,
  ⟨3607458,3884137⟩,
  ⟨3607402,3884085⟩,
  ⟨3607346,3884033⟩,
  ⟨3607290,3883981⟩,
  ⟨3607234,3883929⟩,
  ⟨3607177,3883877⟩,
  ⟨3607121,3883825⟩,
  ⟨3607065,3883773⟩,
  ⟨3607009,3883721⟩,
  ⟨3606953,3883669⟩,
  ⟨3606898,3883618⟩,
  ⟨3606842,3883566⟩,
  ⟨3606786,3883514⟩,
  ⟨3606730,3883462⟩,
  ⟨3606674,3883410⟩,
  ⟨3606618,3883358⟩,
  ⟨3606562,3883306⟩,
  ⟨3606506,3883254⟩,
  ⟨3606450,3883202⟩,
  ⟨3606394,3883151⟩,
  ⟨3606338,3883099⟩,
  ⟨3606282,3883047⟩
]

theorem screenA294200Block09344_09376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09344 screenA294200Boundary09376 screenA294200Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9344 screenA294200Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09376_09408 : List CellEndpoint := [
  ⟨3606226,3882995⟩,
  ⟨3606170,3882943⟩,
  ⟨3606114,3882891⟩,
  ⟨3606058,3882840⟩,
  ⟨3606002,3882788⟩,
  ⟨3605946,3882736⟩,
  ⟨3605891,3882684⟩,
  ⟨3605835,3882632⟩,
  ⟨3605779,3882580⟩,
  ⟨3605723,3882529⟩,
  ⟨3605667,3882477⟩,
  ⟨3605611,3882425⟩,
  ⟨3605555,3882373⟩,
  ⟨3605499,3882321⟩,
  ⟨3605444,3882270⟩,
  ⟨3605388,3882218⟩,
  ⟨3605332,3882166⟩,
  ⟨3605276,3882114⟩,
  ⟨3605220,3882063⟩,
  ⟨3605164,3882011⟩,
  ⟨3605109,3881959⟩,
  ⟨3605053,3881907⟩,
  ⟨3604997,3881856⟩,
  ⟨3604941,3881804⟩,
  ⟨3604885,3881752⟩,
  ⟨3604829,3881700⟩,
  ⟨3604774,3881649⟩,
  ⟨3604718,3881597⟩,
  ⟨3604662,3881545⟩,
  ⟨3604606,3881494⟩,
  ⟨3604550,3881442⟩,
  ⟨3604495,3881390⟩
]

theorem screenA294200Block09376_09408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09376 screenA294200Boundary09408 screenA294200Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9376 screenA294200Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09408_09440 : List CellEndpoint := [
  ⟨3604439,3881338⟩,
  ⟨3604383,3881287⟩,
  ⟨3604327,3881235⟩,
  ⟨3604272,3881183⟩,
  ⟨3604216,3881132⟩,
  ⟨3604160,3881080⟩,
  ⟨3604104,3881028⟩,
  ⟨3604049,3880977⟩,
  ⟨3603993,3880925⟩,
  ⟨3603937,3880873⟩,
  ⟨3603881,3880822⟩,
  ⟨3603826,3880770⟩,
  ⟨3603770,3880718⟩,
  ⟨3603714,3880667⟩,
  ⟨3603659,3880615⟩,
  ⟨3603603,3880564⟩,
  ⟨3603547,3880512⟩,
  ⟨3603492,3880460⟩,
  ⟨3603436,3880409⟩,
  ⟨3603380,3880357⟩,
  ⟨3603325,3880306⟩,
  ⟨3603269,3880254⟩,
  ⟨3603213,3880202⟩,
  ⟨3603158,3880151⟩,
  ⟨3603102,3880099⟩,
  ⟨3603046,3880048⟩,
  ⟨3602991,3879996⟩,
  ⟨3602935,3879945⟩,
  ⟨3602879,3879893⟩,
  ⟨3602824,3879841⟩,
  ⟨3602768,3879790⟩,
  ⟨3602713,3879738⟩
]

theorem screenA294200Block09408_09440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09408 screenA294200Boundary09440 screenA294200Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9408 screenA294200Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09440_09472 : List CellEndpoint := [
  ⟨3602657,3879687⟩,
  ⟨3602601,3879635⟩,
  ⟨3602546,3879584⟩,
  ⟨3602490,3879532⟩,
  ⟨3602435,3879481⟩,
  ⟨3602379,3879429⟩,
  ⟨3602323,3879378⟩,
  ⟨3602268,3879326⟩,
  ⟨3602212,3879275⟩,
  ⟨3602157,3879223⟩,
  ⟨3602101,3879172⟩,
  ⟨3602046,3879120⟩,
  ⟨3601990,3879069⟩,
  ⟨3601934,3879017⟩,
  ⟨3601879,3878966⟩,
  ⟨3601823,3878914⟩,
  ⟨3601768,3878863⟩,
  ⟨3601712,3878811⟩,
  ⟨3601657,3878760⟩,
  ⟨3601601,3878709⟩,
  ⟨3601546,3878657⟩,
  ⟨3601490,3878606⟩,
  ⟨3601435,3878554⟩,
  ⟨3601379,3878503⟩,
  ⟨3601324,3878451⟩,
  ⟨3601268,3878400⟩,
  ⟨3601213,3878349⟩,
  ⟨3601157,3878297⟩,
  ⟨3601102,3878246⟩,
  ⟨3601046,3878194⟩,
  ⟨3600991,3878143⟩,
  ⟨3600935,3878092⟩
]

theorem screenA294200Block09440_09472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09440 screenA294200Boundary09472 screenA294200Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9440 screenA294200Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09472_09504 : List CellEndpoint := [
  ⟨3600880,3878040⟩,
  ⟨3600824,3877989⟩,
  ⟨3600769,3877937⟩,
  ⟨3600714,3877886⟩,
  ⟨3600658,3877835⟩,
  ⟨3600603,3877783⟩,
  ⟨3600547,3877732⟩,
  ⟨3600492,3877681⟩,
  ⟨3600436,3877629⟩,
  ⟨3600381,3877578⟩,
  ⟨3600326,3877527⟩,
  ⟨3600270,3877475⟩,
  ⟨3600215,3877424⟩,
  ⟨3600159,3877373⟩,
  ⟨3600104,3877321⟩,
  ⟨3600049,3877270⟩,
  ⟨3599993,3877219⟩,
  ⟨3599938,3877167⟩,
  ⟨3599882,3877116⟩,
  ⟨3599827,3877065⟩,
  ⟨3599772,3877013⟩,
  ⟨3599716,3876962⟩,
  ⟨3599661,3876911⟩,
  ⟨3599606,3876860⟩,
  ⟨3599550,3876808⟩,
  ⟨3599495,3876757⟩,
  ⟨3599440,3876706⟩,
  ⟨3599384,3876655⟩,
  ⟨3599329,3876603⟩,
  ⟨3599274,3876552⟩,
  ⟨3599218,3876501⟩,
  ⟨3599163,3876450⟩
]

theorem screenA294200Block09472_09504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09472 screenA294200Boundary09504 screenA294200Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9472 screenA294200Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09504_09536 : List CellEndpoint := [
  ⟨3599108,3876398⟩,
  ⟨3599052,3876347⟩,
  ⟨3598997,3876296⟩,
  ⟨3598942,3876245⟩,
  ⟨3598887,3876194⟩,
  ⟨3598831,3876142⟩,
  ⟨3598776,3876091⟩,
  ⟨3598721,3876040⟩,
  ⟨3598665,3875989⟩,
  ⟨3598610,3875938⟩,
  ⟨3598555,3875886⟩,
  ⟨3598500,3875835⟩,
  ⟨3598444,3875784⟩,
  ⟨3598389,3875733⟩,
  ⟨3598334,3875682⟩,
  ⟨3598279,3875631⟩,
  ⟨3598224,3875579⟩,
  ⟨3598168,3875528⟩,
  ⟨3598113,3875477⟩,
  ⟨3598058,3875426⟩,
  ⟨3598003,3875375⟩,
  ⟨3597947,3875324⟩,
  ⟨3597892,3875273⟩,
  ⟨3597837,3875221⟩,
  ⟨3597782,3875170⟩,
  ⟨3597727,3875119⟩,
  ⟨3597671,3875068⟩,
  ⟨3597616,3875017⟩,
  ⟨3597561,3874966⟩,
  ⟨3597506,3874915⟩,
  ⟨3597451,3874864⟩,
  ⟨3597396,3874813⟩
]

theorem screenA294200Block09504_09536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09504 screenA294200Boundary09536 screenA294200Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9504 screenA294200Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09536_09568 : List CellEndpoint := [
  ⟨3597340,3874762⟩,
  ⟨3597285,3874711⟩,
  ⟨3597230,3874659⟩,
  ⟨3597175,3874608⟩,
  ⟨3597120,3874557⟩,
  ⟨3597065,3874506⟩,
  ⟨3597010,3874455⟩,
  ⟨3596955,3874404⟩,
  ⟨3596899,3874353⟩,
  ⟨3596844,3874302⟩,
  ⟨3596789,3874251⟩,
  ⟨3596734,3874200⟩,
  ⟨3596679,3874149⟩,
  ⟨3596624,3874098⟩,
  ⟨3596569,3874047⟩,
  ⟨3596514,3873996⟩,
  ⟨3596459,3873945⟩,
  ⟨3596404,3873894⟩,
  ⟨3596349,3873843⟩,
  ⟨3596293,3873792⟩,
  ⟨3596238,3873741⟩,
  ⟨3596183,3873690⟩,
  ⟨3596128,3873639⟩,
  ⟨3596073,3873588⟩,
  ⟨3596018,3873537⟩,
  ⟨3595963,3873486⟩,
  ⟨3595908,3873435⟩,
  ⟨3595853,3873384⟩,
  ⟨3595798,3873333⟩,
  ⟨3595743,3873282⟩,
  ⟨3595688,3873231⟩,
  ⟨3595633,3873181⟩
]

theorem screenA294200Block09536_09568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09536 screenA294200Boundary09568 screenA294200Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9536 screenA294200Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09568_09600 : List CellEndpoint := [
  ⟨3595578,3873130⟩,
  ⟨3595523,3873079⟩,
  ⟨3595468,3873028⟩,
  ⟨3595413,3872977⟩,
  ⟨3595358,3872926⟩,
  ⟨3595303,3872875⟩,
  ⟨3595248,3872824⟩,
  ⟨3595193,3872773⟩,
  ⟨3595138,3872722⟩,
  ⟨3595083,3872672⟩,
  ⟨3595028,3872621⟩,
  ⟨3594973,3872570⟩,
  ⟨3594919,3872519⟩,
  ⟨3594864,3872468⟩,
  ⟨3594809,3872417⟩,
  ⟨3594754,3872366⟩,
  ⟨3594699,3872315⟩,
  ⟨3594644,3872265⟩,
  ⟨3594589,3872214⟩,
  ⟨3594534,3872163⟩,
  ⟨3594479,3872112⟩,
  ⟨3594424,3872061⟩,
  ⟨3594369,3872010⟩,
  ⟨3594314,3871960⟩,
  ⟨3594260,3871909⟩,
  ⟨3594205,3871858⟩,
  ⟨3594150,3871807⟩,
  ⟨3594095,3871756⟩,
  ⟨3594040,3871706⟩,
  ⟨3593985,3871655⟩,
  ⟨3593930,3871604⟩,
  ⟨3593875,3871553⟩
]

theorem screenA294200Block09568_09600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09568 screenA294200Boundary09600 screenA294200Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9568 screenA294200Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09600_09632 : List CellEndpoint := [
  ⟨3593821,3871502⟩,
  ⟨3593766,3871452⟩,
  ⟨3593711,3871401⟩,
  ⟨3593656,3871350⟩,
  ⟨3593601,3871299⟩,
  ⟨3593546,3871249⟩,
  ⟨3593492,3871198⟩,
  ⟨3593437,3871147⟩,
  ⟨3593382,3871096⟩,
  ⟨3593327,3871046⟩,
  ⟨3593272,3870995⟩,
  ⟨3593218,3870944⟩,
  ⟨3593163,3870894⟩,
  ⟨3593108,3870843⟩,
  ⟨3593053,3870792⟩,
  ⟨3592998,3870741⟩,
  ⟨3592944,3870691⟩,
  ⟨3592889,3870640⟩,
  ⟨3592834,3870589⟩,
  ⟨3592779,3870539⟩,
  ⟨3592725,3870488⟩,
  ⟨3592670,3870437⟩,
  ⟨3592615,3870387⟩,
  ⟨3592560,3870336⟩,
  ⟨3592506,3870285⟩,
  ⟨3592451,3870235⟩,
  ⟨3592396,3870184⟩,
  ⟨3592341,3870133⟩,
  ⟨3592287,3870083⟩,
  ⟨3592232,3870032⟩,
  ⟨3592177,3869981⟩,
  ⟨3592123,3869931⟩
]

theorem screenA294200Block09600_09632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09600 screenA294200Boundary09632 screenA294200Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9600 screenA294200Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09632_09664 : List CellEndpoint := [
  ⟨3592068,3869880⟩,
  ⟨3592013,3869830⟩,
  ⟨3591959,3869779⟩,
  ⟨3591904,3869728⟩,
  ⟨3591849,3869678⟩,
  ⟨3591794,3869627⟩,
  ⟨3591740,3869577⟩,
  ⟨3591685,3869526⟩,
  ⟨3591630,3869475⟩,
  ⟨3591576,3869425⟩,
  ⟨3591521,3869374⟩,
  ⟨3591467,3869324⟩,
  ⟨3591412,3869273⟩,
  ⟨3591357,3869222⟩,
  ⟨3591303,3869172⟩,
  ⟨3591248,3869121⟩,
  ⟨3591193,3869071⟩,
  ⟨3591139,3869020⟩,
  ⟨3591084,3868970⟩,
  ⟨3591029,3868919⟩,
  ⟨3590975,3868869⟩,
  ⟨3590920,3868818⟩,
  ⟨3590866,3868768⟩,
  ⟨3590811,3868717⟩,
  ⟨3590757,3868667⟩,
  ⟨3590702,3868616⟩,
  ⟨3590647,3868566⟩,
  ⟨3590593,3868515⟩,
  ⟨3590538,3868465⟩,
  ⟨3590484,3868414⟩,
  ⟨3590429,3868364⟩,
  ⟨3590375,3868313⟩
]

theorem screenA294200Block09632_09664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09632 screenA294200Boundary09664 screenA294200Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9632 screenA294200Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09664_09696 : List CellEndpoint := [
  ⟨3590320,3868263⟩,
  ⟨3590265,3868212⟩,
  ⟨3590211,3868162⟩,
  ⟨3590156,3868111⟩,
  ⟨3590102,3868061⟩,
  ⟨3590047,3868010⟩,
  ⟨3589993,3867960⟩,
  ⟨3589938,3867909⟩,
  ⟨3589884,3867859⟩,
  ⟨3589829,3867809⟩,
  ⟨3589775,3867758⟩,
  ⟨3589720,3867708⟩,
  ⟨3589666,3867657⟩,
  ⟨3589611,3867607⟩,
  ⟨3589557,3867556⟩,
  ⟨3589502,3867506⟩,
  ⟨3589448,3867456⟩,
  ⟨3589393,3867405⟩,
  ⟨3589339,3867355⟩,
  ⟨3589284,3867304⟩,
  ⟨3589230,3867254⟩,
  ⟨3589175,3867204⟩,
  ⟨3589121,3867153⟩,
  ⟨3589067,3867103⟩,
  ⟨3589012,3867053⟩,
  ⟨3588958,3867002⟩,
  ⟨3588903,3866952⟩,
  ⟨3588849,3866901⟩,
  ⟨3588794,3866851⟩,
  ⟨3588740,3866801⟩,
  ⟨3588686,3866750⟩,
  ⟨3588631,3866700⟩
]

theorem screenA294200Block09664_09696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09664 screenA294200Boundary09696 screenA294200Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9664 screenA294200Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09696_09728 : List CellEndpoint := [
  ⟨3588577,3866650⟩,
  ⟨3588522,3866599⟩,
  ⟨3588468,3866549⟩,
  ⟨3588414,3866499⟩,
  ⟨3588359,3866449⟩,
  ⟨3588305,3866398⟩,
  ⟨3588250,3866348⟩,
  ⟨3588196,3866298⟩,
  ⟨3588142,3866247⟩,
  ⟨3588087,3866197⟩,
  ⟨3588033,3866147⟩,
  ⟨3587979,3866096⟩,
  ⟨3587924,3866046⟩,
  ⟨3587870,3865996⟩,
  ⟨3587816,3865946⟩,
  ⟨3587761,3865895⟩,
  ⟨3587707,3865845⟩,
  ⟨3587653,3865795⟩,
  ⟨3587598,3865745⟩,
  ⟨3587544,3865694⟩,
  ⟨3587490,3865644⟩,
  ⟨3587435,3865594⟩,
  ⟨3587381,3865544⟩,
  ⟨3587327,3865493⟩,
  ⟨3587272,3865443⟩,
  ⟨3587218,3865393⟩,
  ⟨3587164,3865343⟩,
  ⟨3587110,3865293⟩,
  ⟨3587055,3865242⟩,
  ⟨3587001,3865192⟩,
  ⟨3586947,3865142⟩,
  ⟨3586892,3865092⟩
]

theorem screenA294200Block09696_09728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09696 screenA294200Boundary09728 screenA294200Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9696 screenA294200Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09216_09280 : List CellEndpoint := screenA294200Rows09216_09248++screenA294200Rows09248_09280
theorem screenA294200Block09216_09280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary09280 screenA294200Rows09216_09280 :=
  screenA294200Block09216_09248.append screenA294200Block09248_09280

def screenA294200Rows09280_09344 : List CellEndpoint := screenA294200Rows09280_09312++screenA294200Rows09312_09344
theorem screenA294200Block09280_09344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09280 screenA294200Boundary09344 screenA294200Rows09280_09344 :=
  screenA294200Block09280_09312.append screenA294200Block09312_09344

def screenA294200Rows09216_09344 : List CellEndpoint := screenA294200Rows09216_09280++screenA294200Rows09280_09344
theorem screenA294200Block09216_09344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary09344 screenA294200Rows09216_09344 :=
  screenA294200Block09216_09280.append screenA294200Block09280_09344

def screenA294200Rows09344_09408 : List CellEndpoint := screenA294200Rows09344_09376++screenA294200Rows09376_09408
theorem screenA294200Block09344_09408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09344 screenA294200Boundary09408 screenA294200Rows09344_09408 :=
  screenA294200Block09344_09376.append screenA294200Block09376_09408

def screenA294200Rows09408_09472 : List CellEndpoint := screenA294200Rows09408_09440++screenA294200Rows09440_09472
theorem screenA294200Block09408_09472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09408 screenA294200Boundary09472 screenA294200Rows09408_09472 :=
  screenA294200Block09408_09440.append screenA294200Block09440_09472

def screenA294200Rows09344_09472 : List CellEndpoint := screenA294200Rows09344_09408++screenA294200Rows09408_09472
theorem screenA294200Block09344_09472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09344 screenA294200Boundary09472 screenA294200Rows09344_09472 :=
  screenA294200Block09344_09408.append screenA294200Block09408_09472

def screenA294200Rows09216_09472 : List CellEndpoint := screenA294200Rows09216_09344++screenA294200Rows09344_09472
theorem screenA294200Block09216_09472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary09472 screenA294200Rows09216_09472 :=
  screenA294200Block09216_09344.append screenA294200Block09344_09472

def screenA294200Rows09472_09536 : List CellEndpoint := screenA294200Rows09472_09504++screenA294200Rows09504_09536
theorem screenA294200Block09472_09536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09472 screenA294200Boundary09536 screenA294200Rows09472_09536 :=
  screenA294200Block09472_09504.append screenA294200Block09504_09536

def screenA294200Rows09536_09600 : List CellEndpoint := screenA294200Rows09536_09568++screenA294200Rows09568_09600
theorem screenA294200Block09536_09600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09536 screenA294200Boundary09600 screenA294200Rows09536_09600 :=
  screenA294200Block09536_09568.append screenA294200Block09568_09600

def screenA294200Rows09472_09600 : List CellEndpoint := screenA294200Rows09472_09536++screenA294200Rows09536_09600
theorem screenA294200Block09472_09600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09472 screenA294200Boundary09600 screenA294200Rows09472_09600 :=
  screenA294200Block09472_09536.append screenA294200Block09536_09600

def screenA294200Rows09600_09664 : List CellEndpoint := screenA294200Rows09600_09632++screenA294200Rows09632_09664
theorem screenA294200Block09600_09664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09600 screenA294200Boundary09664 screenA294200Rows09600_09664 :=
  screenA294200Block09600_09632.append screenA294200Block09632_09664

def screenA294200Rows09664_09728 : List CellEndpoint := screenA294200Rows09664_09696++screenA294200Rows09696_09728
theorem screenA294200Block09664_09728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09664 screenA294200Boundary09728 screenA294200Rows09664_09728 :=
  screenA294200Block09664_09696.append screenA294200Block09696_09728

def screenA294200Rows09600_09728 : List CellEndpoint := screenA294200Rows09600_09664++screenA294200Rows09664_09728
theorem screenA294200Block09600_09728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09600 screenA294200Boundary09728 screenA294200Rows09600_09728 :=
  screenA294200Block09600_09664.append screenA294200Block09664_09728

def screenA294200Rows09472_09728 : List CellEndpoint := screenA294200Rows09472_09600++screenA294200Rows09600_09728
theorem screenA294200Block09472_09728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09472 screenA294200Boundary09728 screenA294200Rows09472_09728 :=
  screenA294200Block09472_09600.append screenA294200Block09600_09728

def screenA294200Rows09216_09728 : List CellEndpoint := screenA294200Rows09216_09472++screenA294200Rows09472_09728
theorem screenA294200Block09216_09728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary09728 screenA294200Rows09216_09728 :=
  screenA294200Block09216_09472.append screenA294200Block09472_09728

end V8.RealModel.ScreenGrid
