import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows11264_11296 : List CellEndpoint := [
  ⟨3311609,3612636⟩,
  ⟨3311558,3612590⟩,
  ⟨3311507,3612544⟩,
  ⟨3311455,3612498⟩,
  ⟨3311404,3612452⟩,
  ⟨3311353,3612406⟩,
  ⟨3311301,3612360⟩,
  ⟨3311250,3612314⟩,
  ⟨3311198,3612268⟩,
  ⟨3311147,3612222⟩,
  ⟨3311096,3612176⟩,
  ⟨3311044,3612130⟩,
  ⟨3310993,3612084⟩,
  ⟨3310942,3612038⟩,
  ⟨3310890,3611992⟩,
  ⟨3310839,3611946⟩,
  ⟨3310787,3611900⟩,
  ⟨3310736,3611854⟩,
  ⟨3310685,3611808⟩,
  ⟨3310633,3611763⟩,
  ⟨3310582,3611717⟩,
  ⟨3310531,3611671⟩,
  ⟨3310479,3611625⟩,
  ⟨3310428,3611579⟩,
  ⟨3310377,3611533⟩,
  ⟨3310325,3611487⟩,
  ⟨3310274,3611441⟩,
  ⟨3310223,3611395⟩,
  ⟨3310171,3611349⟩,
  ⟨3310120,3611303⟩,
  ⟨3310069,3611257⟩,
  ⟨3310018,3611211⟩
]

theorem screenA148300Block11264_11296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary11296 screenA148300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11264 screenA148300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11296_11328 : List CellEndpoint := [
  ⟨3309966,3611165⟩,
  ⟨3309915,3611119⟩,
  ⟨3309864,3611074⟩,
  ⟨3309812,3611028⟩,
  ⟨3309761,3610982⟩,
  ⟨3309710,3610936⟩,
  ⟨3309659,3610890⟩,
  ⟨3309607,3610844⟩,
  ⟨3309556,3610798⟩,
  ⟨3309505,3610752⟩,
  ⟨3309453,3610706⟩,
  ⟨3309402,3610661⟩,
  ⟨3309351,3610615⟩,
  ⟨3309300,3610569⟩,
  ⟨3309248,3610523⟩,
  ⟨3309197,3610477⟩,
  ⟨3309146,3610431⟩,
  ⟨3309095,3610385⟩,
  ⟨3309044,3610340⟩,
  ⟨3308992,3610294⟩,
  ⟨3308941,3610248⟩,
  ⟨3308890,3610202⟩,
  ⟨3308839,3610156⟩,
  ⟨3308787,3610110⟩,
  ⟨3308736,3610065⟩,
  ⟨3308685,3610019⟩,
  ⟨3308634,3609973⟩,
  ⟨3308583,3609927⟩,
  ⟨3308531,3609881⟩,
  ⟨3308480,3609835⟩,
  ⟨3308429,3609790⟩,
  ⟨3308378,3609744⟩
]

theorem screenA148300Block11296_11328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11296 screenA148300Boundary11328 screenA148300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11296 screenA148300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11328_11360 : List CellEndpoint := [
  ⟨3308327,3609698⟩,
  ⟨3308275,3609652⟩,
  ⟨3308224,3609606⟩,
  ⟨3308173,3609561⟩,
  ⟨3308122,3609515⟩,
  ⟨3308071,3609469⟩,
  ⟨3308020,3609423⟩,
  ⟨3307968,3609377⟩,
  ⟨3307917,3609332⟩,
  ⟨3307866,3609286⟩,
  ⟨3307815,3609240⟩,
  ⟨3307764,3609194⟩,
  ⟨3307713,3609149⟩,
  ⟨3307662,3609103⟩,
  ⟨3307610,3609057⟩,
  ⟨3307559,3609011⟩,
  ⟨3307508,3608966⟩,
  ⟨3307457,3608920⟩,
  ⟨3307406,3608874⟩,
  ⟨3307355,3608828⟩,
  ⟨3307304,3608783⟩,
  ⟨3307253,3608737⟩,
  ⟨3307202,3608691⟩,
  ⟨3307150,3608646⟩,
  ⟨3307099,3608600⟩,
  ⟨3307048,3608554⟩,
  ⟨3306997,3608508⟩,
  ⟨3306946,3608463⟩,
  ⟨3306895,3608417⟩,
  ⟨3306844,3608371⟩,
  ⟨3306793,3608326⟩,
  ⟨3306742,3608280⟩
]

theorem screenA148300Block11328_11360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11328 screenA148300Boundary11360 screenA148300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11328 screenA148300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11360_11392 : List CellEndpoint := [
  ⟨3306691,3608234⟩,
  ⟨3306640,3608189⟩,
  ⟨3306589,3608143⟩,
  ⟨3306538,3608097⟩,
  ⟨3306487,3608052⟩,
  ⟨3306435,3608006⟩,
  ⟨3306384,3607960⟩,
  ⟨3306333,3607915⟩,
  ⟨3306282,3607869⟩,
  ⟨3306231,3607823⟩,
  ⟨3306180,3607778⟩,
  ⟨3306129,3607732⟩,
  ⟨3306078,3607686⟩,
  ⟨3306027,3607641⟩,
  ⟨3305976,3607595⟩,
  ⟨3305925,3607549⟩,
  ⟨3305874,3607504⟩,
  ⟨3305823,3607458⟩,
  ⟨3305772,3607412⟩,
  ⟨3305721,3607367⟩,
  ⟨3305670,3607321⟩,
  ⟨3305619,3607276⟩,
  ⟨3305568,3607230⟩,
  ⟨3305517,3607184⟩,
  ⟨3305466,3607139⟩,
  ⟨3305415,3607093⟩,
  ⟨3305364,3607048⟩,
  ⟨3305313,3607002⟩,
  ⟨3305262,3606956⟩,
  ⟨3305211,3606911⟩,
  ⟨3305160,3606865⟩,
  ⟨3305109,3606820⟩
]

theorem screenA148300Block11360_11392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11360 screenA148300Boundary11392 screenA148300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11360 screenA148300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11392_11424 : List CellEndpoint := [
  ⟨3305058,3606774⟩,
  ⟨3305007,3606729⟩,
  ⟨3304956,3606683⟩,
  ⟨3304905,3606637⟩,
  ⟨3304855,3606592⟩,
  ⟨3304804,3606546⟩,
  ⟨3304753,3606501⟩,
  ⟨3304702,3606455⟩,
  ⟨3304651,3606410⟩,
  ⟨3304600,3606364⟩,
  ⟨3304549,3606319⟩,
  ⟨3304498,3606273⟩,
  ⟨3304447,3606227⟩,
  ⟨3304396,3606182⟩,
  ⟨3304345,3606136⟩,
  ⟨3304294,3606091⟩,
  ⟨3304243,3606045⟩,
  ⟨3304192,3606000⟩,
  ⟨3304142,3605954⟩,
  ⟨3304091,3605909⟩,
  ⟨3304040,3605863⟩,
  ⟨3303989,3605818⟩,
  ⟨3303938,3605772⟩,
  ⟨3303887,3605727⟩,
  ⟨3303836,3605681⟩,
  ⟨3303785,3605636⟩,
  ⟨3303734,3605590⟩,
  ⟨3303684,3605545⟩,
  ⟨3303633,3605499⟩,
  ⟨3303582,3605454⟩,
  ⟨3303531,3605408⟩,
  ⟨3303480,3605363⟩
]

theorem screenA148300Block11392_11424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11392 screenA148300Boundary11424 screenA148300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11392 screenA148300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11424_11456 : List CellEndpoint := [
  ⟨3303429,3605317⟩,
  ⟨3303378,3605272⟩,
  ⟨3303328,3605227⟩,
  ⟨3303277,3605181⟩,
  ⟨3303226,3605136⟩,
  ⟨3303175,3605090⟩,
  ⟨3303124,3605045⟩,
  ⟨3303073,3604999⟩,
  ⟨3303023,3604954⟩,
  ⟨3302972,3604908⟩,
  ⟨3302921,3604863⟩,
  ⟨3302870,3604818⟩,
  ⟨3302819,3604772⟩,
  ⟨3302768,3604727⟩,
  ⟨3302718,3604681⟩,
  ⟨3302667,3604636⟩,
  ⟨3302616,3604591⟩,
  ⟨3302565,3604545⟩,
  ⟨3302514,3604500⟩,
  ⟨3302464,3604454⟩,
  ⟨3302413,3604409⟩,
  ⟨3302362,3604364⟩,
  ⟨3302311,3604318⟩,
  ⟨3302261,3604273⟩,
  ⟨3302210,3604227⟩,
  ⟨3302159,3604182⟩,
  ⟨3302108,3604137⟩,
  ⟨3302057,3604091⟩,
  ⟨3302007,3604046⟩,
  ⟨3301956,3604001⟩,
  ⟨3301905,3603955⟩,
  ⟨3301854,3603910⟩
]

theorem screenA148300Block11424_11456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11424 screenA148300Boundary11456 screenA148300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11424 screenA148300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11456_11488 : List CellEndpoint := [
  ⟨3301804,3603864⟩,
  ⟨3301753,3603819⟩,
  ⟨3301702,3603774⟩,
  ⟨3301651,3603728⟩,
  ⟨3301601,3603683⟩,
  ⟨3301550,3603638⟩,
  ⟨3301499,3603592⟩,
  ⟨3301449,3603547⟩,
  ⟨3301398,3603502⟩,
  ⟨3301347,3603456⟩,
  ⟨3301296,3603411⟩,
  ⟨3301246,3603366⟩,
  ⟨3301195,3603320⟩,
  ⟨3301144,3603275⟩,
  ⟨3301094,3603230⟩,
  ⟨3301043,3603185⟩,
  ⟨3300992,3603139⟩,
  ⟨3300942,3603094⟩,
  ⟨3300891,3603049⟩,
  ⟨3300840,3603003⟩,
  ⟨3300790,3602958⟩,
  ⟨3300739,3602913⟩,
  ⟨3300688,3602868⟩,
  ⟨3300638,3602822⟩,
  ⟨3300587,3602777⟩,
  ⟨3300536,3602732⟩,
  ⟨3300486,3602686⟩,
  ⟨3300435,3602641⟩,
  ⟨3300384,3602596⟩,
  ⟨3300334,3602551⟩,
  ⟨3300283,3602505⟩,
  ⟨3300232,3602460⟩
]

theorem screenA148300Block11456_11488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11456 screenA148300Boundary11488 screenA148300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11456 screenA148300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11488_11520 : List CellEndpoint := [
  ⟨3300182,3602415⟩,
  ⟨3300131,3602370⟩,
  ⟨3300080,3602324⟩,
  ⟨3300030,3602279⟩,
  ⟨3299979,3602234⟩,
  ⟨3299928,3602189⟩,
  ⟨3299878,3602144⟩,
  ⟨3299827,3602098⟩,
  ⟨3299777,3602053⟩,
  ⟨3299726,3602008⟩,
  ⟨3299675,3601963⟩,
  ⟨3299625,3601917⟩,
  ⟨3299574,3601872⟩,
  ⟨3299524,3601827⟩,
  ⟨3299473,3601782⟩,
  ⟨3299422,3601737⟩,
  ⟨3299372,3601692⟩,
  ⟨3299321,3601646⟩,
  ⟨3299271,3601601⟩,
  ⟨3299220,3601556⟩,
  ⟨3299169,3601511⟩,
  ⟨3299119,3601466⟩,
  ⟨3299068,3601420⟩,
  ⟨3299018,3601375⟩,
  ⟨3298967,3601330⟩,
  ⟨3298917,3601285⟩,
  ⟨3298866,3601240⟩,
  ⟨3298816,3601195⟩,
  ⟨3298765,3601150⟩,
  ⟨3298715,3601104⟩,
  ⟨3298664,3601059⟩,
  ⟨3298613,3601014⟩
]

theorem screenA148300Block11488_11520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11488 screenA148300Boundary11520 screenA148300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11488 screenA148300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11520_11552 : List CellEndpoint := [
  ⟨3298563,3600969⟩,
  ⟨3298512,3600924⟩,
  ⟨3298462,3600879⟩,
  ⟨3298411,3600834⟩,
  ⟨3298361,3600788⟩,
  ⟨3298310,3600743⟩,
  ⟨3298260,3600698⟩,
  ⟨3298209,3600653⟩,
  ⟨3298159,3600608⟩,
  ⟨3298108,3600563⟩,
  ⟨3298058,3600518⟩,
  ⟨3298007,3600473⟩,
  ⟨3297957,3600428⟩,
  ⟨3297906,3600383⟩,
  ⟨3297856,3600337⟩,
  ⟨3297805,3600292⟩,
  ⟨3297755,3600247⟩,
  ⟨3297704,3600202⟩,
  ⟨3297654,3600157⟩,
  ⟨3297603,3600112⟩,
  ⟨3297553,3600067⟩,
  ⟨3297503,3600022⟩,
  ⟨3297452,3599977⟩,
  ⟨3297402,3599932⟩,
  ⟨3297351,3599887⟩,
  ⟨3297301,3599842⟩,
  ⟨3297250,3599797⟩,
  ⟨3297200,3599752⟩,
  ⟨3297149,3599707⟩,
  ⟨3297099,3599662⟩,
  ⟨3297049,3599617⟩,
  ⟨3296998,3599572⟩
]

theorem screenA148300Block11520_11552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11520 screenA148300Boundary11552 screenA148300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11520 screenA148300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11552_11584 : List CellEndpoint := [
  ⟨3296948,3599526⟩,
  ⟨3296897,3599481⟩,
  ⟨3296847,3599436⟩,
  ⟨3296796,3599391⟩,
  ⟨3296746,3599346⟩,
  ⟨3296696,3599301⟩,
  ⟨3296645,3599256⟩,
  ⟨3296595,3599211⟩,
  ⟨3296544,3599166⟩,
  ⟨3296494,3599121⟩,
  ⟨3296444,3599076⟩,
  ⟨3296393,3599031⟩,
  ⟨3296343,3598986⟩,
  ⟨3296292,3598941⟩,
  ⟨3296242,3598896⟩,
  ⟨3296192,3598852⟩,
  ⟨3296141,3598807⟩,
  ⟨3296091,3598762⟩,
  ⟨3296041,3598717⟩,
  ⟨3295990,3598672⟩,
  ⟨3295940,3598627⟩,
  ⟨3295890,3598582⟩,
  ⟨3295839,3598537⟩,
  ⟨3295789,3598492⟩,
  ⟨3295738,3598447⟩,
  ⟨3295688,3598402⟩,
  ⟨3295638,3598357⟩,
  ⟨3295587,3598312⟩,
  ⟨3295537,3598267⟩,
  ⟨3295487,3598222⟩,
  ⟨3295436,3598177⟩,
  ⟨3295386,3598132⟩
]

theorem screenA148300Block11552_11584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11552 screenA148300Boundary11584 screenA148300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11552 screenA148300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11584_11616 : List CellEndpoint := [
  ⟨3295336,3598087⟩,
  ⟨3295285,3598043⟩,
  ⟨3295235,3597998⟩,
  ⟨3295185,3597953⟩,
  ⟨3295135,3597908⟩,
  ⟨3295084,3597863⟩,
  ⟨3295034,3597818⟩,
  ⟨3294984,3597773⟩,
  ⟨3294933,3597728⟩,
  ⟨3294883,3597683⟩,
  ⟨3294833,3597639⟩,
  ⟨3294783,3597594⟩,
  ⟨3294732,3597549⟩,
  ⟨3294682,3597504⟩,
  ⟨3294632,3597459⟩,
  ⟨3294581,3597414⟩,
  ⟨3294531,3597369⟩,
  ⟨3294481,3597324⟩,
  ⟨3294431,3597280⟩,
  ⟨3294380,3597235⟩,
  ⟨3294330,3597190⟩,
  ⟨3294280,3597145⟩,
  ⟨3294230,3597100⟩,
  ⟨3294179,3597055⟩,
  ⟨3294129,3597011⟩,
  ⟨3294079,3596966⟩,
  ⟨3294029,3596921⟩,
  ⟨3293978,3596876⟩,
  ⟨3293928,3596831⟩,
  ⟨3293878,3596786⟩,
  ⟨3293828,3596742⟩,
  ⟨3293777,3596697⟩
]

theorem screenA148300Block11584_11616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11584 screenA148300Boundary11616 screenA148300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11584 screenA148300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11616_11648 : List CellEndpoint := [
  ⟨3293727,3596652⟩,
  ⟨3293677,3596607⟩,
  ⟨3293627,3596562⟩,
  ⟨3293577,3596518⟩,
  ⟨3293526,3596473⟩,
  ⟨3293476,3596428⟩,
  ⟨3293426,3596383⟩,
  ⟨3293376,3596338⟩,
  ⟨3293326,3596294⟩,
  ⟨3293275,3596249⟩,
  ⟨3293225,3596204⟩,
  ⟨3293175,3596159⟩,
  ⟨3293125,3596115⟩,
  ⟨3293075,3596070⟩,
  ⟨3293025,3596025⟩,
  ⟨3292974,3595980⟩,
  ⟨3292924,3595935⟩,
  ⟨3292874,3595891⟩,
  ⟨3292824,3595846⟩,
  ⟨3292774,3595801⟩,
  ⟨3292724,3595756⟩,
  ⟨3292673,3595712⟩,
  ⟨3292623,3595667⟩,
  ⟨3292573,3595622⟩,
  ⟨3292523,3595578⟩,
  ⟨3292473,3595533⟩,
  ⟨3292423,3595488⟩,
  ⟨3292373,3595443⟩,
  ⟨3292323,3595399⟩,
  ⟨3292272,3595354⟩,
  ⟨3292222,3595309⟩,
  ⟨3292172,3595265⟩
]

theorem screenA148300Block11616_11648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11616 screenA148300Boundary11648 screenA148300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11616 screenA148300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11648_11680 : List CellEndpoint := [
  ⟨3292122,3595220⟩,
  ⟨3292072,3595175⟩,
  ⟨3292022,3595130⟩,
  ⟨3291972,3595086⟩,
  ⟨3291922,3595041⟩,
  ⟨3291872,3594996⟩,
  ⟨3291822,3594952⟩,
  ⟨3291771,3594907⟩,
  ⟨3291721,3594862⟩,
  ⟨3291671,3594818⟩,
  ⟨3291621,3594773⟩,
  ⟨3291571,3594728⟩,
  ⟨3291521,3594684⟩,
  ⟨3291471,3594639⟩,
  ⟨3291421,3594594⟩,
  ⟨3291371,3594550⟩,
  ⟨3291321,3594505⟩,
  ⟨3291271,3594460⟩,
  ⟨3291221,3594416⟩,
  ⟨3291171,3594371⟩,
  ⟨3291121,3594327⟩,
  ⟨3291071,3594282⟩,
  ⟨3291021,3594237⟩,
  ⟨3290970,3594193⟩,
  ⟨3290920,3594148⟩,
  ⟨3290870,3594103⟩,
  ⟨3290820,3594059⟩,
  ⟨3290770,3594014⟩,
  ⟨3290720,3593970⟩,
  ⟨3290670,3593925⟩,
  ⟨3290620,3593880⟩,
  ⟨3290570,3593836⟩
]

theorem screenA148300Block11648_11680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11648 screenA148300Boundary11680 screenA148300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11648 screenA148300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11680_11712 : List CellEndpoint := [
  ⟨3290520,3593791⟩,
  ⟨3290470,3593747⟩,
  ⟨3290420,3593702⟩,
  ⟨3290370,3593657⟩,
  ⟨3290320,3593613⟩,
  ⟨3290270,3593568⟩,
  ⟨3290220,3593524⟩,
  ⟨3290170,3593479⟩,
  ⟨3290120,3593435⟩,
  ⟨3290070,3593390⟩,
  ⟨3290020,3593345⟩,
  ⟨3289970,3593301⟩,
  ⟨3289920,3593256⟩,
  ⟨3289870,3593212⟩,
  ⟨3289820,3593167⟩,
  ⟨3289771,3593123⟩,
  ⟨3289721,3593078⟩,
  ⟨3289671,3593034⟩,
  ⟨3289621,3592989⟩,
  ⟨3289571,3592945⟩,
  ⟨3289521,3592900⟩,
  ⟨3289471,3592855⟩,
  ⟨3289421,3592811⟩,
  ⟨3289371,3592766⟩,
  ⟨3289321,3592722⟩,
  ⟨3289271,3592677⟩,
  ⟨3289221,3592633⟩,
  ⟨3289171,3592588⟩,
  ⟨3289121,3592544⟩,
  ⟨3289071,3592499⟩,
  ⟨3289022,3592455⟩,
  ⟨3288972,3592410⟩
]

theorem screenA148300Block11680_11712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11680 screenA148300Boundary11712 screenA148300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11680 screenA148300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11712_11744 : List CellEndpoint := [
  ⟨3288922,3592366⟩,
  ⟨3288872,3592321⟩,
  ⟨3288822,3592277⟩,
  ⟨3288772,3592232⟩,
  ⟨3288722,3592188⟩,
  ⟨3288672,3592144⟩,
  ⟨3288622,3592099⟩,
  ⟨3288572,3592055⟩,
  ⟨3288523,3592010⟩,
  ⟨3288473,3591966⟩,
  ⟨3288423,3591921⟩,
  ⟨3288373,3591877⟩,
  ⟨3288323,3591832⟩,
  ⟨3288273,3591788⟩,
  ⟨3288223,3591743⟩,
  ⟨3288174,3591699⟩,
  ⟨3288124,3591655⟩,
  ⟨3288074,3591610⟩,
  ⟨3288024,3591566⟩,
  ⟨3287974,3591521⟩,
  ⟨3287924,3591477⟩,
  ⟨3287874,3591432⟩,
  ⟨3287825,3591388⟩,
  ⟨3287775,3591344⟩,
  ⟨3287725,3591299⟩,
  ⟨3287675,3591255⟩,
  ⟨3287625,3591210⟩,
  ⟨3287576,3591166⟩,
  ⟨3287526,3591122⟩,
  ⟨3287476,3591077⟩,
  ⟨3287426,3591033⟩,
  ⟨3287376,3590988⟩
]

theorem screenA148300Block11712_11744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11712 screenA148300Boundary11744 screenA148300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11712 screenA148300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11744_11776 : List CellEndpoint := [
  ⟨3287326,3590944⟩,
  ⟨3287277,3590900⟩,
  ⟨3287227,3590855⟩,
  ⟨3287177,3590811⟩,
  ⟨3287127,3590767⟩,
  ⟨3287078,3590722⟩,
  ⟨3287028,3590678⟩,
  ⟨3286978,3590633⟩,
  ⟨3286928,3590589⟩,
  ⟨3286878,3590545⟩,
  ⟨3286829,3590500⟩,
  ⟨3286779,3590456⟩,
  ⟨3286729,3590412⟩,
  ⟨3286679,3590367⟩,
  ⟨3286630,3590323⟩,
  ⟨3286580,3590279⟩,
  ⟨3286530,3590234⟩,
  ⟨3286480,3590190⟩,
  ⟨3286431,3590146⟩,
  ⟨3286381,3590101⟩,
  ⟨3286331,3590057⟩,
  ⟨3286281,3590013⟩,
  ⟨3286232,3589968⟩,
  ⟨3286182,3589924⟩,
  ⟨3286132,3589880⟩,
  ⟨3286083,3589836⟩,
  ⟨3286033,3589791⟩,
  ⟨3285983,3589747⟩,
  ⟨3285933,3589703⟩,
  ⟨3285884,3589658⟩,
  ⟨3285834,3589614⟩,
  ⟨3285784,3589570⟩
]

theorem screenA148300Block11744_11776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11744 screenA148300Boundary11776 screenA148300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11744 screenA148300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11264_11328 : List CellEndpoint := screenA148300Rows11264_11296++screenA148300Rows11296_11328
theorem screenA148300Block11264_11328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary11328 screenA148300Rows11264_11328 :=
  screenA148300Block11264_11296.append screenA148300Block11296_11328

def screenA148300Rows11328_11392 : List CellEndpoint := screenA148300Rows11328_11360++screenA148300Rows11360_11392
theorem screenA148300Block11328_11392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11328 screenA148300Boundary11392 screenA148300Rows11328_11392 :=
  screenA148300Block11328_11360.append screenA148300Block11360_11392

def screenA148300Rows11264_11392 : List CellEndpoint := screenA148300Rows11264_11328++screenA148300Rows11328_11392
theorem screenA148300Block11264_11392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary11392 screenA148300Rows11264_11392 :=
  screenA148300Block11264_11328.append screenA148300Block11328_11392

def screenA148300Rows11392_11456 : List CellEndpoint := screenA148300Rows11392_11424++screenA148300Rows11424_11456
theorem screenA148300Block11392_11456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11392 screenA148300Boundary11456 screenA148300Rows11392_11456 :=
  screenA148300Block11392_11424.append screenA148300Block11424_11456

def screenA148300Rows11456_11520 : List CellEndpoint := screenA148300Rows11456_11488++screenA148300Rows11488_11520
theorem screenA148300Block11456_11520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11456 screenA148300Boundary11520 screenA148300Rows11456_11520 :=
  screenA148300Block11456_11488.append screenA148300Block11488_11520

def screenA148300Rows11392_11520 : List CellEndpoint := screenA148300Rows11392_11456++screenA148300Rows11456_11520
theorem screenA148300Block11392_11520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11392 screenA148300Boundary11520 screenA148300Rows11392_11520 :=
  screenA148300Block11392_11456.append screenA148300Block11456_11520

def screenA148300Rows11264_11520 : List CellEndpoint := screenA148300Rows11264_11392++screenA148300Rows11392_11520
theorem screenA148300Block11264_11520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary11520 screenA148300Rows11264_11520 :=
  screenA148300Block11264_11392.append screenA148300Block11392_11520

def screenA148300Rows11520_11584 : List CellEndpoint := screenA148300Rows11520_11552++screenA148300Rows11552_11584
theorem screenA148300Block11520_11584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11520 screenA148300Boundary11584 screenA148300Rows11520_11584 :=
  screenA148300Block11520_11552.append screenA148300Block11552_11584

def screenA148300Rows11584_11648 : List CellEndpoint := screenA148300Rows11584_11616++screenA148300Rows11616_11648
theorem screenA148300Block11584_11648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11584 screenA148300Boundary11648 screenA148300Rows11584_11648 :=
  screenA148300Block11584_11616.append screenA148300Block11616_11648

def screenA148300Rows11520_11648 : List CellEndpoint := screenA148300Rows11520_11584++screenA148300Rows11584_11648
theorem screenA148300Block11520_11648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11520 screenA148300Boundary11648 screenA148300Rows11520_11648 :=
  screenA148300Block11520_11584.append screenA148300Block11584_11648

def screenA148300Rows11648_11712 : List CellEndpoint := screenA148300Rows11648_11680++screenA148300Rows11680_11712
theorem screenA148300Block11648_11712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11648 screenA148300Boundary11712 screenA148300Rows11648_11712 :=
  screenA148300Block11648_11680.append screenA148300Block11680_11712

def screenA148300Rows11712_11776 : List CellEndpoint := screenA148300Rows11712_11744++screenA148300Rows11744_11776
theorem screenA148300Block11712_11776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11712 screenA148300Boundary11776 screenA148300Rows11712_11776 :=
  screenA148300Block11712_11744.append screenA148300Block11744_11776

def screenA148300Rows11648_11776 : List CellEndpoint := screenA148300Rows11648_11712++screenA148300Rows11712_11776
theorem screenA148300Block11648_11776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11648 screenA148300Boundary11776 screenA148300Rows11648_11776 :=
  screenA148300Block11648_11712.append screenA148300Block11712_11776

def screenA148300Rows11520_11776 : List CellEndpoint := screenA148300Rows11520_11648++screenA148300Rows11648_11776
theorem screenA148300Block11520_11776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11520 screenA148300Boundary11776 screenA148300Rows11520_11776 :=
  screenA148300Block11520_11648.append screenA148300Block11648_11776

def screenA148300Rows11264_11776 : List CellEndpoint := screenA148300Rows11264_11520++screenA148300Rows11520_11776
theorem screenA148300Block11264_11776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary11776 screenA148300Rows11264_11776 :=
  screenA148300Block11264_11520.append screenA148300Block11520_11776

end V8.RealModel.ScreenGrid
