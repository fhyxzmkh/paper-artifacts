import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows09216_09248 : List CellEndpoint := [
  ⟨3315752,3613851⟩,
  ⟨3315690,3613795⟩,
  ⟨3315628,3613739⟩,
  ⟨3315566,3613682⟩,
  ⟨3315504,3613626⟩,
  ⟨3315442,3613570⟩,
  ⟨3315380,3613514⟩,
  ⟨3315319,3613458⟩,
  ⟨3315257,3613401⟩,
  ⟨3315195,3613345⟩,
  ⟨3315133,3613289⟩,
  ⟨3315071,3613233⟩,
  ⟨3315009,3613177⟩,
  ⟨3314948,3613120⟩,
  ⟨3314886,3613064⟩,
  ⟨3314824,3613008⟩,
  ⟨3314762,3612952⟩,
  ⟨3314700,3612896⟩,
  ⟨3314638,3612840⟩,
  ⟨3314577,3612784⟩,
  ⟨3314515,3612727⟩,
  ⟨3314453,3612671⟩,
  ⟨3314391,3612615⟩,
  ⟨3314330,3612559⟩,
  ⟨3314268,3612503⟩,
  ⟨3314206,3612447⟩,
  ⟨3314144,3612391⟩,
  ⟨3314082,3612335⟩,
  ⟨3314021,3612279⟩,
  ⟨3313959,3612222⟩,
  ⟨3313897,3612166⟩,
  ⟨3313835,3612110⟩
]

theorem screenA102700Block09216_09248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09216 screenA102700Boundary09248 screenA102700Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9216 screenA102700Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09248_09280 : List CellEndpoint := [
  ⟨3313774,3612054⟩,
  ⟨3313712,3611998⟩,
  ⟨3313650,3611942⟩,
  ⟨3313589,3611886⟩,
  ⟨3313527,3611830⟩,
  ⟨3313465,3611774⟩,
  ⟨3313403,3611718⟩,
  ⟨3313342,3611662⟩,
  ⟨3313280,3611606⟩,
  ⟨3313218,3611550⟩,
  ⟨3313157,3611494⟩,
  ⟨3313095,3611438⟩,
  ⟨3313033,3611382⟩,
  ⟨3312972,3611326⟩,
  ⟨3312910,3611270⟩,
  ⟨3312848,3611214⟩,
  ⟨3312787,3611158⟩,
  ⟨3312725,3611102⟩,
  ⟨3312663,3611046⟩,
  ⟨3312602,3610990⟩,
  ⟨3312540,3610934⟩,
  ⟨3312479,3610878⟩,
  ⟨3312417,3610822⟩,
  ⟨3312355,3610766⟩,
  ⟨3312294,3610710⟩,
  ⟨3312232,3610654⟩,
  ⟨3312171,3610598⟩,
  ⟨3312109,3610542⟩,
  ⟨3312047,3610486⟩,
  ⟨3311986,3610431⟩,
  ⟨3311924,3610375⟩,
  ⟨3311863,3610319⟩
]

theorem screenA102700Block09248_09280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09248 screenA102700Boundary09280 screenA102700Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9248 screenA102700Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09280_09312 : List CellEndpoint := [
  ⟨3311801,3610263⟩,
  ⟨3311740,3610207⟩,
  ⟨3311678,3610151⟩,
  ⟨3311617,3610095⟩,
  ⟨3311555,3610039⟩,
  ⟨3311493,3609983⟩,
  ⟨3311432,3609928⟩,
  ⟨3311370,3609872⟩,
  ⟨3311309,3609816⟩,
  ⟨3311247,3609760⟩,
  ⟨3311186,3609704⟩,
  ⟨3311124,3609648⟩,
  ⟨3311063,3609592⟩,
  ⟨3311001,3609537⟩,
  ⟨3310940,3609481⟩,
  ⟨3310878,3609425⟩,
  ⟨3310817,3609369⟩,
  ⟨3310755,3609313⟩,
  ⟨3310694,3609257⟩,
  ⟨3310632,3609202⟩,
  ⟨3310571,3609146⟩,
  ⟨3310509,3609090⟩,
  ⟨3310448,3609034⟩,
  ⟨3310387,3608979⟩,
  ⟨3310325,3608923⟩,
  ⟨3310264,3608867⟩,
  ⟨3310202,3608811⟩,
  ⟨3310141,3608755⟩,
  ⟨3310079,3608700⟩,
  ⟨3310018,3608644⟩,
  ⟨3309957,3608588⟩,
  ⟨3309895,3608532⟩
]

theorem screenA102700Block09280_09312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09280 screenA102700Boundary09312 screenA102700Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9280 screenA102700Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09312_09344 : List CellEndpoint := [
  ⟨3309834,3608477⟩,
  ⟨3309772,3608421⟩,
  ⟨3309711,3608365⟩,
  ⟨3309650,3608310⟩,
  ⟨3309588,3608254⟩,
  ⟨3309527,3608198⟩,
  ⟨3309465,3608142⟩,
  ⟨3309404,3608087⟩,
  ⟨3309343,3608031⟩,
  ⟨3309281,3607975⟩,
  ⟨3309220,3607920⟩,
  ⟨3309159,3607864⟩,
  ⟨3309097,3607808⟩,
  ⟨3309036,3607753⟩,
  ⟨3308975,3607697⟩,
  ⟨3308913,3607641⟩,
  ⟨3308852,3607586⟩,
  ⟨3308791,3607530⟩,
  ⟨3308729,3607474⟩,
  ⟨3308668,3607419⟩,
  ⟨3308607,3607363⟩,
  ⟨3308546,3607308⟩,
  ⟨3308484,3607252⟩,
  ⟨3308423,3607196⟩,
  ⟨3308362,3607141⟩,
  ⟨3308300,3607085⟩,
  ⟨3308239,3607030⟩,
  ⟨3308178,3606974⟩,
  ⟨3308117,3606918⟩,
  ⟨3308055,3606863⟩,
  ⟨3307994,3606807⟩,
  ⟨3307933,3606752⟩
]

theorem screenA102700Block09312_09344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09312 screenA102700Boundary09344 screenA102700Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9312 screenA102700Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09344_09376 : List CellEndpoint := [
  ⟨3307872,3606696⟩,
  ⟨3307810,3606640⟩,
  ⟨3307749,3606585⟩,
  ⟨3307688,3606529⟩,
  ⟨3307627,3606474⟩,
  ⟨3307566,3606418⟩,
  ⟨3307504,3606363⟩,
  ⟨3307443,3606307⟩,
  ⟨3307382,3606252⟩,
  ⟨3307321,3606196⟩,
  ⟨3307260,3606141⟩,
  ⟨3307198,3606085⟩,
  ⟨3307137,3606030⟩,
  ⟨3307076,3605974⟩,
  ⟨3307015,3605919⟩,
  ⟨3306954,3605863⟩,
  ⟨3306893,3605808⟩,
  ⟨3306832,3605752⟩,
  ⟨3306770,3605697⟩,
  ⟨3306709,3605641⟩,
  ⟨3306648,3605586⟩,
  ⟨3306587,3605530⟩,
  ⟨3306526,3605475⟩,
  ⟨3306465,3605419⟩,
  ⟨3306404,3605364⟩,
  ⟨3306343,3605309⟩,
  ⟨3306282,3605253⟩,
  ⟨3306220,3605198⟩,
  ⟨3306159,3605142⟩,
  ⟨3306098,3605087⟩,
  ⟨3306037,3605031⟩,
  ⟨3305976,3604976⟩
]

theorem screenA102700Block09344_09376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09344 screenA102700Boundary09376 screenA102700Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9344 screenA102700Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09376_09408 : List CellEndpoint := [
  ⟨3305915,3604921⟩,
  ⟨3305854,3604865⟩,
  ⟨3305793,3604810⟩,
  ⟨3305732,3604754⟩,
  ⟨3305671,3604699⟩,
  ⟨3305610,3604644⟩,
  ⟨3305549,3604588⟩,
  ⟨3305488,3604533⟩,
  ⟨3305427,3604478⟩,
  ⟨3305366,3604422⟩,
  ⟨3305305,3604367⟩,
  ⟨3305244,3604312⟩,
  ⟨3305183,3604256⟩,
  ⟨3305122,3604201⟩,
  ⟨3305061,3604146⟩,
  ⟨3305000,3604090⟩,
  ⟨3304939,3604035⟩,
  ⟨3304878,3603980⟩,
  ⟨3304817,3603924⟩,
  ⟨3304756,3603869⟩,
  ⟨3304695,3603814⟩,
  ⟨3304634,3603758⟩,
  ⟨3304573,3603703⟩,
  ⟨3304512,3603648⟩,
  ⟨3304451,3603593⟩,
  ⟨3304390,3603537⟩,
  ⟨3304329,3603482⟩,
  ⟨3304268,3603427⟩,
  ⟨3304207,3603371⟩,
  ⟨3304146,3603316⟩,
  ⟨3304085,3603261⟩,
  ⟨3304024,3603206⟩
]

theorem screenA102700Block09376_09408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09376 screenA102700Boundary09408 screenA102700Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9376 screenA102700Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09408_09440 : List CellEndpoint := [
  ⟨3303963,3603151⟩,
  ⟨3303902,3603095⟩,
  ⟨3303842,3603040⟩,
  ⟨3303781,3602985⟩,
  ⟨3303720,3602930⟩,
  ⟨3303659,3602874⟩,
  ⟨3303598,3602819⟩,
  ⟨3303537,3602764⟩,
  ⟨3303476,3602709⟩,
  ⟨3303415,3602654⟩,
  ⟨3303355,3602598⟩,
  ⟨3303294,3602543⟩,
  ⟨3303233,3602488⟩,
  ⟨3303172,3602433⟩,
  ⟨3303111,3602378⟩,
  ⟨3303050,3602323⟩,
  ⟨3302989,3602267⟩,
  ⟨3302929,3602212⟩,
  ⟨3302868,3602157⟩,
  ⟨3302807,3602102⟩,
  ⟨3302746,3602047⟩,
  ⟨3302685,3601992⟩,
  ⟨3302625,3601937⟩,
  ⟨3302564,3601881⟩,
  ⟨3302503,3601826⟩,
  ⟨3302442,3601771⟩,
  ⟨3302381,3601716⟩,
  ⟨3302321,3601661⟩,
  ⟨3302260,3601606⟩,
  ⟨3302199,3601551⟩,
  ⟨3302138,3601496⟩,
  ⟨3302078,3601441⟩
]

theorem screenA102700Block09408_09440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09408 screenA102700Boundary09440 screenA102700Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9408 screenA102700Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09440_09472 : List CellEndpoint := [
  ⟨3302017,3601386⟩,
  ⟨3301956,3601331⟩,
  ⟨3301895,3601276⟩,
  ⟨3301835,3601220⟩,
  ⟨3301774,3601165⟩,
  ⟨3301713,3601110⟩,
  ⟨3301652,3601055⟩,
  ⟨3301592,3601000⟩,
  ⟨3301531,3600945⟩,
  ⟨3301470,3600890⟩,
  ⟨3301410,3600835⟩,
  ⟨3301349,3600780⟩,
  ⟨3301288,3600725⟩,
  ⟨3301228,3600670⟩,
  ⟨3301167,3600615⟩,
  ⟨3301106,3600560⟩,
  ⟨3301046,3600505⟩,
  ⟨3300985,3600450⟩,
  ⟨3300924,3600395⟩,
  ⟨3300864,3600340⟩,
  ⟨3300803,3600285⟩,
  ⟨3300742,3600230⟩,
  ⟨3300682,3600175⟩,
  ⟨3300621,3600120⟩,
  ⟨3300560,3600065⟩,
  ⟨3300500,3600010⟩,
  ⟨3300439,3599956⟩,
  ⟨3300378,3599901⟩,
  ⟨3300318,3599846⟩,
  ⟨3300257,3599791⟩,
  ⟨3300197,3599736⟩,
  ⟨3300136,3599681⟩
]

theorem screenA102700Block09440_09472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09440 screenA102700Boundary09472 screenA102700Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9440 screenA102700Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09472_09504 : List CellEndpoint := [
  ⟨3300076,3599626⟩,
  ⟨3300015,3599571⟩,
  ⟨3299954,3599516⟩,
  ⟨3299894,3599461⟩,
  ⟨3299833,3599406⟩,
  ⟨3299773,3599351⟩,
  ⟨3299712,3599297⟩,
  ⟨3299652,3599242⟩,
  ⟨3299591,3599187⟩,
  ⟨3299530,3599132⟩,
  ⟨3299470,3599077⟩,
  ⟨3299409,3599022⟩,
  ⟨3299349,3598967⟩,
  ⟨3299288,3598913⟩,
  ⟨3299228,3598858⟩,
  ⟨3299167,3598803⟩,
  ⟨3299107,3598748⟩,
  ⟨3299046,3598693⟩,
  ⟨3298986,3598638⟩,
  ⟨3298925,3598584⟩,
  ⟨3298865,3598529⟩,
  ⟨3298804,3598474⟩,
  ⟨3298744,3598419⟩,
  ⟨3298683,3598364⟩,
  ⟨3298623,3598310⟩,
  ⟨3298563,3598255⟩,
  ⟨3298502,3598200⟩,
  ⟨3298442,3598145⟩,
  ⟨3298381,3598091⟩,
  ⟨3298321,3598036⟩,
  ⟨3298260,3597981⟩,
  ⟨3298200,3597926⟩
]

theorem screenA102700Block09472_09504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09472 screenA102700Boundary09504 screenA102700Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9472 screenA102700Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09504_09536 : List CellEndpoint := [
  ⟨3298139,3597871⟩,
  ⟨3298079,3597817⟩,
  ⟨3298019,3597762⟩,
  ⟨3297958,3597707⟩,
  ⟨3297898,3597653⟩,
  ⟨3297837,3597598⟩,
  ⟨3297777,3597543⟩,
  ⟨3297717,3597488⟩,
  ⟨3297656,3597434⟩,
  ⟨3297596,3597379⟩,
  ⟨3297535,3597324⟩,
  ⟨3297475,3597270⟩,
  ⟨3297415,3597215⟩,
  ⟨3297354,3597160⟩,
  ⟨3297294,3597106⟩,
  ⟨3297233,3597051⟩,
  ⟨3297173,3596996⟩,
  ⟨3297113,3596941⟩,
  ⟨3297052,3596887⟩,
  ⟨3296992,3596832⟩,
  ⟨3296932,3596778⟩,
  ⟨3296871,3596723⟩,
  ⟨3296811,3596668⟩,
  ⟨3296751,3596614⟩,
  ⟨3296690,3596559⟩,
  ⟨3296630,3596504⟩,
  ⟨3296570,3596450⟩,
  ⟨3296509,3596395⟩,
  ⟨3296449,3596341⟩,
  ⟨3296389,3596286⟩,
  ⟨3296329,3596231⟩,
  ⟨3296268,3596177⟩
]

theorem screenA102700Block09504_09536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09504 screenA102700Boundary09536 screenA102700Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9504 screenA102700Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09536_09568 : List CellEndpoint := [
  ⟨3296208,3596122⟩,
  ⟨3296148,3596068⟩,
  ⟨3296088,3596013⟩,
  ⟨3296027,3595958⟩,
  ⟨3295967,3595904⟩,
  ⟨3295907,3595849⟩,
  ⟨3295847,3595795⟩,
  ⟨3295786,3595740⟩,
  ⟨3295726,3595686⟩,
  ⟨3295666,3595631⟩,
  ⟨3295606,3595577⟩,
  ⟨3295545,3595522⟩,
  ⟨3295485,3595467⟩,
  ⟨3295425,3595413⟩,
  ⟨3295365,3595358⟩,
  ⟨3295305,3595304⟩,
  ⟨3295244,3595249⟩,
  ⟨3295184,3595195⟩,
  ⟨3295124,3595140⟩,
  ⟨3295064,3595086⟩,
  ⟨3295004,3595031⟩,
  ⟨3294943,3594977⟩,
  ⟨3294883,3594922⟩,
  ⟨3294823,3594868⟩,
  ⟨3294763,3594813⟩,
  ⟨3294703,3594759⟩,
  ⟨3294643,3594705⟩,
  ⟨3294582,3594650⟩,
  ⟨3294522,3594596⟩,
  ⟨3294462,3594541⟩,
  ⟨3294402,3594487⟩,
  ⟨3294342,3594432⟩
]

theorem screenA102700Block09536_09568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09536 screenA102700Boundary09568 screenA102700Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9536 screenA102700Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09568_09600 : List CellEndpoint := [
  ⟨3294282,3594378⟩,
  ⟨3294222,3594323⟩,
  ⟨3294162,3594269⟩,
  ⟨3294102,3594215⟩,
  ⟨3294041,3594160⟩,
  ⟨3293981,3594106⟩,
  ⟨3293921,3594051⟩,
  ⟨3293861,3593997⟩,
  ⟨3293801,3593943⟩,
  ⟨3293741,3593888⟩,
  ⟨3293681,3593834⟩,
  ⟨3293621,3593779⟩,
  ⟨3293561,3593725⟩,
  ⟨3293501,3593671⟩,
  ⟨3293441,3593616⟩,
  ⟨3293381,3593562⟩,
  ⟨3293321,3593508⟩,
  ⟨3293261,3593453⟩,
  ⟨3293201,3593399⟩,
  ⟨3293141,3593345⟩,
  ⟨3293081,3593290⟩,
  ⟨3293021,3593236⟩,
  ⟨3292961,3593182⟩,
  ⟨3292901,3593127⟩,
  ⟨3292841,3593073⟩,
  ⟨3292781,3593019⟩,
  ⟨3292721,3592964⟩,
  ⟨3292661,3592910⟩,
  ⟨3292601,3592856⟩,
  ⟨3292541,3592802⟩,
  ⟨3292481,3592747⟩,
  ⟨3292421,3592693⟩
]

theorem screenA102700Block09568_09600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09568 screenA102700Boundary09600 screenA102700Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9568 screenA102700Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09600_09632 : List CellEndpoint := [
  ⟨3292361,3592639⟩,
  ⟨3292301,3592584⟩,
  ⟨3292241,3592530⟩,
  ⟨3292181,3592476⟩,
  ⟨3292121,3592422⟩,
  ⟨3292061,3592367⟩,
  ⟨3292001,3592313⟩,
  ⟨3291941,3592259⟩,
  ⟨3291881,3592205⟩,
  ⟨3291821,3592151⟩,
  ⟨3291762,3592096⟩,
  ⟨3291702,3592042⟩,
  ⟨3291642,3591988⟩,
  ⟨3291582,3591934⟩,
  ⟨3291522,3591879⟩,
  ⟨3291462,3591825⟩,
  ⟨3291402,3591771⟩,
  ⟨3291342,3591717⟩,
  ⟨3291282,3591663⟩,
  ⟨3291223,3591608⟩,
  ⟨3291163,3591554⟩,
  ⟨3291103,3591500⟩,
  ⟨3291043,3591446⟩,
  ⟨3290983,3591392⟩,
  ⟨3290923,3591338⟩,
  ⟨3290863,3591284⟩,
  ⟨3290804,3591229⟩,
  ⟨3290744,3591175⟩,
  ⟨3290684,3591121⟩,
  ⟨3290624,3591067⟩,
  ⟨3290564,3591013⟩,
  ⟨3290504,3590959⟩
]

theorem screenA102700Block09600_09632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09600 screenA102700Boundary09632 screenA102700Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9600 screenA102700Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09632_09664 : List CellEndpoint := [
  ⟨3290445,3590905⟩,
  ⟨3290385,3590851⟩,
  ⟨3290325,3590796⟩,
  ⟨3290265,3590742⟩,
  ⟨3290205,3590688⟩,
  ⟨3290146,3590634⟩,
  ⟨3290086,3590580⟩,
  ⟨3290026,3590526⟩,
  ⟨3289966,3590472⟩,
  ⟨3289906,3590418⟩,
  ⟨3289847,3590364⟩,
  ⟨3289787,3590310⟩,
  ⟨3289727,3590256⟩,
  ⟨3289667,3590202⟩,
  ⟨3289608,3590148⟩,
  ⟨3289548,3590093⟩,
  ⟨3289488,3590039⟩,
  ⟨3289429,3589985⟩,
  ⟨3289369,3589931⟩,
  ⟨3289309,3589877⟩,
  ⟨3289249,3589823⟩,
  ⟨3289190,3589769⟩,
  ⟨3289130,3589715⟩,
  ⟨3289070,3589661⟩,
  ⟨3289011,3589607⟩,
  ⟨3288951,3589553⟩,
  ⟨3288891,3589499⟩,
  ⟨3288832,3589445⟩,
  ⟨3288772,3589391⟩,
  ⟨3288712,3589337⟩,
  ⟨3288653,3589283⟩,
  ⟨3288593,3589229⟩
]

theorem screenA102700Block09632_09664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09632 screenA102700Boundary09664 screenA102700Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9632 screenA102700Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09664_09696 : List CellEndpoint := [
  ⟨3288533,3589176⟩,
  ⟨3288474,3589122⟩,
  ⟨3288414,3589068⟩,
  ⟨3288354,3589014⟩,
  ⟨3288295,3588960⟩,
  ⟨3288235,3588906⟩,
  ⟨3288175,3588852⟩,
  ⟨3288116,3588798⟩,
  ⟨3288056,3588744⟩,
  ⟨3287997,3588690⟩,
  ⟨3287937,3588636⟩,
  ⟨3287877,3588582⟩,
  ⟨3287818,3588528⟩,
  ⟨3287758,3588474⟩,
  ⟨3287699,3588421⟩,
  ⟨3287639,3588367⟩,
  ⟨3287579,3588313⟩,
  ⟨3287520,3588259⟩,
  ⟨3287460,3588205⟩,
  ⟨3287401,3588151⟩,
  ⟨3287341,3588097⟩,
  ⟨3287282,3588044⟩,
  ⟨3287222,3587990⟩,
  ⟨3287163,3587936⟩,
  ⟨3287103,3587882⟩,
  ⟨3287043,3587828⟩,
  ⟨3286984,3587774⟩,
  ⟨3286924,3587720⟩,
  ⟨3286865,3587667⟩,
  ⟨3286805,3587613⟩,
  ⟨3286746,3587559⟩,
  ⟨3286686,3587505⟩
]

theorem screenA102700Block09664_09696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09664 screenA102700Boundary09696 screenA102700Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9664 screenA102700Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09696_09728 : List CellEndpoint := [
  ⟨3286627,3587451⟩,
  ⟨3286567,3587398⟩,
  ⟨3286508,3587344⟩,
  ⟨3286448,3587290⟩,
  ⟨3286389,3587236⟩,
  ⟨3286329,3587182⟩,
  ⟨3286270,3587129⟩,
  ⟨3286210,3587075⟩,
  ⟨3286151,3587021⟩,
  ⟨3286092,3586967⟩,
  ⟨3286032,3586914⟩,
  ⟨3285973,3586860⟩,
  ⟨3285913,3586806⟩,
  ⟨3285854,3586752⟩,
  ⟨3285794,3586699⟩,
  ⟨3285735,3586645⟩,
  ⟨3285675,3586591⟩,
  ⟨3285616,3586537⟩,
  ⟨3285557,3586484⟩,
  ⟨3285497,3586430⟩,
  ⟨3285438,3586376⟩,
  ⟨3285378,3586323⟩,
  ⟨3285319,3586269⟩,
  ⟨3285260,3586215⟩,
  ⟨3285200,3586162⟩,
  ⟨3285141,3586108⟩,
  ⟨3285081,3586054⟩,
  ⟨3285022,3586001⟩,
  ⟨3284963,3585947⟩,
  ⟨3284903,3585893⟩,
  ⟨3284844,3585840⟩,
  ⟨3284785,3585786⟩
]

theorem screenA102700Block09696_09728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09696 screenA102700Boundary09728 screenA102700Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9696 screenA102700Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09216_09280 : List CellEndpoint := screenA102700Rows09216_09248++screenA102700Rows09248_09280
theorem screenA102700Block09216_09280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09216 screenA102700Boundary09280 screenA102700Rows09216_09280 :=
  screenA102700Block09216_09248.append screenA102700Block09248_09280

def screenA102700Rows09280_09344 : List CellEndpoint := screenA102700Rows09280_09312++screenA102700Rows09312_09344
theorem screenA102700Block09280_09344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09280 screenA102700Boundary09344 screenA102700Rows09280_09344 :=
  screenA102700Block09280_09312.append screenA102700Block09312_09344

def screenA102700Rows09216_09344 : List CellEndpoint := screenA102700Rows09216_09280++screenA102700Rows09280_09344
theorem screenA102700Block09216_09344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09216 screenA102700Boundary09344 screenA102700Rows09216_09344 :=
  screenA102700Block09216_09280.append screenA102700Block09280_09344

def screenA102700Rows09344_09408 : List CellEndpoint := screenA102700Rows09344_09376++screenA102700Rows09376_09408
theorem screenA102700Block09344_09408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09344 screenA102700Boundary09408 screenA102700Rows09344_09408 :=
  screenA102700Block09344_09376.append screenA102700Block09376_09408

def screenA102700Rows09408_09472 : List CellEndpoint := screenA102700Rows09408_09440++screenA102700Rows09440_09472
theorem screenA102700Block09408_09472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09408 screenA102700Boundary09472 screenA102700Rows09408_09472 :=
  screenA102700Block09408_09440.append screenA102700Block09440_09472

def screenA102700Rows09344_09472 : List CellEndpoint := screenA102700Rows09344_09408++screenA102700Rows09408_09472
theorem screenA102700Block09344_09472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09344 screenA102700Boundary09472 screenA102700Rows09344_09472 :=
  screenA102700Block09344_09408.append screenA102700Block09408_09472

def screenA102700Rows09216_09472 : List CellEndpoint := screenA102700Rows09216_09344++screenA102700Rows09344_09472
theorem screenA102700Block09216_09472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09216 screenA102700Boundary09472 screenA102700Rows09216_09472 :=
  screenA102700Block09216_09344.append screenA102700Block09344_09472

def screenA102700Rows09472_09536 : List CellEndpoint := screenA102700Rows09472_09504++screenA102700Rows09504_09536
theorem screenA102700Block09472_09536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09472 screenA102700Boundary09536 screenA102700Rows09472_09536 :=
  screenA102700Block09472_09504.append screenA102700Block09504_09536

def screenA102700Rows09536_09600 : List CellEndpoint := screenA102700Rows09536_09568++screenA102700Rows09568_09600
theorem screenA102700Block09536_09600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09536 screenA102700Boundary09600 screenA102700Rows09536_09600 :=
  screenA102700Block09536_09568.append screenA102700Block09568_09600

def screenA102700Rows09472_09600 : List CellEndpoint := screenA102700Rows09472_09536++screenA102700Rows09536_09600
theorem screenA102700Block09472_09600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09472 screenA102700Boundary09600 screenA102700Rows09472_09600 :=
  screenA102700Block09472_09536.append screenA102700Block09536_09600

def screenA102700Rows09600_09664 : List CellEndpoint := screenA102700Rows09600_09632++screenA102700Rows09632_09664
theorem screenA102700Block09600_09664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09600 screenA102700Boundary09664 screenA102700Rows09600_09664 :=
  screenA102700Block09600_09632.append screenA102700Block09632_09664

def screenA102700Rows09664_09728 : List CellEndpoint := screenA102700Rows09664_09696++screenA102700Rows09696_09728
theorem screenA102700Block09664_09728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09664 screenA102700Boundary09728 screenA102700Rows09664_09728 :=
  screenA102700Block09664_09696.append screenA102700Block09696_09728

def screenA102700Rows09600_09728 : List CellEndpoint := screenA102700Rows09600_09664++screenA102700Rows09664_09728
theorem screenA102700Block09600_09728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09600 screenA102700Boundary09728 screenA102700Rows09600_09728 :=
  screenA102700Block09600_09664.append screenA102700Block09664_09728

def screenA102700Rows09472_09728 : List CellEndpoint := screenA102700Rows09472_09600++screenA102700Rows09600_09728
theorem screenA102700Block09472_09728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09472 screenA102700Boundary09728 screenA102700Rows09472_09728 :=
  screenA102700Block09472_09600.append screenA102700Block09600_09728

def screenA102700Rows09216_09728 : List CellEndpoint := screenA102700Rows09216_09472++screenA102700Rows09472_09728
theorem screenA102700Block09216_09728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09216 screenA102700Boundary09728 screenA102700Rows09216_09728 :=
  screenA102700Block09216_09472.append screenA102700Block09472_09728

end V8.RealModel.ScreenGrid
