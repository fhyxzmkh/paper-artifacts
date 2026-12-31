import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows08704_08736 : List CellEndpoint := [
  ⟨3351839,3646730⟩,
  ⟨3351774,3646671⟩,
  ⟨3351709,3646612⟩,
  ⟨3351645,3646553⟩,
  ⟨3351580,3646494⟩,
  ⟨3351515,3646435⟩,
  ⟨3351451,3646376⟩,
  ⟨3351386,3646317⟩,
  ⟨3351322,3646258⟩,
  ⟨3351257,3646199⟩,
  ⟨3351192,3646140⟩,
  ⟨3351128,3646081⟩,
  ⟨3351063,3646022⟩,
  ⟨3350999,3645963⟩,
  ⟨3350934,3645904⟩,
  ⟨3350869,3645845⟩,
  ⟨3350805,3645786⟩,
  ⟨3350740,3645727⟩,
  ⟨3350676,3645668⟩,
  ⟨3350611,3645609⟩,
  ⟨3350547,3645550⟩,
  ⟨3350482,3645491⟩,
  ⟨3350418,3645432⟩,
  ⟨3350353,3645373⟩,
  ⟨3350289,3645314⟩,
  ⟨3350224,3645255⟩,
  ⟨3350160,3645196⟩,
  ⟨3350095,3645138⟩,
  ⟨3350031,3645079⟩,
  ⟨3349966,3645020⟩,
  ⟨3349902,3644961⟩,
  ⟨3349837,3644902⟩
]

theorem screenA104000Block08704_08736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08704 screenA104000Boundary08736 screenA104000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8704 screenA104000Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08736_08768 : List CellEndpoint := [
  ⟨3349773,3644843⟩,
  ⟨3349708,3644784⟩,
  ⟨3349644,3644725⟩,
  ⟨3349579,3644666⟩,
  ⟨3349515,3644608⟩,
  ⟨3349451,3644549⟩,
  ⟨3349386,3644490⟩,
  ⟨3349322,3644431⟩,
  ⟨3349257,3644372⟩,
  ⟨3349193,3644313⟩,
  ⟨3349128,3644255⟩,
  ⟨3349064,3644196⟩,
  ⟨3349000,3644137⟩,
  ⟨3348935,3644078⟩,
  ⟨3348871,3644019⟩,
  ⟨3348806,3643961⟩,
  ⟨3348742,3643902⟩,
  ⟨3348678,3643843⟩,
  ⟨3348613,3643784⟩,
  ⟨3348549,3643725⟩,
  ⟨3348485,3643667⟩,
  ⟨3348420,3643608⟩,
  ⟨3348356,3643549⟩,
  ⟨3348292,3643490⟩,
  ⟨3348227,3643432⟩,
  ⟨3348163,3643373⟩,
  ⟨3348099,3643314⟩,
  ⟨3348034,3643255⟩,
  ⟨3347970,3643197⟩,
  ⟨3347906,3643138⟩,
  ⟨3347841,3643079⟩,
  ⟨3347777,3643021⟩
]

theorem screenA104000Block08736_08768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08736 screenA104000Boundary08768 screenA104000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8736 screenA104000Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08768_08800 : List CellEndpoint := [
  ⟨3347713,3642962⟩,
  ⟨3347648,3642903⟩,
  ⟨3347584,3642845⟩,
  ⟨3347520,3642786⟩,
  ⟨3347456,3642727⟩,
  ⟨3347391,3642669⟩,
  ⟨3347327,3642610⟩,
  ⟨3347263,3642551⟩,
  ⟨3347199,3642493⟩,
  ⟨3347134,3642434⟩,
  ⟨3347070,3642375⟩,
  ⟨3347006,3642317⟩,
  ⟨3346942,3642258⟩,
  ⟨3346877,3642199⟩,
  ⟨3346813,3642141⟩,
  ⟨3346749,3642082⟩,
  ⟨3346685,3642024⟩,
  ⟨3346621,3641965⟩,
  ⟨3346557,3641906⟩,
  ⟨3346492,3641848⟩,
  ⟨3346428,3641789⟩,
  ⟨3346364,3641731⟩,
  ⟨3346300,3641672⟩,
  ⟨3346236,3641614⟩,
  ⟨3346172,3641555⟩,
  ⟨3346107,3641497⟩,
  ⟨3346043,3641438⟩,
  ⟨3345979,3641379⟩,
  ⟨3345915,3641321⟩,
  ⟨3345851,3641262⟩,
  ⟨3345787,3641204⟩,
  ⟨3345723,3641145⟩
]

theorem screenA104000Block08768_08800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08768 screenA104000Boundary08800 screenA104000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8768 screenA104000Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08800_08832 : List CellEndpoint := [
  ⟨3345659,3641087⟩,
  ⟨3345594,3641028⟩,
  ⟨3345530,3640970⟩,
  ⟨3345466,3640911⟩,
  ⟨3345402,3640853⟩,
  ⟨3345338,3640794⟩,
  ⟨3345274,3640736⟩,
  ⟨3345210,3640677⟩,
  ⟨3345146,3640619⟩,
  ⟨3345082,3640561⟩,
  ⟨3345018,3640502⟩,
  ⟨3344954,3640444⟩,
  ⟨3344890,3640385⟩,
  ⟨3344826,3640327⟩,
  ⟨3344762,3640268⟩,
  ⟨3344698,3640210⟩,
  ⟨3344634,3640151⟩,
  ⟨3344570,3640093⟩,
  ⟨3344506,3640035⟩,
  ⟨3344442,3639976⟩,
  ⟨3344378,3639918⟩,
  ⟨3344314,3639859⟩,
  ⟨3344250,3639801⟩,
  ⟨3344186,3639743⟩,
  ⟨3344122,3639684⟩,
  ⟨3344058,3639626⟩,
  ⟨3343994,3639568⟩,
  ⟨3343930,3639509⟩,
  ⟨3343866,3639451⟩,
  ⟨3343802,3639393⟩,
  ⟨3343738,3639334⟩,
  ⟨3343674,3639276⟩
]

theorem screenA104000Block08800_08832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08800 screenA104000Boundary08832 screenA104000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8800 screenA104000Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08832_08864 : List CellEndpoint := [
  ⟨3343610,3639218⟩,
  ⟨3343547,3639159⟩,
  ⟨3343483,3639101⟩,
  ⟨3343419,3639043⟩,
  ⟨3343355,3638984⟩,
  ⟨3343291,3638926⟩,
  ⟨3343227,3638868⟩,
  ⟨3343163,3638810⟩,
  ⟨3343099,3638751⟩,
  ⟨3343035,3638693⟩,
  ⟨3342972,3638635⟩,
  ⟨3342908,3638576⟩,
  ⟨3342844,3638518⟩,
  ⟨3342780,3638460⟩,
  ⟨3342716,3638402⟩,
  ⟨3342652,3638343⟩,
  ⟨3342589,3638285⟩,
  ⟨3342525,3638227⟩,
  ⟨3342461,3638169⟩,
  ⟨3342397,3638111⟩,
  ⟨3342333,3638052⟩,
  ⟨3342269,3637994⟩,
  ⟨3342206,3637936⟩,
  ⟨3342142,3637878⟩,
  ⟨3342078,3637820⟩,
  ⟨3342014,3637761⟩,
  ⟨3341951,3637703⟩,
  ⟨3341887,3637645⟩,
  ⟨3341823,3637587⟩,
  ⟨3341759,3637529⟩,
  ⟨3341696,3637471⟩,
  ⟨3341632,3637412⟩
]

theorem screenA104000Block08832_08864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08832 screenA104000Boundary08864 screenA104000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8832 screenA104000Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08864_08896 : List CellEndpoint := [
  ⟨3341568,3637354⟩,
  ⟨3341504,3637296⟩,
  ⟨3341441,3637238⟩,
  ⟨3341377,3637180⟩,
  ⟨3341313,3637122⟩,
  ⟨3341249,3637064⟩,
  ⟨3341186,3637006⟩,
  ⟨3341122,3636948⟩,
  ⟨3341058,3636889⟩,
  ⟨3340995,3636831⟩,
  ⟨3340931,3636773⟩,
  ⟨3340867,3636715⟩,
  ⟨3340804,3636657⟩,
  ⟨3340740,3636599⟩,
  ⟨3340676,3636541⟩,
  ⟨3340613,3636483⟩,
  ⟨3340549,3636425⟩,
  ⟨3340485,3636367⟩,
  ⟨3340422,3636309⟩,
  ⟨3340358,3636251⟩,
  ⟨3340295,3636193⟩,
  ⟨3340231,3636135⟩,
  ⟨3340167,3636077⟩,
  ⟨3340104,3636019⟩,
  ⟨3340040,3635961⟩,
  ⟨3339977,3635903⟩,
  ⟨3339913,3635845⟩,
  ⟨3339849,3635787⟩,
  ⟨3339786,3635729⟩,
  ⟨3339722,3635671⟩,
  ⟨3339659,3635613⟩,
  ⟨3339595,3635555⟩
]

theorem screenA104000Block08864_08896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08864 screenA104000Boundary08896 screenA104000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8864 screenA104000Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08896_08928 : List CellEndpoint := [
  ⟨3339532,3635497⟩,
  ⟨3339468,3635439⟩,
  ⟨3339405,3635381⟩,
  ⟨3339341,3635323⟩,
  ⟨3339278,3635265⟩,
  ⟨3339214,3635207⟩,
  ⟨3339150,3635149⟩,
  ⟨3339087,3635091⟩,
  ⟨3339023,3635034⟩,
  ⟨3338960,3634976⟩,
  ⟨3338896,3634918⟩,
  ⟨3338833,3634860⟩,
  ⟨3338769,3634802⟩,
  ⟨3338706,3634744⟩,
  ⟨3338643,3634686⟩,
  ⟨3338579,3634628⟩,
  ⟨3338516,3634570⟩,
  ⟨3338452,3634513⟩,
  ⟨3338389,3634455⟩,
  ⟨3338325,3634397⟩,
  ⟨3338262,3634339⟩,
  ⟨3338198,3634281⟩,
  ⟨3338135,3634223⟩,
  ⟨3338072,3634166⟩,
  ⟨3338008,3634108⟩,
  ⟨3337945,3634050⟩,
  ⟨3337881,3633992⟩,
  ⟨3337818,3633934⟩,
  ⟨3337754,3633877⟩,
  ⟨3337691,3633819⟩,
  ⟨3337628,3633761⟩,
  ⟨3337564,3633703⟩
]

theorem screenA104000Block08896_08928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08896 screenA104000Boundary08928 screenA104000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8896 screenA104000Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08928_08960 : List CellEndpoint := [
  ⟨3337501,3633645⟩,
  ⟨3337438,3633588⟩,
  ⟨3337374,3633530⟩,
  ⟨3337311,3633472⟩,
  ⟨3337247,3633414⟩,
  ⟨3337184,3633357⟩,
  ⟨3337121,3633299⟩,
  ⟨3337057,3633241⟩,
  ⟨3336994,3633183⟩,
  ⟨3336931,3633126⟩,
  ⟨3336867,3633068⟩,
  ⟨3336804,3633010⟩,
  ⟨3336741,3632953⟩,
  ⟨3336678,3632895⟩,
  ⟨3336614,3632837⟩,
  ⟨3336551,3632779⟩,
  ⟨3336488,3632722⟩,
  ⟨3336424,3632664⟩,
  ⟨3336361,3632606⟩,
  ⟨3336298,3632549⟩,
  ⟨3336235,3632491⟩,
  ⟨3336171,3632433⟩,
  ⟨3336108,3632376⟩,
  ⟨3336045,3632318⟩,
  ⟨3335982,3632261⟩,
  ⟨3335918,3632203⟩,
  ⟨3335855,3632145⟩,
  ⟨3335792,3632088⟩,
  ⟨3335729,3632030⟩,
  ⟨3335665,3631972⟩,
  ⟨3335602,3631915⟩,
  ⟨3335539,3631857⟩
]

theorem screenA104000Block08928_08960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08928 screenA104000Boundary08960 screenA104000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8928 screenA104000Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08960_08992 : List CellEndpoint := [
  ⟨3335476,3631800⟩,
  ⟨3335413,3631742⟩,
  ⟨3335349,3631684⟩,
  ⟨3335286,3631627⟩,
  ⟨3335223,3631569⟩,
  ⟨3335160,3631512⟩,
  ⟨3335097,3631454⟩,
  ⟨3335034,3631397⟩,
  ⟨3334970,3631339⟩,
  ⟨3334907,3631282⟩,
  ⟨3334844,3631224⟩,
  ⟨3334781,3631166⟩,
  ⟨3334718,3631109⟩,
  ⟨3334655,3631051⟩,
  ⟨3334592,3630994⟩,
  ⟨3334529,3630936⟩,
  ⟨3334465,3630879⟩,
  ⟨3334402,3630821⟩,
  ⟨3334339,3630764⟩,
  ⟨3334276,3630706⟩,
  ⟨3334213,3630649⟩,
  ⟨3334150,3630591⟩,
  ⟨3334087,3630534⟩,
  ⟨3334024,3630477⟩,
  ⟨3333961,3630419⟩,
  ⟨3333898,3630362⟩,
  ⟨3333835,3630304⟩,
  ⟨3333772,3630247⟩,
  ⟨3333709,3630189⟩,
  ⟨3333646,3630132⟩,
  ⟨3333583,3630074⟩,
  ⟨3333520,3630017⟩
]

theorem screenA104000Block08960_08992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08960 screenA104000Boundary08992 screenA104000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8960 screenA104000Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08992_09024 : List CellEndpoint := [
  ⟨3333457,3629960⟩,
  ⟨3333394,3629902⟩,
  ⟨3333331,3629845⟩,
  ⟨3333268,3629787⟩,
  ⟨3333205,3629730⟩,
  ⟨3333142,3629673⟩,
  ⟨3333079,3629615⟩,
  ⟨3333016,3629558⟩,
  ⟨3332953,3629500⟩,
  ⟨3332890,3629443⟩,
  ⟨3332827,3629386⟩,
  ⟨3332764,3629328⟩,
  ⟨3332701,3629271⟩,
  ⟨3332638,3629214⟩,
  ⟨3332575,3629156⟩,
  ⟨3332512,3629099⟩,
  ⟨3332449,3629042⟩,
  ⟨3332386,3628984⟩,
  ⟨3332323,3628927⟩,
  ⟨3332260,3628870⟩,
  ⟨3332198,3628812⟩,
  ⟨3332135,3628755⟩,
  ⟨3332072,3628698⟩,
  ⟨3332009,3628641⟩,
  ⟨3331946,3628583⟩,
  ⟨3331883,3628526⟩,
  ⟨3331820,3628469⟩,
  ⟨3331757,3628411⟩,
  ⟨3331694,3628354⟩,
  ⟨3331632,3628297⟩,
  ⟨3331569,3628240⟩,
  ⟨3331506,3628182⟩
]

theorem screenA104000Block08992_09024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08992 screenA104000Boundary09024 screenA104000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8992 screenA104000Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09024_09056 : List CellEndpoint := [
  ⟨3331443,3628125⟩,
  ⟨3331380,3628068⟩,
  ⟨3331317,3628011⟩,
  ⟨3331255,3627954⟩,
  ⟨3331192,3627896⟩,
  ⟨3331129,3627839⟩,
  ⟨3331066,3627782⟩,
  ⟨3331003,3627725⟩,
  ⟨3330941,3627668⟩,
  ⟨3330878,3627610⟩,
  ⟨3330815,3627553⟩,
  ⟨3330752,3627496⟩,
  ⟨3330689,3627439⟩,
  ⟨3330627,3627382⟩,
  ⟨3330564,3627325⟩,
  ⟨3330501,3627267⟩,
  ⟨3330438,3627210⟩,
  ⟨3330376,3627153⟩,
  ⟨3330313,3627096⟩,
  ⟨3330250,3627039⟩,
  ⟨3330187,3626982⟩,
  ⟨3330125,3626925⟩,
  ⟨3330062,3626867⟩,
  ⟨3329999,3626810⟩,
  ⟨3329936,3626753⟩,
  ⟨3329874,3626696⟩,
  ⟨3329811,3626639⟩,
  ⟨3329748,3626582⟩,
  ⟨3329686,3626525⟩,
  ⟨3329623,3626468⟩,
  ⟨3329560,3626411⟩,
  ⟨3329498,3626354⟩
]

theorem screenA104000Block09024_09056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09024 screenA104000Boundary09056 screenA104000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9024 screenA104000Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09056_09088 : List CellEndpoint := [
  ⟨3329435,3626297⟩,
  ⟨3329372,3626240⟩,
  ⟨3329310,3626183⟩,
  ⟨3329247,3626125⟩,
  ⟨3329184,3626068⟩,
  ⟨3329122,3626011⟩,
  ⟨3329059,3625954⟩,
  ⟨3328996,3625897⟩,
  ⟨3328934,3625840⟩,
  ⟨3328871,3625783⟩,
  ⟨3328809,3625726⟩,
  ⟨3328746,3625669⟩,
  ⟨3328683,3625612⟩,
  ⟨3328621,3625555⟩,
  ⟨3328558,3625498⟩,
  ⟨3328496,3625441⟩,
  ⟨3328433,3625384⟩,
  ⟨3328370,3625327⟩,
  ⟨3328308,3625270⟩,
  ⟨3328245,3625214⟩,
  ⟨3328183,3625157⟩,
  ⟨3328120,3625100⟩,
  ⟨3328058,3625043⟩,
  ⟨3327995,3624986⟩,
  ⟨3327933,3624929⟩,
  ⟨3327870,3624872⟩,
  ⟨3327808,3624815⟩,
  ⟨3327745,3624758⟩,
  ⟨3327682,3624701⟩,
  ⟨3327620,3624644⟩,
  ⟨3327557,3624587⟩,
  ⟨3327495,3624531⟩
]

theorem screenA104000Block09056_09088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09056 screenA104000Boundary09088 screenA104000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9056 screenA104000Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09088_09120 : List CellEndpoint := [
  ⟨3327433,3624474⟩,
  ⟨3327370,3624417⟩,
  ⟨3327308,3624360⟩,
  ⟨3327245,3624303⟩,
  ⟨3327183,3624246⟩,
  ⟨3327120,3624189⟩,
  ⟨3327058,3624132⟩,
  ⟨3326995,3624076⟩,
  ⟨3326933,3624019⟩,
  ⟨3326870,3623962⟩,
  ⟨3326808,3623905⟩,
  ⟨3326745,3623848⟩,
  ⟨3326683,3623791⟩,
  ⟨3326621,3623735⟩,
  ⟨3326558,3623678⟩,
  ⟨3326496,3623621⟩,
  ⟨3326433,3623564⟩,
  ⟨3326371,3623507⟩,
  ⟨3326309,3623451⟩,
  ⟨3326246,3623394⟩,
  ⟨3326184,3623337⟩,
  ⟨3326121,3623280⟩,
  ⟨3326059,3623224⟩,
  ⟨3325997,3623167⟩,
  ⟨3325934,3623110⟩,
  ⟨3325872,3623053⟩,
  ⟨3325810,3622997⟩,
  ⟨3325747,3622940⟩,
  ⟨3325685,3622883⟩,
  ⟨3325623,3622826⟩,
  ⟨3325560,3622770⟩,
  ⟨3325498,3622713⟩
]

theorem screenA104000Block09088_09120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09088 screenA104000Boundary09120 screenA104000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9088 screenA104000Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09120_09152 : List CellEndpoint := [
  ⟨3325436,3622656⟩,
  ⟨3325373,3622600⟩,
  ⟨3325311,3622543⟩,
  ⟨3325249,3622486⟩,
  ⟨3325186,3622429⟩,
  ⟨3325124,3622373⟩,
  ⟨3325062,3622316⟩,
  ⟨3325000,3622259⟩,
  ⟨3324937,3622203⟩,
  ⟨3324875,3622146⟩,
  ⟨3324813,3622089⟩,
  ⟨3324751,3622033⟩,
  ⟨3324688,3621976⟩,
  ⟨3324626,3621919⟩,
  ⟨3324564,3621863⟩,
  ⟨3324502,3621806⟩,
  ⟨3324439,3621750⟩,
  ⟨3324377,3621693⟩,
  ⟨3324315,3621636⟩,
  ⟨3324253,3621580⟩,
  ⟨3324190,3621523⟩,
  ⟨3324128,3621467⟩,
  ⟨3324066,3621410⟩,
  ⟨3324004,3621353⟩,
  ⟨3323942,3621297⟩,
  ⟨3323879,3621240⟩,
  ⟨3323817,3621184⟩,
  ⟨3323755,3621127⟩,
  ⟨3323693,3621071⟩,
  ⟨3323631,3621014⟩,
  ⟨3323569,3620957⟩,
  ⟨3323506,3620901⟩
]

theorem screenA104000Block09120_09152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09120 screenA104000Boundary09152 screenA104000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9120 screenA104000Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09152_09184 : List CellEndpoint := [
  ⟨3323444,3620844⟩,
  ⟨3323382,3620788⟩,
  ⟨3323320,3620731⟩,
  ⟨3323258,3620675⟩,
  ⟨3323196,3620618⟩,
  ⟨3323134,3620562⟩,
  ⟨3323072,3620505⟩,
  ⟨3323009,3620449⟩,
  ⟨3322947,3620392⟩,
  ⟨3322885,3620336⟩,
  ⟨3322823,3620279⟩,
  ⟨3322761,3620223⟩,
  ⟨3322699,3620166⟩,
  ⟨3322637,3620110⟩,
  ⟨3322575,3620053⟩,
  ⟨3322513,3619997⟩,
  ⟨3322451,3619941⟩,
  ⟨3322389,3619884⟩,
  ⟨3322327,3619828⟩,
  ⟨3322264,3619771⟩,
  ⟨3322202,3619715⟩,
  ⟨3322140,3619658⟩,
  ⟨3322078,3619602⟩,
  ⟨3322016,3619546⟩,
  ⟨3321954,3619489⟩,
  ⟨3321892,3619433⟩,
  ⟨3321830,3619376⟩,
  ⟨3321768,3619320⟩,
  ⟨3321706,3619264⟩,
  ⟨3321644,3619207⟩,
  ⟨3321582,3619151⟩,
  ⟨3321520,3619094⟩
]

theorem screenA104000Block09152_09184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09152 screenA104000Boundary09184 screenA104000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9152 screenA104000Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09184_09216 : List CellEndpoint := [
  ⟨3321458,3619038⟩,
  ⟨3321396,3618982⟩,
  ⟨3321334,3618925⟩,
  ⟨3321272,3618869⟩,
  ⟨3321210,3618813⟩,
  ⟨3321148,3618756⟩,
  ⟨3321086,3618700⟩,
  ⟨3321025,3618644⟩,
  ⟨3320963,3618587⟩,
  ⟨3320901,3618531⟩,
  ⟨3320839,3618475⟩,
  ⟨3320777,3618418⟩,
  ⟨3320715,3618362⟩,
  ⟨3320653,3618306⟩,
  ⟨3320591,3618250⟩,
  ⟨3320529,3618193⟩,
  ⟨3320467,3618137⟩,
  ⟨3320405,3618081⟩,
  ⟨3320344,3618024⟩,
  ⟨3320282,3617968⟩,
  ⟨3320220,3617912⟩,
  ⟨3320158,3617856⟩,
  ⟨3320096,3617799⟩,
  ⟨3320034,3617743⟩,
  ⟨3319972,3617687⟩,
  ⟨3319910,3617631⟩,
  ⟨3319849,3617574⟩,
  ⟨3319787,3617518⟩,
  ⟨3319725,3617462⟩,
  ⟨3319663,3617406⟩,
  ⟨3319601,3617350⟩,
  ⟨3319539,3617293⟩
]

theorem screenA104000Block09184_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09184 screenA104000Boundary09216 screenA104000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9184 screenA104000Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08704_08768 : List CellEndpoint := screenA104000Rows08704_08736++screenA104000Rows08736_08768
theorem screenA104000Block08704_08768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08704 screenA104000Boundary08768 screenA104000Rows08704_08768 :=
  screenA104000Block08704_08736.append screenA104000Block08736_08768

def screenA104000Rows08768_08832 : List CellEndpoint := screenA104000Rows08768_08800++screenA104000Rows08800_08832
theorem screenA104000Block08768_08832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08768 screenA104000Boundary08832 screenA104000Rows08768_08832 :=
  screenA104000Block08768_08800.append screenA104000Block08800_08832

def screenA104000Rows08704_08832 : List CellEndpoint := screenA104000Rows08704_08768++screenA104000Rows08768_08832
theorem screenA104000Block08704_08832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08704 screenA104000Boundary08832 screenA104000Rows08704_08832 :=
  screenA104000Block08704_08768.append screenA104000Block08768_08832

def screenA104000Rows08832_08896 : List CellEndpoint := screenA104000Rows08832_08864++screenA104000Rows08864_08896
theorem screenA104000Block08832_08896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08832 screenA104000Boundary08896 screenA104000Rows08832_08896 :=
  screenA104000Block08832_08864.append screenA104000Block08864_08896

def screenA104000Rows08896_08960 : List CellEndpoint := screenA104000Rows08896_08928++screenA104000Rows08928_08960
theorem screenA104000Block08896_08960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08896 screenA104000Boundary08960 screenA104000Rows08896_08960 :=
  screenA104000Block08896_08928.append screenA104000Block08928_08960

def screenA104000Rows08832_08960 : List CellEndpoint := screenA104000Rows08832_08896++screenA104000Rows08896_08960
theorem screenA104000Block08832_08960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08832 screenA104000Boundary08960 screenA104000Rows08832_08960 :=
  screenA104000Block08832_08896.append screenA104000Block08896_08960

def screenA104000Rows08704_08960 : List CellEndpoint := screenA104000Rows08704_08832++screenA104000Rows08832_08960
theorem screenA104000Block08704_08960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08704 screenA104000Boundary08960 screenA104000Rows08704_08960 :=
  screenA104000Block08704_08832.append screenA104000Block08832_08960

def screenA104000Rows08960_09024 : List CellEndpoint := screenA104000Rows08960_08992++screenA104000Rows08992_09024
theorem screenA104000Block08960_09024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08960 screenA104000Boundary09024 screenA104000Rows08960_09024 :=
  screenA104000Block08960_08992.append screenA104000Block08992_09024

def screenA104000Rows09024_09088 : List CellEndpoint := screenA104000Rows09024_09056++screenA104000Rows09056_09088
theorem screenA104000Block09024_09088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09024 screenA104000Boundary09088 screenA104000Rows09024_09088 :=
  screenA104000Block09024_09056.append screenA104000Block09056_09088

def screenA104000Rows08960_09088 : List CellEndpoint := screenA104000Rows08960_09024++screenA104000Rows09024_09088
theorem screenA104000Block08960_09088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08960 screenA104000Boundary09088 screenA104000Rows08960_09088 :=
  screenA104000Block08960_09024.append screenA104000Block09024_09088

def screenA104000Rows09088_09152 : List CellEndpoint := screenA104000Rows09088_09120++screenA104000Rows09120_09152
theorem screenA104000Block09088_09152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09088 screenA104000Boundary09152 screenA104000Rows09088_09152 :=
  screenA104000Block09088_09120.append screenA104000Block09120_09152

def screenA104000Rows09152_09216 : List CellEndpoint := screenA104000Rows09152_09184++screenA104000Rows09184_09216
theorem screenA104000Block09152_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09152 screenA104000Boundary09216 screenA104000Rows09152_09216 :=
  screenA104000Block09152_09184.append screenA104000Block09184_09216

def screenA104000Rows09088_09216 : List CellEndpoint := screenA104000Rows09088_09152++screenA104000Rows09152_09216
theorem screenA104000Block09088_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09088 screenA104000Boundary09216 screenA104000Rows09088_09216 :=
  screenA104000Block09088_09152.append screenA104000Block09152_09216

def screenA104000Rows08960_09216 : List CellEndpoint := screenA104000Rows08960_09088++screenA104000Rows09088_09216
theorem screenA104000Block08960_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08960 screenA104000Boundary09216 screenA104000Rows08960_09216 :=
  screenA104000Block08960_09088.append screenA104000Block09088_09216

def screenA104000Rows08704_09216 : List CellEndpoint := screenA104000Rows08704_08960++screenA104000Rows08960_09216
theorem screenA104000Block08704_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08704 screenA104000Boundary09216 screenA104000Rows08704_09216 :=
  screenA104000Block08704_08960.append screenA104000Block08960_09216

end V8.RealModel.ScreenGrid
