import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows05632_05664 : List CellEndpoint := [
  ⟨3587432,3864752⟩,
  ⟨3587339,3864665⟩,
  ⟨3587246,3864579⟩,
  ⟨3587153,3864492⟩,
  ⟨3587060,3864405⟩,
  ⟨3586968,3864319⟩,
  ⟨3586875,3864232⟩,
  ⟨3586782,3864146⟩,
  ⟨3586690,3864059⟩,
  ⟨3586597,3863973⟩,
  ⟨3586504,3863886⟩,
  ⟨3586412,3863799⟩,
  ⟨3586319,3863713⟩,
  ⟨3586226,3863626⟩,
  ⟨3586134,3863540⟩,
  ⟨3586041,3863453⟩,
  ⟨3585949,3863367⟩,
  ⟨3585856,3863281⟩,
  ⟨3585763,3863194⟩,
  ⟨3585671,3863108⟩,
  ⟨3585578,3863021⟩,
  ⟨3585486,3862935⟩,
  ⟨3585393,3862848⟩,
  ⟨3585301,3862762⟩,
  ⟨3585208,3862676⟩,
  ⟨3585116,3862589⟩,
  ⟨3585023,3862503⟩,
  ⟨3584931,3862417⟩,
  ⟨3584839,3862330⟩,
  ⟨3584746,3862244⟩,
  ⟨3584654,3862158⟩,
  ⟨3584561,3862072⟩
]

theorem screenA104000Block05632_05664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05632 screenA104000Boundary05664 screenA104000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5632 screenA104000Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05664_05696 : List CellEndpoint := [
  ⟨3584469,3861985⟩,
  ⟨3584377,3861899⟩,
  ⟨3584284,3861813⟩,
  ⟨3584192,3861727⟩,
  ⟨3584100,3861640⟩,
  ⟨3584008,3861554⟩,
  ⟨3583915,3861468⟩,
  ⟨3583823,3861382⟩,
  ⟨3583731,3861296⟩,
  ⟨3583639,3861210⟩,
  ⟨3583546,3861124⟩,
  ⟨3583454,3861037⟩,
  ⟨3583362,3860951⟩,
  ⟨3583270,3860865⟩,
  ⟨3583178,3860779⟩,
  ⟨3583085,3860693⟩,
  ⟨3582993,3860607⟩,
  ⟨3582901,3860521⟩,
  ⟨3582809,3860435⟩,
  ⟨3582717,3860349⟩,
  ⟨3582625,3860263⟩,
  ⟨3582533,3860177⟩,
  ⟨3582441,3860091⟩,
  ⟨3582349,3860005⟩,
  ⟨3582257,3859919⟩,
  ⟨3582165,3859833⟩,
  ⟨3582073,3859747⟩,
  ⟨3581981,3859662⟩,
  ⟨3581889,3859576⟩,
  ⟨3581797,3859490⟩,
  ⟨3581705,3859404⟩,
  ⟨3581613,3859318⟩
]

theorem screenA104000Block05664_05696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05664 screenA104000Boundary05696 screenA104000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5664 screenA104000Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05696_05728 : List CellEndpoint := [
  ⟨3581521,3859232⟩,
  ⟨3581429,3859147⟩,
  ⟨3581337,3859061⟩,
  ⟨3581245,3858975⟩,
  ⟨3581153,3858889⟩,
  ⟨3581062,3858803⟩,
  ⟨3580970,3858718⟩,
  ⟨3580878,3858632⟩,
  ⟨3580786,3858546⟩,
  ⟨3580694,3858461⟩,
  ⟨3580603,3858375⟩,
  ⟨3580511,3858289⟩,
  ⟨3580419,3858203⟩,
  ⟨3580327,3858118⟩,
  ⟨3580236,3858032⟩,
  ⟨3580144,3857947⟩,
  ⟨3580052,3857861⟩,
  ⟨3579960,3857775⟩,
  ⟨3579869,3857690⟩,
  ⟨3579777,3857604⟩,
  ⟨3579685,3857519⟩,
  ⟨3579594,3857433⟩,
  ⟨3579502,3857348⟩,
  ⟨3579411,3857262⟩,
  ⟨3579319,3857177⟩,
  ⟨3579227,3857091⟩,
  ⟨3579136,3857006⟩,
  ⟨3579044,3856920⟩,
  ⟨3578953,3856835⟩,
  ⟨3578861,3856749⟩,
  ⟨3578770,3856664⟩,
  ⟨3578678,3856578⟩
]

theorem screenA104000Block05696_05728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05696 screenA104000Boundary05728 screenA104000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5696 screenA104000Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05728_05760 : List CellEndpoint := [
  ⟨3578587,3856493⟩,
  ⟨3578495,3856408⟩,
  ⟨3578404,3856322⟩,
  ⟨3578313,3856237⟩,
  ⟨3578221,3856152⟩,
  ⟨3578130,3856066⟩,
  ⟨3578038,3855981⟩,
  ⟨3577947,3855896⟩,
  ⟨3577856,3855810⟩,
  ⟨3577764,3855725⟩,
  ⟨3577673,3855640⟩,
  ⟨3577582,3855555⟩,
  ⟨3577490,3855469⟩,
  ⟨3577399,3855384⟩,
  ⟨3577308,3855299⟩,
  ⟨3577216,3855214⟩,
  ⟨3577125,3855128⟩,
  ⟨3577034,3855043⟩,
  ⟨3576943,3854958⟩,
  ⟨3576851,3854873⟩,
  ⟨3576760,3854788⟩,
  ⟨3576669,3854703⟩,
  ⟨3576578,3854618⟩,
  ⟨3576487,3854533⟩,
  ⟨3576396,3854447⟩,
  ⟨3576304,3854362⟩,
  ⟨3576213,3854277⟩,
  ⟨3576122,3854192⟩,
  ⟨3576031,3854107⟩,
  ⟨3575940,3854022⟩,
  ⟨3575849,3853937⟩,
  ⟨3575758,3853852⟩
]

theorem screenA104000Block05728_05760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05728 screenA104000Boundary05760 screenA104000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5728 screenA104000Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05760_05792 : List CellEndpoint := [
  ⟨3575667,3853767⟩,
  ⟨3575576,3853682⟩,
  ⟨3575485,3853597⟩,
  ⟨3575394,3853512⟩,
  ⟨3575303,3853427⟩,
  ⟨3575212,3853343⟩,
  ⟨3575121,3853258⟩,
  ⟨3575030,3853173⟩,
  ⟨3574939,3853088⟩,
  ⟨3574848,3853003⟩,
  ⟨3574757,3852918⟩,
  ⟨3574666,3852833⟩,
  ⟨3574576,3852749⟩,
  ⟨3574485,3852664⟩,
  ⟨3574394,3852579⟩,
  ⟨3574303,3852494⟩,
  ⟨3574212,3852409⟩,
  ⟨3574121,3852325⟩,
  ⟨3574031,3852240⟩,
  ⟨3573940,3852155⟩,
  ⟨3573849,3852070⟩,
  ⟨3573758,3851986⟩,
  ⟨3573667,3851901⟩,
  ⟨3573577,3851816⟩,
  ⟨3573486,3851732⟩,
  ⟨3573395,3851647⟩,
  ⟨3573305,3851562⟩,
  ⟨3573214,3851478⟩,
  ⟨3573123,3851393⟩,
  ⟨3573033,3851309⟩,
  ⟨3572942,3851224⟩,
  ⟨3572851,3851139⟩
]

theorem screenA104000Block05760_05792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05760 screenA104000Boundary05792 screenA104000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5760 screenA104000Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05792_05824 : List CellEndpoint := [
  ⟨3572761,3851055⟩,
  ⟨3572670,3850970⟩,
  ⟨3572580,3850886⟩,
  ⟨3572489,3850801⟩,
  ⟨3572398,3850717⟩,
  ⟨3572308,3850632⟩,
  ⟨3572217,3850548⟩,
  ⟨3572127,3850463⟩,
  ⟨3572036,3850379⟩,
  ⟨3571946,3850294⟩,
  ⟨3571855,3850210⟩,
  ⟨3571765,3850126⟩,
  ⟨3571675,3850041⟩,
  ⟨3571584,3849957⟩,
  ⟨3571494,3849872⟩,
  ⟨3571403,3849788⟩,
  ⟨3571313,3849704⟩,
  ⟨3571222,3849619⟩,
  ⟨3571132,3849535⟩,
  ⟨3571042,3849451⟩,
  ⟨3570951,3849366⟩,
  ⟨3570861,3849282⟩,
  ⟨3570771,3849198⟩,
  ⟨3570680,3849114⟩,
  ⟨3570590,3849029⟩,
  ⟨3570500,3848945⟩,
  ⟨3570410,3848861⟩,
  ⟨3570319,3848777⟩,
  ⟨3570229,3848692⟩,
  ⟨3570139,3848608⟩,
  ⟨3570049,3848524⟩,
  ⟨3569959,3848440⟩
]

theorem screenA104000Block05792_05824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05792 screenA104000Boundary05824 screenA104000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5792 screenA104000Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05824_05856 : List CellEndpoint := [
  ⟨3569868,3848356⟩,
  ⟨3569778,3848272⟩,
  ⟨3569688,3848187⟩,
  ⟨3569598,3848103⟩,
  ⟨3569508,3848019⟩,
  ⟨3569418,3847935⟩,
  ⟨3569328,3847851⟩,
  ⟨3569237,3847767⟩,
  ⟨3569147,3847683⟩,
  ⟨3569057,3847599⟩,
  ⟨3568967,3847515⟩,
  ⟨3568877,3847431⟩,
  ⟨3568787,3847347⟩,
  ⟨3568697,3847263⟩,
  ⟨3568607,3847179⟩,
  ⟨3568517,3847095⟩,
  ⟨3568427,3847011⟩,
  ⟨3568337,3846927⟩,
  ⟨3568247,3846843⟩,
  ⟨3568157,3846759⟩,
  ⟨3568068,3846675⟩,
  ⟨3567978,3846592⟩,
  ⟨3567888,3846508⟩,
  ⟨3567798,3846424⟩,
  ⟨3567708,3846340⟩,
  ⟨3567618,3846256⟩,
  ⟨3567528,3846172⟩,
  ⟨3567438,3846089⟩,
  ⟨3567349,3846005⟩,
  ⟨3567259,3845921⟩,
  ⟨3567169,3845837⟩,
  ⟨3567079,3845753⟩
]

theorem screenA104000Block05824_05856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05824 screenA104000Boundary05856 screenA104000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5824 screenA104000Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05856_05888 : List CellEndpoint := [
  ⟨3566990,3845670⟩,
  ⟨3566900,3845586⟩,
  ⟨3566810,3845502⟩,
  ⟨3566720,3845419⟩,
  ⟨3566631,3845335⟩,
  ⟨3566541,3845251⟩,
  ⟨3566451,3845168⟩,
  ⟨3566362,3845084⟩,
  ⟨3566272,3845000⟩,
  ⟨3566182,3844917⟩,
  ⟨3566093,3844833⟩,
  ⟨3566003,3844749⟩,
  ⟨3565913,3844666⟩,
  ⟨3565824,3844582⟩,
  ⟨3565734,3844499⟩,
  ⟨3565645,3844415⟩,
  ⟨3565555,3844332⟩,
  ⟨3565466,3844248⟩,
  ⟨3565376,3844165⟩,
  ⟨3565287,3844081⟩,
  ⟨3565197,3843998⟩,
  ⟨3565108,3843914⟩,
  ⟨3565018,3843831⟩,
  ⟨3564929,3843747⟩,
  ⟨3564839,3843664⟩,
  ⟨3564750,3843580⟩,
  ⟨3564660,3843497⟩,
  ⟨3564571,3843413⟩,
  ⟨3564481,3843330⟩,
  ⟨3564392,3843247⟩,
  ⟨3564303,3843163⟩,
  ⟨3564213,3843080⟩
]

theorem screenA104000Block05856_05888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05856 screenA104000Boundary05888 screenA104000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5856 screenA104000Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05888_05920 : List CellEndpoint := [
  ⟨3564124,3842997⟩,
  ⟨3564035,3842913⟩,
  ⟨3563945,3842830⟩,
  ⟨3563856,3842747⟩,
  ⟨3563767,3842663⟩,
  ⟨3563678,3842580⟩,
  ⟨3563588,3842497⟩,
  ⟨3563499,3842414⟩,
  ⟨3563410,3842330⟩,
  ⟨3563321,3842247⟩,
  ⟨3563231,3842164⟩,
  ⟨3563142,3842081⟩,
  ⟨3563053,3841998⟩,
  ⟨3562964,3841914⟩,
  ⟨3562875,3841831⟩,
  ⟨3562785,3841748⟩,
  ⟨3562696,3841665⟩,
  ⟨3562607,3841582⟩,
  ⟨3562518,3841499⟩,
  ⟨3562429,3841416⟩,
  ⟨3562340,3841333⟩,
  ⟨3562251,3841249⟩,
  ⟨3562162,3841166⟩,
  ⟨3562073,3841083⟩,
  ⟨3561984,3841000⟩,
  ⟨3561895,3840917⟩,
  ⟨3561806,3840834⟩,
  ⟨3561717,3840751⟩,
  ⟨3561628,3840668⟩,
  ⟨3561539,3840585⟩,
  ⟨3561450,3840502⟩,
  ⟨3561361,3840419⟩
]

theorem screenA104000Block05888_05920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05888 screenA104000Boundary05920 screenA104000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5888 screenA104000Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05920_05952 : List CellEndpoint := [
  ⟨3561272,3840336⟩,
  ⟨3561183,3840254⟩,
  ⟨3561094,3840171⟩,
  ⟨3561005,3840088⟩,
  ⟨3560916,3840005⟩,
  ⟨3560827,3839922⟩,
  ⟨3560739,3839839⟩,
  ⟨3560650,3839756⟩,
  ⟨3560561,3839673⟩,
  ⟨3560472,3839591⟩,
  ⟨3560383,3839508⟩,
  ⟨3560295,3839425⟩,
  ⟨3560206,3839342⟩,
  ⟨3560117,3839259⟩,
  ⟨3560028,3839177⟩,
  ⟨3559940,3839094⟩,
  ⟨3559851,3839011⟩,
  ⟨3559762,3838928⟩,
  ⟨3559673,3838846⟩,
  ⟨3559585,3838763⟩,
  ⟨3559496,3838680⟩,
  ⟨3559407,3838598⟩,
  ⟨3559319,3838515⟩,
  ⟨3559230,3838432⟩,
  ⟨3559141,3838350⟩,
  ⟨3559053,3838267⟩,
  ⟨3558964,3838184⟩,
  ⟨3558876,3838102⟩,
  ⟨3558787,3838019⟩,
  ⟨3558699,3837937⟩,
  ⟨3558610,3837854⟩,
  ⟨3558521,3837771⟩
]

theorem screenA104000Block05920_05952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05920 screenA104000Boundary05952 screenA104000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5920 screenA104000Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05952_05984 : List CellEndpoint := [
  ⟨3558433,3837689⟩,
  ⟨3558344,3837606⟩,
  ⟨3558256,3837524⟩,
  ⟨3558167,3837441⟩,
  ⟨3558079,3837359⟩,
  ⟨3557990,3837276⟩,
  ⟨3557902,3837194⟩,
  ⟨3557814,3837111⟩,
  ⟨3557725,3837029⟩,
  ⟨3557637,3836947⟩,
  ⟨3557548,3836864⟩,
  ⟨3557460,3836782⟩,
  ⟨3557372,3836699⟩,
  ⟨3557283,3836617⟩,
  ⟨3557195,3836535⟩,
  ⟨3557107,3836452⟩,
  ⟨3557018,3836370⟩,
  ⟨3556930,3836288⟩,
  ⟨3556842,3836205⟩,
  ⟨3556753,3836123⟩,
  ⟨3556665,3836041⟩,
  ⟨3556577,3835958⟩,
  ⟨3556489,3835876⟩,
  ⟨3556400,3835794⟩,
  ⟨3556312,3835712⟩,
  ⟨3556224,3835629⟩,
  ⟨3556136,3835547⟩,
  ⟨3556048,3835465⟩,
  ⟨3555959,3835383⟩,
  ⟨3555871,3835300⟩,
  ⟨3555783,3835218⟩,
  ⟨3555695,3835136⟩
]

theorem screenA104000Block05952_05984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05952 screenA104000Boundary05984 screenA104000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5952 screenA104000Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05984_06016 : List CellEndpoint := [
  ⟨3555607,3835054⟩,
  ⟨3555519,3834972⟩,
  ⟨3555431,3834890⟩,
  ⟨3555343,3834808⟩,
  ⟨3555254,3834725⟩,
  ⟨3555166,3834643⟩,
  ⟨3555078,3834561⟩,
  ⟨3554990,3834479⟩,
  ⟨3554902,3834397⟩,
  ⟨3554814,3834315⟩,
  ⟨3554726,3834233⟩,
  ⟨3554638,3834151⟩,
  ⟨3554550,3834069⟩,
  ⟨3554462,3833987⟩,
  ⟨3554374,3833905⟩,
  ⟨3554287,3833823⟩,
  ⟨3554199,3833741⟩,
  ⟨3554111,3833659⟩,
  ⟨3554023,3833577⟩,
  ⟨3553935,3833495⟩,
  ⟨3553847,3833413⟩,
  ⟨3553759,3833332⟩,
  ⟨3553671,3833250⟩,
  ⟨3553584,3833168⟩,
  ⟨3553496,3833086⟩,
  ⟨3553408,3833004⟩,
  ⟨3553320,3832922⟩,
  ⟨3553232,3832840⟩,
  ⟨3553145,3832759⟩,
  ⟨3553057,3832677⟩,
  ⟨3552969,3832595⟩,
  ⟨3552881,3832513⟩
]

theorem screenA104000Block05984_06016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05984 screenA104000Boundary06016 screenA104000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5984 screenA104000Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06016_06048 : List CellEndpoint := [
  ⟨3552794,3832431⟩,
  ⟨3552706,3832350⟩,
  ⟨3552618,3832268⟩,
  ⟨3552531,3832186⟩,
  ⟨3552443,3832104⟩,
  ⟨3552355,3832023⟩,
  ⟨3552268,3831941⟩,
  ⟨3552180,3831859⟩,
  ⟨3552092,3831778⟩,
  ⟨3552005,3831696⟩,
  ⟨3551917,3831614⟩,
  ⟨3551830,3831533⟩,
  ⟨3551742,3831451⟩,
  ⟨3551655,3831370⟩,
  ⟨3551567,3831288⟩,
  ⟨3551479,3831206⟩,
  ⟨3551392,3831125⟩,
  ⟨3551304,3831043⟩,
  ⟨3551217,3830962⟩,
  ⟨3551129,3830880⟩,
  ⟨3551042,3830799⟩,
  ⟨3550955,3830717⟩,
  ⟨3550867,3830636⟩,
  ⟨3550780,3830554⟩,
  ⟨3550692,3830473⟩,
  ⟨3550605,3830391⟩,
  ⟨3550517,3830310⟩,
  ⟨3550430,3830228⟩,
  ⟨3550343,3830147⟩,
  ⟨3550255,3830065⟩,
  ⟨3550168,3829984⟩,
  ⟨3550081,3829903⟩
]

theorem screenA104000Block06016_06048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06016 screenA104000Boundary06048 screenA104000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6016 screenA104000Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06048_06080 : List CellEndpoint := [
  ⟨3549993,3829821⟩,
  ⟨3549906,3829740⟩,
  ⟨3549819,3829659⟩,
  ⟨3549731,3829577⟩,
  ⟨3549644,3829496⟩,
  ⟨3549557,3829415⟩,
  ⟨3549470,3829333⟩,
  ⟨3549382,3829252⟩,
  ⟨3549295,3829171⟩,
  ⟨3549208,3829089⟩,
  ⟨3549121,3829008⟩,
  ⟨3549033,3828927⟩,
  ⟨3548946,3828846⟩,
  ⟨3548859,3828764⟩,
  ⟨3548772,3828683⟩,
  ⟨3548685,3828602⟩,
  ⟨3548598,3828521⟩,
  ⟨3548511,3828440⟩,
  ⟨3548423,3828358⟩,
  ⟨3548336,3828277⟩,
  ⟨3548249,3828196⟩,
  ⟨3548162,3828115⟩,
  ⟨3548075,3828034⟩,
  ⟨3547988,3827953⟩,
  ⟨3547901,3827872⟩,
  ⟨3547814,3827791⟩,
  ⟨3547727,3827709⟩,
  ⟨3547640,3827628⟩,
  ⟨3547553,3827547⟩,
  ⟨3547466,3827466⟩,
  ⟨3547379,3827385⟩,
  ⟨3547292,3827304⟩
]

theorem screenA104000Block06048_06080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06048 screenA104000Boundary06080 screenA104000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6048 screenA104000Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06080_06112 : List CellEndpoint := [
  ⟨3547205,3827223⟩,
  ⟨3547118,3827142⟩,
  ⟨3547031,3827061⟩,
  ⟨3546945,3826980⟩,
  ⟨3546858,3826899⟩,
  ⟨3546771,3826818⟩,
  ⟨3546684,3826737⟩,
  ⟨3546597,3826657⟩,
  ⟨3546510,3826576⟩,
  ⟨3546423,3826495⟩,
  ⟨3546337,3826414⟩,
  ⟨3546250,3826333⟩,
  ⟨3546163,3826252⟩,
  ⟨3546076,3826171⟩,
  ⟨3545990,3826090⟩,
  ⟨3545903,3826010⟩,
  ⟨3545816,3825929⟩,
  ⟨3545729,3825848⟩,
  ⟨3545643,3825767⟩,
  ⟨3545556,3825686⟩,
  ⟨3545469,3825606⟩,
  ⟨3545383,3825525⟩,
  ⟨3545296,3825444⟩,
  ⟨3545209,3825363⟩,
  ⟨3545123,3825283⟩,
  ⟨3545036,3825202⟩,
  ⟨3544949,3825121⟩,
  ⟨3544863,3825041⟩,
  ⟨3544776,3824960⟩,
  ⟨3544690,3824879⟩,
  ⟨3544603,3824799⟩,
  ⟨3544516,3824718⟩
]

theorem screenA104000Block06080_06112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06080 screenA104000Boundary06112 screenA104000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6080 screenA104000Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06112_06144 : List CellEndpoint := [
  ⟨3544430,3824637⟩,
  ⟨3544343,3824557⟩,
  ⟨3544257,3824476⟩,
  ⟨3544170,3824396⟩,
  ⟨3544084,3824315⟩,
  ⟨3543997,3824234⟩,
  ⟨3543911,3824154⟩,
  ⟨3543825,3824073⟩,
  ⟨3543738,3823993⟩,
  ⟨3543652,3823912⟩,
  ⟨3543565,3823832⟩,
  ⟨3543479,3823751⟩,
  ⟨3543392,3823671⟩,
  ⟨3543306,3823590⟩,
  ⟨3543220,3823510⟩,
  ⟨3543133,3823429⟩,
  ⟨3543047,3823349⟩,
  ⟨3542961,3823268⟩,
  ⟨3542874,3823188⟩,
  ⟨3542788,3823108⟩,
  ⟨3542702,3823027⟩,
  ⟨3542615,3822947⟩,
  ⟨3542529,3822866⟩,
  ⟨3542443,3822786⟩,
  ⟨3542357,3822706⟩,
  ⟨3542270,3822625⟩,
  ⟨3542184,3822545⟩,
  ⟨3542098,3822465⟩,
  ⟨3542012,3822384⟩,
  ⟨3541925,3822304⟩,
  ⟨3541839,3822224⟩,
  ⟨3541753,3822144⟩
]

theorem screenA104000Block06112_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06112 screenA104000Boundary06144 screenA104000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6112 screenA104000Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05632_05696 : List CellEndpoint := screenA104000Rows05632_05664++screenA104000Rows05664_05696
theorem screenA104000Block05632_05696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05632 screenA104000Boundary05696 screenA104000Rows05632_05696 :=
  screenA104000Block05632_05664.append screenA104000Block05664_05696

def screenA104000Rows05696_05760 : List CellEndpoint := screenA104000Rows05696_05728++screenA104000Rows05728_05760
theorem screenA104000Block05696_05760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05696 screenA104000Boundary05760 screenA104000Rows05696_05760 :=
  screenA104000Block05696_05728.append screenA104000Block05728_05760

def screenA104000Rows05632_05760 : List CellEndpoint := screenA104000Rows05632_05696++screenA104000Rows05696_05760
theorem screenA104000Block05632_05760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05632 screenA104000Boundary05760 screenA104000Rows05632_05760 :=
  screenA104000Block05632_05696.append screenA104000Block05696_05760

def screenA104000Rows05760_05824 : List CellEndpoint := screenA104000Rows05760_05792++screenA104000Rows05792_05824
theorem screenA104000Block05760_05824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05760 screenA104000Boundary05824 screenA104000Rows05760_05824 :=
  screenA104000Block05760_05792.append screenA104000Block05792_05824

def screenA104000Rows05824_05888 : List CellEndpoint := screenA104000Rows05824_05856++screenA104000Rows05856_05888
theorem screenA104000Block05824_05888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05824 screenA104000Boundary05888 screenA104000Rows05824_05888 :=
  screenA104000Block05824_05856.append screenA104000Block05856_05888

def screenA104000Rows05760_05888 : List CellEndpoint := screenA104000Rows05760_05824++screenA104000Rows05824_05888
theorem screenA104000Block05760_05888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05760 screenA104000Boundary05888 screenA104000Rows05760_05888 :=
  screenA104000Block05760_05824.append screenA104000Block05824_05888

def screenA104000Rows05632_05888 : List CellEndpoint := screenA104000Rows05632_05760++screenA104000Rows05760_05888
theorem screenA104000Block05632_05888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05632 screenA104000Boundary05888 screenA104000Rows05632_05888 :=
  screenA104000Block05632_05760.append screenA104000Block05760_05888

def screenA104000Rows05888_05952 : List CellEndpoint := screenA104000Rows05888_05920++screenA104000Rows05920_05952
theorem screenA104000Block05888_05952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05888 screenA104000Boundary05952 screenA104000Rows05888_05952 :=
  screenA104000Block05888_05920.append screenA104000Block05920_05952

def screenA104000Rows05952_06016 : List CellEndpoint := screenA104000Rows05952_05984++screenA104000Rows05984_06016
theorem screenA104000Block05952_06016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05952 screenA104000Boundary06016 screenA104000Rows05952_06016 :=
  screenA104000Block05952_05984.append screenA104000Block05984_06016

def screenA104000Rows05888_06016 : List CellEndpoint := screenA104000Rows05888_05952++screenA104000Rows05952_06016
theorem screenA104000Block05888_06016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05888 screenA104000Boundary06016 screenA104000Rows05888_06016 :=
  screenA104000Block05888_05952.append screenA104000Block05952_06016

def screenA104000Rows06016_06080 : List CellEndpoint := screenA104000Rows06016_06048++screenA104000Rows06048_06080
theorem screenA104000Block06016_06080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06016 screenA104000Boundary06080 screenA104000Rows06016_06080 :=
  screenA104000Block06016_06048.append screenA104000Block06048_06080

def screenA104000Rows06080_06144 : List CellEndpoint := screenA104000Rows06080_06112++screenA104000Rows06112_06144
theorem screenA104000Block06080_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06080 screenA104000Boundary06144 screenA104000Rows06080_06144 :=
  screenA104000Block06080_06112.append screenA104000Block06112_06144

def screenA104000Rows06016_06144 : List CellEndpoint := screenA104000Rows06016_06080++screenA104000Rows06080_06144
theorem screenA104000Block06016_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06016 screenA104000Boundary06144 screenA104000Rows06016_06144 :=
  screenA104000Block06016_06080.append screenA104000Block06080_06144

def screenA104000Rows05888_06144 : List CellEndpoint := screenA104000Rows05888_06016++screenA104000Rows06016_06144
theorem screenA104000Block05888_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05888 screenA104000Boundary06144 screenA104000Rows05888_06144 :=
  screenA104000Block05888_06016.append screenA104000Block06016_06144

def screenA104000Rows05632_06144 : List CellEndpoint := screenA104000Rows05632_05888++screenA104000Rows05888_06144
theorem screenA104000Block05632_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05632 screenA104000Boundary06144 screenA104000Rows05632_06144 :=
  screenA104000Block05632_05888.append screenA104000Block05888_06144

end V8.RealModel.ScreenGrid
