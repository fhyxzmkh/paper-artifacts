import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows07168_07200 : List CellEndpoint := [
  ⟨3679098,3950706⟩,
  ⟨3679026,3950639⟩,
  ⟨3678955,3950573⟩,
  ⟨3678884,3950506⟩,
  ⟨3678812,3950439⟩,
  ⟨3678741,3950372⟩,
  ⟨3678670,3950306⟩,
  ⟨3678598,3950239⟩,
  ⟨3678527,3950172⟩,
  ⟨3678456,3950105⟩,
  ⟨3678384,3950039⟩,
  ⟨3678313,3949972⟩,
  ⟨3678242,3949905⟩,
  ⟨3678171,3949839⟩,
  ⟨3678099,3949772⟩,
  ⟨3678028,3949705⟩,
  ⟨3677957,3949639⟩,
  ⟨3677886,3949572⟩,
  ⟨3677814,3949506⟩,
  ⟨3677743,3949439⟩,
  ⟨3677672,3949372⟩,
  ⟨3677601,3949306⟩,
  ⟨3677529,3949239⟩,
  ⟨3677458,3949173⟩,
  ⟨3677387,3949106⟩,
  ⟨3677316,3949039⟩,
  ⟨3677245,3948973⟩,
  ⟨3677174,3948906⟩,
  ⟨3677102,3948840⟩,
  ⟨3677031,3948773⟩,
  ⟨3676960,3948707⟩,
  ⟨3676889,3948640⟩
]

theorem screenA230300Block07168_07200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary07200 screenA230300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7168 screenA230300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07200_07232 : List CellEndpoint := [
  ⟨3676818,3948574⟩,
  ⟨3676747,3948507⟩,
  ⟨3676676,3948441⟩,
  ⟨3676605,3948374⟩,
  ⟨3676534,3948308⟩,
  ⟨3676463,3948241⟩,
  ⟨3676391,3948175⟩,
  ⟨3676320,3948108⟩,
  ⟨3676249,3948042⟩,
  ⟨3676178,3947975⟩,
  ⟨3676107,3947909⟩,
  ⟨3676036,3947843⟩,
  ⟨3675965,3947776⟩,
  ⟨3675894,3947710⟩,
  ⟨3675823,3947643⟩,
  ⟨3675752,3947577⟩,
  ⟨3675681,3947511⟩,
  ⟨3675610,3947444⟩,
  ⟨3675539,3947378⟩,
  ⟨3675468,3947311⟩,
  ⟨3675397,3947245⟩,
  ⟨3675326,3947179⟩,
  ⟨3675255,3947112⟩,
  ⟨3675185,3947046⟩,
  ⟨3675114,3946980⟩,
  ⟨3675043,3946913⟩,
  ⟨3674972,3946847⟩,
  ⟨3674901,3946781⟩,
  ⟨3674830,3946715⟩,
  ⟨3674759,3946648⟩,
  ⟨3674688,3946582⟩,
  ⟨3674617,3946516⟩
]

theorem screenA230300Block07200_07232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07200 screenA230300Boundary07232 screenA230300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7200 screenA230300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07232_07264 : List CellEndpoint := [
  ⟨3674547,3946450⟩,
  ⟨3674476,3946383⟩,
  ⟨3674405,3946317⟩,
  ⟨3674334,3946251⟩,
  ⟨3674263,3946185⟩,
  ⟨3674193,3946118⟩,
  ⟨3674122,3946052⟩,
  ⟨3674051,3945986⟩,
  ⟨3673980,3945920⟩,
  ⟨3673909,3945854⟩,
  ⟨3673839,3945788⟩,
  ⟨3673768,3945721⟩,
  ⟨3673697,3945655⟩,
  ⟨3673626,3945589⟩,
  ⟨3673556,3945523⟩,
  ⟨3673485,3945457⟩,
  ⟨3673414,3945391⟩,
  ⟨3673344,3945325⟩,
  ⟨3673273,3945258⟩,
  ⟨3673202,3945192⟩,
  ⟨3673131,3945126⟩,
  ⟨3673061,3945060⟩,
  ⟨3672990,3944994⟩,
  ⟨3672919,3944928⟩,
  ⟨3672849,3944862⟩,
  ⟨3672778,3944796⟩,
  ⟨3672708,3944730⟩,
  ⟨3672637,3944664⟩,
  ⟨3672566,3944598⟩,
  ⟨3672496,3944532⟩,
  ⟨3672425,3944466⟩,
  ⟨3672355,3944400⟩
]

theorem screenA230300Block07232_07264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07232 screenA230300Boundary07264 screenA230300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7232 screenA230300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07264_07296 : List CellEndpoint := [
  ⟨3672284,3944334⟩,
  ⟨3672213,3944268⟩,
  ⟨3672143,3944202⟩,
  ⟨3672072,3944136⟩,
  ⟨3672002,3944070⟩,
  ⟨3671931,3944004⟩,
  ⟨3671861,3943938⟩,
  ⟨3671790,3943872⟩,
  ⟨3671720,3943806⟩,
  ⟨3671649,3943740⟩,
  ⟨3671579,3943674⟩,
  ⟨3671508,3943609⟩,
  ⟨3671438,3943543⟩,
  ⟨3671367,3943477⟩,
  ⟨3671297,3943411⟩,
  ⟨3671226,3943345⟩,
  ⟨3671156,3943279⟩,
  ⟨3671085,3943213⟩,
  ⟨3671015,3943147⟩,
  ⟨3670945,3943082⟩,
  ⟨3670874,3943016⟩,
  ⟨3670804,3942950⟩,
  ⟨3670733,3942884⟩,
  ⟨3670663,3942818⟩,
  ⟨3670593,3942753⟩,
  ⟨3670522,3942687⟩,
  ⟨3670452,3942621⟩,
  ⟨3670382,3942555⟩,
  ⟨3670311,3942489⟩,
  ⟨3670241,3942424⟩,
  ⟨3670171,3942358⟩,
  ⟨3670100,3942292⟩
]

theorem screenA230300Block07264_07296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07264 screenA230300Boundary07296 screenA230300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7264 screenA230300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07296_07328 : List CellEndpoint := [
  ⟨3670030,3942226⟩,
  ⟨3669960,3942161⟩,
  ⟨3669889,3942095⟩,
  ⟨3669819,3942029⟩,
  ⟨3669749,3941964⟩,
  ⟨3669679,3941898⟩,
  ⟨3669608,3941832⟩,
  ⟨3669538,3941767⟩,
  ⟨3669468,3941701⟩,
  ⟨3669398,3941635⟩,
  ⟨3669327,3941570⟩,
  ⟨3669257,3941504⟩,
  ⟨3669187,3941438⟩,
  ⟨3669117,3941373⟩,
  ⟨3669046,3941307⟩,
  ⟨3668976,3941241⟩,
  ⟨3668906,3941176⟩,
  ⟨3668836,3941110⟩,
  ⟨3668766,3941045⟩,
  ⟨3668696,3940979⟩,
  ⟨3668625,3940913⟩,
  ⟨3668555,3940848⟩,
  ⟨3668485,3940782⟩,
  ⟨3668415,3940717⟩,
  ⟨3668345,3940651⟩,
  ⟨3668275,3940586⟩,
  ⟨3668205,3940520⟩,
  ⟨3668135,3940455⟩,
  ⟨3668065,3940389⟩,
  ⟨3667994,3940324⟩,
  ⟨3667924,3940258⟩,
  ⟨3667854,3940193⟩
]

theorem screenA230300Block07296_07328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07296 screenA230300Boundary07328 screenA230300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7296 screenA230300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07328_07360 : List CellEndpoint := [
  ⟨3667784,3940127⟩,
  ⟨3667714,3940062⟩,
  ⟨3667644,3939996⟩,
  ⟨3667574,3939931⟩,
  ⟨3667504,3939865⟩,
  ⟨3667434,3939800⟩,
  ⟨3667364,3939735⟩,
  ⟨3667294,3939669⟩,
  ⟨3667224,3939604⟩,
  ⟨3667154,3939538⟩,
  ⟨3667084,3939473⟩,
  ⟨3667014,3939408⟩,
  ⟨3666944,3939342⟩,
  ⟨3666874,3939277⟩,
  ⟨3666804,3939211⟩,
  ⟨3666734,3939146⟩,
  ⟨3666665,3939081⟩,
  ⟨3666595,3939015⟩,
  ⟨3666525,3938950⟩,
  ⟨3666455,3938885⟩,
  ⟨3666385,3938819⟩,
  ⟨3666315,3938754⟩,
  ⟨3666245,3938689⟩,
  ⟨3666175,3938623⟩,
  ⟨3666105,3938558⟩,
  ⟨3666036,3938493⟩,
  ⟨3665966,3938428⟩,
  ⟨3665896,3938362⟩,
  ⟨3665826,3938297⟩,
  ⟨3665756,3938232⟩,
  ⟨3665686,3938167⟩,
  ⟨3665617,3938101⟩
]

theorem screenA230300Block07328_07360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07328 screenA230300Boundary07360 screenA230300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7328 screenA230300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07360_07392 : List CellEndpoint := [
  ⟨3665547,3938036⟩,
  ⟨3665477,3937971⟩,
  ⟨3665407,3937906⟩,
  ⟨3665338,3937841⟩,
  ⟨3665268,3937775⟩,
  ⟨3665198,3937710⟩,
  ⟨3665128,3937645⟩,
  ⟨3665059,3937580⟩,
  ⟨3664989,3937515⟩,
  ⟨3664919,3937450⟩,
  ⟨3664849,3937384⟩,
  ⟨3664780,3937319⟩,
  ⟨3664710,3937254⟩,
  ⟨3664640,3937189⟩,
  ⟨3664571,3937124⟩,
  ⟨3664501,3937059⟩,
  ⟨3664431,3936994⟩,
  ⟨3664362,3936929⟩,
  ⟨3664292,3936864⟩,
  ⟨3664222,3936798⟩,
  ⟨3664153,3936733⟩,
  ⟨3664083,3936668⟩,
  ⟨3664014,3936603⟩,
  ⟨3663944,3936538⟩,
  ⟨3663874,3936473⟩,
  ⟨3663805,3936408⟩,
  ⟨3663735,3936343⟩,
  ⟨3663666,3936278⟩,
  ⟨3663596,3936213⟩,
  ⟨3663527,3936148⟩,
  ⟨3663457,3936083⟩,
  ⟨3663387,3936018⟩
]

theorem screenA230300Block07360_07392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07360 screenA230300Boundary07392 screenA230300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7360 screenA230300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07392_07424 : List CellEndpoint := [
  ⟨3663318,3935953⟩,
  ⟨3663248,3935888⟩,
  ⟨3663179,3935823⟩,
  ⟨3663109,3935758⟩,
  ⟨3663040,3935693⟩,
  ⟨3662970,3935628⟩,
  ⟨3662901,3935564⟩,
  ⟨3662831,3935499⟩,
  ⟨3662762,3935434⟩,
  ⟨3662693,3935369⟩,
  ⟨3662623,3935304⟩,
  ⟨3662554,3935239⟩,
  ⟨3662484,3935174⟩,
  ⟨3662415,3935109⟩,
  ⟨3662345,3935044⟩,
  ⟨3662276,3934980⟩,
  ⟨3662207,3934915⟩,
  ⟨3662137,3934850⟩,
  ⟨3662068,3934785⟩,
  ⟨3661998,3934720⟩,
  ⟨3661929,3934655⟩,
  ⟨3661860,3934591⟩,
  ⟨3661790,3934526⟩,
  ⟨3661721,3934461⟩,
  ⟨3661652,3934396⟩,
  ⟨3661582,3934331⟩,
  ⟨3661513,3934267⟩,
  ⟨3661444,3934202⟩,
  ⟨3661374,3934137⟩,
  ⟨3661305,3934072⟩,
  ⟨3661236,3934008⟩,
  ⟨3661167,3933943⟩
]

theorem screenA230300Block07392_07424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07392 screenA230300Boundary07424 screenA230300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7392 screenA230300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07424_07456 : List CellEndpoint := [
  ⟨3661097,3933878⟩,
  ⟨3661028,3933814⟩,
  ⟨3660959,3933749⟩,
  ⟨3660889,3933684⟩,
  ⟨3660820,3933619⟩,
  ⟨3660751,3933555⟩,
  ⟨3660682,3933490⟩,
  ⟨3660613,3933425⟩,
  ⟨3660543,3933361⟩,
  ⟨3660474,3933296⟩,
  ⟨3660405,3933231⟩,
  ⟨3660336,3933167⟩,
  ⟨3660267,3933102⟩,
  ⟨3660197,3933038⟩,
  ⟨3660128,3932973⟩,
  ⟨3660059,3932908⟩,
  ⟨3659990,3932844⟩,
  ⟨3659921,3932779⟩,
  ⟨3659852,3932715⟩,
  ⟨3659782,3932650⟩,
  ⟨3659713,3932585⟩,
  ⟨3659644,3932521⟩,
  ⟨3659575,3932456⟩,
  ⟨3659506,3932392⟩,
  ⟨3659437,3932327⟩,
  ⟨3659368,3932263⟩,
  ⟨3659299,3932198⟩,
  ⟨3659230,3932134⟩,
  ⟨3659161,3932069⟩,
  ⟨3659092,3932005⟩,
  ⟨3659023,3931940⟩,
  ⟨3658954,3931876⟩
]

theorem screenA230300Block07424_07456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07424 screenA230300Boundary07456 screenA230300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7424 screenA230300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07456_07488 : List CellEndpoint := [
  ⟨3658885,3931811⟩,
  ⟨3658816,3931747⟩,
  ⟨3658747,3931682⟩,
  ⟨3658678,3931618⟩,
  ⟨3658609,3931553⟩,
  ⟨3658540,3931489⟩,
  ⟨3658471,3931425⟩,
  ⟨3658402,3931360⟩,
  ⟨3658333,3931296⟩,
  ⟨3658264,3931231⟩,
  ⟨3658195,3931167⟩,
  ⟨3658126,3931103⟩,
  ⟨3658057,3931038⟩,
  ⟨3657988,3930974⟩,
  ⟨3657919,3930909⟩,
  ⟨3657850,3930845⟩,
  ⟨3657781,3930781⟩,
  ⟨3657712,3930716⟩,
  ⟨3657644,3930652⟩,
  ⟨3657575,3930588⟩,
  ⟨3657506,3930523⟩,
  ⟨3657437,3930459⟩,
  ⟨3657368,3930395⟩,
  ⟨3657299,3930330⟩,
  ⟨3657230,3930266⟩,
  ⟨3657162,3930202⟩,
  ⟨3657093,3930138⟩,
  ⟨3657024,3930073⟩,
  ⟨3656955,3930009⟩,
  ⟨3656886,3929945⟩,
  ⟨3656818,3929881⟩,
  ⟨3656749,3929816⟩
]

theorem screenA230300Block07456_07488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07456 screenA230300Boundary07488 screenA230300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7456 screenA230300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07488_07520 : List CellEndpoint := [
  ⟨3656680,3929752⟩,
  ⟨3656611,3929688⟩,
  ⟨3656543,3929624⟩,
  ⟨3656474,3929559⟩,
  ⟨3656405,3929495⟩,
  ⟨3656336,3929431⟩,
  ⟨3656268,3929367⟩,
  ⟨3656199,3929303⟩,
  ⟨3656130,3929239⟩,
  ⟨3656061,3929174⟩,
  ⟨3655993,3929110⟩,
  ⟨3655924,3929046⟩,
  ⟨3655855,3928982⟩,
  ⟨3655787,3928918⟩,
  ⟨3655718,3928854⟩,
  ⟨3655649,3928790⟩,
  ⟨3655581,3928725⟩,
  ⟨3655512,3928661⟩,
  ⟨3655444,3928597⟩,
  ⟨3655375,3928533⟩,
  ⟨3655306,3928469⟩,
  ⟨3655238,3928405⟩,
  ⟨3655169,3928341⟩,
  ⟨3655100,3928277⟩,
  ⟨3655032,3928213⟩,
  ⟨3654963,3928149⟩,
  ⟨3654895,3928085⟩,
  ⟨3654826,3928021⟩,
  ⟨3654758,3927957⟩,
  ⟨3654689,3927893⟩,
  ⟨3654621,3927829⟩,
  ⟨3654552,3927765⟩
]

theorem screenA230300Block07488_07520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07488 screenA230300Boundary07520 screenA230300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7488 screenA230300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07520_07552 : List CellEndpoint := [
  ⟨3654484,3927701⟩,
  ⟨3654415,3927637⟩,
  ⟨3654347,3927573⟩,
  ⟨3654278,3927509⟩,
  ⟨3654210,3927445⟩,
  ⟨3654141,3927381⟩,
  ⟨3654073,3927317⟩,
  ⟨3654004,3927253⟩,
  ⟨3653936,3927189⟩,
  ⟨3653867,3927125⟩,
  ⟨3653799,3927061⟩,
  ⟨3653730,3926997⟩,
  ⟨3653662,3926934⟩,
  ⟨3653593,3926870⟩,
  ⟨3653525,3926806⟩,
  ⟨3653457,3926742⟩,
  ⟨3653388,3926678⟩,
  ⟨3653320,3926614⟩,
  ⟨3653252,3926550⟩,
  ⟨3653183,3926486⟩,
  ⟨3653115,3926423⟩,
  ⟨3653046,3926359⟩,
  ⟨3652978,3926295⟩,
  ⟨3652910,3926231⟩,
  ⟨3652841,3926167⟩,
  ⟨3652773,3926104⟩,
  ⟨3652705,3926040⟩,
  ⟨3652636,3925976⟩,
  ⟨3652568,3925912⟩,
  ⟨3652500,3925848⟩,
  ⟨3652432,3925785⟩,
  ⟨3652363,3925721⟩
]

theorem screenA230300Block07520_07552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07520 screenA230300Boundary07552 screenA230300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7520 screenA230300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07552_07584 : List CellEndpoint := [
  ⟨3652295,3925657⟩,
  ⟨3652227,3925593⟩,
  ⟨3652158,3925530⟩,
  ⟨3652090,3925466⟩,
  ⟨3652022,3925402⟩,
  ⟨3651954,3925339⟩,
  ⟨3651886,3925275⟩,
  ⟨3651817,3925211⟩,
  ⟨3651749,3925148⟩,
  ⟨3651681,3925084⟩,
  ⟨3651613,3925020⟩,
  ⟨3651545,3924956⟩,
  ⟨3651476,3924893⟩,
  ⟨3651408,3924829⟩,
  ⟨3651340,3924766⟩,
  ⟨3651272,3924702⟩,
  ⟨3651204,3924638⟩,
  ⟨3651136,3924575⟩,
  ⟨3651067,3924511⟩,
  ⟨3650999,3924447⟩,
  ⟨3650931,3924384⟩,
  ⟨3650863,3924320⟩,
  ⟨3650795,3924257⟩,
  ⟨3650727,3924193⟩,
  ⟨3650659,3924130⟩,
  ⟨3650591,3924066⟩,
  ⟨3650523,3924002⟩,
  ⟨3650455,3923939⟩,
  ⟨3650386,3923875⟩,
  ⟨3650318,3923812⟩,
  ⟨3650250,3923748⟩,
  ⟨3650182,3923685⟩
]

theorem screenA230300Block07552_07584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07552 screenA230300Boundary07584 screenA230300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7552 screenA230300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07584_07616 : List CellEndpoint := [
  ⟨3650114,3923621⟩,
  ⟨3650046,3923558⟩,
  ⟨3649978,3923494⟩,
  ⟨3649910,3923431⟩,
  ⟨3649842,3923367⟩,
  ⟨3649774,3923304⟩,
  ⟨3649706,3923240⟩,
  ⟨3649638,3923177⟩,
  ⟨3649570,3923114⟩,
  ⟨3649502,3923050⟩,
  ⟨3649434,3922987⟩,
  ⟨3649367,3922923⟩,
  ⟨3649299,3922860⟩,
  ⟨3649231,3922796⟩,
  ⟨3649163,3922733⟩,
  ⟨3649095,3922670⟩,
  ⟨3649027,3922606⟩,
  ⟨3648959,3922543⟩,
  ⟨3648891,3922479⟩,
  ⟨3648823,3922416⟩,
  ⟨3648755,3922353⟩,
  ⟨3648688,3922289⟩,
  ⟨3648620,3922226⟩,
  ⟨3648552,3922163⟩,
  ⟨3648484,3922099⟩,
  ⟨3648416,3922036⟩,
  ⟨3648348,3921973⟩,
  ⟨3648280,3921909⟩,
  ⟨3648213,3921846⟩,
  ⟨3648145,3921783⟩,
  ⟨3648077,3921720⟩,
  ⟨3648009,3921656⟩
]

theorem screenA230300Block07584_07616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07584 screenA230300Boundary07616 screenA230300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7584 screenA230300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07616_07648 : List CellEndpoint := [
  ⟨3647941,3921593⟩,
  ⟨3647874,3921530⟩,
  ⟨3647806,3921467⟩,
  ⟨3647738,3921403⟩,
  ⟨3647670,3921340⟩,
  ⟨3647603,3921277⟩,
  ⟨3647535,3921214⟩,
  ⟨3647467,3921150⟩,
  ⟨3647399,3921087⟩,
  ⟨3647332,3921024⟩,
  ⟨3647264,3920961⟩,
  ⟨3647196,3920898⟩,
  ⟨3647129,3920834⟩,
  ⟨3647061,3920771⟩,
  ⟨3646993,3920708⟩,
  ⟨3646926,3920645⟩,
  ⟨3646858,3920582⟩,
  ⟨3646790,3920519⟩,
  ⟨3646723,3920455⟩,
  ⟨3646655,3920392⟩,
  ⟨3646587,3920329⟩,
  ⟨3646520,3920266⟩,
  ⟨3646452,3920203⟩,
  ⟨3646384,3920140⟩,
  ⟨3646317,3920077⟩,
  ⟨3646249,3920014⟩,
  ⟨3646182,3919951⟩,
  ⟨3646114,3919888⟩,
  ⟨3646047,3919825⟩,
  ⟨3645979,3919761⟩,
  ⟨3645911,3919698⟩,
  ⟨3645844,3919635⟩
]

theorem screenA230300Block07616_07648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07616 screenA230300Boundary07648 screenA230300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7616 screenA230300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07648_07680 : List CellEndpoint := [
  ⟨3645776,3919572⟩,
  ⟨3645709,3919509⟩,
  ⟨3645641,3919446⟩,
  ⟨3645574,3919383⟩,
  ⟨3645506,3919320⟩,
  ⟨3645439,3919257⟩,
  ⟨3645371,3919194⟩,
  ⟨3645304,3919131⟩,
  ⟨3645236,3919068⟩,
  ⟨3645169,3919005⟩,
  ⟨3645101,3918942⟩,
  ⟨3645034,3918879⟩,
  ⟨3644966,3918817⟩,
  ⟨3644899,3918754⟩,
  ⟨3644832,3918691⟩,
  ⟨3644764,3918628⟩,
  ⟨3644697,3918565⟩,
  ⟨3644629,3918502⟩,
  ⟨3644562,3918439⟩,
  ⟨3644494,3918376⟩,
  ⟨3644427,3918313⟩,
  ⟨3644360,3918250⟩,
  ⟨3644292,3918188⟩,
  ⟨3644225,3918125⟩,
  ⟨3644158,3918062⟩,
  ⟨3644090,3917999⟩,
  ⟨3644023,3917936⟩,
  ⟨3643956,3917873⟩,
  ⟨3643888,3917810⟩,
  ⟨3643821,3917748⟩,
  ⟨3643754,3917685⟩,
  ⟨3643686,3917622⟩
]

theorem screenA230300Block07648_07680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07648 screenA230300Boundary07680 screenA230300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7648 screenA230300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07168_07232 : List CellEndpoint := screenA230300Rows07168_07200++screenA230300Rows07200_07232
theorem screenA230300Block07168_07232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary07232 screenA230300Rows07168_07232 :=
  screenA230300Block07168_07200.append screenA230300Block07200_07232

def screenA230300Rows07232_07296 : List CellEndpoint := screenA230300Rows07232_07264++screenA230300Rows07264_07296
theorem screenA230300Block07232_07296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07232 screenA230300Boundary07296 screenA230300Rows07232_07296 :=
  screenA230300Block07232_07264.append screenA230300Block07264_07296

def screenA230300Rows07168_07296 : List CellEndpoint := screenA230300Rows07168_07232++screenA230300Rows07232_07296
theorem screenA230300Block07168_07296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary07296 screenA230300Rows07168_07296 :=
  screenA230300Block07168_07232.append screenA230300Block07232_07296

def screenA230300Rows07296_07360 : List CellEndpoint := screenA230300Rows07296_07328++screenA230300Rows07328_07360
theorem screenA230300Block07296_07360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07296 screenA230300Boundary07360 screenA230300Rows07296_07360 :=
  screenA230300Block07296_07328.append screenA230300Block07328_07360

def screenA230300Rows07360_07424 : List CellEndpoint := screenA230300Rows07360_07392++screenA230300Rows07392_07424
theorem screenA230300Block07360_07424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07360 screenA230300Boundary07424 screenA230300Rows07360_07424 :=
  screenA230300Block07360_07392.append screenA230300Block07392_07424

def screenA230300Rows07296_07424 : List CellEndpoint := screenA230300Rows07296_07360++screenA230300Rows07360_07424
theorem screenA230300Block07296_07424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07296 screenA230300Boundary07424 screenA230300Rows07296_07424 :=
  screenA230300Block07296_07360.append screenA230300Block07360_07424

def screenA230300Rows07168_07424 : List CellEndpoint := screenA230300Rows07168_07296++screenA230300Rows07296_07424
theorem screenA230300Block07168_07424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary07424 screenA230300Rows07168_07424 :=
  screenA230300Block07168_07296.append screenA230300Block07296_07424

def screenA230300Rows07424_07488 : List CellEndpoint := screenA230300Rows07424_07456++screenA230300Rows07456_07488
theorem screenA230300Block07424_07488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07424 screenA230300Boundary07488 screenA230300Rows07424_07488 :=
  screenA230300Block07424_07456.append screenA230300Block07456_07488

def screenA230300Rows07488_07552 : List CellEndpoint := screenA230300Rows07488_07520++screenA230300Rows07520_07552
theorem screenA230300Block07488_07552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07488 screenA230300Boundary07552 screenA230300Rows07488_07552 :=
  screenA230300Block07488_07520.append screenA230300Block07520_07552

def screenA230300Rows07424_07552 : List CellEndpoint := screenA230300Rows07424_07488++screenA230300Rows07488_07552
theorem screenA230300Block07424_07552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07424 screenA230300Boundary07552 screenA230300Rows07424_07552 :=
  screenA230300Block07424_07488.append screenA230300Block07488_07552

def screenA230300Rows07552_07616 : List CellEndpoint := screenA230300Rows07552_07584++screenA230300Rows07584_07616
theorem screenA230300Block07552_07616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07552 screenA230300Boundary07616 screenA230300Rows07552_07616 :=
  screenA230300Block07552_07584.append screenA230300Block07584_07616

def screenA230300Rows07616_07680 : List CellEndpoint := screenA230300Rows07616_07648++screenA230300Rows07648_07680
theorem screenA230300Block07616_07680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07616 screenA230300Boundary07680 screenA230300Rows07616_07680 :=
  screenA230300Block07616_07648.append screenA230300Block07648_07680

def screenA230300Rows07552_07680 : List CellEndpoint := screenA230300Rows07552_07616++screenA230300Rows07616_07680
theorem screenA230300Block07552_07680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07552 screenA230300Boundary07680 screenA230300Rows07552_07680 :=
  screenA230300Block07552_07616.append screenA230300Block07616_07680

def screenA230300Rows07424_07680 : List CellEndpoint := screenA230300Rows07424_07552++screenA230300Rows07552_07680
theorem screenA230300Block07424_07680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07424 screenA230300Boundary07680 screenA230300Rows07424_07680 :=
  screenA230300Block07424_07552.append screenA230300Block07552_07680

def screenA230300Rows07168_07680 : List CellEndpoint := screenA230300Rows07168_07424++screenA230300Rows07424_07680
theorem screenA230300Block07168_07680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary07680 screenA230300Rows07168_07680 :=
  screenA230300Block07168_07424.append screenA230300Block07424_07680

end V8.RealModel.ScreenGrid
