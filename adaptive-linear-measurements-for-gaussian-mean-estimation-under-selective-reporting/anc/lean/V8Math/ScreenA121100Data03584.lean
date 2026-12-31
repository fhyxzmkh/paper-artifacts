import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows03584_03616 : List CellEndpoint := [
  ⟨3857865,4118684⟩,
  ⟨3857729,4118556⟩,
  ⟨3857593,4118427⟩,
  ⟨3857456,4118298⟩,
  ⟨3857320,4118170⟩,
  ⟨3857184,4118042⟩,
  ⟨3857048,4117913⟩,
  ⟨3856911,4117785⟩,
  ⟨3856775,4117656⟩,
  ⟨3856639,4117528⟩,
  ⟨3856503,4117400⟩,
  ⟨3856367,4117271⟩,
  ⟨3856231,4117143⟩,
  ⟨3856095,4117015⟩,
  ⟨3855959,4116887⟩,
  ⟨3855823,4116759⟩,
  ⟨3855687,4116630⟩,
  ⟨3855551,4116502⟩,
  ⟨3855416,4116374⟩,
  ⟨3855280,4116246⟩,
  ⟨3855144,4116118⟩,
  ⟨3855008,4115990⟩,
  ⟨3854873,4115862⟩,
  ⟨3854737,4115735⟩,
  ⟨3854601,4115607⟩,
  ⟨3854466,4115479⟩,
  ⟨3854330,4115351⟩,
  ⟨3854195,4115223⟩,
  ⟨3854059,4115096⟩,
  ⟨3853924,4114968⟩,
  ⟨3853788,4114840⟩,
  ⟨3853653,4114713⟩
]

theorem screenA121100Block03584_03616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03584 screenA121100Boundary03616 screenA121100Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3584 screenA121100Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03616_03648 : List CellEndpoint := [
  ⟨3853518,4114585⟩,
  ⟨3853382,4114457⟩,
  ⟨3853247,4114330⟩,
  ⟨3853112,4114202⟩,
  ⟨3852976,4114075⟩,
  ⟨3852841,4113947⟩,
  ⟨3852706,4113820⟩,
  ⟨3852571,4113693⟩,
  ⟨3852436,4113565⟩,
  ⟨3852301,4113438⟩,
  ⟨3852166,4113311⟩,
  ⟨3852031,4113183⟩,
  ⟨3851896,4113056⟩,
  ⟨3851761,4112929⟩,
  ⟨3851626,4112802⟩,
  ⟨3851491,4112675⟩,
  ⟨3851356,4112548⟩,
  ⟨3851222,4112420⟩,
  ⟨3851087,4112293⟩,
  ⟨3850952,4112166⟩,
  ⟨3850817,4112039⟩,
  ⟨3850683,4111913⟩,
  ⟨3850548,4111786⟩,
  ⟨3850414,4111659⟩,
  ⟨3850279,4111532⟩,
  ⟨3850144,4111405⟩,
  ⟨3850010,4111278⟩,
  ⟨3849875,4111152⟩,
  ⟨3849741,4111025⟩,
  ⟨3849607,4110898⟩,
  ⟨3849472,4110771⟩,
  ⟨3849338,4110645⟩
]

theorem screenA121100Block03616_03648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03616 screenA121100Boundary03648 screenA121100Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3616 screenA121100Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03648_03680 : List CellEndpoint := [
  ⟨3849204,4110518⟩,
  ⟨3849069,4110392⟩,
  ⟨3848935,4110265⟩,
  ⟨3848801,4110139⟩,
  ⟨3848667,4110012⟩,
  ⟨3848533,4109886⟩,
  ⟨3848398,4109759⟩,
  ⟨3848264,4109633⟩,
  ⟨3848130,4109507⟩,
  ⟨3847996,4109380⟩,
  ⟨3847862,4109254⟩,
  ⟨3847728,4109128⟩,
  ⟨3847594,4109001⟩,
  ⟨3847461,4108875⟩,
  ⟨3847327,4108749⟩,
  ⟨3847193,4108623⟩,
  ⟨3847059,4108497⟩,
  ⟨3846925,4108371⟩,
  ⟨3846792,4108245⟩,
  ⟨3846658,4108119⟩,
  ⟨3846524,4107993⟩,
  ⟨3846391,4107867⟩,
  ⟨3846257,4107741⟩,
  ⟨3846124,4107615⟩,
  ⟨3845990,4107489⟩,
  ⟨3845857,4107363⟩,
  ⟨3845723,4107238⟩,
  ⟨3845590,4107112⟩,
  ⟨3845456,4106986⟩,
  ⟨3845323,4106860⟩,
  ⟨3845190,4106735⟩,
  ⟨3845056,4106609⟩
]

theorem screenA121100Block03648_03680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03648 screenA121100Boundary03680 screenA121100Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3648 screenA121100Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03680_03712 : List CellEndpoint := [
  ⟨3844923,4106483⟩,
  ⟨3844790,4106358⟩,
  ⟨3844657,4106232⟩,
  ⟨3844523,4106107⟩,
  ⟨3844390,4105981⟩,
  ⟨3844257,4105856⟩,
  ⟨3844124,4105730⟩,
  ⟨3843991,4105605⟩,
  ⟨3843858,4105480⟩,
  ⟨3843725,4105354⟩,
  ⟨3843592,4105229⟩,
  ⟨3843459,4105104⟩,
  ⟨3843326,4104978⟩,
  ⟨3843193,4104853⟩,
  ⟨3843061,4104728⟩,
  ⟨3842928,4104603⟩,
  ⟨3842795,4104478⟩,
  ⟨3842662,4104353⟩,
  ⟨3842530,4104228⟩,
  ⟨3842397,4104103⟩,
  ⟨3842264,4103978⟩,
  ⟨3842132,4103853⟩,
  ⟨3841999,4103728⟩,
  ⟨3841867,4103603⟩,
  ⟨3841734,4103478⟩,
  ⟨3841602,4103353⟩,
  ⟨3841469,4103228⟩,
  ⟨3841337,4103103⟩,
  ⟨3841204,4102979⟩,
  ⟨3841072,4102854⟩,
  ⟨3840940,4102729⟩,
  ⟨3840807,4102605⟩
]

theorem screenA121100Block03680_03712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03680 screenA121100Boundary03712 screenA121100Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3680 screenA121100Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03712_03744 : List CellEndpoint := [
  ⟨3840675,4102480⟩,
  ⟨3840543,4102355⟩,
  ⟨3840411,4102231⟩,
  ⟨3840279,4102106⟩,
  ⟨3840147,4101982⟩,
  ⟨3840014,4101857⟩,
  ⟨3839882,4101733⟩,
  ⟨3839750,4101608⟩,
  ⟨3839618,4101484⟩,
  ⟨3839486,4101360⟩,
  ⟨3839354,4101235⟩,
  ⟨3839222,4101111⟩,
  ⟨3839091,4100987⟩,
  ⟨3838959,4100862⟩,
  ⟨3838827,4100738⟩,
  ⟨3838695,4100614⟩,
  ⟨3838563,4100490⟩,
  ⟨3838432,4100366⟩,
  ⟨3838300,4100242⟩,
  ⟨3838168,4100118⟩,
  ⟨3838037,4099994⟩,
  ⟨3837905,4099869⟩,
  ⟨3837774,4099746⟩,
  ⟨3837642,4099622⟩,
  ⟨3837511,4099498⟩,
  ⟨3837379,4099374⟩,
  ⟨3837248,4099250⟩,
  ⟨3837116,4099126⟩,
  ⟨3836985,4099002⟩,
  ⟨3836853,4098879⟩,
  ⟨3836722,4098755⟩,
  ⟨3836591,4098631⟩
]

theorem screenA121100Block03712_03744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03712 screenA121100Boundary03744 screenA121100Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3712 screenA121100Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03744_03776 : List CellEndpoint := [
  ⟨3836460,4098507⟩,
  ⟨3836328,4098384⟩,
  ⟨3836197,4098260⟩,
  ⟨3836066,4098137⟩,
  ⟨3835935,4098013⟩,
  ⟨3835804,4097889⟩,
  ⟨3835673,4097766⟩,
  ⟨3835542,4097642⟩,
  ⟨3835411,4097519⟩,
  ⟨3835280,4097396⟩,
  ⟨3835149,4097272⟩,
  ⟨3835018,4097149⟩,
  ⟨3834887,4097026⟩,
  ⟨3834756,4096902⟩,
  ⟨3834625,4096779⟩,
  ⟨3834495,4096656⟩,
  ⟨3834364,4096532⟩,
  ⟨3834233,4096409⟩,
  ⟨3834102,4096286⟩,
  ⟨3833972,4096163⟩,
  ⟨3833841,4096040⟩,
  ⟨3833710,4095917⟩,
  ⟨3833580,4095794⟩,
  ⟨3833449,4095671⟩,
  ⟨3833319,4095548⟩,
  ⟨3833188,4095425⟩,
  ⟨3833058,4095302⟩,
  ⟨3832927,4095179⟩,
  ⟨3832797,4095056⟩,
  ⟨3832667,4094933⟩,
  ⟨3832536,4094811⟩,
  ⟨3832406,4094688⟩
]

theorem screenA121100Block03744_03776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03744 screenA121100Boundary03776 screenA121100Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3744 screenA121100Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03776_03808 : List CellEndpoint := [
  ⟨3832276,4094565⟩,
  ⟨3832146,4094442⟩,
  ⟨3832015,4094320⟩,
  ⟨3831885,4094197⟩,
  ⟨3831755,4094074⟩,
  ⟨3831625,4093952⟩,
  ⟨3831495,4093829⟩,
  ⟨3831365,4093707⟩,
  ⟨3831235,4093584⟩,
  ⟨3831105,4093462⟩,
  ⟨3830975,4093339⟩,
  ⟨3830845,4093217⟩,
  ⟨3830715,4093095⟩,
  ⟨3830585,4092972⟩,
  ⟨3830455,4092850⟩,
  ⟨3830325,4092728⟩,
  ⟨3830196,4092605⟩,
  ⟨3830066,4092483⟩,
  ⟨3829936,4092361⟩,
  ⟨3829806,4092239⟩,
  ⟨3829677,4092116⟩,
  ⟨3829547,4091994⟩,
  ⟨3829418,4091872⟩,
  ⟨3829288,4091750⟩,
  ⟨3829158,4091628⟩,
  ⟨3829029,4091506⟩,
  ⟨3828899,4091384⟩,
  ⟨3828770,4091262⟩,
  ⟨3828641,4091140⟩,
  ⟨3828511,4091018⟩,
  ⟨3828382,4090896⟩,
  ⟨3828253,4090775⟩
]

theorem screenA121100Block03776_03808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03776 screenA121100Boundary03808 screenA121100Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3776 screenA121100Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03808_03840 : List CellEndpoint := [
  ⟨3828123,4090653⟩,
  ⟨3827994,4090531⟩,
  ⟨3827865,4090409⟩,
  ⟨3827735,4090288⟩,
  ⟨3827606,4090166⟩,
  ⟨3827477,4090044⟩,
  ⟨3827348,4089923⟩,
  ⟨3827219,4089801⟩,
  ⟨3827090,4089679⟩,
  ⟨3826961,4089558⟩,
  ⟨3826832,4089436⟩,
  ⟨3826703,4089315⟩,
  ⟨3826574,4089193⟩,
  ⟨3826445,4089072⟩,
  ⟨3826316,4088950⟩,
  ⟨3826187,4088829⟩,
  ⟨3826058,4088708⟩,
  ⟨3825930,4088586⟩,
  ⟨3825801,4088465⟩,
  ⟨3825672,4088344⟩,
  ⟨3825543,4088223⟩,
  ⟨3825415,4088101⟩,
  ⟨3825286,4087980⟩,
  ⟨3825158,4087859⟩,
  ⟨3825029,4087738⟩,
  ⟨3824900,4087617⟩,
  ⟨3824772,4087496⟩,
  ⟨3824643,4087375⟩,
  ⟨3824515,4087254⟩,
  ⟨3824386,4087133⟩,
  ⟨3824258,4087012⟩,
  ⟨3824130,4086891⟩
]

theorem screenA121100Block03808_03840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03808 screenA121100Boundary03840 screenA121100Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3808 screenA121100Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03840_03872 : List CellEndpoint := [
  ⟨3824001,4086770⟩,
  ⟨3823873,4086649⟩,
  ⟨3823745,4086528⟩,
  ⟨3823616,4086407⟩,
  ⟨3823488,4086287⟩,
  ⟨3823360,4086166⟩,
  ⟨3823232,4086045⟩,
  ⟨3823104,4085924⟩,
  ⟨3822976,4085804⟩,
  ⟨3822847,4085683⟩,
  ⟨3822719,4085562⟩,
  ⟨3822591,4085442⟩,
  ⟨3822463,4085321⟩,
  ⟨3822335,4085201⟩,
  ⟨3822207,4085080⟩,
  ⟨3822080,4084960⟩,
  ⟨3821952,4084839⟩,
  ⟨3821824,4084719⟩,
  ⟨3821696,4084598⟩,
  ⟨3821568,4084478⟩,
  ⟨3821440,4084358⟩,
  ⟨3821313,4084237⟩,
  ⟨3821185,4084117⟩,
  ⟨3821057,4083997⟩,
  ⟨3820930,4083877⟩,
  ⟨3820802,4083756⟩,
  ⟨3820675,4083636⟩,
  ⟨3820547,4083516⟩,
  ⟨3820419,4083396⟩,
  ⟨3820292,4083276⟩,
  ⟨3820164,4083156⟩,
  ⟨3820037,4083036⟩
]

theorem screenA121100Block03840_03872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03840 screenA121100Boundary03872 screenA121100Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3840 screenA121100Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03872_03904 : List CellEndpoint := [
  ⟨3819910,4082916⟩,
  ⟨3819782,4082796⟩,
  ⟨3819655,4082676⟩,
  ⟨3819528,4082556⟩,
  ⟨3819400,4082436⟩,
  ⟨3819273,4082316⟩,
  ⟨3819146,4082196⟩,
  ⟨3819019,4082077⟩,
  ⟨3818891,4081957⟩,
  ⟨3818764,4081837⟩,
  ⟨3818637,4081717⟩,
  ⟨3818510,4081598⟩,
  ⟨3818383,4081478⟩,
  ⟨3818256,4081358⟩,
  ⟨3818129,4081239⟩,
  ⟨3818002,4081119⟩,
  ⟨3817875,4080999⟩,
  ⟨3817748,4080880⟩,
  ⟨3817621,4080760⟩,
  ⟨3817494,4080641⟩,
  ⟨3817367,4080522⟩,
  ⟨3817241,4080402⟩,
  ⟨3817114,4080283⟩,
  ⟨3816987,4080163⟩,
  ⟨3816860,4080044⟩,
  ⟨3816734,4079925⟩,
  ⟨3816607,4079805⟩,
  ⟨3816480,4079686⟩,
  ⟨3816354,4079567⟩,
  ⟨3816227,4079448⟩,
  ⟨3816101,4079329⟩,
  ⟨3815974,4079209⟩
]

theorem screenA121100Block03872_03904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03872 screenA121100Boundary03904 screenA121100Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3872 screenA121100Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03904_03936 : List CellEndpoint := [
  ⟨3815848,4079090⟩,
  ⟨3815721,4078971⟩,
  ⟨3815595,4078852⟩,
  ⟨3815468,4078733⟩,
  ⟨3815342,4078614⟩,
  ⟨3815216,4078495⟩,
  ⟨3815089,4078376⟩,
  ⟨3814963,4078257⟩,
  ⟨3814837,4078138⟩,
  ⟨3814711,4078019⟩,
  ⟨3814584,4077901⟩,
  ⟨3814458,4077782⟩,
  ⟨3814332,4077663⟩,
  ⟨3814206,4077544⟩,
  ⟨3814080,4077425⟩,
  ⟨3813954,4077307⟩,
  ⟨3813828,4077188⟩,
  ⟨3813702,4077069⟩,
  ⟨3813576,4076951⟩,
  ⟨3813450,4076832⟩,
  ⟨3813324,4076714⟩,
  ⟨3813198,4076595⟩,
  ⟨3813072,4076476⟩,
  ⟨3812946,4076358⟩,
  ⟨3812820,4076239⟩,
  ⟨3812695,4076121⟩,
  ⟨3812569,4076003⟩,
  ⟨3812443,4075884⟩,
  ⟨3812317,4075766⟩,
  ⟨3812192,4075648⟩,
  ⟨3812066,4075529⟩,
  ⟨3811941,4075411⟩
]

theorem screenA121100Block03904_03936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03904 screenA121100Boundary03936 screenA121100Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3904 screenA121100Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03936_03968 : List CellEndpoint := [
  ⟨3811815,4075293⟩,
  ⟨3811689,4075174⟩,
  ⟨3811564,4075056⟩,
  ⟨3811438,4074938⟩,
  ⟨3811313,4074820⟩,
  ⟨3811188,4074702⟩,
  ⟨3811062,4074584⟩,
  ⟨3810937,4074466⟩,
  ⟨3810811,4074348⟩,
  ⟨3810686,4074230⟩,
  ⟨3810561,4074112⟩,
  ⟨3810435,4073994⟩,
  ⟨3810310,4073876⟩,
  ⟨3810185,4073758⟩,
  ⟨3810060,4073640⟩,
  ⟨3809935,4073522⟩,
  ⟨3809809,4073404⟩,
  ⟨3809684,4073286⟩,
  ⟨3809559,4073169⟩,
  ⟨3809434,4073051⟩,
  ⟨3809309,4072933⟩,
  ⟨3809184,4072816⟩,
  ⟨3809059,4072698⟩,
  ⟨3808934,4072580⟩,
  ⟨3808809,4072463⟩,
  ⟨3808685,4072345⟩,
  ⟨3808560,4072228⟩,
  ⟨3808435,4072110⟩,
  ⟨3808310,4071992⟩,
  ⟨3808185,4071875⟩,
  ⟨3808061,4071758⟩,
  ⟨3807936,4071640⟩
]

theorem screenA121100Block03936_03968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03936 screenA121100Boundary03968 screenA121100Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3936 screenA121100Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03968_04000 : List CellEndpoint := [
  ⟨3807811,4071523⟩,
  ⟨3807686,4071405⟩,
  ⟨3807562,4071288⟩,
  ⟨3807437,4071171⟩,
  ⟨3807313,4071053⟩,
  ⟨3807188,4070936⟩,
  ⟨3807064,4070819⟩,
  ⟨3806939,4070702⟩,
  ⟨3806815,4070584⟩,
  ⟨3806690,4070467⟩,
  ⟨3806566,4070350⟩,
  ⟨3806441,4070233⟩,
  ⟨3806317,4070116⟩,
  ⟨3806193,4069999⟩,
  ⟨3806068,4069882⟩,
  ⟨3805944,4069765⟩,
  ⟨3805820,4069648⟩,
  ⟨3805696,4069531⟩,
  ⟨3805571,4069414⟩,
  ⟨3805447,4069297⟩,
  ⟨3805323,4069180⟩,
  ⟨3805199,4069063⟩,
  ⟨3805075,4068947⟩,
  ⟨3804951,4068830⟩,
  ⟨3804827,4068713⟩,
  ⟨3804703,4068596⟩,
  ⟨3804579,4068480⟩,
  ⟨3804455,4068363⟩,
  ⟨3804331,4068246⟩,
  ⟨3804207,4068130⟩,
  ⟨3804083,4068013⟩,
  ⟨3803959,4067896⟩
]

theorem screenA121100Block03968_04000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03968 screenA121100Boundary04000 screenA121100Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3968 screenA121100Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04000_04032 : List CellEndpoint := [
  ⟨3803836,4067780⟩,
  ⟨3803712,4067663⟩,
  ⟨3803588,4067547⟩,
  ⟨3803464,4067430⟩,
  ⟨3803341,4067314⟩,
  ⟨3803217,4067198⟩,
  ⟨3803093,4067081⟩,
  ⟨3802970,4066965⟩,
  ⟨3802846,4066848⟩,
  ⟨3802723,4066732⟩,
  ⟨3802599,4066616⟩,
  ⟨3802476,4066500⟩,
  ⟨3802352,4066383⟩,
  ⟨3802229,4066267⟩,
  ⟨3802105,4066151⟩,
  ⟨3801982,4066035⟩,
  ⟨3801858,4065919⟩,
  ⟨3801735,4065802⟩,
  ⟨3801612,4065686⟩,
  ⟨3801488,4065570⟩,
  ⟨3801365,4065454⟩,
  ⟨3801242,4065338⟩,
  ⟨3801119,4065222⟩,
  ⟨3800996,4065106⟩,
  ⟨3800872,4064990⟩,
  ⟨3800749,4064874⟩,
  ⟨3800626,4064759⟩,
  ⟨3800503,4064643⟩,
  ⟨3800380,4064527⟩,
  ⟨3800257,4064411⟩,
  ⟨3800134,4064295⟩,
  ⟨3800011,4064180⟩
]

theorem screenA121100Block04000_04032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04000 screenA121100Boundary04032 screenA121100Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4000 screenA121100Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04032_04064 : List CellEndpoint := [
  ⟨3799888,4064064⟩,
  ⟨3799765,4063948⟩,
  ⟨3799642,4063832⟩,
  ⟨3799519,4063717⟩,
  ⟨3799397,4063601⟩,
  ⟨3799274,4063486⟩,
  ⟨3799151,4063370⟩,
  ⟨3799028,4063254⟩,
  ⟨3798906,4063139⟩,
  ⟨3798783,4063023⟩,
  ⟨3798660,4062908⟩,
  ⟨3798538,4062793⟩,
  ⟨3798415,4062677⟩,
  ⟨3798292,4062562⟩,
  ⟨3798170,4062446⟩,
  ⟨3798047,4062331⟩,
  ⟨3797925,4062216⟩,
  ⟨3797802,4062100⟩,
  ⟨3797680,4061985⟩,
  ⟨3797557,4061870⟩,
  ⟨3797435,4061755⟩,
  ⟨3797313,4061639⟩,
  ⟨3797190,4061524⟩,
  ⟨3797068,4061409⟩,
  ⟨3796946,4061294⟩,
  ⟨3796823,4061179⟩,
  ⟨3796701,4061064⟩,
  ⟨3796579,4060949⟩,
  ⟨3796457,4060834⟩,
  ⟨3796334,4060719⟩,
  ⟨3796212,4060604⟩,
  ⟨3796090,4060489⟩
]

theorem screenA121100Block04032_04064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04032 screenA121100Boundary04064 screenA121100Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4032 screenA121100Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04064_04096 : List CellEndpoint := [
  ⟨3795968,4060374⟩,
  ⟨3795846,4060259⟩,
  ⟨3795724,4060144⟩,
  ⟨3795602,4060030⟩,
  ⟨3795480,4059915⟩,
  ⟨3795358,4059800⟩,
  ⟨3795236,4059685⟩,
  ⟨3795114,4059570⟩,
  ⟨3794992,4059456⟩,
  ⟨3794870,4059341⟩,
  ⟨3794749,4059226⟩,
  ⟨3794627,4059112⟩,
  ⟨3794505,4058997⟩,
  ⟨3794383,4058883⟩,
  ⟨3794262,4058768⟩,
  ⟨3794140,4058653⟩,
  ⟨3794018,4058539⟩,
  ⟨3793897,4058424⟩,
  ⟨3793775,4058310⟩,
  ⟨3793653,4058196⟩,
  ⟨3793532,4058081⟩,
  ⟨3793410,4057967⟩,
  ⟨3793289,4057852⟩,
  ⟨3793167,4057738⟩,
  ⟨3793046,4057624⟩,
  ⟨3792924,4057510⟩,
  ⟨3792803,4057395⟩,
  ⟨3792682,4057281⟩,
  ⟨3792560,4057167⟩,
  ⟨3792439,4057053⟩,
  ⟨3792318,4056939⟩,
  ⟨3792196,4056824⟩
]

theorem screenA121100Block04064_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04064 screenA121100Boundary04096 screenA121100Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4064 screenA121100Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03584_03648 : List CellEndpoint := screenA121100Rows03584_03616++screenA121100Rows03616_03648
theorem screenA121100Block03584_03648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03584 screenA121100Boundary03648 screenA121100Rows03584_03648 :=
  screenA121100Block03584_03616.append screenA121100Block03616_03648

def screenA121100Rows03648_03712 : List CellEndpoint := screenA121100Rows03648_03680++screenA121100Rows03680_03712
theorem screenA121100Block03648_03712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03648 screenA121100Boundary03712 screenA121100Rows03648_03712 :=
  screenA121100Block03648_03680.append screenA121100Block03680_03712

def screenA121100Rows03584_03712 : List CellEndpoint := screenA121100Rows03584_03648++screenA121100Rows03648_03712
theorem screenA121100Block03584_03712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03584 screenA121100Boundary03712 screenA121100Rows03584_03712 :=
  screenA121100Block03584_03648.append screenA121100Block03648_03712

def screenA121100Rows03712_03776 : List CellEndpoint := screenA121100Rows03712_03744++screenA121100Rows03744_03776
theorem screenA121100Block03712_03776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03712 screenA121100Boundary03776 screenA121100Rows03712_03776 :=
  screenA121100Block03712_03744.append screenA121100Block03744_03776

def screenA121100Rows03776_03840 : List CellEndpoint := screenA121100Rows03776_03808++screenA121100Rows03808_03840
theorem screenA121100Block03776_03840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03776 screenA121100Boundary03840 screenA121100Rows03776_03840 :=
  screenA121100Block03776_03808.append screenA121100Block03808_03840

def screenA121100Rows03712_03840 : List CellEndpoint := screenA121100Rows03712_03776++screenA121100Rows03776_03840
theorem screenA121100Block03712_03840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03712 screenA121100Boundary03840 screenA121100Rows03712_03840 :=
  screenA121100Block03712_03776.append screenA121100Block03776_03840

def screenA121100Rows03584_03840 : List CellEndpoint := screenA121100Rows03584_03712++screenA121100Rows03712_03840
theorem screenA121100Block03584_03840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03584 screenA121100Boundary03840 screenA121100Rows03584_03840 :=
  screenA121100Block03584_03712.append screenA121100Block03712_03840

def screenA121100Rows03840_03904 : List CellEndpoint := screenA121100Rows03840_03872++screenA121100Rows03872_03904
theorem screenA121100Block03840_03904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03840 screenA121100Boundary03904 screenA121100Rows03840_03904 :=
  screenA121100Block03840_03872.append screenA121100Block03872_03904

def screenA121100Rows03904_03968 : List CellEndpoint := screenA121100Rows03904_03936++screenA121100Rows03936_03968
theorem screenA121100Block03904_03968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03904 screenA121100Boundary03968 screenA121100Rows03904_03968 :=
  screenA121100Block03904_03936.append screenA121100Block03936_03968

def screenA121100Rows03840_03968 : List CellEndpoint := screenA121100Rows03840_03904++screenA121100Rows03904_03968
theorem screenA121100Block03840_03968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03840 screenA121100Boundary03968 screenA121100Rows03840_03968 :=
  screenA121100Block03840_03904.append screenA121100Block03904_03968

def screenA121100Rows03968_04032 : List CellEndpoint := screenA121100Rows03968_04000++screenA121100Rows04000_04032
theorem screenA121100Block03968_04032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03968 screenA121100Boundary04032 screenA121100Rows03968_04032 :=
  screenA121100Block03968_04000.append screenA121100Block04000_04032

def screenA121100Rows04032_04096 : List CellEndpoint := screenA121100Rows04032_04064++screenA121100Rows04064_04096
theorem screenA121100Block04032_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04032 screenA121100Boundary04096 screenA121100Rows04032_04096 :=
  screenA121100Block04032_04064.append screenA121100Block04064_04096

def screenA121100Rows03968_04096 : List CellEndpoint := screenA121100Rows03968_04032++screenA121100Rows04032_04096
theorem screenA121100Block03968_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03968 screenA121100Boundary04096 screenA121100Rows03968_04096 :=
  screenA121100Block03968_04032.append screenA121100Block04032_04096

def screenA121100Rows03840_04096 : List CellEndpoint := screenA121100Rows03840_03968++screenA121100Rows03968_04096
theorem screenA121100Block03840_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03840 screenA121100Boundary04096 screenA121100Rows03840_04096 :=
  screenA121100Block03840_03968.append screenA121100Block03968_04096

def screenA121100Rows03584_04096 : List CellEndpoint := screenA121100Rows03584_03840++screenA121100Rows03840_04096
theorem screenA121100Block03584_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03584 screenA121100Boundary04096 screenA121100Rows03584_04096 :=
  screenA121100Block03584_03840.append screenA121100Block03840_04096

end V8.RealModel.ScreenGrid
