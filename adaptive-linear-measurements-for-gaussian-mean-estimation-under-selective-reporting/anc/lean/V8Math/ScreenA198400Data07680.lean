import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows07680_07712 : List CellEndpoint := [
  ⟨3604272,3880911⟩,
  ⟨3604204,3880847⟩,
  ⟨3604136,3880784⟩,
  ⟨3604068,3880721⟩,
  ⟨3604000,3880657⟩,
  ⟨3603932,3880594⟩,
  ⟨3603864,3880531⟩,
  ⟨3603796,3880467⟩,
  ⟨3603728,3880404⟩,
  ⟨3603659,3880341⟩,
  ⟨3603591,3880278⟩,
  ⟨3603523,3880214⟩,
  ⟨3603455,3880151⟩,
  ⟨3603387,3880088⟩,
  ⟨3603319,3880025⟩,
  ⟨3603251,3879961⟩,
  ⟨3603183,3879898⟩,
  ⟨3603115,3879835⟩,
  ⟨3603048,3879772⟩,
  ⟨3602980,3879709⟩,
  ⟨3602912,3879645⟩,
  ⟨3602844,3879582⟩,
  ⟨3602776,3879519⟩,
  ⟨3602708,3879456⟩,
  ⟨3602640,3879393⟩,
  ⟨3602572,3879330⟩,
  ⟨3602504,3879266⟩,
  ⟨3602436,3879203⟩,
  ⟨3602368,3879140⟩,
  ⟨3602300,3879077⟩,
  ⟨3602233,3879014⟩,
  ⟨3602165,3878951⟩
]

theorem screenA198400Block07680_07712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07680 screenA198400Boundary07712 screenA198400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7680 screenA198400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07712_07744 : List CellEndpoint := [
  ⟨3602097,3878888⟩,
  ⟨3602029,3878825⟩,
  ⟨3601961,3878762⟩,
  ⟨3601893,3878699⟩,
  ⟨3601825,3878635⟩,
  ⟨3601758,3878572⟩,
  ⟨3601690,3878509⟩,
  ⟨3601622,3878446⟩,
  ⟨3601554,3878383⟩,
  ⟨3601486,3878320⟩,
  ⟨3601419,3878257⟩,
  ⟨3601351,3878194⟩,
  ⟨3601283,3878131⟩,
  ⟨3601215,3878068⟩,
  ⟨3601147,3878005⟩,
  ⟨3601080,3877942⟩,
  ⟨3601012,3877879⟩,
  ⟨3600944,3877816⟩,
  ⟨3600876,3877753⟩,
  ⟨3600809,3877690⟩,
  ⟨3600741,3877627⟩,
  ⟨3600673,3877564⟩,
  ⟨3600605,3877501⟩,
  ⟨3600538,3877439⟩,
  ⟨3600470,3877376⟩,
  ⟨3600402,3877313⟩,
  ⟨3600335,3877250⟩,
  ⟨3600267,3877187⟩,
  ⟨3600199,3877124⟩,
  ⟨3600132,3877061⟩,
  ⟨3600064,3876998⟩,
  ⟨3599996,3876935⟩
]

theorem screenA198400Block07712_07744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07712 screenA198400Boundary07744 screenA198400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7712 screenA198400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07744_07776 : List CellEndpoint := [
  ⟨3599929,3876872⟩,
  ⟨3599861,3876810⟩,
  ⟨3599794,3876747⟩,
  ⟨3599726,3876684⟩,
  ⟨3599658,3876621⟩,
  ⟨3599591,3876558⟩,
  ⟨3599523,3876495⟩,
  ⟨3599456,3876433⟩,
  ⟨3599388,3876370⟩,
  ⟨3599320,3876307⟩,
  ⟨3599253,3876244⟩,
  ⟨3599185,3876181⟩,
  ⟨3599118,3876119⟩,
  ⟨3599050,3876056⟩,
  ⟨3598983,3875993⟩,
  ⟨3598915,3875930⟩,
  ⟨3598848,3875868⟩,
  ⟨3598780,3875805⟩,
  ⟨3598713,3875742⟩,
  ⟨3598645,3875679⟩,
  ⟨3598578,3875617⟩,
  ⟨3598510,3875554⟩,
  ⟨3598443,3875491⟩,
  ⟨3598375,3875429⟩,
  ⟨3598308,3875366⟩,
  ⟨3598240,3875303⟩,
  ⟨3598173,3875240⟩,
  ⟨3598105,3875178⟩,
  ⟨3598038,3875115⟩,
  ⟨3597971,3875052⟩,
  ⟨3597903,3874990⟩,
  ⟨3597836,3874927⟩
]

theorem screenA198400Block07744_07776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07744 screenA198400Boundary07776 screenA198400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7744 screenA198400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07776_07808 : List CellEndpoint := [
  ⟨3597768,3874865⟩,
  ⟨3597701,3874802⟩,
  ⟨3597634,3874739⟩,
  ⟨3597566,3874677⟩,
  ⟨3597499,3874614⟩,
  ⟨3597432,3874551⟩,
  ⟨3597364,3874489⟩,
  ⟨3597297,3874426⟩,
  ⟨3597230,3874364⟩,
  ⟨3597162,3874301⟩,
  ⟨3597095,3874239⟩,
  ⟨3597028,3874176⟩,
  ⟨3596960,3874113⟩,
  ⟨3596893,3874051⟩,
  ⟨3596826,3873988⟩,
  ⟨3596758,3873926⟩,
  ⟨3596691,3873863⟩,
  ⟨3596624,3873801⟩,
  ⟨3596557,3873738⟩,
  ⟨3596489,3873676⟩,
  ⟨3596422,3873613⟩,
  ⟨3596355,3873551⟩,
  ⟨3596288,3873488⟩,
  ⟨3596220,3873426⟩,
  ⟨3596153,3873363⟩,
  ⟨3596086,3873301⟩,
  ⟨3596019,3873238⟩,
  ⟨3595951,3873176⟩,
  ⟨3595884,3873114⟩,
  ⟨3595817,3873051⟩,
  ⟨3595750,3872989⟩,
  ⟨3595683,3872926⟩
]

theorem screenA198400Block07776_07808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07776 screenA198400Boundary07808 screenA198400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7776 screenA198400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07808_07840 : List CellEndpoint := [
  ⟨3595616,3872864⟩,
  ⟨3595548,3872801⟩,
  ⟨3595481,3872739⟩,
  ⟨3595414,3872677⟩,
  ⟨3595347,3872614⟩,
  ⟨3595280,3872552⟩,
  ⟨3595213,3872490⟩,
  ⟨3595146,3872427⟩,
  ⟨3595079,3872365⟩,
  ⟨3595011,3872303⟩,
  ⟨3594944,3872240⟩,
  ⟨3594877,3872178⟩,
  ⟨3594810,3872116⟩,
  ⟨3594743,3872053⟩,
  ⟨3594676,3871991⟩,
  ⟨3594609,3871929⟩,
  ⟨3594542,3871866⟩,
  ⟨3594475,3871804⟩,
  ⟨3594408,3871742⟩,
  ⟨3594341,3871679⟩,
  ⟨3594274,3871617⟩,
  ⟨3594207,3871555⟩,
  ⟨3594140,3871493⟩,
  ⟨3594073,3871430⟩,
  ⟨3594006,3871368⟩,
  ⟨3593939,3871306⟩,
  ⟨3593872,3871244⟩,
  ⟨3593805,3871182⟩,
  ⟨3593738,3871119⟩,
  ⟨3593671,3871057⟩,
  ⟨3593604,3870995⟩,
  ⟨3593537,3870933⟩
]

theorem screenA198400Block07808_07840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07808 screenA198400Boundary07840 screenA198400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7808 screenA198400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07840_07872 : List CellEndpoint := [
  ⟨3593470,3870871⟩,
  ⟨3593403,3870808⟩,
  ⟨3593336,3870746⟩,
  ⟨3593269,3870684⟩,
  ⟨3593202,3870622⟩,
  ⟨3593135,3870560⟩,
  ⟨3593068,3870498⟩,
  ⟨3593002,3870435⟩,
  ⟨3592935,3870373⟩,
  ⟨3592868,3870311⟩,
  ⟨3592801,3870249⟩,
  ⟨3592734,3870187⟩,
  ⟨3592667,3870125⟩,
  ⟨3592600,3870063⟩,
  ⟨3592533,3870001⟩,
  ⟨3592467,3869939⟩,
  ⟨3592400,3869877⟩,
  ⟨3592333,3869814⟩,
  ⟨3592266,3869752⟩,
  ⟨3592199,3869690⟩,
  ⟨3592133,3869628⟩,
  ⟨3592066,3869566⟩,
  ⟨3591999,3869504⟩,
  ⟨3591932,3869442⟩,
  ⟨3591865,3869380⟩,
  ⟨3591799,3869318⟩,
  ⟨3591732,3869256⟩,
  ⟨3591665,3869194⟩,
  ⟨3591598,3869132⟩,
  ⟨3591532,3869070⟩,
  ⟨3591465,3869008⟩,
  ⟨3591398,3868946⟩
]

theorem screenA198400Block07840_07872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07840 screenA198400Boundary07872 screenA198400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7840 screenA198400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07872_07904 : List CellEndpoint := [
  ⟨3591332,3868884⟩,
  ⟨3591265,3868822⟩,
  ⟨3591198,3868760⟩,
  ⟨3591131,3868699⟩,
  ⟨3591065,3868637⟩,
  ⟨3590998,3868575⟩,
  ⟨3590931,3868513⟩,
  ⟨3590865,3868451⟩,
  ⟨3590798,3868389⟩,
  ⟨3590732,3868327⟩,
  ⟨3590665,3868265⟩,
  ⟨3590598,3868203⟩,
  ⟨3590532,3868141⟩,
  ⟨3590465,3868080⟩,
  ⟨3590398,3868018⟩,
  ⟨3590332,3867956⟩,
  ⟨3590265,3867894⟩,
  ⟨3590199,3867832⟩,
  ⟨3590132,3867770⟩,
  ⟨3590065,3867708⟩,
  ⟨3589999,3867647⟩,
  ⟨3589932,3867585⟩,
  ⟨3589866,3867523⟩,
  ⟨3589799,3867461⟩,
  ⟨3589733,3867399⟩,
  ⟨3589666,3867338⟩,
  ⟨3589600,3867276⟩,
  ⟨3589533,3867214⟩,
  ⟨3589467,3867152⟩,
  ⟨3589400,3867091⟩,
  ⟨3589334,3867029⟩,
  ⟨3589267,3866967⟩
]

theorem screenA198400Block07872_07904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07872 screenA198400Boundary07904 screenA198400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7872 screenA198400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07904_07936 : List CellEndpoint := [
  ⟨3589201,3866905⟩,
  ⟨3589134,3866844⟩,
  ⟨3589068,3866782⟩,
  ⟨3589001,3866720⟩,
  ⟨3588935,3866658⟩,
  ⟨3588868,3866597⟩,
  ⟨3588802,3866535⟩,
  ⟨3588736,3866473⟩,
  ⟨3588669,3866412⟩,
  ⟨3588603,3866350⟩,
  ⟨3588536,3866288⟩,
  ⟨3588470,3866227⟩,
  ⟨3588403,3866165⟩,
  ⟨3588337,3866103⟩,
  ⟨3588271,3866042⟩,
  ⟨3588204,3865980⟩,
  ⟨3588138,3865919⟩,
  ⟨3588072,3865857⟩,
  ⟨3588005,3865795⟩,
  ⟨3587939,3865734⟩,
  ⟨3587873,3865672⟩,
  ⟨3587806,3865610⟩,
  ⟨3587740,3865549⟩,
  ⟨3587673,3865487⟩,
  ⟨3587607,3865426⟩,
  ⟨3587541,3865364⟩,
  ⟨3587475,3865303⟩,
  ⟨3587408,3865241⟩,
  ⟨3587342,3865180⟩,
  ⟨3587276,3865118⟩,
  ⟨3587209,3865056⟩,
  ⟨3587143,3864995⟩
]

theorem screenA198400Block07904_07936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07904 screenA198400Boundary07936 screenA198400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7904 screenA198400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07936_07968 : List CellEndpoint := [
  ⟨3587077,3864933⟩,
  ⟨3587011,3864872⟩,
  ⟨3586944,3864810⟩,
  ⟨3586878,3864749⟩,
  ⟨3586812,3864687⟩,
  ⟨3586746,3864626⟩,
  ⟨3586679,3864564⟩,
  ⟨3586613,3864503⟩,
  ⟨3586547,3864442⟩,
  ⟨3586481,3864380⟩,
  ⟨3586414,3864319⟩,
  ⟨3586348,3864257⟩,
  ⟨3586282,3864196⟩,
  ⟨3586216,3864134⟩,
  ⟨3586150,3864073⟩,
  ⟨3586084,3864012⟩,
  ⟨3586017,3863950⟩,
  ⟨3585951,3863889⟩,
  ⟨3585885,3863827⟩,
  ⟨3585819,3863766⟩,
  ⟨3585753,3863705⟩,
  ⟨3585687,3863643⟩,
  ⟨3585621,3863582⟩,
  ⟨3585555,3863520⟩,
  ⟨3585488,3863459⟩,
  ⟨3585422,3863398⟩,
  ⟨3585356,3863336⟩,
  ⟨3585290,3863275⟩,
  ⟨3585224,3863214⟩,
  ⟨3585158,3863152⟩,
  ⟨3585092,3863091⟩,
  ⟨3585026,3863030⟩
]

theorem screenA198400Block07936_07968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07936 screenA198400Boundary07968 screenA198400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7936 screenA198400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07968_08000 : List CellEndpoint := [
  ⟨3584960,3862969⟩,
  ⟨3584894,3862907⟩,
  ⟨3584828,3862846⟩,
  ⟨3584762,3862785⟩,
  ⟨3584696,3862723⟩,
  ⟨3584630,3862662⟩,
  ⟨3584564,3862601⟩,
  ⟨3584498,3862540⟩,
  ⟨3584432,3862478⟩,
  ⟨3584366,3862417⟩,
  ⟨3584300,3862356⟩,
  ⟨3584234,3862295⟩,
  ⟨3584168,3862234⟩,
  ⟨3584102,3862172⟩,
  ⟨3584036,3862111⟩,
  ⟨3583970,3862050⟩,
  ⟨3583904,3861989⟩,
  ⟨3583838,3861928⟩,
  ⟨3583772,3861866⟩,
  ⟨3583706,3861805⟩,
  ⟨3583641,3861744⟩,
  ⟨3583575,3861683⟩,
  ⟨3583509,3861622⟩,
  ⟨3583443,3861561⟩,
  ⟨3583377,3861499⟩,
  ⟨3583311,3861438⟩,
  ⟨3583245,3861377⟩,
  ⟨3583179,3861316⟩,
  ⟨3583114,3861255⟩,
  ⟨3583048,3861194⟩,
  ⟨3582982,3861133⟩,
  ⟨3582916,3861072⟩
]

theorem screenA198400Block07968_08000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07968 screenA198400Boundary08000 screenA198400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7968 screenA198400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08000_08032 : List CellEndpoint := [
  ⟨3582850,3861011⟩,
  ⟨3582784,3860950⟩,
  ⟨3582719,3860889⟩,
  ⟨3582653,3860827⟩,
  ⟨3582587,3860766⟩,
  ⟨3582521,3860705⟩,
  ⟨3582456,3860644⟩,
  ⟨3582390,3860583⟩,
  ⟨3582324,3860522⟩,
  ⟨3582258,3860461⟩,
  ⟨3582193,3860400⟩,
  ⟨3582127,3860339⟩,
  ⟨3582061,3860278⟩,
  ⟨3581995,3860217⟩,
  ⟨3581930,3860156⟩,
  ⟨3581864,3860095⟩,
  ⟨3581798,3860034⟩,
  ⟨3581733,3859973⟩,
  ⟨3581667,3859912⟩,
  ⟨3581601,3859851⟩,
  ⟨3581535,3859791⟩,
  ⟨3581470,3859730⟩,
  ⟨3581404,3859669⟩,
  ⟨3581338,3859608⟩,
  ⟨3581273,3859547⟩,
  ⟨3581207,3859486⟩,
  ⟨3581142,3859425⟩,
  ⟨3581076,3859364⟩,
  ⟨3581010,3859303⟩,
  ⟨3580945,3859242⟩,
  ⟨3580879,3859181⟩,
  ⟨3580813,3859121⟩
]

theorem screenA198400Block08000_08032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08000 screenA198400Boundary08032 screenA198400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8000 screenA198400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08032_08064 : List CellEndpoint := [
  ⟨3580748,3859060⟩,
  ⟨3580682,3858999⟩,
  ⟨3580617,3858938⟩,
  ⟨3580551,3858877⟩,
  ⟨3580485,3858816⟩,
  ⟨3580420,3858755⟩,
  ⟨3580354,3858695⟩,
  ⟨3580289,3858634⟩,
  ⟨3580223,3858573⟩,
  ⟨3580158,3858512⟩,
  ⟨3580092,3858451⟩,
  ⟨3580027,3858391⟩,
  ⟨3579961,3858330⟩,
  ⟨3579895,3858269⟩,
  ⟨3579830,3858208⟩,
  ⟨3579764,3858148⟩,
  ⟨3579699,3858087⟩,
  ⟨3579633,3858026⟩,
  ⟨3579568,3857965⟩,
  ⟨3579502,3857905⟩,
  ⟨3579437,3857844⟩,
  ⟨3579372,3857783⟩,
  ⟨3579306,3857722⟩,
  ⟨3579241,3857662⟩,
  ⟨3579175,3857601⟩,
  ⟨3579110,3857540⟩,
  ⟨3579044,3857480⟩,
  ⟨3578979,3857419⟩,
  ⟨3578913,3857358⟩,
  ⟨3578848,3857298⟩,
  ⟨3578783,3857237⟩,
  ⟨3578717,3857176⟩
]

theorem screenA198400Block08032_08064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08032 screenA198400Boundary08064 screenA198400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8032 screenA198400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08064_08096 : List CellEndpoint := [
  ⟨3578652,3857116⟩,
  ⟨3578586,3857055⟩,
  ⟨3578521,3856994⟩,
  ⟨3578456,3856934⟩,
  ⟨3578390,3856873⟩,
  ⟨3578325,3856812⟩,
  ⟨3578260,3856752⟩,
  ⟨3578194,3856691⟩,
  ⟨3578129,3856631⟩,
  ⟨3578064,3856570⟩,
  ⟨3577998,3856509⟩,
  ⟨3577933,3856449⟩,
  ⟨3577868,3856388⟩,
  ⟨3577802,3856328⟩,
  ⟨3577737,3856267⟩,
  ⟨3577672,3856207⟩,
  ⟨3577607,3856146⟩,
  ⟨3577541,3856086⟩,
  ⟨3577476,3856025⟩,
  ⟨3577411,3855965⟩,
  ⟨3577345,3855904⟩,
  ⟨3577280,3855844⟩,
  ⟨3577215,3855783⟩,
  ⟨3577150,3855723⟩,
  ⟨3577085,3855662⟩,
  ⟨3577019,3855602⟩,
  ⟨3576954,3855541⟩,
  ⟨3576889,3855481⟩,
  ⟨3576824,3855420⟩,
  ⟨3576759,3855360⟩,
  ⟨3576693,3855299⟩,
  ⟨3576628,3855239⟩
]

theorem screenA198400Block08064_08096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08064 screenA198400Boundary08096 screenA198400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8064 screenA198400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08096_08128 : List CellEndpoint := [
  ⟨3576563,3855178⟩,
  ⟨3576498,3855118⟩,
  ⟨3576433,3855058⟩,
  ⟨3576368,3854997⟩,
  ⟨3576302,3854937⟩,
  ⟨3576237,3854876⟩,
  ⟨3576172,3854816⟩,
  ⟨3576107,3854755⟩,
  ⟨3576042,3854695⟩,
  ⟨3575977,3854635⟩,
  ⟨3575912,3854574⟩,
  ⟨3575847,3854514⟩,
  ⟨3575782,3854454⟩,
  ⟨3575716,3854393⟩,
  ⟨3575651,3854333⟩,
  ⟨3575586,3854273⟩,
  ⟨3575521,3854212⟩,
  ⟨3575456,3854152⟩,
  ⟨3575391,3854092⟩,
  ⟨3575326,3854031⟩,
  ⟨3575261,3853971⟩,
  ⟨3575196,3853911⟩,
  ⟨3575131,3853850⟩,
  ⟨3575066,3853790⟩,
  ⟨3575001,3853730⟩,
  ⟨3574936,3853670⟩,
  ⟨3574871,3853609⟩,
  ⟨3574806,3853549⟩,
  ⟨3574741,3853489⟩,
  ⟨3574676,3853429⟩,
  ⟨3574611,3853368⟩,
  ⟨3574546,3853308⟩
]

theorem screenA198400Block08096_08128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08096 screenA198400Boundary08128 screenA198400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8096 screenA198400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08128_08160 : List CellEndpoint := [
  ⟨3574481,3853248⟩,
  ⟨3574416,3853188⟩,
  ⟨3574351,3853127⟩,
  ⟨3574286,3853067⟩,
  ⟨3574221,3853007⟩,
  ⟨3574156,3852947⟩,
  ⟨3574091,3852887⟩,
  ⟨3574027,3852826⟩,
  ⟨3573962,3852766⟩,
  ⟨3573897,3852706⟩,
  ⟨3573832,3852646⟩,
  ⟨3573767,3852586⟩,
  ⟨3573702,3852526⟩,
  ⟨3573637,3852466⟩,
  ⟨3573572,3852405⟩,
  ⟨3573508,3852345⟩,
  ⟨3573443,3852285⟩,
  ⟨3573378,3852225⟩,
  ⟨3573313,3852165⟩,
  ⟨3573248,3852105⟩,
  ⟨3573183,3852045⟩,
  ⟨3573119,3851985⟩,
  ⟨3573054,3851925⟩,
  ⟨3572989,3851864⟩,
  ⟨3572924,3851804⟩,
  ⟨3572859,3851744⟩,
  ⟨3572794,3851684⟩,
  ⟨3572730,3851624⟩,
  ⟨3572665,3851564⟩,
  ⟨3572600,3851504⟩,
  ⟨3572535,3851444⟩,
  ⟨3572471,3851384⟩
]

theorem screenA198400Block08128_08160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08128 screenA198400Boundary08160 screenA198400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8128 screenA198400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08160_08192 : List CellEndpoint := [
  ⟨3572406,3851324⟩,
  ⟨3572341,3851264⟩,
  ⟨3572276,3851204⟩,
  ⟨3572212,3851144⟩,
  ⟨3572147,3851084⟩,
  ⟨3572082,3851024⟩,
  ⟨3572018,3850964⟩,
  ⟨3571953,3850904⟩,
  ⟨3571888,3850844⟩,
  ⟨3571823,3850784⟩,
  ⟨3571759,3850724⟩,
  ⟨3571694,3850664⟩,
  ⟨3571629,3850604⟩,
  ⟨3571565,3850544⟩,
  ⟨3571500,3850485⟩,
  ⟨3571435,3850425⟩,
  ⟨3571371,3850365⟩,
  ⟨3571306,3850305⟩,
  ⟨3571241,3850245⟩,
  ⟨3571177,3850185⟩,
  ⟨3571112,3850125⟩,
  ⟨3571048,3850065⟩,
  ⟨3570983,3850005⟩,
  ⟨3570918,3849946⟩,
  ⟨3570854,3849886⟩,
  ⟨3570789,3849826⟩,
  ⟨3570725,3849766⟩,
  ⟨3570660,3849706⟩,
  ⟨3570596,3849646⟩,
  ⟨3570531,3849586⟩,
  ⟨3570466,3849527⟩,
  ⟨3570402,3849467⟩
]

theorem screenA198400Block08160_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08160 screenA198400Boundary08192 screenA198400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8160 screenA198400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07680_07744 : List CellEndpoint := screenA198400Rows07680_07712++screenA198400Rows07712_07744
theorem screenA198400Block07680_07744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07680 screenA198400Boundary07744 screenA198400Rows07680_07744 :=
  screenA198400Block07680_07712.append screenA198400Block07712_07744

def screenA198400Rows07744_07808 : List CellEndpoint := screenA198400Rows07744_07776++screenA198400Rows07776_07808
theorem screenA198400Block07744_07808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07744 screenA198400Boundary07808 screenA198400Rows07744_07808 :=
  screenA198400Block07744_07776.append screenA198400Block07776_07808

def screenA198400Rows07680_07808 : List CellEndpoint := screenA198400Rows07680_07744++screenA198400Rows07744_07808
theorem screenA198400Block07680_07808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07680 screenA198400Boundary07808 screenA198400Rows07680_07808 :=
  screenA198400Block07680_07744.append screenA198400Block07744_07808

def screenA198400Rows07808_07872 : List CellEndpoint := screenA198400Rows07808_07840++screenA198400Rows07840_07872
theorem screenA198400Block07808_07872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07808 screenA198400Boundary07872 screenA198400Rows07808_07872 :=
  screenA198400Block07808_07840.append screenA198400Block07840_07872

def screenA198400Rows07872_07936 : List CellEndpoint := screenA198400Rows07872_07904++screenA198400Rows07904_07936
theorem screenA198400Block07872_07936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07872 screenA198400Boundary07936 screenA198400Rows07872_07936 :=
  screenA198400Block07872_07904.append screenA198400Block07904_07936

def screenA198400Rows07808_07936 : List CellEndpoint := screenA198400Rows07808_07872++screenA198400Rows07872_07936
theorem screenA198400Block07808_07936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07808 screenA198400Boundary07936 screenA198400Rows07808_07936 :=
  screenA198400Block07808_07872.append screenA198400Block07872_07936

def screenA198400Rows07680_07936 : List CellEndpoint := screenA198400Rows07680_07808++screenA198400Rows07808_07936
theorem screenA198400Block07680_07936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07680 screenA198400Boundary07936 screenA198400Rows07680_07936 :=
  screenA198400Block07680_07808.append screenA198400Block07808_07936

def screenA198400Rows07936_08000 : List CellEndpoint := screenA198400Rows07936_07968++screenA198400Rows07968_08000
theorem screenA198400Block07936_08000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07936 screenA198400Boundary08000 screenA198400Rows07936_08000 :=
  screenA198400Block07936_07968.append screenA198400Block07968_08000

def screenA198400Rows08000_08064 : List CellEndpoint := screenA198400Rows08000_08032++screenA198400Rows08032_08064
theorem screenA198400Block08000_08064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08000 screenA198400Boundary08064 screenA198400Rows08000_08064 :=
  screenA198400Block08000_08032.append screenA198400Block08032_08064

def screenA198400Rows07936_08064 : List CellEndpoint := screenA198400Rows07936_08000++screenA198400Rows08000_08064
theorem screenA198400Block07936_08064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07936 screenA198400Boundary08064 screenA198400Rows07936_08064 :=
  screenA198400Block07936_08000.append screenA198400Block08000_08064

def screenA198400Rows08064_08128 : List CellEndpoint := screenA198400Rows08064_08096++screenA198400Rows08096_08128
theorem screenA198400Block08064_08128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08064 screenA198400Boundary08128 screenA198400Rows08064_08128 :=
  screenA198400Block08064_08096.append screenA198400Block08096_08128

def screenA198400Rows08128_08192 : List CellEndpoint := screenA198400Rows08128_08160++screenA198400Rows08160_08192
theorem screenA198400Block08128_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08128 screenA198400Boundary08192 screenA198400Rows08128_08192 :=
  screenA198400Block08128_08160.append screenA198400Block08160_08192

def screenA198400Rows08064_08192 : List CellEndpoint := screenA198400Rows08064_08128++screenA198400Rows08128_08192
theorem screenA198400Block08064_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08064 screenA198400Boundary08192 screenA198400Rows08064_08192 :=
  screenA198400Block08064_08128.append screenA198400Block08128_08192

def screenA198400Rows07936_08192 : List CellEndpoint := screenA198400Rows07936_08064++screenA198400Rows08064_08192
theorem screenA198400Block07936_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07936 screenA198400Boundary08192 screenA198400Rows07936_08192 :=
  screenA198400Block07936_08064.append screenA198400Block08064_08192

def screenA198400Rows07680_08192 : List CellEndpoint := screenA198400Rows07680_07936++screenA198400Rows07936_08192
theorem screenA198400Block07680_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07680 screenA198400Boundary08192 screenA198400Rows07680_08192 :=
  screenA198400Block07680_07936.append screenA198400Block07936_08192

end V8.RealModel.ScreenGrid
