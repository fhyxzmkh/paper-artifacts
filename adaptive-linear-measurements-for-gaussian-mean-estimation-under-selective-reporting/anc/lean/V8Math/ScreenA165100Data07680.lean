import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows07680_07712 : List CellEndpoint := [
  ⟨3553372,3833435⟩,
  ⟨3553303,3833371⟩,
  ⟨3553234,3833307⟩,
  ⟨3553165,3833243⟩,
  ⟨3553096,3833179⟩,
  ⟨3553027,3833115⟩,
  ⟨3552958,3833051⟩,
  ⟨3552889,3832987⟩,
  ⟨3552820,3832923⟩,
  ⟨3552751,3832859⟩,
  ⟨3552682,3832795⟩,
  ⟨3552613,3832731⟩,
  ⟨3552544,3832668⟩,
  ⟨3552475,3832604⟩,
  ⟨3552406,3832540⟩,
  ⟨3552337,3832476⟩,
  ⟨3552268,3832412⟩,
  ⟨3552199,3832348⟩,
  ⟨3552131,3832284⟩,
  ⟨3552062,3832220⟩,
  ⟨3551993,3832156⟩,
  ⟨3551924,3832092⟩,
  ⟨3551855,3832028⟩,
  ⟨3551786,3831965⟩,
  ⟨3551717,3831901⟩,
  ⟨3551649,3831837⟩,
  ⟨3551580,3831773⟩,
  ⟨3551511,3831709⟩,
  ⟨3551442,3831645⟩,
  ⟨3551373,3831582⟩,
  ⟨3551304,3831518⟩,
  ⟨3551236,3831454⟩
]

theorem screenA165100Block07680_07712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07680 screenA165100Boundary07712 screenA165100Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7680 screenA165100Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07712_07744 : List CellEndpoint := [
  ⟨3551167,3831390⟩,
  ⟨3551098,3831326⟩,
  ⟨3551029,3831263⟩,
  ⟨3550961,3831199⟩,
  ⟨3550892,3831135⟩,
  ⟨3550823,3831071⟩,
  ⟨3550754,3831008⟩,
  ⟨3550686,3830944⟩,
  ⟨3550617,3830880⟩,
  ⟨3550548,3830816⟩,
  ⟨3550479,3830753⟩,
  ⟨3550411,3830689⟩,
  ⟨3550342,3830625⟩,
  ⟨3550273,3830561⟩,
  ⟨3550205,3830498⟩,
  ⟨3550136,3830434⟩,
  ⟨3550067,3830370⟩,
  ⟨3549999,3830307⟩,
  ⟨3549930,3830243⟩,
  ⟨3549861,3830179⟩,
  ⟨3549793,3830116⟩,
  ⟨3549724,3830052⟩,
  ⟨3549655,3829988⟩,
  ⟨3549587,3829925⟩,
  ⟨3549518,3829861⟩,
  ⟨3549450,3829798⟩,
  ⟨3549381,3829734⟩,
  ⟨3549312,3829670⟩,
  ⟨3549244,3829607⟩,
  ⟨3549175,3829543⟩,
  ⟨3549107,3829480⟩,
  ⟨3549038,3829416⟩
]

theorem screenA165100Block07712_07744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07712 screenA165100Boundary07744 screenA165100Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7712 screenA165100Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07744_07776 : List CellEndpoint := [
  ⟨3548970,3829352⟩,
  ⟨3548901,3829289⟩,
  ⟨3548833,3829225⟩,
  ⟨3548764,3829162⟩,
  ⟨3548696,3829098⟩,
  ⟨3548627,3829035⟩,
  ⟨3548559,3828971⟩,
  ⟨3548490,3828908⟩,
  ⟨3548422,3828844⟩,
  ⟨3548353,3828781⟩,
  ⟨3548285,3828717⟩,
  ⟨3548216,3828654⟩,
  ⟨3548148,3828590⟩,
  ⟨3548079,3828527⟩,
  ⟨3548011,3828463⟩,
  ⟨3547942,3828400⟩,
  ⟨3547874,3828336⟩,
  ⟨3547806,3828273⟩,
  ⟨3547737,3828210⟩,
  ⟨3547669,3828146⟩,
  ⟨3547600,3828083⟩,
  ⟨3547532,3828019⟩,
  ⟨3547464,3827956⟩,
  ⟨3547395,3827892⟩,
  ⟨3547327,3827829⟩,
  ⟨3547258,3827766⟩,
  ⟨3547190,3827702⟩,
  ⟨3547122,3827639⟩,
  ⟨3547053,3827576⟩,
  ⟨3546985,3827512⟩,
  ⟨3546917,3827449⟩,
  ⟨3546848,3827386⟩
]

theorem screenA165100Block07744_07776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07744 screenA165100Boundary07776 screenA165100Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7744 screenA165100Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07776_07808 : List CellEndpoint := [
  ⟨3546780,3827322⟩,
  ⟨3546712,3827259⟩,
  ⟨3546644,3827196⟩,
  ⟨3546575,3827132⟩,
  ⟨3546507,3827069⟩,
  ⟨3546439,3827006⟩,
  ⟨3546370,3826942⟩,
  ⟨3546302,3826879⟩,
  ⟨3546234,3826816⟩,
  ⟨3546166,3826752⟩,
  ⟨3546097,3826689⟩,
  ⟨3546029,3826626⟩,
  ⟨3545961,3826563⟩,
  ⟨3545893,3826499⟩,
  ⟨3545825,3826436⟩,
  ⟨3545756,3826373⟩,
  ⟨3545688,3826310⟩,
  ⟨3545620,3826247⟩,
  ⟨3545552,3826183⟩,
  ⟨3545484,3826120⟩,
  ⟨3545416,3826057⟩,
  ⟨3545347,3825994⟩,
  ⟨3545279,3825931⟩,
  ⟨3545211,3825867⟩,
  ⟨3545143,3825804⟩,
  ⟨3545075,3825741⟩,
  ⟨3545007,3825678⟩,
  ⟨3544939,3825615⟩,
  ⟨3544870,3825552⟩,
  ⟨3544802,3825489⟩,
  ⟨3544734,3825425⟩,
  ⟨3544666,3825362⟩
]

theorem screenA165100Block07776_07808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07776 screenA165100Boundary07808 screenA165100Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7776 screenA165100Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07808_07840 : List CellEndpoint := [
  ⟨3544598,3825299⟩,
  ⟨3544530,3825236⟩,
  ⟨3544462,3825173⟩,
  ⟨3544394,3825110⟩,
  ⟨3544326,3825047⟩,
  ⟨3544258,3824984⟩,
  ⟨3544190,3824921⟩,
  ⟨3544122,3824858⟩,
  ⟨3544054,3824795⟩,
  ⟨3543986,3824732⟩,
  ⟨3543918,3824669⟩,
  ⟨3543850,3824606⟩,
  ⟨3543782,3824543⟩,
  ⟨3543714,3824480⟩,
  ⟨3543646,3824417⟩,
  ⟨3543578,3824354⟩,
  ⟨3543510,3824291⟩,
  ⟨3543442,3824228⟩,
  ⟨3543374,3824165⟩,
  ⟨3543306,3824102⟩,
  ⟨3543238,3824039⟩,
  ⟨3543170,3823976⟩,
  ⟨3543102,3823913⟩,
  ⟨3543034,3823850⟩,
  ⟨3542966,3823787⟩,
  ⟨3542898,3823724⟩,
  ⟨3542830,3823661⟩,
  ⟨3542763,3823598⟩,
  ⟨3542695,3823535⟩,
  ⟨3542627,3823472⟩,
  ⟨3542559,3823409⟩,
  ⟨3542491,3823347⟩
]

theorem screenA165100Block07808_07840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07808 screenA165100Boundary07840 screenA165100Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7808 screenA165100Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07840_07872 : List CellEndpoint := [
  ⟨3542423,3823284⟩,
  ⟨3542355,3823221⟩,
  ⟨3542288,3823158⟩,
  ⟨3542220,3823095⟩,
  ⟨3542152,3823032⟩,
  ⟨3542084,3822969⟩,
  ⟨3542016,3822907⟩,
  ⟨3541949,3822844⟩,
  ⟨3541881,3822781⟩,
  ⟨3541813,3822718⟩,
  ⟨3541745,3822655⟩,
  ⟨3541677,3822593⟩,
  ⟨3541610,3822530⟩,
  ⟨3541542,3822467⟩,
  ⟨3541474,3822404⟩,
  ⟨3541406,3822341⟩,
  ⟨3541339,3822279⟩,
  ⟨3541271,3822216⟩,
  ⟨3541203,3822153⟩,
  ⟨3541136,3822090⟩,
  ⟨3541068,3822028⟩,
  ⟨3541000,3821965⟩,
  ⟨3540933,3821902⟩,
  ⟨3540865,3821840⟩,
  ⟨3540797,3821777⟩,
  ⟨3540729,3821714⟩,
  ⟨3540662,3821651⟩,
  ⟨3540594,3821589⟩,
  ⟨3540527,3821526⟩,
  ⟨3540459,3821463⟩,
  ⟨3540391,3821401⟩,
  ⟨3540324,3821338⟩
]

theorem screenA165100Block07840_07872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07840 screenA165100Boundary07872 screenA165100Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7840 screenA165100Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07872_07904 : List CellEndpoint := [
  ⟨3540256,3821275⟩,
  ⟨3540188,3821213⟩,
  ⟨3540121,3821150⟩,
  ⟨3540053,3821087⟩,
  ⟨3539986,3821025⟩,
  ⟨3539918,3820962⟩,
  ⟨3539851,3820900⟩,
  ⟨3539783,3820837⟩,
  ⟨3539715,3820774⟩,
  ⟨3539648,3820712⟩,
  ⟨3539580,3820649⟩,
  ⟨3539513,3820587⟩,
  ⟨3539445,3820524⟩,
  ⟨3539378,3820462⟩,
  ⟨3539310,3820399⟩,
  ⟨3539243,3820336⟩,
  ⟨3539175,3820274⟩,
  ⟨3539108,3820211⟩,
  ⟨3539040,3820149⟩,
  ⟨3538973,3820086⟩,
  ⟨3538905,3820024⟩,
  ⟨3538838,3819961⟩,
  ⟨3538770,3819899⟩,
  ⟨3538703,3819836⟩,
  ⟨3538636,3819774⟩,
  ⟨3538568,3819711⟩,
  ⟨3538501,3819649⟩,
  ⟨3538433,3819586⟩,
  ⟨3538366,3819524⟩,
  ⟨3538298,3819462⟩,
  ⟨3538231,3819399⟩,
  ⟨3538164,3819337⟩
]

theorem screenA165100Block07872_07904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07872 screenA165100Boundary07904 screenA165100Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7872 screenA165100Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07904_07936 : List CellEndpoint := [
  ⟨3538096,3819274⟩,
  ⟨3538029,3819212⟩,
  ⟨3537961,3819149⟩,
  ⟨3537894,3819087⟩,
  ⟨3537827,3819025⟩,
  ⟨3537759,3818962⟩,
  ⟨3537692,3818900⟩,
  ⟨3537625,3818838⟩,
  ⟨3537557,3818775⟩,
  ⟨3537490,3818713⟩,
  ⟨3537423,3818650⟩,
  ⟨3537355,3818588⟩,
  ⟨3537288,3818526⟩,
  ⟨3537221,3818463⟩,
  ⟨3537153,3818401⟩,
  ⟨3537086,3818339⟩,
  ⟨3537019,3818276⟩,
  ⟨3536952,3818214⟩,
  ⟨3536884,3818152⟩,
  ⟨3536817,3818090⟩,
  ⟨3536750,3818027⟩,
  ⟨3536682,3817965⟩,
  ⟨3536615,3817903⟩,
  ⟨3536548,3817840⟩,
  ⟨3536481,3817778⟩,
  ⟨3536414,3817716⟩,
  ⟨3536346,3817654⟩,
  ⟨3536279,3817591⟩,
  ⟨3536212,3817529⟩,
  ⟨3536145,3817467⟩,
  ⟨3536078,3817405⟩,
  ⟨3536010,3817343⟩
]

theorem screenA165100Block07904_07936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07904 screenA165100Boundary07936 screenA165100Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7904 screenA165100Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07936_07968 : List CellEndpoint := [
  ⟨3535943,3817280⟩,
  ⟨3535876,3817218⟩,
  ⟨3535809,3817156⟩,
  ⟨3535742,3817094⟩,
  ⟨3535675,3817032⟩,
  ⟨3535607,3816969⟩,
  ⟨3535540,3816907⟩,
  ⟨3535473,3816845⟩,
  ⟨3535406,3816783⟩,
  ⟨3535339,3816721⟩,
  ⟨3535272,3816659⟩,
  ⟨3535205,3816597⟩,
  ⟨3535138,3816534⟩,
  ⟨3535071,3816472⟩,
  ⟨3535004,3816410⟩,
  ⟨3534937,3816348⟩,
  ⟨3534870,3816286⟩,
  ⟨3534802,3816224⟩,
  ⟨3534735,3816162⟩,
  ⟨3534668,3816100⟩,
  ⟨3534601,3816038⟩,
  ⟨3534534,3815976⟩,
  ⟨3534467,3815914⟩,
  ⟨3534400,3815852⟩,
  ⟨3534333,3815790⟩,
  ⟨3534266,3815728⟩,
  ⟨3534199,3815665⟩,
  ⟨3534132,3815603⟩,
  ⟨3534065,3815541⟩,
  ⟨3533999,3815479⟩,
  ⟨3533932,3815417⟩,
  ⟨3533865,3815355⟩
]

theorem screenA165100Block07936_07968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07936 screenA165100Boundary07968 screenA165100Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7936 screenA165100Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07968_08000 : List CellEndpoint := [
  ⟨3533798,3815293⟩,
  ⟨3533731,3815232⟩,
  ⟨3533664,3815170⟩,
  ⟨3533597,3815108⟩,
  ⟨3533530,3815046⟩,
  ⟨3533463,3814984⟩,
  ⟨3533396,3814922⟩,
  ⟨3533329,3814860⟩,
  ⟨3533262,3814798⟩,
  ⟨3533196,3814736⟩,
  ⟨3533129,3814674⟩,
  ⟨3533062,3814612⟩,
  ⟨3532995,3814550⟩,
  ⟨3532928,3814488⟩,
  ⟨3532861,3814426⟩,
  ⟨3532794,3814365⟩,
  ⟨3532728,3814303⟩,
  ⟨3532661,3814241⟩,
  ⟨3532594,3814179⟩,
  ⟨3532527,3814117⟩,
  ⟨3532460,3814055⟩,
  ⟨3532394,3813993⟩,
  ⟨3532327,3813932⟩,
  ⟨3532260,3813870⟩,
  ⟨3532193,3813808⟩,
  ⟨3532127,3813746⟩,
  ⟨3532060,3813684⟩,
  ⟨3531993,3813623⟩,
  ⟨3531926,3813561⟩,
  ⟨3531860,3813499⟩,
  ⟨3531793,3813437⟩,
  ⟨3531726,3813375⟩
]

theorem screenA165100Block07968_08000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07968 screenA165100Boundary08000 screenA165100Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7968 screenA165100Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08000_08032 : List CellEndpoint := [
  ⟨3531659,3813314⟩,
  ⟨3531593,3813252⟩,
  ⟨3531526,3813190⟩,
  ⟨3531459,3813128⟩,
  ⟨3531393,3813067⟩,
  ⟨3531326,3813005⟩,
  ⟨3531259,3812943⟩,
  ⟨3531193,3812882⟩,
  ⟨3531126,3812820⟩,
  ⟨3531059,3812758⟩,
  ⟨3530993,3812696⟩,
  ⟨3530926,3812635⟩,
  ⟨3530859,3812573⟩,
  ⟨3530793,3812511⟩,
  ⟨3530726,3812450⟩,
  ⟨3530660,3812388⟩,
  ⟨3530593,3812326⟩,
  ⟨3530526,3812265⟩,
  ⟨3530460,3812203⟩,
  ⟨3530393,3812141⟩,
  ⟨3530327,3812080⟩,
  ⟨3530260,3812018⟩,
  ⟨3530193,3811957⟩,
  ⟨3530127,3811895⟩,
  ⟨3530060,3811833⟩,
  ⟨3529994,3811772⟩,
  ⟨3529927,3811710⟩,
  ⟨3529861,3811649⟩,
  ⟨3529794,3811587⟩,
  ⟨3529728,3811526⟩,
  ⟨3529661,3811464⟩,
  ⟨3529594,3811402⟩
]

theorem screenA165100Block08000_08032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08000 screenA165100Boundary08032 screenA165100Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8000 screenA165100Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08032_08064 : List CellEndpoint := [
  ⟨3529528,3811341⟩,
  ⟨3529461,3811279⟩,
  ⟨3529395,3811218⟩,
  ⟨3529329,3811156⟩,
  ⟨3529262,3811095⟩,
  ⟨3529196,3811033⟩,
  ⟨3529129,3810972⟩,
  ⟨3529063,3810910⟩,
  ⟨3528996,3810849⟩,
  ⟨3528930,3810787⟩,
  ⟨3528863,3810726⟩,
  ⟨3528797,3810664⟩,
  ⟨3528730,3810603⟩,
  ⟨3528664,3810541⟩,
  ⟨3528598,3810480⟩,
  ⟨3528531,3810418⟩,
  ⟨3528465,3810357⟩,
  ⟨3528398,3810296⟩,
  ⟨3528332,3810234⟩,
  ⟨3528266,3810173⟩,
  ⟨3528199,3810111⟩,
  ⟨3528133,3810050⟩,
  ⟨3528067,3809989⟩,
  ⟨3528000,3809927⟩,
  ⟨3527934,3809866⟩,
  ⟨3527868,3809804⟩,
  ⟨3527801,3809743⟩,
  ⟨3527735,3809682⟩,
  ⟨3527669,3809620⟩,
  ⟨3527602,3809559⟩,
  ⟨3527536,3809498⟩,
  ⟨3527470,3809436⟩
]

theorem screenA165100Block08032_08064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08032 screenA165100Boundary08064 screenA165100Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8032 screenA165100Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08064_08096 : List CellEndpoint := [
  ⟨3527404,3809375⟩,
  ⟨3527337,3809314⟩,
  ⟨3527271,3809252⟩,
  ⟨3527205,3809191⟩,
  ⟨3527138,3809130⟩,
  ⟨3527072,3809068⟩,
  ⟨3527006,3809007⟩,
  ⟨3526940,3808946⟩,
  ⟨3526874,3808885⟩,
  ⟨3526807,3808823⟩,
  ⟨3526741,3808762⟩,
  ⟨3526675,3808701⟩,
  ⟨3526609,3808640⟩,
  ⟨3526543,3808578⟩,
  ⟨3526476,3808517⟩,
  ⟨3526410,3808456⟩,
  ⟨3526344,3808395⟩,
  ⟨3526278,3808333⟩,
  ⟨3526212,3808272⟩,
  ⟨3526146,3808211⟩,
  ⟨3526079,3808150⟩,
  ⟨3526013,3808089⟩,
  ⟨3525947,3808027⟩,
  ⟨3525881,3807966⟩,
  ⟨3525815,3807905⟩,
  ⟨3525749,3807844⟩,
  ⟨3525683,3807783⟩,
  ⟨3525617,3807722⟩,
  ⟨3525551,3807660⟩,
  ⟨3525484,3807599⟩,
  ⟨3525418,3807538⟩,
  ⟨3525352,3807477⟩
]

theorem screenA165100Block08064_08096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08064 screenA165100Boundary08096 screenA165100Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8064 screenA165100Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08096_08128 : List CellEndpoint := [
  ⟨3525286,3807416⟩,
  ⟨3525220,3807355⟩,
  ⟨3525154,3807294⟩,
  ⟨3525088,3807233⟩,
  ⟨3525022,3807172⟩,
  ⟨3524956,3807110⟩,
  ⟨3524890,3807049⟩,
  ⟨3524824,3806988⟩,
  ⟨3524758,3806927⟩,
  ⟨3524692,3806866⟩,
  ⟨3524626,3806805⟩,
  ⟨3524560,3806744⟩,
  ⟨3524494,3806683⟩,
  ⟨3524428,3806622⟩,
  ⟨3524362,3806561⟩,
  ⟨3524296,3806500⟩,
  ⟨3524230,3806439⟩,
  ⟨3524164,3806378⟩,
  ⟨3524098,3806317⟩,
  ⟨3524032,3806256⟩,
  ⟨3523966,3806195⟩,
  ⟨3523901,3806134⟩,
  ⟨3523835,3806073⟩,
  ⟨3523769,3806012⟩,
  ⟨3523703,3805951⟩,
  ⟨3523637,3805890⟩,
  ⟨3523571,3805829⟩,
  ⟨3523505,3805768⟩,
  ⟨3523439,3805707⟩,
  ⟨3523373,3805647⟩,
  ⟨3523308,3805586⟩,
  ⟨3523242,3805525⟩
]

theorem screenA165100Block08096_08128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08096 screenA165100Boundary08128 screenA165100Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8096 screenA165100Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08128_08160 : List CellEndpoint := [
  ⟨3523176,3805464⟩,
  ⟨3523110,3805403⟩,
  ⟨3523044,3805342⟩,
  ⟨3522978,3805281⟩,
  ⟨3522913,3805220⟩,
  ⟨3522847,3805159⟩,
  ⟨3522781,3805099⟩,
  ⟨3522715,3805038⟩,
  ⟨3522649,3804977⟩,
  ⟨3522583,3804916⟩,
  ⟨3522518,3804855⟩,
  ⟨3522452,3804794⟩,
  ⟨3522386,3804733⟩,
  ⟨3522320,3804673⟩,
  ⟨3522255,3804612⟩,
  ⟨3522189,3804551⟩,
  ⟨3522123,3804490⟩,
  ⟨3522057,3804429⟩,
  ⟨3521992,3804369⟩,
  ⟨3521926,3804308⟩,
  ⟨3521860,3804247⟩,
  ⟨3521794,3804186⟩,
  ⟨3521729,3804126⟩,
  ⟨3521663,3804065⟩,
  ⟨3521597,3804004⟩,
  ⟨3521532,3803943⟩,
  ⟨3521466,3803883⟩,
  ⟨3521400,3803822⟩,
  ⟨3521335,3803761⟩,
  ⟨3521269,3803701⟩,
  ⟨3521203,3803640⟩,
  ⟨3521138,3803579⟩
]

theorem screenA165100Block08128_08160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08128 screenA165100Boundary08160 screenA165100Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8128 screenA165100Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08160_08192 : List CellEndpoint := [
  ⟨3521072,3803518⟩,
  ⟨3521007,3803458⟩,
  ⟨3520941,3803397⟩,
  ⟨3520875,3803336⟩,
  ⟨3520810,3803276⟩,
  ⟨3520744,3803215⟩,
  ⟨3520678,3803154⟩,
  ⟨3520613,3803094⟩,
  ⟨3520547,3803033⟩,
  ⟨3520482,3802972⟩,
  ⟨3520416,3802912⟩,
  ⟨3520351,3802851⟩,
  ⟨3520285,3802791⟩,
  ⟨3520219,3802730⟩,
  ⟨3520154,3802669⟩,
  ⟨3520088,3802609⟩,
  ⟨3520023,3802548⟩,
  ⟨3519957,3802488⟩,
  ⟨3519892,3802427⟩,
  ⟨3519826,3802367⟩,
  ⟨3519761,3802306⟩,
  ⟨3519695,3802245⟩,
  ⟨3519630,3802185⟩,
  ⟨3519564,3802124⟩,
  ⟨3519499,3802064⟩,
  ⟨3519433,3802003⟩,
  ⟨3519368,3801943⟩,
  ⟨3519302,3801882⟩,
  ⟨3519237,3801822⟩,
  ⟨3519172,3801761⟩,
  ⟨3519106,3801701⟩,
  ⟨3519041,3801640⟩
]

theorem screenA165100Block08160_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08160 screenA165100Boundary08192 screenA165100Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8160 screenA165100Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07680_07744 : List CellEndpoint := screenA165100Rows07680_07712++screenA165100Rows07712_07744
theorem screenA165100Block07680_07744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07680 screenA165100Boundary07744 screenA165100Rows07680_07744 :=
  screenA165100Block07680_07712.append screenA165100Block07712_07744

def screenA165100Rows07744_07808 : List CellEndpoint := screenA165100Rows07744_07776++screenA165100Rows07776_07808
theorem screenA165100Block07744_07808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07744 screenA165100Boundary07808 screenA165100Rows07744_07808 :=
  screenA165100Block07744_07776.append screenA165100Block07776_07808

def screenA165100Rows07680_07808 : List CellEndpoint := screenA165100Rows07680_07744++screenA165100Rows07744_07808
theorem screenA165100Block07680_07808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07680 screenA165100Boundary07808 screenA165100Rows07680_07808 :=
  screenA165100Block07680_07744.append screenA165100Block07744_07808

def screenA165100Rows07808_07872 : List CellEndpoint := screenA165100Rows07808_07840++screenA165100Rows07840_07872
theorem screenA165100Block07808_07872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07808 screenA165100Boundary07872 screenA165100Rows07808_07872 :=
  screenA165100Block07808_07840.append screenA165100Block07840_07872

def screenA165100Rows07872_07936 : List CellEndpoint := screenA165100Rows07872_07904++screenA165100Rows07904_07936
theorem screenA165100Block07872_07936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07872 screenA165100Boundary07936 screenA165100Rows07872_07936 :=
  screenA165100Block07872_07904.append screenA165100Block07904_07936

def screenA165100Rows07808_07936 : List CellEndpoint := screenA165100Rows07808_07872++screenA165100Rows07872_07936
theorem screenA165100Block07808_07936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07808 screenA165100Boundary07936 screenA165100Rows07808_07936 :=
  screenA165100Block07808_07872.append screenA165100Block07872_07936

def screenA165100Rows07680_07936 : List CellEndpoint := screenA165100Rows07680_07808++screenA165100Rows07808_07936
theorem screenA165100Block07680_07936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07680 screenA165100Boundary07936 screenA165100Rows07680_07936 :=
  screenA165100Block07680_07808.append screenA165100Block07808_07936

def screenA165100Rows07936_08000 : List CellEndpoint := screenA165100Rows07936_07968++screenA165100Rows07968_08000
theorem screenA165100Block07936_08000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07936 screenA165100Boundary08000 screenA165100Rows07936_08000 :=
  screenA165100Block07936_07968.append screenA165100Block07968_08000

def screenA165100Rows08000_08064 : List CellEndpoint := screenA165100Rows08000_08032++screenA165100Rows08032_08064
theorem screenA165100Block08000_08064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08000 screenA165100Boundary08064 screenA165100Rows08000_08064 :=
  screenA165100Block08000_08032.append screenA165100Block08032_08064

def screenA165100Rows07936_08064 : List CellEndpoint := screenA165100Rows07936_08000++screenA165100Rows08000_08064
theorem screenA165100Block07936_08064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07936 screenA165100Boundary08064 screenA165100Rows07936_08064 :=
  screenA165100Block07936_08000.append screenA165100Block08000_08064

def screenA165100Rows08064_08128 : List CellEndpoint := screenA165100Rows08064_08096++screenA165100Rows08096_08128
theorem screenA165100Block08064_08128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08064 screenA165100Boundary08128 screenA165100Rows08064_08128 :=
  screenA165100Block08064_08096.append screenA165100Block08096_08128

def screenA165100Rows08128_08192 : List CellEndpoint := screenA165100Rows08128_08160++screenA165100Rows08160_08192
theorem screenA165100Block08128_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08128 screenA165100Boundary08192 screenA165100Rows08128_08192 :=
  screenA165100Block08128_08160.append screenA165100Block08160_08192

def screenA165100Rows08064_08192 : List CellEndpoint := screenA165100Rows08064_08128++screenA165100Rows08128_08192
theorem screenA165100Block08064_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08064 screenA165100Boundary08192 screenA165100Rows08064_08192 :=
  screenA165100Block08064_08128.append screenA165100Block08128_08192

def screenA165100Rows07936_08192 : List CellEndpoint := screenA165100Rows07936_08064++screenA165100Rows08064_08192
theorem screenA165100Block07936_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07936 screenA165100Boundary08192 screenA165100Rows07936_08192 :=
  screenA165100Block07936_08064.append screenA165100Block08064_08192

def screenA165100Rows07680_08192 : List CellEndpoint := screenA165100Rows07680_07936++screenA165100Rows07936_08192
theorem screenA165100Block07680_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07680 screenA165100Boundary08192 screenA165100Rows07680_08192 :=
  screenA165100Block07680_07936.append screenA165100Block07936_08192

end V8.RealModel.ScreenGrid
