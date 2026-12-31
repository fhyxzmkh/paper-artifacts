import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows09216_09248 : List CellEndpoint := [
  ⟨3569031,3848595⟩,
  ⟨3568973,3848542⟩,
  ⟨3568915,3848489⟩,
  ⟨3568858,3848436⟩,
  ⟨3568800,3848383⟩,
  ⟨3568743,3848329⟩,
  ⟨3568685,3848276⟩,
  ⟨3568627,3848223⟩,
  ⟨3568570,3848170⟩,
  ⟨3568512,3848117⟩,
  ⟨3568455,3848064⟩,
  ⟨3568397,3848011⟩,
  ⟨3568340,3847957⟩,
  ⟨3568282,3847904⟩,
  ⟨3568224,3847851⟩,
  ⟨3568167,3847798⟩,
  ⟨3568109,3847745⟩,
  ⟨3568052,3847692⟩,
  ⟨3567994,3847639⟩,
  ⟨3567937,3847586⟩,
  ⟨3567879,3847533⟩,
  ⟨3567822,3847480⟩,
  ⟨3567764,3847427⟩,
  ⟨3567707,3847374⟩,
  ⟨3567649,3847321⟩,
  ⟨3567592,3847268⟩,
  ⟨3567534,3847214⟩,
  ⟨3567477,3847161⟩,
  ⟨3567419,3847108⟩,
  ⟨3567362,3847055⟩,
  ⟨3567304,3847002⟩,
  ⟨3567247,3846949⟩
]

theorem screenA247400Block09216_09248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary09248 screenA247400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9216 screenA247400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09248_09280 : List CellEndpoint := [
  ⟨3567189,3846896⟩,
  ⟨3567132,3846843⟩,
  ⟨3567074,3846790⟩,
  ⟨3567017,3846737⟩,
  ⟨3566960,3846684⟩,
  ⟨3566902,3846631⟩,
  ⟨3566845,3846578⟩,
  ⟨3566787,3846525⟩,
  ⟨3566730,3846472⟩,
  ⟨3566672,3846419⟩,
  ⟨3566615,3846367⟩,
  ⟨3566558,3846314⟩,
  ⟨3566500,3846261⟩,
  ⟨3566443,3846208⟩,
  ⟨3566385,3846155⟩,
  ⟨3566328,3846102⟩,
  ⟨3566271,3846049⟩,
  ⟨3566213,3845996⟩,
  ⟨3566156,3845943⟩,
  ⟨3566098,3845890⟩,
  ⟨3566041,3845837⟩,
  ⟨3565984,3845784⟩,
  ⟨3565926,3845731⟩,
  ⟨3565869,3845678⟩,
  ⟨3565812,3845626⟩,
  ⟨3565754,3845573⟩,
  ⟨3565697,3845520⟩,
  ⟨3565640,3845467⟩,
  ⟨3565582,3845414⟩,
  ⟨3565525,3845361⟩,
  ⟨3565468,3845308⟩,
  ⟨3565410,3845256⟩
]

theorem screenA247400Block09248_09280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09248 screenA247400Boundary09280 screenA247400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9248 screenA247400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09280_09312 : List CellEndpoint := [
  ⟨3565353,3845203⟩,
  ⟨3565296,3845150⟩,
  ⟨3565238,3845097⟩,
  ⟨3565181,3845044⟩,
  ⟨3565124,3844991⟩,
  ⟨3565067,3844939⟩,
  ⟨3565009,3844886⟩,
  ⟨3564952,3844833⟩,
  ⟨3564895,3844780⟩,
  ⟨3564838,3844727⟩,
  ⟨3564780,3844674⟩,
  ⟨3564723,3844622⟩,
  ⟨3564666,3844569⟩,
  ⟨3564609,3844516⟩,
  ⟨3564551,3844463⟩,
  ⟨3564494,3844411⟩,
  ⟨3564437,3844358⟩,
  ⟨3564380,3844305⟩,
  ⟨3564322,3844252⟩,
  ⟨3564265,3844200⟩,
  ⟨3564208,3844147⟩,
  ⟨3564151,3844094⟩,
  ⟨3564094,3844041⟩,
  ⟨3564036,3843989⟩,
  ⟨3563979,3843936⟩,
  ⟨3563922,3843883⟩,
  ⟨3563865,3843830⟩,
  ⟨3563808,3843778⟩,
  ⟨3563751,3843725⟩,
  ⟨3563693,3843672⟩,
  ⟨3563636,3843620⟩,
  ⟨3563579,3843567⟩
]

theorem screenA247400Block09280_09312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09280 screenA247400Boundary09312 screenA247400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9280 screenA247400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09312_09344 : List CellEndpoint := [
  ⟨3563522,3843514⟩,
  ⟨3563465,3843462⟩,
  ⟨3563408,3843409⟩,
  ⟨3563351,3843356⟩,
  ⟨3563293,3843304⟩,
  ⟨3563236,3843251⟩,
  ⟨3563179,3843198⟩,
  ⟨3563122,3843146⟩,
  ⟨3563065,3843093⟩,
  ⟨3563008,3843040⟩,
  ⟨3562951,3842988⟩,
  ⟨3562894,3842935⟩,
  ⟨3562837,3842882⟩,
  ⟨3562780,3842830⟩,
  ⟨3562722,3842777⟩,
  ⟨3562665,3842724⟩,
  ⟨3562608,3842672⟩,
  ⟨3562551,3842619⟩,
  ⟨3562494,3842567⟩,
  ⟨3562437,3842514⟩,
  ⟨3562380,3842462⟩,
  ⟨3562323,3842409⟩,
  ⟨3562266,3842356⟩,
  ⟨3562209,3842304⟩,
  ⟨3562152,3842251⟩,
  ⟨3562095,3842199⟩,
  ⟨3562038,3842146⟩,
  ⟨3561981,3842094⟩,
  ⟨3561924,3842041⟩,
  ⟨3561867,3841988⟩,
  ⟨3561810,3841936⟩,
  ⟨3561753,3841883⟩
]

theorem screenA247400Block09312_09344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09312 screenA247400Boundary09344 screenA247400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9312 screenA247400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09344_09376 : List CellEndpoint := [
  ⟨3561696,3841831⟩,
  ⟨3561639,3841778⟩,
  ⟨3561582,3841726⟩,
  ⟨3561525,3841673⟩,
  ⟨3561468,3841621⟩,
  ⟨3561411,3841568⟩,
  ⟨3561354,3841516⟩,
  ⟨3561297,3841463⟩,
  ⟨3561241,3841411⟩,
  ⟨3561184,3841358⟩,
  ⟨3561127,3841306⟩,
  ⟨3561070,3841253⟩,
  ⟨3561013,3841201⟩,
  ⟨3560956,3841148⟩,
  ⟨3560899,3841096⟩,
  ⟨3560842,3841044⟩,
  ⟨3560785,3840991⟩,
  ⟨3560728,3840939⟩,
  ⟨3560671,3840886⟩,
  ⟨3560614,3840834⟩,
  ⟨3560558,3840781⟩,
  ⟨3560501,3840729⟩,
  ⟨3560444,3840677⟩,
  ⟨3560387,3840624⟩,
  ⟨3560330,3840572⟩,
  ⟨3560273,3840519⟩,
  ⟨3560216,3840467⟩,
  ⟨3560159,3840414⟩,
  ⟨3560103,3840362⟩,
  ⟨3560046,3840310⟩,
  ⟨3559989,3840257⟩,
  ⟨3559932,3840205⟩
]

theorem screenA247400Block09344_09376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09344 screenA247400Boundary09376 screenA247400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9344 screenA247400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09376_09408 : List CellEndpoint := [
  ⟨3559875,3840153⟩,
  ⟨3559818,3840100⟩,
  ⟨3559762,3840048⟩,
  ⟨3559705,3839996⟩,
  ⟨3559648,3839943⟩,
  ⟨3559591,3839891⟩,
  ⟨3559534,3839839⟩,
  ⟨3559478,3839786⟩,
  ⟨3559421,3839734⟩,
  ⟨3559364,3839682⟩,
  ⟨3559307,3839629⟩,
  ⟨3559250,3839577⟩,
  ⟨3559194,3839525⟩,
  ⟨3559137,3839472⟩,
  ⟨3559080,3839420⟩,
  ⟨3559023,3839368⟩,
  ⟨3558967,3839315⟩,
  ⟨3558910,3839263⟩,
  ⟨3558853,3839211⟩,
  ⟨3558796,3839159⟩,
  ⟨3558740,3839106⟩,
  ⟨3558683,3839054⟩,
  ⟨3558626,3839002⟩,
  ⟨3558569,3838949⟩,
  ⟨3558513,3838897⟩,
  ⟨3558456,3838845⟩,
  ⟨3558399,3838793⟩,
  ⟨3558343,3838741⟩,
  ⟨3558286,3838688⟩,
  ⟨3558229,3838636⟩,
  ⟨3558173,3838584⟩,
  ⟨3558116,3838532⟩
]

theorem screenA247400Block09376_09408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09376 screenA247400Boundary09408 screenA247400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9376 screenA247400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09408_09440 : List CellEndpoint := [
  ⟨3558059,3838479⟩,
  ⟨3558003,3838427⟩,
  ⟨3557946,3838375⟩,
  ⟨3557889,3838323⟩,
  ⟨3557833,3838271⟩,
  ⟨3557776,3838218⟩,
  ⟨3557719,3838166⟩,
  ⟨3557663,3838114⟩,
  ⟨3557606,3838062⟩,
  ⟨3557549,3838010⟩,
  ⟨3557493,3837958⟩,
  ⟨3557436,3837905⟩,
  ⟨3557380,3837853⟩,
  ⟨3557323,3837801⟩,
  ⟨3557266,3837749⟩,
  ⟨3557210,3837697⟩,
  ⟨3557153,3837645⟩,
  ⟨3557097,3837593⟩,
  ⟨3557040,3837540⟩,
  ⟨3556983,3837488⟩,
  ⟨3556927,3837436⟩,
  ⟨3556870,3837384⟩,
  ⟨3556814,3837332⟩,
  ⟨3556757,3837280⟩,
  ⟨3556701,3837228⟩,
  ⟨3556644,3837176⟩,
  ⟨3556588,3837124⟩,
  ⟨3556531,3837072⟩,
  ⟨3556474,3837020⟩,
  ⟨3556418,3836967⟩,
  ⟨3556361,3836915⟩,
  ⟨3556305,3836863⟩
]

theorem screenA247400Block09408_09440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09408 screenA247400Boundary09440 screenA247400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9408 screenA247400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09440_09472 : List CellEndpoint := [
  ⟨3556248,3836811⟩,
  ⟨3556192,3836759⟩,
  ⟨3556135,3836707⟩,
  ⟨3556079,3836655⟩,
  ⟨3556022,3836603⟩,
  ⟨3555966,3836551⟩,
  ⟨3555909,3836499⟩,
  ⟨3555853,3836447⟩,
  ⟨3555797,3836395⟩,
  ⟨3555740,3836343⟩,
  ⟨3555684,3836291⟩,
  ⟨3555627,3836239⟩,
  ⟨3555571,3836187⟩,
  ⟨3555514,3836135⟩,
  ⟨3555458,3836083⟩,
  ⟨3555401,3836031⟩,
  ⟨3555345,3835979⟩,
  ⟨3555289,3835927⟩,
  ⟨3555232,3835875⟩,
  ⟨3555176,3835823⟩,
  ⟨3555119,3835771⟩,
  ⟨3555063,3835719⟩,
  ⟨3555006,3835667⟩,
  ⟨3554950,3835615⟩,
  ⟨3554894,3835563⟩,
  ⟨3554837,3835511⟩,
  ⟨3554781,3835460⟩,
  ⟨3554725,3835408⟩,
  ⟨3554668,3835356⟩,
  ⟨3554612,3835304⟩,
  ⟨3554555,3835252⟩,
  ⟨3554499,3835200⟩
]

theorem screenA247400Block09440_09472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09440 screenA247400Boundary09472 screenA247400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9440 screenA247400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09472_09504 : List CellEndpoint := [
  ⟨3554443,3835148⟩,
  ⟨3554386,3835096⟩,
  ⟨3554330,3835044⟩,
  ⟨3554274,3834992⟩,
  ⟨3554217,3834941⟩,
  ⟨3554161,3834889⟩,
  ⟨3554105,3834837⟩,
  ⟨3554048,3834785⟩,
  ⟨3553992,3834733⟩,
  ⟨3553936,3834681⟩,
  ⟨3553879,3834629⟩,
  ⟨3553823,3834578⟩,
  ⟨3553767,3834526⟩,
  ⟨3553710,3834474⟩,
  ⟨3553654,3834422⟩,
  ⟨3553598,3834370⟩,
  ⟨3553541,3834318⟩,
  ⟨3553485,3834267⟩,
  ⟨3553429,3834215⟩,
  ⟨3553373,3834163⟩,
  ⟨3553316,3834111⟩,
  ⟨3553260,3834059⟩,
  ⟨3553204,3834008⟩,
  ⟨3553148,3833956⟩,
  ⟨3553091,3833904⟩,
  ⟨3553035,3833852⟩,
  ⟨3552979,3833800⟩,
  ⟨3552923,3833749⟩,
  ⟨3552866,3833697⟩,
  ⟨3552810,3833645⟩,
  ⟨3552754,3833593⟩,
  ⟨3552698,3833542⟩
]

theorem screenA247400Block09472_09504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09472 screenA247400Boundary09504 screenA247400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9472 screenA247400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09504_09536 : List CellEndpoint := [
  ⟨3552641,3833490⟩,
  ⟨3552585,3833438⟩,
  ⟨3552529,3833386⟩,
  ⟨3552473,3833335⟩,
  ⟨3552417,3833283⟩,
  ⟨3552360,3833231⟩,
  ⟨3552304,3833180⟩,
  ⟨3552248,3833128⟩,
  ⟨3552192,3833076⟩,
  ⟨3552136,3833024⟩,
  ⟨3552080,3832973⟩,
  ⟨3552023,3832921⟩,
  ⟨3551967,3832869⟩,
  ⟨3551911,3832818⟩,
  ⟨3551855,3832766⟩,
  ⟨3551799,3832714⟩,
  ⟨3551743,3832663⟩,
  ⟨3551687,3832611⟩,
  ⟨3551630,3832559⟩,
  ⟨3551574,3832508⟩,
  ⟨3551518,3832456⟩,
  ⟨3551462,3832404⟩,
  ⟨3551406,3832353⟩,
  ⟨3551350,3832301⟩,
  ⟨3551294,3832250⟩,
  ⟨3551238,3832198⟩,
  ⟨3551182,3832146⟩,
  ⟨3551126,3832095⟩,
  ⟨3551070,3832043⟩,
  ⟨3551013,3831991⟩,
  ⟨3550957,3831940⟩,
  ⟨3550901,3831888⟩
]

theorem screenA247400Block09504_09536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09504 screenA247400Boundary09536 screenA247400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9504 screenA247400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09536_09568 : List CellEndpoint := [
  ⟨3550845,3831837⟩,
  ⟨3550789,3831785⟩,
  ⟨3550733,3831733⟩,
  ⟨3550677,3831682⟩,
  ⟨3550621,3831630⟩,
  ⟨3550565,3831579⟩,
  ⟨3550509,3831527⟩,
  ⟨3550453,3831476⟩,
  ⟨3550397,3831424⟩,
  ⟨3550341,3831373⟩,
  ⟨3550285,3831321⟩,
  ⟨3550229,3831269⟩,
  ⟨3550173,3831218⟩,
  ⟨3550117,3831166⟩,
  ⟨3550061,3831115⟩,
  ⟨3550005,3831063⟩,
  ⟨3549949,3831012⟩,
  ⟨3549893,3830960⟩,
  ⟨3549837,3830909⟩,
  ⟨3549781,3830857⟩,
  ⟨3549725,3830806⟩,
  ⟨3549669,3830754⟩,
  ⟨3549613,3830703⟩,
  ⟨3549558,3830651⟩,
  ⟨3549502,3830600⟩,
  ⟨3549446,3830548⟩,
  ⟨3549390,3830497⟩,
  ⟨3549334,3830446⟩,
  ⟨3549278,3830394⟩,
  ⟨3549222,3830343⟩,
  ⟨3549166,3830291⟩,
  ⟨3549110,3830240⟩
]

theorem screenA247400Block09536_09568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09536 screenA247400Boundary09568 screenA247400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9536 screenA247400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09568_09600 : List CellEndpoint := [
  ⟨3549054,3830188⟩,
  ⟨3548998,3830137⟩,
  ⟨3548942,3830085⟩,
  ⟨3548887,3830034⟩,
  ⟨3548831,3829983⟩,
  ⟨3548775,3829931⟩,
  ⟨3548719,3829880⟩,
  ⟨3548663,3829828⟩,
  ⟨3548607,3829777⟩,
  ⟨3548551,3829726⟩,
  ⟨3548495,3829674⟩,
  ⟨3548440,3829623⟩,
  ⟨3548384,3829571⟩,
  ⟨3548328,3829520⟩,
  ⟨3548272,3829469⟩,
  ⟨3548216,3829417⟩,
  ⟨3548160,3829366⟩,
  ⟨3548105,3829315⟩,
  ⟨3548049,3829263⟩,
  ⟨3547993,3829212⟩,
  ⟨3547937,3829161⟩,
  ⟨3547881,3829109⟩,
  ⟨3547826,3829058⟩,
  ⟨3547770,3829007⟩,
  ⟨3547714,3828955⟩,
  ⟨3547658,3828904⟩,
  ⟨3547602,3828853⟩,
  ⟨3547547,3828801⟩,
  ⟨3547491,3828750⟩,
  ⟨3547435,3828699⟩,
  ⟨3547379,3828647⟩,
  ⟨3547324,3828596⟩
]

theorem screenA247400Block09568_09600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09568 screenA247400Boundary09600 screenA247400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9568 screenA247400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09600_09632 : List CellEndpoint := [
  ⟨3547268,3828545⟩,
  ⟨3547212,3828494⟩,
  ⟨3547156,3828442⟩,
  ⟨3547101,3828391⟩,
  ⟨3547045,3828340⟩,
  ⟨3546989,3828288⟩,
  ⟨3546933,3828237⟩,
  ⟨3546878,3828186⟩,
  ⟨3546822,3828135⟩,
  ⟨3546766,3828083⟩,
  ⟨3546710,3828032⟩,
  ⟨3546655,3827981⟩,
  ⟨3546599,3827930⟩,
  ⟨3546543,3827879⟩,
  ⟨3546488,3827827⟩,
  ⟨3546432,3827776⟩,
  ⟨3546376,3827725⟩,
  ⟨3546321,3827674⟩,
  ⟨3546265,3827622⟩,
  ⟨3546209,3827571⟩,
  ⟨3546154,3827520⟩,
  ⟨3546098,3827469⟩,
  ⟨3546042,3827418⟩,
  ⟨3545987,3827367⟩,
  ⟨3545931,3827315⟩,
  ⟨3545875,3827264⟩,
  ⟨3545820,3827213⟩,
  ⟨3545764,3827162⟩,
  ⟨3545709,3827111⟩,
  ⟨3545653,3827060⟩,
  ⟨3545597,3827008⟩,
  ⟨3545542,3826957⟩
]

theorem screenA247400Block09600_09632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09600 screenA247400Boundary09632 screenA247400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9600 screenA247400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09632_09664 : List CellEndpoint := [
  ⟨3545486,3826906⟩,
  ⟨3545430,3826855⟩,
  ⟨3545375,3826804⟩,
  ⟨3545319,3826753⟩,
  ⟨3545264,3826702⟩,
  ⟨3545208,3826651⟩,
  ⟨3545153,3826599⟩,
  ⟨3545097,3826548⟩,
  ⟨3545041,3826497⟩,
  ⟨3544986,3826446⟩,
  ⟨3544930,3826395⟩,
  ⟨3544875,3826344⟩,
  ⟨3544819,3826293⟩,
  ⟨3544764,3826242⟩,
  ⟨3544708,3826191⟩,
  ⟨3544653,3826140⟩,
  ⟨3544597,3826089⟩,
  ⟨3544542,3826038⟩,
  ⟨3544486,3825987⟩,
  ⟨3544430,3825936⟩,
  ⟨3544375,3825884⟩,
  ⟨3544319,3825833⟩,
  ⟨3544264,3825782⟩,
  ⟨3544208,3825731⟩,
  ⟨3544153,3825680⟩,
  ⟨3544098,3825629⟩,
  ⟨3544042,3825578⟩,
  ⟨3543987,3825527⟩,
  ⟨3543931,3825476⟩,
  ⟨3543876,3825425⟩,
  ⟨3543820,3825374⟩,
  ⟨3543765,3825323⟩
]

theorem screenA247400Block09632_09664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09632 screenA247400Boundary09664 screenA247400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9632 screenA247400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09664_09696 : List CellEndpoint := [
  ⟨3543709,3825272⟩,
  ⟨3543654,3825221⟩,
  ⟨3543598,3825170⟩,
  ⟨3543543,3825119⟩,
  ⟨3543487,3825068⟩,
  ⟨3543432,3825018⟩,
  ⟨3543377,3824967⟩,
  ⟨3543321,3824916⟩,
  ⟨3543266,3824865⟩,
  ⟨3543210,3824814⟩,
  ⟨3543155,3824763⟩,
  ⟨3543100,3824712⟩,
  ⟨3543044,3824661⟩,
  ⟨3542989,3824610⟩,
  ⟨3542933,3824559⟩,
  ⟨3542878,3824508⟩,
  ⟨3542823,3824457⟩,
  ⟨3542767,3824406⟩,
  ⟨3542712,3824355⟩,
  ⟨3542656,3824305⟩,
  ⟨3542601,3824254⟩,
  ⟨3542546,3824203⟩,
  ⟨3542490,3824152⟩,
  ⟨3542435,3824101⟩,
  ⟨3542380,3824050⟩,
  ⟨3542324,3823999⟩,
  ⟨3542269,3823948⟩,
  ⟨3542214,3823898⟩,
  ⟨3542158,3823847⟩,
  ⟨3542103,3823796⟩,
  ⟨3542048,3823745⟩,
  ⟨3541992,3823694⟩
]

theorem screenA247400Block09664_09696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09664 screenA247400Boundary09696 screenA247400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9664 screenA247400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09696_09728 : List CellEndpoint := [
  ⟨3541937,3823643⟩,
  ⟨3541882,3823592⟩,
  ⟨3541826,3823542⟩,
  ⟨3541771,3823491⟩,
  ⟨3541716,3823440⟩,
  ⟨3541661,3823389⟩,
  ⟨3541605,3823338⟩,
  ⟨3541550,3823288⟩,
  ⟨3541495,3823237⟩,
  ⟨3541439,3823186⟩,
  ⟨3541384,3823135⟩,
  ⟨3541329,3823084⟩,
  ⟨3541274,3823034⟩,
  ⟨3541218,3822983⟩,
  ⟨3541163,3822932⟩,
  ⟨3541108,3822881⟩,
  ⟨3541053,3822831⟩,
  ⟨3540997,3822780⟩,
  ⟨3540942,3822729⟩,
  ⟨3540887,3822678⟩,
  ⟨3540832,3822628⟩,
  ⟨3540777,3822577⟩,
  ⟨3540721,3822526⟩,
  ⟨3540666,3822475⟩,
  ⟨3540611,3822425⟩,
  ⟨3540556,3822374⟩,
  ⟨3540501,3822323⟩,
  ⟨3540445,3822272⟩,
  ⟨3540390,3822222⟩,
  ⟨3540335,3822171⟩,
  ⟨3540280,3822120⟩,
  ⟨3540225,3822070⟩
]

theorem screenA247400Block09696_09728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09696 screenA247400Boundary09728 screenA247400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9696 screenA247400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09216_09280 : List CellEndpoint := screenA247400Rows09216_09248++screenA247400Rows09248_09280
theorem screenA247400Block09216_09280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary09280 screenA247400Rows09216_09280 :=
  screenA247400Block09216_09248.append screenA247400Block09248_09280

def screenA247400Rows09280_09344 : List CellEndpoint := screenA247400Rows09280_09312++screenA247400Rows09312_09344
theorem screenA247400Block09280_09344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09280 screenA247400Boundary09344 screenA247400Rows09280_09344 :=
  screenA247400Block09280_09312.append screenA247400Block09312_09344

def screenA247400Rows09216_09344 : List CellEndpoint := screenA247400Rows09216_09280++screenA247400Rows09280_09344
theorem screenA247400Block09216_09344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary09344 screenA247400Rows09216_09344 :=
  screenA247400Block09216_09280.append screenA247400Block09280_09344

def screenA247400Rows09344_09408 : List CellEndpoint := screenA247400Rows09344_09376++screenA247400Rows09376_09408
theorem screenA247400Block09344_09408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09344 screenA247400Boundary09408 screenA247400Rows09344_09408 :=
  screenA247400Block09344_09376.append screenA247400Block09376_09408

def screenA247400Rows09408_09472 : List CellEndpoint := screenA247400Rows09408_09440++screenA247400Rows09440_09472
theorem screenA247400Block09408_09472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09408 screenA247400Boundary09472 screenA247400Rows09408_09472 :=
  screenA247400Block09408_09440.append screenA247400Block09440_09472

def screenA247400Rows09344_09472 : List CellEndpoint := screenA247400Rows09344_09408++screenA247400Rows09408_09472
theorem screenA247400Block09344_09472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09344 screenA247400Boundary09472 screenA247400Rows09344_09472 :=
  screenA247400Block09344_09408.append screenA247400Block09408_09472

def screenA247400Rows09216_09472 : List CellEndpoint := screenA247400Rows09216_09344++screenA247400Rows09344_09472
theorem screenA247400Block09216_09472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary09472 screenA247400Rows09216_09472 :=
  screenA247400Block09216_09344.append screenA247400Block09344_09472

def screenA247400Rows09472_09536 : List CellEndpoint := screenA247400Rows09472_09504++screenA247400Rows09504_09536
theorem screenA247400Block09472_09536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09472 screenA247400Boundary09536 screenA247400Rows09472_09536 :=
  screenA247400Block09472_09504.append screenA247400Block09504_09536

def screenA247400Rows09536_09600 : List CellEndpoint := screenA247400Rows09536_09568++screenA247400Rows09568_09600
theorem screenA247400Block09536_09600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09536 screenA247400Boundary09600 screenA247400Rows09536_09600 :=
  screenA247400Block09536_09568.append screenA247400Block09568_09600

def screenA247400Rows09472_09600 : List CellEndpoint := screenA247400Rows09472_09536++screenA247400Rows09536_09600
theorem screenA247400Block09472_09600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09472 screenA247400Boundary09600 screenA247400Rows09472_09600 :=
  screenA247400Block09472_09536.append screenA247400Block09536_09600

def screenA247400Rows09600_09664 : List CellEndpoint := screenA247400Rows09600_09632++screenA247400Rows09632_09664
theorem screenA247400Block09600_09664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09600 screenA247400Boundary09664 screenA247400Rows09600_09664 :=
  screenA247400Block09600_09632.append screenA247400Block09632_09664

def screenA247400Rows09664_09728 : List CellEndpoint := screenA247400Rows09664_09696++screenA247400Rows09696_09728
theorem screenA247400Block09664_09728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09664 screenA247400Boundary09728 screenA247400Rows09664_09728 :=
  screenA247400Block09664_09696.append screenA247400Block09696_09728

def screenA247400Rows09600_09728 : List CellEndpoint := screenA247400Rows09600_09664++screenA247400Rows09664_09728
theorem screenA247400Block09600_09728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09600 screenA247400Boundary09728 screenA247400Rows09600_09728 :=
  screenA247400Block09600_09664.append screenA247400Block09664_09728

def screenA247400Rows09472_09728 : List CellEndpoint := screenA247400Rows09472_09600++screenA247400Rows09600_09728
theorem screenA247400Block09472_09728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09472 screenA247400Boundary09728 screenA247400Rows09472_09728 :=
  screenA247400Block09472_09600.append screenA247400Block09600_09728

def screenA247400Rows09216_09728 : List CellEndpoint := screenA247400Rows09216_09472++screenA247400Rows09472_09728
theorem screenA247400Block09216_09728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary09728 screenA247400Rows09216_09728 :=
  screenA247400Block09216_09472.append screenA247400Block09472_09728

end V8.RealModel.ScreenGrid
