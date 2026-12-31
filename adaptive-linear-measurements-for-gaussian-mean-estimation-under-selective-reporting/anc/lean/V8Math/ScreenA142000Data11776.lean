import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows11776_11808 : List CellEndpoint := [
  ⟨3271634,3575277⟩,
  ⟨3271584,3575233⟩,
  ⟨3271534,3575188⟩,
  ⟨3271485,3575144⟩,
  ⟨3271435,3575100⟩,
  ⟨3271386,3575055⟩,
  ⟨3271336,3575011⟩,
  ⟨3271286,3574966⟩,
  ⟨3271237,3574922⟩,
  ⟨3271187,3574878⟩,
  ⟨3271138,3574833⟩,
  ⟨3271088,3574789⟩,
  ⟨3271038,3574744⟩,
  ⟨3270989,3574700⟩,
  ⟨3270939,3574656⟩,
  ⟨3270890,3574611⟩,
  ⟨3270840,3574567⟩,
  ⟨3270791,3574522⟩,
  ⟨3270741,3574478⟩,
  ⟨3270691,3574434⟩,
  ⟨3270642,3574389⟩,
  ⟨3270592,3574345⟩,
  ⟨3270543,3574301⟩,
  ⟨3270493,3574256⟩,
  ⟨3270444,3574212⟩,
  ⟨3270394,3574168⟩,
  ⟨3270344,3574123⟩,
  ⟨3270295,3574079⟩,
  ⟨3270245,3574035⟩,
  ⟨3270196,3573990⟩,
  ⟨3270146,3573946⟩,
  ⟨3270097,3573902⟩
]

theorem screenA142000Block11776_11808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11776 screenA142000Boundary11808 screenA142000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11776 screenA142000Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11808_11840 : List CellEndpoint := [
  ⟨3270047,3573857⟩,
  ⟨3269998,3573813⟩,
  ⟨3269948,3573769⟩,
  ⟨3269899,3573724⟩,
  ⟨3269849,3573680⟩,
  ⟨3269800,3573636⟩,
  ⟨3269750,3573591⟩,
  ⟨3269701,3573547⟩,
  ⟨3269651,3573503⟩,
  ⟨3269602,3573458⟩,
  ⟨3269552,3573414⟩,
  ⟨3269503,3573370⟩,
  ⟨3269453,3573326⟩,
  ⟨3269404,3573281⟩,
  ⟨3269354,3573237⟩,
  ⟨3269305,3573193⟩,
  ⟨3269255,3573148⟩,
  ⟨3269206,3573104⟩,
  ⟨3269156,3573060⟩,
  ⟨3269107,3573016⟩,
  ⟨3269058,3572971⟩,
  ⟨3269008,3572927⟩,
  ⟨3268959,3572883⟩,
  ⟨3268909,3572839⟩,
  ⟨3268860,3572794⟩,
  ⟨3268810,3572750⟩,
  ⟨3268761,3572706⟩,
  ⟨3268711,3572662⟩,
  ⟨3268662,3572617⟩,
  ⟨3268613,3572573⟩,
  ⟨3268563,3572529⟩,
  ⟨3268514,3572485⟩
]

theorem screenA142000Block11808_11840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11808 screenA142000Boundary11840 screenA142000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11808 screenA142000Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11840_11872 : List CellEndpoint := [
  ⟨3268464,3572440⟩,
  ⟨3268415,3572396⟩,
  ⟨3268365,3572352⟩,
  ⟨3268316,3572308⟩,
  ⟨3268267,3572264⟩,
  ⟨3268217,3572219⟩,
  ⟨3268168,3572175⟩,
  ⟨3268118,3572131⟩,
  ⟨3268069,3572087⟩,
  ⟨3268020,3572043⟩,
  ⟨3267970,3571998⟩,
  ⟨3267921,3571954⟩,
  ⟨3267872,3571910⟩,
  ⟨3267822,3571866⟩,
  ⟨3267773,3571822⟩,
  ⟨3267723,3571777⟩,
  ⟨3267674,3571733⟩,
  ⟨3267625,3571689⟩,
  ⟨3267575,3571645⟩,
  ⟨3267526,3571601⟩,
  ⟨3267477,3571557⟩,
  ⟨3267427,3571512⟩,
  ⟨3267378,3571468⟩,
  ⟨3267328,3571424⟩,
  ⟨3267279,3571380⟩,
  ⟨3267230,3571336⟩,
  ⟨3267180,3571292⟩,
  ⟨3267131,3571248⟩,
  ⟨3267082,3571203⟩,
  ⟨3267032,3571159⟩,
  ⟨3266983,3571115⟩,
  ⟨3266934,3571071⟩
]

theorem screenA142000Block11840_11872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11840 screenA142000Boundary11872 screenA142000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11840 screenA142000Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11872_11904 : List CellEndpoint := [
  ⟨3266884,3571027⟩,
  ⟨3266835,3570983⟩,
  ⟨3266786,3570939⟩,
  ⟨3266737,3570895⟩,
  ⟨3266687,3570851⟩,
  ⟨3266638,3570806⟩,
  ⟨3266589,3570762⟩,
  ⟨3266539,3570718⟩,
  ⟨3266490,3570674⟩,
  ⟨3266441,3570630⟩,
  ⟨3266391,3570586⟩,
  ⟨3266342,3570542⟩,
  ⟨3266293,3570498⟩,
  ⟨3266244,3570454⟩,
  ⟨3266194,3570410⟩,
  ⟨3266145,3570366⟩,
  ⟨3266096,3570321⟩,
  ⟨3266046,3570277⟩,
  ⟨3265997,3570233⟩,
  ⟨3265948,3570189⟩,
  ⟨3265899,3570145⟩,
  ⟨3265849,3570101⟩,
  ⟨3265800,3570057⟩,
  ⟨3265751,3570013⟩,
  ⟨3265702,3569969⟩,
  ⟨3265652,3569925⟩,
  ⟨3265603,3569881⟩,
  ⟨3265554,3569837⟩,
  ⟨3265505,3569793⟩,
  ⟨3265455,3569749⟩,
  ⟨3265406,3569705⟩,
  ⟨3265357,3569661⟩
]

theorem screenA142000Block11872_11904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11872 screenA142000Boundary11904 screenA142000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11872 screenA142000Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11904_11936 : List CellEndpoint := [
  ⟨3265308,3569617⟩,
  ⟨3265259,3569573⟩,
  ⟨3265209,3569529⟩,
  ⟨3265160,3569485⟩,
  ⟨3265111,3569441⟩,
  ⟨3265062,3569397⟩,
  ⟨3265012,3569353⟩,
  ⟨3264963,3569309⟩,
  ⟨3264914,3569265⟩,
  ⟨3264865,3569221⟩,
  ⟨3264816,3569177⟩,
  ⟨3264767,3569133⟩,
  ⟨3264717,3569089⟩,
  ⟨3264668,3569045⟩,
  ⟨3264619,3569001⟩,
  ⟨3264570,3568957⟩,
  ⟨3264521,3568913⟩,
  ⟨3264471,3568869⟩,
  ⟨3264422,3568825⟩,
  ⟨3264373,3568781⟩,
  ⟨3264324,3568737⟩,
  ⟨3264275,3568693⟩,
  ⟨3264226,3568649⟩,
  ⟨3264177,3568605⟩,
  ⟨3264127,3568561⟩,
  ⟨3264078,3568517⟩,
  ⟨3264029,3568474⟩,
  ⟨3263980,3568430⟩,
  ⟨3263931,3568386⟩,
  ⟨3263882,3568342⟩,
  ⟨3263833,3568298⟩,
  ⟨3263783,3568254⟩
]

theorem screenA142000Block11904_11936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11904 screenA142000Boundary11936 screenA142000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11904 screenA142000Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11936_11968 : List CellEndpoint := [
  ⟨3263734,3568210⟩,
  ⟨3263685,3568166⟩,
  ⟨3263636,3568122⟩,
  ⟨3263587,3568078⟩,
  ⟨3263538,3568034⟩,
  ⟨3263489,3567990⟩,
  ⟨3263440,3567947⟩,
  ⟨3263391,3567903⟩,
  ⟨3263342,3567859⟩,
  ⟨3263292,3567815⟩,
  ⟨3263243,3567771⟩,
  ⟨3263194,3567727⟩,
  ⟨3263145,3567683⟩,
  ⟨3263096,3567639⟩,
  ⟨3263047,3567596⟩,
  ⟨3262998,3567552⟩,
  ⟨3262949,3567508⟩,
  ⟨3262900,3567464⟩,
  ⟨3262851,3567420⟩,
  ⟨3262802,3567376⟩,
  ⟨3262753,3567332⟩,
  ⟨3262704,3567289⟩,
  ⟨3262655,3567245⟩,
  ⟨3262606,3567201⟩,
  ⟨3262556,3567157⟩,
  ⟨3262507,3567113⟩,
  ⟨3262458,3567069⟩,
  ⟨3262409,3567026⟩,
  ⟨3262360,3566982⟩,
  ⟨3262311,3566938⟩,
  ⟨3262262,3566894⟩,
  ⟨3262213,3566850⟩
]

theorem screenA142000Block11936_11968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11936 screenA142000Boundary11968 screenA142000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11936 screenA142000Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11968_12000 : List CellEndpoint := [
  ⟨3262164,3566806⟩,
  ⟨3262115,3566763⟩,
  ⟨3262066,3566719⟩,
  ⟨3262017,3566675⟩,
  ⟨3261968,3566631⟩,
  ⟨3261919,3566587⟩,
  ⟨3261870,3566544⟩,
  ⟨3261821,3566500⟩,
  ⟨3261772,3566456⟩,
  ⟨3261723,3566412⟩,
  ⟨3261674,3566368⟩,
  ⟨3261625,3566325⟩,
  ⟨3261576,3566281⟩,
  ⟨3261527,3566237⟩,
  ⟨3261478,3566193⟩,
  ⟨3261429,3566150⟩,
  ⟨3261380,3566106⟩,
  ⟨3261331,3566062⟩,
  ⟨3261283,3566018⟩,
  ⟨3261234,3565975⟩,
  ⟨3261185,3565931⟩,
  ⟨3261136,3565887⟩,
  ⟨3261087,3565843⟩,
  ⟨3261038,3565800⟩,
  ⟨3260989,3565756⟩,
  ⟨3260940,3565712⟩,
  ⟨3260891,3565668⟩,
  ⟨3260842,3565625⟩,
  ⟨3260793,3565581⟩,
  ⟨3260744,3565537⟩,
  ⟨3260695,3565494⟩,
  ⟨3260646,3565450⟩
]

theorem screenA142000Block11968_12000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11968 screenA142000Boundary12000 screenA142000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11968 screenA142000Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12000_12032 : List CellEndpoint := [
  ⟨3260597,3565406⟩,
  ⟨3260548,3565362⟩,
  ⟨3260499,3565319⟩,
  ⟨3260450,3565275⟩,
  ⟨3260402,3565231⟩,
  ⟨3260353,3565188⟩,
  ⟨3260304,3565144⟩,
  ⟨3260255,3565100⟩,
  ⟨3260206,3565057⟩,
  ⟨3260157,3565013⟩,
  ⟨3260108,3564969⟩,
  ⟨3260059,3564926⟩,
  ⟨3260010,3564882⟩,
  ⟨3259961,3564838⟩,
  ⟨3259913,3564795⟩,
  ⟨3259864,3564751⟩,
  ⟨3259815,3564707⟩,
  ⟨3259766,3564664⟩,
  ⟨3259717,3564620⟩,
  ⟨3259668,3564576⟩,
  ⟨3259619,3564533⟩,
  ⟨3259570,3564489⟩,
  ⟨3259522,3564445⟩,
  ⟨3259473,3564402⟩,
  ⟨3259424,3564358⟩,
  ⟨3259375,3564314⟩,
  ⟨3259326,3564271⟩,
  ⟨3259277,3564227⟩,
  ⟨3259228,3564184⟩,
  ⟨3259180,3564140⟩,
  ⟨3259131,3564096⟩,
  ⟨3259082,3564053⟩
]

theorem screenA142000Block12000_12032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12000 screenA142000Boundary12032 screenA142000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12000 screenA142000Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12032_12064 : List CellEndpoint := [
  ⟨3259033,3564009⟩,
  ⟨3258984,3563965⟩,
  ⟨3258936,3563922⟩,
  ⟨3258887,3563878⟩,
  ⟨3258838,3563835⟩,
  ⟨3258789,3563791⟩,
  ⟨3258740,3563747⟩,
  ⟨3258691,3563704⟩,
  ⟨3258643,3563660⟩,
  ⟨3258594,3563617⟩,
  ⟨3258545,3563573⟩,
  ⟨3258496,3563530⟩,
  ⟨3258447,3563486⟩,
  ⟨3258399,3563442⟩,
  ⟨3258350,3563399⟩,
  ⟨3258301,3563355⟩,
  ⟨3258252,3563312⟩,
  ⟨3258204,3563268⟩,
  ⟨3258155,3563225⟩,
  ⟨3258106,3563181⟩,
  ⟨3258057,3563138⟩,
  ⟨3258009,3563094⟩,
  ⟨3257960,3563050⟩,
  ⟨3257911,3563007⟩,
  ⟨3257862,3562963⟩,
  ⟨3257814,3562920⟩,
  ⟨3257765,3562876⟩,
  ⟨3257716,3562833⟩,
  ⟨3257667,3562789⟩,
  ⟨3257619,3562746⟩,
  ⟨3257570,3562702⟩,
  ⟨3257521,3562659⟩
]

theorem screenA142000Block12032_12064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12032 screenA142000Boundary12064 screenA142000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12032 screenA142000Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12064_12096 : List CellEndpoint := [
  ⟨3257472,3562615⟩,
  ⟨3257424,3562572⟩,
  ⟨3257375,3562528⟩,
  ⟨3257326,3562485⟩,
  ⟨3257278,3562441⟩,
  ⟨3257229,3562398⟩,
  ⟨3257180,3562354⟩,
  ⟨3257131,3562311⟩,
  ⟨3257083,3562267⟩,
  ⟨3257034,3562224⟩,
  ⟨3256985,3562180⟩,
  ⟨3256937,3562137⟩,
  ⟨3256888,3562093⟩,
  ⟨3256839,3562050⟩,
  ⟨3256791,3562006⟩,
  ⟨3256742,3561963⟩,
  ⟨3256693,3561920⟩,
  ⟨3256645,3561876⟩,
  ⟨3256596,3561833⟩,
  ⟨3256547,3561789⟩,
  ⟨3256499,3561746⟩,
  ⟨3256450,3561702⟩,
  ⟨3256401,3561659⟩,
  ⟨3256353,3561615⟩,
  ⟨3256304,3561572⟩,
  ⟨3256255,3561529⟩,
  ⟨3256207,3561485⟩,
  ⟨3256158,3561442⟩,
  ⟨3256109,3561398⟩,
  ⟨3256061,3561355⟩,
  ⟨3256012,3561311⟩,
  ⟨3255964,3561268⟩
]

theorem screenA142000Block12064_12096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12064 screenA142000Boundary12096 screenA142000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12064 screenA142000Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12096_12128 : List CellEndpoint := [
  ⟨3255915,3561225⟩,
  ⟨3255866,3561181⟩,
  ⟨3255818,3561138⟩,
  ⟨3255769,3561094⟩,
  ⟨3255720,3561051⟩,
  ⟨3255672,3561008⟩,
  ⟨3255623,3560964⟩,
  ⟨3255575,3560921⟩,
  ⟨3255526,3560877⟩,
  ⟨3255477,3560834⟩,
  ⟨3255429,3560791⟩,
  ⟨3255380,3560747⟩,
  ⟨3255332,3560704⟩,
  ⟨3255283,3560661⟩,
  ⟨3255234,3560617⟩,
  ⟨3255186,3560574⟩,
  ⟨3255137,3560530⟩,
  ⟨3255089,3560487⟩,
  ⟨3255040,3560444⟩,
  ⟨3254992,3560400⟩,
  ⟨3254943,3560357⟩,
  ⟨3254894,3560314⟩,
  ⟨3254846,3560270⟩,
  ⟨3254797,3560227⟩,
  ⟨3254749,3560184⟩,
  ⟨3254700,3560140⟩,
  ⟨3254652,3560097⟩,
  ⟨3254603,3560054⟩,
  ⟨3254555,3560010⟩,
  ⟨3254506,3559967⟩,
  ⟨3254457,3559924⟩,
  ⟨3254409,3559880⟩
]

theorem screenA142000Block12096_12128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12096 screenA142000Boundary12128 screenA142000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12096 screenA142000Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12128_12160 : List CellEndpoint := [
  ⟨3254360,3559837⟩,
  ⟨3254312,3559794⟩,
  ⟨3254263,3559751⟩,
  ⟨3254215,3559707⟩,
  ⟨3254166,3559664⟩,
  ⟨3254118,3559621⟩,
  ⟨3254069,3559577⟩,
  ⟨3254021,3559534⟩,
  ⟨3253972,3559491⟩,
  ⟨3253924,3559448⟩,
  ⟨3253875,3559404⟩,
  ⟨3253827,3559361⟩,
  ⟨3253778,3559318⟩,
  ⟨3253730,3559274⟩,
  ⟨3253681,3559231⟩,
  ⟨3253633,3559188⟩,
  ⟨3253584,3559145⟩,
  ⟨3253536,3559101⟩,
  ⟨3253487,3559058⟩,
  ⟨3253439,3559015⟩,
  ⟨3253390,3558972⟩,
  ⟨3253342,3558928⟩,
  ⟨3253293,3558885⟩,
  ⟨3253245,3558842⟩,
  ⟨3253196,3558799⟩,
  ⟨3253148,3558755⟩,
  ⟨3253100,3558712⟩,
  ⟨3253051,3558669⟩,
  ⟨3253003,3558626⟩,
  ⟨3252954,3558583⟩,
  ⟨3252906,3558539⟩,
  ⟨3252857,3558496⟩
]

theorem screenA142000Block12128_12160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12128 screenA142000Boundary12160 screenA142000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12128 screenA142000Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12160_12192 : List CellEndpoint := [
  ⟨3252809,3558453⟩,
  ⟨3252760,3558410⟩,
  ⟨3252712,3558367⟩,
  ⟨3252664,3558323⟩,
  ⟨3252615,3558280⟩,
  ⟨3252567,3558237⟩,
  ⟨3252518,3558194⟩,
  ⟨3252470,3558151⟩,
  ⟨3252421,3558107⟩,
  ⟨3252373,3558064⟩,
  ⟨3252325,3558021⟩,
  ⟨3252276,3557978⟩,
  ⟨3252228,3557935⟩,
  ⟨3252179,3557892⟩,
  ⟨3252131,3557848⟩,
  ⟨3252083,3557805⟩,
  ⟨3252034,3557762⟩,
  ⟨3251986,3557719⟩,
  ⟨3251938,3557676⟩,
  ⟨3251889,3557633⟩,
  ⟨3251841,3557589⟩,
  ⟨3251792,3557546⟩,
  ⟨3251744,3557503⟩,
  ⟨3251696,3557460⟩,
  ⟨3251647,3557417⟩,
  ⟨3251599,3557374⟩,
  ⟨3251551,3557331⟩,
  ⟨3251502,3557287⟩,
  ⟨3251454,3557244⟩,
  ⟨3251406,3557201⟩,
  ⟨3251357,3557158⟩,
  ⟨3251309,3557115⟩
]

theorem screenA142000Block12160_12192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12160 screenA142000Boundary12192 screenA142000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12160 screenA142000Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12192_12224 : List CellEndpoint := [
  ⟨3251261,3557072⟩,
  ⟨3251212,3557029⟩,
  ⟨3251164,3556986⟩,
  ⟨3251116,3556943⟩,
  ⟨3251067,3556899⟩,
  ⟨3251019,3556856⟩,
  ⟨3250971,3556813⟩,
  ⟨3250922,3556770⟩,
  ⟨3250874,3556727⟩,
  ⟨3250826,3556684⟩,
  ⟨3250777,3556641⟩,
  ⟨3250729,3556598⟩,
  ⟨3250681,3556555⟩,
  ⟨3250632,3556512⟩,
  ⟨3250584,3556469⟩,
  ⟨3250536,3556426⟩,
  ⟨3250488,3556383⟩,
  ⟨3250439,3556339⟩,
  ⟨3250391,3556296⟩,
  ⟨3250343,3556253⟩,
  ⟨3250294,3556210⟩,
  ⟨3250246,3556167⟩,
  ⟨3250198,3556124⟩,
  ⟨3250150,3556081⟩,
  ⟨3250101,3556038⟩,
  ⟨3250053,3555995⟩,
  ⟨3250005,3555952⟩,
  ⟨3249956,3555909⟩,
  ⟨3249908,3555866⟩,
  ⟨3249860,3555823⟩,
  ⟨3249812,3555780⟩,
  ⟨3249763,3555737⟩
]

theorem screenA142000Block12192_12224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12192 screenA142000Boundary12224 screenA142000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12192 screenA142000Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12224_12256 : List CellEndpoint := [
  ⟨3249715,3555694⟩,
  ⟨3249667,3555651⟩,
  ⟨3249619,3555608⟩,
  ⟨3249570,3555565⟩,
  ⟨3249522,3555522⟩,
  ⟨3249474,3555479⟩,
  ⟨3249426,3555436⟩,
  ⟨3249378,3555393⟩,
  ⟨3249329,3555350⟩,
  ⟨3249281,3555307⟩,
  ⟨3249233,3555264⟩,
  ⟨3249185,3555221⟩,
  ⟨3249136,3555178⟩,
  ⟨3249088,3555135⟩,
  ⟨3249040,3555092⟩,
  ⟨3248992,3555049⟩,
  ⟨3248944,3555006⟩,
  ⟨3248895,3554963⟩,
  ⟨3248847,3554920⟩,
  ⟨3248799,3554877⟩,
  ⟨3248751,3554834⟩,
  ⟨3248703,3554791⟩,
  ⟨3248655,3554748⟩,
  ⟨3248606,3554705⟩,
  ⟨3248558,3554663⟩,
  ⟨3248510,3554620⟩,
  ⟨3248462,3554577⟩,
  ⟨3248414,3554534⟩,
  ⟨3248366,3554491⟩,
  ⟨3248317,3554448⟩,
  ⟨3248269,3554405⟩,
  ⟨3248221,3554362⟩
]

theorem screenA142000Block12224_12256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12224 screenA142000Boundary12256 screenA142000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12224 screenA142000Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12256_12288 : List CellEndpoint := [
  ⟨3248173,3554319⟩,
  ⟨3248125,3554276⟩,
  ⟨3248077,3554233⟩,
  ⟨3248029,3554190⟩,
  ⟨3247980,3554148⟩,
  ⟨3247932,3554105⟩,
  ⟨3247884,3554062⟩,
  ⟨3247836,3554019⟩,
  ⟨3247788,3553976⟩,
  ⟨3247740,3553933⟩,
  ⟨3247692,3553890⟩,
  ⟨3247643,3553847⟩,
  ⟨3247595,3553804⟩,
  ⟨3247547,3553762⟩,
  ⟨3247499,3553719⟩,
  ⟨3247451,3553676⟩,
  ⟨3247403,3553633⟩,
  ⟨3247355,3553590⟩,
  ⟨3247307,3553547⟩,
  ⟨3247259,3553504⟩,
  ⟨3247211,3553461⟩,
  ⟨3247162,3553419⟩,
  ⟨3247114,3553376⟩,
  ⟨3247066,3553333⟩,
  ⟨3247018,3553290⟩,
  ⟨3246970,3553247⟩,
  ⟨3246922,3553204⟩,
  ⟨3246874,3553162⟩,
  ⟨3246826,3553119⟩,
  ⟨3246778,3553076⟩,
  ⟨3246730,3553033⟩,
  ⟨3246682,3552990⟩
]

theorem screenA142000Block12256_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12256 screenA142000Boundary12288 screenA142000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12256 screenA142000Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11776_11840 : List CellEndpoint := screenA142000Rows11776_11808++screenA142000Rows11808_11840
theorem screenA142000Block11776_11840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11776 screenA142000Boundary11840 screenA142000Rows11776_11840 :=
  screenA142000Block11776_11808.append screenA142000Block11808_11840

def screenA142000Rows11840_11904 : List CellEndpoint := screenA142000Rows11840_11872++screenA142000Rows11872_11904
theorem screenA142000Block11840_11904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11840 screenA142000Boundary11904 screenA142000Rows11840_11904 :=
  screenA142000Block11840_11872.append screenA142000Block11872_11904

def screenA142000Rows11776_11904 : List CellEndpoint := screenA142000Rows11776_11840++screenA142000Rows11840_11904
theorem screenA142000Block11776_11904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11776 screenA142000Boundary11904 screenA142000Rows11776_11904 :=
  screenA142000Block11776_11840.append screenA142000Block11840_11904

def screenA142000Rows11904_11968 : List CellEndpoint := screenA142000Rows11904_11936++screenA142000Rows11936_11968
theorem screenA142000Block11904_11968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11904 screenA142000Boundary11968 screenA142000Rows11904_11968 :=
  screenA142000Block11904_11936.append screenA142000Block11936_11968

def screenA142000Rows11968_12032 : List CellEndpoint := screenA142000Rows11968_12000++screenA142000Rows12000_12032
theorem screenA142000Block11968_12032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11968 screenA142000Boundary12032 screenA142000Rows11968_12032 :=
  screenA142000Block11968_12000.append screenA142000Block12000_12032

def screenA142000Rows11904_12032 : List CellEndpoint := screenA142000Rows11904_11968++screenA142000Rows11968_12032
theorem screenA142000Block11904_12032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11904 screenA142000Boundary12032 screenA142000Rows11904_12032 :=
  screenA142000Block11904_11968.append screenA142000Block11968_12032

def screenA142000Rows11776_12032 : List CellEndpoint := screenA142000Rows11776_11904++screenA142000Rows11904_12032
theorem screenA142000Block11776_12032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11776 screenA142000Boundary12032 screenA142000Rows11776_12032 :=
  screenA142000Block11776_11904.append screenA142000Block11904_12032

def screenA142000Rows12032_12096 : List CellEndpoint := screenA142000Rows12032_12064++screenA142000Rows12064_12096
theorem screenA142000Block12032_12096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12032 screenA142000Boundary12096 screenA142000Rows12032_12096 :=
  screenA142000Block12032_12064.append screenA142000Block12064_12096

def screenA142000Rows12096_12160 : List CellEndpoint := screenA142000Rows12096_12128++screenA142000Rows12128_12160
theorem screenA142000Block12096_12160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12096 screenA142000Boundary12160 screenA142000Rows12096_12160 :=
  screenA142000Block12096_12128.append screenA142000Block12128_12160

def screenA142000Rows12032_12160 : List CellEndpoint := screenA142000Rows12032_12096++screenA142000Rows12096_12160
theorem screenA142000Block12032_12160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12032 screenA142000Boundary12160 screenA142000Rows12032_12160 :=
  screenA142000Block12032_12096.append screenA142000Block12096_12160

def screenA142000Rows12160_12224 : List CellEndpoint := screenA142000Rows12160_12192++screenA142000Rows12192_12224
theorem screenA142000Block12160_12224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12160 screenA142000Boundary12224 screenA142000Rows12160_12224 :=
  screenA142000Block12160_12192.append screenA142000Block12192_12224

def screenA142000Rows12224_12288 : List CellEndpoint := screenA142000Rows12224_12256++screenA142000Rows12256_12288
theorem screenA142000Block12224_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12224 screenA142000Boundary12288 screenA142000Rows12224_12288 :=
  screenA142000Block12224_12256.append screenA142000Block12256_12288

def screenA142000Rows12160_12288 : List CellEndpoint := screenA142000Rows12160_12224++screenA142000Rows12224_12288
theorem screenA142000Block12160_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12160 screenA142000Boundary12288 screenA142000Rows12160_12288 :=
  screenA142000Block12160_12224.append screenA142000Block12224_12288

def screenA142000Rows12032_12288 : List CellEndpoint := screenA142000Rows12032_12160++screenA142000Rows12160_12288
theorem screenA142000Block12032_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12032 screenA142000Boundary12288 screenA142000Rows12032_12288 :=
  screenA142000Block12032_12160.append screenA142000Block12160_12288

def screenA142000Rows11776_12288 : List CellEndpoint := screenA142000Rows11776_12032++screenA142000Rows12032_12288
theorem screenA142000Block11776_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11776 screenA142000Boundary12288 screenA142000Rows11776_12288 :=
  screenA142000Block11776_12032.append screenA142000Block12032_12288

end V8.RealModel.ScreenGrid
