import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows06656_06688 : List CellEndpoint := [
  ⟨3573418,3851810⟩,
  ⟨3573339,3851737⟩,
  ⟨3573260,3851663⟩,
  ⟨3573181,3851590⟩,
  ⟨3573102,3851516⟩,
  ⟨3573023,3851443⟩,
  ⟨3572944,3851369⟩,
  ⟨3572865,3851296⟩,
  ⟨3572787,3851222⟩,
  ⟨3572708,3851149⟩,
  ⟨3572629,3851075⟩,
  ⟨3572550,3851002⟩,
  ⟨3572471,3850928⟩,
  ⟨3572392,3850855⟩,
  ⟨3572313,3850781⟩,
  ⟨3572235,3850708⟩,
  ⟨3572156,3850635⟩,
  ⟨3572077,3850561⟩,
  ⟨3571998,3850488⟩,
  ⟨3571920,3850414⟩,
  ⟨3571841,3850341⟩,
  ⟨3571762,3850268⟩,
  ⟨3571683,3850194⟩,
  ⟨3571605,3850121⟩,
  ⟨3571526,3850048⟩,
  ⟨3571447,3849974⟩,
  ⟨3571368,3849901⟩,
  ⟨3571290,3849828⟩,
  ⟨3571211,3849754⟩,
  ⟨3571132,3849681⟩,
  ⟨3571054,3849608⟩,
  ⟨3570975,3849534⟩
]

theorem screenA135500Block06656_06688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06656 screenA135500Boundary06688 screenA135500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6656 screenA135500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06688_06720 : List CellEndpoint := [
  ⟨3570896,3849461⟩,
  ⟨3570818,3849388⟩,
  ⟨3570739,3849315⟩,
  ⟨3570661,3849241⟩,
  ⟨3570582,3849168⟩,
  ⟨3570503,3849095⟩,
  ⟨3570425,3849022⟩,
  ⟨3570346,3848949⟩,
  ⟨3570268,3848875⟩,
  ⟨3570189,3848802⟩,
  ⟨3570111,3848729⟩,
  ⟨3570032,3848656⟩,
  ⟨3569954,3848583⟩,
  ⟨3569875,3848510⟩,
  ⟨3569797,3848437⟩,
  ⟨3569718,3848363⟩,
  ⟨3569640,3848290⟩,
  ⟨3569561,3848217⟩,
  ⟨3569483,3848144⟩,
  ⟨3569404,3848071⟩,
  ⟨3569326,3847998⟩,
  ⟨3569247,3847925⟩,
  ⟨3569169,3847852⟩,
  ⟨3569090,3847779⟩,
  ⟨3569012,3847706⟩,
  ⟨3568934,3847633⟩,
  ⟨3568855,3847560⟩,
  ⟨3568777,3847487⟩,
  ⟨3568699,3847414⟩,
  ⟨3568620,3847341⟩,
  ⟨3568542,3847268⟩,
  ⟨3568464,3847195⟩
]

theorem screenA135500Block06688_06720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06688 screenA135500Boundary06720 screenA135500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6688 screenA135500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06720_06752 : List CellEndpoint := [
  ⟨3568385,3847122⟩,
  ⟨3568307,3847049⟩,
  ⟨3568229,3846976⟩,
  ⟨3568150,3846903⟩,
  ⟨3568072,3846830⟩,
  ⟨3567994,3846757⟩,
  ⟨3567915,3846685⟩,
  ⟨3567837,3846612⟩,
  ⟨3567759,3846539⟩,
  ⟨3567681,3846466⟩,
  ⟨3567603,3846393⟩,
  ⟨3567524,3846320⟩,
  ⟨3567446,3846247⟩,
  ⟨3567368,3846175⟩,
  ⟨3567290,3846102⟩,
  ⟨3567212,3846029⟩,
  ⟨3567133,3845956⟩,
  ⟨3567055,3845883⟩,
  ⟨3566977,3845811⟩,
  ⟨3566899,3845738⟩,
  ⟨3566821,3845665⟩,
  ⟨3566743,3845592⟩,
  ⟨3566665,3845520⟩,
  ⟨3566586,3845447⟩,
  ⟨3566508,3845374⟩,
  ⟨3566430,3845301⟩,
  ⟨3566352,3845229⟩,
  ⟨3566274,3845156⟩,
  ⟨3566196,3845083⟩,
  ⟨3566118,3845011⟩,
  ⟨3566040,3844938⟩,
  ⟨3565962,3844865⟩
]

theorem screenA135500Block06720_06752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06720 screenA135500Boundary06752 screenA135500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6720 screenA135500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06752_06784 : List CellEndpoint := [
  ⟨3565884,3844793⟩,
  ⟨3565806,3844720⟩,
  ⟨3565728,3844647⟩,
  ⟨3565650,3844575⟩,
  ⟨3565572,3844502⟩,
  ⟨3565494,3844430⟩,
  ⟨3565416,3844357⟩,
  ⟨3565338,3844285⟩,
  ⟨3565260,3844212⟩,
  ⟨3565182,3844139⟩,
  ⟨3565104,3844067⟩,
  ⟨3565026,3843994⟩,
  ⟨3564949,3843922⟩,
  ⟨3564871,3843849⟩,
  ⟨3564793,3843777⟩,
  ⟨3564715,3843704⟩,
  ⟨3564637,3843632⟩,
  ⟨3564559,3843559⟩,
  ⟨3564481,3843487⟩,
  ⟨3564404,3843414⟩,
  ⟨3564326,3843342⟩,
  ⟨3564248,3843269⟩,
  ⟨3564170,3843197⟩,
  ⟨3564092,3843125⟩,
  ⟨3564015,3843052⟩,
  ⟨3563937,3842980⟩,
  ⟨3563859,3842907⟩,
  ⟨3563781,3842835⟩,
  ⟨3563704,3842763⟩,
  ⟨3563626,3842690⟩,
  ⟨3563548,3842618⟩,
  ⟨3563471,3842546⟩
]

theorem screenA135500Block06752_06784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06752 screenA135500Boundary06784 screenA135500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6752 screenA135500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06784_06816 : List CellEndpoint := [
  ⟨3563393,3842473⟩,
  ⟨3563315,3842401⟩,
  ⟨3563237,3842329⟩,
  ⟨3563160,3842256⟩,
  ⟨3563082,3842184⟩,
  ⟨3563005,3842112⟩,
  ⟨3562927,3842039⟩,
  ⟨3562849,3841967⟩,
  ⟨3562772,3841895⟩,
  ⟨3562694,3841823⟩,
  ⟨3562616,3841750⟩,
  ⟨3562539,3841678⟩,
  ⟨3562461,3841606⟩,
  ⟨3562384,3841534⟩,
  ⟨3562306,3841461⟩,
  ⟨3562229,3841389⟩,
  ⟨3562151,3841317⟩,
  ⟨3562073,3841245⟩,
  ⟨3561996,3841173⟩,
  ⟨3561918,3841101⟩,
  ⟨3561841,3841028⟩,
  ⟨3561763,3840956⟩,
  ⟨3561686,3840884⟩,
  ⟨3561609,3840812⟩,
  ⟨3561531,3840740⟩,
  ⟨3561454,3840668⟩,
  ⟨3561376,3840596⟩,
  ⟨3561299,3840524⟩,
  ⟨3561221,3840451⟩,
  ⟨3561144,3840379⟩,
  ⟨3561066,3840307⟩,
  ⟨3560989,3840235⟩
]

theorem screenA135500Block06784_06816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06784 screenA135500Boundary06816 screenA135500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6784 screenA135500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06816_06848 : List CellEndpoint := [
  ⟨3560912,3840163⟩,
  ⟨3560834,3840091⟩,
  ⟨3560757,3840019⟩,
  ⟨3560680,3839947⟩,
  ⟨3560602,3839875⟩,
  ⟨3560525,3839803⟩,
  ⟨3560448,3839731⟩,
  ⟨3560370,3839659⟩,
  ⟨3560293,3839587⟩,
  ⟨3560216,3839515⟩,
  ⟨3560138,3839443⟩,
  ⟨3560061,3839371⟩,
  ⟨3559984,3839300⟩,
  ⟨3559907,3839228⟩,
  ⟨3559829,3839156⟩,
  ⟨3559752,3839084⟩,
  ⟨3559675,3839012⟩,
  ⟨3559598,3838940⟩,
  ⟨3559520,3838868⟩,
  ⟨3559443,3838796⟩,
  ⟨3559366,3838724⟩,
  ⟨3559289,3838653⟩,
  ⟨3559212,3838581⟩,
  ⟨3559134,3838509⟩,
  ⟨3559057,3838437⟩,
  ⟨3558980,3838365⟩,
  ⟨3558903,3838294⟩,
  ⟨3558826,3838222⟩,
  ⟨3558749,3838150⟩,
  ⟨3558672,3838078⟩,
  ⟨3558594,3838006⟩,
  ⟨3558517,3837935⟩
]

theorem screenA135500Block06816_06848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06816 screenA135500Boundary06848 screenA135500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6816 screenA135500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06848_06880 : List CellEndpoint := [
  ⟨3558440,3837863⟩,
  ⟨3558363,3837791⟩,
  ⟨3558286,3837720⟩,
  ⟨3558209,3837648⟩,
  ⟨3558132,3837576⟩,
  ⟨3558055,3837504⟩,
  ⟨3557978,3837433⟩,
  ⟨3557901,3837361⟩,
  ⟨3557824,3837289⟩,
  ⟨3557747,3837218⟩,
  ⟨3557670,3837146⟩,
  ⟨3557593,3837074⟩,
  ⟨3557516,3837003⟩,
  ⟨3557439,3836931⟩,
  ⟨3557362,3836860⟩,
  ⟨3557285,3836788⟩,
  ⟨3557208,3836716⟩,
  ⟨3557131,3836645⟩,
  ⟨3557054,3836573⟩,
  ⟨3556978,3836502⟩,
  ⟨3556901,3836430⟩,
  ⟨3556824,3836359⟩,
  ⟨3556747,3836287⟩,
  ⟨3556670,3836216⟩,
  ⟨3556593,3836144⟩,
  ⟨3556516,3836072⟩,
  ⟨3556439,3836001⟩,
  ⟨3556363,3835929⟩,
  ⟨3556286,3835858⟩,
  ⟨3556209,3835787⟩,
  ⟨3556132,3835715⟩,
  ⟨3556055,3835644⟩
]

theorem screenA135500Block06848_06880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06848 screenA135500Boundary06880 screenA135500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6848 screenA135500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06880_06912 : List CellEndpoint := [
  ⟨3555979,3835572⟩,
  ⟨3555902,3835501⟩,
  ⟨3555825,3835429⟩,
  ⟨3555748,3835358⟩,
  ⟨3555672,3835286⟩,
  ⟨3555595,3835215⟩,
  ⟨3555518,3835144⟩,
  ⟨3555441,3835072⟩,
  ⟨3555365,3835001⟩,
  ⟨3555288,3834930⟩,
  ⟨3555211,3834858⟩,
  ⟨3555135,3834787⟩,
  ⟨3555058,3834716⟩,
  ⟨3554981,3834644⟩,
  ⟨3554905,3834573⟩,
  ⟨3554828,3834502⟩,
  ⟨3554751,3834430⟩,
  ⟨3554675,3834359⟩,
  ⟨3554598,3834288⟩,
  ⟨3554522,3834216⟩,
  ⟨3554445,3834145⟩,
  ⟨3554368,3834074⟩,
  ⟨3554292,3834003⟩,
  ⟨3554215,3833931⟩,
  ⟨3554139,3833860⟩,
  ⟨3554062,3833789⟩,
  ⟨3553986,3833718⟩,
  ⟨3553909,3833647⟩,
  ⟨3553833,3833575⟩,
  ⟨3553756,3833504⟩,
  ⟨3553680,3833433⟩,
  ⟨3553603,3833362⟩
]

theorem screenA135500Block06880_06912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06880 screenA135500Boundary06912 screenA135500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6880 screenA135500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06912_06944 : List CellEndpoint := [
  ⟨3553527,3833291⟩,
  ⟨3553450,3833220⟩,
  ⟨3553374,3833149⟩,
  ⟨3553297,3833077⟩,
  ⟨3553221,3833006⟩,
  ⟨3553144,3832935⟩,
  ⟨3553068,3832864⟩,
  ⟨3552992,3832793⟩,
  ⟨3552915,3832722⟩,
  ⟨3552839,3832651⟩,
  ⟨3552762,3832580⟩,
  ⟨3552686,3832509⟩,
  ⟨3552610,3832438⟩,
  ⟨3552533,3832367⟩,
  ⟨3552457,3832296⟩,
  ⟨3552381,3832225⟩,
  ⟨3552304,3832154⟩,
  ⟨3552228,3832083⟩,
  ⟨3552152,3832012⟩,
  ⟨3552075,3831941⟩,
  ⟨3551999,3831870⟩,
  ⟨3551923,3831799⟩,
  ⟨3551847,3831728⟩,
  ⟨3551770,3831657⟩,
  ⟨3551694,3831586⟩,
  ⟨3551618,3831515⟩,
  ⟨3551542,3831444⟩,
  ⟨3551465,3831373⟩,
  ⟨3551389,3831302⟩,
  ⟨3551313,3831231⟩,
  ⟨3551237,3831160⟩,
  ⟨3551161,3831090⟩
]

theorem screenA135500Block06912_06944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06912 screenA135500Boundary06944 screenA135500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6912 screenA135500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06944_06976 : List CellEndpoint := [
  ⟨3551084,3831019⟩,
  ⟨3551008,3830948⟩,
  ⟨3550932,3830877⟩,
  ⟨3550856,3830806⟩,
  ⟨3550780,3830735⟩,
  ⟨3550704,3830665⟩,
  ⟨3550627,3830594⟩,
  ⟨3550551,3830523⟩,
  ⟨3550475,3830452⟩,
  ⟨3550399,3830381⟩,
  ⟨3550323,3830311⟩,
  ⟨3550247,3830240⟩,
  ⟨3550171,3830169⟩,
  ⟨3550095,3830098⟩,
  ⟨3550019,3830028⟩,
  ⟨3549943,3829957⟩,
  ⟨3549867,3829886⟩,
  ⟨3549791,3829815⟩,
  ⟨3549715,3829745⟩,
  ⟨3549639,3829674⟩,
  ⟨3549563,3829603⟩,
  ⟨3549487,3829533⟩,
  ⟨3549411,3829462⟩,
  ⟨3549335,3829391⟩,
  ⟨3549259,3829321⟩,
  ⟨3549183,3829250⟩,
  ⟨3549107,3829179⟩,
  ⟨3549031,3829109⟩,
  ⟨3548955,3829038⟩,
  ⟨3548879,3828968⟩,
  ⟨3548803,3828897⟩,
  ⟨3548727,3828826⟩
]

theorem screenA135500Block06944_06976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06944 screenA135500Boundary06976 screenA135500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6944 screenA135500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06976_07008 : List CellEndpoint := [
  ⟨3548651,3828756⟩,
  ⟨3548575,3828685⟩,
  ⟨3548500,3828615⟩,
  ⟨3548424,3828544⟩,
  ⟨3548348,3828474⟩,
  ⟨3548272,3828403⟩,
  ⟨3548196,3828333⟩,
  ⟨3548120,3828262⟩,
  ⟨3548045,3828192⟩,
  ⟨3547969,3828121⟩,
  ⟨3547893,3828051⟩,
  ⟨3547817,3827980⟩,
  ⟨3547741,3827910⟩,
  ⟨3547666,3827839⟩,
  ⟨3547590,3827769⟩,
  ⟨3547514,3827698⟩,
  ⟨3547438,3827628⟩,
  ⟨3547363,3827558⟩,
  ⟨3547287,3827487⟩,
  ⟨3547211,3827417⟩,
  ⟨3547135,3827346⟩,
  ⟨3547060,3827276⟩,
  ⟨3546984,3827206⟩,
  ⟨3546908,3827135⟩,
  ⟨3546833,3827065⟩,
  ⟨3546757,3826994⟩,
  ⟨3546681,3826924⟩,
  ⟨3546606,3826854⟩,
  ⟨3546530,3826783⟩,
  ⟨3546455,3826713⟩,
  ⟨3546379,3826643⟩,
  ⟨3546303,3826573⟩
]

theorem screenA135500Block06976_07008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06976 screenA135500Boundary07008 screenA135500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6976 screenA135500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07008_07040 : List CellEndpoint := [
  ⟨3546228,3826502⟩,
  ⟨3546152,3826432⟩,
  ⟨3546077,3826362⟩,
  ⟨3546001,3826291⟩,
  ⟨3545926,3826221⟩,
  ⟨3545850,3826151⟩,
  ⟨3545774,3826081⟩,
  ⟨3545699,3826010⟩,
  ⟨3545623,3825940⟩,
  ⟨3545548,3825870⟩,
  ⟨3545472,3825800⟩,
  ⟨3545397,3825730⟩,
  ⟨3545321,3825659⟩,
  ⟨3545246,3825589⟩,
  ⟨3545170,3825519⟩,
  ⟨3545095,3825449⟩,
  ⟨3545020,3825379⟩,
  ⟨3544944,3825309⟩,
  ⟨3544869,3825239⟩,
  ⟨3544793,3825168⟩,
  ⟨3544718,3825098⟩,
  ⟨3544642,3825028⟩,
  ⟨3544567,3824958⟩,
  ⟨3544492,3824888⟩,
  ⟨3544416,3824818⟩,
  ⟨3544341,3824748⟩,
  ⟨3544266,3824678⟩,
  ⟨3544190,3824608⟩,
  ⟨3544115,3824538⟩,
  ⟨3544040,3824468⟩,
  ⟨3543964,3824398⟩,
  ⟨3543889,3824328⟩
]

theorem screenA135500Block07008_07040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07008 screenA135500Boundary07040 screenA135500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7008 screenA135500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07040_07072 : List CellEndpoint := [
  ⟨3543814,3824258⟩,
  ⟨3543738,3824188⟩,
  ⟨3543663,3824118⟩,
  ⟨3543588,3824048⟩,
  ⟨3543512,3823978⟩,
  ⟨3543437,3823908⟩,
  ⟨3543362,3823838⟩,
  ⟨3543287,3823768⟩,
  ⟨3543212,3823698⟩,
  ⟨3543136,3823628⟩,
  ⟨3543061,3823558⟩,
  ⟨3542986,3823488⟩,
  ⟨3542911,3823418⟩,
  ⟨3542836,3823348⟩,
  ⟨3542760,3823279⟩,
  ⟨3542685,3823209⟩,
  ⟨3542610,3823139⟩,
  ⟨3542535,3823069⟩,
  ⟨3542460,3822999⟩,
  ⟨3542385,3822929⟩,
  ⟨3542309,3822859⟩,
  ⟨3542234,3822790⟩,
  ⟨3542159,3822720⟩,
  ⟨3542084,3822650⟩,
  ⟨3542009,3822580⟩,
  ⟨3541934,3822510⟩,
  ⟨3541859,3822441⟩,
  ⟨3541784,3822371⟩,
  ⟨3541709,3822301⟩,
  ⟨3541634,3822231⟩,
  ⟨3541559,3822162⟩,
  ⟨3541484,3822092⟩
]

theorem screenA135500Block07040_07072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07040 screenA135500Boundary07072 screenA135500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7040 screenA135500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07072_07104 : List CellEndpoint := [
  ⟨3541409,3822022⟩,
  ⟨3541334,3821952⟩,
  ⟨3541259,3821883⟩,
  ⟨3541184,3821813⟩,
  ⟨3541109,3821743⟩,
  ⟨3541034,3821674⟩,
  ⟨3540959,3821604⟩,
  ⟨3540884,3821534⟩,
  ⟨3540809,3821465⟩,
  ⟨3540734,3821395⟩,
  ⟨3540659,3821325⟩,
  ⟨3540584,3821256⟩,
  ⟨3540509,3821186⟩,
  ⟨3540434,3821116⟩,
  ⟨3540359,3821047⟩,
  ⟨3540284,3820977⟩,
  ⟨3540209,3820908⟩,
  ⟨3540135,3820838⟩,
  ⟨3540060,3820769⟩,
  ⟨3539985,3820699⟩,
  ⟨3539910,3820629⟩,
  ⟨3539835,3820560⟩,
  ⟨3539760,3820490⟩,
  ⟨3539686,3820421⟩,
  ⟨3539611,3820351⟩,
  ⟨3539536,3820282⟩,
  ⟨3539461,3820212⟩,
  ⟨3539386,3820143⟩,
  ⟨3539312,3820073⟩,
  ⟨3539237,3820004⟩,
  ⟨3539162,3819934⟩,
  ⟨3539087,3819865⟩
]

theorem screenA135500Block07072_07104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07072 screenA135500Boundary07104 screenA135500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7072 screenA135500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07104_07136 : List CellEndpoint := [
  ⟨3539013,3819795⟩,
  ⟨3538938,3819726⟩,
  ⟨3538863,3819657⟩,
  ⟨3538788,3819587⟩,
  ⟨3538714,3819518⟩,
  ⟨3538639,3819448⟩,
  ⟨3538564,3819379⟩,
  ⟨3538490,3819310⟩,
  ⟨3538415,3819240⟩,
  ⟨3538340,3819171⟩,
  ⟨3538266,3819101⟩,
  ⟨3538191,3819032⟩,
  ⟨3538117,3818963⟩,
  ⟨3538042,3818893⟩,
  ⟨3537967,3818824⟩,
  ⟨3537893,3818755⟩,
  ⟨3537818,3818685⟩,
  ⟨3537744,3818616⟩,
  ⟨3537669,3818547⟩,
  ⟨3537594,3818478⟩,
  ⟨3537520,3818408⟩,
  ⟨3537445,3818339⟩,
  ⟨3537371,3818270⟩,
  ⟨3537296,3818201⟩,
  ⟨3537222,3818131⟩,
  ⟨3537147,3818062⟩,
  ⟨3537073,3817993⟩,
  ⟨3536998,3817924⟩,
  ⟨3536924,3817854⟩,
  ⟨3536849,3817785⟩,
  ⟨3536775,3817716⟩,
  ⟨3536700,3817647⟩
]

theorem screenA135500Block07104_07136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07104 screenA135500Boundary07136 screenA135500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7104 screenA135500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07136_07168 : List CellEndpoint := [
  ⟨3536626,3817578⟩,
  ⟨3536551,3817509⟩,
  ⟨3536477,3817439⟩,
  ⟨3536403,3817370⟩,
  ⟨3536328,3817301⟩,
  ⟨3536254,3817232⟩,
  ⟨3536179,3817163⟩,
  ⟨3536105,3817094⟩,
  ⟨3536031,3817025⟩,
  ⟨3535956,3816956⟩,
  ⟨3535882,3816886⟩,
  ⟨3535807,3816817⟩,
  ⟨3535733,3816748⟩,
  ⟨3535659,3816679⟩,
  ⟨3535584,3816610⟩,
  ⟨3535510,3816541⟩,
  ⟨3535436,3816472⟩,
  ⟨3535362,3816403⟩,
  ⟨3535287,3816334⟩,
  ⟨3535213,3816265⟩,
  ⟨3535139,3816196⟩,
  ⟨3535064,3816127⟩,
  ⟨3534990,3816058⟩,
  ⟨3534916,3815989⟩,
  ⟨3534842,3815920⟩,
  ⟨3534767,3815851⟩,
  ⟨3534693,3815782⟩,
  ⟨3534619,3815713⟩,
  ⟨3534545,3815644⟩,
  ⟨3534471,3815575⟩,
  ⟨3534396,3815507⟩,
  ⟨3534322,3815438⟩
]

theorem screenA135500Block07136_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07136 screenA135500Boundary07168 screenA135500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7136 screenA135500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06656_06720 : List CellEndpoint := screenA135500Rows06656_06688++screenA135500Rows06688_06720
theorem screenA135500Block06656_06720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06656 screenA135500Boundary06720 screenA135500Rows06656_06720 :=
  screenA135500Block06656_06688.append screenA135500Block06688_06720

def screenA135500Rows06720_06784 : List CellEndpoint := screenA135500Rows06720_06752++screenA135500Rows06752_06784
theorem screenA135500Block06720_06784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06720 screenA135500Boundary06784 screenA135500Rows06720_06784 :=
  screenA135500Block06720_06752.append screenA135500Block06752_06784

def screenA135500Rows06656_06784 : List CellEndpoint := screenA135500Rows06656_06720++screenA135500Rows06720_06784
theorem screenA135500Block06656_06784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06656 screenA135500Boundary06784 screenA135500Rows06656_06784 :=
  screenA135500Block06656_06720.append screenA135500Block06720_06784

def screenA135500Rows06784_06848 : List CellEndpoint := screenA135500Rows06784_06816++screenA135500Rows06816_06848
theorem screenA135500Block06784_06848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06784 screenA135500Boundary06848 screenA135500Rows06784_06848 :=
  screenA135500Block06784_06816.append screenA135500Block06816_06848

def screenA135500Rows06848_06912 : List CellEndpoint := screenA135500Rows06848_06880++screenA135500Rows06880_06912
theorem screenA135500Block06848_06912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06848 screenA135500Boundary06912 screenA135500Rows06848_06912 :=
  screenA135500Block06848_06880.append screenA135500Block06880_06912

def screenA135500Rows06784_06912 : List CellEndpoint := screenA135500Rows06784_06848++screenA135500Rows06848_06912
theorem screenA135500Block06784_06912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06784 screenA135500Boundary06912 screenA135500Rows06784_06912 :=
  screenA135500Block06784_06848.append screenA135500Block06848_06912

def screenA135500Rows06656_06912 : List CellEndpoint := screenA135500Rows06656_06784++screenA135500Rows06784_06912
theorem screenA135500Block06656_06912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06656 screenA135500Boundary06912 screenA135500Rows06656_06912 :=
  screenA135500Block06656_06784.append screenA135500Block06784_06912

def screenA135500Rows06912_06976 : List CellEndpoint := screenA135500Rows06912_06944++screenA135500Rows06944_06976
theorem screenA135500Block06912_06976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06912 screenA135500Boundary06976 screenA135500Rows06912_06976 :=
  screenA135500Block06912_06944.append screenA135500Block06944_06976

def screenA135500Rows06976_07040 : List CellEndpoint := screenA135500Rows06976_07008++screenA135500Rows07008_07040
theorem screenA135500Block06976_07040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06976 screenA135500Boundary07040 screenA135500Rows06976_07040 :=
  screenA135500Block06976_07008.append screenA135500Block07008_07040

def screenA135500Rows06912_07040 : List CellEndpoint := screenA135500Rows06912_06976++screenA135500Rows06976_07040
theorem screenA135500Block06912_07040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06912 screenA135500Boundary07040 screenA135500Rows06912_07040 :=
  screenA135500Block06912_06976.append screenA135500Block06976_07040

def screenA135500Rows07040_07104 : List CellEndpoint := screenA135500Rows07040_07072++screenA135500Rows07072_07104
theorem screenA135500Block07040_07104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07040 screenA135500Boundary07104 screenA135500Rows07040_07104 :=
  screenA135500Block07040_07072.append screenA135500Block07072_07104

def screenA135500Rows07104_07168 : List CellEndpoint := screenA135500Rows07104_07136++screenA135500Rows07136_07168
theorem screenA135500Block07104_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07104 screenA135500Boundary07168 screenA135500Rows07104_07168 :=
  screenA135500Block07104_07136.append screenA135500Block07136_07168

def screenA135500Rows07040_07168 : List CellEndpoint := screenA135500Rows07040_07104++screenA135500Rows07104_07168
theorem screenA135500Block07040_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07040 screenA135500Boundary07168 screenA135500Rows07040_07168 :=
  screenA135500Block07040_07104.append screenA135500Block07104_07168

def screenA135500Rows06912_07168 : List CellEndpoint := screenA135500Rows06912_07040++screenA135500Rows07040_07168
theorem screenA135500Block06912_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06912 screenA135500Boundary07168 screenA135500Rows06912_07168 :=
  screenA135500Block06912_07040.append screenA135500Block07040_07168

def screenA135500Rows06656_07168 : List CellEndpoint := screenA135500Rows06656_06912++screenA135500Rows06912_07168
theorem screenA135500Block06656_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06656 screenA135500Boundary07168 screenA135500Rows06656_07168 :=
  screenA135500Block06656_06912.append screenA135500Block06912_07168

end V8.RealModel.ScreenGrid
