import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows06656_06688 : List CellEndpoint := [
  ⟨3534637,3815512⟩,
  ⟨3534558,3815438⟩,
  ⟨3534478,3815364⟩,
  ⟨3534398,3815289⟩,
  ⟨3534319,3815215⟩,
  ⟨3534239,3815141⟩,
  ⟨3534159,3815067⟩,
  ⟨3534080,3814993⟩,
  ⟨3534000,3814919⟩,
  ⟨3533921,3814845⟩,
  ⟨3533841,3814770⟩,
  ⟨3533761,3814696⟩,
  ⟨3533682,3814622⟩,
  ⟨3533602,3814548⟩,
  ⟨3533523,3814474⟩,
  ⟨3533443,3814400⟩,
  ⟨3533364,3814326⟩,
  ⟨3533284,3814252⟩,
  ⟨3533205,3814178⟩,
  ⟨3533125,3814104⟩,
  ⟨3533046,3814030⟩,
  ⟨3532966,3813956⟩,
  ⟨3532887,3813882⟩,
  ⟨3532807,3813808⟩,
  ⟨3532728,3813734⟩,
  ⟨3532648,3813660⟩,
  ⟨3532569,3813586⟩,
  ⟨3532489,3813512⟩,
  ⟨3532410,3813438⟩,
  ⟨3532331,3813364⟩,
  ⟨3532251,3813291⟩,
  ⟨3532172,3813217⟩
]

theorem screenA118500Block06656_06688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06656 screenA118500Boundary06688 screenA118500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6656 screenA118500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06688_06720 : List CellEndpoint := [
  ⟨3532092,3813143⟩,
  ⟨3532013,3813069⟩,
  ⟨3531934,3812995⟩,
  ⟨3531854,3812921⟩,
  ⟨3531775,3812847⟩,
  ⟨3531696,3812774⟩,
  ⟨3531616,3812700⟩,
  ⟨3531537,3812626⟩,
  ⟨3531458,3812552⟩,
  ⟨3531379,3812478⟩,
  ⟨3531299,3812404⟩,
  ⟨3531220,3812331⟩,
  ⟨3531141,3812257⟩,
  ⟨3531062,3812183⟩,
  ⟨3530982,3812109⟩,
  ⟨3530903,3812036⟩,
  ⟨3530824,3811962⟩,
  ⟨3530745,3811888⟩,
  ⟨3530665,3811815⟩,
  ⟨3530586,3811741⟩,
  ⟨3530507,3811667⟩,
  ⟨3530428,3811593⟩,
  ⟨3530349,3811520⟩,
  ⟨3530270,3811446⟩,
  ⟨3530191,3811373⟩,
  ⟨3530111,3811299⟩,
  ⟨3530032,3811225⟩,
  ⟨3529953,3811152⟩,
  ⟨3529874,3811078⟩,
  ⟨3529795,3811004⟩,
  ⟨3529716,3810931⟩,
  ⟨3529637,3810857⟩
]

theorem screenA118500Block06688_06720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06688 screenA118500Boundary06720 screenA118500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6688 screenA118500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06720_06752 : List CellEndpoint := [
  ⟨3529558,3810784⟩,
  ⟨3529479,3810710⟩,
  ⟨3529400,3810637⟩,
  ⟨3529321,3810563⟩,
  ⟨3529242,3810489⟩,
  ⟨3529163,3810416⟩,
  ⟨3529084,3810342⟩,
  ⟨3529005,3810269⟩,
  ⟨3528926,3810195⟩,
  ⟨3528847,3810122⟩,
  ⟨3528768,3810048⟩,
  ⟨3528689,3809975⟩,
  ⟨3528610,3809902⟩,
  ⟨3528531,3809828⟩,
  ⟨3528452,3809755⟩,
  ⟨3528373,3809681⟩,
  ⟨3528295,3809608⟩,
  ⟨3528216,3809534⟩,
  ⟨3528137,3809461⟩,
  ⟨3528058,3809388⟩,
  ⟨3527979,3809314⟩,
  ⟨3527900,3809241⟩,
  ⟨3527821,3809168⟩,
  ⟨3527743,3809094⟩,
  ⟨3527664,3809021⟩,
  ⟨3527585,3808948⟩,
  ⟨3527506,3808874⟩,
  ⟨3527427,3808801⟩,
  ⟨3527349,3808728⟩,
  ⟨3527270,3808654⟩,
  ⟨3527191,3808581⟩,
  ⟨3527112,3808508⟩
]

theorem screenA118500Block06720_06752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06720 screenA118500Boundary06752 screenA118500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6720 screenA118500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06752_06784 : List CellEndpoint := [
  ⟨3527034,3808434⟩,
  ⟨3526955,3808361⟩,
  ⟨3526876,3808288⟩,
  ⟨3526798,3808215⟩,
  ⟨3526719,3808142⟩,
  ⟨3526640,3808068⟩,
  ⟨3526561,3807995⟩,
  ⟨3526483,3807922⟩,
  ⟨3526404,3807849⟩,
  ⟨3526326,3807776⟩,
  ⟨3526247,3807702⟩,
  ⟨3526168,3807629⟩,
  ⟨3526090,3807556⟩,
  ⟨3526011,3807483⟩,
  ⟨3525932,3807410⟩,
  ⟨3525854,3807337⟩,
  ⟨3525775,3807264⟩,
  ⟨3525697,3807190⟩,
  ⟨3525618,3807117⟩,
  ⟨3525540,3807044⟩,
  ⟨3525461,3806971⟩,
  ⟨3525382,3806898⟩,
  ⟨3525304,3806825⟩,
  ⟨3525225,3806752⟩,
  ⟨3525147,3806679⟩,
  ⟨3525068,3806606⟩,
  ⟨3524990,3806533⟩,
  ⟨3524912,3806460⟩,
  ⟨3524833,3806387⟩,
  ⟨3524755,3806314⟩,
  ⟨3524676,3806241⟩,
  ⟨3524598,3806168⟩
]

theorem screenA118500Block06752_06784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06752 screenA118500Boundary06784 screenA118500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6752 screenA118500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06784_06816 : List CellEndpoint := [
  ⟨3524519,3806095⟩,
  ⟨3524441,3806022⟩,
  ⟨3524362,3805949⟩,
  ⟨3524284,3805876⟩,
  ⟨3524206,3805803⟩,
  ⟨3524127,3805730⟩,
  ⟨3524049,3805658⟩,
  ⟨3523971,3805585⟩,
  ⟨3523892,3805512⟩,
  ⟨3523814,3805439⟩,
  ⟨3523736,3805366⟩,
  ⟨3523657,3805293⟩,
  ⟨3523579,3805220⟩,
  ⟨3523501,3805147⟩,
  ⟨3523422,3805075⟩,
  ⟨3523344,3805002⟩,
  ⟨3523266,3804929⟩,
  ⟨3523188,3804856⟩,
  ⟨3523109,3804783⟩,
  ⟨3523031,3804711⟩,
  ⟨3522953,3804638⟩,
  ⟨3522875,3804565⟩,
  ⟨3522797,3804492⟩,
  ⟨3522718,3804420⟩,
  ⟨3522640,3804347⟩,
  ⟨3522562,3804274⟩,
  ⟨3522484,3804202⟩,
  ⟨3522406,3804129⟩,
  ⟨3522328,3804056⟩,
  ⟨3522249,3803983⟩,
  ⟨3522171,3803911⟩,
  ⟨3522093,3803838⟩
]

theorem screenA118500Block06784_06816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06784 screenA118500Boundary06816 screenA118500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6784 screenA118500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06816_06848 : List CellEndpoint := [
  ⟨3522015,3803765⟩,
  ⟨3521937,3803693⟩,
  ⟨3521859,3803620⟩,
  ⟨3521781,3803548⟩,
  ⟨3521703,3803475⟩,
  ⟨3521625,3803402⟩,
  ⟨3521547,3803330⟩,
  ⟨3521469,3803257⟩,
  ⟨3521391,3803185⟩,
  ⟨3521313,3803112⟩,
  ⟨3521235,3803039⟩,
  ⟨3521157,3802967⟩,
  ⟨3521079,3802894⟩,
  ⟨3521001,3802822⟩,
  ⟨3520923,3802749⟩,
  ⟨3520845,3802677⟩,
  ⟨3520767,3802604⟩,
  ⟨3520689,3802532⟩,
  ⟨3520611,3802459⟩,
  ⟨3520533,3802387⟩,
  ⟨3520455,3802314⟩,
  ⟨3520377,3802242⟩,
  ⟨3520299,3802169⟩,
  ⟨3520221,3802097⟩,
  ⟨3520144,3802025⟩,
  ⟨3520066,3801952⟩,
  ⟨3519988,3801880⟩,
  ⟨3519910,3801807⟩,
  ⟨3519832,3801735⟩,
  ⟨3519754,3801663⟩,
  ⟨3519676,3801590⟩,
  ⟨3519599,3801518⟩
]

theorem screenA118500Block06816_06848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06816 screenA118500Boundary06848 screenA118500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6816 screenA118500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06848_06880 : List CellEndpoint := [
  ⟨3519521,3801445⟩,
  ⟨3519443,3801373⟩,
  ⟨3519365,3801301⟩,
  ⟨3519288,3801228⟩,
  ⟨3519210,3801156⟩,
  ⟨3519132,3801084⟩,
  ⟨3519054,3801011⟩,
  ⟨3518977,3800939⟩,
  ⟨3518899,3800867⟩,
  ⟨3518821,3800795⟩,
  ⟨3518743,3800722⟩,
  ⟨3518666,3800650⟩,
  ⟨3518588,3800578⟩,
  ⟨3518510,3800506⟩,
  ⟨3518433,3800433⟩,
  ⟨3518355,3800361⟩,
  ⟨3518277,3800289⟩,
  ⟨3518200,3800217⟩,
  ⟨3518122,3800145⟩,
  ⟨3518045,3800072⟩,
  ⟨3517967,3800000⟩,
  ⟨3517889,3799928⟩,
  ⟨3517812,3799856⟩,
  ⟨3517734,3799784⟩,
  ⟨3517657,3799712⟩,
  ⟨3517579,3799640⟩,
  ⟨3517501,3799567⟩,
  ⟨3517424,3799495⟩,
  ⟨3517346,3799423⟩,
  ⟨3517269,3799351⟩,
  ⟨3517191,3799279⟩,
  ⟨3517114,3799207⟩
]

theorem screenA118500Block06848_06880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06848 screenA118500Boundary06880 screenA118500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6848 screenA118500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06880_06912 : List CellEndpoint := [
  ⟨3517036,3799135⟩,
  ⟨3516959,3799063⟩,
  ⟨3516881,3798991⟩,
  ⟨3516804,3798919⟩,
  ⟨3516726,3798847⟩,
  ⟨3516649,3798775⟩,
  ⟨3516572,3798703⟩,
  ⟨3516494,3798631⟩,
  ⟨3516417,3798559⟩,
  ⟨3516339,3798487⟩,
  ⟨3516262,3798415⟩,
  ⟨3516185,3798343⟩,
  ⟨3516107,3798271⟩,
  ⟨3516030,3798199⟩,
  ⟨3515952,3798127⟩,
  ⟨3515875,3798055⟩,
  ⟨3515798,3797983⟩,
  ⟨3515720,3797911⟩,
  ⟨3515643,3797840⟩,
  ⟨3515566,3797768⟩,
  ⟨3515488,3797696⟩,
  ⟨3515411,3797624⟩,
  ⟨3515334,3797552⟩,
  ⟨3515257,3797480⟩,
  ⟨3515179,3797408⟩,
  ⟨3515102,3797337⟩,
  ⟨3515025,3797265⟩,
  ⟨3514948,3797193⟩,
  ⟨3514870,3797121⟩,
  ⟨3514793,3797049⟩,
  ⟨3514716,3796978⟩,
  ⟨3514639,3796906⟩
]

theorem screenA118500Block06880_06912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06880 screenA118500Boundary06912 screenA118500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6880 screenA118500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06912_06944 : List CellEndpoint := [
  ⟨3514562,3796834⟩,
  ⟨3514484,3796762⟩,
  ⟨3514407,3796690⟩,
  ⟨3514330,3796619⟩,
  ⟨3514253,3796547⟩,
  ⟨3514176,3796475⟩,
  ⟨3514099,3796404⟩,
  ⟨3514021,3796332⟩,
  ⟨3513944,3796260⟩,
  ⟨3513867,3796189⟩,
  ⟨3513790,3796117⟩,
  ⟨3513713,3796045⟩,
  ⟨3513636,3795974⟩,
  ⟨3513559,3795902⟩,
  ⟨3513482,3795830⟩,
  ⟨3513405,3795759⟩,
  ⟨3513328,3795687⟩,
  ⟨3513251,3795615⟩,
  ⟨3513174,3795544⟩,
  ⟨3513097,3795472⟩,
  ⟨3513020,3795401⟩,
  ⟨3512943,3795329⟩,
  ⟨3512866,3795258⟩,
  ⟨3512789,3795186⟩,
  ⟨3512712,3795114⟩,
  ⟨3512635,3795043⟩,
  ⟨3512558,3794971⟩,
  ⟨3512481,3794900⟩,
  ⟨3512404,3794828⟩,
  ⟨3512327,3794757⟩,
  ⟨3512250,3794685⟩,
  ⟨3512173,3794614⟩
]

theorem screenA118500Block06912_06944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06912 screenA118500Boundary06944 screenA118500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6912 screenA118500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06944_06976 : List CellEndpoint := [
  ⟨3512096,3794542⟩,
  ⟨3512020,3794471⟩,
  ⟨3511943,3794399⟩,
  ⟨3511866,3794328⟩,
  ⟨3511789,3794257⟩,
  ⟨3511712,3794185⟩,
  ⟨3511635,3794114⟩,
  ⟨3511559,3794042⟩,
  ⟨3511482,3793971⟩,
  ⟨3511405,3793900⟩,
  ⟨3511328,3793828⟩,
  ⟨3511251,3793757⟩,
  ⟨3511175,3793685⟩,
  ⟨3511098,3793614⟩,
  ⟨3511021,3793543⟩,
  ⟨3510944,3793471⟩,
  ⟨3510868,3793400⟩,
  ⟨3510791,3793329⟩,
  ⟨3510714,3793257⟩,
  ⟨3510637,3793186⟩,
  ⟨3510561,3793115⟩,
  ⟨3510484,3793044⟩,
  ⟨3510407,3792972⟩,
  ⟨3510331,3792901⟩,
  ⟨3510254,3792830⟩,
  ⟨3510177,3792759⟩,
  ⟨3510101,3792687⟩,
  ⟨3510024,3792616⟩,
  ⟨3509947,3792545⟩,
  ⟨3509871,3792474⟩,
  ⟨3509794,3792402⟩,
  ⟨3509718,3792331⟩
]

theorem screenA118500Block06944_06976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06944 screenA118500Boundary06976 screenA118500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6944 screenA118500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06976_07008 : List CellEndpoint := [
  ⟨3509641,3792260⟩,
  ⟨3509564,3792189⟩,
  ⟨3509488,3792118⟩,
  ⟨3509411,3792047⟩,
  ⟨3509335,3791975⟩,
  ⟨3509258,3791904⟩,
  ⟨3509182,3791833⟩,
  ⟨3509105,3791762⟩,
  ⟨3509029,3791691⟩,
  ⟨3508952,3791620⟩,
  ⟨3508876,3791549⟩,
  ⟨3508799,3791478⟩,
  ⟨3508723,3791407⟩,
  ⟨3508646,3791336⟩,
  ⟨3508570,3791265⟩,
  ⟨3508493,3791193⟩,
  ⟨3508417,3791122⟩,
  ⟨3508340,3791051⟩,
  ⟨3508264,3790980⟩,
  ⟨3508187,3790909⟩,
  ⟨3508111,3790838⟩,
  ⟨3508035,3790767⟩,
  ⟨3507958,3790696⟩,
  ⟨3507882,3790625⟩,
  ⟨3507805,3790554⟩,
  ⟨3507729,3790484⟩,
  ⟨3507653,3790413⟩,
  ⟨3507576,3790342⟩,
  ⟨3507500,3790271⟩,
  ⟨3507424,3790200⟩,
  ⟨3507347,3790129⟩,
  ⟨3507271,3790058⟩
]

theorem screenA118500Block06976_07008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06976 screenA118500Boundary07008 screenA118500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6976 screenA118500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07008_07040 : List CellEndpoint := [
  ⟨3507195,3789987⟩,
  ⟨3507119,3789916⟩,
  ⟨3507042,3789845⟩,
  ⟨3506966,3789774⟩,
  ⟨3506890,3789704⟩,
  ⟨3506813,3789633⟩,
  ⟨3506737,3789562⟩,
  ⟨3506661,3789491⟩,
  ⟨3506585,3789420⟩,
  ⟨3506509,3789349⟩,
  ⟨3506432,3789279⟩,
  ⟨3506356,3789208⟩,
  ⟨3506280,3789137⟩,
  ⟨3506204,3789066⟩,
  ⟨3506128,3788995⟩,
  ⟨3506051,3788925⟩,
  ⟨3505975,3788854⟩,
  ⟨3505899,3788783⟩,
  ⟨3505823,3788712⟩,
  ⟨3505747,3788642⟩,
  ⟨3505671,3788571⟩,
  ⟨3505595,3788500⟩,
  ⟨3505519,3788430⟩,
  ⟨3505443,3788359⟩,
  ⟨3505366,3788288⟩,
  ⟨3505290,3788218⟩,
  ⟨3505214,3788147⟩,
  ⟨3505138,3788076⟩,
  ⟨3505062,3788006⟩,
  ⟨3504986,3787935⟩,
  ⟨3504910,3787864⟩,
  ⟨3504834,3787794⟩
]

theorem screenA118500Block07008_07040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07008 screenA118500Boundary07040 screenA118500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7008 screenA118500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07040_07072 : List CellEndpoint := [
  ⟨3504758,3787723⟩,
  ⟨3504682,3787653⟩,
  ⟨3504606,3787582⟩,
  ⟨3504530,3787511⟩,
  ⟨3504454,3787441⟩,
  ⟨3504378,3787370⟩,
  ⟨3504302,3787300⟩,
  ⟨3504226,3787229⟩,
  ⟨3504150,3787159⟩,
  ⟨3504074,3787088⟩,
  ⟨3503999,3787018⟩,
  ⟨3503923,3786947⟩,
  ⟨3503847,3786877⟩,
  ⟨3503771,3786806⟩,
  ⟨3503695,3786736⟩,
  ⟨3503619,3786665⟩,
  ⟨3503543,3786595⟩,
  ⟨3503467,3786524⟩,
  ⟨3503392,3786454⟩,
  ⟨3503316,3786383⟩,
  ⟨3503240,3786313⟩,
  ⟨3503164,3786242⟩,
  ⟨3503088,3786172⟩,
  ⟨3503013,3786102⟩,
  ⟨3502937,3786031⟩,
  ⟨3502861,3785961⟩,
  ⟨3502785,3785890⟩,
  ⟨3502709,3785820⟩,
  ⟨3502634,3785750⟩,
  ⟨3502558,3785679⟩,
  ⟨3502482,3785609⟩,
  ⟨3502406,3785539⟩
]

theorem screenA118500Block07040_07072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07040 screenA118500Boundary07072 screenA118500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7040 screenA118500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07072_07104 : List CellEndpoint := [
  ⟨3502331,3785468⟩,
  ⟨3502255,3785398⟩,
  ⟨3502179,3785328⟩,
  ⟨3502104,3785257⟩,
  ⟨3502028,3785187⟩,
  ⟨3501952,3785117⟩,
  ⟨3501877,3785047⟩,
  ⟨3501801,3784976⟩,
  ⟨3501725,3784906⟩,
  ⟨3501650,3784836⟩,
  ⟨3501574,3784766⟩,
  ⟨3501498,3784695⟩,
  ⟨3501423,3784625⟩,
  ⟨3501347,3784555⟩,
  ⟨3501272,3784485⟩,
  ⟨3501196,3784414⟩,
  ⟨3501121,3784344⟩,
  ⟨3501045,3784274⟩,
  ⟨3500969,3784204⟩,
  ⟨3500894,3784134⟩,
  ⟨3500818,3784064⟩,
  ⟨3500743,3783993⟩,
  ⟨3500667,3783923⟩,
  ⟨3500592,3783853⟩,
  ⟨3500516,3783783⟩,
  ⟨3500441,3783713⟩,
  ⟨3500365,3783643⟩,
  ⟨3500290,3783573⟩,
  ⟨3500214,3783503⟩,
  ⟨3500139,3783433⟩,
  ⟨3500063,3783363⟩,
  ⟨3499988,3783292⟩
]

theorem screenA118500Block07072_07104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07072 screenA118500Boundary07104 screenA118500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7072 screenA118500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07104_07136 : List CellEndpoint := [
  ⟨3499913,3783222⟩,
  ⟨3499837,3783152⟩,
  ⟨3499762,3783082⟩,
  ⟨3499686,3783012⟩,
  ⟨3499611,3782942⟩,
  ⟨3499536,3782872⟩,
  ⟨3499460,3782802⟩,
  ⟨3499385,3782732⟩,
  ⟨3499309,3782662⟩,
  ⟨3499234,3782592⟩,
  ⟨3499159,3782522⟩,
  ⟨3499083,3782452⟩,
  ⟨3499008,3782383⟩,
  ⟨3498933,3782313⟩,
  ⟨3498857,3782243⟩,
  ⟨3498782,3782173⟩,
  ⟨3498707,3782103⟩,
  ⟨3498632,3782033⟩,
  ⟨3498556,3781963⟩,
  ⟨3498481,3781893⟩,
  ⟨3498406,3781823⟩,
  ⟨3498331,3781753⟩,
  ⟨3498255,3781684⟩,
  ⟨3498180,3781614⟩,
  ⟨3498105,3781544⟩,
  ⟨3498030,3781474⟩,
  ⟨3497954,3781404⟩,
  ⟨3497879,3781334⟩,
  ⟨3497804,3781265⟩,
  ⟨3497729,3781195⟩,
  ⟨3497654,3781125⟩,
  ⟨3497579,3781055⟩
]

theorem screenA118500Block07104_07136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07104 screenA118500Boundary07136 screenA118500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7104 screenA118500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07136_07168 : List CellEndpoint := [
  ⟨3497503,3780985⟩,
  ⟨3497428,3780916⟩,
  ⟨3497353,3780846⟩,
  ⟨3497278,3780776⟩,
  ⟨3497203,3780706⟩,
  ⟨3497128,3780637⟩,
  ⟨3497053,3780567⟩,
  ⟨3496978,3780497⟩,
  ⟨3496903,3780428⟩,
  ⟨3496828,3780358⟩,
  ⟨3496752,3780288⟩,
  ⟨3496677,3780219⟩,
  ⟨3496602,3780149⟩,
  ⟨3496527,3780079⟩,
  ⟨3496452,3780010⟩,
  ⟨3496377,3779940⟩,
  ⟨3496302,3779870⟩,
  ⟨3496227,3779801⟩,
  ⟨3496152,3779731⟩,
  ⟨3496077,3779661⟩,
  ⟨3496002,3779592⟩,
  ⟨3495927,3779522⟩,
  ⟨3495852,3779453⟩,
  ⟨3495778,3779383⟩,
  ⟨3495703,3779314⟩,
  ⟨3495628,3779244⟩,
  ⟨3495553,3779174⟩,
  ⟨3495478,3779105⟩,
  ⟨3495403,3779035⟩,
  ⟨3495328,3778966⟩,
  ⟨3495253,3778896⟩,
  ⟨3495178,3778827⟩
]

theorem screenA118500Block07136_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07136 screenA118500Boundary07168 screenA118500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7136 screenA118500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06656_06720 : List CellEndpoint := screenA118500Rows06656_06688++screenA118500Rows06688_06720
theorem screenA118500Block06656_06720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06656 screenA118500Boundary06720 screenA118500Rows06656_06720 :=
  screenA118500Block06656_06688.append screenA118500Block06688_06720

def screenA118500Rows06720_06784 : List CellEndpoint := screenA118500Rows06720_06752++screenA118500Rows06752_06784
theorem screenA118500Block06720_06784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06720 screenA118500Boundary06784 screenA118500Rows06720_06784 :=
  screenA118500Block06720_06752.append screenA118500Block06752_06784

def screenA118500Rows06656_06784 : List CellEndpoint := screenA118500Rows06656_06720++screenA118500Rows06720_06784
theorem screenA118500Block06656_06784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06656 screenA118500Boundary06784 screenA118500Rows06656_06784 :=
  screenA118500Block06656_06720.append screenA118500Block06720_06784

def screenA118500Rows06784_06848 : List CellEndpoint := screenA118500Rows06784_06816++screenA118500Rows06816_06848
theorem screenA118500Block06784_06848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06784 screenA118500Boundary06848 screenA118500Rows06784_06848 :=
  screenA118500Block06784_06816.append screenA118500Block06816_06848

def screenA118500Rows06848_06912 : List CellEndpoint := screenA118500Rows06848_06880++screenA118500Rows06880_06912
theorem screenA118500Block06848_06912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06848 screenA118500Boundary06912 screenA118500Rows06848_06912 :=
  screenA118500Block06848_06880.append screenA118500Block06880_06912

def screenA118500Rows06784_06912 : List CellEndpoint := screenA118500Rows06784_06848++screenA118500Rows06848_06912
theorem screenA118500Block06784_06912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06784 screenA118500Boundary06912 screenA118500Rows06784_06912 :=
  screenA118500Block06784_06848.append screenA118500Block06848_06912

def screenA118500Rows06656_06912 : List CellEndpoint := screenA118500Rows06656_06784++screenA118500Rows06784_06912
theorem screenA118500Block06656_06912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06656 screenA118500Boundary06912 screenA118500Rows06656_06912 :=
  screenA118500Block06656_06784.append screenA118500Block06784_06912

def screenA118500Rows06912_06976 : List CellEndpoint := screenA118500Rows06912_06944++screenA118500Rows06944_06976
theorem screenA118500Block06912_06976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06912 screenA118500Boundary06976 screenA118500Rows06912_06976 :=
  screenA118500Block06912_06944.append screenA118500Block06944_06976

def screenA118500Rows06976_07040 : List CellEndpoint := screenA118500Rows06976_07008++screenA118500Rows07008_07040
theorem screenA118500Block06976_07040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06976 screenA118500Boundary07040 screenA118500Rows06976_07040 :=
  screenA118500Block06976_07008.append screenA118500Block07008_07040

def screenA118500Rows06912_07040 : List CellEndpoint := screenA118500Rows06912_06976++screenA118500Rows06976_07040
theorem screenA118500Block06912_07040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06912 screenA118500Boundary07040 screenA118500Rows06912_07040 :=
  screenA118500Block06912_06976.append screenA118500Block06976_07040

def screenA118500Rows07040_07104 : List CellEndpoint := screenA118500Rows07040_07072++screenA118500Rows07072_07104
theorem screenA118500Block07040_07104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07040 screenA118500Boundary07104 screenA118500Rows07040_07104 :=
  screenA118500Block07040_07072.append screenA118500Block07072_07104

def screenA118500Rows07104_07168 : List CellEndpoint := screenA118500Rows07104_07136++screenA118500Rows07136_07168
theorem screenA118500Block07104_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07104 screenA118500Boundary07168 screenA118500Rows07104_07168 :=
  screenA118500Block07104_07136.append screenA118500Block07136_07168

def screenA118500Rows07040_07168 : List CellEndpoint := screenA118500Rows07040_07104++screenA118500Rows07104_07168
theorem screenA118500Block07040_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07040 screenA118500Boundary07168 screenA118500Rows07040_07168 :=
  screenA118500Block07040_07104.append screenA118500Block07104_07168

def screenA118500Rows06912_07168 : List CellEndpoint := screenA118500Rows06912_07040++screenA118500Rows07040_07168
theorem screenA118500Block06912_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06912 screenA118500Boundary07168 screenA118500Rows06912_07168 :=
  screenA118500Block06912_07040.append screenA118500Block07040_07168

def screenA118500Rows06656_07168 : List CellEndpoint := screenA118500Rows06656_06912++screenA118500Rows06912_07168
theorem screenA118500Block06656_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06656 screenA118500Boundary07168 screenA118500Rows06656_07168 :=
  screenA118500Block06656_06912.append screenA118500Block06912_07168

end V8.RealModel.ScreenGrid
