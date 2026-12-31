import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows06656_06688 : List CellEndpoint := [
  ⟨3613519,3889386⟩,
  ⟨3613441,3889313⟩,
  ⟨3613363,3889240⟩,
  ⟨3613285,3889167⟩,
  ⟨3613206,3889094⟩,
  ⟨3613128,3889022⟩,
  ⟨3613050,3888949⟩,
  ⟨3612972,3888876⟩,
  ⟨3612894,3888803⟩,
  ⟨3612816,3888730⟩,
  ⟨3612738,3888657⟩,
  ⟨3612660,3888584⟩,
  ⟨3612581,3888512⟩,
  ⟨3612503,3888439⟩,
  ⟨3612425,3888366⟩,
  ⟨3612347,3888293⟩,
  ⟨3612269,3888220⟩,
  ⟨3612191,3888148⟩,
  ⟨3612113,3888075⟩,
  ⟨3612035,3888002⟩,
  ⟨3611957,3887929⟩,
  ⟨3611879,3887857⟩,
  ⟨3611801,3887784⟩,
  ⟨3611723,3887711⟩,
  ⟨3611645,3887639⟩,
  ⟨3611567,3887566⟩,
  ⟨3611489,3887493⟩,
  ⟨3611411,3887421⟩,
  ⟨3611333,3887348⟩,
  ⟨3611255,3887275⟩,
  ⟨3611177,3887203⟩,
  ⟨3611099,3887130⟩
]

theorem screenA156000Block06656_06688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06656 screenA156000Boundary06688 screenA156000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6656 screenA156000Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06688_06720 : List CellEndpoint := [
  ⟨3611022,3887057⟩,
  ⟨3610944,3886985⟩,
  ⟨3610866,3886912⟩,
  ⟨3610788,3886840⟩,
  ⟨3610710,3886767⟩,
  ⟨3610632,3886694⟩,
  ⟨3610554,3886622⟩,
  ⟨3610477,3886549⟩,
  ⟨3610399,3886477⟩,
  ⟨3610321,3886404⟩,
  ⟨3610243,3886332⟩,
  ⟨3610165,3886259⟩,
  ⟨3610088,3886187⟩,
  ⟨3610010,3886114⟩,
  ⟨3609932,3886042⟩,
  ⟨3609854,3885969⟩,
  ⟨3609777,3885897⟩,
  ⟨3609699,3885824⟩,
  ⟨3609621,3885752⟩,
  ⟨3609543,3885679⟩,
  ⟨3609466,3885607⟩,
  ⟨3609388,3885534⟩,
  ⟨3609310,3885462⟩,
  ⟨3609233,3885390⟩,
  ⟨3609155,3885317⟩,
  ⟨3609077,3885245⟩,
  ⟨3609000,3885173⟩,
  ⟨3608922,3885100⟩,
  ⟨3608844,3885028⟩,
  ⟨3608767,3884955⟩,
  ⟨3608689,3884883⟩,
  ⟨3608612,3884811⟩
]

theorem screenA156000Block06688_06720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06688 screenA156000Boundary06720 screenA156000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6688 screenA156000Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06720_06752 : List CellEndpoint := [
  ⟨3608534,3884739⟩,
  ⟨3608456,3884666⟩,
  ⟨3608379,3884594⟩,
  ⟨3608301,3884522⟩,
  ⟨3608224,3884449⟩,
  ⟨3608146,3884377⟩,
  ⟨3608069,3884305⟩,
  ⟨3607991,3884233⟩,
  ⟨3607914,3884160⟩,
  ⟨3607836,3884088⟩,
  ⟨3607759,3884016⟩,
  ⟨3607681,3883944⟩,
  ⟨3607604,3883871⟩,
  ⟨3607526,3883799⟩,
  ⟨3607449,3883727⟩,
  ⟨3607371,3883655⟩,
  ⟨3607294,3883583⟩,
  ⟨3607217,3883511⟩,
  ⟨3607139,3883438⟩,
  ⟨3607062,3883366⟩,
  ⟨3606984,3883294⟩,
  ⟨3606907,3883222⟩,
  ⟨3606830,3883150⟩,
  ⟨3606752,3883078⟩,
  ⟨3606675,3883006⟩,
  ⟨3606598,3882934⟩,
  ⟨3606520,3882862⟩,
  ⟨3606443,3882790⟩,
  ⟨3606366,3882718⟩,
  ⟨3606288,3882646⟩,
  ⟨3606211,3882573⟩,
  ⟨3606134,3882501⟩
]

theorem screenA156000Block06720_06752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06720 screenA156000Boundary06752 screenA156000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6720 screenA156000Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06752_06784 : List CellEndpoint := [
  ⟨3606056,3882429⟩,
  ⟨3605979,3882357⟩,
  ⟨3605902,3882285⟩,
  ⟨3605825,3882213⟩,
  ⟨3605747,3882141⟩,
  ⟨3605670,3882070⟩,
  ⟨3605593,3881998⟩,
  ⟨3605516,3881926⟩,
  ⟨3605439,3881854⟩,
  ⟨3605361,3881782⟩,
  ⟨3605284,3881710⟩,
  ⟨3605207,3881638⟩,
  ⟨3605130,3881566⟩,
  ⟨3605053,3881494⟩,
  ⟨3604976,3881422⟩,
  ⟨3604899,3881350⟩,
  ⟨3604821,3881279⟩,
  ⟨3604744,3881207⟩,
  ⟨3604667,3881135⟩,
  ⟨3604590,3881063⟩,
  ⟨3604513,3880991⟩,
  ⟨3604436,3880919⟩,
  ⟨3604359,3880848⟩,
  ⟨3604282,3880776⟩,
  ⟨3604205,3880704⟩,
  ⟨3604128,3880632⟩,
  ⟨3604051,3880560⟩,
  ⟨3603974,3880489⟩,
  ⟨3603897,3880417⟩,
  ⟨3603820,3880345⟩,
  ⟨3603743,3880273⟩,
  ⟨3603666,3880202⟩
]

theorem screenA156000Block06752_06784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06752 screenA156000Boundary06784 screenA156000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6752 screenA156000Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06784_06816 : List CellEndpoint := [
  ⟨3603589,3880130⟩,
  ⟨3603512,3880058⟩,
  ⟨3603435,3879987⟩,
  ⟨3603358,3879915⟩,
  ⟨3603281,3879843⟩,
  ⟨3603204,3879772⟩,
  ⟨3603127,3879700⟩,
  ⟨3603050,3879628⟩,
  ⟨3602974,3879557⟩,
  ⟨3602897,3879485⟩,
  ⟨3602820,3879413⟩,
  ⟨3602743,3879342⟩,
  ⟨3602666,3879270⟩,
  ⟨3602589,3879199⟩,
  ⟨3602512,3879127⟩,
  ⟨3602436,3879056⟩,
  ⟨3602359,3878984⟩,
  ⟨3602282,3878912⟩,
  ⟨3602205,3878841⟩,
  ⟨3602128,3878769⟩,
  ⟨3602052,3878698⟩,
  ⟨3601975,3878626⟩,
  ⟨3601898,3878555⟩,
  ⟨3601821,3878483⟩,
  ⟨3601745,3878412⟩,
  ⟨3601668,3878340⟩,
  ⟨3601591,3878269⟩,
  ⟨3601515,3878197⟩,
  ⟨3601438,3878126⟩,
  ⟨3601361,3878055⟩,
  ⟨3601284,3877983⟩,
  ⟨3601208,3877912⟩
]

theorem screenA156000Block06784_06816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06784 screenA156000Boundary06816 screenA156000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6784 screenA156000Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06816_06848 : List CellEndpoint := [
  ⟨3601131,3877840⟩,
  ⟨3601055,3877769⟩,
  ⟨3600978,3877698⟩,
  ⟨3600901,3877626⟩,
  ⟨3600825,3877555⟩,
  ⟨3600748,3877483⟩,
  ⟨3600671,3877412⟩,
  ⟨3600595,3877341⟩,
  ⟨3600518,3877269⟩,
  ⟨3600442,3877198⟩,
  ⟨3600365,3877127⟩,
  ⟨3600289,3877055⟩,
  ⟨3600212,3876984⟩,
  ⟨3600135,3876913⟩,
  ⟨3600059,3876842⟩,
  ⟨3599982,3876770⟩,
  ⟨3599906,3876699⟩,
  ⟨3599829,3876628⟩,
  ⟨3599753,3876557⟩,
  ⟨3599676,3876485⟩,
  ⟨3599600,3876414⟩,
  ⟨3599524,3876343⟩,
  ⟨3599447,3876272⟩,
  ⟨3599371,3876200⟩,
  ⟨3599294,3876129⟩,
  ⟨3599218,3876058⟩,
  ⟨3599141,3875987⟩,
  ⟨3599065,3875916⟩,
  ⟨3598989,3875845⟩,
  ⟨3598912,3875773⟩,
  ⟨3598836,3875702⟩,
  ⟨3598760,3875631⟩
]

theorem screenA156000Block06816_06848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06816 screenA156000Boundary06848 screenA156000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6816 screenA156000Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06848_06880 : List CellEndpoint := [
  ⟨3598683,3875560⟩,
  ⟨3598607,3875489⟩,
  ⟨3598530,3875418⟩,
  ⟨3598454,3875347⟩,
  ⟨3598378,3875276⟩,
  ⟨3598302,3875205⟩,
  ⟨3598225,3875134⟩,
  ⟨3598149,3875063⟩,
  ⟨3598073,3874991⟩,
  ⟨3597996,3874920⟩,
  ⟨3597920,3874849⟩,
  ⟨3597844,3874778⟩,
  ⟨3597768,3874707⟩,
  ⟨3597691,3874636⟩,
  ⟨3597615,3874565⟩,
  ⟨3597539,3874494⟩,
  ⟨3597463,3874423⟩,
  ⟨3597387,3874353⟩,
  ⟨3597310,3874282⟩,
  ⟨3597234,3874211⟩,
  ⟨3597158,3874140⟩,
  ⟨3597082,3874069⟩,
  ⟨3597006,3873998⟩,
  ⟨3596930,3873927⟩,
  ⟨3596853,3873856⟩,
  ⟨3596777,3873785⟩,
  ⟨3596701,3873714⟩,
  ⟨3596625,3873643⟩,
  ⟨3596549,3873573⟩,
  ⟨3596473,3873502⟩,
  ⟨3596397,3873431⟩,
  ⟨3596321,3873360⟩
]

theorem screenA156000Block06848_06880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06848 screenA156000Boundary06880 screenA156000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6848 screenA156000Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06880_06912 : List CellEndpoint := [
  ⟨3596245,3873289⟩,
  ⟨3596169,3873218⟩,
  ⟨3596093,3873148⟩,
  ⟨3596017,3873077⟩,
  ⟨3595941,3873006⟩,
  ⟨3595865,3872935⟩,
  ⟨3595789,3872865⟩,
  ⟨3595713,3872794⟩,
  ⟨3595637,3872723⟩,
  ⟨3595561,3872652⟩,
  ⟨3595485,3872582⟩,
  ⟨3595409,3872511⟩,
  ⟨3595333,3872440⟩,
  ⟨3595257,3872369⟩,
  ⟨3595181,3872299⟩,
  ⟨3595105,3872228⟩,
  ⟨3595029,3872157⟩,
  ⟨3594953,3872087⟩,
  ⟨3594877,3872016⟩,
  ⟨3594802,3871945⟩,
  ⟨3594726,3871875⟩,
  ⟨3594650,3871804⟩,
  ⟨3594574,3871734⟩,
  ⟨3594498,3871663⟩,
  ⟨3594422,3871592⟩,
  ⟨3594347,3871522⟩,
  ⟨3594271,3871451⟩,
  ⟨3594195,3871381⟩,
  ⟨3594119,3871310⟩,
  ⟨3594043,3871239⟩,
  ⟨3593968,3871169⟩,
  ⟨3593892,3871098⟩
]

theorem screenA156000Block06880_06912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06880 screenA156000Boundary06912 screenA156000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6880 screenA156000Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06912_06944 : List CellEndpoint := [
  ⟨3593816,3871028⟩,
  ⟨3593740,3870957⟩,
  ⟨3593665,3870887⟩,
  ⟨3593589,3870816⟩,
  ⟨3593513,3870746⟩,
  ⟨3593437,3870675⟩,
  ⟨3593362,3870605⟩,
  ⟨3593286,3870534⟩,
  ⟨3593210,3870464⟩,
  ⟨3593135,3870393⟩,
  ⟨3593059,3870323⟩,
  ⟨3592983,3870253⟩,
  ⟨3592908,3870182⟩,
  ⟨3592832,3870112⟩,
  ⟨3592757,3870041⟩,
  ⟨3592681,3869971⟩,
  ⟨3592605,3869901⟩,
  ⟨3592530,3869830⟩,
  ⟨3592454,3869760⟩,
  ⟨3592379,3869689⟩,
  ⟨3592303,3869619⟩,
  ⟨3592227,3869549⟩,
  ⟨3592152,3869478⟩,
  ⟨3592076,3869408⟩,
  ⟨3592001,3869338⟩,
  ⟨3591925,3869267⟩,
  ⟨3591850,3869197⟩,
  ⟨3591774,3869127⟩,
  ⟨3591699,3869057⟩,
  ⟨3591623,3868986⟩,
  ⟨3591548,3868916⟩,
  ⟨3591472,3868846⟩
]

theorem screenA156000Block06912_06944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06912 screenA156000Boundary06944 screenA156000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6912 screenA156000Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06944_06976 : List CellEndpoint := [
  ⟨3591397,3868776⟩,
  ⟨3591321,3868705⟩,
  ⟨3591246,3868635⟩,
  ⟨3591171,3868565⟩,
  ⟨3591095,3868495⟩,
  ⟨3591020,3868425⟩,
  ⟨3590944,3868354⟩,
  ⟨3590869,3868284⟩,
  ⟨3590793,3868214⟩,
  ⟨3590718,3868144⟩,
  ⟨3590643,3868074⟩,
  ⟨3590567,3868004⟩,
  ⟨3590492,3867933⟩,
  ⟨3590417,3867863⟩,
  ⟨3590341,3867793⟩,
  ⟨3590266,3867723⟩,
  ⟨3590191,3867653⟩,
  ⟨3590115,3867583⟩,
  ⟨3590040,3867513⟩,
  ⟨3589965,3867443⟩,
  ⟨3589890,3867373⟩,
  ⟨3589814,3867303⟩,
  ⟨3589739,3867233⟩,
  ⟨3589664,3867163⟩,
  ⟨3589588,3867092⟩,
  ⟨3589513,3867022⟩,
  ⟨3589438,3866952⟩,
  ⟨3589363,3866882⟩,
  ⟨3589288,3866812⟩,
  ⟨3589212,3866742⟩,
  ⟨3589137,3866673⟩,
  ⟨3589062,3866603⟩
]

theorem screenA156000Block06944_06976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06944 screenA156000Boundary06976 screenA156000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6944 screenA156000Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06976_07008 : List CellEndpoint := [
  ⟨3588987,3866533⟩,
  ⟨3588912,3866463⟩,
  ⟨3588837,3866393⟩,
  ⟨3588761,3866323⟩,
  ⟨3588686,3866253⟩,
  ⟨3588611,3866183⟩,
  ⟨3588536,3866113⟩,
  ⟨3588461,3866043⟩,
  ⟨3588386,3865973⟩,
  ⟨3588311,3865903⟩,
  ⟨3588236,3865834⟩,
  ⟨3588161,3865764⟩,
  ⟨3588086,3865694⟩,
  ⟨3588011,3865624⟩,
  ⟨3587936,3865554⟩,
  ⟨3587861,3865484⟩,
  ⟨3587786,3865415⟩,
  ⟨3587710,3865345⟩,
  ⟨3587635,3865275⟩,
  ⟨3587560,3865205⟩,
  ⟨3587486,3865135⟩,
  ⟨3587411,3865066⟩,
  ⟨3587336,3864996⟩,
  ⟨3587261,3864926⟩,
  ⟨3587186,3864856⟩,
  ⟨3587111,3864787⟩,
  ⟨3587036,3864717⟩,
  ⟨3586961,3864647⟩,
  ⟨3586886,3864577⟩,
  ⟨3586811,3864508⟩,
  ⟨3586736,3864438⟩,
  ⟨3586661,3864368⟩
]

theorem screenA156000Block06976_07008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06976 screenA156000Boundary07008 screenA156000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6976 screenA156000Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07008_07040 : List CellEndpoint := [
  ⟨3586586,3864299⟩,
  ⟨3586512,3864229⟩,
  ⟨3586437,3864159⟩,
  ⟨3586362,3864090⟩,
  ⟨3586287,3864020⟩,
  ⟨3586212,3863950⟩,
  ⟨3586137,3863881⟩,
  ⟨3586063,3863811⟩,
  ⟨3585988,3863742⟩,
  ⟨3585913,3863672⟩,
  ⟨3585838,3863602⟩,
  ⟨3585763,3863533⟩,
  ⟨3585689,3863463⟩,
  ⟨3585614,3863394⟩,
  ⟨3585539,3863324⟩,
  ⟨3585464,3863255⟩,
  ⟨3585390,3863185⟩,
  ⟨3585315,3863116⟩,
  ⟨3585240,3863046⟩,
  ⟨3585166,3862977⟩,
  ⟨3585091,3862907⟩,
  ⟨3585016,3862838⟩,
  ⟨3584941,3862768⟩,
  ⟨3584867,3862699⟩,
  ⟨3584792,3862629⟩,
  ⟨3584717,3862560⟩,
  ⟨3584643,3862490⟩,
  ⟨3584568,3862421⟩,
  ⟨3584494,3862351⟩,
  ⟨3584419,3862282⟩,
  ⟨3584344,3862213⟩,
  ⟨3584270,3862143⟩
]

theorem screenA156000Block07008_07040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07008 screenA156000Boundary07040 screenA156000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7008 screenA156000Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07040_07072 : List CellEndpoint := [
  ⟨3584195,3862074⟩,
  ⟨3584121,3862004⟩,
  ⟨3584046,3861935⟩,
  ⟨3583971,3861866⟩,
  ⟨3583897,3861796⟩,
  ⟨3583822,3861727⟩,
  ⟨3583748,3861658⟩,
  ⟨3583673,3861588⟩,
  ⟨3583599,3861519⟩,
  ⟨3583524,3861450⟩,
  ⟨3583450,3861380⟩,
  ⟨3583375,3861311⟩,
  ⟨3583301,3861242⟩,
  ⟨3583226,3861173⟩,
  ⟨3583152,3861103⟩,
  ⟨3583077,3861034⟩,
  ⟨3583003,3860965⟩,
  ⟨3582928,3860896⟩,
  ⟨3582854,3860826⟩,
  ⟨3582780,3860757⟩,
  ⟨3582705,3860688⟩,
  ⟨3582631,3860619⟩,
  ⟨3582556,3860549⟩,
  ⟨3582482,3860480⟩,
  ⟨3582408,3860411⟩,
  ⟨3582333,3860342⟩,
  ⟨3582259,3860273⟩,
  ⟨3582185,3860204⟩,
  ⟨3582110,3860134⟩,
  ⟨3582036,3860065⟩,
  ⟨3581962,3859996⟩,
  ⟨3581887,3859927⟩
]

theorem screenA156000Block07040_07072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07040 screenA156000Boundary07072 screenA156000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7040 screenA156000Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07072_07104 : List CellEndpoint := [
  ⟨3581813,3859858⟩,
  ⟨3581739,3859789⟩,
  ⟨3581664,3859720⟩,
  ⟨3581590,3859651⟩,
  ⟨3581516,3859582⟩,
  ⟨3581441,3859512⟩,
  ⟨3581367,3859443⟩,
  ⟨3581293,3859374⟩,
  ⟨3581219,3859305⟩,
  ⟨3581145,3859236⟩,
  ⟨3581070,3859167⟩,
  ⟨3580996,3859098⟩,
  ⟨3580922,3859029⟩,
  ⟨3580848,3858960⟩,
  ⟨3580774,3858891⟩,
  ⟨3580699,3858822⟩,
  ⟨3580625,3858753⟩,
  ⟨3580551,3858684⟩,
  ⟨3580477,3858615⟩,
  ⟨3580403,3858546⟩,
  ⟨3580329,3858477⟩,
  ⟨3580255,3858409⟩,
  ⟨3580180,3858340⟩,
  ⟨3580106,3858271⟩,
  ⟨3580032,3858202⟩,
  ⟨3579958,3858133⟩,
  ⟨3579884,3858064⟩,
  ⟨3579810,3857995⟩,
  ⟨3579736,3857926⟩,
  ⟨3579662,3857857⟩,
  ⟨3579588,3857789⟩,
  ⟨3579514,3857720⟩
]

theorem screenA156000Block07072_07104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07072 screenA156000Boundary07104 screenA156000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7072 screenA156000Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07104_07136 : List CellEndpoint := [
  ⟨3579440,3857651⟩,
  ⟨3579366,3857582⟩,
  ⟨3579292,3857513⟩,
  ⟨3579218,3857444⟩,
  ⟨3579144,3857376⟩,
  ⟨3579070,3857307⟩,
  ⟨3578996,3857238⟩,
  ⟨3578922,3857169⟩,
  ⟨3578848,3857100⟩,
  ⟨3578774,3857032⟩,
  ⟨3578700,3856963⟩,
  ⟨3578626,3856894⟩,
  ⟨3578552,3856825⟩,
  ⟨3578478,3856757⟩,
  ⟨3578404,3856688⟩,
  ⟨3578330,3856619⟩,
  ⟨3578257,3856551⟩,
  ⟨3578183,3856482⟩,
  ⟨3578109,3856413⟩,
  ⟨3578035,3856345⟩,
  ⟨3577961,3856276⟩,
  ⟨3577887,3856207⟩,
  ⟨3577813,3856139⟩,
  ⟨3577740,3856070⟩,
  ⟨3577666,3856001⟩,
  ⟨3577592,3855933⟩,
  ⟨3577518,3855864⟩,
  ⟨3577444,3855795⟩,
  ⟨3577371,3855727⟩,
  ⟨3577297,3855658⟩,
  ⟨3577223,3855590⟩,
  ⟨3577149,3855521⟩
]

theorem screenA156000Block07104_07136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07104 screenA156000Boundary07136 screenA156000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7104 screenA156000Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07136_07168 : List CellEndpoint := [
  ⟨3577076,3855453⟩,
  ⟨3577002,3855384⟩,
  ⟨3576928,3855315⟩,
  ⟨3576854,3855247⟩,
  ⟨3576781,3855178⟩,
  ⟨3576707,3855110⟩,
  ⟨3576633,3855041⟩,
  ⟨3576560,3854973⟩,
  ⟨3576486,3854904⟩,
  ⟨3576412,3854836⟩,
  ⟨3576339,3854767⟩,
  ⟨3576265,3854699⟩,
  ⟨3576191,3854630⟩,
  ⟨3576118,3854562⟩,
  ⟨3576044,3854494⟩,
  ⟨3575971,3854425⟩,
  ⟨3575897,3854357⟩,
  ⟨3575823,3854288⟩,
  ⟨3575750,3854220⟩,
  ⟨3575676,3854151⟩,
  ⟨3575603,3854083⟩,
  ⟨3575529,3854015⟩,
  ⟨3575455,3853946⟩,
  ⟨3575382,3853878⟩,
  ⟨3575308,3853810⟩,
  ⟨3575235,3853741⟩,
  ⟨3575161,3853673⟩,
  ⟨3575088,3853605⟩,
  ⟨3575014,3853536⟩,
  ⟨3574941,3853468⟩,
  ⟨3574867,3853400⟩,
  ⟨3574794,3853331⟩
]

theorem screenA156000Block07136_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07136 screenA156000Boundary07168 screenA156000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7136 screenA156000Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06656_06720 : List CellEndpoint := screenA156000Rows06656_06688++screenA156000Rows06688_06720
theorem screenA156000Block06656_06720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06656 screenA156000Boundary06720 screenA156000Rows06656_06720 :=
  screenA156000Block06656_06688.append screenA156000Block06688_06720

def screenA156000Rows06720_06784 : List CellEndpoint := screenA156000Rows06720_06752++screenA156000Rows06752_06784
theorem screenA156000Block06720_06784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06720 screenA156000Boundary06784 screenA156000Rows06720_06784 :=
  screenA156000Block06720_06752.append screenA156000Block06752_06784

def screenA156000Rows06656_06784 : List CellEndpoint := screenA156000Rows06656_06720++screenA156000Rows06720_06784
theorem screenA156000Block06656_06784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06656 screenA156000Boundary06784 screenA156000Rows06656_06784 :=
  screenA156000Block06656_06720.append screenA156000Block06720_06784

def screenA156000Rows06784_06848 : List CellEndpoint := screenA156000Rows06784_06816++screenA156000Rows06816_06848
theorem screenA156000Block06784_06848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06784 screenA156000Boundary06848 screenA156000Rows06784_06848 :=
  screenA156000Block06784_06816.append screenA156000Block06816_06848

def screenA156000Rows06848_06912 : List CellEndpoint := screenA156000Rows06848_06880++screenA156000Rows06880_06912
theorem screenA156000Block06848_06912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06848 screenA156000Boundary06912 screenA156000Rows06848_06912 :=
  screenA156000Block06848_06880.append screenA156000Block06880_06912

def screenA156000Rows06784_06912 : List CellEndpoint := screenA156000Rows06784_06848++screenA156000Rows06848_06912
theorem screenA156000Block06784_06912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06784 screenA156000Boundary06912 screenA156000Rows06784_06912 :=
  screenA156000Block06784_06848.append screenA156000Block06848_06912

def screenA156000Rows06656_06912 : List CellEndpoint := screenA156000Rows06656_06784++screenA156000Rows06784_06912
theorem screenA156000Block06656_06912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06656 screenA156000Boundary06912 screenA156000Rows06656_06912 :=
  screenA156000Block06656_06784.append screenA156000Block06784_06912

def screenA156000Rows06912_06976 : List CellEndpoint := screenA156000Rows06912_06944++screenA156000Rows06944_06976
theorem screenA156000Block06912_06976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06912 screenA156000Boundary06976 screenA156000Rows06912_06976 :=
  screenA156000Block06912_06944.append screenA156000Block06944_06976

def screenA156000Rows06976_07040 : List CellEndpoint := screenA156000Rows06976_07008++screenA156000Rows07008_07040
theorem screenA156000Block06976_07040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06976 screenA156000Boundary07040 screenA156000Rows06976_07040 :=
  screenA156000Block06976_07008.append screenA156000Block07008_07040

def screenA156000Rows06912_07040 : List CellEndpoint := screenA156000Rows06912_06976++screenA156000Rows06976_07040
theorem screenA156000Block06912_07040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06912 screenA156000Boundary07040 screenA156000Rows06912_07040 :=
  screenA156000Block06912_06976.append screenA156000Block06976_07040

def screenA156000Rows07040_07104 : List CellEndpoint := screenA156000Rows07040_07072++screenA156000Rows07072_07104
theorem screenA156000Block07040_07104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07040 screenA156000Boundary07104 screenA156000Rows07040_07104 :=
  screenA156000Block07040_07072.append screenA156000Block07072_07104

def screenA156000Rows07104_07168 : List CellEndpoint := screenA156000Rows07104_07136++screenA156000Rows07136_07168
theorem screenA156000Block07104_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07104 screenA156000Boundary07168 screenA156000Rows07104_07168 :=
  screenA156000Block07104_07136.append screenA156000Block07136_07168

def screenA156000Rows07040_07168 : List CellEndpoint := screenA156000Rows07040_07104++screenA156000Rows07104_07168
theorem screenA156000Block07040_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07040 screenA156000Boundary07168 screenA156000Rows07040_07168 :=
  screenA156000Block07040_07104.append screenA156000Block07104_07168

def screenA156000Rows06912_07168 : List CellEndpoint := screenA156000Rows06912_07040++screenA156000Rows07040_07168
theorem screenA156000Block06912_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06912 screenA156000Boundary07168 screenA156000Rows06912_07168 :=
  screenA156000Block06912_07040.append screenA156000Block07040_07168

def screenA156000Rows06656_07168 : List CellEndpoint := screenA156000Rows06656_06912++screenA156000Rows06912_07168
theorem screenA156000Block06656_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06656 screenA156000Boundary07168 screenA156000Rows06656_07168 :=
  screenA156000Block06656_06912.append screenA156000Block06912_07168

end V8.RealModel.ScreenGrid
