import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows07680_07712 : List CellEndpoint := [
  ⟨3814075,4077657⟩,
  ⟨3814010,4077597⟩,
  ⟨3813946,4077536⟩,
  ⟨3813881,4077476⟩,
  ⟨3813817,4077415⟩,
  ⟨3813752,4077355⟩,
  ⟨3813687,4077294⟩,
  ⟨3813623,4077234⟩,
  ⟨3813558,4077173⟩,
  ⟨3813494,4077113⟩,
  ⟨3813429,4077052⟩,
  ⟨3813365,4076992⟩,
  ⟨3813300,4076931⟩,
  ⟨3813235,4076871⟩,
  ⟨3813171,4076810⟩,
  ⟨3813106,4076750⟩,
  ⟨3813042,4076689⟩,
  ⟨3812977,4076629⟩,
  ⟨3812913,4076568⟩,
  ⟨3812848,4076508⟩,
  ⟨3812784,4076447⟩,
  ⟨3812719,4076387⟩,
  ⟨3812655,4076327⟩,
  ⟨3812591,4076266⟩,
  ⟨3812526,4076206⟩,
  ⟨3812462,4076145⟩,
  ⟨3812397,4076085⟩,
  ⟨3812333,4076025⟩,
  ⟨3812268,4075964⟩,
  ⟨3812204,4075904⟩,
  ⟨3812140,4075844⟩,
  ⟨3812075,4075783⟩
]

theorem screenA433200Block07680_07712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07680 screenA433200Boundary07712 screenA433200Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7680 screenA433200Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07712_07744 : List CellEndpoint := [
  ⟨3812011,4075723⟩,
  ⟨3811946,4075662⟩,
  ⟨3811882,4075602⟩,
  ⟨3811818,4075542⟩,
  ⟨3811753,4075481⟩,
  ⟨3811689,4075421⟩,
  ⟨3811625,4075361⟩,
  ⟨3811560,4075301⟩,
  ⟨3811496,4075240⟩,
  ⟨3811432,4075180⟩,
  ⟨3811367,4075120⟩,
  ⟨3811303,4075059⟩,
  ⟨3811239,4074999⟩,
  ⟨3811174,4074939⟩,
  ⟨3811110,4074879⟩,
  ⟨3811046,4074818⟩,
  ⟨3810981,4074758⟩,
  ⟨3810917,4074698⟩,
  ⟨3810853,4074638⟩,
  ⟨3810789,4074578⟩,
  ⟨3810724,4074517⟩,
  ⟨3810660,4074457⟩,
  ⟨3810596,4074397⟩,
  ⟨3810532,4074337⟩,
  ⟨3810467,4074277⟩,
  ⟨3810403,4074216⟩,
  ⟨3810339,4074156⟩,
  ⟨3810275,4074096⟩,
  ⟨3810211,4074036⟩,
  ⟨3810146,4073976⟩,
  ⟨3810082,4073916⟩,
  ⟨3810018,4073856⟩
]

theorem screenA433200Block07712_07744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07712 screenA433200Boundary07744 screenA433200Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7712 screenA433200Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07744_07776 : List CellEndpoint := [
  ⟨3809954,4073795⟩,
  ⟨3809890,4073735⟩,
  ⟨3809826,4073675⟩,
  ⟨3809761,4073615⟩,
  ⟨3809697,4073555⟩,
  ⟨3809633,4073495⟩,
  ⟨3809569,4073435⟩,
  ⟨3809505,4073375⟩,
  ⟨3809441,4073315⟩,
  ⟨3809377,4073255⟩,
  ⟨3809313,4073195⟩,
  ⟨3809249,4073135⟩,
  ⟨3809185,4073075⟩,
  ⟨3809120,4073015⟩,
  ⟨3809056,4072955⟩,
  ⟨3808992,4072894⟩,
  ⟨3808928,4072834⟩,
  ⟨3808864,4072774⟩,
  ⟨3808800,4072714⟩,
  ⟨3808736,4072655⟩,
  ⟨3808672,4072595⟩,
  ⟨3808608,4072535⟩,
  ⟨3808544,4072475⟩,
  ⟨3808480,4072415⟩,
  ⟨3808416,4072355⟩,
  ⟨3808352,4072295⟩,
  ⟨3808288,4072235⟩,
  ⟨3808224,4072175⟩,
  ⟨3808160,4072115⟩,
  ⟨3808096,4072055⟩,
  ⟨3808032,4071995⟩,
  ⟨3807968,4071935⟩
]

theorem screenA433200Block07744_07776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07744 screenA433200Boundary07776 screenA433200Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7744 screenA433200Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07776_07808 : List CellEndpoint := [
  ⟨3807904,4071875⟩,
  ⟨3807840,4071815⟩,
  ⟨3807776,4071755⟩,
  ⟨3807713,4071696⟩,
  ⟨3807649,4071636⟩,
  ⟨3807585,4071576⟩,
  ⟨3807521,4071516⟩,
  ⟨3807457,4071456⟩,
  ⟨3807393,4071396⟩,
  ⟨3807329,4071336⟩,
  ⟨3807265,4071277⟩,
  ⟨3807201,4071217⟩,
  ⟨3807138,4071157⟩,
  ⟨3807074,4071097⟩,
  ⟨3807010,4071037⟩,
  ⟨3806946,4070978⟩,
  ⟨3806882,4070918⟩,
  ⟨3806818,4070858⟩,
  ⟨3806755,4070798⟩,
  ⟨3806691,4070739⟩,
  ⟨3806627,4070679⟩,
  ⟨3806563,4070619⟩,
  ⟨3806499,4070559⟩,
  ⟨3806436,4070500⟩,
  ⟨3806372,4070440⟩,
  ⟨3806308,4070380⟩,
  ⟨3806244,4070320⟩,
  ⟨3806180,4070261⟩,
  ⟨3806117,4070201⟩,
  ⟨3806053,4070141⟩,
  ⟨3805989,4070082⟩,
  ⟨3805925,4070022⟩
]

theorem screenA433200Block07776_07808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07776 screenA433200Boundary07808 screenA433200Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7776 screenA433200Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07808_07840 : List CellEndpoint := [
  ⟨3805862,4069962⟩,
  ⟨3805798,4069902⟩,
  ⟨3805734,4069843⟩,
  ⟨3805671,4069783⟩,
  ⟨3805607,4069723⟩,
  ⟨3805543,4069664⟩,
  ⟨3805480,4069604⟩,
  ⟨3805416,4069545⟩,
  ⟨3805352,4069485⟩,
  ⟨3805289,4069425⟩,
  ⟨3805225,4069366⟩,
  ⟨3805161,4069306⟩,
  ⟨3805098,4069247⟩,
  ⟨3805034,4069187⟩,
  ⟨3804970,4069127⟩,
  ⟨3804907,4069068⟩,
  ⟨3804843,4069008⟩,
  ⟨3804780,4068949⟩,
  ⟨3804716,4068889⟩,
  ⟨3804652,4068830⟩,
  ⟨3804589,4068770⟩,
  ⟨3804525,4068710⟩,
  ⟨3804462,4068651⟩,
  ⟨3804398,4068591⟩,
  ⟨3804335,4068532⟩,
  ⟨3804271,4068472⟩,
  ⟨3804208,4068413⟩,
  ⟨3804144,4068353⟩,
  ⟨3804080,4068294⟩,
  ⟨3804017,4068234⟩,
  ⟨3803953,4068175⟩,
  ⟨3803890,4068115⟩
]

theorem screenA433200Block07808_07840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07808 screenA433200Boundary07840 screenA433200Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7808 screenA433200Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07840_07872 : List CellEndpoint := [
  ⟨3803826,4068056⟩,
  ⟨3803763,4067997⟩,
  ⟨3803700,4067937⟩,
  ⟨3803636,4067878⟩,
  ⟨3803573,4067818⟩,
  ⟨3803509,4067759⟩,
  ⟨3803446,4067699⟩,
  ⟨3803382,4067640⟩,
  ⟨3803319,4067581⟩,
  ⟨3803255,4067521⟩,
  ⟨3803192,4067462⟩,
  ⟨3803129,4067402⟩,
  ⟨3803065,4067343⟩,
  ⟨3803002,4067284⟩,
  ⟨3802938,4067224⟩,
  ⟨3802875,4067165⟩,
  ⟨3802812,4067106⟩,
  ⟨3802748,4067046⟩,
  ⟨3802685,4066987⟩,
  ⟨3802621,4066928⟩,
  ⟨3802558,4066868⟩,
  ⟨3802495,4066809⟩,
  ⟨3802431,4066750⟩,
  ⟨3802368,4066690⟩,
  ⟨3802305,4066631⟩,
  ⟨3802241,4066572⟩,
  ⟨3802178,4066512⟩,
  ⟨3802115,4066453⟩,
  ⟨3802051,4066394⟩,
  ⟨3801988,4066335⟩,
  ⟨3801925,4066275⟩,
  ⟨3801862,4066216⟩
]

theorem screenA433200Block07840_07872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07840 screenA433200Boundary07872 screenA433200Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7840 screenA433200Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07872_07904 : List CellEndpoint := [
  ⟨3801798,4066157⟩,
  ⟨3801735,4066098⟩,
  ⟨3801672,4066038⟩,
  ⟨3801609,4065979⟩,
  ⟨3801545,4065920⟩,
  ⟨3801482,4065861⟩,
  ⟨3801419,4065802⟩,
  ⟨3801356,4065742⟩,
  ⟨3801292,4065683⟩,
  ⟨3801229,4065624⟩,
  ⟨3801166,4065565⟩,
  ⟨3801103,4065506⟩,
  ⟨3801039,4065446⟩,
  ⟨3800976,4065387⟩,
  ⟨3800913,4065328⟩,
  ⟨3800850,4065269⟩,
  ⟨3800787,4065210⟩,
  ⟨3800724,4065151⟩,
  ⟨3800660,4065092⟩,
  ⟨3800597,4065033⟩,
  ⟨3800534,4064973⟩,
  ⟨3800471,4064914⟩,
  ⟨3800408,4064855⟩,
  ⟨3800345,4064796⟩,
  ⟨3800282,4064737⟩,
  ⟨3800218,4064678⟩,
  ⟨3800155,4064619⟩,
  ⟨3800092,4064560⟩,
  ⟨3800029,4064501⟩,
  ⟨3799966,4064442⟩,
  ⟨3799903,4064383⟩,
  ⟨3799840,4064324⟩
]

theorem screenA433200Block07872_07904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07872 screenA433200Boundary07904 screenA433200Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7872 screenA433200Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07904_07936 : List CellEndpoint := [
  ⟨3799777,4064265⟩,
  ⟨3799714,4064206⟩,
  ⟨3799651,4064147⟩,
  ⟨3799588,4064088⟩,
  ⟨3799525,4064029⟩,
  ⟨3799462,4063970⟩,
  ⟨3799399,4063911⟩,
  ⟨3799336,4063852⟩,
  ⟨3799273,4063793⟩,
  ⟨3799210,4063734⟩,
  ⟨3799147,4063675⟩,
  ⟨3799084,4063616⟩,
  ⟨3799021,4063557⟩,
  ⟨3798958,4063498⟩,
  ⟨3798895,4063439⟩,
  ⟨3798832,4063380⟩,
  ⟨3798769,4063321⟩,
  ⟨3798706,4063262⟩,
  ⟨3798643,4063203⟩,
  ⟨3798580,4063144⟩,
  ⟨3798517,4063085⟩,
  ⟨3798454,4063027⟩,
  ⟨3798391,4062968⟩,
  ⟨3798328,4062909⟩,
  ⟨3798265,4062850⟩,
  ⟨3798203,4062791⟩,
  ⟨3798140,4062732⟩,
  ⟨3798077,4062673⟩,
  ⟨3798014,4062615⟩,
  ⟨3797951,4062556⟩,
  ⟨3797888,4062497⟩,
  ⟨3797825,4062438⟩
]

theorem screenA433200Block07904_07936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07904 screenA433200Boundary07936 screenA433200Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7904 screenA433200Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07936_07968 : List CellEndpoint := [
  ⟨3797763,4062379⟩,
  ⟨3797700,4062320⟩,
  ⟨3797637,4062262⟩,
  ⟨3797574,4062203⟩,
  ⟨3797511,4062144⟩,
  ⟨3797448,4062085⟩,
  ⟨3797386,4062026⟩,
  ⟨3797323,4061968⟩,
  ⟨3797260,4061909⟩,
  ⟨3797197,4061850⟩,
  ⟨3797134,4061791⟩,
  ⟨3797072,4061733⟩,
  ⟨3797009,4061674⟩,
  ⟨3796946,4061615⟩,
  ⟨3796883,4061557⟩,
  ⟨3796821,4061498⟩,
  ⟨3796758,4061439⟩,
  ⟨3796695,4061380⟩,
  ⟨3796633,4061322⟩,
  ⟨3796570,4061263⟩,
  ⟨3796507,4061204⟩,
  ⟨3796444,4061146⟩,
  ⟨3796382,4061087⟩,
  ⟨3796319,4061028⟩,
  ⟨3796256,4060970⟩,
  ⟨3796194,4060911⟩,
  ⟨3796131,4060852⟩,
  ⟨3796068,4060794⟩,
  ⟨3796006,4060735⟩,
  ⟨3795943,4060676⟩,
  ⟨3795880,4060618⟩,
  ⟨3795818,4060559⟩
]

theorem screenA433200Block07936_07968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07936 screenA433200Boundary07968 screenA433200Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7936 screenA433200Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07968_08000 : List CellEndpoint := [
  ⟨3795755,4060501⟩,
  ⟨3795693,4060442⟩,
  ⟨3795630,4060383⟩,
  ⟨3795567,4060325⟩,
  ⟨3795505,4060266⟩,
  ⟨3795442,4060208⟩,
  ⟨3795380,4060149⟩,
  ⟨3795317,4060091⟩,
  ⟨3795254,4060032⟩,
  ⟨3795192,4059974⟩,
  ⟨3795129,4059915⟩,
  ⟨3795067,4059856⟩,
  ⟨3795004,4059798⟩,
  ⟨3794942,4059739⟩,
  ⟨3794879,4059681⟩,
  ⟨3794817,4059622⟩,
  ⟨3794754,4059564⟩,
  ⟨3794692,4059505⟩,
  ⟨3794629,4059447⟩,
  ⟨3794567,4059388⟩,
  ⟨3794504,4059330⟩,
  ⟨3794442,4059271⟩,
  ⟨3794379,4059213⟩,
  ⟨3794317,4059155⟩,
  ⟨3794254,4059096⟩,
  ⟨3794192,4059038⟩,
  ⟨3794129,4058979⟩,
  ⟨3794067,4058921⟩,
  ⟨3794004,4058862⟩,
  ⟨3793942,4058804⟩,
  ⟨3793879,4058746⟩,
  ⟨3793817,4058687⟩
]

theorem screenA433200Block07968_08000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07968 screenA433200Boundary08000 screenA433200Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7968 screenA433200Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08000_08032 : List CellEndpoint := [
  ⟨3793755,4058629⟩,
  ⟨3793692,4058570⟩,
  ⟨3793630,4058512⟩,
  ⟨3793567,4058454⟩,
  ⟨3793505,4058395⟩,
  ⟨3793443,4058337⟩,
  ⟨3793380,4058279⟩,
  ⟨3793318,4058220⟩,
  ⟨3793255,4058162⟩,
  ⟨3793193,4058104⟩,
  ⟨3793131,4058045⟩,
  ⟨3793068,4057987⟩,
  ⟨3793006,4057929⟩,
  ⟨3792944,4057870⟩,
  ⟨3792881,4057812⟩,
  ⟨3792819,4057754⟩,
  ⟨3792757,4057695⟩,
  ⟨3792694,4057637⟩,
  ⟨3792632,4057579⟩,
  ⟨3792570,4057521⟩,
  ⟨3792507,4057462⟩,
  ⟨3792445,4057404⟩,
  ⟨3792383,4057346⟩,
  ⟨3792321,4057288⟩,
  ⟨3792258,4057229⟩,
  ⟨3792196,4057171⟩,
  ⟨3792134,4057113⟩,
  ⟨3792072,4057055⟩,
  ⟨3792009,4056996⟩,
  ⟨3791947,4056938⟩,
  ⟨3791885,4056880⟩,
  ⟨3791823,4056822⟩
]

theorem screenA433200Block08000_08032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08000 screenA433200Boundary08032 screenA433200Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8000 screenA433200Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08032_08064 : List CellEndpoint := [
  ⟨3791761,4056764⟩,
  ⟨3791698,4056705⟩,
  ⟨3791636,4056647⟩,
  ⟨3791574,4056589⟩,
  ⟨3791512,4056531⟩,
  ⟨3791450,4056473⟩,
  ⟨3791387,4056415⟩,
  ⟨3791325,4056357⟩,
  ⟨3791263,4056298⟩,
  ⟨3791201,4056240⟩,
  ⟨3791139,4056182⟩,
  ⟨3791077,4056124⟩,
  ⟨3791015,4056066⟩,
  ⟨3790953,4056008⟩,
  ⟨3790890,4055950⟩,
  ⟨3790828,4055892⟩,
  ⟨3790766,4055834⟩,
  ⟨3790704,4055775⟩,
  ⟨3790642,4055717⟩,
  ⟨3790580,4055659⟩,
  ⟨3790518,4055601⟩,
  ⟨3790456,4055543⟩,
  ⟨3790394,4055485⟩,
  ⟨3790332,4055427⟩,
  ⟨3790270,4055369⟩,
  ⟨3790208,4055311⟩,
  ⟨3790146,4055253⟩,
  ⟨3790084,4055195⟩,
  ⟨3790022,4055137⟩,
  ⟨3789960,4055079⟩,
  ⟨3789898,4055021⟩,
  ⟨3789836,4054963⟩
]

theorem screenA433200Block08032_08064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08032 screenA433200Boundary08064 screenA433200Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8032 screenA433200Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08064_08096 : List CellEndpoint := [
  ⟨3789774,4054905⟩,
  ⟨3789712,4054847⟩,
  ⟨3789650,4054789⟩,
  ⟨3789588,4054731⟩,
  ⟨3789526,4054673⟩,
  ⟨3789464,4054615⟩,
  ⟨3789402,4054557⟩,
  ⟨3789340,4054499⟩,
  ⟨3789278,4054442⟩,
  ⟨3789216,4054384⟩,
  ⟨3789154,4054326⟩,
  ⟨3789092,4054268⟩,
  ⟨3789030,4054210⟩,
  ⟨3788968,4054152⟩,
  ⟨3788906,4054094⟩,
  ⟨3788844,4054036⟩,
  ⟨3788783,4053978⟩,
  ⟨3788721,4053920⟩,
  ⟨3788659,4053863⟩,
  ⟨3788597,4053805⟩,
  ⟨3788535,4053747⟩,
  ⟨3788473,4053689⟩,
  ⟨3788411,4053631⟩,
  ⟨3788350,4053573⟩,
  ⟨3788288,4053516⟩,
  ⟨3788226,4053458⟩,
  ⟨3788164,4053400⟩,
  ⟨3788102,4053342⟩,
  ⟨3788040,4053284⟩,
  ⟨3787979,4053227⟩,
  ⟨3787917,4053169⟩,
  ⟨3787855,4053111⟩
]

theorem screenA433200Block08064_08096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08064 screenA433200Boundary08096 screenA433200Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8064 screenA433200Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08096_08128 : List CellEndpoint := [
  ⟨3787793,4053053⟩,
  ⟨3787731,4052995⟩,
  ⟨3787670,4052938⟩,
  ⟨3787608,4052880⟩,
  ⟨3787546,4052822⟩,
  ⟨3787484,4052764⟩,
  ⟨3787423,4052707⟩,
  ⟨3787361,4052649⟩,
  ⟨3787299,4052591⟩,
  ⟨3787237,4052534⟩,
  ⟨3787176,4052476⟩,
  ⟨3787114,4052418⟩,
  ⟨3787052,4052360⟩,
  ⟨3786990,4052303⟩,
  ⟨3786929,4052245⟩,
  ⟨3786867,4052187⟩,
  ⟨3786805,4052130⟩,
  ⟨3786744,4052072⟩,
  ⟨3786682,4052014⟩,
  ⟨3786620,4051957⟩,
  ⟨3786559,4051899⟩,
  ⟨3786497,4051841⟩,
  ⟨3786435,4051784⟩,
  ⟨3786374,4051726⟩,
  ⟨3786312,4051669⟩,
  ⟨3786250,4051611⟩,
  ⟨3786189,4051553⟩,
  ⟨3786127,4051496⟩,
  ⟨3786066,4051438⟩,
  ⟨3786004,4051381⟩,
  ⟨3785942,4051323⟩,
  ⟨3785881,4051265⟩
]

theorem screenA433200Block08096_08128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08096 screenA433200Boundary08128 screenA433200Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8096 screenA433200Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08128_08160 : List CellEndpoint := [
  ⟨3785819,4051208⟩,
  ⟨3785758,4051150⟩,
  ⟨3785696,4051093⟩,
  ⟨3785634,4051035⟩,
  ⟨3785573,4050978⟩,
  ⟨3785511,4050920⟩,
  ⟨3785450,4050863⟩,
  ⟨3785388,4050805⟩,
  ⟨3785327,4050748⟩,
  ⟨3785265,4050690⟩,
  ⟨3785204,4050633⟩,
  ⟨3785142,4050575⟩,
  ⟨3785081,4050518⟩,
  ⟨3785019,4050460⟩,
  ⟨3784958,4050403⟩,
  ⟨3784896,4050345⟩,
  ⟨3784835,4050288⟩,
  ⟨3784773,4050230⟩,
  ⟨3784712,4050173⟩,
  ⟨3784650,4050115⟩,
  ⟨3784589,4050058⟩,
  ⟨3784527,4050000⟩,
  ⟨3784466,4049943⟩,
  ⟨3784404,4049886⟩,
  ⟨3784343,4049828⟩,
  ⟨3784282,4049771⟩,
  ⟨3784220,4049713⟩,
  ⟨3784159,4049656⟩,
  ⟨3784097,4049598⟩,
  ⟨3784036,4049541⟩,
  ⟨3783975,4049484⟩,
  ⟨3783913,4049426⟩
]

theorem screenA433200Block08128_08160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08128 screenA433200Boundary08160 screenA433200Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8128 screenA433200Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08160_08192 : List CellEndpoint := [
  ⟨3783852,4049369⟩,
  ⟨3783790,4049312⟩,
  ⟨3783729,4049254⟩,
  ⟨3783668,4049197⟩,
  ⟨3783606,4049140⟩,
  ⟨3783545,4049082⟩,
  ⟨3783484,4049025⟩,
  ⟨3783422,4048968⟩,
  ⟨3783361,4048910⟩,
  ⟨3783300,4048853⟩,
  ⟨3783238,4048796⟩,
  ⟨3783177,4048738⟩,
  ⟨3783116,4048681⟩,
  ⟨3783055,4048624⟩,
  ⟨3782993,4048566⟩,
  ⟨3782932,4048509⟩,
  ⟨3782871,4048452⟩,
  ⟨3782809,4048395⟩,
  ⟨3782748,4048337⟩,
  ⟨3782687,4048280⟩,
  ⟨3782626,4048223⟩,
  ⟨3782564,4048166⟩,
  ⟨3782503,4048108⟩,
  ⟨3782442,4048051⟩,
  ⟨3782381,4047994⟩,
  ⟨3782320,4047937⟩,
  ⟨3782258,4047880⟩,
  ⟨3782197,4047822⟩,
  ⟨3782136,4047765⟩,
  ⟨3782075,4047708⟩,
  ⟨3782014,4047651⟩,
  ⟨3781952,4047594⟩
]

theorem screenA433200Block08160_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08160 screenA433200Boundary08192 screenA433200Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8160 screenA433200Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07680_07744 : List CellEndpoint := screenA433200Rows07680_07712++screenA433200Rows07712_07744
theorem screenA433200Block07680_07744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07680 screenA433200Boundary07744 screenA433200Rows07680_07744 :=
  screenA433200Block07680_07712.append screenA433200Block07712_07744

def screenA433200Rows07744_07808 : List CellEndpoint := screenA433200Rows07744_07776++screenA433200Rows07776_07808
theorem screenA433200Block07744_07808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07744 screenA433200Boundary07808 screenA433200Rows07744_07808 :=
  screenA433200Block07744_07776.append screenA433200Block07776_07808

def screenA433200Rows07680_07808 : List CellEndpoint := screenA433200Rows07680_07744++screenA433200Rows07744_07808
theorem screenA433200Block07680_07808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07680 screenA433200Boundary07808 screenA433200Rows07680_07808 :=
  screenA433200Block07680_07744.append screenA433200Block07744_07808

def screenA433200Rows07808_07872 : List CellEndpoint := screenA433200Rows07808_07840++screenA433200Rows07840_07872
theorem screenA433200Block07808_07872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07808 screenA433200Boundary07872 screenA433200Rows07808_07872 :=
  screenA433200Block07808_07840.append screenA433200Block07840_07872

def screenA433200Rows07872_07936 : List CellEndpoint := screenA433200Rows07872_07904++screenA433200Rows07904_07936
theorem screenA433200Block07872_07936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07872 screenA433200Boundary07936 screenA433200Rows07872_07936 :=
  screenA433200Block07872_07904.append screenA433200Block07904_07936

def screenA433200Rows07808_07936 : List CellEndpoint := screenA433200Rows07808_07872++screenA433200Rows07872_07936
theorem screenA433200Block07808_07936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07808 screenA433200Boundary07936 screenA433200Rows07808_07936 :=
  screenA433200Block07808_07872.append screenA433200Block07872_07936

def screenA433200Rows07680_07936 : List CellEndpoint := screenA433200Rows07680_07808++screenA433200Rows07808_07936
theorem screenA433200Block07680_07936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07680 screenA433200Boundary07936 screenA433200Rows07680_07936 :=
  screenA433200Block07680_07808.append screenA433200Block07808_07936

def screenA433200Rows07936_08000 : List CellEndpoint := screenA433200Rows07936_07968++screenA433200Rows07968_08000
theorem screenA433200Block07936_08000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07936 screenA433200Boundary08000 screenA433200Rows07936_08000 :=
  screenA433200Block07936_07968.append screenA433200Block07968_08000

def screenA433200Rows08000_08064 : List CellEndpoint := screenA433200Rows08000_08032++screenA433200Rows08032_08064
theorem screenA433200Block08000_08064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08000 screenA433200Boundary08064 screenA433200Rows08000_08064 :=
  screenA433200Block08000_08032.append screenA433200Block08032_08064

def screenA433200Rows07936_08064 : List CellEndpoint := screenA433200Rows07936_08000++screenA433200Rows08000_08064
theorem screenA433200Block07936_08064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07936 screenA433200Boundary08064 screenA433200Rows07936_08064 :=
  screenA433200Block07936_08000.append screenA433200Block08000_08064

def screenA433200Rows08064_08128 : List CellEndpoint := screenA433200Rows08064_08096++screenA433200Rows08096_08128
theorem screenA433200Block08064_08128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08064 screenA433200Boundary08128 screenA433200Rows08064_08128 :=
  screenA433200Block08064_08096.append screenA433200Block08096_08128

def screenA433200Rows08128_08192 : List CellEndpoint := screenA433200Rows08128_08160++screenA433200Rows08160_08192
theorem screenA433200Block08128_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08128 screenA433200Boundary08192 screenA433200Rows08128_08192 :=
  screenA433200Block08128_08160.append screenA433200Block08160_08192

def screenA433200Rows08064_08192 : List CellEndpoint := screenA433200Rows08064_08128++screenA433200Rows08128_08192
theorem screenA433200Block08064_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08064 screenA433200Boundary08192 screenA433200Rows08064_08192 :=
  screenA433200Block08064_08128.append screenA433200Block08128_08192

def screenA433200Rows07936_08192 : List CellEndpoint := screenA433200Rows07936_08064++screenA433200Rows08064_08192
theorem screenA433200Block07936_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07936 screenA433200Boundary08192 screenA433200Rows07936_08192 :=
  screenA433200Block07936_08064.append screenA433200Block08064_08192

def screenA433200Rows07680_08192 : List CellEndpoint := screenA433200Rows07680_07936++screenA433200Rows07936_08192
theorem screenA433200Block07680_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07680 screenA433200Boundary08192 screenA433200Rows07680_08192 :=
  screenA433200Block07680_07936.append screenA433200Block07936_08192

end V8.RealModel.ScreenGrid
