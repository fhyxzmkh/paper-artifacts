import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows06656_06688 : List CellEndpoint := [
  ⟨3600025,3876811⟩,
  ⟨3599946,3876738⟩,
  ⟨3599868,3876665⟩,
  ⟨3599789,3876592⟩,
  ⟨3599711,3876519⟩,
  ⟨3599632,3876446⟩,
  ⟨3599554,3876373⟩,
  ⟨3599475,3876300⟩,
  ⟨3599397,3876227⟩,
  ⟨3599318,3876154⟩,
  ⟨3599240,3876081⟩,
  ⟨3599162,3876007⟩,
  ⟨3599083,3875934⟩,
  ⟨3599005,3875861⟩,
  ⟨3598926,3875788⟩,
  ⟨3598848,3875715⟩,
  ⟨3598770,3875642⟩,
  ⟨3598691,3875569⟩,
  ⟨3598613,3875496⟩,
  ⟨3598535,3875424⟩,
  ⟨3598456,3875351⟩,
  ⟨3598378,3875278⟩,
  ⟨3598300,3875205⟩,
  ⟨3598221,3875132⟩,
  ⟨3598143,3875059⟩,
  ⟨3598065,3874986⟩,
  ⟨3597986,3874913⟩,
  ⟨3597908,3874840⟩,
  ⟨3597830,3874767⟩,
  ⟨3597752,3874694⟩,
  ⟨3597673,3874622⟩,
  ⟨3597595,3874549⟩
]

theorem screenA148300Block06656_06688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06656 screenA148300Boundary06688 screenA148300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6656 screenA148300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06688_06720 : List CellEndpoint := [
  ⟨3597517,3874476⟩,
  ⟨3597439,3874403⟩,
  ⟨3597361,3874330⟩,
  ⟨3597282,3874257⟩,
  ⟨3597204,3874185⟩,
  ⟨3597126,3874112⟩,
  ⟨3597048,3874039⟩,
  ⟨3596970,3873966⟩,
  ⟨3596892,3873894⟩,
  ⟨3596814,3873821⟩,
  ⟨3596736,3873748⟩,
  ⟨3596657,3873675⟩,
  ⟨3596579,3873603⟩,
  ⟨3596501,3873530⟩,
  ⟨3596423,3873457⟩,
  ⟨3596345,3873385⟩,
  ⟨3596267,3873312⟩,
  ⟨3596189,3873239⟩,
  ⟨3596111,3873167⟩,
  ⟨3596033,3873094⟩,
  ⟨3595955,3873021⟩,
  ⟨3595877,3872949⟩,
  ⟨3595799,3872876⟩,
  ⟨3595721,3872803⟩,
  ⟨3595643,3872731⟩,
  ⟨3595565,3872658⟩,
  ⟨3595487,3872586⟩,
  ⟨3595409,3872513⟩,
  ⟨3595331,3872440⟩,
  ⟨3595253,3872368⟩,
  ⟨3595176,3872295⟩,
  ⟨3595098,3872223⟩
]

theorem screenA148300Block06688_06720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06688 screenA148300Boundary06720 screenA148300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6688 screenA148300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06720_06752 : List CellEndpoint := [
  ⟨3595020,3872150⟩,
  ⟨3594942,3872078⟩,
  ⟨3594864,3872005⟩,
  ⟨3594786,3871933⟩,
  ⟨3594708,3871860⟩,
  ⟨3594630,3871788⟩,
  ⟨3594553,3871715⟩,
  ⟨3594475,3871643⟩,
  ⟨3594397,3871570⟩,
  ⟨3594319,3871498⟩,
  ⟨3594241,3871426⟩,
  ⟨3594164,3871353⟩,
  ⟨3594086,3871281⟩,
  ⟨3594008,3871208⟩,
  ⟨3593930,3871136⟩,
  ⟨3593853,3871064⟩,
  ⟨3593775,3870991⟩,
  ⟨3593697,3870919⟩,
  ⟨3593619,3870846⟩,
  ⟨3593542,3870774⟩,
  ⟨3593464,3870702⟩,
  ⟨3593386,3870629⟩,
  ⟨3593309,3870557⟩,
  ⟨3593231,3870485⟩,
  ⟨3593153,3870413⟩,
  ⟨3593076,3870340⟩,
  ⟨3592998,3870268⟩,
  ⟨3592920,3870196⟩,
  ⟨3592843,3870123⟩,
  ⟨3592765,3870051⟩,
  ⟨3592688,3869979⟩,
  ⟨3592610,3869907⟩
]

theorem screenA148300Block06720_06752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06720 screenA148300Boundary06752 screenA148300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6720 screenA148300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06752_06784 : List CellEndpoint := [
  ⟨3592532,3869835⟩,
  ⟨3592455,3869762⟩,
  ⟨3592377,3869690⟩,
  ⟨3592300,3869618⟩,
  ⟨3592222,3869546⟩,
  ⟨3592145,3869474⟩,
  ⟨3592067,3869401⟩,
  ⟨3591990,3869329⟩,
  ⟨3591912,3869257⟩,
  ⟨3591835,3869185⟩,
  ⟨3591757,3869113⟩,
  ⟨3591680,3869041⟩,
  ⟨3591602,3868969⟩,
  ⟨3591525,3868896⟩,
  ⟨3591447,3868824⟩,
  ⟨3591370,3868752⟩,
  ⟨3591292,3868680⟩,
  ⟨3591215,3868608⟩,
  ⟨3591138,3868536⟩,
  ⟨3591060,3868464⟩,
  ⟨3590983,3868392⟩,
  ⟨3590905,3868320⟩,
  ⟨3590828,3868248⟩,
  ⟨3590751,3868176⟩,
  ⟨3590673,3868104⟩,
  ⟨3590596,3868032⟩,
  ⟨3590519,3867960⟩,
  ⟨3590441,3867888⟩,
  ⟨3590364,3867816⟩,
  ⟨3590287,3867744⟩,
  ⟨3590209,3867672⟩,
  ⟨3590132,3867600⟩
]

theorem screenA148300Block06752_06784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06752 screenA148300Boundary06784 screenA148300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6752 screenA148300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06784_06816 : List CellEndpoint := [
  ⟨3590055,3867528⟩,
  ⟨3589978,3867457⟩,
  ⟨3589900,3867385⟩,
  ⟨3589823,3867313⟩,
  ⟨3589746,3867241⟩,
  ⟨3589669,3867169⟩,
  ⟨3589591,3867097⟩,
  ⟨3589514,3867025⟩,
  ⟨3589437,3866953⟩,
  ⟨3589360,3866882⟩,
  ⟨3589283,3866810⟩,
  ⟨3589206,3866738⟩,
  ⟨3589128,3866666⟩,
  ⟨3589051,3866594⟩,
  ⟨3588974,3866523⟩,
  ⟨3588897,3866451⟩,
  ⟨3588820,3866379⟩,
  ⟨3588743,3866307⟩,
  ⟨3588666,3866235⟩,
  ⟨3588589,3866164⟩,
  ⟨3588512,3866092⟩,
  ⟨3588434,3866020⟩,
  ⟨3588357,3865949⟩,
  ⟨3588280,3865877⟩,
  ⟨3588203,3865805⟩,
  ⟨3588126,3865733⟩,
  ⟨3588049,3865662⟩,
  ⟨3587972,3865590⟩,
  ⟨3587895,3865518⟩,
  ⟨3587818,3865447⟩,
  ⟨3587741,3865375⟩,
  ⟨3587664,3865304⟩
]

theorem screenA148300Block06784_06816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06784 screenA148300Boundary06816 screenA148300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6784 screenA148300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06816_06848 : List CellEndpoint := [
  ⟨3587587,3865232⟩,
  ⟨3587510,3865160⟩,
  ⟨3587433,3865089⟩,
  ⟨3587357,3865017⟩,
  ⟨3587280,3864946⟩,
  ⟨3587203,3864874⟩,
  ⟨3587126,3864802⟩,
  ⟨3587049,3864731⟩,
  ⟨3586972,3864659⟩,
  ⟨3586895,3864588⟩,
  ⟨3586818,3864516⟩,
  ⟨3586741,3864445⟩,
  ⟨3586665,3864373⟩,
  ⟨3586588,3864302⟩,
  ⟨3586511,3864230⟩,
  ⟨3586434,3864159⟩,
  ⟨3586357,3864087⟩,
  ⟨3586280,3864016⟩,
  ⟨3586204,3863944⟩,
  ⟨3586127,3863873⟩,
  ⟨3586050,3863802⟩,
  ⟨3585973,3863730⟩,
  ⟨3585897,3863659⟩,
  ⟨3585820,3863587⟩,
  ⟨3585743,3863516⟩,
  ⟨3585666,3863444⟩,
  ⟨3585590,3863373⟩,
  ⟨3585513,3863302⟩,
  ⟨3585436,3863230⟩,
  ⟨3585360,3863159⟩,
  ⟨3585283,3863088⟩,
  ⟨3585206,3863016⟩
]

theorem screenA148300Block06816_06848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06816 screenA148300Boundary06848 screenA148300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6816 screenA148300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06848_06880 : List CellEndpoint := [
  ⟨3585130,3862945⟩,
  ⟨3585053,3862874⟩,
  ⟨3584976,3862802⟩,
  ⟨3584900,3862731⟩,
  ⟨3584823,3862660⟩,
  ⟨3584746,3862589⟩,
  ⟨3584670,3862517⟩,
  ⟨3584593,3862446⟩,
  ⟨3584517,3862375⟩,
  ⟨3584440,3862304⟩,
  ⟨3584364,3862232⟩,
  ⟨3584287,3862161⟩,
  ⟨3584210,3862090⟩,
  ⟨3584134,3862019⟩,
  ⟨3584057,3861947⟩,
  ⟨3583981,3861876⟩,
  ⟨3583904,3861805⟩,
  ⟨3583828,3861734⟩,
  ⟨3583751,3861663⟩,
  ⟨3583675,3861592⟩,
  ⟨3583598,3861521⟩,
  ⟨3583522,3861449⟩,
  ⟨3583445,3861378⟩,
  ⟨3583369,3861307⟩,
  ⟨3583293,3861236⟩,
  ⟨3583216,3861165⟩,
  ⟨3583140,3861094⟩,
  ⟨3583063,3861023⟩,
  ⟨3582987,3860952⟩,
  ⟨3582911,3860881⟩,
  ⟨3582834,3860810⟩,
  ⟨3582758,3860739⟩
]

theorem screenA148300Block06848_06880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06848 screenA148300Boundary06880 screenA148300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6848 screenA148300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06880_06912 : List CellEndpoint := [
  ⟨3582681,3860668⟩,
  ⟨3582605,3860597⟩,
  ⟨3582529,3860526⟩,
  ⟨3582452,3860455⟩,
  ⟨3582376,3860384⟩,
  ⟨3582300,3860313⟩,
  ⟨3582223,3860242⟩,
  ⟨3582147,3860171⟩,
  ⟨3582071,3860100⟩,
  ⟨3581995,3860029⟩,
  ⟨3581918,3859958⟩,
  ⟨3581842,3859887⟩,
  ⟨3581766,3859816⟩,
  ⟨3581690,3859745⟩,
  ⟨3581613,3859674⟩,
  ⟨3581537,3859603⟩,
  ⟨3581461,3859532⟩,
  ⟨3581385,3859461⟩,
  ⟨3581309,3859391⟩,
  ⟨3581232,3859320⟩,
  ⟨3581156,3859249⟩,
  ⟨3581080,3859178⟩,
  ⟨3581004,3859107⟩,
  ⟨3580928,3859036⟩,
  ⟨3580852,3858966⟩,
  ⟨3580775,3858895⟩,
  ⟨3580699,3858824⟩,
  ⟨3580623,3858753⟩,
  ⟨3580547,3858682⟩,
  ⟨3580471,3858612⟩,
  ⟨3580395,3858541⟩,
  ⟨3580319,3858470⟩
]

theorem screenA148300Block06880_06912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06880 screenA148300Boundary06912 screenA148300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6880 screenA148300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06912_06944 : List CellEndpoint := [
  ⟨3580243,3858399⟩,
  ⟨3580167,3858329⟩,
  ⟨3580091,3858258⟩,
  ⟨3580015,3858187⟩,
  ⟨3579939,3858117⟩,
  ⟨3579863,3858046⟩,
  ⟨3579787,3857975⟩,
  ⟨3579711,3857905⟩,
  ⟨3579635,3857834⟩,
  ⟨3579559,3857763⟩,
  ⟨3579483,3857693⟩,
  ⟨3579407,3857622⟩,
  ⟨3579331,3857551⟩,
  ⟨3579255,3857481⟩,
  ⟨3579179,3857410⟩,
  ⟨3579103,3857340⟩,
  ⟨3579027,3857269⟩,
  ⟨3578951,3857198⟩,
  ⟨3578875,3857128⟩,
  ⟨3578799,3857057⟩,
  ⟨3578724,3856987⟩,
  ⟨3578648,3856916⟩,
  ⟨3578572,3856846⟩,
  ⟨3578496,3856775⟩,
  ⟨3578420,3856705⟩,
  ⟨3578344,3856634⟩,
  ⟨3578269,3856564⟩,
  ⟨3578193,3856493⟩,
  ⟨3578117,3856423⟩,
  ⟨3578041,3856352⟩,
  ⟨3577965,3856282⟩,
  ⟨3577890,3856211⟩
]

theorem screenA148300Block06912_06944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06912 screenA148300Boundary06944 screenA148300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6912 screenA148300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06944_06976 : List CellEndpoint := [
  ⟨3577814,3856141⟩,
  ⟨3577738,3856070⟩,
  ⟨3577662,3856000⟩,
  ⟨3577587,3855929⟩,
  ⟨3577511,3855859⟩,
  ⟨3577435,3855789⟩,
  ⟨3577359,3855718⟩,
  ⟨3577284,3855648⟩,
  ⟨3577208,3855577⟩,
  ⟨3577132,3855507⟩,
  ⟨3577057,3855437⟩,
  ⟨3576981,3855366⟩,
  ⟨3576905,3855296⟩,
  ⟨3576830,3855226⟩,
  ⟨3576754,3855155⟩,
  ⟨3576678,3855085⟩,
  ⟨3576603,3855015⟩,
  ⟨3576527,3854944⟩,
  ⟨3576452,3854874⟩,
  ⟨3576376,3854804⟩,
  ⟨3576300,3854734⟩,
  ⟨3576225,3854663⟩,
  ⟨3576149,3854593⟩,
  ⟨3576074,3854523⟩,
  ⟨3575998,3854453⟩,
  ⟨3575923,3854382⟩,
  ⟨3575847,3854312⟩,
  ⟨3575772,3854242⟩,
  ⟨3575696,3854172⟩,
  ⟨3575621,3854102⟩,
  ⟨3575545,3854031⟩,
  ⟨3575470,3853961⟩
]

theorem screenA148300Block06944_06976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06944 screenA148300Boundary06976 screenA148300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6944 screenA148300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06976_07008 : List CellEndpoint := [
  ⟨3575394,3853891⟩,
  ⟨3575319,3853821⟩,
  ⟨3575243,3853751⟩,
  ⟨3575168,3853681⟩,
  ⟨3575092,3853611⟩,
  ⟨3575017,3853540⟩,
  ⟨3574941,3853470⟩,
  ⟨3574866,3853400⟩,
  ⟨3574791,3853330⟩,
  ⟨3574715,3853260⟩,
  ⟨3574640,3853190⟩,
  ⟨3574564,3853120⟩,
  ⟨3574489,3853050⟩,
  ⟨3574414,3852980⟩,
  ⟨3574338,3852910⟩,
  ⟨3574263,3852840⟩,
  ⟨3574188,3852770⟩,
  ⟨3574112,3852700⟩,
  ⟨3574037,3852630⟩,
  ⟨3573962,3852560⟩,
  ⟨3573887,3852490⟩,
  ⟨3573811,3852420⟩,
  ⟨3573736,3852350⟩,
  ⟨3573661,3852280⟩,
  ⟨3573585,3852210⟩,
  ⟨3573510,3852140⟩,
  ⟨3573435,3852070⟩,
  ⟨3573360,3852000⟩,
  ⟨3573285,3851930⟩,
  ⟨3573209,3851860⟩,
  ⟨3573134,3851790⟩,
  ⟨3573059,3851720⟩
]

theorem screenA148300Block06976_07008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06976 screenA148300Boundary07008 screenA148300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6976 screenA148300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07008_07040 : List CellEndpoint := [
  ⟨3572984,3851651⟩,
  ⟨3572909,3851581⟩,
  ⟨3572833,3851511⟩,
  ⟨3572758,3851441⟩,
  ⟨3572683,3851371⟩,
  ⟨3572608,3851301⟩,
  ⟨3572533,3851232⟩,
  ⟨3572458,3851162⟩,
  ⟨3572383,3851092⟩,
  ⟨3572307,3851022⟩,
  ⟨3572232,3850952⟩,
  ⟨3572157,3850883⟩,
  ⟨3572082,3850813⟩,
  ⟨3572007,3850743⟩,
  ⟨3571932,3850673⟩,
  ⟨3571857,3850604⟩,
  ⟨3571782,3850534⟩,
  ⟨3571707,3850464⟩,
  ⟨3571632,3850394⟩,
  ⟨3571557,3850325⟩,
  ⟨3571482,3850255⟩,
  ⟨3571407,3850185⟩,
  ⟨3571332,3850116⟩,
  ⟨3571257,3850046⟩,
  ⟨3571182,3849976⟩,
  ⟨3571107,3849907⟩,
  ⟨3571032,3849837⟩,
  ⟨3570957,3849767⟩,
  ⟨3570882,3849698⟩,
  ⟨3570807,3849628⟩,
  ⟨3570732,3849558⟩,
  ⟨3570657,3849489⟩
]

theorem screenA148300Block07008_07040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07008 screenA148300Boundary07040 screenA148300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7008 screenA148300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07040_07072 : List CellEndpoint := [
  ⟨3570583,3849419⟩,
  ⟨3570508,3849350⟩,
  ⟨3570433,3849280⟩,
  ⟨3570358,3849210⟩,
  ⟨3570283,3849141⟩,
  ⟨3570208,3849071⟩,
  ⟨3570133,3849002⟩,
  ⟨3570058,3848932⟩,
  ⟨3569984,3848863⟩,
  ⟨3569909,3848793⟩,
  ⟨3569834,3848724⟩,
  ⟨3569759,3848654⟩,
  ⟨3569684,3848585⟩,
  ⟨3569610,3848515⟩,
  ⟨3569535,3848446⟩,
  ⟨3569460,3848376⟩,
  ⟨3569385,3848307⟩,
  ⟨3569311,3848237⟩,
  ⟨3569236,3848168⟩,
  ⟨3569161,3848099⟩,
  ⟨3569086,3848029⟩,
  ⟨3569012,3847960⟩,
  ⟨3568937,3847890⟩,
  ⟨3568862,3847821⟩,
  ⟨3568788,3847751⟩,
  ⟨3568713,3847682⟩,
  ⟨3568638,3847613⟩,
  ⟨3568564,3847543⟩,
  ⟨3568489,3847474⟩,
  ⟨3568414,3847405⟩,
  ⟨3568340,3847335⟩,
  ⟨3568265,3847266⟩
]

theorem screenA148300Block07040_07072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07040 screenA148300Boundary07072 screenA148300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7040 screenA148300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07072_07104 : List CellEndpoint := [
  ⟨3568191,3847197⟩,
  ⟨3568116,3847127⟩,
  ⟨3568041,3847058⟩,
  ⟨3567967,3846989⟩,
  ⟨3567892,3846920⟩,
  ⟨3567818,3846850⟩,
  ⟨3567743,3846781⟩,
  ⟨3567668,3846712⟩,
  ⟨3567594,3846642⟩,
  ⟨3567519,3846573⟩,
  ⟨3567445,3846504⟩,
  ⟨3567370,3846435⟩,
  ⟨3567296,3846366⟩,
  ⟨3567221,3846296⟩,
  ⟨3567147,3846227⟩,
  ⟨3567072,3846158⟩,
  ⟨3566998,3846089⟩,
  ⟨3566923,3846020⟩,
  ⟨3566849,3845950⟩,
  ⟨3566775,3845881⟩,
  ⟨3566700,3845812⟩,
  ⟨3566626,3845743⟩,
  ⟨3566551,3845674⟩,
  ⟨3566477,3845605⟩,
  ⟨3566403,3845536⟩,
  ⟨3566328,3845467⟩,
  ⟨3566254,3845398⟩,
  ⟨3566179,3845328⟩,
  ⟨3566105,3845259⟩,
  ⟨3566031,3845190⟩,
  ⟨3565956,3845121⟩,
  ⟨3565882,3845052⟩
]

theorem screenA148300Block07072_07104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07072 screenA148300Boundary07104 screenA148300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7072 screenA148300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07104_07136 : List CellEndpoint := [
  ⟨3565808,3844983⟩,
  ⟨3565733,3844914⟩,
  ⟨3565659,3844845⟩,
  ⟨3565585,3844776⟩,
  ⟨3565510,3844707⟩,
  ⟨3565436,3844638⟩,
  ⟨3565362,3844569⟩,
  ⟨3565288,3844500⟩,
  ⟨3565213,3844431⟩,
  ⟨3565139,3844362⟩,
  ⟨3565065,3844293⟩,
  ⟨3564991,3844224⟩,
  ⟨3564916,3844155⟩,
  ⟨3564842,3844086⟩,
  ⟨3564768,3844017⟩,
  ⟨3564694,3843949⟩,
  ⟨3564620,3843880⟩,
  ⟨3564545,3843811⟩,
  ⟨3564471,3843742⟩,
  ⟨3564397,3843673⟩,
  ⟨3564323,3843604⟩,
  ⟨3564249,3843535⟩,
  ⟨3564175,3843466⟩,
  ⟨3564100,3843398⟩,
  ⟨3564026,3843329⟩,
  ⟨3563952,3843260⟩,
  ⟨3563878,3843191⟩,
  ⟨3563804,3843122⟩,
  ⟨3563730,3843054⟩,
  ⟨3563656,3842985⟩,
  ⟨3563582,3842916⟩,
  ⟨3563508,3842847⟩
]

theorem screenA148300Block07104_07136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07104 screenA148300Boundary07136 screenA148300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7104 screenA148300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07136_07168 : List CellEndpoint := [
  ⟨3563434,3842778⟩,
  ⟨3563360,3842710⟩,
  ⟨3563286,3842641⟩,
  ⟨3563211,3842572⟩,
  ⟨3563137,3842503⟩,
  ⟨3563063,3842435⟩,
  ⟨3562989,3842366⟩,
  ⟨3562915,3842297⟩,
  ⟨3562841,3842229⟩,
  ⟨3562768,3842160⟩,
  ⟨3562694,3842091⟩,
  ⟨3562620,3842023⟩,
  ⟨3562546,3841954⟩,
  ⟨3562472,3841885⟩,
  ⟨3562398,3841817⟩,
  ⟨3562324,3841748⟩,
  ⟨3562250,3841679⟩,
  ⟨3562176,3841611⟩,
  ⟨3562102,3841542⟩,
  ⟨3562028,3841473⟩,
  ⟨3561954,3841405⟩,
  ⟨3561881,3841336⟩,
  ⟨3561807,3841268⟩,
  ⟨3561733,3841199⟩,
  ⟨3561659,3841131⟩,
  ⟨3561585,3841062⟩,
  ⟨3561511,3840993⟩,
  ⟨3561437,3840925⟩,
  ⟨3561364,3840856⟩,
  ⟨3561290,3840788⟩,
  ⟨3561216,3840719⟩,
  ⟨3561142,3840651⟩
]

theorem screenA148300Block07136_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07136 screenA148300Boundary07168 screenA148300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7136 screenA148300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06656_06720 : List CellEndpoint := screenA148300Rows06656_06688++screenA148300Rows06688_06720
theorem screenA148300Block06656_06720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06656 screenA148300Boundary06720 screenA148300Rows06656_06720 :=
  screenA148300Block06656_06688.append screenA148300Block06688_06720

def screenA148300Rows06720_06784 : List CellEndpoint := screenA148300Rows06720_06752++screenA148300Rows06752_06784
theorem screenA148300Block06720_06784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06720 screenA148300Boundary06784 screenA148300Rows06720_06784 :=
  screenA148300Block06720_06752.append screenA148300Block06752_06784

def screenA148300Rows06656_06784 : List CellEndpoint := screenA148300Rows06656_06720++screenA148300Rows06720_06784
theorem screenA148300Block06656_06784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06656 screenA148300Boundary06784 screenA148300Rows06656_06784 :=
  screenA148300Block06656_06720.append screenA148300Block06720_06784

def screenA148300Rows06784_06848 : List CellEndpoint := screenA148300Rows06784_06816++screenA148300Rows06816_06848
theorem screenA148300Block06784_06848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06784 screenA148300Boundary06848 screenA148300Rows06784_06848 :=
  screenA148300Block06784_06816.append screenA148300Block06816_06848

def screenA148300Rows06848_06912 : List CellEndpoint := screenA148300Rows06848_06880++screenA148300Rows06880_06912
theorem screenA148300Block06848_06912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06848 screenA148300Boundary06912 screenA148300Rows06848_06912 :=
  screenA148300Block06848_06880.append screenA148300Block06880_06912

def screenA148300Rows06784_06912 : List CellEndpoint := screenA148300Rows06784_06848++screenA148300Rows06848_06912
theorem screenA148300Block06784_06912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06784 screenA148300Boundary06912 screenA148300Rows06784_06912 :=
  screenA148300Block06784_06848.append screenA148300Block06848_06912

def screenA148300Rows06656_06912 : List CellEndpoint := screenA148300Rows06656_06784++screenA148300Rows06784_06912
theorem screenA148300Block06656_06912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06656 screenA148300Boundary06912 screenA148300Rows06656_06912 :=
  screenA148300Block06656_06784.append screenA148300Block06784_06912

def screenA148300Rows06912_06976 : List CellEndpoint := screenA148300Rows06912_06944++screenA148300Rows06944_06976
theorem screenA148300Block06912_06976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06912 screenA148300Boundary06976 screenA148300Rows06912_06976 :=
  screenA148300Block06912_06944.append screenA148300Block06944_06976

def screenA148300Rows06976_07040 : List CellEndpoint := screenA148300Rows06976_07008++screenA148300Rows07008_07040
theorem screenA148300Block06976_07040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06976 screenA148300Boundary07040 screenA148300Rows06976_07040 :=
  screenA148300Block06976_07008.append screenA148300Block07008_07040

def screenA148300Rows06912_07040 : List CellEndpoint := screenA148300Rows06912_06976++screenA148300Rows06976_07040
theorem screenA148300Block06912_07040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06912 screenA148300Boundary07040 screenA148300Rows06912_07040 :=
  screenA148300Block06912_06976.append screenA148300Block06976_07040

def screenA148300Rows07040_07104 : List CellEndpoint := screenA148300Rows07040_07072++screenA148300Rows07072_07104
theorem screenA148300Block07040_07104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07040 screenA148300Boundary07104 screenA148300Rows07040_07104 :=
  screenA148300Block07040_07072.append screenA148300Block07072_07104

def screenA148300Rows07104_07168 : List CellEndpoint := screenA148300Rows07104_07136++screenA148300Rows07136_07168
theorem screenA148300Block07104_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07104 screenA148300Boundary07168 screenA148300Rows07104_07168 :=
  screenA148300Block07104_07136.append screenA148300Block07136_07168

def screenA148300Rows07040_07168 : List CellEndpoint := screenA148300Rows07040_07104++screenA148300Rows07104_07168
theorem screenA148300Block07040_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07040 screenA148300Boundary07168 screenA148300Rows07040_07168 :=
  screenA148300Block07040_07104.append screenA148300Block07104_07168

def screenA148300Rows06912_07168 : List CellEndpoint := screenA148300Rows06912_07040++screenA148300Rows07040_07168
theorem screenA148300Block06912_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06912 screenA148300Boundary07168 screenA148300Rows06912_07168 :=
  screenA148300Block06912_07040.append screenA148300Block07040_07168

def screenA148300Rows06656_07168 : List CellEndpoint := screenA148300Rows06656_06912++screenA148300Rows06912_07168
theorem screenA148300Block06656_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06656 screenA148300Boundary07168 screenA148300Rows06656_07168 :=
  screenA148300Block06656_06912.append screenA148300Block06912_07168

end V8.RealModel.ScreenGrid
