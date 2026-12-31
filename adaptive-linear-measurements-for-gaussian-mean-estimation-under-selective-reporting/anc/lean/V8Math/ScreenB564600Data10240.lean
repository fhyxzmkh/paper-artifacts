import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows10240_10272 : List CellEndpoint := [
  ⟨3738670,4007872⟩,
  ⟨3738620,4007826⟩,
  ⟨3738570,4007780⟩,
  ⟨3738520,4007733⟩,
  ⟨3738471,4007687⟩,
  ⟨3738421,4007641⟩,
  ⟨3738371,4007595⟩,
  ⟨3738321,4007549⟩,
  ⟨3738271,4007503⟩,
  ⟨3738221,4007457⟩,
  ⟨3738171,4007411⟩,
  ⟨3738121,4007365⟩,
  ⟨3738072,4007318⟩,
  ⟨3738022,4007272⟩,
  ⟨3737972,4007226⟩,
  ⟨3737922,4007180⟩,
  ⟨3737872,4007134⟩,
  ⟨3737822,4007088⟩,
  ⟨3737772,4007042⟩,
  ⟨3737723,4006996⟩,
  ⟨3737673,4006950⟩,
  ⟨3737623,4006904⟩,
  ⟨3737573,4006858⟩,
  ⟨3737523,4006812⟩,
  ⟨3737474,4006766⟩,
  ⟨3737424,4006720⟩,
  ⟨3737374,4006674⟩,
  ⟨3737324,4006628⟩,
  ⟨3737274,4006582⟩,
  ⟨3737224,4006535⟩,
  ⟨3737175,4006489⟩,
  ⟨3737125,4006443⟩
]

theorem screenB564600Block10240_10272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary10272 screenB564600Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10240 screenB564600Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10272_10304 : List CellEndpoint := [
  ⟨3737075,4006397⟩,
  ⟨3737025,4006351⟩,
  ⟨3736976,4006305⟩,
  ⟨3736926,4006259⟩,
  ⟨3736876,4006213⟩,
  ⟨3736826,4006167⟩,
  ⟨3736777,4006121⟩,
  ⟨3736727,4006075⟩,
  ⟨3736677,4006029⟩,
  ⟨3736627,4005983⟩,
  ⟨3736578,4005938⟩,
  ⟨3736528,4005892⟩,
  ⟨3736478,4005846⟩,
  ⟨3736428,4005800⟩,
  ⟨3736379,4005754⟩,
  ⟨3736329,4005708⟩,
  ⟨3736279,4005662⟩,
  ⟨3736229,4005616⟩,
  ⟨3736180,4005570⟩,
  ⟨3736130,4005524⟩,
  ⟨3736080,4005478⟩,
  ⟨3736031,4005432⟩,
  ⟨3735981,4005386⟩,
  ⟨3735931,4005340⟩,
  ⟨3735882,4005294⟩,
  ⟨3735832,4005248⟩,
  ⟨3735782,4005202⟩,
  ⟨3735732,4005157⟩,
  ⟨3735683,4005111⟩,
  ⟨3735633,4005065⟩,
  ⟨3735583,4005019⟩,
  ⟨3735534,4004973⟩
]

theorem screenB564600Block10272_10304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10272 screenB564600Boundary10304 screenB564600Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10272 screenB564600Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10304_10336 : List CellEndpoint := [
  ⟨3735484,4004927⟩,
  ⟨3735434,4004881⟩,
  ⟨3735385,4004835⟩,
  ⟨3735335,4004789⟩,
  ⟨3735286,4004744⟩,
  ⟨3735236,4004698⟩,
  ⟨3735186,4004652⟩,
  ⟨3735137,4004606⟩,
  ⟨3735087,4004560⟩,
  ⟨3735037,4004514⟩,
  ⟨3734988,4004468⟩,
  ⟨3734938,4004423⟩,
  ⟨3734889,4004377⟩,
  ⟨3734839,4004331⟩,
  ⟨3734789,4004285⟩,
  ⟨3734740,4004239⟩,
  ⟨3734690,4004194⟩,
  ⟨3734641,4004148⟩,
  ⟨3734591,4004102⟩,
  ⟨3734541,4004056⟩,
  ⟨3734492,4004010⟩,
  ⟨3734442,4003964⟩,
  ⟨3734393,4003919⟩,
  ⟨3734343,4003873⟩,
  ⟨3734294,4003827⟩,
  ⟨3734244,4003781⟩,
  ⟨3734194,4003736⟩,
  ⟨3734145,4003690⟩,
  ⟨3734095,4003644⟩,
  ⟨3734046,4003598⟩,
  ⟨3733996,4003552⟩,
  ⟨3733947,4003507⟩
]

theorem screenB564600Block10304_10336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10304 screenB564600Boundary10336 screenB564600Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10304 screenB564600Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10336_10368 : List CellEndpoint := [
  ⟨3733897,4003461⟩,
  ⟨3733848,4003415⟩,
  ⟨3733798,4003369⟩,
  ⟨3733749,4003324⟩,
  ⟨3733699,4003278⟩,
  ⟨3733650,4003232⟩,
  ⟨3733600,4003186⟩,
  ⟨3733551,4003141⟩,
  ⟨3733501,4003095⟩,
  ⟨3733452,4003049⟩,
  ⟨3733402,4003004⟩,
  ⟨3733353,4002958⟩,
  ⟨3733303,4002912⟩,
  ⟨3733254,4002866⟩,
  ⟨3733204,4002821⟩,
  ⟨3733155,4002775⟩,
  ⟨3733105,4002729⟩,
  ⟨3733056,4002684⟩,
  ⟨3733006,4002638⟩,
  ⟨3732957,4002592⟩,
  ⟨3732908,4002547⟩,
  ⟨3732858,4002501⟩,
  ⟨3732809,4002455⟩,
  ⟨3732759,4002410⟩,
  ⟨3732710,4002364⟩,
  ⟨3732660,4002318⟩,
  ⟨3732611,4002273⟩,
  ⟨3732562,4002227⟩,
  ⟨3732512,4002181⟩,
  ⟨3732463,4002136⟩,
  ⟨3732413,4002090⟩,
  ⟨3732364,4002044⟩
]

theorem screenB564600Block10336_10368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10336 screenB564600Boundary10368 screenB564600Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10336 screenB564600Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10368_10400 : List CellEndpoint := [
  ⟨3732314,4001999⟩,
  ⟨3732265,4001953⟩,
  ⟨3732216,4001907⟩,
  ⟨3732166,4001862⟩,
  ⟨3732117,4001816⟩,
  ⟨3732068,4001771⟩,
  ⟨3732018,4001725⟩,
  ⟨3731969,4001679⟩,
  ⟨3731919,4001634⟩,
  ⟨3731870,4001588⟩,
  ⟨3731821,4001543⟩,
  ⟨3731771,4001497⟩,
  ⟨3731722,4001451⟩,
  ⟨3731673,4001406⟩,
  ⟨3731623,4001360⟩,
  ⟨3731574,4001315⟩,
  ⟨3731525,4001269⟩,
  ⟨3731475,4001224⟩,
  ⟨3731426,4001178⟩,
  ⟨3731377,4001132⟩,
  ⟨3731327,4001087⟩,
  ⟨3731278,4001041⟩,
  ⟨3731229,4000996⟩,
  ⟨3731179,4000950⟩,
  ⟨3731130,4000905⟩,
  ⟨3731081,4000859⟩,
  ⟨3731031,4000814⟩,
  ⟨3730982,4000768⟩,
  ⟨3730933,4000723⟩,
  ⟨3730883,4000677⟩,
  ⟨3730834,4000632⟩,
  ⟨3730785,4000586⟩
]

theorem screenB564600Block10368_10400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10368 screenB564600Boundary10400 screenB564600Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10368 screenB564600Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10400_10432 : List CellEndpoint := [
  ⟨3730736,4000541⟩,
  ⟨3730686,4000495⟩,
  ⟨3730637,4000450⟩,
  ⟨3730588,4000404⟩,
  ⟨3730538,4000359⟩,
  ⟨3730489,4000313⟩,
  ⟨3730440,4000268⟩,
  ⟨3730391,4000222⟩,
  ⟨3730341,4000177⟩,
  ⟨3730292,4000131⟩,
  ⟨3730243,4000086⟩,
  ⟨3730194,4000040⟩,
  ⟨3730144,3999995⟩,
  ⟨3730095,3999949⟩,
  ⟨3730046,3999904⟩,
  ⟨3729997,3999858⟩,
  ⟨3729947,3999813⟩,
  ⟨3729898,3999768⟩,
  ⟨3729849,3999722⟩,
  ⟨3729800,3999677⟩,
  ⟨3729751,3999631⟩,
  ⟨3729701,3999586⟩,
  ⟨3729652,3999540⟩,
  ⟨3729603,3999495⟩,
  ⟨3729554,3999450⟩,
  ⟨3729505,3999404⟩,
  ⟨3729456,3999359⟩,
  ⟨3729406,3999313⟩,
  ⟨3729357,3999268⟩,
  ⟨3729308,3999223⟩,
  ⟨3729259,3999177⟩,
  ⟨3729210,3999132⟩
]

theorem screenB564600Block10400_10432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10400 screenB564600Boundary10432 screenB564600Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10400 screenB564600Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10432_10464 : List CellEndpoint := [
  ⟨3729160,3999086⟩,
  ⟨3729111,3999041⟩,
  ⟨3729062,3998996⟩,
  ⟨3729013,3998950⟩,
  ⟨3728964,3998905⟩,
  ⟨3728915,3998860⟩,
  ⟨3728866,3998814⟩,
  ⟨3728816,3998769⟩,
  ⟨3728767,3998724⟩,
  ⟨3728718,3998678⟩,
  ⟨3728669,3998633⟩,
  ⟨3728620,3998587⟩,
  ⟨3728571,3998542⟩,
  ⟨3728522,3998497⟩,
  ⟨3728473,3998451⟩,
  ⟨3728423,3998406⟩,
  ⟨3728374,3998361⟩,
  ⟨3728325,3998316⟩,
  ⟨3728276,3998270⟩,
  ⟨3728227,3998225⟩,
  ⟨3728178,3998180⟩,
  ⟨3728129,3998134⟩,
  ⟨3728080,3998089⟩,
  ⟨3728031,3998044⟩,
  ⟨3727982,3997998⟩,
  ⟨3727933,3997953⟩,
  ⟨3727884,3997908⟩,
  ⟨3727835,3997863⟩,
  ⟨3727786,3997817⟩,
  ⟨3727736,3997772⟩,
  ⟨3727687,3997727⟩,
  ⟨3727638,3997682⟩
]

theorem screenB564600Block10432_10464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10432 screenB564600Boundary10464 screenB564600Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10432 screenB564600Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10464_10496 : List CellEndpoint := [
  ⟨3727589,3997636⟩,
  ⟨3727540,3997591⟩,
  ⟨3727491,3997546⟩,
  ⟨3727442,3997501⟩,
  ⟨3727393,3997455⟩,
  ⟨3727344,3997410⟩,
  ⟨3727295,3997365⟩,
  ⟨3727246,3997320⟩,
  ⟨3727197,3997274⟩,
  ⟨3727148,3997229⟩,
  ⟨3727099,3997184⟩,
  ⟨3727050,3997139⟩,
  ⟨3727001,3997093⟩,
  ⟨3726952,3997048⟩,
  ⟨3726903,3997003⟩,
  ⟨3726854,3996958⟩,
  ⟨3726805,3996913⟩,
  ⟨3726756,3996867⟩,
  ⟨3726707,3996822⟩,
  ⟨3726658,3996777⟩,
  ⟨3726609,3996732⟩,
  ⟨3726561,3996687⟩,
  ⟨3726512,3996642⟩,
  ⟨3726463,3996596⟩,
  ⟨3726414,3996551⟩,
  ⟨3726365,3996506⟩,
  ⟨3726316,3996461⟩,
  ⟨3726267,3996416⟩,
  ⟨3726218,3996371⟩,
  ⟨3726169,3996325⟩,
  ⟨3726120,3996280⟩,
  ⟨3726071,3996235⟩
]

theorem screenB564600Block10464_10496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10464 screenB564600Boundary10496 screenB564600Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10464 screenB564600Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10496_10528 : List CellEndpoint := [
  ⟨3726022,3996190⟩,
  ⟨3725973,3996145⟩,
  ⟨3725924,3996100⟩,
  ⟨3725876,3996055⟩,
  ⟨3725827,3996010⟩,
  ⟨3725778,3995964⟩,
  ⟨3725729,3995919⟩,
  ⟨3725680,3995874⟩,
  ⟨3725631,3995829⟩,
  ⟨3725582,3995784⟩,
  ⟨3725533,3995739⟩,
  ⟨3725484,3995694⟩,
  ⟨3725436,3995649⟩,
  ⟨3725387,3995604⟩,
  ⟨3725338,3995559⟩,
  ⟨3725289,3995513⟩,
  ⟨3725240,3995468⟩,
  ⟨3725191,3995423⟩,
  ⟨3725142,3995378⟩,
  ⟨3725094,3995333⟩,
  ⟨3725045,3995288⟩,
  ⟨3724996,3995243⟩,
  ⟨3724947,3995198⟩,
  ⟨3724898,3995153⟩,
  ⟨3724849,3995108⟩,
  ⟨3724801,3995063⟩,
  ⟨3724752,3995018⟩,
  ⟨3724703,3994973⟩,
  ⟨3724654,3994928⟩,
  ⟨3724605,3994883⟩,
  ⟨3724557,3994838⟩,
  ⟨3724508,3994793⟩
]

theorem screenB564600Block10496_10528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10496 screenB564600Boundary10528 screenB564600Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10496 screenB564600Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10528_10560 : List CellEndpoint := [
  ⟨3724459,3994748⟩,
  ⟨3724410,3994703⟩,
  ⟨3724361,3994658⟩,
  ⟨3724313,3994613⟩,
  ⟨3724264,3994568⟩,
  ⟨3724215,3994523⟩,
  ⟨3724166,3994478⟩,
  ⟨3724118,3994433⟩,
  ⟨3724069,3994388⟩,
  ⟨3724020,3994343⟩,
  ⟨3723971,3994298⟩,
  ⟨3723922,3994253⟩,
  ⟨3723874,3994208⟩,
  ⟨3723825,3994163⟩,
  ⟨3723776,3994118⟩,
  ⟨3723728,3994073⟩,
  ⟨3723679,3994028⟩,
  ⟨3723630,3993983⟩,
  ⟨3723581,3993938⟩,
  ⟨3723533,3993893⟩,
  ⟨3723484,3993848⟩,
  ⟨3723435,3993803⟩,
  ⟨3723386,3993758⟩,
  ⟨3723338,3993714⟩,
  ⟨3723289,3993669⟩,
  ⟨3723240,3993624⟩,
  ⟨3723192,3993579⟩,
  ⟨3723143,3993534⟩,
  ⟨3723094,3993489⟩,
  ⟨3723046,3993444⟩,
  ⟨3722997,3993399⟩,
  ⟨3722948,3993354⟩
]

theorem screenB564600Block10528_10560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10528 screenB564600Boundary10560 screenB564600Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10528 screenB564600Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10560_10592 : List CellEndpoint := [
  ⟨3722900,3993309⟩,
  ⟨3722851,3993265⟩,
  ⟨3722802,3993220⟩,
  ⟨3722754,3993175⟩,
  ⟨3722705,3993130⟩,
  ⟨3722656,3993085⟩,
  ⟨3722608,3993040⟩,
  ⟨3722559,3992995⟩,
  ⟨3722510,3992950⟩,
  ⟨3722462,3992906⟩,
  ⟨3722413,3992861⟩,
  ⟨3722364,3992816⟩,
  ⟨3722316,3992771⟩,
  ⟨3722267,3992726⟩,
  ⟨3722218,3992681⟩,
  ⟨3722170,3992636⟩,
  ⟨3722121,3992592⟩,
  ⟨3722073,3992547⟩,
  ⟨3722024,3992502⟩,
  ⟨3721975,3992457⟩,
  ⟨3721927,3992412⟩,
  ⟨3721878,3992368⟩,
  ⟨3721830,3992323⟩,
  ⟨3721781,3992278⟩,
  ⟨3721732,3992233⟩,
  ⟨3721684,3992188⟩,
  ⟨3721635,3992144⟩,
  ⟨3721587,3992099⟩,
  ⟨3721538,3992054⟩,
  ⟨3721490,3992009⟩,
  ⟨3721441,3991964⟩,
  ⟨3721392,3991920⟩
]

theorem screenB564600Block10560_10592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10560 screenB564600Boundary10592 screenB564600Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10560 screenB564600Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10592_10624 : List CellEndpoint := [
  ⟨3721344,3991875⟩,
  ⟨3721295,3991830⟩,
  ⟨3721247,3991785⟩,
  ⟨3721198,3991741⟩,
  ⟨3721150,3991696⟩,
  ⟨3721101,3991651⟩,
  ⟨3721053,3991606⟩,
  ⟨3721004,3991562⟩,
  ⟨3720956,3991517⟩,
  ⟨3720907,3991472⟩,
  ⟨3720859,3991427⟩,
  ⟨3720810,3991383⟩,
  ⟨3720761,3991338⟩,
  ⟨3720713,3991293⟩,
  ⟨3720664,3991249⟩,
  ⟨3720616,3991204⟩,
  ⟨3720567,3991159⟩,
  ⟨3720519,3991114⟩,
  ⟨3720471,3991070⟩,
  ⟨3720422,3991025⟩,
  ⟨3720374,3990980⟩,
  ⟨3720325,3990936⟩,
  ⟨3720277,3990891⟩,
  ⟨3720228,3990846⟩,
  ⟨3720180,3990802⟩,
  ⟨3720131,3990757⟩,
  ⟨3720083,3990712⟩,
  ⟨3720034,3990668⟩,
  ⟨3719986,3990623⟩,
  ⟨3719937,3990578⟩,
  ⟨3719889,3990534⟩,
  ⟨3719840,3990489⟩
]

theorem screenB564600Block10592_10624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10592 screenB564600Boundary10624 screenB564600Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10592 screenB564600Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10624_10656 : List CellEndpoint := [
  ⟨3719792,3990444⟩,
  ⟨3719744,3990400⟩,
  ⟨3719695,3990355⟩,
  ⟨3719647,3990310⟩,
  ⟨3719598,3990266⟩,
  ⟨3719550,3990221⟩,
  ⟨3719501,3990176⟩,
  ⟨3719453,3990132⟩,
  ⟨3719405,3990087⟩,
  ⟨3719356,3990043⟩,
  ⟨3719308,3989998⟩,
  ⟨3719259,3989953⟩,
  ⟨3719211,3989909⟩,
  ⟨3719163,3989864⟩,
  ⟨3719114,3989820⟩,
  ⟨3719066,3989775⟩,
  ⟨3719018,3989730⟩,
  ⟨3718969,3989686⟩,
  ⟨3718921,3989641⟩,
  ⟨3718872,3989597⟩,
  ⟨3718824,3989552⟩,
  ⟨3718776,3989508⟩,
  ⟨3718727,3989463⟩,
  ⟨3718679,3989418⟩,
  ⟨3718631,3989374⟩,
  ⟨3718582,3989329⟩,
  ⟨3718534,3989285⟩,
  ⟨3718486,3989240⟩,
  ⟨3718437,3989196⟩,
  ⟨3718389,3989151⟩,
  ⟨3718341,3989107⟩,
  ⟨3718292,3989062⟩
]

theorem screenB564600Block10624_10656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10624 screenB564600Boundary10656 screenB564600Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10624 screenB564600Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10656_10688 : List CellEndpoint := [
  ⟨3718244,3989018⟩,
  ⟨3718196,3988973⟩,
  ⟨3718147,3988928⟩,
  ⟨3718099,3988884⟩,
  ⟨3718051,3988839⟩,
  ⟨3718003,3988795⟩,
  ⟨3717954,3988750⟩,
  ⟨3717906,3988706⟩,
  ⟨3717858,3988661⟩,
  ⟨3717809,3988617⟩,
  ⟨3717761,3988572⟩,
  ⟨3717713,3988528⟩,
  ⟨3717665,3988483⟩,
  ⟨3717616,3988439⟩,
  ⟨3717568,3988394⟩,
  ⟨3717520,3988350⟩,
  ⟨3717472,3988306⟩,
  ⟨3717423,3988261⟩,
  ⟨3717375,3988217⟩,
  ⟨3717327,3988172⟩,
  ⟨3717279,3988128⟩,
  ⟨3717230,3988083⟩,
  ⟨3717182,3988039⟩,
  ⟨3717134,3987994⟩,
  ⟨3717086,3987950⟩,
  ⟨3717037,3987905⟩,
  ⟨3716989,3987861⟩,
  ⟨3716941,3987817⟩,
  ⟨3716893,3987772⟩,
  ⟨3716844,3987728⟩,
  ⟨3716796,3987683⟩,
  ⟨3716748,3987639⟩
]

theorem screenB564600Block10656_10688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10656 screenB564600Boundary10688 screenB564600Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10656 screenB564600Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10688_10720 : List CellEndpoint := [
  ⟨3716700,3987595⟩,
  ⟨3716652,3987550⟩,
  ⟨3716603,3987506⟩,
  ⟨3716555,3987461⟩,
  ⟨3716507,3987417⟩,
  ⟨3716459,3987373⟩,
  ⟨3716411,3987328⟩,
  ⟨3716363,3987284⟩,
  ⟨3716314,3987239⟩,
  ⟨3716266,3987195⟩,
  ⟨3716218,3987151⟩,
  ⟨3716170,3987106⟩,
  ⟨3716122,3987062⟩,
  ⟨3716074,3987018⟩,
  ⟨3716025,3986973⟩,
  ⟨3715977,3986929⟩,
  ⟨3715929,3986884⟩,
  ⟨3715881,3986840⟩,
  ⟨3715833,3986796⟩,
  ⟨3715785,3986751⟩,
  ⟨3715737,3986707⟩,
  ⟨3715688,3986663⟩,
  ⟨3715640,3986618⟩,
  ⟨3715592,3986574⟩,
  ⟨3715544,3986530⟩,
  ⟨3715496,3986485⟩,
  ⟨3715448,3986441⟩,
  ⟨3715400,3986397⟩,
  ⟨3715352,3986353⟩,
  ⟨3715304,3986308⟩,
  ⟨3715255,3986264⟩,
  ⟨3715207,3986220⟩
]

theorem screenB564600Block10688_10720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10688 screenB564600Boundary10720 screenB564600Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10688 screenB564600Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10720_10752 : List CellEndpoint := [
  ⟨3715159,3986175⟩,
  ⟨3715111,3986131⟩,
  ⟨3715063,3986087⟩,
  ⟨3715015,3986043⟩,
  ⟨3714967,3985998⟩,
  ⟨3714919,3985954⟩,
  ⟨3714871,3985910⟩,
  ⟨3714823,3985865⟩,
  ⟨3714775,3985821⟩,
  ⟨3714727,3985777⟩,
  ⟨3714679,3985733⟩,
  ⟨3714631,3985688⟩,
  ⟨3714583,3985644⟩,
  ⟨3714534,3985600⟩,
  ⟨3714486,3985556⟩,
  ⟨3714438,3985511⟩,
  ⟨3714390,3985467⟩,
  ⟨3714342,3985423⟩,
  ⟨3714294,3985379⟩,
  ⟨3714246,3985335⟩,
  ⟨3714198,3985290⟩,
  ⟨3714150,3985246⟩,
  ⟨3714102,3985202⟩,
  ⟨3714054,3985158⟩,
  ⟨3714006,3985113⟩,
  ⟨3713958,3985069⟩,
  ⟨3713910,3985025⟩,
  ⟨3713862,3984981⟩,
  ⟨3713814,3984937⟩,
  ⟨3713766,3984893⟩,
  ⟨3713718,3984848⟩,
  ⟨3713670,3984804⟩
]

theorem screenB564600Block10720_10752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10720 screenB564600Boundary10752 screenB564600Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10720 screenB564600Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10752_10784 : List CellEndpoint := [
  ⟨3713622,3984760⟩,
  ⟨3713574,3984716⟩,
  ⟨3713526,3984672⟩,
  ⟨3713478,3984627⟩,
  ⟨3713431,3984583⟩,
  ⟨3713383,3984539⟩,
  ⟨3713335,3984495⟩,
  ⟨3713287,3984451⟩,
  ⟨3713239,3984407⟩,
  ⟨3713191,3984363⟩,
  ⟨3713143,3984318⟩,
  ⟨3713095,3984274⟩,
  ⟨3713047,3984230⟩,
  ⟨3712999,3984186⟩,
  ⟨3712951,3984142⟩,
  ⟨3712903,3984098⟩,
  ⟨3712855,3984054⟩,
  ⟨3712807,3984010⟩,
  ⟨3712760,3983965⟩,
  ⟨3712712,3983921⟩,
  ⟨3712664,3983877⟩,
  ⟨3712616,3983833⟩,
  ⟨3712568,3983789⟩,
  ⟨3712520,3983745⟩,
  ⟨3712472,3983701⟩,
  ⟨3712424,3983657⟩,
  ⟨3712376,3983613⟩,
  ⟨3712329,3983569⟩,
  ⟨3712281,3983525⟩,
  ⟨3712233,3983481⟩,
  ⟨3712185,3983436⟩,
  ⟨3712137,3983392⟩
]

theorem screenB564600Block10752_10784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10752 screenB564600Boundary10784 screenB564600Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10752 screenB564600Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10784_10816 : List CellEndpoint := [
  ⟨3712089,3983348⟩,
  ⟨3712041,3983304⟩,
  ⟨3711994,3983260⟩,
  ⟨3711946,3983216⟩,
  ⟨3711898,3983172⟩,
  ⟨3711850,3983128⟩,
  ⟨3711802,3983084⟩,
  ⟨3711755,3983040⟩,
  ⟨3711707,3982996⟩,
  ⟨3711659,3982952⟩,
  ⟨3711611,3982908⟩,
  ⟨3711563,3982864⟩,
  ⟨3711515,3982820⟩,
  ⟨3711468,3982776⟩,
  ⟨3711420,3982732⟩,
  ⟨3711372,3982688⟩,
  ⟨3711324,3982644⟩,
  ⟨3711276,3982600⟩,
  ⟨3711229,3982556⟩,
  ⟨3711181,3982512⟩,
  ⟨3711133,3982468⟩,
  ⟨3711085,3982424⟩,
  ⟨3711038,3982380⟩,
  ⟨3710990,3982336⟩,
  ⟨3710942,3982292⟩,
  ⟨3710894,3982248⟩,
  ⟨3710846,3982204⟩,
  ⟨3710799,3982160⟩,
  ⟨3710751,3982116⟩,
  ⟨3710703,3982072⟩,
  ⟨3710655,3982028⟩,
  ⟨3710608,3981984⟩
]

theorem screenB564600Block10784_10816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10784 screenB564600Boundary10816 screenB564600Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10784 screenB564600Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10816_10848 : List CellEndpoint := [
  ⟨3710560,3981940⟩,
  ⟨3710512,3981897⟩,
  ⟨3710464,3981853⟩,
  ⟨3710417,3981809⟩,
  ⟨3710369,3981765⟩,
  ⟨3710321,3981721⟩,
  ⟨3710274,3981677⟩,
  ⟨3710226,3981633⟩,
  ⟨3710178,3981589⟩,
  ⟨3710130,3981545⟩,
  ⟨3710083,3981501⟩,
  ⟨3710035,3981457⟩,
  ⟨3709987,3981413⟩,
  ⟨3709940,3981370⟩,
  ⟨3709892,3981326⟩,
  ⟨3709844,3981282⟩,
  ⟨3709796,3981238⟩,
  ⟨3709749,3981194⟩,
  ⟨3709701,3981150⟩,
  ⟨3709653,3981106⟩,
  ⟨3709606,3981062⟩,
  ⟨3709558,3981019⟩,
  ⟨3709510,3980975⟩,
  ⟨3709463,3980931⟩,
  ⟨3709415,3980887⟩,
  ⟨3709367,3980843⟩,
  ⟨3709320,3980799⟩,
  ⟨3709272,3980755⟩,
  ⟨3709225,3980712⟩,
  ⟨3709177,3980668⟩,
  ⟨3709129,3980624⟩,
  ⟨3709082,3980580⟩
]

theorem screenB564600Block10816_10848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10816 screenB564600Boundary10848 screenB564600Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10816 screenB564600Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10848_10880 : List CellEndpoint := [
  ⟨3709034,3980536⟩,
  ⟨3708986,3980492⟩,
  ⟨3708939,3980449⟩,
  ⟨3708891,3980405⟩,
  ⟨3708844,3980361⟩,
  ⟨3708796,3980317⟩,
  ⟨3708748,3980273⟩,
  ⟨3708701,3980230⟩,
  ⟨3708653,3980186⟩,
  ⟨3708605,3980142⟩,
  ⟨3708558,3980098⟩,
  ⟨3708510,3980054⟩,
  ⟨3708463,3980011⟩,
  ⟨3708415,3979967⟩,
  ⟨3708368,3979923⟩,
  ⟨3708320,3979879⟩,
  ⟨3708272,3979836⟩,
  ⟨3708225,3979792⟩,
  ⟨3708177,3979748⟩,
  ⟨3708130,3979704⟩,
  ⟨3708082,3979661⟩,
  ⟨3708035,3979617⟩,
  ⟨3707987,3979573⟩,
  ⟨3707940,3979529⟩,
  ⟨3707892,3979486⟩,
  ⟨3707844,3979442⟩,
  ⟨3707797,3979398⟩,
  ⟨3707749,3979354⟩,
  ⟨3707702,3979311⟩,
  ⟨3707654,3979267⟩,
  ⟨3707607,3979223⟩,
  ⟨3707559,3979179⟩
]

theorem screenB564600Block10848_10880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10848 screenB564600Boundary10880 screenB564600Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10848 screenB564600Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10880_10912 : List CellEndpoint := [
  ⟨3707512,3979136⟩,
  ⟨3707464,3979092⟩,
  ⟨3707417,3979048⟩,
  ⟨3707369,3979005⟩,
  ⟨3707322,3978961⟩,
  ⟨3707274,3978917⟩,
  ⟨3707227,3978874⟩,
  ⟨3707179,3978830⟩,
  ⟨3707132,3978786⟩,
  ⟨3707084,3978743⟩,
  ⟨3707037,3978699⟩,
  ⟨3706989,3978655⟩,
  ⟨3706942,3978612⟩,
  ⟨3706894,3978568⟩,
  ⟨3706847,3978524⟩,
  ⟨3706800,3978481⟩,
  ⟨3706752,3978437⟩,
  ⟨3706705,3978393⟩,
  ⟨3706657,3978350⟩,
  ⟨3706610,3978306⟩,
  ⟨3706562,3978262⟩,
  ⟨3706515,3978219⟩,
  ⟨3706468,3978175⟩,
  ⟨3706420,3978131⟩,
  ⟨3706373,3978088⟩,
  ⟨3706325,3978044⟩,
  ⟨3706278,3978001⟩,
  ⟨3706230,3977957⟩,
  ⟨3706183,3977913⟩,
  ⟨3706136,3977870⟩,
  ⟨3706088,3977826⟩,
  ⟨3706041,3977783⟩
]

theorem screenB564600Block10880_10912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10880 screenB564600Boundary10912 screenB564600Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10880 screenB564600Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10912_10944 : List CellEndpoint := [
  ⟨3705993,3977739⟩,
  ⟨3705946,3977695⟩,
  ⟨3705899,3977652⟩,
  ⟨3705851,3977608⟩,
  ⟨3705804,3977565⟩,
  ⟨3705756,3977521⟩,
  ⟨3705709,3977477⟩,
  ⟨3705662,3977434⟩,
  ⟨3705614,3977390⟩,
  ⟨3705567,3977347⟩,
  ⟨3705520,3977303⟩,
  ⟨3705472,3977260⟩,
  ⟨3705425,3977216⟩,
  ⟨3705378,3977173⟩,
  ⟨3705330,3977129⟩,
  ⟨3705283,3977085⟩,
  ⟨3705235,3977042⟩,
  ⟨3705188,3976998⟩,
  ⟨3705141,3976955⟩,
  ⟨3705093,3976911⟩,
  ⟨3705046,3976868⟩,
  ⟨3704999,3976824⟩,
  ⟨3704951,3976781⟩,
  ⟨3704904,3976737⟩,
  ⟨3704857,3976694⟩,
  ⟨3704810,3976650⟩,
  ⟨3704762,3976607⟩,
  ⟨3704715,3976563⟩,
  ⟨3704668,3976520⟩,
  ⟨3704620,3976476⟩,
  ⟨3704573,3976433⟩,
  ⟨3704526,3976389⟩
]

theorem screenB564600Block10912_10944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10912 screenB564600Boundary10944 screenB564600Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10912 screenB564600Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10944_10976 : List CellEndpoint := [
  ⟨3704478,3976346⟩,
  ⟨3704431,3976302⟩,
  ⟨3704384,3976259⟩,
  ⟨3704337,3976215⟩,
  ⟨3704289,3976172⟩,
  ⟨3704242,3976128⟩,
  ⟨3704195,3976085⟩,
  ⟨3704147,3976042⟩,
  ⟨3704100,3975998⟩,
  ⟨3704053,3975955⟩,
  ⟨3704006,3975911⟩,
  ⟨3703958,3975868⟩,
  ⟨3703911,3975824⟩,
  ⟨3703864,3975781⟩,
  ⟨3703817,3975737⟩,
  ⟨3703769,3975694⟩,
  ⟨3703722,3975651⟩,
  ⟨3703675,3975607⟩,
  ⟨3703628,3975564⟩,
  ⟨3703581,3975520⟩,
  ⟨3703533,3975477⟩,
  ⟨3703486,3975433⟩,
  ⟨3703439,3975390⟩,
  ⟨3703392,3975347⟩,
  ⟨3703344,3975303⟩,
  ⟨3703297,3975260⟩,
  ⟨3703250,3975217⟩,
  ⟨3703203,3975173⟩,
  ⟨3703156,3975130⟩,
  ⟨3703108,3975086⟩,
  ⟨3703061,3975043⟩,
  ⟨3703014,3975000⟩
]

theorem screenB564600Block10944_10976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10944 screenB564600Boundary10976 screenB564600Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10944 screenB564600Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10976_11008 : List CellEndpoint := [
  ⟨3702967,3974956⟩,
  ⟨3702920,3974913⟩,
  ⟨3702872,3974870⟩,
  ⟨3702825,3974826⟩,
  ⟨3702778,3974783⟩,
  ⟨3702731,3974739⟩,
  ⟨3702684,3974696⟩,
  ⟨3702637,3974653⟩,
  ⟨3702590,3974609⟩,
  ⟨3702542,3974566⟩,
  ⟨3702495,3974523⟩,
  ⟨3702448,3974479⟩,
  ⟨3702401,3974436⟩,
  ⟨3702354,3974393⟩,
  ⟨3702307,3974349⟩,
  ⟨3702260,3974306⟩,
  ⟨3702212,3974263⟩,
  ⟨3702165,3974220⟩,
  ⟨3702118,3974176⟩,
  ⟨3702071,3974133⟩,
  ⟨3702024,3974090⟩,
  ⟨3701977,3974046⟩,
  ⟨3701930,3974003⟩,
  ⟨3701883,3973960⟩,
  ⟨3701836,3973916⟩,
  ⟨3701788,3973873⟩,
  ⟨3701741,3973830⟩,
  ⟨3701694,3973787⟩,
  ⟨3701647,3973743⟩,
  ⟨3701600,3973700⟩,
  ⟨3701553,3973657⟩,
  ⟨3701506,3973614⟩
]

theorem screenB564600Block10976_11008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10976 screenB564600Boundary11008 screenB564600Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 10976 screenB564600Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11008_11040 : List CellEndpoint := [
  ⟨3701459,3973570⟩,
  ⟨3701412,3973527⟩,
  ⟨3701365,3973484⟩,
  ⟨3701318,3973441⟩,
  ⟨3701271,3973397⟩,
  ⟨3701224,3973354⟩,
  ⟨3701177,3973311⟩,
  ⟨3701130,3973268⟩,
  ⟨3701083,3973224⟩,
  ⟨3701036,3973181⟩,
  ⟨3700988,3973138⟩,
  ⟨3700941,3973095⟩,
  ⟨3700894,3973052⟩,
  ⟨3700847,3973008⟩,
  ⟨3700800,3972965⟩,
  ⟨3700753,3972922⟩,
  ⟨3700706,3972879⟩,
  ⟨3700659,3972835⟩,
  ⟨3700612,3972792⟩,
  ⟨3700565,3972749⟩,
  ⟨3700518,3972706⟩,
  ⟨3700471,3972663⟩,
  ⟨3700424,3972620⟩,
  ⟨3700377,3972576⟩,
  ⟨3700330,3972533⟩,
  ⟨3700283,3972490⟩,
  ⟨3700236,3972447⟩,
  ⟨3700189,3972404⟩,
  ⟨3700143,3972361⟩,
  ⟨3700096,3972317⟩,
  ⟨3700049,3972274⟩,
  ⟨3700002,3972231⟩
]

theorem screenB564600Block11008_11040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11008 screenB564600Boundary11040 screenB564600Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11008 screenB564600Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11040_11072 : List CellEndpoint := [
  ⟨3699955,3972188⟩,
  ⟨3699908,3972145⟩,
  ⟨3699861,3972102⟩,
  ⟨3699814,3972059⟩,
  ⟨3699767,3972015⟩,
  ⟨3699720,3971972⟩,
  ⟨3699673,3971929⟩,
  ⟨3699626,3971886⟩,
  ⟨3699579,3971843⟩,
  ⟨3699532,3971800⟩,
  ⟨3699485,3971757⟩,
  ⟨3699438,3971714⟩,
  ⟨3699392,3971671⟩,
  ⟨3699345,3971627⟩,
  ⟨3699298,3971584⟩,
  ⟨3699251,3971541⟩,
  ⟨3699204,3971498⟩,
  ⟨3699157,3971455⟩,
  ⟨3699110,3971412⟩,
  ⟨3699063,3971369⟩,
  ⟨3699016,3971326⟩,
  ⟨3698969,3971283⟩,
  ⟨3698923,3971240⟩,
  ⟨3698876,3971197⟩,
  ⟨3698829,3971154⟩,
  ⟨3698782,3971110⟩,
  ⟨3698735,3971067⟩,
  ⟨3698688,3971024⟩,
  ⟨3698641,3970981⟩,
  ⟨3698595,3970938⟩,
  ⟨3698548,3970895⟩,
  ⟨3698501,3970852⟩
]

theorem screenB564600Block11040_11072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11040 screenB564600Boundary11072 screenB564600Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11040 screenB564600Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11072_11104 : List CellEndpoint := [
  ⟨3698454,3970809⟩,
  ⟨3698407,3970766⟩,
  ⟨3698360,3970723⟩,
  ⟨3698313,3970680⟩,
  ⟨3698267,3970637⟩,
  ⟨3698220,3970594⟩,
  ⟨3698173,3970551⟩,
  ⟨3698126,3970508⟩,
  ⟨3698079,3970465⟩,
  ⟨3698033,3970422⟩,
  ⟨3697986,3970379⟩,
  ⟨3697939,3970336⟩,
  ⟨3697892,3970293⟩,
  ⟨3697845,3970250⟩,
  ⟨3697798,3970207⟩,
  ⟨3697752,3970164⟩,
  ⟨3697705,3970121⟩,
  ⟨3697658,3970078⟩,
  ⟨3697611,3970035⟩,
  ⟨3697564,3969992⟩,
  ⟨3697518,3969949⟩,
  ⟨3697471,3969906⟩,
  ⟨3697424,3969863⟩,
  ⟨3697377,3969820⟩,
  ⟨3697331,3969777⟩,
  ⟨3697284,3969734⟩,
  ⟨3697237,3969692⟩,
  ⟨3697190,3969649⟩,
  ⟨3697143,3969606⟩,
  ⟨3697097,3969563⟩,
  ⟨3697050,3969520⟩,
  ⟨3697003,3969477⟩
]

theorem screenB564600Block11072_11104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11072 screenB564600Boundary11104 screenB564600Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11072 screenB564600Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11104_11136 : List CellEndpoint := [
  ⟨3696956,3969434⟩,
  ⟨3696910,3969391⟩,
  ⟨3696863,3969348⟩,
  ⟨3696816,3969305⟩,
  ⟨3696770,3969262⟩,
  ⟨3696723,3969219⟩,
  ⟨3696676,3969176⟩,
  ⟨3696629,3969134⟩,
  ⟨3696583,3969091⟩,
  ⟨3696536,3969048⟩,
  ⟨3696489,3969005⟩,
  ⟨3696443,3968962⟩,
  ⟨3696396,3968919⟩,
  ⟨3696349,3968876⟩,
  ⟨3696302,3968833⟩,
  ⟨3696256,3968791⟩,
  ⟨3696209,3968748⟩,
  ⟨3696162,3968705⟩,
  ⟨3696116,3968662⟩,
  ⟨3696069,3968619⟩,
  ⟨3696022,3968576⟩,
  ⟨3695976,3968533⟩,
  ⟨3695929,3968491⟩,
  ⟨3695882,3968448⟩,
  ⟨3695836,3968405⟩,
  ⟨3695789,3968362⟩,
  ⟨3695742,3968319⟩,
  ⟨3695696,3968276⟩,
  ⟨3695649,3968234⟩,
  ⟨3695602,3968191⟩,
  ⟨3695556,3968148⟩,
  ⟨3695509,3968105⟩
]

theorem screenB564600Block11104_11136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11104 screenB564600Boundary11136 screenB564600Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11104 screenB564600Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11136_11168 : List CellEndpoint := [
  ⟨3695462,3968062⟩,
  ⟨3695416,3968019⟩,
  ⟨3695369,3967977⟩,
  ⟨3695323,3967934⟩,
  ⟨3695276,3967891⟩,
  ⟨3695229,3967848⟩,
  ⟨3695183,3967805⟩,
  ⟨3695136,3967763⟩,
  ⟨3695090,3967720⟩,
  ⟨3695043,3967677⟩,
  ⟨3694996,3967634⟩,
  ⟨3694950,3967592⟩,
  ⟨3694903,3967549⟩,
  ⟨3694857,3967506⟩,
  ⟨3694810,3967463⟩,
  ⟨3694763,3967420⟩,
  ⟨3694717,3967378⟩,
  ⟨3694670,3967335⟩,
  ⟨3694624,3967292⟩,
  ⟨3694577,3967249⟩,
  ⟨3694531,3967207⟩,
  ⟨3694484,3967164⟩,
  ⟨3694437,3967121⟩,
  ⟨3694391,3967079⟩,
  ⟨3694344,3967036⟩,
  ⟨3694298,3966993⟩,
  ⟨3694251,3966950⟩,
  ⟨3694205,3966908⟩,
  ⟨3694158,3966865⟩,
  ⟨3694112,3966822⟩,
  ⟨3694065,3966779⟩,
  ⟨3694019,3966737⟩
]

theorem screenB564600Block11136_11168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11136 screenB564600Boundary11168 screenB564600Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11136 screenB564600Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11168_11200 : List CellEndpoint := [
  ⟨3693972,3966694⟩,
  ⟨3693926,3966651⟩,
  ⟨3693879,3966609⟩,
  ⟨3693833,3966566⟩,
  ⟨3693786,3966523⟩,
  ⟨3693740,3966481⟩,
  ⟨3693693,3966438⟩,
  ⟨3693647,3966395⟩,
  ⟨3693600,3966353⟩,
  ⟨3693554,3966310⟩,
  ⟨3693507,3966267⟩,
  ⟨3693461,3966225⟩,
  ⟨3693414,3966182⟩,
  ⟨3693368,3966139⟩,
  ⟨3693321,3966097⟩,
  ⟨3693275,3966054⟩,
  ⟨3693228,3966011⟩,
  ⟨3693182,3965969⟩,
  ⟨3693135,3965926⟩,
  ⟨3693089,3965883⟩,
  ⟨3693042,3965841⟩,
  ⟨3692996,3965798⟩,
  ⟨3692949,3965755⟩,
  ⟨3692903,3965713⟩,
  ⟨3692857,3965670⟩,
  ⟨3692810,3965628⟩,
  ⟨3692764,3965585⟩,
  ⟨3692717,3965542⟩,
  ⟨3692671,3965500⟩,
  ⟨3692624,3965457⟩,
  ⟨3692578,3965415⟩,
  ⟨3692532,3965372⟩
]

theorem screenB564600Block11168_11200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11168 screenB564600Boundary11200 screenB564600Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11168 screenB564600Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11200_11232 : List CellEndpoint := [
  ⟨3692485,3965329⟩,
  ⟨3692439,3965287⟩,
  ⟨3692392,3965244⟩,
  ⟨3692346,3965202⟩,
  ⟨3692300,3965159⟩,
  ⟨3692253,3965116⟩,
  ⟨3692207,3965074⟩,
  ⟨3692160,3965031⟩,
  ⟨3692114,3964989⟩,
  ⟨3692068,3964946⟩,
  ⟨3692021,3964904⟩,
  ⟨3691975,3964861⟩,
  ⟨3691928,3964819⟩,
  ⟨3691882,3964776⟩,
  ⟨3691836,3964733⟩,
  ⟨3691789,3964691⟩,
  ⟨3691743,3964648⟩,
  ⟨3691697,3964606⟩,
  ⟨3691650,3964563⟩,
  ⟨3691604,3964521⟩,
  ⟨3691558,3964478⟩,
  ⟨3691511,3964436⟩,
  ⟨3691465,3964393⟩,
  ⟨3691419,3964351⟩,
  ⟨3691372,3964308⟩,
  ⟨3691326,3964266⟩,
  ⟨3691280,3964223⟩,
  ⟨3691233,3964181⟩,
  ⟨3691187,3964138⟩,
  ⟨3691141,3964096⟩,
  ⟨3691094,3964053⟩,
  ⟨3691048,3964011⟩
]

theorem screenB564600Block11200_11232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11200 screenB564600Boundary11232 screenB564600Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11200 screenB564600Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows11232_11264 : List CellEndpoint := [
  ⟨3691002,3963968⟩,
  ⟨3690955,3963926⟩,
  ⟨3690909,3963883⟩,
  ⟨3690863,3963841⟩,
  ⟨3690816,3963798⟩,
  ⟨3690770,3963756⟩,
  ⟨3690724,3963713⟩,
  ⟨3690677,3963671⟩,
  ⟨3690631,3963628⟩,
  ⟨3690585,3963586⟩,
  ⟨3690539,3963543⟩,
  ⟨3690492,3963501⟩,
  ⟨3690446,3963459⟩,
  ⟨3690400,3963416⟩,
  ⟨3690354,3963374⟩,
  ⟨3690307,3963331⟩,
  ⟨3690261,3963289⟩,
  ⟨3690215,3963246⟩,
  ⟨3690168,3963204⟩,
  ⟨3690122,3963162⟩,
  ⟨3690076,3963119⟩,
  ⟨3690030,3963077⟩,
  ⟨3689983,3963034⟩,
  ⟨3689937,3962992⟩,
  ⟨3689891,3962949⟩,
  ⟨3689845,3962907⟩,
  ⟨3689799,3962865⟩,
  ⟨3689752,3962822⟩,
  ⟨3689706,3962780⟩,
  ⟨3689660,3962738⟩,
  ⟨3689614,3962695⟩,
  ⟨3689567,3962653⟩
]

theorem screenB564600Block11232_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11232 screenB564600Boundary11264 screenB564600Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 11232 screenB564600Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows10240_10304 : List CellEndpoint := screenB564600Rows10240_10272++screenB564600Rows10272_10304
theorem screenB564600Block10240_10304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary10304 screenB564600Rows10240_10304 :=
  screenB564600Block10240_10272.append screenB564600Block10272_10304

def screenB564600Rows10304_10368 : List CellEndpoint := screenB564600Rows10304_10336++screenB564600Rows10336_10368
theorem screenB564600Block10304_10368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10304 screenB564600Boundary10368 screenB564600Rows10304_10368 :=
  screenB564600Block10304_10336.append screenB564600Block10336_10368

def screenB564600Rows10240_10368 : List CellEndpoint := screenB564600Rows10240_10304++screenB564600Rows10304_10368
theorem screenB564600Block10240_10368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary10368 screenB564600Rows10240_10368 :=
  screenB564600Block10240_10304.append screenB564600Block10304_10368

def screenB564600Rows10368_10432 : List CellEndpoint := screenB564600Rows10368_10400++screenB564600Rows10400_10432
theorem screenB564600Block10368_10432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10368 screenB564600Boundary10432 screenB564600Rows10368_10432 :=
  screenB564600Block10368_10400.append screenB564600Block10400_10432

def screenB564600Rows10432_10496 : List CellEndpoint := screenB564600Rows10432_10464++screenB564600Rows10464_10496
theorem screenB564600Block10432_10496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10432 screenB564600Boundary10496 screenB564600Rows10432_10496 :=
  screenB564600Block10432_10464.append screenB564600Block10464_10496

def screenB564600Rows10368_10496 : List CellEndpoint := screenB564600Rows10368_10432++screenB564600Rows10432_10496
theorem screenB564600Block10368_10496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10368 screenB564600Boundary10496 screenB564600Rows10368_10496 :=
  screenB564600Block10368_10432.append screenB564600Block10432_10496

def screenB564600Rows10240_10496 : List CellEndpoint := screenB564600Rows10240_10368++screenB564600Rows10368_10496
theorem screenB564600Block10240_10496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary10496 screenB564600Rows10240_10496 :=
  screenB564600Block10240_10368.append screenB564600Block10368_10496

def screenB564600Rows10496_10560 : List CellEndpoint := screenB564600Rows10496_10528++screenB564600Rows10528_10560
theorem screenB564600Block10496_10560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10496 screenB564600Boundary10560 screenB564600Rows10496_10560 :=
  screenB564600Block10496_10528.append screenB564600Block10528_10560

def screenB564600Rows10560_10624 : List CellEndpoint := screenB564600Rows10560_10592++screenB564600Rows10592_10624
theorem screenB564600Block10560_10624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10560 screenB564600Boundary10624 screenB564600Rows10560_10624 :=
  screenB564600Block10560_10592.append screenB564600Block10592_10624

def screenB564600Rows10496_10624 : List CellEndpoint := screenB564600Rows10496_10560++screenB564600Rows10560_10624
theorem screenB564600Block10496_10624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10496 screenB564600Boundary10624 screenB564600Rows10496_10624 :=
  screenB564600Block10496_10560.append screenB564600Block10560_10624

def screenB564600Rows10624_10688 : List CellEndpoint := screenB564600Rows10624_10656++screenB564600Rows10656_10688
theorem screenB564600Block10624_10688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10624 screenB564600Boundary10688 screenB564600Rows10624_10688 :=
  screenB564600Block10624_10656.append screenB564600Block10656_10688

def screenB564600Rows10688_10752 : List CellEndpoint := screenB564600Rows10688_10720++screenB564600Rows10720_10752
theorem screenB564600Block10688_10752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10688 screenB564600Boundary10752 screenB564600Rows10688_10752 :=
  screenB564600Block10688_10720.append screenB564600Block10720_10752

def screenB564600Rows10624_10752 : List CellEndpoint := screenB564600Rows10624_10688++screenB564600Rows10688_10752
theorem screenB564600Block10624_10752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10624 screenB564600Boundary10752 screenB564600Rows10624_10752 :=
  screenB564600Block10624_10688.append screenB564600Block10688_10752

def screenB564600Rows10496_10752 : List CellEndpoint := screenB564600Rows10496_10624++screenB564600Rows10624_10752
theorem screenB564600Block10496_10752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10496 screenB564600Boundary10752 screenB564600Rows10496_10752 :=
  screenB564600Block10496_10624.append screenB564600Block10624_10752

def screenB564600Rows10240_10752 : List CellEndpoint := screenB564600Rows10240_10496++screenB564600Rows10496_10752
theorem screenB564600Block10240_10752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary10752 screenB564600Rows10240_10752 :=
  screenB564600Block10240_10496.append screenB564600Block10496_10752

def screenB564600Rows10752_10816 : List CellEndpoint := screenB564600Rows10752_10784++screenB564600Rows10784_10816
theorem screenB564600Block10752_10816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10752 screenB564600Boundary10816 screenB564600Rows10752_10816 :=
  screenB564600Block10752_10784.append screenB564600Block10784_10816

def screenB564600Rows10816_10880 : List CellEndpoint := screenB564600Rows10816_10848++screenB564600Rows10848_10880
theorem screenB564600Block10816_10880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10816 screenB564600Boundary10880 screenB564600Rows10816_10880 :=
  screenB564600Block10816_10848.append screenB564600Block10848_10880

def screenB564600Rows10752_10880 : List CellEndpoint := screenB564600Rows10752_10816++screenB564600Rows10816_10880
theorem screenB564600Block10752_10880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10752 screenB564600Boundary10880 screenB564600Rows10752_10880 :=
  screenB564600Block10752_10816.append screenB564600Block10816_10880

def screenB564600Rows10880_10944 : List CellEndpoint := screenB564600Rows10880_10912++screenB564600Rows10912_10944
theorem screenB564600Block10880_10944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10880 screenB564600Boundary10944 screenB564600Rows10880_10944 :=
  screenB564600Block10880_10912.append screenB564600Block10912_10944

def screenB564600Rows10944_11008 : List CellEndpoint := screenB564600Rows10944_10976++screenB564600Rows10976_11008
theorem screenB564600Block10944_11008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10944 screenB564600Boundary11008 screenB564600Rows10944_11008 :=
  screenB564600Block10944_10976.append screenB564600Block10976_11008

def screenB564600Rows10880_11008 : List CellEndpoint := screenB564600Rows10880_10944++screenB564600Rows10944_11008
theorem screenB564600Block10880_11008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10880 screenB564600Boundary11008 screenB564600Rows10880_11008 :=
  screenB564600Block10880_10944.append screenB564600Block10944_11008

def screenB564600Rows10752_11008 : List CellEndpoint := screenB564600Rows10752_10880++screenB564600Rows10880_11008
theorem screenB564600Block10752_11008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10752 screenB564600Boundary11008 screenB564600Rows10752_11008 :=
  screenB564600Block10752_10880.append screenB564600Block10880_11008

def screenB564600Rows11008_11072 : List CellEndpoint := screenB564600Rows11008_11040++screenB564600Rows11040_11072
theorem screenB564600Block11008_11072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11008 screenB564600Boundary11072 screenB564600Rows11008_11072 :=
  screenB564600Block11008_11040.append screenB564600Block11040_11072

def screenB564600Rows11072_11136 : List CellEndpoint := screenB564600Rows11072_11104++screenB564600Rows11104_11136
theorem screenB564600Block11072_11136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11072 screenB564600Boundary11136 screenB564600Rows11072_11136 :=
  screenB564600Block11072_11104.append screenB564600Block11104_11136

def screenB564600Rows11008_11136 : List CellEndpoint := screenB564600Rows11008_11072++screenB564600Rows11072_11136
theorem screenB564600Block11008_11136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11008 screenB564600Boundary11136 screenB564600Rows11008_11136 :=
  screenB564600Block11008_11072.append screenB564600Block11072_11136

def screenB564600Rows11136_11200 : List CellEndpoint := screenB564600Rows11136_11168++screenB564600Rows11168_11200
theorem screenB564600Block11136_11200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11136 screenB564600Boundary11200 screenB564600Rows11136_11200 :=
  screenB564600Block11136_11168.append screenB564600Block11168_11200

def screenB564600Rows11200_11264 : List CellEndpoint := screenB564600Rows11200_11232++screenB564600Rows11232_11264
theorem screenB564600Block11200_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11200 screenB564600Boundary11264 screenB564600Rows11200_11264 :=
  screenB564600Block11200_11232.append screenB564600Block11232_11264

def screenB564600Rows11136_11264 : List CellEndpoint := screenB564600Rows11136_11200++screenB564600Rows11200_11264
theorem screenB564600Block11136_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11136 screenB564600Boundary11264 screenB564600Rows11136_11264 :=
  screenB564600Block11136_11200.append screenB564600Block11200_11264

def screenB564600Rows11008_11264 : List CellEndpoint := screenB564600Rows11008_11136++screenB564600Rows11136_11264
theorem screenB564600Block11008_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary11008 screenB564600Boundary11264 screenB564600Rows11008_11264 :=
  screenB564600Block11008_11136.append screenB564600Block11136_11264

def screenB564600Rows10752_11264 : List CellEndpoint := screenB564600Rows10752_11008++screenB564600Rows11008_11264
theorem screenB564600Block10752_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10752 screenB564600Boundary11264 screenB564600Rows10752_11264 :=
  screenB564600Block10752_11008.append screenB564600Block11008_11264

def screenB564600Rows10240_11264 : List CellEndpoint := screenB564600Rows10240_10752++screenB564600Rows10752_11264
theorem screenB564600Block10240_11264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary11264 screenB564600Rows10240_11264 :=
  screenB564600Block10240_10752.append screenB564600Block10752_11264

end V8.RealModel.ScreenGrid
