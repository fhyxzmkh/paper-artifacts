import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows14336_14368 : List CellEndpoint := [
  ⟨3549313,3835643⟩,
  ⟨3549274,3835608⟩,
  ⟨3549236,3835574⟩,
  ⟨3549198,3835540⟩,
  ⟨3549159,3835505⟩,
  ⟨3549121,3835471⟩,
  ⟨3549083,3835437⟩,
  ⟨3549044,3835403⟩,
  ⟨3549006,3835368⟩,
  ⟨3548968,3835334⟩,
  ⟨3548929,3835300⟩,
  ⟨3548891,3835266⟩,
  ⟨3548853,3835231⟩,
  ⟨3548814,3835197⟩,
  ⟨3548776,3835163⟩,
  ⟨3548738,3835129⟩,
  ⟨3548699,3835094⟩,
  ⟨3548661,3835060⟩,
  ⟨3548623,3835026⟩,
  ⟨3548584,3834992⟩,
  ⟨3548546,3834957⟩,
  ⟨3548508,3834923⟩,
  ⟨3548469,3834889⟩,
  ⟨3548431,3834855⟩,
  ⟨3548393,3834820⟩,
  ⟨3548354,3834786⟩,
  ⟨3548316,3834752⟩,
  ⟨3548278,3834718⟩,
  ⟨3548239,3834683⟩,
  ⟨3548201,3834649⟩,
  ⟨3548163,3834615⟩,
  ⟨3548125,3834581⟩
]

theorem screenB541500Block14336_14368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary14368 screenB541500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14336 screenB541500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14368_14400 : List CellEndpoint := [
  ⟨3548086,3834547⟩,
  ⟨3548048,3834512⟩,
  ⟨3548010,3834478⟩,
  ⟨3547971,3834444⟩,
  ⟨3547933,3834410⟩,
  ⟨3547895,3834376⟩,
  ⟨3547857,3834341⟩,
  ⟨3547818,3834307⟩,
  ⟨3547780,3834273⟩,
  ⟨3547742,3834239⟩,
  ⟨3547703,3834205⟩,
  ⟨3547665,3834170⟩,
  ⟨3547627,3834136⟩,
  ⟨3547589,3834102⟩,
  ⟨3547550,3834068⟩,
  ⟨3547512,3834034⟩,
  ⟨3547474,3833999⟩,
  ⟨3547436,3833965⟩,
  ⟨3547397,3833931⟩,
  ⟨3547359,3833897⟩,
  ⟨3547321,3833863⟩,
  ⟨3547283,3833828⟩,
  ⟨3547244,3833794⟩,
  ⟨3547206,3833760⟩,
  ⟨3547168,3833726⟩,
  ⟨3547130,3833692⟩,
  ⟨3547091,3833658⟩,
  ⟨3547053,3833623⟩,
  ⟨3547015,3833589⟩,
  ⟨3546977,3833555⟩,
  ⟨3546938,3833521⟩,
  ⟨3546900,3833487⟩
]

theorem screenB541500Block14368_14400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14368 screenB541500Boundary14400 screenB541500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14368 screenB541500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14400_14432 : List CellEndpoint := [
  ⟨3546862,3833453⟩,
  ⟨3546824,3833419⟩,
  ⟨3546785,3833384⟩,
  ⟨3546747,3833350⟩,
  ⟨3546709,3833316⟩,
  ⟨3546671,3833282⟩,
  ⟨3546632,3833248⟩,
  ⟨3546594,3833214⟩,
  ⟨3546556,3833180⟩,
  ⟨3546518,3833145⟩,
  ⟨3546480,3833111⟩,
  ⟨3546441,3833077⟩,
  ⟨3546403,3833043⟩,
  ⟨3546365,3833009⟩,
  ⟨3546327,3832975⟩,
  ⟨3546289,3832941⟩,
  ⟨3546250,3832907⟩,
  ⟨3546212,3832872⟩,
  ⟨3546174,3832838⟩,
  ⟨3546136,3832804⟩,
  ⟨3546098,3832770⟩,
  ⟨3546059,3832736⟩,
  ⟨3546021,3832702⟩,
  ⟨3545983,3832668⟩,
  ⟨3545945,3832634⟩,
  ⟨3545907,3832600⟩,
  ⟨3545868,3832566⟩,
  ⟨3545830,3832531⟩,
  ⟨3545792,3832497⟩,
  ⟨3545754,3832463⟩,
  ⟨3545716,3832429⟩,
  ⟨3545677,3832395⟩
]

theorem screenB541500Block14400_14432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14400 screenB541500Boundary14432 screenB541500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14400 screenB541500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14432_14464 : List CellEndpoint := [
  ⟨3545639,3832361⟩,
  ⟨3545601,3832327⟩,
  ⟨3545563,3832293⟩,
  ⟨3545525,3832259⟩,
  ⟨3545487,3832225⟩,
  ⟨3545449,3832191⟩,
  ⟨3545410,3832157⟩,
  ⟨3545372,3832122⟩,
  ⟨3545334,3832088⟩,
  ⟨3545296,3832054⟩,
  ⟨3545258,3832020⟩,
  ⟨3545220,3831986⟩,
  ⟨3545181,3831952⟩,
  ⟨3545143,3831918⟩,
  ⟨3545105,3831884⟩,
  ⟨3545067,3831850⟩,
  ⟨3545029,3831816⟩,
  ⟨3544991,3831782⟩,
  ⟨3544953,3831748⟩,
  ⟨3544914,3831714⟩,
  ⟨3544876,3831680⟩,
  ⟨3544838,3831646⟩,
  ⟨3544800,3831612⟩,
  ⟨3544762,3831578⟩,
  ⟨3544724,3831544⟩,
  ⟨3544686,3831510⟩,
  ⟨3544648,3831476⟩,
  ⟨3544610,3831442⟩,
  ⟨3544571,3831408⟩,
  ⟨3544533,3831373⟩,
  ⟨3544495,3831339⟩,
  ⟨3544457,3831305⟩
]

theorem screenB541500Block14432_14464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14432 screenB541500Boundary14464 screenB541500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14432 screenB541500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14464_14496 : List CellEndpoint := [
  ⟨3544419,3831271⟩,
  ⟨3544381,3831237⟩,
  ⟨3544343,3831203⟩,
  ⟨3544305,3831169⟩,
  ⟨3544267,3831135⟩,
  ⟨3544229,3831101⟩,
  ⟨3544190,3831067⟩,
  ⟨3544152,3831033⟩,
  ⟨3544114,3830999⟩,
  ⟨3544076,3830965⟩,
  ⟨3544038,3830931⟩,
  ⟨3544000,3830897⟩,
  ⟨3543962,3830863⟩,
  ⟨3543924,3830829⟩,
  ⟨3543886,3830795⟩,
  ⟨3543848,3830761⟩,
  ⟨3543810,3830727⟩,
  ⟨3543772,3830693⟩,
  ⟨3543734,3830659⟩,
  ⟨3543695,3830626⟩,
  ⟨3543657,3830592⟩,
  ⟨3543619,3830558⟩,
  ⟨3543581,3830524⟩,
  ⟨3543543,3830490⟩,
  ⟨3543505,3830456⟩,
  ⟨3543467,3830422⟩,
  ⟨3543429,3830388⟩,
  ⟨3543391,3830354⟩,
  ⟨3543353,3830320⟩,
  ⟨3543315,3830286⟩,
  ⟨3543277,3830252⟩,
  ⟨3543239,3830218⟩
]

theorem screenB541500Block14464_14496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14464 screenB541500Boundary14496 screenB541500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14464 screenB541500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14496_14528 : List CellEndpoint := [
  ⟨3543201,3830184⟩,
  ⟨3543163,3830150⟩,
  ⟨3543125,3830116⟩,
  ⟨3543087,3830082⟩,
  ⟨3543049,3830048⟩,
  ⟨3543011,3830014⟩,
  ⟨3542973,3829980⟩,
  ⟨3542935,3829946⟩,
  ⟨3542897,3829912⟩,
  ⟨3542859,3829879⟩,
  ⟨3542821,3829845⟩,
  ⟨3542783,3829811⟩,
  ⟨3542745,3829777⟩,
  ⟨3542707,3829743⟩,
  ⟨3542669,3829709⟩,
  ⟨3542631,3829675⟩,
  ⟨3542593,3829641⟩,
  ⟨3542555,3829607⟩,
  ⟨3542517,3829573⟩,
  ⟨3542479,3829539⟩,
  ⟨3542441,3829505⟩,
  ⟨3542403,3829472⟩,
  ⟨3542365,3829438⟩,
  ⟨3542327,3829404⟩,
  ⟨3542289,3829370⟩,
  ⟨3542251,3829336⟩,
  ⟨3542213,3829302⟩,
  ⟨3542175,3829268⟩,
  ⟨3542137,3829234⟩,
  ⟨3542099,3829200⟩,
  ⟨3542061,3829166⟩,
  ⟨3542023,3829133⟩
]

theorem screenB541500Block14496_14528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14496 screenB541500Boundary14528 screenB541500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14496 screenB541500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14528_14560 : List CellEndpoint := [
  ⟨3541985,3829099⟩,
  ⟨3541947,3829065⟩,
  ⟨3541909,3829031⟩,
  ⟨3541871,3828997⟩,
  ⟨3541833,3828963⟩,
  ⟨3541795,3828929⟩,
  ⟨3541757,3828895⟩,
  ⟨3541719,3828862⟩,
  ⟨3541681,3828828⟩,
  ⟨3541643,3828794⟩,
  ⟨3541605,3828760⟩,
  ⟨3541567,3828726⟩,
  ⟨3541529,3828692⟩,
  ⟨3541491,3828658⟩,
  ⟨3541454,3828625⟩,
  ⟨3541416,3828591⟩,
  ⟨3541378,3828557⟩,
  ⟨3541340,3828523⟩,
  ⟨3541302,3828489⟩,
  ⟨3541264,3828455⟩,
  ⟨3541226,3828421⟩,
  ⟨3541188,3828388⟩,
  ⟨3541150,3828354⟩,
  ⟨3541112,3828320⟩,
  ⟨3541074,3828286⟩,
  ⟨3541036,3828252⟩,
  ⟨3540998,3828218⟩,
  ⟨3540960,3828185⟩,
  ⟨3540923,3828151⟩,
  ⟨3540885,3828117⟩,
  ⟨3540847,3828083⟩,
  ⟨3540809,3828049⟩
]

theorem screenB541500Block14528_14560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14528 screenB541500Boundary14560 screenB541500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14528 screenB541500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14560_14592 : List CellEndpoint := [
  ⟨3540771,3828015⟩,
  ⟨3540733,3827982⟩,
  ⟨3540695,3827948⟩,
  ⟨3540657,3827914⟩,
  ⟨3540619,3827880⟩,
  ⟨3540581,3827846⟩,
  ⟨3540543,3827813⟩,
  ⟨3540506,3827779⟩,
  ⟨3540468,3827745⟩,
  ⟨3540430,3827711⟩,
  ⟨3540392,3827677⟩,
  ⟨3540354,3827644⟩,
  ⟨3540316,3827610⟩,
  ⟨3540278,3827576⟩,
  ⟨3540240,3827542⟩,
  ⟨3540202,3827508⟩,
  ⟨3540165,3827475⟩,
  ⟨3540127,3827441⟩,
  ⟨3540089,3827407⟩,
  ⟨3540051,3827373⟩,
  ⟨3540013,3827340⟩,
  ⟨3539975,3827306⟩,
  ⟨3539937,3827272⟩,
  ⟨3539899,3827238⟩,
  ⟨3539862,3827204⟩,
  ⟨3539824,3827171⟩,
  ⟨3539786,3827137⟩,
  ⟨3539748,3827103⟩,
  ⟨3539710,3827069⟩,
  ⟨3539672,3827036⟩,
  ⟨3539634,3827002⟩,
  ⟨3539597,3826968⟩
]

theorem screenB541500Block14560_14592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14560 screenB541500Boundary14592 screenB541500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14560 screenB541500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14592_14624 : List CellEndpoint := [
  ⟨3539559,3826934⟩,
  ⟨3539521,3826901⟩,
  ⟨3539483,3826867⟩,
  ⟨3539445,3826833⟩,
  ⟨3539407,3826799⟩,
  ⟨3539370,3826766⟩,
  ⟨3539332,3826732⟩,
  ⟨3539294,3826698⟩,
  ⟨3539256,3826664⟩,
  ⟨3539218,3826631⟩,
  ⟨3539180,3826597⟩,
  ⟨3539143,3826563⟩,
  ⟨3539105,3826530⟩,
  ⟨3539067,3826496⟩,
  ⟨3539029,3826462⟩,
  ⟨3538991,3826428⟩,
  ⟨3538954,3826395⟩,
  ⟨3538916,3826361⟩,
  ⟨3538878,3826327⟩,
  ⟨3538840,3826293⟩,
  ⟨3538802,3826260⟩,
  ⟨3538765,3826226⟩,
  ⟨3538727,3826192⟩,
  ⟨3538689,3826159⟩,
  ⟨3538651,3826125⟩,
  ⟨3538613,3826091⟩,
  ⟨3538576,3826058⟩,
  ⟨3538538,3826024⟩,
  ⟨3538500,3825990⟩,
  ⟨3538462,3825956⟩,
  ⟨3538424,3825923⟩,
  ⟨3538387,3825889⟩
]

theorem screenB541500Block14592_14624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14592 screenB541500Boundary14624 screenB541500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14592 screenB541500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14624_14656 : List CellEndpoint := [
  ⟨3538349,3825855⟩,
  ⟨3538311,3825822⟩,
  ⟨3538273,3825788⟩,
  ⟨3538236,3825754⟩,
  ⟨3538198,3825721⟩,
  ⟨3538160,3825687⟩,
  ⟨3538122,3825653⟩,
  ⟨3538085,3825620⟩,
  ⟨3538047,3825586⟩,
  ⟨3538009,3825552⟩,
  ⟨3537971,3825519⟩,
  ⟨3537933,3825485⟩,
  ⟨3537896,3825451⟩,
  ⟨3537858,3825418⟩,
  ⟨3537820,3825384⟩,
  ⟨3537782,3825350⟩,
  ⟨3537745,3825317⟩,
  ⟨3537707,3825283⟩,
  ⟨3537669,3825249⟩,
  ⟨3537632,3825216⟩,
  ⟨3537594,3825182⟩,
  ⟨3537556,3825148⟩,
  ⟨3537518,3825115⟩,
  ⟨3537481,3825081⟩,
  ⟨3537443,3825047⟩,
  ⟨3537405,3825014⟩,
  ⟨3537367,3824980⟩,
  ⟨3537330,3824947⟩,
  ⟨3537292,3824913⟩,
  ⟨3537254,3824879⟩,
  ⟨3537217,3824846⟩,
  ⟨3537179,3824812⟩
]

theorem screenB541500Block14624_14656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14624 screenB541500Boundary14656 screenB541500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14624 screenB541500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14656_14688 : List CellEndpoint := [
  ⟨3537141,3824778⟩,
  ⟨3537103,3824745⟩,
  ⟨3537066,3824711⟩,
  ⟨3537028,3824678⟩,
  ⟨3536990,3824644⟩,
  ⟨3536953,3824610⟩,
  ⟨3536915,3824577⟩,
  ⟨3536877,3824543⟩,
  ⟨3536839,3824510⟩,
  ⟨3536802,3824476⟩,
  ⟨3536764,3824442⟩,
  ⟨3536726,3824409⟩,
  ⟨3536689,3824375⟩,
  ⟨3536651,3824342⟩,
  ⟨3536613,3824308⟩,
  ⟨3536576,3824274⟩,
  ⟨3536538,3824241⟩,
  ⟨3536500,3824207⟩,
  ⟨3536463,3824174⟩,
  ⟨3536425,3824140⟩,
  ⟨3536387,3824106⟩,
  ⟨3536350,3824073⟩,
  ⟨3536312,3824039⟩,
  ⟨3536274,3824006⟩,
  ⟨3536237,3823972⟩,
  ⟨3536199,3823939⟩,
  ⟨3536161,3823905⟩,
  ⟨3536124,3823871⟩,
  ⟨3536086,3823838⟩,
  ⟨3536048,3823804⟩,
  ⟨3536011,3823771⟩,
  ⟨3535973,3823737⟩
]

theorem screenB541500Block14656_14688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14656 screenB541500Boundary14688 screenB541500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14656 screenB541500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14688_14720 : List CellEndpoint := [
  ⟨3535935,3823704⟩,
  ⟨3535898,3823670⟩,
  ⟨3535860,3823637⟩,
  ⟨3535823,3823603⟩,
  ⟨3535785,3823569⟩,
  ⟨3535747,3823536⟩,
  ⟨3535710,3823502⟩,
  ⟨3535672,3823469⟩,
  ⟨3535634,3823435⟩,
  ⟨3535597,3823402⟩,
  ⟨3535559,3823368⟩,
  ⟨3535521,3823335⟩,
  ⟨3535484,3823301⟩,
  ⟨3535446,3823268⟩,
  ⟨3535409,3823234⟩,
  ⟨3535371,3823201⟩,
  ⟨3535333,3823167⟩,
  ⟨3535296,3823133⟩,
  ⟨3535258,3823100⟩,
  ⟨3535221,3823066⟩,
  ⟨3535183,3823033⟩,
  ⟨3535145,3822999⟩,
  ⟨3535108,3822966⟩,
  ⟨3535070,3822932⟩,
  ⟨3535032,3822899⟩,
  ⟨3534995,3822865⟩,
  ⟨3534957,3822832⟩,
  ⟨3534920,3822798⟩,
  ⟨3534882,3822765⟩,
  ⟨3534844,3822731⟩,
  ⟨3534807,3822698⟩,
  ⟨3534769,3822664⟩
]

theorem screenB541500Block14688_14720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14688 screenB541500Boundary14720 screenB541500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14688 screenB541500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14720_14752 : List CellEndpoint := [
  ⟨3534732,3822631⟩,
  ⟨3534694,3822597⟩,
  ⟨3534657,3822564⟩,
  ⟨3534619,3822530⟩,
  ⟨3534581,3822497⟩,
  ⟨3534544,3822463⟩,
  ⟨3534506,3822430⟩,
  ⟨3534469,3822396⟩,
  ⟨3534431,3822363⟩,
  ⟨3534394,3822330⟩,
  ⟨3534356,3822296⟩,
  ⟨3534318,3822263⟩,
  ⟨3534281,3822229⟩,
  ⟨3534243,3822196⟩,
  ⟨3534206,3822162⟩,
  ⟨3534168,3822129⟩,
  ⟨3534131,3822095⟩,
  ⟨3534093,3822062⟩,
  ⟨3534055,3822028⟩,
  ⟨3534018,3821995⟩,
  ⟨3533980,3821961⟩,
  ⟨3533943,3821928⟩,
  ⟨3533905,3821895⟩,
  ⟨3533868,3821861⟩,
  ⟨3533830,3821828⟩,
  ⟨3533793,3821794⟩,
  ⟨3533755,3821761⟩,
  ⟨3533718,3821727⟩,
  ⟨3533680,3821694⟩,
  ⟨3533643,3821660⟩,
  ⟨3533605,3821627⟩,
  ⟨3533567,3821594⟩
]

theorem screenB541500Block14720_14752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14720 screenB541500Boundary14752 screenB541500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14720 screenB541500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14752_14784 : List CellEndpoint := [
  ⟨3533530,3821560⟩,
  ⟨3533492,3821527⟩,
  ⟨3533455,3821493⟩,
  ⟨3533417,3821460⟩,
  ⟨3533380,3821426⟩,
  ⟨3533342,3821393⟩,
  ⟨3533305,3821360⟩,
  ⟨3533267,3821326⟩,
  ⟨3533230,3821293⟩,
  ⟨3533192,3821259⟩,
  ⟨3533155,3821226⟩,
  ⟨3533117,3821193⟩,
  ⟨3533080,3821159⟩,
  ⟨3533042,3821126⟩,
  ⟨3533005,3821092⟩,
  ⟨3532967,3821059⟩,
  ⟨3532930,3821026⟩,
  ⟨3532892,3820992⟩,
  ⟨3532855,3820959⟩,
  ⟨3532817,3820925⟩,
  ⟨3532780,3820892⟩,
  ⟨3532742,3820859⟩,
  ⟨3532705,3820825⟩,
  ⟨3532667,3820792⟩,
  ⟨3532630,3820758⟩,
  ⟨3532592,3820725⟩,
  ⟨3532555,3820692⟩,
  ⟨3532517,3820658⟩,
  ⟨3532480,3820625⟩,
  ⟨3532443,3820592⟩,
  ⟨3532405,3820558⟩,
  ⟨3532368,3820525⟩
]

theorem screenB541500Block14752_14784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14752 screenB541500Boundary14784 screenB541500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14752 screenB541500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14784_14816 : List CellEndpoint := [
  ⟨3532330,3820491⟩,
  ⟨3532293,3820458⟩,
  ⟨3532255,3820425⟩,
  ⟨3532218,3820391⟩,
  ⟨3532180,3820358⟩,
  ⟨3532143,3820325⟩,
  ⟨3532105,3820291⟩,
  ⟨3532068,3820258⟩,
  ⟨3532031,3820225⟩,
  ⟨3531993,3820191⟩,
  ⟨3531956,3820158⟩,
  ⟨3531918,3820125⟩,
  ⟨3531881,3820091⟩,
  ⟨3531843,3820058⟩,
  ⟨3531806,3820025⟩,
  ⟨3531769,3819991⟩,
  ⟨3531731,3819958⟩,
  ⟨3531694,3819925⟩,
  ⟨3531656,3819891⟩,
  ⟨3531619,3819858⟩,
  ⟨3531581,3819825⟩,
  ⟨3531544,3819791⟩,
  ⟨3531507,3819758⟩,
  ⟨3531469,3819725⟩,
  ⟨3531432,3819691⟩,
  ⟨3531394,3819658⟩,
  ⟨3531357,3819625⟩,
  ⟨3531320,3819591⟩,
  ⟨3531282,3819558⟩,
  ⟨3531245,3819525⟩,
  ⟨3531207,3819491⟩,
  ⟨3531170,3819458⟩
]

theorem screenB541500Block14784_14816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14784 screenB541500Boundary14816 screenB541500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14784 screenB541500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14816_14848 : List CellEndpoint := [
  ⟨3531133,3819425⟩,
  ⟨3531095,3819392⟩,
  ⟨3531058,3819358⟩,
  ⟨3531020,3819325⟩,
  ⟨3530983,3819292⟩,
  ⟨3530946,3819258⟩,
  ⟨3530908,3819225⟩,
  ⟨3530871,3819192⟩,
  ⟨3530833,3819159⟩,
  ⟨3530796,3819125⟩,
  ⟨3530759,3819092⟩,
  ⟨3530721,3819059⟩,
  ⟨3530684,3819025⟩,
  ⟨3530647,3818992⟩,
  ⟨3530609,3818959⟩,
  ⟨3530572,3818926⟩,
  ⟨3530534,3818892⟩,
  ⟨3530497,3818859⟩,
  ⟨3530460,3818826⟩,
  ⟨3530422,3818793⟩,
  ⟨3530385,3818759⟩,
  ⟨3530348,3818726⟩,
  ⟨3530310,3818693⟩,
  ⟨3530273,3818660⟩,
  ⟨3530236,3818626⟩,
  ⟨3530198,3818593⟩,
  ⟨3530161,3818560⟩,
  ⟨3530124,3818527⟩,
  ⟨3530086,3818493⟩,
  ⟨3530049,3818460⟩,
  ⟨3530012,3818427⟩,
  ⟨3529974,3818394⟩
]

theorem screenB541500Block14816_14848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14816 screenB541500Boundary14848 screenB541500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14816 screenB541500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14848_14880 : List CellEndpoint := [
  ⟨3529937,3818360⟩,
  ⟨3529900,3818327⟩,
  ⟨3529862,3818294⟩,
  ⟨3529825,3818261⟩,
  ⟨3529788,3818227⟩,
  ⟨3529750,3818194⟩,
  ⟨3529713,3818161⟩,
  ⟨3529676,3818128⟩,
  ⟨3529638,3818094⟩,
  ⟨3529601,3818061⟩,
  ⟨3529564,3818028⟩,
  ⟨3529526,3817995⟩,
  ⟨3529489,3817962⟩,
  ⟨3529452,3817928⟩,
  ⟨3529414,3817895⟩,
  ⟨3529377,3817862⟩,
  ⟨3529340,3817829⟩,
  ⟨3529303,3817796⟩,
  ⟨3529265,3817762⟩,
  ⟨3529228,3817729⟩,
  ⟨3529191,3817696⟩,
  ⟨3529153,3817663⟩,
  ⟨3529116,3817630⟩,
  ⟨3529079,3817596⟩,
  ⟨3529042,3817563⟩,
  ⟨3529004,3817530⟩,
  ⟨3528967,3817497⟩,
  ⟨3528930,3817464⟩,
  ⟨3528892,3817430⟩,
  ⟨3528855,3817397⟩,
  ⟨3528818,3817364⟩,
  ⟨3528781,3817331⟩
]

theorem screenB541500Block14848_14880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14848 screenB541500Boundary14880 screenB541500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14848 screenB541500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14880_14912 : List CellEndpoint := [
  ⟨3528743,3817298⟩,
  ⟨3528706,3817265⟩,
  ⟨3528669,3817231⟩,
  ⟨3528631,3817198⟩,
  ⟨3528594,3817165⟩,
  ⟨3528557,3817132⟩,
  ⟨3528520,3817099⟩,
  ⟨3528482,3817066⟩,
  ⟨3528445,3817032⟩,
  ⟨3528408,3816999⟩,
  ⟨3528371,3816966⟩,
  ⟨3528333,3816933⟩,
  ⟨3528296,3816900⟩,
  ⟨3528259,3816867⟩,
  ⟨3528222,3816834⟩,
  ⟨3528184,3816800⟩,
  ⟨3528147,3816767⟩,
  ⟨3528110,3816734⟩,
  ⟨3528073,3816701⟩,
  ⟨3528035,3816668⟩,
  ⟨3527998,3816635⟩,
  ⟨3527961,3816602⟩,
  ⟨3527924,3816568⟩,
  ⟨3527886,3816535⟩,
  ⟨3527849,3816502⟩,
  ⟨3527812,3816469⟩,
  ⟨3527775,3816436⟩,
  ⟨3527738,3816403⟩,
  ⟨3527700,3816370⟩,
  ⟨3527663,3816337⟩,
  ⟨3527626,3816303⟩,
  ⟨3527589,3816270⟩
]

theorem screenB541500Block14880_14912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14880 screenB541500Boundary14912 screenB541500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14880 screenB541500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14912_14944 : List CellEndpoint := [
  ⟨3527552,3816237⟩,
  ⟨3527514,3816204⟩,
  ⟨3527477,3816171⟩,
  ⟨3527440,3816138⟩,
  ⟨3527403,3816105⟩,
  ⟨3527365,3816072⟩,
  ⟨3527328,3816039⟩,
  ⟨3527291,3816006⟩,
  ⟨3527254,3815972⟩,
  ⟨3527217,3815939⟩,
  ⟨3527180,3815906⟩,
  ⟨3527142,3815873⟩,
  ⟨3527105,3815840⟩,
  ⟨3527068,3815807⟩,
  ⟨3527031,3815774⟩,
  ⟨3526994,3815741⟩,
  ⟨3526956,3815708⟩,
  ⟨3526919,3815675⟩,
  ⟨3526882,3815642⟩,
  ⟨3526845,3815608⟩,
  ⟨3526808,3815575⟩,
  ⟨3526771,3815542⟩,
  ⟨3526733,3815509⟩,
  ⟨3526696,3815476⟩,
  ⟨3526659,3815443⟩,
  ⟨3526622,3815410⟩,
  ⟨3526585,3815377⟩,
  ⟨3526548,3815344⟩,
  ⟨3526510,3815311⟩,
  ⟨3526473,3815278⟩,
  ⟨3526436,3815245⟩,
  ⟨3526399,3815212⟩
]

theorem screenB541500Block14912_14944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14912 screenB541500Boundary14944 screenB541500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14912 screenB541500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14944_14976 : List CellEndpoint := [
  ⟨3526362,3815179⟩,
  ⟨3526325,3815146⟩,
  ⟨3526288,3815113⟩,
  ⟨3526250,3815080⟩,
  ⟨3526213,3815047⟩,
  ⟨3526176,3815013⟩,
  ⟨3526139,3814980⟩,
  ⟨3526102,3814947⟩,
  ⟨3526065,3814914⟩,
  ⟨3526028,3814881⟩,
  ⟨3525990,3814848⟩,
  ⟨3525953,3814815⟩,
  ⟨3525916,3814782⟩,
  ⟨3525879,3814749⟩,
  ⟨3525842,3814716⟩,
  ⟨3525805,3814683⟩,
  ⟨3525768,3814650⟩,
  ⟨3525731,3814617⟩,
  ⟨3525694,3814584⟩,
  ⟨3525656,3814551⟩,
  ⟨3525619,3814518⟩,
  ⟨3525582,3814485⟩,
  ⟨3525545,3814452⟩,
  ⟨3525508,3814419⟩,
  ⟨3525471,3814386⟩,
  ⟨3525434,3814353⟩,
  ⟨3525397,3814320⟩,
  ⟨3525360,3814287⟩,
  ⟨3525322,3814254⟩,
  ⟨3525285,3814221⟩,
  ⟨3525248,3814188⟩,
  ⟨3525211,3814155⟩
]

theorem screenB541500Block14944_14976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14944 screenB541500Boundary14976 screenB541500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14944 screenB541500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14976_15008 : List CellEndpoint := [
  ⟨3525174,3814122⟩,
  ⟨3525137,3814089⟩,
  ⟨3525100,3814056⟩,
  ⟨3525063,3814023⟩,
  ⟨3525026,3813990⟩,
  ⟨3524989,3813957⟩,
  ⟨3524952,3813924⟩,
  ⟨3524915,3813891⟩,
  ⟨3524877,3813858⟩,
  ⟨3524840,3813825⟩,
  ⟨3524803,3813792⟩,
  ⟨3524766,3813759⟩,
  ⟨3524729,3813727⟩,
  ⟨3524692,3813694⟩,
  ⟨3524655,3813661⟩,
  ⟨3524618,3813628⟩,
  ⟨3524581,3813595⟩,
  ⟨3524544,3813562⟩,
  ⟨3524507,3813529⟩,
  ⟨3524470,3813496⟩,
  ⟨3524433,3813463⟩,
  ⟨3524396,3813430⟩,
  ⟨3524359,3813397⟩,
  ⟨3524322,3813364⟩,
  ⟨3524285,3813331⟩,
  ⟨3524248,3813298⟩,
  ⟨3524211,3813265⟩,
  ⟨3524174,3813232⟩,
  ⟨3524136,3813199⟩,
  ⟨3524099,3813166⟩,
  ⟨3524062,3813134⟩,
  ⟨3524025,3813101⟩
]

theorem screenB541500Block14976_15008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14976 screenB541500Boundary15008 screenB541500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14976 screenB541500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15008_15040 : List CellEndpoint := [
  ⟨3523988,3813068⟩,
  ⟨3523951,3813035⟩,
  ⟨3523914,3813002⟩,
  ⟨3523877,3812969⟩,
  ⟨3523840,3812936⟩,
  ⟨3523803,3812903⟩,
  ⟨3523766,3812870⟩,
  ⟨3523729,3812837⟩,
  ⟨3523692,3812804⟩,
  ⟨3523655,3812771⟩,
  ⟨3523618,3812739⟩,
  ⟨3523581,3812706⟩,
  ⟨3523544,3812673⟩,
  ⟨3523507,3812640⟩,
  ⟨3523470,3812607⟩,
  ⟨3523433,3812574⟩,
  ⟨3523396,3812541⟩,
  ⟨3523359,3812508⟩,
  ⟨3523322,3812475⟩,
  ⟨3523285,3812442⟩,
  ⟨3523248,3812410⟩,
  ⟨3523211,3812377⟩,
  ⟨3523174,3812344⟩,
  ⟨3523137,3812311⟩,
  ⟨3523100,3812278⟩,
  ⟨3523063,3812245⟩,
  ⟨3523026,3812212⟩,
  ⟨3522989,3812179⟩,
  ⟨3522952,3812147⟩,
  ⟨3522915,3812114⟩,
  ⟨3522878,3812081⟩,
  ⟨3522841,3812048⟩
]

theorem screenB541500Block15008_15040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15008 screenB541500Boundary15040 screenB541500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15008 screenB541500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15040_15072 : List CellEndpoint := [
  ⟨3522805,3812015⟩,
  ⟨3522768,3811982⟩,
  ⟨3522731,3811949⟩,
  ⟨3522694,3811917⟩,
  ⟨3522657,3811884⟩,
  ⟨3522620,3811851⟩,
  ⟨3522583,3811818⟩,
  ⟨3522546,3811785⟩,
  ⟨3522509,3811752⟩,
  ⟨3522472,3811719⟩,
  ⟨3522435,3811687⟩,
  ⟨3522398,3811654⟩,
  ⟨3522361,3811621⟩,
  ⟨3522324,3811588⟩,
  ⟨3522287,3811555⟩,
  ⟨3522250,3811522⟩,
  ⟨3522213,3811490⟩,
  ⟨3522176,3811457⟩,
  ⟨3522139,3811424⟩,
  ⟨3522103,3811391⟩,
  ⟨3522066,3811358⟩,
  ⟨3522029,3811325⟩,
  ⟨3521992,3811293⟩,
  ⟨3521955,3811260⟩,
  ⟨3521918,3811227⟩,
  ⟨3521881,3811194⟩,
  ⟨3521844,3811161⟩,
  ⟨3521807,3811129⟩,
  ⟨3521770,3811096⟩,
  ⟨3521733,3811063⟩,
  ⟨3521696,3811030⟩,
  ⟨3521660,3810997⟩
]

theorem screenB541500Block15040_15072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15040 screenB541500Boundary15072 screenB541500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15040 screenB541500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15072_15104 : List CellEndpoint := [
  ⟨3521623,3810965⟩,
  ⟨3521586,3810932⟩,
  ⟨3521549,3810899⟩,
  ⟨3521512,3810866⟩,
  ⟨3521475,3810833⟩,
  ⟨3521438,3810801⟩,
  ⟨3521401,3810768⟩,
  ⟨3521364,3810735⟩,
  ⟨3521327,3810702⟩,
  ⟨3521291,3810669⟩,
  ⟨3521254,3810637⟩,
  ⟨3521217,3810604⟩,
  ⟨3521180,3810571⟩,
  ⟨3521143,3810538⟩,
  ⟨3521106,3810506⟩,
  ⟨3521069,3810473⟩,
  ⟨3521032,3810440⟩,
  ⟨3520996,3810407⟩,
  ⟨3520959,3810374⟩,
  ⟨3520922,3810342⟩,
  ⟨3520885,3810309⟩,
  ⟨3520848,3810276⟩,
  ⟨3520811,3810243⟩,
  ⟨3520774,3810211⟩,
  ⟨3520738,3810178⟩,
  ⟨3520701,3810145⟩,
  ⟨3520664,3810112⟩,
  ⟨3520627,3810080⟩,
  ⟨3520590,3810047⟩,
  ⟨3520553,3810014⟩,
  ⟨3520516,3809981⟩,
  ⟨3520480,3809949⟩
]

theorem screenB541500Block15072_15104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15072 screenB541500Boundary15104 screenB541500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15072 screenB541500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15104_15136 : List CellEndpoint := [
  ⟨3520443,3809916⟩,
  ⟨3520406,3809883⟩,
  ⟨3520369,3809851⟩,
  ⟨3520332,3809818⟩,
  ⟨3520295,3809785⟩,
  ⟨3520259,3809752⟩,
  ⟨3520222,3809720⟩,
  ⟨3520185,3809687⟩,
  ⟨3520148,3809654⟩,
  ⟨3520111,3809621⟩,
  ⟨3520074,3809589⟩,
  ⟨3520038,3809556⟩,
  ⟨3520001,3809523⟩,
  ⟨3519964,3809491⟩,
  ⟨3519927,3809458⟩,
  ⟨3519890,3809425⟩,
  ⟨3519853,3809392⟩,
  ⟨3519817,3809360⟩,
  ⟨3519780,3809327⟩,
  ⟨3519743,3809294⟩,
  ⟨3519706,3809262⟩,
  ⟨3519669,3809229⟩,
  ⟨3519633,3809196⟩,
  ⟨3519596,3809164⟩,
  ⟨3519559,3809131⟩,
  ⟨3519522,3809098⟩,
  ⟨3519485,3809065⟩,
  ⟨3519449,3809033⟩,
  ⟨3519412,3809000⟩,
  ⟨3519375,3808967⟩,
  ⟨3519338,3808935⟩,
  ⟨3519302,3808902⟩
]

theorem screenB541500Block15104_15136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15104 screenB541500Boundary15136 screenB541500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15104 screenB541500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15136_15168 : List CellEndpoint := [
  ⟨3519265,3808869⟩,
  ⟨3519228,3808837⟩,
  ⟨3519191,3808804⟩,
  ⟨3519154,3808771⟩,
  ⟨3519118,3808739⟩,
  ⟨3519081,3808706⟩,
  ⟨3519044,3808673⟩,
  ⟨3519007,3808641⟩,
  ⟨3518971,3808608⟩,
  ⟨3518934,3808575⟩,
  ⟨3518897,3808543⟩,
  ⟨3518860,3808510⟩,
  ⟨3518824,3808477⟩,
  ⟨3518787,3808445⟩,
  ⟨3518750,3808412⟩,
  ⟨3518713,3808379⟩,
  ⟨3518677,3808347⟩,
  ⟨3518640,3808314⟩,
  ⟨3518603,3808281⟩,
  ⟨3518566,3808249⟩,
  ⟨3518530,3808216⟩,
  ⟨3518493,3808184⟩,
  ⟨3518456,3808151⟩,
  ⟨3518419,3808118⟩,
  ⟨3518383,3808086⟩,
  ⟨3518346,3808053⟩,
  ⟨3518309,3808020⟩,
  ⟨3518272,3807988⟩,
  ⟨3518236,3807955⟩,
  ⟨3518199,3807923⟩,
  ⟨3518162,3807890⟩,
  ⟨3518125,3807857⟩
]

theorem screenB541500Block15136_15168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15136 screenB541500Boundary15168 screenB541500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15136 screenB541500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15168_15200 : List CellEndpoint := [
  ⟨3518089,3807825⟩,
  ⟨3518052,3807792⟩,
  ⟨3518015,3807759⟩,
  ⟨3517979,3807727⟩,
  ⟨3517942,3807694⟩,
  ⟨3517905,3807662⟩,
  ⟨3517868,3807629⟩,
  ⟨3517832,3807596⟩,
  ⟨3517795,3807564⟩,
  ⟨3517758,3807531⟩,
  ⟨3517722,3807499⟩,
  ⟨3517685,3807466⟩,
  ⟨3517648,3807433⟩,
  ⟨3517612,3807401⟩,
  ⟨3517575,3807368⟩,
  ⟨3517538,3807336⟩,
  ⟨3517501,3807303⟩,
  ⟨3517465,3807270⟩,
  ⟨3517428,3807238⟩,
  ⟨3517391,3807205⟩,
  ⟨3517355,3807173⟩,
  ⟨3517318,3807140⟩,
  ⟨3517281,3807108⟩,
  ⟨3517245,3807075⟩,
  ⟨3517208,3807042⟩,
  ⟨3517171,3807010⟩,
  ⟨3517135,3806977⟩,
  ⟨3517098,3806945⟩,
  ⟨3517061,3806912⟩,
  ⟨3517025,3806880⟩,
  ⟨3516988,3806847⟩,
  ⟨3516951,3806815⟩
]

theorem screenB541500Block15168_15200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15168 screenB541500Boundary15200 screenB541500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15168 screenB541500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15200_15232 : List CellEndpoint := [
  ⟨3516915,3806782⟩,
  ⟨3516878,3806749⟩,
  ⟨3516841,3806717⟩,
  ⟨3516805,3806684⟩,
  ⟨3516768,3806652⟩,
  ⟨3516731,3806619⟩,
  ⟨3516695,3806587⟩,
  ⟨3516658,3806554⟩,
  ⟨3516621,3806522⟩,
  ⟨3516585,3806489⟩,
  ⟨3516548,3806456⟩,
  ⟨3516511,3806424⟩,
  ⟨3516475,3806391⟩,
  ⟨3516438,3806359⟩,
  ⟨3516401,3806326⟩,
  ⟨3516365,3806294⟩,
  ⟨3516328,3806261⟩,
  ⟨3516292,3806229⟩,
  ⟨3516255,3806196⟩,
  ⟨3516218,3806164⟩,
  ⟨3516182,3806131⟩,
  ⟨3516145,3806099⟩,
  ⟨3516108,3806066⟩,
  ⟨3516072,3806034⟩,
  ⟨3516035,3806001⟩,
  ⟨3515999,3805969⟩,
  ⟨3515962,3805936⟩,
  ⟨3515925,3805904⟩,
  ⟨3515889,3805871⟩,
  ⟨3515852,3805839⟩,
  ⟨3515816,3805806⟩,
  ⟨3515779,3805774⟩
]

theorem screenB541500Block15200_15232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15200 screenB541500Boundary15232 screenB541500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15200 screenB541500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15232_15264 : List CellEndpoint := [
  ⟨3515742,3805741⟩,
  ⟨3515706,3805709⟩,
  ⟨3515669,3805676⟩,
  ⟨3515633,3805644⟩,
  ⟨3515596,3805611⟩,
  ⟨3515559,3805579⟩,
  ⟨3515523,3805546⟩,
  ⟨3515486,3805514⟩,
  ⟨3515450,3805481⟩,
  ⟨3515413,3805449⟩,
  ⟨3515376,3805416⟩,
  ⟨3515340,3805384⟩,
  ⟨3515303,3805351⟩,
  ⟨3515267,3805319⟩,
  ⟨3515230,3805286⟩,
  ⟨3515193,3805254⟩,
  ⟨3515157,3805221⟩,
  ⟨3515120,3805189⟩,
  ⟨3515084,3805157⟩,
  ⟨3515047,3805124⟩,
  ⟨3515011,3805092⟩,
  ⟨3514974,3805059⟩,
  ⟨3514937,3805027⟩,
  ⟨3514901,3804994⟩,
  ⟨3514864,3804962⟩,
  ⟨3514828,3804929⟩,
  ⟨3514791,3804897⟩,
  ⟨3514755,3804864⟩,
  ⟨3514718,3804832⟩,
  ⟨3514682,3804800⟩,
  ⟨3514645,3804767⟩,
  ⟨3514608,3804735⟩
]

theorem screenB541500Block15232_15264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15232 screenB541500Boundary15264 screenB541500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15232 screenB541500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15264_15296 : List CellEndpoint := [
  ⟨3514572,3804702⟩,
  ⟨3514535,3804670⟩,
  ⟨3514499,3804637⟩,
  ⟨3514462,3804605⟩,
  ⟨3514426,3804573⟩,
  ⟨3514389,3804540⟩,
  ⟨3514353,3804508⟩,
  ⟨3514316,3804475⟩,
  ⟨3514280,3804443⟩,
  ⟨3514243,3804410⟩,
  ⟨3514207,3804378⟩,
  ⟨3514170,3804346⟩,
  ⟨3514134,3804313⟩,
  ⟨3514097,3804281⟩,
  ⟨3514060,3804248⟩,
  ⟨3514024,3804216⟩,
  ⟨3513987,3804184⟩,
  ⟨3513951,3804151⟩,
  ⟨3513914,3804119⟩,
  ⟨3513878,3804086⟩,
  ⟨3513841,3804054⟩,
  ⟨3513805,3804022⟩,
  ⟨3513768,3803989⟩,
  ⟨3513732,3803957⟩,
  ⟨3513695,3803924⟩,
  ⟨3513659,3803892⟩,
  ⟨3513622,3803860⟩,
  ⟨3513586,3803827⟩,
  ⟨3513549,3803795⟩,
  ⟨3513513,3803762⟩,
  ⟨3513476,3803730⟩,
  ⟨3513440,3803698⟩
]

theorem screenB541500Block15264_15296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15264 screenB541500Boundary15296 screenB541500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15264 screenB541500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15296_15328 : List CellEndpoint := [
  ⟨3513404,3803665⟩,
  ⟨3513367,3803633⟩,
  ⟨3513331,3803601⟩,
  ⟨3513294,3803568⟩,
  ⟨3513258,3803536⟩,
  ⟨3513221,3803504⟩,
  ⟨3513185,3803471⟩,
  ⟨3513148,3803439⟩,
  ⟨3513112,3803406⟩,
  ⟨3513075,3803374⟩,
  ⟨3513039,3803342⟩,
  ⟨3513002,3803309⟩,
  ⟨3512966,3803277⟩,
  ⟨3512929,3803245⟩,
  ⟨3512893,3803212⟩,
  ⟨3512856,3803180⟩,
  ⟨3512820,3803148⟩,
  ⟨3512784,3803115⟩,
  ⟨3512747,3803083⟩,
  ⟨3512711,3803051⟩,
  ⟨3512674,3803018⟩,
  ⟨3512638,3802986⟩,
  ⟨3512601,3802954⟩,
  ⟨3512565,3802921⟩,
  ⟨3512528,3802889⟩,
  ⟨3512492,3802857⟩,
  ⟨3512456,3802824⟩,
  ⟨3512419,3802792⟩,
  ⟨3512383,3802760⟩,
  ⟨3512346,3802727⟩,
  ⟨3512310,3802695⟩,
  ⟨3512273,3802663⟩
]

theorem screenB541500Block15296_15328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15296 screenB541500Boundary15328 screenB541500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15296 screenB541500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15328_15360 : List CellEndpoint := [
  ⟨3512237,3802630⟩,
  ⟨3512201,3802598⟩,
  ⟨3512164,3802566⟩,
  ⟨3512128,3802533⟩,
  ⟨3512091,3802501⟩,
  ⟨3512055,3802469⟩,
  ⟨3512019,3802436⟩,
  ⟨3511982,3802404⟩,
  ⟨3511946,3802372⟩,
  ⟨3511909,3802340⟩,
  ⟨3511873,3802307⟩,
  ⟨3511837,3802275⟩,
  ⟨3511800,3802243⟩,
  ⟨3511764,3802210⟩,
  ⟨3511727,3802178⟩,
  ⟨3511691,3802146⟩,
  ⟨3511655,3802114⟩,
  ⟨3511618,3802081⟩,
  ⟨3511582,3802049⟩,
  ⟨3511545,3802017⟩,
  ⟨3511509,3801984⟩,
  ⟨3511473,3801952⟩,
  ⟨3511436,3801920⟩,
  ⟨3511400,3801888⟩,
  ⟨3511363,3801855⟩,
  ⟨3511327,3801823⟩,
  ⟨3511291,3801791⟩,
  ⟨3511254,3801759⟩,
  ⟨3511218,3801726⟩,
  ⟨3511182,3801694⟩,
  ⟨3511145,3801662⟩,
  ⟨3511109,3801629⟩
]

theorem screenB541500Block15328_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15328 screenB541500Boundary15360 screenB541500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15328 screenB541500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14336_14400 : List CellEndpoint := screenB541500Rows14336_14368++screenB541500Rows14368_14400
theorem screenB541500Block14336_14400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary14400 screenB541500Rows14336_14400 :=
  screenB541500Block14336_14368.append screenB541500Block14368_14400

def screenB541500Rows14400_14464 : List CellEndpoint := screenB541500Rows14400_14432++screenB541500Rows14432_14464
theorem screenB541500Block14400_14464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14400 screenB541500Boundary14464 screenB541500Rows14400_14464 :=
  screenB541500Block14400_14432.append screenB541500Block14432_14464

def screenB541500Rows14336_14464 : List CellEndpoint := screenB541500Rows14336_14400++screenB541500Rows14400_14464
theorem screenB541500Block14336_14464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary14464 screenB541500Rows14336_14464 :=
  screenB541500Block14336_14400.append screenB541500Block14400_14464

def screenB541500Rows14464_14528 : List CellEndpoint := screenB541500Rows14464_14496++screenB541500Rows14496_14528
theorem screenB541500Block14464_14528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14464 screenB541500Boundary14528 screenB541500Rows14464_14528 :=
  screenB541500Block14464_14496.append screenB541500Block14496_14528

def screenB541500Rows14528_14592 : List CellEndpoint := screenB541500Rows14528_14560++screenB541500Rows14560_14592
theorem screenB541500Block14528_14592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14528 screenB541500Boundary14592 screenB541500Rows14528_14592 :=
  screenB541500Block14528_14560.append screenB541500Block14560_14592

def screenB541500Rows14464_14592 : List CellEndpoint := screenB541500Rows14464_14528++screenB541500Rows14528_14592
theorem screenB541500Block14464_14592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14464 screenB541500Boundary14592 screenB541500Rows14464_14592 :=
  screenB541500Block14464_14528.append screenB541500Block14528_14592

def screenB541500Rows14336_14592 : List CellEndpoint := screenB541500Rows14336_14464++screenB541500Rows14464_14592
theorem screenB541500Block14336_14592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary14592 screenB541500Rows14336_14592 :=
  screenB541500Block14336_14464.append screenB541500Block14464_14592

def screenB541500Rows14592_14656 : List CellEndpoint := screenB541500Rows14592_14624++screenB541500Rows14624_14656
theorem screenB541500Block14592_14656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14592 screenB541500Boundary14656 screenB541500Rows14592_14656 :=
  screenB541500Block14592_14624.append screenB541500Block14624_14656

def screenB541500Rows14656_14720 : List CellEndpoint := screenB541500Rows14656_14688++screenB541500Rows14688_14720
theorem screenB541500Block14656_14720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14656 screenB541500Boundary14720 screenB541500Rows14656_14720 :=
  screenB541500Block14656_14688.append screenB541500Block14688_14720

def screenB541500Rows14592_14720 : List CellEndpoint := screenB541500Rows14592_14656++screenB541500Rows14656_14720
theorem screenB541500Block14592_14720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14592 screenB541500Boundary14720 screenB541500Rows14592_14720 :=
  screenB541500Block14592_14656.append screenB541500Block14656_14720

def screenB541500Rows14720_14784 : List CellEndpoint := screenB541500Rows14720_14752++screenB541500Rows14752_14784
theorem screenB541500Block14720_14784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14720 screenB541500Boundary14784 screenB541500Rows14720_14784 :=
  screenB541500Block14720_14752.append screenB541500Block14752_14784

def screenB541500Rows14784_14848 : List CellEndpoint := screenB541500Rows14784_14816++screenB541500Rows14816_14848
theorem screenB541500Block14784_14848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14784 screenB541500Boundary14848 screenB541500Rows14784_14848 :=
  screenB541500Block14784_14816.append screenB541500Block14816_14848

def screenB541500Rows14720_14848 : List CellEndpoint := screenB541500Rows14720_14784++screenB541500Rows14784_14848
theorem screenB541500Block14720_14848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14720 screenB541500Boundary14848 screenB541500Rows14720_14848 :=
  screenB541500Block14720_14784.append screenB541500Block14784_14848

def screenB541500Rows14592_14848 : List CellEndpoint := screenB541500Rows14592_14720++screenB541500Rows14720_14848
theorem screenB541500Block14592_14848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14592 screenB541500Boundary14848 screenB541500Rows14592_14848 :=
  screenB541500Block14592_14720.append screenB541500Block14720_14848

def screenB541500Rows14336_14848 : List CellEndpoint := screenB541500Rows14336_14592++screenB541500Rows14592_14848
theorem screenB541500Block14336_14848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary14848 screenB541500Rows14336_14848 :=
  screenB541500Block14336_14592.append screenB541500Block14592_14848

def screenB541500Rows14848_14912 : List CellEndpoint := screenB541500Rows14848_14880++screenB541500Rows14880_14912
theorem screenB541500Block14848_14912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14848 screenB541500Boundary14912 screenB541500Rows14848_14912 :=
  screenB541500Block14848_14880.append screenB541500Block14880_14912

def screenB541500Rows14912_14976 : List CellEndpoint := screenB541500Rows14912_14944++screenB541500Rows14944_14976
theorem screenB541500Block14912_14976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14912 screenB541500Boundary14976 screenB541500Rows14912_14976 :=
  screenB541500Block14912_14944.append screenB541500Block14944_14976

def screenB541500Rows14848_14976 : List CellEndpoint := screenB541500Rows14848_14912++screenB541500Rows14912_14976
theorem screenB541500Block14848_14976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14848 screenB541500Boundary14976 screenB541500Rows14848_14976 :=
  screenB541500Block14848_14912.append screenB541500Block14912_14976

def screenB541500Rows14976_15040 : List CellEndpoint := screenB541500Rows14976_15008++screenB541500Rows15008_15040
theorem screenB541500Block14976_15040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14976 screenB541500Boundary15040 screenB541500Rows14976_15040 :=
  screenB541500Block14976_15008.append screenB541500Block15008_15040

def screenB541500Rows15040_15104 : List CellEndpoint := screenB541500Rows15040_15072++screenB541500Rows15072_15104
theorem screenB541500Block15040_15104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15040 screenB541500Boundary15104 screenB541500Rows15040_15104 :=
  screenB541500Block15040_15072.append screenB541500Block15072_15104

def screenB541500Rows14976_15104 : List CellEndpoint := screenB541500Rows14976_15040++screenB541500Rows15040_15104
theorem screenB541500Block14976_15104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14976 screenB541500Boundary15104 screenB541500Rows14976_15104 :=
  screenB541500Block14976_15040.append screenB541500Block15040_15104

def screenB541500Rows14848_15104 : List CellEndpoint := screenB541500Rows14848_14976++screenB541500Rows14976_15104
theorem screenB541500Block14848_15104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14848 screenB541500Boundary15104 screenB541500Rows14848_15104 :=
  screenB541500Block14848_14976.append screenB541500Block14976_15104

def screenB541500Rows15104_15168 : List CellEndpoint := screenB541500Rows15104_15136++screenB541500Rows15136_15168
theorem screenB541500Block15104_15168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15104 screenB541500Boundary15168 screenB541500Rows15104_15168 :=
  screenB541500Block15104_15136.append screenB541500Block15136_15168

def screenB541500Rows15168_15232 : List CellEndpoint := screenB541500Rows15168_15200++screenB541500Rows15200_15232
theorem screenB541500Block15168_15232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15168 screenB541500Boundary15232 screenB541500Rows15168_15232 :=
  screenB541500Block15168_15200.append screenB541500Block15200_15232

def screenB541500Rows15104_15232 : List CellEndpoint := screenB541500Rows15104_15168++screenB541500Rows15168_15232
theorem screenB541500Block15104_15232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15104 screenB541500Boundary15232 screenB541500Rows15104_15232 :=
  screenB541500Block15104_15168.append screenB541500Block15168_15232

def screenB541500Rows15232_15296 : List CellEndpoint := screenB541500Rows15232_15264++screenB541500Rows15264_15296
theorem screenB541500Block15232_15296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15232 screenB541500Boundary15296 screenB541500Rows15232_15296 :=
  screenB541500Block15232_15264.append screenB541500Block15264_15296

def screenB541500Rows15296_15360 : List CellEndpoint := screenB541500Rows15296_15328++screenB541500Rows15328_15360
theorem screenB541500Block15296_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15296 screenB541500Boundary15360 screenB541500Rows15296_15360 :=
  screenB541500Block15296_15328.append screenB541500Block15328_15360

def screenB541500Rows15232_15360 : List CellEndpoint := screenB541500Rows15232_15296++screenB541500Rows15296_15360
theorem screenB541500Block15232_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15232 screenB541500Boundary15360 screenB541500Rows15232_15360 :=
  screenB541500Block15232_15296.append screenB541500Block15296_15360

def screenB541500Rows15104_15360 : List CellEndpoint := screenB541500Rows15104_15232++screenB541500Rows15232_15360
theorem screenB541500Block15104_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15104 screenB541500Boundary15360 screenB541500Rows15104_15360 :=
  screenB541500Block15104_15232.append screenB541500Block15232_15360

def screenB541500Rows14848_15360 : List CellEndpoint := screenB541500Rows14848_15104++screenB541500Rows15104_15360
theorem screenB541500Block14848_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14848 screenB541500Boundary15360 screenB541500Rows14848_15360 :=
  screenB541500Block14848_15104.append screenB541500Block15104_15360

def screenB541500Rows14336_15360 : List CellEndpoint := screenB541500Rows14336_14848++screenB541500Rows14848_15360
theorem screenB541500Block14336_15360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary15360 screenB541500Rows14336_15360 :=
  screenB541500Block14336_14848.append screenB541500Block14848_15360

end V8.RealModel.ScreenGrid
