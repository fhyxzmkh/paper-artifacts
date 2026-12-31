import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows14336_14368 : List CellEndpoint := [
  ⟨3560836,3845951⟩,
  ⟨3560797,3845916⟩,
  ⟨3560759,3845882⟩,
  ⟨3560721,3845848⟩,
  ⟨3560683,3845814⟩,
  ⟨3560645,3845780⟩,
  ⟨3560607,3845745⟩,
  ⟨3560568,3845711⟩,
  ⟨3560530,3845677⟩,
  ⟨3560492,3845643⟩,
  ⟨3560454,3845609⟩,
  ⟨3560416,3845574⟩,
  ⟨3560378,3845540⟩,
  ⟨3560339,3845506⟩,
  ⟨3560301,3845472⟩,
  ⟨3560263,3845438⟩,
  ⟨3560225,3845404⟩,
  ⟨3560187,3845369⟩,
  ⟨3560149,3845335⟩,
  ⟨3560111,3845301⟩,
  ⟨3560072,3845267⟩,
  ⟨3560034,3845233⟩,
  ⟨3559996,3845199⟩,
  ⟨3559958,3845164⟩,
  ⟨3559920,3845130⟩,
  ⟨3559882,3845096⟩,
  ⟨3559844,3845062⟩,
  ⟨3559805,3845028⟩,
  ⟨3559767,3844994⟩,
  ⟨3559729,3844960⟩,
  ⟨3559691,3844925⟩,
  ⟨3559653,3844891⟩
]

theorem screenB564600Block14336_14368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary14368 screenB564600Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14336 screenB564600Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14368_14400 : List CellEndpoint := [
  ⟨3559615,3844857⟩,
  ⟨3559577,3844823⟩,
  ⟨3559539,3844789⟩,
  ⟨3559500,3844755⟩,
  ⟨3559462,3844721⟩,
  ⟨3559424,3844686⟩,
  ⟨3559386,3844652⟩,
  ⟨3559348,3844618⟩,
  ⟨3559310,3844584⟩,
  ⟨3559272,3844550⟩,
  ⟨3559234,3844516⟩,
  ⟨3559196,3844482⟩,
  ⟨3559157,3844448⟩,
  ⟨3559119,3844414⟩,
  ⟨3559081,3844379⟩,
  ⟨3559043,3844345⟩,
  ⟨3559005,3844311⟩,
  ⟨3558967,3844277⟩,
  ⟨3558929,3844243⟩,
  ⟨3558891,3844209⟩,
  ⟨3558853,3844175⟩,
  ⟨3558815,3844141⟩,
  ⟨3558777,3844107⟩,
  ⟨3558738,3844073⟩,
  ⟨3558700,3844038⟩,
  ⟨3558662,3844004⟩,
  ⟨3558624,3843970⟩,
  ⟨3558586,3843936⟩,
  ⟨3558548,3843902⟩,
  ⟨3558510,3843868⟩,
  ⟨3558472,3843834⟩,
  ⟨3558434,3843800⟩
]

theorem screenB564600Block14368_14400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14368 screenB564600Boundary14400 screenB564600Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14368 screenB564600Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14400_14432 : List CellEndpoint := [
  ⟨3558396,3843766⟩,
  ⟨3558358,3843732⟩,
  ⟨3558320,3843698⟩,
  ⟨3558282,3843664⟩,
  ⟨3558244,3843630⟩,
  ⟨3558206,3843596⟩,
  ⟨3558168,3843562⟩,
  ⟨3558130,3843527⟩,
  ⟨3558091,3843493⟩,
  ⟨3558053,3843459⟩,
  ⟨3558015,3843425⟩,
  ⟨3557977,3843391⟩,
  ⟨3557939,3843357⟩,
  ⟨3557901,3843323⟩,
  ⟨3557863,3843289⟩,
  ⟨3557825,3843255⟩,
  ⟨3557787,3843221⟩,
  ⟨3557749,3843187⟩,
  ⟨3557711,3843153⟩,
  ⟨3557673,3843119⟩,
  ⟨3557635,3843085⟩,
  ⟨3557597,3843051⟩,
  ⟨3557559,3843017⟩,
  ⟨3557521,3842983⟩,
  ⟨3557483,3842949⟩,
  ⟨3557445,3842915⟩,
  ⟨3557407,3842881⟩,
  ⟨3557369,3842847⟩,
  ⟨3557331,3842813⟩,
  ⟨3557293,3842779⟩,
  ⟨3557255,3842745⟩,
  ⟨3557217,3842711⟩
]

theorem screenB564600Block14400_14432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14400 screenB564600Boundary14432 screenB564600Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14400 screenB564600Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14432_14464 : List CellEndpoint := [
  ⟨3557179,3842677⟩,
  ⟨3557141,3842643⟩,
  ⟨3557103,3842609⟩,
  ⟨3557065,3842575⟩,
  ⟨3557027,3842541⟩,
  ⟨3556989,3842507⟩,
  ⟨3556951,3842473⟩,
  ⟨3556913,3842439⟩,
  ⟨3556875,3842405⟩,
  ⟨3556837,3842371⟩,
  ⟨3556799,3842337⟩,
  ⟨3556761,3842303⟩,
  ⟨3556723,3842269⟩,
  ⟨3556685,3842235⟩,
  ⟨3556648,3842201⟩,
  ⟨3556610,3842167⟩,
  ⟨3556572,3842133⟩,
  ⟨3556534,3842099⟩,
  ⟨3556496,3842065⟩,
  ⟨3556458,3842031⟩,
  ⟨3556420,3841997⟩,
  ⟨3556382,3841963⟩,
  ⟨3556344,3841929⟩,
  ⟨3556306,3841895⟩,
  ⟨3556268,3841861⟩,
  ⟨3556230,3841827⟩,
  ⟨3556192,3841793⟩,
  ⟨3556154,3841760⟩,
  ⟨3556116,3841726⟩,
  ⟨3556078,3841692⟩,
  ⟨3556040,3841658⟩,
  ⟨3556002,3841624⟩
]

theorem screenB564600Block14432_14464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14432 screenB564600Boundary14464 screenB564600Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14432 screenB564600Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14464_14496 : List CellEndpoint := [
  ⟨3555965,3841590⟩,
  ⟨3555927,3841556⟩,
  ⟨3555889,3841522⟩,
  ⟨3555851,3841488⟩,
  ⟨3555813,3841454⟩,
  ⟨3555775,3841420⟩,
  ⟨3555737,3841386⟩,
  ⟨3555699,3841352⟩,
  ⟨3555661,3841318⟩,
  ⟨3555623,3841285⟩,
  ⟨3555585,3841251⟩,
  ⟨3555547,3841217⟩,
  ⟨3555510,3841183⟩,
  ⟨3555472,3841149⟩,
  ⟨3555434,3841115⟩,
  ⟨3555396,3841081⟩,
  ⟨3555358,3841047⟩,
  ⟨3555320,3841013⟩,
  ⟨3555282,3840979⟩,
  ⟨3555244,3840945⟩,
  ⟨3555206,3840912⟩,
  ⟨3555169,3840878⟩,
  ⟨3555131,3840844⟩,
  ⟨3555093,3840810⟩,
  ⟨3555055,3840776⟩,
  ⟨3555017,3840742⟩,
  ⟨3554979,3840708⟩,
  ⟨3554941,3840674⟩,
  ⟨3554903,3840641⟩,
  ⟨3554866,3840607⟩,
  ⟨3554828,3840573⟩,
  ⟨3554790,3840539⟩
]

theorem screenB564600Block14464_14496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14464 screenB564600Boundary14496 screenB564600Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14464 screenB564600Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14496_14528 : List CellEndpoint := [
  ⟨3554752,3840505⟩,
  ⟨3554714,3840471⟩,
  ⟨3554676,3840437⟩,
  ⟨3554638,3840403⟩,
  ⟨3554601,3840370⟩,
  ⟨3554563,3840336⟩,
  ⟨3554525,3840302⟩,
  ⟨3554487,3840268⟩,
  ⟨3554449,3840234⟩,
  ⟨3554411,3840200⟩,
  ⟨3554373,3840166⟩,
  ⟨3554336,3840133⟩,
  ⟨3554298,3840099⟩,
  ⟨3554260,3840065⟩,
  ⟨3554222,3840031⟩,
  ⟨3554184,3839997⟩,
  ⟨3554147,3839963⟩,
  ⟨3554109,3839930⟩,
  ⟨3554071,3839896⟩,
  ⟨3554033,3839862⟩,
  ⟨3553995,3839828⟩,
  ⟨3553957,3839794⟩,
  ⟨3553920,3839760⟩,
  ⟨3553882,3839727⟩,
  ⟨3553844,3839693⟩,
  ⟨3553806,3839659⟩,
  ⟨3553768,3839625⟩,
  ⟨3553731,3839591⟩,
  ⟨3553693,3839558⟩,
  ⟨3553655,3839524⟩,
  ⟨3553617,3839490⟩,
  ⟨3553579,3839456⟩
]

theorem screenB564600Block14496_14528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14496 screenB564600Boundary14528 screenB564600Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14496 screenB564600Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14528_14560 : List CellEndpoint := [
  ⟨3553542,3839422⟩,
  ⟨3553504,3839389⟩,
  ⟨3553466,3839355⟩,
  ⟨3553428,3839321⟩,
  ⟨3553390,3839287⟩,
  ⟨3553353,3839253⟩,
  ⟨3553315,3839220⟩,
  ⟨3553277,3839186⟩,
  ⟨3553239,3839152⟩,
  ⟨3553202,3839118⟩,
  ⟨3553164,3839084⟩,
  ⟨3553126,3839051⟩,
  ⟨3553088,3839017⟩,
  ⟨3553050,3838983⟩,
  ⟨3553013,3838949⟩,
  ⟨3552975,3838916⟩,
  ⟨3552937,3838882⟩,
  ⟨3552899,3838848⟩,
  ⟨3552862,3838814⟩,
  ⟨3552824,3838780⟩,
  ⟨3552786,3838747⟩,
  ⟨3552748,3838713⟩,
  ⟨3552711,3838679⟩,
  ⟨3552673,3838645⟩,
  ⟨3552635,3838612⟩,
  ⟨3552597,3838578⟩,
  ⟨3552560,3838544⟩,
  ⟨3552522,3838510⟩,
  ⟨3552484,3838477⟩,
  ⟨3552446,3838443⟩,
  ⟨3552409,3838409⟩,
  ⟨3552371,3838375⟩
]

theorem screenB564600Block14528_14560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14528 screenB564600Boundary14560 screenB564600Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14528 screenB564600Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14560_14592 : List CellEndpoint := [
  ⟨3552333,3838342⟩,
  ⟨3552296,3838308⟩,
  ⟨3552258,3838274⟩,
  ⟨3552220,3838241⟩,
  ⟨3552182,3838207⟩,
  ⟨3552145,3838173⟩,
  ⟨3552107,3838139⟩,
  ⟨3552069,3838106⟩,
  ⟨3552031,3838072⟩,
  ⟨3551994,3838038⟩,
  ⟨3551956,3838004⟩,
  ⟨3551918,3837971⟩,
  ⟨3551881,3837937⟩,
  ⟨3551843,3837903⟩,
  ⟨3551805,3837870⟩,
  ⟨3551768,3837836⟩,
  ⟨3551730,3837802⟩,
  ⟨3551692,3837769⟩,
  ⟨3551654,3837735⟩,
  ⟨3551617,3837701⟩,
  ⟨3551579,3837667⟩,
  ⟨3551541,3837634⟩,
  ⟨3551504,3837600⟩,
  ⟨3551466,3837566⟩,
  ⟨3551428,3837533⟩,
  ⟨3551391,3837499⟩,
  ⟨3551353,3837465⟩,
  ⟨3551315,3837432⟩,
  ⟨3551278,3837398⟩,
  ⟨3551240,3837364⟩,
  ⟨3551202,3837331⟩,
  ⟨3551165,3837297⟩
]

theorem screenB564600Block14560_14592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14560 screenB564600Boundary14592 screenB564600Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14560 screenB564600Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14592_14624 : List CellEndpoint := [
  ⟨3551127,3837263⟩,
  ⟨3551089,3837230⟩,
  ⟨3551052,3837196⟩,
  ⟨3551014,3837162⟩,
  ⟨3550976,3837129⟩,
  ⟨3550939,3837095⟩,
  ⟨3550901,3837061⟩,
  ⟨3550863,3837028⟩,
  ⟨3550826,3836994⟩,
  ⟨3550788,3836960⟩,
  ⟨3550750,3836927⟩,
  ⟨3550713,3836893⟩,
  ⟨3550675,3836859⟩,
  ⟨3550637,3836826⟩,
  ⟨3550600,3836792⟩,
  ⟨3550562,3836758⟩,
  ⟨3550525,3836725⟩,
  ⟨3550487,3836691⟩,
  ⟨3550449,3836658⟩,
  ⟨3550412,3836624⟩,
  ⟨3550374,3836590⟩,
  ⟨3550336,3836557⟩,
  ⟨3550299,3836523⟩,
  ⟨3550261,3836489⟩,
  ⟨3550223,3836456⟩,
  ⟨3550186,3836422⟩,
  ⟨3550148,3836389⟩,
  ⟨3550111,3836355⟩,
  ⟨3550073,3836321⟩,
  ⟨3550035,3836288⟩,
  ⟨3549998,3836254⟩,
  ⟨3549960,3836220⟩
]

theorem screenB564600Block14592_14624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14592 screenB564600Boundary14624 screenB564600Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14592 screenB564600Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14624_14656 : List CellEndpoint := [
  ⟨3549923,3836187⟩,
  ⟨3549885,3836153⟩,
  ⟨3549847,3836120⟩,
  ⟨3549810,3836086⟩,
  ⟨3549772,3836052⟩,
  ⟨3549735,3836019⟩,
  ⟨3549697,3835985⟩,
  ⟨3549659,3835952⟩,
  ⟨3549622,3835918⟩,
  ⟨3549584,3835884⟩,
  ⟨3549547,3835851⟩,
  ⟨3549509,3835817⟩,
  ⟨3549472,3835784⟩,
  ⟨3549434,3835750⟩,
  ⟨3549396,3835717⟩,
  ⟨3549359,3835683⟩,
  ⟨3549321,3835649⟩,
  ⟨3549284,3835616⟩,
  ⟨3549246,3835582⟩,
  ⟨3549209,3835549⟩,
  ⟨3549171,3835515⟩,
  ⟨3549133,3835482⟩,
  ⟨3549096,3835448⟩,
  ⟨3549058,3835414⟩,
  ⟨3549021,3835381⟩,
  ⟨3548983,3835347⟩,
  ⟨3548946,3835314⟩,
  ⟨3548908,3835280⟩,
  ⟨3548871,3835247⟩,
  ⟨3548833,3835213⟩,
  ⟨3548795,3835180⟩,
  ⟨3548758,3835146⟩
]

theorem screenB564600Block14624_14656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14624 screenB564600Boundary14656 screenB564600Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14624 screenB564600Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14656_14688 : List CellEndpoint := [
  ⟨3548720,3835113⟩,
  ⟨3548683,3835079⟩,
  ⟨3548645,3835045⟩,
  ⟨3548608,3835012⟩,
  ⟨3548570,3834978⟩,
  ⟨3548533,3834945⟩,
  ⟨3548495,3834911⟩,
  ⟨3548458,3834878⟩,
  ⟨3548420,3834844⟩,
  ⟨3548383,3834811⟩,
  ⟨3548345,3834777⟩,
  ⟨3548308,3834744⟩,
  ⟨3548270,3834710⟩,
  ⟨3548233,3834677⟩,
  ⟨3548195,3834643⟩,
  ⟨3548158,3834610⟩,
  ⟨3548120,3834576⟩,
  ⟨3548083,3834543⟩,
  ⟨3548045,3834509⟩,
  ⟨3548008,3834476⟩,
  ⟨3547970,3834442⟩,
  ⟨3547933,3834409⟩,
  ⟨3547895,3834375⟩,
  ⟨3547858,3834342⟩,
  ⟨3547820,3834308⟩,
  ⟨3547783,3834275⟩,
  ⟨3547745,3834241⟩,
  ⟨3547708,3834208⟩,
  ⟨3547670,3834174⟩,
  ⟨3547633,3834141⟩,
  ⟨3547595,3834107⟩,
  ⟨3547558,3834074⟩
]

theorem screenB564600Block14656_14688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14656 screenB564600Boundary14688 screenB564600Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14656 screenB564600Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14688_14720 : List CellEndpoint := [
  ⟨3547520,3834040⟩,
  ⟨3547483,3834007⟩,
  ⟨3547445,3833973⟩,
  ⟨3547408,3833940⟩,
  ⟨3547371,3833906⟩,
  ⟨3547333,3833873⟩,
  ⟨3547296,3833839⟩,
  ⟨3547258,3833806⟩,
  ⟨3547221,3833773⟩,
  ⟨3547183,3833739⟩,
  ⟨3547146,3833706⟩,
  ⟨3547108,3833672⟩,
  ⟨3547071,3833639⟩,
  ⟨3547033,3833605⟩,
  ⟨3546996,3833572⟩,
  ⟨3546959,3833538⟩,
  ⟨3546921,3833505⟩,
  ⟨3546884,3833471⟩,
  ⟨3546846,3833438⟩,
  ⟨3546809,3833405⟩,
  ⟨3546771,3833371⟩,
  ⟨3546734,3833338⟩,
  ⟨3546696,3833304⟩,
  ⟨3546659,3833271⟩,
  ⟨3546622,3833237⟩,
  ⟨3546584,3833204⟩,
  ⟨3546547,3833171⟩,
  ⟨3546509,3833137⟩,
  ⟨3546472,3833104⟩,
  ⟨3546434,3833070⟩,
  ⟨3546397,3833037⟩,
  ⟨3546360,3833004⟩
]

theorem screenB564600Block14688_14720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14688 screenB564600Boundary14720 screenB564600Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14688 screenB564600Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14720_14752 : List CellEndpoint := [
  ⟨3546322,3832970⟩,
  ⟨3546285,3832937⟩,
  ⟨3546247,3832903⟩,
  ⟨3546210,3832870⟩,
  ⟨3546173,3832836⟩,
  ⟨3546135,3832803⟩,
  ⟨3546098,3832770⟩,
  ⟨3546060,3832736⟩,
  ⟨3546023,3832703⟩,
  ⟨3545986,3832669⟩,
  ⟨3545948,3832636⟩,
  ⟨3545911,3832603⟩,
  ⟨3545873,3832569⟩,
  ⟨3545836,3832536⟩,
  ⟨3545799,3832503⟩,
  ⟨3545761,3832469⟩,
  ⟨3545724,3832436⟩,
  ⟨3545686,3832402⟩,
  ⟨3545649,3832369⟩,
  ⟨3545612,3832336⟩,
  ⟨3545574,3832302⟩,
  ⟨3545537,3832269⟩,
  ⟨3545500,3832236⟩,
  ⟨3545462,3832202⟩,
  ⟨3545425,3832169⟩,
  ⟨3545388,3832135⟩,
  ⟨3545350,3832102⟩,
  ⟨3545313,3832069⟩,
  ⟨3545275,3832035⟩,
  ⟨3545238,3832002⟩,
  ⟨3545201,3831969⟩,
  ⟨3545163,3831935⟩
]

theorem screenB564600Block14720_14752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14720 screenB564600Boundary14752 screenB564600Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14720 screenB564600Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14752_14784 : List CellEndpoint := [
  ⟨3545126,3831902⟩,
  ⟨3545089,3831869⟩,
  ⟨3545051,3831835⟩,
  ⟨3545014,3831802⟩,
  ⟨3544977,3831769⟩,
  ⟨3544939,3831735⟩,
  ⟨3544902,3831702⟩,
  ⟨3544865,3831669⟩,
  ⟨3544827,3831635⟩,
  ⟨3544790,3831602⟩,
  ⟨3544753,3831569⟩,
  ⟨3544715,3831535⟩,
  ⟨3544678,3831502⟩,
  ⟨3544641,3831469⟩,
  ⟨3544603,3831435⟩,
  ⟨3544566,3831402⟩,
  ⟨3544529,3831369⟩,
  ⟨3544491,3831335⟩,
  ⟨3544454,3831302⟩,
  ⟨3544417,3831269⟩,
  ⟨3544379,3831235⟩,
  ⟨3544342,3831202⟩,
  ⟨3544305,3831169⟩,
  ⟨3544268,3831136⟩,
  ⟨3544230,3831102⟩,
  ⟨3544193,3831069⟩,
  ⟨3544156,3831036⟩,
  ⟨3544118,3831002⟩,
  ⟨3544081,3830969⟩,
  ⟨3544044,3830936⟩,
  ⟨3544007,3830902⟩,
  ⟨3543969,3830869⟩
]

theorem screenB564600Block14752_14784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14752 screenB564600Boundary14784 screenB564600Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14752 screenB564600Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14784_14816 : List CellEndpoint := [
  ⟨3543932,3830836⟩,
  ⟨3543895,3830803⟩,
  ⟨3543857,3830769⟩,
  ⟨3543820,3830736⟩,
  ⟨3543783,3830703⟩,
  ⟨3543746,3830670⟩,
  ⟨3543708,3830636⟩,
  ⟨3543671,3830603⟩,
  ⟨3543634,3830570⟩,
  ⟨3543596,3830536⟩,
  ⟨3543559,3830503⟩,
  ⟨3543522,3830470⟩,
  ⟨3543485,3830437⟩,
  ⟨3543447,3830403⟩,
  ⟨3543410,3830370⟩,
  ⟨3543373,3830337⟩,
  ⟨3543336,3830304⟩,
  ⟨3543298,3830270⟩,
  ⟨3543261,3830237⟩,
  ⟨3543224,3830204⟩,
  ⟨3543187,3830171⟩,
  ⟨3543149,3830137⟩,
  ⟨3543112,3830104⟩,
  ⟨3543075,3830071⟩,
  ⟨3543038,3830038⟩,
  ⟨3543001,3830004⟩,
  ⟨3542963,3829971⟩,
  ⟨3542926,3829938⟩,
  ⟨3542889,3829905⟩,
  ⟨3542852,3829872⟩,
  ⟨3542814,3829838⟩,
  ⟨3542777,3829805⟩
]

theorem screenB564600Block14784_14816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14784 screenB564600Boundary14816 screenB564600Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14784 screenB564600Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14816_14848 : List CellEndpoint := [
  ⟨3542740,3829772⟩,
  ⟨3542703,3829739⟩,
  ⟨3542666,3829705⟩,
  ⟨3542628,3829672⟩,
  ⟨3542591,3829639⟩,
  ⟨3542554,3829606⟩,
  ⟨3542517,3829573⟩,
  ⟨3542480,3829539⟩,
  ⟨3542442,3829506⟩,
  ⟨3542405,3829473⟩,
  ⟨3542368,3829440⟩,
  ⟨3542331,3829407⟩,
  ⟨3542293,3829373⟩,
  ⟨3542256,3829340⟩,
  ⟨3542219,3829307⟩,
  ⟨3542182,3829274⟩,
  ⟨3542145,3829241⟩,
  ⟨3542108,3829207⟩,
  ⟨3542070,3829174⟩,
  ⟨3542033,3829141⟩,
  ⟨3541996,3829108⟩,
  ⟨3541959,3829075⟩,
  ⟨3541922,3829042⟩,
  ⟨3541884,3829008⟩,
  ⟨3541847,3828975⟩,
  ⟨3541810,3828942⟩,
  ⟨3541773,3828909⟩,
  ⟨3541736,3828876⟩,
  ⟨3541699,3828843⟩,
  ⟨3541661,3828809⟩,
  ⟨3541624,3828776⟩,
  ⟨3541587,3828743⟩
]

theorem screenB564600Block14816_14848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14816 screenB564600Boundary14848 screenB564600Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14816 screenB564600Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14848_14880 : List CellEndpoint := [
  ⟨3541550,3828710⟩,
  ⟨3541513,3828677⟩,
  ⟨3541476,3828644⟩,
  ⟨3541439,3828610⟩,
  ⟨3541401,3828577⟩,
  ⟨3541364,3828544⟩,
  ⟨3541327,3828511⟩,
  ⟨3541290,3828478⟩,
  ⟨3541253,3828445⟩,
  ⟨3541216,3828412⟩,
  ⟨3541179,3828378⟩,
  ⟨3541141,3828345⟩,
  ⟨3541104,3828312⟩,
  ⟨3541067,3828279⟩,
  ⟨3541030,3828246⟩,
  ⟨3540993,3828213⟩,
  ⟨3540956,3828180⟩,
  ⟨3540919,3828147⟩,
  ⟨3540881,3828113⟩,
  ⟨3540844,3828080⟩,
  ⟨3540807,3828047⟩,
  ⟨3540770,3828014⟩,
  ⟨3540733,3827981⟩,
  ⟨3540696,3827948⟩,
  ⟨3540659,3827915⟩,
  ⟨3540622,3827882⟩,
  ⟨3540584,3827849⟩,
  ⟨3540547,3827815⟩,
  ⟨3540510,3827782⟩,
  ⟨3540473,3827749⟩,
  ⟨3540436,3827716⟩,
  ⟨3540399,3827683⟩
]

theorem screenB564600Block14848_14880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14848 screenB564600Boundary14880 screenB564600Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14848 screenB564600Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14880_14912 : List CellEndpoint := [
  ⟨3540362,3827650⟩,
  ⟨3540325,3827617⟩,
  ⟨3540288,3827584⟩,
  ⟨3540251,3827551⟩,
  ⟨3540213,3827518⟩,
  ⟨3540176,3827484⟩,
  ⟨3540139,3827451⟩,
  ⟨3540102,3827418⟩,
  ⟨3540065,3827385⟩,
  ⟨3540028,3827352⟩,
  ⟨3539991,3827319⟩,
  ⟨3539954,3827286⟩,
  ⟨3539917,3827253⟩,
  ⟨3539880,3827220⟩,
  ⟨3539843,3827187⟩,
  ⟨3539806,3827154⟩,
  ⟨3539768,3827121⟩,
  ⟨3539731,3827088⟩,
  ⟨3539694,3827055⟩,
  ⟨3539657,3827022⟩,
  ⟨3539620,3826988⟩,
  ⟨3539583,3826955⟩,
  ⟨3539546,3826922⟩,
  ⟨3539509,3826889⟩,
  ⟨3539472,3826856⟩,
  ⟨3539435,3826823⟩,
  ⟨3539398,3826790⟩,
  ⟨3539361,3826757⟩,
  ⟨3539324,3826724⟩,
  ⟨3539287,3826691⟩,
  ⟨3539250,3826658⟩,
  ⟨3539213,3826625⟩
]

theorem screenB564600Block14880_14912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14880 screenB564600Boundary14912 screenB564600Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14880 screenB564600Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14912_14944 : List CellEndpoint := [
  ⟨3539176,3826592⟩,
  ⟨3539139,3826559⟩,
  ⟨3539102,3826526⟩,
  ⟨3539065,3826493⟩,
  ⟨3539027,3826460⟩,
  ⟨3538990,3826427⟩,
  ⟨3538953,3826394⟩,
  ⟨3538916,3826361⟩,
  ⟨3538879,3826328⟩,
  ⟨3538842,3826295⟩,
  ⟨3538805,3826262⟩,
  ⟨3538768,3826229⟩,
  ⟨3538731,3826196⟩,
  ⟨3538694,3826163⟩,
  ⟨3538657,3826130⟩,
  ⟨3538620,3826097⟩,
  ⟨3538583,3826064⟩,
  ⟨3538546,3826031⟩,
  ⟨3538509,3825998⟩,
  ⟨3538472,3825965⟩,
  ⟨3538435,3825932⟩,
  ⟨3538398,3825899⟩,
  ⟨3538361,3825866⟩,
  ⟨3538324,3825833⟩,
  ⟨3538287,3825800⟩,
  ⟨3538250,3825767⟩,
  ⟨3538213,3825734⟩,
  ⟨3538176,3825701⟩,
  ⟨3538139,3825668⟩,
  ⟨3538102,3825635⟩,
  ⟨3538065,3825602⟩,
  ⟨3538028,3825569⟩
]

theorem screenB564600Block14912_14944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14912 screenB564600Boundary14944 screenB564600Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14912 screenB564600Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14944_14976 : List CellEndpoint := [
  ⟨3537991,3825536⟩,
  ⟨3537955,3825503⟩,
  ⟨3537918,3825470⟩,
  ⟨3537881,3825437⟩,
  ⟨3537844,3825404⟩,
  ⟨3537807,3825371⟩,
  ⟨3537770,3825338⟩,
  ⟨3537733,3825305⟩,
  ⟨3537696,3825272⟩,
  ⟨3537659,3825239⟩,
  ⟨3537622,3825206⟩,
  ⟨3537585,3825173⟩,
  ⟨3537548,3825141⟩,
  ⟨3537511,3825108⟩,
  ⟨3537474,3825075⟩,
  ⟨3537437,3825042⟩,
  ⟨3537400,3825009⟩,
  ⟨3537363,3824976⟩,
  ⟨3537326,3824943⟩,
  ⟨3537289,3824910⟩,
  ⟨3537252,3824877⟩,
  ⟨3537216,3824844⟩,
  ⟨3537179,3824811⟩,
  ⟨3537142,3824778⟩,
  ⟨3537105,3824745⟩,
  ⟨3537068,3824712⟩,
  ⟨3537031,3824680⟩,
  ⟨3536994,3824647⟩,
  ⟨3536957,3824614⟩,
  ⟨3536920,3824581⟩,
  ⟨3536883,3824548⟩,
  ⟨3536846,3824515⟩
]

theorem screenB564600Block14944_14976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14944 screenB564600Boundary14976 screenB564600Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14944 screenB564600Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14976_15008 : List CellEndpoint := [
  ⟨3536809,3824482⟩,
  ⟨3536772,3824449⟩,
  ⟨3536736,3824416⟩,
  ⟨3536699,3824383⟩,
  ⟨3536662,3824350⟩,
  ⟨3536625,3824318⟩,
  ⟨3536588,3824285⟩,
  ⟨3536551,3824252⟩,
  ⟨3536514,3824219⟩,
  ⟨3536477,3824186⟩,
  ⟨3536440,3824153⟩,
  ⟨3536404,3824120⟩,
  ⟨3536367,3824087⟩,
  ⟨3536330,3824054⟩,
  ⟨3536293,3824022⟩,
  ⟨3536256,3823989⟩,
  ⟨3536219,3823956⟩,
  ⟨3536182,3823923⟩,
  ⟨3536145,3823890⟩,
  ⟨3536109,3823857⟩,
  ⟨3536072,3823824⟩,
  ⟨3536035,3823791⟩,
  ⟨3535998,3823759⟩,
  ⟨3535961,3823726⟩,
  ⟨3535924,3823693⟩,
  ⟨3535887,3823660⟩,
  ⟨3535850,3823627⟩,
  ⟨3535814,3823594⟩,
  ⟨3535777,3823561⟩,
  ⟨3535740,3823529⟩,
  ⟨3535703,3823496⟩,
  ⟨3535666,3823463⟩
]

theorem screenB564600Block14976_15008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14976 screenB564600Boundary15008 screenB564600Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14976 screenB564600Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15008_15040 : List CellEndpoint := [
  ⟨3535629,3823430⟩,
  ⟨3535592,3823397⟩,
  ⟨3535556,3823364⟩,
  ⟨3535519,3823332⟩,
  ⟨3535482,3823299⟩,
  ⟨3535445,3823266⟩,
  ⟨3535408,3823233⟩,
  ⟨3535371,3823200⟩,
  ⟨3535335,3823167⟩,
  ⟨3535298,3823135⟩,
  ⟨3535261,3823102⟩,
  ⟨3535224,3823069⟩,
  ⟨3535187,3823036⟩,
  ⟨3535150,3823003⟩,
  ⟨3535114,3822970⟩,
  ⟨3535077,3822938⟩,
  ⟨3535040,3822905⟩,
  ⟨3535003,3822872⟩,
  ⟨3534966,3822839⟩,
  ⟨3534930,3822806⟩,
  ⟨3534893,3822774⟩,
  ⟨3534856,3822741⟩,
  ⟨3534819,3822708⟩,
  ⟨3534782,3822675⟩,
  ⟨3534745,3822642⟩,
  ⟨3534709,3822610⟩,
  ⟨3534672,3822577⟩,
  ⟨3534635,3822544⟩,
  ⟨3534598,3822511⟩,
  ⟨3534561,3822478⟩,
  ⟨3534525,3822446⟩,
  ⟨3534488,3822413⟩
]

theorem screenB564600Block15008_15040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15008 screenB564600Boundary15040 screenB564600Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15008 screenB564600Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15040_15072 : List CellEndpoint := [
  ⟨3534451,3822380⟩,
  ⟨3534414,3822347⟩,
  ⟨3534377,3822315⟩,
  ⟨3534341,3822282⟩,
  ⟨3534304,3822249⟩,
  ⟨3534267,3822216⟩,
  ⟨3534230,3822183⟩,
  ⟨3534194,3822151⟩,
  ⟨3534157,3822118⟩,
  ⟨3534120,3822085⟩,
  ⟨3534083,3822052⟩,
  ⟨3534046,3822020⟩,
  ⟨3534010,3821987⟩,
  ⟨3533973,3821954⟩,
  ⟨3533936,3821921⟩,
  ⟨3533899,3821889⟩,
  ⟨3533863,3821856⟩,
  ⟨3533826,3821823⟩,
  ⟨3533789,3821790⟩,
  ⟨3533752,3821758⟩,
  ⟨3533716,3821725⟩,
  ⟨3533679,3821692⟩,
  ⟨3533642,3821659⟩,
  ⟨3533605,3821627⟩,
  ⟨3533569,3821594⟩,
  ⟨3533532,3821561⟩,
  ⟨3533495,3821528⟩,
  ⟨3533458,3821496⟩,
  ⟨3533422,3821463⟩,
  ⟨3533385,3821430⟩,
  ⟨3533348,3821398⟩,
  ⟨3533311,3821365⟩
]

theorem screenB564600Block15040_15072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15040 screenB564600Boundary15072 screenB564600Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15040 screenB564600Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15072_15104 : List CellEndpoint := [
  ⟨3533275,3821332⟩,
  ⟨3533238,3821299⟩,
  ⟨3533201,3821267⟩,
  ⟨3533164,3821234⟩,
  ⟨3533128,3821201⟩,
  ⟨3533091,3821169⟩,
  ⟨3533054,3821136⟩,
  ⟨3533018,3821103⟩,
  ⟨3532981,3821070⟩,
  ⟨3532944,3821038⟩,
  ⟨3532907,3821005⟩,
  ⟨3532871,3820972⟩,
  ⟨3532834,3820940⟩,
  ⟨3532797,3820907⟩,
  ⟨3532761,3820874⟩,
  ⟨3532724,3820841⟩,
  ⟨3532687,3820809⟩,
  ⟨3532651,3820776⟩,
  ⟨3532614,3820743⟩,
  ⟨3532577,3820711⟩,
  ⟨3532540,3820678⟩,
  ⟨3532504,3820645⟩,
  ⟨3532467,3820613⟩,
  ⟨3532430,3820580⟩,
  ⟨3532394,3820547⟩,
  ⟨3532357,3820515⟩,
  ⟨3532320,3820482⟩,
  ⟨3532284,3820449⟩,
  ⟨3532247,3820417⟩,
  ⟨3532210,3820384⟩,
  ⟨3532174,3820351⟩,
  ⟨3532137,3820319⟩
]

theorem screenB564600Block15072_15104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15072 screenB564600Boundary15104 screenB564600Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15072 screenB564600Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15104_15136 : List CellEndpoint := [
  ⟨3532100,3820286⟩,
  ⟨3532064,3820253⟩,
  ⟨3532027,3820221⟩,
  ⟨3531990,3820188⟩,
  ⟨3531954,3820155⟩,
  ⟨3531917,3820123⟩,
  ⟨3531880,3820090⟩,
  ⟨3531844,3820057⟩,
  ⟨3531807,3820025⟩,
  ⟨3531770,3819992⟩,
  ⟨3531734,3819960⟩,
  ⟨3531697,3819927⟩,
  ⟨3531660,3819894⟩,
  ⟨3531624,3819862⟩,
  ⟨3531587,3819829⟩,
  ⟨3531550,3819796⟩,
  ⟨3531514,3819764⟩,
  ⟨3531477,3819731⟩,
  ⟨3531441,3819698⟩,
  ⟨3531404,3819666⟩,
  ⟨3531367,3819633⟩,
  ⟨3531331,3819601⟩,
  ⟨3531294,3819568⟩,
  ⟨3531257,3819535⟩,
  ⟨3531221,3819503⟩,
  ⟨3531184,3819470⟩,
  ⟨3531148,3819438⟩,
  ⟨3531111,3819405⟩,
  ⟨3531074,3819372⟩,
  ⟨3531038,3819340⟩,
  ⟨3531001,3819307⟩,
  ⟨3530964,3819275⟩
]

theorem screenB564600Block15104_15136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15104 screenB564600Boundary15136 screenB564600Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15104 screenB564600Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15136_15168 : List CellEndpoint := [
  ⟨3530928,3819242⟩,
  ⟨3530891,3819209⟩,
  ⟨3530855,3819177⟩,
  ⟨3530818,3819144⟩,
  ⟨3530781,3819112⟩,
  ⟨3530745,3819079⟩,
  ⟨3530708,3819046⟩,
  ⟨3530672,3819014⟩,
  ⟨3530635,3818981⟩,
  ⟨3530598,3818949⟩,
  ⟨3530562,3818916⟩,
  ⟨3530525,3818883⟩,
  ⟨3530489,3818851⟩,
  ⟨3530452,3818818⟩,
  ⟨3530416,3818786⟩,
  ⟨3530379,3818753⟩,
  ⟨3530342,3818721⟩,
  ⟨3530306,3818688⟩,
  ⟨3530269,3818656⟩,
  ⟨3530233,3818623⟩,
  ⟨3530196,3818590⟩,
  ⟨3530160,3818558⟩,
  ⟨3530123,3818525⟩,
  ⟨3530086,3818493⟩,
  ⟨3530050,3818460⟩,
  ⟨3530013,3818428⟩,
  ⟨3529977,3818395⟩,
  ⟨3529940,3818363⟩,
  ⟨3529904,3818330⟩,
  ⟨3529867,3818297⟩,
  ⟨3529831,3818265⟩,
  ⟨3529794,3818232⟩
]

theorem screenB564600Block15136_15168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15136 screenB564600Boundary15168 screenB564600Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15136 screenB564600Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15168_15200 : List CellEndpoint := [
  ⟨3529757,3818200⟩,
  ⟨3529721,3818167⟩,
  ⟨3529684,3818135⟩,
  ⟨3529648,3818102⟩,
  ⟨3529611,3818070⟩,
  ⟨3529575,3818037⟩,
  ⟨3529538,3818005⟩,
  ⟨3529502,3817972⟩,
  ⟨3529465,3817940⟩,
  ⟨3529429,3817907⟩,
  ⟨3529392,3817875⟩,
  ⟨3529356,3817842⟩,
  ⟨3529319,3817810⟩,
  ⟨3529282,3817777⟩,
  ⟨3529246,3817744⟩,
  ⟨3529209,3817712⟩,
  ⟨3529173,3817679⟩,
  ⟨3529136,3817647⟩,
  ⟨3529100,3817614⟩,
  ⟨3529063,3817582⟩,
  ⟨3529027,3817549⟩,
  ⟨3528990,3817517⟩,
  ⟨3528954,3817484⟩,
  ⟨3528917,3817452⟩,
  ⟨3528881,3817419⟩,
  ⟨3528844,3817387⟩,
  ⟨3528808,3817355⟩,
  ⟨3528771,3817322⟩,
  ⟨3528735,3817290⟩,
  ⟨3528698,3817257⟩,
  ⟨3528662,3817225⟩,
  ⟨3528625,3817192⟩
]

theorem screenB564600Block15168_15200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15168 screenB564600Boundary15200 screenB564600Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15168 screenB564600Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15200_15232 : List CellEndpoint := [
  ⟨3528589,3817160⟩,
  ⟨3528552,3817127⟩,
  ⟨3528516,3817095⟩,
  ⟨3528479,3817062⟩,
  ⟨3528443,3817030⟩,
  ⟨3528406,3816997⟩,
  ⟨3528370,3816965⟩,
  ⟨3528333,3816932⟩,
  ⟨3528297,3816900⟩,
  ⟨3528260,3816867⟩,
  ⟨3528224,3816835⟩,
  ⟨3528188,3816803⟩,
  ⟨3528151,3816770⟩,
  ⟨3528115,3816738⟩,
  ⟨3528078,3816705⟩,
  ⟨3528042,3816673⟩,
  ⟨3528005,3816640⟩,
  ⟨3527969,3816608⟩,
  ⟨3527932,3816575⟩,
  ⟨3527896,3816543⟩,
  ⟨3527859,3816510⟩,
  ⟨3527823,3816478⟩,
  ⟨3527786,3816446⟩,
  ⟨3527750,3816413⟩,
  ⟨3527714,3816381⟩,
  ⟨3527677,3816348⟩,
  ⟨3527641,3816316⟩,
  ⟨3527604,3816283⟩,
  ⟨3527568,3816251⟩,
  ⟨3527531,3816219⟩,
  ⟨3527495,3816186⟩,
  ⟨3527459,3816154⟩
]

theorem screenB564600Block15200_15232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15200 screenB564600Boundary15232 screenB564600Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15200 screenB564600Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15232_15264 : List CellEndpoint := [
  ⟨3527422,3816121⟩,
  ⟨3527386,3816089⟩,
  ⟨3527349,3816057⟩,
  ⟨3527313,3816024⟩,
  ⟨3527276,3815992⟩,
  ⟨3527240,3815959⟩,
  ⟨3527204,3815927⟩,
  ⟨3527167,3815895⟩,
  ⟨3527131,3815862⟩,
  ⟨3527094,3815830⟩,
  ⟨3527058,3815797⟩,
  ⟨3527021,3815765⟩,
  ⟨3526985,3815733⟩,
  ⟨3526949,3815700⟩,
  ⟨3526912,3815668⟩,
  ⟨3526876,3815635⟩,
  ⟨3526839,3815603⟩,
  ⟨3526803,3815571⟩,
  ⟨3526767,3815538⟩,
  ⟨3526730,3815506⟩,
  ⟨3526694,3815473⟩,
  ⟨3526657,3815441⟩,
  ⟨3526621,3815409⟩,
  ⟨3526585,3815376⟩,
  ⟨3526548,3815344⟩,
  ⟨3526512,3815312⟩,
  ⟨3526476,3815279⟩,
  ⟨3526439,3815247⟩,
  ⟨3526403,3815214⟩,
  ⟨3526366,3815182⟩,
  ⟨3526330,3815150⟩,
  ⟨3526294,3815117⟩
]

theorem screenB564600Block15232_15264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15232 screenB564600Boundary15264 screenB564600Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15232 screenB564600Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15264_15296 : List CellEndpoint := [
  ⟨3526257,3815085⟩,
  ⟨3526221,3815053⟩,
  ⟨3526185,3815020⟩,
  ⟨3526148,3814988⟩,
  ⟨3526112,3814956⟩,
  ⟨3526076,3814923⟩,
  ⟨3526039,3814891⟩,
  ⟨3526003,3814859⟩,
  ⟨3525966,3814826⟩,
  ⟨3525930,3814794⟩,
  ⟨3525894,3814762⟩,
  ⟨3525857,3814729⟩,
  ⟨3525821,3814697⟩,
  ⟨3525785,3814665⟩,
  ⟨3525748,3814632⟩,
  ⟨3525712,3814600⟩,
  ⟨3525676,3814568⟩,
  ⟨3525639,3814535⟩,
  ⟨3525603,3814503⟩,
  ⟨3525567,3814471⟩,
  ⟨3525530,3814438⟩,
  ⟨3525494,3814406⟩,
  ⟨3525458,3814374⟩,
  ⟨3525421,3814341⟩,
  ⟨3525385,3814309⟩,
  ⟨3525349,3814277⟩,
  ⟨3525312,3814244⟩,
  ⟨3525276,3814212⟩,
  ⟨3525240,3814180⟩,
  ⟨3525203,3814148⟩,
  ⟨3525167,3814115⟩,
  ⟨3525131,3814083⟩
]

theorem screenB564600Block15264_15296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15264 screenB564600Boundary15296 screenB564600Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15264 screenB564600Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15296_15328 : List CellEndpoint := [
  ⟨3525094,3814051⟩,
  ⟨3525058,3814018⟩,
  ⟨3525022,3813986⟩,
  ⟨3524985,3813954⟩,
  ⟨3524949,3813921⟩,
  ⟨3524913,3813889⟩,
  ⟨3524877,3813857⟩,
  ⟨3524840,3813825⟩,
  ⟨3524804,3813792⟩,
  ⟨3524768,3813760⟩,
  ⟨3524731,3813728⟩,
  ⟨3524695,3813695⟩,
  ⟨3524659,3813663⟩,
  ⟨3524623,3813631⟩,
  ⟨3524586,3813599⟩,
  ⟨3524550,3813566⟩,
  ⟨3524514,3813534⟩,
  ⟨3524477,3813502⟩,
  ⟨3524441,3813470⟩,
  ⟨3524405,3813437⟩,
  ⟨3524369,3813405⟩,
  ⟨3524332,3813373⟩,
  ⟨3524296,3813341⟩,
  ⟨3524260,3813308⟩,
  ⟨3524223,3813276⟩,
  ⟨3524187,3813244⟩,
  ⟨3524151,3813212⟩,
  ⟨3524115,3813179⟩,
  ⟨3524078,3813147⟩,
  ⟨3524042,3813115⟩,
  ⟨3524006,3813083⟩,
  ⟨3523970,3813050⟩
]

theorem screenB564600Block15296_15328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15296 screenB564600Boundary15328 screenB564600Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15296 screenB564600Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15328_15360 : List CellEndpoint := [
  ⟨3523933,3813018⟩,
  ⟨3523897,3812986⟩,
  ⟨3523861,3812954⟩,
  ⟨3523825,3812921⟩,
  ⟨3523788,3812889⟩,
  ⟨3523752,3812857⟩,
  ⟨3523716,3812825⟩,
  ⟨3523680,3812793⟩,
  ⟨3523643,3812760⟩,
  ⟨3523607,3812728⟩,
  ⟨3523571,3812696⟩,
  ⟨3523535,3812664⟩,
  ⟨3523499,3812631⟩,
  ⟨3523462,3812599⟩,
  ⟨3523426,3812567⟩,
  ⟨3523390,3812535⟩,
  ⟨3523354,3812503⟩,
  ⟨3523317,3812470⟩,
  ⟨3523281,3812438⟩,
  ⟨3523245,3812406⟩,
  ⟨3523209,3812374⟩,
  ⟨3523173,3812342⟩,
  ⟨3523136,3812309⟩,
  ⟨3523100,3812277⟩,
  ⟨3523064,3812245⟩,
  ⟨3523028,3812213⟩,
  ⟨3522991,3812181⟩,
  ⟨3522955,3812148⟩,
  ⟨3522919,3812116⟩,
  ⟨3522883,3812084⟩,
  ⟨3522847,3812052⟩,
  ⟨3522810,3812020⟩
]

theorem screenB564600Block15328_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15328 screenB564600Boundary15360 screenB564600Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15328 screenB564600Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14336_14400 : List CellEndpoint := screenB564600Rows14336_14368++screenB564600Rows14368_14400
theorem screenB564600Block14336_14400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary14400 screenB564600Rows14336_14400 :=
  screenB564600Block14336_14368.append screenB564600Block14368_14400

def screenB564600Rows14400_14464 : List CellEndpoint := screenB564600Rows14400_14432++screenB564600Rows14432_14464
theorem screenB564600Block14400_14464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14400 screenB564600Boundary14464 screenB564600Rows14400_14464 :=
  screenB564600Block14400_14432.append screenB564600Block14432_14464

def screenB564600Rows14336_14464 : List CellEndpoint := screenB564600Rows14336_14400++screenB564600Rows14400_14464
theorem screenB564600Block14336_14464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary14464 screenB564600Rows14336_14464 :=
  screenB564600Block14336_14400.append screenB564600Block14400_14464

def screenB564600Rows14464_14528 : List CellEndpoint := screenB564600Rows14464_14496++screenB564600Rows14496_14528
theorem screenB564600Block14464_14528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14464 screenB564600Boundary14528 screenB564600Rows14464_14528 :=
  screenB564600Block14464_14496.append screenB564600Block14496_14528

def screenB564600Rows14528_14592 : List CellEndpoint := screenB564600Rows14528_14560++screenB564600Rows14560_14592
theorem screenB564600Block14528_14592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14528 screenB564600Boundary14592 screenB564600Rows14528_14592 :=
  screenB564600Block14528_14560.append screenB564600Block14560_14592

def screenB564600Rows14464_14592 : List CellEndpoint := screenB564600Rows14464_14528++screenB564600Rows14528_14592
theorem screenB564600Block14464_14592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14464 screenB564600Boundary14592 screenB564600Rows14464_14592 :=
  screenB564600Block14464_14528.append screenB564600Block14528_14592

def screenB564600Rows14336_14592 : List CellEndpoint := screenB564600Rows14336_14464++screenB564600Rows14464_14592
theorem screenB564600Block14336_14592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary14592 screenB564600Rows14336_14592 :=
  screenB564600Block14336_14464.append screenB564600Block14464_14592

def screenB564600Rows14592_14656 : List CellEndpoint := screenB564600Rows14592_14624++screenB564600Rows14624_14656
theorem screenB564600Block14592_14656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14592 screenB564600Boundary14656 screenB564600Rows14592_14656 :=
  screenB564600Block14592_14624.append screenB564600Block14624_14656

def screenB564600Rows14656_14720 : List CellEndpoint := screenB564600Rows14656_14688++screenB564600Rows14688_14720
theorem screenB564600Block14656_14720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14656 screenB564600Boundary14720 screenB564600Rows14656_14720 :=
  screenB564600Block14656_14688.append screenB564600Block14688_14720

def screenB564600Rows14592_14720 : List CellEndpoint := screenB564600Rows14592_14656++screenB564600Rows14656_14720
theorem screenB564600Block14592_14720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14592 screenB564600Boundary14720 screenB564600Rows14592_14720 :=
  screenB564600Block14592_14656.append screenB564600Block14656_14720

def screenB564600Rows14720_14784 : List CellEndpoint := screenB564600Rows14720_14752++screenB564600Rows14752_14784
theorem screenB564600Block14720_14784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14720 screenB564600Boundary14784 screenB564600Rows14720_14784 :=
  screenB564600Block14720_14752.append screenB564600Block14752_14784

def screenB564600Rows14784_14848 : List CellEndpoint := screenB564600Rows14784_14816++screenB564600Rows14816_14848
theorem screenB564600Block14784_14848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14784 screenB564600Boundary14848 screenB564600Rows14784_14848 :=
  screenB564600Block14784_14816.append screenB564600Block14816_14848

def screenB564600Rows14720_14848 : List CellEndpoint := screenB564600Rows14720_14784++screenB564600Rows14784_14848
theorem screenB564600Block14720_14848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14720 screenB564600Boundary14848 screenB564600Rows14720_14848 :=
  screenB564600Block14720_14784.append screenB564600Block14784_14848

def screenB564600Rows14592_14848 : List CellEndpoint := screenB564600Rows14592_14720++screenB564600Rows14720_14848
theorem screenB564600Block14592_14848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14592 screenB564600Boundary14848 screenB564600Rows14592_14848 :=
  screenB564600Block14592_14720.append screenB564600Block14720_14848

def screenB564600Rows14336_14848 : List CellEndpoint := screenB564600Rows14336_14592++screenB564600Rows14592_14848
theorem screenB564600Block14336_14848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary14848 screenB564600Rows14336_14848 :=
  screenB564600Block14336_14592.append screenB564600Block14592_14848

def screenB564600Rows14848_14912 : List CellEndpoint := screenB564600Rows14848_14880++screenB564600Rows14880_14912
theorem screenB564600Block14848_14912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14848 screenB564600Boundary14912 screenB564600Rows14848_14912 :=
  screenB564600Block14848_14880.append screenB564600Block14880_14912

def screenB564600Rows14912_14976 : List CellEndpoint := screenB564600Rows14912_14944++screenB564600Rows14944_14976
theorem screenB564600Block14912_14976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14912 screenB564600Boundary14976 screenB564600Rows14912_14976 :=
  screenB564600Block14912_14944.append screenB564600Block14944_14976

def screenB564600Rows14848_14976 : List CellEndpoint := screenB564600Rows14848_14912++screenB564600Rows14912_14976
theorem screenB564600Block14848_14976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14848 screenB564600Boundary14976 screenB564600Rows14848_14976 :=
  screenB564600Block14848_14912.append screenB564600Block14912_14976

def screenB564600Rows14976_15040 : List CellEndpoint := screenB564600Rows14976_15008++screenB564600Rows15008_15040
theorem screenB564600Block14976_15040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14976 screenB564600Boundary15040 screenB564600Rows14976_15040 :=
  screenB564600Block14976_15008.append screenB564600Block15008_15040

def screenB564600Rows15040_15104 : List CellEndpoint := screenB564600Rows15040_15072++screenB564600Rows15072_15104
theorem screenB564600Block15040_15104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15040 screenB564600Boundary15104 screenB564600Rows15040_15104 :=
  screenB564600Block15040_15072.append screenB564600Block15072_15104

def screenB564600Rows14976_15104 : List CellEndpoint := screenB564600Rows14976_15040++screenB564600Rows15040_15104
theorem screenB564600Block14976_15104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14976 screenB564600Boundary15104 screenB564600Rows14976_15104 :=
  screenB564600Block14976_15040.append screenB564600Block15040_15104

def screenB564600Rows14848_15104 : List CellEndpoint := screenB564600Rows14848_14976++screenB564600Rows14976_15104
theorem screenB564600Block14848_15104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14848 screenB564600Boundary15104 screenB564600Rows14848_15104 :=
  screenB564600Block14848_14976.append screenB564600Block14976_15104

def screenB564600Rows15104_15168 : List CellEndpoint := screenB564600Rows15104_15136++screenB564600Rows15136_15168
theorem screenB564600Block15104_15168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15104 screenB564600Boundary15168 screenB564600Rows15104_15168 :=
  screenB564600Block15104_15136.append screenB564600Block15136_15168

def screenB564600Rows15168_15232 : List CellEndpoint := screenB564600Rows15168_15200++screenB564600Rows15200_15232
theorem screenB564600Block15168_15232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15168 screenB564600Boundary15232 screenB564600Rows15168_15232 :=
  screenB564600Block15168_15200.append screenB564600Block15200_15232

def screenB564600Rows15104_15232 : List CellEndpoint := screenB564600Rows15104_15168++screenB564600Rows15168_15232
theorem screenB564600Block15104_15232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15104 screenB564600Boundary15232 screenB564600Rows15104_15232 :=
  screenB564600Block15104_15168.append screenB564600Block15168_15232

def screenB564600Rows15232_15296 : List CellEndpoint := screenB564600Rows15232_15264++screenB564600Rows15264_15296
theorem screenB564600Block15232_15296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15232 screenB564600Boundary15296 screenB564600Rows15232_15296 :=
  screenB564600Block15232_15264.append screenB564600Block15264_15296

def screenB564600Rows15296_15360 : List CellEndpoint := screenB564600Rows15296_15328++screenB564600Rows15328_15360
theorem screenB564600Block15296_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15296 screenB564600Boundary15360 screenB564600Rows15296_15360 :=
  screenB564600Block15296_15328.append screenB564600Block15328_15360

def screenB564600Rows15232_15360 : List CellEndpoint := screenB564600Rows15232_15296++screenB564600Rows15296_15360
theorem screenB564600Block15232_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15232 screenB564600Boundary15360 screenB564600Rows15232_15360 :=
  screenB564600Block15232_15296.append screenB564600Block15296_15360

def screenB564600Rows15104_15360 : List CellEndpoint := screenB564600Rows15104_15232++screenB564600Rows15232_15360
theorem screenB564600Block15104_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15104 screenB564600Boundary15360 screenB564600Rows15104_15360 :=
  screenB564600Block15104_15232.append screenB564600Block15232_15360

def screenB564600Rows14848_15360 : List CellEndpoint := screenB564600Rows14848_15104++screenB564600Rows15104_15360
theorem screenB564600Block14848_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14848 screenB564600Boundary15360 screenB564600Rows14848_15360 :=
  screenB564600Block14848_15104.append screenB564600Block15104_15360

def screenB564600Rows14336_15360 : List CellEndpoint := screenB564600Rows14336_14848++screenB564600Rows14848_15360
theorem screenB564600Block14336_15360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary15360 screenB564600Rows14336_15360 :=
  screenB564600Block14336_14848.append screenB564600Block14848_15360

end V8.RealModel.ScreenGrid
