import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows09216_09248 : List CellEndpoint := [
  ⟨3527729,3810018⟩,
  ⟨3527671,3809964⟩,
  ⟨3527613,3809911⟩,
  ⟨3527554,3809857⟩,
  ⟨3527496,3809803⟩,
  ⟨3527438,3809750⟩,
  ⟨3527380,3809696⟩,
  ⟨3527322,3809643⟩,
  ⟨3527264,3809589⟩,
  ⟨3527205,3809535⟩,
  ⟨3527147,3809482⟩,
  ⟨3527089,3809428⟩,
  ⟨3527031,3809375⟩,
  ⟨3526973,3809321⟩,
  ⟨3526915,3809267⟩,
  ⟨3526857,3809214⟩,
  ⟨3526799,3809160⟩,
  ⟨3526740,3809107⟩,
  ⟨3526682,3809053⟩,
  ⟨3526624,3809000⟩,
  ⟨3526566,3808946⟩,
  ⟨3526508,3808892⟩,
  ⟨3526450,3808839⟩,
  ⟨3526392,3808785⟩,
  ⟨3526334,3808732⟩,
  ⟨3526276,3808678⟩,
  ⟨3526218,3808625⟩,
  ⟨3526160,3808571⟩,
  ⟨3526102,3808518⟩,
  ⟨3526044,3808464⟩,
  ⟨3525986,3808411⟩,
  ⟨3525928,3808357⟩
]

theorem screenA213700Block09216_09248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary09248 screenA213700Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9216 screenA213700Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09248_09280 : List CellEndpoint := [
  ⟨3525869,3808304⟩,
  ⟨3525811,3808250⟩,
  ⟨3525753,3808197⟩,
  ⟨3525695,3808143⟩,
  ⟨3525637,3808090⟩,
  ⟨3525579,3808036⟩,
  ⟨3525521,3807983⟩,
  ⟨3525463,3807929⟩,
  ⟨3525405,3807876⟩,
  ⟨3525347,3807823⟩,
  ⟨3525289,3807769⟩,
  ⟨3525232,3807716⟩,
  ⟨3525174,3807662⟩,
  ⟨3525116,3807609⟩,
  ⟨3525058,3807555⟩,
  ⟨3525000,3807502⟩,
  ⟨3524942,3807449⟩,
  ⟨3524884,3807395⟩,
  ⟨3524826,3807342⟩,
  ⟨3524768,3807288⟩,
  ⟨3524710,3807235⟩,
  ⟨3524652,3807182⟩,
  ⟨3524594,3807128⟩,
  ⟨3524536,3807075⟩,
  ⟨3524478,3807022⟩,
  ⟨3524420,3806968⟩,
  ⟨3524363,3806915⟩,
  ⟨3524305,3806861⟩,
  ⟨3524247,3806808⟩,
  ⟨3524189,3806755⟩,
  ⟨3524131,3806701⟩,
  ⟨3524073,3806648⟩
]

theorem screenA213700Block09248_09280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09248 screenA213700Boundary09280 screenA213700Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9248 screenA213700Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09280_09312 : List CellEndpoint := [
  ⟨3524015,3806595⟩,
  ⟨3523957,3806541⟩,
  ⟨3523899,3806488⟩,
  ⟨3523842,3806435⟩,
  ⟨3523784,3806382⟩,
  ⟨3523726,3806328⟩,
  ⟨3523668,3806275⟩,
  ⟨3523610,3806222⟩,
  ⟨3523552,3806168⟩,
  ⟨3523495,3806115⟩,
  ⟨3523437,3806062⟩,
  ⟨3523379,3806008⟩,
  ⟨3523321,3805955⟩,
  ⟨3523263,3805902⟩,
  ⟨3523206,3805849⟩,
  ⟨3523148,3805795⟩,
  ⟨3523090,3805742⟩,
  ⟨3523032,3805689⟩,
  ⟨3522974,3805636⟩,
  ⟨3522917,3805583⟩,
  ⟨3522859,3805529⟩,
  ⟨3522801,3805476⟩,
  ⟨3522743,3805423⟩,
  ⟨3522685,3805370⟩,
  ⟨3522628,3805316⟩,
  ⟨3522570,3805263⟩,
  ⟨3522512,3805210⟩,
  ⟨3522455,3805157⟩,
  ⟨3522397,3805104⟩,
  ⟨3522339,3805050⟩,
  ⟨3522281,3804997⟩,
  ⟨3522224,3804944⟩
]

theorem screenA213700Block09280_09312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09280 screenA213700Boundary09312 screenA213700Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9280 screenA213700Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09312_09344 : List CellEndpoint := [
  ⟨3522166,3804891⟩,
  ⟨3522108,3804838⟩,
  ⟨3522051,3804785⟩,
  ⟨3521993,3804731⟩,
  ⟨3521935,3804678⟩,
  ⟨3521877,3804625⟩,
  ⟨3521820,3804572⟩,
  ⟨3521762,3804519⟩,
  ⟨3521704,3804466⟩,
  ⟨3521647,3804413⟩,
  ⟨3521589,3804360⟩,
  ⟨3521531,3804306⟩,
  ⟨3521474,3804253⟩,
  ⟨3521416,3804200⟩,
  ⟨3521358,3804147⟩,
  ⟨3521301,3804094⟩,
  ⟨3521243,3804041⟩,
  ⟨3521186,3803988⟩,
  ⟨3521128,3803935⟩,
  ⟨3521070,3803882⟩,
  ⟨3521013,3803829⟩,
  ⟨3520955,3803776⟩,
  ⟨3520898,3803723⟩,
  ⟨3520840,3803670⟩,
  ⟨3520782,3803616⟩,
  ⟨3520725,3803563⟩,
  ⟨3520667,3803510⟩,
  ⟨3520610,3803457⟩,
  ⟨3520552,3803404⟩,
  ⟨3520494,3803351⟩,
  ⟨3520437,3803298⟩,
  ⟨3520379,3803245⟩
]

theorem screenA213700Block09312_09344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09312 screenA213700Boundary09344 screenA213700Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9312 screenA213700Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09344_09376 : List CellEndpoint := [
  ⟨3520322,3803192⟩,
  ⟨3520264,3803139⟩,
  ⟨3520207,3803086⟩,
  ⟨3520149,3803033⟩,
  ⟨3520092,3802980⟩,
  ⟨3520034,3802927⟩,
  ⟨3519977,3802874⟩,
  ⟨3519919,3802821⟩,
  ⟨3519862,3802768⟩,
  ⟨3519804,3802715⟩,
  ⟨3519747,3802663⟩,
  ⟨3519689,3802610⟩,
  ⟨3519632,3802557⟩,
  ⟨3519574,3802504⟩,
  ⟨3519517,3802451⟩,
  ⟨3519459,3802398⟩,
  ⟨3519402,3802345⟩,
  ⟨3519344,3802292⟩,
  ⟨3519287,3802239⟩,
  ⟨3519229,3802186⟩,
  ⟨3519172,3802133⟩,
  ⟨3519115,3802080⟩,
  ⟨3519057,3802027⟩,
  ⟨3519000,3801975⟩,
  ⟨3518942,3801922⟩,
  ⟨3518885,3801869⟩,
  ⟨3518827,3801816⟩,
  ⟨3518770,3801763⟩,
  ⟨3518713,3801710⟩,
  ⟨3518655,3801657⟩,
  ⟨3518598,3801604⟩,
  ⟨3518540,3801552⟩
]

theorem screenA213700Block09344_09376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09344 screenA213700Boundary09376 screenA213700Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9344 screenA213700Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09376_09408 : List CellEndpoint := [
  ⟨3518483,3801499⟩,
  ⟨3518426,3801446⟩,
  ⟨3518368,3801393⟩,
  ⟨3518311,3801340⟩,
  ⟨3518254,3801287⟩,
  ⟨3518196,3801235⟩,
  ⟨3518139,3801182⟩,
  ⟨3518082,3801129⟩,
  ⟨3518024,3801076⟩,
  ⟨3517967,3801023⟩,
  ⟨3517910,3800971⟩,
  ⟨3517852,3800918⟩,
  ⟨3517795,3800865⟩,
  ⟨3517738,3800812⟩,
  ⟨3517680,3800759⟩,
  ⟨3517623,3800707⟩,
  ⟨3517566,3800654⟩,
  ⟨3517508,3800601⟩,
  ⟨3517451,3800548⟩,
  ⟨3517394,3800496⟩,
  ⟨3517336,3800443⟩,
  ⟨3517279,3800390⟩,
  ⟨3517222,3800337⟩,
  ⟨3517165,3800285⟩,
  ⟨3517107,3800232⟩,
  ⟨3517050,3800179⟩,
  ⟨3516993,3800127⟩,
  ⟨3516935,3800074⟩,
  ⟨3516878,3800021⟩,
  ⟨3516821,3799968⟩,
  ⟨3516764,3799916⟩,
  ⟨3516706,3799863⟩
]

theorem screenA213700Block09376_09408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09376 screenA213700Boundary09408 screenA213700Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9376 screenA213700Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09408_09440 : List CellEndpoint := [
  ⟨3516649,3799810⟩,
  ⟨3516592,3799758⟩,
  ⟨3516535,3799705⟩,
  ⟨3516478,3799652⟩,
  ⟨3516420,3799600⟩,
  ⟨3516363,3799547⟩,
  ⟨3516306,3799494⟩,
  ⟨3516249,3799442⟩,
  ⟨3516192,3799389⟩,
  ⟨3516134,3799336⟩,
  ⟨3516077,3799284⟩,
  ⟨3516020,3799231⟩,
  ⟨3515963,3799179⟩,
  ⟨3515906,3799126⟩,
  ⟨3515848,3799073⟩,
  ⟨3515791,3799021⟩,
  ⟨3515734,3798968⟩,
  ⟨3515677,3798915⟩,
  ⟨3515620,3798863⟩,
  ⟨3515563,3798810⟩,
  ⟨3515506,3798758⟩,
  ⟨3515448,3798705⟩,
  ⟨3515391,3798653⟩,
  ⟨3515334,3798600⟩,
  ⟨3515277,3798547⟩,
  ⟨3515220,3798495⟩,
  ⟨3515163,3798442⟩,
  ⟨3515106,3798390⟩,
  ⟨3515049,3798337⟩,
  ⟨3514992,3798285⟩,
  ⟨3514934,3798232⟩,
  ⟨3514877,3798180⟩
]

theorem screenA213700Block09408_09440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09408 screenA213700Boundary09440 screenA213700Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9408 screenA213700Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09440_09472 : List CellEndpoint := [
  ⟨3514820,3798127⟩,
  ⟨3514763,3798075⟩,
  ⟨3514706,3798022⟩,
  ⟨3514649,3797969⟩,
  ⟨3514592,3797917⟩,
  ⟨3514535,3797864⟩,
  ⟨3514478,3797812⟩,
  ⟨3514421,3797759⟩,
  ⟨3514364,3797707⟩,
  ⟨3514307,3797655⟩,
  ⟨3514250,3797602⟩,
  ⟨3514193,3797550⟩,
  ⟨3514136,3797497⟩,
  ⟨3514079,3797445⟩,
  ⟨3514022,3797392⟩,
  ⟨3513965,3797340⟩,
  ⟨3513908,3797287⟩,
  ⟨3513851,3797235⟩,
  ⟨3513794,3797182⟩,
  ⟨3513737,3797130⟩,
  ⟨3513680,3797078⟩,
  ⟨3513623,3797025⟩,
  ⟨3513566,3796973⟩,
  ⟨3513509,3796920⟩,
  ⟨3513452,3796868⟩,
  ⟨3513395,3796815⟩,
  ⟨3513338,3796763⟩,
  ⟨3513281,3796711⟩,
  ⟨3513224,3796658⟩,
  ⟨3513167,3796606⟩,
  ⟨3513110,3796553⟩,
  ⟨3513053,3796501⟩
]

theorem screenA213700Block09440_09472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09440 screenA213700Boundary09472 screenA213700Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9440 screenA213700Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09472_09504 : List CellEndpoint := [
  ⟨3512997,3796449⟩,
  ⟨3512940,3796396⟩,
  ⟨3512883,3796344⟩,
  ⟨3512826,3796292⟩,
  ⟨3512769,3796239⟩,
  ⟨3512712,3796187⟩,
  ⟨3512655,3796135⟩,
  ⟨3512598,3796082⟩,
  ⟨3512541,3796030⟩,
  ⟨3512485,3795978⟩,
  ⟨3512428,3795925⟩,
  ⟨3512371,3795873⟩,
  ⟨3512314,3795821⟩,
  ⟨3512257,3795768⟩,
  ⟨3512200,3795716⟩,
  ⟨3512143,3795664⟩,
  ⟨3512087,3795611⟩,
  ⟨3512030,3795559⟩,
  ⟨3511973,3795507⟩,
  ⟨3511916,3795455⟩,
  ⟨3511859,3795402⟩,
  ⟨3511803,3795350⟩,
  ⟨3511746,3795298⟩,
  ⟨3511689,3795246⟩,
  ⟨3511632,3795193⟩,
  ⟨3511575,3795141⟩,
  ⟨3511519,3795089⟩,
  ⟨3511462,3795037⟩,
  ⟨3511405,3794984⟩,
  ⟨3511348,3794932⟩,
  ⟨3511292,3794880⟩,
  ⟨3511235,3794828⟩
]

theorem screenA213700Block09472_09504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09472 screenA213700Boundary09504 screenA213700Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9472 screenA213700Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09504_09536 : List CellEndpoint := [
  ⟨3511178,3794775⟩,
  ⟨3511121,3794723⟩,
  ⟨3511064,3794671⟩,
  ⟨3511008,3794619⟩,
  ⟨3510951,3794567⟩,
  ⟨3510894,3794514⟩,
  ⟨3510837,3794462⟩,
  ⟨3510781,3794410⟩,
  ⟨3510724,3794358⟩,
  ⟨3510667,3794306⟩,
  ⟨3510611,3794254⟩,
  ⟨3510554,3794201⟩,
  ⟨3510497,3794149⟩,
  ⟨3510440,3794097⟩,
  ⟨3510384,3794045⟩,
  ⟨3510327,3793993⟩,
  ⟨3510270,3793941⟩,
  ⟨3510214,3793888⟩,
  ⟨3510157,3793836⟩,
  ⟨3510100,3793784⟩,
  ⟨3510044,3793732⟩,
  ⟨3509987,3793680⟩,
  ⟨3509930,3793628⟩,
  ⟨3509874,3793576⟩,
  ⟨3509817,3793524⟩,
  ⟨3509760,3793472⟩,
  ⟨3509704,3793420⟩,
  ⟨3509647,3793367⟩,
  ⟨3509590,3793315⟩,
  ⟨3509534,3793263⟩,
  ⟨3509477,3793211⟩,
  ⟨3509421,3793159⟩
]

theorem screenA213700Block09504_09536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09504 screenA213700Boundary09536 screenA213700Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9504 screenA213700Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09536_09568 : List CellEndpoint := [
  ⟨3509364,3793107⟩,
  ⟨3509307,3793055⟩,
  ⟨3509251,3793003⟩,
  ⟨3509194,3792951⟩,
  ⟨3509138,3792899⟩,
  ⟨3509081,3792847⟩,
  ⟨3509024,3792795⟩,
  ⟨3508968,3792743⟩,
  ⟨3508911,3792691⟩,
  ⟨3508855,3792639⟩,
  ⟨3508798,3792587⟩,
  ⟨3508742,3792535⟩,
  ⟨3508685,3792483⟩,
  ⟨3508628,3792431⟩,
  ⟨3508572,3792379⟩,
  ⟨3508515,3792327⟩,
  ⟨3508459,3792275⟩,
  ⟨3508402,3792223⟩,
  ⟨3508346,3792171⟩,
  ⟨3508289,3792119⟩,
  ⟨3508233,3792067⟩,
  ⟨3508176,3792015⟩,
  ⟨3508120,3791963⟩,
  ⟨3508063,3791911⟩,
  ⟨3508007,3791859⟩,
  ⟨3507950,3791807⟩,
  ⟨3507894,3791755⟩,
  ⟨3507837,3791703⟩,
  ⟨3507781,3791651⟩,
  ⟨3507724,3791599⟩,
  ⟨3507668,3791547⟩,
  ⟨3507611,3791496⟩
]

theorem screenA213700Block09536_09568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09536 screenA213700Boundary09568 screenA213700Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9536 screenA213700Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09568_09600 : List CellEndpoint := [
  ⟨3507555,3791444⟩,
  ⟨3507498,3791392⟩,
  ⟨3507442,3791340⟩,
  ⟨3507386,3791288⟩,
  ⟨3507329,3791236⟩,
  ⟨3507273,3791184⟩,
  ⟨3507216,3791132⟩,
  ⟨3507160,3791080⟩,
  ⟨3507103,3791029⟩,
  ⟨3507047,3790977⟩,
  ⟨3506991,3790925⟩,
  ⟨3506934,3790873⟩,
  ⟨3506878,3790821⟩,
  ⟨3506821,3790769⟩,
  ⟨3506765,3790717⟩,
  ⟨3506709,3790666⟩,
  ⟨3506652,3790614⟩,
  ⟨3506596,3790562⟩,
  ⟨3506540,3790510⟩,
  ⟨3506483,3790458⟩,
  ⟨3506427,3790407⟩,
  ⟨3506371,3790355⟩,
  ⟨3506314,3790303⟩,
  ⟨3506258,3790251⟩,
  ⟨3506202,3790199⟩,
  ⟨3506145,3790148⟩,
  ⟨3506089,3790096⟩,
  ⟨3506033,3790044⟩,
  ⟨3505976,3789992⟩,
  ⟨3505920,3789940⟩,
  ⟨3505864,3789889⟩,
  ⟨3505807,3789837⟩
]

theorem screenA213700Block09568_09600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09568 screenA213700Boundary09600 screenA213700Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9568 screenA213700Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09600_09632 : List CellEndpoint := [
  ⟨3505751,3789785⟩,
  ⟨3505695,3789733⟩,
  ⟨3505638,3789682⟩,
  ⟨3505582,3789630⟩,
  ⟨3505526,3789578⟩,
  ⟨3505470,3789526⟩,
  ⟨3505413,3789475⟩,
  ⟨3505357,3789423⟩,
  ⟨3505301,3789371⟩,
  ⟨3505245,3789320⟩,
  ⟨3505188,3789268⟩,
  ⟨3505132,3789216⟩,
  ⟨3505076,3789164⟩,
  ⟨3505020,3789113⟩,
  ⟨3504963,3789061⟩,
  ⟨3504907,3789009⟩,
  ⟨3504851,3788958⟩,
  ⟨3504795,3788906⟩,
  ⟨3504738,3788854⟩,
  ⟨3504682,3788803⟩,
  ⟨3504626,3788751⟩,
  ⟨3504570,3788699⟩,
  ⟨3504514,3788648⟩,
  ⟨3504457,3788596⟩,
  ⟨3504401,3788544⟩,
  ⟨3504345,3788493⟩,
  ⟨3504289,3788441⟩,
  ⟨3504233,3788390⟩,
  ⟨3504176,3788338⟩,
  ⟨3504120,3788286⟩,
  ⟨3504064,3788235⟩,
  ⟨3504008,3788183⟩
]

theorem screenA213700Block09600_09632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09600 screenA213700Boundary09632 screenA213700Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9600 screenA213700Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09632_09664 : List CellEndpoint := [
  ⟨3503952,3788132⟩,
  ⟨3503896,3788080⟩,
  ⟨3503840,3788028⟩,
  ⟨3503783,3787977⟩,
  ⟨3503727,3787925⟩,
  ⟨3503671,3787874⟩,
  ⟨3503615,3787822⟩,
  ⟨3503559,3787770⟩,
  ⟨3503503,3787719⟩,
  ⟨3503447,3787667⟩,
  ⟨3503391,3787616⟩,
  ⟨3503334,3787564⟩,
  ⟨3503278,3787513⟩,
  ⟨3503222,3787461⟩,
  ⟨3503166,3787410⟩,
  ⟨3503110,3787358⟩,
  ⟨3503054,3787307⟩,
  ⟨3502998,3787255⟩,
  ⟨3502942,3787203⟩,
  ⟨3502886,3787152⟩,
  ⟨3502830,3787100⟩,
  ⟨3502774,3787049⟩,
  ⟨3502718,3786997⟩,
  ⟨3502661,3786946⟩,
  ⟨3502605,3786894⟩,
  ⟨3502549,3786843⟩,
  ⟨3502493,3786792⟩,
  ⟨3502437,3786740⟩,
  ⟨3502381,3786689⟩,
  ⟨3502325,3786637⟩,
  ⟨3502269,3786586⟩,
  ⟨3502213,3786534⟩
]

theorem screenA213700Block09632_09664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09632 screenA213700Boundary09664 screenA213700Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9632 screenA213700Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09664_09696 : List CellEndpoint := [
  ⟨3502157,3786483⟩,
  ⟨3502101,3786431⟩,
  ⟨3502045,3786380⟩,
  ⟨3501989,3786328⟩,
  ⟨3501933,3786277⟩,
  ⟨3501877,3786226⟩,
  ⟨3501821,3786174⟩,
  ⟨3501765,3786123⟩,
  ⟨3501709,3786071⟩,
  ⟨3501653,3786020⟩,
  ⟨3501597,3785968⟩,
  ⟨3501542,3785917⟩,
  ⟨3501486,3785866⟩,
  ⟨3501430,3785814⟩,
  ⟨3501374,3785763⟩,
  ⟨3501318,3785712⟩,
  ⟨3501262,3785660⟩,
  ⟨3501206,3785609⟩,
  ⟨3501150,3785557⟩,
  ⟨3501094,3785506⟩,
  ⟨3501038,3785455⟩,
  ⟨3500982,3785403⟩,
  ⟨3500926,3785352⟩,
  ⟨3500870,3785301⟩,
  ⟨3500815,3785249⟩,
  ⟨3500759,3785198⟩,
  ⟨3500703,3785147⟩,
  ⟨3500647,3785095⟩,
  ⟨3500591,3785044⟩,
  ⟨3500535,3784993⟩,
  ⟨3500479,3784941⟩,
  ⟨3500424,3784890⟩
]

theorem screenA213700Block09664_09696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09664 screenA213700Boundary09696 screenA213700Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9664 screenA213700Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09696_09728 : List CellEndpoint := [
  ⟨3500368,3784839⟩,
  ⟨3500312,3784787⟩,
  ⟨3500256,3784736⟩,
  ⟨3500200,3784685⟩,
  ⟨3500144,3784634⟩,
  ⟨3500088,3784582⟩,
  ⟨3500033,3784531⟩,
  ⟨3499977,3784480⟩,
  ⟨3499921,3784429⟩,
  ⟨3499865,3784377⟩,
  ⟨3499809,3784326⟩,
  ⟨3499754,3784275⟩,
  ⟨3499698,3784223⟩,
  ⟨3499642,3784172⟩,
  ⟨3499586,3784121⟩,
  ⟨3499531,3784070⟩,
  ⟨3499475,3784019⟩,
  ⟨3499419,3783967⟩,
  ⟨3499363,3783916⟩,
  ⟨3499307,3783865⟩,
  ⟨3499252,3783814⟩,
  ⟨3499196,3783762⟩,
  ⟨3499140,3783711⟩,
  ⟨3499084,3783660⟩,
  ⟨3499029,3783609⟩,
  ⟨3498973,3783558⟩,
  ⟨3498917,3783507⟩,
  ⟨3498862,3783455⟩,
  ⟨3498806,3783404⟩,
  ⟨3498750,3783353⟩,
  ⟨3498694,3783302⟩,
  ⟨3498639,3783251⟩
]

theorem screenA213700Block09696_09728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09696 screenA213700Boundary09728 screenA213700Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 9696 screenA213700Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows09216_09280 : List CellEndpoint := screenA213700Rows09216_09248++screenA213700Rows09248_09280
theorem screenA213700Block09216_09280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary09280 screenA213700Rows09216_09280 :=
  screenA213700Block09216_09248.append screenA213700Block09248_09280

def screenA213700Rows09280_09344 : List CellEndpoint := screenA213700Rows09280_09312++screenA213700Rows09312_09344
theorem screenA213700Block09280_09344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09280 screenA213700Boundary09344 screenA213700Rows09280_09344 :=
  screenA213700Block09280_09312.append screenA213700Block09312_09344

def screenA213700Rows09216_09344 : List CellEndpoint := screenA213700Rows09216_09280++screenA213700Rows09280_09344
theorem screenA213700Block09216_09344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary09344 screenA213700Rows09216_09344 :=
  screenA213700Block09216_09280.append screenA213700Block09280_09344

def screenA213700Rows09344_09408 : List CellEndpoint := screenA213700Rows09344_09376++screenA213700Rows09376_09408
theorem screenA213700Block09344_09408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09344 screenA213700Boundary09408 screenA213700Rows09344_09408 :=
  screenA213700Block09344_09376.append screenA213700Block09376_09408

def screenA213700Rows09408_09472 : List CellEndpoint := screenA213700Rows09408_09440++screenA213700Rows09440_09472
theorem screenA213700Block09408_09472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09408 screenA213700Boundary09472 screenA213700Rows09408_09472 :=
  screenA213700Block09408_09440.append screenA213700Block09440_09472

def screenA213700Rows09344_09472 : List CellEndpoint := screenA213700Rows09344_09408++screenA213700Rows09408_09472
theorem screenA213700Block09344_09472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09344 screenA213700Boundary09472 screenA213700Rows09344_09472 :=
  screenA213700Block09344_09408.append screenA213700Block09408_09472

def screenA213700Rows09216_09472 : List CellEndpoint := screenA213700Rows09216_09344++screenA213700Rows09344_09472
theorem screenA213700Block09216_09472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary09472 screenA213700Rows09216_09472 :=
  screenA213700Block09216_09344.append screenA213700Block09344_09472

def screenA213700Rows09472_09536 : List CellEndpoint := screenA213700Rows09472_09504++screenA213700Rows09504_09536
theorem screenA213700Block09472_09536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09472 screenA213700Boundary09536 screenA213700Rows09472_09536 :=
  screenA213700Block09472_09504.append screenA213700Block09504_09536

def screenA213700Rows09536_09600 : List CellEndpoint := screenA213700Rows09536_09568++screenA213700Rows09568_09600
theorem screenA213700Block09536_09600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09536 screenA213700Boundary09600 screenA213700Rows09536_09600 :=
  screenA213700Block09536_09568.append screenA213700Block09568_09600

def screenA213700Rows09472_09600 : List CellEndpoint := screenA213700Rows09472_09536++screenA213700Rows09536_09600
theorem screenA213700Block09472_09600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09472 screenA213700Boundary09600 screenA213700Rows09472_09600 :=
  screenA213700Block09472_09536.append screenA213700Block09536_09600

def screenA213700Rows09600_09664 : List CellEndpoint := screenA213700Rows09600_09632++screenA213700Rows09632_09664
theorem screenA213700Block09600_09664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09600 screenA213700Boundary09664 screenA213700Rows09600_09664 :=
  screenA213700Block09600_09632.append screenA213700Block09632_09664

def screenA213700Rows09664_09728 : List CellEndpoint := screenA213700Rows09664_09696++screenA213700Rows09696_09728
theorem screenA213700Block09664_09728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09664 screenA213700Boundary09728 screenA213700Rows09664_09728 :=
  screenA213700Block09664_09696.append screenA213700Block09696_09728

def screenA213700Rows09600_09728 : List CellEndpoint := screenA213700Rows09600_09664++screenA213700Rows09664_09728
theorem screenA213700Block09600_09728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09600 screenA213700Boundary09728 screenA213700Rows09600_09728 :=
  screenA213700Block09600_09664.append screenA213700Block09664_09728

def screenA213700Rows09472_09728 : List CellEndpoint := screenA213700Rows09472_09600++screenA213700Rows09600_09728
theorem screenA213700Block09472_09728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09472 screenA213700Boundary09728 screenA213700Rows09472_09728 :=
  screenA213700Block09472_09600.append screenA213700Block09600_09728

def screenA213700Rows09216_09728 : List CellEndpoint := screenA213700Rows09216_09472++screenA213700Rows09472_09728
theorem screenA213700Block09216_09728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary09728 screenA213700Rows09216_09728 :=
  screenA213700Block09216_09472.append screenA213700Block09472_09728

end V8.RealModel.ScreenGrid
