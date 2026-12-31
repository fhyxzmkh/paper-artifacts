import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows14336_14368 : List CellEndpoint := [
  ⟨3547443,3833972⟩,
  ⟨3547405,3833938⟩,
  ⟨3547367,3833904⟩,
  ⟨3547328,3833869⟩,
  ⟨3547290,3833835⟩,
  ⟨3547252,3833801⟩,
  ⟨3547213,3833767⟩,
  ⟨3547175,3833732⟩,
  ⟨3547136,3833698⟩,
  ⟨3547098,3833664⟩,
  ⟨3547060,3833630⟩,
  ⟨3547021,3833595⟩,
  ⟨3546983,3833561⟩,
  ⟨3546945,3833527⟩,
  ⟨3546906,3833492⟩,
  ⟨3546868,3833458⟩,
  ⟨3546829,3833424⟩,
  ⟨3546791,3833390⟩,
  ⟨3546753,3833355⟩,
  ⟨3546714,3833321⟩,
  ⟨3546676,3833287⟩,
  ⟨3546638,3833253⟩,
  ⟨3546599,3833218⟩,
  ⟨3546561,3833184⟩,
  ⟨3546523,3833150⟩,
  ⟨3546484,3833116⟩,
  ⟨3546446,3833081⟩,
  ⟨3546408,3833047⟩,
  ⟨3546369,3833013⟩,
  ⟨3546331,3832979⟩,
  ⟨3546293,3832944⟩,
  ⟨3546254,3832910⟩
]

theorem screenA537900Block14336_14368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary14368 screenA537900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14336 screenA537900Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14368_14400 : List CellEndpoint := [
  ⟨3546216,3832876⟩,
  ⟨3546178,3832842⟩,
  ⟨3546139,3832807⟩,
  ⟨3546101,3832773⟩,
  ⟨3546063,3832739⟩,
  ⟨3546024,3832705⟩,
  ⟨3545986,3832671⟩,
  ⟨3545948,3832636⟩,
  ⟨3545909,3832602⟩,
  ⟨3545871,3832568⟩,
  ⟨3545833,3832534⟩,
  ⟨3545794,3832500⟩,
  ⟨3545756,3832465⟩,
  ⟨3545718,3832431⟩,
  ⟨3545679,3832397⟩,
  ⟨3545641,3832363⟩,
  ⟨3545603,3832329⟩,
  ⟨3545565,3832294⟩,
  ⟨3545526,3832260⟩,
  ⟨3545488,3832226⟩,
  ⟨3545450,3832192⟩,
  ⟨3545411,3832158⟩,
  ⟨3545373,3832123⟩,
  ⟨3545335,3832089⟩,
  ⟨3545297,3832055⟩,
  ⟨3545258,3832021⟩,
  ⟨3545220,3831987⟩,
  ⟨3545182,3831952⟩,
  ⟨3545143,3831918⟩,
  ⟨3545105,3831884⟩,
  ⟨3545067,3831850⟩,
  ⟨3545029,3831816⟩
]

theorem screenA537900Block14368_14400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14368 screenA537900Boundary14400 screenA537900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14368 screenA537900Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14400_14432 : List CellEndpoint := [
  ⟨3544990,3831782⟩,
  ⟨3544952,3831747⟩,
  ⟨3544914,3831713⟩,
  ⟨3544876,3831679⟩,
  ⟨3544837,3831645⟩,
  ⟨3544799,3831611⟩,
  ⟨3544761,3831577⟩,
  ⟨3544723,3831543⟩,
  ⟨3544684,3831508⟩,
  ⟨3544646,3831474⟩,
  ⟨3544608,3831440⟩,
  ⟨3544570,3831406⟩,
  ⟨3544531,3831372⟩,
  ⟨3544493,3831338⟩,
  ⟨3544455,3831304⟩,
  ⟨3544417,3831269⟩,
  ⟨3544378,3831235⟩,
  ⟨3544340,3831201⟩,
  ⟨3544302,3831167⟩,
  ⟨3544264,3831133⟩,
  ⟨3544226,3831099⟩,
  ⟨3544187,3831065⟩,
  ⟨3544149,3831031⟩,
  ⟨3544111,3830996⟩,
  ⟨3544073,3830962⟩,
  ⟨3544034,3830928⟩,
  ⟨3543996,3830894⟩,
  ⟨3543958,3830860⟩,
  ⟨3543920,3830826⟩,
  ⟨3543882,3830792⟩,
  ⟨3543843,3830758⟩,
  ⟨3543805,3830724⟩
]

theorem screenA537900Block14400_14432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14400 screenA537900Boundary14432 screenA537900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14400 screenA537900Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14432_14464 : List CellEndpoint := [
  ⟨3543767,3830690⟩,
  ⟨3543729,3830655⟩,
  ⟨3543691,3830621⟩,
  ⟨3543652,3830587⟩,
  ⟨3543614,3830553⟩,
  ⟨3543576,3830519⟩,
  ⟨3543538,3830485⟩,
  ⟨3543500,3830451⟩,
  ⟨3543462,3830417⟩,
  ⟨3543423,3830383⟩,
  ⟨3543385,3830349⟩,
  ⟨3543347,3830315⟩,
  ⟨3543309,3830281⟩,
  ⟨3543271,3830246⟩,
  ⟨3543233,3830212⟩,
  ⟨3543194,3830178⟩,
  ⟨3543156,3830144⟩,
  ⟨3543118,3830110⟩,
  ⟨3543080,3830076⟩,
  ⟨3543042,3830042⟩,
  ⟨3543004,3830008⟩,
  ⟨3542965,3829974⟩,
  ⟨3542927,3829940⟩,
  ⟨3542889,3829906⟩,
  ⟨3542851,3829872⟩,
  ⟨3542813,3829838⟩,
  ⟨3542775,3829804⟩,
  ⟨3542737,3829770⟩,
  ⟨3542698,3829736⟩,
  ⟨3542660,3829702⟩,
  ⟨3542622,3829668⟩,
  ⟨3542584,3829634⟩
]

theorem screenA537900Block14432_14464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14432 screenA537900Boundary14464 screenA537900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14432 screenA537900Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14464_14496 : List CellEndpoint := [
  ⟨3542546,3829600⟩,
  ⟨3542508,3829565⟩,
  ⟨3542470,3829531⟩,
  ⟨3542432,3829497⟩,
  ⟨3542393,3829463⟩,
  ⟨3542355,3829429⟩,
  ⟨3542317,3829395⟩,
  ⟨3542279,3829361⟩,
  ⟨3542241,3829327⟩,
  ⟨3542203,3829293⟩,
  ⟨3542165,3829259⟩,
  ⟨3542127,3829225⟩,
  ⟨3542089,3829191⟩,
  ⟨3542050,3829157⟩,
  ⟨3542012,3829123⟩,
  ⟨3541974,3829089⟩,
  ⟨3541936,3829055⟩,
  ⟨3541898,3829021⟩,
  ⟨3541860,3828987⟩,
  ⟨3541822,3828953⟩,
  ⟨3541784,3828919⟩,
  ⟨3541746,3828885⟩,
  ⟨3541708,3828851⟩,
  ⟨3541670,3828817⟩,
  ⟨3541631,3828783⟩,
  ⟨3541593,3828749⟩,
  ⟨3541555,3828715⟩,
  ⟨3541517,3828681⟩,
  ⟨3541479,3828648⟩,
  ⟨3541441,3828614⟩,
  ⟨3541403,3828580⟩,
  ⟨3541365,3828546⟩
]

theorem screenA537900Block14464_14496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14464 screenA537900Boundary14496 screenA537900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14464 screenA537900Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14496_14528 : List CellEndpoint := [
  ⟨3541327,3828512⟩,
  ⟨3541289,3828478⟩,
  ⟨3541251,3828444⟩,
  ⟨3541213,3828410⟩,
  ⟨3541175,3828376⟩,
  ⟨3541137,3828342⟩,
  ⟨3541099,3828308⟩,
  ⟨3541061,3828274⟩,
  ⟨3541022,3828240⟩,
  ⟨3540984,3828206⟩,
  ⟨3540946,3828172⟩,
  ⟨3540908,3828138⟩,
  ⟨3540870,3828104⟩,
  ⟨3540832,3828070⟩,
  ⟨3540794,3828036⟩,
  ⟨3540756,3828002⟩,
  ⟨3540718,3827969⟩,
  ⟨3540680,3827935⟩,
  ⟨3540642,3827901⟩,
  ⟨3540604,3827867⟩,
  ⟨3540566,3827833⟩,
  ⟨3540528,3827799⟩,
  ⟨3540490,3827765⟩,
  ⟨3540452,3827731⟩,
  ⟨3540414,3827697⟩,
  ⟨3540376,3827663⟩,
  ⟨3540338,3827629⟩,
  ⟨3540300,3827595⟩,
  ⟨3540262,3827562⟩,
  ⟨3540224,3827528⟩,
  ⟨3540186,3827494⟩,
  ⟨3540148,3827460⟩
]

theorem screenA537900Block14496_14528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14496 screenA537900Boundary14528 screenA537900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14496 screenA537900Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14528_14560 : List CellEndpoint := [
  ⟨3540110,3827426⟩,
  ⟨3540072,3827392⟩,
  ⟨3540034,3827358⟩,
  ⟨3539996,3827324⟩,
  ⟨3539958,3827290⟩,
  ⟨3539920,3827256⟩,
  ⟨3539882,3827223⟩,
  ⟨3539844,3827189⟩,
  ⟨3539806,3827155⟩,
  ⟨3539768,3827121⟩,
  ⟨3539730,3827087⟩,
  ⟨3539692,3827053⟩,
  ⟨3539654,3827019⟩,
  ⟨3539616,3826985⟩,
  ⟨3539578,3826952⟩,
  ⟨3539540,3826918⟩,
  ⟨3539502,3826884⟩,
  ⟨3539464,3826850⟩,
  ⟨3539426,3826816⟩,
  ⟨3539388,3826782⟩,
  ⟨3539350,3826748⟩,
  ⟨3539312,3826715⟩,
  ⟨3539274,3826681⟩,
  ⟨3539236,3826647⟩,
  ⟨3539198,3826613⟩,
  ⟨3539160,3826579⟩,
  ⟨3539122,3826545⟩,
  ⟨3539084,3826511⟩,
  ⟨3539047,3826478⟩,
  ⟨3539009,3826444⟩,
  ⟨3538971,3826410⟩,
  ⟨3538933,3826376⟩
]

theorem screenA537900Block14528_14560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14528 screenA537900Boundary14560 screenA537900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14528 screenA537900Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14560_14592 : List CellEndpoint := [
  ⟨3538895,3826342⟩,
  ⟨3538857,3826308⟩,
  ⟨3538819,3826275⟩,
  ⟨3538781,3826241⟩,
  ⟨3538743,3826207⟩,
  ⟨3538705,3826173⟩,
  ⟨3538667,3826139⟩,
  ⟨3538629,3826106⟩,
  ⟨3538591,3826072⟩,
  ⟨3538553,3826038⟩,
  ⟨3538516,3826004⟩,
  ⟨3538478,3825970⟩,
  ⟨3538440,3825936⟩,
  ⟨3538402,3825903⟩,
  ⟨3538364,3825869⟩,
  ⟨3538326,3825835⟩,
  ⟨3538288,3825801⟩,
  ⟨3538250,3825767⟩,
  ⟨3538212,3825734⟩,
  ⟨3538174,3825700⟩,
  ⟨3538136,3825666⟩,
  ⟨3538099,3825632⟩,
  ⟨3538061,3825599⟩,
  ⟨3538023,3825565⟩,
  ⟨3537985,3825531⟩,
  ⟨3537947,3825497⟩,
  ⟨3537909,3825463⟩,
  ⟨3537871,3825430⟩,
  ⟨3537833,3825396⟩,
  ⟨3537796,3825362⟩,
  ⟨3537758,3825328⟩,
  ⟨3537720,3825295⟩
]

theorem screenA537900Block14560_14592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14560 screenA537900Boundary14592 screenA537900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14560 screenA537900Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14592_14624 : List CellEndpoint := [
  ⟨3537682,3825261⟩,
  ⟨3537644,3825227⟩,
  ⟨3537606,3825193⟩,
  ⟨3537568,3825159⟩,
  ⟨3537530,3825126⟩,
  ⟨3537493,3825092⟩,
  ⟨3537455,3825058⟩,
  ⟨3537417,3825024⟩,
  ⟨3537379,3824991⟩,
  ⟨3537341,3824957⟩,
  ⟨3537303,3824923⟩,
  ⟨3537265,3824889⟩,
  ⟨3537228,3824856⟩,
  ⟨3537190,3824822⟩,
  ⟨3537152,3824788⟩,
  ⟨3537114,3824755⟩,
  ⟨3537076,3824721⟩,
  ⟨3537038,3824687⟩,
  ⟨3537001,3824653⟩,
  ⟨3536963,3824620⟩,
  ⟨3536925,3824586⟩,
  ⟨3536887,3824552⟩,
  ⟨3536849,3824518⟩,
  ⟨3536811,3824485⟩,
  ⟨3536774,3824451⟩,
  ⟨3536736,3824417⟩,
  ⟨3536698,3824384⟩,
  ⟨3536660,3824350⟩,
  ⟨3536622,3824316⟩,
  ⟨3536585,3824282⟩,
  ⟨3536547,3824249⟩,
  ⟨3536509,3824215⟩
]

theorem screenA537900Block14592_14624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14592 screenA537900Boundary14624 screenA537900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14592 screenA537900Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14624_14656 : List CellEndpoint := [
  ⟨3536471,3824181⟩,
  ⟨3536433,3824148⟩,
  ⟨3536396,3824114⟩,
  ⟨3536358,3824080⟩,
  ⟨3536320,3824047⟩,
  ⟨3536282,3824013⟩,
  ⟨3536244,3823979⟩,
  ⟨3536207,3823945⟩,
  ⟨3536169,3823912⟩,
  ⟨3536131,3823878⟩,
  ⟨3536093,3823844⟩,
  ⟨3536056,3823811⟩,
  ⟨3536018,3823777⟩,
  ⟨3535980,3823743⟩,
  ⟨3535942,3823710⟩,
  ⟨3535904,3823676⟩,
  ⟨3535867,3823642⟩,
  ⟨3535829,3823609⟩,
  ⟨3535791,3823575⟩,
  ⟨3535753,3823541⟩,
  ⟨3535716,3823508⟩,
  ⟨3535678,3823474⟩,
  ⟨3535640,3823440⟩,
  ⟨3535602,3823407⟩,
  ⟨3535565,3823373⟩,
  ⟨3535527,3823339⟩,
  ⟨3535489,3823306⟩,
  ⟨3535451,3823272⟩,
  ⟨3535414,3823239⟩,
  ⟨3535376,3823205⟩,
  ⟨3535338,3823171⟩,
  ⟨3535300,3823138⟩
]

theorem screenA537900Block14624_14656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14624 screenA537900Boundary14656 screenA537900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14624 screenA537900Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14656_14688 : List CellEndpoint := [
  ⟨3535263,3823104⟩,
  ⟨3535225,3823070⟩,
  ⟨3535187,3823037⟩,
  ⟨3535149,3823003⟩,
  ⟨3535112,3822969⟩,
  ⟨3535074,3822936⟩,
  ⟨3535036,3822902⟩,
  ⟨3534998,3822869⟩,
  ⟨3534961,3822835⟩,
  ⟨3534923,3822801⟩,
  ⟨3534885,3822768⟩,
  ⟨3534848,3822734⟩,
  ⟨3534810,3822701⟩,
  ⟨3534772,3822667⟩,
  ⟨3534734,3822633⟩,
  ⟨3534697,3822600⟩,
  ⟨3534659,3822566⟩,
  ⟨3534621,3822533⟩,
  ⟨3534584,3822499⟩,
  ⟨3534546,3822465⟩,
  ⟨3534508,3822432⟩,
  ⟨3534470,3822398⟩,
  ⟨3534433,3822365⟩,
  ⟨3534395,3822331⟩,
  ⟨3534357,3822297⟩,
  ⟨3534320,3822264⟩,
  ⟨3534282,3822230⟩,
  ⟨3534244,3822197⟩,
  ⟨3534207,3822163⟩,
  ⟨3534169,3822129⟩,
  ⟨3534131,3822096⟩,
  ⟨3534093,3822062⟩
]

theorem screenA537900Block14656_14688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14656 screenA537900Boundary14688 screenA537900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14656 screenA537900Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14688_14720 : List CellEndpoint := [
  ⟨3534056,3822029⟩,
  ⟨3534018,3821995⟩,
  ⟨3533980,3821962⟩,
  ⟨3533943,3821928⟩,
  ⟨3533905,3821894⟩,
  ⟨3533867,3821861⟩,
  ⟨3533830,3821827⟩,
  ⟨3533792,3821794⟩,
  ⟨3533754,3821760⟩,
  ⟨3533717,3821727⟩,
  ⟨3533679,3821693⟩,
  ⟨3533641,3821660⟩,
  ⟨3533604,3821626⟩,
  ⟨3533566,3821593⟩,
  ⟨3533528,3821559⟩,
  ⟨3533491,3821525⟩,
  ⟨3533453,3821492⟩,
  ⟨3533416,3821458⟩,
  ⟨3533378,3821425⟩,
  ⟨3533340,3821391⟩,
  ⟨3533303,3821358⟩,
  ⟨3533265,3821324⟩,
  ⟨3533227,3821291⟩,
  ⟨3533190,3821257⟩,
  ⟨3533152,3821224⟩,
  ⟨3533114,3821190⟩,
  ⟨3533077,3821157⟩,
  ⟨3533039,3821123⟩,
  ⟨3533002,3821090⟩,
  ⟨3532964,3821056⟩,
  ⟨3532926,3821023⟩,
  ⟨3532889,3820989⟩
]

theorem screenA537900Block14688_14720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14688 screenA537900Boundary14720 screenA537900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14688 screenA537900Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14720_14752 : List CellEndpoint := [
  ⟨3532851,3820956⟩,
  ⟨3532813,3820922⟩,
  ⟨3532776,3820889⟩,
  ⟨3532738,3820855⟩,
  ⟨3532701,3820822⟩,
  ⟨3532663,3820788⟩,
  ⟨3532625,3820755⟩,
  ⟨3532588,3820721⟩,
  ⟨3532550,3820688⟩,
  ⟨3532513,3820654⟩,
  ⟨3532475,3820621⟩,
  ⟨3532437,3820587⟩,
  ⟨3532400,3820554⟩,
  ⟨3532362,3820520⟩,
  ⟨3532325,3820487⟩,
  ⟨3532287,3820453⟩,
  ⟨3532249,3820420⟩,
  ⟨3532212,3820386⟩,
  ⟨3532174,3820353⟩,
  ⟨3532137,3820319⟩,
  ⟨3532099,3820286⟩,
  ⟨3532062,3820252⟩,
  ⟨3532024,3820219⟩,
  ⟨3531986,3820185⟩,
  ⟨3531949,3820152⟩,
  ⟨3531911,3820119⟩,
  ⟨3531874,3820085⟩,
  ⟨3531836,3820052⟩,
  ⟨3531799,3820018⟩,
  ⟨3531761,3819985⟩,
  ⟨3531724,3819951⟩,
  ⟨3531686,3819918⟩
]

theorem screenA537900Block14720_14752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14720 screenA537900Boundary14752 screenA537900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14720 screenA537900Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14752_14784 : List CellEndpoint := [
  ⟨3531648,3819884⟩,
  ⟨3531611,3819851⟩,
  ⟨3531573,3819818⟩,
  ⟨3531536,3819784⟩,
  ⟨3531498,3819751⟩,
  ⟨3531461,3819717⟩,
  ⟨3531423,3819684⟩,
  ⟨3531386,3819650⟩,
  ⟨3531348,3819617⟩,
  ⟨3531311,3819584⟩,
  ⟨3531273,3819550⟩,
  ⟨3531236,3819517⟩,
  ⟨3531198,3819483⟩,
  ⟨3531160,3819450⟩,
  ⟨3531123,3819416⟩,
  ⟨3531085,3819383⟩,
  ⟨3531048,3819350⟩,
  ⟨3531010,3819316⟩,
  ⟨3530973,3819283⟩,
  ⟨3530935,3819249⟩,
  ⟨3530898,3819216⟩,
  ⟨3530860,3819183⟩,
  ⟨3530823,3819149⟩,
  ⟨3530785,3819116⟩,
  ⟨3530748,3819082⟩,
  ⟨3530710,3819049⟩,
  ⟨3530673,3819016⟩,
  ⟨3530635,3818982⟩,
  ⟨3530598,3818949⟩,
  ⟨3530560,3818915⟩,
  ⟨3530523,3818882⟩,
  ⟨3530485,3818849⟩
]

theorem screenA537900Block14752_14784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14752 screenA537900Boundary14784 screenA537900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14752 screenA537900Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14784_14816 : List CellEndpoint := [
  ⟨3530448,3818815⟩,
  ⟨3530410,3818782⟩,
  ⟨3530373,3818749⟩,
  ⟨3530335,3818715⟩,
  ⟨3530298,3818682⟩,
  ⟨3530260,3818648⟩,
  ⟨3530223,3818615⟩,
  ⟨3530186,3818582⟩,
  ⟨3530148,3818548⟩,
  ⟨3530111,3818515⟩,
  ⟨3530073,3818482⟩,
  ⟨3530036,3818448⟩,
  ⟨3529998,3818415⟩,
  ⟨3529961,3818382⟩,
  ⟨3529923,3818348⟩,
  ⟨3529886,3818315⟩,
  ⟨3529848,3818282⟩,
  ⟨3529811,3818248⟩,
  ⟨3529773,3818215⟩,
  ⟨3529736,3818182⟩,
  ⟨3529699,3818148⟩,
  ⟨3529661,3818115⟩,
  ⟨3529624,3818082⟩,
  ⟨3529586,3818048⟩,
  ⟨3529549,3818015⟩,
  ⟨3529511,3817982⟩,
  ⟨3529474,3817948⟩,
  ⟨3529436,3817915⟩,
  ⟨3529399,3817882⟩,
  ⟨3529362,3817848⟩,
  ⟨3529324,3817815⟩,
  ⟨3529287,3817782⟩
]

theorem screenA537900Block14784_14816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14784 screenA537900Boundary14816 screenA537900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14784 screenA537900Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14816_14848 : List CellEndpoint := [
  ⟨3529249,3817748⟩,
  ⟨3529212,3817715⟩,
  ⟨3529175,3817682⟩,
  ⟨3529137,3817648⟩,
  ⟨3529100,3817615⟩,
  ⟨3529062,3817582⟩,
  ⟨3529025,3817548⟩,
  ⟨3528987,3817515⟩,
  ⟨3528950,3817482⟩,
  ⟨3528913,3817449⟩,
  ⟨3528875,3817415⟩,
  ⟨3528838,3817382⟩,
  ⟨3528800,3817349⟩,
  ⟨3528763,3817315⟩,
  ⟨3528726,3817282⟩,
  ⟨3528688,3817249⟩,
  ⟨3528651,3817216⟩,
  ⟨3528613,3817182⟩,
  ⟨3528576,3817149⟩,
  ⟨3528539,3817116⟩,
  ⟨3528501,3817082⟩,
  ⟨3528464,3817049⟩,
  ⟨3528426,3817016⟩,
  ⟨3528389,3816983⟩,
  ⟨3528352,3816949⟩,
  ⟨3528314,3816916⟩,
  ⟨3528277,3816883⟩,
  ⟨3528240,3816850⟩,
  ⟨3528202,3816816⟩,
  ⟨3528165,3816783⟩,
  ⟨3528127,3816750⟩,
  ⟨3528090,3816717⟩
]

theorem screenA537900Block14816_14848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14816 screenA537900Boundary14848 screenA537900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14816 screenA537900Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14336_14400 : List CellEndpoint := screenA537900Rows14336_14368++screenA537900Rows14368_14400
theorem screenA537900Block14336_14400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary14400 screenA537900Rows14336_14400 :=
  screenA537900Block14336_14368.append screenA537900Block14368_14400

def screenA537900Rows14400_14464 : List CellEndpoint := screenA537900Rows14400_14432++screenA537900Rows14432_14464
theorem screenA537900Block14400_14464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14400 screenA537900Boundary14464 screenA537900Rows14400_14464 :=
  screenA537900Block14400_14432.append screenA537900Block14432_14464

def screenA537900Rows14336_14464 : List CellEndpoint := screenA537900Rows14336_14400++screenA537900Rows14400_14464
theorem screenA537900Block14336_14464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary14464 screenA537900Rows14336_14464 :=
  screenA537900Block14336_14400.append screenA537900Block14400_14464

def screenA537900Rows14464_14528 : List CellEndpoint := screenA537900Rows14464_14496++screenA537900Rows14496_14528
theorem screenA537900Block14464_14528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14464 screenA537900Boundary14528 screenA537900Rows14464_14528 :=
  screenA537900Block14464_14496.append screenA537900Block14496_14528

def screenA537900Rows14528_14592 : List CellEndpoint := screenA537900Rows14528_14560++screenA537900Rows14560_14592
theorem screenA537900Block14528_14592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14528 screenA537900Boundary14592 screenA537900Rows14528_14592 :=
  screenA537900Block14528_14560.append screenA537900Block14560_14592

def screenA537900Rows14464_14592 : List CellEndpoint := screenA537900Rows14464_14528++screenA537900Rows14528_14592
theorem screenA537900Block14464_14592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14464 screenA537900Boundary14592 screenA537900Rows14464_14592 :=
  screenA537900Block14464_14528.append screenA537900Block14528_14592

def screenA537900Rows14336_14592 : List CellEndpoint := screenA537900Rows14336_14464++screenA537900Rows14464_14592
theorem screenA537900Block14336_14592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary14592 screenA537900Rows14336_14592 :=
  screenA537900Block14336_14464.append screenA537900Block14464_14592

def screenA537900Rows14592_14656 : List CellEndpoint := screenA537900Rows14592_14624++screenA537900Rows14624_14656
theorem screenA537900Block14592_14656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14592 screenA537900Boundary14656 screenA537900Rows14592_14656 :=
  screenA537900Block14592_14624.append screenA537900Block14624_14656

def screenA537900Rows14656_14720 : List CellEndpoint := screenA537900Rows14656_14688++screenA537900Rows14688_14720
theorem screenA537900Block14656_14720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14656 screenA537900Boundary14720 screenA537900Rows14656_14720 :=
  screenA537900Block14656_14688.append screenA537900Block14688_14720

def screenA537900Rows14592_14720 : List CellEndpoint := screenA537900Rows14592_14656++screenA537900Rows14656_14720
theorem screenA537900Block14592_14720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14592 screenA537900Boundary14720 screenA537900Rows14592_14720 :=
  screenA537900Block14592_14656.append screenA537900Block14656_14720

def screenA537900Rows14720_14784 : List CellEndpoint := screenA537900Rows14720_14752++screenA537900Rows14752_14784
theorem screenA537900Block14720_14784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14720 screenA537900Boundary14784 screenA537900Rows14720_14784 :=
  screenA537900Block14720_14752.append screenA537900Block14752_14784

def screenA537900Rows14784_14848 : List CellEndpoint := screenA537900Rows14784_14816++screenA537900Rows14816_14848
theorem screenA537900Block14784_14848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14784 screenA537900Boundary14848 screenA537900Rows14784_14848 :=
  screenA537900Block14784_14816.append screenA537900Block14816_14848

def screenA537900Rows14720_14848 : List CellEndpoint := screenA537900Rows14720_14784++screenA537900Rows14784_14848
theorem screenA537900Block14720_14848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14720 screenA537900Boundary14848 screenA537900Rows14720_14848 :=
  screenA537900Block14720_14784.append screenA537900Block14784_14848

def screenA537900Rows14592_14848 : List CellEndpoint := screenA537900Rows14592_14720++screenA537900Rows14720_14848
theorem screenA537900Block14592_14848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14592 screenA537900Boundary14848 screenA537900Rows14592_14848 :=
  screenA537900Block14592_14720.append screenA537900Block14720_14848

def screenA537900Rows14336_14848 : List CellEndpoint := screenA537900Rows14336_14592++screenA537900Rows14592_14848
theorem screenA537900Block14336_14848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary14848 screenA537900Rows14336_14848 :=
  screenA537900Block14336_14592.append screenA537900Block14592_14848

end V8.RealModel.ScreenGrid
