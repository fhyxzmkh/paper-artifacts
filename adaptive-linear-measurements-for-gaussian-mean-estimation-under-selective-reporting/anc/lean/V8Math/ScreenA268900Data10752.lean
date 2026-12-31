import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows10752_10784 : List CellEndpoint := [
  ⟨3508936,3793387⟩,
  ⟨3508886,3793341⟩,
  ⟨3508835,3793294⟩,
  ⟨3508785,3793248⟩,
  ⟨3508734,3793202⟩,
  ⟨3508684,3793156⟩,
  ⟨3508633,3793110⟩,
  ⟨3508583,3793064⟩,
  ⟨3508532,3793018⟩,
  ⟨3508482,3792971⟩,
  ⟨3508432,3792925⟩,
  ⟨3508381,3792879⟩,
  ⟨3508331,3792833⟩,
  ⟨3508280,3792787⟩,
  ⟨3508230,3792741⟩,
  ⟨3508179,3792695⟩,
  ⟨3508129,3792649⟩,
  ⟨3508078,3792602⟩,
  ⟨3508028,3792556⟩,
  ⟨3507978,3792510⟩,
  ⟨3507927,3792464⟩,
  ⟨3507877,3792418⟩,
  ⟨3507826,3792372⟩,
  ⟨3507776,3792326⟩,
  ⟨3507726,3792280⟩,
  ⟨3507675,3792234⟩,
  ⟨3507625,3792188⟩,
  ⟨3507574,3792142⟩,
  ⟨3507524,3792096⟩,
  ⟨3507474,3792049⟩,
  ⟨3507423,3792003⟩,
  ⟨3507373,3791957⟩
]

theorem screenA268900Block10752_10784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10752 screenA268900Boundary10784 screenA268900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10752 screenA268900Rows10752_10784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10784_10816 : List CellEndpoint := [
  ⟨3507322,3791911⟩,
  ⟨3507272,3791865⟩,
  ⟨3507222,3791819⟩,
  ⟨3507171,3791773⟩,
  ⟨3507121,3791727⟩,
  ⟨3507071,3791681⟩,
  ⟨3507020,3791635⟩,
  ⟨3506970,3791589⟩,
  ⟨3506920,3791543⟩,
  ⟨3506869,3791497⟩,
  ⟨3506819,3791451⟩,
  ⟨3506769,3791405⟩,
  ⟨3506718,3791359⟩,
  ⟨3506668,3791313⟩,
  ⟨3506618,3791267⟩,
  ⟨3506567,3791221⟩,
  ⟨3506517,3791175⟩,
  ⟨3506467,3791129⟩,
  ⟨3506416,3791083⟩,
  ⟨3506366,3791037⟩,
  ⟨3506316,3790991⟩,
  ⟨3506266,3790945⟩,
  ⟨3506215,3790899⟩,
  ⟨3506165,3790853⟩,
  ⟨3506115,3790807⟩,
  ⟨3506064,3790761⟩,
  ⟨3506014,3790715⟩,
  ⟨3505964,3790669⟩,
  ⟨3505914,3790623⟩,
  ⟨3505863,3790578⟩,
  ⟨3505813,3790532⟩,
  ⟨3505763,3790486⟩
]

theorem screenA268900Block10784_10816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10784 screenA268900Boundary10816 screenA268900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10784 screenA268900Rows10784_10816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10816_10848 : List CellEndpoint := [
  ⟨3505713,3790440⟩,
  ⟨3505662,3790394⟩,
  ⟨3505612,3790348⟩,
  ⟨3505562,3790302⟩,
  ⟨3505512,3790256⟩,
  ⟨3505461,3790210⟩,
  ⟨3505411,3790164⟩,
  ⟨3505361,3790118⟩,
  ⟨3505311,3790072⟩,
  ⟨3505260,3790027⟩,
  ⟨3505210,3789981⟩,
  ⟨3505160,3789935⟩,
  ⟨3505110,3789889⟩,
  ⟨3505060,3789843⟩,
  ⟨3505009,3789797⟩,
  ⟨3504959,3789751⟩,
  ⟨3504909,3789705⟩,
  ⟨3504859,3789660⟩,
  ⟨3504809,3789614⟩,
  ⟨3504758,3789568⟩,
  ⟨3504708,3789522⟩,
  ⟨3504658,3789476⟩,
  ⟨3504608,3789430⟩,
  ⟨3504558,3789384⟩,
  ⟨3504508,3789339⟩,
  ⟨3504457,3789293⟩,
  ⟨3504407,3789247⟩,
  ⟨3504357,3789201⟩,
  ⟨3504307,3789155⟩,
  ⟨3504257,3789109⟩,
  ⟨3504207,3789064⟩,
  ⟨3504156,3789018⟩
]

theorem screenA268900Block10816_10848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10816 screenA268900Boundary10848 screenA268900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10816 screenA268900Rows10816_10848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10848_10880 : List CellEndpoint := [
  ⟨3504106,3788972⟩,
  ⟨3504056,3788926⟩,
  ⟨3504006,3788880⟩,
  ⟨3503956,3788835⟩,
  ⟨3503906,3788789⟩,
  ⟨3503856,3788743⟩,
  ⟨3503805,3788697⟩,
  ⟨3503755,3788651⟩,
  ⟨3503705,3788606⟩,
  ⟨3503655,3788560⟩,
  ⟨3503605,3788514⟩,
  ⟨3503555,3788468⟩,
  ⟨3503505,3788423⟩,
  ⟨3503455,3788377⟩,
  ⟨3503405,3788331⟩,
  ⟨3503355,3788285⟩,
  ⟨3503304,3788240⟩,
  ⟨3503254,3788194⟩,
  ⟨3503204,3788148⟩,
  ⟨3503154,3788102⟩,
  ⟨3503104,3788057⟩,
  ⟨3503054,3788011⟩,
  ⟨3503004,3787965⟩,
  ⟨3502954,3787919⟩,
  ⟨3502904,3787874⟩,
  ⟨3502854,3787828⟩,
  ⟨3502804,3787782⟩,
  ⟨3502754,3787737⟩,
  ⟨3502704,3787691⟩,
  ⟨3502654,3787645⟩,
  ⟨3502604,3787599⟩,
  ⟨3502554,3787554⟩
]

theorem screenA268900Block10848_10880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10848 screenA268900Boundary10880 screenA268900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10848 screenA268900Rows10848_10880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10880_10912 : List CellEndpoint := [
  ⟨3502504,3787508⟩,
  ⟨3502454,3787462⟩,
  ⟨3502404,3787417⟩,
  ⟨3502354,3787371⟩,
  ⟨3502304,3787325⟩,
  ⟨3502254,3787280⟩,
  ⟨3502204,3787234⟩,
  ⟨3502154,3787188⟩,
  ⟨3502104,3787143⟩,
  ⟨3502054,3787097⟩,
  ⟨3502004,3787051⟩,
  ⟨3501954,3787006⟩,
  ⟨3501904,3786960⟩,
  ⟨3501854,3786914⟩,
  ⟨3501804,3786869⟩,
  ⟨3501754,3786823⟩,
  ⟨3501704,3786778⟩,
  ⟨3501654,3786732⟩,
  ⟨3501604,3786686⟩,
  ⟨3501554,3786641⟩,
  ⟨3501504,3786595⟩,
  ⟨3501454,3786549⟩,
  ⟨3501404,3786504⟩,
  ⟨3501354,3786458⟩,
  ⟨3501304,3786413⟩,
  ⟨3501254,3786367⟩,
  ⟨3501204,3786321⟩,
  ⟨3501154,3786276⟩,
  ⟨3501104,3786230⟩,
  ⟨3501055,3786185⟩,
  ⟨3501005,3786139⟩,
  ⟨3500955,3786094⟩
]

theorem screenA268900Block10880_10912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10880 screenA268900Boundary10912 screenA268900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10880 screenA268900Rows10880_10912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10912_10944 : List CellEndpoint := [
  ⟨3500905,3786048⟩,
  ⟨3500855,3786002⟩,
  ⟨3500805,3785957⟩,
  ⟨3500755,3785911⟩,
  ⟨3500705,3785866⟩,
  ⟨3500655,3785820⟩,
  ⟨3500605,3785775⟩,
  ⟨3500556,3785729⟩,
  ⟨3500506,3785683⟩,
  ⟨3500456,3785638⟩,
  ⟨3500406,3785592⟩,
  ⟨3500356,3785547⟩,
  ⟨3500306,3785501⟩,
  ⟨3500256,3785456⟩,
  ⟨3500207,3785410⟩,
  ⟨3500157,3785365⟩,
  ⟨3500107,3785319⟩,
  ⟨3500057,3785274⟩,
  ⟨3500007,3785228⟩,
  ⟨3499957,3785183⟩,
  ⟨3499908,3785137⟩,
  ⟨3499858,3785092⟩,
  ⟨3499808,3785046⟩,
  ⟨3499758,3785001⟩,
  ⟨3499708,3784955⟩,
  ⟨3499658,3784910⟩,
  ⟨3499609,3784864⟩,
  ⟨3499559,3784819⟩,
  ⟨3499509,3784773⟩,
  ⟨3499459,3784728⟩,
  ⟨3499409,3784683⟩,
  ⟨3499360,3784637⟩
]

theorem screenA268900Block10912_10944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10912 screenA268900Boundary10944 screenA268900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10912 screenA268900Rows10912_10944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10944_10976 : List CellEndpoint := [
  ⟨3499310,3784592⟩,
  ⟨3499260,3784546⟩,
  ⟨3499210,3784501⟩,
  ⟨3499161,3784455⟩,
  ⟨3499111,3784410⟩,
  ⟨3499061,3784364⟩,
  ⟨3499011,3784319⟩,
  ⟨3498961,3784274⟩,
  ⟨3498912,3784228⟩,
  ⟨3498862,3784183⟩,
  ⟨3498812,3784137⟩,
  ⟨3498762,3784092⟩,
  ⟨3498713,3784046⟩,
  ⟨3498663,3784001⟩,
  ⟨3498613,3783956⟩,
  ⟨3498564,3783910⟩,
  ⟨3498514,3783865⟩,
  ⟨3498464,3783819⟩,
  ⟨3498414,3783774⟩,
  ⟨3498365,3783729⟩,
  ⟨3498315,3783683⟩,
  ⟨3498265,3783638⟩,
  ⟨3498215,3783593⟩,
  ⟨3498166,3783547⟩,
  ⟨3498116,3783502⟩,
  ⟨3498066,3783456⟩,
  ⟨3498017,3783411⟩,
  ⟨3497967,3783366⟩,
  ⟨3497917,3783320⟩,
  ⟨3497868,3783275⟩,
  ⟨3497818,3783230⟩,
  ⟨3497768,3783184⟩
]

theorem screenA268900Block10944_10976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10944 screenA268900Boundary10976 screenA268900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10944 screenA268900Rows10944_10976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10976_11008 : List CellEndpoint := [
  ⟨3497719,3783139⟩,
  ⟨3497669,3783094⟩,
  ⟨3497619,3783048⟩,
  ⟨3497569,3783003⟩,
  ⟨3497520,3782958⟩,
  ⟨3497470,3782912⟩,
  ⟨3497420,3782867⟩,
  ⟨3497371,3782822⟩,
  ⟨3497321,3782776⟩,
  ⟨3497272,3782731⟩,
  ⟨3497222,3782686⟩,
  ⟨3497172,3782641⟩,
  ⟨3497123,3782595⟩,
  ⟨3497073,3782550⟩,
  ⟨3497023,3782505⟩,
  ⟨3496974,3782459⟩,
  ⟨3496924,3782414⟩,
  ⟨3496874,3782369⟩,
  ⟨3496825,3782324⟩,
  ⟨3496775,3782278⟩,
  ⟨3496726,3782233⟩,
  ⟨3496676,3782188⟩,
  ⟨3496626,3782143⟩,
  ⟨3496577,3782097⟩,
  ⟨3496527,3782052⟩,
  ⟨3496478,3782007⟩,
  ⟨3496428,3781962⟩,
  ⟨3496378,3781916⟩,
  ⟨3496329,3781871⟩,
  ⟨3496279,3781826⟩,
  ⟨3496230,3781781⟩,
  ⟨3496180,3781735⟩
]

theorem screenA268900Block10976_11008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10976 screenA268900Boundary11008 screenA268900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10976 screenA268900Rows10976_11008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10752_10816 : List CellEndpoint := screenA268900Rows10752_10784++screenA268900Rows10784_10816
theorem screenA268900Block10752_10816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10752 screenA268900Boundary10816 screenA268900Rows10752_10816 :=
  screenA268900Block10752_10784.append screenA268900Block10784_10816

def screenA268900Rows10816_10880 : List CellEndpoint := screenA268900Rows10816_10848++screenA268900Rows10848_10880
theorem screenA268900Block10816_10880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10816 screenA268900Boundary10880 screenA268900Rows10816_10880 :=
  screenA268900Block10816_10848.append screenA268900Block10848_10880

def screenA268900Rows10752_10880 : List CellEndpoint := screenA268900Rows10752_10816++screenA268900Rows10816_10880
theorem screenA268900Block10752_10880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10752 screenA268900Boundary10880 screenA268900Rows10752_10880 :=
  screenA268900Block10752_10816.append screenA268900Block10816_10880

def screenA268900Rows10880_10944 : List CellEndpoint := screenA268900Rows10880_10912++screenA268900Rows10912_10944
theorem screenA268900Block10880_10944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10880 screenA268900Boundary10944 screenA268900Rows10880_10944 :=
  screenA268900Block10880_10912.append screenA268900Block10912_10944

def screenA268900Rows10944_11008 : List CellEndpoint := screenA268900Rows10944_10976++screenA268900Rows10976_11008
theorem screenA268900Block10944_11008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10944 screenA268900Boundary11008 screenA268900Rows10944_11008 :=
  screenA268900Block10944_10976.append screenA268900Block10976_11008

def screenA268900Rows10880_11008 : List CellEndpoint := screenA268900Rows10880_10944++screenA268900Rows10944_11008
theorem screenA268900Block10880_11008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10880 screenA268900Boundary11008 screenA268900Rows10880_11008 :=
  screenA268900Block10880_10944.append screenA268900Block10944_11008

def screenA268900Rows10752_11008 : List CellEndpoint := screenA268900Rows10752_10880++screenA268900Rows10880_11008
theorem screenA268900Block10752_11008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10752 screenA268900Boundary11008 screenA268900Rows10752_11008 :=
  screenA268900Block10752_10880.append screenA268900Block10880_11008

end V8.RealModel.ScreenGrid
