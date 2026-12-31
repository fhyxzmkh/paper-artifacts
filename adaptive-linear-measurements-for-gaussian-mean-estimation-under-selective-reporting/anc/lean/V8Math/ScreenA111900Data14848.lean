import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows14848_14880 : List CellEndpoint := [
  ⟨3055328,3382984⟩,
  ⟨3055285,3382947⟩,
  ⟨3055242,3382910⟩,
  ⟨3055199,3382873⟩,
  ⟨3055156,3382836⟩,
  ⟨3055113,3382799⟩,
  ⟨3055071,3382762⟩,
  ⟨3055028,3382725⟩,
  ⟨3054985,3382688⟩,
  ⟨3054942,3382651⟩,
  ⟨3054899,3382614⟩,
  ⟨3054856,3382577⟩,
  ⟨3054813,3382540⟩,
  ⟨3054770,3382503⟩,
  ⟨3054727,3382466⟩,
  ⟨3054684,3382429⟩,
  ⟨3054642,3382392⟩,
  ⟨3054599,3382355⟩,
  ⟨3054556,3382318⟩,
  ⟨3054513,3382281⟩,
  ⟨3054470,3382244⟩,
  ⟨3054427,3382207⟩,
  ⟨3054384,3382170⟩,
  ⟨3054341,3382134⟩,
  ⟨3054299,3382097⟩,
  ⟨3054256,3382060⟩,
  ⟨3054213,3382023⟩,
  ⟨3054170,3381986⟩,
  ⟨3054127,3381949⟩,
  ⟨3054084,3381912⟩,
  ⟨3054041,3381875⟩,
  ⟨3053998,3381838⟩
]

theorem screenA111900Block14848_14880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14848 screenA111900Boundary14880 screenA111900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14848 screenA111900Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14880_14912 : List CellEndpoint := [
  ⟨3053956,3381801⟩,
  ⟨3053913,3381764⟩,
  ⟨3053870,3381727⟩,
  ⟨3053827,3381690⟩,
  ⟨3053784,3381653⟩,
  ⟨3053741,3381617⟩,
  ⟨3053698,3381580⟩,
  ⟨3053656,3381543⟩,
  ⟨3053613,3381506⟩,
  ⟨3053570,3381469⟩,
  ⟨3053527,3381432⟩,
  ⟨3053484,3381395⟩,
  ⟨3053441,3381358⟩,
  ⟨3053399,3381321⟩,
  ⟨3053356,3381284⟩,
  ⟨3053313,3381247⟩,
  ⟨3053270,3381211⟩,
  ⟨3053227,3381174⟩,
  ⟨3053184,3381137⟩,
  ⟨3053142,3381100⟩,
  ⟨3053099,3381063⟩,
  ⟨3053056,3381026⟩,
  ⟨3053013,3380989⟩,
  ⟨3052970,3380952⟩,
  ⟨3052928,3380916⟩,
  ⟨3052885,3380879⟩,
  ⟨3052842,3380842⟩,
  ⟨3052799,3380805⟩,
  ⟨3052756,3380768⟩,
  ⟨3052714,3380731⟩,
  ⟨3052671,3380694⟩,
  ⟨3052628,3380657⟩
]

theorem screenA111900Block14880_14912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14880 screenA111900Boundary14912 screenA111900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14880 screenA111900Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14912_14944 : List CellEndpoint := [
  ⟨3052585,3380621⟩,
  ⟨3052542,3380584⟩,
  ⟨3052500,3380547⟩,
  ⟨3052457,3380510⟩,
  ⟨3052414,3380473⟩,
  ⟨3052371,3380436⟩,
  ⟨3052329,3380400⟩,
  ⟨3052286,3380363⟩,
  ⟨3052243,3380326⟩,
  ⟨3052200,3380289⟩,
  ⟨3052157,3380252⟩,
  ⟨3052115,3380215⟩,
  ⟨3052072,3380179⟩,
  ⟨3052029,3380142⟩,
  ⟨3051986,3380105⟩,
  ⟨3051944,3380068⟩,
  ⟨3051901,3380031⟩,
  ⟨3051858,3379994⟩,
  ⟨3051815,3379958⟩,
  ⟨3051773,3379921⟩,
  ⟨3051730,3379884⟩,
  ⟨3051687,3379847⟩,
  ⟨3051644,3379810⟩,
  ⟨3051602,3379773⟩,
  ⟨3051559,3379737⟩,
  ⟨3051516,3379700⟩,
  ⟨3051473,3379663⟩,
  ⟨3051431,3379626⟩,
  ⟨3051388,3379589⟩,
  ⟨3051345,3379553⟩,
  ⟨3051302,3379516⟩,
  ⟨3051260,3379479⟩
]

theorem screenA111900Block14912_14944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14912 screenA111900Boundary14944 screenA111900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14912 screenA111900Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14944_14976 : List CellEndpoint := [
  ⟨3051217,3379442⟩,
  ⟨3051174,3379406⟩,
  ⟨3051131,3379369⟩,
  ⟨3051089,3379332⟩,
  ⟨3051046,3379295⟩,
  ⟨3051003,3379258⟩,
  ⟨3050961,3379222⟩,
  ⟨3050918,3379185⟩,
  ⟨3050875,3379148⟩,
  ⟨3050832,3379111⟩,
  ⟨3050790,3379075⟩,
  ⟨3050747,3379038⟩,
  ⟨3050704,3379001⟩,
  ⟨3050662,3378964⟩,
  ⟨3050619,3378927⟩,
  ⟨3050576,3378891⟩,
  ⟨3050533,3378854⟩,
  ⟨3050491,3378817⟩,
  ⟨3050448,3378780⟩,
  ⟨3050405,3378744⟩,
  ⟨3050363,3378707⟩,
  ⟨3050320,3378670⟩,
  ⟨3050277,3378633⟩,
  ⟨3050235,3378597⟩,
  ⟨3050192,3378560⟩,
  ⟨3050149,3378523⟩,
  ⟨3050107,3378487⟩,
  ⟨3050064,3378450⟩,
  ⟨3050021,3378413⟩,
  ⟨3049978,3378376⟩,
  ⟨3049936,3378340⟩,
  ⟨3049893,3378303⟩
]

theorem screenA111900Block14944_14976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14944 screenA111900Boundary14976 screenA111900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14944 screenA111900Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14976_15008 : List CellEndpoint := [
  ⟨3049850,3378266⟩,
  ⟨3049808,3378229⟩,
  ⟨3049765,3378193⟩,
  ⟨3049722,3378156⟩,
  ⟨3049680,3378119⟩,
  ⟨3049637,3378083⟩,
  ⟨3049595,3378046⟩,
  ⟨3049552,3378009⟩,
  ⟨3049509,3377972⟩,
  ⟨3049467,3377936⟩,
  ⟨3049424,3377899⟩,
  ⟨3049381,3377862⟩,
  ⟨3049339,3377826⟩,
  ⟨3049296,3377789⟩,
  ⟨3049253,3377752⟩,
  ⟨3049211,3377716⟩,
  ⟨3049168,3377679⟩,
  ⟨3049125,3377642⟩,
  ⟨3049083,3377605⟩,
  ⟨3049040,3377569⟩,
  ⟨3048998,3377532⟩,
  ⟨3048955,3377495⟩,
  ⟨3048912,3377459⟩,
  ⟨3048870,3377422⟩,
  ⟨3048827,3377385⟩,
  ⟨3048784,3377349⟩,
  ⟨3048742,3377312⟩,
  ⟨3048699,3377275⟩,
  ⟨3048657,3377239⟩,
  ⟨3048614,3377202⟩,
  ⟨3048571,3377165⟩,
  ⟨3048529,3377129⟩
]

theorem screenA111900Block14976_15008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14976 screenA111900Boundary15008 screenA111900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14976 screenA111900Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15008_15040 : List CellEndpoint := [
  ⟨3048486,3377092⟩,
  ⟨3048444,3377055⟩,
  ⟨3048401,3377019⟩,
  ⟨3048358,3376982⟩,
  ⟨3048316,3376946⟩,
  ⟨3048273,3376909⟩,
  ⟨3048231,3376872⟩,
  ⟨3048188,3376836⟩,
  ⟨3048145,3376799⟩,
  ⟨3048103,3376762⟩,
  ⟨3048060,3376726⟩,
  ⟨3048018,3376689⟩,
  ⟨3047975,3376652⟩,
  ⟨3047933,3376616⟩,
  ⟨3047890,3376579⟩,
  ⟨3047847,3376543⟩,
  ⟨3047805,3376506⟩,
  ⟨3047762,3376469⟩,
  ⟨3047720,3376433⟩,
  ⟨3047677,3376396⟩,
  ⟨3047635,3376359⟩,
  ⟨3047592,3376323⟩,
  ⟨3047549,3376286⟩,
  ⟨3047507,3376250⟩,
  ⟨3047464,3376213⟩,
  ⟨3047422,3376176⟩,
  ⟨3047379,3376140⟩,
  ⟨3047337,3376103⟩,
  ⟨3047294,3376067⟩,
  ⟨3047252,3376030⟩,
  ⟨3047209,3375993⟩,
  ⟨3047167,3375957⟩
]

theorem screenA111900Block15008_15040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15008 screenA111900Boundary15040 screenA111900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15008 screenA111900Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15040_15072 : List CellEndpoint := [
  ⟨3047124,3375920⟩,
  ⟨3047081,3375884⟩,
  ⟨3047039,3375847⟩,
  ⟨3046996,3375811⟩,
  ⟨3046954,3375774⟩,
  ⟨3046911,3375737⟩,
  ⟨3046869,3375701⟩,
  ⟨3046826,3375664⟩,
  ⟨3046784,3375628⟩,
  ⟨3046741,3375591⟩,
  ⟨3046699,3375554⟩,
  ⟨3046656,3375518⟩,
  ⟨3046614,3375481⟩,
  ⟨3046571,3375445⟩,
  ⟨3046529,3375408⟩,
  ⟨3046486,3375372⟩,
  ⟨3046444,3375335⟩,
  ⟨3046401,3375299⟩,
  ⟨3046359,3375262⟩,
  ⟨3046316,3375225⟩,
  ⟨3046274,3375189⟩,
  ⟨3046231,3375152⟩,
  ⟨3046189,3375116⟩,
  ⟨3046146,3375079⟩,
  ⟨3046104,3375043⟩,
  ⟨3046061,3375006⟩,
  ⟨3046019,3374970⟩,
  ⟨3045976,3374933⟩,
  ⟨3045934,3374897⟩,
  ⟨3045891,3374860⟩,
  ⟨3045849,3374824⟩,
  ⟨3045806,3374787⟩
]

theorem screenA111900Block15040_15072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15040 screenA111900Boundary15072 screenA111900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15040 screenA111900Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15072_15104 : List CellEndpoint := [
  ⟨3045764,3374751⟩,
  ⟨3045721,3374714⟩,
  ⟨3045679,3374678⟩,
  ⟨3045637,3374641⟩,
  ⟨3045594,3374604⟩,
  ⟨3045552,3374568⟩,
  ⟨3045509,3374531⟩,
  ⟨3045467,3374495⟩,
  ⟨3045424,3374458⟩,
  ⟨3045382,3374422⟩,
  ⟨3045339,3374385⟩,
  ⟨3045297,3374349⟩,
  ⟨3045254,3374312⟩,
  ⟨3045212,3374276⟩,
  ⟨3045170,3374239⟩,
  ⟨3045127,3374203⟩,
  ⟨3045085,3374166⟩,
  ⟨3045042,3374130⟩,
  ⟨3045000,3374094⟩,
  ⟨3044957,3374057⟩,
  ⟨3044915,3374021⟩,
  ⟨3044872,3373984⟩,
  ⟨3044830,3373948⟩,
  ⟨3044788,3373911⟩,
  ⟨3044745,3373875⟩,
  ⟨3044703,3373838⟩,
  ⟨3044660,3373802⟩,
  ⟨3044618,3373765⟩,
  ⟨3044575,3373729⟩,
  ⟨3044533,3373692⟩,
  ⟨3044491,3373656⟩,
  ⟨3044448,3373619⟩
]

theorem screenA111900Block15072_15104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15072 screenA111900Boundary15104 screenA111900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15072 screenA111900Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15104_15136 : List CellEndpoint := [
  ⟨3044406,3373583⟩,
  ⟨3044363,3373546⟩,
  ⟨3044321,3373510⟩,
  ⟨3044279,3373474⟩,
  ⟨3044236,3373437⟩,
  ⟨3044194,3373401⟩,
  ⟨3044151,3373364⟩,
  ⟨3044109,3373328⟩,
  ⟨3044066,3373291⟩,
  ⟨3044024,3373255⟩,
  ⟨3043982,3373219⟩,
  ⟨3043939,3373182⟩,
  ⟨3043897,3373146⟩,
  ⟨3043855,3373109⟩,
  ⟨3043812,3373073⟩,
  ⟨3043770,3373036⟩,
  ⟨3043727,3373000⟩,
  ⟨3043685,3372964⟩,
  ⟨3043643,3372927⟩,
  ⟨3043600,3372891⟩,
  ⟨3043558,3372854⟩,
  ⟨3043515,3372818⟩,
  ⟨3043473,3372781⟩,
  ⟨3043431,3372745⟩,
  ⟨3043388,3372709⟩,
  ⟨3043346,3372672⟩,
  ⟨3043304,3372636⟩,
  ⟨3043261,3372599⟩,
  ⟨3043219,3372563⟩,
  ⟨3043177,3372527⟩,
  ⟨3043134,3372490⟩,
  ⟨3043092,3372454⟩
]

theorem screenA111900Block15104_15136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15104 screenA111900Boundary15136 screenA111900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15104 screenA111900Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15136_15168 : List CellEndpoint := [
  ⟨3043050,3372417⟩,
  ⟨3043007,3372381⟩,
  ⟨3042965,3372345⟩,
  ⟨3042923,3372308⟩,
  ⟨3042880,3372272⟩,
  ⟨3042838,3372236⟩,
  ⟨3042795,3372199⟩,
  ⟨3042753,3372163⟩,
  ⟨3042711,3372126⟩,
  ⟨3042668,3372090⟩,
  ⟨3042626,3372054⟩,
  ⟨3042584,3372017⟩,
  ⟨3042542,3371981⟩,
  ⟨3042499,3371945⟩,
  ⟨3042457,3371908⟩,
  ⟨3042415,3371872⟩,
  ⟨3042372,3371836⟩,
  ⟨3042330,3371799⟩,
  ⟨3042288,3371763⟩,
  ⟨3042245,3371726⟩,
  ⟨3042203,3371690⟩,
  ⟨3042161,3371654⟩,
  ⟨3042118,3371617⟩,
  ⟨3042076,3371581⟩,
  ⟨3042034,3371545⟩,
  ⟨3041991,3371508⟩,
  ⟨3041949,3371472⟩,
  ⟨3041907,3371436⟩,
  ⟨3041865,3371399⟩,
  ⟨3041822,3371363⟩,
  ⟨3041780,3371327⟩,
  ⟨3041738,3371290⟩
]

theorem screenA111900Block15136_15168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15136 screenA111900Boundary15168 screenA111900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15136 screenA111900Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15168_15200 : List CellEndpoint := [
  ⟨3041695,3371254⟩,
  ⟨3041653,3371218⟩,
  ⟨3041611,3371181⟩,
  ⟨3041569,3371145⟩,
  ⟨3041526,3371109⟩,
  ⟨3041484,3371073⟩,
  ⟨3041442,3371036⟩,
  ⟨3041400,3371000⟩,
  ⟨3041357,3370964⟩,
  ⟨3041315,3370927⟩,
  ⟨3041273,3370891⟩,
  ⟨3041230,3370855⟩,
  ⟨3041188,3370818⟩,
  ⟨3041146,3370782⟩,
  ⟨3041104,3370746⟩,
  ⟨3041061,3370709⟩,
  ⟨3041019,3370673⟩,
  ⟨3040977,3370637⟩,
  ⟨3040935,3370601⟩,
  ⟨3040892,3370564⟩,
  ⟨3040850,3370528⟩,
  ⟨3040808,3370492⟩,
  ⟨3040766,3370455⟩,
  ⟨3040723,3370419⟩,
  ⟨3040681,3370383⟩,
  ⟨3040639,3370347⟩,
  ⟨3040597,3370310⟩,
  ⟨3040555,3370274⟩,
  ⟨3040512,3370238⟩,
  ⟨3040470,3370202⟩,
  ⟨3040428,3370165⟩,
  ⟨3040386,3370129⟩
]

theorem screenA111900Block15168_15200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15168 screenA111900Boundary15200 screenA111900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15168 screenA111900Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15200_15232 : List CellEndpoint := [
  ⟨3040343,3370093⟩,
  ⟨3040301,3370057⟩,
  ⟨3040259,3370020⟩,
  ⟨3040217,3369984⟩,
  ⟨3040174,3369948⟩,
  ⟨3040132,3369912⟩,
  ⟨3040090,3369875⟩,
  ⟨3040048,3369839⟩,
  ⟨3040006,3369803⟩,
  ⟨3039963,3369767⟩,
  ⟨3039921,3369730⟩,
  ⟨3039879,3369694⟩,
  ⟨3039837,3369658⟩,
  ⟨3039795,3369622⟩,
  ⟨3039752,3369585⟩,
  ⟨3039710,3369549⟩,
  ⟨3039668,3369513⟩,
  ⟨3039626,3369477⟩,
  ⟨3039584,3369441⟩,
  ⟨3039541,3369404⟩,
  ⟨3039499,3369368⟩,
  ⟨3039457,3369332⟩,
  ⟨3039415,3369296⟩,
  ⟨3039373,3369259⟩,
  ⟨3039331,3369223⟩,
  ⟨3039288,3369187⟩,
  ⟨3039246,3369151⟩,
  ⟨3039204,3369115⟩,
  ⟨3039162,3369078⟩,
  ⟨3039120,3369042⟩,
  ⟨3039078,3369006⟩,
  ⟨3039035,3368970⟩
]

theorem screenA111900Block15200_15232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15200 screenA111900Boundary15232 screenA111900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15200 screenA111900Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15232_15264 : List CellEndpoint := [
  ⟨3038993,3368934⟩,
  ⟨3038951,3368897⟩,
  ⟨3038909,3368861⟩,
  ⟨3038867,3368825⟩,
  ⟨3038825,3368789⟩,
  ⟨3038782,3368753⟩,
  ⟨3038740,3368717⟩,
  ⟨3038698,3368680⟩,
  ⟨3038656,3368644⟩,
  ⟨3038614,3368608⟩,
  ⟨3038572,3368572⟩,
  ⟨3038530,3368536⟩,
  ⟨3038488,3368500⟩,
  ⟨3038445,3368463⟩,
  ⟨3038403,3368427⟩,
  ⟨3038361,3368391⟩,
  ⟨3038319,3368355⟩,
  ⟨3038277,3368319⟩,
  ⟨3038235,3368283⟩,
  ⟨3038193,3368246⟩,
  ⟨3038150,3368210⟩,
  ⟨3038108,3368174⟩,
  ⟨3038066,3368138⟩,
  ⟨3038024,3368102⟩,
  ⟨3037982,3368066⟩,
  ⟨3037940,3368030⟩,
  ⟨3037898,3367993⟩,
  ⟨3037856,3367957⟩,
  ⟨3037814,3367921⟩,
  ⟨3037771,3367885⟩,
  ⟨3037729,3367849⟩,
  ⟨3037687,3367813⟩
]

theorem screenA111900Block15232_15264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15232 screenA111900Boundary15264 screenA111900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15232 screenA111900Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15264_15296 : List CellEndpoint := [
  ⟨3037645,3367777⟩,
  ⟨3037603,3367740⟩,
  ⟨3037561,3367704⟩,
  ⟨3037519,3367668⟩,
  ⟨3037477,3367632⟩,
  ⟨3037435,3367596⟩,
  ⟨3037393,3367560⟩,
  ⟨3037351,3367524⟩,
  ⟨3037308,3367488⟩,
  ⟨3037266,3367452⟩,
  ⟨3037224,3367415⟩,
  ⟨3037182,3367379⟩,
  ⟨3037140,3367343⟩,
  ⟨3037098,3367307⟩,
  ⟨3037056,3367271⟩,
  ⟨3037014,3367235⟩,
  ⟨3036972,3367199⟩,
  ⟨3036930,3367163⟩,
  ⟨3036888,3367127⟩,
  ⟨3036846,3367091⟩,
  ⟨3036804,3367054⟩,
  ⟨3036762,3367018⟩,
  ⟨3036719,3366982⟩,
  ⟨3036677,3366946⟩,
  ⟨3036635,3366910⟩,
  ⟨3036593,3366874⟩,
  ⟨3036551,3366838⟩,
  ⟨3036509,3366802⟩,
  ⟨3036467,3366766⟩,
  ⟨3036425,3366730⟩,
  ⟨3036383,3366694⟩,
  ⟨3036341,3366658⟩
]

theorem screenA111900Block15264_15296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15264 screenA111900Boundary15296 screenA111900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15264 screenA111900Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15296_15328 : List CellEndpoint := [
  ⟨3036299,3366622⟩,
  ⟨3036257,3366585⟩,
  ⟨3036215,3366549⟩,
  ⟨3036173,3366513⟩,
  ⟨3036131,3366477⟩,
  ⟨3036089,3366441⟩,
  ⟨3036047,3366405⟩,
  ⟨3036005,3366369⟩,
  ⟨3035963,3366333⟩,
  ⟨3035921,3366297⟩,
  ⟨3035879,3366261⟩,
  ⟨3035837,3366225⟩,
  ⟨3035795,3366189⟩,
  ⟨3035753,3366153⟩,
  ⟨3035711,3366117⟩,
  ⟨3035669,3366081⟩,
  ⟨3035627,3366045⟩,
  ⟨3035585,3366009⟩,
  ⟨3035543,3365973⟩,
  ⟨3035501,3365937⟩,
  ⟨3035459,3365901⟩,
  ⟨3035417,3365865⟩,
  ⟨3035375,3365829⟩,
  ⟨3035333,3365793⟩,
  ⟨3035291,3365757⟩,
  ⟨3035249,3365721⟩,
  ⟨3035207,3365685⟩,
  ⟨3035165,3365649⟩,
  ⟨3035123,3365613⟩,
  ⟨3035081,3365577⟩,
  ⟨3035039,3365541⟩,
  ⟨3034997,3365505⟩
]

theorem screenA111900Block15296_15328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15296 screenA111900Boundary15328 screenA111900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15296 screenA111900Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15328_15360 : List CellEndpoint := [
  ⟨3034955,3365469⟩,
  ⟨3034913,3365433⟩,
  ⟨3034871,3365397⟩,
  ⟨3034829,3365361⟩,
  ⟨3034787,3365325⟩,
  ⟨3034745,3365289⟩,
  ⟨3034703,3365253⟩,
  ⟨3034661,3365217⟩,
  ⟨3034619,3365181⟩,
  ⟨3034577,3365145⟩,
  ⟨3034535,3365109⟩,
  ⟨3034493,3365073⟩,
  ⟨3034451,3365037⟩,
  ⟨3034409,3365001⟩,
  ⟨3034367,3364965⟩,
  ⟨3034325,3364929⟩,
  ⟨3034283,3364893⟩,
  ⟨3034241,3364857⟩,
  ⟨3034199,3364821⟩,
  ⟨3034158,3364785⟩,
  ⟨3034116,3364749⟩,
  ⟨3034074,3364713⟩,
  ⟨3034032,3364677⟩,
  ⟨3033990,3364641⟩,
  ⟨3033948,3364605⟩,
  ⟨3033906,3364569⟩,
  ⟨3033864,3364533⟩,
  ⟨3033822,3364497⟩,
  ⟨3033780,3364461⟩,
  ⟨3033738,3364426⟩,
  ⟨3033696,3364390⟩,
  ⟨3033654,3364354⟩
]

theorem screenA111900Block15328_15360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15328 screenA111900Boundary15360 screenA111900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15328 screenA111900Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14848_14912 : List CellEndpoint := screenA111900Rows14848_14880++screenA111900Rows14880_14912
theorem screenA111900Block14848_14912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14848 screenA111900Boundary14912 screenA111900Rows14848_14912 :=
  screenA111900Block14848_14880.append screenA111900Block14880_14912

def screenA111900Rows14912_14976 : List CellEndpoint := screenA111900Rows14912_14944++screenA111900Rows14944_14976
theorem screenA111900Block14912_14976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14912 screenA111900Boundary14976 screenA111900Rows14912_14976 :=
  screenA111900Block14912_14944.append screenA111900Block14944_14976

def screenA111900Rows14848_14976 : List CellEndpoint := screenA111900Rows14848_14912++screenA111900Rows14912_14976
theorem screenA111900Block14848_14976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14848 screenA111900Boundary14976 screenA111900Rows14848_14976 :=
  screenA111900Block14848_14912.append screenA111900Block14912_14976

def screenA111900Rows14976_15040 : List CellEndpoint := screenA111900Rows14976_15008++screenA111900Rows15008_15040
theorem screenA111900Block14976_15040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14976 screenA111900Boundary15040 screenA111900Rows14976_15040 :=
  screenA111900Block14976_15008.append screenA111900Block15008_15040

def screenA111900Rows15040_15104 : List CellEndpoint := screenA111900Rows15040_15072++screenA111900Rows15072_15104
theorem screenA111900Block15040_15104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15040 screenA111900Boundary15104 screenA111900Rows15040_15104 :=
  screenA111900Block15040_15072.append screenA111900Block15072_15104

def screenA111900Rows14976_15104 : List CellEndpoint := screenA111900Rows14976_15040++screenA111900Rows15040_15104
theorem screenA111900Block14976_15104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14976 screenA111900Boundary15104 screenA111900Rows14976_15104 :=
  screenA111900Block14976_15040.append screenA111900Block15040_15104

def screenA111900Rows14848_15104 : List CellEndpoint := screenA111900Rows14848_14976++screenA111900Rows14976_15104
theorem screenA111900Block14848_15104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14848 screenA111900Boundary15104 screenA111900Rows14848_15104 :=
  screenA111900Block14848_14976.append screenA111900Block14976_15104

def screenA111900Rows15104_15168 : List CellEndpoint := screenA111900Rows15104_15136++screenA111900Rows15136_15168
theorem screenA111900Block15104_15168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15104 screenA111900Boundary15168 screenA111900Rows15104_15168 :=
  screenA111900Block15104_15136.append screenA111900Block15136_15168

def screenA111900Rows15168_15232 : List CellEndpoint := screenA111900Rows15168_15200++screenA111900Rows15200_15232
theorem screenA111900Block15168_15232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15168 screenA111900Boundary15232 screenA111900Rows15168_15232 :=
  screenA111900Block15168_15200.append screenA111900Block15200_15232

def screenA111900Rows15104_15232 : List CellEndpoint := screenA111900Rows15104_15168++screenA111900Rows15168_15232
theorem screenA111900Block15104_15232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15104 screenA111900Boundary15232 screenA111900Rows15104_15232 :=
  screenA111900Block15104_15168.append screenA111900Block15168_15232

def screenA111900Rows15232_15296 : List CellEndpoint := screenA111900Rows15232_15264++screenA111900Rows15264_15296
theorem screenA111900Block15232_15296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15232 screenA111900Boundary15296 screenA111900Rows15232_15296 :=
  screenA111900Block15232_15264.append screenA111900Block15264_15296

def screenA111900Rows15296_15360 : List CellEndpoint := screenA111900Rows15296_15328++screenA111900Rows15328_15360
theorem screenA111900Block15296_15360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15296 screenA111900Boundary15360 screenA111900Rows15296_15360 :=
  screenA111900Block15296_15328.append screenA111900Block15328_15360

def screenA111900Rows15232_15360 : List CellEndpoint := screenA111900Rows15232_15296++screenA111900Rows15296_15360
theorem screenA111900Block15232_15360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15232 screenA111900Boundary15360 screenA111900Rows15232_15360 :=
  screenA111900Block15232_15296.append screenA111900Block15296_15360

def screenA111900Rows15104_15360 : List CellEndpoint := screenA111900Rows15104_15232++screenA111900Rows15232_15360
theorem screenA111900Block15104_15360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15104 screenA111900Boundary15360 screenA111900Rows15104_15360 :=
  screenA111900Block15104_15232.append screenA111900Block15232_15360

def screenA111900Rows14848_15360 : List CellEndpoint := screenA111900Rows14848_15104++screenA111900Rows15104_15360
theorem screenA111900Block14848_15360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14848 screenA111900Boundary15360 screenA111900Rows14848_15360 :=
  screenA111900Block14848_15104.append screenA111900Block15104_15360

end V8.RealModel.ScreenGrid
