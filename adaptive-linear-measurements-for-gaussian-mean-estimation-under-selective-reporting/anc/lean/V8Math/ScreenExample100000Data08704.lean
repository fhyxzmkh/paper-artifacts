import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows08704_08736 : List CellEndpoint := [
  ⟨3340632,3636502⟩,
  ⟨3340567,3636442⟩,
  ⟨3340502,3636383⟩,
  ⟨3340437,3636324⟩,
  ⟨3340372,3636265⟩,
  ⟨3340307,3636206⟩,
  ⟨3340242,3636146⟩,
  ⟨3340178,3636087⟩,
  ⟨3340113,3636028⟩,
  ⟨3340048,3635969⟩,
  ⟨3339983,3635910⟩,
  ⟨3339918,3635851⟩,
  ⟨3339853,3635791⟩,
  ⟨3339788,3635732⟩,
  ⟨3339724,3635673⟩,
  ⟨3339659,3635614⟩,
  ⟨3339594,3635555⟩,
  ⟨3339529,3635496⟩,
  ⟨3339464,3635437⟩,
  ⟨3339399,3635378⟩,
  ⟨3339335,3635318⟩,
  ⟨3339270,3635259⟩,
  ⟨3339205,3635200⟩,
  ⟨3339140,3635141⟩,
  ⟨3339075,3635082⟩,
  ⟨3339011,3635023⟩,
  ⟨3338946,3634964⟩,
  ⟨3338881,3634905⟩,
  ⟨3338816,3634846⟩,
  ⟨3338752,3634787⟩,
  ⟨3338687,3634728⟩,
  ⟨3338622,3634669⟩
]

theorem screenExample100000Block08704_08736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08704 screenExample100000Boundary08736 screenExample100000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8704 screenExample100000Rows08704_08736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08736_08768 : List CellEndpoint := [
  ⟨3338557,3634610⟩,
  ⟨3338493,3634551⟩,
  ⟨3338428,3634492⟩,
  ⟨3338363,3634433⟩,
  ⟨3338298,3634374⟩,
  ⟨3338234,3634315⟩,
  ⟨3338169,3634256⟩,
  ⟨3338104,3634197⟩,
  ⟨3338040,3634138⟩,
  ⟨3337975,3634079⟩,
  ⟨3337910,3634020⟩,
  ⟨3337846,3633961⟩,
  ⟨3337781,3633902⟩,
  ⟨3337716,3633843⟩,
  ⟨3337652,3633784⟩,
  ⟨3337587,3633725⟩,
  ⟨3337522,3633666⟩,
  ⟨3337458,3633607⟩,
  ⟨3337393,3633548⟩,
  ⟨3337328,3633489⟩,
  ⟨3337264,3633430⟩,
  ⟨3337199,3633371⟩,
  ⟨3337135,3633313⟩,
  ⟨3337070,3633254⟩,
  ⟨3337005,3633195⟩,
  ⟨3336941,3633136⟩,
  ⟨3336876,3633077⟩,
  ⟨3336812,3633018⟩,
  ⟨3336747,3632959⟩,
  ⟨3336682,3632900⟩,
  ⟨3336618,3632842⟩,
  ⟨3336553,3632783⟩
]

theorem screenExample100000Block08736_08768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08736 screenExample100000Boundary08768 screenExample100000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8736 screenExample100000Rows08736_08768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08768_08800 : List CellEndpoint := [
  ⟨3336489,3632724⟩,
  ⟨3336424,3632665⟩,
  ⟨3336360,3632606⟩,
  ⟨3336295,3632547⟩,
  ⟨3336231,3632489⟩,
  ⟨3336166,3632430⟩,
  ⟨3336101,3632371⟩,
  ⟨3336037,3632312⟩,
  ⟨3335972,3632253⟩,
  ⟨3335908,3632195⟩,
  ⟨3335843,3632136⟩,
  ⟨3335779,3632077⟩,
  ⟨3335714,3632018⟩,
  ⟨3335650,3631959⟩,
  ⟨3335585,3631901⟩,
  ⟨3335521,3631842⟩,
  ⟨3335457,3631783⟩,
  ⟨3335392,3631724⟩,
  ⟨3335328,3631666⟩,
  ⟨3335263,3631607⟩,
  ⟨3335199,3631548⟩,
  ⟨3335134,3631490⟩,
  ⟨3335070,3631431⟩,
  ⟨3335005,3631372⟩,
  ⟨3334941,3631313⟩,
  ⟨3334877,3631255⟩,
  ⟨3334812,3631196⟩,
  ⟨3334748,3631137⟩,
  ⟨3334683,3631079⟩,
  ⟨3334619,3631020⟩,
  ⟨3334555,3630961⟩,
  ⟨3334490,3630903⟩
]

theorem screenExample100000Block08768_08800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08768 screenExample100000Boundary08800 screenExample100000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8768 screenExample100000Rows08768_08800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08800_08832 : List CellEndpoint := [
  ⟨3334426,3630844⟩,
  ⟨3334362,3630785⟩,
  ⟨3334297,3630727⟩,
  ⟨3334233,3630668⟩,
  ⟨3334169,3630609⟩,
  ⟨3334104,3630551⟩,
  ⟨3334040,3630492⟩,
  ⟨3333976,3630434⟩,
  ⟨3333911,3630375⟩,
  ⟨3333847,3630316⟩,
  ⟨3333783,3630258⟩,
  ⟨3333718,3630199⟩,
  ⟨3333654,3630141⟩,
  ⟨3333590,3630082⟩,
  ⟨3333525,3630023⟩,
  ⟨3333461,3629965⟩,
  ⟨3333397,3629906⟩,
  ⟨3333333,3629848⟩,
  ⟨3333268,3629789⟩,
  ⟨3333204,3629731⟩,
  ⟨3333140,3629672⟩,
  ⟨3333076,3629614⟩,
  ⟨3333011,3629555⟩,
  ⟨3332947,3629497⟩,
  ⟨3332883,3629438⟩,
  ⟨3332819,3629380⟩,
  ⟨3332754,3629321⟩,
  ⟨3332690,3629263⟩,
  ⟨3332626,3629204⟩,
  ⟨3332562,3629146⟩,
  ⟨3332498,3629087⟩,
  ⟨3332434,3629029⟩
]

theorem screenExample100000Block08800_08832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08800 screenExample100000Boundary08832 screenExample100000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8800 screenExample100000Rows08800_08832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08832_08864 : List CellEndpoint := [
  ⟨3332369,3628970⟩,
  ⟨3332305,3628912⟩,
  ⟨3332241,3628853⟩,
  ⟨3332177,3628795⟩,
  ⟨3332113,3628736⟩,
  ⟨3332049,3628678⟩,
  ⟨3331984,3628619⟩,
  ⟨3331920,3628561⟩,
  ⟨3331856,3628503⟩,
  ⟨3331792,3628444⟩,
  ⟨3331728,3628386⟩,
  ⟨3331664,3628327⟩,
  ⟨3331600,3628269⟩,
  ⟨3331535,3628211⟩,
  ⟨3331471,3628152⟩,
  ⟨3331407,3628094⟩,
  ⟨3331343,3628035⟩,
  ⟨3331279,3627977⟩,
  ⟨3331215,3627919⟩,
  ⟨3331151,3627860⟩,
  ⟨3331087,3627802⟩,
  ⟨3331023,3627744⟩,
  ⟨3330959,3627685⟩,
  ⟨3330895,3627627⟩,
  ⟨3330831,3627569⟩,
  ⟨3330767,3627510⟩,
  ⟨3330703,3627452⟩,
  ⟨3330639,3627394⟩,
  ⟨3330574,3627335⟩,
  ⟨3330510,3627277⟩,
  ⟨3330446,3627219⟩,
  ⟨3330382,3627160⟩
]

theorem screenExample100000Block08832_08864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08832 screenExample100000Boundary08864 screenExample100000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8832 screenExample100000Rows08832_08864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08864_08896 : List CellEndpoint := [
  ⟨3330318,3627102⟩,
  ⟨3330254,3627044⟩,
  ⟨3330190,3626986⟩,
  ⟨3330126,3626927⟩,
  ⟨3330062,3626869⟩,
  ⟨3329998,3626811⟩,
  ⟨3329935,3626753⟩,
  ⟨3329871,3626694⟩,
  ⟨3329807,3626636⟩,
  ⟨3329743,3626578⟩,
  ⟨3329679,3626520⟩,
  ⟨3329615,3626461⟩,
  ⟨3329551,3626403⟩,
  ⟨3329487,3626345⟩,
  ⟨3329423,3626287⟩,
  ⟨3329359,3626229⟩,
  ⟨3329295,3626170⟩,
  ⟨3329231,3626112⟩,
  ⟨3329167,3626054⟩,
  ⟨3329103,3625996⟩,
  ⟨3329040,3625938⟩,
  ⟨3328976,3625880⟩,
  ⟨3328912,3625821⟩,
  ⟨3328848,3625763⟩,
  ⟨3328784,3625705⟩,
  ⟨3328720,3625647⟩,
  ⟨3328656,3625589⟩,
  ⟨3328592,3625531⟩,
  ⟨3328529,3625473⟩,
  ⟨3328465,3625414⟩,
  ⟨3328401,3625356⟩,
  ⟨3328337,3625298⟩
]

theorem screenExample100000Block08864_08896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08864 screenExample100000Boundary08896 screenExample100000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8864 screenExample100000Rows08864_08896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08896_08928 : List CellEndpoint := [
  ⟨3328273,3625240⟩,
  ⟨3328209,3625182⟩,
  ⟨3328146,3625124⟩,
  ⟨3328082,3625066⟩,
  ⟨3328018,3625008⟩,
  ⟨3327954,3624950⟩,
  ⟨3327890,3624892⟩,
  ⟨3327827,3624834⟩,
  ⟨3327763,3624776⟩,
  ⟨3327699,3624717⟩,
  ⟨3327635,3624659⟩,
  ⟨3327572,3624601⟩,
  ⟨3327508,3624543⟩,
  ⟨3327444,3624485⟩,
  ⟨3327380,3624427⟩,
  ⟨3327317,3624369⟩,
  ⟨3327253,3624311⟩,
  ⟨3327189,3624253⟩,
  ⟨3327125,3624195⟩,
  ⟨3327062,3624137⟩,
  ⟨3326998,3624079⟩,
  ⟨3326934,3624021⟩,
  ⟨3326871,3623963⟩,
  ⟨3326807,3623905⟩,
  ⟨3326743,3623847⟩,
  ⟨3326680,3623789⟩,
  ⟨3326616,3623732⟩,
  ⟨3326552,3623674⟩,
  ⟨3326489,3623616⟩,
  ⟨3326425,3623558⟩,
  ⟨3326361,3623500⟩,
  ⟨3326298,3623442⟩
]

theorem screenExample100000Block08896_08928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08896 screenExample100000Boundary08928 screenExample100000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8896 screenExample100000Rows08896_08928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08928_08960 : List CellEndpoint := [
  ⟨3326234,3623384⟩,
  ⟨3326170,3623326⟩,
  ⟨3326107,3623268⟩,
  ⟨3326043,3623210⟩,
  ⟨3325980,3623152⟩,
  ⟨3325916,3623094⟩,
  ⟨3325852,3623037⟩,
  ⟨3325789,3622979⟩,
  ⟨3325725,3622921⟩,
  ⟨3325662,3622863⟩,
  ⟨3325598,3622805⟩,
  ⟨3325534,3622747⟩,
  ⟨3325471,3622689⟩,
  ⟨3325407,3622631⟩,
  ⟨3325344,3622574⟩,
  ⟨3325280,3622516⟩,
  ⟨3325217,3622458⟩,
  ⟨3325153,3622400⟩,
  ⟨3325090,3622342⟩,
  ⟨3325026,3622285⟩,
  ⟨3324962,3622227⟩,
  ⟨3324899,3622169⟩,
  ⟨3324835,3622111⟩,
  ⟨3324772,3622053⟩,
  ⟨3324708,3621996⟩,
  ⟨3324645,3621938⟩,
  ⟨3324581,3621880⟩,
  ⟨3324518,3621822⟩,
  ⟨3324454,3621764⟩,
  ⟨3324391,3621707⟩,
  ⟨3324327,3621649⟩,
  ⟨3324264,3621591⟩
]

theorem screenExample100000Block08928_08960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08928 screenExample100000Boundary08960 screenExample100000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8928 screenExample100000Rows08928_08960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08704_08768 : List CellEndpoint := screenExample100000Rows08704_08736++screenExample100000Rows08736_08768
theorem screenExample100000Block08704_08768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08704 screenExample100000Boundary08768 screenExample100000Rows08704_08768 :=
  screenExample100000Block08704_08736.append screenExample100000Block08736_08768

def screenExample100000Rows08768_08832 : List CellEndpoint := screenExample100000Rows08768_08800++screenExample100000Rows08800_08832
theorem screenExample100000Block08768_08832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08768 screenExample100000Boundary08832 screenExample100000Rows08768_08832 :=
  screenExample100000Block08768_08800.append screenExample100000Block08800_08832

def screenExample100000Rows08704_08832 : List CellEndpoint := screenExample100000Rows08704_08768++screenExample100000Rows08768_08832
theorem screenExample100000Block08704_08832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08704 screenExample100000Boundary08832 screenExample100000Rows08704_08832 :=
  screenExample100000Block08704_08768.append screenExample100000Block08768_08832

def screenExample100000Rows08832_08896 : List CellEndpoint := screenExample100000Rows08832_08864++screenExample100000Rows08864_08896
theorem screenExample100000Block08832_08896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08832 screenExample100000Boundary08896 screenExample100000Rows08832_08896 :=
  screenExample100000Block08832_08864.append screenExample100000Block08864_08896

def screenExample100000Rows08896_08960 : List CellEndpoint := screenExample100000Rows08896_08928++screenExample100000Rows08928_08960
theorem screenExample100000Block08896_08960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08896 screenExample100000Boundary08960 screenExample100000Rows08896_08960 :=
  screenExample100000Block08896_08928.append screenExample100000Block08928_08960

def screenExample100000Rows08832_08960 : List CellEndpoint := screenExample100000Rows08832_08896++screenExample100000Rows08896_08960
theorem screenExample100000Block08832_08960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08832 screenExample100000Boundary08960 screenExample100000Rows08832_08960 :=
  screenExample100000Block08832_08896.append screenExample100000Block08896_08960

def screenExample100000Rows08704_08960 : List CellEndpoint := screenExample100000Rows08704_08832++screenExample100000Rows08832_08960
theorem screenExample100000Block08704_08960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08704 screenExample100000Boundary08960 screenExample100000Rows08704_08960 :=
  screenExample100000Block08704_08832.append screenExample100000Block08832_08960

end V8.RealModel.ScreenGrid
