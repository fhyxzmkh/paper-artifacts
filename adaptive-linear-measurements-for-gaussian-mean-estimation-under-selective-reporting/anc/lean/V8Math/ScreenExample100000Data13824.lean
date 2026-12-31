import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows13824_13856 : List CellEndpoint := [
  ⟨3064275,3390705⟩,
  ⟨3064229,3390665⟩,
  ⟨3064183,3390626⟩,
  ⟨3064137,3390586⟩,
  ⟨3064091,3390546⟩,
  ⟨3064046,3390507⟩,
  ⟨3064000,3390467⟩,
  ⟨3063954,3390427⟩,
  ⟨3063908,3390388⟩,
  ⟨3063862,3390348⟩,
  ⟨3063816,3390309⟩,
  ⟨3063770,3390269⟩,
  ⟨3063724,3390229⟩,
  ⟨3063678,3390190⟩,
  ⟨3063633,3390150⟩,
  ⟨3063587,3390110⟩,
  ⟨3063541,3390071⟩,
  ⟨3063495,3390031⟩,
  ⟨3063449,3389992⟩,
  ⟨3063403,3389952⟩,
  ⟨3063357,3389912⟩,
  ⟨3063311,3389873⟩,
  ⟨3063266,3389833⟩,
  ⟨3063220,3389794⟩,
  ⟨3063174,3389754⟩,
  ⟨3063128,3389714⟩,
  ⟨3063082,3389675⟩,
  ⟨3063036,3389635⟩,
  ⟨3062990,3389596⟩,
  ⟨3062945,3389556⟩,
  ⟨3062899,3389516⟩,
  ⟨3062853,3389477⟩
]

theorem screenExample100000Block13824_13856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13824 screenExample100000Boundary13856 screenExample100000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13824 screenExample100000Rows13824_13856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13856_13888 : List CellEndpoint := [
  ⟨3062807,3389437⟩,
  ⟨3062761,3389398⟩,
  ⟨3062715,3389358⟩,
  ⟨3062670,3389319⟩,
  ⟨3062624,3389279⟩,
  ⟨3062578,3389239⟩,
  ⟨3062532,3389200⟩,
  ⟨3062486,3389160⟩,
  ⟨3062440,3389121⟩,
  ⟨3062395,3389081⟩,
  ⟨3062349,3389042⟩,
  ⟨3062303,3389002⟩,
  ⟨3062257,3388963⟩,
  ⟨3062211,3388923⟩,
  ⟨3062166,3388884⟩,
  ⟨3062120,3388844⟩,
  ⟨3062074,3388804⟩,
  ⟨3062028,3388765⟩,
  ⟨3061982,3388725⟩,
  ⟨3061937,3388686⟩,
  ⟨3061891,3388646⟩,
  ⟨3061845,3388607⟩,
  ⟨3061799,3388567⟩,
  ⟨3061753,3388528⟩,
  ⟨3061708,3388488⟩,
  ⟨3061662,3388449⟩,
  ⟨3061616,3388409⟩,
  ⟨3061570,3388370⟩,
  ⟨3061525,3388330⟩,
  ⟨3061479,3388291⟩,
  ⟨3061433,3388251⟩,
  ⟨3061387,3388212⟩
]

theorem screenExample100000Block13856_13888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13856 screenExample100000Boundary13888 screenExample100000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13856 screenExample100000Rows13856_13888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13888_13920 : List CellEndpoint := [
  ⟨3061341,3388172⟩,
  ⟨3061296,3388133⟩,
  ⟨3061250,3388093⟩,
  ⟨3061204,3388054⟩,
  ⟨3061158,3388014⟩,
  ⟨3061113,3387975⟩,
  ⟨3061067,3387935⟩,
  ⟨3061021,3387896⟩,
  ⟨3060975,3387856⟩,
  ⟨3060930,3387817⟩,
  ⟨3060884,3387777⟩,
  ⟨3060838,3387738⟩,
  ⟨3060792,3387698⟩,
  ⟨3060747,3387659⟩,
  ⟨3060701,3387619⟩,
  ⟨3060655,3387580⟩,
  ⟨3060610,3387541⟩,
  ⟨3060564,3387501⟩,
  ⟨3060518,3387462⟩,
  ⟨3060472,3387422⟩,
  ⟨3060427,3387383⟩,
  ⟨3060381,3387343⟩,
  ⟨3060335,3387304⟩,
  ⟨3060290,3387264⟩,
  ⟨3060244,3387225⟩,
  ⟨3060198,3387185⟩,
  ⟨3060152,3387146⟩,
  ⟨3060107,3387107⟩,
  ⟨3060061,3387067⟩,
  ⟨3060015,3387028⟩,
  ⟨3059970,3386988⟩,
  ⟨3059924,3386949⟩
]

theorem screenExample100000Block13888_13920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13888 screenExample100000Boundary13920 screenExample100000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13888 screenExample100000Rows13888_13920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13920_13952 : List CellEndpoint := [
  ⟨3059878,3386910⟩,
  ⟨3059833,3386870⟩,
  ⟨3059787,3386831⟩,
  ⟨3059741,3386791⟩,
  ⟨3059696,3386752⟩,
  ⟨3059650,3386712⟩,
  ⟨3059604,3386673⟩,
  ⟨3059558,3386634⟩,
  ⟨3059513,3386594⟩,
  ⟨3059467,3386555⟩,
  ⟨3059422,3386515⟩,
  ⟨3059376,3386476⟩,
  ⟨3059330,3386437⟩,
  ⟨3059285,3386397⟩,
  ⟨3059239,3386358⟩,
  ⟨3059193,3386318⟩,
  ⟨3059148,3386279⟩,
  ⟨3059102,3386240⟩,
  ⟨3059056,3386200⟩,
  ⟨3059011,3386161⟩,
  ⟨3058965,3386122⟩,
  ⟨3058919,3386082⟩,
  ⟨3058874,3386043⟩,
  ⟨3058828,3386004⟩,
  ⟨3058782,3385964⟩,
  ⟨3058737,3385925⟩,
  ⟨3058691,3385885⟩,
  ⟨3058646,3385846⟩,
  ⟨3058600,3385807⟩,
  ⟨3058554,3385767⟩,
  ⟨3058509,3385728⟩,
  ⟨3058463,3385689⟩
]

theorem screenExample100000Block13920_13952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13920 screenExample100000Boundary13952 screenExample100000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13920 screenExample100000Rows13920_13952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13952_13984 : List CellEndpoint := [
  ⟨3058417,3385649⟩,
  ⟨3058372,3385610⟩,
  ⟨3058326,3385571⟩,
  ⟨3058281,3385531⟩,
  ⟨3058235,3385492⟩,
  ⟨3058189,3385453⟩,
  ⟨3058144,3385413⟩,
  ⟨3058098,3385374⟩,
  ⟨3058053,3385335⟩,
  ⟨3058007,3385295⟩,
  ⟨3057961,3385256⟩,
  ⟨3057916,3385217⟩,
  ⟨3057870,3385177⟩,
  ⟨3057825,3385138⟩,
  ⟨3057779,3385099⟩,
  ⟨3057733,3385059⟩,
  ⟨3057688,3385020⟩,
  ⟨3057642,3384981⟩,
  ⟨3057597,3384942⟩,
  ⟨3057551,3384902⟩,
  ⟨3057506,3384863⟩,
  ⟨3057460,3384824⟩,
  ⟨3057414,3384784⟩,
  ⟨3057369,3384745⟩,
  ⟨3057323,3384706⟩,
  ⟨3057278,3384667⟩,
  ⟨3057232,3384627⟩,
  ⟨3057187,3384588⟩,
  ⟨3057141,3384549⟩,
  ⟨3057096,3384509⟩,
  ⟨3057050,3384470⟩,
  ⟨3057004,3384431⟩
]

theorem screenExample100000Block13952_13984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13952 screenExample100000Boundary13984 screenExample100000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13952 screenExample100000Rows13952_13984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13984_14016 : List CellEndpoint := [
  ⟨3056959,3384392⟩,
  ⟨3056913,3384352⟩,
  ⟨3056868,3384313⟩,
  ⟨3056822,3384274⟩,
  ⟨3056777,3384235⟩,
  ⟨3056731,3384195⟩,
  ⟨3056686,3384156⟩,
  ⟨3056640,3384117⟩,
  ⟨3056595,3384078⟩,
  ⟨3056549,3384038⟩,
  ⟨3056504,3383999⟩,
  ⟨3056458,3383960⟩,
  ⟨3056413,3383921⟩,
  ⟨3056367,3383881⟩,
  ⟨3056321,3383842⟩,
  ⟨3056276,3383803⟩,
  ⟨3056230,3383764⟩,
  ⟨3056185,3383725⟩,
  ⟨3056139,3383685⟩,
  ⟨3056094,3383646⟩,
  ⟨3056048,3383607⟩,
  ⟨3056003,3383568⟩,
  ⟨3055957,3383528⟩,
  ⟨3055912,3383489⟩,
  ⟨3055866,3383450⟩,
  ⟨3055821,3383411⟩,
  ⟨3055776,3383372⟩,
  ⟨3055730,3383332⟩,
  ⟨3055685,3383293⟩,
  ⟨3055639,3383254⟩,
  ⟨3055594,3383215⟩,
  ⟨3055548,3383176⟩
]

theorem screenExample100000Block13984_14016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13984 screenExample100000Boundary14016 screenExample100000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13984 screenExample100000Rows13984_14016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14016_14048 : List CellEndpoint := [
  ⟨3055503,3383136⟩,
  ⟨3055457,3383097⟩,
  ⟨3055412,3383058⟩,
  ⟨3055366,3383019⟩,
  ⟨3055321,3382980⟩,
  ⟨3055275,3382941⟩,
  ⟨3055230,3382901⟩,
  ⟨3055184,3382862⟩,
  ⟨3055139,3382823⟩,
  ⟨3055094,3382784⟩,
  ⟨3055048,3382745⟩,
  ⟨3055003,3382706⟩,
  ⟨3054957,3382666⟩,
  ⟨3054912,3382627⟩,
  ⟨3054866,3382588⟩,
  ⟨3054821,3382549⟩,
  ⟨3054775,3382510⟩,
  ⟨3054730,3382471⟩,
  ⟨3054685,3382431⟩,
  ⟨3054639,3382392⟩,
  ⟨3054594,3382353⟩,
  ⟨3054548,3382314⟩,
  ⟨3054503,3382275⟩,
  ⟨3054457,3382236⟩,
  ⟨3054412,3382197⟩,
  ⟨3054367,3382158⟩,
  ⟨3054321,3382118⟩,
  ⟨3054276,3382079⟩,
  ⟨3054230,3382040⟩,
  ⟨3054185,3382001⟩,
  ⟨3054140,3381962⟩,
  ⟨3054094,3381923⟩
]

theorem screenExample100000Block14016_14048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14016 screenExample100000Boundary14048 screenExample100000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14016 screenExample100000Rows14016_14048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14048_14080 : List CellEndpoint := [
  ⟨3054049,3381884⟩,
  ⟨3054003,3381845⟩,
  ⟨3053958,3381805⟩,
  ⟨3053913,3381766⟩,
  ⟨3053867,3381727⟩,
  ⟨3053822,3381688⟩,
  ⟨3053777,3381649⟩,
  ⟨3053731,3381610⟩,
  ⟨3053686,3381571⟩,
  ⟨3053640,3381532⟩,
  ⟨3053595,3381493⟩,
  ⟨3053550,3381454⟩,
  ⟨3053504,3381415⟩,
  ⟨3053459,3381375⟩,
  ⟨3053414,3381336⟩,
  ⟨3053368,3381297⟩,
  ⟨3053323,3381258⟩,
  ⟨3053277,3381219⟩,
  ⟨3053232,3381180⟩,
  ⟨3053187,3381141⟩,
  ⟨3053141,3381102⟩,
  ⟨3053096,3381063⟩,
  ⟨3053051,3381024⟩,
  ⟨3053005,3380985⟩,
  ⟨3052960,3380946⟩,
  ⟨3052915,3380907⟩,
  ⟨3052869,3380868⟩,
  ⟨3052824,3380829⟩,
  ⟨3052779,3380790⟩,
  ⟨3052733,3380750⟩,
  ⟨3052688,3380711⟩,
  ⟨3052643,3380672⟩
]

theorem screenExample100000Block14048_14080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14048 screenExample100000Boundary14080 screenExample100000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14048 screenExample100000Rows14048_14080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13824_13888 : List CellEndpoint := screenExample100000Rows13824_13856++screenExample100000Rows13856_13888
theorem screenExample100000Block13824_13888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13824 screenExample100000Boundary13888 screenExample100000Rows13824_13888 :=
  screenExample100000Block13824_13856.append screenExample100000Block13856_13888

def screenExample100000Rows13888_13952 : List CellEndpoint := screenExample100000Rows13888_13920++screenExample100000Rows13920_13952
theorem screenExample100000Block13888_13952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13888 screenExample100000Boundary13952 screenExample100000Rows13888_13952 :=
  screenExample100000Block13888_13920.append screenExample100000Block13920_13952

def screenExample100000Rows13824_13952 : List CellEndpoint := screenExample100000Rows13824_13888++screenExample100000Rows13888_13952
theorem screenExample100000Block13824_13952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13824 screenExample100000Boundary13952 screenExample100000Rows13824_13952 :=
  screenExample100000Block13824_13888.append screenExample100000Block13888_13952

def screenExample100000Rows13952_14016 : List CellEndpoint := screenExample100000Rows13952_13984++screenExample100000Rows13984_14016
theorem screenExample100000Block13952_14016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13952 screenExample100000Boundary14016 screenExample100000Rows13952_14016 :=
  screenExample100000Block13952_13984.append screenExample100000Block13984_14016

def screenExample100000Rows14016_14080 : List CellEndpoint := screenExample100000Rows14016_14048++screenExample100000Rows14048_14080
theorem screenExample100000Block14016_14080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14016 screenExample100000Boundary14080 screenExample100000Rows14016_14080 :=
  screenExample100000Block14016_14048.append screenExample100000Block14048_14080

def screenExample100000Rows13952_14080 : List CellEndpoint := screenExample100000Rows13952_14016++screenExample100000Rows14016_14080
theorem screenExample100000Block13952_14080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13952 screenExample100000Boundary14080 screenExample100000Rows13952_14080 :=
  screenExample100000Block13952_14016.append screenExample100000Block14016_14080

def screenExample100000Rows13824_14080 : List CellEndpoint := screenExample100000Rows13824_13952++screenExample100000Rows13952_14080
theorem screenExample100000Block13824_14080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13824 screenExample100000Boundary14080 screenExample100000Rows13824_14080 :=
  screenExample100000Block13824_13952.append screenExample100000Block13952_14080

end V8.RealModel.ScreenGrid
