import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows14848_14880 : List CellEndpoint := [
  ⟨3018436,3351333⟩,
  ⟨3018392,3351296⟩,
  ⟨3018349,3351259⟩,
  ⟨3018305,3351221⟩,
  ⟨3018261,3351184⟩,
  ⟨3018218,3351147⟩,
  ⟨3018174,3351109⟩,
  ⟨3018130,3351072⟩,
  ⟨3018087,3351035⟩,
  ⟨3018043,3350998⟩,
  ⟨3017999,3350960⟩,
  ⟨3017956,3350923⟩,
  ⟨3017912,3350886⟩,
  ⟨3017869,3350848⟩,
  ⟨3017825,3350811⟩,
  ⟨3017781,3350774⟩,
  ⟨3017738,3350737⟩,
  ⟨3017694,3350699⟩,
  ⟨3017650,3350662⟩,
  ⟨3017607,3350625⟩,
  ⟨3017563,3350588⟩,
  ⟨3017519,3350550⟩,
  ⟨3017476,3350513⟩,
  ⟨3017432,3350476⟩,
  ⟨3017389,3350439⟩,
  ⟨3017345,3350401⟩,
  ⟨3017301,3350364⟩,
  ⟨3017258,3350327⟩,
  ⟨3017214,3350290⟩,
  ⟨3017170,3350252⟩,
  ⟨3017127,3350215⟩,
  ⟨3017083,3350178⟩
]

theorem screenExample100000Block14848_14880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14848 screenExample100000Boundary14880 screenExample100000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14848 screenExample100000Rows14848_14880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14880_14912 : List CellEndpoint := [
  ⟨3017040,3350141⟩,
  ⟨3016996,3350104⟩,
  ⟨3016952,3350066⟩,
  ⟨3016909,3350029⟩,
  ⟨3016865,3349992⟩,
  ⟨3016822,3349955⟩,
  ⟨3016778,3349917⟩,
  ⟨3016734,3349880⟩,
  ⟨3016691,3349843⟩,
  ⟨3016647,3349806⟩,
  ⟨3016604,3349769⟩,
  ⟨3016560,3349731⟩,
  ⟨3016517,3349694⟩,
  ⟨3016473,3349657⟩,
  ⟨3016429,3349620⟩,
  ⟨3016386,3349583⟩,
  ⟨3016342,3349545⟩,
  ⟨3016299,3349508⟩,
  ⟨3016255,3349471⟩,
  ⟨3016212,3349434⟩,
  ⟨3016168,3349397⟩,
  ⟨3016124,3349359⟩,
  ⟨3016081,3349322⟩,
  ⟨3016037,3349285⟩,
  ⟨3015994,3349248⟩,
  ⟨3015950,3349211⟩,
  ⟨3015907,3349174⟩,
  ⟨3015863,3349136⟩,
  ⟨3015820,3349099⟩,
  ⟨3015776,3349062⟩,
  ⟨3015732,3349025⟩,
  ⟨3015689,3348988⟩
]

theorem screenExample100000Block14880_14912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14880 screenExample100000Boundary14912 screenExample100000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14880 screenExample100000Rows14880_14912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14912_14944 : List CellEndpoint := [
  ⟨3015645,3348951⟩,
  ⟨3015602,3348913⟩,
  ⟨3015558,3348876⟩,
  ⟨3015515,3348839⟩,
  ⟨3015471,3348802⟩,
  ⟨3015428,3348765⟩,
  ⟨3015384,3348728⟩,
  ⟨3015341,3348690⟩,
  ⟨3015297,3348653⟩,
  ⟨3015254,3348616⟩,
  ⟨3015210,3348579⟩,
  ⟨3015167,3348542⟩,
  ⟨3015123,3348505⟩,
  ⟨3015079,3348468⟩,
  ⟨3015036,3348430⟩,
  ⟨3014992,3348393⟩,
  ⟨3014949,3348356⟩,
  ⟨3014905,3348319⟩,
  ⟨3014862,3348282⟩,
  ⟨3014818,3348245⟩,
  ⟨3014775,3348208⟩,
  ⟨3014731,3348171⟩,
  ⟨3014688,3348133⟩,
  ⟨3014644,3348096⟩,
  ⟨3014601,3348059⟩,
  ⟨3014557,3348022⟩,
  ⟨3014514,3347985⟩,
  ⟨3014470,3347948⟩,
  ⟨3014427,3347911⟩,
  ⟨3014384,3347874⟩,
  ⟨3014340,3347837⟩,
  ⟨3014297,3347800⟩
]

theorem screenExample100000Block14912_14944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14912 screenExample100000Boundary14944 screenExample100000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14912 screenExample100000Rows14912_14944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14944_14976 : List CellEndpoint := [
  ⟨3014253,3347762⟩,
  ⟨3014210,3347725⟩,
  ⟨3014166,3347688⟩,
  ⟨3014123,3347651⟩,
  ⟨3014079,3347614⟩,
  ⟨3014036,3347577⟩,
  ⟨3013992,3347540⟩,
  ⟨3013949,3347503⟩,
  ⟨3013905,3347466⟩,
  ⟨3013862,3347429⟩,
  ⟨3013818,3347392⟩,
  ⟨3013775,3347355⟩,
  ⟨3013732,3347318⟩,
  ⟨3013688,3347280⟩,
  ⟨3013645,3347243⟩,
  ⟨3013601,3347206⟩,
  ⟨3013558,3347169⟩,
  ⟨3013514,3347132⟩,
  ⟨3013471,3347095⟩,
  ⟨3013427,3347058⟩,
  ⟨3013384,3347021⟩,
  ⟨3013341,3346984⟩,
  ⟨3013297,3346947⟩,
  ⟨3013254,3346910⟩,
  ⟨3013210,3346873⟩,
  ⟨3013167,3346836⟩,
  ⟨3013123,3346799⟩,
  ⟨3013080,3346762⟩,
  ⟨3013037,3346725⟩,
  ⟨3012993,3346688⟩,
  ⟨3012950,3346651⟩,
  ⟨3012906,3346614⟩
]

theorem screenExample100000Block14944_14976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14944 screenExample100000Boundary14976 screenExample100000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14944 screenExample100000Rows14944_14976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14976_15008 : List CellEndpoint := [
  ⟨3012863,3346577⟩,
  ⟨3012820,3346540⟩,
  ⟨3012776,3346503⟩,
  ⟨3012733,3346466⟩,
  ⟨3012689,3346429⟩,
  ⟨3012646,3346391⟩,
  ⟨3012603,3346354⟩,
  ⟨3012559,3346317⟩,
  ⟨3012516,3346280⟩,
  ⟨3012472,3346243⟩,
  ⟨3012429,3346206⟩,
  ⟨3012386,3346169⟩,
  ⟨3012342,3346132⟩,
  ⟨3012299,3346095⟩,
  ⟨3012255,3346058⟩,
  ⟨3012212,3346021⟩,
  ⟨3012169,3345984⟩,
  ⟨3012125,3345947⟩,
  ⟨3012082,3345910⟩,
  ⟨3012039,3345874⟩,
  ⟨3011995,3345837⟩,
  ⟨3011952,3345800⟩,
  ⟨3011909,3345763⟩,
  ⟨3011865,3345726⟩,
  ⟨3011822,3345689⟩,
  ⟨3011778,3345652⟩,
  ⟨3011735,3345615⟩,
  ⟨3011692,3345578⟩,
  ⟨3011648,3345541⟩,
  ⟨3011605,3345504⟩,
  ⟨3011562,3345467⟩,
  ⟨3011518,3345430⟩
]

theorem screenExample100000Block14976_15008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14976 screenExample100000Boundary15008 screenExample100000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14976 screenExample100000Rows14976_15008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15008_15040 : List CellEndpoint := [
  ⟨3011475,3345393⟩,
  ⟨3011432,3345356⟩,
  ⟨3011388,3345319⟩,
  ⟨3011345,3345282⟩,
  ⟨3011302,3345245⟩,
  ⟨3011258,3345208⟩,
  ⟨3011215,3345171⟩,
  ⟨3011172,3345134⟩,
  ⟨3011128,3345097⟩,
  ⟨3011085,3345060⟩,
  ⟨3011042,3345023⟩,
  ⟨3010998,3344986⟩,
  ⟨3010955,3344950⟩,
  ⟨3010912,3344913⟩,
  ⟨3010868,3344876⟩,
  ⟨3010825,3344839⟩,
  ⟨3010782,3344802⟩,
  ⟨3010738,3344765⟩,
  ⟨3010695,3344728⟩,
  ⟨3010652,3344691⟩,
  ⟨3010608,3344654⟩,
  ⟨3010565,3344617⟩,
  ⟨3010522,3344580⟩,
  ⟨3010479,3344543⟩,
  ⟨3010435,3344507⟩,
  ⟨3010392,3344470⟩,
  ⟨3010349,3344433⟩,
  ⟨3010305,3344396⟩,
  ⟨3010262,3344359⟩,
  ⟨3010219,3344322⟩,
  ⟨3010175,3344285⟩,
  ⟨3010132,3344248⟩
]

theorem screenExample100000Block15008_15040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15008 screenExample100000Boundary15040 screenExample100000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15008 screenExample100000Rows15008_15040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15040_15072 : List CellEndpoint := [
  ⟨3010089,3344211⟩,
  ⟨3010046,3344174⟩,
  ⟨3010002,3344138⟩,
  ⟨3009959,3344101⟩,
  ⟨3009916,3344064⟩,
  ⟨3009872,3344027⟩,
  ⟨3009829,3343990⟩,
  ⟨3009786,3343953⟩,
  ⟨3009743,3343916⟩,
  ⟨3009699,3343879⟩,
  ⟨3009656,3343843⟩,
  ⟨3009613,3343806⟩,
  ⟨3009570,3343769⟩,
  ⟨3009526,3343732⟩,
  ⟨3009483,3343695⟩,
  ⟨3009440,3343658⟩,
  ⟨3009397,3343621⟩,
  ⟨3009353,3343585⟩,
  ⟨3009310,3343548⟩,
  ⟨3009267,3343511⟩,
  ⟨3009224,3343474⟩,
  ⟨3009180,3343437⟩,
  ⟨3009137,3343400⟩,
  ⟨3009094,3343363⟩,
  ⟨3009051,3343327⟩,
  ⟨3009007,3343290⟩,
  ⟨3008964,3343253⟩,
  ⟨3008921,3343216⟩,
  ⟨3008878,3343179⟩,
  ⟨3008834,3343142⟩,
  ⟨3008791,3343106⟩,
  ⟨3008748,3343069⟩
]

theorem screenExample100000Block15040_15072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15040 screenExample100000Boundary15072 screenExample100000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15040 screenExample100000Rows15040_15072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15072_15104 : List CellEndpoint := [
  ⟨3008705,3343032⟩,
  ⟨3008662,3342995⟩,
  ⟨3008618,3342958⟩,
  ⟨3008575,3342921⟩,
  ⟨3008532,3342885⟩,
  ⟨3008489,3342848⟩,
  ⟨3008446,3342811⟩,
  ⟨3008402,3342774⟩,
  ⟨3008359,3342737⟩,
  ⟨3008316,3342701⟩,
  ⟨3008273,3342664⟩,
  ⟨3008230,3342627⟩,
  ⟨3008186,3342590⟩,
  ⟨3008143,3342553⟩,
  ⟨3008100,3342517⟩,
  ⟨3008057,3342480⟩,
  ⟨3008014,3342443⟩,
  ⟨3007970,3342406⟩,
  ⟨3007927,3342369⟩,
  ⟨3007884,3342333⟩,
  ⟨3007841,3342296⟩,
  ⟨3007798,3342259⟩,
  ⟨3007754,3342222⟩,
  ⟨3007711,3342186⟩,
  ⟨3007668,3342149⟩,
  ⟨3007625,3342112⟩,
  ⟨3007582,3342075⟩,
  ⟨3007539,3342038⟩,
  ⟨3007495,3342002⟩,
  ⟨3007452,3341965⟩,
  ⟨3007409,3341928⟩,
  ⟨3007366,3341891⟩
]

theorem screenExample100000Block15072_15104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15072 screenExample100000Boundary15104 screenExample100000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15072 screenExample100000Rows15072_15104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14848_14912 : List CellEndpoint := screenExample100000Rows14848_14880++screenExample100000Rows14880_14912
theorem screenExample100000Block14848_14912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14848 screenExample100000Boundary14912 screenExample100000Rows14848_14912 :=
  screenExample100000Block14848_14880.append screenExample100000Block14880_14912

def screenExample100000Rows14912_14976 : List CellEndpoint := screenExample100000Rows14912_14944++screenExample100000Rows14944_14976
theorem screenExample100000Block14912_14976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14912 screenExample100000Boundary14976 screenExample100000Rows14912_14976 :=
  screenExample100000Block14912_14944.append screenExample100000Block14944_14976

def screenExample100000Rows14848_14976 : List CellEndpoint := screenExample100000Rows14848_14912++screenExample100000Rows14912_14976
theorem screenExample100000Block14848_14976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14848 screenExample100000Boundary14976 screenExample100000Rows14848_14976 :=
  screenExample100000Block14848_14912.append screenExample100000Block14912_14976

def screenExample100000Rows14976_15040 : List CellEndpoint := screenExample100000Rows14976_15008++screenExample100000Rows15008_15040
theorem screenExample100000Block14976_15040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14976 screenExample100000Boundary15040 screenExample100000Rows14976_15040 :=
  screenExample100000Block14976_15008.append screenExample100000Block15008_15040

def screenExample100000Rows15040_15104 : List CellEndpoint := screenExample100000Rows15040_15072++screenExample100000Rows15072_15104
theorem screenExample100000Block15040_15104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15040 screenExample100000Boundary15104 screenExample100000Rows15040_15104 :=
  screenExample100000Block15040_15072.append screenExample100000Block15072_15104

def screenExample100000Rows14976_15104 : List CellEndpoint := screenExample100000Rows14976_15040++screenExample100000Rows15040_15104
theorem screenExample100000Block14976_15104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14976 screenExample100000Boundary15104 screenExample100000Rows14976_15104 :=
  screenExample100000Block14976_15040.append screenExample100000Block15040_15104

def screenExample100000Rows14848_15104 : List CellEndpoint := screenExample100000Rows14848_14976++screenExample100000Rows14976_15104
theorem screenExample100000Block14848_15104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14848 screenExample100000Boundary15104 screenExample100000Rows14848_15104 :=
  screenExample100000Block14848_14976.append screenExample100000Block14976_15104

end V8.RealModel.ScreenGrid
