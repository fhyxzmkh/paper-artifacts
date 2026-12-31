import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows12800_12832 : List CellEndpoint := [
  ⟨3112588,3432666⟩,
  ⟨3112539,3432624⟩,
  ⟨3112491,3432581⟩,
  ⟨3112442,3432539⟩,
  ⟨3112394,3432497⟩,
  ⟨3112345,3432454⟩,
  ⟨3112297,3432412⟩,
  ⟨3112248,3432370⟩,
  ⟨3112200,3432327⟩,
  ⟨3112151,3432285⟩,
  ⟨3112103,3432243⟩,
  ⟨3112055,3432200⟩,
  ⟨3112006,3432158⟩,
  ⟨3111958,3432116⟩,
  ⟨3111909,3432073⟩,
  ⟨3111861,3432031⟩,
  ⟨3111812,3431989⟩,
  ⟨3111764,3431946⟩,
  ⟨3111715,3431904⟩,
  ⟨3111667,3431862⟩,
  ⟨3111618,3431819⟩,
  ⟨3111570,3431777⟩,
  ⟨3111521,3431735⟩,
  ⟨3111473,3431693⟩,
  ⟨3111425,3431650⟩,
  ⟨3111376,3431608⟩,
  ⟨3111328,3431566⟩,
  ⟨3111279,3431523⟩,
  ⟨3111231,3431481⟩,
  ⟨3111182,3431439⟩,
  ⟨3111134,3431396⟩,
  ⟨3111085,3431354⟩
]

theorem screenExample100000Block12800_12832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12800 screenExample100000Boundary12832 screenExample100000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12800 screenExample100000Rows12800_12832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12832_12864 : List CellEndpoint := [
  ⟨3111037,3431312⟩,
  ⟨3110989,3431270⟩,
  ⟨3110940,3431227⟩,
  ⟨3110892,3431185⟩,
  ⟨3110843,3431143⟩,
  ⟨3110795,3431101⟩,
  ⟨3110747,3431058⟩,
  ⟨3110698,3431016⟩,
  ⟨3110650,3430974⟩,
  ⟨3110601,3430932⟩,
  ⟨3110553,3430889⟩,
  ⟨3110505,3430847⟩,
  ⟨3110456,3430805⟩,
  ⟨3110408,3430763⟩,
  ⟨3110359,3430720⟩,
  ⟨3110311,3430678⟩,
  ⟨3110263,3430636⟩,
  ⟨3110214,3430594⟩,
  ⟨3110166,3430551⟩,
  ⟨3110117,3430509⟩,
  ⟨3110069,3430467⟩,
  ⟨3110021,3430425⟩,
  ⟨3109972,3430382⟩,
  ⟨3109924,3430340⟩,
  ⟨3109876,3430298⟩,
  ⟨3109827,3430256⟩,
  ⟨3109779,3430214⟩,
  ⟨3109730,3430171⟩,
  ⟨3109682,3430129⟩,
  ⟨3109634,3430087⟩,
  ⟨3109585,3430045⟩,
  ⟨3109537,3430003⟩
]

theorem screenExample100000Block12832_12864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12832 screenExample100000Boundary12864 screenExample100000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12832 screenExample100000Rows12832_12864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12864_12896 : List CellEndpoint := [
  ⟨3109489,3429960⟩,
  ⟨3109440,3429918⟩,
  ⟨3109392,3429876⟩,
  ⟨3109344,3429834⟩,
  ⟨3109295,3429792⟩,
  ⟨3109247,3429750⟩,
  ⟨3109199,3429707⟩,
  ⟨3109150,3429665⟩,
  ⟨3109102,3429623⟩,
  ⟨3109054,3429581⟩,
  ⟨3109005,3429539⟩,
  ⟨3108957,3429497⟩,
  ⟨3108909,3429454⟩,
  ⟨3108860,3429412⟩,
  ⟨3108812,3429370⟩,
  ⟨3108764,3429328⟩,
  ⟨3108716,3429286⟩,
  ⟨3108667,3429244⟩,
  ⟨3108619,3429202⟩,
  ⟨3108571,3429159⟩,
  ⟨3108522,3429117⟩,
  ⟨3108474,3429075⟩,
  ⟨3108426,3429033⟩,
  ⟨3108378,3428991⟩,
  ⟨3108329,3428949⟩,
  ⟨3108281,3428907⟩,
  ⟨3108233,3428865⟩,
  ⟨3108184,3428822⟩,
  ⟨3108136,3428780⟩,
  ⟨3108088,3428738⟩,
  ⟨3108040,3428696⟩,
  ⟨3107991,3428654⟩
]

theorem screenExample100000Block12864_12896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12864 screenExample100000Boundary12896 screenExample100000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12864 screenExample100000Rows12864_12896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12896_12928 : List CellEndpoint := [
  ⟨3107943,3428612⟩,
  ⟨3107895,3428570⟩,
  ⟨3107847,3428528⟩,
  ⟨3107798,3428486⟩,
  ⟨3107750,3428444⟩,
  ⟨3107702,3428402⟩,
  ⟨3107654,3428359⟩,
  ⟨3107605,3428317⟩,
  ⟨3107557,3428275⟩,
  ⟨3107509,3428233⟩,
  ⟨3107461,3428191⟩,
  ⟨3107413,3428149⟩,
  ⟨3107364,3428107⟩,
  ⟨3107316,3428065⟩,
  ⟨3107268,3428023⟩,
  ⟨3107220,3427981⟩,
  ⟨3107172,3427939⟩,
  ⟨3107123,3427897⟩,
  ⟨3107075,3427855⟩,
  ⟨3107027,3427813⟩,
  ⟨3106979,3427771⟩,
  ⟨3106931,3427729⟩,
  ⟨3106882,3427687⟩,
  ⟨3106834,3427645⟩,
  ⟨3106786,3427602⟩,
  ⟨3106738,3427560⟩,
  ⟨3106690,3427518⟩,
  ⟨3106641,3427476⟩,
  ⟨3106593,3427434⟩,
  ⟨3106545,3427392⟩,
  ⟨3106497,3427350⟩,
  ⟨3106449,3427308⟩
]

theorem screenExample100000Block12896_12928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12896 screenExample100000Boundary12928 screenExample100000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12896 screenExample100000Rows12896_12928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12928_12960 : List CellEndpoint := [
  ⟨3106401,3427266⟩,
  ⟨3106352,3427224⟩,
  ⟨3106304,3427182⟩,
  ⟨3106256,3427140⟩,
  ⟨3106208,3427098⟩,
  ⟨3106160,3427056⟩,
  ⟨3106112,3427014⟩,
  ⟨3106064,3426972⟩,
  ⟨3106015,3426930⟩,
  ⟨3105967,3426888⟩,
  ⟨3105919,3426846⟩,
  ⟨3105871,3426804⟩,
  ⟨3105823,3426762⟩,
  ⟨3105775,3426721⟩,
  ⟨3105727,3426679⟩,
  ⟨3105678,3426637⟩,
  ⟨3105630,3426595⟩,
  ⟨3105582,3426553⟩,
  ⟨3105534,3426511⟩,
  ⟨3105486,3426469⟩,
  ⟨3105438,3426427⟩,
  ⟨3105390,3426385⟩,
  ⟨3105342,3426343⟩,
  ⟨3105294,3426301⟩,
  ⟨3105245,3426259⟩,
  ⟨3105197,3426217⟩,
  ⟨3105149,3426175⟩,
  ⟨3105101,3426133⟩,
  ⟨3105053,3426091⟩,
  ⟨3105005,3426049⟩,
  ⟨3104957,3426007⟩,
  ⟨3104909,3425965⟩
]

theorem screenExample100000Block12928_12960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12928 screenExample100000Boundary12960 screenExample100000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12928 screenExample100000Rows12928_12960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12960_12992 : List CellEndpoint := [
  ⟨3104861,3425924⟩,
  ⟨3104813,3425882⟩,
  ⟨3104765,3425840⟩,
  ⟨3104716,3425798⟩,
  ⟨3104668,3425756⟩,
  ⟨3104620,3425714⟩,
  ⟨3104572,3425672⟩,
  ⟨3104524,3425630⟩,
  ⟨3104476,3425588⟩,
  ⟨3104428,3425546⟩,
  ⟨3104380,3425505⟩,
  ⟨3104332,3425463⟩,
  ⟨3104284,3425421⟩,
  ⟨3104236,3425379⟩,
  ⟨3104188,3425337⟩,
  ⟨3104140,3425295⟩,
  ⟨3104092,3425253⟩,
  ⟨3104044,3425211⟩,
  ⟨3103996,3425170⟩,
  ⟨3103948,3425128⟩,
  ⟨3103900,3425086⟩,
  ⟨3103852,3425044⟩,
  ⟨3103804,3425002⟩,
  ⟨3103756,3424960⟩,
  ⟨3103707,3424918⟩,
  ⟨3103659,3424877⟩,
  ⟨3103611,3424835⟩,
  ⟨3103563,3424793⟩,
  ⟨3103515,3424751⟩,
  ⟨3103467,3424709⟩,
  ⟨3103419,3424667⟩,
  ⟨3103371,3424625⟩
]

theorem screenExample100000Block12960_12992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12960 screenExample100000Boundary12992 screenExample100000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12960 screenExample100000Rows12960_12992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12992_13024 : List CellEndpoint := [
  ⟨3103323,3424584⟩,
  ⟨3103275,3424542⟩,
  ⟨3103227,3424500⟩,
  ⟨3103180,3424458⟩,
  ⟨3103132,3424416⟩,
  ⟨3103084,3424375⟩,
  ⟨3103036,3424333⟩,
  ⟨3102988,3424291⟩,
  ⟨3102940,3424249⟩,
  ⟨3102892,3424207⟩,
  ⟨3102844,3424166⟩,
  ⟨3102796,3424124⟩,
  ⟨3102748,3424082⟩,
  ⟨3102700,3424040⟩,
  ⟨3102652,3423998⟩,
  ⟨3102604,3423957⟩,
  ⟨3102556,3423915⟩,
  ⟨3102508,3423873⟩,
  ⟨3102460,3423831⟩,
  ⟨3102412,3423789⟩,
  ⟨3102364,3423748⟩,
  ⟨3102316,3423706⟩,
  ⟨3102268,3423664⟩,
  ⟨3102220,3423622⟩,
  ⟨3102172,3423581⟩,
  ⟨3102124,3423539⟩,
  ⟨3102077,3423497⟩,
  ⟨3102029,3423455⟩,
  ⟨3101981,3423414⟩,
  ⟨3101933,3423372⟩,
  ⟨3101885,3423330⟩,
  ⟨3101837,3423288⟩
]

theorem screenExample100000Block12992_13024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12992 screenExample100000Boundary13024 screenExample100000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12992 screenExample100000Rows12992_13024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13024_13056 : List CellEndpoint := [
  ⟨3101789,3423247⟩,
  ⟨3101741,3423205⟩,
  ⟨3101693,3423163⟩,
  ⟨3101645,3423121⟩,
  ⟨3101597,3423080⟩,
  ⟨3101550,3423038⟩,
  ⟨3101502,3422996⟩,
  ⟨3101454,3422954⟩,
  ⟨3101406,3422913⟩,
  ⟨3101358,3422871⟩,
  ⟨3101310,3422829⟩,
  ⟨3101262,3422788⟩,
  ⟨3101214,3422746⟩,
  ⟨3101166,3422704⟩,
  ⟨3101119,3422663⟩,
  ⟨3101071,3422621⟩,
  ⟨3101023,3422579⟩,
  ⟨3100975,3422537⟩,
  ⟨3100927,3422496⟩,
  ⟨3100879,3422454⟩,
  ⟨3100831,3422412⟩,
  ⟨3100784,3422371⟩,
  ⟨3100736,3422329⟩,
  ⟨3100688,3422287⟩,
  ⟨3100640,3422246⟩,
  ⟨3100592,3422204⟩,
  ⟨3100544,3422162⟩,
  ⟨3100496,3422121⟩,
  ⟨3100449,3422079⟩,
  ⟨3100401,3422037⟩,
  ⟨3100353,3421996⟩,
  ⟨3100305,3421954⟩
]

theorem screenExample100000Block13024_13056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13024 screenExample100000Boundary13056 screenExample100000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13024 screenExample100000Rows13024_13056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12800_12864 : List CellEndpoint := screenExample100000Rows12800_12832++screenExample100000Rows12832_12864
theorem screenExample100000Block12800_12864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12800 screenExample100000Boundary12864 screenExample100000Rows12800_12864 :=
  screenExample100000Block12800_12832.append screenExample100000Block12832_12864

def screenExample100000Rows12864_12928 : List CellEndpoint := screenExample100000Rows12864_12896++screenExample100000Rows12896_12928
theorem screenExample100000Block12864_12928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12864 screenExample100000Boundary12928 screenExample100000Rows12864_12928 :=
  screenExample100000Block12864_12896.append screenExample100000Block12896_12928

def screenExample100000Rows12800_12928 : List CellEndpoint := screenExample100000Rows12800_12864++screenExample100000Rows12864_12928
theorem screenExample100000Block12800_12928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12800 screenExample100000Boundary12928 screenExample100000Rows12800_12928 :=
  screenExample100000Block12800_12864.append screenExample100000Block12864_12928

def screenExample100000Rows12928_12992 : List CellEndpoint := screenExample100000Rows12928_12960++screenExample100000Rows12960_12992
theorem screenExample100000Block12928_12992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12928 screenExample100000Boundary12992 screenExample100000Rows12928_12992 :=
  screenExample100000Block12928_12960.append screenExample100000Block12960_12992

def screenExample100000Rows12992_13056 : List CellEndpoint := screenExample100000Rows12992_13024++screenExample100000Rows13024_13056
theorem screenExample100000Block12992_13056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12992 screenExample100000Boundary13056 screenExample100000Rows12992_13056 :=
  screenExample100000Block12992_13024.append screenExample100000Block13024_13056

def screenExample100000Rows12928_13056 : List CellEndpoint := screenExample100000Rows12928_12992++screenExample100000Rows12992_13056
theorem screenExample100000Block12928_13056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12928 screenExample100000Boundary13056 screenExample100000Rows12928_13056 :=
  screenExample100000Block12928_12992.append screenExample100000Block12992_13056

def screenExample100000Rows12800_13056 : List CellEndpoint := screenExample100000Rows12800_12928++screenExample100000Rows12928_13056
theorem screenExample100000Block12800_13056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12800 screenExample100000Boundary13056 screenExample100000Rows12800_13056 :=
  screenExample100000Block12800_12928.append screenExample100000Block12928_13056

end V8.RealModel.ScreenGrid
