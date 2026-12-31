import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows15616_15648 : List CellEndpoint := [
  ⟨2985481,3323303⟩,
  ⟨2985438,3323267⟩,
  ⟨2985396,3323231⟩,
  ⟨2985354,3323196⟩,
  ⟨2985312,3323160⟩,
  ⟨2985270,3323124⟩,
  ⟨2985228,3323088⟩,
  ⟨2985185,3323053⟩,
  ⟨2985143,3323017⟩,
  ⟨2985101,3322981⟩,
  ⟨2985059,3322946⟩,
  ⟨2985017,3322910⟩,
  ⟨2984975,3322874⟩,
  ⟨2984932,3322838⟩,
  ⟨2984890,3322803⟩,
  ⟨2984848,3322767⟩,
  ⟨2984806,3322731⟩,
  ⟨2984764,3322696⟩,
  ⟨2984722,3322660⟩,
  ⟨2984679,3322624⟩,
  ⟨2984637,3322589⟩,
  ⟨2984595,3322553⟩,
  ⟨2984553,3322517⟩,
  ⟨2984511,3322482⟩,
  ⟨2984469,3322446⟩,
  ⟨2984427,3322410⟩,
  ⟨2984385,3322375⟩,
  ⟨2984342,3322339⟩,
  ⟨2984300,3322303⟩,
  ⟨2984258,3322268⟩,
  ⟨2984216,3322232⟩,
  ⟨2984174,3322196⟩
]

theorem screenExample100000Block15616_15648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15616 screenExample100000Boundary15648 screenExample100000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15616 screenExample100000Rows15616_15648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15648_15680 : List CellEndpoint := [
  ⟨2984132,3322161⟩,
  ⟨2984090,3322125⟩,
  ⟨2984048,3322089⟩,
  ⟨2984005,3322054⟩,
  ⟨2983963,3322018⟩,
  ⟨2983921,3321982⟩,
  ⟨2983879,3321947⟩,
  ⟨2983837,3321911⟩,
  ⟨2983795,3321875⟩,
  ⟨2983753,3321840⟩,
  ⟨2983711,3321804⟩,
  ⟨2983669,3321768⟩,
  ⟨2983626,3321733⟩,
  ⟨2983584,3321697⟩,
  ⟨2983542,3321661⟩,
  ⟨2983500,3321626⟩,
  ⟨2983458,3321590⟩,
  ⟨2983416,3321555⟩,
  ⟨2983374,3321519⟩,
  ⟨2983332,3321483⟩,
  ⟨2983290,3321448⟩,
  ⟨2983248,3321412⟩,
  ⟨2983206,3321376⟩,
  ⟨2983163,3321341⟩,
  ⟨2983121,3321305⟩,
  ⟨2983079,3321270⟩,
  ⟨2983037,3321234⟩,
  ⟨2982995,3321198⟩,
  ⟨2982953,3321163⟩,
  ⟨2982911,3321127⟩,
  ⟨2982869,3321092⟩,
  ⟨2982827,3321056⟩
]

theorem screenExample100000Block15648_15680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15648 screenExample100000Boundary15680 screenExample100000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15648 screenExample100000Rows15648_15680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15680_15712 : List CellEndpoint := [
  ⟨2982785,3321020⟩,
  ⟨2982743,3320985⟩,
  ⟨2982701,3320949⟩,
  ⟨2982659,3320914⟩,
  ⟨2982617,3320878⟩,
  ⟨2982575,3320842⟩,
  ⟨2982533,3320807⟩,
  ⟨2982491,3320771⟩,
  ⟨2982448,3320736⟩,
  ⟨2982406,3320700⟩,
  ⟨2982364,3320665⟩,
  ⟨2982322,3320629⟩,
  ⟨2982280,3320593⟩,
  ⟨2982238,3320558⟩,
  ⟨2982196,3320522⟩,
  ⟨2982154,3320487⟩,
  ⟨2982112,3320451⟩,
  ⟨2982070,3320415⟩,
  ⟨2982028,3320380⟩,
  ⟨2981986,3320344⟩,
  ⟨2981944,3320309⟩,
  ⟨2981902,3320273⟩,
  ⟨2981860,3320238⟩,
  ⟨2981818,3320202⟩,
  ⟨2981776,3320167⟩,
  ⟨2981734,3320131⟩,
  ⟨2981692,3320095⟩,
  ⟨2981650,3320060⟩,
  ⟨2981608,3320024⟩,
  ⟨2981566,3319989⟩,
  ⟨2981524,3319953⟩,
  ⟨2981482,3319918⟩
]

theorem screenExample100000Block15680_15712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15680 screenExample100000Boundary15712 screenExample100000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15680 screenExample100000Rows15680_15712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15712_15744 : List CellEndpoint := [
  ⟨2981440,3319882⟩,
  ⟨2981398,3319847⟩,
  ⟨2981356,3319811⟩,
  ⟨2981314,3319776⟩,
  ⟨2981272,3319740⟩,
  ⟨2981230,3319705⟩,
  ⟨2981188,3319669⟩,
  ⟨2981146,3319634⟩,
  ⟨2981104,3319598⟩,
  ⟨2981062,3319562⟩,
  ⟨2981020,3319527⟩,
  ⟨2980978,3319491⟩,
  ⟨2980936,3319456⟩,
  ⟨2980894,3319420⟩,
  ⟨2980852,3319385⟩,
  ⟨2980810,3319349⟩,
  ⟨2980768,3319314⟩,
  ⟨2980726,3319278⟩,
  ⟨2980684,3319243⟩,
  ⟨2980642,3319207⟩,
  ⟨2980600,3319172⟩,
  ⟨2980558,3319136⟩,
  ⟨2980516,3319101⟩,
  ⟨2980474,3319065⟩,
  ⟨2980432,3319030⟩,
  ⟨2980391,3318994⟩,
  ⟨2980349,3318959⟩,
  ⟨2980307,3318923⟩,
  ⟨2980265,3318888⟩,
  ⟨2980223,3318852⟩,
  ⟨2980181,3318817⟩,
  ⟨2980139,3318781⟩
]

theorem screenExample100000Block15712_15744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15712 screenExample100000Boundary15744 screenExample100000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15712 screenExample100000Rows15712_15744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15744_15776 : List CellEndpoint := [
  ⟨2980097,3318746⟩,
  ⟨2980055,3318711⟩,
  ⟨2980013,3318675⟩,
  ⟨2979971,3318640⟩,
  ⟨2979929,3318604⟩,
  ⟨2979887,3318569⟩,
  ⟨2979845,3318533⟩,
  ⟨2979803,3318498⟩,
  ⟨2979761,3318462⟩,
  ⟨2979719,3318427⟩,
  ⟨2979678,3318391⟩,
  ⟨2979636,3318356⟩,
  ⟨2979594,3318320⟩,
  ⟨2979552,3318285⟩,
  ⟨2979510,3318250⟩,
  ⟨2979468,3318214⟩,
  ⟨2979426,3318179⟩,
  ⟨2979384,3318143⟩,
  ⟨2979342,3318108⟩,
  ⟨2979300,3318072⟩,
  ⟨2979258,3318037⟩,
  ⟨2979216,3318001⟩,
  ⟨2979175,3317966⟩,
  ⟨2979133,3317931⟩,
  ⟨2979091,3317895⟩,
  ⟨2979049,3317860⟩,
  ⟨2979007,3317824⟩,
  ⟨2978965,3317789⟩,
  ⟨2978923,3317753⟩,
  ⟨2978881,3317718⟩,
  ⟨2978839,3317683⟩,
  ⟨2978797,3317647⟩
]

theorem screenExample100000Block15744_15776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15744 screenExample100000Boundary15776 screenExample100000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15744 screenExample100000Rows15744_15776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15776_15808 : List CellEndpoint := [
  ⟨2978756,3317612⟩,
  ⟨2978714,3317576⟩,
  ⟨2978672,3317541⟩,
  ⟨2978630,3317506⟩,
  ⟨2978588,3317470⟩,
  ⟨2978546,3317435⟩,
  ⟨2978504,3317399⟩,
  ⟨2978462,3317364⟩,
  ⟨2978421,3317329⟩,
  ⟨2978379,3317293⟩,
  ⟨2978337,3317258⟩,
  ⟨2978295,3317222⟩,
  ⟨2978253,3317187⟩,
  ⟨2978211,3317152⟩,
  ⟨2978169,3317116⟩,
  ⟨2978127,3317081⟩,
  ⟨2978086,3317045⟩,
  ⟨2978044,3317010⟩,
  ⟨2978002,3316975⟩,
  ⟨2977960,3316939⟩,
  ⟨2977918,3316904⟩,
  ⟨2977876,3316869⟩,
  ⟨2977835,3316833⟩,
  ⟨2977793,3316798⟩,
  ⟨2977751,3316762⟩,
  ⟨2977709,3316727⟩,
  ⟨2977667,3316692⟩,
  ⟨2977625,3316656⟩,
  ⟨2977583,3316621⟩,
  ⟨2977542,3316586⟩,
  ⟨2977500,3316550⟩,
  ⟨2977458,3316515⟩
]

theorem screenExample100000Block15776_15808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15776 screenExample100000Boundary15808 screenExample100000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15776 screenExample100000Rows15776_15808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15808_15840 : List CellEndpoint := [
  ⟨2977416,3316480⟩,
  ⟨2977374,3316444⟩,
  ⟨2977333,3316409⟩,
  ⟨2977291,3316373⟩,
  ⟨2977249,3316338⟩,
  ⟨2977207,3316303⟩,
  ⟨2977165,3316267⟩,
  ⟨2977123,3316232⟩,
  ⟨2977082,3316197⟩,
  ⟨2977040,3316161⟩,
  ⟨2976998,3316126⟩,
  ⟨2976956,3316091⟩,
  ⟨2976914,3316055⟩,
  ⟨2976873,3316020⟩,
  ⟨2976831,3315985⟩,
  ⟨2976789,3315949⟩,
  ⟨2976747,3315914⟩,
  ⟨2976705,3315879⟩,
  ⟨2976664,3315843⟩,
  ⟨2976622,3315808⟩,
  ⟨2976580,3315773⟩,
  ⟨2976538,3315738⟩,
  ⟨2976496,3315702⟩,
  ⟨2976455,3315667⟩,
  ⟨2976413,3315632⟩,
  ⟨2976371,3315596⟩,
  ⟨2976329,3315561⟩,
  ⟨2976287,3315526⟩,
  ⟨2976246,3315490⟩,
  ⟨2976204,3315455⟩,
  ⟨2976162,3315420⟩,
  ⟨2976120,3315384⟩
]

theorem screenExample100000Block15808_15840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15808 screenExample100000Boundary15840 screenExample100000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15808 screenExample100000Rows15808_15840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15840_15872 : List CellEndpoint := [
  ⟨2976079,3315349⟩,
  ⟨2976037,3315314⟩,
  ⟨2975995,3315279⟩,
  ⟨2975953,3315243⟩,
  ⟨2975911,3315208⟩,
  ⟨2975870,3315173⟩,
  ⟨2975828,3315137⟩,
  ⟨2975786,3315102⟩,
  ⟨2975744,3315067⟩,
  ⟨2975703,3315032⟩,
  ⟨2975661,3314996⟩,
  ⟨2975619,3314961⟩,
  ⟨2975577,3314926⟩,
  ⟨2975536,3314891⟩,
  ⟨2975494,3314855⟩,
  ⟨2975452,3314820⟩,
  ⟨2975410,3314785⟩,
  ⟨2975369,3314750⟩,
  ⟨2975327,3314714⟩,
  ⟨2975285,3314679⟩,
  ⟨2975244,3314644⟩,
  ⟨2975202,3314608⟩,
  ⟨2975160,3314573⟩,
  ⟨2975118,3314538⟩,
  ⟨2975077,3314503⟩,
  ⟨2975035,3314467⟩,
  ⟨2974993,3314432⟩,
  ⟨2974951,3314397⟩,
  ⟨2974910,3314362⟩,
  ⟨2974868,3314327⟩,
  ⟨2974826,3314291⟩,
  ⟨2974785,3314256⟩
]

theorem screenExample100000Block15840_15872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15840 screenExample100000Boundary15872 screenExample100000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15840 screenExample100000Rows15840_15872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15616_15680 : List CellEndpoint := screenExample100000Rows15616_15648++screenExample100000Rows15648_15680
theorem screenExample100000Block15616_15680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15616 screenExample100000Boundary15680 screenExample100000Rows15616_15680 :=
  screenExample100000Block15616_15648.append screenExample100000Block15648_15680

def screenExample100000Rows15680_15744 : List CellEndpoint := screenExample100000Rows15680_15712++screenExample100000Rows15712_15744
theorem screenExample100000Block15680_15744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15680 screenExample100000Boundary15744 screenExample100000Rows15680_15744 :=
  screenExample100000Block15680_15712.append screenExample100000Block15712_15744

def screenExample100000Rows15616_15744 : List CellEndpoint := screenExample100000Rows15616_15680++screenExample100000Rows15680_15744
theorem screenExample100000Block15616_15744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15616 screenExample100000Boundary15744 screenExample100000Rows15616_15744 :=
  screenExample100000Block15616_15680.append screenExample100000Block15680_15744

def screenExample100000Rows15744_15808 : List CellEndpoint := screenExample100000Rows15744_15776++screenExample100000Rows15776_15808
theorem screenExample100000Block15744_15808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15744 screenExample100000Boundary15808 screenExample100000Rows15744_15808 :=
  screenExample100000Block15744_15776.append screenExample100000Block15776_15808

def screenExample100000Rows15808_15872 : List CellEndpoint := screenExample100000Rows15808_15840++screenExample100000Rows15840_15872
theorem screenExample100000Block15808_15872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15808 screenExample100000Boundary15872 screenExample100000Rows15808_15872 :=
  screenExample100000Block15808_15840.append screenExample100000Block15840_15872

def screenExample100000Rows15744_15872 : List CellEndpoint := screenExample100000Rows15744_15808++screenExample100000Rows15808_15872
theorem screenExample100000Block15744_15872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15744 screenExample100000Boundary15872 screenExample100000Rows15744_15872 :=
  screenExample100000Block15744_15808.append screenExample100000Block15808_15872

def screenExample100000Rows15616_15872 : List CellEndpoint := screenExample100000Rows15616_15744++screenExample100000Rows15744_15872
theorem screenExample100000Block15616_15872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15616 screenExample100000Boundary15872 screenExample100000Rows15616_15872 :=
  screenExample100000Block15616_15744.append screenExample100000Block15744_15872

end V8.RealModel.ScreenGrid
