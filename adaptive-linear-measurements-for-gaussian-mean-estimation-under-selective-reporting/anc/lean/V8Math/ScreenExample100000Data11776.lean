import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows11776_11808 : List CellEndpoint := [
  ⟨3163780,3477627⟩,
  ⟨3163728,3477581⟩,
  ⟨3163677,3477536⟩,
  ⟨3163625,3477490⟩,
  ⟨3163574,3477444⟩,
  ⟨3163522,3477399⟩,
  ⟨3163470,3477353⟩,
  ⟨3163419,3477308⟩,
  ⟨3163367,3477262⟩,
  ⟨3163316,3477217⟩,
  ⟨3163264,3477171⟩,
  ⟨3163213,3477126⟩,
  ⟨3163161,3477080⟩,
  ⟨3163110,3477035⟩,
  ⟨3163058,3476989⟩,
  ⟨3163007,3476944⟩,
  ⟨3162955,3476899⟩,
  ⟨3162904,3476853⟩,
  ⟨3162852,3476808⟩,
  ⟨3162801,3476762⟩,
  ⟨3162749,3476717⟩,
  ⟨3162698,3476671⟩,
  ⟨3162646,3476626⟩,
  ⟨3162595,3476580⟩,
  ⟨3162543,3476535⟩,
  ⟨3162492,3476489⟩,
  ⟨3162440,3476444⟩,
  ⟨3162389,3476399⟩,
  ⟨3162338,3476353⟩,
  ⟨3162286,3476308⟩,
  ⟨3162235,3476262⟩,
  ⟨3162183,3476217⟩
]

theorem screenExample100000Block11776_11808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11776 screenExample100000Boundary11808 screenExample100000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11776 screenExample100000Rows11776_11808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11808_11840 : List CellEndpoint := [
  ⟨3162132,3476171⟩,
  ⟨3162080,3476126⟩,
  ⟨3162029,3476081⟩,
  ⟨3161977,3476035⟩,
  ⟨3161926,3475990⟩,
  ⟨3161875,3475944⟩,
  ⟨3161823,3475899⟩,
  ⟨3161772,3475853⟩,
  ⟨3161720,3475808⟩,
  ⟨3161669,3475763⟩,
  ⟨3161617,3475717⟩,
  ⟨3161566,3475672⟩,
  ⟨3161515,3475627⟩,
  ⟨3161463,3475581⟩,
  ⟨3161412,3475536⟩,
  ⟨3161360,3475490⟩,
  ⟨3161309,3475445⟩,
  ⟨3161258,3475400⟩,
  ⟨3161206,3475354⟩,
  ⟨3161155,3475309⟩,
  ⟨3161103,3475264⟩,
  ⟨3161052,3475218⟩,
  ⟨3161001,3475173⟩,
  ⟨3160949,3475128⟩,
  ⟨3160898,3475082⟩,
  ⟨3160846,3475037⟩,
  ⟨3160795,3474991⟩,
  ⟨3160744,3474946⟩,
  ⟨3160692,3474901⟩,
  ⟨3160641,3474856⟩,
  ⟨3160590,3474810⟩,
  ⟨3160538,3474765⟩
]

theorem screenExample100000Block11808_11840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11808 screenExample100000Boundary11840 screenExample100000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11808 screenExample100000Rows11808_11840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11840_11872 : List CellEndpoint := [
  ⟨3160487,3474720⟩,
  ⟨3160436,3474674⟩,
  ⟨3160384,3474629⟩,
  ⟨3160333,3474584⟩,
  ⟨3160282,3474538⟩,
  ⟨3160230,3474493⟩,
  ⟨3160179,3474448⟩,
  ⟨3160128,3474402⟩,
  ⟨3160076,3474357⟩,
  ⟨3160025,3474312⟩,
  ⟨3159974,3474267⟩,
  ⟨3159922,3474221⟩,
  ⟨3159871,3474176⟩,
  ⟨3159820,3474131⟩,
  ⟨3159768,3474085⟩,
  ⟨3159717,3474040⟩,
  ⟨3159666,3473995⟩,
  ⟨3159615,3473950⟩,
  ⟨3159563,3473904⟩,
  ⟨3159512,3473859⟩,
  ⟨3159461,3473814⟩,
  ⟨3159409,3473769⟩,
  ⟨3159358,3473723⟩,
  ⟨3159307,3473678⟩,
  ⟨3159256,3473633⟩,
  ⟨3159204,3473588⟩,
  ⟨3159153,3473542⟩,
  ⟨3159102,3473497⟩,
  ⟨3159050,3473452⟩,
  ⟨3158999,3473407⟩,
  ⟨3158948,3473362⟩,
  ⟨3158897,3473316⟩
]

theorem screenExample100000Block11840_11872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11840 screenExample100000Boundary11872 screenExample100000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11840 screenExample100000Rows11840_11872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11872_11904 : List CellEndpoint := [
  ⟨3158845,3473271⟩,
  ⟨3158794,3473226⟩,
  ⟨3158743,3473181⟩,
  ⟨3158692,3473135⟩,
  ⟨3158640,3473090⟩,
  ⟨3158589,3473045⟩,
  ⟨3158538,3473000⟩,
  ⟨3158487,3472955⟩,
  ⟨3158436,3472910⟩,
  ⟨3158384,3472864⟩,
  ⟨3158333,3472819⟩,
  ⟨3158282,3472774⟩,
  ⟨3158231,3472729⟩,
  ⟨3158179,3472684⟩,
  ⟨3158128,3472638⟩,
  ⟨3158077,3472593⟩,
  ⟨3158026,3472548⟩,
  ⟨3157975,3472503⟩,
  ⟨3157923,3472458⟩,
  ⟨3157872,3472413⟩,
  ⟨3157821,3472368⟩,
  ⟨3157770,3472322⟩,
  ⟨3157719,3472277⟩,
  ⟨3157668,3472232⟩,
  ⟨3157616,3472187⟩,
  ⟨3157565,3472142⟩,
  ⟨3157514,3472097⟩,
  ⟨3157463,3472052⟩,
  ⟨3157412,3472006⟩,
  ⟨3157361,3471961⟩,
  ⟨3157309,3471916⟩,
  ⟨3157258,3471871⟩
]

theorem screenExample100000Block11872_11904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11872 screenExample100000Boundary11904 screenExample100000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11872 screenExample100000Rows11872_11904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11904_11936 : List CellEndpoint := [
  ⟨3157207,3471826⟩,
  ⟨3157156,3471781⟩,
  ⟨3157105,3471736⟩,
  ⟨3157054,3471691⟩,
  ⟨3157003,3471646⟩,
  ⟨3156951,3471601⟩,
  ⟨3156900,3471555⟩,
  ⟨3156849,3471510⟩,
  ⟨3156798,3471465⟩,
  ⟨3156747,3471420⟩,
  ⟨3156696,3471375⟩,
  ⟨3156645,3471330⟩,
  ⟨3156594,3471285⟩,
  ⟨3156542,3471240⟩,
  ⟨3156491,3471195⟩,
  ⟨3156440,3471150⟩,
  ⟨3156389,3471105⟩,
  ⟨3156338,3471060⟩,
  ⟨3156287,3471015⟩,
  ⟨3156236,3470970⟩,
  ⟨3156185,3470925⟩,
  ⟨3156134,3470880⟩,
  ⟨3156083,3470835⟩,
  ⟨3156032,3470789⟩,
  ⟨3155980,3470744⟩,
  ⟨3155929,3470699⟩,
  ⟨3155878,3470654⟩,
  ⟨3155827,3470609⟩,
  ⟨3155776,3470564⟩,
  ⟨3155725,3470519⟩,
  ⟨3155674,3470474⟩,
  ⟨3155623,3470429⟩
]

theorem screenExample100000Block11904_11936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11904 screenExample100000Boundary11936 screenExample100000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11904 screenExample100000Rows11904_11936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11936_11968 : List CellEndpoint := [
  ⟨3155572,3470384⟩,
  ⟨3155521,3470339⟩,
  ⟨3155470,3470294⟩,
  ⟨3155419,3470249⟩,
  ⟨3155368,3470204⟩,
  ⟨3155317,3470159⟩,
  ⟨3155266,3470114⟩,
  ⟨3155215,3470069⟩,
  ⟨3155164,3470024⟩,
  ⟨3155113,3469979⟩,
  ⟨3155062,3469934⟩,
  ⟨3155011,3469890⟩,
  ⟨3154960,3469845⟩,
  ⟨3154909,3469800⟩,
  ⟨3154858,3469755⟩,
  ⟨3154807,3469710⟩,
  ⟨3154756,3469665⟩,
  ⟨3154705,3469620⟩,
  ⟨3154654,3469575⟩,
  ⟨3154603,3469530⟩,
  ⟨3154552,3469485⟩,
  ⟨3154501,3469440⟩,
  ⟨3154450,3469395⟩,
  ⟨3154399,3469350⟩,
  ⟨3154348,3469305⟩,
  ⟨3154297,3469260⟩,
  ⟨3154246,3469215⟩,
  ⟨3154195,3469170⟩,
  ⟨3154144,3469126⟩,
  ⟨3154093,3469081⟩,
  ⟨3154042,3469036⟩,
  ⟨3153991,3468991⟩
]

theorem screenExample100000Block11936_11968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11936 screenExample100000Boundary11968 screenExample100000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11936 screenExample100000Rows11936_11968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11968_12000 : List CellEndpoint := [
  ⟨3153940,3468946⟩,
  ⟨3153889,3468901⟩,
  ⟨3153838,3468856⟩,
  ⟨3153787,3468811⟩,
  ⟨3153736,3468766⟩,
  ⟨3153685,3468722⟩,
  ⟨3153635,3468677⟩,
  ⟨3153584,3468632⟩,
  ⟨3153533,3468587⟩,
  ⟨3153482,3468542⟩,
  ⟨3153431,3468497⟩,
  ⟨3153380,3468452⟩,
  ⟨3153329,3468407⟩,
  ⟨3153278,3468363⟩,
  ⟨3153227,3468318⟩,
  ⟨3153176,3468273⟩,
  ⟨3153125,3468228⟩,
  ⟨3153075,3468183⟩,
  ⟨3153024,3468138⟩,
  ⟨3152973,3468094⟩,
  ⟨3152922,3468049⟩,
  ⟨3152871,3468004⟩,
  ⟨3152820,3467959⟩,
  ⟨3152769,3467914⟩,
  ⟨3152718,3467869⟩,
  ⟨3152668,3467825⟩,
  ⟨3152617,3467780⟩,
  ⟨3152566,3467735⟩,
  ⟨3152515,3467690⟩,
  ⟨3152464,3467645⟩,
  ⟨3152413,3467601⟩,
  ⟨3152362,3467556⟩
]

theorem screenExample100000Block11968_12000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11968 screenExample100000Boundary12000 screenExample100000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11968 screenExample100000Rows11968_12000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12000_12032 : List CellEndpoint := [
  ⟨3152312,3467511⟩,
  ⟨3152261,3467466⟩,
  ⟨3152210,3467421⟩,
  ⟨3152159,3467377⟩,
  ⟨3152108,3467332⟩,
  ⟨3152057,3467287⟩,
  ⟨3152007,3467242⟩,
  ⟨3151956,3467197⟩,
  ⟨3151905,3467153⟩,
  ⟨3151854,3467108⟩,
  ⟨3151803,3467063⟩,
  ⟨3151752,3467018⟩,
  ⟨3151702,3466974⟩,
  ⟨3151651,3466929⟩,
  ⟨3151600,3466884⟩,
  ⟨3151549,3466839⟩,
  ⟨3151498,3466795⟩,
  ⟨3151448,3466750⟩,
  ⟨3151397,3466705⟩,
  ⟨3151346,3466660⟩,
  ⟨3151295,3466616⟩,
  ⟨3151245,3466571⟩,
  ⟨3151194,3466526⟩,
  ⟨3151143,3466482⟩,
  ⟨3151092,3466437⟩,
  ⟨3151041,3466392⟩,
  ⟨3150991,3466347⟩,
  ⟨3150940,3466303⟩,
  ⟨3150889,3466258⟩,
  ⟨3150838,3466213⟩,
  ⟨3150788,3466169⟩,
  ⟨3150737,3466124⟩
]

theorem screenExample100000Block12000_12032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12000 screenExample100000Boundary12032 screenExample100000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12000 screenExample100000Rows12000_12032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11776_11840 : List CellEndpoint := screenExample100000Rows11776_11808++screenExample100000Rows11808_11840
theorem screenExample100000Block11776_11840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11776 screenExample100000Boundary11840 screenExample100000Rows11776_11840 :=
  screenExample100000Block11776_11808.append screenExample100000Block11808_11840

def screenExample100000Rows11840_11904 : List CellEndpoint := screenExample100000Rows11840_11872++screenExample100000Rows11872_11904
theorem screenExample100000Block11840_11904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11840 screenExample100000Boundary11904 screenExample100000Rows11840_11904 :=
  screenExample100000Block11840_11872.append screenExample100000Block11872_11904

def screenExample100000Rows11776_11904 : List CellEndpoint := screenExample100000Rows11776_11840++screenExample100000Rows11840_11904
theorem screenExample100000Block11776_11904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11776 screenExample100000Boundary11904 screenExample100000Rows11776_11904 :=
  screenExample100000Block11776_11840.append screenExample100000Block11840_11904

def screenExample100000Rows11904_11968 : List CellEndpoint := screenExample100000Rows11904_11936++screenExample100000Rows11936_11968
theorem screenExample100000Block11904_11968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11904 screenExample100000Boundary11968 screenExample100000Rows11904_11968 :=
  screenExample100000Block11904_11936.append screenExample100000Block11936_11968

def screenExample100000Rows11968_12032 : List CellEndpoint := screenExample100000Rows11968_12000++screenExample100000Rows12000_12032
theorem screenExample100000Block11968_12032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11968 screenExample100000Boundary12032 screenExample100000Rows11968_12032 :=
  screenExample100000Block11968_12000.append screenExample100000Block12000_12032

def screenExample100000Rows11904_12032 : List CellEndpoint := screenExample100000Rows11904_11968++screenExample100000Rows11968_12032
theorem screenExample100000Block11904_12032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11904 screenExample100000Boundary12032 screenExample100000Rows11904_12032 :=
  screenExample100000Block11904_11968.append screenExample100000Block11968_12032

def screenExample100000Rows11776_12032 : List CellEndpoint := screenExample100000Rows11776_11904++screenExample100000Rows11904_12032
theorem screenExample100000Block11776_12032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11776 screenExample100000Boundary12032 screenExample100000Rows11776_12032 :=
  screenExample100000Block11776_11904.append screenExample100000Block11904_12032

end V8.RealModel.ScreenGrid
