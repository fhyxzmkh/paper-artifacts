import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows14848_14880 : List CellEndpoint := [
  ⟨3327282,3630022⟩,
  ⟨3327242,3629987⟩,
  ⟨3327203,3629953⟩,
  ⟨3327164,3629918⟩,
  ⟨3327124,3629883⟩,
  ⟨3327085,3629848⟩,
  ⟨3327045,3629814⟩,
  ⟨3327006,3629779⟩,
  ⟨3326967,3629744⟩,
  ⟨3326927,3629709⟩,
  ⟨3326888,3629675⟩,
  ⟨3326849,3629640⟩,
  ⟨3326809,3629605⟩,
  ⟨3326770,3629570⟩,
  ⟨3326731,3629536⟩,
  ⟨3326691,3629501⟩,
  ⟨3326652,3629466⟩,
  ⟨3326613,3629431⟩,
  ⟨3326573,3629397⟩,
  ⟨3326534,3629362⟩,
  ⟨3326495,3629327⟩,
  ⟨3326455,3629292⟩,
  ⟨3326416,3629258⟩,
  ⟨3326377,3629223⟩,
  ⟨3326338,3629188⟩,
  ⟨3326298,3629154⟩,
  ⟨3326259,3629119⟩,
  ⟨3326220,3629084⟩,
  ⟨3326180,3629049⟩,
  ⟨3326141,3629015⟩,
  ⟨3326102,3628980⟩,
  ⟨3326062,3628945⟩
]

theorem screenA268900Block14848_14880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14848 screenA268900Boundary14880 screenA268900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14848 screenA268900Rows14848_14880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14880_14912 : List CellEndpoint := [
  ⟨3326023,3628911⟩,
  ⟨3325984,3628876⟩,
  ⟨3325944,3628841⟩,
  ⟨3325905,3628806⟩,
  ⟨3325866,3628772⟩,
  ⟨3325827,3628737⟩,
  ⟨3325787,3628702⟩,
  ⟨3325748,3628668⟩,
  ⟨3325709,3628633⟩,
  ⟨3325669,3628598⟩,
  ⟨3325630,3628564⟩,
  ⟨3325591,3628529⟩,
  ⟨3325552,3628494⟩,
  ⟨3325512,3628460⟩,
  ⟨3325473,3628425⟩,
  ⟨3325434,3628390⟩,
  ⟨3325395,3628356⟩,
  ⟨3325355,3628321⟩,
  ⟨3325316,3628286⟩,
  ⟨3325277,3628252⟩,
  ⟨3325237,3628217⟩,
  ⟨3325198,3628182⟩,
  ⟨3325159,3628148⟩,
  ⟨3325120,3628113⟩,
  ⟨3325080,3628078⟩,
  ⟨3325041,3628044⟩,
  ⟨3325002,3628009⟩,
  ⟨3324963,3627974⟩,
  ⟨3324923,3627940⟩,
  ⟨3324884,3627905⟩,
  ⟨3324845,3627870⟩,
  ⟨3324806,3627836⟩
]

theorem screenA268900Block14880_14912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14880 screenA268900Boundary14912 screenA268900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14880 screenA268900Rows14880_14912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14912_14944 : List CellEndpoint := [
  ⟨3324766,3627801⟩,
  ⟨3324727,3627767⟩,
  ⟨3324688,3627732⟩,
  ⟨3324649,3627697⟩,
  ⟨3324610,3627663⟩,
  ⟨3324570,3627628⟩,
  ⟨3324531,3627593⟩,
  ⟨3324492,3627559⟩,
  ⟨3324453,3627524⟩,
  ⟨3324413,3627489⟩,
  ⟨3324374,3627455⟩,
  ⟨3324335,3627420⟩,
  ⟨3324296,3627386⟩,
  ⟨3324257,3627351⟩,
  ⟨3324217,3627316⟩,
  ⟨3324178,3627282⟩,
  ⟨3324139,3627247⟩,
  ⟨3324100,3627213⟩,
  ⟨3324061,3627178⟩,
  ⟨3324021,3627143⟩,
  ⟨3323982,3627109⟩,
  ⟨3323943,3627074⟩,
  ⟨3323904,3627040⟩,
  ⟨3323865,3627005⟩,
  ⟨3323825,3626970⟩,
  ⟨3323786,3626936⟩,
  ⟨3323747,3626901⟩,
  ⟨3323708,3626867⟩,
  ⟨3323669,3626832⟩,
  ⟨3323629,3626798⟩,
  ⟨3323590,3626763⟩,
  ⟨3323551,3626728⟩
]

theorem screenA268900Block14912_14944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14912 screenA268900Boundary14944 screenA268900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14912 screenA268900Rows14912_14944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14944_14976 : List CellEndpoint := [
  ⟨3323512,3626694⟩,
  ⟨3323473,3626659⟩,
  ⟨3323434,3626625⟩,
  ⟨3323394,3626590⟩,
  ⟨3323355,3626556⟩,
  ⟨3323316,3626521⟩,
  ⟨3323277,3626486⟩,
  ⟨3323238,3626452⟩,
  ⟨3323199,3626417⟩,
  ⟨3323159,3626383⟩,
  ⟨3323120,3626348⟩,
  ⟨3323081,3626314⟩,
  ⟨3323042,3626279⟩,
  ⟨3323003,3626245⟩,
  ⟨3322964,3626210⟩,
  ⟨3322925,3626175⟩,
  ⟨3322885,3626141⟩,
  ⟨3322846,3626106⟩,
  ⟨3322807,3626072⟩,
  ⟨3322768,3626037⟩,
  ⟨3322729,3626003⟩,
  ⟨3322690,3625968⟩,
  ⟨3322651,3625934⟩,
  ⟨3322611,3625899⟩,
  ⟨3322572,3625865⟩,
  ⟨3322533,3625830⟩,
  ⟨3322494,3625796⟩,
  ⟨3322455,3625761⟩,
  ⟨3322416,3625727⟩,
  ⟨3322377,3625692⟩,
  ⟨3322338,3625658⟩,
  ⟨3322298,3625623⟩
]

theorem screenA268900Block14944_14976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14944 screenA268900Boundary14976 screenA268900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14944 screenA268900Rows14944_14976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14976_15008 : List CellEndpoint := [
  ⟨3322259,3625588⟩,
  ⟨3322220,3625554⟩,
  ⟨3322181,3625519⟩,
  ⟨3322142,3625485⟩,
  ⟨3322103,3625450⟩,
  ⟨3322064,3625416⟩,
  ⟨3322025,3625381⟩,
  ⟨3321986,3625347⟩,
  ⟨3321947,3625312⟩,
  ⟨3321907,3625278⟩,
  ⟨3321868,3625244⟩,
  ⟨3321829,3625209⟩,
  ⟨3321790,3625175⟩,
  ⟨3321751,3625140⟩,
  ⟨3321712,3625106⟩,
  ⟨3321673,3625071⟩,
  ⟨3321634,3625037⟩,
  ⟨3321595,3625002⟩,
  ⟨3321556,3624968⟩,
  ⟨3321517,3624933⟩,
  ⟨3321478,3624899⟩,
  ⟨3321438,3624864⟩,
  ⟨3321399,3624830⟩,
  ⟨3321360,3624795⟩,
  ⟨3321321,3624761⟩,
  ⟨3321282,3624726⟩,
  ⟨3321243,3624692⟩,
  ⟨3321204,3624658⟩,
  ⟨3321165,3624623⟩,
  ⟨3321126,3624589⟩,
  ⟨3321087,3624554⟩,
  ⟨3321048,3624520⟩
]

theorem screenA268900Block14976_15008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14976 screenA268900Boundary15008 screenA268900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14976 screenA268900Rows14976_15008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15008_15040 : List CellEndpoint := [
  ⟨3321009,3624485⟩,
  ⟨3320970,3624451⟩,
  ⟨3320931,3624416⟩,
  ⟨3320892,3624382⟩,
  ⟨3320853,3624348⟩,
  ⟨3320814,3624313⟩,
  ⟨3320775,3624279⟩,
  ⟨3320736,3624244⟩,
  ⟨3320697,3624210⟩,
  ⟨3320658,3624175⟩,
  ⟨3320619,3624141⟩,
  ⟨3320579,3624107⟩,
  ⟨3320540,3624072⟩,
  ⟨3320501,3624038⟩,
  ⟨3320462,3624003⟩,
  ⟨3320423,3623969⟩,
  ⟨3320384,3623934⟩,
  ⟨3320345,3623900⟩,
  ⟨3320306,3623866⟩,
  ⟨3320267,3623831⟩,
  ⟨3320228,3623797⟩,
  ⟨3320189,3623762⟩,
  ⟨3320150,3623728⟩,
  ⟨3320111,3623694⟩,
  ⟨3320072,3623659⟩,
  ⟨3320033,3623625⟩,
  ⟨3319994,3623590⟩,
  ⟨3319955,3623556⟩,
  ⟨3319916,3623522⟩,
  ⟨3319877,3623487⟩,
  ⟨3319838,3623453⟩,
  ⟨3319799,3623418⟩
]

theorem screenA268900Block15008_15040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15008 screenA268900Boundary15040 screenA268900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15008 screenA268900Rows15008_15040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15040_15072 : List CellEndpoint := [
  ⟨3319760,3623384⟩,
  ⟨3319721,3623350⟩,
  ⟨3319682,3623315⟩,
  ⟨3319643,3623281⟩,
  ⟨3319604,3623247⟩,
  ⟨3319565,3623212⟩,
  ⟨3319527,3623178⟩,
  ⟨3319488,3623143⟩,
  ⟨3319449,3623109⟩,
  ⟨3319410,3623075⟩,
  ⟨3319371,3623040⟩,
  ⟨3319332,3623006⟩,
  ⟨3319293,3622972⟩,
  ⟨3319254,3622937⟩,
  ⟨3319215,3622903⟩,
  ⟨3319176,3622869⟩,
  ⟨3319137,3622834⟩,
  ⟨3319098,3622800⟩,
  ⟨3319059,3622766⟩,
  ⟨3319020,3622731⟩,
  ⟨3318981,3622697⟩,
  ⟨3318942,3622663⟩,
  ⟨3318903,3622628⟩,
  ⟨3318864,3622594⟩,
  ⟨3318825,3622560⟩,
  ⟨3318786,3622525⟩,
  ⟨3318747,3622491⟩,
  ⟨3318709,3622457⟩,
  ⟨3318670,3622422⟩,
  ⟨3318631,3622388⟩,
  ⟨3318592,3622354⟩,
  ⟨3318553,3622319⟩
]

theorem screenA268900Block15040_15072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15040 screenA268900Boundary15072 screenA268900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15040 screenA268900Rows15040_15072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15072_15104 : List CellEndpoint := [
  ⟨3318514,3622285⟩,
  ⟨3318475,3622251⟩,
  ⟨3318436,3622216⟩,
  ⟨3318397,3622182⟩,
  ⟨3318358,3622148⟩,
  ⟨3318319,3622113⟩,
  ⟨3318280,3622079⟩,
  ⟨3318242,3622045⟩,
  ⟨3318203,3622010⟩,
  ⟨3318164,3621976⟩,
  ⟨3318125,3621942⟩,
  ⟨3318086,3621908⟩,
  ⟨3318047,3621873⟩,
  ⟨3318008,3621839⟩,
  ⟨3317969,3621805⟩,
  ⟨3317930,3621770⟩,
  ⟨3317891,3621736⟩,
  ⟨3317853,3621702⟩,
  ⟨3317814,3621668⟩,
  ⟨3317775,3621633⟩,
  ⟨3317736,3621599⟩,
  ⟨3317697,3621565⟩,
  ⟨3317658,3621530⟩,
  ⟨3317619,3621496⟩,
  ⟨3317580,3621462⟩,
  ⟨3317542,3621428⟩,
  ⟨3317503,3621393⟩,
  ⟨3317464,3621359⟩,
  ⟨3317425,3621325⟩,
  ⟨3317386,3621291⟩,
  ⟨3317347,3621256⟩,
  ⟨3317308,3621222⟩
]

theorem screenA268900Block15072_15104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15072 screenA268900Boundary15104 screenA268900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15072 screenA268900Rows15072_15104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14848_14912 : List CellEndpoint := screenA268900Rows14848_14880++screenA268900Rows14880_14912
theorem screenA268900Block14848_14912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14848 screenA268900Boundary14912 screenA268900Rows14848_14912 :=
  screenA268900Block14848_14880.append screenA268900Block14880_14912

def screenA268900Rows14912_14976 : List CellEndpoint := screenA268900Rows14912_14944++screenA268900Rows14944_14976
theorem screenA268900Block14912_14976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14912 screenA268900Boundary14976 screenA268900Rows14912_14976 :=
  screenA268900Block14912_14944.append screenA268900Block14944_14976

def screenA268900Rows14848_14976 : List CellEndpoint := screenA268900Rows14848_14912++screenA268900Rows14912_14976
theorem screenA268900Block14848_14976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14848 screenA268900Boundary14976 screenA268900Rows14848_14976 :=
  screenA268900Block14848_14912.append screenA268900Block14912_14976

def screenA268900Rows14976_15040 : List CellEndpoint := screenA268900Rows14976_15008++screenA268900Rows15008_15040
theorem screenA268900Block14976_15040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14976 screenA268900Boundary15040 screenA268900Rows14976_15040 :=
  screenA268900Block14976_15008.append screenA268900Block15008_15040

def screenA268900Rows15040_15104 : List CellEndpoint := screenA268900Rows15040_15072++screenA268900Rows15072_15104
theorem screenA268900Block15040_15104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15040 screenA268900Boundary15104 screenA268900Rows15040_15104 :=
  screenA268900Block15040_15072.append screenA268900Block15072_15104

def screenA268900Rows14976_15104 : List CellEndpoint := screenA268900Rows14976_15040++screenA268900Rows15040_15104
theorem screenA268900Block14976_15104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14976 screenA268900Boundary15104 screenA268900Rows14976_15104 :=
  screenA268900Block14976_15040.append screenA268900Block15040_15104

def screenA268900Rows14848_15104 : List CellEndpoint := screenA268900Rows14848_14976++screenA268900Rows14976_15104
theorem screenA268900Block14848_15104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14848 screenA268900Boundary15104 screenA268900Rows14848_15104 :=
  screenA268900Block14848_14976.append screenA268900Block14976_15104

end V8.RealModel.ScreenGrid
