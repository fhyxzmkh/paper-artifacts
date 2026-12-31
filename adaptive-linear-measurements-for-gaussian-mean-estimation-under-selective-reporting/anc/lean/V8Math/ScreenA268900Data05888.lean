import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows05888_05920 : List CellEndpoint := [
  ⟨3819417,4082441⟩,
  ⟨3819334,4082362⟩,
  ⟨3819250,4082284⟩,
  ⟨3819166,4082205⟩,
  ⟨3819082,4082126⟩,
  ⟨3818998,4082047⟩,
  ⟨3818915,4081968⟩,
  ⟨3818831,4081889⟩,
  ⟨3818747,4081810⟩,
  ⟨3818663,4081732⟩,
  ⟨3818580,4081653⟩,
  ⟨3818496,4081574⟩,
  ⟨3818412,4081495⟩,
  ⟨3818328,4081416⟩,
  ⟨3818245,4081338⟩,
  ⟨3818161,4081259⟩,
  ⟨3818077,4081180⟩,
  ⟨3817994,4081101⟩,
  ⟨3817910,4081023⟩,
  ⟨3817827,4080944⟩,
  ⟨3817743,4080865⟩,
  ⟨3817659,4080787⟩,
  ⟨3817576,4080708⟩,
  ⟨3817492,4080629⟩,
  ⟨3817409,4080551⟩,
  ⟨3817325,4080472⟩,
  ⟨3817242,4080394⟩,
  ⟨3817158,4080315⟩,
  ⟨3817075,4080236⟩,
  ⟨3816991,4080158⟩,
  ⟨3816908,4080079⟩,
  ⟨3816824,4080001⟩
]

theorem screenA268900Block05888_05920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05888 screenA268900Boundary05920 screenA268900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5888 screenA268900Rows05888_05920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05920_05952 : List CellEndpoint := [
  ⟨3816741,4079922⟩,
  ⟨3816657,4079844⟩,
  ⟨3816574,4079765⟩,
  ⟨3816491,4079687⟩,
  ⟨3816407,4079608⟩,
  ⟨3816324,4079530⟩,
  ⟨3816240,4079451⟩,
  ⟨3816157,4079373⟩,
  ⟨3816074,4079294⟩,
  ⟨3815990,4079216⟩,
  ⟨3815907,4079137⟩,
  ⟨3815824,4079059⟩,
  ⟨3815740,4078981⟩,
  ⟨3815657,4078902⟩,
  ⟨3815574,4078824⟩,
  ⟨3815491,4078746⟩,
  ⟨3815407,4078667⟩,
  ⟨3815324,4078589⟩,
  ⟨3815241,4078510⟩,
  ⟨3815158,4078432⟩,
  ⟨3815074,4078354⟩,
  ⟨3814991,4078276⟩,
  ⟨3814908,4078197⟩,
  ⟨3814825,4078119⟩,
  ⟨3814742,4078041⟩,
  ⟨3814659,4077963⟩,
  ⟨3814575,4077884⟩,
  ⟨3814492,4077806⟩,
  ⟨3814409,4077728⟩,
  ⟨3814326,4077650⟩,
  ⟨3814243,4077572⟩,
  ⟨3814160,4077493⟩
]

theorem screenA268900Block05920_05952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05920 screenA268900Boundary05952 screenA268900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5920 screenA268900Rows05920_05952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05952_05984 : List CellEndpoint := [
  ⟨3814077,4077415⟩,
  ⟨3813994,4077337⟩,
  ⟨3813911,4077259⟩,
  ⟨3813828,4077181⟩,
  ⟨3813745,4077103⟩,
  ⟨3813662,4077025⟩,
  ⟨3813579,4076946⟩,
  ⟨3813496,4076868⟩,
  ⟨3813413,4076790⟩,
  ⟨3813330,4076712⟩,
  ⟨3813247,4076634⟩,
  ⟨3813164,4076556⟩,
  ⟨3813081,4076478⟩,
  ⟨3812998,4076400⟩,
  ⟨3812915,4076322⟩,
  ⟨3812833,4076244⟩,
  ⟨3812750,4076166⟩,
  ⟨3812667,4076088⟩,
  ⟨3812584,4076010⟩,
  ⟨3812501,4075932⟩,
  ⟨3812418,4075854⟩,
  ⟨3812336,4075777⟩,
  ⟨3812253,4075699⟩,
  ⟨3812170,4075621⟩,
  ⟨3812087,4075543⟩,
  ⟨3812005,4075465⟩,
  ⟨3811922,4075387⟩,
  ⟨3811839,4075309⟩,
  ⟨3811756,4075231⟩,
  ⟨3811674,4075154⟩,
  ⟨3811591,4075076⟩,
  ⟨3811508,4074998⟩
]

theorem screenA268900Block05952_05984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05952 screenA268900Boundary05984 screenA268900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5952 screenA268900Rows05952_05984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05984_06016 : List CellEndpoint := [
  ⟨3811426,4074920⟩,
  ⟨3811343,4074842⟩,
  ⟨3811260,4074765⟩,
  ⟨3811178,4074687⟩,
  ⟨3811095,4074609⟩,
  ⟨3811012,4074531⟩,
  ⟨3810930,4074454⟩,
  ⟨3810847,4074376⟩,
  ⟨3810765,4074298⟩,
  ⟨3810682,4074221⟩,
  ⟨3810600,4074143⟩,
  ⟨3810517,4074065⟩,
  ⟨3810435,4073988⟩,
  ⟨3810352,4073910⟩,
  ⟨3810270,4073832⟩,
  ⟨3810187,4073755⟩,
  ⟨3810105,4073677⟩,
  ⟨3810022,4073600⟩,
  ⟨3809940,4073522⟩,
  ⟨3809857,4073445⟩,
  ⟨3809775,4073367⟩,
  ⟨3809692,4073289⟩,
  ⟨3809610,4073212⟩,
  ⟨3809528,4073134⟩,
  ⟨3809445,4073057⟩,
  ⟨3809363,4072979⟩,
  ⟨3809281,4072902⟩,
  ⟨3809198,4072824⟩,
  ⟨3809116,4072747⟩,
  ⟨3809034,4072670⟩,
  ⟨3808951,4072592⟩,
  ⟨3808869,4072515⟩
]

theorem screenA268900Block05984_06016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05984 screenA268900Boundary06016 screenA268900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5984 screenA268900Rows05984_06016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06016_06048 : List CellEndpoint := [
  ⟨3808787,4072437⟩,
  ⟨3808704,4072360⟩,
  ⟨3808622,4072282⟩,
  ⟨3808540,4072205⟩,
  ⟨3808458,4072128⟩,
  ⟨3808375,4072050⟩,
  ⟨3808293,4071973⟩,
  ⟨3808211,4071896⟩,
  ⟨3808129,4071818⟩,
  ⟨3808047,4071741⟩,
  ⟨3807965,4071664⟩,
  ⟨3807882,4071586⟩,
  ⟨3807800,4071509⟩,
  ⟨3807718,4071432⟩,
  ⟨3807636,4071355⟩,
  ⟨3807554,4071277⟩,
  ⟨3807472,4071200⟩,
  ⟨3807390,4071123⟩,
  ⟨3807308,4071046⟩,
  ⟨3807226,4070969⟩,
  ⟨3807144,4070891⟩,
  ⟨3807062,4070814⟩,
  ⟨3806980,4070737⟩,
  ⟨3806898,4070660⟩,
  ⟨3806816,4070583⟩,
  ⟨3806734,4070506⟩,
  ⟨3806652,4070429⟩,
  ⟨3806570,4070351⟩,
  ⟨3806488,4070274⟩,
  ⟨3806406,4070197⟩,
  ⟨3806324,4070120⟩,
  ⟨3806242,4070043⟩
]

theorem screenA268900Block06016_06048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06016 screenA268900Boundary06048 screenA268900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6016 screenA268900Rows06016_06048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06048_06080 : List CellEndpoint := [
  ⟨3806160,4069966⟩,
  ⟨3806078,4069889⟩,
  ⟨3805996,4069812⟩,
  ⟨3805914,4069735⟩,
  ⟨3805833,4069658⟩,
  ⟨3805751,4069581⟩,
  ⟨3805669,4069504⟩,
  ⟨3805587,4069427⟩,
  ⟨3805505,4069350⟩,
  ⟨3805423,4069273⟩,
  ⟨3805342,4069196⟩,
  ⟨3805260,4069119⟩,
  ⟨3805178,4069042⟩,
  ⟨3805096,4068965⟩,
  ⟨3805015,4068889⟩,
  ⟨3804933,4068812⟩,
  ⟨3804851,4068735⟩,
  ⟨3804770,4068658⟩,
  ⟨3804688,4068581⟩,
  ⟨3804606,4068504⟩,
  ⟨3804524,4068428⟩,
  ⟨3804443,4068351⟩,
  ⟨3804361,4068274⟩,
  ⟨3804280,4068197⟩,
  ⟨3804198,4068120⟩,
  ⟨3804116,4068044⟩,
  ⟨3804035,4067967⟩,
  ⟨3803953,4067890⟩,
  ⟨3803872,4067813⟩,
  ⟨3803790,4067737⟩,
  ⟨3803709,4067660⟩,
  ⟨3803627,4067583⟩
]

theorem screenA268900Block06048_06080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06048 screenA268900Boundary06080 screenA268900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6048 screenA268900Rows06048_06080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06080_06112 : List CellEndpoint := [
  ⟨3803545,4067507⟩,
  ⟨3803464,4067430⟩,
  ⟨3803382,4067353⟩,
  ⟨3803301,4067277⟩,
  ⟨3803220,4067200⟩,
  ⟨3803138,4067123⟩,
  ⟨3803057,4067047⟩,
  ⟨3802975,4066970⟩,
  ⟨3802894,4066894⟩,
  ⟨3802812,4066817⟩,
  ⟨3802731,4066740⟩,
  ⟨3802650,4066664⟩,
  ⟨3802568,4066587⟩,
  ⟨3802487,4066511⟩,
  ⟨3802405,4066434⟩,
  ⟨3802324,4066358⟩,
  ⟨3802243,4066281⟩,
  ⟨3802161,4066205⟩,
  ⟨3802080,4066128⟩,
  ⟨3801999,4066052⟩,
  ⟨3801918,4065975⟩,
  ⟨3801836,4065899⟩,
  ⟨3801755,4065822⟩,
  ⟨3801674,4065746⟩,
  ⟨3801593,4065670⟩,
  ⟨3801511,4065593⟩,
  ⟨3801430,4065517⟩,
  ⟨3801349,4065440⟩,
  ⟨3801268,4065364⟩,
  ⟨3801186,4065288⟩,
  ⟨3801105,4065211⟩,
  ⟨3801024,4065135⟩
]

theorem screenA268900Block06080_06112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06080 screenA268900Boundary06112 screenA268900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6080 screenA268900Rows06080_06112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06112_06144 : List CellEndpoint := [
  ⟨3800943,4065059⟩,
  ⟨3800862,4064982⟩,
  ⟨3800781,4064906⟩,
  ⟨3800700,4064830⟩,
  ⟨3800619,4064753⟩,
  ⟨3800537,4064677⟩,
  ⟨3800456,4064601⟩,
  ⟨3800375,4064525⟩,
  ⟨3800294,4064448⟩,
  ⟨3800213,4064372⟩,
  ⟨3800132,4064296⟩,
  ⟨3800051,4064220⟩,
  ⟨3799970,4064144⟩,
  ⟨3799889,4064067⟩,
  ⟨3799808,4063991⟩,
  ⟨3799727,4063915⟩,
  ⟨3799646,4063839⟩,
  ⟨3799565,4063763⟩,
  ⟨3799484,4063687⟩,
  ⟨3799403,4063611⟩,
  ⟨3799323,4063535⟩,
  ⟨3799242,4063458⟩,
  ⟨3799161,4063382⟩,
  ⟨3799080,4063306⟩,
  ⟨3798999,4063230⟩,
  ⟨3798918,4063154⟩,
  ⟨3798837,4063078⟩,
  ⟨3798756,4063002⟩,
  ⟨3798676,4062926⟩,
  ⟨3798595,4062850⟩,
  ⟨3798514,4062774⟩,
  ⟨3798433,4062698⟩
]

theorem screenA268900Block06112_06144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06112 screenA268900Boundary06144 screenA268900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6112 screenA268900Rows06112_06144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05888_05952 : List CellEndpoint := screenA268900Rows05888_05920++screenA268900Rows05920_05952
theorem screenA268900Block05888_05952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05888 screenA268900Boundary05952 screenA268900Rows05888_05952 :=
  screenA268900Block05888_05920.append screenA268900Block05920_05952

def screenA268900Rows05952_06016 : List CellEndpoint := screenA268900Rows05952_05984++screenA268900Rows05984_06016
theorem screenA268900Block05952_06016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05952 screenA268900Boundary06016 screenA268900Rows05952_06016 :=
  screenA268900Block05952_05984.append screenA268900Block05984_06016

def screenA268900Rows05888_06016 : List CellEndpoint := screenA268900Rows05888_05952++screenA268900Rows05952_06016
theorem screenA268900Block05888_06016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05888 screenA268900Boundary06016 screenA268900Rows05888_06016 :=
  screenA268900Block05888_05952.append screenA268900Block05952_06016

def screenA268900Rows06016_06080 : List CellEndpoint := screenA268900Rows06016_06048++screenA268900Rows06048_06080
theorem screenA268900Block06016_06080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06016 screenA268900Boundary06080 screenA268900Rows06016_06080 :=
  screenA268900Block06016_06048.append screenA268900Block06048_06080

def screenA268900Rows06080_06144 : List CellEndpoint := screenA268900Rows06080_06112++screenA268900Rows06112_06144
theorem screenA268900Block06080_06144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06080 screenA268900Boundary06144 screenA268900Rows06080_06144 :=
  screenA268900Block06080_06112.append screenA268900Block06112_06144

def screenA268900Rows06016_06144 : List CellEndpoint := screenA268900Rows06016_06080++screenA268900Rows06080_06144
theorem screenA268900Block06016_06144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06016 screenA268900Boundary06144 screenA268900Rows06016_06144 :=
  screenA268900Block06016_06080.append screenA268900Block06080_06144

def screenA268900Rows05888_06144 : List CellEndpoint := screenA268900Rows05888_06016++screenA268900Rows06016_06144
theorem screenA268900Block05888_06144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05888 screenA268900Boundary06144 screenA268900Rows05888_06144 :=
  screenA268900Block05888_06016.append screenA268900Block06016_06144

end V8.RealModel.ScreenGrid
