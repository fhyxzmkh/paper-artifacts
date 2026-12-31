import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows02816_02848 : List CellEndpoint := [
  ⟨4168934,4413027⟩,
  ⟨4168772,4412874⟩,
  ⟨4168610,4412720⟩,
  ⟨4168448,4412566⟩,
  ⟨4168287,4412413⟩,
  ⟨4168125,4412259⟩,
  ⟨4167963,4412106⟩,
  ⟨4167802,4411953⟩,
  ⟨4167640,4411799⟩,
  ⟨4167479,4411646⟩,
  ⟨4167318,4411493⟩,
  ⟨4167156,4411340⟩,
  ⟨4166995,4411186⟩,
  ⟨4166834,4411033⟩,
  ⟨4166673,4410880⟩,
  ⟨4166512,4410727⟩,
  ⟨4166351,4410574⟩,
  ⟨4166190,4410421⟩,
  ⟨4166029,4410269⟩,
  ⟨4165868,4410116⟩,
  ⟨4165707,4409963⟩,
  ⟨4165546,4409810⟩,
  ⟨4165386,4409658⟩,
  ⟨4165225,4409505⟩,
  ⟨4165064,4409353⟩,
  ⟨4164904,4409200⟩,
  ⟨4164743,4409048⟩,
  ⟨4164583,4408895⟩,
  ⟨4164422,4408743⟩,
  ⟨4164262,4408591⟩,
  ⟨4164101,4408438⟩,
  ⟨4163941,4408286⟩
]

theorem screenA268900Block02816_02848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02816 screenA268900Boundary02848 screenA268900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2816 screenA268900Rows02816_02848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02848_02880 : List CellEndpoint := [
  ⟨4163781,4408134⟩,
  ⟨4163621,4407982⟩,
  ⟨4163461,4407830⟩,
  ⟨4163301,4407678⟩,
  ⟨4163141,4407526⟩,
  ⟨4162981,4407374⟩,
  ⟨4162821,4407222⟩,
  ⟨4162661,4407070⟩,
  ⟨4162501,4406918⟩,
  ⟨4162341,4406767⟩,
  ⟨4162181,4406615⟩,
  ⟨4162022,4406463⟩,
  ⟨4161862,4406312⟩,
  ⟨4161703,4406160⟩,
  ⟨4161543,4406009⟩,
  ⟨4161384,4405857⟩,
  ⟨4161224,4405706⟩,
  ⟨4161065,4405555⟩,
  ⟨4160905,4405403⟩,
  ⟨4160746,4405252⟩,
  ⟨4160587,4405101⟩,
  ⟨4160428,4404950⟩,
  ⟨4160269,4404799⟩,
  ⟨4160110,4404648⟩,
  ⟨4159951,4404497⟩,
  ⟨4159792,4404346⟩,
  ⟨4159633,4404195⟩,
  ⟨4159474,4404044⟩,
  ⟨4159315,4403893⟩,
  ⟨4159156,4403743⟩,
  ⟨4158998,4403592⟩,
  ⟨4158839,4403441⟩
]

theorem screenA268900Block02848_02880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02848 screenA268900Boundary02880 screenA268900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2848 screenA268900Rows02848_02880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02880_02912 : List CellEndpoint := [
  ⟨4158680,4403291⟩,
  ⟨4158522,4403140⟩,
  ⟨4158363,4402989⟩,
  ⟨4158205,4402839⟩,
  ⟨4158046,4402689⟩,
  ⟨4157888,4402538⟩,
  ⟨4157730,4402388⟩,
  ⟨4157571,4402238⟩,
  ⟨4157413,4402087⟩,
  ⟨4157255,4401937⟩,
  ⟨4157097,4401787⟩,
  ⟨4156939,4401637⟩,
  ⟨4156781,4401487⟩,
  ⟨4156623,4401337⟩,
  ⟨4156465,4401187⟩,
  ⟨4156307,4401037⟩,
  ⟨4156149,4400887⟩,
  ⟨4155991,4400737⟩,
  ⟨4155833,4400588⟩,
  ⟨4155676,4400438⟩,
  ⟨4155518,4400288⟩,
  ⟨4155361,4400139⟩,
  ⟨4155203,4399989⟩,
  ⟨4155045,4399839⟩,
  ⟨4154888,4399690⟩,
  ⟨4154731,4399540⟩,
  ⟨4154573,4399391⟩,
  ⟨4154416,4399242⟩,
  ⟨4154259,4399092⟩,
  ⟨4154102,4398943⟩,
  ⟨4153944,4398794⟩,
  ⟨4153787,4398645⟩
]

theorem screenA268900Block02880_02912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02880 screenA268900Boundary02912 screenA268900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2880 screenA268900Rows02880_02912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02912_02944 : List CellEndpoint := [
  ⟨4153630,4398496⟩,
  ⟨4153473,4398347⟩,
  ⟨4153316,4398198⟩,
  ⟨4153159,4398049⟩,
  ⟨4153003,4397900⟩,
  ⟨4152846,4397751⟩,
  ⟨4152689,4397602⟩,
  ⟨4152532,4397453⟩,
  ⟨4152376,4397305⟩,
  ⟨4152219,4397156⟩,
  ⟨4152062,4397007⟩,
  ⟨4151906,4396859⟩,
  ⟨4151749,4396710⟩,
  ⟨4151593,4396562⟩,
  ⟨4151437,4396413⟩,
  ⟨4151280,4396265⟩,
  ⟨4151124,4396116⟩,
  ⟨4150968,4395968⟩,
  ⟨4150812,4395820⟩,
  ⟨4150655,4395671⟩,
  ⟨4150499,4395523⟩,
  ⟨4150343,4395375⟩,
  ⟨4150187,4395227⟩,
  ⟨4150031,4395079⟩,
  ⟨4149875,4394931⟩,
  ⟨4149720,4394783⟩,
  ⟨4149564,4394635⟩,
  ⟨4149408,4394487⟩,
  ⟨4149252,4394339⟩,
  ⟨4149097,4394192⟩,
  ⟨4148941,4394044⟩,
  ⟨4148785,4393896⟩
]

theorem screenA268900Block02912_02944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02912 screenA268900Boundary02944 screenA268900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2912 screenA268900Rows02912_02944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02944_02976 : List CellEndpoint := [
  ⟨4148630,4393749⟩,
  ⟨4148474,4393601⟩,
  ⟨4148319,4393454⟩,
  ⟨4148164,4393306⟩,
  ⟨4148008,4393159⟩,
  ⟨4147853,4393011⟩,
  ⟨4147698,4392864⟩,
  ⟨4147543,4392717⟩,
  ⟨4147388,4392569⟩,
  ⟨4147232,4392422⟩,
  ⟨4147077,4392275⟩,
  ⟨4146922,4392128⟩,
  ⟨4146767,4391981⟩,
  ⟨4146613,4391834⟩,
  ⟨4146458,4391687⟩,
  ⟨4146303,4391540⟩,
  ⟨4146148,4391393⟩,
  ⟨4145993,4391246⟩,
  ⟨4145839,4391099⟩,
  ⟨4145684,4390952⟩,
  ⟨4145530,4390806⟩,
  ⟨4145375,4390659⟩,
  ⟨4145221,4390512⟩,
  ⟨4145066,4390366⟩,
  ⟨4144912,4390219⟩,
  ⟨4144757,4390073⟩,
  ⟨4144603,4389926⟩,
  ⟨4144449,4389780⟩,
  ⟨4144295,4389633⟩,
  ⟨4144140,4389487⟩,
  ⟨4143986,4389341⟩,
  ⟨4143832,4389194⟩
]

theorem screenA268900Block02944_02976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02944 screenA268900Boundary02976 screenA268900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2944 screenA268900Rows02944_02976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02976_03008 : List CellEndpoint := [
  ⟨4143678,4389048⟩,
  ⟨4143524,4388902⟩,
  ⟨4143370,4388756⟩,
  ⟨4143217,4388610⟩,
  ⟨4143063,4388464⟩,
  ⟨4142909,4388318⟩,
  ⟨4142755,4388172⟩,
  ⟨4142602,4388026⟩,
  ⟨4142448,4387880⟩,
  ⟨4142294,4387735⟩,
  ⟨4142141,4387589⟩,
  ⟨4141987,4387443⟩,
  ⟨4141834,4387297⟩,
  ⟨4141680,4387152⟩,
  ⟨4141527,4387006⟩,
  ⟨4141374,4386861⟩,
  ⟨4141220,4386715⟩,
  ⟨4141067,4386570⟩,
  ⟨4140914,4386424⟩,
  ⟨4140761,4386279⟩,
  ⟨4140608,4386134⟩,
  ⟨4140455,4385989⟩,
  ⟨4140302,4385843⟩,
  ⟨4140149,4385698⟩,
  ⟨4139996,4385553⟩,
  ⟨4139843,4385408⟩,
  ⟨4139690,4385263⟩,
  ⟨4139537,4385118⟩,
  ⟨4139385,4384973⟩,
  ⟨4139232,4384828⟩,
  ⟨4139079,4384683⟩,
  ⟨4138927,4384538⟩
]

theorem screenA268900Block02976_03008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02976 screenA268900Boundary03008 screenA268900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 2976 screenA268900Rows02976_03008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03008_03040 : List CellEndpoint := [
  ⟨4138774,4384394⟩,
  ⟨4138622,4384249⟩,
  ⟨4138469,4384104⟩,
  ⟨4138317,4383960⟩,
  ⟨4138165,4383815⟩,
  ⟨4138012,4383670⟩,
  ⟨4137860,4383526⟩,
  ⟨4137708,4383381⟩,
  ⟨4137556,4383237⟩,
  ⟨4137404,4383093⟩,
  ⟨4137251,4382948⟩,
  ⟨4137099,4382804⟩,
  ⟨4136947,4382660⟩,
  ⟨4136795,4382516⟩,
  ⟨4136644,4382371⟩,
  ⟨4136492,4382227⟩,
  ⟨4136340,4382083⟩,
  ⟨4136188,4381939⟩,
  ⟨4136036,4381795⟩,
  ⟨4135885,4381651⟩,
  ⟨4135733,4381507⟩,
  ⟨4135582,4381363⟩,
  ⟨4135430,4381220⟩,
  ⟨4135278,4381076⟩,
  ⟨4135127,4380932⟩,
  ⟨4134976,4380788⟩,
  ⟨4134824,4380645⟩,
  ⟨4134673,4380501⟩,
  ⟨4134522,4380358⟩,
  ⟨4134370,4380214⟩,
  ⟨4134219,4380071⟩,
  ⟨4134068,4379927⟩
]

theorem screenA268900Block03008_03040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03008 screenA268900Boundary03040 screenA268900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3008 screenA268900Rows03008_03040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03040_03072 : List CellEndpoint := [
  ⟨4133917,4379784⟩,
  ⟨4133766,4379640⟩,
  ⟨4133615,4379497⟩,
  ⟨4133464,4379354⟩,
  ⟨4133313,4379211⟩,
  ⟨4133162,4379067⟩,
  ⟨4133011,4378924⟩,
  ⟨4132861,4378781⟩,
  ⟨4132710,4378638⟩,
  ⟨4132559,4378495⟩,
  ⟨4132409,4378352⟩,
  ⟨4132258,4378209⟩,
  ⟨4132107,4378066⟩,
  ⟨4131957,4377924⟩,
  ⟨4131806,4377781⟩,
  ⟨4131656,4377638⟩,
  ⟨4131506,4377495⟩,
  ⟨4131355,4377353⟩,
  ⟨4131205,4377210⟩,
  ⟨4131055,4377068⟩,
  ⟨4130904,4376925⟩,
  ⟨4130754,4376782⟩,
  ⟨4130604,4376640⟩,
  ⟨4130454,4376498⟩,
  ⟨4130304,4376355⟩,
  ⟨4130154,4376213⟩,
  ⟨4130004,4376071⟩,
  ⟨4129854,4375928⟩,
  ⟨4129704,4375786⟩,
  ⟨4129555,4375644⟩,
  ⟨4129405,4375502⟩,
  ⟨4129255,4375360⟩
]

theorem screenA268900Block03040_03072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03040 screenA268900Boundary03072 screenA268900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3040 screenA268900Rows03040_03072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows02816_02880 : List CellEndpoint := screenA268900Rows02816_02848++screenA268900Rows02848_02880
theorem screenA268900Block02816_02880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02816 screenA268900Boundary02880 screenA268900Rows02816_02880 :=
  screenA268900Block02816_02848.append screenA268900Block02848_02880

def screenA268900Rows02880_02944 : List CellEndpoint := screenA268900Rows02880_02912++screenA268900Rows02912_02944
theorem screenA268900Block02880_02944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02880 screenA268900Boundary02944 screenA268900Rows02880_02944 :=
  screenA268900Block02880_02912.append screenA268900Block02912_02944

def screenA268900Rows02816_02944 : List CellEndpoint := screenA268900Rows02816_02880++screenA268900Rows02880_02944
theorem screenA268900Block02816_02944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02816 screenA268900Boundary02944 screenA268900Rows02816_02944 :=
  screenA268900Block02816_02880.append screenA268900Block02880_02944

def screenA268900Rows02944_03008 : List CellEndpoint := screenA268900Rows02944_02976++screenA268900Rows02976_03008
theorem screenA268900Block02944_03008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02944 screenA268900Boundary03008 screenA268900Rows02944_03008 :=
  screenA268900Block02944_02976.append screenA268900Block02976_03008

def screenA268900Rows03008_03072 : List CellEndpoint := screenA268900Rows03008_03040++screenA268900Rows03040_03072
theorem screenA268900Block03008_03072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03008 screenA268900Boundary03072 screenA268900Rows03008_03072 :=
  screenA268900Block03008_03040.append screenA268900Block03040_03072

def screenA268900Rows02944_03072 : List CellEndpoint := screenA268900Rows02944_03008++screenA268900Rows03008_03072
theorem screenA268900Block02944_03072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02944 screenA268900Boundary03072 screenA268900Rows02944_03072 :=
  screenA268900Block02944_03008.append screenA268900Block03008_03072

def screenA268900Rows02816_03072 : List CellEndpoint := screenA268900Rows02816_02944++screenA268900Rows02944_03072
theorem screenA268900Block02816_03072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary02816 screenA268900Boundary03072 screenA268900Rows02816_03072 :=
  screenA268900Block02816_02944.append screenA268900Block02944_03072

end V8.RealModel.ScreenGrid
