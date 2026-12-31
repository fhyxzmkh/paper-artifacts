import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows16128_16160 : List CellEndpoint := [
  ⟨3278445,3587109⟩,
  ⟨3278408,3587077⟩,
  ⟨3278371,3587044⟩,
  ⟨3278334,3587012⟩,
  ⟨3278297,3586980⟩,
  ⟨3278260,3586947⟩,
  ⟨3278223,3586915⟩,
  ⟨3278186,3586883⟩,
  ⟨3278149,3586850⟩,
  ⟨3278112,3586818⟩,
  ⟨3278075,3586786⟩,
  ⟨3278038,3586753⟩,
  ⟨3278001,3586721⟩,
  ⟨3277964,3586689⟩,
  ⟨3277927,3586656⟩,
  ⟨3277890,3586624⟩,
  ⟨3277853,3586592⟩,
  ⟨3277816,3586559⟩,
  ⟨3277779,3586527⟩,
  ⟨3277742,3586495⟩,
  ⟨3277705,3586462⟩,
  ⟨3277669,3586430⟩,
  ⟨3277632,3586398⟩,
  ⟨3277595,3586365⟩,
  ⟨3277558,3586333⟩,
  ⟨3277521,3586301⟩,
  ⟨3277484,3586269⟩,
  ⟨3277447,3586236⟩,
  ⟨3277410,3586204⟩,
  ⟨3277373,3586172⟩,
  ⟨3277336,3586139⟩,
  ⟨3277299,3586107⟩
]

theorem screenA268900Block16128_16160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16128 screenA268900Boundary16160 screenA268900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16128 screenA268900Rows16128_16160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16160_16192 : List CellEndpoint := [
  ⟨3277262,3586075⟩,
  ⟨3277225,3586042⟩,
  ⟨3277188,3586010⟩,
  ⟨3277151,3585978⟩,
  ⟨3277114,3585946⟩,
  ⟨3277077,3585913⟩,
  ⟨3277040,3585881⟩,
  ⟨3277003,3585849⟩,
  ⟨3276966,3585816⟩,
  ⟨3276929,3585784⟩,
  ⟨3276892,3585752⟩,
  ⟨3276856,3585720⟩,
  ⟨3276819,3585687⟩,
  ⟨3276782,3585655⟩,
  ⟨3276745,3585623⟩,
  ⟨3276708,3585591⟩,
  ⟨3276671,3585558⟩,
  ⟨3276634,3585526⟩,
  ⟨3276597,3585494⟩,
  ⟨3276560,3585462⟩,
  ⟨3276523,3585429⟩,
  ⟨3276486,3585397⟩,
  ⟨3276449,3585365⟩,
  ⟨3276412,3585333⟩,
  ⟨3276376,3585300⟩,
  ⟨3276339,3585268⟩,
  ⟨3276302,3585236⟩,
  ⟨3276265,3585204⟩,
  ⟨3276228,3585171⟩,
  ⟨3276191,3585139⟩,
  ⟨3276154,3585107⟩,
  ⟨3276117,3585075⟩
]

theorem screenA268900Block16160_16192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16160 screenA268900Boundary16192 screenA268900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16160 screenA268900Rows16160_16192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16192_16224 : List CellEndpoint := [
  ⟨3276080,3585042⟩,
  ⟨3276043,3585010⟩,
  ⟨3276006,3584978⟩,
  ⟨3275970,3584946⟩,
  ⟨3275933,3584913⟩,
  ⟨3275896,3584881⟩,
  ⟨3275859,3584849⟩,
  ⟨3275822,3584817⟩,
  ⟨3275785,3584784⟩,
  ⟨3275748,3584752⟩,
  ⟨3275711,3584720⟩,
  ⟨3275675,3584688⟩,
  ⟨3275638,3584656⟩,
  ⟨3275601,3584623⟩,
  ⟨3275564,3584591⟩,
  ⟨3275527,3584559⟩,
  ⟨3275490,3584527⟩,
  ⟨3275453,3584495⟩,
  ⟨3275416,3584462⟩,
  ⟨3275380,3584430⟩,
  ⟨3275343,3584398⟩,
  ⟨3275306,3584366⟩,
  ⟨3275269,3584334⟩,
  ⟨3275232,3584301⟩,
  ⟨3275195,3584269⟩,
  ⟨3275158,3584237⟩,
  ⟨3275122,3584205⟩,
  ⟨3275085,3584173⟩,
  ⟨3275048,3584140⟩,
  ⟨3275011,3584108⟩,
  ⟨3274974,3584076⟩,
  ⟨3274937,3584044⟩
]

theorem screenA268900Block16192_16224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16192 screenA268900Boundary16224 screenA268900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16192 screenA268900Rows16192_16224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16224_16256 : List CellEndpoint := [
  ⟨3274900,3584012⟩,
  ⟨3274864,3583979⟩,
  ⟨3274827,3583947⟩,
  ⟨3274790,3583915⟩,
  ⟨3274753,3583883⟩,
  ⟨3274716,3583851⟩,
  ⟨3274679,3583819⟩,
  ⟨3274643,3583786⟩,
  ⟨3274606,3583754⟩,
  ⟨3274569,3583722⟩,
  ⟨3274532,3583690⟩,
  ⟨3274495,3583658⟩,
  ⟨3274458,3583626⟩,
  ⟨3274422,3583593⟩,
  ⟨3274385,3583561⟩,
  ⟨3274348,3583529⟩,
  ⟨3274311,3583497⟩,
  ⟨3274274,3583465⟩,
  ⟨3274238,3583433⟩,
  ⟨3274201,3583401⟩,
  ⟨3274164,3583368⟩,
  ⟨3274127,3583336⟩,
  ⟨3274090,3583304⟩,
  ⟨3274054,3583272⟩,
  ⟨3274017,3583240⟩,
  ⟨3273980,3583208⟩,
  ⟨3273943,3583176⟩,
  ⟨3273906,3583143⟩,
  ⟨3273870,3583111⟩,
  ⟨3273833,3583079⟩,
  ⟨3273796,3583047⟩,
  ⟨3273759,3583015⟩
]

theorem screenA268900Block16224_16256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16224 screenA268900Boundary16256 screenA268900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16224 screenA268900Rows16224_16256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16256_16288 : List CellEndpoint := [
  ⟨3273722,3582983⟩,
  ⟨3273686,3582951⟩,
  ⟨3273649,3582919⟩,
  ⟨3273612,3582886⟩,
  ⟨3273575,3582854⟩,
  ⟨3273538,3582822⟩,
  ⟨3273502,3582790⟩,
  ⟨3273465,3582758⟩,
  ⟨3273428,3582726⟩,
  ⟨3273391,3582694⟩,
  ⟨3273355,3582662⟩,
  ⟨3273318,3582629⟩,
  ⟨3273281,3582597⟩,
  ⟨3273244,3582565⟩,
  ⟨3273208,3582533⟩,
  ⟨3273171,3582501⟩,
  ⟨3273134,3582469⟩,
  ⟨3273097,3582437⟩,
  ⟨3273061,3582405⟩,
  ⟨3273024,3582373⟩,
  ⟨3272987,3582341⟩,
  ⟨3272950,3582309⟩,
  ⟨3272913,3582276⟩,
  ⟨3272877,3582244⟩,
  ⟨3272840,3582212⟩,
  ⟨3272803,3582180⟩,
  ⟨3272766,3582148⟩,
  ⟨3272730,3582116⟩,
  ⟨3272693,3582084⟩,
  ⟨3272656,3582052⟩,
  ⟨3272620,3582020⟩,
  ⟨3272583,3581988⟩
]

theorem screenA268900Block16256_16288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16256 screenA268900Boundary16288 screenA268900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16256 screenA268900Rows16256_16288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16288_16320 : List CellEndpoint := [
  ⟨3272546,3581956⟩,
  ⟨3272509,3581924⟩,
  ⟨3272473,3581892⟩,
  ⟨3272436,3581859⟩,
  ⟨3272399,3581827⟩,
  ⟨3272362,3581795⟩,
  ⟨3272326,3581763⟩,
  ⟨3272289,3581731⟩,
  ⟨3272252,3581699⟩,
  ⟨3272215,3581667⟩,
  ⟨3272179,3581635⟩,
  ⟨3272142,3581603⟩,
  ⟨3272105,3581571⟩,
  ⟨3272069,3581539⟩,
  ⟨3272032,3581507⟩,
  ⟨3271995,3581475⟩,
  ⟨3271958,3581443⟩,
  ⟨3271922,3581411⟩,
  ⟨3271885,3581379⟩,
  ⟨3271848,3581347⟩,
  ⟨3271812,3581315⟩,
  ⟨3271775,3581283⟩,
  ⟨3271738,3581251⟩,
  ⟨3271701,3581218⟩,
  ⟨3271665,3581186⟩,
  ⟨3271628,3581154⟩,
  ⟨3271591,3581122⟩,
  ⟨3271555,3581090⟩,
  ⟨3271518,3581058⟩,
  ⟨3271481,3581026⟩,
  ⟨3271445,3580994⟩,
  ⟨3271408,3580962⟩
]

theorem screenA268900Block16288_16320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16288 screenA268900Boundary16320 screenA268900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16288 screenA268900Rows16288_16320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16320_16352 : List CellEndpoint := [
  ⟨3271371,3580930⟩,
  ⟨3271334,3580898⟩,
  ⟨3271298,3580866⟩,
  ⟨3271261,3580834⟩,
  ⟨3271224,3580802⟩,
  ⟨3271188,3580770⟩,
  ⟨3271151,3580738⟩,
  ⟨3271114,3580706⟩,
  ⟨3271078,3580674⟩,
  ⟨3271041,3580642⟩,
  ⟨3271004,3580610⟩,
  ⟨3270968,3580578⟩,
  ⟨3270931,3580546⟩,
  ⟨3270894,3580514⟩,
  ⟨3270858,3580482⟩,
  ⟨3270821,3580450⟩,
  ⟨3270784,3580418⟩,
  ⟨3270748,3580386⟩,
  ⟨3270711,3580354⟩,
  ⟨3270674,3580322⟩,
  ⟨3270638,3580290⟩,
  ⟨3270601,3580258⟩,
  ⟨3270564,3580226⟩,
  ⟨3270528,3580194⟩,
  ⟨3270491,3580162⟩,
  ⟨3270455,3580130⟩,
  ⟨3270418,3580098⟩,
  ⟨3270381,3580066⟩,
  ⟨3270345,3580034⟩,
  ⟨3270308,3580003⟩,
  ⟨3270271,3579971⟩,
  ⟨3270235,3579939⟩
]

theorem screenA268900Block16320_16352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16320 screenA268900Boundary16352 screenA268900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16320 screenA268900Rows16320_16352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16352_16384 : List CellEndpoint := [
  ⟨3270198,3579907⟩,
  ⟨3270161,3579875⟩,
  ⟨3270125,3579843⟩,
  ⟨3270088,3579811⟩,
  ⟨3270052,3579779⟩,
  ⟨3270015,3579747⟩,
  ⟨3269978,3579715⟩,
  ⟨3269942,3579683⟩,
  ⟨3269905,3579651⟩,
  ⟨3269868,3579619⟩,
  ⟨3269832,3579587⟩,
  ⟨3269795,3579555⟩,
  ⟨3269759,3579523⟩,
  ⟨3269722,3579491⟩,
  ⟨3269685,3579459⟩,
  ⟨3269649,3579427⟩,
  ⟨3269612,3579395⟩,
  ⟨3269576,3579364⟩,
  ⟨3269539,3579332⟩,
  ⟨3269502,3579300⟩,
  ⟨3269466,3579268⟩,
  ⟨3269429,3579236⟩,
  ⟨3269393,3579204⟩,
  ⟨3269356,3579172⟩,
  ⟨3269319,3579140⟩,
  ⟨3269283,3579108⟩,
  ⟨3269246,3579076⟩,
  ⟨3269210,3579044⟩,
  ⟨3269173,3579012⟩,
  ⟨3269136,3578980⟩,
  ⟨3269100,3578949⟩,
  ⟨3269063,3578917⟩
]

theorem screenA268900Block16352_16384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16352 screenA268900Boundary16384 screenA268900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16352 screenA268900Rows16352_16384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16128_16192 : List CellEndpoint := screenA268900Rows16128_16160++screenA268900Rows16160_16192
theorem screenA268900Block16128_16192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16128 screenA268900Boundary16192 screenA268900Rows16128_16192 :=
  screenA268900Block16128_16160.append screenA268900Block16160_16192

def screenA268900Rows16192_16256 : List CellEndpoint := screenA268900Rows16192_16224++screenA268900Rows16224_16256
theorem screenA268900Block16192_16256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16192 screenA268900Boundary16256 screenA268900Rows16192_16256 :=
  screenA268900Block16192_16224.append screenA268900Block16224_16256

def screenA268900Rows16128_16256 : List CellEndpoint := screenA268900Rows16128_16192++screenA268900Rows16192_16256
theorem screenA268900Block16128_16256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16128 screenA268900Boundary16256 screenA268900Rows16128_16256 :=
  screenA268900Block16128_16192.append screenA268900Block16192_16256

def screenA268900Rows16256_16320 : List CellEndpoint := screenA268900Rows16256_16288++screenA268900Rows16288_16320
theorem screenA268900Block16256_16320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16256 screenA268900Boundary16320 screenA268900Rows16256_16320 :=
  screenA268900Block16256_16288.append screenA268900Block16288_16320

def screenA268900Rows16320_16384 : List CellEndpoint := screenA268900Rows16320_16352++screenA268900Rows16352_16384
theorem screenA268900Block16320_16384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16320 screenA268900Boundary16384 screenA268900Rows16320_16384 :=
  screenA268900Block16320_16352.append screenA268900Block16352_16384

def screenA268900Rows16256_16384 : List CellEndpoint := screenA268900Rows16256_16320++screenA268900Rows16320_16384
theorem screenA268900Block16256_16384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16256 screenA268900Boundary16384 screenA268900Rows16256_16384 :=
  screenA268900Block16256_16320.append screenA268900Block16320_16384

def screenA268900Rows16128_16384 : List CellEndpoint := screenA268900Rows16128_16256++screenA268900Rows16256_16384
theorem screenA268900Block16128_16384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16128 screenA268900Boundary16384 screenA268900Rows16128_16384 :=
  screenA268900Block16128_16256.append screenA268900Block16256_16384

end V8.RealModel.ScreenGrid
