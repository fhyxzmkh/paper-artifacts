import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows05632_05664 : List CellEndpoint := [
  ⟨3888690,4147731⟩,
  ⟨3888604,4147650⟩,
  ⟨3888517,4147568⟩,
  ⟨3888431,4147487⟩,
  ⟨3888345,4147406⟩,
  ⟨3888259,4147325⟩,
  ⟨3888173,4147243⟩,
  ⟨3888087,4147162⟩,
  ⟨3888000,4147081⟩,
  ⟨3887914,4147000⟩,
  ⟨3887828,4146918⟩,
  ⟨3887742,4146837⟩,
  ⟨3887656,4146756⟩,
  ⟨3887570,4146675⟩,
  ⟨3887484,4146594⟩,
  ⟨3887398,4146513⟩,
  ⟨3887312,4146432⟩,
  ⟨3887226,4146350⟩,
  ⟨3887140,4146269⟩,
  ⟨3887054,4146188⟩,
  ⟨3886968,4146107⟩,
  ⟨3886882,4146026⟩,
  ⟨3886796,4145945⟩,
  ⟨3886710,4145864⟩,
  ⟨3886624,4145783⟩,
  ⟨3886538,4145702⟩,
  ⟨3886452,4145621⟩,
  ⟨3886367,4145540⟩,
  ⟨3886281,4145459⟩,
  ⟨3886195,4145378⟩,
  ⟨3886109,4145297⟩,
  ⟨3886023,4145216⟩
]

theorem screenA322300Block05632_05664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05632 screenA322300Boundary05664 screenA322300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5632 screenA322300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05664_05696 : List CellEndpoint := [
  ⟨3885937,4145135⟩,
  ⟨3885852,4145054⟩,
  ⟨3885766,4144973⟩,
  ⟨3885680,4144893⟩,
  ⟨3885594,4144812⟩,
  ⟨3885508,4144731⟩,
  ⟨3885423,4144650⟩,
  ⟨3885337,4144569⟩,
  ⟨3885251,4144488⟩,
  ⟨3885166,4144408⟩,
  ⟨3885080,4144327⟩,
  ⟨3884994,4144246⟩,
  ⟨3884909,4144165⟩,
  ⟨3884823,4144085⟩,
  ⟨3884737,4144004⟩,
  ⟨3884652,4143923⟩,
  ⟨3884566,4143842⟩,
  ⟨3884481,4143762⟩,
  ⟨3884395,4143681⟩,
  ⟨3884309,4143600⟩,
  ⟨3884224,4143520⟩,
  ⟨3884138,4143439⟩,
  ⟨3884053,4143358⟩,
  ⟨3883967,4143278⟩,
  ⟨3883882,4143197⟩,
  ⟨3883796,4143117⟩,
  ⟨3883711,4143036⟩,
  ⟨3883626,4142955⟩,
  ⟨3883540,4142875⟩,
  ⟨3883455,4142794⟩,
  ⟨3883369,4142714⟩,
  ⟨3883284,4142633⟩
]

theorem screenA322300Block05664_05696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05664 screenA322300Boundary05696 screenA322300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5664 screenA322300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05696_05728 : List CellEndpoint := [
  ⟨3883198,4142553⟩,
  ⟨3883113,4142472⟩,
  ⟨3883028,4142392⟩,
  ⟨3882942,4142311⟩,
  ⟨3882857,4142231⟩,
  ⟨3882772,4142150⟩,
  ⟨3882686,4142070⟩,
  ⟨3882601,4141989⟩,
  ⟨3882516,4141909⟩,
  ⟨3882431,4141829⟩,
  ⟨3882345,4141748⟩,
  ⟨3882260,4141668⟩,
  ⟨3882175,4141588⟩,
  ⟨3882090,4141507⟩,
  ⟨3882004,4141427⟩,
  ⟨3881919,4141347⟩,
  ⟨3881834,4141266⟩,
  ⟨3881749,4141186⟩,
  ⟨3881664,4141106⟩,
  ⟨3881579,4141025⟩,
  ⟨3881494,4140945⟩,
  ⟨3881408,4140865⟩,
  ⟨3881323,4140785⟩,
  ⟨3881238,4140704⟩,
  ⟨3881153,4140624⟩,
  ⟨3881068,4140544⟩,
  ⟨3880983,4140464⟩,
  ⟨3880898,4140384⟩,
  ⟨3880813,4140304⟩,
  ⟨3880728,4140223⟩,
  ⟨3880643,4140143⟩,
  ⟨3880558,4140063⟩
]

theorem screenA322300Block05696_05728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05696 screenA322300Boundary05728 screenA322300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5696 screenA322300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05728_05760 : List CellEndpoint := [
  ⟨3880473,4139983⟩,
  ⟨3880388,4139903⟩,
  ⟨3880303,4139823⟩,
  ⟨3880218,4139743⟩,
  ⟨3880133,4139663⟩,
  ⟨3880049,4139583⟩,
  ⟨3879964,4139503⟩,
  ⟨3879879,4139423⟩,
  ⟨3879794,4139343⟩,
  ⟨3879709,4139263⟩,
  ⟨3879624,4139183⟩,
  ⟨3879539,4139103⟩,
  ⟨3879455,4139023⟩,
  ⟨3879370,4138943⟩,
  ⟨3879285,4138863⟩,
  ⟨3879200,4138783⟩,
  ⟨3879115,4138703⟩,
  ⟨3879031,4138623⟩,
  ⟨3878946,4138543⟩,
  ⟨3878861,4138464⟩,
  ⟨3878777,4138384⟩,
  ⟨3878692,4138304⟩,
  ⟨3878607,4138224⟩,
  ⟨3878523,4138144⟩,
  ⟨3878438,4138064⟩,
  ⟨3878353,4137985⟩,
  ⟨3878269,4137905⟩,
  ⟨3878184,4137825⟩,
  ⟨3878099,4137745⟩,
  ⟨3878015,4137666⟩,
  ⟨3877930,4137586⟩,
  ⟨3877846,4137506⟩
]

theorem screenA322300Block05728_05760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05728 screenA322300Boundary05760 screenA322300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5728 screenA322300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05760_05792 : List CellEndpoint := [
  ⟨3877761,4137426⟩,
  ⟨3877677,4137347⟩,
  ⟨3877592,4137267⟩,
  ⟨3877508,4137187⟩,
  ⟨3877423,4137108⟩,
  ⟨3877339,4137028⟩,
  ⟨3877254,4136948⟩,
  ⟨3877170,4136869⟩,
  ⟨3877085,4136789⟩,
  ⟨3877001,4136710⟩,
  ⟨3876916,4136630⟩,
  ⟨3876832,4136551⟩,
  ⟨3876748,4136471⟩,
  ⟨3876663,4136391⟩,
  ⟨3876579,4136312⟩,
  ⟨3876495,4136232⟩,
  ⟨3876410,4136153⟩,
  ⟨3876326,4136073⟩,
  ⟨3876242,4135994⟩,
  ⟨3876157,4135914⟩,
  ⟨3876073,4135835⟩,
  ⟨3875989,4135756⟩,
  ⟨3875904,4135676⟩,
  ⟨3875820,4135597⟩,
  ⟨3875736,4135517⟩,
  ⟨3875652,4135438⟩,
  ⟨3875568,4135358⟩,
  ⟨3875483,4135279⟩,
  ⟨3875399,4135200⟩,
  ⟨3875315,4135120⟩,
  ⟨3875231,4135041⟩,
  ⟨3875147,4134962⟩
]

theorem screenA322300Block05760_05792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05760 screenA322300Boundary05792 screenA322300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5760 screenA322300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05792_05824 : List CellEndpoint := [
  ⟨3875063,4134882⟩,
  ⟨3874978,4134803⟩,
  ⟨3874894,4134724⟩,
  ⟨3874810,4134645⟩,
  ⟨3874726,4134565⟩,
  ⟨3874642,4134486⟩,
  ⟨3874558,4134407⟩,
  ⟨3874474,4134328⟩,
  ⟨3874390,4134248⟩,
  ⟨3874306,4134169⟩,
  ⟨3874222,4134090⟩,
  ⟨3874138,4134011⟩,
  ⟨3874054,4133932⟩,
  ⟨3873970,4133853⟩,
  ⟨3873886,4133773⟩,
  ⟨3873802,4133694⟩,
  ⟨3873718,4133615⟩,
  ⟨3873634,4133536⟩,
  ⟨3873550,4133457⟩,
  ⟨3873466,4133378⟩,
  ⟨3873382,4133299⟩,
  ⟨3873299,4133220⟩,
  ⟨3873215,4133141⟩,
  ⟨3873131,4133062⟩,
  ⟨3873047,4132983⟩,
  ⟨3872963,4132904⟩,
  ⟨3872879,4132825⟩,
  ⟨3872796,4132746⟩,
  ⟨3872712,4132667⟩,
  ⟨3872628,4132588⟩,
  ⟨3872544,4132509⟩,
  ⟨3872461,4132430⟩
]

theorem screenA322300Block05792_05824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05792 screenA322300Boundary05824 screenA322300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5792 screenA322300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05824_05856 : List CellEndpoint := [
  ⟨3872377,4132351⟩,
  ⟨3872293,4132272⟩,
  ⟨3872210,4132193⟩,
  ⟨3872126,4132114⟩,
  ⟨3872042,4132036⟩,
  ⟨3871959,4131957⟩,
  ⟨3871875,4131878⟩,
  ⟨3871791,4131799⟩,
  ⟨3871708,4131720⟩,
  ⟨3871624,4131641⟩,
  ⟨3871540,4131563⟩,
  ⟨3871457,4131484⟩,
  ⟨3871373,4131405⟩,
  ⟨3871290,4131326⟩,
  ⟨3871206,4131248⟩,
  ⟨3871123,4131169⟩,
  ⟨3871039,4131090⟩,
  ⟨3870956,4131011⟩,
  ⟨3870872,4130933⟩,
  ⟨3870789,4130854⟩,
  ⟨3870705,4130775⟩,
  ⟨3870622,4130697⟩,
  ⟨3870538,4130618⟩,
  ⟨3870455,4130539⟩,
  ⟨3870371,4130461⟩,
  ⟨3870288,4130382⟩,
  ⟨3870204,4130304⟩,
  ⟨3870121,4130225⟩,
  ⟨3870038,4130146⟩,
  ⟨3869954,4130068⟩,
  ⟨3869871,4129989⟩,
  ⟨3869788,4129911⟩
]

theorem screenA322300Block05824_05856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05824 screenA322300Boundary05856 screenA322300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5824 screenA322300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05856_05888 : List CellEndpoint := [
  ⟨3869704,4129832⟩,
  ⟨3869621,4129754⟩,
  ⟨3869538,4129675⟩,
  ⟨3869454,4129597⟩,
  ⟨3869371,4129518⟩,
  ⟨3869288,4129440⟩,
  ⟨3869205,4129361⟩,
  ⟨3869121,4129283⟩,
  ⟨3869038,4129204⟩,
  ⟨3868955,4129126⟩,
  ⟨3868872,4129048⟩,
  ⟨3868789,4128969⟩,
  ⟨3868705,4128891⟩,
  ⟨3868622,4128812⟩,
  ⟨3868539,4128734⟩,
  ⟨3868456,4128656⟩,
  ⟨3868373,4128577⟩,
  ⟨3868290,4128499⟩,
  ⟨3868207,4128421⟩,
  ⟨3868124,4128343⟩,
  ⟨3868040,4128264⟩,
  ⟨3867957,4128186⟩,
  ⟨3867874,4128108⟩,
  ⟨3867791,4128029⟩,
  ⟨3867708,4127951⟩,
  ⟨3867625,4127873⟩,
  ⟨3867542,4127795⟩,
  ⟨3867459,4127717⟩,
  ⟨3867376,4127638⟩,
  ⟨3867293,4127560⟩,
  ⟨3867210,4127482⟩,
  ⟨3867128,4127404⟩
]

theorem screenA322300Block05856_05888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05856 screenA322300Boundary05888 screenA322300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5856 screenA322300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05888_05920 : List CellEndpoint := [
  ⟨3867045,4127326⟩,
  ⟨3866962,4127248⟩,
  ⟨3866879,4127169⟩,
  ⟨3866796,4127091⟩,
  ⟨3866713,4127013⟩,
  ⟨3866630,4126935⟩,
  ⟨3866547,4126857⟩,
  ⟨3866464,4126779⟩,
  ⟨3866382,4126701⟩,
  ⟨3866299,4126623⟩,
  ⟨3866216,4126545⟩,
  ⟨3866133,4126467⟩,
  ⟨3866050,4126389⟩,
  ⟨3865968,4126311⟩,
  ⟨3865885,4126233⟩,
  ⟨3865802,4126155⟩,
  ⟨3865719,4126077⟩,
  ⟨3865637,4125999⟩,
  ⟨3865554,4125921⟩,
  ⟨3865471,4125843⟩,
  ⟨3865389,4125765⟩,
  ⟨3865306,4125687⟩,
  ⟨3865223,4125610⟩,
  ⟨3865141,4125532⟩,
  ⟨3865058,4125454⟩,
  ⟨3864975,4125376⟩,
  ⟨3864893,4125298⟩,
  ⟨3864810,4125220⟩,
  ⟨3864728,4125143⟩,
  ⟨3864645,4125065⟩,
  ⟨3864563,4124987⟩,
  ⟨3864480,4124909⟩
]

theorem screenA322300Block05888_05920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05888 screenA322300Boundary05920 screenA322300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5888 screenA322300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05920_05952 : List CellEndpoint := [
  ⟨3864398,4124831⟩,
  ⟨3864315,4124754⟩,
  ⟨3864232,4124676⟩,
  ⟨3864150,4124598⟩,
  ⟨3864068,4124520⟩,
  ⟨3863985,4124443⟩,
  ⟨3863903,4124365⟩,
  ⟨3863820,4124287⟩,
  ⟨3863738,4124210⟩,
  ⟨3863655,4124132⟩,
  ⟨3863573,4124054⟩,
  ⟨3863491,4123977⟩,
  ⟨3863408,4123899⟩,
  ⟨3863326,4123822⟩,
  ⟨3863243,4123744⟩,
  ⟨3863161,4123666⟩,
  ⟨3863079,4123589⟩,
  ⟨3862996,4123511⟩,
  ⟨3862914,4123434⟩,
  ⟨3862832,4123356⟩,
  ⟨3862750,4123279⟩,
  ⟨3862667,4123201⟩,
  ⟨3862585,4123124⟩,
  ⟨3862503,4123046⟩,
  ⟨3862420,4122969⟩,
  ⟨3862338,4122891⟩,
  ⟨3862256,4122814⟩,
  ⟨3862174,4122736⟩,
  ⟨3862092,4122659⟩,
  ⟨3862010,4122581⟩,
  ⟨3861927,4122504⟩,
  ⟨3861845,4122427⟩
]

theorem screenA322300Block05920_05952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05920 screenA322300Boundary05952 screenA322300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5920 screenA322300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05952_05984 : List CellEndpoint := [
  ⟨3861763,4122349⟩,
  ⟨3861681,4122272⟩,
  ⟨3861599,4122194⟩,
  ⟨3861517,4122117⟩,
  ⟨3861435,4122040⟩,
  ⟨3861353,4121962⟩,
  ⟨3861270,4121885⟩,
  ⟨3861188,4121808⟩,
  ⟨3861106,4121730⟩,
  ⟨3861024,4121653⟩,
  ⟨3860942,4121576⟩,
  ⟨3860860,4121499⟩,
  ⟨3860778,4121421⟩,
  ⟨3860696,4121344⟩,
  ⟨3860614,4121267⟩,
  ⟨3860532,4121190⟩,
  ⟨3860450,4121113⟩,
  ⟨3860369,4121035⟩,
  ⟨3860287,4120958⟩,
  ⟨3860205,4120881⟩,
  ⟨3860123,4120804⟩,
  ⟨3860041,4120727⟩,
  ⟨3859959,4120650⟩,
  ⟨3859877,4120572⟩,
  ⟨3859795,4120495⟩,
  ⟨3859714,4120418⟩,
  ⟨3859632,4120341⟩,
  ⟨3859550,4120264⟩,
  ⟨3859468,4120187⟩,
  ⟨3859386,4120110⟩,
  ⟨3859305,4120033⟩,
  ⟨3859223,4119956⟩
]

theorem screenA322300Block05952_05984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05952 screenA322300Boundary05984 screenA322300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5952 screenA322300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05984_06016 : List CellEndpoint := [
  ⟨3859141,4119879⟩,
  ⟨3859059,4119802⟩,
  ⟨3858978,4119725⟩,
  ⟨3858896,4119648⟩,
  ⟨3858814,4119571⟩,
  ⟨3858732,4119494⟩,
  ⟨3858651,4119417⟩,
  ⟨3858569,4119340⟩,
  ⟨3858487,4119263⟩,
  ⟨3858406,4119186⟩,
  ⟨3858324,4119109⟩,
  ⟨3858243,4119033⟩,
  ⟨3858161,4118956⟩,
  ⟨3858079,4118879⟩,
  ⟨3857998,4118802⟩,
  ⟨3857916,4118725⟩,
  ⟨3857835,4118648⟩,
  ⟨3857753,4118571⟩,
  ⟨3857672,4118495⟩,
  ⟨3857590,4118418⟩,
  ⟨3857508,4118341⟩,
  ⟨3857427,4118264⟩,
  ⟨3857345,4118187⟩,
  ⟨3857264,4118111⟩,
  ⟨3857183,4118034⟩,
  ⟨3857101,4117957⟩,
  ⟨3857020,4117881⟩,
  ⟨3856938,4117804⟩,
  ⟨3856857,4117727⟩,
  ⟨3856775,4117650⟩,
  ⟨3856694,4117574⟩,
  ⟨3856613,4117497⟩
]

theorem screenA322300Block05984_06016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05984 screenA322300Boundary06016 screenA322300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5984 screenA322300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06016_06048 : List CellEndpoint := [
  ⟨3856531,4117420⟩,
  ⟨3856450,4117344⟩,
  ⟨3856369,4117267⟩,
  ⟨3856287,4117191⟩,
  ⟨3856206,4117114⟩,
  ⟨3856125,4117037⟩,
  ⟨3856043,4116961⟩,
  ⟨3855962,4116884⟩,
  ⟨3855881,4116808⟩,
  ⟨3855799,4116731⟩,
  ⟨3855718,4116655⟩,
  ⟨3855637,4116578⟩,
  ⟨3855556,4116502⟩,
  ⟨3855475,4116425⟩,
  ⟨3855393,4116349⟩,
  ⟨3855312,4116272⟩,
  ⟨3855231,4116196⟩,
  ⟨3855150,4116119⟩,
  ⟨3855069,4116043⟩,
  ⟨3854987,4115966⟩,
  ⟨3854906,4115890⟩,
  ⟨3854825,4115814⟩,
  ⟨3854744,4115737⟩,
  ⟨3854663,4115661⟩,
  ⟨3854582,4115584⟩,
  ⟨3854501,4115508⟩,
  ⟨3854420,4115432⟩,
  ⟨3854339,4115355⟩,
  ⟨3854258,4115279⟩,
  ⟨3854177,4115203⟩,
  ⟨3854096,4115126⟩,
  ⟨3854015,4115050⟩
]

theorem screenA322300Block06016_06048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06016 screenA322300Boundary06048 screenA322300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6016 screenA322300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06048_06080 : List CellEndpoint := [
  ⟨3853934,4114974⟩,
  ⟨3853853,4114898⟩,
  ⟨3853772,4114821⟩,
  ⟨3853691,4114745⟩,
  ⟨3853610,4114669⟩,
  ⟨3853529,4114593⟩,
  ⟨3853448,4114516⟩,
  ⟨3853367,4114440⟩,
  ⟨3853286,4114364⟩,
  ⟨3853205,4114288⟩,
  ⟨3853124,4114212⟩,
  ⟨3853044,4114135⟩,
  ⟨3852963,4114059⟩,
  ⟨3852882,4113983⟩,
  ⟨3852801,4113907⟩,
  ⟨3852720,4113831⟩,
  ⟨3852639,4113755⟩,
  ⟨3852559,4113679⟩,
  ⟨3852478,4113603⟩,
  ⟨3852397,4113527⟩,
  ⟨3852316,4113451⟩,
  ⟨3852236,4113374⟩,
  ⟨3852155,4113298⟩,
  ⟨3852074,4113222⟩,
  ⟨3851993,4113146⟩,
  ⟨3851913,4113070⟩,
  ⟨3851832,4112994⟩,
  ⟨3851751,4112918⟩,
  ⟨3851671,4112842⟩,
  ⟨3851590,4112767⟩,
  ⟨3851509,4112691⟩,
  ⟨3851429,4112615⟩
]

theorem screenA322300Block06048_06080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06048 screenA322300Boundary06080 screenA322300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6048 screenA322300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06080_06112 : List CellEndpoint := [
  ⟨3851348,4112539⟩,
  ⟨3851268,4112463⟩,
  ⟨3851187,4112387⟩,
  ⟨3851106,4112311⟩,
  ⟨3851026,4112235⟩,
  ⟨3850945,4112159⟩,
  ⟨3850865,4112083⟩,
  ⟨3850784,4112008⟩,
  ⟨3850704,4111932⟩,
  ⟨3850623,4111856⟩,
  ⟨3850543,4111780⟩,
  ⟨3850462,4111704⟩,
  ⟨3850382,4111629⟩,
  ⟨3850301,4111553⟩,
  ⟨3850221,4111477⟩,
  ⟨3850140,4111401⟩,
  ⟨3850060,4111325⟩,
  ⟨3849979,4111250⟩,
  ⟨3849899,4111174⟩,
  ⟨3849819,4111098⟩,
  ⟨3849738,4111023⟩,
  ⟨3849658,4110947⟩,
  ⟨3849578,4110871⟩,
  ⟨3849497,4110796⟩,
  ⟨3849417,4110720⟩,
  ⟨3849337,4110644⟩,
  ⟨3849256,4110569⟩,
  ⟨3849176,4110493⟩,
  ⟨3849096,4110417⟩,
  ⟨3849015,4110342⟩,
  ⟨3848935,4110266⟩,
  ⟨3848855,4110191⟩
]

theorem screenA322300Block06080_06112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06080 screenA322300Boundary06112 screenA322300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6080 screenA322300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06112_06144 : List CellEndpoint := [
  ⟨3848775,4110115⟩,
  ⟨3848694,4110040⟩,
  ⟨3848614,4109964⟩,
  ⟨3848534,4109888⟩,
  ⟨3848454,4109813⟩,
  ⟨3848373,4109737⟩,
  ⟨3848293,4109662⟩,
  ⟨3848213,4109586⟩,
  ⟨3848133,4109511⟩,
  ⟨3848053,4109436⟩,
  ⟨3847973,4109360⟩,
  ⟨3847893,4109285⟩,
  ⟨3847812,4109209⟩,
  ⟨3847732,4109134⟩,
  ⟨3847652,4109058⟩,
  ⟨3847572,4108983⟩,
  ⟨3847492,4108908⟩,
  ⟨3847412,4108832⟩,
  ⟨3847332,4108757⟩,
  ⟨3847252,4108681⟩,
  ⟨3847172,4108606⟩,
  ⟨3847092,4108531⟩,
  ⟨3847012,4108455⟩,
  ⟨3846932,4108380⟩,
  ⟨3846852,4108305⟩,
  ⟨3846772,4108230⟩,
  ⟨3846692,4108154⟩,
  ⟨3846612,4108079⟩,
  ⟨3846532,4108004⟩,
  ⟨3846452,4107929⟩,
  ⟨3846373,4107853⟩,
  ⟨3846293,4107778⟩
]

theorem screenA322300Block06112_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06112 screenA322300Boundary06144 screenA322300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6112 screenA322300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05632_05696 : List CellEndpoint := screenA322300Rows05632_05664++screenA322300Rows05664_05696
theorem screenA322300Block05632_05696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05632 screenA322300Boundary05696 screenA322300Rows05632_05696 :=
  screenA322300Block05632_05664.append screenA322300Block05664_05696

def screenA322300Rows05696_05760 : List CellEndpoint := screenA322300Rows05696_05728++screenA322300Rows05728_05760
theorem screenA322300Block05696_05760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05696 screenA322300Boundary05760 screenA322300Rows05696_05760 :=
  screenA322300Block05696_05728.append screenA322300Block05728_05760

def screenA322300Rows05632_05760 : List CellEndpoint := screenA322300Rows05632_05696++screenA322300Rows05696_05760
theorem screenA322300Block05632_05760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05632 screenA322300Boundary05760 screenA322300Rows05632_05760 :=
  screenA322300Block05632_05696.append screenA322300Block05696_05760

def screenA322300Rows05760_05824 : List CellEndpoint := screenA322300Rows05760_05792++screenA322300Rows05792_05824
theorem screenA322300Block05760_05824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05760 screenA322300Boundary05824 screenA322300Rows05760_05824 :=
  screenA322300Block05760_05792.append screenA322300Block05792_05824

def screenA322300Rows05824_05888 : List CellEndpoint := screenA322300Rows05824_05856++screenA322300Rows05856_05888
theorem screenA322300Block05824_05888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05824 screenA322300Boundary05888 screenA322300Rows05824_05888 :=
  screenA322300Block05824_05856.append screenA322300Block05856_05888

def screenA322300Rows05760_05888 : List CellEndpoint := screenA322300Rows05760_05824++screenA322300Rows05824_05888
theorem screenA322300Block05760_05888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05760 screenA322300Boundary05888 screenA322300Rows05760_05888 :=
  screenA322300Block05760_05824.append screenA322300Block05824_05888

def screenA322300Rows05632_05888 : List CellEndpoint := screenA322300Rows05632_05760++screenA322300Rows05760_05888
theorem screenA322300Block05632_05888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05632 screenA322300Boundary05888 screenA322300Rows05632_05888 :=
  screenA322300Block05632_05760.append screenA322300Block05760_05888

def screenA322300Rows05888_05952 : List CellEndpoint := screenA322300Rows05888_05920++screenA322300Rows05920_05952
theorem screenA322300Block05888_05952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05888 screenA322300Boundary05952 screenA322300Rows05888_05952 :=
  screenA322300Block05888_05920.append screenA322300Block05920_05952

def screenA322300Rows05952_06016 : List CellEndpoint := screenA322300Rows05952_05984++screenA322300Rows05984_06016
theorem screenA322300Block05952_06016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05952 screenA322300Boundary06016 screenA322300Rows05952_06016 :=
  screenA322300Block05952_05984.append screenA322300Block05984_06016

def screenA322300Rows05888_06016 : List CellEndpoint := screenA322300Rows05888_05952++screenA322300Rows05952_06016
theorem screenA322300Block05888_06016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05888 screenA322300Boundary06016 screenA322300Rows05888_06016 :=
  screenA322300Block05888_05952.append screenA322300Block05952_06016

def screenA322300Rows06016_06080 : List CellEndpoint := screenA322300Rows06016_06048++screenA322300Rows06048_06080
theorem screenA322300Block06016_06080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06016 screenA322300Boundary06080 screenA322300Rows06016_06080 :=
  screenA322300Block06016_06048.append screenA322300Block06048_06080

def screenA322300Rows06080_06144 : List CellEndpoint := screenA322300Rows06080_06112++screenA322300Rows06112_06144
theorem screenA322300Block06080_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06080 screenA322300Boundary06144 screenA322300Rows06080_06144 :=
  screenA322300Block06080_06112.append screenA322300Block06112_06144

def screenA322300Rows06016_06144 : List CellEndpoint := screenA322300Rows06016_06080++screenA322300Rows06080_06144
theorem screenA322300Block06016_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06016 screenA322300Boundary06144 screenA322300Rows06016_06144 :=
  screenA322300Block06016_06080.append screenA322300Block06080_06144

def screenA322300Rows05888_06144 : List CellEndpoint := screenA322300Rows05888_06016++screenA322300Rows06016_06144
theorem screenA322300Block05888_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05888 screenA322300Boundary06144 screenA322300Rows05888_06144 :=
  screenA322300Block05888_06016.append screenA322300Block06016_06144

def screenA322300Rows05632_06144 : List CellEndpoint := screenA322300Rows05632_05888++screenA322300Rows05888_06144
theorem screenA322300Block05632_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05632 screenA322300Boundary06144 screenA322300Rows05632_06144 :=
  screenA322300Block05632_05888.append screenA322300Block05888_06144

end V8.RealModel.ScreenGrid
