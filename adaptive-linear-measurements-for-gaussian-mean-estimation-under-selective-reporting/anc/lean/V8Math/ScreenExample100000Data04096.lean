import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows04096_04128 : List CellEndpoint := [
  ⟨3740419,4008127⟩,
  ⟨3740296,4008012⟩,
  ⟨3740173,4007897⟩,
  ⟨3740050,4007781⟩,
  ⟨3739928,4007666⟩,
  ⟨3739805,4007551⟩,
  ⟨3739683,4007436⟩,
  ⟨3739560,4007321⟩,
  ⟨3739438,4007205⟩,
  ⟨3739315,4007090⟩,
  ⟨3739193,4006975⟩,
  ⟨3739070,4006860⟩,
  ⟨3738948,4006745⟩,
  ⟨3738825,4006630⟩,
  ⟨3738703,4006515⟩,
  ⟨3738581,4006400⟩,
  ⟨3738458,4006285⟩,
  ⟨3738336,4006170⟩,
  ⟨3738214,4006055⟩,
  ⟨3738091,4005940⟩,
  ⟨3737969,4005826⟩,
  ⟨3737847,4005711⟩,
  ⟨3737725,4005596⟩,
  ⟨3737603,4005481⟩,
  ⟨3737481,4005366⟩,
  ⟨3737359,4005252⟩,
  ⟨3737236,4005137⟩,
  ⟨3737114,4005022⟩,
  ⟨3736992,4004908⟩,
  ⟨3736870,4004793⟩,
  ⟨3736748,4004678⟩,
  ⟨3736627,4004564⟩
]

theorem screenExample100000Block04096_04128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04096 screenExample100000Boundary04128 screenExample100000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4096 screenExample100000Rows04096_04128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04128_04160 : List CellEndpoint := [
  ⟨3736505,4004449⟩,
  ⟨3736383,4004335⟩,
  ⟨3736261,4004220⟩,
  ⟨3736139,4004106⟩,
  ⟨3736017,4003991⟩,
  ⟨3735895,4003877⟩,
  ⟨3735774,4003762⟩,
  ⟨3735652,4003648⟩,
  ⟨3735530,4003534⟩,
  ⟨3735409,4003419⟩,
  ⟨3735287,4003305⟩,
  ⟨3735165,4003191⟩,
  ⟨3735044,4003077⟩,
  ⟨3734922,4002962⟩,
  ⟨3734801,4002848⟩,
  ⟨3734679,4002734⟩,
  ⟨3734558,4002620⟩,
  ⟨3734436,4002506⟩,
  ⟨3734315,4002391⟩,
  ⟨3734193,4002277⟩,
  ⟨3734072,4002163⟩,
  ⟨3733951,4002049⟩,
  ⟨3733829,4001935⟩,
  ⟨3733708,4001821⟩,
  ⟨3733587,4001707⟩,
  ⟨3733465,4001593⟩,
  ⟨3733344,4001479⟩,
  ⟨3733223,4001366⟩,
  ⟨3733102,4001252⟩,
  ⟨3732981,4001138⟩,
  ⟨3732859,4001024⟩,
  ⟨3732738,4000910⟩
]

theorem screenExample100000Block04128_04160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04128 screenExample100000Boundary04160 screenExample100000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4128 screenExample100000Rows04128_04160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04160_04192 : List CellEndpoint := [
  ⟨3732617,4000797⟩,
  ⟨3732496,4000683⟩,
  ⟨3732375,4000569⟩,
  ⟨3732254,4000455⟩,
  ⟨3732133,4000342⟩,
  ⟨3732012,4000228⟩,
  ⟨3731891,4000114⟩,
  ⟨3731770,4000001⟩,
  ⟨3731649,3999887⟩,
  ⟨3731529,3999774⟩,
  ⟨3731408,3999660⟩,
  ⟨3731287,3999547⟩,
  ⟨3731166,3999433⟩,
  ⟨3731045,3999320⟩,
  ⟨3730925,3999206⟩,
  ⟨3730804,3999093⟩,
  ⟨3730683,3998980⟩,
  ⟨3730563,3998866⟩,
  ⟨3730442,3998753⟩,
  ⟨3730321,3998640⟩,
  ⟨3730201,3998526⟩,
  ⟨3730080,3998413⟩,
  ⟨3729960,3998300⟩,
  ⟨3729839,3998187⟩,
  ⟨3729719,3998073⟩,
  ⟨3729598,3997960⟩,
  ⟨3729478,3997847⟩,
  ⟨3729357,3997734⟩,
  ⟨3729237,3997621⟩,
  ⟨3729117,3997508⟩,
  ⟨3728996,3997395⟩,
  ⟨3728876,3997282⟩
]

theorem screenExample100000Block04160_04192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04160 screenExample100000Boundary04192 screenExample100000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4160 screenExample100000Rows04160_04192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04192_04224 : List CellEndpoint := [
  ⟨3728756,3997169⟩,
  ⟨3728636,3997056⟩,
  ⟨3728515,3996943⟩,
  ⟨3728395,3996830⟩,
  ⟨3728275,3996717⟩,
  ⟨3728155,3996604⟩,
  ⟨3728035,3996491⟩,
  ⟨3727915,3996379⟩,
  ⟨3727795,3996266⟩,
  ⟨3727675,3996153⟩,
  ⟨3727555,3996040⟩,
  ⟨3727435,3995927⟩,
  ⟨3727315,3995815⟩,
  ⟨3727195,3995702⟩,
  ⟨3727075,3995589⟩,
  ⟨3726955,3995477⟩,
  ⟨3726835,3995364⟩,
  ⟨3726715,3995252⟩,
  ⟨3726595,3995139⟩,
  ⟨3726475,3995027⟩,
  ⟨3726356,3994914⟩,
  ⟨3726236,3994802⟩,
  ⟨3726116,3994689⟩,
  ⟨3725997,3994577⟩,
  ⟨3725877,3994464⟩,
  ⟨3725757,3994352⟩,
  ⟨3725638,3994239⟩,
  ⟨3725518,3994127⟩,
  ⟨3725398,3994015⟩,
  ⟨3725279,3993902⟩,
  ⟨3725159,3993790⟩,
  ⟨3725040,3993678⟩
]

theorem screenExample100000Block04192_04224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04192 screenExample100000Boundary04224 screenExample100000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4192 screenExample100000Rows04192_04224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04224_04256 : List CellEndpoint := [
  ⟨3724920,3993566⟩,
  ⟨3724801,3993454⟩,
  ⟨3724682,3993341⟩,
  ⟨3724562,3993229⟩,
  ⟨3724443,3993117⟩,
  ⟨3724323,3993005⟩,
  ⟨3724204,3992893⟩,
  ⟨3724085,3992781⟩,
  ⟨3723965,3992669⟩,
  ⟨3723846,3992557⟩,
  ⟨3723727,3992445⟩,
  ⟨3723608,3992333⟩,
  ⟨3723489,3992221⟩,
  ⟨3723369,3992109⟩,
  ⟨3723250,3991997⟩,
  ⟨3723131,3991885⟩,
  ⟨3723012,3991773⟩,
  ⟨3722893,3991662⟩,
  ⟨3722774,3991550⟩,
  ⟨3722655,3991438⟩,
  ⟨3722536,3991326⟩,
  ⟨3722417,3991214⟩,
  ⟨3722298,3991103⟩,
  ⟨3722179,3990991⟩,
  ⟨3722060,3990879⟩,
  ⟨3721942,3990768⟩,
  ⟨3721823,3990656⟩,
  ⟨3721704,3990545⟩,
  ⟨3721585,3990433⟩,
  ⟨3721466,3990321⟩,
  ⟨3721348,3990210⟩,
  ⟨3721229,3990098⟩
]

theorem screenExample100000Block04224_04256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04224 screenExample100000Boundary04256 screenExample100000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4224 screenExample100000Rows04224_04256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04256_04288 : List CellEndpoint := [
  ⟨3721110,3989987⟩,
  ⟨3720992,3989876⟩,
  ⟨3720873,3989764⟩,
  ⟨3720754,3989653⟩,
  ⟨3720636,3989541⟩,
  ⟨3720517,3989430⟩,
  ⟨3720399,3989319⟩,
  ⟨3720280,3989207⟩,
  ⟨3720162,3989096⟩,
  ⟨3720043,3988985⟩,
  ⟨3719925,3988874⟩,
  ⟨3719806,3988762⟩,
  ⟨3719688,3988651⟩,
  ⟨3719570,3988540⟩,
  ⟨3719451,3988429⟩,
  ⟨3719333,3988318⟩,
  ⟨3719215,3988207⟩,
  ⟨3719096,3988096⟩,
  ⟨3718978,3987984⟩,
  ⟨3718860,3987873⟩,
  ⟨3718742,3987762⟩,
  ⟨3718623,3987651⟩,
  ⟨3718505,3987540⟩,
  ⟨3718387,3987430⟩,
  ⟨3718269,3987319⟩,
  ⟨3718151,3987208⟩,
  ⟨3718033,3987097⟩,
  ⟨3717915,3986986⟩,
  ⟨3717797,3986875⟩,
  ⟨3717679,3986764⟩,
  ⟨3717561,3986654⟩,
  ⟨3717443,3986543⟩
]

theorem screenExample100000Block04256_04288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04256 screenExample100000Boundary04288 screenExample100000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4256 screenExample100000Rows04256_04288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04288_04320 : List CellEndpoint := [
  ⟨3717325,3986432⟩,
  ⟨3717207,3986321⟩,
  ⟨3717089,3986211⟩,
  ⟨3716971,3986100⟩,
  ⟨3716854,3985989⟩,
  ⟨3716736,3985879⟩,
  ⟨3716618,3985768⟩,
  ⟨3716500,3985658⟩,
  ⟨3716383,3985547⟩,
  ⟨3716265,3985437⟩,
  ⟨3716147,3985326⟩,
  ⟨3716030,3985216⟩,
  ⟨3715912,3985105⟩,
  ⟨3715794,3984995⟩,
  ⟨3715677,3984884⟩,
  ⟨3715559,3984774⟩,
  ⟨3715442,3984664⟩,
  ⟨3715324,3984553⟩,
  ⟨3715207,3984443⟩,
  ⟨3715089,3984333⟩,
  ⟨3714972,3984222⟩,
  ⟨3714855,3984112⟩,
  ⟨3714737,3984002⟩,
  ⟨3714620,3983892⟩,
  ⟨3714502,3983782⟩,
  ⟨3714385,3983671⟩,
  ⟨3714268,3983561⟩,
  ⟨3714151,3983451⟩,
  ⟨3714033,3983341⟩,
  ⟨3713916,3983231⟩,
  ⟨3713799,3983121⟩,
  ⟨3713682,3983011⟩
]

theorem screenExample100000Block04288_04320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04288 screenExample100000Boundary04320 screenExample100000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4288 screenExample100000Rows04288_04320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04320_04352 : List CellEndpoint := [
  ⟨3713565,3982901⟩,
  ⟨3713448,3982791⟩,
  ⟨3713330,3982681⟩,
  ⟨3713213,3982571⟩,
  ⟨3713096,3982461⟩,
  ⟨3712979,3982351⟩,
  ⟨3712862,3982241⟩,
  ⟨3712745,3982132⟩,
  ⟨3712628,3982022⟩,
  ⟨3712511,3981912⟩,
  ⟨3712395,3981802⟩,
  ⟨3712278,3981692⟩,
  ⟨3712161,3981583⟩,
  ⟨3712044,3981473⟩,
  ⟨3711927,3981363⟩,
  ⟨3711810,3981254⟩,
  ⟨3711694,3981144⟩,
  ⟨3711577,3981034⟩,
  ⟨3711460,3980925⟩,
  ⟨3711343,3980815⟩,
  ⟨3711227,3980706⟩,
  ⟨3711110,3980596⟩,
  ⟨3710993,3980487⟩,
  ⟨3710877,3980377⟩,
  ⟨3710760,3980268⟩,
  ⟨3710644,3980158⟩,
  ⟨3710527,3980049⟩,
  ⟨3710411,3979940⟩,
  ⟨3710294,3979830⟩,
  ⟨3710178,3979721⟩,
  ⟨3710061,3979612⟩,
  ⟨3709945,3979502⟩
]

theorem screenExample100000Block04320_04352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04320 screenExample100000Boundary04352 screenExample100000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4320 screenExample100000Rows04320_04352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04096_04160 : List CellEndpoint := screenExample100000Rows04096_04128++screenExample100000Rows04128_04160
theorem screenExample100000Block04096_04160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04096 screenExample100000Boundary04160 screenExample100000Rows04096_04160 :=
  screenExample100000Block04096_04128.append screenExample100000Block04128_04160

def screenExample100000Rows04160_04224 : List CellEndpoint := screenExample100000Rows04160_04192++screenExample100000Rows04192_04224
theorem screenExample100000Block04160_04224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04160 screenExample100000Boundary04224 screenExample100000Rows04160_04224 :=
  screenExample100000Block04160_04192.append screenExample100000Block04192_04224

def screenExample100000Rows04096_04224 : List CellEndpoint := screenExample100000Rows04096_04160++screenExample100000Rows04160_04224
theorem screenExample100000Block04096_04224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04096 screenExample100000Boundary04224 screenExample100000Rows04096_04224 :=
  screenExample100000Block04096_04160.append screenExample100000Block04160_04224

def screenExample100000Rows04224_04288 : List CellEndpoint := screenExample100000Rows04224_04256++screenExample100000Rows04256_04288
theorem screenExample100000Block04224_04288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04224 screenExample100000Boundary04288 screenExample100000Rows04224_04288 :=
  screenExample100000Block04224_04256.append screenExample100000Block04256_04288

def screenExample100000Rows04288_04352 : List CellEndpoint := screenExample100000Rows04288_04320++screenExample100000Rows04320_04352
theorem screenExample100000Block04288_04352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04288 screenExample100000Boundary04352 screenExample100000Rows04288_04352 :=
  screenExample100000Block04288_04320.append screenExample100000Block04320_04352

def screenExample100000Rows04224_04352 : List CellEndpoint := screenExample100000Rows04224_04288++screenExample100000Rows04288_04352
theorem screenExample100000Block04224_04352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04224 screenExample100000Boundary04352 screenExample100000Rows04224_04352 :=
  screenExample100000Block04224_04288.append screenExample100000Block04288_04352

def screenExample100000Rows04096_04352 : List CellEndpoint := screenExample100000Rows04096_04224++screenExample100000Rows04224_04352
theorem screenExample100000Block04096_04352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04096 screenExample100000Boundary04352 screenExample100000Rows04096_04352 :=
  screenExample100000Block04096_04224.append screenExample100000Block04224_04352

end V8.RealModel.ScreenGrid
