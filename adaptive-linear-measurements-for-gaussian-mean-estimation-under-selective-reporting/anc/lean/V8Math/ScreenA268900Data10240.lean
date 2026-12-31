import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows10240_10272 : List CellEndpoint := [
  ⟨3535293,3817537⟩,
  ⟨3535240,3817489⟩,
  ⟨3535188,3817441⟩,
  ⟨3535135,3817393⟩,
  ⟨3535083,3817345⟩,
  ⟨3535030,3817296⟩,
  ⟨3534978,3817248⟩,
  ⟨3534925,3817200⟩,
  ⟨3534873,3817152⟩,
  ⟨3534820,3817104⟩,
  ⟨3534768,3817055⟩,
  ⟨3534715,3817007⟩,
  ⟨3534663,3816959⟩,
  ⟨3534611,3816911⟩,
  ⟨3534558,3816863⟩,
  ⟨3534506,3816815⟩,
  ⟨3534453,3816767⟩,
  ⟨3534401,3816718⟩,
  ⟨3534348,3816670⟩,
  ⟨3534296,3816622⟩,
  ⟨3534244,3816574⟩,
  ⟨3534191,3816526⟩,
  ⟨3534139,3816478⟩,
  ⟨3534086,3816430⟩,
  ⟨3534034,3816382⟩,
  ⟨3533982,3816334⟩,
  ⟨3533929,3816285⟩,
  ⟨3533877,3816237⟩,
  ⟨3533824,3816189⟩,
  ⟨3533772,3816141⟩,
  ⟨3533720,3816093⟩,
  ⟨3533667,3816045⟩
]

theorem screenA268900Block10240_10272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10240 screenA268900Boundary10272 screenA268900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10240 screenA268900Rows10240_10272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10272_10304 : List CellEndpoint := [
  ⟨3533615,3815997⟩,
  ⟨3533563,3815949⟩,
  ⟨3533510,3815901⟩,
  ⟨3533458,3815853⟩,
  ⟨3533406,3815805⟩,
  ⟨3533353,3815757⟩,
  ⟨3533301,3815709⟩,
  ⟨3533249,3815661⟩,
  ⟨3533196,3815613⟩,
  ⟨3533144,3815565⟩,
  ⟨3533092,3815516⟩,
  ⟨3533039,3815468⟩,
  ⟨3532987,3815420⟩,
  ⟨3532935,3815372⟩,
  ⟨3532882,3815324⟩,
  ⟨3532830,3815276⟩,
  ⟨3532778,3815228⟩,
  ⟨3532725,3815180⟩,
  ⟨3532673,3815132⟩,
  ⟨3532621,3815084⟩,
  ⟨3532569,3815036⟩,
  ⟨3532516,3814988⟩,
  ⟨3532464,3814940⟩,
  ⟨3532412,3814892⟩,
  ⟨3532360,3814844⟩,
  ⟨3532307,3814797⟩,
  ⟨3532255,3814749⟩,
  ⟨3532203,3814701⟩,
  ⟨3532151,3814653⟩,
  ⟨3532098,3814605⟩,
  ⟨3532046,3814557⟩,
  ⟨3531994,3814509⟩
]

theorem screenA268900Block10272_10304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10272 screenA268900Boundary10304 screenA268900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10272 screenA268900Rows10272_10304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10304_10336 : List CellEndpoint := [
  ⟨3531942,3814461⟩,
  ⟨3531889,3814413⟩,
  ⟨3531837,3814365⟩,
  ⟨3531785,3814317⟩,
  ⟨3531733,3814269⟩,
  ⟨3531680,3814221⟩,
  ⟨3531628,3814173⟩,
  ⟨3531576,3814125⟩,
  ⟨3531524,3814077⟩,
  ⟨3531472,3814030⟩,
  ⟨3531419,3813982⟩,
  ⟨3531367,3813934⟩,
  ⟨3531315,3813886⟩,
  ⟨3531263,3813838⟩,
  ⟨3531211,3813790⟩,
  ⟨3531158,3813742⟩,
  ⟨3531106,3813694⟩,
  ⟨3531054,3813647⟩,
  ⟨3531002,3813599⟩,
  ⟨3530950,3813551⟩,
  ⟨3530898,3813503⟩,
  ⟨3530845,3813455⟩,
  ⟨3530793,3813407⟩,
  ⟨3530741,3813359⟩,
  ⟨3530689,3813312⟩,
  ⟨3530637,3813264⟩,
  ⟨3530585,3813216⟩,
  ⟨3530533,3813168⟩,
  ⟨3530481,3813120⟩,
  ⟨3530428,3813072⟩,
  ⟨3530376,3813025⟩,
  ⟨3530324,3812977⟩
]

theorem screenA268900Block10304_10336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10304 screenA268900Boundary10336 screenA268900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10304 screenA268900Rows10304_10336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10336_10368 : List CellEndpoint := [
  ⟨3530272,3812929⟩,
  ⟨3530220,3812881⟩,
  ⟨3530168,3812833⟩,
  ⟨3530116,3812786⟩,
  ⟨3530064,3812738⟩,
  ⟨3530012,3812690⟩,
  ⟨3529959,3812642⟩,
  ⟨3529907,3812594⟩,
  ⟨3529855,3812547⟩,
  ⟨3529803,3812499⟩,
  ⟨3529751,3812451⟩,
  ⟨3529699,3812403⟩,
  ⟨3529647,3812356⟩,
  ⟨3529595,3812308⟩,
  ⟨3529543,3812260⟩,
  ⟨3529491,3812212⟩,
  ⟨3529439,3812165⟩,
  ⟨3529387,3812117⟩,
  ⟨3529335,3812069⟩,
  ⟨3529283,3812021⟩,
  ⟨3529231,3811974⟩,
  ⟨3529179,3811926⟩,
  ⟨3529127,3811878⟩,
  ⟨3529075,3811831⟩,
  ⟨3529023,3811783⟩,
  ⟨3528971,3811735⟩,
  ⟨3528919,3811687⟩,
  ⟨3528867,3811640⟩,
  ⟨3528815,3811592⟩,
  ⟨3528763,3811544⟩,
  ⟨3528711,3811497⟩,
  ⟨3528659,3811449⟩
]

theorem screenA268900Block10336_10368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10336 screenA268900Boundary10368 screenA268900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10336 screenA268900Rows10336_10368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10368_10400 : List CellEndpoint := [
  ⟨3528607,3811401⟩,
  ⟨3528555,3811354⟩,
  ⟨3528503,3811306⟩,
  ⟨3528451,3811258⟩,
  ⟨3528399,3811211⟩,
  ⟨3528347,3811163⟩,
  ⟨3528295,3811115⟩,
  ⟨3528243,3811068⟩,
  ⟨3528191,3811020⟩,
  ⟨3528139,3810972⟩,
  ⟨3528087,3810925⟩,
  ⟨3528035,3810877⟩,
  ⟨3527983,3810829⟩,
  ⟨3527931,3810782⟩,
  ⟨3527879,3810734⟩,
  ⟨3527827,3810687⟩,
  ⟨3527776,3810639⟩,
  ⟨3527724,3810591⟩,
  ⟨3527672,3810544⟩,
  ⟨3527620,3810496⟩,
  ⟨3527568,3810449⟩,
  ⟨3527516,3810401⟩,
  ⟨3527464,3810353⟩,
  ⟨3527412,3810306⟩,
  ⟨3527360,3810258⟩,
  ⟨3527309,3810211⟩,
  ⟨3527257,3810163⟩,
  ⟨3527205,3810116⟩,
  ⟨3527153,3810068⟩,
  ⟨3527101,3810020⟩,
  ⟨3527049,3809973⟩,
  ⟨3526997,3809925⟩
]

theorem screenA268900Block10368_10400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10368 screenA268900Boundary10400 screenA268900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10368 screenA268900Rows10368_10400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10400_10432 : List CellEndpoint := [
  ⟨3526945,3809878⟩,
  ⟨3526894,3809830⟩,
  ⟨3526842,3809783⟩,
  ⟨3526790,3809735⟩,
  ⟨3526738,3809688⟩,
  ⟨3526686,3809640⟩,
  ⟨3526634,3809593⟩,
  ⟨3526583,3809545⟩,
  ⟨3526531,3809498⟩,
  ⟨3526479,3809450⟩,
  ⟨3526427,3809402⟩,
  ⟨3526375,3809355⟩,
  ⟨3526324,3809307⟩,
  ⟨3526272,3809260⟩,
  ⟨3526220,3809213⟩,
  ⟨3526168,3809165⟩,
  ⟨3526116,3809118⟩,
  ⟨3526065,3809070⟩,
  ⟨3526013,3809023⟩,
  ⟨3525961,3808975⟩,
  ⟨3525909,3808928⟩,
  ⟨3525858,3808880⟩,
  ⟨3525806,3808833⟩,
  ⟨3525754,3808785⟩,
  ⟨3525702,3808738⟩,
  ⟨3525651,3808690⟩,
  ⟨3525599,3808643⟩,
  ⟨3525547,3808595⟩,
  ⟨3525495,3808548⟩,
  ⟨3525444,3808501⟩,
  ⟨3525392,3808453⟩,
  ⟨3525340,3808406⟩
]

theorem screenA268900Block10400_10432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10400 screenA268900Boundary10432 screenA268900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10400 screenA268900Rows10400_10432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10432_10464 : List CellEndpoint := [
  ⟨3525288,3808358⟩,
  ⟨3525237,3808311⟩,
  ⟨3525185,3808264⟩,
  ⟨3525133,3808216⟩,
  ⟨3525082,3808169⟩,
  ⟨3525030,3808121⟩,
  ⟨3524978,3808074⟩,
  ⟨3524927,3808027⟩,
  ⟨3524875,3807979⟩,
  ⟨3524823,3807932⟩,
  ⟨3524771,3807884⟩,
  ⟨3524720,3807837⟩,
  ⟨3524668,3807790⟩,
  ⟨3524616,3807742⟩,
  ⟨3524565,3807695⟩,
  ⟨3524513,3807648⟩,
  ⟨3524461,3807600⟩,
  ⟨3524410,3807553⟩,
  ⟨3524358,3807505⟩,
  ⟨3524306,3807458⟩,
  ⟨3524255,3807411⟩,
  ⟨3524203,3807363⟩,
  ⟨3524152,3807316⟩,
  ⟨3524100,3807269⟩,
  ⟨3524048,3807222⟩,
  ⟨3523997,3807174⟩,
  ⟨3523945,3807127⟩,
  ⟨3523893,3807080⟩,
  ⟨3523842,3807032⟩,
  ⟨3523790,3806985⟩,
  ⟨3523739,3806938⟩,
  ⟨3523687,3806890⟩
]

theorem screenA268900Block10432_10464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10432 screenA268900Boundary10464 screenA268900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10432 screenA268900Rows10432_10464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10464_10496 : List CellEndpoint := [
  ⟨3523635,3806843⟩,
  ⟨3523584,3806796⟩,
  ⟨3523532,3806748⟩,
  ⟨3523481,3806701⟩,
  ⟨3523429,3806654⟩,
  ⟨3523378,3806607⟩,
  ⟨3523326,3806559⟩,
  ⟨3523274,3806512⟩,
  ⟨3523223,3806465⟩,
  ⟨3523171,3806418⟩,
  ⟨3523120,3806370⟩,
  ⟨3523068,3806323⟩,
  ⟨3523017,3806276⟩,
  ⟨3522965,3806229⟩,
  ⟨3522913,3806181⟩,
  ⟨3522862,3806134⟩,
  ⟨3522810,3806087⟩,
  ⟨3522759,3806040⟩,
  ⟨3522707,3805993⟩,
  ⟨3522656,3805945⟩,
  ⟨3522604,3805898⟩,
  ⟨3522553,3805851⟩,
  ⟨3522501,3805804⟩,
  ⟨3522450,3805756⟩,
  ⟨3522398,3805709⟩,
  ⟨3522347,3805662⟩,
  ⟨3522295,3805615⟩,
  ⟨3522244,3805568⟩,
  ⟨3522192,3805521⟩,
  ⟨3522141,3805473⟩,
  ⟨3522089,3805426⟩,
  ⟨3522038,3805379⟩
]

theorem screenA268900Block10464_10496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10464 screenA268900Boundary10496 screenA268900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10464 screenA268900Rows10464_10496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10240_10304 : List CellEndpoint := screenA268900Rows10240_10272++screenA268900Rows10272_10304
theorem screenA268900Block10240_10304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10240 screenA268900Boundary10304 screenA268900Rows10240_10304 :=
  screenA268900Block10240_10272.append screenA268900Block10272_10304

def screenA268900Rows10304_10368 : List CellEndpoint := screenA268900Rows10304_10336++screenA268900Rows10336_10368
theorem screenA268900Block10304_10368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10304 screenA268900Boundary10368 screenA268900Rows10304_10368 :=
  screenA268900Block10304_10336.append screenA268900Block10336_10368

def screenA268900Rows10240_10368 : List CellEndpoint := screenA268900Rows10240_10304++screenA268900Rows10304_10368
theorem screenA268900Block10240_10368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10240 screenA268900Boundary10368 screenA268900Rows10240_10368 :=
  screenA268900Block10240_10304.append screenA268900Block10304_10368

def screenA268900Rows10368_10432 : List CellEndpoint := screenA268900Rows10368_10400++screenA268900Rows10400_10432
theorem screenA268900Block10368_10432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10368 screenA268900Boundary10432 screenA268900Rows10368_10432 :=
  screenA268900Block10368_10400.append screenA268900Block10400_10432

def screenA268900Rows10432_10496 : List CellEndpoint := screenA268900Rows10432_10464++screenA268900Rows10464_10496
theorem screenA268900Block10432_10496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10432 screenA268900Boundary10496 screenA268900Rows10432_10496 :=
  screenA268900Block10432_10464.append screenA268900Block10464_10496

def screenA268900Rows10368_10496 : List CellEndpoint := screenA268900Rows10368_10432++screenA268900Rows10432_10496
theorem screenA268900Block10368_10496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10368 screenA268900Boundary10496 screenA268900Rows10368_10496 :=
  screenA268900Block10368_10432.append screenA268900Block10432_10496

def screenA268900Rows10240_10496 : List CellEndpoint := screenA268900Rows10240_10368++screenA268900Rows10368_10496
theorem screenA268900Block10240_10496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10240 screenA268900Boundary10496 screenA268900Rows10240_10496 :=
  screenA268900Block10240_10368.append screenA268900Block10368_10496

end V8.RealModel.ScreenGrid
