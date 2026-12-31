import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows09984_10016 : List CellEndpoint := [
  ⟨3261927,3565165⟩,
  ⟨3261868,3565113⟩,
  ⟨3261810,3565060⟩,
  ⟨3261752,3565008⟩,
  ⟨3261693,3564955⟩,
  ⟨3261635,3564903⟩,
  ⟨3261577,3564850⟩,
  ⟨3261518,3564798⟩,
  ⟨3261460,3564745⟩,
  ⟨3261402,3564693⟩,
  ⟨3261343,3564640⟩,
  ⟨3261285,3564588⟩,
  ⟨3261227,3564535⟩,
  ⟨3261168,3564483⟩,
  ⟨3261110,3564430⟩,
  ⟨3261052,3564378⟩,
  ⟨3260994,3564325⟩,
  ⟨3260935,3564273⟩,
  ⟨3260877,3564220⟩,
  ⟨3260819,3564168⟩,
  ⟨3260761,3564116⟩,
  ⟨3260702,3564063⟩,
  ⟨3260644,3564011⟩,
  ⟨3260586,3563958⟩,
  ⟨3260528,3563906⟩,
  ⟨3260469,3563853⟩,
  ⟨3260411,3563801⟩,
  ⟨3260353,3563748⟩,
  ⟨3260295,3563696⟩,
  ⟨3260236,3563644⟩,
  ⟨3260178,3563591⟩,
  ⟨3260120,3563539⟩
]

theorem screenExample100000Block09984_10016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09984 screenExample100000Boundary10016 screenExample100000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9984 screenExample100000Rows09984_10016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10016_10048 : List CellEndpoint := [
  ⟨3260062,3563486⟩,
  ⟨3260003,3563434⟩,
  ⟨3259945,3563382⟩,
  ⟨3259887,3563329⟩,
  ⟨3259829,3563277⟩,
  ⟨3259771,3563225⟩,
  ⟨3259712,3563172⟩,
  ⟨3259654,3563120⟩,
  ⟨3259596,3563067⟩,
  ⟨3259538,3563015⟩,
  ⟨3259480,3562963⟩,
  ⟨3259422,3562910⟩,
  ⟨3259363,3562858⟩,
  ⟨3259305,3562806⟩,
  ⟨3259247,3562753⟩,
  ⟨3259189,3562701⟩,
  ⟨3259131,3562649⟩,
  ⟨3259073,3562596⟩,
  ⟨3259015,3562544⟩,
  ⟨3258956,3562492⟩,
  ⟨3258898,3562440⟩,
  ⟨3258840,3562387⟩,
  ⟨3258782,3562335⟩,
  ⟨3258724,3562283⟩,
  ⟨3258666,3562230⟩,
  ⟨3258608,3562178⟩,
  ⟨3258550,3562126⟩,
  ⟨3258491,3562074⟩,
  ⟨3258433,3562021⟩,
  ⟨3258375,3561969⟩,
  ⟨3258317,3561917⟩,
  ⟨3258259,3561865⟩
]

theorem screenExample100000Block10016_10048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10016 screenExample100000Boundary10048 screenExample100000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10016 screenExample100000Rows10016_10048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10048_10080 : List CellEndpoint := [
  ⟨3258201,3561812⟩,
  ⟨3258143,3561760⟩,
  ⟨3258085,3561708⟩,
  ⟨3258027,3561656⟩,
  ⟨3257969,3561603⟩,
  ⟨3257911,3561551⟩,
  ⟨3257853,3561499⟩,
  ⟨3257795,3561447⟩,
  ⟨3257737,3561394⟩,
  ⟨3257678,3561342⟩,
  ⟨3257620,3561290⟩,
  ⟨3257562,3561238⟩,
  ⟨3257504,3561186⟩,
  ⟨3257446,3561133⟩,
  ⟨3257388,3561081⟩,
  ⟨3257330,3561029⟩,
  ⟨3257272,3560977⟩,
  ⟨3257214,3560925⟩,
  ⟨3257156,3560873⟩,
  ⟨3257098,3560820⟩,
  ⟨3257040,3560768⟩,
  ⟨3256982,3560716⟩,
  ⟨3256924,3560664⟩,
  ⟨3256866,3560612⟩,
  ⟨3256809,3560560⟩,
  ⟨3256751,3560508⟩,
  ⟨3256693,3560455⟩,
  ⟨3256635,3560403⟩,
  ⟨3256577,3560351⟩,
  ⟨3256519,3560299⟩,
  ⟨3256461,3560247⟩,
  ⟨3256403,3560195⟩
]

theorem screenExample100000Block10048_10080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10048 screenExample100000Boundary10080 screenExample100000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10048 screenExample100000Rows10048_10080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10080_10112 : List CellEndpoint := [
  ⟨3256345,3560143⟩,
  ⟨3256287,3560091⟩,
  ⟨3256229,3560039⟩,
  ⟨3256171,3559986⟩,
  ⟨3256113,3559934⟩,
  ⟨3256055,3559882⟩,
  ⟨3255997,3559830⟩,
  ⟨3255940,3559778⟩,
  ⟨3255882,3559726⟩,
  ⟨3255824,3559674⟩,
  ⟨3255766,3559622⟩,
  ⟨3255708,3559570⟩,
  ⟨3255650,3559518⟩,
  ⟨3255592,3559466⟩,
  ⟨3255534,3559414⟩,
  ⟨3255477,3559362⟩,
  ⟨3255419,3559310⟩,
  ⟨3255361,3559258⟩,
  ⟨3255303,3559206⟩,
  ⟨3255245,3559154⟩,
  ⟨3255187,3559102⟩,
  ⟨3255129,3559050⟩,
  ⟨3255072,3558998⟩,
  ⟨3255014,3558946⟩,
  ⟨3254956,3558894⟩,
  ⟨3254898,3558842⟩,
  ⟨3254840,3558790⟩,
  ⟨3254783,3558738⟩,
  ⟨3254725,3558686⟩,
  ⟨3254667,3558634⟩,
  ⟨3254609,3558582⟩,
  ⟨3254551,3558530⟩
]

theorem screenExample100000Block10080_10112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10080 screenExample100000Boundary10112 screenExample100000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10080 screenExample100000Rows10080_10112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10112_10144 : List CellEndpoint := [
  ⟨3254494,3558478⟩,
  ⟨3254436,3558426⟩,
  ⟨3254378,3558374⟩,
  ⟨3254320,3558322⟩,
  ⟨3254262,3558270⟩,
  ⟨3254205,3558218⟩,
  ⟨3254147,3558166⟩,
  ⟨3254089,3558114⟩,
  ⟨3254031,3558062⟩,
  ⟨3253974,3558010⟩,
  ⟨3253916,3557958⟩,
  ⟨3253858,3557906⟩,
  ⟨3253800,3557855⟩,
  ⟨3253743,3557803⟩,
  ⟨3253685,3557751⟩,
  ⟨3253627,3557699⟩,
  ⟨3253570,3557647⟩,
  ⟨3253512,3557595⟩,
  ⟨3253454,3557543⟩,
  ⟨3253396,3557491⟩,
  ⟨3253339,3557439⟩,
  ⟨3253281,3557388⟩,
  ⟨3253223,3557336⟩,
  ⟨3253166,3557284⟩,
  ⟨3253108,3557232⟩,
  ⟨3253050,3557180⟩,
  ⟨3252993,3557128⟩,
  ⟨3252935,3557076⟩,
  ⟨3252877,3557025⟩,
  ⟨3252820,3556973⟩,
  ⟨3252762,3556921⟩,
  ⟨3252704,3556869⟩
]

theorem screenExample100000Block10112_10144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10112 screenExample100000Boundary10144 screenExample100000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10112 screenExample100000Rows10112_10144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10144_10176 : List CellEndpoint := [
  ⟨3252647,3556817⟩,
  ⟨3252589,3556766⟩,
  ⟨3252531,3556714⟩,
  ⟨3252474,3556662⟩,
  ⟨3252416,3556610⟩,
  ⟨3252358,3556558⟩,
  ⟨3252301,3556507⟩,
  ⟨3252243,3556455⟩,
  ⟨3252185,3556403⟩,
  ⟨3252128,3556351⟩,
  ⟨3252070,3556299⟩,
  ⟨3252013,3556248⟩,
  ⟨3251955,3556196⟩,
  ⟨3251897,3556144⟩,
  ⟨3251840,3556092⟩,
  ⟨3251782,3556041⟩,
  ⟨3251725,3555989⟩,
  ⟨3251667,3555937⟩,
  ⟨3251609,3555885⟩,
  ⟨3251552,3555834⟩,
  ⟨3251494,3555782⟩,
  ⟨3251437,3555730⟩,
  ⟨3251379,3555678⟩,
  ⟨3251322,3555627⟩,
  ⟨3251264,3555575⟩,
  ⟨3251207,3555523⟩,
  ⟨3251149,3555472⟩,
  ⟨3251092,3555420⟩,
  ⟨3251034,3555368⟩,
  ⟨3250976,3555317⟩,
  ⟨3250919,3555265⟩,
  ⟨3250861,3555213⟩
]

theorem screenExample100000Block10144_10176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10144 screenExample100000Boundary10176 screenExample100000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10144 screenExample100000Rows10144_10176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10176_10208 : List CellEndpoint := [
  ⟨3250804,3555161⟩,
  ⟨3250746,3555110⟩,
  ⟨3250689,3555058⟩,
  ⟨3250631,3555006⟩,
  ⟨3250574,3554955⟩,
  ⟨3250516,3554903⟩,
  ⟨3250459,3554852⟩,
  ⟨3250401,3554800⟩,
  ⟨3250344,3554748⟩,
  ⟨3250286,3554697⟩,
  ⟨3250229,3554645⟩,
  ⟨3250171,3554593⟩,
  ⟨3250114,3554542⟩,
  ⟨3250057,3554490⟩,
  ⟨3249999,3554438⟩,
  ⟨3249942,3554387⟩,
  ⟨3249884,3554335⟩,
  ⟨3249827,3554284⟩,
  ⟨3249769,3554232⟩,
  ⟨3249712,3554180⟩,
  ⟨3249654,3554129⟩,
  ⟨3249597,3554077⟩,
  ⟨3249540,3554026⟩,
  ⟨3249482,3553974⟩,
  ⟨3249425,3553923⟩,
  ⟨3249367,3553871⟩,
  ⟨3249310,3553819⟩,
  ⟨3249253,3553768⟩,
  ⟨3249195,3553716⟩,
  ⟨3249138,3553665⟩,
  ⟨3249080,3553613⟩,
  ⟨3249023,3553562⟩
]

theorem screenExample100000Block10176_10208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10176 screenExample100000Boundary10208 screenExample100000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10176 screenExample100000Rows10176_10208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10208_10240 : List CellEndpoint := [
  ⟨3248966,3553510⟩,
  ⟨3248908,3553459⟩,
  ⟨3248851,3553407⟩,
  ⟨3248794,3553356⟩,
  ⟨3248736,3553304⟩,
  ⟨3248679,3553253⟩,
  ⟨3248621,3553201⟩,
  ⟨3248564,3553150⟩,
  ⟨3248507,3553098⟩,
  ⟨3248449,3553047⟩,
  ⟨3248392,3552995⟩,
  ⟨3248335,3552944⟩,
  ⟨3248278,3552892⟩,
  ⟨3248220,3552841⟩,
  ⟨3248163,3552789⟩,
  ⟨3248106,3552738⟩,
  ⟨3248048,3552686⟩,
  ⟨3247991,3552635⟩,
  ⟨3247934,3552583⟩,
  ⟨3247876,3552532⟩,
  ⟨3247819,3552480⟩,
  ⟨3247762,3552429⟩,
  ⟨3247705,3552377⟩,
  ⟨3247647,3552326⟩,
  ⟨3247590,3552275⟩,
  ⟨3247533,3552223⟩,
  ⟨3247475,3552172⟩,
  ⟨3247418,3552120⟩,
  ⟨3247361,3552069⟩,
  ⟨3247304,3552018⟩,
  ⟨3247246,3551966⟩,
  ⟨3247189,3551915⟩
]

theorem screenExample100000Block10208_10240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10208 screenExample100000Boundary10240 screenExample100000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10208 screenExample100000Rows10208_10240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09984_10048 : List CellEndpoint := screenExample100000Rows09984_10016++screenExample100000Rows10016_10048
theorem screenExample100000Block09984_10048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09984 screenExample100000Boundary10048 screenExample100000Rows09984_10048 :=
  screenExample100000Block09984_10016.append screenExample100000Block10016_10048

def screenExample100000Rows10048_10112 : List CellEndpoint := screenExample100000Rows10048_10080++screenExample100000Rows10080_10112
theorem screenExample100000Block10048_10112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10048 screenExample100000Boundary10112 screenExample100000Rows10048_10112 :=
  screenExample100000Block10048_10080.append screenExample100000Block10080_10112

def screenExample100000Rows09984_10112 : List CellEndpoint := screenExample100000Rows09984_10048++screenExample100000Rows10048_10112
theorem screenExample100000Block09984_10112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09984 screenExample100000Boundary10112 screenExample100000Rows09984_10112 :=
  screenExample100000Block09984_10048.append screenExample100000Block10048_10112

def screenExample100000Rows10112_10176 : List CellEndpoint := screenExample100000Rows10112_10144++screenExample100000Rows10144_10176
theorem screenExample100000Block10112_10176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10112 screenExample100000Boundary10176 screenExample100000Rows10112_10176 :=
  screenExample100000Block10112_10144.append screenExample100000Block10144_10176

def screenExample100000Rows10176_10240 : List CellEndpoint := screenExample100000Rows10176_10208++screenExample100000Rows10208_10240
theorem screenExample100000Block10176_10240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10176 screenExample100000Boundary10240 screenExample100000Rows10176_10240 :=
  screenExample100000Block10176_10208.append screenExample100000Block10208_10240

def screenExample100000Rows10112_10240 : List CellEndpoint := screenExample100000Rows10112_10176++screenExample100000Rows10176_10240
theorem screenExample100000Block10112_10240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10112 screenExample100000Boundary10240 screenExample100000Rows10112_10240 :=
  screenExample100000Block10112_10176.append screenExample100000Block10176_10240

def screenExample100000Rows09984_10240 : List CellEndpoint := screenExample100000Rows09984_10112++screenExample100000Rows10112_10240
theorem screenExample100000Block09984_10240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09984 screenExample100000Boundary10240 screenExample100000Rows09984_10240 :=
  screenExample100000Block09984_10112.append screenExample100000Block10112_10240

end V8.RealModel.ScreenGrid
