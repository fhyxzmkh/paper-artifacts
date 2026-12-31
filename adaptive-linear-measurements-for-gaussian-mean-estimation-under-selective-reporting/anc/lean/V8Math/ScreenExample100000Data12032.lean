import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows12032_12064 : List CellEndpoint := [
  ⟨3150686,3466079⟩,
  ⟨3150635,3466034⟩,
  ⟨3150585,3465990⟩,
  ⟨3150534,3465945⟩,
  ⟨3150483,3465900⟩,
  ⟨3150432,3465856⟩,
  ⟨3150382,3465811⟩,
  ⟨3150331,3465766⟩,
  ⟨3150280,3465722⟩,
  ⟨3150229,3465677⟩,
  ⟨3150179,3465632⟩,
  ⟨3150128,3465588⟩,
  ⟨3150077,3465543⟩,
  ⟨3150027,3465498⟩,
  ⟨3149976,3465454⟩,
  ⟨3149925,3465409⟩,
  ⟨3149874,3465365⟩,
  ⟨3149824,3465320⟩,
  ⟨3149773,3465275⟩,
  ⟨3149722,3465231⟩,
  ⟨3149672,3465186⟩,
  ⟨3149621,3465141⟩,
  ⟨3149570,3465097⟩,
  ⟨3149520,3465052⟩,
  ⟨3149469,3465008⟩,
  ⟨3149418,3464963⟩,
  ⟨3149368,3464918⟩,
  ⟨3149317,3464874⟩,
  ⟨3149266,3464829⟩,
  ⟨3149216,3464784⟩,
  ⟨3149165,3464740⟩,
  ⟨3149114,3464695⟩
]

theorem screenExample100000Block12032_12064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12032 screenExample100000Boundary12064 screenExample100000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12032 screenExample100000Rows12032_12064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12064_12096 : List CellEndpoint := [
  ⟨3149064,3464651⟩,
  ⟨3149013,3464606⟩,
  ⟨3148962,3464562⟩,
  ⟨3148912,3464517⟩,
  ⟨3148861,3464472⟩,
  ⟨3148810,3464428⟩,
  ⟨3148760,3464383⟩,
  ⟨3148709,3464339⟩,
  ⟨3148659,3464294⟩,
  ⟨3148608,3464250⟩,
  ⟨3148557,3464205⟩,
  ⟨3148507,3464160⟩,
  ⟨3148456,3464116⟩,
  ⟨3148406,3464071⟩,
  ⟨3148355,3464027⟩,
  ⟨3148304,3463982⟩,
  ⟨3148254,3463938⟩,
  ⟨3148203,3463893⟩,
  ⟨3148153,3463849⟩,
  ⟨3148102,3463804⟩,
  ⟨3148051,3463760⟩,
  ⟨3148001,3463715⟩,
  ⟨3147950,3463671⟩,
  ⟨3147900,3463626⟩,
  ⟨3147849,3463582⟩,
  ⟨3147799,3463537⟩,
  ⟨3147748,3463492⟩,
  ⟨3147697,3463448⟩,
  ⟨3147647,3463403⟩,
  ⟨3147596,3463359⟩,
  ⟨3147546,3463314⟩,
  ⟨3147495,3463270⟩
]

theorem screenExample100000Block12064_12096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12064 screenExample100000Boundary12096 screenExample100000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12064 screenExample100000Rows12064_12096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12096_12128 : List CellEndpoint := [
  ⟨3147445,3463226⟩,
  ⟨3147394,3463181⟩,
  ⟨3147344,3463137⟩,
  ⟨3147293,3463092⟩,
  ⟨3147242,3463048⟩,
  ⟨3147192,3463003⟩,
  ⟨3147141,3462959⟩,
  ⟨3147091,3462914⟩,
  ⟨3147040,3462870⟩,
  ⟨3146990,3462825⟩,
  ⟨3146939,3462781⟩,
  ⟨3146889,3462736⟩,
  ⟨3146838,3462692⟩,
  ⟨3146788,3462647⟩,
  ⟨3146737,3462603⟩,
  ⟨3146687,3462559⟩,
  ⟨3146636,3462514⟩,
  ⟨3146586,3462470⟩,
  ⟨3146535,3462425⟩,
  ⟨3146485,3462381⟩,
  ⟨3146434,3462336⟩,
  ⟨3146384,3462292⟩,
  ⟨3146333,3462248⟩,
  ⟨3146283,3462203⟩,
  ⟨3146232,3462159⟩,
  ⟨3146182,3462114⟩,
  ⟨3146131,3462070⟩,
  ⟨3146081,3462026⟩,
  ⟨3146030,3461981⟩,
  ⟨3145980,3461937⟩,
  ⟨3145929,3461892⟩,
  ⟨3145879,3461848⟩
]

theorem screenExample100000Block12096_12128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12096 screenExample100000Boundary12128 screenExample100000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12096 screenExample100000Rows12096_12128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12128_12160 : List CellEndpoint := [
  ⟨3145829,3461804⟩,
  ⟨3145778,3461759⟩,
  ⟨3145728,3461715⟩,
  ⟨3145677,3461670⟩,
  ⟨3145627,3461626⟩,
  ⟨3145576,3461582⟩,
  ⟨3145526,3461537⟩,
  ⟨3145475,3461493⟩,
  ⟨3145425,3461449⟩,
  ⟨3145375,3461404⟩,
  ⟨3145324,3461360⟩,
  ⟨3145274,3461316⟩,
  ⟨3145223,3461271⟩,
  ⟨3145173,3461227⟩,
  ⟨3145122,3461182⟩,
  ⟨3145072,3461138⟩,
  ⟨3145022,3461094⟩,
  ⟨3144971,3461049⟩,
  ⟨3144921,3461005⟩,
  ⟨3144870,3460961⟩,
  ⟨3144820,3460916⟩,
  ⟨3144770,3460872⟩,
  ⟨3144719,3460828⟩,
  ⟨3144669,3460784⟩,
  ⟨3144619,3460739⟩,
  ⟨3144568,3460695⟩,
  ⟨3144518,3460651⟩,
  ⟨3144467,3460606⟩,
  ⟨3144417,3460562⟩,
  ⟨3144367,3460518⟩,
  ⟨3144316,3460473⟩,
  ⟨3144266,3460429⟩
]

theorem screenExample100000Block12128_12160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12128 screenExample100000Boundary12160 screenExample100000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12128 screenExample100000Rows12128_12160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12160_12192 : List CellEndpoint := [
  ⟨3144216,3460385⟩,
  ⟨3144165,3460341⟩,
  ⟨3144115,3460296⟩,
  ⟨3144065,3460252⟩,
  ⟨3144014,3460208⟩,
  ⟨3143964,3460163⟩,
  ⟨3143914,3460119⟩,
  ⟨3143863,3460075⟩,
  ⟨3143813,3460031⟩,
  ⟨3143763,3459986⟩,
  ⟨3143712,3459942⟩,
  ⟨3143662,3459898⟩,
  ⟨3143612,3459854⟩,
  ⟨3143561,3459809⟩,
  ⟨3143511,3459765⟩,
  ⟨3143461,3459721⟩,
  ⟨3143410,3459677⟩,
  ⟨3143360,3459632⟩,
  ⟨3143310,3459588⟩,
  ⟨3143259,3459544⟩,
  ⟨3143209,3459500⟩,
  ⟨3143159,3459456⟩,
  ⟨3143109,3459411⟩,
  ⟨3143058,3459367⟩,
  ⟨3143008,3459323⟩,
  ⟨3142958,3459279⟩,
  ⟨3142907,3459235⟩,
  ⟨3142857,3459190⟩,
  ⟨3142807,3459146⟩,
  ⟨3142757,3459102⟩,
  ⟨3142706,3459058⟩,
  ⟨3142656,3459014⟩
]

theorem screenExample100000Block12160_12192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12160 screenExample100000Boundary12192 screenExample100000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12160 screenExample100000Rows12160_12192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12192_12224 : List CellEndpoint := [
  ⟨3142606,3458969⟩,
  ⟨3142556,3458925⟩,
  ⟨3142505,3458881⟩,
  ⟨3142455,3458837⟩,
  ⟨3142405,3458793⟩,
  ⟨3142355,3458748⟩,
  ⟨3142304,3458704⟩,
  ⟨3142254,3458660⟩,
  ⟨3142204,3458616⟩,
  ⟨3142154,3458572⟩,
  ⟨3142103,3458528⟩,
  ⟨3142053,3458484⟩,
  ⟨3142003,3458439⟩,
  ⟨3141953,3458395⟩,
  ⟨3141903,3458351⟩,
  ⟨3141852,3458307⟩,
  ⟨3141802,3458263⟩,
  ⟨3141752,3458219⟩,
  ⟨3141702,3458175⟩,
  ⟨3141652,3458130⟩,
  ⟨3141601,3458086⟩,
  ⟨3141551,3458042⟩,
  ⟨3141501,3457998⟩,
  ⟨3141451,3457954⟩,
  ⟨3141401,3457910⟩,
  ⟨3141350,3457866⟩,
  ⟨3141300,3457822⟩,
  ⟨3141250,3457778⟩,
  ⟨3141200,3457733⟩,
  ⟨3141150,3457689⟩,
  ⟨3141100,3457645⟩,
  ⟨3141049,3457601⟩
]

theorem screenExample100000Block12192_12224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12192 screenExample100000Boundary12224 screenExample100000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12192 screenExample100000Rows12192_12224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12224_12256 : List CellEndpoint := [
  ⟨3140999,3457557⟩,
  ⟨3140949,3457513⟩,
  ⟨3140899,3457469⟩,
  ⟨3140849,3457425⟩,
  ⟨3140799,3457381⟩,
  ⟨3140748,3457337⟩,
  ⟨3140698,3457293⟩,
  ⟨3140648,3457249⟩,
  ⟨3140598,3457205⟩,
  ⟨3140548,3457160⟩,
  ⟨3140498,3457116⟩,
  ⟨3140448,3457072⟩,
  ⟨3140397,3457028⟩,
  ⟨3140347,3456984⟩,
  ⟨3140297,3456940⟩,
  ⟨3140247,3456896⟩,
  ⟨3140197,3456852⟩,
  ⟨3140147,3456808⟩,
  ⟨3140097,3456764⟩,
  ⟨3140047,3456720⟩,
  ⟨3139996,3456676⟩,
  ⟨3139946,3456632⟩,
  ⟨3139896,3456588⟩,
  ⟨3139846,3456544⟩,
  ⟨3139796,3456500⟩,
  ⟨3139746,3456456⟩,
  ⟨3139696,3456412⟩,
  ⟨3139646,3456368⟩,
  ⟨3139596,3456324⟩,
  ⟨3139546,3456280⟩,
  ⟨3139496,3456236⟩,
  ⟨3139445,3456192⟩
]

theorem screenExample100000Block12224_12256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12224 screenExample100000Boundary12256 screenExample100000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12224 screenExample100000Rows12224_12256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12256_12288 : List CellEndpoint := [
  ⟨3139395,3456148⟩,
  ⟨3139345,3456104⟩,
  ⟨3139295,3456060⟩,
  ⟨3139245,3456016⟩,
  ⟨3139195,3455972⟩,
  ⟨3139145,3455928⟩,
  ⟨3139095,3455884⟩,
  ⟨3139045,3455840⟩,
  ⟨3138995,3455796⟩,
  ⟨3138945,3455752⟩,
  ⟨3138895,3455708⟩,
  ⟨3138845,3455664⟩,
  ⟨3138795,3455620⟩,
  ⟨3138745,3455576⟩,
  ⟨3138695,3455533⟩,
  ⟨3138645,3455489⟩,
  ⟨3138595,3455445⟩,
  ⟨3138545,3455401⟩,
  ⟨3138495,3455357⟩,
  ⟨3138445,3455313⟩,
  ⟨3138395,3455269⟩,
  ⟨3138345,3455225⟩,
  ⟨3138295,3455181⟩,
  ⟨3138245,3455137⟩,
  ⟨3138195,3455093⟩,
  ⟨3138145,3455049⟩,
  ⟨3138095,3455005⟩,
  ⟨3138045,3454962⟩,
  ⟨3137995,3454918⟩,
  ⟨3137945,3454874⟩,
  ⟨3137895,3454830⟩,
  ⟨3137845,3454786⟩
]

theorem screenExample100000Block12256_12288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12256 screenExample100000Boundary12288 screenExample100000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12256 screenExample100000Rows12256_12288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12032_12096 : List CellEndpoint := screenExample100000Rows12032_12064++screenExample100000Rows12064_12096
theorem screenExample100000Block12032_12096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12032 screenExample100000Boundary12096 screenExample100000Rows12032_12096 :=
  screenExample100000Block12032_12064.append screenExample100000Block12064_12096

def screenExample100000Rows12096_12160 : List CellEndpoint := screenExample100000Rows12096_12128++screenExample100000Rows12128_12160
theorem screenExample100000Block12096_12160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12096 screenExample100000Boundary12160 screenExample100000Rows12096_12160 :=
  screenExample100000Block12096_12128.append screenExample100000Block12128_12160

def screenExample100000Rows12032_12160 : List CellEndpoint := screenExample100000Rows12032_12096++screenExample100000Rows12096_12160
theorem screenExample100000Block12032_12160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12032 screenExample100000Boundary12160 screenExample100000Rows12032_12160 :=
  screenExample100000Block12032_12096.append screenExample100000Block12096_12160

def screenExample100000Rows12160_12224 : List CellEndpoint := screenExample100000Rows12160_12192++screenExample100000Rows12192_12224
theorem screenExample100000Block12160_12224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12160 screenExample100000Boundary12224 screenExample100000Rows12160_12224 :=
  screenExample100000Block12160_12192.append screenExample100000Block12192_12224

def screenExample100000Rows12224_12288 : List CellEndpoint := screenExample100000Rows12224_12256++screenExample100000Rows12256_12288
theorem screenExample100000Block12224_12288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12224 screenExample100000Boundary12288 screenExample100000Rows12224_12288 :=
  screenExample100000Block12224_12256.append screenExample100000Block12256_12288

def screenExample100000Rows12160_12288 : List CellEndpoint := screenExample100000Rows12160_12224++screenExample100000Rows12224_12288
theorem screenExample100000Block12160_12288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12160 screenExample100000Boundary12288 screenExample100000Rows12160_12288 :=
  screenExample100000Block12160_12224.append screenExample100000Block12224_12288

def screenExample100000Rows12032_12288 : List CellEndpoint := screenExample100000Rows12032_12160++screenExample100000Rows12160_12288
theorem screenExample100000Block12032_12288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12032 screenExample100000Boundary12288 screenExample100000Rows12032_12288 :=
  screenExample100000Block12032_12160.append screenExample100000Block12160_12288

end V8.RealModel.ScreenGrid
