import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows11264_11296 : List CellEndpoint := [
  ⟨3190611,3501388⟩,
  ⟨3190558,3501341⟩,
  ⟨3190504,3501293⟩,
  ⟨3190451,3501246⟩,
  ⟨3190398,3501199⟩,
  ⟨3190344,3501152⟩,
  ⟨3190291,3501104⟩,
  ⟨3190238,3501057⟩,
  ⟨3190185,3501010⟩,
  ⟨3190131,3500962⟩,
  ⟨3190078,3500915⟩,
  ⟨3190025,3500868⟩,
  ⟨3189972,3500821⟩,
  ⟨3189918,3500773⟩,
  ⟨3189865,3500726⟩,
  ⟨3189812,3500679⟩,
  ⟨3189759,3500631⟩,
  ⟨3189706,3500584⟩,
  ⟨3189652,3500537⟩,
  ⟨3189599,3500490⟩,
  ⟨3189546,3500443⟩,
  ⟨3189493,3500395⟩,
  ⟨3189439,3500348⟩,
  ⟨3189386,3500301⟩,
  ⟨3189333,3500254⟩,
  ⟨3189280,3500206⟩,
  ⟨3189227,3500159⟩,
  ⟨3189173,3500112⟩,
  ⟨3189120,3500065⟩,
  ⟨3189067,3500017⟩,
  ⟨3189014,3499970⟩,
  ⟨3188961,3499923⟩
]

theorem screenExample100000Block11264_11296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11264 screenExample100000Boundary11296 screenExample100000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11264 screenExample100000Rows11264_11296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11296_11328 : List CellEndpoint := [
  ⟨3188908,3499876⟩,
  ⟨3188854,3499829⟩,
  ⟨3188801,3499781⟩,
  ⟨3188748,3499734⟩,
  ⟨3188695,3499687⟩,
  ⟨3188642,3499640⟩,
  ⟨3188589,3499593⟩,
  ⟨3188535,3499546⟩,
  ⟨3188482,3499498⟩,
  ⟨3188429,3499451⟩,
  ⟨3188376,3499404⟩,
  ⟨3188323,3499357⟩,
  ⟨3188270,3499310⟩,
  ⟨3188217,3499263⟩,
  ⟨3188164,3499215⟩,
  ⟨3188110,3499168⟩,
  ⟨3188057,3499121⟩,
  ⟨3188004,3499074⟩,
  ⟨3187951,3499027⟩,
  ⟨3187898,3498980⟩,
  ⟨3187845,3498933⟩,
  ⟨3187792,3498885⟩,
  ⟨3187739,3498838⟩,
  ⟨3187686,3498791⟩,
  ⟨3187633,3498744⟩,
  ⟨3187580,3498697⟩,
  ⟨3187526,3498650⟩,
  ⟨3187473,3498603⟩,
  ⟨3187420,3498556⟩,
  ⟨3187367,3498509⟩,
  ⟨3187314,3498462⟩,
  ⟨3187261,3498414⟩
]

theorem screenExample100000Block11296_11328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11296 screenExample100000Boundary11328 screenExample100000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11296 screenExample100000Rows11296_11328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11328_11360 : List CellEndpoint := [
  ⟨3187208,3498367⟩,
  ⟨3187155,3498320⟩,
  ⟨3187102,3498273⟩,
  ⟨3187049,3498226⟩,
  ⟨3186996,3498179⟩,
  ⟨3186943,3498132⟩,
  ⟨3186890,3498085⟩,
  ⟨3186837,3498038⟩,
  ⟨3186784,3497991⟩,
  ⟨3186731,3497944⟩,
  ⟨3186678,3497897⟩,
  ⟨3186625,3497850⟩,
  ⟨3186572,3497803⟩,
  ⟨3186519,3497756⟩,
  ⟨3186466,3497709⟩,
  ⟨3186413,3497662⟩,
  ⟨3186360,3497615⟩,
  ⟨3186307,3497567⟩,
  ⟨3186254,3497520⟩,
  ⟨3186201,3497473⟩,
  ⟨3186148,3497426⟩,
  ⟨3186095,3497379⟩,
  ⟨3186042,3497332⟩,
  ⟨3185989,3497285⟩,
  ⟨3185936,3497238⟩,
  ⟨3185883,3497191⟩,
  ⟨3185830,3497144⟩,
  ⟨3185777,3497097⟩,
  ⟨3185724,3497050⟩,
  ⟨3185671,3497003⟩,
  ⟨3185618,3496956⟩,
  ⟨3185565,3496910⟩
]

theorem screenExample100000Block11328_11360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11328 screenExample100000Boundary11360 screenExample100000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11328 screenExample100000Rows11328_11360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11360_11392 : List CellEndpoint := [
  ⟨3185512,3496863⟩,
  ⟨3185459,3496816⟩,
  ⟨3185406,3496769⟩,
  ⟨3185353,3496722⟩,
  ⟨3185300,3496675⟩,
  ⟨3185248,3496628⟩,
  ⟨3185195,3496581⟩,
  ⟨3185142,3496534⟩,
  ⟨3185089,3496487⟩,
  ⟨3185036,3496440⟩,
  ⟨3184983,3496393⟩,
  ⟨3184930,3496346⟩,
  ⟨3184877,3496299⟩,
  ⟨3184824,3496252⟩,
  ⟨3184771,3496205⟩,
  ⟨3184718,3496158⟩,
  ⟨3184666,3496112⟩,
  ⟨3184613,3496065⟩,
  ⟨3184560,3496018⟩,
  ⟨3184507,3495971⟩,
  ⟨3184454,3495924⟩,
  ⟨3184401,3495877⟩,
  ⟨3184348,3495830⟩,
  ⟨3184295,3495783⟩,
  ⟨3184243,3495736⟩,
  ⟨3184190,3495689⟩,
  ⟨3184137,3495643⟩,
  ⟨3184084,3495596⟩,
  ⟨3184031,3495549⟩,
  ⟨3183978,3495502⟩,
  ⟨3183925,3495455⟩,
  ⟨3183873,3495408⟩
]

theorem screenExample100000Block11360_11392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11360 screenExample100000Boundary11392 screenExample100000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11360 screenExample100000Rows11360_11392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11392_11424 : List CellEndpoint := [
  ⟨3183820,3495361⟩,
  ⟨3183767,3495315⟩,
  ⟨3183714,3495268⟩,
  ⟨3183661,3495221⟩,
  ⟨3183608,3495174⟩,
  ⟨3183556,3495127⟩,
  ⟨3183503,3495080⟩,
  ⟨3183450,3495034⟩,
  ⟨3183397,3494987⟩,
  ⟨3183344,3494940⟩,
  ⟨3183292,3494893⟩,
  ⟨3183239,3494846⟩,
  ⟨3183186,3494799⟩,
  ⟨3183133,3494753⟩,
  ⟨3183080,3494706⟩,
  ⟨3183028,3494659⟩,
  ⟨3182975,3494612⟩,
  ⟨3182922,3494565⟩,
  ⟨3182869,3494519⟩,
  ⟨3182816,3494472⟩,
  ⟨3182764,3494425⟩,
  ⟨3182711,3494378⟩,
  ⟨3182658,3494331⟩,
  ⟨3182605,3494285⟩,
  ⟨3182553,3494238⟩,
  ⟨3182500,3494191⟩,
  ⟨3182447,3494144⟩,
  ⟨3182394,3494098⟩,
  ⟨3182342,3494051⟩,
  ⟨3182289,3494004⟩,
  ⟨3182236,3493957⟩,
  ⟨3182183,3493911⟩
]

theorem screenExample100000Block11392_11424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11392 screenExample100000Boundary11424 screenExample100000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11392 screenExample100000Rows11392_11424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11424_11456 : List CellEndpoint := [
  ⟨3182131,3493864⟩,
  ⟨3182078,3493817⟩,
  ⟨3182025,3493770⟩,
  ⟨3181973,3493724⟩,
  ⟨3181920,3493677⟩,
  ⟨3181867,3493630⟩,
  ⟨3181814,3493584⟩,
  ⟨3181762,3493537⟩,
  ⟨3181709,3493490⟩,
  ⟨3181656,3493443⟩,
  ⟨3181604,3493397⟩,
  ⟨3181551,3493350⟩,
  ⟨3181498,3493303⟩,
  ⟨3181446,3493257⟩,
  ⟨3181393,3493210⟩,
  ⟨3181340,3493163⟩,
  ⟨3181288,3493117⟩,
  ⟨3181235,3493070⟩,
  ⟨3181182,3493023⟩,
  ⟨3181130,3492976⟩,
  ⟨3181077,3492930⟩,
  ⟨3181024,3492883⟩,
  ⟨3180972,3492836⟩,
  ⟨3180919,3492790⟩,
  ⟨3180866,3492743⟩,
  ⟨3180814,3492697⟩,
  ⟨3180761,3492650⟩,
  ⟨3180708,3492603⟩,
  ⟨3180656,3492557⟩,
  ⟨3180603,3492510⟩,
  ⟨3180551,3492463⟩,
  ⟨3180498,3492417⟩
]

theorem screenExample100000Block11424_11456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11424 screenExample100000Boundary11456 screenExample100000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11424 screenExample100000Rows11424_11456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11456_11488 : List CellEndpoint := [
  ⟨3180445,3492370⟩,
  ⟨3180393,3492323⟩,
  ⟨3180340,3492277⟩,
  ⟨3180287,3492230⟩,
  ⟨3180235,3492184⟩,
  ⟨3180182,3492137⟩,
  ⟨3180130,3492090⟩,
  ⟨3180077,3492044⟩,
  ⟨3180024,3491997⟩,
  ⟨3179972,3491951⟩,
  ⟨3179919,3491904⟩,
  ⟨3179867,3491857⟩,
  ⟨3179814,3491811⟩,
  ⟨3179762,3491764⟩,
  ⟨3179709,3491718⟩,
  ⟨3179656,3491671⟩,
  ⟨3179604,3491624⟩,
  ⟨3179551,3491578⟩,
  ⟨3179499,3491531⟩,
  ⟨3179446,3491485⟩,
  ⟨3179394,3491438⟩,
  ⟨3179341,3491392⟩,
  ⟨3179289,3491345⟩,
  ⟨3179236,3491299⟩,
  ⟨3179184,3491252⟩,
  ⟨3179131,3491205⟩,
  ⟨3179079,3491159⟩,
  ⟨3179026,3491112⟩,
  ⟨3178974,3491066⟩,
  ⟨3178921,3491019⟩,
  ⟨3178869,3490973⟩,
  ⟨3178816,3490926⟩
]

theorem screenExample100000Block11456_11488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11456 screenExample100000Boundary11488 screenExample100000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11456 screenExample100000Rows11456_11488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11488_11520 : List CellEndpoint := [
  ⟨3178764,3490880⟩,
  ⟨3178711,3490833⟩,
  ⟨3178659,3490787⟩,
  ⟨3178606,3490740⟩,
  ⟨3178554,3490694⟩,
  ⟨3178501,3490647⟩,
  ⟨3178449,3490601⟩,
  ⟨3178396,3490554⟩,
  ⟨3178344,3490508⟩,
  ⟨3178291,3490461⟩,
  ⟨3178239,3490415⟩,
  ⟨3178186,3490368⟩,
  ⟨3178134,3490322⟩,
  ⟨3178081,3490275⟩,
  ⟨3178029,3490229⟩,
  ⟨3177976,3490182⟩,
  ⟨3177924,3490136⟩,
  ⟨3177871,3490090⟩,
  ⟨3177819,3490043⟩,
  ⟨3177766,3489997⟩,
  ⟨3177714,3489950⟩,
  ⟨3177662,3489904⟩,
  ⟨3177609,3489857⟩,
  ⟨3177557,3489811⟩,
  ⟨3177504,3489764⟩,
  ⟨3177452,3489718⟩,
  ⟨3177399,3489672⟩,
  ⟨3177347,3489625⟩,
  ⟨3177295,3489579⟩,
  ⟨3177242,3489532⟩,
  ⟨3177190,3489486⟩,
  ⟨3177137,3489439⟩
]

theorem screenExample100000Block11488_11520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11488 screenExample100000Boundary11520 screenExample100000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11488 screenExample100000Rows11488_11520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11264_11328 : List CellEndpoint := screenExample100000Rows11264_11296++screenExample100000Rows11296_11328
theorem screenExample100000Block11264_11328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11264 screenExample100000Boundary11328 screenExample100000Rows11264_11328 :=
  screenExample100000Block11264_11296.append screenExample100000Block11296_11328

def screenExample100000Rows11328_11392 : List CellEndpoint := screenExample100000Rows11328_11360++screenExample100000Rows11360_11392
theorem screenExample100000Block11328_11392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11328 screenExample100000Boundary11392 screenExample100000Rows11328_11392 :=
  screenExample100000Block11328_11360.append screenExample100000Block11360_11392

def screenExample100000Rows11264_11392 : List CellEndpoint := screenExample100000Rows11264_11328++screenExample100000Rows11328_11392
theorem screenExample100000Block11264_11392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11264 screenExample100000Boundary11392 screenExample100000Rows11264_11392 :=
  screenExample100000Block11264_11328.append screenExample100000Block11328_11392

def screenExample100000Rows11392_11456 : List CellEndpoint := screenExample100000Rows11392_11424++screenExample100000Rows11424_11456
theorem screenExample100000Block11392_11456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11392 screenExample100000Boundary11456 screenExample100000Rows11392_11456 :=
  screenExample100000Block11392_11424.append screenExample100000Block11424_11456

def screenExample100000Rows11456_11520 : List CellEndpoint := screenExample100000Rows11456_11488++screenExample100000Rows11488_11520
theorem screenExample100000Block11456_11520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11456 screenExample100000Boundary11520 screenExample100000Rows11456_11520 :=
  screenExample100000Block11456_11488.append screenExample100000Block11488_11520

def screenExample100000Rows11392_11520 : List CellEndpoint := screenExample100000Rows11392_11456++screenExample100000Rows11456_11520
theorem screenExample100000Block11392_11520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11392 screenExample100000Boundary11520 screenExample100000Rows11392_11520 :=
  screenExample100000Block11392_11456.append screenExample100000Block11456_11520

def screenExample100000Rows11264_11520 : List CellEndpoint := screenExample100000Rows11264_11392++screenExample100000Rows11392_11520
theorem screenExample100000Block11264_11520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11264 screenExample100000Boundary11520 screenExample100000Rows11264_11520 :=
  screenExample100000Block11264_11392.append screenExample100000Block11392_11520

end V8.RealModel.ScreenGrid
