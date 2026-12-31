import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows08448_08480 : List CellEndpoint := [
  ⟨3357450,3651860⟩,
  ⟨3357383,3651799⟩,
  ⟨3357317,3651738⟩,
  ⟨3357250,3651677⟩,
  ⟨3357184,3651617⟩,
  ⟨3357117,3651556⟩,
  ⟨3357051,3651495⟩,
  ⟨3356985,3651434⟩,
  ⟨3356918,3651374⟩,
  ⟨3356852,3651313⟩,
  ⟨3356785,3651252⟩,
  ⟨3356719,3651191⟩,
  ⟨3356652,3651131⟩,
  ⟨3356586,3651070⟩,
  ⟨3356520,3651009⟩,
  ⟨3356453,3650949⟩,
  ⟨3356387,3650888⟩,
  ⟨3356321,3650827⟩,
  ⟨3356254,3650767⟩,
  ⟨3356188,3650706⟩,
  ⟨3356122,3650645⟩,
  ⟨3356055,3650585⟩,
  ⟨3355989,3650524⟩,
  ⟨3355922,3650463⟩,
  ⟨3355856,3650403⟩,
  ⟨3355790,3650342⟩,
  ⟨3355724,3650281⟩,
  ⟨3355657,3650221⟩,
  ⟨3355591,3650160⟩,
  ⟨3355525,3650100⟩,
  ⟨3355458,3650039⟩,
  ⟨3355392,3649978⟩
]

theorem screenExample100000Block08448_08480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08448 screenExample100000Boundary08480 screenExample100000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8448 screenExample100000Rows08448_08480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08480_08512 : List CellEndpoint := [
  ⟨3355326,3649918⟩,
  ⟨3355259,3649857⟩,
  ⟨3355193,3649797⟩,
  ⟨3355127,3649736⟩,
  ⟨3355061,3649675⟩,
  ⟨3354994,3649615⟩,
  ⟨3354928,3649554⟩,
  ⟨3354862,3649494⟩,
  ⟨3354796,3649433⟩,
  ⟨3354730,3649373⟩,
  ⟨3354663,3649312⟩,
  ⟨3354597,3649252⟩,
  ⟨3354531,3649191⟩,
  ⟨3354465,3649131⟩,
  ⟨3354398,3649070⟩,
  ⟨3354332,3649010⟩,
  ⟨3354266,3648949⟩,
  ⟨3354200,3648889⟩,
  ⟨3354134,3648828⟩,
  ⟨3354067,3648768⟩,
  ⟨3354001,3648707⟩,
  ⟨3353935,3648647⟩,
  ⟨3353869,3648586⟩,
  ⟨3353803,3648526⟩,
  ⟨3353737,3648466⟩,
  ⟨3353671,3648405⟩,
  ⟨3353604,3648345⟩,
  ⟨3353538,3648284⟩,
  ⟨3353472,3648224⟩,
  ⟨3353406,3648163⟩,
  ⟨3353340,3648103⟩,
  ⟨3353274,3648043⟩
]

theorem screenExample100000Block08480_08512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08480 screenExample100000Boundary08512 screenExample100000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8480 screenExample100000Rows08480_08512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08512_08544 : List CellEndpoint := [
  ⟨3353208,3647982⟩,
  ⟨3353142,3647922⟩,
  ⟨3353076,3647862⟩,
  ⟨3353010,3647801⟩,
  ⟨3352944,3647741⟩,
  ⟨3352877,3647680⟩,
  ⟨3352811,3647620⟩,
  ⟨3352745,3647560⟩,
  ⟨3352679,3647499⟩,
  ⟨3352613,3647439⟩,
  ⟨3352547,3647379⟩,
  ⟨3352481,3647318⟩,
  ⟨3352415,3647258⟩,
  ⟨3352349,3647198⟩,
  ⟨3352283,3647138⟩,
  ⟨3352217,3647077⟩,
  ⟨3352151,3647017⟩,
  ⟨3352085,3646957⟩,
  ⟨3352019,3646896⟩,
  ⟨3351953,3646836⟩,
  ⟨3351887,3646776⟩,
  ⟨3351821,3646716⟩,
  ⟨3351755,3646655⟩,
  ⟨3351689,3646595⟩,
  ⟨3351624,3646535⟩,
  ⟨3351558,3646475⟩,
  ⟨3351492,3646414⟩,
  ⟨3351426,3646354⟩,
  ⟨3351360,3646294⟩,
  ⟨3351294,3646234⟩,
  ⟨3351228,3646174⟩,
  ⟨3351162,3646113⟩
]

theorem screenExample100000Block08512_08544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08512 screenExample100000Boundary08544 screenExample100000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8512 screenExample100000Rows08512_08544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08544_08576 : List CellEndpoint := [
  ⟨3351096,3646053⟩,
  ⟨3351030,3645993⟩,
  ⟨3350964,3645933⟩,
  ⟨3350899,3645873⟩,
  ⟨3350833,3645813⟩,
  ⟨3350767,3645752⟩,
  ⟨3350701,3645692⟩,
  ⟨3350635,3645632⟩,
  ⟨3350569,3645572⟩,
  ⟨3350504,3645512⟩,
  ⟨3350438,3645452⟩,
  ⟨3350372,3645392⟩,
  ⟨3350306,3645331⟩,
  ⟨3350240,3645271⟩,
  ⟨3350174,3645211⟩,
  ⟨3350109,3645151⟩,
  ⟨3350043,3645091⟩,
  ⟨3349977,3645031⟩,
  ⟨3349911,3644971⟩,
  ⟨3349846,3644911⟩,
  ⟨3349780,3644851⟩,
  ⟨3349714,3644791⟩,
  ⟨3349648,3644731⟩,
  ⟨3349583,3644671⟩,
  ⟨3349517,3644611⟩,
  ⟨3349451,3644551⟩,
  ⟨3349385,3644491⟩,
  ⟨3349320,3644430⟩,
  ⟨3349254,3644370⟩,
  ⟨3349188,3644310⟩,
  ⟨3349123,3644250⟩,
  ⟨3349057,3644190⟩
]

theorem screenExample100000Block08544_08576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08544 screenExample100000Boundary08576 screenExample100000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8544 screenExample100000Rows08544_08576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08576_08608 : List CellEndpoint := [
  ⟨3348991,3644130⟩,
  ⟨3348925,3644070⟩,
  ⟨3348860,3644010⟩,
  ⟨3348794,3643951⟩,
  ⟨3348728,3643891⟩,
  ⟨3348663,3643831⟩,
  ⟨3348597,3643771⟩,
  ⟨3348531,3643711⟩,
  ⟨3348466,3643651⟩,
  ⟨3348400,3643591⟩,
  ⟨3348335,3643531⟩,
  ⟨3348269,3643471⟩,
  ⟨3348203,3643411⟩,
  ⟨3348138,3643351⟩,
  ⟨3348072,3643291⟩,
  ⟨3348006,3643231⟩,
  ⟨3347941,3643171⟩,
  ⟨3347875,3643112⟩,
  ⟨3347810,3643052⟩,
  ⟨3347744,3642992⟩,
  ⟨3347679,3642932⟩,
  ⟨3347613,3642872⟩,
  ⟨3347547,3642812⟩,
  ⟨3347482,3642752⟩,
  ⟨3347416,3642692⟩,
  ⟨3347351,3642633⟩,
  ⟨3347285,3642573⟩,
  ⟨3347220,3642513⟩,
  ⟨3347154,3642453⟩,
  ⟨3347089,3642393⟩,
  ⟨3347023,3642334⟩,
  ⟨3346958,3642274⟩
]

theorem screenExample100000Block08576_08608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08576 screenExample100000Boundary08608 screenExample100000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8576 screenExample100000Rows08576_08608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08608_08640 : List CellEndpoint := [
  ⟨3346892,3642214⟩,
  ⟨3346827,3642154⟩,
  ⟨3346761,3642094⟩,
  ⟨3346696,3642035⟩,
  ⟨3346630,3641975⟩,
  ⟨3346565,3641915⟩,
  ⟨3346499,3641855⟩,
  ⟨3346434,3641796⟩,
  ⟨3346368,3641736⟩,
  ⟨3346303,3641676⟩,
  ⟨3346237,3641616⟩,
  ⟨3346172,3641557⟩,
  ⟨3346107,3641497⟩,
  ⟨3346041,3641437⟩,
  ⟨3345976,3641377⟩,
  ⟨3345910,3641318⟩,
  ⟨3345845,3641258⟩,
  ⟨3345779,3641198⟩,
  ⟨3345714,3641139⟩,
  ⟨3345649,3641079⟩,
  ⟨3345583,3641019⟩,
  ⟨3345518,3640960⟩,
  ⟨3345453,3640900⟩,
  ⟨3345387,3640840⟩,
  ⟨3345322,3640781⟩,
  ⟨3345256,3640721⟩,
  ⟨3345191,3640661⟩,
  ⟨3345126,3640602⟩,
  ⟨3345060,3640542⟩,
  ⟨3344995,3640482⟩,
  ⟨3344930,3640423⟩,
  ⟨3344864,3640363⟩
]

theorem screenExample100000Block08608_08640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08608 screenExample100000Boundary08640 screenExample100000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8608 screenExample100000Rows08608_08640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08640_08672 : List CellEndpoint := [
  ⟨3344799,3640304⟩,
  ⟨3344734,3640244⟩,
  ⟨3344669,3640184⟩,
  ⟨3344603,3640125⟩,
  ⟨3344538,3640065⟩,
  ⟨3344473,3640006⟩,
  ⟨3344407,3639946⟩,
  ⟨3344342,3639887⟩,
  ⟨3344277,3639827⟩,
  ⟨3344212,3639768⟩,
  ⟨3344146,3639708⟩,
  ⟨3344081,3639648⟩,
  ⟨3344016,3639589⟩,
  ⟨3343951,3639529⟩,
  ⟨3343886,3639470⟩,
  ⟨3343820,3639410⟩,
  ⟨3343755,3639351⟩,
  ⟨3343690,3639291⟩,
  ⟨3343625,3639232⟩,
  ⟨3343560,3639172⟩,
  ⟨3343494,3639113⟩,
  ⟨3343429,3639053⟩,
  ⟨3343364,3638994⟩,
  ⟨3343299,3638934⟩,
  ⟨3343234,3638875⟩,
  ⟨3343168,3638816⟩,
  ⟨3343103,3638756⟩,
  ⟨3343038,3638697⟩,
  ⟨3342973,3638637⟩,
  ⟨3342908,3638578⟩,
  ⟨3342843,3638518⟩,
  ⟨3342778,3638459⟩
]

theorem screenExample100000Block08640_08672 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08640 screenExample100000Boundary08672 screenExample100000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8640 screenExample100000Rows08640_08672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08672_08704 : List CellEndpoint := [
  ⟨3342712,3638400⟩,
  ⟨3342647,3638340⟩,
  ⟨3342582,3638281⟩,
  ⟨3342517,3638221⟩,
  ⟨3342452,3638162⟩,
  ⟨3342387,3638103⟩,
  ⟨3342322,3638043⟩,
  ⟨3342257,3637984⟩,
  ⟨3342192,3637924⟩,
  ⟨3342127,3637865⟩,
  ⟨3342062,3637806⟩,
  ⟨3341997,3637746⟩,
  ⟨3341932,3637687⟩,
  ⟨3341866,3637628⟩,
  ⟨3341801,3637568⟩,
  ⟨3341736,3637509⟩,
  ⟨3341671,3637450⟩,
  ⟨3341606,3637390⟩,
  ⟨3341541,3637331⟩,
  ⟨3341476,3637272⟩,
  ⟨3341411,3637213⟩,
  ⟨3341346,3637153⟩,
  ⟨3341281,3637094⟩,
  ⟨3341216,3637035⟩,
  ⟨3341151,3636975⟩,
  ⟨3341086,3636916⟩,
  ⟨3341021,3636857⟩,
  ⟨3340957,3636798⟩,
  ⟨3340892,3636738⟩,
  ⟨3340827,3636679⟩,
  ⟨3340762,3636620⟩,
  ⟨3340697,3636561⟩
]

theorem screenExample100000Block08672_08704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08672 screenExample100000Boundary08704 screenExample100000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8672 screenExample100000Rows08672_08704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08448_08512 : List CellEndpoint := screenExample100000Rows08448_08480++screenExample100000Rows08480_08512
theorem screenExample100000Block08448_08512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08448 screenExample100000Boundary08512 screenExample100000Rows08448_08512 :=
  screenExample100000Block08448_08480.append screenExample100000Block08480_08512

def screenExample100000Rows08512_08576 : List CellEndpoint := screenExample100000Rows08512_08544++screenExample100000Rows08544_08576
theorem screenExample100000Block08512_08576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08512 screenExample100000Boundary08576 screenExample100000Rows08512_08576 :=
  screenExample100000Block08512_08544.append screenExample100000Block08544_08576

def screenExample100000Rows08448_08576 : List CellEndpoint := screenExample100000Rows08448_08512++screenExample100000Rows08512_08576
theorem screenExample100000Block08448_08576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08448 screenExample100000Boundary08576 screenExample100000Rows08448_08576 :=
  screenExample100000Block08448_08512.append screenExample100000Block08512_08576

def screenExample100000Rows08576_08640 : List CellEndpoint := screenExample100000Rows08576_08608++screenExample100000Rows08608_08640
theorem screenExample100000Block08576_08640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08576 screenExample100000Boundary08640 screenExample100000Rows08576_08640 :=
  screenExample100000Block08576_08608.append screenExample100000Block08608_08640

def screenExample100000Rows08640_08704 : List CellEndpoint := screenExample100000Rows08640_08672++screenExample100000Rows08672_08704
theorem screenExample100000Block08640_08704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08640 screenExample100000Boundary08704 screenExample100000Rows08640_08704 :=
  screenExample100000Block08640_08672.append screenExample100000Block08672_08704

def screenExample100000Rows08576_08704 : List CellEndpoint := screenExample100000Rows08576_08640++screenExample100000Rows08640_08704
theorem screenExample100000Block08576_08704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08576 screenExample100000Boundary08704 screenExample100000Rows08576_08704 :=
  screenExample100000Block08576_08640.append screenExample100000Block08640_08704

def screenExample100000Rows08448_08704 : List CellEndpoint := screenExample100000Rows08448_08576++screenExample100000Rows08576_08704
theorem screenExample100000Block08448_08704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08448 screenExample100000Boundary08704 screenExample100000Rows08448_08704 :=
  screenExample100000Block08448_08576.append screenExample100000Block08576_08704

end V8.RealModel.ScreenGrid
