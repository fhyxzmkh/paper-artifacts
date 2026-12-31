import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows13056_13088 : List CellEndpoint := [
  ⟨3100257,3421912⟩,
  ⟨3100209,3421871⟩,
  ⟨3100162,3421829⟩,
  ⟨3100114,3421787⟩,
  ⟨3100066,3421746⟩,
  ⟨3100018,3421704⟩,
  ⟨3099970,3421662⟩,
  ⟨3099923,3421621⟩,
  ⟨3099875,3421579⟩,
  ⟨3099827,3421538⟩,
  ⟨3099779,3421496⟩,
  ⟨3099731,3421454⟩,
  ⟨3099683,3421413⟩,
  ⟨3099636,3421371⟩,
  ⟨3099588,3421329⟩,
  ⟨3099540,3421288⟩,
  ⟨3099492,3421246⟩,
  ⟨3099445,3421205⟩,
  ⟨3099397,3421163⟩,
  ⟨3099349,3421121⟩,
  ⟨3099301,3421080⟩,
  ⟨3099253,3421038⟩,
  ⟨3099206,3420997⟩,
  ⟨3099158,3420955⟩,
  ⟨3099110,3420913⟩,
  ⟨3099062,3420872⟩,
  ⟨3099015,3420830⟩,
  ⟨3098967,3420789⟩,
  ⟨3098919,3420747⟩,
  ⟨3098871,3420706⟩,
  ⟨3098824,3420664⟩,
  ⟨3098776,3420622⟩
]

theorem screenExample100000Block13056_13088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13056 screenExample100000Boundary13088 screenExample100000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13056 screenExample100000Rows13056_13088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13088_13120 : List CellEndpoint := [
  ⟨3098728,3420581⟩,
  ⟨3098680,3420539⟩,
  ⟨3098633,3420498⟩,
  ⟨3098585,3420456⟩,
  ⟨3098537,3420415⟩,
  ⟨3098489,3420373⟩,
  ⟨3098442,3420332⟩,
  ⟨3098394,3420290⟩,
  ⟨3098346,3420248⟩,
  ⟨3098299,3420207⟩,
  ⟨3098251,3420165⟩,
  ⟨3098203,3420124⟩,
  ⟨3098155,3420082⟩,
  ⟨3098108,3420041⟩,
  ⟨3098060,3419999⟩,
  ⟨3098012,3419958⟩,
  ⟨3097965,3419916⟩,
  ⟨3097917,3419875⟩,
  ⟨3097869,3419833⟩,
  ⟨3097821,3419792⟩,
  ⟨3097774,3419750⟩,
  ⟨3097726,3419709⟩,
  ⟨3097678,3419667⟩,
  ⟨3097631,3419626⟩,
  ⟨3097583,3419584⟩,
  ⟨3097535,3419543⟩,
  ⟨3097488,3419501⟩,
  ⟨3097440,3419460⟩,
  ⟨3097392,3419418⟩,
  ⟨3097345,3419377⟩,
  ⟨3097297,3419335⟩,
  ⟨3097249,3419294⟩
]

theorem screenExample100000Block13088_13120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13088 screenExample100000Boundary13120 screenExample100000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13088 screenExample100000Rows13088_13120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13120_13152 : List CellEndpoint := [
  ⟨3097202,3419252⟩,
  ⟨3097154,3419211⟩,
  ⟨3097106,3419169⟩,
  ⟨3097059,3419128⟩,
  ⟨3097011,3419086⟩,
  ⟨3096964,3419045⟩,
  ⟨3096916,3419003⟩,
  ⟨3096868,3418962⟩,
  ⟨3096821,3418921⟩,
  ⟨3096773,3418879⟩,
  ⟨3096725,3418838⟩,
  ⟨3096678,3418796⟩,
  ⟨3096630,3418755⟩,
  ⟨3096582,3418713⟩,
  ⟨3096535,3418672⟩,
  ⟨3096487,3418630⟩,
  ⟨3096440,3418589⟩,
  ⟨3096392,3418548⟩,
  ⟨3096344,3418506⟩,
  ⟨3096297,3418465⟩,
  ⟨3096249,3418423⟩,
  ⟨3096202,3418382⟩,
  ⟨3096154,3418340⟩,
  ⟨3096106,3418299⟩,
  ⟨3096059,3418258⟩,
  ⟨3096011,3418216⟩,
  ⟨3095964,3418175⟩,
  ⟨3095916,3418133⟩,
  ⟨3095868,3418092⟩,
  ⟨3095821,3418051⟩,
  ⟨3095773,3418009⟩,
  ⟨3095726,3417968⟩
]

theorem screenExample100000Block13120_13152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13120 screenExample100000Boundary13152 screenExample100000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13120 screenExample100000Rows13120_13152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13152_13184 : List CellEndpoint := [
  ⟨3095678,3417926⟩,
  ⟨3095631,3417885⟩,
  ⟨3095583,3417844⟩,
  ⟨3095535,3417802⟩,
  ⟨3095488,3417761⟩,
  ⟨3095440,3417719⟩,
  ⟨3095393,3417678⟩,
  ⟨3095345,3417637⟩,
  ⟨3095298,3417595⟩,
  ⟨3095250,3417554⟩,
  ⟨3095203,3417513⟩,
  ⟨3095155,3417471⟩,
  ⟨3095107,3417430⟩,
  ⟨3095060,3417389⟩,
  ⟨3095012,3417347⟩,
  ⟨3094965,3417306⟩,
  ⟨3094917,3417265⟩,
  ⟨3094870,3417223⟩,
  ⟨3094822,3417182⟩,
  ⟨3094775,3417140⟩,
  ⟨3094727,3417099⟩,
  ⟨3094680,3417058⟩,
  ⟨3094632,3417016⟩,
  ⟨3094585,3416975⟩,
  ⟨3094537,3416934⟩,
  ⟨3094490,3416893⟩,
  ⟨3094442,3416851⟩,
  ⟨3094395,3416810⟩,
  ⟨3094347,3416769⟩,
  ⟨3094300,3416727⟩,
  ⟨3094252,3416686⟩,
  ⟨3094205,3416645⟩
]

theorem screenExample100000Block13152_13184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13152 screenExample100000Boundary13184 screenExample100000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13152 screenExample100000Rows13152_13184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13184_13216 : List CellEndpoint := [
  ⟨3094157,3416603⟩,
  ⟨3094110,3416562⟩,
  ⟨3094062,3416521⟩,
  ⟨3094015,3416479⟩,
  ⟨3093967,3416438⟩,
  ⟨3093920,3416397⟩,
  ⟨3093872,3416356⟩,
  ⟨3093825,3416314⟩,
  ⟨3093777,3416273⟩,
  ⟨3093730,3416232⟩,
  ⟨3093682,3416190⟩,
  ⟨3093635,3416149⟩,
  ⟨3093587,3416108⟩,
  ⟨3093540,3416067⟩,
  ⟨3093492,3416025⟩,
  ⟨3093445,3415984⟩,
  ⟨3093397,3415943⟩,
  ⟨3093350,3415902⟩,
  ⟨3093303,3415860⟩,
  ⟨3093255,3415819⟩,
  ⟨3093208,3415778⟩,
  ⟨3093160,3415737⟩,
  ⟨3093113,3415695⟩,
  ⟨3093065,3415654⟩,
  ⟨3093018,3415613⟩,
  ⟨3092970,3415572⟩,
  ⟨3092923,3415530⟩,
  ⟨3092876,3415489⟩,
  ⟨3092828,3415448⟩,
  ⟨3092781,3415407⟩,
  ⟨3092733,3415365⟩,
  ⟨3092686,3415324⟩
]

theorem screenExample100000Block13184_13216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13184 screenExample100000Boundary13216 screenExample100000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13184 screenExample100000Rows13184_13216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13216_13248 : List CellEndpoint := [
  ⟨3092639,3415283⟩,
  ⟨3092591,3415242⟩,
  ⟨3092544,3415201⟩,
  ⟨3092496,3415159⟩,
  ⟨3092449,3415118⟩,
  ⟨3092402,3415077⟩,
  ⟨3092354,3415036⟩,
  ⟨3092307,3414995⟩,
  ⟨3092259,3414953⟩,
  ⟨3092212,3414912⟩,
  ⟨3092165,3414871⟩,
  ⟨3092117,3414830⟩,
  ⟨3092070,3414789⟩,
  ⟨3092022,3414747⟩,
  ⟨3091975,3414706⟩,
  ⟨3091928,3414665⟩,
  ⟨3091880,3414624⟩,
  ⟨3091833,3414583⟩,
  ⟨3091786,3414542⟩,
  ⟨3091738,3414500⟩,
  ⟨3091691,3414459⟩,
  ⟨3091644,3414418⟩,
  ⟨3091596,3414377⟩,
  ⟨3091549,3414336⟩,
  ⟨3091501,3414295⟩,
  ⟨3091454,3414253⟩,
  ⟨3091407,3414212⟩,
  ⟨3091359,3414171⟩,
  ⟨3091312,3414130⟩,
  ⟨3091265,3414089⟩,
  ⟨3091217,3414048⟩,
  ⟨3091170,3414007⟩
]

theorem screenExample100000Block13216_13248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13216 screenExample100000Boundary13248 screenExample100000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13216 screenExample100000Rows13216_13248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13248_13280 : List CellEndpoint := [
  ⟨3091123,3413965⟩,
  ⟨3091075,3413924⟩,
  ⟨3091028,3413883⟩,
  ⟨3090981,3413842⟩,
  ⟨3090933,3413801⟩,
  ⟨3090886,3413760⟩,
  ⟨3090839,3413719⟩,
  ⟨3090792,3413678⟩,
  ⟨3090744,3413636⟩,
  ⟨3090697,3413595⟩,
  ⟨3090650,3413554⟩,
  ⟨3090602,3413513⟩,
  ⟨3090555,3413472⟩,
  ⟨3090508,3413431⟩,
  ⟨3090460,3413390⟩,
  ⟨3090413,3413349⟩,
  ⟨3090366,3413308⟩,
  ⟨3090319,3413267⟩,
  ⟨3090271,3413225⟩,
  ⟨3090224,3413184⟩,
  ⟨3090177,3413143⟩,
  ⟨3090130,3413102⟩,
  ⟨3090082,3413061⟩,
  ⟨3090035,3413020⟩,
  ⟨3089988,3412979⟩,
  ⟨3089940,3412938⟩,
  ⟨3089893,3412897⟩,
  ⟨3089846,3412856⟩,
  ⟨3089799,3412815⟩,
  ⟨3089751,3412774⟩,
  ⟨3089704,3412733⟩,
  ⟨3089657,3412692⟩
]

theorem screenExample100000Block13248_13280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13248 screenExample100000Boundary13280 screenExample100000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13248 screenExample100000Rows13248_13280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13280_13312 : List CellEndpoint := [
  ⟨3089610,3412651⟩,
  ⟨3089562,3412610⟩,
  ⟨3089515,3412568⟩,
  ⟨3089468,3412527⟩,
  ⟨3089421,3412486⟩,
  ⟨3089374,3412445⟩,
  ⟨3089326,3412404⟩,
  ⟨3089279,3412363⟩,
  ⟨3089232,3412322⟩,
  ⟨3089185,3412281⟩,
  ⟨3089137,3412240⟩,
  ⟨3089090,3412199⟩,
  ⟨3089043,3412158⟩,
  ⟨3088996,3412117⟩,
  ⟨3088949,3412076⟩,
  ⟨3088901,3412035⟩,
  ⟨3088854,3411994⟩,
  ⟨3088807,3411953⟩,
  ⟨3088760,3411912⟩,
  ⟨3088713,3411871⟩,
  ⟨3088665,3411830⟩,
  ⟨3088618,3411789⟩,
  ⟨3088571,3411748⟩,
  ⟨3088524,3411707⟩,
  ⟨3088477,3411666⟩,
  ⟨3088429,3411625⟩,
  ⟨3088382,3411584⟩,
  ⟨3088335,3411543⟩,
  ⟨3088288,3411502⟩,
  ⟨3088241,3411461⟩,
  ⟨3088194,3411420⟩,
  ⟨3088146,3411379⟩
]

theorem screenExample100000Block13280_13312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13280 screenExample100000Boundary13312 screenExample100000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13280 screenExample100000Rows13280_13312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13056_13120 : List CellEndpoint := screenExample100000Rows13056_13088++screenExample100000Rows13088_13120
theorem screenExample100000Block13056_13120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13056 screenExample100000Boundary13120 screenExample100000Rows13056_13120 :=
  screenExample100000Block13056_13088.append screenExample100000Block13088_13120

def screenExample100000Rows13120_13184 : List CellEndpoint := screenExample100000Rows13120_13152++screenExample100000Rows13152_13184
theorem screenExample100000Block13120_13184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13120 screenExample100000Boundary13184 screenExample100000Rows13120_13184 :=
  screenExample100000Block13120_13152.append screenExample100000Block13152_13184

def screenExample100000Rows13056_13184 : List CellEndpoint := screenExample100000Rows13056_13120++screenExample100000Rows13120_13184
theorem screenExample100000Block13056_13184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13056 screenExample100000Boundary13184 screenExample100000Rows13056_13184 :=
  screenExample100000Block13056_13120.append screenExample100000Block13120_13184

def screenExample100000Rows13184_13248 : List CellEndpoint := screenExample100000Rows13184_13216++screenExample100000Rows13216_13248
theorem screenExample100000Block13184_13248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13184 screenExample100000Boundary13248 screenExample100000Rows13184_13248 :=
  screenExample100000Block13184_13216.append screenExample100000Block13216_13248

def screenExample100000Rows13248_13312 : List CellEndpoint := screenExample100000Rows13248_13280++screenExample100000Rows13280_13312
theorem screenExample100000Block13248_13312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13248 screenExample100000Boundary13312 screenExample100000Rows13248_13312 :=
  screenExample100000Block13248_13280.append screenExample100000Block13280_13312

def screenExample100000Rows13184_13312 : List CellEndpoint := screenExample100000Rows13184_13248++screenExample100000Rows13248_13312
theorem screenExample100000Block13184_13312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13184 screenExample100000Boundary13312 screenExample100000Rows13184_13312 :=
  screenExample100000Block13184_13248.append screenExample100000Block13248_13312

def screenExample100000Rows13056_13312 : List CellEndpoint := screenExample100000Rows13056_13184++screenExample100000Rows13184_13312
theorem screenExample100000Block13056_13312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13056 screenExample100000Boundary13312 screenExample100000Rows13056_13312 :=
  screenExample100000Block13056_13184.append screenExample100000Block13184_13312

end V8.RealModel.ScreenGrid
