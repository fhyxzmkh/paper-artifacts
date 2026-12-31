import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows15872_15904 : List CellEndpoint := [
  ⟨2974743,3314221⟩,
  ⟨2974701,3314186⟩,
  ⟨2974659,3314150⟩,
  ⟨2974618,3314115⟩,
  ⟨2974576,3314080⟩,
  ⟨2974534,3314045⟩,
  ⟨2974493,3314009⟩,
  ⟨2974451,3313974⟩,
  ⟨2974409,3313939⟩,
  ⟨2974368,3313904⟩,
  ⟨2974326,3313869⟩,
  ⟨2974284,3313833⟩,
  ⟨2974242,3313798⟩,
  ⟨2974201,3313763⟩,
  ⟨2974159,3313728⟩,
  ⟨2974117,3313693⟩,
  ⟨2974076,3313657⟩,
  ⟨2974034,3313622⟩,
  ⟨2973992,3313587⟩,
  ⟨2973951,3313552⟩,
  ⟨2973909,3313517⟩,
  ⟨2973867,3313481⟩,
  ⟨2973826,3313446⟩,
  ⟨2973784,3313411⟩,
  ⟨2973742,3313376⟩,
  ⟨2973701,3313341⟩,
  ⟨2973659,3313305⟩,
  ⟨2973617,3313270⟩,
  ⟨2973576,3313235⟩,
  ⟨2973534,3313200⟩,
  ⟨2973492,3313165⟩,
  ⟨2973451,3313130⟩
]

theorem screenExample100000Block15872_15904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15872 screenExample100000Boundary15904 screenExample100000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15872 screenExample100000Rows15872_15904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15904_15936 : List CellEndpoint := [
  ⟨2973409,3313094⟩,
  ⟨2973367,3313059⟩,
  ⟨2973326,3313024⟩,
  ⟨2973284,3312989⟩,
  ⟨2973242,3312954⟩,
  ⟨2973201,3312919⟩,
  ⟨2973159,3312883⟩,
  ⟨2973118,3312848⟩,
  ⟨2973076,3312813⟩,
  ⟨2973034,3312778⟩,
  ⟨2972993,3312743⟩,
  ⟨2972951,3312708⟩,
  ⟨2972909,3312672⟩,
  ⟨2972868,3312637⟩,
  ⟨2972826,3312602⟩,
  ⟨2972784,3312567⟩,
  ⟨2972743,3312532⟩,
  ⟨2972701,3312497⟩,
  ⟨2972660,3312462⟩,
  ⟨2972618,3312427⟩,
  ⟨2972576,3312391⟩,
  ⟨2972535,3312356⟩,
  ⟨2972493,3312321⟩,
  ⟨2972451,3312286⟩,
  ⟨2972410,3312251⟩,
  ⟨2972368,3312216⟩,
  ⟨2972327,3312181⟩,
  ⟨2972285,3312145⟩,
  ⟨2972243,3312110⟩,
  ⟨2972202,3312075⟩,
  ⟨2972160,3312040⟩,
  ⟨2972119,3312005⟩
]

theorem screenExample100000Block15904_15936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15904 screenExample100000Boundary15936 screenExample100000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15904 screenExample100000Rows15904_15936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15936_15968 : List CellEndpoint := [
  ⟨2972077,3311970⟩,
  ⟨2972035,3311935⟩,
  ⟨2971994,3311900⟩,
  ⟨2971952,3311865⟩,
  ⟨2971911,3311829⟩,
  ⟨2971869,3311794⟩,
  ⟨2971827,3311759⟩,
  ⟨2971786,3311724⟩,
  ⟨2971744,3311689⟩,
  ⟨2971703,3311654⟩,
  ⟨2971661,3311619⟩,
  ⟨2971619,3311584⟩,
  ⟨2971578,3311549⟩,
  ⟨2971536,3311514⟩,
  ⟨2971495,3311479⟩,
  ⟨2971453,3311443⟩,
  ⟨2971412,3311408⟩,
  ⟨2971370,3311373⟩,
  ⟨2971328,3311338⟩,
  ⟨2971287,3311303⟩,
  ⟨2971245,3311268⟩,
  ⟨2971204,3311233⟩,
  ⟨2971162,3311198⟩,
  ⟨2971121,3311163⟩,
  ⟨2971079,3311128⟩,
  ⟨2971037,3311093⟩,
  ⟨2970996,3311058⟩,
  ⟨2970954,3311023⟩,
  ⟨2970913,3310988⟩,
  ⟨2970871,3310952⟩,
  ⟨2970830,3310917⟩,
  ⟨2970788,3310882⟩
]

theorem screenExample100000Block15936_15968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15936 screenExample100000Boundary15968 screenExample100000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15936 screenExample100000Rows15936_15968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15968_16000 : List CellEndpoint := [
  ⟨2970747,3310847⟩,
  ⟨2970705,3310812⟩,
  ⟨2970664,3310777⟩,
  ⟨2970622,3310742⟩,
  ⟨2970580,3310707⟩,
  ⟨2970539,3310672⟩,
  ⟨2970497,3310637⟩,
  ⟨2970456,3310602⟩,
  ⟨2970414,3310567⟩,
  ⟨2970373,3310532⟩,
  ⟨2970331,3310497⟩,
  ⟨2970290,3310462⟩,
  ⟨2970248,3310427⟩,
  ⟨2970207,3310392⟩,
  ⟨2970165,3310357⟩,
  ⟨2970124,3310322⟩,
  ⟨2970082,3310287⟩,
  ⟨2970041,3310252⟩,
  ⟨2969999,3310217⟩,
  ⟨2969958,3310182⟩,
  ⟨2969916,3310147⟩,
  ⟨2969875,3310112⟩,
  ⟨2969833,3310077⟩,
  ⟨2969792,3310042⟩,
  ⟨2969750,3310007⟩,
  ⟨2969709,3309972⟩,
  ⟨2969667,3309937⟩,
  ⟨2969626,3309902⟩,
  ⟨2969584,3309867⟩,
  ⟨2969543,3309832⟩,
  ⟨2969501,3309797⟩,
  ⟨2969460,3309762⟩
]

theorem screenExample100000Block15968_16000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15968 screenExample100000Boundary16000 screenExample100000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15968 screenExample100000Rows15968_16000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16000_16032 : List CellEndpoint := [
  ⟨2969418,3309727⟩,
  ⟨2969377,3309692⟩,
  ⟨2969335,3309657⟩,
  ⟨2969294,3309622⟩,
  ⟨2969252,3309587⟩,
  ⟨2969211,3309552⟩,
  ⟨2969169,3309517⟩,
  ⟨2969128,3309482⟩,
  ⟨2969086,3309447⟩,
  ⟨2969045,3309412⟩,
  ⟨2969003,3309377⟩,
  ⟨2968962,3309342⟩,
  ⟨2968920,3309307⟩,
  ⟨2968879,3309272⟩,
  ⟨2968838,3309237⟩,
  ⟨2968796,3309202⟩,
  ⟨2968755,3309167⟩,
  ⟨2968713,3309132⟩,
  ⟨2968672,3309097⟩,
  ⟨2968630,3309062⟩,
  ⟨2968589,3309027⟩,
  ⟨2968547,3308992⟩,
  ⟨2968506,3308957⟩,
  ⟨2968465,3308922⟩,
  ⟨2968423,3308887⟩,
  ⟨2968382,3308852⟩,
  ⟨2968340,3308818⟩,
  ⟨2968299,3308783⟩,
  ⟨2968257,3308748⟩,
  ⟨2968216,3308713⟩,
  ⟨2968174,3308678⟩,
  ⟨2968133,3308643⟩
]

theorem screenExample100000Block16000_16032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16000 screenExample100000Boundary16032 screenExample100000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16000 screenExample100000Rows16000_16032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16032_16064 : List CellEndpoint := [
  ⟨2968092,3308608⟩,
  ⟨2968050,3308573⟩,
  ⟨2968009,3308538⟩,
  ⟨2967967,3308503⟩,
  ⟨2967926,3308468⟩,
  ⟨2967885,3308433⟩,
  ⟨2967843,3308398⟩,
  ⟨2967802,3308363⟩,
  ⟨2967760,3308329⟩,
  ⟨2967719,3308294⟩,
  ⟨2967677,3308259⟩,
  ⟨2967636,3308224⟩,
  ⟨2967595,3308189⟩,
  ⟨2967553,3308154⟩,
  ⟨2967512,3308119⟩,
  ⟨2967470,3308084⟩,
  ⟨2967429,3308049⟩,
  ⟨2967388,3308014⟩,
  ⟨2967346,3307979⟩,
  ⟨2967305,3307945⟩,
  ⟨2967263,3307910⟩,
  ⟨2967222,3307875⟩,
  ⟨2967181,3307840⟩,
  ⟨2967139,3307805⟩,
  ⟨2967098,3307770⟩,
  ⟨2967056,3307735⟩,
  ⟨2967015,3307700⟩,
  ⟨2966974,3307665⟩,
  ⟨2966932,3307631⟩,
  ⟨2966891,3307596⟩,
  ⟨2966850,3307561⟩,
  ⟨2966808,3307526⟩
]

theorem screenExample100000Block16032_16064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16032 screenExample100000Boundary16064 screenExample100000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16032 screenExample100000Rows16032_16064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16064_16096 : List CellEndpoint := [
  ⟨2966767,3307491⟩,
  ⟨2966725,3307456⟩,
  ⟨2966684,3307421⟩,
  ⟨2966643,3307386⟩,
  ⟨2966601,3307352⟩,
  ⟨2966560,3307317⟩,
  ⟨2966519,3307282⟩,
  ⟨2966477,3307247⟩,
  ⟨2966436,3307212⟩,
  ⟨2966394,3307177⟩,
  ⟨2966353,3307142⟩,
  ⟨2966312,3307108⟩,
  ⟨2966270,3307073⟩,
  ⟨2966229,3307038⟩,
  ⟨2966188,3307003⟩,
  ⟨2966146,3306968⟩,
  ⟨2966105,3306933⟩,
  ⟨2966064,3306899⟩,
  ⟨2966022,3306864⟩,
  ⟨2965981,3306829⟩,
  ⟨2965940,3306794⟩,
  ⟨2965898,3306759⟩,
  ⟨2965857,3306724⟩,
  ⟨2965816,3306690⟩,
  ⟨2965774,3306655⟩,
  ⟨2965733,3306620⟩,
  ⟨2965692,3306585⟩,
  ⟨2965650,3306550⟩,
  ⟨2965609,3306515⟩,
  ⟨2965568,3306481⟩,
  ⟨2965526,3306446⟩,
  ⟨2965485,3306411⟩
]

theorem screenExample100000Block16064_16096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16064 screenExample100000Boundary16096 screenExample100000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16064 screenExample100000Rows16064_16096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16096_16128 : List CellEndpoint := [
  ⟨2965444,3306376⟩,
  ⟨2965402,3306341⟩,
  ⟨2965361,3306307⟩,
  ⟨2965320,3306272⟩,
  ⟨2965278,3306237⟩,
  ⟨2965237,3306202⟩,
  ⟨2965196,3306167⟩,
  ⟨2965154,3306133⟩,
  ⟨2965113,3306098⟩,
  ⟨2965072,3306063⟩,
  ⟨2965030,3306028⟩,
  ⟨2964989,3305993⟩,
  ⟨2964948,3305959⟩,
  ⟨2964907,3305924⟩,
  ⟨2964865,3305889⟩,
  ⟨2964824,3305854⟩,
  ⟨2964783,3305819⟩,
  ⟨2964741,3305785⟩,
  ⟨2964700,3305750⟩,
  ⟨2964659,3305715⟩,
  ⟨2964618,3305680⟩,
  ⟨2964576,3305645⟩,
  ⟨2964535,3305611⟩,
  ⟨2964494,3305576⟩,
  ⟨2964452,3305541⟩,
  ⟨2964411,3305506⟩,
  ⟨2964370,3305472⟩,
  ⟨2964329,3305437⟩,
  ⟨2964287,3305402⟩,
  ⟨2964246,3305367⟩,
  ⟨2964205,3305333⟩,
  ⟨2964164,3305298⟩
]

theorem screenExample100000Block16096_16128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16096 screenExample100000Boundary16128 screenExample100000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16096 screenExample100000Rows16096_16128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15872_15936 : List CellEndpoint := screenExample100000Rows15872_15904++screenExample100000Rows15904_15936
theorem screenExample100000Block15872_15936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15872 screenExample100000Boundary15936 screenExample100000Rows15872_15936 :=
  screenExample100000Block15872_15904.append screenExample100000Block15904_15936

def screenExample100000Rows15936_16000 : List CellEndpoint := screenExample100000Rows15936_15968++screenExample100000Rows15968_16000
theorem screenExample100000Block15936_16000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15936 screenExample100000Boundary16000 screenExample100000Rows15936_16000 :=
  screenExample100000Block15936_15968.append screenExample100000Block15968_16000

def screenExample100000Rows15872_16000 : List CellEndpoint := screenExample100000Rows15872_15936++screenExample100000Rows15936_16000
theorem screenExample100000Block15872_16000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15872 screenExample100000Boundary16000 screenExample100000Rows15872_16000 :=
  screenExample100000Block15872_15936.append screenExample100000Block15936_16000

def screenExample100000Rows16000_16064 : List CellEndpoint := screenExample100000Rows16000_16032++screenExample100000Rows16032_16064
theorem screenExample100000Block16000_16064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16000 screenExample100000Boundary16064 screenExample100000Rows16000_16064 :=
  screenExample100000Block16000_16032.append screenExample100000Block16032_16064

def screenExample100000Rows16064_16128 : List CellEndpoint := screenExample100000Rows16064_16096++screenExample100000Rows16096_16128
theorem screenExample100000Block16064_16128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16064 screenExample100000Boundary16128 screenExample100000Rows16064_16128 :=
  screenExample100000Block16064_16096.append screenExample100000Block16096_16128

def screenExample100000Rows16000_16128 : List CellEndpoint := screenExample100000Rows16000_16064++screenExample100000Rows16064_16128
theorem screenExample100000Block16000_16128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16000 screenExample100000Boundary16128 screenExample100000Rows16000_16128 :=
  screenExample100000Block16000_16064.append screenExample100000Block16064_16128

def screenExample100000Rows15872_16128 : List CellEndpoint := screenExample100000Rows15872_16000++screenExample100000Rows16000_16128
theorem screenExample100000Block15872_16128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15872 screenExample100000Boundary16128 screenExample100000Rows15872_16128 :=
  screenExample100000Block15872_16000.append screenExample100000Block16000_16128

end V8.RealModel.ScreenGrid
