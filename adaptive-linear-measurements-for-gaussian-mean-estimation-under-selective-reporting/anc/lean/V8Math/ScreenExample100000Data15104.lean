import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows15104_15136 : List CellEndpoint := [
  ⟨3007323,3341855⟩,
  ⟨3007280,3341818⟩,
  ⟨3007237,3341781⟩,
  ⟨3007193,3341744⟩,
  ⟨3007150,3341708⟩,
  ⟨3007107,3341671⟩,
  ⟨3007064,3341634⟩,
  ⟨3007021,3341597⟩,
  ⟨3006978,3341561⟩,
  ⟨3006935,3341524⟩,
  ⟨3006891,3341487⟩,
  ⟨3006848,3341450⟩,
  ⟨3006805,3341414⟩,
  ⟨3006762,3341377⟩,
  ⟨3006719,3341340⟩,
  ⟨3006676,3341304⟩,
  ⟨3006633,3341267⟩,
  ⟨3006590,3341230⟩,
  ⟨3006546,3341193⟩,
  ⟨3006503,3341157⟩,
  ⟨3006460,3341120⟩,
  ⟨3006417,3341083⟩,
  ⟨3006374,3341047⟩,
  ⟨3006331,3341010⟩,
  ⟨3006288,3340973⟩,
  ⟨3006245,3340936⟩,
  ⟨3006202,3340900⟩,
  ⟨3006158,3340863⟩,
  ⟨3006115,3340826⟩,
  ⟨3006072,3340790⟩,
  ⟨3006029,3340753⟩,
  ⟨3005986,3340716⟩
]

theorem screenExample100000Block15104_15136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15104 screenExample100000Boundary15136 screenExample100000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15104 screenExample100000Rows15104_15136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15136_15168 : List CellEndpoint := [
  ⟨3005943,3340680⟩,
  ⟨3005900,3340643⟩,
  ⟨3005857,3340606⟩,
  ⟨3005814,3340570⟩,
  ⟨3005771,3340533⟩,
  ⟨3005728,3340496⟩,
  ⟨3005685,3340459⟩,
  ⟨3005641,3340423⟩,
  ⟨3005598,3340386⟩,
  ⟨3005555,3340349⟩,
  ⟨3005512,3340313⟩,
  ⟨3005469,3340276⟩,
  ⟨3005426,3340239⟩,
  ⟨3005383,3340203⟩,
  ⟨3005340,3340166⟩,
  ⟨3005297,3340129⟩,
  ⟨3005254,3340093⟩,
  ⟨3005211,3340056⟩,
  ⟨3005168,3340019⟩,
  ⟨3005125,3339983⟩,
  ⟨3005082,3339946⟩,
  ⟨3005039,3339910⟩,
  ⟨3004995,3339873⟩,
  ⟨3004952,3339836⟩,
  ⟨3004909,3339800⟩,
  ⟨3004866,3339763⟩,
  ⟨3004823,3339726⟩,
  ⟨3004780,3339690⟩,
  ⟨3004737,3339653⟩,
  ⟨3004694,3339616⟩,
  ⟨3004651,3339580⟩,
  ⟨3004608,3339543⟩
]

theorem screenExample100000Block15136_15168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15136 screenExample100000Boundary15168 screenExample100000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15136 screenExample100000Rows15136_15168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15168_15200 : List CellEndpoint := [
  ⟨3004565,3339507⟩,
  ⟨3004522,3339470⟩,
  ⟨3004479,3339433⟩,
  ⟨3004436,3339397⟩,
  ⟨3004393,3339360⟩,
  ⟨3004350,3339323⟩,
  ⟨3004307,3339287⟩,
  ⟨3004264,3339250⟩,
  ⟨3004221,3339214⟩,
  ⟨3004178,3339177⟩,
  ⟨3004135,3339140⟩,
  ⟨3004092,3339104⟩,
  ⟨3004049,3339067⟩,
  ⟨3004006,3339031⟩,
  ⟨3003963,3338994⟩,
  ⟨3003920,3338957⟩,
  ⟨3003877,3338921⟩,
  ⟨3003834,3338884⟩,
  ⟨3003791,3338848⟩,
  ⟨3003748,3338811⟩,
  ⟨3003705,3338775⟩,
  ⟨3003662,3338738⟩,
  ⟨3003619,3338701⟩,
  ⟨3003576,3338665⟩,
  ⟨3003533,3338628⟩,
  ⟨3003490,3338592⟩,
  ⟨3003447,3338555⟩,
  ⟨3003404,3338518⟩,
  ⟨3003361,3338482⟩,
  ⟨3003318,3338445⟩,
  ⟨3003275,3338409⟩,
  ⟨3003232,3338372⟩
]

theorem screenExample100000Block15168_15200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15168 screenExample100000Boundary15200 screenExample100000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15168 screenExample100000Rows15168_15200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15200_15232 : List CellEndpoint := [
  ⟨3003189,3338336⟩,
  ⟨3003146,3338299⟩,
  ⟨3003103,3338263⟩,
  ⟨3003060,3338226⟩,
  ⟨3003017,3338189⟩,
  ⟨3002974,3338153⟩,
  ⟨3002931,3338116⟩,
  ⟨3002888,3338080⟩,
  ⟨3002845,3338043⟩,
  ⟨3002802,3338007⟩,
  ⟨3002759,3337970⟩,
  ⟨3002717,3337934⟩,
  ⟨3002674,3337897⟩,
  ⟨3002631,3337861⟩,
  ⟨3002588,3337824⟩,
  ⟨3002545,3337788⟩,
  ⟨3002502,3337751⟩,
  ⟨3002459,3337714⟩,
  ⟨3002416,3337678⟩,
  ⟨3002373,3337641⟩,
  ⟨3002330,3337605⟩,
  ⟨3002287,3337568⟩,
  ⟨3002244,3337532⟩,
  ⟨3002201,3337495⟩,
  ⟨3002158,3337459⟩,
  ⟨3002115,3337422⟩,
  ⟨3002073,3337386⟩,
  ⟨3002030,3337349⟩,
  ⟨3001987,3337313⟩,
  ⟨3001944,3337276⟩,
  ⟨3001901,3337240⟩,
  ⟨3001858,3337203⟩
]

theorem screenExample100000Block15200_15232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15200 screenExample100000Boundary15232 screenExample100000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15200 screenExample100000Rows15200_15232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15232_15264 : List CellEndpoint := [
  ⟨3001815,3337167⟩,
  ⟨3001772,3337130⟩,
  ⟨3001729,3337094⟩,
  ⟨3001686,3337057⟩,
  ⟨3001644,3337021⟩,
  ⟨3001601,3336984⟩,
  ⟨3001558,3336948⟩,
  ⟨3001515,3336911⟩,
  ⟨3001472,3336875⟩,
  ⟨3001429,3336839⟩,
  ⟨3001386,3336802⟩,
  ⟨3001343,3336766⟩,
  ⟨3001300,3336729⟩,
  ⟨3001258,3336693⟩,
  ⟨3001215,3336656⟩,
  ⟨3001172,3336620⟩,
  ⟨3001129,3336583⟩,
  ⟨3001086,3336547⟩,
  ⟨3001043,3336510⟩,
  ⟨3001000,3336474⟩,
  ⟨3000957,3336437⟩,
  ⟨3000915,3336401⟩,
  ⟨3000872,3336365⟩,
  ⟨3000829,3336328⟩,
  ⟨3000786,3336292⟩,
  ⟨3000743,3336255⟩,
  ⟨3000700,3336219⟩,
  ⟨3000657,3336182⟩,
  ⟨3000615,3336146⟩,
  ⟨3000572,3336109⟩,
  ⟨3000529,3336073⟩,
  ⟨3000486,3336037⟩
]

theorem screenExample100000Block15232_15264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15232 screenExample100000Boundary15264 screenExample100000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15232 screenExample100000Rows15232_15264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15264_15296 : List CellEndpoint := [
  ⟨3000443,3336000⟩,
  ⟨3000400,3335964⟩,
  ⟨3000357,3335927⟩,
  ⟨3000315,3335891⟩,
  ⟨3000272,3335855⟩,
  ⟨3000229,3335818⟩,
  ⟨3000186,3335782⟩,
  ⟨3000143,3335745⟩,
  ⟨3000100,3335709⟩,
  ⟨3000058,3335672⟩,
  ⟨3000015,3335636⟩,
  ⟨2999972,3335600⟩,
  ⟨2999929,3335563⟩,
  ⟨2999886,3335527⟩,
  ⟨2999844,3335490⟩,
  ⟨2999801,3335454⟩,
  ⟨2999758,3335418⟩,
  ⟨2999715,3335381⟩,
  ⟨2999672,3335345⟩,
  ⟨2999630,3335308⟩,
  ⟨2999587,3335272⟩,
  ⟨2999544,3335236⟩,
  ⟨2999501,3335199⟩,
  ⟨2999458,3335163⟩,
  ⟨2999416,3335127⟩,
  ⟨2999373,3335090⟩,
  ⟨2999330,3335054⟩,
  ⟨2999287,3335017⟩,
  ⟨2999244,3334981⟩,
  ⟨2999202,3334945⟩,
  ⟨2999159,3334908⟩,
  ⟨2999116,3334872⟩
]

theorem screenExample100000Block15264_15296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15264 screenExample100000Boundary15296 screenExample100000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15264 screenExample100000Rows15264_15296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15296_15328 : List CellEndpoint := [
  ⟨2999073,3334836⟩,
  ⟨2999030,3334799⟩,
  ⟨2998988,3334763⟩,
  ⟨2998945,3334727⟩,
  ⟨2998902,3334690⟩,
  ⟨2998859,3334654⟩,
  ⟨2998817,3334617⟩,
  ⟨2998774,3334581⟩,
  ⟨2998731,3334545⟩,
  ⟨2998688,3334508⟩,
  ⟨2998646,3334472⟩,
  ⟨2998603,3334436⟩,
  ⟨2998560,3334399⟩,
  ⟨2998517,3334363⟩,
  ⟨2998475,3334327⟩,
  ⟨2998432,3334290⟩,
  ⟨2998389,3334254⟩,
  ⟨2998346,3334218⟩,
  ⟨2998304,3334181⟩,
  ⟨2998261,3334145⟩,
  ⟨2998218,3334109⟩,
  ⟨2998175,3334072⟩,
  ⟨2998133,3334036⟩,
  ⟨2998090,3334000⟩,
  ⟨2998047,3333964⟩,
  ⟨2998004,3333927⟩,
  ⟨2997962,3333891⟩,
  ⟨2997919,3333855⟩,
  ⟨2997876,3333818⟩,
  ⟨2997833,3333782⟩,
  ⟨2997791,3333746⟩,
  ⟨2997748,3333709⟩
]

theorem screenExample100000Block15296_15328 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15296 screenExample100000Boundary15328 screenExample100000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15296 screenExample100000Rows15296_15328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15328_15360 : List CellEndpoint := [
  ⟨2997705,3333673⟩,
  ⟨2997663,3333637⟩,
  ⟨2997620,3333600⟩,
  ⟨2997577,3333564⟩,
  ⟨2997534,3333528⟩,
  ⟨2997492,3333492⟩,
  ⟨2997449,3333455⟩,
  ⟨2997406,3333419⟩,
  ⟨2997364,3333383⟩,
  ⟨2997321,3333346⟩,
  ⟨2997278,3333310⟩,
  ⟨2997235,3333274⟩,
  ⟨2997193,3333238⟩,
  ⟨2997150,3333201⟩,
  ⟨2997107,3333165⟩,
  ⟨2997065,3333129⟩,
  ⟨2997022,3333093⟩,
  ⟨2996979,3333056⟩,
  ⟨2996937,3333020⟩,
  ⟨2996894,3332984⟩,
  ⟨2996851,3332948⟩,
  ⟨2996809,3332911⟩,
  ⟨2996766,3332875⟩,
  ⟨2996723,3332839⟩,
  ⟨2996681,3332803⟩,
  ⟨2996638,3332766⟩,
  ⟨2996595,3332730⟩,
  ⟨2996552,3332694⟩,
  ⟨2996510,3332658⟩,
  ⟨2996467,3332621⟩,
  ⟨2996424,3332585⟩,
  ⟨2996382,3332549⟩
]

theorem screenExample100000Block15328_15360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15328 screenExample100000Boundary15360 screenExample100000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15328 screenExample100000Rows15328_15360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15104_15168 : List CellEndpoint := screenExample100000Rows15104_15136++screenExample100000Rows15136_15168
theorem screenExample100000Block15104_15168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15104 screenExample100000Boundary15168 screenExample100000Rows15104_15168 :=
  screenExample100000Block15104_15136.append screenExample100000Block15136_15168

def screenExample100000Rows15168_15232 : List CellEndpoint := screenExample100000Rows15168_15200++screenExample100000Rows15200_15232
theorem screenExample100000Block15168_15232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15168 screenExample100000Boundary15232 screenExample100000Rows15168_15232 :=
  screenExample100000Block15168_15200.append screenExample100000Block15200_15232

def screenExample100000Rows15104_15232 : List CellEndpoint := screenExample100000Rows15104_15168++screenExample100000Rows15168_15232
theorem screenExample100000Block15104_15232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15104 screenExample100000Boundary15232 screenExample100000Rows15104_15232 :=
  screenExample100000Block15104_15168.append screenExample100000Block15168_15232

def screenExample100000Rows15232_15296 : List CellEndpoint := screenExample100000Rows15232_15264++screenExample100000Rows15264_15296
theorem screenExample100000Block15232_15296 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15232 screenExample100000Boundary15296 screenExample100000Rows15232_15296 :=
  screenExample100000Block15232_15264.append screenExample100000Block15264_15296

def screenExample100000Rows15296_15360 : List CellEndpoint := screenExample100000Rows15296_15328++screenExample100000Rows15328_15360
theorem screenExample100000Block15296_15360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15296 screenExample100000Boundary15360 screenExample100000Rows15296_15360 :=
  screenExample100000Block15296_15328.append screenExample100000Block15328_15360

def screenExample100000Rows15232_15360 : List CellEndpoint := screenExample100000Rows15232_15296++screenExample100000Rows15296_15360
theorem screenExample100000Block15232_15360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15232 screenExample100000Boundary15360 screenExample100000Rows15232_15360 :=
  screenExample100000Block15232_15296.append screenExample100000Block15296_15360

def screenExample100000Rows15104_15360 : List CellEndpoint := screenExample100000Rows15104_15232++screenExample100000Rows15232_15360
theorem screenExample100000Block15104_15360 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15104 screenExample100000Boundary15360 screenExample100000Rows15104_15360 :=
  screenExample100000Block15104_15232.append screenExample100000Block15232_15360

end V8.RealModel.ScreenGrid
