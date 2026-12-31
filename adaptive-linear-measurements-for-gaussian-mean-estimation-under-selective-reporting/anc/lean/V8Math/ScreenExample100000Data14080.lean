import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows14080_14112 : List CellEndpoint := [
  ⟨3052597,3380633⟩,
  ⟨3052552,3380594⟩,
  ⟨3052507,3380555⟩,
  ⟨3052462,3380516⟩,
  ⟨3052416,3380477⟩,
  ⟨3052371,3380438⟩,
  ⟨3052326,3380399⟩,
  ⟨3052280,3380360⟩,
  ⟨3052235,3380321⟩,
  ⟨3052190,3380282⟩,
  ⟨3052144,3380243⟩,
  ⟨3052099,3380204⟩,
  ⟨3052054,3380165⟩,
  ⟨3052009,3380126⟩,
  ⟨3051963,3380087⟩,
  ⟨3051918,3380048⟩,
  ⟨3051873,3380009⟩,
  ⟨3051827,3379970⟩,
  ⟨3051782,3379931⟩,
  ⟨3051737,3379892⟩,
  ⟨3051692,3379853⟩,
  ⟨3051646,3379814⟩,
  ⟨3051601,3379775⟩,
  ⟨3051556,3379736⟩,
  ⟨3051510,3379697⟩,
  ⟨3051465,3379658⟩,
  ⟨3051420,3379619⟩,
  ⟨3051375,3379580⟩,
  ⟨3051329,3379541⟩,
  ⟨3051284,3379502⟩,
  ⟨3051239,3379463⟩,
  ⟨3051194,3379424⟩
]

theorem screenExample100000Block14080_14112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14080 screenExample100000Boundary14112 screenExample100000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14080 screenExample100000Rows14080_14112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14112_14144 : List CellEndpoint := [
  ⟨3051148,3379385⟩,
  ⟨3051103,3379347⟩,
  ⟨3051058,3379308⟩,
  ⟨3051013,3379269⟩,
  ⟨3050967,3379230⟩,
  ⟨3050922,3379191⟩,
  ⟨3050877,3379152⟩,
  ⟨3050832,3379113⟩,
  ⟨3050786,3379074⟩,
  ⟨3050741,3379035⟩,
  ⟨3050696,3378996⟩,
  ⟨3050651,3378957⟩,
  ⟨3050605,3378918⟩,
  ⟨3050560,3378879⟩,
  ⟨3050515,3378840⟩,
  ⟨3050470,3378801⟩,
  ⟨3050425,3378762⟩,
  ⟨3050379,3378724⟩,
  ⟨3050334,3378685⟩,
  ⟨3050289,3378646⟩,
  ⟨3050244,3378607⟩,
  ⟨3050199,3378568⟩,
  ⟨3050153,3378529⟩,
  ⟨3050108,3378490⟩,
  ⟨3050063,3378451⟩,
  ⟨3050018,3378412⟩,
  ⟨3049973,3378373⟩,
  ⟨3049927,3378334⟩,
  ⟨3049882,3378296⟩,
  ⟨3049837,3378257⟩,
  ⟨3049792,3378218⟩,
  ⟨3049747,3378179⟩
]

theorem screenExample100000Block14112_14144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14112 screenExample100000Boundary14144 screenExample100000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14112 screenExample100000Rows14112_14144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14144_14176 : List CellEndpoint := [
  ⟨3049701,3378140⟩,
  ⟨3049656,3378101⟩,
  ⟨3049611,3378062⟩,
  ⟨3049566,3378023⟩,
  ⟨3049521,3377985⟩,
  ⟨3049476,3377946⟩,
  ⟨3049430,3377907⟩,
  ⟨3049385,3377868⟩,
  ⟨3049340,3377829⟩,
  ⟨3049295,3377790⟩,
  ⟨3049250,3377751⟩,
  ⟨3049205,3377712⟩,
  ⟨3049159,3377674⟩,
  ⟨3049114,3377635⟩,
  ⟨3049069,3377596⟩,
  ⟨3049024,3377557⟩,
  ⟨3048979,3377518⟩,
  ⟨3048934,3377479⟩,
  ⟨3048889,3377441⟩,
  ⟨3048843,3377402⟩,
  ⟨3048798,3377363⟩,
  ⟨3048753,3377324⟩,
  ⟨3048708,3377285⟩,
  ⟨3048663,3377246⟩,
  ⟨3048618,3377208⟩,
  ⟨3048573,3377169⟩,
  ⟨3048527,3377130⟩,
  ⟨3048482,3377091⟩,
  ⟨3048437,3377052⟩,
  ⟨3048392,3377013⟩,
  ⟨3048347,3376975⟩,
  ⟨3048302,3376936⟩
]

theorem screenExample100000Block14144_14176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14144 screenExample100000Boundary14176 screenExample100000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14144 screenExample100000Rows14144_14176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14176_14208 : List CellEndpoint := [
  ⟨3048257,3376897⟩,
  ⟨3048212,3376858⟩,
  ⟨3048167,3376819⟩,
  ⟨3048122,3376781⟩,
  ⟨3048076,3376742⟩,
  ⟨3048031,3376703⟩,
  ⟨3047986,3376664⟩,
  ⟨3047941,3376625⟩,
  ⟨3047896,3376587⟩,
  ⟨3047851,3376548⟩,
  ⟨3047806,3376509⟩,
  ⟨3047761,3376470⟩,
  ⟨3047716,3376431⟩,
  ⟨3047671,3376393⟩,
  ⟨3047626,3376354⟩,
  ⟨3047580,3376315⟩,
  ⟨3047535,3376276⟩,
  ⟨3047490,3376238⟩,
  ⟨3047445,3376199⟩,
  ⟨3047400,3376160⟩,
  ⟨3047355,3376121⟩,
  ⟨3047310,3376083⟩,
  ⟨3047265,3376044⟩,
  ⟨3047220,3376005⟩,
  ⟨3047175,3375966⟩,
  ⟨3047130,3375928⟩,
  ⟨3047085,3375889⟩,
  ⟨3047040,3375850⟩,
  ⟨3046995,3375811⟩,
  ⟨3046950,3375773⟩,
  ⟨3046905,3375734⟩,
  ⟨3046860,3375695⟩
]

theorem screenExample100000Block14176_14208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14176 screenExample100000Boundary14208 screenExample100000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14176 screenExample100000Rows14176_14208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14208_14240 : List CellEndpoint := [
  ⟨3046815,3375656⟩,
  ⟨3046770,3375618⟩,
  ⟨3046725,3375579⟩,
  ⟨3046680,3375540⟩,
  ⟨3046635,3375501⟩,
  ⟨3046590,3375463⟩,
  ⟨3046545,3375424⟩,
  ⟨3046500,3375385⟩,
  ⟨3046454,3375347⟩,
  ⟨3046409,3375308⟩,
  ⟨3046364,3375269⟩,
  ⟨3046319,3375230⟩,
  ⟨3046274,3375192⟩,
  ⟨3046229,3375153⟩,
  ⟨3046184,3375114⟩,
  ⟨3046139,3375076⟩,
  ⟨3046094,3375037⟩,
  ⟨3046049,3374998⟩,
  ⟨3046004,3374960⟩,
  ⟨3045959,3374921⟩,
  ⟨3045914,3374882⟩,
  ⟨3045869,3374843⟩,
  ⟨3045825,3374805⟩,
  ⟨3045780,3374766⟩,
  ⟨3045735,3374727⟩,
  ⟨3045690,3374689⟩,
  ⟨3045645,3374650⟩,
  ⟨3045600,3374611⟩,
  ⟨3045555,3374573⟩,
  ⟨3045510,3374534⟩,
  ⟨3045465,3374495⟩,
  ⟨3045420,3374457⟩
]

theorem screenExample100000Block14208_14240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14208 screenExample100000Boundary14240 screenExample100000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14208 screenExample100000Rows14208_14240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14240_14272 : List CellEndpoint := [
  ⟨3045375,3374418⟩,
  ⟨3045330,3374379⟩,
  ⟨3045285,3374341⟩,
  ⟨3045240,3374302⟩,
  ⟨3045195,3374263⟩,
  ⟨3045150,3374225⟩,
  ⟨3045105,3374186⟩,
  ⟨3045060,3374148⟩,
  ⟨3045015,3374109⟩,
  ⟨3044970,3374070⟩,
  ⟨3044925,3374032⟩,
  ⟨3044880,3373993⟩,
  ⟨3044835,3373954⟩,
  ⟨3044790,3373916⟩,
  ⟨3044746,3373877⟩,
  ⟨3044701,3373838⟩,
  ⟨3044656,3373800⟩,
  ⟨3044611,3373761⟩,
  ⟨3044566,3373723⟩,
  ⟨3044521,3373684⟩,
  ⟨3044476,3373645⟩,
  ⟨3044431,3373607⟩,
  ⟨3044386,3373568⟩,
  ⟨3044341,3373530⟩,
  ⟨3044296,3373491⟩,
  ⟨3044251,3373452⟩,
  ⟨3044206,3373414⟩,
  ⟨3044162,3373375⟩,
  ⟨3044117,3373337⟩,
  ⟨3044072,3373298⟩,
  ⟨3044027,3373259⟩,
  ⟨3043982,3373221⟩
]

theorem screenExample100000Block14240_14272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14240 screenExample100000Boundary14272 screenExample100000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14240 screenExample100000Rows14240_14272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14272_14304 : List CellEndpoint := [
  ⟨3043937,3373182⟩,
  ⟨3043892,3373144⟩,
  ⟨3043847,3373105⟩,
  ⟨3043802,3373066⟩,
  ⟨3043757,3373028⟩,
  ⟨3043713,3372989⟩,
  ⟨3043668,3372951⟩,
  ⟨3043623,3372912⟩,
  ⟨3043578,3372874⟩,
  ⟨3043533,3372835⟩,
  ⟨3043488,3372797⟩,
  ⟨3043443,3372758⟩,
  ⟨3043398,3372719⟩,
  ⟨3043354,3372681⟩,
  ⟨3043309,3372642⟩,
  ⟨3043264,3372604⟩,
  ⟨3043219,3372565⟩,
  ⟨3043174,3372527⟩,
  ⟨3043129,3372488⟩,
  ⟨3043084,3372450⟩,
  ⟨3043040,3372411⟩,
  ⟨3042995,3372372⟩,
  ⟨3042950,3372334⟩,
  ⟨3042905,3372295⟩,
  ⟨3042860,3372257⟩,
  ⟨3042815,3372218⟩,
  ⟨3042770,3372180⟩,
  ⟨3042726,3372141⟩,
  ⟨3042681,3372103⟩,
  ⟨3042636,3372064⟩,
  ⟨3042591,3372026⟩,
  ⟨3042546,3371987⟩
]

theorem screenExample100000Block14272_14304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14272 screenExample100000Boundary14304 screenExample100000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14272 screenExample100000Rows14272_14304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14304_14336 : List CellEndpoint := [
  ⟨3042502,3371949⟩,
  ⟨3042457,3371910⟩,
  ⟨3042412,3371872⟩,
  ⟨3042367,3371833⟩,
  ⟨3042322,3371795⟩,
  ⟨3042277,3371756⟩,
  ⟨3042233,3371718⟩,
  ⟨3042188,3371679⟩,
  ⟨3042143,3371641⟩,
  ⟨3042098,3371602⟩,
  ⟨3042053,3371564⟩,
  ⟨3042009,3371525⟩,
  ⟨3041964,3371487⟩,
  ⟨3041919,3371448⟩,
  ⟨3041874,3371410⟩,
  ⟨3041829,3371371⟩,
  ⟨3041785,3371333⟩,
  ⟨3041740,3371294⟩,
  ⟨3041695,3371256⟩,
  ⟨3041650,3371217⟩,
  ⟨3041606,3371179⟩,
  ⟨3041561,3371141⟩,
  ⟨3041516,3371102⟩,
  ⟨3041471,3371064⟩,
  ⟨3041426,3371025⟩,
  ⟨3041382,3370987⟩,
  ⟨3041337,3370948⟩,
  ⟨3041292,3370910⟩,
  ⟨3041247,3370871⟩,
  ⟨3041203,3370833⟩,
  ⟨3041158,3370795⟩,
  ⟨3041113,3370756⟩
]

theorem screenExample100000Block14304_14336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14304 screenExample100000Boundary14336 screenExample100000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14304 screenExample100000Rows14304_14336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14080_14144 : List CellEndpoint := screenExample100000Rows14080_14112++screenExample100000Rows14112_14144
theorem screenExample100000Block14080_14144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14080 screenExample100000Boundary14144 screenExample100000Rows14080_14144 :=
  screenExample100000Block14080_14112.append screenExample100000Block14112_14144

def screenExample100000Rows14144_14208 : List CellEndpoint := screenExample100000Rows14144_14176++screenExample100000Rows14176_14208
theorem screenExample100000Block14144_14208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14144 screenExample100000Boundary14208 screenExample100000Rows14144_14208 :=
  screenExample100000Block14144_14176.append screenExample100000Block14176_14208

def screenExample100000Rows14080_14208 : List CellEndpoint := screenExample100000Rows14080_14144++screenExample100000Rows14144_14208
theorem screenExample100000Block14080_14208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14080 screenExample100000Boundary14208 screenExample100000Rows14080_14208 :=
  screenExample100000Block14080_14144.append screenExample100000Block14144_14208

def screenExample100000Rows14208_14272 : List CellEndpoint := screenExample100000Rows14208_14240++screenExample100000Rows14240_14272
theorem screenExample100000Block14208_14272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14208 screenExample100000Boundary14272 screenExample100000Rows14208_14272 :=
  screenExample100000Block14208_14240.append screenExample100000Block14240_14272

def screenExample100000Rows14272_14336 : List CellEndpoint := screenExample100000Rows14272_14304++screenExample100000Rows14304_14336
theorem screenExample100000Block14272_14336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14272 screenExample100000Boundary14336 screenExample100000Rows14272_14336 :=
  screenExample100000Block14272_14304.append screenExample100000Block14304_14336

def screenExample100000Rows14208_14336 : List CellEndpoint := screenExample100000Rows14208_14272++screenExample100000Rows14272_14336
theorem screenExample100000Block14208_14336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14208 screenExample100000Boundary14336 screenExample100000Rows14208_14336 :=
  screenExample100000Block14208_14272.append screenExample100000Block14272_14336

def screenExample100000Rows14080_14336 : List CellEndpoint := screenExample100000Rows14080_14208++screenExample100000Rows14208_14336
theorem screenExample100000Block14080_14336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14080 screenExample100000Boundary14336 screenExample100000Rows14080_14336 :=
  screenExample100000Block14080_14208.append screenExample100000Block14208_14336

end V8.RealModel.ScreenGrid
