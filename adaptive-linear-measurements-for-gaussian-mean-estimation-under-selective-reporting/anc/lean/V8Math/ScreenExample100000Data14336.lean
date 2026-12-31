import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows14336_14368 : List CellEndpoint := [
  ⟨3041068,3370718⟩,
  ⟨3041024,3370679⟩,
  ⟨3040979,3370641⟩,
  ⟨3040934,3370602⟩,
  ⟨3040889,3370564⟩,
  ⟨3040845,3370525⟩,
  ⟨3040800,3370487⟩,
  ⟨3040755,3370449⟩,
  ⟨3040710,3370410⟩,
  ⟨3040666,3370372⟩,
  ⟨3040621,3370333⟩,
  ⟨3040576,3370295⟩,
  ⟨3040532,3370257⟩,
  ⟨3040487,3370218⟩,
  ⟨3040442,3370180⟩,
  ⟨3040397,3370141⟩,
  ⟨3040353,3370103⟩,
  ⟨3040308,3370065⟩,
  ⟨3040263,3370026⟩,
  ⟨3040219,3369988⟩,
  ⟨3040174,3369949⟩,
  ⟨3040129,3369911⟩,
  ⟨3040084,3369873⟩,
  ⟨3040040,3369834⟩,
  ⟨3039995,3369796⟩,
  ⟨3039950,3369757⟩,
  ⟨3039906,3369719⟩,
  ⟨3039861,3369681⟩,
  ⟨3039816,3369642⟩,
  ⟨3039772,3369604⟩,
  ⟨3039727,3369566⟩,
  ⟨3039682,3369527⟩
]

theorem screenExample100000Block14336_14368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14336 screenExample100000Boundary14368 screenExample100000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14336 screenExample100000Rows14336_14368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14368_14400 : List CellEndpoint := [
  ⟨3039637,3369489⟩,
  ⟨3039593,3369450⟩,
  ⟨3039548,3369412⟩,
  ⟨3039503,3369374⟩,
  ⟨3039459,3369335⟩,
  ⟨3039414,3369297⟩,
  ⟨3039369,3369259⟩,
  ⟨3039325,3369220⟩,
  ⟨3039280,3369182⟩,
  ⟨3039235,3369144⟩,
  ⟨3039191,3369105⟩,
  ⟨3039146,3369067⟩,
  ⟨3039101,3369029⟩,
  ⟨3039057,3368990⟩,
  ⟨3039012,3368952⟩,
  ⟨3038967,3368914⟩,
  ⟨3038923,3368875⟩,
  ⟨3038878,3368837⟩,
  ⟨3038834,3368799⟩,
  ⟨3038789,3368760⟩,
  ⟨3038744,3368722⟩,
  ⟨3038700,3368684⟩,
  ⟨3038655,3368645⟩,
  ⟨3038610,3368607⟩,
  ⟨3038566,3368569⟩,
  ⟨3038521,3368531⟩,
  ⟨3038477,3368492⟩,
  ⟨3038432,3368454⟩,
  ⟨3038387,3368416⟩,
  ⟨3038343,3368377⟩,
  ⟨3038298,3368339⟩,
  ⟨3038253,3368301⟩
]

theorem screenExample100000Block14368_14400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14368 screenExample100000Boundary14400 screenExample100000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14368 screenExample100000Rows14368_14400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14400_14432 : List CellEndpoint := [
  ⟨3038209,3368262⟩,
  ⟨3038164,3368224⟩,
  ⟨3038120,3368186⟩,
  ⟨3038075,3368148⟩,
  ⟨3038030,3368109⟩,
  ⟨3037986,3368071⟩,
  ⟨3037941,3368033⟩,
  ⟨3037897,3367994⟩,
  ⟨3037852,3367956⟩,
  ⟨3037807,3367918⟩,
  ⟨3037763,3367880⟩,
  ⟨3037718,3367841⟩,
  ⟨3037674,3367803⟩,
  ⟨3037629,3367765⟩,
  ⟨3037584,3367727⟩,
  ⟨3037540,3367688⟩,
  ⟨3037495,3367650⟩,
  ⟨3037451,3367612⟩,
  ⟨3037406,3367574⟩,
  ⟨3037362,3367535⟩,
  ⟨3037317,3367497⟩,
  ⟨3037272,3367459⟩,
  ⟨3037228,3367421⟩,
  ⟨3037183,3367382⟩,
  ⟨3037139,3367344⟩,
  ⟨3037094,3367306⟩,
  ⟨3037050,3367268⟩,
  ⟨3037005,3367229⟩,
  ⟨3036961,3367191⟩,
  ⟨3036916,3367153⟩,
  ⟨3036871,3367115⟩,
  ⟨3036827,3367077⟩
]

theorem screenExample100000Block14400_14432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14400 screenExample100000Boundary14432 screenExample100000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14400 screenExample100000Rows14400_14432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14432_14464 : List CellEndpoint := [
  ⟨3036782,3367038⟩,
  ⟨3036738,3367000⟩,
  ⟨3036693,3366962⟩,
  ⟨3036649,3366924⟩,
  ⟨3036604,3366885⟩,
  ⟨3036560,3366847⟩,
  ⟨3036515,3366809⟩,
  ⟨3036471,3366771⟩,
  ⟨3036426,3366733⟩,
  ⟨3036382,3366694⟩,
  ⟨3036337,3366656⟩,
  ⟨3036292,3366618⟩,
  ⟨3036248,3366580⟩,
  ⟨3036203,3366542⟩,
  ⟨3036159,3366504⟩,
  ⟨3036114,3366465⟩,
  ⟨3036070,3366427⟩,
  ⟨3036025,3366389⟩,
  ⟨3035981,3366351⟩,
  ⟨3035936,3366313⟩,
  ⟨3035892,3366274⟩,
  ⟨3035847,3366236⟩,
  ⟨3035803,3366198⟩,
  ⟨3035758,3366160⟩,
  ⟨3035714,3366122⟩,
  ⟨3035669,3366084⟩,
  ⟨3035625,3366045⟩,
  ⟨3035580,3366007⟩,
  ⟨3035536,3365969⟩,
  ⟨3035491,3365931⟩,
  ⟨3035447,3365893⟩,
  ⟨3035402,3365855⟩
]

theorem screenExample100000Block14432_14464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14432 screenExample100000Boundary14464 screenExample100000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14432 screenExample100000Rows14432_14464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14464_14496 : List CellEndpoint := [
  ⟨3035358,3365817⟩,
  ⟨3035314,3365778⟩,
  ⟨3035269,3365740⟩,
  ⟨3035225,3365702⟩,
  ⟨3035180,3365664⟩,
  ⟨3035136,3365626⟩,
  ⟨3035091,3365588⟩,
  ⟨3035047,3365550⟩,
  ⟨3035002,3365511⟩,
  ⟨3034958,3365473⟩,
  ⟨3034913,3365435⟩,
  ⟨3034869,3365397⟩,
  ⟨3034824,3365359⟩,
  ⟨3034780,3365321⟩,
  ⟨3034736,3365283⟩,
  ⟨3034691,3365245⟩,
  ⟨3034647,3365207⟩,
  ⟨3034602,3365168⟩,
  ⟨3034558,3365130⟩,
  ⟨3034513,3365092⟩,
  ⟨3034469,3365054⟩,
  ⟨3034424,3365016⟩,
  ⟨3034380,3364978⟩,
  ⟨3034336,3364940⟩,
  ⟨3034291,3364902⟩,
  ⟨3034247,3364864⟩,
  ⟨3034202,3364826⟩,
  ⟨3034158,3364788⟩,
  ⟨3034114,3364749⟩,
  ⟨3034069,3364711⟩,
  ⟨3034025,3364673⟩,
  ⟨3033980,3364635⟩
]

theorem screenExample100000Block14464_14496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14464 screenExample100000Boundary14496 screenExample100000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14464 screenExample100000Rows14464_14496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14496_14528 : List CellEndpoint := [
  ⟨3033936,3364597⟩,
  ⟨3033891,3364559⟩,
  ⟨3033847,3364521⟩,
  ⟨3033803,3364483⟩,
  ⟨3033758,3364445⟩,
  ⟨3033714,3364407⟩,
  ⟨3033670,3364369⟩,
  ⟨3033625,3364331⟩,
  ⟨3033581,3364293⟩,
  ⟨3033536,3364255⟩,
  ⟨3033492,3364217⟩,
  ⟨3033448,3364178⟩,
  ⟨3033403,3364140⟩,
  ⟨3033359,3364102⟩,
  ⟨3033314,3364064⟩,
  ⟨3033270,3364026⟩,
  ⟨3033226,3363988⟩,
  ⟨3033181,3363950⟩,
  ⟨3033137,3363912⟩,
  ⟨3033093,3363874⟩,
  ⟨3033048,3363836⟩,
  ⟨3033004,3363798⟩,
  ⟨3032960,3363760⟩,
  ⟨3032915,3363722⟩,
  ⟨3032871,3363684⟩,
  ⟨3032826,3363646⟩,
  ⟨3032782,3363608⟩,
  ⟨3032738,3363570⟩,
  ⟨3032693,3363532⟩,
  ⟨3032649,3363494⟩,
  ⟨3032605,3363456⟩,
  ⟨3032560,3363418⟩
]

theorem screenExample100000Block14496_14528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14496 screenExample100000Boundary14528 screenExample100000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14496 screenExample100000Rows14496_14528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14528_14560 : List CellEndpoint := [
  ⟨3032516,3363380⟩,
  ⟨3032472,3363342⟩,
  ⟨3032427,3363304⟩,
  ⟨3032383,3363266⟩,
  ⟨3032339,3363228⟩,
  ⟨3032294,3363190⟩,
  ⟨3032250,3363152⟩,
  ⟨3032206,3363114⟩,
  ⟨3032162,3363076⟩,
  ⟨3032117,3363038⟩,
  ⟨3032073,3363000⟩,
  ⟨3032029,3362962⟩,
  ⟨3031984,3362924⟩,
  ⟨3031940,3362886⟩,
  ⟨3031896,3362848⟩,
  ⟨3031851,3362810⟩,
  ⟨3031807,3362772⟩,
  ⟨3031763,3362734⟩,
  ⟨3031718,3362696⟩,
  ⟨3031674,3362658⟩,
  ⟨3031630,3362620⟩,
  ⟨3031586,3362582⟩,
  ⟨3031541,3362545⟩,
  ⟨3031497,3362507⟩,
  ⟨3031453,3362469⟩,
  ⟨3031408,3362431⟩,
  ⟨3031364,3362393⟩,
  ⟨3031320,3362355⟩,
  ⟨3031276,3362317⟩,
  ⟨3031231,3362279⟩,
  ⟨3031187,3362241⟩,
  ⟨3031143,3362203⟩
]

theorem screenExample100000Block14528_14560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14528 screenExample100000Boundary14560 screenExample100000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14528 screenExample100000Rows14528_14560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14560_14592 : List CellEndpoint := [
  ⟨3031099,3362165⟩,
  ⟨3031054,3362127⟩,
  ⟨3031010,3362089⟩,
  ⟨3030966,3362051⟩,
  ⟨3030921,3362013⟩,
  ⟨3030877,3361976⟩,
  ⟨3030833,3361938⟩,
  ⟨3030789,3361900⟩,
  ⟨3030744,3361862⟩,
  ⟨3030700,3361824⟩,
  ⟨3030656,3361786⟩,
  ⟨3030612,3361748⟩,
  ⟨3030567,3361710⟩,
  ⟨3030523,3361672⟩,
  ⟨3030479,3361634⟩,
  ⟨3030435,3361596⟩,
  ⟨3030390,3361559⟩,
  ⟨3030346,3361521⟩,
  ⟨3030302,3361483⟩,
  ⟨3030258,3361445⟩,
  ⟨3030214,3361407⟩,
  ⟨3030169,3361369⟩,
  ⟨3030125,3361331⟩,
  ⟨3030081,3361293⟩,
  ⟨3030037,3361255⟩,
  ⟨3029992,3361218⟩,
  ⟨3029948,3361180⟩,
  ⟨3029904,3361142⟩,
  ⟨3029860,3361104⟩,
  ⟨3029816,3361066⟩,
  ⟨3029771,3361028⟩,
  ⟨3029727,3360990⟩
]

theorem screenExample100000Block14560_14592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14560 screenExample100000Boundary14592 screenExample100000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14560 screenExample100000Rows14560_14592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14336_14400 : List CellEndpoint := screenExample100000Rows14336_14368++screenExample100000Rows14368_14400
theorem screenExample100000Block14336_14400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14336 screenExample100000Boundary14400 screenExample100000Rows14336_14400 :=
  screenExample100000Block14336_14368.append screenExample100000Block14368_14400

def screenExample100000Rows14400_14464 : List CellEndpoint := screenExample100000Rows14400_14432++screenExample100000Rows14432_14464
theorem screenExample100000Block14400_14464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14400 screenExample100000Boundary14464 screenExample100000Rows14400_14464 :=
  screenExample100000Block14400_14432.append screenExample100000Block14432_14464

def screenExample100000Rows14336_14464 : List CellEndpoint := screenExample100000Rows14336_14400++screenExample100000Rows14400_14464
theorem screenExample100000Block14336_14464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14336 screenExample100000Boundary14464 screenExample100000Rows14336_14464 :=
  screenExample100000Block14336_14400.append screenExample100000Block14400_14464

def screenExample100000Rows14464_14528 : List CellEndpoint := screenExample100000Rows14464_14496++screenExample100000Rows14496_14528
theorem screenExample100000Block14464_14528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14464 screenExample100000Boundary14528 screenExample100000Rows14464_14528 :=
  screenExample100000Block14464_14496.append screenExample100000Block14496_14528

def screenExample100000Rows14528_14592 : List CellEndpoint := screenExample100000Rows14528_14560++screenExample100000Rows14560_14592
theorem screenExample100000Block14528_14592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14528 screenExample100000Boundary14592 screenExample100000Rows14528_14592 :=
  screenExample100000Block14528_14560.append screenExample100000Block14560_14592

def screenExample100000Rows14464_14592 : List CellEndpoint := screenExample100000Rows14464_14528++screenExample100000Rows14528_14592
theorem screenExample100000Block14464_14592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14464 screenExample100000Boundary14592 screenExample100000Rows14464_14592 :=
  screenExample100000Block14464_14528.append screenExample100000Block14528_14592

def screenExample100000Rows14336_14592 : List CellEndpoint := screenExample100000Rows14336_14464++screenExample100000Rows14464_14592
theorem screenExample100000Block14336_14592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14336 screenExample100000Boundary14592 screenExample100000Rows14336_14592 :=
  screenExample100000Block14336_14464.append screenExample100000Block14464_14592

end V8.RealModel.ScreenGrid
