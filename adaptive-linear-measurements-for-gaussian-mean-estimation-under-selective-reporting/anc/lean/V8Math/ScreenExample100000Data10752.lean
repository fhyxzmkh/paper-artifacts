import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows10752_10784 : List CellEndpoint := [
  ⟨3218365,3526104⟩,
  ⟨3218310,3526055⟩,
  ⟨3218255,3526006⟩,
  ⟨3218200,3525956⟩,
  ⟨3218145,3525907⟩,
  ⟨3218089,3525858⟩,
  ⟨3218034,3525809⟩,
  ⟨3217979,3525759⟩,
  ⟨3217924,3525710⟩,
  ⟨3217869,3525661⟩,
  ⟨3217814,3525612⟩,
  ⟨3217759,3525562⟩,
  ⟨3217703,3525513⟩,
  ⟨3217648,3525464⟩,
  ⟨3217593,3525415⟩,
  ⟨3217538,3525366⟩,
  ⟨3217483,3525316⟩,
  ⟨3217428,3525267⟩,
  ⟨3217373,3525218⟩,
  ⟨3217318,3525169⟩,
  ⟨3217263,3525120⟩,
  ⟨3217208,3525071⟩,
  ⟨3217152,3525021⟩,
  ⟨3217097,3524972⟩,
  ⟨3217042,3524923⟩,
  ⟨3216987,3524874⟩,
  ⟨3216932,3524825⟩,
  ⟨3216877,3524776⟩,
  ⟨3216822,3524726⟩,
  ⟨3216767,3524677⟩,
  ⟨3216712,3524628⟩,
  ⟨3216657,3524579⟩
]

theorem screenExample100000Block10752_10784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10752 screenExample100000Boundary10784 screenExample100000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10752 screenExample100000Rows10752_10784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10784_10816 : List CellEndpoint := [
  ⟨3216602,3524530⟩,
  ⟨3216547,3524481⟩,
  ⟨3216492,3524432⟩,
  ⟨3216437,3524382⟩,
  ⟨3216382,3524333⟩,
  ⟨3216327,3524284⟩,
  ⟨3216272,3524235⟩,
  ⟨3216217,3524186⟩,
  ⟨3216162,3524137⟩,
  ⟨3216107,3524088⟩,
  ⟨3216052,3524039⟩,
  ⟨3215997,3523990⟩,
  ⟨3215942,3523940⟩,
  ⟨3215887,3523891⟩,
  ⟨3215832,3523842⟩,
  ⟨3215777,3523793⟩,
  ⟨3215722,3523744⟩,
  ⟨3215667,3523695⟩,
  ⟨3215612,3523646⟩,
  ⟨3215557,3523597⟩,
  ⟨3215502,3523548⟩,
  ⟨3215447,3523499⟩,
  ⟨3215392,3523450⟩,
  ⟨3215337,3523401⟩,
  ⟨3215282,3523352⟩,
  ⟨3215227,3523303⟩,
  ⟨3215172,3523254⟩,
  ⟨3215117,3523205⟩,
  ⟨3215062,3523156⟩,
  ⟨3215007,3523107⟩,
  ⟨3214952,3523058⟩,
  ⟨3214897,3523009⟩
]

theorem screenExample100000Block10784_10816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10784 screenExample100000Boundary10816 screenExample100000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10784 screenExample100000Rows10784_10816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10816_10848 : List CellEndpoint := [
  ⟨3214842,3522959⟩,
  ⟨3214787,3522910⟩,
  ⟨3214732,3522861⟩,
  ⟨3214678,3522812⟩,
  ⟨3214623,3522763⟩,
  ⟨3214568,3522715⟩,
  ⟨3214513,3522666⟩,
  ⟨3214458,3522617⟩,
  ⟨3214403,3522568⟩,
  ⟨3214348,3522519⟩,
  ⟨3214293,3522470⟩,
  ⟨3214238,3522421⟩,
  ⟨3214184,3522372⟩,
  ⟨3214129,3522323⟩,
  ⟨3214074,3522274⟩,
  ⟨3214019,3522225⟩,
  ⟨3213964,3522176⟩,
  ⟨3213909,3522127⟩,
  ⟨3213854,3522078⟩,
  ⟨3213800,3522029⟩,
  ⟨3213745,3521980⟩,
  ⟨3213690,3521931⟩,
  ⟨3213635,3521882⟩,
  ⟨3213580,3521833⟩,
  ⟨3213525,3521784⟩,
  ⟨3213471,3521736⟩,
  ⟨3213416,3521687⟩,
  ⟨3213361,3521638⟩,
  ⟨3213306,3521589⟩,
  ⟨3213251,3521540⟩,
  ⟨3213196,3521491⟩,
  ⟨3213142,3521442⟩
]

theorem screenExample100000Block10816_10848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10816 screenExample100000Boundary10848 screenExample100000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10816 screenExample100000Rows10816_10848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10848_10880 : List CellEndpoint := [
  ⟨3213087,3521393⟩,
  ⟨3213032,3521344⟩,
  ⟨3212977,3521295⟩,
  ⟨3212923,3521247⟩,
  ⟨3212868,3521198⟩,
  ⟨3212813,3521149⟩,
  ⟨3212758,3521100⟩,
  ⟨3212703,3521051⟩,
  ⟨3212649,3521002⟩,
  ⟨3212594,3520953⟩,
  ⟨3212539,3520905⟩,
  ⟨3212484,3520856⟩,
  ⟨3212430,3520807⟩,
  ⟨3212375,3520758⟩,
  ⟨3212320,3520709⟩,
  ⟨3212265,3520660⟩,
  ⟨3212211,3520612⟩,
  ⟨3212156,3520563⟩,
  ⟨3212101,3520514⟩,
  ⟨3212047,3520465⟩,
  ⟨3211992,3520416⟩,
  ⟨3211937,3520368⟩,
  ⟨3211882,3520319⟩,
  ⟨3211828,3520270⟩,
  ⟨3211773,3520221⟩,
  ⟨3211718,3520172⟩,
  ⟨3211664,3520124⟩,
  ⟨3211609,3520075⟩,
  ⟨3211554,3520026⟩,
  ⟨3211500,3519977⟩,
  ⟨3211445,3519929⟩,
  ⟨3211390,3519880⟩
]

theorem screenExample100000Block10848_10880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10848 screenExample100000Boundary10880 screenExample100000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10848 screenExample100000Rows10848_10880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10880_10912 : List CellEndpoint := [
  ⟨3211335,3519831⟩,
  ⟨3211281,3519782⟩,
  ⟨3211226,3519733⟩,
  ⟨3211171,3519685⟩,
  ⟨3211117,3519636⟩,
  ⟨3211062,3519587⟩,
  ⟨3211007,3519538⟩,
  ⟨3210953,3519490⟩,
  ⟨3210898,3519441⟩,
  ⟨3210843,3519392⟩,
  ⟨3210789,3519344⟩,
  ⟨3210734,3519295⟩,
  ⟨3210680,3519246⟩,
  ⟨3210625,3519197⟩,
  ⟨3210570,3519149⟩,
  ⟨3210516,3519100⟩,
  ⟨3210461,3519051⟩,
  ⟨3210406,3519003⟩,
  ⟨3210352,3518954⟩,
  ⟨3210297,3518905⟩,
  ⟨3210243,3518857⟩,
  ⟨3210188,3518808⟩,
  ⟨3210133,3518759⟩,
  ⟨3210079,3518711⟩,
  ⟨3210024,3518662⟩,
  ⟨3209970,3518613⟩,
  ⟨3209915,3518565⟩,
  ⟨3209860,3518516⟩,
  ⟨3209806,3518467⟩,
  ⟨3209751,3518419⟩,
  ⟨3209697,3518370⟩,
  ⟨3209642,3518321⟩
]

theorem screenExample100000Block10880_10912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10880 screenExample100000Boundary10912 screenExample100000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10880 screenExample100000Rows10880_10912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10912_10944 : List CellEndpoint := [
  ⟨3209587,3518273⟩,
  ⟨3209533,3518224⟩,
  ⟨3209478,3518175⟩,
  ⟨3209424,3518127⟩,
  ⟨3209369,3518078⟩,
  ⟨3209315,3518030⟩,
  ⟨3209260,3517981⟩,
  ⟨3209206,3517932⟩,
  ⟨3209151,3517884⟩,
  ⟨3209097,3517835⟩,
  ⟨3209042,3517787⟩,
  ⟨3208988,3517738⟩,
  ⟨3208933,3517689⟩,
  ⟨3208879,3517641⟩,
  ⟨3208824,3517592⟩,
  ⟨3208769,3517544⟩,
  ⟨3208715,3517495⟩,
  ⟨3208660,3517446⟩,
  ⟨3208606,3517398⟩,
  ⟨3208552,3517349⟩,
  ⟨3208497,3517301⟩,
  ⟨3208443,3517252⟩,
  ⟨3208388,3517204⟩,
  ⟨3208334,3517155⟩,
  ⟨3208279,3517107⟩,
  ⟨3208225,3517058⟩,
  ⟨3208170,3517010⟩,
  ⟨3208116,3516961⟩,
  ⟨3208061,3516912⟩,
  ⟨3208007,3516864⟩,
  ⟨3207952,3516815⟩,
  ⟨3207898,3516767⟩
]

theorem screenExample100000Block10912_10944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10912 screenExample100000Boundary10944 screenExample100000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10912 screenExample100000Rows10912_10944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10944_10976 : List CellEndpoint := [
  ⟨3207844,3516718⟩,
  ⟨3207789,3516670⟩,
  ⟨3207735,3516621⟩,
  ⟨3207680,3516573⟩,
  ⟨3207626,3516524⟩,
  ⟨3207571,3516476⟩,
  ⟨3207517,3516427⟩,
  ⟨3207463,3516379⟩,
  ⟨3207408,3516330⟩,
  ⟨3207354,3516282⟩,
  ⟨3207299,3516233⟩,
  ⟨3207245,3516185⟩,
  ⟨3207191,3516137⟩,
  ⟨3207136,3516088⟩,
  ⟨3207082,3516040⟩,
  ⟨3207027,3515991⟩,
  ⟨3206973,3515943⟩,
  ⟨3206919,3515894⟩,
  ⟨3206864,3515846⟩,
  ⟨3206810,3515797⟩,
  ⟨3206756,3515749⟩,
  ⟨3206701,3515700⟩,
  ⟨3206647,3515652⟩,
  ⟨3206593,3515604⟩,
  ⟨3206538,3515555⟩,
  ⟨3206484,3515507⟩,
  ⟨3206430,3515458⟩,
  ⟨3206375,3515410⟩,
  ⟨3206321,3515362⟩,
  ⟨3206267,3515313⟩,
  ⟨3206212,3515265⟩,
  ⟨3206158,3515216⟩
]

theorem screenExample100000Block10944_10976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10944 screenExample100000Boundary10976 screenExample100000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10944 screenExample100000Rows10944_10976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10976_11008 : List CellEndpoint := [
  ⟨3206104,3515168⟩,
  ⟨3206049,3515120⟩,
  ⟨3205995,3515071⟩,
  ⟨3205941,3515023⟩,
  ⟨3205886,3514974⟩,
  ⟨3205832,3514926⟩,
  ⟨3205778,3514878⟩,
  ⟨3205723,3514829⟩,
  ⟨3205669,3514781⟩,
  ⟨3205615,3514733⟩,
  ⟨3205561,3514684⟩,
  ⟨3205506,3514636⟩,
  ⟨3205452,3514588⟩,
  ⟨3205398,3514539⟩,
  ⟨3205344,3514491⟩,
  ⟨3205289,3514443⟩,
  ⟨3205235,3514394⟩,
  ⟨3205181,3514346⟩,
  ⟨3205126,3514298⟩,
  ⟨3205072,3514249⟩,
  ⟨3205018,3514201⟩,
  ⟨3204964,3514153⟩,
  ⟨3204909,3514104⟩,
  ⟨3204855,3514056⟩,
  ⟨3204801,3514008⟩,
  ⟨3204747,3513959⟩,
  ⟨3204693,3513911⟩,
  ⟨3204638,3513863⟩,
  ⟨3204584,3513815⟩,
  ⟨3204530,3513766⟩,
  ⟨3204476,3513718⟩,
  ⟨3204421,3513670⟩
]

theorem screenExample100000Block10976_11008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10976 screenExample100000Boundary11008 screenExample100000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10976 screenExample100000Rows10976_11008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10752_10816 : List CellEndpoint := screenExample100000Rows10752_10784++screenExample100000Rows10784_10816
theorem screenExample100000Block10752_10816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10752 screenExample100000Boundary10816 screenExample100000Rows10752_10816 :=
  screenExample100000Block10752_10784.append screenExample100000Block10784_10816

def screenExample100000Rows10816_10880 : List CellEndpoint := screenExample100000Rows10816_10848++screenExample100000Rows10848_10880
theorem screenExample100000Block10816_10880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10816 screenExample100000Boundary10880 screenExample100000Rows10816_10880 :=
  screenExample100000Block10816_10848.append screenExample100000Block10848_10880

def screenExample100000Rows10752_10880 : List CellEndpoint := screenExample100000Rows10752_10816++screenExample100000Rows10816_10880
theorem screenExample100000Block10752_10880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10752 screenExample100000Boundary10880 screenExample100000Rows10752_10880 :=
  screenExample100000Block10752_10816.append screenExample100000Block10816_10880

def screenExample100000Rows10880_10944 : List CellEndpoint := screenExample100000Rows10880_10912++screenExample100000Rows10912_10944
theorem screenExample100000Block10880_10944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10880 screenExample100000Boundary10944 screenExample100000Rows10880_10944 :=
  screenExample100000Block10880_10912.append screenExample100000Block10912_10944

def screenExample100000Rows10944_11008 : List CellEndpoint := screenExample100000Rows10944_10976++screenExample100000Rows10976_11008
theorem screenExample100000Block10944_11008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10944 screenExample100000Boundary11008 screenExample100000Rows10944_11008 :=
  screenExample100000Block10944_10976.append screenExample100000Block10976_11008

def screenExample100000Rows10880_11008 : List CellEndpoint := screenExample100000Rows10880_10944++screenExample100000Rows10944_11008
theorem screenExample100000Block10880_11008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10880 screenExample100000Boundary11008 screenExample100000Rows10880_11008 :=
  screenExample100000Block10880_10944.append screenExample100000Block10944_11008

def screenExample100000Rows10752_11008 : List CellEndpoint := screenExample100000Rows10752_10880++screenExample100000Rows10880_11008
theorem screenExample100000Block10752_11008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10752 screenExample100000Boundary11008 screenExample100000Rows10752_11008 :=
  screenExample100000Block10752_10880.append screenExample100000Block10880_11008

end V8.RealModel.ScreenGrid
