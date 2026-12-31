import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows15360_15392 : List CellEndpoint := [
  ⟨2996339,3332513⟩,
  ⟨2996297,3332476⟩,
  ⟨2996254,3332440⟩,
  ⟨2996211,3332404⟩,
  ⟨2996169,3332368⟩,
  ⟨2996126,3332332⟩,
  ⟨2996083,3332295⟩,
  ⟨2996041,3332259⟩,
  ⟨2995998,3332223⟩,
  ⟨2995955,3332187⟩,
  ⟨2995913,3332150⟩,
  ⟨2995870,3332114⟩,
  ⟨2995827,3332078⟩,
  ⟨2995785,3332042⟩,
  ⟨2995742,3332006⟩,
  ⟨2995699,3331969⟩,
  ⟨2995657,3331933⟩,
  ⟨2995614,3331897⟩,
  ⟨2995572,3331861⟩,
  ⟨2995529,3331825⟩,
  ⟨2995486,3331788⟩,
  ⟨2995444,3331752⟩,
  ⟨2995401,3331716⟩,
  ⟨2995358,3331680⟩,
  ⟨2995316,3331644⟩,
  ⟨2995273,3331607⟩,
  ⟨2995231,3331571⟩,
  ⟨2995188,3331535⟩,
  ⟨2995145,3331499⟩,
  ⟨2995103,3331463⟩,
  ⟨2995060,3331427⟩,
  ⟨2995018,3331390⟩
]

theorem screenExample100000Block15360_15392 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15360 screenExample100000Boundary15392 screenExample100000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15360 screenExample100000Rows15360_15392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15392_15424 : List CellEndpoint := [
  ⟨2994975,3331354⟩,
  ⟨2994932,3331318⟩,
  ⟨2994890,3331282⟩,
  ⟨2994847,3331246⟩,
  ⟨2994805,3331210⟩,
  ⟨2994762,3331173⟩,
  ⟨2994719,3331137⟩,
  ⟨2994677,3331101⟩,
  ⟨2994634,3331065⟩,
  ⟨2994592,3331029⟩,
  ⟨2994549,3330993⟩,
  ⟨2994507,3330957⟩,
  ⟨2994464,3330920⟩,
  ⟨2994421,3330884⟩,
  ⟨2994379,3330848⟩,
  ⟨2994336,3330812⟩,
  ⟨2994294,3330776⟩,
  ⟨2994251,3330740⟩,
  ⟨2994209,3330704⟩,
  ⟨2994166,3330667⟩,
  ⟨2994123,3330631⟩,
  ⟨2994081,3330595⟩,
  ⟨2994038,3330559⟩,
  ⟨2993996,3330523⟩,
  ⟨2993953,3330487⟩,
  ⟨2993911,3330451⟩,
  ⟨2993868,3330415⟩,
  ⟨2993826,3330378⟩,
  ⟨2993783,3330342⟩,
  ⟨2993741,3330306⟩,
  ⟨2993698,3330270⟩,
  ⟨2993655,3330234⟩
]

theorem screenExample100000Block15392_15424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15392 screenExample100000Boundary15424 screenExample100000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15392 screenExample100000Rows15392_15424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15424_15456 : List CellEndpoint := [
  ⟨2993613,3330198⟩,
  ⟨2993570,3330162⟩,
  ⟨2993528,3330126⟩,
  ⟨2993485,3330090⟩,
  ⟨2993443,3330054⟩,
  ⟨2993400,3330017⟩,
  ⟨2993358,3329981⟩,
  ⟨2993315,3329945⟩,
  ⟨2993273,3329909⟩,
  ⟨2993230,3329873⟩,
  ⟨2993188,3329837⟩,
  ⟨2993145,3329801⟩,
  ⟨2993103,3329765⟩,
  ⟨2993060,3329729⟩,
  ⟨2993018,3329693⟩,
  ⟨2992975,3329657⟩,
  ⟨2992933,3329621⟩,
  ⟨2992890,3329584⟩,
  ⟨2992848,3329548⟩,
  ⟨2992805,3329512⟩,
  ⟨2992763,3329476⟩,
  ⟨2992720,3329440⟩,
  ⟨2992678,3329404⟩,
  ⟨2992635,3329368⟩,
  ⟨2992593,3329332⟩,
  ⟨2992550,3329296⟩,
  ⟨2992508,3329260⟩,
  ⟨2992465,3329224⟩,
  ⟨2992423,3329188⟩,
  ⟨2992380,3329152⟩,
  ⟨2992338,3329116⟩,
  ⟨2992295,3329080⟩
]

theorem screenExample100000Block15424_15456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15424 screenExample100000Boundary15456 screenExample100000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15424 screenExample100000Rows15424_15456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15456_15488 : List CellEndpoint := [
  ⟨2992253,3329044⟩,
  ⟨2992210,3329008⟩,
  ⟨2992168,3328972⟩,
  ⟨2992125,3328936⟩,
  ⟨2992083,3328900⟩,
  ⟨2992041,3328863⟩,
  ⟨2991998,3328827⟩,
  ⟨2991956,3328791⟩,
  ⟨2991913,3328755⟩,
  ⟨2991871,3328719⟩,
  ⟨2991828,3328683⟩,
  ⟨2991786,3328647⟩,
  ⟨2991743,3328611⟩,
  ⟨2991701,3328575⟩,
  ⟨2991658,3328539⟩,
  ⟨2991616,3328503⟩,
  ⟨2991573,3328467⟩,
  ⟨2991531,3328431⟩,
  ⟨2991489,3328395⟩,
  ⟨2991446,3328359⟩,
  ⟨2991404,3328323⟩,
  ⟨2991361,3328287⟩,
  ⟨2991319,3328251⟩,
  ⟨2991276,3328215⟩,
  ⟨2991234,3328179⟩,
  ⟨2991191,3328143⟩,
  ⟨2991149,3328107⟩,
  ⟨2991107,3328071⟩,
  ⟨2991064,3328035⟩,
  ⟨2991022,3327999⟩,
  ⟨2990979,3327963⟩,
  ⟨2990937,3327927⟩
]

theorem screenExample100000Block15456_15488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15456 screenExample100000Boundary15488 screenExample100000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15456 screenExample100000Rows15456_15488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15488_15520 : List CellEndpoint := [
  ⟨2990895,3327891⟩,
  ⟨2990852,3327855⟩,
  ⟨2990810,3327819⟩,
  ⟨2990767,3327784⟩,
  ⟨2990725,3327748⟩,
  ⟨2990682,3327712⟩,
  ⟨2990640,3327676⟩,
  ⟨2990598,3327640⟩,
  ⟨2990555,3327604⟩,
  ⟨2990513,3327568⟩,
  ⟨2990470,3327532⟩,
  ⟨2990428,3327496⟩,
  ⟨2990386,3327460⟩,
  ⟨2990343,3327424⟩,
  ⟨2990301,3327388⟩,
  ⟨2990258,3327352⟩,
  ⟨2990216,3327316⟩,
  ⟨2990174,3327280⟩,
  ⟨2990131,3327244⟩,
  ⟨2990089,3327208⟩,
  ⟨2990046,3327172⟩,
  ⟨2990004,3327136⟩,
  ⟨2989962,3327100⟩,
  ⟨2989919,3327065⟩,
  ⟨2989877,3327029⟩,
  ⟨2989835,3326993⟩,
  ⟨2989792,3326957⟩,
  ⟨2989750,3326921⟩,
  ⟨2989708,3326885⟩,
  ⟨2989665,3326849⟩,
  ⟨2989623,3326813⟩,
  ⟨2989580,3326777⟩
]

theorem screenExample100000Block15488_15520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15488 screenExample100000Boundary15520 screenExample100000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15488 screenExample100000Rows15488_15520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15520_15552 : List CellEndpoint := [
  ⟨2989538,3326741⟩,
  ⟨2989496,3326705⟩,
  ⟨2989453,3326669⟩,
  ⟨2989411,3326633⟩,
  ⟨2989369,3326598⟩,
  ⟨2989326,3326562⟩,
  ⟨2989284,3326526⟩,
  ⟨2989242,3326490⟩,
  ⟨2989199,3326454⟩,
  ⟨2989157,3326418⟩,
  ⟨2989115,3326382⟩,
  ⟨2989072,3326346⟩,
  ⟨2989030,3326310⟩,
  ⟨2988988,3326275⟩,
  ⟨2988945,3326239⟩,
  ⟨2988903,3326203⟩,
  ⟨2988861,3326167⟩,
  ⟨2988818,3326131⟩,
  ⟨2988776,3326095⟩,
  ⟨2988734,3326059⟩,
  ⟨2988691,3326023⟩,
  ⟨2988649,3325987⟩,
  ⟨2988607,3325952⟩,
  ⟨2988564,3325916⟩,
  ⟨2988522,3325880⟩,
  ⟨2988480,3325844⟩,
  ⟨2988437,3325808⟩,
  ⟨2988395,3325772⟩,
  ⟨2988353,3325736⟩,
  ⟨2988311,3325701⟩,
  ⟨2988268,3325665⟩,
  ⟨2988226,3325629⟩
]

theorem screenExample100000Block15520_15552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15520 screenExample100000Boundary15552 screenExample100000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15520 screenExample100000Rows15520_15552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15552_15584 : List CellEndpoint := [
  ⟨2988184,3325593⟩,
  ⟨2988141,3325557⟩,
  ⟨2988099,3325521⟩,
  ⟨2988057,3325485⟩,
  ⟨2988014,3325450⟩,
  ⟨2987972,3325414⟩,
  ⟨2987930,3325378⟩,
  ⟨2987888,3325342⟩,
  ⟨2987845,3325306⟩,
  ⟨2987803,3325270⟩,
  ⟨2987761,3325235⟩,
  ⟨2987719,3325199⟩,
  ⟨2987676,3325163⟩,
  ⟨2987634,3325127⟩,
  ⟨2987592,3325091⟩,
  ⟨2987549,3325056⟩,
  ⟨2987507,3325020⟩,
  ⟨2987465,3324984⟩,
  ⟨2987423,3324948⟩,
  ⟨2987380,3324912⟩,
  ⟨2987338,3324876⟩,
  ⟨2987296,3324841⟩,
  ⟨2987254,3324805⟩,
  ⟨2987211,3324769⟩,
  ⟨2987169,3324733⟩,
  ⟨2987127,3324697⟩,
  ⟨2987085,3324662⟩,
  ⟨2987042,3324626⟩,
  ⟨2987000,3324590⟩,
  ⟨2986958,3324554⟩,
  ⟨2986916,3324518⟩,
  ⟨2986873,3324483⟩
]

theorem screenExample100000Block15552_15584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15552 screenExample100000Boundary15584 screenExample100000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15552 screenExample100000Rows15552_15584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15584_15616 : List CellEndpoint := [
  ⟨2986831,3324447⟩,
  ⟨2986789,3324411⟩,
  ⟨2986747,3324375⟩,
  ⟨2986705,3324340⟩,
  ⟨2986662,3324304⟩,
  ⟨2986620,3324268⟩,
  ⟨2986578,3324232⟩,
  ⟨2986536,3324196⟩,
  ⟨2986493,3324161⟩,
  ⟨2986451,3324125⟩,
  ⟨2986409,3324089⟩,
  ⟨2986367,3324053⟩,
  ⟨2986325,3324018⟩,
  ⟨2986282,3323982⟩,
  ⟨2986240,3323946⟩,
  ⟨2986198,3323910⟩,
  ⟨2986156,3323875⟩,
  ⟨2986113,3323839⟩,
  ⟨2986071,3323803⟩,
  ⟨2986029,3323767⟩,
  ⟨2985987,3323732⟩,
  ⟨2985945,3323696⟩,
  ⟨2985902,3323660⟩,
  ⟨2985860,3323624⟩,
  ⟨2985818,3323589⟩,
  ⟨2985776,3323553⟩,
  ⟨2985734,3323517⟩,
  ⟨2985692,3323481⟩,
  ⟨2985649,3323446⟩,
  ⟨2985607,3323410⟩,
  ⟨2985565,3323374⟩,
  ⟨2985523,3323338⟩
]

theorem screenExample100000Block15584_15616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15584 screenExample100000Boundary15616 screenExample100000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 15584 screenExample100000Rows15584_15616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows15360_15424 : List CellEndpoint := screenExample100000Rows15360_15392++screenExample100000Rows15392_15424
theorem screenExample100000Block15360_15424 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15360 screenExample100000Boundary15424 screenExample100000Rows15360_15424 :=
  screenExample100000Block15360_15392.append screenExample100000Block15392_15424

def screenExample100000Rows15424_15488 : List CellEndpoint := screenExample100000Rows15424_15456++screenExample100000Rows15456_15488
theorem screenExample100000Block15424_15488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15424 screenExample100000Boundary15488 screenExample100000Rows15424_15488 :=
  screenExample100000Block15424_15456.append screenExample100000Block15456_15488

def screenExample100000Rows15360_15488 : List CellEndpoint := screenExample100000Rows15360_15424++screenExample100000Rows15424_15488
theorem screenExample100000Block15360_15488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15360 screenExample100000Boundary15488 screenExample100000Rows15360_15488 :=
  screenExample100000Block15360_15424.append screenExample100000Block15424_15488

def screenExample100000Rows15488_15552 : List CellEndpoint := screenExample100000Rows15488_15520++screenExample100000Rows15520_15552
theorem screenExample100000Block15488_15552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15488 screenExample100000Boundary15552 screenExample100000Rows15488_15552 :=
  screenExample100000Block15488_15520.append screenExample100000Block15520_15552

def screenExample100000Rows15552_15616 : List CellEndpoint := screenExample100000Rows15552_15584++screenExample100000Rows15584_15616
theorem screenExample100000Block15552_15616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15552 screenExample100000Boundary15616 screenExample100000Rows15552_15616 :=
  screenExample100000Block15552_15584.append screenExample100000Block15584_15616

def screenExample100000Rows15488_15616 : List CellEndpoint := screenExample100000Rows15488_15552++screenExample100000Rows15552_15616
theorem screenExample100000Block15488_15616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15488 screenExample100000Boundary15616 screenExample100000Rows15488_15616 :=
  screenExample100000Block15488_15552.append screenExample100000Block15552_15616

def screenExample100000Rows15360_15616 : List CellEndpoint := screenExample100000Rows15360_15488++screenExample100000Rows15488_15616
theorem screenExample100000Block15360_15616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary15360 screenExample100000Boundary15616 screenExample100000Rows15360_15616 :=
  screenExample100000Block15360_15488.append screenExample100000Block15488_15616

end V8.RealModel.ScreenGrid
