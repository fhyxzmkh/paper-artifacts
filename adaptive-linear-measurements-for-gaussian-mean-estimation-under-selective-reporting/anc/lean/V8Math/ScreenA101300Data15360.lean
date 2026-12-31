import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows15360_15392 : List CellEndpoint := [
  ⟨3000732,3336246⟩,
  ⟨3000690,3336210⟩,
  ⟨3000647,3336174⟩,
  ⟨3000605,3336137⟩,
  ⟨3000562,3336101⟩,
  ⟨3000520,3336065⟩,
  ⟨3000477,3336029⟩,
  ⟨3000434,3335993⟩,
  ⟨3000392,3335956⟩,
  ⟨3000349,3335920⟩,
  ⟨3000307,3335884⟩,
  ⟨3000264,3335848⟩,
  ⟨3000222,3335812⟩,
  ⟨3000179,3335776⟩,
  ⟨3000137,3335739⟩,
  ⟨3000094,3335703⟩,
  ⟨3000052,3335667⟩,
  ⟨3000009,3335631⟩,
  ⟨2999966,3335595⟩,
  ⟨2999924,3335559⟩,
  ⟨2999881,3335522⟩,
  ⟨2999839,3335486⟩,
  ⟨2999796,3335450⟩,
  ⟨2999754,3335414⟩,
  ⟨2999711,3335378⟩,
  ⟨2999669,3335342⟩,
  ⟨2999626,3335305⟩,
  ⟨2999584,3335269⟩,
  ⟨2999541,3335233⟩,
  ⟨2999499,3335197⟩,
  ⟨2999456,3335161⟩,
  ⟨2999414,3335125⟩
]

theorem screenA101300Block15360_15392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15360 screenA101300Boundary15392 screenA101300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15360 screenA101300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15392_15424 : List CellEndpoint := [
  ⟨2999371,3335089⟩,
  ⟨2999329,3335053⟩,
  ⟨2999286,3335016⟩,
  ⟨2999244,3334980⟩,
  ⟨2999201,3334944⟩,
  ⟨2999159,3334908⟩,
  ⟨2999116,3334872⟩,
  ⟨2999074,3334836⟩,
  ⟨2999031,3334800⟩,
  ⟨2998989,3334764⟩,
  ⟨2998946,3334727⟩,
  ⟨2998904,3334691⟩,
  ⟨2998861,3334655⟩,
  ⟨2998819,3334619⟩,
  ⟨2998776,3334583⟩,
  ⟨2998734,3334547⟩,
  ⟨2998691,3334511⟩,
  ⟨2998649,3334475⟩,
  ⟨2998606,3334439⟩,
  ⟨2998564,3334402⟩,
  ⟨2998521,3334366⟩,
  ⟨2998479,3334330⟩,
  ⟨2998437,3334294⟩,
  ⟨2998394,3334258⟩,
  ⟨2998352,3334222⟩,
  ⟨2998309,3334186⟩,
  ⟨2998267,3334150⟩,
  ⟨2998224,3334114⟩,
  ⟨2998182,3334078⟩,
  ⟨2998139,3334042⟩,
  ⟨2998097,3334006⟩,
  ⟨2998054,3333970⟩
]

theorem screenA101300Block15392_15424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15392 screenA101300Boundary15424 screenA101300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15392 screenA101300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15424_15456 : List CellEndpoint := [
  ⟨2998012,3333933⟩,
  ⟨2997970,3333897⟩,
  ⟨2997927,3333861⟩,
  ⟨2997885,3333825⟩,
  ⟨2997842,3333789⟩,
  ⟨2997800,3333753⟩,
  ⟨2997757,3333717⟩,
  ⟨2997715,3333681⟩,
  ⟨2997672,3333645⟩,
  ⟨2997630,3333609⟩,
  ⟨2997588,3333573⟩,
  ⟨2997545,3333537⟩,
  ⟨2997503,3333501⟩,
  ⟨2997460,3333465⟩,
  ⟨2997418,3333429⟩,
  ⟨2997375,3333393⟩,
  ⟨2997333,3333357⟩,
  ⟨2997291,3333321⟩,
  ⟨2997248,3333285⟩,
  ⟨2997206,3333249⟩,
  ⟨2997163,3333212⟩,
  ⟨2997121,3333176⟩,
  ⟨2997079,3333140⟩,
  ⟨2997036,3333104⟩,
  ⟨2996994,3333068⟩,
  ⟨2996951,3333032⟩,
  ⟨2996909,3332996⟩,
  ⟨2996867,3332960⟩,
  ⟨2996824,3332924⟩,
  ⟨2996782,3332888⟩,
  ⟨2996739,3332852⟩,
  ⟨2996697,3332816⟩
]

theorem screenA101300Block15424_15456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15424 screenA101300Boundary15456 screenA101300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15424 screenA101300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15456_15488 : List CellEndpoint := [
  ⟨2996655,3332780⟩,
  ⟨2996612,3332744⟩,
  ⟨2996570,3332708⟩,
  ⟨2996527,3332672⟩,
  ⟨2996485,3332636⟩,
  ⟨2996443,3332600⟩,
  ⟨2996400,3332564⟩,
  ⟨2996358,3332528⟩,
  ⟨2996316,3332492⟩,
  ⟨2996273,3332456⟩,
  ⟨2996231,3332420⟩,
  ⟨2996188,3332384⟩,
  ⟨2996146,3332348⟩,
  ⟨2996104,3332312⟩,
  ⟨2996061,3332276⟩,
  ⟨2996019,3332240⟩,
  ⟨2995977,3332204⟩,
  ⟨2995934,3332169⟩,
  ⟨2995892,3332133⟩,
  ⟨2995850,3332097⟩,
  ⟨2995807,3332061⟩,
  ⟨2995765,3332025⟩,
  ⟨2995722,3331989⟩,
  ⟨2995680,3331953⟩,
  ⟨2995638,3331917⟩,
  ⟨2995595,3331881⟩,
  ⟨2995553,3331845⟩,
  ⟨2995511,3331809⟩,
  ⟨2995468,3331773⟩,
  ⟨2995426,3331737⟩,
  ⟨2995384,3331701⟩,
  ⟨2995341,3331665⟩
]

theorem screenA101300Block15456_15488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15456 screenA101300Boundary15488 screenA101300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15456 screenA101300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15488_15520 : List CellEndpoint := [
  ⟨2995299,3331629⟩,
  ⟨2995257,3331593⟩,
  ⟨2995214,3331557⟩,
  ⟨2995172,3331521⟩,
  ⟨2995130,3331485⟩,
  ⟨2995087,3331450⟩,
  ⟨2995045,3331414⟩,
  ⟨2995003,3331378⟩,
  ⟨2994961,3331342⟩,
  ⟨2994918,3331306⟩,
  ⟨2994876,3331270⟩,
  ⟨2994834,3331234⟩,
  ⟨2994791,3331198⟩,
  ⟨2994749,3331162⟩,
  ⟨2994707,3331126⟩,
  ⟨2994664,3331090⟩,
  ⟨2994622,3331054⟩,
  ⟨2994580,3331018⟩,
  ⟨2994538,3330983⟩,
  ⟨2994495,3330947⟩,
  ⟨2994453,3330911⟩,
  ⟨2994411,3330875⟩,
  ⟨2994368,3330839⟩,
  ⟨2994326,3330803⟩,
  ⟨2994284,3330767⟩,
  ⟨2994242,3330731⟩,
  ⟨2994199,3330695⟩,
  ⟨2994157,3330660⟩,
  ⟨2994115,3330624⟩,
  ⟨2994072,3330588⟩,
  ⟨2994030,3330552⟩,
  ⟨2993988,3330516⟩
]

theorem screenA101300Block15488_15520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15488 screenA101300Boundary15520 screenA101300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15488 screenA101300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15520_15552 : List CellEndpoint := [
  ⟨2993946,3330480⟩,
  ⟨2993903,3330444⟩,
  ⟨2993861,3330408⟩,
  ⟨2993819,3330372⟩,
  ⟨2993777,3330337⟩,
  ⟨2993734,3330301⟩,
  ⟨2993692,3330265⟩,
  ⟨2993650,3330229⟩,
  ⟨2993608,3330193⟩,
  ⟨2993565,3330157⟩,
  ⟨2993523,3330121⟩,
  ⟨2993481,3330086⟩,
  ⟨2993439,3330050⟩,
  ⟨2993396,3330014⟩,
  ⟨2993354,3329978⟩,
  ⟨2993312,3329942⟩,
  ⟨2993270,3329906⟩,
  ⟨2993227,3329870⟩,
  ⟨2993185,3329835⟩,
  ⟨2993143,3329799⟩,
  ⟨2993101,3329763⟩,
  ⟨2993058,3329727⟩,
  ⟨2993016,3329691⟩,
  ⟨2992974,3329655⟩,
  ⟨2992932,3329620⟩,
  ⟨2992890,3329584⟩,
  ⟨2992847,3329548⟩,
  ⟨2992805,3329512⟩,
  ⟨2992763,3329476⟩,
  ⟨2992721,3329440⟩,
  ⟨2992679,3329405⟩,
  ⟨2992636,3329369⟩
]

theorem screenA101300Block15520_15552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15520 screenA101300Boundary15552 screenA101300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15520 screenA101300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15552_15584 : List CellEndpoint := [
  ⟨2992594,3329333⟩,
  ⟨2992552,3329297⟩,
  ⟨2992510,3329261⟩,
  ⟨2992468,3329226⟩,
  ⟨2992425,3329190⟩,
  ⟨2992383,3329154⟩,
  ⟨2992341,3329118⟩,
  ⟨2992299,3329082⟩,
  ⟨2992257,3329047⟩,
  ⟨2992214,3329011⟩,
  ⟨2992172,3328975⟩,
  ⟨2992130,3328939⟩,
  ⟨2992088,3328903⟩,
  ⟨2992046,3328868⟩,
  ⟨2992003,3328832⟩,
  ⟨2991961,3328796⟩,
  ⟨2991919,3328760⟩,
  ⟨2991877,3328724⟩,
  ⟨2991835,3328689⟩,
  ⟨2991793,3328653⟩,
  ⟨2991750,3328617⟩,
  ⟨2991708,3328581⟩,
  ⟨2991666,3328546⟩,
  ⟨2991624,3328510⟩,
  ⟨2991582,3328474⟩,
  ⟨2991540,3328438⟩,
  ⟨2991497,3328403⟩,
  ⟨2991455,3328367⟩,
  ⟨2991413,3328331⟩,
  ⟨2991371,3328295⟩,
  ⟨2991329,3328260⟩,
  ⟨2991287,3328224⟩
]

theorem screenA101300Block15552_15584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15552 screenA101300Boundary15584 screenA101300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15552 screenA101300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15584_15616 : List CellEndpoint := [
  ⟨2991244,3328188⟩,
  ⟨2991202,3328152⟩,
  ⟨2991160,3328116⟩,
  ⟨2991118,3328081⟩,
  ⟨2991076,3328045⟩,
  ⟨2991034,3328009⟩,
  ⟨2990992,3327974⟩,
  ⟨2990949,3327938⟩,
  ⟨2990907,3327902⟩,
  ⟨2990865,3327866⟩,
  ⟨2990823,3327831⟩,
  ⟨2990781,3327795⟩,
  ⟨2990739,3327759⟩,
  ⟨2990697,3327723⟩,
  ⟨2990655,3327688⟩,
  ⟨2990612,3327652⟩,
  ⟨2990570,3327616⟩,
  ⟨2990528,3327581⟩,
  ⟨2990486,3327545⟩,
  ⟨2990444,3327509⟩,
  ⟨2990402,3327473⟩,
  ⟨2990360,3327438⟩,
  ⟨2990318,3327402⟩,
  ⟨2990275,3327366⟩,
  ⟨2990233,3327331⟩,
  ⟨2990191,3327295⟩,
  ⟨2990149,3327259⟩,
  ⟨2990107,3327223⟩,
  ⟨2990065,3327188⟩,
  ⟨2990023,3327152⟩,
  ⟨2989981,3327116⟩,
  ⟨2989939,3327081⟩
]

theorem screenA101300Block15584_15616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15584 screenA101300Boundary15616 screenA101300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15584 screenA101300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15616_15648 : List CellEndpoint := [
  ⟨2989897,3327045⟩,
  ⟨2989855,3327009⟩,
  ⟨2989812,3326974⟩,
  ⟨2989770,3326938⟩,
  ⟨2989728,3326902⟩,
  ⟨2989686,3326867⟩,
  ⟨2989644,3326831⟩,
  ⟨2989602,3326795⟩,
  ⟨2989560,3326760⟩,
  ⟨2989518,3326724⟩,
  ⟨2989476,3326688⟩,
  ⟨2989434,3326653⟩,
  ⟨2989392,3326617⟩,
  ⟨2989350,3326581⟩,
  ⟨2989308,3326546⟩,
  ⟨2989265,3326510⟩,
  ⟨2989223,3326474⟩,
  ⟨2989181,3326439⟩,
  ⟨2989139,3326403⟩,
  ⟨2989097,3326367⟩,
  ⟨2989055,3326332⟩,
  ⟨2989013,3326296⟩,
  ⟨2988971,3326260⟩,
  ⟨2988929,3326225⟩,
  ⟨2988887,3326189⟩,
  ⟨2988845,3326153⟩,
  ⟨2988803,3326118⟩,
  ⟨2988761,3326082⟩,
  ⟨2988719,3326046⟩,
  ⟨2988677,3326011⟩,
  ⟨2988635,3325975⟩,
  ⟨2988593,3325940⟩
]

theorem screenA101300Block15616_15648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15616 screenA101300Boundary15648 screenA101300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15616 screenA101300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15648_15680 : List CellEndpoint := [
  ⟨2988551,3325904⟩,
  ⟨2988509,3325868⟩,
  ⟨2988467,3325833⟩,
  ⟨2988425,3325797⟩,
  ⟨2988383,3325761⟩,
  ⟨2988341,3325726⟩,
  ⟨2988299,3325690⟩,
  ⟨2988257,3325655⟩,
  ⟨2988215,3325619⟩,
  ⟨2988173,3325583⟩,
  ⟨2988131,3325548⟩,
  ⟨2988088,3325512⟩,
  ⟨2988046,3325477⟩,
  ⟨2988004,3325441⟩,
  ⟨2987962,3325405⟩,
  ⟨2987920,3325370⟩,
  ⟨2987878,3325334⟩,
  ⟨2987836,3325299⟩,
  ⟨2987794,3325263⟩,
  ⟨2987752,3325227⟩,
  ⟨2987711,3325192⟩,
  ⟨2987669,3325156⟩,
  ⟨2987627,3325121⟩,
  ⟨2987585,3325085⟩,
  ⟨2987543,3325049⟩,
  ⟨2987501,3325014⟩,
  ⟨2987459,3324978⟩,
  ⟨2987417,3324943⟩,
  ⟨2987375,3324907⟩,
  ⟨2987333,3324872⟩,
  ⟨2987291,3324836⟩,
  ⟨2987249,3324800⟩
]

theorem screenA101300Block15648_15680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15648 screenA101300Boundary15680 screenA101300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15648 screenA101300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15680_15712 : List CellEndpoint := [
  ⟨2987207,3324765⟩,
  ⟨2987165,3324729⟩,
  ⟨2987123,3324694⟩,
  ⟨2987081,3324658⟩,
  ⟨2987039,3324623⟩,
  ⟨2986997,3324587⟩,
  ⟨2986955,3324552⟩,
  ⟨2986913,3324516⟩,
  ⟨2986871,3324480⟩,
  ⟨2986829,3324445⟩,
  ⟨2986787,3324409⟩,
  ⟨2986745,3324374⟩,
  ⟨2986703,3324338⟩,
  ⟨2986661,3324303⟩,
  ⟨2986619,3324267⟩,
  ⟨2986577,3324232⟩,
  ⟨2986536,3324196⟩,
  ⟨2986494,3324161⟩,
  ⟨2986452,3324125⟩,
  ⟨2986410,3324090⟩,
  ⟨2986368,3324054⟩,
  ⟨2986326,3324018⟩,
  ⟨2986284,3323983⟩,
  ⟨2986242,3323947⟩,
  ⟨2986200,3323912⟩,
  ⟨2986158,3323876⟩,
  ⟨2986116,3323841⟩,
  ⟨2986074,3323805⟩,
  ⟨2986032,3323770⟩,
  ⟨2985990,3323734⟩,
  ⟨2985949,3323699⟩,
  ⟨2985907,3323663⟩
]

theorem screenA101300Block15680_15712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15680 screenA101300Boundary15712 screenA101300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15680 screenA101300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15712_15744 : List CellEndpoint := [
  ⟨2985865,3323628⟩,
  ⟨2985823,3323592⟩,
  ⟨2985781,3323557⟩,
  ⟨2985739,3323521⟩,
  ⟨2985697,3323486⟩,
  ⟨2985655,3323450⟩,
  ⟨2985613,3323415⟩,
  ⟨2985571,3323379⟩,
  ⟨2985529,3323344⟩,
  ⟨2985488,3323308⟩,
  ⟨2985446,3323273⟩,
  ⟨2985404,3323237⟩,
  ⟨2985362,3323202⟩,
  ⟨2985320,3323166⟩,
  ⟨2985278,3323131⟩,
  ⟨2985236,3323095⟩,
  ⟨2985194,3323060⟩,
  ⟨2985152,3323025⟩,
  ⟨2985111,3322989⟩,
  ⟨2985069,3322954⟩,
  ⟨2985027,3322918⟩,
  ⟨2984985,3322883⟩,
  ⟨2984943,3322847⟩,
  ⟨2984901,3322812⟩,
  ⟨2984859,3322776⟩,
  ⟨2984817,3322741⟩,
  ⟨2984776,3322705⟩,
  ⟨2984734,3322670⟩,
  ⟨2984692,3322635⟩,
  ⟨2984650,3322599⟩,
  ⟨2984608,3322564⟩,
  ⟨2984566,3322528⟩
]

theorem screenA101300Block15712_15744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15712 screenA101300Boundary15744 screenA101300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15712 screenA101300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15744_15776 : List CellEndpoint := [
  ⟨2984524,3322493⟩,
  ⟨2984483,3322457⟩,
  ⟨2984441,3322422⟩,
  ⟨2984399,3322386⟩,
  ⟨2984357,3322351⟩,
  ⟨2984315,3322316⟩,
  ⟨2984273,3322280⟩,
  ⟨2984231,3322245⟩,
  ⟨2984190,3322209⟩,
  ⟨2984148,3322174⟩,
  ⟨2984106,3322138⟩,
  ⟨2984064,3322103⟩,
  ⟨2984022,3322068⟩,
  ⟨2983980,3322032⟩,
  ⟨2983939,3321997⟩,
  ⟨2983897,3321961⟩,
  ⟨2983855,3321926⟩,
  ⟨2983813,3321891⟩,
  ⟨2983771,3321855⟩,
  ⟨2983729,3321820⟩,
  ⟨2983688,3321784⟩,
  ⟨2983646,3321749⟩,
  ⟨2983604,3321713⟩,
  ⟨2983562,3321678⟩,
  ⟨2983520,3321643⟩,
  ⟨2983479,3321607⟩,
  ⟨2983437,3321572⟩,
  ⟨2983395,3321537⟩,
  ⟨2983353,3321501⟩,
  ⟨2983311,3321466⟩,
  ⟨2983270,3321430⟩,
  ⟨2983228,3321395⟩
]

theorem screenA101300Block15744_15776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15744 screenA101300Boundary15776 screenA101300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15744 screenA101300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15776_15808 : List CellEndpoint := [
  ⟨2983186,3321360⟩,
  ⟨2983144,3321324⟩,
  ⟨2983102,3321289⟩,
  ⟨2983061,3321253⟩,
  ⟨2983019,3321218⟩,
  ⟨2982977,3321183⟩,
  ⟨2982935,3321147⟩,
  ⟨2982893,3321112⟩,
  ⟨2982852,3321077⟩,
  ⟨2982810,3321041⟩,
  ⟨2982768,3321006⟩,
  ⟨2982726,3320971⟩,
  ⟨2982684,3320935⟩,
  ⟨2982643,3320900⟩,
  ⟨2982601,3320864⟩,
  ⟨2982559,3320829⟩,
  ⟨2982517,3320794⟩,
  ⟨2982476,3320758⟩,
  ⟨2982434,3320723⟩,
  ⟨2982392,3320688⟩,
  ⟨2982350,3320652⟩,
  ⟨2982309,3320617⟩,
  ⟨2982267,3320582⟩,
  ⟨2982225,3320546⟩,
  ⟨2982183,3320511⟩,
  ⟨2982142,3320476⟩,
  ⟨2982100,3320440⟩,
  ⟨2982058,3320405⟩,
  ⟨2982016,3320370⟩,
  ⟨2981975,3320334⟩,
  ⟨2981933,3320299⟩,
  ⟨2981891,3320264⟩
]

theorem screenA101300Block15776_15808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15776 screenA101300Boundary15808 screenA101300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15776 screenA101300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15808_15840 : List CellEndpoint := [
  ⟨2981849,3320228⟩,
  ⟨2981808,3320193⟩,
  ⟨2981766,3320158⟩,
  ⟨2981724,3320123⟩,
  ⟨2981682,3320087⟩,
  ⟨2981641,3320052⟩,
  ⟨2981599,3320017⟩,
  ⟨2981557,3319981⟩,
  ⟨2981516,3319946⟩,
  ⟨2981474,3319911⟩,
  ⟨2981432,3319875⟩,
  ⟨2981390,3319840⟩,
  ⟨2981349,3319805⟩,
  ⟨2981307,3319769⟩,
  ⟨2981265,3319734⟩,
  ⟨2981224,3319699⟩,
  ⟨2981182,3319664⟩,
  ⟨2981140,3319628⟩,
  ⟨2981098,3319593⟩,
  ⟨2981057,3319558⟩,
  ⟨2981015,3319522⟩,
  ⟨2980973,3319487⟩,
  ⟨2980932,3319452⟩,
  ⟨2980890,3319417⟩,
  ⟨2980848,3319381⟩,
  ⟨2980807,3319346⟩,
  ⟨2980765,3319311⟩,
  ⟨2980723,3319276⟩,
  ⟨2980681,3319240⟩,
  ⟨2980640,3319205⟩,
  ⟨2980598,3319170⟩,
  ⟨2980556,3319135⟩
]

theorem screenA101300Block15808_15840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15808 screenA101300Boundary15840 screenA101300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15808 screenA101300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15840_15872 : List CellEndpoint := [
  ⟨2980515,3319099⟩,
  ⟨2980473,3319064⟩,
  ⟨2980431,3319029⟩,
  ⟨2980390,3318993⟩,
  ⟨2980348,3318958⟩,
  ⟨2980306,3318923⟩,
  ⟨2980265,3318888⟩,
  ⟨2980223,3318852⟩,
  ⟨2980181,3318817⟩,
  ⟨2980140,3318782⟩,
  ⟨2980098,3318747⟩,
  ⟨2980056,3318712⟩,
  ⟨2980015,3318676⟩,
  ⟨2979973,3318641⟩,
  ⟨2979931,3318606⟩,
  ⟨2979890,3318571⟩,
  ⟨2979848,3318535⟩,
  ⟨2979806,3318500⟩,
  ⟨2979765,3318465⟩,
  ⟨2979723,3318430⟩,
  ⟨2979682,3318394⟩,
  ⟨2979640,3318359⟩,
  ⟨2979598,3318324⟩,
  ⟨2979557,3318289⟩,
  ⟨2979515,3318254⟩,
  ⟨2979473,3318218⟩,
  ⟨2979432,3318183⟩,
  ⟨2979390,3318148⟩,
  ⟨2979348,3318113⟩,
  ⟨2979307,3318078⟩,
  ⟨2979265,3318042⟩,
  ⟨2979224,3318007⟩
]

theorem screenA101300Block15840_15872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15840 screenA101300Boundary15872 screenA101300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15840 screenA101300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15360_15424 : List CellEndpoint := screenA101300Rows15360_15392++screenA101300Rows15392_15424
theorem screenA101300Block15360_15424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15360 screenA101300Boundary15424 screenA101300Rows15360_15424 :=
  screenA101300Block15360_15392.append screenA101300Block15392_15424

def screenA101300Rows15424_15488 : List CellEndpoint := screenA101300Rows15424_15456++screenA101300Rows15456_15488
theorem screenA101300Block15424_15488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15424 screenA101300Boundary15488 screenA101300Rows15424_15488 :=
  screenA101300Block15424_15456.append screenA101300Block15456_15488

def screenA101300Rows15360_15488 : List CellEndpoint := screenA101300Rows15360_15424++screenA101300Rows15424_15488
theorem screenA101300Block15360_15488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15360 screenA101300Boundary15488 screenA101300Rows15360_15488 :=
  screenA101300Block15360_15424.append screenA101300Block15424_15488

def screenA101300Rows15488_15552 : List CellEndpoint := screenA101300Rows15488_15520++screenA101300Rows15520_15552
theorem screenA101300Block15488_15552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15488 screenA101300Boundary15552 screenA101300Rows15488_15552 :=
  screenA101300Block15488_15520.append screenA101300Block15520_15552

def screenA101300Rows15552_15616 : List CellEndpoint := screenA101300Rows15552_15584++screenA101300Rows15584_15616
theorem screenA101300Block15552_15616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15552 screenA101300Boundary15616 screenA101300Rows15552_15616 :=
  screenA101300Block15552_15584.append screenA101300Block15584_15616

def screenA101300Rows15488_15616 : List CellEndpoint := screenA101300Rows15488_15552++screenA101300Rows15552_15616
theorem screenA101300Block15488_15616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15488 screenA101300Boundary15616 screenA101300Rows15488_15616 :=
  screenA101300Block15488_15552.append screenA101300Block15552_15616

def screenA101300Rows15360_15616 : List CellEndpoint := screenA101300Rows15360_15488++screenA101300Rows15488_15616
theorem screenA101300Block15360_15616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15360 screenA101300Boundary15616 screenA101300Rows15360_15616 :=
  screenA101300Block15360_15488.append screenA101300Block15488_15616

def screenA101300Rows15616_15680 : List CellEndpoint := screenA101300Rows15616_15648++screenA101300Rows15648_15680
theorem screenA101300Block15616_15680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15616 screenA101300Boundary15680 screenA101300Rows15616_15680 :=
  screenA101300Block15616_15648.append screenA101300Block15648_15680

def screenA101300Rows15680_15744 : List CellEndpoint := screenA101300Rows15680_15712++screenA101300Rows15712_15744
theorem screenA101300Block15680_15744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15680 screenA101300Boundary15744 screenA101300Rows15680_15744 :=
  screenA101300Block15680_15712.append screenA101300Block15712_15744

def screenA101300Rows15616_15744 : List CellEndpoint := screenA101300Rows15616_15680++screenA101300Rows15680_15744
theorem screenA101300Block15616_15744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15616 screenA101300Boundary15744 screenA101300Rows15616_15744 :=
  screenA101300Block15616_15680.append screenA101300Block15680_15744

def screenA101300Rows15744_15808 : List CellEndpoint := screenA101300Rows15744_15776++screenA101300Rows15776_15808
theorem screenA101300Block15744_15808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15744 screenA101300Boundary15808 screenA101300Rows15744_15808 :=
  screenA101300Block15744_15776.append screenA101300Block15776_15808

def screenA101300Rows15808_15872 : List CellEndpoint := screenA101300Rows15808_15840++screenA101300Rows15840_15872
theorem screenA101300Block15808_15872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15808 screenA101300Boundary15872 screenA101300Rows15808_15872 :=
  screenA101300Block15808_15840.append screenA101300Block15840_15872

def screenA101300Rows15744_15872 : List CellEndpoint := screenA101300Rows15744_15808++screenA101300Rows15808_15872
theorem screenA101300Block15744_15872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15744 screenA101300Boundary15872 screenA101300Rows15744_15872 :=
  screenA101300Block15744_15808.append screenA101300Block15808_15872

def screenA101300Rows15616_15872 : List CellEndpoint := screenA101300Rows15616_15744++screenA101300Rows15744_15872
theorem screenA101300Block15616_15872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15616 screenA101300Boundary15872 screenA101300Rows15616_15872 :=
  screenA101300Block15616_15744.append screenA101300Block15744_15872

def screenA101300Rows15360_15872 : List CellEndpoint := screenA101300Rows15360_15616++screenA101300Rows15616_15872
theorem screenA101300Block15360_15872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15360 screenA101300Boundary15872 screenA101300Rows15360_15872 :=
  screenA101300Block15360_15616.append screenA101300Block15616_15872

end V8.RealModel.ScreenGrid
