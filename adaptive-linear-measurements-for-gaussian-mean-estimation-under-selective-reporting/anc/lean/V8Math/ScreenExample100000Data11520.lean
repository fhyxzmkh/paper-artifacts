import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows11520_11552 : List CellEndpoint := [
  ⟨3177085,3489393⟩,
  ⟨3177033,3489347⟩,
  ⟨3176980,3489300⟩,
  ⟨3176928,3489254⟩,
  ⟨3176875,3489208⟩,
  ⟨3176823,3489161⟩,
  ⟨3176771,3489115⟩,
  ⟨3176718,3489068⟩,
  ⟨3176666,3489022⟩,
  ⟨3176614,3488976⟩,
  ⟨3176561,3488929⟩,
  ⟨3176509,3488883⟩,
  ⟨3176456,3488837⟩,
  ⟨3176404,3488790⟩,
  ⟨3176352,3488744⟩,
  ⟨3176299,3488697⟩,
  ⟨3176247,3488651⟩,
  ⟨3176195,3488605⟩,
  ⟨3176142,3488558⟩,
  ⟨3176090,3488512⟩,
  ⟨3176038,3488466⟩,
  ⟨3175985,3488419⟩,
  ⟨3175933,3488373⟩,
  ⟨3175881,3488327⟩,
  ⟨3175828,3488280⟩,
  ⟨3175776,3488234⟩,
  ⟨3175724,3488188⟩,
  ⟨3175671,3488141⟩,
  ⟨3175619,3488095⟩,
  ⟨3175567,3488049⟩,
  ⟨3175515,3488003⟩,
  ⟨3175462,3487956⟩
]

theorem screenExample100000Block11520_11552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11520 screenExample100000Boundary11552 screenExample100000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11520 screenExample100000Rows11520_11552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11552_11584 : List CellEndpoint := [
  ⟨3175410,3487910⟩,
  ⟨3175358,3487864⟩,
  ⟨3175305,3487817⟩,
  ⟨3175253,3487771⟩,
  ⟨3175201,3487725⟩,
  ⟨3175149,3487679⟩,
  ⟨3175096,3487632⟩,
  ⟨3175044,3487586⟩,
  ⟨3174992,3487540⟩,
  ⟨3174939,3487493⟩,
  ⟨3174887,3487447⟩,
  ⟨3174835,3487401⟩,
  ⟨3174783,3487355⟩,
  ⟨3174730,3487308⟩,
  ⟨3174678,3487262⟩,
  ⟨3174626,3487216⟩,
  ⟨3174574,3487170⟩,
  ⟨3174521,3487124⟩,
  ⟨3174469,3487077⟩,
  ⟨3174417,3487031⟩,
  ⟨3174365,3486985⟩,
  ⟨3174313,3486939⟩,
  ⟨3174260,3486892⟩,
  ⟨3174208,3486846⟩,
  ⟨3174156,3486800⟩,
  ⟨3174104,3486754⟩,
  ⟨3174052,3486708⟩,
  ⟨3173999,3486661⟩,
  ⟨3173947,3486615⟩,
  ⟨3173895,3486569⟩,
  ⟨3173843,3486523⟩,
  ⟨3173791,3486477⟩
]

theorem screenExample100000Block11552_11584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11552 screenExample100000Boundary11584 screenExample100000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11552 screenExample100000Rows11552_11584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11584_11616 : List CellEndpoint := [
  ⟨3173738,3486430⟩,
  ⟨3173686,3486384⟩,
  ⟨3173634,3486338⟩,
  ⟨3173582,3486292⟩,
  ⟨3173530,3486246⟩,
  ⟨3173477,3486200⟩,
  ⟨3173425,3486153⟩,
  ⟨3173373,3486107⟩,
  ⟨3173321,3486061⟩,
  ⟨3173269,3486015⟩,
  ⟨3173217,3485969⟩,
  ⟨3173165,3485923⟩,
  ⟨3173112,3485876⟩,
  ⟨3173060,3485830⟩,
  ⟨3173008,3485784⟩,
  ⟨3172956,3485738⟩,
  ⟨3172904,3485692⟩,
  ⟨3172852,3485646⟩,
  ⟨3172800,3485600⟩,
  ⟨3172748,3485554⟩,
  ⟨3172695,3485507⟩,
  ⟨3172643,3485461⟩,
  ⟨3172591,3485415⟩,
  ⟨3172539,3485369⟩,
  ⟨3172487,3485323⟩,
  ⟨3172435,3485277⟩,
  ⟨3172383,3485231⟩,
  ⟨3172331,3485185⟩,
  ⟨3172279,3485139⟩,
  ⟨3172226,3485093⟩,
  ⟨3172174,3485047⟩,
  ⟨3172122,3485000⟩
]

theorem screenExample100000Block11584_11616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11584 screenExample100000Boundary11616 screenExample100000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11584 screenExample100000Rows11584_11616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11616_11648 : List CellEndpoint := [
  ⟨3172070,3484954⟩,
  ⟨3172018,3484908⟩,
  ⟨3171966,3484862⟩,
  ⟨3171914,3484816⟩,
  ⟨3171862,3484770⟩,
  ⟨3171810,3484724⟩,
  ⟨3171758,3484678⟩,
  ⟨3171706,3484632⟩,
  ⟨3171654,3484586⟩,
  ⟨3171602,3484540⟩,
  ⟨3171550,3484494⟩,
  ⟨3171498,3484448⟩,
  ⟨3171446,3484402⟩,
  ⟨3171393,3484356⟩,
  ⟨3171341,3484310⟩,
  ⟨3171289,3484264⟩,
  ⟨3171237,3484218⟩,
  ⟨3171185,3484172⟩,
  ⟨3171133,3484126⟩,
  ⟨3171081,3484080⟩,
  ⟨3171029,3484034⟩,
  ⟨3170977,3483988⟩,
  ⟨3170925,3483942⟩,
  ⟨3170873,3483896⟩,
  ⟨3170821,3483850⟩,
  ⟨3170769,3483804⟩,
  ⟨3170717,3483758⟩,
  ⟨3170665,3483712⟩,
  ⟨3170613,3483666⟩,
  ⟨3170561,3483620⟩,
  ⟨3170509,3483574⟩,
  ⟨3170457,3483528⟩
]

theorem screenExample100000Block11616_11648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11616 screenExample100000Boundary11648 screenExample100000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11616 screenExample100000Rows11616_11648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11648_11680 : List CellEndpoint := [
  ⟨3170405,3483482⟩,
  ⟨3170353,3483436⟩,
  ⟨3170301,3483390⟩,
  ⟨3170249,3483344⟩,
  ⟨3170198,3483298⟩,
  ⟨3170146,3483252⟩,
  ⟨3170094,3483206⟩,
  ⟨3170042,3483160⟩,
  ⟨3169990,3483114⟩,
  ⟨3169938,3483068⟩,
  ⟨3169886,3483022⟩,
  ⟨3169834,3482977⟩,
  ⟨3169782,3482931⟩,
  ⟨3169730,3482885⟩,
  ⟨3169678,3482839⟩,
  ⟨3169626,3482793⟩,
  ⟨3169574,3482747⟩,
  ⟨3169522,3482701⟩,
  ⟨3169470,3482655⟩,
  ⟨3169418,3482609⟩,
  ⟨3169367,3482563⟩,
  ⟨3169315,3482517⟩,
  ⟨3169263,3482472⟩,
  ⟨3169211,3482426⟩,
  ⟨3169159,3482380⟩,
  ⟨3169107,3482334⟩,
  ⟨3169055,3482288⟩,
  ⟨3169003,3482242⟩,
  ⟨3168951,3482196⟩,
  ⟨3168900,3482150⟩,
  ⟨3168848,3482105⟩,
  ⟨3168796,3482059⟩
]

theorem screenExample100000Block11648_11680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11648 screenExample100000Boundary11680 screenExample100000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11648 screenExample100000Rows11648_11680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11680_11712 : List CellEndpoint := [
  ⟨3168744,3482013⟩,
  ⟨3168692,3481967⟩,
  ⟨3168640,3481921⟩,
  ⟨3168588,3481875⟩,
  ⟨3168537,3481829⟩,
  ⟨3168485,3481784⟩,
  ⟨3168433,3481738⟩,
  ⟨3168381,3481692⟩,
  ⟨3168329,3481646⟩,
  ⟨3168277,3481600⟩,
  ⟨3168225,3481554⟩,
  ⟨3168174,3481509⟩,
  ⟨3168122,3481463⟩,
  ⟨3168070,3481417⟩,
  ⟨3168018,3481371⟩,
  ⟨3167966,3481325⟩,
  ⟨3167915,3481280⟩,
  ⟨3167863,3481234⟩,
  ⟨3167811,3481188⟩,
  ⟨3167759,3481142⟩,
  ⟨3167707,3481096⟩,
  ⟨3167656,3481051⟩,
  ⟨3167604,3481005⟩,
  ⟨3167552,3480959⟩,
  ⟨3167500,3480913⟩,
  ⟨3167448,3480868⟩,
  ⟨3167397,3480822⟩,
  ⟨3167345,3480776⟩,
  ⟨3167293,3480730⟩,
  ⟨3167241,3480685⟩,
  ⟨3167190,3480639⟩,
  ⟨3167138,3480593⟩
]

theorem screenExample100000Block11680_11712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11680 screenExample100000Boundary11712 screenExample100000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11680 screenExample100000Rows11680_11712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11712_11744 : List CellEndpoint := [
  ⟨3167086,3480547⟩,
  ⟨3167034,3480502⟩,
  ⟨3166983,3480456⟩,
  ⟨3166931,3480410⟩,
  ⟨3166879,3480364⟩,
  ⟨3166827,3480319⟩,
  ⟨3166776,3480273⟩,
  ⟨3166724,3480227⟩,
  ⟨3166672,3480181⟩,
  ⟨3166620,3480136⟩,
  ⟨3166569,3480090⟩,
  ⟨3166517,3480044⟩,
  ⟨3166465,3479999⟩,
  ⟨3166413,3479953⟩,
  ⟨3166362,3479907⟩,
  ⟨3166310,3479862⟩,
  ⟨3166258,3479816⟩,
  ⟨3166207,3479770⟩,
  ⟨3166155,3479724⟩,
  ⟨3166103,3479679⟩,
  ⟨3166051,3479633⟩,
  ⟨3166000,3479587⟩,
  ⟨3165948,3479542⟩,
  ⟨3165896,3479496⟩,
  ⟨3165845,3479450⟩,
  ⟨3165793,3479405⟩,
  ⟨3165741,3479359⟩,
  ⟨3165690,3479313⟩,
  ⟨3165638,3479268⟩,
  ⟨3165586,3479222⟩,
  ⟨3165535,3479177⟩,
  ⟨3165483,3479131⟩
]

theorem screenExample100000Block11712_11744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11712 screenExample100000Boundary11744 screenExample100000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11712 screenExample100000Rows11712_11744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11744_11776 : List CellEndpoint := [
  ⟨3165431,3479085⟩,
  ⟨3165380,3479040⟩,
  ⟨3165328,3478994⟩,
  ⟨3165276,3478948⟩,
  ⟨3165225,3478903⟩,
  ⟨3165173,3478857⟩,
  ⟨3165121,3478811⟩,
  ⟨3165070,3478766⟩,
  ⟨3165018,3478720⟩,
  ⟨3164966,3478675⟩,
  ⟨3164915,3478629⟩,
  ⟨3164863,3478583⟩,
  ⟨3164812,3478538⟩,
  ⟨3164760,3478492⟩,
  ⟨3164708,3478447⟩,
  ⟨3164657,3478401⟩,
  ⟨3164605,3478355⟩,
  ⟨3164553,3478310⟩,
  ⟨3164502,3478264⟩,
  ⟨3164450,3478219⟩,
  ⟨3164399,3478173⟩,
  ⟨3164347,3478128⟩,
  ⟨3164295,3478082⟩,
  ⟨3164244,3478036⟩,
  ⟨3164192,3477991⟩,
  ⟨3164141,3477945⟩,
  ⟨3164089,3477900⟩,
  ⟨3164038,3477854⟩,
  ⟨3163986,3477809⟩,
  ⟨3163934,3477763⟩,
  ⟨3163883,3477718⟩,
  ⟨3163831,3477672⟩
]

theorem screenExample100000Block11744_11776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11744 screenExample100000Boundary11776 screenExample100000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11744 screenExample100000Rows11744_11776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11520_11584 : List CellEndpoint := screenExample100000Rows11520_11552++screenExample100000Rows11552_11584
theorem screenExample100000Block11520_11584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11520 screenExample100000Boundary11584 screenExample100000Rows11520_11584 :=
  screenExample100000Block11520_11552.append screenExample100000Block11552_11584

def screenExample100000Rows11584_11648 : List CellEndpoint := screenExample100000Rows11584_11616++screenExample100000Rows11616_11648
theorem screenExample100000Block11584_11648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11584 screenExample100000Boundary11648 screenExample100000Rows11584_11648 :=
  screenExample100000Block11584_11616.append screenExample100000Block11616_11648

def screenExample100000Rows11520_11648 : List CellEndpoint := screenExample100000Rows11520_11584++screenExample100000Rows11584_11648
theorem screenExample100000Block11520_11648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11520 screenExample100000Boundary11648 screenExample100000Rows11520_11648 :=
  screenExample100000Block11520_11584.append screenExample100000Block11584_11648

def screenExample100000Rows11648_11712 : List CellEndpoint := screenExample100000Rows11648_11680++screenExample100000Rows11680_11712
theorem screenExample100000Block11648_11712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11648 screenExample100000Boundary11712 screenExample100000Rows11648_11712 :=
  screenExample100000Block11648_11680.append screenExample100000Block11680_11712

def screenExample100000Rows11712_11776 : List CellEndpoint := screenExample100000Rows11712_11744++screenExample100000Rows11744_11776
theorem screenExample100000Block11712_11776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11712 screenExample100000Boundary11776 screenExample100000Rows11712_11776 :=
  screenExample100000Block11712_11744.append screenExample100000Block11744_11776

def screenExample100000Rows11648_11776 : List CellEndpoint := screenExample100000Rows11648_11712++screenExample100000Rows11712_11776
theorem screenExample100000Block11648_11776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11648 screenExample100000Boundary11776 screenExample100000Rows11648_11776 :=
  screenExample100000Block11648_11712.append screenExample100000Block11712_11776

def screenExample100000Rows11520_11776 : List CellEndpoint := screenExample100000Rows11520_11648++screenExample100000Rows11648_11776
theorem screenExample100000Block11520_11776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11520 screenExample100000Boundary11776 screenExample100000Rows11520_11776 :=
  screenExample100000Block11520_11648.append screenExample100000Block11648_11776

end V8.RealModel.ScreenGrid
