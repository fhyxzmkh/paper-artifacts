import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows15360_15392 : List CellEndpoint := [
  ⟨3095923,3420789⟩,
  ⟨3095882,3420754⟩,
  ⟨3095841,3420718⟩,
  ⟨3095800,3420683⟩,
  ⟨3095759,3420648⟩,
  ⟨3095718,3420612⟩,
  ⟨3095677,3420577⟩,
  ⟨3095636,3420541⟩,
  ⟨3095594,3420506⟩,
  ⟨3095553,3420471⟩,
  ⟨3095512,3420435⟩,
  ⟨3095471,3420400⟩,
  ⟨3095430,3420364⟩,
  ⟨3095389,3420329⟩,
  ⟨3095348,3420294⟩,
  ⟨3095307,3420258⟩,
  ⟨3095266,3420223⟩,
  ⟨3095225,3420187⟩,
  ⟨3095184,3420152⟩,
  ⟨3095143,3420117⟩,
  ⟨3095102,3420081⟩,
  ⟨3095061,3420046⟩,
  ⟨3095020,3420011⟩,
  ⟨3094979,3419975⟩,
  ⟨3094938,3419940⟩,
  ⟨3094897,3419904⟩,
  ⟨3094856,3419869⟩,
  ⟨3094815,3419834⟩,
  ⟨3094774,3419798⟩,
  ⟨3094733,3419763⟩,
  ⟨3094692,3419728⟩,
  ⟨3094651,3419692⟩
]

theorem screenA135500Block15360_15392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary15392 screenA135500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15360 screenA135500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15392_15424 : List CellEndpoint := [
  ⟨3094609,3419657⟩,
  ⟨3094568,3419622⟩,
  ⟨3094527,3419586⟩,
  ⟨3094486,3419551⟩,
  ⟨3094445,3419516⟩,
  ⟨3094404,3419480⟩,
  ⟨3094363,3419445⟩,
  ⟨3094322,3419410⟩,
  ⟨3094281,3419374⟩,
  ⟨3094240,3419339⟩,
  ⟨3094199,3419304⟩,
  ⟨3094158,3419268⟩,
  ⟨3094117,3419233⟩,
  ⟨3094076,3419198⟩,
  ⟨3094035,3419162⟩,
  ⟨3093994,3419127⟩,
  ⟨3093953,3419092⟩,
  ⟨3093912,3419056⟩,
  ⟨3093871,3419021⟩,
  ⟨3093830,3418986⟩,
  ⟨3093789,3418950⟩,
  ⟨3093748,3418915⟩,
  ⟨3093707,3418880⟩,
  ⟨3093667,3418844⟩,
  ⟨3093626,3418809⟩,
  ⟨3093585,3418774⟩,
  ⟨3093544,3418739⟩,
  ⟨3093503,3418703⟩,
  ⟨3093462,3418668⟩,
  ⟨3093421,3418633⟩,
  ⟨3093380,3418597⟩,
  ⟨3093339,3418562⟩
]

theorem screenA135500Block15392_15424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15392 screenA135500Boundary15424 screenA135500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15392 screenA135500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15424_15456 : List CellEndpoint := [
  ⟨3093298,3418527⟩,
  ⟨3093257,3418491⟩,
  ⟨3093216,3418456⟩,
  ⟨3093175,3418421⟩,
  ⟨3093134,3418386⟩,
  ⟨3093093,3418350⟩,
  ⟨3093052,3418315⟩,
  ⟨3093011,3418280⟩,
  ⟨3092970,3418245⟩,
  ⟨3092929,3418209⟩,
  ⟨3092888,3418174⟩,
  ⟨3092847,3418139⟩,
  ⟨3092806,3418103⟩,
  ⟨3092766,3418068⟩,
  ⟨3092725,3418033⟩,
  ⟨3092684,3417998⟩,
  ⟨3092643,3417962⟩,
  ⟨3092602,3417927⟩,
  ⟨3092561,3417892⟩,
  ⟨3092520,3417857⟩,
  ⟨3092479,3417821⟩,
  ⟨3092438,3417786⟩,
  ⟨3092397,3417751⟩,
  ⟨3092356,3417716⟩,
  ⟨3092315,3417680⟩,
  ⟨3092275,3417645⟩,
  ⟨3092234,3417610⟩,
  ⟨3092193,3417575⟩,
  ⟨3092152,3417539⟩,
  ⟨3092111,3417504⟩,
  ⟨3092070,3417469⟩,
  ⟨3092029,3417434⟩
]

theorem screenA135500Block15424_15456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15424 screenA135500Boundary15456 screenA135500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15424 screenA135500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15456_15488 : List CellEndpoint := [
  ⟨3091988,3417399⟩,
  ⟨3091947,3417363⟩,
  ⟨3091906,3417328⟩,
  ⟨3091866,3417293⟩,
  ⟨3091825,3417258⟩,
  ⟨3091784,3417222⟩,
  ⟨3091743,3417187⟩,
  ⟨3091702,3417152⟩,
  ⟨3091661,3417117⟩,
  ⟨3091620,3417082⟩,
  ⟨3091579,3417046⟩,
  ⟨3091538,3417011⟩,
  ⟨3091498,3416976⟩,
  ⟨3091457,3416941⟩,
  ⟨3091416,3416906⟩,
  ⟨3091375,3416870⟩,
  ⟨3091334,3416835⟩,
  ⟨3091293,3416800⟩,
  ⟨3091252,3416765⟩,
  ⟨3091212,3416730⟩,
  ⟨3091171,3416694⟩,
  ⟨3091130,3416659⟩,
  ⟨3091089,3416624⟩,
  ⟨3091048,3416589⟩,
  ⟨3091007,3416554⟩,
  ⟨3090966,3416519⟩,
  ⟨3090926,3416483⟩,
  ⟨3090885,3416448⟩,
  ⟨3090844,3416413⟩,
  ⟨3090803,3416378⟩,
  ⟨3090762,3416343⟩,
  ⟨3090721,3416308⟩
]

theorem screenA135500Block15456_15488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15456 screenA135500Boundary15488 screenA135500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15456 screenA135500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15488_15520 : List CellEndpoint := [
  ⟨3090681,3416272⟩,
  ⟨3090640,3416237⟩,
  ⟨3090599,3416202⟩,
  ⟨3090558,3416167⟩,
  ⟨3090517,3416132⟩,
  ⟨3090476,3416097⟩,
  ⟨3090436,3416061⟩,
  ⟨3090395,3416026⟩,
  ⟨3090354,3415991⟩,
  ⟨3090313,3415956⟩,
  ⟨3090272,3415921⟩,
  ⟨3090231,3415886⟩,
  ⟨3090191,3415851⟩,
  ⟨3090150,3415815⟩,
  ⟨3090109,3415780⟩,
  ⟨3090068,3415745⟩,
  ⟨3090027,3415710⟩,
  ⟨3089987,3415675⟩,
  ⟨3089946,3415640⟩,
  ⟨3089905,3415605⟩,
  ⟨3089864,3415570⟩,
  ⟨3089823,3415534⟩,
  ⟨3089783,3415499⟩,
  ⟨3089742,3415464⟩,
  ⟨3089701,3415429⟩,
  ⟨3089660,3415394⟩,
  ⟨3089619,3415359⟩,
  ⟨3089579,3415324⟩,
  ⟨3089538,3415289⟩,
  ⟨3089497,3415254⟩,
  ⟨3089456,3415218⟩,
  ⟨3089415,3415183⟩
]

theorem screenA135500Block15488_15520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15488 screenA135500Boundary15520 screenA135500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15488 screenA135500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15520_15552 : List CellEndpoint := [
  ⟨3089375,3415148⟩,
  ⟨3089334,3415113⟩,
  ⟨3089293,3415078⟩,
  ⟨3089252,3415043⟩,
  ⟨3089212,3415008⟩,
  ⟨3089171,3414973⟩,
  ⟨3089130,3414938⟩,
  ⟨3089089,3414903⟩,
  ⟨3089049,3414867⟩,
  ⟨3089008,3414832⟩,
  ⟨3088967,3414797⟩,
  ⟨3088926,3414762⟩,
  ⟨3088886,3414727⟩,
  ⟨3088845,3414692⟩,
  ⟨3088804,3414657⟩,
  ⟨3088763,3414622⟩,
  ⟨3088723,3414587⟩,
  ⟨3088682,3414552⟩,
  ⟨3088641,3414517⟩,
  ⟨3088600,3414482⟩,
  ⟨3088560,3414447⟩,
  ⟨3088519,3414412⟩,
  ⟨3088478,3414376⟩,
  ⟨3088437,3414341⟩,
  ⟨3088397,3414306⟩,
  ⟨3088356,3414271⟩,
  ⟨3088315,3414236⟩,
  ⟨3088275,3414201⟩,
  ⟨3088234,3414166⟩,
  ⟨3088193,3414131⟩,
  ⟨3088152,3414096⟩,
  ⟨3088112,3414061⟩
]

theorem screenA135500Block15520_15552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15520 screenA135500Boundary15552 screenA135500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15520 screenA135500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15552_15584 : List CellEndpoint := [
  ⟨3088071,3414026⟩,
  ⟨3088030,3413991⟩,
  ⟨3087989,3413956⟩,
  ⟨3087949,3413921⟩,
  ⟨3087908,3413886⟩,
  ⟨3087867,3413851⟩,
  ⟨3087827,3413816⟩,
  ⟨3087786,3413781⟩,
  ⟨3087745,3413746⟩,
  ⟨3087705,3413711⟩,
  ⟨3087664,3413676⟩,
  ⟨3087623,3413641⟩,
  ⟨3087582,3413606⟩,
  ⟨3087542,3413571⟩,
  ⟨3087501,3413536⟩,
  ⟨3087460,3413501⟩,
  ⟨3087420,3413466⟩,
  ⟨3087379,3413431⟩,
  ⟨3087338,3413396⟩,
  ⟨3087298,3413361⟩,
  ⟨3087257,3413326⟩,
  ⟨3087216,3413291⟩,
  ⟨3087176,3413256⟩,
  ⟨3087135,3413221⟩,
  ⟨3087094,3413186⟩,
  ⟨3087054,3413151⟩,
  ⟨3087013,3413116⟩,
  ⟨3086972,3413081⟩,
  ⟨3086932,3413046⟩,
  ⟨3086891,3413011⟩,
  ⟨3086850,3412976⟩,
  ⟨3086810,3412941⟩
]

theorem screenA135500Block15552_15584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15552 screenA135500Boundary15584 screenA135500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15552 screenA135500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15584_15616 : List CellEndpoint := [
  ⟨3086769,3412906⟩,
  ⟨3086728,3412871⟩,
  ⟨3086688,3412836⟩,
  ⟨3086647,3412801⟩,
  ⟨3086606,3412766⟩,
  ⟨3086566,3412731⟩,
  ⟨3086525,3412696⟩,
  ⟨3086484,3412661⟩,
  ⟨3086444,3412626⟩,
  ⟨3086403,3412591⟩,
  ⟨3086362,3412556⟩,
  ⟨3086322,3412521⟩,
  ⟨3086281,3412486⟩,
  ⟨3086241,3412451⟩,
  ⟨3086200,3412416⟩,
  ⟨3086159,3412381⟩,
  ⟨3086119,3412346⟩,
  ⟨3086078,3412312⟩,
  ⟨3086037,3412277⟩,
  ⟨3085997,3412242⟩,
  ⟨3085956,3412207⟩,
  ⟨3085915,3412172⟩,
  ⟨3085875,3412137⟩,
  ⟨3085834,3412102⟩,
  ⟨3085794,3412067⟩,
  ⟨3085753,3412032⟩,
  ⟨3085712,3411997⟩,
  ⟨3085672,3411962⟩,
  ⟨3085631,3411927⟩,
  ⟨3085591,3411892⟩,
  ⟨3085550,3411857⟩,
  ⟨3085509,3411823⟩
]

theorem screenA135500Block15584_15616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15584 screenA135500Boundary15616 screenA135500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15584 screenA135500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15616_15648 : List CellEndpoint := [
  ⟨3085469,3411788⟩,
  ⟨3085428,3411753⟩,
  ⟨3085388,3411718⟩,
  ⟨3085347,3411683⟩,
  ⟨3085306,3411648⟩,
  ⟨3085266,3411613⟩,
  ⟨3085225,3411578⟩,
  ⟨3085185,3411543⟩,
  ⟨3085144,3411508⟩,
  ⟨3085103,3411473⟩,
  ⟨3085063,3411439⟩,
  ⟨3085022,3411404⟩,
  ⟨3084982,3411369⟩,
  ⟨3084941,3411334⟩,
  ⟨3084901,3411299⟩,
  ⟨3084860,3411264⟩,
  ⟨3084819,3411229⟩,
  ⟨3084779,3411194⟩,
  ⟨3084738,3411159⟩,
  ⟨3084698,3411125⟩,
  ⟨3084657,3411090⟩,
  ⟨3084617,3411055⟩,
  ⟨3084576,3411020⟩,
  ⟨3084535,3410985⟩,
  ⟨3084495,3410950⟩,
  ⟨3084454,3410915⟩,
  ⟨3084414,3410880⟩,
  ⟨3084373,3410846⟩,
  ⟨3084333,3410811⟩,
  ⟨3084292,3410776⟩,
  ⟨3084252,3410741⟩,
  ⟨3084211,3410706⟩
]

theorem screenA135500Block15616_15648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15616 screenA135500Boundary15648 screenA135500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15616 screenA135500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15648_15680 : List CellEndpoint := [
  ⟨3084170,3410671⟩,
  ⟨3084130,3410636⟩,
  ⟨3084089,3410602⟩,
  ⟨3084049,3410567⟩,
  ⟨3084008,3410532⟩,
  ⟨3083968,3410497⟩,
  ⟨3083927,3410462⟩,
  ⟨3083887,3410427⟩,
  ⟨3083846,3410393⟩,
  ⟨3083806,3410358⟩,
  ⟨3083765,3410323⟩,
  ⟨3083725,3410288⟩,
  ⟨3083684,3410253⟩,
  ⟨3083644,3410218⟩,
  ⟨3083603,3410184⟩,
  ⟨3083563,3410149⟩,
  ⟨3083522,3410114⟩,
  ⟨3083482,3410079⟩,
  ⟨3083441,3410044⟩,
  ⟨3083401,3410009⟩,
  ⟨3083360,3409975⟩,
  ⟨3083320,3409940⟩,
  ⟨3083279,3409905⟩,
  ⟨3083239,3409870⟩,
  ⟨3083198,3409835⟩,
  ⟨3083158,3409801⟩,
  ⟨3083117,3409766⟩,
  ⟨3083077,3409731⟩,
  ⟨3083036,3409696⟩,
  ⟨3082996,3409661⟩,
  ⟨3082955,3409627⟩,
  ⟨3082915,3409592⟩
]

theorem screenA135500Block15648_15680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15648 screenA135500Boundary15680 screenA135500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15648 screenA135500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15680_15712 : List CellEndpoint := [
  ⟨3082874,3409557⟩,
  ⟨3082834,3409522⟩,
  ⟨3082793,3409487⟩,
  ⟨3082753,3409453⟩,
  ⟨3082712,3409418⟩,
  ⟨3082672,3409383⟩,
  ⟨3082631,3409348⟩,
  ⟨3082591,3409314⟩,
  ⟨3082550,3409279⟩,
  ⟨3082510,3409244⟩,
  ⟨3082470,3409209⟩,
  ⟨3082429,3409174⟩,
  ⟨3082389,3409140⟩,
  ⟨3082348,3409105⟩,
  ⟨3082308,3409070⟩,
  ⟨3082267,3409035⟩,
  ⟨3082227,3409001⟩,
  ⟨3082186,3408966⟩,
  ⟨3082146,3408931⟩,
  ⟨3082105,3408896⟩,
  ⟨3082065,3408862⟩,
  ⟨3082025,3408827⟩,
  ⟨3081984,3408792⟩,
  ⟨3081944,3408757⟩,
  ⟨3081903,3408723⟩,
  ⟨3081863,3408688⟩,
  ⟨3081822,3408653⟩,
  ⟨3081782,3408618⟩,
  ⟨3081742,3408584⟩,
  ⟨3081701,3408549⟩,
  ⟨3081661,3408514⟩,
  ⟨3081620,3408479⟩
]

theorem screenA135500Block15680_15712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15680 screenA135500Boundary15712 screenA135500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15680 screenA135500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15712_15744 : List CellEndpoint := [
  ⟨3081580,3408445⟩,
  ⟨3081539,3408410⟩,
  ⟨3081499,3408375⟩,
  ⟨3081459,3408341⟩,
  ⟨3081418,3408306⟩,
  ⟨3081378,3408271⟩,
  ⟨3081337,3408236⟩,
  ⟨3081297,3408202⟩,
  ⟨3081257,3408167⟩,
  ⟨3081216,3408132⟩,
  ⟨3081176,3408097⟩,
  ⟨3081135,3408063⟩,
  ⟨3081095,3408028⟩,
  ⟨3081055,3407993⟩,
  ⟨3081014,3407959⟩,
  ⟨3080974,3407924⟩,
  ⟨3080933,3407889⟩,
  ⟨3080893,3407855⟩,
  ⟨3080853,3407820⟩,
  ⟨3080812,3407785⟩,
  ⟨3080772,3407750⟩,
  ⟨3080731,3407716⟩,
  ⟨3080691,3407681⟩,
  ⟨3080651,3407646⟩,
  ⟨3080610,3407612⟩,
  ⟨3080570,3407577⟩,
  ⟨3080529,3407542⟩,
  ⟨3080489,3407508⟩,
  ⟨3080449,3407473⟩,
  ⟨3080408,3407438⟩,
  ⟨3080368,3407404⟩,
  ⟨3080328,3407369⟩
]

theorem screenA135500Block15712_15744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15712 screenA135500Boundary15744 screenA135500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15712 screenA135500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15744_15776 : List CellEndpoint := [
  ⟨3080287,3407334⟩,
  ⟨3080247,3407300⟩,
  ⟨3080206,3407265⟩,
  ⟨3080166,3407230⟩,
  ⟨3080126,3407196⟩,
  ⟨3080085,3407161⟩,
  ⟨3080045,3407126⟩,
  ⟨3080005,3407092⟩,
  ⟨3079964,3407057⟩,
  ⟨3079924,3407022⟩,
  ⟨3079884,3406988⟩,
  ⟨3079843,3406953⟩,
  ⟨3079803,3406918⟩,
  ⟨3079763,3406884⟩,
  ⟨3079722,3406849⟩,
  ⟨3079682,3406814⟩,
  ⟨3079642,3406780⟩,
  ⟨3079601,3406745⟩,
  ⟨3079561,3406711⟩,
  ⟨3079521,3406676⟩,
  ⟨3079480,3406641⟩,
  ⟨3079440,3406607⟩,
  ⟨3079400,3406572⟩,
  ⟨3079359,3406537⟩,
  ⟨3079319,3406503⟩,
  ⟨3079279,3406468⟩,
  ⟨3079238,3406434⟩,
  ⟨3079198,3406399⟩,
  ⟨3079158,3406364⟩,
  ⟨3079117,3406330⟩,
  ⟨3079077,3406295⟩,
  ⟨3079037,3406260⟩
]

theorem screenA135500Block15744_15776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15744 screenA135500Boundary15776 screenA135500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15744 screenA135500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15776_15808 : List CellEndpoint := [
  ⟨3078996,3406226⟩,
  ⟨3078956,3406191⟩,
  ⟨3078916,3406157⟩,
  ⟨3078875,3406122⟩,
  ⟨3078835,3406087⟩,
  ⟨3078795,3406053⟩,
  ⟨3078755,3406018⟩,
  ⟨3078714,3405984⟩,
  ⟨3078674,3405949⟩,
  ⟨3078634,3405914⟩,
  ⟨3078593,3405880⟩,
  ⟨3078553,3405845⟩,
  ⟨3078513,3405811⟩,
  ⟨3078473,3405776⟩,
  ⟨3078432,3405742⟩,
  ⟨3078392,3405707⟩,
  ⟨3078352,3405672⟩,
  ⟨3078311,3405638⟩,
  ⟨3078271,3405603⟩,
  ⟨3078231,3405569⟩,
  ⟨3078191,3405534⟩,
  ⟨3078150,3405499⟩,
  ⟨3078110,3405465⟩,
  ⟨3078070,3405430⟩,
  ⟨3078029,3405396⟩,
  ⟨3077989,3405361⟩,
  ⟨3077949,3405327⟩,
  ⟨3077909,3405292⟩,
  ⟨3077868,3405258⟩,
  ⟨3077828,3405223⟩,
  ⟨3077788,3405188⟩,
  ⟨3077748,3405154⟩
]

theorem screenA135500Block15776_15808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15776 screenA135500Boundary15808 screenA135500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15776 screenA135500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15808_15840 : List CellEndpoint := [
  ⟨3077707,3405119⟩,
  ⟨3077667,3405085⟩,
  ⟨3077627,3405050⟩,
  ⟨3077587,3405016⟩,
  ⟨3077546,3404981⟩,
  ⟨3077506,3404947⟩,
  ⟨3077466,3404912⟩,
  ⟨3077426,3404878⟩,
  ⟨3077386,3404843⟩,
  ⟨3077345,3404808⟩,
  ⟨3077305,3404774⟩,
  ⟨3077265,3404739⟩,
  ⟨3077225,3404705⟩,
  ⟨3077184,3404670⟩,
  ⟨3077144,3404636⟩,
  ⟨3077104,3404601⟩,
  ⟨3077064,3404567⟩,
  ⟨3077024,3404532⟩,
  ⟨3076983,3404498⟩,
  ⟨3076943,3404463⟩,
  ⟨3076903,3404429⟩,
  ⟨3076863,3404394⟩,
  ⟨3076822,3404360⟩,
  ⟨3076782,3404325⟩,
  ⟨3076742,3404291⟩,
  ⟨3076702,3404256⟩,
  ⟨3076662,3404222⟩,
  ⟨3076621,3404187⟩,
  ⟨3076581,3404153⟩,
  ⟨3076541,3404118⟩,
  ⟨3076501,3404084⟩,
  ⟨3076461,3404049⟩
]

theorem screenA135500Block15808_15840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15808 screenA135500Boundary15840 screenA135500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15808 screenA135500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15840_15872 : List CellEndpoint := [
  ⟨3076420,3404015⟩,
  ⟨3076380,3403980⟩,
  ⟨3076340,3403946⟩,
  ⟨3076300,3403911⟩,
  ⟨3076260,3403877⟩,
  ⟨3076220,3403842⟩,
  ⟨3076179,3403808⟩,
  ⟨3076139,3403773⟩,
  ⟨3076099,3403739⟩,
  ⟨3076059,3403704⟩,
  ⟨3076019,3403670⟩,
  ⟨3075978,3403635⟩,
  ⟨3075938,3403601⟩,
  ⟨3075898,3403567⟩,
  ⟨3075858,3403532⟩,
  ⟨3075818,3403498⟩,
  ⟨3075778,3403463⟩,
  ⟨3075738,3403429⟩,
  ⟨3075697,3403394⟩,
  ⟨3075657,3403360⟩,
  ⟨3075617,3403325⟩,
  ⟨3075577,3403291⟩,
  ⟨3075537,3403256⟩,
  ⟨3075497,3403222⟩,
  ⟨3075456,3403188⟩,
  ⟨3075416,3403153⟩,
  ⟨3075376,3403119⟩,
  ⟨3075336,3403084⟩,
  ⟨3075296,3403050⟩,
  ⟨3075256,3403015⟩,
  ⟨3075216,3402981⟩,
  ⟨3075175,3402946⟩
]

theorem screenA135500Block15840_15872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15840 screenA135500Boundary15872 screenA135500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15840 screenA135500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15360_15424 : List CellEndpoint := screenA135500Rows15360_15392++screenA135500Rows15392_15424
theorem screenA135500Block15360_15424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary15424 screenA135500Rows15360_15424 :=
  screenA135500Block15360_15392.append screenA135500Block15392_15424

def screenA135500Rows15424_15488 : List CellEndpoint := screenA135500Rows15424_15456++screenA135500Rows15456_15488
theorem screenA135500Block15424_15488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15424 screenA135500Boundary15488 screenA135500Rows15424_15488 :=
  screenA135500Block15424_15456.append screenA135500Block15456_15488

def screenA135500Rows15360_15488 : List CellEndpoint := screenA135500Rows15360_15424++screenA135500Rows15424_15488
theorem screenA135500Block15360_15488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary15488 screenA135500Rows15360_15488 :=
  screenA135500Block15360_15424.append screenA135500Block15424_15488

def screenA135500Rows15488_15552 : List CellEndpoint := screenA135500Rows15488_15520++screenA135500Rows15520_15552
theorem screenA135500Block15488_15552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15488 screenA135500Boundary15552 screenA135500Rows15488_15552 :=
  screenA135500Block15488_15520.append screenA135500Block15520_15552

def screenA135500Rows15552_15616 : List CellEndpoint := screenA135500Rows15552_15584++screenA135500Rows15584_15616
theorem screenA135500Block15552_15616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15552 screenA135500Boundary15616 screenA135500Rows15552_15616 :=
  screenA135500Block15552_15584.append screenA135500Block15584_15616

def screenA135500Rows15488_15616 : List CellEndpoint := screenA135500Rows15488_15552++screenA135500Rows15552_15616
theorem screenA135500Block15488_15616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15488 screenA135500Boundary15616 screenA135500Rows15488_15616 :=
  screenA135500Block15488_15552.append screenA135500Block15552_15616

def screenA135500Rows15360_15616 : List CellEndpoint := screenA135500Rows15360_15488++screenA135500Rows15488_15616
theorem screenA135500Block15360_15616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary15616 screenA135500Rows15360_15616 :=
  screenA135500Block15360_15488.append screenA135500Block15488_15616

def screenA135500Rows15616_15680 : List CellEndpoint := screenA135500Rows15616_15648++screenA135500Rows15648_15680
theorem screenA135500Block15616_15680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15616 screenA135500Boundary15680 screenA135500Rows15616_15680 :=
  screenA135500Block15616_15648.append screenA135500Block15648_15680

def screenA135500Rows15680_15744 : List CellEndpoint := screenA135500Rows15680_15712++screenA135500Rows15712_15744
theorem screenA135500Block15680_15744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15680 screenA135500Boundary15744 screenA135500Rows15680_15744 :=
  screenA135500Block15680_15712.append screenA135500Block15712_15744

def screenA135500Rows15616_15744 : List CellEndpoint := screenA135500Rows15616_15680++screenA135500Rows15680_15744
theorem screenA135500Block15616_15744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15616 screenA135500Boundary15744 screenA135500Rows15616_15744 :=
  screenA135500Block15616_15680.append screenA135500Block15680_15744

def screenA135500Rows15744_15808 : List CellEndpoint := screenA135500Rows15744_15776++screenA135500Rows15776_15808
theorem screenA135500Block15744_15808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15744 screenA135500Boundary15808 screenA135500Rows15744_15808 :=
  screenA135500Block15744_15776.append screenA135500Block15776_15808

def screenA135500Rows15808_15872 : List CellEndpoint := screenA135500Rows15808_15840++screenA135500Rows15840_15872
theorem screenA135500Block15808_15872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15808 screenA135500Boundary15872 screenA135500Rows15808_15872 :=
  screenA135500Block15808_15840.append screenA135500Block15840_15872

def screenA135500Rows15744_15872 : List CellEndpoint := screenA135500Rows15744_15808++screenA135500Rows15808_15872
theorem screenA135500Block15744_15872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15744 screenA135500Boundary15872 screenA135500Rows15744_15872 :=
  screenA135500Block15744_15808.append screenA135500Block15808_15872

def screenA135500Rows15616_15872 : List CellEndpoint := screenA135500Rows15616_15744++screenA135500Rows15744_15872
theorem screenA135500Block15616_15872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15616 screenA135500Boundary15872 screenA135500Rows15616_15872 :=
  screenA135500Block15616_15744.append screenA135500Block15744_15872

def screenA135500Rows15360_15872 : List CellEndpoint := screenA135500Rows15360_15616++screenA135500Rows15616_15872
theorem screenA135500Block15360_15872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary15872 screenA135500Rows15360_15872 :=
  screenA135500Block15360_15616.append screenA135500Block15616_15872

end V8.RealModel.ScreenGrid
