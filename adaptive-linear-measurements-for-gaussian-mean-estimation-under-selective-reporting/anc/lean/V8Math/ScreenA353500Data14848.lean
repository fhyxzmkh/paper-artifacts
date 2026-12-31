import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows14848_14880 : List CellEndpoint := [
  ⟨3407894,3703616⟩,
  ⟨3407855,3703582⟩,
  ⟨3407817,3703548⟩,
  ⟨3407779,3703514⟩,
  ⟨3407740,3703480⟩,
  ⟨3407702,3703446⟩,
  ⟨3407664,3703411⟩,
  ⟨3407625,3703377⟩,
  ⟨3407587,3703343⟩,
  ⟨3407549,3703309⟩,
  ⟨3407510,3703275⟩,
  ⟨3407472,3703241⟩,
  ⟨3407434,3703207⟩,
  ⟨3407395,3703172⟩,
  ⟨3407357,3703138⟩,
  ⟨3407319,3703104⟩,
  ⟨3407280,3703070⟩,
  ⟨3407242,3703036⟩,
  ⟨3407204,3703002⟩,
  ⟨3407166,3702968⟩,
  ⟨3407127,3702934⟩,
  ⟨3407089,3702900⟩,
  ⟨3407051,3702865⟩,
  ⟨3407012,3702831⟩,
  ⟨3406974,3702797⟩,
  ⟨3406936,3702763⟩,
  ⟨3406897,3702729⟩,
  ⟨3406859,3702695⟩,
  ⟨3406821,3702661⟩,
  ⟨3406783,3702627⟩,
  ⟨3406744,3702593⟩,
  ⟨3406706,3702559⟩
]

theorem screenA353500Block14848_14880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14848 screenA353500Boundary14880 screenA353500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14848 screenA353500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14880_14912 : List CellEndpoint := [
  ⟨3406668,3702524⟩,
  ⟨3406629,3702490⟩,
  ⟨3406591,3702456⟩,
  ⟨3406553,3702422⟩,
  ⟨3406515,3702388⟩,
  ⟨3406476,3702354⟩,
  ⟨3406438,3702320⟩,
  ⟨3406400,3702286⟩,
  ⟨3406361,3702252⟩,
  ⟨3406323,3702218⟩,
  ⟨3406285,3702184⟩,
  ⟨3406247,3702150⟩,
  ⟨3406208,3702115⟩,
  ⟨3406170,3702081⟩,
  ⟨3406132,3702047⟩,
  ⟨3406094,3702013⟩,
  ⟨3406055,3701979⟩,
  ⟨3406017,3701945⟩,
  ⟨3405979,3701911⟩,
  ⟨3405941,3701877⟩,
  ⟨3405902,3701843⟩,
  ⟨3405864,3701809⟩,
  ⟨3405826,3701775⟩,
  ⟨3405788,3701741⟩,
  ⟨3405749,3701707⟩,
  ⟨3405711,3701673⟩,
  ⟨3405673,3701639⟩,
  ⟨3405635,3701605⟩,
  ⟨3405596,3701571⟩,
  ⟨3405558,3701537⟩,
  ⟨3405520,3701503⟩,
  ⟨3405482,3701469⟩
]

theorem screenA353500Block14880_14912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14880 screenA353500Boundary14912 screenA353500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14880 screenA353500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14912_14944 : List CellEndpoint := [
  ⟨3405443,3701435⟩,
  ⟨3405405,3701401⟩,
  ⟨3405367,3701367⟩,
  ⟨3405329,3701333⟩,
  ⟨3405291,3701299⟩,
  ⟨3405252,3701264⟩,
  ⟨3405214,3701230⟩,
  ⟨3405176,3701196⟩,
  ⟨3405138,3701162⟩,
  ⟨3405100,3701128⟩,
  ⟨3405061,3701094⟩,
  ⟨3405023,3701060⟩,
  ⟨3404985,3701026⟩,
  ⟨3404947,3700992⟩,
  ⟨3404909,3700958⟩,
  ⟨3404870,3700924⟩,
  ⟨3404832,3700890⟩,
  ⟨3404794,3700856⟩,
  ⟨3404756,3700822⟩,
  ⟨3404718,3700788⟩,
  ⟨3404679,3700754⟩,
  ⟨3404641,3700721⟩,
  ⟨3404603,3700687⟩,
  ⟨3404565,3700653⟩,
  ⟨3404527,3700619⟩,
  ⟨3404488,3700585⟩,
  ⟨3404450,3700551⟩,
  ⟨3404412,3700517⟩,
  ⟨3404374,3700483⟩,
  ⟨3404336,3700449⟩,
  ⟨3404298,3700415⟩,
  ⟨3404259,3700381⟩
]

theorem screenA353500Block14912_14944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14912 screenA353500Boundary14944 screenA353500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14912 screenA353500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14944_14976 : List CellEndpoint := [
  ⟨3404221,3700347⟩,
  ⟨3404183,3700313⟩,
  ⟨3404145,3700279⟩,
  ⟨3404107,3700245⟩,
  ⟨3404069,3700211⟩,
  ⟨3404031,3700177⟩,
  ⟨3403992,3700143⟩,
  ⟨3403954,3700109⟩,
  ⟨3403916,3700075⟩,
  ⟨3403878,3700041⟩,
  ⟨3403840,3700007⟩,
  ⟨3403802,3699973⟩,
  ⟨3403764,3699939⟩,
  ⟨3403725,3699905⟩,
  ⟨3403687,3699872⟩,
  ⟨3403649,3699838⟩,
  ⟨3403611,3699804⟩,
  ⟨3403573,3699770⟩,
  ⟨3403535,3699736⟩,
  ⟨3403497,3699702⟩,
  ⟨3403459,3699668⟩,
  ⟨3403420,3699634⟩,
  ⟨3403382,3699600⟩,
  ⟨3403344,3699566⟩,
  ⟨3403306,3699532⟩,
  ⟨3403268,3699498⟩,
  ⟨3403230,3699464⟩,
  ⟨3403192,3699431⟩,
  ⟨3403154,3699397⟩,
  ⟨3403116,3699363⟩,
  ⟨3403077,3699329⟩,
  ⟨3403039,3699295⟩
]

theorem screenA353500Block14944_14976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14944 screenA353500Boundary14976 screenA353500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14944 screenA353500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14976_15008 : List CellEndpoint := [
  ⟨3403001,3699261⟩,
  ⟨3402963,3699227⟩,
  ⟨3402925,3699193⟩,
  ⟨3402887,3699159⟩,
  ⟨3402849,3699126⟩,
  ⟨3402811,3699092⟩,
  ⟨3402773,3699058⟩,
  ⟨3402735,3699024⟩,
  ⟨3402697,3698990⟩,
  ⟨3402658,3698956⟩,
  ⟨3402620,3698922⟩,
  ⟨3402582,3698888⟩,
  ⟨3402544,3698854⟩,
  ⟨3402506,3698821⟩,
  ⟨3402468,3698787⟩,
  ⟨3402430,3698753⟩,
  ⟨3402392,3698719⟩,
  ⟨3402354,3698685⟩,
  ⟨3402316,3698651⟩,
  ⟨3402278,3698617⟩,
  ⟨3402240,3698584⟩,
  ⟨3402202,3698550⟩,
  ⟨3402164,3698516⟩,
  ⟨3402126,3698482⟩,
  ⟨3402087,3698448⟩,
  ⟨3402049,3698414⟩,
  ⟨3402011,3698380⟩,
  ⟨3401973,3698347⟩,
  ⟨3401935,3698313⟩,
  ⟨3401897,3698279⟩,
  ⟨3401859,3698245⟩,
  ⟨3401821,3698211⟩
]

theorem screenA353500Block14976_15008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14976 screenA353500Boundary15008 screenA353500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14976 screenA353500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15008_15040 : List CellEndpoint := [
  ⟨3401783,3698177⟩,
  ⟨3401745,3698144⟩,
  ⟨3401707,3698110⟩,
  ⟨3401669,3698076⟩,
  ⟨3401631,3698042⟩,
  ⟨3401593,3698008⟩,
  ⟨3401555,3697974⟩,
  ⟨3401517,3697941⟩,
  ⟨3401479,3697907⟩,
  ⟨3401441,3697873⟩,
  ⟨3401403,3697839⟩,
  ⟨3401365,3697805⟩,
  ⟨3401327,3697772⟩,
  ⟨3401289,3697738⟩,
  ⟨3401251,3697704⟩,
  ⟨3401213,3697670⟩,
  ⟨3401175,3697636⟩,
  ⟨3401137,3697602⟩,
  ⟨3401099,3697569⟩,
  ⟨3401061,3697535⟩,
  ⟨3401023,3697501⟩,
  ⟨3400985,3697467⟩,
  ⟨3400947,3697434⟩,
  ⟨3400909,3697400⟩,
  ⟨3400871,3697366⟩,
  ⟨3400833,3697332⟩,
  ⟨3400795,3697298⟩,
  ⟨3400757,3697265⟩,
  ⟨3400719,3697231⟩,
  ⟨3400681,3697197⟩,
  ⟨3400643,3697163⟩,
  ⟨3400605,3697129⟩
]

theorem screenA353500Block15008_15040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15008 screenA353500Boundary15040 screenA353500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15008 screenA353500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15040_15072 : List CellEndpoint := [
  ⟨3400567,3697096⟩,
  ⟨3400529,3697062⟩,
  ⟨3400491,3697028⟩,
  ⟨3400453,3696994⟩,
  ⟨3400415,3696961⟩,
  ⟨3400377,3696927⟩,
  ⟨3400339,3696893⟩,
  ⟨3400301,3696859⟩,
  ⟨3400263,3696826⟩,
  ⟨3400225,3696792⟩,
  ⟨3400187,3696758⟩,
  ⟨3400149,3696724⟩,
  ⟨3400111,3696691⟩,
  ⟨3400073,3696657⟩,
  ⟨3400035,3696623⟩,
  ⟨3399997,3696589⟩,
  ⟨3399960,3696556⟩,
  ⟨3399922,3696522⟩,
  ⟨3399884,3696488⟩,
  ⟨3399846,3696454⟩,
  ⟨3399808,3696421⟩,
  ⟨3399770,3696387⟩,
  ⟨3399732,3696353⟩,
  ⟨3399694,3696320⟩,
  ⟨3399656,3696286⟩,
  ⟨3399618,3696252⟩,
  ⟨3399580,3696218⟩,
  ⟨3399542,3696185⟩,
  ⟨3399504,3696151⟩,
  ⟨3399466,3696117⟩,
  ⟨3399428,3696083⟩,
  ⟨3399391,3696050⟩
]

theorem screenA353500Block15040_15072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15040 screenA353500Boundary15072 screenA353500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15040 screenA353500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15072_15104 : List CellEndpoint := [
  ⟨3399353,3696016⟩,
  ⟨3399315,3695982⟩,
  ⟨3399277,3695949⟩,
  ⟨3399239,3695915⟩,
  ⟨3399201,3695881⟩,
  ⟨3399163,3695848⟩,
  ⟨3399125,3695814⟩,
  ⟨3399087,3695780⟩,
  ⟨3399049,3695746⟩,
  ⟨3399012,3695713⟩,
  ⟨3398974,3695679⟩,
  ⟨3398936,3695645⟩,
  ⟨3398898,3695612⟩,
  ⟨3398860,3695578⟩,
  ⟨3398822,3695544⟩,
  ⟨3398784,3695511⟩,
  ⟨3398746,3695477⟩,
  ⟨3398708,3695443⟩,
  ⟨3398671,3695410⟩,
  ⟨3398633,3695376⟩,
  ⟨3398595,3695342⟩,
  ⟨3398557,3695309⟩,
  ⟨3398519,3695275⟩,
  ⟨3398481,3695241⟩,
  ⟨3398443,3695208⟩,
  ⟨3398405,3695174⟩,
  ⟨3398368,3695140⟩,
  ⟨3398330,3695107⟩,
  ⟨3398292,3695073⟩,
  ⟨3398254,3695039⟩,
  ⟨3398216,3695006⟩,
  ⟨3398178,3694972⟩
]

theorem screenA353500Block15072_15104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15072 screenA353500Boundary15104 screenA353500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15072 screenA353500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15104_15136 : List CellEndpoint := [
  ⟨3398140,3694938⟩,
  ⟨3398103,3694905⟩,
  ⟨3398065,3694871⟩,
  ⟨3398027,3694837⟩,
  ⟨3397989,3694804⟩,
  ⟨3397951,3694770⟩,
  ⟨3397913,3694737⟩,
  ⟨3397876,3694703⟩,
  ⟨3397838,3694669⟩,
  ⟨3397800,3694636⟩,
  ⟨3397762,3694602⟩,
  ⟨3397724,3694568⟩,
  ⟨3397686,3694535⟩,
  ⟨3397649,3694501⟩,
  ⟨3397611,3694468⟩,
  ⟨3397573,3694434⟩,
  ⟨3397535,3694400⟩,
  ⟨3397497,3694367⟩,
  ⟨3397460,3694333⟩,
  ⟨3397422,3694300⟩,
  ⟨3397384,3694266⟩,
  ⟨3397346,3694232⟩,
  ⟨3397308,3694199⟩,
  ⟨3397270,3694165⟩,
  ⟨3397233,3694132⟩,
  ⟨3397195,3694098⟩,
  ⟨3397157,3694064⟩,
  ⟨3397119,3694031⟩,
  ⟨3397081,3693997⟩,
  ⟨3397044,3693964⟩,
  ⟨3397006,3693930⟩,
  ⟨3396968,3693896⟩
]

theorem screenA353500Block15104_15136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15104 screenA353500Boundary15136 screenA353500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15104 screenA353500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15136_15168 : List CellEndpoint := [
  ⟨3396930,3693863⟩,
  ⟨3396892,3693829⟩,
  ⟨3396855,3693796⟩,
  ⟨3396817,3693762⟩,
  ⟨3396779,3693728⟩,
  ⟨3396741,3693695⟩,
  ⟨3396704,3693661⟩,
  ⟨3396666,3693628⟩,
  ⟨3396628,3693594⟩,
  ⟨3396590,3693561⟩,
  ⟨3396552,3693527⟩,
  ⟨3396515,3693493⟩,
  ⟨3396477,3693460⟩,
  ⟨3396439,3693426⟩,
  ⟨3396401,3693393⟩,
  ⟨3396364,3693359⟩,
  ⟨3396326,3693326⟩,
  ⟨3396288,3693292⟩,
  ⟨3396250,3693259⟩,
  ⟨3396213,3693225⟩,
  ⟨3396175,3693192⟩,
  ⟨3396137,3693158⟩,
  ⟨3396099,3693124⟩,
  ⟨3396062,3693091⟩,
  ⟨3396024,3693057⟩,
  ⟨3395986,3693024⟩,
  ⟨3395948,3692990⟩,
  ⟨3395911,3692957⟩,
  ⟨3395873,3692923⟩,
  ⟨3395835,3692890⟩,
  ⟨3395797,3692856⟩,
  ⟨3395760,3692823⟩
]

theorem screenA353500Block15136_15168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15136 screenA353500Boundary15168 screenA353500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15136 screenA353500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15168_15200 : List CellEndpoint := [
  ⟨3395722,3692789⟩,
  ⟨3395684,3692756⟩,
  ⟨3395646,3692722⟩,
  ⟨3395609,3692689⟩,
  ⟨3395571,3692655⟩,
  ⟨3395533,3692622⟩,
  ⟨3395495,3692588⟩,
  ⟨3395458,3692555⟩,
  ⟨3395420,3692521⟩,
  ⟨3395382,3692488⟩,
  ⟨3395345,3692454⟩,
  ⟨3395307,3692421⟩,
  ⟨3395269,3692387⟩,
  ⟨3395231,3692354⟩,
  ⟨3395194,3692320⟩,
  ⟨3395156,3692287⟩,
  ⟨3395118,3692253⟩,
  ⟨3395081,3692220⟩,
  ⟨3395043,3692186⟩,
  ⟨3395005,3692153⟩,
  ⟨3394968,3692119⟩,
  ⟨3394930,3692086⟩,
  ⟨3394892,3692052⟩,
  ⟨3394855,3692019⟩,
  ⟨3394817,3691985⟩,
  ⟨3394779,3691952⟩,
  ⟨3394741,3691918⟩,
  ⟨3394704,3691885⟩,
  ⟨3394666,3691851⟩,
  ⟨3394628,3691818⟩,
  ⟨3394591,3691784⟩,
  ⟨3394553,3691751⟩
]

theorem screenA353500Block15168_15200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15168 screenA353500Boundary15200 screenA353500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15168 screenA353500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15200_15232 : List CellEndpoint := [
  ⟨3394515,3691717⟩,
  ⟨3394478,3691684⟩,
  ⟨3394440,3691651⟩,
  ⟨3394402,3691617⟩,
  ⟨3394365,3691584⟩,
  ⟨3394327,3691550⟩,
  ⟨3394289,3691517⟩,
  ⟨3394252,3691483⟩,
  ⟨3394214,3691450⟩,
  ⟨3394176,3691416⟩,
  ⟨3394139,3691383⟩,
  ⟨3394101,3691350⟩,
  ⟨3394064,3691316⟩,
  ⟨3394026,3691283⟩,
  ⟨3393988,3691249⟩,
  ⟨3393951,3691216⟩,
  ⟨3393913,3691182⟩,
  ⟨3393875,3691149⟩,
  ⟨3393838,3691116⟩,
  ⟨3393800,3691082⟩,
  ⟨3393762,3691049⟩,
  ⟨3393725,3691015⟩,
  ⟨3393687,3690982⟩,
  ⟨3393650,3690948⟩,
  ⟨3393612,3690915⟩,
  ⟨3393574,3690882⟩,
  ⟨3393537,3690848⟩,
  ⟨3393499,3690815⟩,
  ⟨3393461,3690781⟩,
  ⟨3393424,3690748⟩,
  ⟨3393386,3690715⟩,
  ⟨3393349,3690681⟩
]

theorem screenA353500Block15200_15232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15200 screenA353500Boundary15232 screenA353500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15200 screenA353500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15232_15264 : List CellEndpoint := [
  ⟨3393311,3690648⟩,
  ⟨3393273,3690614⟩,
  ⟨3393236,3690581⟩,
  ⟨3393198,3690548⟩,
  ⟨3393161,3690514⟩,
  ⟨3393123,3690481⟩,
  ⟨3393085,3690447⟩,
  ⟨3393048,3690414⟩,
  ⟨3393010,3690381⟩,
  ⟨3392973,3690347⟩,
  ⟨3392935,3690314⟩,
  ⟨3392897,3690281⟩,
  ⟨3392860,3690247⟩,
  ⟨3392822,3690214⟩,
  ⟨3392785,3690180⟩,
  ⟨3392747,3690147⟩,
  ⟨3392710,3690114⟩,
  ⟨3392672,3690080⟩,
  ⟨3392634,3690047⟩,
  ⟨3392597,3690014⟩,
  ⟨3392559,3689980⟩,
  ⟨3392522,3689947⟩,
  ⟨3392484,3689914⟩,
  ⟨3392447,3689880⟩,
  ⟨3392409,3689847⟩,
  ⟨3392371,3689813⟩,
  ⟨3392334,3689780⟩,
  ⟨3392296,3689747⟩,
  ⟨3392259,3689713⟩,
  ⟨3392221,3689680⟩,
  ⟨3392184,3689647⟩,
  ⟨3392146,3689613⟩
]

theorem screenA353500Block15232_15264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15232 screenA353500Boundary15264 screenA353500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15232 screenA353500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15264_15296 : List CellEndpoint := [
  ⟨3392109,3689580⟩,
  ⟨3392071,3689547⟩,
  ⟨3392033,3689513⟩,
  ⟨3391996,3689480⟩,
  ⟨3391958,3689447⟩,
  ⟨3391921,3689413⟩,
  ⟨3391883,3689380⟩,
  ⟨3391846,3689347⟩,
  ⟨3391808,3689313⟩,
  ⟨3391771,3689280⟩,
  ⟨3391733,3689247⟩,
  ⟨3391696,3689214⟩,
  ⟨3391658,3689180⟩,
  ⟨3391621,3689147⟩,
  ⟨3391583,3689114⟩,
  ⟨3391546,3689080⟩,
  ⟨3391508,3689047⟩,
  ⟨3391471,3689014⟩,
  ⟨3391433,3688980⟩,
  ⟨3391395,3688947⟩,
  ⟨3391358,3688914⟩,
  ⟨3391320,3688880⟩,
  ⟨3391283,3688847⟩,
  ⟨3391245,3688814⟩,
  ⟨3391208,3688781⟩,
  ⟨3391170,3688747⟩,
  ⟨3391133,3688714⟩,
  ⟨3391095,3688681⟩,
  ⟨3391058,3688647⟩,
  ⟨3391020,3688614⟩,
  ⟨3390983,3688581⟩,
  ⟨3390945,3688548⟩
]

theorem screenA353500Block15264_15296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15264 screenA353500Boundary15296 screenA353500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15264 screenA353500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15296_15328 : List CellEndpoint := [
  ⟨3390908,3688514⟩,
  ⟨3390870,3688481⟩,
  ⟨3390833,3688448⟩,
  ⟨3390795,3688415⟩,
  ⟨3390758,3688381⟩,
  ⟨3390720,3688348⟩,
  ⟨3390683,3688315⟩,
  ⟨3390646,3688281⟩,
  ⟨3390608,3688248⟩,
  ⟨3390571,3688215⟩,
  ⟨3390533,3688182⟩,
  ⟨3390496,3688148⟩,
  ⟨3390458,3688115⟩,
  ⟨3390421,3688082⟩,
  ⟨3390383,3688049⟩,
  ⟨3390346,3688015⟩,
  ⟨3390308,3687982⟩,
  ⟨3390271,3687949⟩,
  ⟨3390233,3687916⟩,
  ⟨3390196,3687882⟩,
  ⟨3390158,3687849⟩,
  ⟨3390121,3687816⟩,
  ⟨3390084,3687783⟩,
  ⟨3390046,3687750⟩,
  ⟨3390009,3687716⟩,
  ⟨3389971,3687683⟩,
  ⟨3389934,3687650⟩,
  ⟨3389896,3687617⟩,
  ⟨3389859,3687583⟩,
  ⟨3389821,3687550⟩,
  ⟨3389784,3687517⟩,
  ⟨3389747,3687484⟩
]

theorem screenA353500Block15296_15328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15296 screenA353500Boundary15328 screenA353500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15296 screenA353500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15328_15360 : List CellEndpoint := [
  ⟨3389709,3687451⟩,
  ⟨3389672,3687417⟩,
  ⟨3389634,3687384⟩,
  ⟨3389597,3687351⟩,
  ⟨3389559,3687318⟩,
  ⟨3389522,3687284⟩,
  ⟨3389485,3687251⟩,
  ⟨3389447,3687218⟩,
  ⟨3389410,3687185⟩,
  ⟨3389372,3687152⟩,
  ⟨3389335,3687118⟩,
  ⟨3389297,3687085⟩,
  ⟨3389260,3687052⟩,
  ⟨3389223,3687019⟩,
  ⟨3389185,3686986⟩,
  ⟨3389148,3686953⟩,
  ⟨3389110,3686919⟩,
  ⟨3389073,3686886⟩,
  ⟨3389036,3686853⟩,
  ⟨3388998,3686820⟩,
  ⟨3388961,3686787⟩,
  ⟨3388923,3686753⟩,
  ⟨3388886,3686720⟩,
  ⟨3388849,3686687⟩,
  ⟨3388811,3686654⟩,
  ⟨3388774,3686621⟩,
  ⟨3388736,3686588⟩,
  ⟨3388699,3686554⟩,
  ⟨3388662,3686521⟩,
  ⟨3388624,3686488⟩,
  ⟨3388587,3686455⟩,
  ⟨3388550,3686422⟩
]

theorem screenA353500Block15328_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15328 screenA353500Boundary15360 screenA353500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15328 screenA353500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14848_14912 : List CellEndpoint := screenA353500Rows14848_14880++screenA353500Rows14880_14912
theorem screenA353500Block14848_14912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14848 screenA353500Boundary14912 screenA353500Rows14848_14912 :=
  screenA353500Block14848_14880.append screenA353500Block14880_14912

def screenA353500Rows14912_14976 : List CellEndpoint := screenA353500Rows14912_14944++screenA353500Rows14944_14976
theorem screenA353500Block14912_14976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14912 screenA353500Boundary14976 screenA353500Rows14912_14976 :=
  screenA353500Block14912_14944.append screenA353500Block14944_14976

def screenA353500Rows14848_14976 : List CellEndpoint := screenA353500Rows14848_14912++screenA353500Rows14912_14976
theorem screenA353500Block14848_14976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14848 screenA353500Boundary14976 screenA353500Rows14848_14976 :=
  screenA353500Block14848_14912.append screenA353500Block14912_14976

def screenA353500Rows14976_15040 : List CellEndpoint := screenA353500Rows14976_15008++screenA353500Rows15008_15040
theorem screenA353500Block14976_15040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14976 screenA353500Boundary15040 screenA353500Rows14976_15040 :=
  screenA353500Block14976_15008.append screenA353500Block15008_15040

def screenA353500Rows15040_15104 : List CellEndpoint := screenA353500Rows15040_15072++screenA353500Rows15072_15104
theorem screenA353500Block15040_15104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15040 screenA353500Boundary15104 screenA353500Rows15040_15104 :=
  screenA353500Block15040_15072.append screenA353500Block15072_15104

def screenA353500Rows14976_15104 : List CellEndpoint := screenA353500Rows14976_15040++screenA353500Rows15040_15104
theorem screenA353500Block14976_15104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14976 screenA353500Boundary15104 screenA353500Rows14976_15104 :=
  screenA353500Block14976_15040.append screenA353500Block15040_15104

def screenA353500Rows14848_15104 : List CellEndpoint := screenA353500Rows14848_14976++screenA353500Rows14976_15104
theorem screenA353500Block14848_15104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14848 screenA353500Boundary15104 screenA353500Rows14848_15104 :=
  screenA353500Block14848_14976.append screenA353500Block14976_15104

def screenA353500Rows15104_15168 : List CellEndpoint := screenA353500Rows15104_15136++screenA353500Rows15136_15168
theorem screenA353500Block15104_15168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15104 screenA353500Boundary15168 screenA353500Rows15104_15168 :=
  screenA353500Block15104_15136.append screenA353500Block15136_15168

def screenA353500Rows15168_15232 : List CellEndpoint := screenA353500Rows15168_15200++screenA353500Rows15200_15232
theorem screenA353500Block15168_15232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15168 screenA353500Boundary15232 screenA353500Rows15168_15232 :=
  screenA353500Block15168_15200.append screenA353500Block15200_15232

def screenA353500Rows15104_15232 : List CellEndpoint := screenA353500Rows15104_15168++screenA353500Rows15168_15232
theorem screenA353500Block15104_15232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15104 screenA353500Boundary15232 screenA353500Rows15104_15232 :=
  screenA353500Block15104_15168.append screenA353500Block15168_15232

def screenA353500Rows15232_15296 : List CellEndpoint := screenA353500Rows15232_15264++screenA353500Rows15264_15296
theorem screenA353500Block15232_15296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15232 screenA353500Boundary15296 screenA353500Rows15232_15296 :=
  screenA353500Block15232_15264.append screenA353500Block15264_15296

def screenA353500Rows15296_15360 : List CellEndpoint := screenA353500Rows15296_15328++screenA353500Rows15328_15360
theorem screenA353500Block15296_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15296 screenA353500Boundary15360 screenA353500Rows15296_15360 :=
  screenA353500Block15296_15328.append screenA353500Block15328_15360

def screenA353500Rows15232_15360 : List CellEndpoint := screenA353500Rows15232_15296++screenA353500Rows15296_15360
theorem screenA353500Block15232_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15232 screenA353500Boundary15360 screenA353500Rows15232_15360 :=
  screenA353500Block15232_15296.append screenA353500Block15296_15360

def screenA353500Rows15104_15360 : List CellEndpoint := screenA353500Rows15104_15232++screenA353500Rows15232_15360
theorem screenA353500Block15104_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15104 screenA353500Boundary15360 screenA353500Rows15104_15360 :=
  screenA353500Block15104_15232.append screenA353500Block15232_15360

def screenA353500Rows14848_15360 : List CellEndpoint := screenA353500Rows14848_15104++screenA353500Rows15104_15360
theorem screenA353500Block14848_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14848 screenA353500Boundary15360 screenA353500Rows14848_15360 :=
  screenA353500Block14848_15104.append screenA353500Block15104_15360

end V8.RealModel.ScreenGrid
