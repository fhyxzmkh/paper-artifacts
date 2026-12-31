import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows14848_14880 : List CellEndpoint := [
  ⟨3381116,3679834⟩,
  ⟨3381078,3679800⟩,
  ⟨3381039,3679765⟩,
  ⟨3381000,3679731⟩,
  ⟨3380961,3679697⟩,
  ⟨3380923,3679662⟩,
  ⟨3380884,3679628⟩,
  ⟨3380845,3679594⟩,
  ⟨3380806,3679559⟩,
  ⟨3380767,3679525⟩,
  ⟨3380729,3679491⟩,
  ⟨3380690,3679456⟩,
  ⟨3380651,3679422⟩,
  ⟨3380612,3679388⟩,
  ⟨3380574,3679353⟩,
  ⟨3380535,3679319⟩,
  ⟨3380496,3679285⟩,
  ⟨3380457,3679250⟩,
  ⟨3380419,3679216⟩,
  ⟨3380380,3679182⟩,
  ⟨3380341,3679148⟩,
  ⟨3380303,3679113⟩,
  ⟨3380264,3679079⟩,
  ⟨3380225,3679045⟩,
  ⟨3380186,3679010⟩,
  ⟨3380148,3678976⟩,
  ⟨3380109,3678942⟩,
  ⟨3380070,3678907⟩,
  ⟨3380031,3678873⟩,
  ⟨3379993,3678839⟩,
  ⟨3379954,3678805⟩,
  ⟨3379915,3678770⟩
]

theorem screenA322300Block14848_14880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14848 screenA322300Boundary14880 screenA322300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14848 screenA322300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14880_14912 : List CellEndpoint := [
  ⟨3379877,3678736⟩,
  ⟨3379838,3678702⟩,
  ⟨3379799,3678667⟩,
  ⟨3379760,3678633⟩,
  ⟨3379722,3678599⟩,
  ⟨3379683,3678565⟩,
  ⟨3379644,3678530⟩,
  ⟨3379606,3678496⟩,
  ⟨3379567,3678462⟩,
  ⟨3379528,3678428⟩,
  ⟨3379489,3678393⟩,
  ⟨3379451,3678359⟩,
  ⟨3379412,3678325⟩,
  ⟨3379373,3678290⟩,
  ⟨3379335,3678256⟩,
  ⟨3379296,3678222⟩,
  ⟨3379257,3678188⟩,
  ⟨3379219,3678153⟩,
  ⟨3379180,3678119⟩,
  ⟨3379141,3678085⟩,
  ⟨3379103,3678051⟩,
  ⟨3379064,3678016⟩,
  ⟨3379025,3677982⟩,
  ⟨3378987,3677948⟩,
  ⟨3378948,3677914⟩,
  ⟨3378909,3677879⟩,
  ⟨3378871,3677845⟩,
  ⟨3378832,3677811⟩,
  ⟨3378793,3677777⟩,
  ⟨3378755,3677743⟩,
  ⟨3378716,3677708⟩,
  ⟨3378677,3677674⟩
]

theorem screenA322300Block14880_14912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14880 screenA322300Boundary14912 screenA322300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14880 screenA322300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14912_14944 : List CellEndpoint := [
  ⟨3378639,3677640⟩,
  ⟨3378600,3677606⟩,
  ⟨3378561,3677571⟩,
  ⟨3378523,3677537⟩,
  ⟨3378484,3677503⟩,
  ⟨3378445,3677469⟩,
  ⟨3378407,3677435⟩,
  ⟨3378368,3677400⟩,
  ⟨3378329,3677366⟩,
  ⟨3378291,3677332⟩,
  ⟨3378252,3677298⟩,
  ⟨3378214,3677264⟩,
  ⟨3378175,3677229⟩,
  ⟨3378136,3677195⟩,
  ⟨3378098,3677161⟩,
  ⟨3378059,3677127⟩,
  ⟨3378020,3677093⟩,
  ⟨3377982,3677058⟩,
  ⟨3377943,3677024⟩,
  ⟨3377905,3676990⟩,
  ⟨3377866,3676956⟩,
  ⟨3377827,3676922⟩,
  ⟨3377789,3676888⟩,
  ⟨3377750,3676853⟩,
  ⟨3377711,3676819⟩,
  ⟨3377673,3676785⟩,
  ⟨3377634,3676751⟩,
  ⟨3377596,3676717⟩,
  ⟨3377557,3676683⟩,
  ⟨3377518,3676648⟩,
  ⟨3377480,3676614⟩,
  ⟨3377441,3676580⟩
]

theorem screenA322300Block14912_14944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14912 screenA322300Boundary14944 screenA322300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14912 screenA322300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14944_14976 : List CellEndpoint := [
  ⟨3377403,3676546⟩,
  ⟨3377364,3676512⟩,
  ⟨3377326,3676478⟩,
  ⟨3377287,3676443⟩,
  ⟨3377248,3676409⟩,
  ⟨3377210,3676375⟩,
  ⟨3377171,3676341⟩,
  ⟨3377133,3676307⟩,
  ⟨3377094,3676273⟩,
  ⟨3377055,3676239⟩,
  ⟨3377017,3676204⟩,
  ⟨3376978,3676170⟩,
  ⟨3376940,3676136⟩,
  ⟨3376901,3676102⟩,
  ⟨3376863,3676068⟩,
  ⟨3376824,3676034⟩,
  ⟨3376786,3676000⟩,
  ⟨3376747,3675965⟩,
  ⟨3376708,3675931⟩,
  ⟨3376670,3675897⟩,
  ⟨3376631,3675863⟩,
  ⟨3376593,3675829⟩,
  ⟨3376554,3675795⟩,
  ⟨3376516,3675761⟩,
  ⟨3376477,3675727⟩,
  ⟨3376439,3675693⟩,
  ⟨3376400,3675658⟩,
  ⟨3376362,3675624⟩,
  ⟨3376323,3675590⟩,
  ⟨3376284,3675556⟩,
  ⟨3376246,3675522⟩,
  ⟨3376207,3675488⟩
]

theorem screenA322300Block14944_14976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14944 screenA322300Boundary14976 screenA322300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14944 screenA322300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14976_15008 : List CellEndpoint := [
  ⟨3376169,3675454⟩,
  ⟨3376130,3675420⟩,
  ⟨3376092,3675386⟩,
  ⟨3376053,3675352⟩,
  ⟨3376015,3675318⟩,
  ⟨3375976,3675283⟩,
  ⟨3375938,3675249⟩,
  ⟨3375899,3675215⟩,
  ⟨3375861,3675181⟩,
  ⟨3375822,3675147⟩,
  ⟨3375784,3675113⟩,
  ⟨3375745,3675079⟩,
  ⟨3375707,3675045⟩,
  ⟨3375668,3675011⟩,
  ⟨3375630,3674977⟩,
  ⟨3375591,3674943⟩,
  ⟨3375553,3674909⟩,
  ⟨3375514,3674875⟩,
  ⟨3375476,3674841⟩,
  ⟨3375437,3674806⟩,
  ⟨3375399,3674772⟩,
  ⟨3375360,3674738⟩,
  ⟨3375322,3674704⟩,
  ⟨3375283,3674670⟩,
  ⟨3375245,3674636⟩,
  ⟨3375206,3674602⟩,
  ⟨3375168,3674568⟩,
  ⟨3375129,3674534⟩,
  ⟨3375091,3674500⟩,
  ⟨3375052,3674466⟩,
  ⟨3375014,3674432⟩,
  ⟨3374975,3674398⟩
]

theorem screenA322300Block14976_15008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14976 screenA322300Boundary15008 screenA322300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14976 screenA322300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15008_15040 : List CellEndpoint := [
  ⟨3374937,3674364⟩,
  ⟨3374898,3674330⟩,
  ⟨3374860,3674296⟩,
  ⟨3374822,3674262⟩,
  ⟨3374783,3674228⟩,
  ⟨3374745,3674194⟩,
  ⟨3374706,3674160⟩,
  ⟨3374668,3674126⟩,
  ⟨3374629,3674092⟩,
  ⟨3374591,3674058⟩,
  ⟨3374552,3674024⟩,
  ⟨3374514,3673990⟩,
  ⟨3374475,3673956⟩,
  ⟨3374437,3673922⟩,
  ⟨3374399,3673888⟩,
  ⟨3374360,3673854⟩,
  ⟨3374322,3673820⟩,
  ⟨3374283,3673786⟩,
  ⟨3374245,3673752⟩,
  ⟨3374206,3673718⟩,
  ⟨3374168,3673684⟩,
  ⟨3374130,3673650⟩,
  ⟨3374091,3673616⟩,
  ⟨3374053,3673582⟩,
  ⟨3374014,3673548⟩,
  ⟨3373976,3673514⟩,
  ⟨3373938,3673480⟩,
  ⟨3373899,3673446⟩,
  ⟨3373861,3673412⟩,
  ⟨3373822,3673378⟩,
  ⟨3373784,3673344⟩,
  ⟨3373745,3673310⟩
]

theorem screenA322300Block15008_15040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15008 screenA322300Boundary15040 screenA322300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15008 screenA322300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15040_15072 : List CellEndpoint := [
  ⟨3373707,3673276⟩,
  ⟨3373669,3673242⟩,
  ⟨3373630,3673208⟩,
  ⟨3373592,3673174⟩,
  ⟨3373553,3673140⟩,
  ⟨3373515,3673106⟩,
  ⟨3373477,3673072⟩,
  ⟨3373438,3673038⟩,
  ⟨3373400,3673004⟩,
  ⟨3373362,3672970⟩,
  ⟨3373323,3672936⟩,
  ⟨3373285,3672903⟩,
  ⟨3373246,3672869⟩,
  ⟨3373208,3672835⟩,
  ⟨3373170,3672801⟩,
  ⟨3373131,3672767⟩,
  ⟨3373093,3672733⟩,
  ⟨3373054,3672699⟩,
  ⟨3373016,3672665⟩,
  ⟨3372978,3672631⟩,
  ⟨3372939,3672597⟩,
  ⟨3372901,3672563⟩,
  ⟨3372863,3672529⟩,
  ⟨3372824,3672495⟩,
  ⟨3372786,3672461⟩,
  ⟨3372748,3672428⟩,
  ⟨3372709,3672394⟩,
  ⟨3372671,3672360⟩,
  ⟨3372632,3672326⟩,
  ⟨3372594,3672292⟩,
  ⟨3372556,3672258⟩,
  ⟨3372517,3672224⟩
]

theorem screenA322300Block15040_15072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15040 screenA322300Boundary15072 screenA322300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15040 screenA322300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15072_15104 : List CellEndpoint := [
  ⟨3372479,3672190⟩,
  ⟨3372441,3672156⟩,
  ⟨3372402,3672122⟩,
  ⟨3372364,3672088⟩,
  ⟨3372326,3672055⟩,
  ⟨3372287,3672021⟩,
  ⟨3372249,3671987⟩,
  ⟨3372211,3671953⟩,
  ⟨3372172,3671919⟩,
  ⟨3372134,3671885⟩,
  ⟨3372096,3671851⟩,
  ⟨3372057,3671817⟩,
  ⟨3372019,3671783⟩,
  ⟨3371981,3671750⟩,
  ⟨3371942,3671716⟩,
  ⟨3371904,3671682⟩,
  ⟨3371866,3671648⟩,
  ⟨3371828,3671614⟩,
  ⟨3371789,3671580⟩,
  ⟨3371751,3671546⟩,
  ⟨3371713,3671513⟩,
  ⟨3371674,3671479⟩,
  ⟨3371636,3671445⟩,
  ⟨3371598,3671411⟩,
  ⟨3371559,3671377⟩,
  ⟨3371521,3671343⟩,
  ⟨3371483,3671309⟩,
  ⟨3371445,3671276⟩,
  ⟨3371406,3671242⟩,
  ⟨3371368,3671208⟩,
  ⟨3371330,3671174⟩,
  ⟨3371291,3671140⟩
]

theorem screenA322300Block15072_15104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15072 screenA322300Boundary15104 screenA322300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15072 screenA322300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15104_15136 : List CellEndpoint := [
  ⟨3371253,3671106⟩,
  ⟨3371215,3671072⟩,
  ⟨3371177,3671039⟩,
  ⟨3371138,3671005⟩,
  ⟨3371100,3670971⟩,
  ⟨3371062,3670937⟩,
  ⟨3371023,3670903⟩,
  ⟨3370985,3670869⟩,
  ⟨3370947,3670836⟩,
  ⟨3370909,3670802⟩,
  ⟨3370870,3670768⟩,
  ⟨3370832,3670734⟩,
  ⟨3370794,3670700⟩,
  ⟨3370756,3670667⟩,
  ⟨3370717,3670633⟩,
  ⟨3370679,3670599⟩,
  ⟨3370641,3670565⟩,
  ⟨3370603,3670531⟩,
  ⟨3370564,3670498⟩,
  ⟨3370526,3670464⟩,
  ⟨3370488,3670430⟩,
  ⟨3370450,3670396⟩,
  ⟨3370411,3670362⟩,
  ⟨3370373,3670329⟩,
  ⟨3370335,3670295⟩,
  ⟨3370297,3670261⟩,
  ⟨3370258,3670227⟩,
  ⟨3370220,3670193⟩,
  ⟨3370182,3670160⟩,
  ⟨3370144,3670126⟩,
  ⟨3370106,3670092⟩,
  ⟨3370067,3670058⟩
]

theorem screenA322300Block15104_15136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15104 screenA322300Boundary15136 screenA322300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15104 screenA322300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15136_15168 : List CellEndpoint := [
  ⟨3370029,3670024⟩,
  ⟨3369991,3669991⟩,
  ⟨3369953,3669957⟩,
  ⟨3369915,3669923⟩,
  ⟨3369876,3669889⟩,
  ⟨3369838,3669856⟩,
  ⟨3369800,3669822⟩,
  ⟨3369762,3669788⟩,
  ⟨3369723,3669754⟩,
  ⟨3369685,3669721⟩,
  ⟨3369647,3669687⟩,
  ⟨3369609,3669653⟩,
  ⟨3369571,3669619⟩,
  ⟨3369532,3669586⟩,
  ⟨3369494,3669552⟩,
  ⟨3369456,3669518⟩,
  ⟨3369418,3669484⟩,
  ⟨3369380,3669451⟩,
  ⟨3369342,3669417⟩,
  ⟨3369303,3669383⟩,
  ⟨3369265,3669349⟩,
  ⟨3369227,3669316⟩,
  ⟨3369189,3669282⟩,
  ⟨3369151,3669248⟩,
  ⟨3369112,3669214⟩,
  ⟨3369074,3669181⟩,
  ⟨3369036,3669147⟩,
  ⟨3368998,3669113⟩,
  ⟨3368960,3669079⟩,
  ⟨3368922,3669046⟩,
  ⟨3368883,3669012⟩,
  ⟨3368845,3668978⟩
]

theorem screenA322300Block15136_15168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15136 screenA322300Boundary15168 screenA322300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15136 screenA322300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15168_15200 : List CellEndpoint := [
  ⟨3368807,3668945⟩,
  ⟨3368769,3668911⟩,
  ⟨3368731,3668877⟩,
  ⟨3368693,3668843⟩,
  ⟨3368655,3668810⟩,
  ⟨3368616,3668776⟩,
  ⟨3368578,3668742⟩,
  ⟨3368540,3668709⟩,
  ⟨3368502,3668675⟩,
  ⟨3368464,3668641⟩,
  ⟨3368426,3668608⟩,
  ⟨3368388,3668574⟩,
  ⟨3368349,3668540⟩,
  ⟨3368311,3668507⟩,
  ⟨3368273,3668473⟩,
  ⟨3368235,3668439⟩,
  ⟨3368197,3668405⟩,
  ⟨3368159,3668372⟩,
  ⟨3368121,3668338⟩,
  ⟨3368083,3668304⟩,
  ⟨3368044,3668271⟩,
  ⟨3368006,3668237⟩,
  ⟨3367968,3668203⟩,
  ⟨3367930,3668170⟩,
  ⟨3367892,3668136⟩,
  ⟨3367854,3668102⟩,
  ⟨3367816,3668069⟩,
  ⟨3367778,3668035⟩,
  ⟨3367740,3668001⟩,
  ⟨3367701,3667968⟩,
  ⟨3367663,3667934⟩,
  ⟨3367625,3667900⟩
]

theorem screenA322300Block15168_15200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15168 screenA322300Boundary15200 screenA322300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15168 screenA322300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15200_15232 : List CellEndpoint := [
  ⟨3367587,3667867⟩,
  ⟨3367549,3667833⟩,
  ⟨3367511,3667799⟩,
  ⟨3367473,3667766⟩,
  ⟨3367435,3667732⟩,
  ⟨3367397,3667699⟩,
  ⟨3367359,3667665⟩,
  ⟨3367320,3667631⟩,
  ⟨3367282,3667598⟩,
  ⟨3367244,3667564⟩,
  ⟨3367206,3667530⟩,
  ⟨3367168,3667497⟩,
  ⟨3367130,3667463⟩,
  ⟨3367092,3667429⟩,
  ⟨3367054,3667396⟩,
  ⟨3367016,3667362⟩,
  ⟨3366978,3667329⟩,
  ⟨3366940,3667295⟩,
  ⟨3366902,3667261⟩,
  ⟨3366864,3667228⟩,
  ⟨3366826,3667194⟩,
  ⟨3366787,3667161⟩,
  ⟨3366749,3667127⟩,
  ⟨3366711,3667093⟩,
  ⟨3366673,3667060⟩,
  ⟨3366635,3667026⟩,
  ⟨3366597,3666992⟩,
  ⟨3366559,3666959⟩,
  ⟨3366521,3666925⟩,
  ⟨3366483,3666892⟩,
  ⟨3366445,3666858⟩,
  ⟨3366407,3666825⟩
]

theorem screenA322300Block15200_15232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15200 screenA322300Boundary15232 screenA322300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15200 screenA322300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15232_15264 : List CellEndpoint := [
  ⟨3366369,3666791⟩,
  ⟨3366331,3666757⟩,
  ⟨3366293,3666724⟩,
  ⟨3366255,3666690⟩,
  ⟨3366217,3666657⟩,
  ⟨3366179,3666623⟩,
  ⟨3366141,3666589⟩,
  ⟨3366103,3666556⟩,
  ⟨3366065,3666522⟩,
  ⟨3366027,3666489⟩,
  ⟨3365989,3666455⟩,
  ⟨3365951,3666422⟩,
  ⟨3365913,3666388⟩,
  ⟨3365875,3666354⟩,
  ⟨3365837,3666321⟩,
  ⟨3365799,3666287⟩,
  ⟨3365761,3666254⟩,
  ⟨3365723,3666220⟩,
  ⟨3365685,3666187⟩,
  ⟨3365647,3666153⟩,
  ⟨3365609,3666120⟩,
  ⟨3365571,3666086⟩,
  ⟨3365533,3666052⟩,
  ⟨3365495,3666019⟩,
  ⟨3365457,3665985⟩,
  ⟨3365419,3665952⟩,
  ⟨3365381,3665918⟩,
  ⟨3365343,3665885⟩,
  ⟨3365305,3665851⟩,
  ⟨3365267,3665818⟩,
  ⟨3365229,3665784⟩,
  ⟨3365191,3665751⟩
]

theorem screenA322300Block15232_15264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15232 screenA322300Boundary15264 screenA322300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15232 screenA322300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15264_15296 : List CellEndpoint := [
  ⟨3365153,3665717⟩,
  ⟨3365115,3665684⟩,
  ⟨3365077,3665650⟩,
  ⟨3365039,3665616⟩,
  ⟨3365001,3665583⟩,
  ⟨3364963,3665549⟩,
  ⟨3364925,3665516⟩,
  ⟨3364887,3665482⟩,
  ⟨3364849,3665449⟩,
  ⟨3364811,3665415⟩,
  ⟨3364773,3665382⟩,
  ⟨3364735,3665348⟩,
  ⟨3364697,3665315⟩,
  ⟨3364659,3665281⟩,
  ⟨3364621,3665248⟩,
  ⟨3364583,3665214⟩,
  ⟨3364545,3665181⟩,
  ⟨3364507,3665147⟩,
  ⟨3364469,3665114⟩,
  ⟨3364431,3665080⟩,
  ⟨3364393,3665047⟩,
  ⟨3364356,3665013⟩,
  ⟨3364318,3664980⟩,
  ⟨3364280,3664946⟩,
  ⟨3364242,3664913⟩,
  ⟨3364204,3664879⟩,
  ⟨3364166,3664846⟩,
  ⟨3364128,3664812⟩,
  ⟨3364090,3664779⟩,
  ⟨3364052,3664746⟩,
  ⟨3364014,3664712⟩,
  ⟨3363976,3664679⟩
]

theorem screenA322300Block15264_15296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15264 screenA322300Boundary15296 screenA322300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15264 screenA322300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15296_15328 : List CellEndpoint := [
  ⟨3363938,3664645⟩,
  ⟨3363900,3664612⟩,
  ⟨3363862,3664578⟩,
  ⟨3363825,3664545⟩,
  ⟨3363787,3664511⟩,
  ⟨3363749,3664478⟩,
  ⟨3363711,3664444⟩,
  ⟨3363673,3664411⟩,
  ⟨3363635,3664377⟩,
  ⟨3363597,3664344⟩,
  ⟨3363559,3664311⟩,
  ⟨3363521,3664277⟩,
  ⟨3363483,3664244⟩,
  ⟨3363446,3664210⟩,
  ⟨3363408,3664177⟩,
  ⟨3363370,3664143⟩,
  ⟨3363332,3664110⟩,
  ⟨3363294,3664076⟩,
  ⟨3363256,3664043⟩,
  ⟨3363218,3664010⟩,
  ⟨3363180,3663976⟩,
  ⟨3363143,3663943⟩,
  ⟨3363105,3663909⟩,
  ⟨3363067,3663876⟩,
  ⟨3363029,3663842⟩,
  ⟨3362991,3663809⟩,
  ⟨3362953,3663776⟩,
  ⟨3362915,3663742⟩,
  ⟨3362877,3663709⟩,
  ⟨3362840,3663675⟩,
  ⟨3362802,3663642⟩,
  ⟨3362764,3663609⟩
]

theorem screenA322300Block15296_15328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15296 screenA322300Boundary15328 screenA322300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15296 screenA322300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15328_15360 : List CellEndpoint := [
  ⟨3362726,3663575⟩,
  ⟨3362688,3663542⟩,
  ⟨3362650,3663508⟩,
  ⟨3362612,3663475⟩,
  ⟨3362575,3663442⟩,
  ⟨3362537,3663408⟩,
  ⟨3362499,3663375⟩,
  ⟨3362461,3663341⟩,
  ⟨3362423,3663308⟩,
  ⟨3362385,3663275⟩,
  ⟨3362348,3663241⟩,
  ⟨3362310,3663208⟩,
  ⟨3362272,3663174⟩,
  ⟨3362234,3663141⟩,
  ⟨3362196,3663108⟩,
  ⟨3362158,3663074⟩,
  ⟨3362121,3663041⟩,
  ⟨3362083,3663008⟩,
  ⟨3362045,3662974⟩,
  ⟨3362007,3662941⟩,
  ⟨3361969,3662907⟩,
  ⟨3361932,3662874⟩,
  ⟨3361894,3662841⟩,
  ⟨3361856,3662807⟩,
  ⟨3361818,3662774⟩,
  ⟨3361780,3662741⟩,
  ⟨3361742,3662707⟩,
  ⟨3361705,3662674⟩,
  ⟨3361667,3662641⟩,
  ⟨3361629,3662607⟩,
  ⟨3361591,3662574⟩,
  ⟨3361553,3662541⟩
]

theorem screenA322300Block15328_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15328 screenA322300Boundary15360 screenA322300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15328 screenA322300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14848_14912 : List CellEndpoint := screenA322300Rows14848_14880++screenA322300Rows14880_14912
theorem screenA322300Block14848_14912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14848 screenA322300Boundary14912 screenA322300Rows14848_14912 :=
  screenA322300Block14848_14880.append screenA322300Block14880_14912

def screenA322300Rows14912_14976 : List CellEndpoint := screenA322300Rows14912_14944++screenA322300Rows14944_14976
theorem screenA322300Block14912_14976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14912 screenA322300Boundary14976 screenA322300Rows14912_14976 :=
  screenA322300Block14912_14944.append screenA322300Block14944_14976

def screenA322300Rows14848_14976 : List CellEndpoint := screenA322300Rows14848_14912++screenA322300Rows14912_14976
theorem screenA322300Block14848_14976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14848 screenA322300Boundary14976 screenA322300Rows14848_14976 :=
  screenA322300Block14848_14912.append screenA322300Block14912_14976

def screenA322300Rows14976_15040 : List CellEndpoint := screenA322300Rows14976_15008++screenA322300Rows15008_15040
theorem screenA322300Block14976_15040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14976 screenA322300Boundary15040 screenA322300Rows14976_15040 :=
  screenA322300Block14976_15008.append screenA322300Block15008_15040

def screenA322300Rows15040_15104 : List CellEndpoint := screenA322300Rows15040_15072++screenA322300Rows15072_15104
theorem screenA322300Block15040_15104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15040 screenA322300Boundary15104 screenA322300Rows15040_15104 :=
  screenA322300Block15040_15072.append screenA322300Block15072_15104

def screenA322300Rows14976_15104 : List CellEndpoint := screenA322300Rows14976_15040++screenA322300Rows15040_15104
theorem screenA322300Block14976_15104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14976 screenA322300Boundary15104 screenA322300Rows14976_15104 :=
  screenA322300Block14976_15040.append screenA322300Block15040_15104

def screenA322300Rows14848_15104 : List CellEndpoint := screenA322300Rows14848_14976++screenA322300Rows14976_15104
theorem screenA322300Block14848_15104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14848 screenA322300Boundary15104 screenA322300Rows14848_15104 :=
  screenA322300Block14848_14976.append screenA322300Block14976_15104

def screenA322300Rows15104_15168 : List CellEndpoint := screenA322300Rows15104_15136++screenA322300Rows15136_15168
theorem screenA322300Block15104_15168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15104 screenA322300Boundary15168 screenA322300Rows15104_15168 :=
  screenA322300Block15104_15136.append screenA322300Block15136_15168

def screenA322300Rows15168_15232 : List CellEndpoint := screenA322300Rows15168_15200++screenA322300Rows15200_15232
theorem screenA322300Block15168_15232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15168 screenA322300Boundary15232 screenA322300Rows15168_15232 :=
  screenA322300Block15168_15200.append screenA322300Block15200_15232

def screenA322300Rows15104_15232 : List CellEndpoint := screenA322300Rows15104_15168++screenA322300Rows15168_15232
theorem screenA322300Block15104_15232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15104 screenA322300Boundary15232 screenA322300Rows15104_15232 :=
  screenA322300Block15104_15168.append screenA322300Block15168_15232

def screenA322300Rows15232_15296 : List CellEndpoint := screenA322300Rows15232_15264++screenA322300Rows15264_15296
theorem screenA322300Block15232_15296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15232 screenA322300Boundary15296 screenA322300Rows15232_15296 :=
  screenA322300Block15232_15264.append screenA322300Block15264_15296

def screenA322300Rows15296_15360 : List CellEndpoint := screenA322300Rows15296_15328++screenA322300Rows15328_15360
theorem screenA322300Block15296_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15296 screenA322300Boundary15360 screenA322300Rows15296_15360 :=
  screenA322300Block15296_15328.append screenA322300Block15328_15360

def screenA322300Rows15232_15360 : List CellEndpoint := screenA322300Rows15232_15296++screenA322300Rows15296_15360
theorem screenA322300Block15232_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15232 screenA322300Boundary15360 screenA322300Rows15232_15360 :=
  screenA322300Block15232_15296.append screenA322300Block15296_15360

def screenA322300Rows15104_15360 : List CellEndpoint := screenA322300Rows15104_15232++screenA322300Rows15232_15360
theorem screenA322300Block15104_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15104 screenA322300Boundary15360 screenA322300Rows15104_15360 :=
  screenA322300Block15104_15232.append screenA322300Block15232_15360

def screenA322300Rows14848_15360 : List CellEndpoint := screenA322300Rows14848_15104++screenA322300Rows15104_15360
theorem screenA322300Block14848_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14848 screenA322300Boundary15360 screenA322300Rows14848_15360 :=
  screenA322300Block14848_15104.append screenA322300Block15104_15360

end V8.RealModel.ScreenGrid
