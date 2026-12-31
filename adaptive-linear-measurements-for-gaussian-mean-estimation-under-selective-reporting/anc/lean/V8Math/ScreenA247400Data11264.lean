import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows11264_11296 : List CellEndpoint := [
  ⟨3460311,3749111⟩,
  ⟨3460262,3749067⟩,
  ⟨3460213,3749022⟩,
  ⟨3460164,3748978⟩,
  ⟨3460115,3748933⟩,
  ⟨3460066,3748889⟩,
  ⟨3460016,3748844⟩,
  ⟨3459967,3748799⟩,
  ⟨3459918,3748755⟩,
  ⟨3459869,3748710⟩,
  ⟨3459820,3748666⟩,
  ⟨3459771,3748621⟩,
  ⟨3459722,3748577⟩,
  ⟨3459673,3748533⟩,
  ⟨3459624,3748488⟩,
  ⟨3459575,3748444⟩,
  ⟨3459526,3748399⟩,
  ⟨3459477,3748355⟩,
  ⟨3459428,3748310⟩,
  ⟨3459378,3748266⟩,
  ⟨3459329,3748221⟩,
  ⟨3459280,3748177⟩,
  ⟨3459231,3748132⟩,
  ⟨3459182,3748088⟩,
  ⟨3459133,3748043⟩,
  ⟨3459084,3747999⟩,
  ⟨3459035,3747954⟩,
  ⟨3458986,3747910⟩,
  ⟨3458937,3747866⟩,
  ⟨3458888,3747821⟩,
  ⟨3458839,3747777⟩,
  ⟨3458790,3747732⟩
]

theorem screenA247400Block11264_11296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary11296 screenA247400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11264 screenA247400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11296_11328 : List CellEndpoint := [
  ⟨3458741,3747688⟩,
  ⟨3458692,3747643⟩,
  ⟨3458643,3747599⟩,
  ⟨3458594,3747555⟩,
  ⟨3458545,3747510⟩,
  ⟨3458496,3747466⟩,
  ⟨3458447,3747421⟩,
  ⟨3458398,3747377⟩,
  ⟨3458349,3747333⟩,
  ⟨3458300,3747288⟩,
  ⟨3458251,3747244⟩,
  ⟨3458202,3747199⟩,
  ⟨3458153,3747155⟩,
  ⟨3458104,3747111⟩,
  ⟨3458055,3747066⟩,
  ⟨3458006,3747022⟩,
  ⟨3457957,3746978⟩,
  ⟨3457908,3746933⟩,
  ⟨3457859,3746889⟩,
  ⟨3457810,3746844⟩,
  ⟨3457761,3746800⟩,
  ⟨3457712,3746756⟩,
  ⟨3457664,3746711⟩,
  ⟨3457615,3746667⟩,
  ⟨3457566,3746623⟩,
  ⟨3457517,3746578⟩,
  ⟨3457468,3746534⟩,
  ⟨3457419,3746490⟩,
  ⟨3457370,3746445⟩,
  ⟨3457321,3746401⟩,
  ⟨3457272,3746357⟩,
  ⟨3457223,3746312⟩
]

theorem screenA247400Block11296_11328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11296 screenA247400Boundary11328 screenA247400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11296 screenA247400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11328_11360 : List CellEndpoint := [
  ⟨3457174,3746268⟩,
  ⟨3457125,3746224⟩,
  ⟨3457077,3746179⟩,
  ⟨3457028,3746135⟩,
  ⟨3456979,3746091⟩,
  ⟨3456930,3746047⟩,
  ⟨3456881,3746002⟩,
  ⟨3456832,3745958⟩,
  ⟨3456783,3745914⟩,
  ⟨3456734,3745869⟩,
  ⟨3456686,3745825⟩,
  ⟨3456637,3745781⟩,
  ⟨3456588,3745737⟩,
  ⟨3456539,3745692⟩,
  ⟨3456490,3745648⟩,
  ⟨3456441,3745604⟩,
  ⟨3456392,3745560⟩,
  ⟨3456344,3745515⟩,
  ⟨3456295,3745471⟩,
  ⟨3456246,3745427⟩,
  ⟨3456197,3745383⟩,
  ⟨3456148,3745338⟩,
  ⟨3456099,3745294⟩,
  ⟨3456051,3745250⟩,
  ⟨3456002,3745206⟩,
  ⟨3455953,3745161⟩,
  ⟨3455904,3745117⟩,
  ⟨3455855,3745073⟩,
  ⟨3455806,3745029⟩,
  ⟨3455758,3744984⟩,
  ⟨3455709,3744940⟩,
  ⟨3455660,3744896⟩
]

theorem screenA247400Block11328_11360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11328 screenA247400Boundary11360 screenA247400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11328 screenA247400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11360_11392 : List CellEndpoint := [
  ⟨3455611,3744852⟩,
  ⟨3455562,3744808⟩,
  ⟨3455514,3744763⟩,
  ⟨3455465,3744719⟩,
  ⟨3455416,3744675⟩,
  ⟨3455367,3744631⟩,
  ⟨3455319,3744587⟩,
  ⟨3455270,3744543⟩,
  ⟨3455221,3744498⟩,
  ⟨3455172,3744454⟩,
  ⟨3455124,3744410⟩,
  ⟨3455075,3744366⟩,
  ⟨3455026,3744322⟩,
  ⟨3454977,3744278⟩,
  ⟨3454929,3744233⟩,
  ⟨3454880,3744189⟩,
  ⟨3454831,3744145⟩,
  ⟨3454782,3744101⟩,
  ⟨3454734,3744057⟩,
  ⟨3454685,3744013⟩,
  ⟨3454636,3743969⟩,
  ⟨3454587,3743924⟩,
  ⟨3454539,3743880⟩,
  ⟨3454490,3743836⟩,
  ⟨3454441,3743792⟩,
  ⟨3454393,3743748⟩,
  ⟨3454344,3743704⟩,
  ⟨3454295,3743660⟩,
  ⟨3454246,3743616⟩,
  ⟨3454198,3743571⟩,
  ⟨3454149,3743527⟩,
  ⟨3454100,3743483⟩
]

theorem screenA247400Block11360_11392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11360 screenA247400Boundary11392 screenA247400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11360 screenA247400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11392_11424 : List CellEndpoint := [
  ⟨3454052,3743439⟩,
  ⟨3454003,3743395⟩,
  ⟨3453954,3743351⟩,
  ⟨3453906,3743307⟩,
  ⟨3453857,3743263⟩,
  ⟨3453808,3743219⟩,
  ⟨3453760,3743175⟩,
  ⟨3453711,3743131⟩,
  ⟨3453662,3743087⟩,
  ⟨3453614,3743042⟩,
  ⟨3453565,3742998⟩,
  ⟨3453516,3742954⟩,
  ⟨3453468,3742910⟩,
  ⟨3453419,3742866⟩,
  ⟨3453371,3742822⟩,
  ⟨3453322,3742778⟩,
  ⟨3453273,3742734⟩,
  ⟨3453225,3742690⟩,
  ⟨3453176,3742646⟩,
  ⟨3453127,3742602⟩,
  ⟨3453079,3742558⟩,
  ⟨3453030,3742514⟩,
  ⟨3452982,3742470⟩,
  ⟨3452933,3742426⟩,
  ⟨3452884,3742382⟩,
  ⟨3452836,3742338⟩,
  ⟨3452787,3742294⟩,
  ⟨3452738,3742250⟩,
  ⟨3452690,3742206⟩,
  ⟨3452641,3742162⟩,
  ⟨3452593,3742118⟩,
  ⟨3452544,3742074⟩
]

theorem screenA247400Block11392_11424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11392 screenA247400Boundary11424 screenA247400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11392 screenA247400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11424_11456 : List CellEndpoint := [
  ⟨3452495,3742030⟩,
  ⟨3452447,3741986⟩,
  ⟨3452398,3741942⟩,
  ⟨3452350,3741898⟩,
  ⟨3452301,3741854⟩,
  ⟨3452253,3741810⟩,
  ⟨3452204,3741766⟩,
  ⟨3452155,3741722⟩,
  ⟨3452107,3741678⟩,
  ⟨3452058,3741634⟩,
  ⟨3452010,3741590⟩,
  ⟨3451961,3741546⟩,
  ⟨3451913,3741502⟩,
  ⟨3451864,3741458⟩,
  ⟨3451816,3741414⟩,
  ⟨3451767,3741371⟩,
  ⟨3451719,3741327⟩,
  ⟨3451670,3741283⟩,
  ⟨3451622,3741239⟩,
  ⟨3451573,3741195⟩,
  ⟨3451524,3741151⟩,
  ⟨3451476,3741107⟩,
  ⟨3451427,3741063⟩,
  ⟨3451379,3741019⟩,
  ⟨3451330,3740975⟩,
  ⟨3451282,3740931⟩,
  ⟨3451233,3740887⟩,
  ⟨3451185,3740844⟩,
  ⟨3451136,3740800⟩,
  ⟨3451088,3740756⟩,
  ⟨3451039,3740712⟩,
  ⟨3450991,3740668⟩
]

theorem screenA247400Block11424_11456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11424 screenA247400Boundary11456 screenA247400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11424 screenA247400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11456_11488 : List CellEndpoint := [
  ⟨3450943,3740624⟩,
  ⟨3450894,3740580⟩,
  ⟨3450846,3740536⟩,
  ⟨3450797,3740493⟩,
  ⟨3450749,3740449⟩,
  ⟨3450700,3740405⟩,
  ⟨3450652,3740361⟩,
  ⟨3450603,3740317⟩,
  ⟨3450555,3740273⟩,
  ⟨3450506,3740229⟩,
  ⟨3450458,3740186⟩,
  ⟨3450409,3740142⟩,
  ⟨3450361,3740098⟩,
  ⟨3450313,3740054⟩,
  ⟨3450264,3740010⟩,
  ⟨3450216,3739966⟩,
  ⟨3450167,3739923⟩,
  ⟨3450119,3739879⟩,
  ⟨3450070,3739835⟩,
  ⟨3450022,3739791⟩,
  ⟨3449974,3739747⟩,
  ⟨3449925,3739704⟩,
  ⟨3449877,3739660⟩,
  ⟨3449828,3739616⟩,
  ⟨3449780,3739572⟩,
  ⟨3449732,3739528⟩,
  ⟨3449683,3739485⟩,
  ⟨3449635,3739441⟩,
  ⟨3449586,3739397⟩,
  ⟨3449538,3739353⟩,
  ⟨3449490,3739309⟩,
  ⟨3449441,3739266⟩
]

theorem screenA247400Block11456_11488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11456 screenA247400Boundary11488 screenA247400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11456 screenA247400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11488_11520 : List CellEndpoint := [
  ⟨3449393,3739222⟩,
  ⟨3449345,3739178⟩,
  ⟨3449296,3739134⟩,
  ⟨3449248,3739091⟩,
  ⟨3449200,3739047⟩,
  ⟨3449151,3739003⟩,
  ⟨3449103,3738959⟩,
  ⟨3449054,3738916⟩,
  ⟨3449006,3738872⟩,
  ⟨3448958,3738828⟩,
  ⟨3448909,3738784⟩,
  ⟨3448861,3738741⟩,
  ⟨3448813,3738697⟩,
  ⟨3448764,3738653⟩,
  ⟨3448716,3738609⟩,
  ⟨3448668,3738566⟩,
  ⟨3448620,3738522⟩,
  ⟨3448571,3738478⟩,
  ⟨3448523,3738435⟩,
  ⟨3448475,3738391⟩,
  ⟨3448426,3738347⟩,
  ⟨3448378,3738303⟩,
  ⟨3448330,3738260⟩,
  ⟨3448281,3738216⟩,
  ⟨3448233,3738172⟩,
  ⟨3448185,3738129⟩,
  ⟨3448137,3738085⟩,
  ⟨3448088,3738041⟩,
  ⟨3448040,3737998⟩,
  ⟨3447992,3737954⟩,
  ⟨3447943,3737910⟩,
  ⟨3447895,3737867⟩
]

theorem screenA247400Block11488_11520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11488 screenA247400Boundary11520 screenA247400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11488 screenA247400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11520_11552 : List CellEndpoint := [
  ⟨3447847,3737823⟩,
  ⟨3447799,3737779⟩,
  ⟨3447750,3737736⟩,
  ⟨3447702,3737692⟩,
  ⟨3447654,3737648⟩,
  ⟨3447606,3737605⟩,
  ⟨3447557,3737561⟩,
  ⟨3447509,3737517⟩,
  ⟨3447461,3737474⟩,
  ⟨3447413,3737430⟩,
  ⟨3447365,3737387⟩,
  ⟨3447316,3737343⟩,
  ⟨3447268,3737299⟩,
  ⟨3447220,3737256⟩,
  ⟨3447172,3737212⟩,
  ⟨3447123,3737168⟩,
  ⟨3447075,3737125⟩,
  ⟨3447027,3737081⟩,
  ⟨3446979,3737038⟩,
  ⟨3446931,3736994⟩,
  ⟨3446882,3736950⟩,
  ⟨3446834,3736907⟩,
  ⟨3446786,3736863⟩,
  ⟨3446738,3736820⟩,
  ⟨3446690,3736776⟩,
  ⟨3446641,3736732⟩,
  ⟨3446593,3736689⟩,
  ⟨3446545,3736645⟩,
  ⟨3446497,3736602⟩,
  ⟨3446449,3736558⟩,
  ⟨3446401,3736515⟩,
  ⟨3446352,3736471⟩
]

theorem screenA247400Block11520_11552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11520 screenA247400Boundary11552 screenA247400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11520 screenA247400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11552_11584 : List CellEndpoint := [
  ⟨3446304,3736428⟩,
  ⟨3446256,3736384⟩,
  ⟨3446208,3736340⟩,
  ⟨3446160,3736297⟩,
  ⟨3446112,3736253⟩,
  ⟨3446063,3736210⟩,
  ⟨3446015,3736166⟩,
  ⟨3445967,3736123⟩,
  ⟨3445919,3736079⟩,
  ⟨3445871,3736036⟩,
  ⟨3445823,3735992⟩,
  ⟨3445775,3735949⟩,
  ⟨3445726,3735905⟩,
  ⟨3445678,3735862⟩,
  ⟨3445630,3735818⟩,
  ⟨3445582,3735775⟩,
  ⟨3445534,3735731⟩,
  ⟨3445486,3735688⟩,
  ⟨3445438,3735644⟩,
  ⟨3445390,3735601⟩,
  ⟨3445342,3735557⟩,
  ⟨3445293,3735514⟩,
  ⟨3445245,3735470⟩,
  ⟨3445197,3735427⟩,
  ⟨3445149,3735383⟩,
  ⟨3445101,3735340⟩,
  ⟨3445053,3735296⟩,
  ⟨3445005,3735253⟩,
  ⟨3444957,3735209⟩,
  ⟨3444909,3735166⟩,
  ⟨3444861,3735122⟩,
  ⟨3444813,3735079⟩
]

theorem screenA247400Block11552_11584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11552 screenA247400Boundary11584 screenA247400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11552 screenA247400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11584_11616 : List CellEndpoint := [
  ⟨3444765,3735035⟩,
  ⟨3444716,3734992⟩,
  ⟨3444668,3734949⟩,
  ⟨3444620,3734905⟩,
  ⟨3444572,3734862⟩,
  ⟨3444524,3734818⟩,
  ⟨3444476,3734775⟩,
  ⟨3444428,3734731⟩,
  ⟨3444380,3734688⟩,
  ⟨3444332,3734645⟩,
  ⟨3444284,3734601⟩,
  ⟨3444236,3734558⟩,
  ⟨3444188,3734514⟩,
  ⟨3444140,3734471⟩,
  ⟨3444092,3734427⟩,
  ⟨3444044,3734384⟩,
  ⟨3443996,3734341⟩,
  ⟨3443948,3734297⟩,
  ⟨3443900,3734254⟩,
  ⟨3443852,3734211⟩,
  ⟨3443804,3734167⟩,
  ⟨3443756,3734124⟩,
  ⟨3443708,3734080⟩,
  ⟨3443660,3734037⟩,
  ⟨3443612,3733994⟩,
  ⟨3443564,3733950⟩,
  ⟨3443516,3733907⟩,
  ⟨3443468,3733864⟩,
  ⟨3443420,3733820⟩,
  ⟨3443372,3733777⟩,
  ⟨3443324,3733733⟩,
  ⟨3443276,3733690⟩
]

theorem screenA247400Block11584_11616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11584 screenA247400Boundary11616 screenA247400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11584 screenA247400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11616_11648 : List CellEndpoint := [
  ⟨3443228,3733647⟩,
  ⟨3443180,3733603⟩,
  ⟨3443132,3733560⟩,
  ⟨3443085,3733517⟩,
  ⟨3443037,3733473⟩,
  ⟨3442989,3733430⟩,
  ⟨3442941,3733387⟩,
  ⟨3442893,3733343⟩,
  ⟨3442845,3733300⟩,
  ⟨3442797,3733257⟩,
  ⟨3442749,3733213⟩,
  ⟨3442701,3733170⟩,
  ⟨3442653,3733127⟩,
  ⟨3442605,3733084⟩,
  ⟨3442557,3733040⟩,
  ⟨3442509,3732997⟩,
  ⟨3442462,3732954⟩,
  ⟨3442414,3732910⟩,
  ⟨3442366,3732867⟩,
  ⟨3442318,3732824⟩,
  ⟨3442270,3732781⟩,
  ⟨3442222,3732737⟩,
  ⟨3442174,3732694⟩,
  ⟨3442126,3732651⟩,
  ⟨3442078,3732607⟩,
  ⟨3442031,3732564⟩,
  ⟨3441983,3732521⟩,
  ⟨3441935,3732478⟩,
  ⟨3441887,3732434⟩,
  ⟨3441839,3732391⟩,
  ⟨3441791,3732348⟩,
  ⟨3441743,3732305⟩
]

theorem screenA247400Block11616_11648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11616 screenA247400Boundary11648 screenA247400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11616 screenA247400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11648_11680 : List CellEndpoint := [
  ⟨3441696,3732261⟩,
  ⟨3441648,3732218⟩,
  ⟨3441600,3732175⟩,
  ⟨3441552,3732132⟩,
  ⟨3441504,3732089⟩,
  ⟨3441456,3732045⟩,
  ⟨3441409,3732002⟩,
  ⟨3441361,3731959⟩,
  ⟨3441313,3731916⟩,
  ⟨3441265,3731872⟩,
  ⟨3441217,3731829⟩,
  ⟨3441169,3731786⟩,
  ⟨3441122,3731743⟩,
  ⟨3441074,3731700⟩,
  ⟨3441026,3731656⟩,
  ⟨3440978,3731613⟩,
  ⟨3440930,3731570⟩,
  ⟨3440883,3731527⟩,
  ⟨3440835,3731484⟩,
  ⟨3440787,3731440⟩,
  ⟨3440739,3731397⟩,
  ⟨3440691,3731354⟩,
  ⟨3440644,3731311⟩,
  ⟨3440596,3731268⟩,
  ⟨3440548,3731225⟩,
  ⟨3440500,3731181⟩,
  ⟨3440452,3731138⟩,
  ⟨3440405,3731095⟩,
  ⟨3440357,3731052⟩,
  ⟨3440309,3731009⟩,
  ⟨3440261,3730966⟩,
  ⟨3440214,3730923⟩
]

theorem screenA247400Block11648_11680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11648 screenA247400Boundary11680 screenA247400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11648 screenA247400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11680_11712 : List CellEndpoint := [
  ⟨3440166,3730879⟩,
  ⟨3440118,3730836⟩,
  ⟨3440070,3730793⟩,
  ⟨3440023,3730750⟩,
  ⟨3439975,3730707⟩,
  ⟨3439927,3730664⟩,
  ⟨3439879,3730621⟩,
  ⟨3439832,3730578⟩,
  ⟨3439784,3730534⟩,
  ⟨3439736,3730491⟩,
  ⟨3439688,3730448⟩,
  ⟨3439641,3730405⟩,
  ⟨3439593,3730362⟩,
  ⟨3439545,3730319⟩,
  ⟨3439498,3730276⟩,
  ⟨3439450,3730233⟩,
  ⟨3439402,3730190⟩,
  ⟨3439355,3730147⟩,
  ⟨3439307,3730104⟩,
  ⟨3439259,3730060⟩,
  ⟨3439211,3730017⟩,
  ⟨3439164,3729974⟩,
  ⟨3439116,3729931⟩,
  ⟨3439068,3729888⟩,
  ⟨3439021,3729845⟩,
  ⟨3438973,3729802⟩,
  ⟨3438925,3729759⟩,
  ⟨3438878,3729716⟩,
  ⟨3438830,3729673⟩,
  ⟨3438782,3729630⟩,
  ⟨3438735,3729587⟩,
  ⟨3438687,3729544⟩
]

theorem screenA247400Block11680_11712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11680 screenA247400Boundary11712 screenA247400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11680 screenA247400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11712_11744 : List CellEndpoint := [
  ⟨3438639,3729501⟩,
  ⟨3438592,3729458⟩,
  ⟨3438544,3729415⟩,
  ⟨3438497,3729372⟩,
  ⟨3438449,3729329⟩,
  ⟨3438401,3729286⟩,
  ⟨3438354,3729243⟩,
  ⟨3438306,3729200⟩,
  ⟨3438258,3729157⟩,
  ⟨3438211,3729114⟩,
  ⟨3438163,3729071⟩,
  ⟨3438115,3729028⟩,
  ⟨3438068,3728985⟩,
  ⟨3438020,3728942⟩,
  ⟨3437973,3728899⟩,
  ⟨3437925,3728856⟩,
  ⟨3437877,3728813⟩,
  ⟨3437830,3728770⟩,
  ⟨3437782,3728727⟩,
  ⟨3437735,3728684⟩,
  ⟨3437687,3728641⟩,
  ⟨3437639,3728598⟩,
  ⟨3437592,3728555⟩,
  ⟨3437544,3728512⟩,
  ⟨3437497,3728469⟩,
  ⟨3437449,3728426⟩,
  ⟨3437402,3728383⟩,
  ⟨3437354,3728340⟩,
  ⟨3437306,3728297⟩,
  ⟨3437259,3728254⟩,
  ⟨3437211,3728211⟩,
  ⟨3437164,3728168⟩
]

theorem screenA247400Block11712_11744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11712 screenA247400Boundary11744 screenA247400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11712 screenA247400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11744_11776 : List CellEndpoint := [
  ⟨3437116,3728125⟩,
  ⟨3437069,3728083⟩,
  ⟨3437021,3728040⟩,
  ⟨3436974,3727997⟩,
  ⟨3436926,3727954⟩,
  ⟨3436879,3727911⟩,
  ⟨3436831,3727868⟩,
  ⟨3436783,3727825⟩,
  ⟨3436736,3727782⟩,
  ⟨3436688,3727739⟩,
  ⟨3436641,3727696⟩,
  ⟨3436593,3727653⟩,
  ⟨3436546,3727611⟩,
  ⟨3436498,3727568⟩,
  ⟨3436451,3727525⟩,
  ⟨3436403,3727482⟩,
  ⟨3436356,3727439⟩,
  ⟨3436308,3727396⟩,
  ⟨3436261,3727353⟩,
  ⟨3436213,3727310⟩,
  ⟨3436166,3727268⟩,
  ⟨3436118,3727225⟩,
  ⟨3436071,3727182⟩,
  ⟨3436023,3727139⟩,
  ⟨3435976,3727096⟩,
  ⟨3435929,3727053⟩,
  ⟨3435881,3727010⟩,
  ⟨3435834,3726968⟩,
  ⟨3435786,3726925⟩,
  ⟨3435739,3726882⟩,
  ⟨3435691,3726839⟩,
  ⟨3435644,3726796⟩
]

theorem screenA247400Block11744_11776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11744 screenA247400Boundary11776 screenA247400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11744 screenA247400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11264_11328 : List CellEndpoint := screenA247400Rows11264_11296++screenA247400Rows11296_11328
theorem screenA247400Block11264_11328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary11328 screenA247400Rows11264_11328 :=
  screenA247400Block11264_11296.append screenA247400Block11296_11328

def screenA247400Rows11328_11392 : List CellEndpoint := screenA247400Rows11328_11360++screenA247400Rows11360_11392
theorem screenA247400Block11328_11392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11328 screenA247400Boundary11392 screenA247400Rows11328_11392 :=
  screenA247400Block11328_11360.append screenA247400Block11360_11392

def screenA247400Rows11264_11392 : List CellEndpoint := screenA247400Rows11264_11328++screenA247400Rows11328_11392
theorem screenA247400Block11264_11392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary11392 screenA247400Rows11264_11392 :=
  screenA247400Block11264_11328.append screenA247400Block11328_11392

def screenA247400Rows11392_11456 : List CellEndpoint := screenA247400Rows11392_11424++screenA247400Rows11424_11456
theorem screenA247400Block11392_11456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11392 screenA247400Boundary11456 screenA247400Rows11392_11456 :=
  screenA247400Block11392_11424.append screenA247400Block11424_11456

def screenA247400Rows11456_11520 : List CellEndpoint := screenA247400Rows11456_11488++screenA247400Rows11488_11520
theorem screenA247400Block11456_11520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11456 screenA247400Boundary11520 screenA247400Rows11456_11520 :=
  screenA247400Block11456_11488.append screenA247400Block11488_11520

def screenA247400Rows11392_11520 : List CellEndpoint := screenA247400Rows11392_11456++screenA247400Rows11456_11520
theorem screenA247400Block11392_11520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11392 screenA247400Boundary11520 screenA247400Rows11392_11520 :=
  screenA247400Block11392_11456.append screenA247400Block11456_11520

def screenA247400Rows11264_11520 : List CellEndpoint := screenA247400Rows11264_11392++screenA247400Rows11392_11520
theorem screenA247400Block11264_11520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary11520 screenA247400Rows11264_11520 :=
  screenA247400Block11264_11392.append screenA247400Block11392_11520

def screenA247400Rows11520_11584 : List CellEndpoint := screenA247400Rows11520_11552++screenA247400Rows11552_11584
theorem screenA247400Block11520_11584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11520 screenA247400Boundary11584 screenA247400Rows11520_11584 :=
  screenA247400Block11520_11552.append screenA247400Block11552_11584

def screenA247400Rows11584_11648 : List CellEndpoint := screenA247400Rows11584_11616++screenA247400Rows11616_11648
theorem screenA247400Block11584_11648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11584 screenA247400Boundary11648 screenA247400Rows11584_11648 :=
  screenA247400Block11584_11616.append screenA247400Block11616_11648

def screenA247400Rows11520_11648 : List CellEndpoint := screenA247400Rows11520_11584++screenA247400Rows11584_11648
theorem screenA247400Block11520_11648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11520 screenA247400Boundary11648 screenA247400Rows11520_11648 :=
  screenA247400Block11520_11584.append screenA247400Block11584_11648

def screenA247400Rows11648_11712 : List CellEndpoint := screenA247400Rows11648_11680++screenA247400Rows11680_11712
theorem screenA247400Block11648_11712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11648 screenA247400Boundary11712 screenA247400Rows11648_11712 :=
  screenA247400Block11648_11680.append screenA247400Block11680_11712

def screenA247400Rows11712_11776 : List CellEndpoint := screenA247400Rows11712_11744++screenA247400Rows11744_11776
theorem screenA247400Block11712_11776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11712 screenA247400Boundary11776 screenA247400Rows11712_11776 :=
  screenA247400Block11712_11744.append screenA247400Block11744_11776

def screenA247400Rows11648_11776 : List CellEndpoint := screenA247400Rows11648_11712++screenA247400Rows11712_11776
theorem screenA247400Block11648_11776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11648 screenA247400Boundary11776 screenA247400Rows11648_11776 :=
  screenA247400Block11648_11712.append screenA247400Block11712_11776

def screenA247400Rows11520_11776 : List CellEndpoint := screenA247400Rows11520_11648++screenA247400Rows11648_11776
theorem screenA247400Block11520_11776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11520 screenA247400Boundary11776 screenA247400Rows11520_11776 :=
  screenA247400Block11520_11648.append screenA247400Block11648_11776

def screenA247400Rows11264_11776 : List CellEndpoint := screenA247400Rows11264_11520++screenA247400Rows11520_11776
theorem screenA247400Block11264_11776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary11776 screenA247400Rows11264_11776 :=
  screenA247400Block11264_11520.append screenA247400Block11520_11776

end V8.RealModel.ScreenGrid
