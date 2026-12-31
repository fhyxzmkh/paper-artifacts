import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows11776_11808 : List CellEndpoint := [
  ⟨3622900,3900520⟩,
  ⟨3622855,3900479⟩,
  ⟨3622810,3900438⟩,
  ⟨3622765,3900397⟩,
  ⟨3622720,3900356⟩,
  ⟨3622675,3900314⟩,
  ⟨3622630,3900273⟩,
  ⟨3622585,3900232⟩,
  ⟨3622540,3900191⟩,
  ⟨3622495,3900150⟩,
  ⟨3622450,3900109⟩,
  ⟨3622405,3900068⟩,
  ⟨3622360,3900027⟩,
  ⟨3622315,3899986⟩,
  ⟨3622270,3899945⟩,
  ⟨3622225,3899904⟩,
  ⟨3622180,3899863⟩,
  ⟨3622135,3899821⟩,
  ⟨3622090,3899780⟩,
  ⟨3622045,3899739⟩,
  ⟨3622000,3899698⟩,
  ⟨3621955,3899657⟩,
  ⟨3621910,3899616⟩,
  ⟨3621865,3899575⟩,
  ⟨3621820,3899534⟩,
  ⟨3621775,3899493⟩,
  ⟨3621731,3899452⟩,
  ⟨3621686,3899411⟩,
  ⟨3621641,3899370⟩,
  ⟨3621596,3899329⟩,
  ⟨3621551,3899288⟩,
  ⟨3621506,3899247⟩
]

theorem screenA482200Block11776_11808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11776 screenA482200Boundary11808 screenA482200Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11776 screenA482200Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11808_11840 : List CellEndpoint := [
  ⟨3621461,3899206⟩,
  ⟨3621416,3899165⟩,
  ⟨3621371,3899124⟩,
  ⟨3621326,3899083⟩,
  ⟨3621281,3899042⟩,
  ⟨3621236,3899001⟩,
  ⟨3621191,3898960⟩,
  ⟨3621146,3898919⟩,
  ⟨3621102,3898878⟩,
  ⟨3621057,3898837⟩,
  ⟨3621012,3898796⟩,
  ⟨3620967,3898755⟩,
  ⟨3620922,3898714⟩,
  ⟨3620877,3898673⟩,
  ⟨3620832,3898632⟩,
  ⟨3620787,3898591⟩,
  ⟨3620742,3898550⟩,
  ⟨3620697,3898509⟩,
  ⟨3620653,3898468⟩,
  ⟨3620608,3898427⟩,
  ⟨3620563,3898386⟩,
  ⟨3620518,3898345⟩,
  ⟨3620473,3898304⟩,
  ⟨3620428,3898263⟩,
  ⟨3620383,3898222⟩,
  ⟨3620339,3898181⟩,
  ⟨3620294,3898141⟩,
  ⟨3620249,3898100⟩,
  ⟨3620204,3898059⟩,
  ⟨3620159,3898018⟩,
  ⟨3620114,3897977⟩,
  ⟨3620069,3897936⟩
]

theorem screenA482200Block11808_11840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11808 screenA482200Boundary11840 screenA482200Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11808 screenA482200Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11840_11872 : List CellEndpoint := [
  ⟨3620025,3897895⟩,
  ⟨3619980,3897854⟩,
  ⟨3619935,3897813⟩,
  ⟨3619890,3897772⟩,
  ⟨3619845,3897731⟩,
  ⟨3619800,3897690⟩,
  ⟨3619756,3897650⟩,
  ⟨3619711,3897609⟩,
  ⟨3619666,3897568⟩,
  ⟨3619621,3897527⟩,
  ⟨3619576,3897486⟩,
  ⟨3619532,3897445⟩,
  ⟨3619487,3897404⟩,
  ⟨3619442,3897363⟩,
  ⟨3619397,3897322⟩,
  ⟨3619352,3897282⟩,
  ⟨3619308,3897241⟩,
  ⟨3619263,3897200⟩,
  ⟨3619218,3897159⟩,
  ⟨3619173,3897118⟩,
  ⟨3619128,3897077⟩,
  ⟨3619084,3897036⟩,
  ⟨3619039,3896996⟩,
  ⟨3618994,3896955⟩,
  ⟨3618949,3896914⟩,
  ⟨3618905,3896873⟩,
  ⟨3618860,3896832⟩,
  ⟨3618815,3896791⟩,
  ⟨3618770,3896751⟩,
  ⟨3618726,3896710⟩,
  ⟨3618681,3896669⟩,
  ⟨3618636,3896628⟩
]

theorem screenA482200Block11840_11872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11840 screenA482200Boundary11872 screenA482200Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11840 screenA482200Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11872_11904 : List CellEndpoint := [
  ⟨3618591,3896587⟩,
  ⟨3618547,3896546⟩,
  ⟨3618502,3896506⟩,
  ⟨3618457,3896465⟩,
  ⟨3618412,3896424⟩,
  ⟨3618368,3896383⟩,
  ⟨3618323,3896342⟩,
  ⟨3618278,3896302⟩,
  ⟨3618234,3896261⟩,
  ⟨3618189,3896220⟩,
  ⟨3618144,3896179⟩,
  ⟨3618099,3896138⟩,
  ⟨3618055,3896098⟩,
  ⟨3618010,3896057⟩,
  ⟨3617965,3896016⟩,
  ⟨3617921,3895975⟩,
  ⟨3617876,3895934⟩,
  ⟨3617831,3895894⟩,
  ⟨3617787,3895853⟩,
  ⟨3617742,3895812⟩,
  ⟨3617697,3895771⟩,
  ⟨3617653,3895731⟩,
  ⟨3617608,3895690⟩,
  ⟨3617563,3895649⟩,
  ⟨3617519,3895608⟩,
  ⟨3617474,3895568⟩,
  ⟨3617429,3895527⟩,
  ⟨3617385,3895486⟩,
  ⟨3617340,3895445⟩,
  ⟨3617295,3895405⟩,
  ⟨3617251,3895364⟩,
  ⟨3617206,3895323⟩
]

theorem screenA482200Block11872_11904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11872 screenA482200Boundary11904 screenA482200Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11872 screenA482200Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11904_11936 : List CellEndpoint := [
  ⟨3617161,3895283⟩,
  ⟨3617117,3895242⟩,
  ⟨3617072,3895201⟩,
  ⟨3617027,3895160⟩,
  ⟨3616983,3895120⟩,
  ⟨3616938,3895079⟩,
  ⟨3616894,3895038⟩,
  ⟨3616849,3894998⟩,
  ⟨3616804,3894957⟩,
  ⟨3616760,3894916⟩,
  ⟨3616715,3894876⟩,
  ⟨3616671,3894835⟩,
  ⟨3616626,3894794⟩,
  ⟨3616581,3894753⟩,
  ⟨3616537,3894713⟩,
  ⟨3616492,3894672⟩,
  ⟨3616448,3894631⟩,
  ⟨3616403,3894591⟩,
  ⟨3616358,3894550⟩,
  ⟨3616314,3894509⟩,
  ⟨3616269,3894469⟩,
  ⟨3616225,3894428⟩,
  ⟨3616180,3894387⟩,
  ⟨3616135,3894347⟩,
  ⟨3616091,3894306⟩,
  ⟨3616046,3894265⟩,
  ⟨3616002,3894225⟩,
  ⟨3615957,3894184⟩,
  ⟨3615913,3894144⟩,
  ⟨3615868,3894103⟩,
  ⟨3615824,3894062⟩,
  ⟨3615779,3894022⟩
]

theorem screenA482200Block11904_11936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11904 screenA482200Boundary11936 screenA482200Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11904 screenA482200Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11936_11968 : List CellEndpoint := [
  ⟨3615734,3893981⟩,
  ⟨3615690,3893940⟩,
  ⟨3615645,3893900⟩,
  ⟨3615601,3893859⟩,
  ⟨3615556,3893819⟩,
  ⟨3615512,3893778⟩,
  ⟨3615467,3893737⟩,
  ⟨3615423,3893697⟩,
  ⟨3615378,3893656⟩,
  ⟨3615334,3893616⟩,
  ⟨3615289,3893575⟩,
  ⟨3615245,3893534⟩,
  ⟨3615200,3893494⟩,
  ⟨3615156,3893453⟩,
  ⟨3615111,3893413⟩,
  ⟨3615067,3893372⟩,
  ⟨3615022,3893331⟩,
  ⟨3614978,3893291⟩,
  ⟨3614933,3893250⟩,
  ⟨3614889,3893210⟩,
  ⟨3614844,3893169⟩,
  ⟨3614800,3893129⟩,
  ⟨3614755,3893088⟩,
  ⟨3614711,3893047⟩,
  ⟨3614666,3893007⟩,
  ⟨3614622,3892966⟩,
  ⟨3614577,3892926⟩,
  ⟨3614533,3892885⟩,
  ⟨3614488,3892845⟩,
  ⟨3614444,3892804⟩,
  ⟨3614399,3892764⟩,
  ⟨3614355,3892723⟩
]

theorem screenA482200Block11936_11968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11936 screenA482200Boundary11968 screenA482200Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11936 screenA482200Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11968_12000 : List CellEndpoint := [
  ⟨3614310,3892683⟩,
  ⟨3614266,3892642⟩,
  ⟨3614221,3892602⟩,
  ⟨3614177,3892561⟩,
  ⟨3614132,3892521⟩,
  ⟨3614088,3892480⟩,
  ⟨3614044,3892439⟩,
  ⟨3613999,3892399⟩,
  ⟨3613955,3892358⟩,
  ⟨3613910,3892318⟩,
  ⟨3613866,3892277⟩,
  ⟨3613821,3892237⟩,
  ⟨3613777,3892196⟩,
  ⟨3613733,3892156⟩,
  ⟨3613688,3892116⟩,
  ⟨3613644,3892075⟩,
  ⟨3613599,3892035⟩,
  ⟨3613555,3891994⟩,
  ⟨3613511,3891954⟩,
  ⟨3613466,3891913⟩,
  ⟨3613422,3891873⟩,
  ⟨3613377,3891832⟩,
  ⟨3613333,3891792⟩,
  ⟨3613289,3891751⟩,
  ⟨3613244,3891711⟩,
  ⟨3613200,3891670⟩,
  ⟨3613155,3891630⟩,
  ⟨3613111,3891589⟩,
  ⟨3613067,3891549⟩,
  ⟨3613022,3891509⟩,
  ⟨3612978,3891468⟩,
  ⟨3612934,3891428⟩
]

theorem screenA482200Block11968_12000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11968 screenA482200Boundary12000 screenA482200Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11968 screenA482200Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12000_12032 : List CellEndpoint := [
  ⟨3612889,3891387⟩,
  ⟨3612845,3891347⟩,
  ⟨3612801,3891306⟩,
  ⟨3612756,3891266⟩,
  ⟨3612712,3891226⟩,
  ⟨3612667,3891185⟩,
  ⟨3612623,3891145⟩,
  ⟨3612579,3891104⟩,
  ⟨3612534,3891064⟩,
  ⟨3612490,3891023⟩,
  ⟨3612446,3890983⟩,
  ⟨3612401,3890943⟩,
  ⟨3612357,3890902⟩,
  ⟨3612313,3890862⟩,
  ⟨3612269,3890822⟩,
  ⟨3612224,3890781⟩,
  ⟨3612180,3890741⟩,
  ⟨3612136,3890700⟩,
  ⟨3612091,3890660⟩,
  ⟨3612047,3890620⟩,
  ⟨3612003,3890579⟩,
  ⟨3611958,3890539⟩,
  ⟨3611914,3890498⟩,
  ⟨3611870,3890458⟩,
  ⟨3611826,3890418⟩,
  ⟨3611781,3890377⟩,
  ⟨3611737,3890337⟩,
  ⟨3611693,3890297⟩,
  ⟨3611648,3890256⟩,
  ⟨3611604,3890216⟩,
  ⟨3611560,3890176⟩,
  ⟨3611516,3890135⟩
]

theorem screenA482200Block12000_12032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12000 screenA482200Boundary12032 screenA482200Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12000 screenA482200Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12032_12064 : List CellEndpoint := [
  ⟨3611471,3890095⟩,
  ⟨3611427,3890055⟩,
  ⟨3611383,3890014⟩,
  ⟨3611339,3889974⟩,
  ⟨3611294,3889934⟩,
  ⟨3611250,3889893⟩,
  ⟨3611206,3889853⟩,
  ⟨3611162,3889813⟩,
  ⟨3611117,3889772⟩,
  ⟨3611073,3889732⟩,
  ⟨3611029,3889692⟩,
  ⟨3610985,3889651⟩,
  ⟨3610940,3889611⟩,
  ⟨3610896,3889571⟩,
  ⟨3610852,3889531⟩,
  ⟨3610808,3889490⟩,
  ⟨3610764,3889450⟩,
  ⟨3610719,3889410⟩,
  ⟨3610675,3889369⟩,
  ⟨3610631,3889329⟩,
  ⟨3610587,3889289⟩,
  ⟨3610543,3889249⟩,
  ⟨3610498,3889208⟩,
  ⟨3610454,3889168⟩,
  ⟨3610410,3889128⟩,
  ⟨3610366,3889087⟩,
  ⟨3610322,3889047⟩,
  ⟨3610277,3889007⟩,
  ⟨3610233,3888967⟩,
  ⟨3610189,3888926⟩,
  ⟨3610145,3888886⟩,
  ⟨3610101,3888846⟩
]

theorem screenA482200Block12032_12064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12032 screenA482200Boundary12064 screenA482200Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12032 screenA482200Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12064_12096 : List CellEndpoint := [
  ⟨3610056,3888806⟩,
  ⟨3610012,3888765⟩,
  ⟨3609968,3888725⟩,
  ⟨3609924,3888685⟩,
  ⟨3609880,3888645⟩,
  ⟨3609836,3888605⟩,
  ⟨3609791,3888564⟩,
  ⟨3609747,3888524⟩,
  ⟨3609703,3888484⟩,
  ⟨3609659,3888444⟩,
  ⟨3609615,3888403⟩,
  ⟨3609571,3888363⟩,
  ⟨3609527,3888323⟩,
  ⟨3609482,3888283⟩,
  ⟨3609438,3888243⟩,
  ⟨3609394,3888202⟩,
  ⟨3609350,3888162⟩,
  ⟨3609306,3888122⟩,
  ⟨3609262,3888082⟩,
  ⟨3609218,3888042⟩,
  ⟨3609174,3888001⟩,
  ⟨3609129,3887961⟩,
  ⟨3609085,3887921⟩,
  ⟨3609041,3887881⟩,
  ⟨3608997,3887841⟩,
  ⟨3608953,3887801⟩,
  ⟨3608909,3887760⟩,
  ⟨3608865,3887720⟩,
  ⟨3608821,3887680⟩,
  ⟨3608777,3887640⟩,
  ⟨3608732,3887600⟩,
  ⟨3608688,3887560⟩
]

theorem screenA482200Block12064_12096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12064 screenA482200Boundary12096 screenA482200Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12064 screenA482200Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12096_12128 : List CellEndpoint := [
  ⟨3608644,3887520⟩,
  ⟨3608600,3887479⟩,
  ⟨3608556,3887439⟩,
  ⟨3608512,3887399⟩,
  ⟨3608468,3887359⟩,
  ⟨3608424,3887319⟩,
  ⟨3608380,3887279⟩,
  ⟨3608336,3887239⟩,
  ⟨3608292,3887198⟩,
  ⟨3608248,3887158⟩,
  ⟨3608204,3887118⟩,
  ⟨3608160,3887078⟩,
  ⟨3608115,3887038⟩,
  ⟨3608071,3886998⟩,
  ⟨3608027,3886958⟩,
  ⟨3607983,3886918⟩,
  ⟨3607939,3886878⟩,
  ⟨3607895,3886837⟩,
  ⟨3607851,3886797⟩,
  ⟨3607807,3886757⟩,
  ⟨3607763,3886717⟩,
  ⟨3607719,3886677⟩,
  ⟨3607675,3886637⟩,
  ⟨3607631,3886597⟩,
  ⟨3607587,3886557⟩,
  ⟨3607543,3886517⟩,
  ⟨3607499,3886477⟩,
  ⟨3607455,3886437⟩,
  ⟨3607411,3886397⟩,
  ⟨3607367,3886357⟩,
  ⟨3607323,3886316⟩,
  ⟨3607279,3886276⟩
]

theorem screenA482200Block12096_12128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12096 screenA482200Boundary12128 screenA482200Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12096 screenA482200Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12128_12160 : List CellEndpoint := [
  ⟨3607235,3886236⟩,
  ⟨3607191,3886196⟩,
  ⟨3607147,3886156⟩,
  ⟨3607103,3886116⟩,
  ⟨3607059,3886076⟩,
  ⟨3607015,3886036⟩,
  ⟨3606971,3885996⟩,
  ⟨3606927,3885956⟩,
  ⟨3606883,3885916⟩,
  ⟨3606839,3885876⟩,
  ⟨3606795,3885836⟩,
  ⟨3606751,3885796⟩,
  ⟨3606707,3885756⟩,
  ⟨3606663,3885716⟩,
  ⟨3606620,3885676⟩,
  ⟨3606576,3885636⟩,
  ⟨3606532,3885596⟩,
  ⟨3606488,3885556⟩,
  ⟨3606444,3885516⟩,
  ⟨3606400,3885476⟩,
  ⟨3606356,3885436⟩,
  ⟨3606312,3885396⟩,
  ⟨3606268,3885356⟩,
  ⟨3606224,3885316⟩,
  ⟨3606180,3885276⟩,
  ⟨3606136,3885236⟩,
  ⟨3606092,3885196⟩,
  ⟨3606048,3885156⟩,
  ⟨3606005,3885116⟩,
  ⟨3605961,3885076⟩,
  ⟨3605917,3885036⟩,
  ⟨3605873,3884996⟩
]

theorem screenA482200Block12128_12160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12128 screenA482200Boundary12160 screenA482200Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12128 screenA482200Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12160_12192 : List CellEndpoint := [
  ⟨3605829,3884956⟩,
  ⟨3605785,3884916⟩,
  ⟨3605741,3884876⟩,
  ⟨3605697,3884836⟩,
  ⟨3605653,3884796⟩,
  ⟨3605610,3884756⟩,
  ⟨3605566,3884716⟩,
  ⟨3605522,3884677⟩,
  ⟨3605478,3884637⟩,
  ⟨3605434,3884597⟩,
  ⟨3605390,3884557⟩,
  ⟨3605346,3884517⟩,
  ⟨3605302,3884477⟩,
  ⟨3605259,3884437⟩,
  ⟨3605215,3884397⟩,
  ⟨3605171,3884357⟩,
  ⟨3605127,3884317⟩,
  ⟨3605083,3884277⟩,
  ⟨3605039,3884237⟩,
  ⟨3604995,3884197⟩,
  ⟨3604952,3884158⟩,
  ⟨3604908,3884118⟩,
  ⟨3604864,3884078⟩,
  ⟨3604820,3884038⟩,
  ⟨3604776,3883998⟩,
  ⟨3604732,3883958⟩,
  ⟨3604689,3883918⟩,
  ⟨3604645,3883878⟩,
  ⟨3604601,3883838⟩,
  ⟨3604557,3883799⟩,
  ⟨3604513,3883759⟩,
  ⟨3604470,3883719⟩
]

theorem screenA482200Block12160_12192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12160 screenA482200Boundary12192 screenA482200Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12160 screenA482200Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12192_12224 : List CellEndpoint := [
  ⟨3604426,3883679⟩,
  ⟨3604382,3883639⟩,
  ⟨3604338,3883599⟩,
  ⟨3604294,3883559⟩,
  ⟨3604251,3883520⟩,
  ⟨3604207,3883480⟩,
  ⟨3604163,3883440⟩,
  ⟨3604119,3883400⟩,
  ⟨3604076,3883360⟩,
  ⟨3604032,3883320⟩,
  ⟨3603988,3883280⟩,
  ⟨3603944,3883241⟩,
  ⟨3603900,3883201⟩,
  ⟨3603857,3883161⟩,
  ⟨3603813,3883121⟩,
  ⟨3603769,3883081⟩,
  ⟨3603725,3883041⟩,
  ⟨3603682,3883002⟩,
  ⟨3603638,3882962⟩,
  ⟨3603594,3882922⟩,
  ⟨3603550,3882882⟩,
  ⟨3603507,3882842⟩,
  ⟨3603463,3882803⟩,
  ⟨3603419,3882763⟩,
  ⟨3603375,3882723⟩,
  ⟨3603332,3882683⟩,
  ⟨3603288,3882643⟩,
  ⟨3603244,3882604⟩,
  ⟨3603201,3882564⟩,
  ⟨3603157,3882524⟩,
  ⟨3603113,3882484⟩,
  ⟨3603069,3882444⟩
]

theorem screenA482200Block12192_12224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12192 screenA482200Boundary12224 screenA482200Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12192 screenA482200Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12224_12256 : List CellEndpoint := [
  ⟨3603026,3882405⟩,
  ⟨3602982,3882365⟩,
  ⟨3602938,3882325⟩,
  ⟨3602894,3882285⟩,
  ⟨3602851,3882246⟩,
  ⟨3602807,3882206⟩,
  ⟨3602763,3882166⟩,
  ⟨3602720,3882126⟩,
  ⟨3602676,3882087⟩,
  ⟨3602632,3882047⟩,
  ⟨3602589,3882007⟩,
  ⟨3602545,3881967⟩,
  ⟨3602501,3881928⟩,
  ⟨3602457,3881888⟩,
  ⟨3602414,3881848⟩,
  ⟨3602370,3881808⟩,
  ⟨3602326,3881769⟩,
  ⟨3602283,3881729⟩,
  ⟨3602239,3881689⟩,
  ⟨3602195,3881650⟩,
  ⟨3602152,3881610⟩,
  ⟨3602108,3881570⟩,
  ⟨3602064,3881530⟩,
  ⟨3602021,3881491⟩,
  ⟨3601977,3881451⟩,
  ⟨3601933,3881411⟩,
  ⟨3601890,3881372⟩,
  ⟨3601846,3881332⟩,
  ⟨3601803,3881292⟩,
  ⟨3601759,3881253⟩,
  ⟨3601715,3881213⟩,
  ⟨3601672,3881173⟩
]

theorem screenA482200Block12224_12256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12224 screenA482200Boundary12256 screenA482200Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12224 screenA482200Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12256_12288 : List CellEndpoint := [
  ⟨3601628,3881133⟩,
  ⟨3601584,3881094⟩,
  ⟨3601541,3881054⟩,
  ⟨3601497,3881014⟩,
  ⟨3601454,3880975⟩,
  ⟨3601410,3880935⟩,
  ⟨3601366,3880895⟩,
  ⟨3601323,3880856⟩,
  ⟨3601279,3880816⟩,
  ⟨3601235,3880776⟩,
  ⟨3601192,3880737⟩,
  ⟨3601148,3880697⟩,
  ⟨3601105,3880657⟩,
  ⟨3601061,3880618⟩,
  ⟨3601018,3880578⟩,
  ⟨3600974,3880539⟩,
  ⟨3600930,3880499⟩,
  ⟨3600887,3880459⟩,
  ⟨3600843,3880420⟩,
  ⟨3600800,3880380⟩,
  ⟨3600756,3880340⟩,
  ⟨3600712,3880301⟩,
  ⟨3600669,3880261⟩,
  ⟨3600625,3880222⟩,
  ⟨3600582,3880182⟩,
  ⟨3600538,3880142⟩,
  ⟨3600495,3880103⟩,
  ⟨3600451,3880063⟩,
  ⟨3600408,3880023⟩,
  ⟨3600364,3879984⟩,
  ⟨3600320,3879944⟩,
  ⟨3600277,3879905⟩
]

theorem screenA482200Block12256_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12256 screenA482200Boundary12288 screenA482200Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12256 screenA482200Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11776_11840 : List CellEndpoint := screenA482200Rows11776_11808++screenA482200Rows11808_11840
theorem screenA482200Block11776_11840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11776 screenA482200Boundary11840 screenA482200Rows11776_11840 :=
  screenA482200Block11776_11808.append screenA482200Block11808_11840

def screenA482200Rows11840_11904 : List CellEndpoint := screenA482200Rows11840_11872++screenA482200Rows11872_11904
theorem screenA482200Block11840_11904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11840 screenA482200Boundary11904 screenA482200Rows11840_11904 :=
  screenA482200Block11840_11872.append screenA482200Block11872_11904

def screenA482200Rows11776_11904 : List CellEndpoint := screenA482200Rows11776_11840++screenA482200Rows11840_11904
theorem screenA482200Block11776_11904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11776 screenA482200Boundary11904 screenA482200Rows11776_11904 :=
  screenA482200Block11776_11840.append screenA482200Block11840_11904

def screenA482200Rows11904_11968 : List CellEndpoint := screenA482200Rows11904_11936++screenA482200Rows11936_11968
theorem screenA482200Block11904_11968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11904 screenA482200Boundary11968 screenA482200Rows11904_11968 :=
  screenA482200Block11904_11936.append screenA482200Block11936_11968

def screenA482200Rows11968_12032 : List CellEndpoint := screenA482200Rows11968_12000++screenA482200Rows12000_12032
theorem screenA482200Block11968_12032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11968 screenA482200Boundary12032 screenA482200Rows11968_12032 :=
  screenA482200Block11968_12000.append screenA482200Block12000_12032

def screenA482200Rows11904_12032 : List CellEndpoint := screenA482200Rows11904_11968++screenA482200Rows11968_12032
theorem screenA482200Block11904_12032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11904 screenA482200Boundary12032 screenA482200Rows11904_12032 :=
  screenA482200Block11904_11968.append screenA482200Block11968_12032

def screenA482200Rows11776_12032 : List CellEndpoint := screenA482200Rows11776_11904++screenA482200Rows11904_12032
theorem screenA482200Block11776_12032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11776 screenA482200Boundary12032 screenA482200Rows11776_12032 :=
  screenA482200Block11776_11904.append screenA482200Block11904_12032

def screenA482200Rows12032_12096 : List CellEndpoint := screenA482200Rows12032_12064++screenA482200Rows12064_12096
theorem screenA482200Block12032_12096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12032 screenA482200Boundary12096 screenA482200Rows12032_12096 :=
  screenA482200Block12032_12064.append screenA482200Block12064_12096

def screenA482200Rows12096_12160 : List CellEndpoint := screenA482200Rows12096_12128++screenA482200Rows12128_12160
theorem screenA482200Block12096_12160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12096 screenA482200Boundary12160 screenA482200Rows12096_12160 :=
  screenA482200Block12096_12128.append screenA482200Block12128_12160

def screenA482200Rows12032_12160 : List CellEndpoint := screenA482200Rows12032_12096++screenA482200Rows12096_12160
theorem screenA482200Block12032_12160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12032 screenA482200Boundary12160 screenA482200Rows12032_12160 :=
  screenA482200Block12032_12096.append screenA482200Block12096_12160

def screenA482200Rows12160_12224 : List CellEndpoint := screenA482200Rows12160_12192++screenA482200Rows12192_12224
theorem screenA482200Block12160_12224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12160 screenA482200Boundary12224 screenA482200Rows12160_12224 :=
  screenA482200Block12160_12192.append screenA482200Block12192_12224

def screenA482200Rows12224_12288 : List CellEndpoint := screenA482200Rows12224_12256++screenA482200Rows12256_12288
theorem screenA482200Block12224_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12224 screenA482200Boundary12288 screenA482200Rows12224_12288 :=
  screenA482200Block12224_12256.append screenA482200Block12256_12288

def screenA482200Rows12160_12288 : List CellEndpoint := screenA482200Rows12160_12224++screenA482200Rows12224_12288
theorem screenA482200Block12160_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12160 screenA482200Boundary12288 screenA482200Rows12160_12288 :=
  screenA482200Block12160_12224.append screenA482200Block12224_12288

def screenA482200Rows12032_12288 : List CellEndpoint := screenA482200Rows12032_12160++screenA482200Rows12160_12288
theorem screenA482200Block12032_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12032 screenA482200Boundary12288 screenA482200Rows12032_12288 :=
  screenA482200Block12032_12160.append screenA482200Block12160_12288

def screenA482200Rows11776_12288 : List CellEndpoint := screenA482200Rows11776_12032++screenA482200Rows12032_12288
theorem screenA482200Block11776_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11776 screenA482200Boundary12288 screenA482200Rows11776_12288 :=
  screenA482200Block11776_12032.append screenA482200Block12032_12288

end V8.RealModel.ScreenGrid
