import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows12288_12320 : List CellEndpoint := [
  ⟨3460693,3749454⟩,
  ⟨3460648,3749413⟩,
  ⟨3460603,3749372⟩,
  ⟨3460558,3749331⟩,
  ⟨3460513,3749291⟩,
  ⟨3460468,3749250⟩,
  ⟨3460423,3749209⟩,
  ⟨3460378,3749168⟩,
  ⟨3460333,3749127⟩,
  ⟨3460288,3749087⟩,
  ⟨3460243,3749046⟩,
  ⟨3460198,3749005⟩,
  ⟨3460153,3748964⟩,
  ⟨3460108,3748923⟩,
  ⟨3460063,3748883⟩,
  ⟨3460018,3748842⟩,
  ⟨3459973,3748801⟩,
  ⟨3459928,3748760⟩,
  ⟨3459883,3748720⟩,
  ⟨3459838,3748679⟩,
  ⟨3459793,3748638⟩,
  ⟨3459748,3748597⟩,
  ⟨3459703,3748557⟩,
  ⟨3459659,3748516⟩,
  ⟨3459614,3748475⟩,
  ⟨3459569,3748434⟩,
  ⟨3459524,3748394⟩,
  ⟨3459479,3748353⟩,
  ⟨3459434,3748312⟩,
  ⟨3459389,3748271⟩,
  ⟨3459344,3748231⟩,
  ⟨3459299,3748190⟩
]

theorem screenA294200Block12288_12320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary12320 screenA294200Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12288 screenA294200Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12320_12352 : List CellEndpoint := [
  ⟨3459254,3748149⟩,
  ⟨3459209,3748108⟩,
  ⟨3459164,3748068⟩,
  ⟨3459119,3748027⟩,
  ⟨3459074,3747986⟩,
  ⟨3459029,3747946⟩,
  ⟨3458985,3747905⟩,
  ⟨3458940,3747864⟩,
  ⟨3458895,3747823⟩,
  ⟨3458850,3747783⟩,
  ⟨3458805,3747742⟩,
  ⟨3458760,3747701⟩,
  ⟨3458715,3747661⟩,
  ⟨3458670,3747620⟩,
  ⟨3458625,3747579⟩,
  ⟨3458580,3747539⟩,
  ⟨3458535,3747498⟩,
  ⟨3458491,3747457⟩,
  ⟨3458446,3747417⟩,
  ⟨3458401,3747376⟩,
  ⟨3458356,3747335⟩,
  ⟨3458311,3747295⟩,
  ⟨3458266,3747254⟩,
  ⟨3458221,3747213⟩,
  ⟨3458176,3747173⟩,
  ⟨3458132,3747132⟩,
  ⟨3458087,3747091⟩,
  ⟨3458042,3747051⟩,
  ⟨3457997,3747010⟩,
  ⟨3457952,3746969⟩,
  ⟨3457907,3746929⟩,
  ⟨3457863,3746888⟩
]

theorem screenA294200Block12320_12352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12320 screenA294200Boundary12352 screenA294200Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12320 screenA294200Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12352_12384 : List CellEndpoint := [
  ⟨3457818,3746847⟩,
  ⟨3457773,3746807⟩,
  ⟨3457728,3746766⟩,
  ⟨3457683,3746725⟩,
  ⟨3457638,3746685⟩,
  ⟨3457594,3746644⟩,
  ⟨3457549,3746604⟩,
  ⟨3457504,3746563⟩,
  ⟨3457459,3746522⟩,
  ⟨3457414,3746482⟩,
  ⟨3457369,3746441⟩,
  ⟨3457325,3746401⟩,
  ⟨3457280,3746360⟩,
  ⟨3457235,3746319⟩,
  ⟨3457190,3746279⟩,
  ⟨3457145,3746238⟩,
  ⟨3457101,3746198⟩,
  ⟨3457056,3746157⟩,
  ⟨3457011,3746116⟩,
  ⟨3456966,3746076⟩,
  ⟨3456922,3746035⟩,
  ⟨3456877,3745995⟩,
  ⟨3456832,3745954⟩,
  ⟨3456787,3745914⟩,
  ⟨3456742,3745873⟩,
  ⟨3456698,3745832⟩,
  ⟨3456653,3745792⟩,
  ⟨3456608,3745751⟩,
  ⟨3456563,3745711⟩,
  ⟨3456519,3745670⟩,
  ⟨3456474,3745630⟩,
  ⟨3456429,3745589⟩
]

theorem screenA294200Block12352_12384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12352 screenA294200Boundary12384 screenA294200Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12352 screenA294200Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12384_12416 : List CellEndpoint := [
  ⟨3456384,3745549⟩,
  ⟨3456340,3745508⟩,
  ⟨3456295,3745468⟩,
  ⟨3456250,3745427⟩,
  ⟨3456205,3745386⟩,
  ⟨3456161,3745346⟩,
  ⟨3456116,3745305⟩,
  ⟨3456071,3745265⟩,
  ⟨3456027,3745224⟩,
  ⟨3455982,3745184⟩,
  ⟨3455937,3745143⟩,
  ⟨3455892,3745103⟩,
  ⟨3455848,3745062⟩,
  ⟨3455803,3745022⟩,
  ⟨3455758,3744981⟩,
  ⟨3455714,3744941⟩,
  ⟨3455669,3744900⟩,
  ⟨3455624,3744860⟩,
  ⟨3455579,3744819⟩,
  ⟨3455535,3744779⟩,
  ⟨3455490,3744738⟩,
  ⟨3455445,3744698⟩,
  ⟨3455401,3744657⟩,
  ⟨3455356,3744617⟩,
  ⟨3455311,3744576⟩,
  ⟨3455267,3744536⟩,
  ⟨3455222,3744496⟩,
  ⟨3455177,3744455⟩,
  ⟨3455133,3744415⟩,
  ⟨3455088,3744374⟩,
  ⟨3455043,3744334⟩,
  ⟨3454999,3744293⟩
]

theorem screenA294200Block12384_12416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12384 screenA294200Boundary12416 screenA294200Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12384 screenA294200Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12416_12448 : List CellEndpoint := [
  ⟨3454954,3744253⟩,
  ⟨3454909,3744212⟩,
  ⟨3454865,3744172⟩,
  ⟨3454820,3744131⟩,
  ⟨3454775,3744091⟩,
  ⟨3454731,3744051⟩,
  ⟨3454686,3744010⟩,
  ⟨3454642,3743970⟩,
  ⟨3454597,3743929⟩,
  ⟨3454552,3743889⟩,
  ⟨3454508,3743848⟩,
  ⟨3454463,3743808⟩,
  ⟨3454418,3743768⟩,
  ⟨3454374,3743727⟩,
  ⟨3454329,3743687⟩,
  ⟨3454285,3743646⟩,
  ⟨3454240,3743606⟩,
  ⟨3454195,3743566⟩,
  ⟨3454151,3743525⟩,
  ⟨3454106,3743485⟩,
  ⟨3454062,3743444⟩,
  ⟨3454017,3743404⟩,
  ⟨3453972,3743364⟩,
  ⟨3453928,3743323⟩,
  ⟨3453883,3743283⟩,
  ⟨3453839,3743242⟩,
  ⟨3453794,3743202⟩,
  ⟨3453750,3743162⟩,
  ⟨3453705,3743121⟩,
  ⟨3453660,3743081⟩,
  ⟨3453616,3743041⟩,
  ⟨3453571,3743000⟩
]

theorem screenA294200Block12416_12448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12416 screenA294200Boundary12448 screenA294200Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12416 screenA294200Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12448_12480 : List CellEndpoint := [
  ⟨3453527,3742960⟩,
  ⟨3453482,3742920⟩,
  ⟨3453438,3742879⟩,
  ⟨3453393,3742839⟩,
  ⟨3453348,3742798⟩,
  ⟨3453304,3742758⟩,
  ⟨3453259,3742718⟩,
  ⟨3453215,3742677⟩,
  ⟨3453170,3742637⟩,
  ⟨3453126,3742597⟩,
  ⟨3453081,3742556⟩,
  ⟨3453037,3742516⟩,
  ⟨3452992,3742476⟩,
  ⟨3452948,3742435⟩,
  ⟨3452903,3742395⟩,
  ⟨3452858,3742355⟩,
  ⟨3452814,3742315⟩,
  ⟨3452769,3742274⟩,
  ⟨3452725,3742234⟩,
  ⟨3452680,3742194⟩,
  ⟨3452636,3742153⟩,
  ⟨3452591,3742113⟩,
  ⟨3452547,3742073⟩,
  ⟨3452502,3742032⟩,
  ⟨3452458,3741992⟩,
  ⟨3452413,3741952⟩,
  ⟨3452369,3741912⟩,
  ⟨3452324,3741871⟩,
  ⟨3452280,3741831⟩,
  ⟨3452235,3741791⟩,
  ⟨3452191,3741750⟩,
  ⟨3452146,3741710⟩
]

theorem screenA294200Block12448_12480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12448 screenA294200Boundary12480 screenA294200Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12448 screenA294200Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12480_12512 : List CellEndpoint := [
  ⟨3452102,3741670⟩,
  ⟨3452057,3741630⟩,
  ⟨3452013,3741589⟩,
  ⟨3451968,3741549⟩,
  ⟨3451924,3741509⟩,
  ⟨3451880,3741469⟩,
  ⟨3451835,3741428⟩,
  ⟨3451791,3741388⟩,
  ⟨3451746,3741348⟩,
  ⟨3451702,3741308⟩,
  ⟨3451657,3741267⟩,
  ⟨3451613,3741227⟩,
  ⟨3451568,3741187⟩,
  ⟨3451524,3741147⟩,
  ⟨3451479,3741106⟩,
  ⟨3451435,3741066⟩,
  ⟨3451391,3741026⟩,
  ⟨3451346,3740986⟩,
  ⟨3451302,3740946⟩,
  ⟨3451257,3740905⟩,
  ⟨3451213,3740865⟩,
  ⟨3451168,3740825⟩,
  ⟨3451124,3740785⟩,
  ⟨3451080,3740745⟩,
  ⟨3451035,3740704⟩,
  ⟨3450991,3740664⟩,
  ⟨3450946,3740624⟩,
  ⟨3450902,3740584⟩,
  ⟨3450858,3740544⟩,
  ⟨3450813,3740503⟩,
  ⟨3450769,3740463⟩,
  ⟨3450724,3740423⟩
]

theorem screenA294200Block12480_12512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12480 screenA294200Boundary12512 screenA294200Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12480 screenA294200Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12512_12544 : List CellEndpoint := [
  ⟨3450680,3740383⟩,
  ⟨3450636,3740343⟩,
  ⟨3450591,3740303⟩,
  ⟨3450547,3740262⟩,
  ⟨3450502,3740222⟩,
  ⟨3450458,3740182⟩,
  ⟨3450414,3740142⟩,
  ⟨3450369,3740102⟩,
  ⟨3450325,3740062⟩,
  ⟨3450281,3740021⟩,
  ⟨3450236,3739981⟩,
  ⟨3450192,3739941⟩,
  ⟨3450148,3739901⟩,
  ⟨3450103,3739861⟩,
  ⟨3450059,3739821⟩,
  ⟨3450014,3739781⟩,
  ⟨3449970,3739740⟩,
  ⟨3449926,3739700⟩,
  ⟨3449881,3739660⟩,
  ⟨3449837,3739620⟩,
  ⟨3449793,3739580⟩,
  ⟨3449748,3739540⟩,
  ⟨3449704,3739500⟩,
  ⟨3449660,3739460⟩,
  ⟨3449615,3739419⟩,
  ⟨3449571,3739379⟩,
  ⟨3449527,3739339⟩,
  ⟨3449482,3739299⟩,
  ⟨3449438,3739259⟩,
  ⟨3449394,3739219⟩,
  ⟨3449350,3739179⟩,
  ⟨3449305,3739139⟩
]

theorem screenA294200Block12512_12544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12512 screenA294200Boundary12544 screenA294200Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12512 screenA294200Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12544_12576 : List CellEndpoint := [
  ⟨3449261,3739099⟩,
  ⟨3449217,3739059⟩,
  ⟨3449172,3739019⟩,
  ⟨3449128,3738978⟩,
  ⟨3449084,3738938⟩,
  ⟨3449040,3738898⟩,
  ⟨3448995,3738858⟩,
  ⟨3448951,3738818⟩,
  ⟨3448907,3738778⟩,
  ⟨3448862,3738738⟩,
  ⟨3448818,3738698⟩,
  ⟨3448774,3738658⟩,
  ⟨3448730,3738618⟩,
  ⟨3448685,3738578⟩,
  ⟨3448641,3738538⟩,
  ⟨3448597,3738498⟩,
  ⟨3448553,3738458⟩,
  ⟨3448508,3738418⟩,
  ⟨3448464,3738378⟩,
  ⟨3448420,3738338⟩,
  ⟨3448376,3738298⟩,
  ⟨3448331,3738258⟩,
  ⟨3448287,3738218⟩,
  ⟨3448243,3738177⟩,
  ⟨3448199,3738137⟩,
  ⟨3448154,3738097⟩,
  ⟨3448110,3738057⟩,
  ⟨3448066,3738017⟩,
  ⟨3448022,3737977⟩,
  ⟨3447978,3737937⟩,
  ⟨3447933,3737897⟩,
  ⟨3447889,3737857⟩
]

theorem screenA294200Block12544_12576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12544 screenA294200Boundary12576 screenA294200Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12544 screenA294200Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12576_12608 : List CellEndpoint := [
  ⟨3447845,3737817⟩,
  ⟨3447801,3737777⟩,
  ⟨3447756,3737737⟩,
  ⟨3447712,3737697⟩,
  ⟨3447668,3737657⟩,
  ⟨3447624,3737617⟩,
  ⟨3447580,3737578⟩,
  ⟨3447535,3737538⟩,
  ⟨3447491,3737498⟩,
  ⟨3447447,3737458⟩,
  ⟨3447403,3737418⟩,
  ⟨3447359,3737378⟩,
  ⟨3447315,3737338⟩,
  ⟨3447270,3737298⟩,
  ⟨3447226,3737258⟩,
  ⟨3447182,3737218⟩,
  ⟨3447138,3737178⟩,
  ⟨3447094,3737138⟩,
  ⟨3447050,3737098⟩,
  ⟨3447005,3737058⟩,
  ⟨3446961,3737018⟩,
  ⟨3446917,3736978⟩,
  ⟨3446873,3736938⟩,
  ⟨3446829,3736898⟩,
  ⟨3446785,3736858⟩,
  ⟨3446740,3736818⟩,
  ⟨3446696,3736778⟩,
  ⟨3446652,3736739⟩,
  ⟨3446608,3736699⟩,
  ⟨3446564,3736659⟩,
  ⟨3446520,3736619⟩,
  ⟨3446476,3736579⟩
]

theorem screenA294200Block12576_12608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12576 screenA294200Boundary12608 screenA294200Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12576 screenA294200Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12608_12640 : List CellEndpoint := [
  ⟨3446432,3736539⟩,
  ⟨3446387,3736499⟩,
  ⟨3446343,3736459⟩,
  ⟨3446299,3736419⟩,
  ⟨3446255,3736379⟩,
  ⟨3446211,3736340⟩,
  ⟨3446167,3736300⟩,
  ⟨3446123,3736260⟩,
  ⟨3446079,3736220⟩,
  ⟨3446035,3736180⟩,
  ⟨3445990,3736140⟩,
  ⟨3445946,3736100⟩,
  ⟨3445902,3736060⟩,
  ⟨3445858,3736020⟩,
  ⟨3445814,3735981⟩,
  ⟨3445770,3735941⟩,
  ⟨3445726,3735901⟩,
  ⟨3445682,3735861⟩,
  ⟨3445638,3735821⟩,
  ⟨3445594,3735781⟩,
  ⟨3445549,3735741⟩,
  ⟨3445505,3735702⟩,
  ⟨3445461,3735662⟩,
  ⟨3445417,3735622⟩,
  ⟨3445373,3735582⟩,
  ⟨3445329,3735542⟩,
  ⟨3445285,3735502⟩,
  ⟨3445241,3735463⟩,
  ⟨3445197,3735423⟩,
  ⟨3445153,3735383⟩,
  ⟨3445109,3735343⟩,
  ⟨3445065,3735303⟩
]

theorem screenA294200Block12608_12640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12608 screenA294200Boundary12640 screenA294200Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12608 screenA294200Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12640_12672 : List CellEndpoint := [
  ⟨3445021,3735263⟩,
  ⟨3444977,3735224⟩,
  ⟨3444933,3735184⟩,
  ⟨3444889,3735144⟩,
  ⟨3444845,3735104⟩,
  ⟨3444801,3735064⟩,
  ⟨3444757,3735025⟩,
  ⟨3444713,3734985⟩,
  ⟨3444669,3734945⟩,
  ⟨3444625,3734905⟩,
  ⟨3444580,3734865⟩,
  ⟨3444536,3734826⟩,
  ⟨3444492,3734786⟩,
  ⟨3444448,3734746⟩,
  ⟨3444404,3734706⟩,
  ⟨3444360,3734667⟩,
  ⟨3444316,3734627⟩,
  ⟨3444272,3734587⟩,
  ⟨3444228,3734547⟩,
  ⟨3444184,3734507⟩,
  ⟨3444141,3734468⟩,
  ⟨3444097,3734428⟩,
  ⟨3444053,3734388⟩,
  ⟨3444009,3734348⟩,
  ⟨3443965,3734309⟩,
  ⟨3443921,3734269⟩,
  ⟨3443877,3734229⟩,
  ⟨3443833,3734189⟩,
  ⟨3443789,3734150⟩,
  ⟨3443745,3734110⟩,
  ⟨3443701,3734070⟩,
  ⟨3443657,3734030⟩
]

theorem screenA294200Block12640_12672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12640 screenA294200Boundary12672 screenA294200Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12640 screenA294200Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12672_12704 : List CellEndpoint := [
  ⟨3443613,3733991⟩,
  ⟨3443569,3733951⟩,
  ⟨3443525,3733911⟩,
  ⟨3443481,3733872⟩,
  ⟨3443437,3733832⟩,
  ⟨3443393,3733792⟩,
  ⟨3443349,3733752⟩,
  ⟨3443305,3733713⟩,
  ⟨3443261,3733673⟩,
  ⟨3443217,3733633⟩,
  ⟨3443174,3733594⟩,
  ⟨3443130,3733554⟩,
  ⟨3443086,3733514⟩,
  ⟨3443042,3733474⟩,
  ⟨3442998,3733435⟩,
  ⟨3442954,3733395⟩,
  ⟨3442910,3733355⟩,
  ⟨3442866,3733316⟩,
  ⟨3442822,3733276⟩,
  ⟨3442778,3733236⟩,
  ⟨3442734,3733197⟩,
  ⟨3442691,3733157⟩,
  ⟨3442647,3733117⟩,
  ⟨3442603,3733078⟩,
  ⟨3442559,3733038⟩,
  ⟨3442515,3732998⟩,
  ⟨3442471,3732959⟩,
  ⟨3442427,3732919⟩,
  ⟨3442383,3732879⟩,
  ⟨3442339,3732840⟩,
  ⟨3442296,3732800⟩,
  ⟨3442252,3732760⟩
]

theorem screenA294200Block12672_12704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12672 screenA294200Boundary12704 screenA294200Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12672 screenA294200Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12704_12736 : List CellEndpoint := [
  ⟨3442208,3732721⟩,
  ⟨3442164,3732681⟩,
  ⟨3442120,3732642⟩,
  ⟨3442076,3732602⟩,
  ⟨3442032,3732562⟩,
  ⟨3441989,3732523⟩,
  ⟨3441945,3732483⟩,
  ⟨3441901,3732443⟩,
  ⟨3441857,3732404⟩,
  ⟨3441813,3732364⟩,
  ⟨3441769,3732325⟩,
  ⟨3441726,3732285⟩,
  ⟨3441682,3732245⟩,
  ⟨3441638,3732206⟩,
  ⟨3441594,3732166⟩,
  ⟨3441550,3732127⟩,
  ⟨3441506,3732087⟩,
  ⟨3441463,3732047⟩,
  ⟨3441419,3732008⟩,
  ⟨3441375,3731968⟩,
  ⟨3441331,3731929⟩,
  ⟨3441287,3731889⟩,
  ⟨3441244,3731849⟩,
  ⟨3441200,3731810⟩,
  ⟨3441156,3731770⟩,
  ⟨3441112,3731731⟩,
  ⟨3441068,3731691⟩,
  ⟨3441025,3731652⟩,
  ⟨3440981,3731612⟩,
  ⟨3440937,3731572⟩,
  ⟨3440893,3731533⟩,
  ⟨3440849,3731493⟩
]

theorem screenA294200Block12704_12736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12704 screenA294200Boundary12736 screenA294200Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12704 screenA294200Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12736_12768 : List CellEndpoint := [
  ⟨3440806,3731454⟩,
  ⟨3440762,3731414⟩,
  ⟨3440718,3731375⟩,
  ⟨3440674,3731335⟩,
  ⟨3440630,3731296⟩,
  ⟨3440587,3731256⟩,
  ⟨3440543,3731216⟩,
  ⟨3440499,3731177⟩,
  ⟨3440455,3731137⟩,
  ⟨3440412,3731098⟩,
  ⟨3440368,3731058⟩,
  ⟨3440324,3731019⟩,
  ⟨3440280,3730979⟩,
  ⟨3440237,3730940⟩,
  ⟨3440193,3730900⟩,
  ⟨3440149,3730861⟩,
  ⟨3440105,3730821⟩,
  ⟨3440062,3730782⟩,
  ⟨3440018,3730742⟩,
  ⟨3439974,3730703⟩,
  ⟨3439930,3730663⟩,
  ⟨3439887,3730624⟩,
  ⟨3439843,3730584⟩,
  ⟨3439799,3730545⟩,
  ⟨3439756,3730505⟩,
  ⟨3439712,3730466⟩,
  ⟨3439668,3730426⟩,
  ⟨3439624,3730387⟩,
  ⟨3439581,3730347⟩,
  ⟨3439537,3730308⟩,
  ⟨3439493,3730268⟩,
  ⟨3439450,3730229⟩
]

theorem screenA294200Block12736_12768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12736 screenA294200Boundary12768 screenA294200Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12736 screenA294200Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12768_12800 : List CellEndpoint := [
  ⟨3439406,3730189⟩,
  ⟨3439362,3730150⟩,
  ⟨3439319,3730111⟩,
  ⟨3439275,3730071⟩,
  ⟨3439231,3730032⟩,
  ⟨3439187,3729992⟩,
  ⟨3439144,3729953⟩,
  ⟨3439100,3729913⟩,
  ⟨3439056,3729874⟩,
  ⟨3439013,3729834⟩,
  ⟨3438969,3729795⟩,
  ⟨3438925,3729755⟩,
  ⟨3438882,3729716⟩,
  ⟨3438838,3729677⟩,
  ⟨3438794,3729637⟩,
  ⟨3438751,3729598⟩,
  ⟨3438707,3729558⟩,
  ⟨3438663,3729519⟩,
  ⟨3438620,3729479⟩,
  ⟨3438576,3729440⟩,
  ⟨3438533,3729401⟩,
  ⟨3438489,3729361⟩,
  ⟨3438445,3729322⟩,
  ⟨3438402,3729282⟩,
  ⟨3438358,3729243⟩,
  ⟨3438314,3729204⟩,
  ⟨3438271,3729164⟩,
  ⟨3438227,3729125⟩,
  ⟨3438183,3729085⟩,
  ⟨3438140,3729046⟩,
  ⟨3438096,3729007⟩,
  ⟨3438053,3728967⟩
]

theorem screenA294200Block12768_12800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12768 screenA294200Boundary12800 screenA294200Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12768 screenA294200Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12288_12352 : List CellEndpoint := screenA294200Rows12288_12320++screenA294200Rows12320_12352
theorem screenA294200Block12288_12352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary12352 screenA294200Rows12288_12352 :=
  screenA294200Block12288_12320.append screenA294200Block12320_12352

def screenA294200Rows12352_12416 : List CellEndpoint := screenA294200Rows12352_12384++screenA294200Rows12384_12416
theorem screenA294200Block12352_12416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12352 screenA294200Boundary12416 screenA294200Rows12352_12416 :=
  screenA294200Block12352_12384.append screenA294200Block12384_12416

def screenA294200Rows12288_12416 : List CellEndpoint := screenA294200Rows12288_12352++screenA294200Rows12352_12416
theorem screenA294200Block12288_12416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary12416 screenA294200Rows12288_12416 :=
  screenA294200Block12288_12352.append screenA294200Block12352_12416

def screenA294200Rows12416_12480 : List CellEndpoint := screenA294200Rows12416_12448++screenA294200Rows12448_12480
theorem screenA294200Block12416_12480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12416 screenA294200Boundary12480 screenA294200Rows12416_12480 :=
  screenA294200Block12416_12448.append screenA294200Block12448_12480

def screenA294200Rows12480_12544 : List CellEndpoint := screenA294200Rows12480_12512++screenA294200Rows12512_12544
theorem screenA294200Block12480_12544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12480 screenA294200Boundary12544 screenA294200Rows12480_12544 :=
  screenA294200Block12480_12512.append screenA294200Block12512_12544

def screenA294200Rows12416_12544 : List CellEndpoint := screenA294200Rows12416_12480++screenA294200Rows12480_12544
theorem screenA294200Block12416_12544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12416 screenA294200Boundary12544 screenA294200Rows12416_12544 :=
  screenA294200Block12416_12480.append screenA294200Block12480_12544

def screenA294200Rows12288_12544 : List CellEndpoint := screenA294200Rows12288_12416++screenA294200Rows12416_12544
theorem screenA294200Block12288_12544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary12544 screenA294200Rows12288_12544 :=
  screenA294200Block12288_12416.append screenA294200Block12416_12544

def screenA294200Rows12544_12608 : List CellEndpoint := screenA294200Rows12544_12576++screenA294200Rows12576_12608
theorem screenA294200Block12544_12608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12544 screenA294200Boundary12608 screenA294200Rows12544_12608 :=
  screenA294200Block12544_12576.append screenA294200Block12576_12608

def screenA294200Rows12608_12672 : List CellEndpoint := screenA294200Rows12608_12640++screenA294200Rows12640_12672
theorem screenA294200Block12608_12672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12608 screenA294200Boundary12672 screenA294200Rows12608_12672 :=
  screenA294200Block12608_12640.append screenA294200Block12640_12672

def screenA294200Rows12544_12672 : List CellEndpoint := screenA294200Rows12544_12608++screenA294200Rows12608_12672
theorem screenA294200Block12544_12672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12544 screenA294200Boundary12672 screenA294200Rows12544_12672 :=
  screenA294200Block12544_12608.append screenA294200Block12608_12672

def screenA294200Rows12672_12736 : List CellEndpoint := screenA294200Rows12672_12704++screenA294200Rows12704_12736
theorem screenA294200Block12672_12736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12672 screenA294200Boundary12736 screenA294200Rows12672_12736 :=
  screenA294200Block12672_12704.append screenA294200Block12704_12736

def screenA294200Rows12736_12800 : List CellEndpoint := screenA294200Rows12736_12768++screenA294200Rows12768_12800
theorem screenA294200Block12736_12800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12736 screenA294200Boundary12800 screenA294200Rows12736_12800 :=
  screenA294200Block12736_12768.append screenA294200Block12768_12800

def screenA294200Rows12672_12800 : List CellEndpoint := screenA294200Rows12672_12736++screenA294200Rows12736_12800
theorem screenA294200Block12672_12800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12672 screenA294200Boundary12800 screenA294200Rows12672_12800 :=
  screenA294200Block12672_12736.append screenA294200Block12736_12800

def screenA294200Rows12544_12800 : List CellEndpoint := screenA294200Rows12544_12672++screenA294200Rows12672_12800
theorem screenA294200Block12544_12800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12544 screenA294200Boundary12800 screenA294200Rows12544_12800 :=
  screenA294200Block12544_12672.append screenA294200Block12672_12800

def screenA294200Rows12288_12800 : List CellEndpoint := screenA294200Rows12288_12544++screenA294200Rows12544_12800
theorem screenA294200Block12288_12800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary12800 screenA294200Rows12288_12800 :=
  screenA294200Block12288_12544.append screenA294200Block12544_12800

end V8.RealModel.ScreenGrid
