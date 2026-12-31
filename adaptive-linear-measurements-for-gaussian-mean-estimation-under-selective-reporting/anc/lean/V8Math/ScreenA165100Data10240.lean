import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows10240_10272 : List CellEndpoint := [
  ⟨3396841,3689550⟩,
  ⟨3396786,3689501⟩,
  ⟨3396731,3689451⟩,
  ⟨3396677,3689401⟩,
  ⟨3396622,3689352⟩,
  ⟨3396567,3689302⟩,
  ⟨3396513,3689252⟩,
  ⟨3396458,3689203⟩,
  ⟨3396404,3689153⟩,
  ⟨3396349,3689103⟩,
  ⟨3396294,3689054⟩,
  ⟨3396240,3689004⟩,
  ⟨3396185,3688954⟩,
  ⟨3396130,3688905⟩,
  ⟨3396076,3688855⟩,
  ⟨3396021,3688806⟩,
  ⟨3395967,3688756⟩,
  ⟨3395912,3688706⟩,
  ⟨3395857,3688657⟩,
  ⟨3395803,3688607⟩,
  ⟨3395748,3688557⟩,
  ⟨3395694,3688508⟩,
  ⟨3395639,3688458⟩,
  ⟨3395585,3688409⟩,
  ⟨3395530,3688359⟩,
  ⟨3395475,3688309⟩,
  ⟨3395421,3688260⟩,
  ⟨3395366,3688210⟩,
  ⟨3395312,3688161⟩,
  ⟨3395257,3688111⟩,
  ⟨3395203,3688062⟩,
  ⟨3395148,3688012⟩
]

theorem screenA165100Block10240_10272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary10272 screenA165100Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10240 screenA165100Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10272_10304 : List CellEndpoint := [
  ⟨3395094,3687962⟩,
  ⟨3395039,3687913⟩,
  ⟨3394985,3687863⟩,
  ⟨3394930,3687814⟩,
  ⟨3394876,3687764⟩,
  ⟨3394821,3687715⟩,
  ⟨3394767,3687665⟩,
  ⟨3394712,3687616⟩,
  ⟨3394658,3687566⟩,
  ⟨3394603,3687517⟩,
  ⟨3394549,3687467⟩,
  ⟨3394494,3687418⟩,
  ⟨3394440,3687368⟩,
  ⟨3394385,3687319⟩,
  ⟨3394331,3687269⟩,
  ⟨3394276,3687220⟩,
  ⟨3394222,3687170⟩,
  ⟨3394167,3687121⟩,
  ⟨3394113,3687071⟩,
  ⟨3394059,3687022⟩,
  ⟨3394004,3686972⟩,
  ⟨3393950,3686923⟩,
  ⟨3393895,3686873⟩,
  ⟨3393841,3686824⟩,
  ⟨3393786,3686774⟩,
  ⟨3393732,3686725⟩,
  ⟨3393678,3686675⟩,
  ⟨3393623,3686626⟩,
  ⟨3393569,3686577⟩,
  ⟨3393514,3686527⟩,
  ⟨3393460,3686478⟩,
  ⟨3393406,3686428⟩
]

theorem screenA165100Block10272_10304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10272 screenA165100Boundary10304 screenA165100Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10272 screenA165100Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10304_10336 : List CellEndpoint := [
  ⟨3393351,3686379⟩,
  ⟨3393297,3686329⟩,
  ⟨3393242,3686280⟩,
  ⟨3393188,3686231⟩,
  ⟨3393134,3686181⟩,
  ⟨3393079,3686132⟩,
  ⟨3393025,3686082⟩,
  ⟨3392971,3686033⟩,
  ⟨3392916,3685984⟩,
  ⟨3392862,3685934⟩,
  ⟨3392807,3685885⟩,
  ⟨3392753,3685835⟩,
  ⟨3392699,3685786⟩,
  ⟨3392644,3685737⟩,
  ⟨3392590,3685687⟩,
  ⟨3392536,3685638⟩,
  ⟨3392481,3685589⟩,
  ⟨3392427,3685539⟩,
  ⟨3392373,3685490⟩,
  ⟨3392318,3685441⟩,
  ⟨3392264,3685391⟩,
  ⟨3392210,3685342⟩,
  ⟨3392156,3685293⟩,
  ⟨3392101,3685243⟩,
  ⟨3392047,3685194⟩,
  ⟨3391993,3685145⟩,
  ⟨3391938,3685095⟩,
  ⟨3391884,3685046⟩,
  ⟨3391830,3684997⟩,
  ⟨3391776,3684947⟩,
  ⟨3391721,3684898⟩,
  ⟨3391667,3684849⟩
]

theorem screenA165100Block10304_10336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10304 screenA165100Boundary10336 screenA165100Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10304 screenA165100Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10336_10368 : List CellEndpoint := [
  ⟨3391613,3684800⟩,
  ⟨3391559,3684750⟩,
  ⟨3391504,3684701⟩,
  ⟨3391450,3684652⟩,
  ⟨3391396,3684602⟩,
  ⟨3391342,3684553⟩,
  ⟨3391287,3684504⟩,
  ⟨3391233,3684455⟩,
  ⟨3391179,3684405⟩,
  ⟨3391125,3684356⟩,
  ⟨3391070,3684307⟩,
  ⟨3391016,3684258⟩,
  ⟨3390962,3684208⟩,
  ⟨3390908,3684159⟩,
  ⟨3390854,3684110⟩,
  ⟨3390799,3684061⟩,
  ⟨3390745,3684012⟩,
  ⟨3390691,3683962⟩,
  ⟨3390637,3683913⟩,
  ⟨3390583,3683864⟩,
  ⟨3390528,3683815⟩,
  ⟨3390474,3683765⟩,
  ⟨3390420,3683716⟩,
  ⟨3390366,3683667⟩,
  ⟨3390312,3683618⟩,
  ⟨3390258,3683569⟩,
  ⟨3390203,3683520⟩,
  ⟨3390149,3683470⟩,
  ⟨3390095,3683421⟩,
  ⟨3390041,3683372⟩,
  ⟨3389987,3683323⟩,
  ⟨3389933,3683274⟩
]

theorem screenA165100Block10336_10368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10336 screenA165100Boundary10368 screenA165100Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10336 screenA165100Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10368_10400 : List CellEndpoint := [
  ⟨3389879,3683225⟩,
  ⟨3389824,3683175⟩,
  ⟨3389770,3683126⟩,
  ⟨3389716,3683077⟩,
  ⟨3389662,3683028⟩,
  ⟨3389608,3682979⟩,
  ⟨3389554,3682930⟩,
  ⟨3389500,3682881⟩,
  ⟨3389446,3682831⟩,
  ⟨3389392,3682782⟩,
  ⟨3389337,3682733⟩,
  ⟨3389283,3682684⟩,
  ⟨3389229,3682635⟩,
  ⟨3389175,3682586⟩,
  ⟨3389121,3682537⟩,
  ⟨3389067,3682488⟩,
  ⟨3389013,3682439⟩,
  ⟨3388959,3682390⟩,
  ⟨3388905,3682340⟩,
  ⟨3388851,3682291⟩,
  ⟨3388797,3682242⟩,
  ⟨3388743,3682193⟩,
  ⟨3388689,3682144⟩,
  ⟨3388635,3682095⟩,
  ⟨3388581,3682046⟩,
  ⟨3388527,3681997⟩,
  ⟨3388473,3681948⟩,
  ⟨3388419,3681899⟩,
  ⟨3388365,3681850⟩,
  ⟨3388310,3681801⟩,
  ⟨3388256,3681752⟩,
  ⟨3388202,3681703⟩
]

theorem screenA165100Block10368_10400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10368 screenA165100Boundary10400 screenA165100Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10368 screenA165100Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10400_10432 : List CellEndpoint := [
  ⟨3388148,3681654⟩,
  ⟨3388095,3681605⟩,
  ⟨3388041,3681556⟩,
  ⟨3387987,3681507⟩,
  ⟨3387933,3681458⟩,
  ⟨3387879,3681409⟩,
  ⟨3387825,3681360⟩,
  ⟨3387771,3681311⟩,
  ⟨3387717,3681262⟩,
  ⟨3387663,3681213⟩,
  ⟨3387609,3681164⟩,
  ⟨3387555,3681115⟩,
  ⟨3387501,3681066⟩,
  ⟨3387447,3681017⟩,
  ⟨3387393,3680968⟩,
  ⟨3387339,3680919⟩,
  ⟨3387285,3680870⟩,
  ⟨3387231,3680821⟩,
  ⟨3387177,3680772⟩,
  ⟨3387123,3680723⟩,
  ⟨3387069,3680674⟩,
  ⟨3387015,3680625⟩,
  ⟨3386962,3680576⟩,
  ⟨3386908,3680527⟩,
  ⟨3386854,3680479⟩,
  ⟨3386800,3680430⟩,
  ⟨3386746,3680381⟩,
  ⟨3386692,3680332⟩,
  ⟨3386638,3680283⟩,
  ⟨3386584,3680234⟩,
  ⟨3386530,3680185⟩,
  ⟨3386477,3680136⟩
]

theorem screenA165100Block10400_10432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10400 screenA165100Boundary10432 screenA165100Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10400 screenA165100Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10432_10464 : List CellEndpoint := [
  ⟨3386423,3680087⟩,
  ⟨3386369,3680038⟩,
  ⟨3386315,3679990⟩,
  ⟨3386261,3679941⟩,
  ⟨3386207,3679892⟩,
  ⟨3386153,3679843⟩,
  ⟨3386100,3679794⟩,
  ⟨3386046,3679745⟩,
  ⟨3385992,3679696⟩,
  ⟨3385938,3679647⟩,
  ⟨3385884,3679599⟩,
  ⟨3385830,3679550⟩,
  ⟨3385777,3679501⟩,
  ⟨3385723,3679452⟩,
  ⟨3385669,3679403⟩,
  ⟨3385615,3679354⟩,
  ⟨3385561,3679306⟩,
  ⟨3385508,3679257⟩,
  ⟨3385454,3679208⟩,
  ⟨3385400,3679159⟩,
  ⟨3385346,3679110⟩,
  ⟨3385292,3679062⟩,
  ⟨3385239,3679013⟩,
  ⟨3385185,3678964⟩,
  ⟨3385131,3678915⟩,
  ⟨3385077,3678866⟩,
  ⟨3385024,3678818⟩,
  ⟨3384970,3678769⟩,
  ⟨3384916,3678720⟩,
  ⟨3384862,3678671⟩,
  ⟨3384809,3678623⟩,
  ⟨3384755,3678574⟩
]

theorem screenA165100Block10432_10464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10432 screenA165100Boundary10464 screenA165100Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10432 screenA165100Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10464_10496 : List CellEndpoint := [
  ⟨3384701,3678525⟩,
  ⟨3384647,3678476⟩,
  ⟨3384594,3678427⟩,
  ⟨3384540,3678379⟩,
  ⟨3384486,3678330⟩,
  ⟨3384432,3678281⟩,
  ⟨3384379,3678233⟩,
  ⟨3384325,3678184⟩,
  ⟨3384271,3678135⟩,
  ⟨3384218,3678086⟩,
  ⟨3384164,3678038⟩,
  ⟨3384110,3677989⟩,
  ⟨3384056,3677940⟩,
  ⟨3384003,3677892⟩,
  ⟨3383949,3677843⟩,
  ⟨3383895,3677794⟩,
  ⟨3383842,3677745⟩,
  ⟨3383788,3677697⟩,
  ⟨3383734,3677648⟩,
  ⟨3383681,3677599⟩,
  ⟨3383627,3677551⟩,
  ⟨3383573,3677502⟩,
  ⟨3383520,3677453⟩,
  ⟨3383466,3677405⟩,
  ⟨3383412,3677356⟩,
  ⟨3383359,3677307⟩,
  ⟨3383305,3677259⟩,
  ⟨3383252,3677210⟩,
  ⟨3383198,3677161⟩,
  ⟨3383144,3677113⟩,
  ⟨3383091,3677064⟩,
  ⟨3383037,3677015⟩
]

theorem screenA165100Block10464_10496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10464 screenA165100Boundary10496 screenA165100Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10464 screenA165100Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10496_10528 : List CellEndpoint := [
  ⟨3382984,3676967⟩,
  ⟨3382930,3676918⟩,
  ⟨3382876,3676870⟩,
  ⟨3382823,3676821⟩,
  ⟨3382769,3676772⟩,
  ⟨3382716,3676724⟩,
  ⟨3382662,3676675⟩,
  ⟨3382608,3676627⟩,
  ⟨3382555,3676578⟩,
  ⟨3382501,3676529⟩,
  ⟨3382448,3676481⟩,
  ⟨3382394,3676432⟩,
  ⟨3382340,3676384⟩,
  ⟨3382287,3676335⟩,
  ⟨3382233,3676286⟩,
  ⟨3382180,3676238⟩,
  ⟨3382126,3676189⟩,
  ⟨3382073,3676141⟩,
  ⟨3382019,3676092⟩,
  ⟨3381966,3676044⟩,
  ⟨3381912,3675995⟩,
  ⟨3381859,3675947⟩,
  ⟨3381805,3675898⟩,
  ⟨3381752,3675850⟩,
  ⟨3381698,3675801⟩,
  ⟨3381645,3675752⟩,
  ⟨3381591,3675704⟩,
  ⟨3381538,3675655⟩,
  ⟨3381484,3675607⟩,
  ⟨3381431,3675558⟩,
  ⟨3381377,3675510⟩,
  ⟨3381324,3675461⟩
]

theorem screenA165100Block10496_10528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10496 screenA165100Boundary10528 screenA165100Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10496 screenA165100Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10528_10560 : List CellEndpoint := [
  ⟨3381270,3675413⟩,
  ⟨3381217,3675364⟩,
  ⟨3381163,3675316⟩,
  ⟨3381110,3675267⟩,
  ⟨3381056,3675219⟩,
  ⟨3381003,3675170⟩,
  ⟨3380949,3675122⟩,
  ⟨3380896,3675074⟩,
  ⟨3380842,3675025⟩,
  ⟨3380789,3674977⟩,
  ⟨3380735,3674928⟩,
  ⟨3380682,3674880⟩,
  ⟨3380628,3674831⟩,
  ⟨3380575,3674783⟩,
  ⟨3380522,3674734⟩,
  ⟨3380468,3674686⟩,
  ⟨3380415,3674637⟩,
  ⟨3380361,3674589⟩,
  ⟨3380308,3674541⟩,
  ⟨3380254,3674492⟩,
  ⟨3380201,3674444⟩,
  ⟨3380148,3674395⟩,
  ⟨3380094,3674347⟩,
  ⟨3380041,3674299⟩,
  ⟨3379987,3674250⟩,
  ⟨3379934,3674202⟩,
  ⟨3379881,3674153⟩,
  ⟨3379827,3674105⟩,
  ⟨3379774,3674057⟩,
  ⟨3379721,3674008⟩,
  ⟨3379667,3673960⟩,
  ⟨3379614,3673911⟩
]

theorem screenA165100Block10528_10560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10528 screenA165100Boundary10560 screenA165100Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10528 screenA165100Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10560_10592 : List CellEndpoint := [
  ⟨3379561,3673863⟩,
  ⟨3379507,3673815⟩,
  ⟨3379454,3673766⟩,
  ⟨3379400,3673718⟩,
  ⟨3379347,3673670⟩,
  ⟨3379294,3673621⟩,
  ⟨3379240,3673573⟩,
  ⟨3379187,3673525⟩,
  ⟨3379134,3673476⟩,
  ⟨3379080,3673428⟩,
  ⟨3379027,3673380⟩,
  ⟨3378974,3673331⟩,
  ⟨3378921,3673283⟩,
  ⟨3378867,3673235⟩,
  ⟨3378814,3673186⟩,
  ⟨3378761,3673138⟩,
  ⟨3378707,3673090⟩,
  ⟨3378654,3673041⟩,
  ⟨3378601,3672993⟩,
  ⟨3378547,3672945⟩,
  ⟨3378494,3672897⟩,
  ⟨3378441,3672848⟩,
  ⟨3378388,3672800⟩,
  ⟨3378334,3672752⟩,
  ⟨3378281,3672703⟩,
  ⟨3378228,3672655⟩,
  ⟨3378175,3672607⟩,
  ⟨3378121,3672559⟩,
  ⟨3378068,3672510⟩,
  ⟨3378015,3672462⟩,
  ⟨3377962,3672414⟩,
  ⟨3377908,3672366⟩
]

theorem screenA165100Block10560_10592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10560 screenA165100Boundary10592 screenA165100Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10560 screenA165100Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10592_10624 : List CellEndpoint := [
  ⟨3377855,3672317⟩,
  ⟨3377802,3672269⟩,
  ⟨3377749,3672221⟩,
  ⟨3377696,3672173⟩,
  ⟨3377642,3672124⟩,
  ⟨3377589,3672076⟩,
  ⟨3377536,3672028⟩,
  ⟨3377483,3671980⟩,
  ⟨3377429,3671932⟩,
  ⟨3377376,3671883⟩,
  ⟨3377323,3671835⟩,
  ⟨3377270,3671787⟩,
  ⟨3377217,3671739⟩,
  ⟨3377164,3671691⟩,
  ⟨3377110,3671642⟩,
  ⟨3377057,3671594⟩,
  ⟨3377004,3671546⟩,
  ⟨3376951,3671498⟩,
  ⟨3376898,3671450⟩,
  ⟨3376845,3671402⟩,
  ⟨3376791,3671353⟩,
  ⟨3376738,3671305⟩,
  ⟨3376685,3671257⟩,
  ⟨3376632,3671209⟩,
  ⟨3376579,3671161⟩,
  ⟨3376526,3671113⟩,
  ⟨3376473,3671064⟩,
  ⟨3376419,3671016⟩,
  ⟨3376366,3670968⟩,
  ⟨3376313,3670920⟩,
  ⟨3376260,3670872⟩,
  ⟨3376207,3670824⟩
]

theorem screenA165100Block10592_10624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10592 screenA165100Boundary10624 screenA165100Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10592 screenA165100Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10624_10656 : List CellEndpoint := [
  ⟨3376154,3670776⟩,
  ⟨3376101,3670728⟩,
  ⟨3376048,3670680⟩,
  ⟨3375995,3670631⟩,
  ⟨3375942,3670583⟩,
  ⟨3375888,3670535⟩,
  ⟨3375835,3670487⟩,
  ⟨3375782,3670439⟩,
  ⟨3375729,3670391⟩,
  ⟨3375676,3670343⟩,
  ⟨3375623,3670295⟩,
  ⟨3375570,3670247⟩,
  ⟨3375517,3670199⟩,
  ⟨3375464,3670151⟩,
  ⟨3375411,3670103⟩,
  ⟨3375358,3670054⟩,
  ⟨3375305,3670006⟩,
  ⟨3375252,3669958⟩,
  ⟨3375199,3669910⟩,
  ⟨3375146,3669862⟩,
  ⟨3375093,3669814⟩,
  ⟨3375040,3669766⟩,
  ⟨3374986,3669718⟩,
  ⟨3374933,3669670⟩,
  ⟨3374880,3669622⟩,
  ⟨3374827,3669574⟩,
  ⟨3374774,3669526⟩,
  ⟨3374721,3669478⟩,
  ⟨3374668,3669430⟩,
  ⟨3374615,3669382⟩,
  ⟨3374562,3669334⟩,
  ⟨3374509,3669286⟩
]

theorem screenA165100Block10624_10656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10624 screenA165100Boundary10656 screenA165100Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10624 screenA165100Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10656_10688 : List CellEndpoint := [
  ⟨3374456,3669238⟩,
  ⟨3374403,3669190⟩,
  ⟨3374350,3669142⟩,
  ⟨3374298,3669094⟩,
  ⟨3374245,3669046⟩,
  ⟨3374192,3668998⟩,
  ⟨3374139,3668950⟩,
  ⟨3374086,3668902⟩,
  ⟨3374033,3668854⟩,
  ⟨3373980,3668806⟩,
  ⟨3373927,3668758⟩,
  ⟨3373874,3668711⟩,
  ⟨3373821,3668663⟩,
  ⟨3373768,3668615⟩,
  ⟨3373715,3668567⟩,
  ⟨3373662,3668519⟩,
  ⟨3373609,3668471⟩,
  ⟨3373556,3668423⟩,
  ⟨3373503,3668375⟩,
  ⟨3373450,3668327⟩,
  ⟨3373398,3668279⟩,
  ⟨3373345,3668231⟩,
  ⟨3373292,3668183⟩,
  ⟨3373239,3668136⟩,
  ⟨3373186,3668088⟩,
  ⟨3373133,3668040⟩,
  ⟨3373080,3667992⟩,
  ⟨3373027,3667944⟩,
  ⟨3372974,3667896⟩,
  ⟨3372922,3667848⟩,
  ⟨3372869,3667800⟩,
  ⟨3372816,3667752⟩
]

theorem screenA165100Block10656_10688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10656 screenA165100Boundary10688 screenA165100Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10656 screenA165100Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10688_10720 : List CellEndpoint := [
  ⟨3372763,3667705⟩,
  ⟨3372710,3667657⟩,
  ⟨3372657,3667609⟩,
  ⟨3372605,3667561⟩,
  ⟨3372552,3667513⟩,
  ⟨3372499,3667465⟩,
  ⟨3372446,3667418⟩,
  ⟨3372393,3667370⟩,
  ⟨3372340,3667322⟩,
  ⟨3372288,3667274⟩,
  ⟨3372235,3667226⟩,
  ⟨3372182,3667178⟩,
  ⟨3372129,3667131⟩,
  ⟨3372076,3667083⟩,
  ⟨3372024,3667035⟩,
  ⟨3371971,3666987⟩,
  ⟨3371918,3666939⟩,
  ⟨3371865,3666892⟩,
  ⟨3371812,3666844⟩,
  ⟨3371760,3666796⟩,
  ⟨3371707,3666748⟩,
  ⟨3371654,3666700⟩,
  ⟨3371601,3666653⟩,
  ⟨3371548,3666605⟩,
  ⟨3371496,3666557⟩,
  ⟨3371443,3666509⟩,
  ⟨3371390,3666462⟩,
  ⟨3371337,3666414⟩,
  ⟨3371285,3666366⟩,
  ⟨3371232,3666318⟩,
  ⟨3371179,3666271⟩,
  ⟨3371126,3666223⟩
]

theorem screenA165100Block10688_10720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10688 screenA165100Boundary10720 screenA165100Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10688 screenA165100Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10720_10752 : List CellEndpoint := [
  ⟨3371074,3666175⟩,
  ⟨3371021,3666127⟩,
  ⟨3370968,3666080⟩,
  ⟨3370916,3666032⟩,
  ⟨3370863,3665984⟩,
  ⟨3370810,3665936⟩,
  ⟨3370757,3665889⟩,
  ⟨3370705,3665841⟩,
  ⟨3370652,3665793⟩,
  ⟨3370599,3665746⟩,
  ⟨3370547,3665698⟩,
  ⟨3370494,3665650⟩,
  ⟨3370441,3665603⟩,
  ⟨3370388,3665555⟩,
  ⟨3370336,3665507⟩,
  ⟨3370283,3665460⟩,
  ⟨3370230,3665412⟩,
  ⟨3370178,3665364⟩,
  ⟨3370125,3665317⟩,
  ⟨3370072,3665269⟩,
  ⟨3370020,3665221⟩,
  ⟨3369967,3665174⟩,
  ⟨3369914,3665126⟩,
  ⟨3369862,3665078⟩,
  ⟨3369809,3665031⟩,
  ⟨3369756,3664983⟩,
  ⟨3369704,3664935⟩,
  ⟨3369651,3664888⟩,
  ⟨3369599,3664840⟩,
  ⟨3369546,3664792⟩,
  ⟨3369493,3664745⟩,
  ⟨3369441,3664697⟩
]

theorem screenA165100Block10720_10752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10720 screenA165100Boundary10752 screenA165100Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10720 screenA165100Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10240_10304 : List CellEndpoint := screenA165100Rows10240_10272++screenA165100Rows10272_10304
theorem screenA165100Block10240_10304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary10304 screenA165100Rows10240_10304 :=
  screenA165100Block10240_10272.append screenA165100Block10272_10304

def screenA165100Rows10304_10368 : List CellEndpoint := screenA165100Rows10304_10336++screenA165100Rows10336_10368
theorem screenA165100Block10304_10368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10304 screenA165100Boundary10368 screenA165100Rows10304_10368 :=
  screenA165100Block10304_10336.append screenA165100Block10336_10368

def screenA165100Rows10240_10368 : List CellEndpoint := screenA165100Rows10240_10304++screenA165100Rows10304_10368
theorem screenA165100Block10240_10368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary10368 screenA165100Rows10240_10368 :=
  screenA165100Block10240_10304.append screenA165100Block10304_10368

def screenA165100Rows10368_10432 : List CellEndpoint := screenA165100Rows10368_10400++screenA165100Rows10400_10432
theorem screenA165100Block10368_10432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10368 screenA165100Boundary10432 screenA165100Rows10368_10432 :=
  screenA165100Block10368_10400.append screenA165100Block10400_10432

def screenA165100Rows10432_10496 : List CellEndpoint := screenA165100Rows10432_10464++screenA165100Rows10464_10496
theorem screenA165100Block10432_10496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10432 screenA165100Boundary10496 screenA165100Rows10432_10496 :=
  screenA165100Block10432_10464.append screenA165100Block10464_10496

def screenA165100Rows10368_10496 : List CellEndpoint := screenA165100Rows10368_10432++screenA165100Rows10432_10496
theorem screenA165100Block10368_10496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10368 screenA165100Boundary10496 screenA165100Rows10368_10496 :=
  screenA165100Block10368_10432.append screenA165100Block10432_10496

def screenA165100Rows10240_10496 : List CellEndpoint := screenA165100Rows10240_10368++screenA165100Rows10368_10496
theorem screenA165100Block10240_10496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary10496 screenA165100Rows10240_10496 :=
  screenA165100Block10240_10368.append screenA165100Block10368_10496

def screenA165100Rows10496_10560 : List CellEndpoint := screenA165100Rows10496_10528++screenA165100Rows10528_10560
theorem screenA165100Block10496_10560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10496 screenA165100Boundary10560 screenA165100Rows10496_10560 :=
  screenA165100Block10496_10528.append screenA165100Block10528_10560

def screenA165100Rows10560_10624 : List CellEndpoint := screenA165100Rows10560_10592++screenA165100Rows10592_10624
theorem screenA165100Block10560_10624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10560 screenA165100Boundary10624 screenA165100Rows10560_10624 :=
  screenA165100Block10560_10592.append screenA165100Block10592_10624

def screenA165100Rows10496_10624 : List CellEndpoint := screenA165100Rows10496_10560++screenA165100Rows10560_10624
theorem screenA165100Block10496_10624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10496 screenA165100Boundary10624 screenA165100Rows10496_10624 :=
  screenA165100Block10496_10560.append screenA165100Block10560_10624

def screenA165100Rows10624_10688 : List CellEndpoint := screenA165100Rows10624_10656++screenA165100Rows10656_10688
theorem screenA165100Block10624_10688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10624 screenA165100Boundary10688 screenA165100Rows10624_10688 :=
  screenA165100Block10624_10656.append screenA165100Block10656_10688

def screenA165100Rows10688_10752 : List CellEndpoint := screenA165100Rows10688_10720++screenA165100Rows10720_10752
theorem screenA165100Block10688_10752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10688 screenA165100Boundary10752 screenA165100Rows10688_10752 :=
  screenA165100Block10688_10720.append screenA165100Block10720_10752

def screenA165100Rows10624_10752 : List CellEndpoint := screenA165100Rows10624_10688++screenA165100Rows10688_10752
theorem screenA165100Block10624_10752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10624 screenA165100Boundary10752 screenA165100Rows10624_10752 :=
  screenA165100Block10624_10688.append screenA165100Block10688_10752

def screenA165100Rows10496_10752 : List CellEndpoint := screenA165100Rows10496_10624++screenA165100Rows10624_10752
theorem screenA165100Block10496_10752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10496 screenA165100Boundary10752 screenA165100Rows10496_10752 :=
  screenA165100Block10496_10624.append screenA165100Block10624_10752

def screenA165100Rows10240_10752 : List CellEndpoint := screenA165100Rows10240_10496++screenA165100Rows10496_10752
theorem screenA165100Block10240_10752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary10752 screenA165100Rows10240_10752 :=
  screenA165100Block10240_10496.append screenA165100Block10496_10752

end V8.RealModel.ScreenGrid
