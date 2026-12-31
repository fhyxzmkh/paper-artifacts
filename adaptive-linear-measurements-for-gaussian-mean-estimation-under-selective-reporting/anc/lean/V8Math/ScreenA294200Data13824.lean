import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows13824_13856 : List CellEndpoint := [
  ⟨3394668,3689954⟩,
  ⟨3394627,3689918⟩,
  ⟨3394586,3689881⟩,
  ⟨3394545,3689844⟩,
  ⟨3394504,3689807⟩,
  ⟨3394463,3689770⟩,
  ⟨3394422,3689734⟩,
  ⟨3394380,3689697⟩,
  ⟨3394339,3689660⟩,
  ⟨3394298,3689623⟩,
  ⟨3394257,3689587⟩,
  ⟨3394216,3689550⟩,
  ⟨3394175,3689513⟩,
  ⟨3394134,3689476⟩,
  ⟨3394093,3689439⟩,
  ⟨3394052,3689403⟩,
  ⟨3394011,3689366⟩,
  ⟨3393970,3689329⟩,
  ⟨3393929,3689292⟩,
  ⟨3393888,3689256⟩,
  ⟨3393847,3689219⟩,
  ⟨3393805,3689182⟩,
  ⟨3393764,3689145⟩,
  ⟨3393723,3689109⟩,
  ⟨3393682,3689072⟩,
  ⟨3393641,3689035⟩,
  ⟨3393600,3688998⟩,
  ⟨3393559,3688962⟩,
  ⟨3393518,3688925⟩,
  ⟨3393477,3688888⟩,
  ⟨3393436,3688851⟩,
  ⟨3393395,3688815⟩
]

theorem screenA294200Block13824_13856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13824 screenA294200Boundary13856 screenA294200Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13824 screenA294200Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13856_13888 : List CellEndpoint := [
  ⟨3393354,3688778⟩,
  ⟨3393313,3688741⟩,
  ⟨3393272,3688704⟩,
  ⟨3393231,3688668⟩,
  ⟨3393190,3688631⟩,
  ⟨3393149,3688594⟩,
  ⟨3393108,3688558⟩,
  ⟨3393067,3688521⟩,
  ⟨3393026,3688484⟩,
  ⟨3392985,3688447⟩,
  ⟨3392944,3688411⟩,
  ⟨3392903,3688374⟩,
  ⟨3392862,3688337⟩,
  ⟨3392821,3688301⟩,
  ⟨3392780,3688264⟩,
  ⟨3392739,3688227⟩,
  ⟨3392698,3688191⟩,
  ⟨3392657,3688154⟩,
  ⟨3392616,3688117⟩,
  ⟨3392575,3688080⟩,
  ⟨3392534,3688044⟩,
  ⟨3392493,3688007⟩,
  ⟨3392452,3687970⟩,
  ⟨3392411,3687934⟩,
  ⟨3392370,3687897⟩,
  ⟨3392329,3687860⟩,
  ⟨3392288,3687824⟩,
  ⟨3392247,3687787⟩,
  ⟨3392206,3687750⟩,
  ⟨3392165,3687714⟩,
  ⟨3392124,3687677⟩,
  ⟨3392083,3687640⟩
]

theorem screenA294200Block13856_13888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13856 screenA294200Boundary13888 screenA294200Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13856 screenA294200Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13888_13920 : List CellEndpoint := [
  ⟨3392042,3687604⟩,
  ⟨3392001,3687567⟩,
  ⟨3391960,3687530⟩,
  ⟨3391919,3687494⟩,
  ⟨3391878,3687457⟩,
  ⟨3391838,3687420⟩,
  ⟨3391797,3687384⟩,
  ⟨3391756,3687347⟩,
  ⟨3391715,3687311⟩,
  ⟨3391674,3687274⟩,
  ⟨3391633,3687237⟩,
  ⟨3391592,3687201⟩,
  ⟨3391551,3687164⟩,
  ⟨3391510,3687127⟩,
  ⟨3391469,3687091⟩,
  ⟨3391428,3687054⟩,
  ⟨3391387,3687018⟩,
  ⟨3391346,3686981⟩,
  ⟨3391305,3686944⟩,
  ⟨3391265,3686908⟩,
  ⟨3391224,3686871⟩,
  ⟨3391183,3686834⟩,
  ⟨3391142,3686798⟩,
  ⟨3391101,3686761⟩,
  ⟨3391060,3686725⟩,
  ⟨3391019,3686688⟩,
  ⟨3390978,3686651⟩,
  ⟨3390937,3686615⟩,
  ⟨3390896,3686578⟩,
  ⟨3390855,3686542⟩,
  ⟨3390815,3686505⟩,
  ⟨3390774,3686469⟩
]

theorem screenA294200Block13888_13920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13888 screenA294200Boundary13920 screenA294200Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13888 screenA294200Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13920_13952 : List CellEndpoint := [
  ⟨3390733,3686432⟩,
  ⟨3390692,3686395⟩,
  ⟨3390651,3686359⟩,
  ⟨3390610,3686322⟩,
  ⟨3390569,3686286⟩,
  ⟨3390528,3686249⟩,
  ⟨3390488,3686212⟩,
  ⟨3390447,3686176⟩,
  ⟨3390406,3686139⟩,
  ⟨3390365,3686103⟩,
  ⟨3390324,3686066⟩,
  ⟨3390283,3686030⟩,
  ⟨3390242,3685993⟩,
  ⟨3390201,3685957⟩,
  ⟨3390161,3685920⟩,
  ⟨3390120,3685883⟩,
  ⟨3390079,3685847⟩,
  ⟨3390038,3685810⟩,
  ⟨3389997,3685774⟩,
  ⟨3389956,3685737⟩,
  ⟨3389916,3685701⟩,
  ⟨3389875,3685664⟩,
  ⟨3389834,3685628⟩,
  ⟨3389793,3685591⟩,
  ⟨3389752,3685555⟩,
  ⟨3389711,3685518⟩,
  ⟨3389671,3685482⟩,
  ⟨3389630,3685445⟩,
  ⟨3389589,3685409⟩,
  ⟨3389548,3685372⟩,
  ⟨3389507,3685336⟩,
  ⟨3389466,3685299⟩
]

theorem screenA294200Block13920_13952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13920 screenA294200Boundary13952 screenA294200Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13920 screenA294200Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13952_13984 : List CellEndpoint := [
  ⟨3389426,3685262⟩,
  ⟨3389385,3685226⟩,
  ⟨3389344,3685189⟩,
  ⟨3389303,3685153⟩,
  ⟨3389262,3685116⟩,
  ⟨3389222,3685080⟩,
  ⟨3389181,3685043⟩,
  ⟨3389140,3685007⟩,
  ⟨3389099,3684971⟩,
  ⟨3389058,3684934⟩,
  ⟨3389018,3684898⟩,
  ⟨3388977,3684861⟩,
  ⟨3388936,3684825⟩,
  ⟨3388895,3684788⟩,
  ⟨3388854,3684752⟩,
  ⟨3388814,3684715⟩,
  ⟨3388773,3684679⟩,
  ⟨3388732,3684642⟩,
  ⟨3388691,3684606⟩,
  ⟨3388651,3684569⟩,
  ⟨3388610,3684533⟩,
  ⟨3388569,3684496⟩,
  ⟨3388528,3684460⟩,
  ⟨3388487,3684423⟩,
  ⟨3388447,3684387⟩,
  ⟨3388406,3684351⟩,
  ⟨3388365,3684314⟩,
  ⟨3388324,3684278⟩,
  ⟨3388284,3684241⟩,
  ⟨3388243,3684205⟩,
  ⟨3388202,3684168⟩,
  ⟨3388161,3684132⟩
]

theorem screenA294200Block13952_13984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13952 screenA294200Boundary13984 screenA294200Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13952 screenA294200Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13984_14016 : List CellEndpoint := [
  ⟨3388121,3684095⟩,
  ⟨3388080,3684059⟩,
  ⟨3388039,3684023⟩,
  ⟨3387998,3683986⟩,
  ⟨3387958,3683950⟩,
  ⟨3387917,3683913⟩,
  ⟨3387876,3683877⟩,
  ⟨3387836,3683840⟩,
  ⟨3387795,3683804⟩,
  ⟨3387754,3683768⟩,
  ⟨3387713,3683731⟩,
  ⟨3387673,3683695⟩,
  ⟨3387632,3683658⟩,
  ⟨3387591,3683622⟩,
  ⟨3387551,3683586⟩,
  ⟨3387510,3683549⟩,
  ⟨3387469,3683513⟩,
  ⟨3387428,3683476⟩,
  ⟨3387388,3683440⟩,
  ⟨3387347,3683404⟩,
  ⟨3387306,3683367⟩,
  ⟨3387266,3683331⟩,
  ⟨3387225,3683294⟩,
  ⟨3387184,3683258⟩,
  ⟨3387144,3683222⟩,
  ⟨3387103,3683185⟩,
  ⟨3387062,3683149⟩,
  ⟨3387021,3683113⟩,
  ⟨3386981,3683076⟩,
  ⟨3386940,3683040⟩,
  ⟨3386899,3683003⟩,
  ⟨3386859,3682967⟩
]

theorem screenA294200Block13984_14016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13984 screenA294200Boundary14016 screenA294200Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13984 screenA294200Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14016_14048 : List CellEndpoint := [
  ⟨3386818,3682931⟩,
  ⟨3386777,3682894⟩,
  ⟨3386737,3682858⟩,
  ⟨3386696,3682822⟩,
  ⟨3386655,3682785⟩,
  ⟨3386615,3682749⟩,
  ⟨3386574,3682713⟩,
  ⟨3386533,3682676⟩,
  ⟨3386493,3682640⟩,
  ⟨3386452,3682604⟩,
  ⟨3386412,3682567⟩,
  ⟨3386371,3682531⟩,
  ⟨3386330,3682494⟩,
  ⟨3386290,3682458⟩,
  ⟨3386249,3682422⟩,
  ⟨3386208,3682385⟩,
  ⟨3386168,3682349⟩,
  ⟨3386127,3682313⟩,
  ⟨3386086,3682277⟩,
  ⟨3386046,3682240⟩,
  ⟨3386005,3682204⟩,
  ⟨3385965,3682168⟩,
  ⟨3385924,3682131⟩,
  ⟨3385883,3682095⟩,
  ⟨3385843,3682059⟩,
  ⟨3385802,3682022⟩,
  ⟨3385762,3681986⟩,
  ⟨3385721,3681950⟩,
  ⟨3385680,3681913⟩,
  ⟨3385640,3681877⟩,
  ⟨3385599,3681841⟩,
  ⟨3385559,3681805⟩
]

theorem screenA294200Block14016_14048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14016 screenA294200Boundary14048 screenA294200Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14016 screenA294200Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14048_14080 : List CellEndpoint := [
  ⟨3385518,3681768⟩,
  ⟨3385477,3681732⟩,
  ⟨3385437,3681696⟩,
  ⟨3385396,3681659⟩,
  ⟨3385356,3681623⟩,
  ⟨3385315,3681587⟩,
  ⟨3385274,3681551⟩,
  ⟨3385234,3681514⟩,
  ⟨3385193,3681478⟩,
  ⟨3385153,3681442⟩,
  ⟨3385112,3681405⟩,
  ⟨3385071,3681369⟩,
  ⟨3385031,3681333⟩,
  ⟨3384990,3681297⟩,
  ⟨3384950,3681260⟩,
  ⟨3384909,3681224⟩,
  ⟨3384869,3681188⟩,
  ⟨3384828,3681152⟩,
  ⟨3384788,3681115⟩,
  ⟨3384747,3681079⟩,
  ⟨3384706,3681043⟩,
  ⟨3384666,3681007⟩,
  ⟨3384625,3680970⟩,
  ⟨3384585,3680934⟩,
  ⟨3384544,3680898⟩,
  ⟨3384504,3680862⟩,
  ⟨3384463,3680825⟩,
  ⟨3384423,3680789⟩,
  ⟨3384382,3680753⟩,
  ⟨3384341,3680717⟩,
  ⟨3384301,3680681⟩,
  ⟨3384260,3680644⟩
]

theorem screenA294200Block14048_14080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14048 screenA294200Boundary14080 screenA294200Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14048 screenA294200Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14080_14112 : List CellEndpoint := [
  ⟨3384220,3680608⟩,
  ⟨3384179,3680572⟩,
  ⟨3384139,3680536⟩,
  ⟨3384098,3680500⟩,
  ⟨3384058,3680463⟩,
  ⟨3384017,3680427⟩,
  ⟨3383977,3680391⟩,
  ⟨3383936,3680355⟩,
  ⟨3383896,3680318⟩,
  ⟨3383855,3680282⟩,
  ⟨3383815,3680246⟩,
  ⟨3383774,3680210⟩,
  ⟨3383734,3680174⟩,
  ⟨3383693,3680138⟩,
  ⟨3383653,3680101⟩,
  ⟨3383612,3680065⟩,
  ⟨3383572,3680029⟩,
  ⟨3383531,3679993⟩,
  ⟨3383491,3679957⟩,
  ⟨3383450,3679920⟩,
  ⟨3383410,3679884⟩,
  ⟨3383369,3679848⟩,
  ⟨3383329,3679812⟩,
  ⟨3383288,3679776⟩,
  ⟨3383248,3679740⟩,
  ⟨3383207,3679703⟩,
  ⟨3383167,3679667⟩,
  ⟨3383126,3679631⟩,
  ⟨3383086,3679595⟩,
  ⟨3383045,3679559⟩,
  ⟨3383005,3679523⟩,
  ⟨3382964,3679487⟩
]

theorem screenA294200Block14080_14112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14080 screenA294200Boundary14112 screenA294200Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14080 screenA294200Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14112_14144 : List CellEndpoint := [
  ⟨3382924,3679450⟩,
  ⟨3382884,3679414⟩,
  ⟨3382843,3679378⟩,
  ⟨3382803,3679342⟩,
  ⟨3382762,3679306⟩,
  ⟨3382722,3679270⟩,
  ⟨3382681,3679234⟩,
  ⟨3382641,3679197⟩,
  ⟨3382600,3679161⟩,
  ⟨3382560,3679125⟩,
  ⟨3382519,3679089⟩,
  ⟨3382479,3679053⟩,
  ⟨3382439,3679017⟩,
  ⟨3382398,3678981⟩,
  ⟨3382358,3678945⟩,
  ⟨3382317,3678908⟩,
  ⟨3382277,3678872⟩,
  ⟨3382236,3678836⟩,
  ⟨3382196,3678800⟩,
  ⟨3382156,3678764⟩,
  ⟨3382115,3678728⟩,
  ⟨3382075,3678692⟩,
  ⟨3382034,3678656⟩,
  ⟨3381994,3678620⟩,
  ⟨3381954,3678584⟩,
  ⟨3381913,3678547⟩,
  ⟨3381873,3678511⟩,
  ⟨3381832,3678475⟩,
  ⟨3381792,3678439⟩,
  ⟨3381751,3678403⟩,
  ⟨3381711,3678367⟩,
  ⟨3381671,3678331⟩
]

theorem screenA294200Block14112_14144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14112 screenA294200Boundary14144 screenA294200Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14112 screenA294200Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14144_14176 : List CellEndpoint := [
  ⟨3381630,3678295⟩,
  ⟨3381590,3678259⟩,
  ⟨3381550,3678223⟩,
  ⟨3381509,3678187⟩,
  ⟨3381469,3678151⟩,
  ⟨3381428,3678115⟩,
  ⟨3381388,3678078⟩,
  ⟨3381348,3678042⟩,
  ⟨3381307,3678006⟩,
  ⟨3381267,3677970⟩,
  ⟨3381227,3677934⟩,
  ⟨3381186,3677898⟩,
  ⟨3381146,3677862⟩,
  ⟨3381105,3677826⟩,
  ⟨3381065,3677790⟩,
  ⟨3381025,3677754⟩,
  ⟨3380984,3677718⟩,
  ⟨3380944,3677682⟩,
  ⟨3380904,3677646⟩,
  ⟨3380863,3677610⟩,
  ⟨3380823,3677574⟩,
  ⟨3380783,3677538⟩,
  ⟨3380742,3677502⟩,
  ⟨3380702,3677466⟩,
  ⟨3380662,3677430⟩,
  ⟨3380621,3677394⟩,
  ⟨3380581,3677358⟩,
  ⟨3380541,3677322⟩,
  ⟨3380500,3677286⟩,
  ⟨3380460,3677250⟩,
  ⟨3380420,3677214⟩,
  ⟨3380379,3677178⟩
]

theorem screenA294200Block14144_14176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14144 screenA294200Boundary14176 screenA294200Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14144 screenA294200Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14176_14208 : List CellEndpoint := [
  ⟨3380339,3677142⟩,
  ⟨3380299,3677106⟩,
  ⟨3380258,3677070⟩,
  ⟨3380218,3677034⟩,
  ⟨3380178,3676998⟩,
  ⟨3380137,3676962⟩,
  ⟨3380097,3676926⟩,
  ⟨3380057,3676890⟩,
  ⟨3380017,3676854⟩,
  ⟨3379976,3676818⟩,
  ⟨3379936,3676782⟩,
  ⟨3379896,3676746⟩,
  ⟨3379855,3676710⟩,
  ⟨3379815,3676674⟩,
  ⟨3379775,3676638⟩,
  ⟨3379734,3676602⟩,
  ⟨3379694,3676566⟩,
  ⟨3379654,3676530⟩,
  ⟨3379614,3676494⟩,
  ⟨3379573,3676458⟩,
  ⟨3379533,3676422⟩,
  ⟨3379493,3676386⟩,
  ⟨3379453,3676350⟩,
  ⟨3379412,3676314⟩,
  ⟨3379372,3676278⟩,
  ⟨3379332,3676242⟩,
  ⟨3379292,3676206⟩,
  ⟨3379251,3676170⟩,
  ⟨3379211,3676135⟩,
  ⟨3379171,3676099⟩,
  ⟨3379130,3676063⟩,
  ⟨3379090,3676027⟩
]

theorem screenA294200Block14176_14208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14176 screenA294200Boundary14208 screenA294200Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14176 screenA294200Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14208_14240 : List CellEndpoint := [
  ⟨3379050,3675991⟩,
  ⟨3379010,3675955⟩,
  ⟨3378970,3675919⟩,
  ⟨3378929,3675883⟩,
  ⟨3378889,3675847⟩,
  ⟨3378849,3675811⟩,
  ⟨3378809,3675775⟩,
  ⟨3378768,3675739⟩,
  ⟨3378728,3675703⟩,
  ⟨3378688,3675667⟩,
  ⟨3378648,3675632⟩,
  ⟨3378607,3675596⟩,
  ⟨3378567,3675560⟩,
  ⟨3378527,3675524⟩,
  ⟨3378487,3675488⟩,
  ⟨3378447,3675452⟩,
  ⟨3378406,3675416⟩,
  ⟨3378366,3675380⟩,
  ⟨3378326,3675344⟩,
  ⟨3378286,3675308⟩,
  ⟨3378246,3675273⟩,
  ⟨3378205,3675237⟩,
  ⟨3378165,3675201⟩,
  ⟨3378125,3675165⟩,
  ⟨3378085,3675129⟩,
  ⟨3378044,3675093⟩,
  ⟨3378004,3675057⟩,
  ⟨3377964,3675021⟩,
  ⟨3377924,3674986⟩,
  ⟨3377884,3674950⟩,
  ⟨3377843,3674914⟩,
  ⟨3377803,3674878⟩
]

theorem screenA294200Block14208_14240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14208 screenA294200Boundary14240 screenA294200Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14208 screenA294200Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14240_14272 : List CellEndpoint := [
  ⟨3377763,3674842⟩,
  ⟨3377723,3674806⟩,
  ⟨3377683,3674770⟩,
  ⟨3377643,3674735⟩,
  ⟨3377602,3674699⟩,
  ⟨3377562,3674663⟩,
  ⟨3377522,3674627⟩,
  ⟨3377482,3674591⟩,
  ⟨3377442,3674555⟩,
  ⟨3377402,3674519⟩,
  ⟨3377361,3674484⟩,
  ⟨3377321,3674448⟩,
  ⟨3377281,3674412⟩,
  ⟨3377241,3674376⟩,
  ⟨3377201,3674340⟩,
  ⟨3377161,3674304⟩,
  ⟨3377120,3674269⟩,
  ⟨3377080,3674233⟩,
  ⟨3377040,3674197⟩,
  ⟨3377000,3674161⟩,
  ⟨3376960,3674125⟩,
  ⟨3376920,3674090⟩,
  ⟨3376880,3674054⟩,
  ⟨3376839,3674018⟩,
  ⟨3376799,3673982⟩,
  ⟨3376759,3673946⟩,
  ⟨3376719,3673911⟩,
  ⟨3376679,3673875⟩,
  ⟨3376639,3673839⟩,
  ⟨3376599,3673803⟩,
  ⟨3376559,3673767⟩,
  ⟨3376518,3673732⟩
]

theorem screenA294200Block14240_14272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14240 screenA294200Boundary14272 screenA294200Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14240 screenA294200Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14272_14304 : List CellEndpoint := [
  ⟨3376478,3673696⟩,
  ⟨3376438,3673660⟩,
  ⟨3376398,3673624⟩,
  ⟨3376358,3673588⟩,
  ⟨3376318,3673553⟩,
  ⟨3376278,3673517⟩,
  ⟨3376238,3673481⟩,
  ⟨3376198,3673445⟩,
  ⟨3376157,3673409⟩,
  ⟨3376117,3673374⟩,
  ⟨3376077,3673338⟩,
  ⟨3376037,3673302⟩,
  ⟨3375997,3673266⟩,
  ⟨3375957,3673231⟩,
  ⟨3375917,3673195⟩,
  ⟨3375877,3673159⟩,
  ⟨3375837,3673123⟩,
  ⟨3375797,3673088⟩,
  ⟨3375757,3673052⟩,
  ⟨3375717,3673016⟩,
  ⟨3375676,3672980⟩,
  ⟨3375636,3672945⟩,
  ⟨3375596,3672909⟩,
  ⟨3375556,3672873⟩,
  ⟨3375516,3672837⟩,
  ⟨3375476,3672802⟩,
  ⟨3375436,3672766⟩,
  ⟨3375396,3672730⟩,
  ⟨3375356,3672695⟩,
  ⟨3375316,3672659⟩,
  ⟨3375276,3672623⟩,
  ⟨3375236,3672587⟩
]

theorem screenA294200Block14272_14304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14272 screenA294200Boundary14304 screenA294200Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14272 screenA294200Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14304_14336 : List CellEndpoint := [
  ⟨3375196,3672552⟩,
  ⟨3375156,3672516⟩,
  ⟨3375116,3672480⟩,
  ⟨3375076,3672444⟩,
  ⟨3375036,3672409⟩,
  ⟨3374996,3672373⟩,
  ⟨3374956,3672337⟩,
  ⟨3374916,3672302⟩,
  ⟨3374875,3672266⟩,
  ⟨3374835,3672230⟩,
  ⟨3374795,3672195⟩,
  ⟨3374755,3672159⟩,
  ⟨3374715,3672123⟩,
  ⟨3374675,3672087⟩,
  ⟨3374635,3672052⟩,
  ⟨3374595,3672016⟩,
  ⟨3374555,3671980⟩,
  ⟨3374515,3671945⟩,
  ⟨3374475,3671909⟩,
  ⟨3374435,3671873⟩,
  ⟨3374395,3671838⟩,
  ⟨3374355,3671802⟩,
  ⟨3374315,3671766⟩,
  ⟨3374275,3671731⟩,
  ⟨3374235,3671695⟩,
  ⟨3374195,3671659⟩,
  ⟨3374155,3671624⟩,
  ⟨3374115,3671588⟩,
  ⟨3374075,3671552⟩,
  ⟨3374035,3671517⟩,
  ⟨3373995,3671481⟩,
  ⟨3373955,3671445⟩
]

theorem screenA294200Block14304_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14304 screenA294200Boundary14336 screenA294200Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14304 screenA294200Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13824_13888 : List CellEndpoint := screenA294200Rows13824_13856++screenA294200Rows13856_13888
theorem screenA294200Block13824_13888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13824 screenA294200Boundary13888 screenA294200Rows13824_13888 :=
  screenA294200Block13824_13856.append screenA294200Block13856_13888

def screenA294200Rows13888_13952 : List CellEndpoint := screenA294200Rows13888_13920++screenA294200Rows13920_13952
theorem screenA294200Block13888_13952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13888 screenA294200Boundary13952 screenA294200Rows13888_13952 :=
  screenA294200Block13888_13920.append screenA294200Block13920_13952

def screenA294200Rows13824_13952 : List CellEndpoint := screenA294200Rows13824_13888++screenA294200Rows13888_13952
theorem screenA294200Block13824_13952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13824 screenA294200Boundary13952 screenA294200Rows13824_13952 :=
  screenA294200Block13824_13888.append screenA294200Block13888_13952

def screenA294200Rows13952_14016 : List CellEndpoint := screenA294200Rows13952_13984++screenA294200Rows13984_14016
theorem screenA294200Block13952_14016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13952 screenA294200Boundary14016 screenA294200Rows13952_14016 :=
  screenA294200Block13952_13984.append screenA294200Block13984_14016

def screenA294200Rows14016_14080 : List CellEndpoint := screenA294200Rows14016_14048++screenA294200Rows14048_14080
theorem screenA294200Block14016_14080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14016 screenA294200Boundary14080 screenA294200Rows14016_14080 :=
  screenA294200Block14016_14048.append screenA294200Block14048_14080

def screenA294200Rows13952_14080 : List CellEndpoint := screenA294200Rows13952_14016++screenA294200Rows14016_14080
theorem screenA294200Block13952_14080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13952 screenA294200Boundary14080 screenA294200Rows13952_14080 :=
  screenA294200Block13952_14016.append screenA294200Block14016_14080

def screenA294200Rows13824_14080 : List CellEndpoint := screenA294200Rows13824_13952++screenA294200Rows13952_14080
theorem screenA294200Block13824_14080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13824 screenA294200Boundary14080 screenA294200Rows13824_14080 :=
  screenA294200Block13824_13952.append screenA294200Block13952_14080

def screenA294200Rows14080_14144 : List CellEndpoint := screenA294200Rows14080_14112++screenA294200Rows14112_14144
theorem screenA294200Block14080_14144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14080 screenA294200Boundary14144 screenA294200Rows14080_14144 :=
  screenA294200Block14080_14112.append screenA294200Block14112_14144

def screenA294200Rows14144_14208 : List CellEndpoint := screenA294200Rows14144_14176++screenA294200Rows14176_14208
theorem screenA294200Block14144_14208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14144 screenA294200Boundary14208 screenA294200Rows14144_14208 :=
  screenA294200Block14144_14176.append screenA294200Block14176_14208

def screenA294200Rows14080_14208 : List CellEndpoint := screenA294200Rows14080_14144++screenA294200Rows14144_14208
theorem screenA294200Block14080_14208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14080 screenA294200Boundary14208 screenA294200Rows14080_14208 :=
  screenA294200Block14080_14144.append screenA294200Block14144_14208

def screenA294200Rows14208_14272 : List CellEndpoint := screenA294200Rows14208_14240++screenA294200Rows14240_14272
theorem screenA294200Block14208_14272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14208 screenA294200Boundary14272 screenA294200Rows14208_14272 :=
  screenA294200Block14208_14240.append screenA294200Block14240_14272

def screenA294200Rows14272_14336 : List CellEndpoint := screenA294200Rows14272_14304++screenA294200Rows14304_14336
theorem screenA294200Block14272_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14272 screenA294200Boundary14336 screenA294200Rows14272_14336 :=
  screenA294200Block14272_14304.append screenA294200Block14304_14336

def screenA294200Rows14208_14336 : List CellEndpoint := screenA294200Rows14208_14272++screenA294200Rows14272_14336
theorem screenA294200Block14208_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14208 screenA294200Boundary14336 screenA294200Rows14208_14336 :=
  screenA294200Block14208_14272.append screenA294200Block14272_14336

def screenA294200Rows14080_14336 : List CellEndpoint := screenA294200Rows14080_14208++screenA294200Rows14208_14336
theorem screenA294200Block14080_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14080 screenA294200Boundary14336 screenA294200Rows14080_14336 :=
  screenA294200Block14080_14208.append screenA294200Block14208_14336

def screenA294200Rows13824_14336 : List CellEndpoint := screenA294200Rows13824_14080++screenA294200Rows14080_14336
theorem screenA294200Block13824_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13824 screenA294200Boundary14336 screenA294200Rows13824_14336 :=
  screenA294200Block13824_14080.append screenA294200Block14080_14336

end V8.RealModel.ScreenGrid
