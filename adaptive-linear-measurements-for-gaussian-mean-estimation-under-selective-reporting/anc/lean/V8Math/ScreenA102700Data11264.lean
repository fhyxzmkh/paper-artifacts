import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows11264_11296 : List CellEndpoint := [
  ⟨3198600,3508488⟩,
  ⟨3198547,3508441⟩,
  ⟨3198494,3508394⟩,
  ⟨3198441,3508346⟩,
  ⟨3198388,3508299⟩,
  ⟨3198335,3508252⟩,
  ⟨3198282,3508205⟩,
  ⟨3198229,3508158⟩,
  ⟨3198175,3508110⟩,
  ⟨3198122,3508063⟩,
  ⟨3198069,3508016⟩,
  ⟨3198016,3507969⟩,
  ⟨3197963,3507922⟩,
  ⟨3197910,3507874⟩,
  ⟨3197857,3507827⟩,
  ⟨3197804,3507780⟩,
  ⟨3197751,3507733⟩,
  ⟨3197698,3507686⟩,
  ⟨3197645,3507639⟩,
  ⟨3197592,3507591⟩,
  ⟨3197539,3507544⟩,
  ⟨3197486,3507497⟩,
  ⟨3197433,3507450⟩,
  ⟨3197380,3507403⟩,
  ⟨3197327,3507356⟩,
  ⟨3197274,3507309⟩,
  ⟨3197221,3507261⟩,
  ⟨3197168,3507214⟩,
  ⟨3197115,3507167⟩,
  ⟨3197062,3507120⟩,
  ⟨3197009,3507073⟩,
  ⟨3196956,3507026⟩
]

theorem screenA102700Block11264_11296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11264 screenA102700Boundary11296 screenA102700Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11264 screenA102700Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11296_11328 : List CellEndpoint := [
  ⟨3196903,3506979⟩,
  ⟨3196850,3506932⟩,
  ⟨3196797,3506884⟩,
  ⟨3196744,3506837⟩,
  ⟨3196691,3506790⟩,
  ⟨3196638,3506743⟩,
  ⟨3196585,3506696⟩,
  ⟨3196532,3506649⟩,
  ⟨3196479,3506602⟩,
  ⟨3196426,3506555⟩,
  ⟨3196373,3506508⟩,
  ⟨3196320,3506461⟩,
  ⟨3196267,3506414⟩,
  ⟨3196214,3506366⟩,
  ⟨3196161,3506319⟩,
  ⟨3196108,3506272⟩,
  ⟨3196055,3506225⟩,
  ⟨3196003,3506178⟩,
  ⟨3195950,3506131⟩,
  ⟨3195897,3506084⟩,
  ⟨3195844,3506037⟩,
  ⟨3195791,3505990⟩,
  ⟨3195738,3505943⟩,
  ⟨3195685,3505896⟩,
  ⟨3195632,3505849⟩,
  ⟨3195579,3505802⟩,
  ⟨3195526,3505755⟩,
  ⟨3195473,3505708⟩,
  ⟨3195421,3505661⟩,
  ⟨3195368,3505614⟩,
  ⟨3195315,3505567⟩,
  ⟨3195262,3505520⟩
]

theorem screenA102700Block11296_11328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11296 screenA102700Boundary11328 screenA102700Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11296 screenA102700Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11328_11360 : List CellEndpoint := [
  ⟨3195209,3505473⟩,
  ⟨3195156,3505426⟩,
  ⟨3195103,3505379⟩,
  ⟨3195050,3505332⟩,
  ⟨3194998,3505285⟩,
  ⟨3194945,3505238⟩,
  ⟨3194892,3505191⟩,
  ⟨3194839,3505144⟩,
  ⟨3194786,3505097⟩,
  ⟨3194733,3505050⟩,
  ⟨3194680,3505003⟩,
  ⟨3194628,3504956⟩,
  ⟨3194575,3504909⟩,
  ⟨3194522,3504862⟩,
  ⟨3194469,3504815⟩,
  ⟨3194416,3504768⟩,
  ⟨3194363,3504721⟩,
  ⟨3194311,3504674⟩,
  ⟨3194258,3504627⟩,
  ⟨3194205,3504581⟩,
  ⟨3194152,3504534⟩,
  ⟨3194099,3504487⟩,
  ⟨3194047,3504440⟩,
  ⟨3193994,3504393⟩,
  ⟨3193941,3504346⟩,
  ⟨3193888,3504299⟩,
  ⟨3193835,3504252⟩,
  ⟨3193783,3504205⟩,
  ⟨3193730,3504158⟩,
  ⟨3193677,3504111⟩,
  ⟨3193624,3504064⟩,
  ⟨3193572,3504018⟩
]

theorem screenA102700Block11328_11360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11328 screenA102700Boundary11360 screenA102700Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11328 screenA102700Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11360_11392 : List CellEndpoint := [
  ⟨3193519,3503971⟩,
  ⟨3193466,3503924⟩,
  ⟨3193413,3503877⟩,
  ⟨3193361,3503830⟩,
  ⟨3193308,3503783⟩,
  ⟨3193255,3503736⟩,
  ⟨3193202,3503689⟩,
  ⟨3193150,3503643⟩,
  ⟨3193097,3503596⟩,
  ⟨3193044,3503549⟩,
  ⟨3192991,3503502⟩,
  ⟨3192939,3503455⟩,
  ⟨3192886,3503408⟩,
  ⟨3192833,3503362⟩,
  ⟨3192780,3503315⟩,
  ⟨3192728,3503268⟩,
  ⟨3192675,3503221⟩,
  ⟨3192622,3503174⟩,
  ⟨3192570,3503127⟩,
  ⟨3192517,3503081⟩,
  ⟨3192464,3503034⟩,
  ⟨3192412,3502987⟩,
  ⟨3192359,3502940⟩,
  ⟨3192306,3502893⟩,
  ⟨3192254,3502847⟩,
  ⟨3192201,3502800⟩,
  ⟨3192148,3502753⟩,
  ⟨3192095,3502706⟩,
  ⟨3192043,3502659⟩,
  ⟨3191990,3502613⟩,
  ⟨3191938,3502566⟩,
  ⟨3191885,3502519⟩
]

theorem screenA102700Block11360_11392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11360 screenA102700Boundary11392 screenA102700Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11360 screenA102700Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11392_11424 : List CellEndpoint := [
  ⟨3191832,3502472⟩,
  ⟨3191780,3502425⟩,
  ⟨3191727,3502379⟩,
  ⟨3191674,3502332⟩,
  ⟨3191622,3502285⟩,
  ⟨3191569,3502238⟩,
  ⟨3191516,3502192⟩,
  ⟨3191464,3502145⟩,
  ⟨3191411,3502098⟩,
  ⟨3191358,3502051⟩,
  ⟨3191306,3502005⟩,
  ⟨3191253,3501958⟩,
  ⟨3191201,3501911⟩,
  ⟨3191148,3501865⟩,
  ⟨3191095,3501818⟩,
  ⟨3191043,3501771⟩,
  ⟨3190990,3501724⟩,
  ⟨3190938,3501678⟩,
  ⟨3190885,3501631⟩,
  ⟨3190832,3501584⟩,
  ⟨3190780,3501538⟩,
  ⟨3190727,3501491⟩,
  ⟨3190675,3501444⟩,
  ⟨3190622,3501397⟩,
  ⟨3190570,3501351⟩,
  ⟨3190517,3501304⟩,
  ⟨3190464,3501257⟩,
  ⟨3190412,3501211⟩,
  ⟨3190359,3501164⟩,
  ⟨3190307,3501117⟩,
  ⟨3190254,3501071⟩,
  ⟨3190202,3501024⟩
]

theorem screenA102700Block11392_11424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11392 screenA102700Boundary11424 screenA102700Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11392 screenA102700Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11424_11456 : List CellEndpoint := [
  ⟨3190149,3500977⟩,
  ⟨3190096,3500931⟩,
  ⟨3190044,3500884⟩,
  ⟨3189991,3500837⟩,
  ⟨3189939,3500791⟩,
  ⟨3189886,3500744⟩,
  ⟨3189834,3500698⟩,
  ⟨3189781,3500651⟩,
  ⟨3189729,3500604⟩,
  ⟨3189676,3500558⟩,
  ⟨3189624,3500511⟩,
  ⟨3189571,3500464⟩,
  ⟨3189519,3500418⟩,
  ⟨3189466,3500371⟩,
  ⟨3189414,3500325⟩,
  ⟨3189361,3500278⟩,
  ⟨3189309,3500231⟩,
  ⟨3189256,3500185⟩,
  ⟨3189204,3500138⟩,
  ⟨3189151,3500092⟩,
  ⟨3189099,3500045⟩,
  ⟨3189046,3499998⟩,
  ⟨3188994,3499952⟩,
  ⟨3188941,3499905⟩,
  ⟨3188889,3499859⟩,
  ⟨3188836,3499812⟩,
  ⟨3188784,3499766⟩,
  ⟨3188732,3499719⟩,
  ⟨3188679,3499672⟩,
  ⟨3188627,3499626⟩,
  ⟨3188574,3499579⟩,
  ⟨3188522,3499533⟩
]

theorem screenA102700Block11424_11456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11424 screenA102700Boundary11456 screenA102700Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11424 screenA102700Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11456_11488 : List CellEndpoint := [
  ⟨3188469,3499486⟩,
  ⟨3188417,3499440⟩,
  ⟨3188364,3499393⟩,
  ⟨3188312,3499347⟩,
  ⟨3188260,3499300⟩,
  ⟨3188207,3499254⟩,
  ⟨3188155,3499207⟩,
  ⟨3188102,3499160⟩,
  ⟨3188050,3499114⟩,
  ⟨3187998,3499067⟩,
  ⟨3187945,3499021⟩,
  ⟨3187893,3498974⟩,
  ⟨3187840,3498928⟩,
  ⟨3187788,3498881⟩,
  ⟨3187736,3498835⟩,
  ⟨3187683,3498788⟩,
  ⟨3187631,3498742⟩,
  ⟨3187578,3498695⟩,
  ⟨3187526,3498649⟩,
  ⟨3187474,3498603⟩,
  ⟨3187421,3498556⟩,
  ⟨3187369,3498510⟩,
  ⟨3187317,3498463⟩,
  ⟨3187264,3498417⟩,
  ⟨3187212,3498370⟩,
  ⟨3187160,3498324⟩,
  ⟨3187107,3498277⟩,
  ⟨3187055,3498231⟩,
  ⟨3187003,3498184⟩,
  ⟨3186950,3498138⟩,
  ⟨3186898,3498091⟩,
  ⟨3186846,3498045⟩
]

theorem screenA102700Block11456_11488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11456 screenA102700Boundary11488 screenA102700Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11456 screenA102700Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11488_11520 : List CellEndpoint := [
  ⟨3186793,3497999⟩,
  ⟨3186741,3497952⟩,
  ⟨3186689,3497906⟩,
  ⟨3186636,3497859⟩,
  ⟨3186584,3497813⟩,
  ⟨3186532,3497766⟩,
  ⟨3186479,3497720⟩,
  ⟨3186427,3497674⟩,
  ⟨3186375,3497627⟩,
  ⟨3186322,3497581⟩,
  ⟨3186270,3497534⟩,
  ⟨3186218,3497488⟩,
  ⟨3186166,3497442⟩,
  ⟨3186113,3497395⟩,
  ⟨3186061,3497349⟩,
  ⟨3186009,3497303⟩,
  ⟨3185957,3497256⟩,
  ⟨3185904,3497210⟩,
  ⟨3185852,3497163⟩,
  ⟨3185800,3497117⟩,
  ⟨3185747,3497071⟩,
  ⟨3185695,3497024⟩,
  ⟨3185643,3496978⟩,
  ⟨3185591,3496932⟩,
  ⟨3185538,3496885⟩,
  ⟨3185486,3496839⟩,
  ⟨3185434,3496793⟩,
  ⟨3185382,3496746⟩,
  ⟨3185330,3496700⟩,
  ⟨3185277,3496654⟩,
  ⟨3185225,3496607⟩,
  ⟨3185173,3496561⟩
]

theorem screenA102700Block11488_11520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11488 screenA102700Boundary11520 screenA102700Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11488 screenA102700Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11520_11552 : List CellEndpoint := [
  ⟨3185121,3496515⟩,
  ⟨3185068,3496468⟩,
  ⟨3185016,3496422⟩,
  ⟨3184964,3496376⟩,
  ⟨3184912,3496329⟩,
  ⟨3184860,3496283⟩,
  ⟨3184807,3496237⟩,
  ⟨3184755,3496190⟩,
  ⟨3184703,3496144⟩,
  ⟨3184651,3496098⟩,
  ⟨3184599,3496052⟩,
  ⟨3184546,3496005⟩,
  ⟨3184494,3495959⟩,
  ⟨3184442,3495913⟩,
  ⟨3184390,3495866⟩,
  ⟨3184338,3495820⟩,
  ⟨3184286,3495774⟩,
  ⟨3184233,3495728⟩,
  ⟨3184181,3495681⟩,
  ⟨3184129,3495635⟩,
  ⟨3184077,3495589⟩,
  ⟨3184025,3495543⟩,
  ⟨3183973,3495496⟩,
  ⟨3183921,3495450⟩,
  ⟨3183868,3495404⟩,
  ⟨3183816,3495358⟩,
  ⟨3183764,3495311⟩,
  ⟨3183712,3495265⟩,
  ⟨3183660,3495219⟩,
  ⟨3183608,3495173⟩,
  ⟨3183556,3495127⟩,
  ⟨3183503,3495080⟩
]

theorem screenA102700Block11520_11552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11520 screenA102700Boundary11552 screenA102700Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11520 screenA102700Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11552_11584 : List CellEndpoint := [
  ⟨3183451,3495034⟩,
  ⟨3183399,3494988⟩,
  ⟨3183347,3494942⟩,
  ⟨3183295,3494896⟩,
  ⟨3183243,3494849⟩,
  ⟨3183191,3494803⟩,
  ⟨3183139,3494757⟩,
  ⟨3183087,3494711⟩,
  ⟨3183035,3494665⟩,
  ⟨3182982,3494618⟩,
  ⟨3182930,3494572⟩,
  ⟨3182878,3494526⟩,
  ⟨3182826,3494480⟩,
  ⟨3182774,3494434⟩,
  ⟨3182722,3494388⟩,
  ⟨3182670,3494341⟩,
  ⟨3182618,3494295⟩,
  ⟨3182566,3494249⟩,
  ⟨3182514,3494203⟩,
  ⟨3182462,3494157⟩,
  ⟨3182410,3494111⟩,
  ⟨3182358,3494065⟩,
  ⟨3182306,3494018⟩,
  ⟨3182254,3493972⟩,
  ⟨3182202,3493926⟩,
  ⟨3182150,3493880⟩,
  ⟨3182098,3493834⟩,
  ⟨3182045,3493788⟩,
  ⟨3181993,3493742⟩,
  ⟨3181941,3493696⟩,
  ⟨3181889,3493649⟩,
  ⟨3181837,3493603⟩
]

theorem screenA102700Block11552_11584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11552 screenA102700Boundary11584 screenA102700Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11552 screenA102700Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11584_11616 : List CellEndpoint := [
  ⟨3181785,3493557⟩,
  ⟨3181733,3493511⟩,
  ⟨3181681,3493465⟩,
  ⟨3181629,3493419⟩,
  ⟨3181577,3493373⟩,
  ⟨3181525,3493327⟩,
  ⟨3181473,3493281⟩,
  ⟨3181421,3493235⟩,
  ⟨3181370,3493189⟩,
  ⟨3181318,3493142⟩,
  ⟨3181266,3493096⟩,
  ⟨3181214,3493050⟩,
  ⟨3181162,3493004⟩,
  ⟨3181110,3492958⟩,
  ⟨3181058,3492912⟩,
  ⟨3181006,3492866⟩,
  ⟨3180954,3492820⟩,
  ⟨3180902,3492774⟩,
  ⟨3180850,3492728⟩,
  ⟨3180798,3492682⟩,
  ⟨3180746,3492636⟩,
  ⟨3180694,3492590⟩,
  ⟨3180642,3492544⟩,
  ⟨3180590,3492498⟩,
  ⟨3180538,3492452⟩,
  ⟨3180486,3492406⟩,
  ⟨3180434,3492360⟩,
  ⟨3180383,3492314⟩,
  ⟨3180331,3492268⟩,
  ⟨3180279,3492222⟩,
  ⟨3180227,3492176⟩,
  ⟨3180175,3492130⟩
]

theorem screenA102700Block11584_11616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11584 screenA102700Boundary11616 screenA102700Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11584 screenA102700Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11616_11648 : List CellEndpoint := [
  ⟨3180123,3492084⟩,
  ⟨3180071,3492038⟩,
  ⟨3180019,3491992⟩,
  ⟨3179967,3491946⟩,
  ⟨3179915,3491900⟩,
  ⟨3179864,3491854⟩,
  ⟨3179812,3491808⟩,
  ⟨3179760,3491762⟩,
  ⟨3179708,3491716⟩,
  ⟨3179656,3491670⟩,
  ⟨3179604,3491624⟩,
  ⟨3179552,3491578⟩,
  ⟨3179501,3491532⟩,
  ⟨3179449,3491486⟩,
  ⟨3179397,3491440⟩,
  ⟨3179345,3491394⟩,
  ⟨3179293,3491348⟩,
  ⟨3179241,3491303⟩,
  ⟨3179190,3491257⟩,
  ⟨3179138,3491211⟩,
  ⟨3179086,3491165⟩,
  ⟨3179034,3491119⟩,
  ⟨3178982,3491073⟩,
  ⟨3178930,3491027⟩,
  ⟨3178879,3490981⟩,
  ⟨3178827,3490935⟩,
  ⟨3178775,3490889⟩,
  ⟨3178723,3490843⟩,
  ⟨3178671,3490798⟩,
  ⟨3178620,3490752⟩,
  ⟨3178568,3490706⟩,
  ⟨3178516,3490660⟩
]

theorem screenA102700Block11616_11648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11616 screenA102700Boundary11648 screenA102700Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11616 screenA102700Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11648_11680 : List CellEndpoint := [
  ⟨3178464,3490614⟩,
  ⟨3178412,3490568⟩,
  ⟨3178361,3490522⟩,
  ⟨3178309,3490476⟩,
  ⟨3178257,3490430⟩,
  ⟨3178205,3490385⟩,
  ⟨3178154,3490339⟩,
  ⟨3178102,3490293⟩,
  ⟨3178050,3490247⟩,
  ⟨3177998,3490201⟩,
  ⟨3177946,3490155⟩,
  ⟨3177895,3490110⟩,
  ⟨3177843,3490064⟩,
  ⟨3177791,3490018⟩,
  ⟨3177739,3489972⟩,
  ⟨3177688,3489926⟩,
  ⟨3177636,3489880⟩,
  ⟨3177584,3489835⟩,
  ⟨3177532,3489789⟩,
  ⟨3177481,3489743⟩,
  ⟨3177429,3489697⟩,
  ⟨3177377,3489651⟩,
  ⟨3177326,3489605⟩,
  ⟨3177274,3489560⟩,
  ⟨3177222,3489514⟩,
  ⟨3177170,3489468⟩,
  ⟨3177119,3489422⟩,
  ⟨3177067,3489377⟩,
  ⟨3177015,3489331⟩,
  ⟨3176964,3489285⟩,
  ⟨3176912,3489239⟩,
  ⟨3176860,3489193⟩
]

theorem screenA102700Block11648_11680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11648 screenA102700Boundary11680 screenA102700Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11648 screenA102700Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11680_11712 : List CellEndpoint := [
  ⟨3176808,3489148⟩,
  ⟨3176757,3489102⟩,
  ⟨3176705,3489056⟩,
  ⟨3176653,3489010⟩,
  ⟨3176602,3488965⟩,
  ⟨3176550,3488919⟩,
  ⟨3176498,3488873⟩,
  ⟨3176447,3488827⟩,
  ⟨3176395,3488782⟩,
  ⟨3176343,3488736⟩,
  ⟨3176292,3488690⟩,
  ⟨3176240,3488644⟩,
  ⟨3176188,3488599⟩,
  ⟨3176137,3488553⟩,
  ⟨3176085,3488507⟩,
  ⟨3176034,3488461⟩,
  ⟨3175982,3488416⟩,
  ⟨3175930,3488370⟩,
  ⟨3175879,3488324⟩,
  ⟨3175827,3488279⟩,
  ⟨3175775,3488233⟩,
  ⟨3175724,3488187⟩,
  ⟨3175672,3488141⟩,
  ⟨3175621,3488096⟩,
  ⟨3175569,3488050⟩,
  ⟨3175517,3488004⟩,
  ⟨3175466,3487959⟩,
  ⟨3175414,3487913⟩,
  ⟨3175362,3487867⟩,
  ⟨3175311,3487822⟩,
  ⟨3175259,3487776⟩,
  ⟨3175208,3487730⟩
]

theorem screenA102700Block11680_11712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11680 screenA102700Boundary11712 screenA102700Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11680 screenA102700Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11712_11744 : List CellEndpoint := [
  ⟨3175156,3487685⟩,
  ⟨3175105,3487639⟩,
  ⟨3175053,3487593⟩,
  ⟨3175001,3487548⟩,
  ⟨3174950,3487502⟩,
  ⟨3174898,3487456⟩,
  ⟨3174847,3487411⟩,
  ⟨3174795,3487365⟩,
  ⟨3174744,3487320⟩,
  ⟨3174692,3487274⟩,
  ⟨3174640,3487228⟩,
  ⟨3174589,3487183⟩,
  ⟨3174537,3487137⟩,
  ⟨3174486,3487091⟩,
  ⟨3174434,3487046⟩,
  ⟨3174383,3487000⟩,
  ⟨3174331,3486955⟩,
  ⟨3174280,3486909⟩,
  ⟨3174228,3486863⟩,
  ⟨3174177,3486818⟩,
  ⟨3174125,3486772⟩,
  ⟨3174074,3486727⟩,
  ⟨3174022,3486681⟩,
  ⟨3173971,3486635⟩,
  ⟨3173919,3486590⟩,
  ⟨3173868,3486544⟩,
  ⟨3173816,3486499⟩,
  ⟨3173765,3486453⟩,
  ⟨3173713,3486407⟩,
  ⟨3173662,3486362⟩,
  ⟨3173610,3486316⟩,
  ⟨3173559,3486271⟩
]

theorem screenA102700Block11712_11744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11712 screenA102700Boundary11744 screenA102700Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11712 screenA102700Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11744_11776 : List CellEndpoint := [
  ⟨3173507,3486225⟩,
  ⟨3173456,3486180⟩,
  ⟨3173404,3486134⟩,
  ⟨3173353,3486089⟩,
  ⟨3173301,3486043⟩,
  ⟨3173250,3485998⟩,
  ⟨3173198,3485952⟩,
  ⟨3173147,3485906⟩,
  ⟨3173096,3485861⟩,
  ⟨3173044,3485815⟩,
  ⟨3172993,3485770⟩,
  ⟨3172941,3485724⟩,
  ⟨3172890,3485679⟩,
  ⟨3172838,3485633⟩,
  ⟨3172787,3485588⟩,
  ⟨3172735,3485542⟩,
  ⟨3172684,3485497⟩,
  ⟨3172633,3485451⟩,
  ⟨3172581,3485406⟩,
  ⟨3172530,3485360⟩,
  ⟨3172478,3485315⟩,
  ⟨3172427,3485269⟩,
  ⟨3172376,3485224⟩,
  ⟨3172324,3485178⟩,
  ⟨3172273,3485133⟩,
  ⟨3172221,3485087⟩,
  ⟨3172170,3485042⟩,
  ⟨3172119,3484997⟩,
  ⟨3172067,3484951⟩,
  ⟨3172016,3484906⟩,
  ⟨3171964,3484860⟩,
  ⟨3171913,3484815⟩
]

theorem screenA102700Block11744_11776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11744 screenA102700Boundary11776 screenA102700Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11744 screenA102700Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11264_11328 : List CellEndpoint := screenA102700Rows11264_11296++screenA102700Rows11296_11328
theorem screenA102700Block11264_11328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11264 screenA102700Boundary11328 screenA102700Rows11264_11328 :=
  screenA102700Block11264_11296.append screenA102700Block11296_11328

def screenA102700Rows11328_11392 : List CellEndpoint := screenA102700Rows11328_11360++screenA102700Rows11360_11392
theorem screenA102700Block11328_11392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11328 screenA102700Boundary11392 screenA102700Rows11328_11392 :=
  screenA102700Block11328_11360.append screenA102700Block11360_11392

def screenA102700Rows11264_11392 : List CellEndpoint := screenA102700Rows11264_11328++screenA102700Rows11328_11392
theorem screenA102700Block11264_11392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11264 screenA102700Boundary11392 screenA102700Rows11264_11392 :=
  screenA102700Block11264_11328.append screenA102700Block11328_11392

def screenA102700Rows11392_11456 : List CellEndpoint := screenA102700Rows11392_11424++screenA102700Rows11424_11456
theorem screenA102700Block11392_11456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11392 screenA102700Boundary11456 screenA102700Rows11392_11456 :=
  screenA102700Block11392_11424.append screenA102700Block11424_11456

def screenA102700Rows11456_11520 : List CellEndpoint := screenA102700Rows11456_11488++screenA102700Rows11488_11520
theorem screenA102700Block11456_11520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11456 screenA102700Boundary11520 screenA102700Rows11456_11520 :=
  screenA102700Block11456_11488.append screenA102700Block11488_11520

def screenA102700Rows11392_11520 : List CellEndpoint := screenA102700Rows11392_11456++screenA102700Rows11456_11520
theorem screenA102700Block11392_11520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11392 screenA102700Boundary11520 screenA102700Rows11392_11520 :=
  screenA102700Block11392_11456.append screenA102700Block11456_11520

def screenA102700Rows11264_11520 : List CellEndpoint := screenA102700Rows11264_11392++screenA102700Rows11392_11520
theorem screenA102700Block11264_11520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11264 screenA102700Boundary11520 screenA102700Rows11264_11520 :=
  screenA102700Block11264_11392.append screenA102700Block11392_11520

def screenA102700Rows11520_11584 : List CellEndpoint := screenA102700Rows11520_11552++screenA102700Rows11552_11584
theorem screenA102700Block11520_11584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11520 screenA102700Boundary11584 screenA102700Rows11520_11584 :=
  screenA102700Block11520_11552.append screenA102700Block11552_11584

def screenA102700Rows11584_11648 : List CellEndpoint := screenA102700Rows11584_11616++screenA102700Rows11616_11648
theorem screenA102700Block11584_11648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11584 screenA102700Boundary11648 screenA102700Rows11584_11648 :=
  screenA102700Block11584_11616.append screenA102700Block11616_11648

def screenA102700Rows11520_11648 : List CellEndpoint := screenA102700Rows11520_11584++screenA102700Rows11584_11648
theorem screenA102700Block11520_11648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11520 screenA102700Boundary11648 screenA102700Rows11520_11648 :=
  screenA102700Block11520_11584.append screenA102700Block11584_11648

def screenA102700Rows11648_11712 : List CellEndpoint := screenA102700Rows11648_11680++screenA102700Rows11680_11712
theorem screenA102700Block11648_11712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11648 screenA102700Boundary11712 screenA102700Rows11648_11712 :=
  screenA102700Block11648_11680.append screenA102700Block11680_11712

def screenA102700Rows11712_11776 : List CellEndpoint := screenA102700Rows11712_11744++screenA102700Rows11744_11776
theorem screenA102700Block11712_11776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11712 screenA102700Boundary11776 screenA102700Rows11712_11776 :=
  screenA102700Block11712_11744.append screenA102700Block11744_11776

def screenA102700Rows11648_11776 : List CellEndpoint := screenA102700Rows11648_11712++screenA102700Rows11712_11776
theorem screenA102700Block11648_11776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11648 screenA102700Boundary11776 screenA102700Rows11648_11776 :=
  screenA102700Block11648_11712.append screenA102700Block11712_11776

def screenA102700Rows11520_11776 : List CellEndpoint := screenA102700Rows11520_11648++screenA102700Rows11648_11776
theorem screenA102700Block11520_11776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11520 screenA102700Boundary11776 screenA102700Rows11520_11776 :=
  screenA102700Block11520_11648.append screenA102700Block11648_11776

def screenA102700Rows11264_11776 : List CellEndpoint := screenA102700Rows11264_11520++screenA102700Rows11520_11776
theorem screenA102700Block11264_11776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11264 screenA102700Boundary11776 screenA102700Rows11264_11776 :=
  screenA102700Block11264_11520.append screenA102700Block11520_11776

end V8.RealModel.ScreenGrid
