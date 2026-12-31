import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows13824_13856 : List CellEndpoint := [
  ⟨3136258,3455730⟩,
  ⟨3136214,3455691⟩,
  ⟨3136169,3455652⟩,
  ⟨3136124,3455613⟩,
  ⟨3136079,3455574⟩,
  ⟨3136034,3455535⟩,
  ⟨3135989,3455496⟩,
  ⟨3135945,3455457⟩,
  ⟨3135900,3455418⟩,
  ⟨3135855,3455379⟩,
  ⟨3135810,3455340⟩,
  ⟨3135765,3455301⟩,
  ⟨3135721,3455262⟩,
  ⟨3135676,3455223⟩,
  ⟨3135631,3455184⟩,
  ⟨3135586,3455145⟩,
  ⟨3135542,3455106⟩,
  ⟨3135497,3455067⟩,
  ⟨3135452,3455028⟩,
  ⟨3135407,3454989⟩,
  ⟨3135362,3454950⟩,
  ⟨3135318,3454911⟩,
  ⟨3135273,3454872⟩,
  ⟨3135228,3454833⟩,
  ⟨3135183,3454794⟩,
  ⟨3135139,3454756⟩,
  ⟨3135094,3454717⟩,
  ⟨3135049,3454678⟩,
  ⟨3135004,3454639⟩,
  ⟨3134960,3454600⟩,
  ⟨3134915,3454561⟩,
  ⟨3134870,3454522⟩
]

theorem screenA125000Block13824_13856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13824 screenA125000Boundary13856 screenA125000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13824 screenA125000Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13856_13888 : List CellEndpoint := [
  ⟨3134825,3454483⟩,
  ⟨3134781,3454444⟩,
  ⟨3134736,3454405⟩,
  ⟨3134691,3454366⟩,
  ⟨3134647,3454327⟩,
  ⟨3134602,3454288⟩,
  ⟨3134557,3454250⟩,
  ⟨3134512,3454211⟩,
  ⟨3134468,3454172⟩,
  ⟨3134423,3454133⟩,
  ⟨3134378,3454094⟩,
  ⟨3134333,3454055⟩,
  ⟨3134289,3454016⟩,
  ⟨3134244,3453977⟩,
  ⟨3134199,3453938⟩,
  ⟨3134155,3453899⟩,
  ⟨3134110,3453861⟩,
  ⟨3134065,3453822⟩,
  ⟨3134021,3453783⟩,
  ⟨3133976,3453744⟩,
  ⟨3133931,3453705⟩,
  ⟨3133886,3453666⟩,
  ⟨3133842,3453627⟩,
  ⟨3133797,3453588⟩,
  ⟨3133752,3453550⟩,
  ⟨3133708,3453511⟩,
  ⟨3133663,3453472⟩,
  ⟨3133618,3453433⟩,
  ⟨3133574,3453394⟩,
  ⟨3133529,3453355⟩,
  ⟨3133484,3453316⟩,
  ⟨3133440,3453278⟩
]

theorem screenA125000Block13856_13888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13856 screenA125000Boundary13888 screenA125000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13856 screenA125000Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13888_13920 : List CellEndpoint := [
  ⟨3133395,3453239⟩,
  ⟨3133350,3453200⟩,
  ⟨3133306,3453161⟩,
  ⟨3133261,3453122⟩,
  ⟨3133216,3453083⟩,
  ⟨3133172,3453045⟩,
  ⟨3133127,3453006⟩,
  ⟨3133082,3452967⟩,
  ⟨3133038,3452928⟩,
  ⟨3132993,3452889⟩,
  ⟨3132948,3452850⟩,
  ⟨3132904,3452812⟩,
  ⟨3132859,3452773⟩,
  ⟨3132815,3452734⟩,
  ⟨3132770,3452695⟩,
  ⟨3132725,3452656⟩,
  ⟨3132681,3452618⟩,
  ⟨3132636,3452579⟩,
  ⟨3132591,3452540⟩,
  ⟨3132547,3452501⟩,
  ⟨3132502,3452462⟩,
  ⟨3132458,3452424⟩,
  ⟨3132413,3452385⟩,
  ⟨3132368,3452346⟩,
  ⟨3132324,3452307⟩,
  ⟨3132279,3452268⟩,
  ⟨3132234,3452230⟩,
  ⟨3132190,3452191⟩,
  ⟨3132145,3452152⟩,
  ⟨3132101,3452113⟩,
  ⟨3132056,3452075⟩,
  ⟨3132012,3452036⟩
]

theorem screenA125000Block13888_13920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13888 screenA125000Boundary13920 screenA125000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13888 screenA125000Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13920_13952 : List CellEndpoint := [
  ⟨3131967,3451997⟩,
  ⟨3131922,3451958⟩,
  ⟨3131878,3451919⟩,
  ⟨3131833,3451881⟩,
  ⟨3131789,3451842⟩,
  ⟨3131744,3451803⟩,
  ⟨3131699,3451764⟩,
  ⟨3131655,3451726⟩,
  ⟨3131610,3451687⟩,
  ⟨3131566,3451648⟩,
  ⟨3131521,3451609⟩,
  ⟨3131477,3451571⟩,
  ⟨3131432,3451532⟩,
  ⟨3131387,3451493⟩,
  ⟨3131343,3451454⟩,
  ⟨3131298,3451416⟩,
  ⟨3131254,3451377⟩,
  ⟨3131209,3451338⟩,
  ⟨3131165,3451300⟩,
  ⟨3131120,3451261⟩,
  ⟨3131076,3451222⟩,
  ⟨3131031,3451183⟩,
  ⟨3130986,3451145⟩,
  ⟨3130942,3451106⟩,
  ⟨3130897,3451067⟩,
  ⟨3130853,3451029⟩,
  ⟨3130808,3450990⟩,
  ⟨3130764,3450951⟩,
  ⟨3130719,3450912⟩,
  ⟨3130675,3450874⟩,
  ⟨3130630,3450835⟩,
  ⟨3130586,3450796⟩
]

theorem screenA125000Block13920_13952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13920 screenA125000Boundary13952 screenA125000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13920 screenA125000Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13952_13984 : List CellEndpoint := [
  ⟨3130541,3450758⟩,
  ⟨3130497,3450719⟩,
  ⟨3130452,3450680⟩,
  ⟨3130408,3450642⟩,
  ⟨3130363,3450603⟩,
  ⟨3130319,3450564⟩,
  ⟨3130274,3450526⟩,
  ⟨3130230,3450487⟩,
  ⟨3130185,3450448⟩,
  ⟨3130141,3450410⟩,
  ⟨3130096,3450371⟩,
  ⟨3130052,3450332⟩,
  ⟨3130007,3450294⟩,
  ⟨3129963,3450255⟩,
  ⟨3129918,3450216⟩,
  ⟨3129874,3450178⟩,
  ⟨3129829,3450139⟩,
  ⟨3129785,3450100⟩,
  ⟨3129740,3450062⟩,
  ⟨3129696,3450023⟩,
  ⟨3129651,3449984⟩,
  ⟨3129607,3449946⟩,
  ⟨3129562,3449907⟩,
  ⟨3129518,3449868⟩,
  ⟨3129473,3449830⟩,
  ⟨3129429,3449791⟩,
  ⟨3129385,3449752⟩,
  ⟨3129340,3449714⟩,
  ⟨3129296,3449675⟩,
  ⟨3129251,3449637⟩,
  ⟨3129207,3449598⟩,
  ⟨3129162,3449559⟩
]

theorem screenA125000Block13952_13984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13952 screenA125000Boundary13984 screenA125000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13952 screenA125000Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13984_14016 : List CellEndpoint := [
  ⟨3129118,3449521⟩,
  ⟨3129073,3449482⟩,
  ⟨3129029,3449444⟩,
  ⟨3128984,3449405⟩,
  ⟨3128940,3449366⟩,
  ⟨3128896,3449328⟩,
  ⟨3128851,3449289⟩,
  ⟨3128807,3449251⟩,
  ⟨3128762,3449212⟩,
  ⟨3128718,3449173⟩,
  ⟨3128673,3449135⟩,
  ⟨3128629,3449096⟩,
  ⟨3128585,3449058⟩,
  ⟨3128540,3449019⟩,
  ⟨3128496,3448980⟩,
  ⟨3128451,3448942⟩,
  ⟨3128407,3448903⟩,
  ⟨3128363,3448865⟩,
  ⟨3128318,3448826⟩,
  ⟨3128274,3448788⟩,
  ⟨3128229,3448749⟩,
  ⟨3128185,3448710⟩,
  ⟨3128141,3448672⟩,
  ⟨3128096,3448633⟩,
  ⟨3128052,3448595⟩,
  ⟨3128007,3448556⟩,
  ⟨3127963,3448518⟩,
  ⟨3127919,3448479⟩,
  ⟨3127874,3448440⟩,
  ⟨3127830,3448402⟩,
  ⟨3127786,3448363⟩,
  ⟨3127741,3448325⟩
]

theorem screenA125000Block13984_14016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13984 screenA125000Boundary14016 screenA125000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13984 screenA125000Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14016_14048 : List CellEndpoint := [
  ⟨3127697,3448286⟩,
  ⟨3127652,3448248⟩,
  ⟨3127608,3448209⟩,
  ⟨3127564,3448171⟩,
  ⟨3127519,3448132⟩,
  ⟨3127475,3448094⟩,
  ⟨3127431,3448055⟩,
  ⟨3127386,3448017⟩,
  ⟨3127342,3447978⟩,
  ⟨3127298,3447940⟩,
  ⟨3127253,3447901⟩,
  ⟨3127209,3447863⟩,
  ⟨3127164,3447824⟩,
  ⟨3127120,3447786⟩,
  ⟨3127076,3447747⟩,
  ⟨3127031,3447709⟩,
  ⟨3126987,3447670⟩,
  ⟨3126943,3447632⟩,
  ⟨3126898,3447593⟩,
  ⟨3126854,3447555⟩,
  ⟨3126810,3447516⟩,
  ⟨3126765,3447478⟩,
  ⟨3126721,3447439⟩,
  ⟨3126677,3447401⟩,
  ⟨3126632,3447362⟩,
  ⟨3126588,3447324⟩,
  ⟨3126544,3447285⟩,
  ⟨3126500,3447247⟩,
  ⟨3126455,3447208⟩,
  ⟨3126411,3447170⟩,
  ⟨3126367,3447131⟩,
  ⟨3126322,3447093⟩
]

theorem screenA125000Block14016_14048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14016 screenA125000Boundary14048 screenA125000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14016 screenA125000Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14048_14080 : List CellEndpoint := [
  ⟨3126278,3447054⟩,
  ⟨3126234,3447016⟩,
  ⟨3126189,3446977⟩,
  ⟨3126145,3446939⟩,
  ⟨3126101,3446900⟩,
  ⟨3126057,3446862⟩,
  ⟨3126012,3446824⟩,
  ⟨3125968,3446785⟩,
  ⟨3125924,3446747⟩,
  ⟨3125879,3446708⟩,
  ⟨3125835,3446670⟩,
  ⟨3125791,3446631⟩,
  ⟨3125747,3446593⟩,
  ⟨3125702,3446554⟩,
  ⟨3125658,3446516⟩,
  ⟨3125614,3446478⟩,
  ⟨3125570,3446439⟩,
  ⟨3125525,3446401⟩,
  ⟨3125481,3446362⟩,
  ⟨3125437,3446324⟩,
  ⟨3125392,3446286⟩,
  ⟨3125348,3446247⟩,
  ⟨3125304,3446209⟩,
  ⟨3125260,3446170⟩,
  ⟨3125216,3446132⟩,
  ⟨3125171,3446093⟩,
  ⟨3125127,3446055⟩,
  ⟨3125083,3446017⟩,
  ⟨3125039,3445978⟩,
  ⟨3124994,3445940⟩,
  ⟨3124950,3445901⟩,
  ⟨3124906,3445863⟩
]

theorem screenA125000Block14048_14080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14048 screenA125000Boundary14080 screenA125000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14048 screenA125000Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14080_14112 : List CellEndpoint := [
  ⟨3124862,3445825⟩,
  ⟨3124817,3445786⟩,
  ⟨3124773,3445748⟩,
  ⟨3124729,3445710⟩,
  ⟨3124685,3445671⟩,
  ⟨3124641,3445633⟩,
  ⟨3124596,3445594⟩,
  ⟨3124552,3445556⟩,
  ⟨3124508,3445518⟩,
  ⟨3124464,3445479⟩,
  ⟨3124420,3445441⟩,
  ⟨3124375,3445403⟩,
  ⟨3124331,3445364⟩,
  ⟨3124287,3445326⟩,
  ⟨3124243,3445288⟩,
  ⟨3124199,3445249⟩,
  ⟨3124154,3445211⟩,
  ⟨3124110,3445172⟩,
  ⟨3124066,3445134⟩,
  ⟨3124022,3445096⟩,
  ⟨3123978,3445057⟩,
  ⟨3123933,3445019⟩,
  ⟨3123889,3444981⟩,
  ⟨3123845,3444942⟩,
  ⟨3123801,3444904⟩,
  ⟨3123757,3444866⟩,
  ⟨3123713,3444827⟩,
  ⟨3123668,3444789⟩,
  ⟨3123624,3444751⟩,
  ⟨3123580,3444712⟩,
  ⟨3123536,3444674⟩,
  ⟨3123492,3444636⟩
]

theorem screenA125000Block14080_14112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14080 screenA125000Boundary14112 screenA125000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14080 screenA125000Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14112_14144 : List CellEndpoint := [
  ⟨3123448,3444598⟩,
  ⟨3123404,3444559⟩,
  ⟨3123359,3444521⟩,
  ⟨3123315,3444483⟩,
  ⟨3123271,3444444⟩,
  ⟨3123227,3444406⟩,
  ⟨3123183,3444368⟩,
  ⟨3123139,3444329⟩,
  ⟨3123095,3444291⟩,
  ⟨3123050,3444253⟩,
  ⟨3123006,3444215⟩,
  ⟨3122962,3444176⟩,
  ⟨3122918,3444138⟩,
  ⟨3122874,3444100⟩,
  ⟨3122830,3444061⟩,
  ⟨3122786,3444023⟩,
  ⟨3122742,3443985⟩,
  ⟨3122697,3443947⟩,
  ⟨3122653,3443908⟩,
  ⟨3122609,3443870⟩,
  ⟨3122565,3443832⟩,
  ⟨3122521,3443793⟩,
  ⟨3122477,3443755⟩,
  ⟨3122433,3443717⟩,
  ⟨3122389,3443679⟩,
  ⟨3122345,3443640⟩,
  ⟨3122300,3443602⟩,
  ⟨3122256,3443564⟩,
  ⟨3122212,3443526⟩,
  ⟨3122168,3443487⟩,
  ⟨3122124,3443449⟩,
  ⟨3122080,3443411⟩
]

theorem screenA125000Block14112_14144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14112 screenA125000Boundary14144 screenA125000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14112 screenA125000Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14144_14176 : List CellEndpoint := [
  ⟨3122036,3443373⟩,
  ⟨3121992,3443334⟩,
  ⟨3121948,3443296⟩,
  ⟨3121904,3443258⟩,
  ⟨3121860,3443220⟩,
  ⟨3121816,3443182⟩,
  ⟨3121771,3443143⟩,
  ⟨3121727,3443105⟩,
  ⟨3121683,3443067⟩,
  ⟨3121639,3443029⟩,
  ⟨3121595,3442990⟩,
  ⟨3121551,3442952⟩,
  ⟨3121507,3442914⟩,
  ⟨3121463,3442876⟩,
  ⟨3121419,3442838⟩,
  ⟨3121375,3442799⟩,
  ⟨3121331,3442761⟩,
  ⟨3121287,3442723⟩,
  ⟨3121243,3442685⟩,
  ⟨3121199,3442647⟩,
  ⟨3121155,3442608⟩,
  ⟨3121111,3442570⟩,
  ⟨3121067,3442532⟩,
  ⟨3121023,3442494⟩,
  ⟨3120978,3442456⟩,
  ⟨3120934,3442418⟩,
  ⟨3120890,3442379⟩,
  ⟨3120846,3442341⟩,
  ⟨3120802,3442303⟩,
  ⟨3120758,3442265⟩,
  ⟨3120714,3442227⟩,
  ⟨3120670,3442188⟩
]

theorem screenA125000Block14144_14176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14144 screenA125000Boundary14176 screenA125000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14144 screenA125000Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14176_14208 : List CellEndpoint := [
  ⟨3120626,3442150⟩,
  ⟨3120582,3442112⟩,
  ⟨3120538,3442074⟩,
  ⟨3120494,3442036⟩,
  ⟨3120450,3441998⟩,
  ⟨3120406,3441960⟩,
  ⟨3120362,3441921⟩,
  ⟨3120318,3441883⟩,
  ⟨3120274,3441845⟩,
  ⟨3120230,3441807⟩,
  ⟨3120186,3441769⟩,
  ⟨3120142,3441731⟩,
  ⟨3120098,3441693⟩,
  ⟨3120054,3441654⟩,
  ⟨3120010,3441616⟩,
  ⟨3119966,3441578⟩,
  ⟨3119922,3441540⟩,
  ⟨3119878,3441502⟩,
  ⟨3119834,3441464⟩,
  ⟨3119790,3441426⟩,
  ⟨3119747,3441388⟩,
  ⟨3119703,3441349⟩,
  ⟨3119659,3441311⟩,
  ⟨3119615,3441273⟩,
  ⟨3119571,3441235⟩,
  ⟨3119527,3441197⟩,
  ⟨3119483,3441159⟩,
  ⟨3119439,3441121⟩,
  ⟨3119395,3441083⟩,
  ⟨3119351,3441045⟩,
  ⟨3119307,3441006⟩,
  ⟨3119263,3440968⟩
]

theorem screenA125000Block14176_14208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14176 screenA125000Boundary14208 screenA125000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14176 screenA125000Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14208_14240 : List CellEndpoint := [
  ⟨3119219,3440930⟩,
  ⟨3119175,3440892⟩,
  ⟨3119131,3440854⟩,
  ⟨3119087,3440816⟩,
  ⟨3119043,3440778⟩,
  ⟨3118999,3440740⟩,
  ⟨3118956,3440702⟩,
  ⟨3118912,3440664⟩,
  ⟨3118868,3440626⟩,
  ⟨3118824,3440588⟩,
  ⟨3118780,3440550⟩,
  ⟨3118736,3440511⟩,
  ⟨3118692,3440473⟩,
  ⟨3118648,3440435⟩,
  ⟨3118604,3440397⟩,
  ⟨3118560,3440359⟩,
  ⟨3118516,3440321⟩,
  ⟨3118473,3440283⟩,
  ⟨3118429,3440245⟩,
  ⟨3118385,3440207⟩,
  ⟨3118341,3440169⟩,
  ⟨3118297,3440131⟩,
  ⟨3118253,3440093⟩,
  ⟨3118209,3440055⟩,
  ⟨3118165,3440017⟩,
  ⟨3118121,3439979⟩,
  ⟨3118078,3439941⟩,
  ⟨3118034,3439903⟩,
  ⟨3117990,3439865⟩,
  ⟨3117946,3439827⟩,
  ⟨3117902,3439789⟩,
  ⟨3117858,3439751⟩
]

theorem screenA125000Block14208_14240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14208 screenA125000Boundary14240 screenA125000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14208 screenA125000Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14240_14272 : List CellEndpoint := [
  ⟨3117814,3439713⟩,
  ⟨3117770,3439675⟩,
  ⟨3117727,3439637⟩,
  ⟨3117683,3439599⟩,
  ⟨3117639,3439561⟩,
  ⟨3117595,3439523⟩,
  ⟨3117551,3439485⟩,
  ⟨3117507,3439447⟩,
  ⟨3117463,3439409⟩,
  ⟨3117420,3439371⟩,
  ⟨3117376,3439333⟩,
  ⟨3117332,3439295⟩,
  ⟨3117288,3439257⟩,
  ⟨3117244,3439219⟩,
  ⟨3117200,3439181⟩,
  ⟨3117157,3439143⟩,
  ⟨3117113,3439105⟩,
  ⟨3117069,3439067⟩,
  ⟨3117025,3439029⟩,
  ⟨3116981,3438991⟩,
  ⟨3116937,3438953⟩,
  ⟨3116894,3438915⟩,
  ⟨3116850,3438877⟩,
  ⟨3116806,3438839⟩,
  ⟨3116762,3438801⟩,
  ⟨3116718,3438763⟩,
  ⟨3116675,3438725⟩,
  ⟨3116631,3438687⟩,
  ⟨3116587,3438649⟩,
  ⟨3116543,3438611⟩,
  ⟨3116499,3438573⟩,
  ⟨3116455,3438535⟩
]

theorem screenA125000Block14240_14272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14240 screenA125000Boundary14272 screenA125000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14240 screenA125000Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14272_14304 : List CellEndpoint := [
  ⟨3116412,3438497⟩,
  ⟨3116368,3438459⟩,
  ⟨3116324,3438421⟩,
  ⟨3116280,3438384⟩,
  ⟨3116237,3438346⟩,
  ⟨3116193,3438308⟩,
  ⟨3116149,3438270⟩,
  ⟨3116105,3438232⟩,
  ⟨3116061,3438194⟩,
  ⟨3116018,3438156⟩,
  ⟨3115974,3438118⟩,
  ⟨3115930,3438080⟩,
  ⟨3115886,3438042⟩,
  ⟨3115842,3438004⟩,
  ⟨3115799,3437966⟩,
  ⟨3115755,3437928⟩,
  ⟨3115711,3437891⟩,
  ⟨3115667,3437853⟩,
  ⟨3115624,3437815⟩,
  ⟨3115580,3437777⟩,
  ⟨3115536,3437739⟩,
  ⟨3115492,3437701⟩,
  ⟨3115449,3437663⟩,
  ⟨3115405,3437625⟩,
  ⟨3115361,3437587⟩,
  ⟨3115317,3437550⟩,
  ⟨3115274,3437512⟩,
  ⟨3115230,3437474⟩,
  ⟨3115186,3437436⟩,
  ⟨3115142,3437398⟩,
  ⟨3115099,3437360⟩,
  ⟨3115055,3437322⟩
]

theorem screenA125000Block14272_14304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14272 screenA125000Boundary14304 screenA125000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14272 screenA125000Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14304_14336 : List CellEndpoint := [
  ⟨3115011,3437284⟩,
  ⟨3114967,3437247⟩,
  ⟨3114924,3437209⟩,
  ⟨3114880,3437171⟩,
  ⟨3114836,3437133⟩,
  ⟨3114793,3437095⟩,
  ⟨3114749,3437057⟩,
  ⟨3114705,3437019⟩,
  ⟨3114661,3436982⟩,
  ⟨3114618,3436944⟩,
  ⟨3114574,3436906⟩,
  ⟨3114530,3436868⟩,
  ⟨3114487,3436830⟩,
  ⟨3114443,3436792⟩,
  ⟨3114399,3436754⟩,
  ⟨3114356,3436717⟩,
  ⟨3114312,3436679⟩,
  ⟨3114268,3436641⟩,
  ⟨3114224,3436603⟩,
  ⟨3114181,3436565⟩,
  ⟨3114137,3436527⟩,
  ⟨3114093,3436490⟩,
  ⟨3114050,3436452⟩,
  ⟨3114006,3436414⟩,
  ⟨3113962,3436376⟩,
  ⟨3113919,3436338⟩,
  ⟨3113875,3436301⟩,
  ⟨3113831,3436263⟩,
  ⟨3113788,3436225⟩,
  ⟨3113744,3436187⟩,
  ⟨3113700,3436149⟩,
  ⟨3113657,3436112⟩
]

theorem screenA125000Block14304_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14304 screenA125000Boundary14336 screenA125000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14304 screenA125000Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13824_13888 : List CellEndpoint := screenA125000Rows13824_13856++screenA125000Rows13856_13888
theorem screenA125000Block13824_13888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13824 screenA125000Boundary13888 screenA125000Rows13824_13888 :=
  screenA125000Block13824_13856.append screenA125000Block13856_13888

def screenA125000Rows13888_13952 : List CellEndpoint := screenA125000Rows13888_13920++screenA125000Rows13920_13952
theorem screenA125000Block13888_13952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13888 screenA125000Boundary13952 screenA125000Rows13888_13952 :=
  screenA125000Block13888_13920.append screenA125000Block13920_13952

def screenA125000Rows13824_13952 : List CellEndpoint := screenA125000Rows13824_13888++screenA125000Rows13888_13952
theorem screenA125000Block13824_13952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13824 screenA125000Boundary13952 screenA125000Rows13824_13952 :=
  screenA125000Block13824_13888.append screenA125000Block13888_13952

def screenA125000Rows13952_14016 : List CellEndpoint := screenA125000Rows13952_13984++screenA125000Rows13984_14016
theorem screenA125000Block13952_14016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13952 screenA125000Boundary14016 screenA125000Rows13952_14016 :=
  screenA125000Block13952_13984.append screenA125000Block13984_14016

def screenA125000Rows14016_14080 : List CellEndpoint := screenA125000Rows14016_14048++screenA125000Rows14048_14080
theorem screenA125000Block14016_14080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14016 screenA125000Boundary14080 screenA125000Rows14016_14080 :=
  screenA125000Block14016_14048.append screenA125000Block14048_14080

def screenA125000Rows13952_14080 : List CellEndpoint := screenA125000Rows13952_14016++screenA125000Rows14016_14080
theorem screenA125000Block13952_14080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13952 screenA125000Boundary14080 screenA125000Rows13952_14080 :=
  screenA125000Block13952_14016.append screenA125000Block14016_14080

def screenA125000Rows13824_14080 : List CellEndpoint := screenA125000Rows13824_13952++screenA125000Rows13952_14080
theorem screenA125000Block13824_14080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13824 screenA125000Boundary14080 screenA125000Rows13824_14080 :=
  screenA125000Block13824_13952.append screenA125000Block13952_14080

def screenA125000Rows14080_14144 : List CellEndpoint := screenA125000Rows14080_14112++screenA125000Rows14112_14144
theorem screenA125000Block14080_14144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14080 screenA125000Boundary14144 screenA125000Rows14080_14144 :=
  screenA125000Block14080_14112.append screenA125000Block14112_14144

def screenA125000Rows14144_14208 : List CellEndpoint := screenA125000Rows14144_14176++screenA125000Rows14176_14208
theorem screenA125000Block14144_14208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14144 screenA125000Boundary14208 screenA125000Rows14144_14208 :=
  screenA125000Block14144_14176.append screenA125000Block14176_14208

def screenA125000Rows14080_14208 : List CellEndpoint := screenA125000Rows14080_14144++screenA125000Rows14144_14208
theorem screenA125000Block14080_14208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14080 screenA125000Boundary14208 screenA125000Rows14080_14208 :=
  screenA125000Block14080_14144.append screenA125000Block14144_14208

def screenA125000Rows14208_14272 : List CellEndpoint := screenA125000Rows14208_14240++screenA125000Rows14240_14272
theorem screenA125000Block14208_14272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14208 screenA125000Boundary14272 screenA125000Rows14208_14272 :=
  screenA125000Block14208_14240.append screenA125000Block14240_14272

def screenA125000Rows14272_14336 : List CellEndpoint := screenA125000Rows14272_14304++screenA125000Rows14304_14336
theorem screenA125000Block14272_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14272 screenA125000Boundary14336 screenA125000Rows14272_14336 :=
  screenA125000Block14272_14304.append screenA125000Block14304_14336

def screenA125000Rows14208_14336 : List CellEndpoint := screenA125000Rows14208_14272++screenA125000Rows14272_14336
theorem screenA125000Block14208_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14208 screenA125000Boundary14336 screenA125000Rows14208_14336 :=
  screenA125000Block14208_14272.append screenA125000Block14272_14336

def screenA125000Rows14080_14336 : List CellEndpoint := screenA125000Rows14080_14208++screenA125000Rows14208_14336
theorem screenA125000Block14080_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14080 screenA125000Boundary14336 screenA125000Rows14080_14336 :=
  screenA125000Block14080_14208.append screenA125000Block14208_14336

def screenA125000Rows13824_14336 : List CellEndpoint := screenA125000Rows13824_14080++screenA125000Rows14080_14336
theorem screenA125000Block13824_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13824 screenA125000Boundary14336 screenA125000Rows13824_14336 :=
  screenA125000Block13824_14080.append screenA125000Block14080_14336

end V8.RealModel.ScreenGrid
