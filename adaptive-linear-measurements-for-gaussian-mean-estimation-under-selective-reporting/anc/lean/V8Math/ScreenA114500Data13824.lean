import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows13824_13856 : List CellEndpoint := [
  ⟨3107824,3428506⟩,
  ⟨3107779,3428466⟩,
  ⟨3107734,3428427⟩,
  ⟨3107689,3428388⟩,
  ⟨3107644,3428349⟩,
  ⟨3107599,3428309⟩,
  ⟨3107554,3428270⟩,
  ⟨3107509,3428231⟩,
  ⟨3107464,3428192⟩,
  ⟨3107419,3428152⟩,
  ⟨3107374,3428113⟩,
  ⟨3107329,3428074⟩,
  ⟨3107284,3428035⟩,
  ⟨3107240,3427995⟩,
  ⟨3107195,3427956⟩,
  ⟨3107150,3427917⟩,
  ⟨3107105,3427878⟩,
  ⟨3107060,3427838⟩,
  ⟨3107015,3427799⟩,
  ⟨3106970,3427760⟩,
  ⟨3106925,3427721⟩,
  ⟨3106880,3427681⟩,
  ⟨3106835,3427642⟩,
  ⟨3106790,3427603⟩,
  ⟨3106745,3427564⟩,
  ⟨3106700,3427525⟩,
  ⟨3106655,3427485⟩,
  ⟨3106610,3427446⟩,
  ⟨3106565,3427407⟩,
  ⟨3106520,3427368⟩,
  ⟨3106475,3427329⟩,
  ⟨3106430,3427289⟩
]

theorem screenA114500Block13824_13856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13824 screenA114500Boundary13856 screenA114500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13824 screenA114500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13856_13888 : List CellEndpoint := [
  ⟨3106385,3427250⟩,
  ⟨3106340,3427211⟩,
  ⟨3106295,3427172⟩,
  ⟨3106251,3427133⟩,
  ⟨3106206,3427093⟩,
  ⟨3106161,3427054⟩,
  ⟨3106116,3427015⟩,
  ⟨3106071,3426976⟩,
  ⟨3106026,3426937⟩,
  ⟨3105981,3426898⟩,
  ⟨3105936,3426858⟩,
  ⟨3105891,3426819⟩,
  ⟨3105846,3426780⟩,
  ⟨3105801,3426741⟩,
  ⟨3105756,3426702⟩,
  ⟨3105711,3426663⟩,
  ⟨3105667,3426623⟩,
  ⟨3105622,3426584⟩,
  ⟨3105577,3426545⟩,
  ⟨3105532,3426506⟩,
  ⟨3105487,3426467⟩,
  ⟨3105442,3426428⟩,
  ⟨3105397,3426389⟩,
  ⟨3105352,3426349⟩,
  ⟨3105307,3426310⟩,
  ⟨3105263,3426271⟩,
  ⟨3105218,3426232⟩,
  ⟨3105173,3426193⟩,
  ⟨3105128,3426154⟩,
  ⟨3105083,3426115⟩,
  ⟨3105038,3426075⟩,
  ⟨3104993,3426036⟩
]

theorem screenA114500Block13856_13888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13856 screenA114500Boundary13888 screenA114500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13856 screenA114500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13888_13920 : List CellEndpoint := [
  ⟨3104948,3425997⟩,
  ⟨3104904,3425958⟩,
  ⟨3104859,3425919⟩,
  ⟨3104814,3425880⟩,
  ⟨3104769,3425841⟩,
  ⟨3104724,3425802⟩,
  ⟨3104679,3425763⟩,
  ⟨3104634,3425724⟩,
  ⟨3104590,3425684⟩,
  ⟨3104545,3425645⟩,
  ⟨3104500,3425606⟩,
  ⟨3104455,3425567⟩,
  ⟨3104410,3425528⟩,
  ⟨3104365,3425489⟩,
  ⟨3104320,3425450⟩,
  ⟨3104276,3425411⟩,
  ⟨3104231,3425372⟩,
  ⟨3104186,3425333⟩,
  ⟨3104141,3425294⟩,
  ⟨3104096,3425254⟩,
  ⟨3104052,3425215⟩,
  ⟨3104007,3425176⟩,
  ⟨3103962,3425137⟩,
  ⟨3103917,3425098⟩,
  ⟨3103872,3425059⟩,
  ⟨3103827,3425020⟩,
  ⟨3103783,3424981⟩,
  ⟨3103738,3424942⟩,
  ⟨3103693,3424903⟩,
  ⟨3103648,3424864⟩,
  ⟨3103603,3424825⟩,
  ⟨3103559,3424786⟩
]

theorem screenA114500Block13888_13920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13888 screenA114500Boundary13920 screenA114500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13888 screenA114500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13920_13952 : List CellEndpoint := [
  ⟨3103514,3424747⟩,
  ⟨3103469,3424708⟩,
  ⟨3103424,3424669⟩,
  ⟨3103379,3424630⟩,
  ⟨3103335,3424591⟩,
  ⟨3103290,3424552⟩,
  ⟨3103245,3424513⟩,
  ⟨3103200,3424474⟩,
  ⟨3103156,3424435⟩,
  ⟨3103111,3424396⟩,
  ⟨3103066,3424357⟩,
  ⟨3103021,3424318⟩,
  ⟨3102977,3424279⟩,
  ⟨3102932,3424240⟩,
  ⟨3102887,3424201⟩,
  ⟨3102842,3424162⟩,
  ⟨3102798,3424123⟩,
  ⟨3102753,3424084⟩,
  ⟨3102708,3424045⟩,
  ⟨3102663,3424006⟩,
  ⟨3102619,3423967⟩,
  ⟨3102574,3423928⟩,
  ⟨3102529,3423889⟩,
  ⟨3102484,3423850⟩,
  ⟨3102440,3423811⟩,
  ⟨3102395,3423772⟩,
  ⟨3102350,3423733⟩,
  ⟨3102305,3423694⟩,
  ⟨3102261,3423655⟩,
  ⟨3102216,3423616⟩,
  ⟨3102171,3423577⟩,
  ⟨3102126,3423538⟩
]

theorem screenA114500Block13920_13952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13920 screenA114500Boundary13952 screenA114500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13920 screenA114500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13952_13984 : List CellEndpoint := [
  ⟨3102082,3423499⟩,
  ⟨3102037,3423460⟩,
  ⟨3101992,3423421⟩,
  ⟨3101948,3423382⟩,
  ⟨3101903,3423343⟩,
  ⟨3101858,3423304⟩,
  ⟨3101813,3423265⟩,
  ⟨3101769,3423226⟩,
  ⟨3101724,3423187⟩,
  ⟨3101679,3423148⟩,
  ⟨3101635,3423109⟩,
  ⟨3101590,3423070⟩,
  ⟨3101545,3423031⟩,
  ⟨3101501,3422993⟩,
  ⟨3101456,3422954⟩,
  ⟨3101411,3422915⟩,
  ⟨3101367,3422876⟩,
  ⟨3101322,3422837⟩,
  ⟨3101277,3422798⟩,
  ⟨3101233,3422759⟩,
  ⟨3101188,3422720⟩,
  ⟨3101143,3422681⟩,
  ⟨3101099,3422642⟩,
  ⟨3101054,3422603⟩,
  ⟨3101009,3422564⟩,
  ⟨3100965,3422526⟩,
  ⟨3100920,3422487⟩,
  ⟨3100875,3422448⟩,
  ⟨3100831,3422409⟩,
  ⟨3100786,3422370⟩,
  ⟨3100741,3422331⟩,
  ⟨3100697,3422292⟩
]

theorem screenA114500Block13952_13984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13952 screenA114500Boundary13984 screenA114500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13952 screenA114500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13984_14016 : List CellEndpoint := [
  ⟨3100652,3422253⟩,
  ⟨3100607,3422214⟩,
  ⟨3100563,3422176⟩,
  ⟨3100518,3422137⟩,
  ⟨3100473,3422098⟩,
  ⟨3100429,3422059⟩,
  ⟨3100384,3422020⟩,
  ⟨3100340,3421981⟩,
  ⟨3100295,3421942⟩,
  ⟨3100250,3421903⟩,
  ⟨3100206,3421865⟩,
  ⟨3100161,3421826⟩,
  ⟨3100116,3421787⟩,
  ⟨3100072,3421748⟩,
  ⟨3100027,3421709⟩,
  ⟨3099983,3421670⟩,
  ⟨3099938,3421631⟩,
  ⟨3099893,3421593⟩,
  ⟨3099849,3421554⟩,
  ⟨3099804,3421515⟩,
  ⟨3099759,3421476⟩,
  ⟨3099715,3421437⟩,
  ⟨3099670,3421398⟩,
  ⟨3099626,3421360⟩,
  ⟨3099581,3421321⟩,
  ⟨3099537,3421282⟩,
  ⟨3099492,3421243⟩,
  ⟨3099447,3421204⟩,
  ⟨3099403,3421165⟩,
  ⟨3099358,3421127⟩,
  ⟨3099314,3421088⟩,
  ⟨3099269,3421049⟩
]

theorem screenA114500Block13984_14016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13984 screenA114500Boundary14016 screenA114500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13984 screenA114500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14016_14048 : List CellEndpoint := [
  ⟨3099224,3421010⟩,
  ⟨3099180,3420971⟩,
  ⟨3099135,3420933⟩,
  ⟨3099091,3420894⟩,
  ⟨3099046,3420855⟩,
  ⟨3099002,3420816⟩,
  ⟨3098957,3420777⟩,
  ⟨3098912,3420739⟩,
  ⟨3098868,3420700⟩,
  ⟨3098823,3420661⟩,
  ⟨3098779,3420622⟩,
  ⟨3098734,3420584⟩,
  ⟨3098690,3420545⟩,
  ⟨3098645,3420506⟩,
  ⟨3098601,3420467⟩,
  ⟨3098556,3420428⟩,
  ⟨3098512,3420390⟩,
  ⟨3098467,3420351⟩,
  ⟨3098423,3420312⟩,
  ⟨3098378,3420273⟩,
  ⟨3098333,3420235⟩,
  ⟨3098289,3420196⟩,
  ⟨3098244,3420157⟩,
  ⟨3098200,3420118⟩,
  ⟨3098155,3420080⟩,
  ⟨3098111,3420041⟩,
  ⟨3098066,3420002⟩,
  ⟨3098022,3419963⟩,
  ⟨3097977,3419925⟩,
  ⟨3097933,3419886⟩,
  ⟨3097888,3419847⟩,
  ⟨3097844,3419808⟩
]

theorem screenA114500Block14016_14048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14016 screenA114500Boundary14048 screenA114500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14016 screenA114500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14048_14080 : List CellEndpoint := [
  ⟨3097799,3419770⟩,
  ⟨3097755,3419731⟩,
  ⟨3097710,3419692⟩,
  ⟨3097666,3419653⟩,
  ⟨3097621,3419615⟩,
  ⟨3097577,3419576⟩,
  ⟨3097532,3419537⟩,
  ⟨3097488,3419499⟩,
  ⟨3097443,3419460⟩,
  ⟨3097399,3419421⟩,
  ⟨3097355,3419382⟩,
  ⟨3097310,3419344⟩,
  ⟨3097266,3419305⟩,
  ⟨3097221,3419266⟩,
  ⟨3097177,3419228⟩,
  ⟨3097132,3419189⟩,
  ⟨3097088,3419150⟩,
  ⟨3097043,3419112⟩,
  ⟨3096999,3419073⟩,
  ⟨3096954,3419034⟩,
  ⟨3096910,3418995⟩,
  ⟨3096865,3418957⟩,
  ⟨3096821,3418918⟩,
  ⟨3096777,3418879⟩,
  ⟨3096732,3418841⟩,
  ⟨3096688,3418802⟩,
  ⟨3096643,3418763⟩,
  ⟨3096599,3418725⟩,
  ⟨3096554,3418686⟩,
  ⟨3096510,3418647⟩,
  ⟨3096466,3418609⟩,
  ⟨3096421,3418570⟩
]

theorem screenA114500Block14048_14080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14048 screenA114500Boundary14080 screenA114500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14048 screenA114500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14080_14112 : List CellEndpoint := [
  ⟨3096377,3418531⟩,
  ⟨3096332,3418493⟩,
  ⟨3096288,3418454⟩,
  ⟨3096243,3418415⟩,
  ⟨3096199,3418377⟩,
  ⟨3096155,3418338⟩,
  ⟨3096110,3418300⟩,
  ⟨3096066,3418261⟩,
  ⟨3096021,3418222⟩,
  ⟨3095977,3418184⟩,
  ⟨3095933,3418145⟩,
  ⟨3095888,3418106⟩,
  ⟨3095844,3418068⟩,
  ⟨3095799,3418029⟩,
  ⟨3095755,3417990⟩,
  ⟨3095711,3417952⟩,
  ⟨3095666,3417913⟩,
  ⟨3095622,3417875⟩,
  ⟨3095577,3417836⟩,
  ⟨3095533,3417797⟩,
  ⟨3095489,3417759⟩,
  ⟨3095444,3417720⟩,
  ⟨3095400,3417682⟩,
  ⟨3095356,3417643⟩,
  ⟨3095311,3417604⟩,
  ⟨3095267,3417566⟩,
  ⟨3095222,3417527⟩,
  ⟨3095178,3417489⟩,
  ⟨3095134,3417450⟩,
  ⟨3095089,3417411⟩,
  ⟨3095045,3417373⟩,
  ⟨3095001,3417334⟩
]

theorem screenA114500Block14080_14112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14080 screenA114500Boundary14112 screenA114500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14080 screenA114500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14112_14144 : List CellEndpoint := [
  ⟨3094956,3417296⟩,
  ⟨3094912,3417257⟩,
  ⟨3094868,3417219⟩,
  ⟨3094823,3417180⟩,
  ⟨3094779,3417141⟩,
  ⟨3094735,3417103⟩,
  ⟨3094690,3417064⟩,
  ⟨3094646,3417026⟩,
  ⟨3094602,3416987⟩,
  ⟨3094557,3416949⟩,
  ⟨3094513,3416910⟩,
  ⟨3094469,3416871⟩,
  ⟨3094424,3416833⟩,
  ⟨3094380,3416794⟩,
  ⟨3094336,3416756⟩,
  ⟨3094291,3416717⟩,
  ⟨3094247,3416679⟩,
  ⟨3094203,3416640⟩,
  ⟨3094158,3416602⟩,
  ⟨3094114,3416563⟩,
  ⟨3094070,3416525⟩,
  ⟨3094025,3416486⟩,
  ⟨3093981,3416447⟩,
  ⟨3093937,3416409⟩,
  ⟨3093892,3416370⟩,
  ⟨3093848,3416332⟩,
  ⟨3093804,3416293⟩,
  ⟨3093760,3416255⟩,
  ⟨3093715,3416216⟩,
  ⟨3093671,3416178⟩,
  ⟨3093627,3416139⟩,
  ⟨3093582,3416101⟩
]

theorem screenA114500Block14112_14144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14112 screenA114500Boundary14144 screenA114500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14112 screenA114500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14144_14176 : List CellEndpoint := [
  ⟨3093538,3416062⟩,
  ⟨3093494,3416024⟩,
  ⟨3093449,3415985⟩,
  ⟨3093405,3415947⟩,
  ⟨3093361,3415908⟩,
  ⟨3093317,3415870⟩,
  ⟨3093272,3415831⟩,
  ⟨3093228,3415793⟩,
  ⟨3093184,3415754⟩,
  ⟨3093140,3415716⟩,
  ⟨3093095,3415677⟩,
  ⟨3093051,3415639⟩,
  ⟨3093007,3415600⟩,
  ⟨3092963,3415562⟩,
  ⟨3092918,3415523⟩,
  ⟨3092874,3415485⟩,
  ⟨3092830,3415447⟩,
  ⟨3092786,3415408⟩,
  ⟨3092741,3415370⟩,
  ⟨3092697,3415331⟩,
  ⟨3092653,3415293⟩,
  ⟨3092609,3415254⟩,
  ⟨3092564,3415216⟩,
  ⟨3092520,3415177⟩,
  ⟨3092476,3415139⟩,
  ⟨3092432,3415100⟩,
  ⟨3092387,3415062⟩,
  ⟨3092343,3415024⟩,
  ⟨3092299,3414985⟩,
  ⟨3092255,3414947⟩,
  ⟨3092211,3414908⟩,
  ⟨3092166,3414870⟩
]

theorem screenA114500Block14144_14176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14144 screenA114500Boundary14176 screenA114500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14144 screenA114500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14176_14208 : List CellEndpoint := [
  ⟨3092122,3414831⟩,
  ⟨3092078,3414793⟩,
  ⟨3092034,3414754⟩,
  ⟨3091990,3414716⟩,
  ⟨3091945,3414678⟩,
  ⟨3091901,3414639⟩,
  ⟨3091857,3414601⟩,
  ⟨3091813,3414562⟩,
  ⟨3091769,3414524⟩,
  ⟨3091724,3414486⟩,
  ⟨3091680,3414447⟩,
  ⟨3091636,3414409⟩,
  ⟨3091592,3414370⟩,
  ⟨3091548,3414332⟩,
  ⟨3091503,3414294⟩,
  ⟨3091459,3414255⟩,
  ⟨3091415,3414217⟩,
  ⟨3091371,3414178⟩,
  ⟨3091327,3414140⟩,
  ⟨3091283,3414102⟩,
  ⟨3091238,3414063⟩,
  ⟨3091194,3414025⟩,
  ⟨3091150,3413986⟩,
  ⟨3091106,3413948⟩,
  ⟨3091062,3413910⟩,
  ⟨3091018,3413871⟩,
  ⟨3090974,3413833⟩,
  ⟨3090929,3413795⟩,
  ⟨3090885,3413756⟩,
  ⟨3090841,3413718⟩,
  ⟨3090797,3413679⟩,
  ⟨3090753,3413641⟩
]

theorem screenA114500Block14176_14208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14176 screenA114500Boundary14208 screenA114500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14176 screenA114500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14208_14240 : List CellEndpoint := [
  ⟨3090709,3413603⟩,
  ⟨3090665,3413564⟩,
  ⟨3090620,3413526⟩,
  ⟨3090576,3413488⟩,
  ⟨3090532,3413449⟩,
  ⟨3090488,3413411⟩,
  ⟨3090444,3413373⟩,
  ⟨3090400,3413334⟩,
  ⟨3090356,3413296⟩,
  ⟨3090312,3413258⟩,
  ⟨3090267,3413219⟩,
  ⟨3090223,3413181⟩,
  ⟨3090179,3413143⟩,
  ⟨3090135,3413104⟩,
  ⟨3090091,3413066⟩,
  ⟨3090047,3413028⟩,
  ⟨3090003,3412989⟩,
  ⟨3089959,3412951⟩,
  ⟨3089915,3412913⟩,
  ⟨3089870,3412874⟩,
  ⟨3089826,3412836⟩,
  ⟨3089782,3412798⟩,
  ⟨3089738,3412759⟩,
  ⟨3089694,3412721⟩,
  ⟨3089650,3412683⟩,
  ⟨3089606,3412645⟩,
  ⟨3089562,3412606⟩,
  ⟨3089518,3412568⟩,
  ⟨3089474,3412530⟩,
  ⟨3089430,3412491⟩,
  ⟨3089386,3412453⟩,
  ⟨3089342,3412415⟩
]

theorem screenA114500Block14208_14240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14208 screenA114500Boundary14240 screenA114500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14208 screenA114500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14240_14272 : List CellEndpoint := [
  ⟨3089297,3412377⟩,
  ⟨3089253,3412338⟩,
  ⟨3089209,3412300⟩,
  ⟨3089165,3412262⟩,
  ⟨3089121,3412223⟩,
  ⟨3089077,3412185⟩,
  ⟨3089033,3412147⟩,
  ⟨3088989,3412109⟩,
  ⟨3088945,3412070⟩,
  ⟨3088901,3412032⟩,
  ⟨3088857,3411994⟩,
  ⟨3088813,3411956⟩,
  ⟨3088769,3411917⟩,
  ⟨3088725,3411879⟩,
  ⟨3088681,3411841⟩,
  ⟨3088637,3411803⟩,
  ⟨3088593,3411764⟩,
  ⟨3088549,3411726⟩,
  ⟨3088505,3411688⟩,
  ⟨3088461,3411650⟩,
  ⟨3088417,3411611⟩,
  ⟨3088373,3411573⟩,
  ⟨3088329,3411535⟩,
  ⟨3088285,3411497⟩,
  ⟨3088241,3411458⟩,
  ⟨3088197,3411420⟩,
  ⟨3088153,3411382⟩,
  ⟨3088109,3411344⟩,
  ⟨3088065,3411306⟩,
  ⟨3088020,3411267⟩,
  ⟨3087976,3411229⟩,
  ⟨3087933,3411191⟩
]

theorem screenA114500Block14240_14272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14240 screenA114500Boundary14272 screenA114500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14240 screenA114500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14272_14304 : List CellEndpoint := [
  ⟨3087888,3411153⟩,
  ⟨3087844,3411115⟩,
  ⟨3087801,3411076⟩,
  ⟨3087757,3411038⟩,
  ⟨3087713,3411000⟩,
  ⟨3087669,3410962⟩,
  ⟨3087625,3410924⟩,
  ⟨3087581,3410885⟩,
  ⟨3087537,3410847⟩,
  ⟨3087493,3410809⟩,
  ⟨3087449,3410771⟩,
  ⟨3087405,3410733⟩,
  ⟨3087361,3410694⟩,
  ⟨3087317,3410656⟩,
  ⟨3087273,3410618⟩,
  ⟨3087229,3410580⟩,
  ⟨3087185,3410542⟩,
  ⟨3087141,3410504⟩,
  ⟨3087097,3410465⟩,
  ⟨3087053,3410427⟩,
  ⟨3087009,3410389⟩,
  ⟨3086965,3410351⟩,
  ⟨3086921,3410313⟩,
  ⟨3086877,3410275⟩,
  ⟨3086833,3410236⟩,
  ⟨3086789,3410198⟩,
  ⟨3086745,3410160⟩,
  ⟨3086701,3410122⟩,
  ⟨3086657,3410084⟩,
  ⟨3086613,3410046⟩,
  ⟨3086570,3410008⟩,
  ⟨3086526,3409969⟩
]

theorem screenA114500Block14272_14304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14272 screenA114500Boundary14304 screenA114500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14272 screenA114500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14304_14336 : List CellEndpoint := [
  ⟨3086482,3409931⟩,
  ⟨3086438,3409893⟩,
  ⟨3086394,3409855⟩,
  ⟨3086350,3409817⟩,
  ⟨3086306,3409779⟩,
  ⟨3086262,3409741⟩,
  ⟨3086218,3409702⟩,
  ⟨3086174,3409664⟩,
  ⟨3086130,3409626⟩,
  ⟨3086086,3409588⟩,
  ⟨3086042,3409550⟩,
  ⟨3085999,3409512⟩,
  ⟨3085955,3409474⟩,
  ⟨3085911,3409436⟩,
  ⟨3085867,3409398⟩,
  ⟨3085823,3409360⟩,
  ⟨3085779,3409321⟩,
  ⟨3085735,3409283⟩,
  ⟨3085691,3409245⟩,
  ⟨3085647,3409207⟩,
  ⟨3085604,3409169⟩,
  ⟨3085560,3409131⟩,
  ⟨3085516,3409093⟩,
  ⟨3085472,3409055⟩,
  ⟨3085428,3409017⟩,
  ⟨3085384,3408979⟩,
  ⟨3085340,3408941⟩,
  ⟨3085296,3408902⟩,
  ⟨3085253,3408864⟩,
  ⟨3085209,3408826⟩,
  ⟨3085165,3408788⟩,
  ⟨3085121,3408750⟩
]

theorem screenA114500Block14304_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14304 screenA114500Boundary14336 screenA114500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14304 screenA114500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13824_13888 : List CellEndpoint := screenA114500Rows13824_13856++screenA114500Rows13856_13888
theorem screenA114500Block13824_13888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13824 screenA114500Boundary13888 screenA114500Rows13824_13888 :=
  screenA114500Block13824_13856.append screenA114500Block13856_13888

def screenA114500Rows13888_13952 : List CellEndpoint := screenA114500Rows13888_13920++screenA114500Rows13920_13952
theorem screenA114500Block13888_13952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13888 screenA114500Boundary13952 screenA114500Rows13888_13952 :=
  screenA114500Block13888_13920.append screenA114500Block13920_13952

def screenA114500Rows13824_13952 : List CellEndpoint := screenA114500Rows13824_13888++screenA114500Rows13888_13952
theorem screenA114500Block13824_13952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13824 screenA114500Boundary13952 screenA114500Rows13824_13952 :=
  screenA114500Block13824_13888.append screenA114500Block13888_13952

def screenA114500Rows13952_14016 : List CellEndpoint := screenA114500Rows13952_13984++screenA114500Rows13984_14016
theorem screenA114500Block13952_14016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13952 screenA114500Boundary14016 screenA114500Rows13952_14016 :=
  screenA114500Block13952_13984.append screenA114500Block13984_14016

def screenA114500Rows14016_14080 : List CellEndpoint := screenA114500Rows14016_14048++screenA114500Rows14048_14080
theorem screenA114500Block14016_14080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14016 screenA114500Boundary14080 screenA114500Rows14016_14080 :=
  screenA114500Block14016_14048.append screenA114500Block14048_14080

def screenA114500Rows13952_14080 : List CellEndpoint := screenA114500Rows13952_14016++screenA114500Rows14016_14080
theorem screenA114500Block13952_14080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13952 screenA114500Boundary14080 screenA114500Rows13952_14080 :=
  screenA114500Block13952_14016.append screenA114500Block14016_14080

def screenA114500Rows13824_14080 : List CellEndpoint := screenA114500Rows13824_13952++screenA114500Rows13952_14080
theorem screenA114500Block13824_14080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13824 screenA114500Boundary14080 screenA114500Rows13824_14080 :=
  screenA114500Block13824_13952.append screenA114500Block13952_14080

def screenA114500Rows14080_14144 : List CellEndpoint := screenA114500Rows14080_14112++screenA114500Rows14112_14144
theorem screenA114500Block14080_14144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14080 screenA114500Boundary14144 screenA114500Rows14080_14144 :=
  screenA114500Block14080_14112.append screenA114500Block14112_14144

def screenA114500Rows14144_14208 : List CellEndpoint := screenA114500Rows14144_14176++screenA114500Rows14176_14208
theorem screenA114500Block14144_14208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14144 screenA114500Boundary14208 screenA114500Rows14144_14208 :=
  screenA114500Block14144_14176.append screenA114500Block14176_14208

def screenA114500Rows14080_14208 : List CellEndpoint := screenA114500Rows14080_14144++screenA114500Rows14144_14208
theorem screenA114500Block14080_14208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14080 screenA114500Boundary14208 screenA114500Rows14080_14208 :=
  screenA114500Block14080_14144.append screenA114500Block14144_14208

def screenA114500Rows14208_14272 : List CellEndpoint := screenA114500Rows14208_14240++screenA114500Rows14240_14272
theorem screenA114500Block14208_14272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14208 screenA114500Boundary14272 screenA114500Rows14208_14272 :=
  screenA114500Block14208_14240.append screenA114500Block14240_14272

def screenA114500Rows14272_14336 : List CellEndpoint := screenA114500Rows14272_14304++screenA114500Rows14304_14336
theorem screenA114500Block14272_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14272 screenA114500Boundary14336 screenA114500Rows14272_14336 :=
  screenA114500Block14272_14304.append screenA114500Block14304_14336

def screenA114500Rows14208_14336 : List CellEndpoint := screenA114500Rows14208_14272++screenA114500Rows14272_14336
theorem screenA114500Block14208_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14208 screenA114500Boundary14336 screenA114500Rows14208_14336 :=
  screenA114500Block14208_14272.append screenA114500Block14272_14336

def screenA114500Rows14080_14336 : List CellEndpoint := screenA114500Rows14080_14208++screenA114500Rows14208_14336
theorem screenA114500Block14080_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14080 screenA114500Boundary14336 screenA114500Rows14080_14336 :=
  screenA114500Block14080_14208.append screenA114500Block14208_14336

def screenA114500Rows13824_14336 : List CellEndpoint := screenA114500Rows13824_14080++screenA114500Rows14080_14336
theorem screenA114500Block13824_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13824 screenA114500Boundary14336 screenA114500Rows13824_14336 :=
  screenA114500Block13824_14080.append screenA114500Block14080_14336

end V8.RealModel.ScreenGrid
