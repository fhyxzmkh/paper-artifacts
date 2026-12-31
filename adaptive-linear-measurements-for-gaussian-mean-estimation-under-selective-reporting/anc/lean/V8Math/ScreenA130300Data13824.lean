import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows13824_13856 : List CellEndpoint := [
  ⟨3149130,3466947⟩,
  ⟨3149086,3466908⟩,
  ⟨3149041,3466870⟩,
  ⟨3148997,3466831⟩,
  ⟨3148952,3466792⟩,
  ⟨3148908,3466753⟩,
  ⟨3148863,3466714⟩,
  ⟨3148819,3466675⟩,
  ⟨3148774,3466636⟩,
  ⟨3148730,3466597⟩,
  ⟨3148685,3466559⟩,
  ⟨3148640,3466520⟩,
  ⟨3148596,3466481⟩,
  ⟨3148551,3466442⟩,
  ⟨3148507,3466403⟩,
  ⟨3148462,3466364⟩,
  ⟨3148418,3466325⟩,
  ⟨3148373,3466287⟩,
  ⟨3148329,3466248⟩,
  ⟨3148284,3466209⟩,
  ⟨3148240,3466170⟩,
  ⟨3148195,3466131⟩,
  ⟨3148151,3466092⟩,
  ⟨3148106,3466054⟩,
  ⟨3148062,3466015⟩,
  ⟨3148017,3465976⟩,
  ⟨3147973,3465937⟩,
  ⟨3147928,3465898⟩,
  ⟨3147884,3465859⟩,
  ⟨3147839,3465821⟩,
  ⟨3147795,3465782⟩,
  ⟨3147750,3465743⟩
]

theorem screenA130300Block13824_13856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13824 screenA130300Boundary13856 screenA130300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13824 screenA130300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13856_13888 : List CellEndpoint := [
  ⟨3147706,3465704⟩,
  ⟨3147661,3465665⟩,
  ⟨3147617,3465627⟩,
  ⟨3147572,3465588⟩,
  ⟨3147528,3465549⟩,
  ⟨3147483,3465510⟩,
  ⟨3147439,3465471⟩,
  ⟨3147395,3465433⟩,
  ⟨3147350,3465394⟩,
  ⟨3147306,3465355⟩,
  ⟨3147261,3465316⟩,
  ⟨3147217,3465277⟩,
  ⟨3147172,3465239⟩,
  ⟨3147128,3465200⟩,
  ⟨3147083,3465161⟩,
  ⟨3147039,3465122⟩,
  ⟨3146994,3465083⟩,
  ⟨3146950,3465045⟩,
  ⟨3146906,3465006⟩,
  ⟨3146861,3464967⟩,
  ⟨3146817,3464928⟩,
  ⟨3146772,3464890⟩,
  ⟨3146728,3464851⟩,
  ⟨3146683,3464812⟩,
  ⟨3146639,3464773⟩,
  ⟨3146595,3464735⟩,
  ⟨3146550,3464696⟩,
  ⟨3146506,3464657⟩,
  ⟨3146461,3464618⟩,
  ⟨3146417,3464580⟩,
  ⟨3146373,3464541⟩,
  ⟨3146328,3464502⟩
]

theorem screenA130300Block13856_13888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13856 screenA130300Boundary13888 screenA130300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13856 screenA130300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13888_13920 : List CellEndpoint := [
  ⟨3146284,3464463⟩,
  ⟨3146239,3464425⟩,
  ⟨3146195,3464386⟩,
  ⟨3146151,3464347⟩,
  ⟨3146106,3464309⟩,
  ⟨3146062,3464270⟩,
  ⟨3146017,3464231⟩,
  ⟨3145973,3464192⟩,
  ⟨3145929,3464154⟩,
  ⟨3145884,3464115⟩,
  ⟨3145840,3464076⟩,
  ⟨3145795,3464037⟩,
  ⟨3145751,3463999⟩,
  ⟨3145707,3463960⟩,
  ⟨3145662,3463921⟩,
  ⟨3145618,3463883⟩,
  ⟨3145574,3463844⟩,
  ⟨3145529,3463805⟩,
  ⟨3145485,3463767⟩,
  ⟨3145440,3463728⟩,
  ⟨3145396,3463689⟩,
  ⟨3145352,3463651⟩,
  ⟨3145307,3463612⟩,
  ⟨3145263,3463573⟩,
  ⟨3145219,3463534⟩,
  ⟨3145174,3463496⟩,
  ⟨3145130,3463457⟩,
  ⟨3145086,3463418⟩,
  ⟨3145041,3463380⟩,
  ⟨3144997,3463341⟩,
  ⟨3144953,3463302⟩,
  ⟨3144908,3463264⟩
]

theorem screenA130300Block13888_13920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13888 screenA130300Boundary13920 screenA130300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13888 screenA130300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13920_13952 : List CellEndpoint := [
  ⟨3144864,3463225⟩,
  ⟨3144820,3463187⟩,
  ⟨3144775,3463148⟩,
  ⟨3144731,3463109⟩,
  ⟨3144687,3463071⟩,
  ⟨3144642,3463032⟩,
  ⟨3144598,3462993⟩,
  ⟨3144554,3462955⟩,
  ⟨3144509,3462916⟩,
  ⟨3144465,3462877⟩,
  ⟨3144421,3462839⟩,
  ⟨3144376,3462800⟩,
  ⟨3144332,3462761⟩,
  ⟨3144288,3462723⟩,
  ⟨3144243,3462684⟩,
  ⟨3144199,3462646⟩,
  ⟨3144155,3462607⟩,
  ⟨3144110,3462568⟩,
  ⟨3144066,3462530⟩,
  ⟨3144022,3462491⟩,
  ⟨3143978,3462453⟩,
  ⟨3143933,3462414⟩,
  ⟨3143889,3462375⟩,
  ⟨3143845,3462337⟩,
  ⟨3143800,3462298⟩,
  ⟨3143756,3462259⟩,
  ⟨3143712,3462221⟩,
  ⟨3143668,3462182⟩,
  ⟨3143623,3462144⟩,
  ⟨3143579,3462105⟩,
  ⟨3143535,3462067⟩,
  ⟨3143490,3462028⟩
]

theorem screenA130300Block13920_13952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13920 screenA130300Boundary13952 screenA130300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13920 screenA130300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13952_13984 : List CellEndpoint := [
  ⟨3143446,3461989⟩,
  ⟨3143402,3461951⟩,
  ⟨3143358,3461912⟩,
  ⟨3143313,3461874⟩,
  ⟨3143269,3461835⟩,
  ⟨3143225,3461796⟩,
  ⟨3143181,3461758⟩,
  ⟨3143136,3461719⟩,
  ⟨3143092,3461681⟩,
  ⟨3143048,3461642⟩,
  ⟨3143004,3461604⟩,
  ⟨3142959,3461565⟩,
  ⟨3142915,3461527⟩,
  ⟨3142871,3461488⟩,
  ⟨3142827,3461449⟩,
  ⟨3142783,3461411⟩,
  ⟨3142738,3461372⟩,
  ⟨3142694,3461334⟩,
  ⟨3142650,3461295⟩,
  ⟨3142606,3461257⟩,
  ⟨3142561,3461218⟩,
  ⟨3142517,3461180⟩,
  ⟨3142473,3461141⟩,
  ⟨3142429,3461103⟩,
  ⟨3142385,3461064⟩,
  ⟨3142340,3461026⟩,
  ⟨3142296,3460987⟩,
  ⟨3142252,3460949⟩,
  ⟨3142208,3460910⟩,
  ⟨3142164,3460872⟩,
  ⟨3142119,3460833⟩,
  ⟨3142075,3460795⟩
]

theorem screenA130300Block13952_13984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13952 screenA130300Boundary13984 screenA130300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13952 screenA130300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13984_14016 : List CellEndpoint := [
  ⟨3142031,3460756⟩,
  ⟨3141987,3460717⟩,
  ⟨3141943,3460679⟩,
  ⟨3141898,3460640⟩,
  ⟨3141854,3460602⟩,
  ⟨3141810,3460564⟩,
  ⟨3141766,3460525⟩,
  ⟨3141722,3460487⟩,
  ⟨3141678,3460448⟩,
  ⟨3141633,3460410⟩,
  ⟨3141589,3460371⟩,
  ⟨3141545,3460333⟩,
  ⟨3141501,3460294⟩,
  ⟨3141457,3460256⟩,
  ⟨3141413,3460217⟩,
  ⟨3141368,3460179⟩,
  ⟨3141324,3460140⟩,
  ⟨3141280,3460102⟩,
  ⟨3141236,3460063⟩,
  ⟨3141192,3460025⟩,
  ⟨3141148,3459986⟩,
  ⟨3141104,3459948⟩,
  ⟨3141059,3459909⟩,
  ⟨3141015,3459871⟩,
  ⟨3140971,3459833⟩,
  ⟨3140927,3459794⟩,
  ⟨3140883,3459756⟩,
  ⟨3140839,3459717⟩,
  ⟨3140795,3459679⟩,
  ⟨3140751,3459640⟩,
  ⟨3140706,3459602⟩,
  ⟨3140662,3459564⟩
]

theorem screenA130300Block13984_14016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13984 screenA130300Boundary14016 screenA130300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13984 screenA130300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14016_14048 : List CellEndpoint := [
  ⟨3140618,3459525⟩,
  ⟨3140574,3459487⟩,
  ⟨3140530,3459448⟩,
  ⟨3140486,3459410⟩,
  ⟨3140442,3459371⟩,
  ⟨3140398,3459333⟩,
  ⟨3140354,3459295⟩,
  ⟨3140309,3459256⟩,
  ⟨3140265,3459218⟩,
  ⟨3140221,3459179⟩,
  ⟨3140177,3459141⟩,
  ⟨3140133,3459103⟩,
  ⟨3140089,3459064⟩,
  ⟨3140045,3459026⟩,
  ⟨3140001,3458987⟩,
  ⟨3139957,3458949⟩,
  ⟨3139913,3458911⟩,
  ⟨3139869,3458872⟩,
  ⟨3139825,3458834⟩,
  ⟨3139781,3458795⟩,
  ⟨3139736,3458757⟩,
  ⟨3139692,3458719⟩,
  ⟨3139648,3458680⟩,
  ⟨3139604,3458642⟩,
  ⟨3139560,3458603⟩,
  ⟨3139516,3458565⟩,
  ⟨3139472,3458527⟩,
  ⟨3139428,3458488⟩,
  ⟨3139384,3458450⟩,
  ⟨3139340,3458412⟩,
  ⟨3139296,3458373⟩,
  ⟨3139252,3458335⟩
]

theorem screenA130300Block14016_14048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14016 screenA130300Boundary14048 screenA130300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14016 screenA130300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14048_14080 : List CellEndpoint := [
  ⟨3139208,3458297⟩,
  ⟨3139164,3458258⟩,
  ⟨3139120,3458220⟩,
  ⟨3139076,3458182⟩,
  ⟨3139032,3458143⟩,
  ⟨3138988,3458105⟩,
  ⟨3138944,3458067⟩,
  ⟨3138900,3458028⟩,
  ⟨3138856,3457990⟩,
  ⟨3138812,3457951⟩,
  ⟨3138768,3457913⟩,
  ⟨3138724,3457875⟩,
  ⟨3138680,3457837⟩,
  ⟨3138636,3457798⟩,
  ⟨3138591,3457760⟩,
  ⟨3138547,3457722⟩,
  ⟨3138503,3457683⟩,
  ⟨3138459,3457645⟩,
  ⟨3138415,3457607⟩,
  ⟨3138371,3457568⟩,
  ⟨3138327,3457530⟩,
  ⟨3138283,3457492⟩,
  ⟨3138239,3457453⟩,
  ⟨3138195,3457415⟩,
  ⟨3138152,3457377⟩,
  ⟨3138108,3457338⟩,
  ⟨3138064,3457300⟩,
  ⟨3138020,3457262⟩,
  ⟨3137976,3457224⟩,
  ⟨3137932,3457185⟩,
  ⟨3137888,3457147⟩,
  ⟨3137844,3457109⟩
]

theorem screenA130300Block14048_14080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14048 screenA130300Boundary14080 screenA130300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14048 screenA130300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14080_14112 : List CellEndpoint := [
  ⟨3137800,3457070⟩,
  ⟨3137756,3457032⟩,
  ⟨3137712,3456994⟩,
  ⟨3137668,3456956⟩,
  ⟨3137624,3456917⟩,
  ⟨3137580,3456879⟩,
  ⟨3137536,3456841⟩,
  ⟨3137492,3456803⟩,
  ⟨3137448,3456764⟩,
  ⟨3137404,3456726⟩,
  ⟨3137360,3456688⟩,
  ⟨3137316,3456650⟩,
  ⟨3137272,3456611⟩,
  ⟨3137228,3456573⟩,
  ⟨3137184,3456535⟩,
  ⟨3137140,3456497⟩,
  ⟨3137096,3456458⟩,
  ⟨3137052,3456420⟩,
  ⟨3137009,3456382⟩,
  ⟨3136965,3456344⟩,
  ⟨3136921,3456305⟩,
  ⟨3136877,3456267⟩,
  ⟨3136833,3456229⟩,
  ⟨3136789,3456191⟩,
  ⟨3136745,3456153⟩,
  ⟨3136701,3456114⟩,
  ⟨3136657,3456076⟩,
  ⟨3136613,3456038⟩,
  ⟨3136569,3456000⟩,
  ⟨3136525,3455961⟩,
  ⟨3136482,3455923⟩,
  ⟨3136438,3455885⟩
]

theorem screenA130300Block14080_14112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14080 screenA130300Boundary14112 screenA130300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14080 screenA130300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14112_14144 : List CellEndpoint := [
  ⟨3136394,3455847⟩,
  ⟨3136350,3455809⟩,
  ⟨3136306,3455770⟩,
  ⟨3136262,3455732⟩,
  ⟨3136218,3455694⟩,
  ⟨3136174,3455656⟩,
  ⟨3136130,3455618⟩,
  ⟨3136086,3455579⟩,
  ⟨3136043,3455541⟩,
  ⟨3135999,3455503⟩,
  ⟨3135955,3455465⟩,
  ⟨3135911,3455427⟩,
  ⟨3135867,3455389⟩,
  ⟨3135823,3455350⟩,
  ⟨3135779,3455312⟩,
  ⟨3135735,3455274⟩,
  ⟨3135692,3455236⟩,
  ⟨3135648,3455198⟩,
  ⟨3135604,3455160⟩,
  ⟨3135560,3455121⟩,
  ⟨3135516,3455083⟩,
  ⟨3135472,3455045⟩,
  ⟨3135428,3455007⟩,
  ⟨3135385,3454969⟩,
  ⟨3135341,3454931⟩,
  ⟨3135297,3454892⟩,
  ⟨3135253,3454854⟩,
  ⟨3135209,3454816⟩,
  ⟨3135165,3454778⟩,
  ⟨3135122,3454740⟩,
  ⟨3135078,3454702⟩,
  ⟨3135034,3454664⟩
]

theorem screenA130300Block14112_14144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14112 screenA130300Boundary14144 screenA130300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14112 screenA130300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14144_14176 : List CellEndpoint := [
  ⟨3134990,3454626⟩,
  ⟨3134946,3454587⟩,
  ⟨3134902,3454549⟩,
  ⟨3134859,3454511⟩,
  ⟨3134815,3454473⟩,
  ⟨3134771,3454435⟩,
  ⟨3134727,3454397⟩,
  ⟨3134683,3454359⟩,
  ⟨3134640,3454321⟩,
  ⟨3134596,3454282⟩,
  ⟨3134552,3454244⟩,
  ⟨3134508,3454206⟩,
  ⟨3134464,3454168⟩,
  ⟨3134421,3454130⟩,
  ⟨3134377,3454092⟩,
  ⟨3134333,3454054⟩,
  ⟨3134289,3454016⟩,
  ⟨3134245,3453978⟩,
  ⟨3134202,3453940⟩,
  ⟨3134158,3453901⟩,
  ⟨3134114,3453863⟩,
  ⟨3134070,3453825⟩,
  ⟨3134027,3453787⟩,
  ⟨3133983,3453749⟩,
  ⟨3133939,3453711⟩,
  ⟨3133895,3453673⟩,
  ⟨3133851,3453635⟩,
  ⟨3133808,3453597⟩,
  ⟨3133764,3453559⟩,
  ⟨3133720,3453521⟩,
  ⟨3133676,3453483⟩,
  ⟨3133633,3453445⟩
]

theorem screenA130300Block14144_14176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14144 screenA130300Boundary14176 screenA130300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14144 screenA130300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14176_14208 : List CellEndpoint := [
  ⟨3133589,3453407⟩,
  ⟨3133545,3453369⟩,
  ⟨3133501,3453331⟩,
  ⟨3133458,3453292⟩,
  ⟨3133414,3453254⟩,
  ⟨3133370,3453216⟩,
  ⟨3133326,3453178⟩,
  ⟨3133283,3453140⟩,
  ⟨3133239,3453102⟩,
  ⟨3133195,3453064⟩,
  ⟨3133151,3453026⟩,
  ⟨3133108,3452988⟩,
  ⟨3133064,3452950⟩,
  ⟨3133020,3452912⟩,
  ⟨3132977,3452874⟩,
  ⟨3132933,3452836⟩,
  ⟨3132889,3452798⟩,
  ⟨3132845,3452760⟩,
  ⟨3132802,3452722⟩,
  ⟨3132758,3452684⟩,
  ⟨3132714,3452646⟩,
  ⟨3132671,3452608⟩,
  ⟨3132627,3452570⟩,
  ⟨3132583,3452532⟩,
  ⟨3132539,3452494⟩,
  ⟨3132496,3452456⟩,
  ⟨3132452,3452418⟩,
  ⟨3132408,3452380⟩,
  ⟨3132365,3452342⟩,
  ⟨3132321,3452304⟩,
  ⟨3132277,3452266⟩,
  ⟨3132234,3452228⟩
]

theorem screenA130300Block14176_14208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14176 screenA130300Boundary14208 screenA130300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14176 screenA130300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14208_14240 : List CellEndpoint := [
  ⟨3132190,3452190⟩,
  ⟨3132146,3452152⟩,
  ⟨3132103,3452114⟩,
  ⟨3132059,3452076⟩,
  ⟨3132015,3452038⟩,
  ⟨3131972,3452000⟩,
  ⟨3131928,3451962⟩,
  ⟨3131884,3451924⟩,
  ⟨3131841,3451886⟩,
  ⟨3131797,3451848⟩,
  ⟨3131753,3451810⟩,
  ⟨3131710,3451772⟩,
  ⟨3131666,3451734⟩,
  ⟨3131622,3451697⟩,
  ⟨3131579,3451659⟩,
  ⟨3131535,3451621⟩,
  ⟨3131491,3451583⟩,
  ⟨3131448,3451545⟩,
  ⟨3131404,3451507⟩,
  ⟨3131360,3451469⟩,
  ⟨3131317,3451431⟩,
  ⟨3131273,3451393⟩,
  ⟨3131229,3451355⟩,
  ⟨3131186,3451317⟩,
  ⟨3131142,3451279⟩,
  ⟨3131099,3451241⟩,
  ⟨3131055,3451203⟩,
  ⟨3131011,3451165⟩,
  ⟨3130968,3451128⟩,
  ⟨3130924,3451090⟩,
  ⟨3130880,3451052⟩,
  ⟨3130837,3451014⟩
]

theorem screenA130300Block14208_14240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14208 screenA130300Boundary14240 screenA130300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14208 screenA130300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14240_14272 : List CellEndpoint := [
  ⟨3130793,3450976⟩,
  ⟨3130750,3450938⟩,
  ⟨3130706,3450900⟩,
  ⟨3130662,3450862⟩,
  ⟨3130619,3450824⟩,
  ⟨3130575,3450786⟩,
  ⟨3130532,3450748⟩,
  ⟨3130488,3450711⟩,
  ⟨3130444,3450673⟩,
  ⟨3130401,3450635⟩,
  ⟨3130357,3450597⟩,
  ⟨3130314,3450559⟩,
  ⟨3130270,3450521⟩,
  ⟨3130226,3450483⟩,
  ⟨3130183,3450445⟩,
  ⟨3130139,3450408⟩,
  ⟨3130096,3450370⟩,
  ⟨3130052,3450332⟩,
  ⟨3130009,3450294⟩,
  ⟨3129965,3450256⟩,
  ⟨3129921,3450218⟩,
  ⟨3129878,3450180⟩,
  ⟨3129834,3450143⟩,
  ⟨3129791,3450105⟩,
  ⟨3129747,3450067⟩,
  ⟨3129704,3450029⟩,
  ⟨3129660,3449991⟩,
  ⟨3129616,3449953⟩,
  ⟨3129573,3449915⟩,
  ⟨3129529,3449878⟩,
  ⟨3129486,3449840⟩,
  ⟨3129442,3449802⟩
]

theorem screenA130300Block14240_14272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14240 screenA130300Boundary14272 screenA130300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14240 screenA130300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14272_14304 : List CellEndpoint := [
  ⟨3129399,3449764⟩,
  ⟨3129355,3449726⟩,
  ⟨3129312,3449688⟩,
  ⟨3129268,3449651⟩,
  ⟨3129225,3449613⟩,
  ⟨3129181,3449575⟩,
  ⟨3129138,3449537⟩,
  ⟨3129094,3449499⟩,
  ⟨3129050,3449461⟩,
  ⟨3129007,3449424⟩,
  ⟨3128963,3449386⟩,
  ⟨3128920,3449348⟩,
  ⟨3128876,3449310⟩,
  ⟨3128833,3449272⟩,
  ⟨3128789,3449235⟩,
  ⟨3128746,3449197⟩,
  ⟨3128702,3449159⟩,
  ⟨3128659,3449121⟩,
  ⟨3128615,3449083⟩,
  ⟨3128572,3449046⟩,
  ⟨3128528,3449008⟩,
  ⟨3128485,3448970⟩,
  ⟨3128441,3448932⟩,
  ⟨3128398,3448895⟩,
  ⟨3128354,3448857⟩,
  ⟨3128311,3448819⟩,
  ⟨3128267,3448781⟩,
  ⟨3128224,3448743⟩,
  ⟨3128180,3448706⟩,
  ⟨3128137,3448668⟩,
  ⟨3128094,3448630⟩,
  ⟨3128050,3448592⟩
]

theorem screenA130300Block14272_14304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14272 screenA130300Boundary14304 screenA130300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14272 screenA130300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14304_14336 : List CellEndpoint := [
  ⟨3128007,3448555⟩,
  ⟨3127963,3448517⟩,
  ⟨3127920,3448479⟩,
  ⟨3127876,3448441⟩,
  ⟨3127833,3448404⟩,
  ⟨3127789,3448366⟩,
  ⟨3127746,3448328⟩,
  ⟨3127702,3448290⟩,
  ⟨3127659,3448253⟩,
  ⟨3127615,3448215⟩,
  ⟨3127572,3448177⟩,
  ⟨3127528,3448139⟩,
  ⟨3127485,3448102⟩,
  ⟨3127442,3448064⟩,
  ⟨3127398,3448026⟩,
  ⟨3127355,3447988⟩,
  ⟨3127311,3447951⟩,
  ⟨3127268,3447913⟩,
  ⟨3127224,3447875⟩,
  ⟨3127181,3447838⟩,
  ⟨3127138,3447800⟩,
  ⟨3127094,3447762⟩,
  ⟨3127051,3447724⟩,
  ⟨3127007,3447687⟩,
  ⟨3126964,3447649⟩,
  ⟨3126920,3447611⟩,
  ⟨3126877,3447574⟩,
  ⟨3126834,3447536⟩,
  ⟨3126790,3447498⟩,
  ⟨3126747,3447461⟩,
  ⟨3126703,3447423⟩,
  ⟨3126660,3447385⟩
]

theorem screenA130300Block14304_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14304 screenA130300Boundary14336 screenA130300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14304 screenA130300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13824_13888 : List CellEndpoint := screenA130300Rows13824_13856++screenA130300Rows13856_13888
theorem screenA130300Block13824_13888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13824 screenA130300Boundary13888 screenA130300Rows13824_13888 :=
  screenA130300Block13824_13856.append screenA130300Block13856_13888

def screenA130300Rows13888_13952 : List CellEndpoint := screenA130300Rows13888_13920++screenA130300Rows13920_13952
theorem screenA130300Block13888_13952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13888 screenA130300Boundary13952 screenA130300Rows13888_13952 :=
  screenA130300Block13888_13920.append screenA130300Block13920_13952

def screenA130300Rows13824_13952 : List CellEndpoint := screenA130300Rows13824_13888++screenA130300Rows13888_13952
theorem screenA130300Block13824_13952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13824 screenA130300Boundary13952 screenA130300Rows13824_13952 :=
  screenA130300Block13824_13888.append screenA130300Block13888_13952

def screenA130300Rows13952_14016 : List CellEndpoint := screenA130300Rows13952_13984++screenA130300Rows13984_14016
theorem screenA130300Block13952_14016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13952 screenA130300Boundary14016 screenA130300Rows13952_14016 :=
  screenA130300Block13952_13984.append screenA130300Block13984_14016

def screenA130300Rows14016_14080 : List CellEndpoint := screenA130300Rows14016_14048++screenA130300Rows14048_14080
theorem screenA130300Block14016_14080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14016 screenA130300Boundary14080 screenA130300Rows14016_14080 :=
  screenA130300Block14016_14048.append screenA130300Block14048_14080

def screenA130300Rows13952_14080 : List CellEndpoint := screenA130300Rows13952_14016++screenA130300Rows14016_14080
theorem screenA130300Block13952_14080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13952 screenA130300Boundary14080 screenA130300Rows13952_14080 :=
  screenA130300Block13952_14016.append screenA130300Block14016_14080

def screenA130300Rows13824_14080 : List CellEndpoint := screenA130300Rows13824_13952++screenA130300Rows13952_14080
theorem screenA130300Block13824_14080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13824 screenA130300Boundary14080 screenA130300Rows13824_14080 :=
  screenA130300Block13824_13952.append screenA130300Block13952_14080

def screenA130300Rows14080_14144 : List CellEndpoint := screenA130300Rows14080_14112++screenA130300Rows14112_14144
theorem screenA130300Block14080_14144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14080 screenA130300Boundary14144 screenA130300Rows14080_14144 :=
  screenA130300Block14080_14112.append screenA130300Block14112_14144

def screenA130300Rows14144_14208 : List CellEndpoint := screenA130300Rows14144_14176++screenA130300Rows14176_14208
theorem screenA130300Block14144_14208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14144 screenA130300Boundary14208 screenA130300Rows14144_14208 :=
  screenA130300Block14144_14176.append screenA130300Block14176_14208

def screenA130300Rows14080_14208 : List CellEndpoint := screenA130300Rows14080_14144++screenA130300Rows14144_14208
theorem screenA130300Block14080_14208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14080 screenA130300Boundary14208 screenA130300Rows14080_14208 :=
  screenA130300Block14080_14144.append screenA130300Block14144_14208

def screenA130300Rows14208_14272 : List CellEndpoint := screenA130300Rows14208_14240++screenA130300Rows14240_14272
theorem screenA130300Block14208_14272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14208 screenA130300Boundary14272 screenA130300Rows14208_14272 :=
  screenA130300Block14208_14240.append screenA130300Block14240_14272

def screenA130300Rows14272_14336 : List CellEndpoint := screenA130300Rows14272_14304++screenA130300Rows14304_14336
theorem screenA130300Block14272_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14272 screenA130300Boundary14336 screenA130300Rows14272_14336 :=
  screenA130300Block14272_14304.append screenA130300Block14304_14336

def screenA130300Rows14208_14336 : List CellEndpoint := screenA130300Rows14208_14272++screenA130300Rows14272_14336
theorem screenA130300Block14208_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14208 screenA130300Boundary14336 screenA130300Rows14208_14336 :=
  screenA130300Block14208_14272.append screenA130300Block14272_14336

def screenA130300Rows14080_14336 : List CellEndpoint := screenA130300Rows14080_14208++screenA130300Rows14208_14336
theorem screenA130300Block14080_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14080 screenA130300Boundary14336 screenA130300Rows14080_14336 :=
  screenA130300Block14080_14208.append screenA130300Block14208_14336

def screenA130300Rows13824_14336 : List CellEndpoint := screenA130300Rows13824_14080++screenA130300Rows14080_14336
theorem screenA130300Block13824_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13824 screenA130300Boundary14336 screenA130300Rows13824_14336 :=
  screenA130300Block13824_14080.append screenA130300Block14080_14336

end V8.RealModel.ScreenGrid
