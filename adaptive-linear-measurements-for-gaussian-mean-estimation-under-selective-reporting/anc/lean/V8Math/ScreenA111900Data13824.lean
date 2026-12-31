import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows13824_13856 : List CellEndpoint := [
  ⟨3100403,3422037⟩,
  ⟨3100358,3421998⟩,
  ⟨3100313,3421958⟩,
  ⟨3100268,3421919⟩,
  ⟨3100222,3421880⟩,
  ⟨3100177,3421840⟩,
  ⟨3100132,3421801⟩,
  ⟨3100087,3421762⟩,
  ⟨3100042,3421722⟩,
  ⟨3099997,3421683⟩,
  ⟨3099952,3421644⟩,
  ⟨3099906,3421604⟩,
  ⟨3099861,3421565⟩,
  ⟨3099816,3421526⟩,
  ⟨3099771,3421487⟩,
  ⟨3099726,3421447⟩,
  ⟨3099681,3421408⟩,
  ⟨3099636,3421369⟩,
  ⟨3099590,3421329⟩,
  ⟨3099545,3421290⟩,
  ⟨3099500,3421251⟩,
  ⟨3099455,3421212⟩,
  ⟨3099410,3421172⟩,
  ⟨3099365,3421133⟩,
  ⟨3099320,3421094⟩,
  ⟨3099275,3421054⟩,
  ⟨3099230,3421015⟩,
  ⟨3099184,3420976⟩,
  ⟨3099139,3420937⟩,
  ⟨3099094,3420897⟩,
  ⟨3099049,3420858⟩,
  ⟨3099004,3420819⟩
]

theorem screenA111900Block13824_13856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13824 screenA111900Boundary13856 screenA111900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13824 screenA111900Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13856_13888 : List CellEndpoint := [
  ⟨3098959,3420780⟩,
  ⟨3098914,3420740⟩,
  ⟨3098869,3420701⟩,
  ⟨3098824,3420662⟩,
  ⟨3098779,3420623⟩,
  ⟨3098733,3420583⟩,
  ⟨3098688,3420544⟩,
  ⟨3098643,3420505⟩,
  ⟨3098598,3420466⟩,
  ⟨3098553,3420426⟩,
  ⟨3098508,3420387⟩,
  ⟨3098463,3420348⟩,
  ⟨3098418,3420309⟩,
  ⟨3098373,3420269⟩,
  ⟨3098328,3420230⟩,
  ⟨3098283,3420191⟩,
  ⟨3098238,3420152⟩,
  ⟨3098193,3420113⟩,
  ⟨3098148,3420073⟩,
  ⟨3098103,3420034⟩,
  ⟨3098058,3419995⟩,
  ⟨3098013,3419956⟩,
  ⟨3097967,3419916⟩,
  ⟨3097922,3419877⟩,
  ⟨3097877,3419838⟩,
  ⟨3097832,3419799⟩,
  ⟨3097787,3419760⟩,
  ⟨3097742,3419720⟩,
  ⟨3097697,3419681⟩,
  ⟨3097652,3419642⟩,
  ⟨3097607,3419603⟩,
  ⟨3097562,3419564⟩
]

theorem screenA111900Block13856_13888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13856 screenA111900Boundary13888 screenA111900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13856 screenA111900Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13888_13920 : List CellEndpoint := [
  ⟨3097517,3419525⟩,
  ⟨3097472,3419485⟩,
  ⟨3097427,3419446⟩,
  ⟨3097382,3419407⟩,
  ⟨3097337,3419368⟩,
  ⟨3097292,3419329⟩,
  ⟨3097247,3419289⟩,
  ⟨3097202,3419250⟩,
  ⟨3097157,3419211⟩,
  ⟨3097112,3419172⟩,
  ⟨3097067,3419133⟩,
  ⟨3097022,3419094⟩,
  ⟨3096977,3419055⟩,
  ⟨3096932,3419015⟩,
  ⟨3096887,3418976⟩,
  ⟨3096842,3418937⟩,
  ⟨3096797,3418898⟩,
  ⟨3096752,3418859⟩,
  ⟨3096707,3418820⟩,
  ⟨3096662,3418781⟩,
  ⟨3096617,3418741⟩,
  ⟨3096573,3418702⟩,
  ⟨3096528,3418663⟩,
  ⟨3096483,3418624⟩,
  ⟨3096438,3418585⟩,
  ⟨3096393,3418546⟩,
  ⟨3096348,3418507⟩,
  ⟨3096303,3418468⟩,
  ⟨3096258,3418428⟩,
  ⟨3096213,3418389⟩,
  ⟨3096168,3418350⟩,
  ⟨3096123,3418311⟩
]

theorem screenA111900Block13888_13920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13888 screenA111900Boundary13920 screenA111900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13888 screenA111900Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13920_13952 : List CellEndpoint := [
  ⟨3096078,3418272⟩,
  ⟨3096033,3418233⟩,
  ⟨3095988,3418194⟩,
  ⟨3095943,3418155⟩,
  ⟨3095898,3418116⟩,
  ⟨3095853,3418077⟩,
  ⟨3095808,3418037⟩,
  ⟨3095764,3417998⟩,
  ⟨3095719,3417959⟩,
  ⟨3095674,3417920⟩,
  ⟨3095629,3417881⟩,
  ⟨3095584,3417842⟩,
  ⟨3095539,3417803⟩,
  ⟨3095494,3417764⟩,
  ⟨3095449,3417725⟩,
  ⟨3095404,3417686⟩,
  ⟨3095359,3417647⟩,
  ⟨3095314,3417608⟩,
  ⟨3095270,3417569⟩,
  ⟨3095225,3417530⟩,
  ⟨3095180,3417490⟩,
  ⟨3095135,3417451⟩,
  ⟨3095090,3417412⟩,
  ⟨3095045,3417373⟩,
  ⟨3095000,3417334⟩,
  ⟨3094955,3417295⟩,
  ⟨3094910,3417256⟩,
  ⟨3094865,3417217⟩,
  ⟨3094821,3417178⟩,
  ⟨3094776,3417139⟩,
  ⟨3094731,3417100⟩,
  ⟨3094686,3417061⟩
]

theorem screenA111900Block13920_13952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13920 screenA111900Boundary13952 screenA111900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13920 screenA111900Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13952_13984 : List CellEndpoint := [
  ⟨3094641,3417022⟩,
  ⟨3094596,3416983⟩,
  ⟨3094551,3416944⟩,
  ⟨3094506,3416905⟩,
  ⟨3094462,3416866⟩,
  ⟨3094417,3416827⟩,
  ⟨3094372,3416788⟩,
  ⟨3094327,3416749⟩,
  ⟨3094282,3416710⟩,
  ⟨3094237,3416671⟩,
  ⟨3094192,3416632⟩,
  ⟨3094148,3416593⟩,
  ⟨3094103,3416554⟩,
  ⟨3094058,3416515⟩,
  ⟨3094013,3416476⟩,
  ⟨3093968,3416437⟩,
  ⟨3093923,3416398⟩,
  ⟨3093879,3416359⟩,
  ⟨3093834,3416320⟩,
  ⟨3093789,3416281⟩,
  ⟨3093744,3416242⟩,
  ⟨3093699,3416203⟩,
  ⟨3093654,3416164⟩,
  ⟨3093610,3416125⟩,
  ⟨3093565,3416086⟩,
  ⟨3093520,3416047⟩,
  ⟨3093475,3416008⟩,
  ⟨3093430,3415969⟩,
  ⟨3093386,3415930⟩,
  ⟨3093341,3415891⟩,
  ⟨3093296,3415852⟩,
  ⟨3093251,3415813⟩
]

theorem screenA111900Block13952_13984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13952 screenA111900Boundary13984 screenA111900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13952 screenA111900Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13984_14016 : List CellEndpoint := [
  ⟨3093206,3415774⟩,
  ⟨3093162,3415735⟩,
  ⟨3093117,3415696⟩,
  ⟨3093072,3415658⟩,
  ⟨3093027,3415619⟩,
  ⟨3092982,3415580⟩,
  ⟨3092938,3415541⟩,
  ⟨3092893,3415502⟩,
  ⟨3092848,3415463⟩,
  ⟨3092803,3415424⟩,
  ⟨3092759,3415385⟩,
  ⟨3092714,3415346⟩,
  ⟨3092669,3415307⟩,
  ⟨3092624,3415268⟩,
  ⟨3092579,3415229⟩,
  ⟨3092535,3415190⟩,
  ⟨3092490,3415152⟩,
  ⟨3092445,3415113⟩,
  ⟨3092400,3415074⟩,
  ⟨3092356,3415035⟩,
  ⟨3092311,3414996⟩,
  ⟨3092266,3414957⟩,
  ⟨3092221,3414918⟩,
  ⟨3092177,3414879⟩,
  ⟨3092132,3414840⟩,
  ⟨3092087,3414801⟩,
  ⟨3092043,3414763⟩,
  ⟨3091998,3414724⟩,
  ⟨3091953,3414685⟩,
  ⟨3091908,3414646⟩,
  ⟨3091864,3414607⟩,
  ⟨3091819,3414568⟩
]

theorem screenA111900Block13984_14016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13984 screenA111900Boundary14016 screenA111900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13984 screenA111900Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14016_14048 : List CellEndpoint := [
  ⟨3091774,3414529⟩,
  ⟨3091729,3414490⟩,
  ⟨3091685,3414452⟩,
  ⟨3091640,3414413⟩,
  ⟨3091595,3414374⟩,
  ⟨3091551,3414335⟩,
  ⟨3091506,3414296⟩,
  ⟨3091461,3414257⟩,
  ⟨3091416,3414218⟩,
  ⟨3091372,3414180⟩,
  ⟨3091327,3414141⟩,
  ⟨3091282,3414102⟩,
  ⟨3091238,3414063⟩,
  ⟨3091193,3414024⟩,
  ⟨3091148,3413985⟩,
  ⟨3091104,3413946⟩,
  ⟨3091059,3413908⟩,
  ⟨3091014,3413869⟩,
  ⟨3090970,3413830⟩,
  ⟨3090925,3413791⟩,
  ⟨3090880,3413752⟩,
  ⟨3090836,3413713⟩,
  ⟨3090791,3413675⟩,
  ⟨3090746,3413636⟩,
  ⟨3090702,3413597⟩,
  ⟨3090657,3413558⟩,
  ⟨3090612,3413519⟩,
  ⟨3090568,3413481⟩,
  ⟨3090523,3413442⟩,
  ⟨3090478,3413403⟩,
  ⟨3090434,3413364⟩,
  ⟨3090389,3413325⟩
]

theorem screenA111900Block14016_14048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14016 screenA111900Boundary14048 screenA111900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14016 screenA111900Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14048_14080 : List CellEndpoint := [
  ⟨3090344,3413287⟩,
  ⟨3090300,3413248⟩,
  ⟨3090255,3413209⟩,
  ⟨3090210,3413170⟩,
  ⟨3090166,3413131⟩,
  ⟨3090121,3413093⟩,
  ⟨3090076,3413054⟩,
  ⟨3090032,3413015⟩,
  ⟨3089987,3412976⟩,
  ⟨3089943,3412938⟩,
  ⟨3089898,3412899⟩,
  ⟨3089853,3412860⟩,
  ⟨3089809,3412821⟩,
  ⟨3089764,3412782⟩,
  ⟨3089719,3412744⟩,
  ⟨3089675,3412705⟩,
  ⟨3089630,3412666⟩,
  ⟨3089586,3412627⟩,
  ⟨3089541,3412589⟩,
  ⟨3089496,3412550⟩,
  ⟨3089452,3412511⟩,
  ⟨3089407,3412472⟩,
  ⟨3089363,3412434⟩,
  ⟨3089318,3412395⟩,
  ⟨3089273,3412356⟩,
  ⟨3089229,3412317⟩,
  ⟨3089184,3412279⟩,
  ⟨3089140,3412240⟩,
  ⟨3089095,3412201⟩,
  ⟨3089051,3412162⟩,
  ⟨3089006,3412124⟩,
  ⟨3088961,3412085⟩
]

theorem screenA111900Block14048_14080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14048 screenA111900Boundary14080 screenA111900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14048 screenA111900Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14080_14112 : List CellEndpoint := [
  ⟨3088917,3412046⟩,
  ⟨3088872,3412008⟩,
  ⟨3088828,3411969⟩,
  ⟨3088783,3411930⟩,
  ⟨3088739,3411891⟩,
  ⟨3088694,3411853⟩,
  ⟨3088649,3411814⟩,
  ⟨3088605,3411775⟩,
  ⟨3088560,3411737⟩,
  ⟨3088516,3411698⟩,
  ⟨3088471,3411659⟩,
  ⟨3088427,3411621⟩,
  ⟨3088382,3411582⟩,
  ⟨3088338,3411543⟩,
  ⟨3088293,3411504⟩,
  ⟨3088248,3411466⟩,
  ⟨3088204,3411427⟩,
  ⟨3088159,3411388⟩,
  ⟨3088115,3411350⟩,
  ⟨3088070,3411311⟩,
  ⟨3088026,3411272⟩,
  ⟨3087981,3411234⟩,
  ⟨3087937,3411195⟩,
  ⟨3087892,3411156⟩,
  ⟨3087848,3411118⟩,
  ⟨3087803,3411079⟩,
  ⟨3087759,3411040⟩,
  ⟨3087714,3411002⟩,
  ⟨3087670,3410963⟩,
  ⟨3087625,3410924⟩,
  ⟨3087581,3410886⟩,
  ⟨3087536,3410847⟩
]

theorem screenA111900Block14080_14112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14080 screenA111900Boundary14112 screenA111900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14080 screenA111900Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14112_14144 : List CellEndpoint := [
  ⟨3087492,3410808⟩,
  ⟨3087447,3410770⟩,
  ⟨3087403,3410731⟩,
  ⟨3087358,3410693⟩,
  ⟨3087314,3410654⟩,
  ⟨3087269,3410615⟩,
  ⟨3087225,3410577⟩,
  ⟨3087180,3410538⟩,
  ⟨3087136,3410499⟩,
  ⟨3087091,3410461⟩,
  ⟨3087047,3410422⟩,
  ⟨3087002,3410384⟩,
  ⟨3086958,3410345⟩,
  ⟨3086913,3410306⟩,
  ⟨3086869,3410268⟩,
  ⟨3086824,3410229⟩,
  ⟨3086780,3410190⟩,
  ⟨3086735,3410152⟩,
  ⟨3086691,3410113⟩,
  ⟨3086646,3410075⟩,
  ⟨3086602,3410036⟩,
  ⟨3086557,3409997⟩,
  ⟨3086513,3409959⟩,
  ⟨3086469,3409920⟩,
  ⟨3086424,3409882⟩,
  ⟨3086380,3409843⟩,
  ⟨3086335,3409805⟩,
  ⟨3086291,3409766⟩,
  ⟨3086246,3409727⟩,
  ⟨3086202,3409689⟩,
  ⟨3086157,3409650⟩,
  ⟨3086113,3409612⟩
]

theorem screenA111900Block14112_14144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14112 screenA111900Boundary14144 screenA111900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14112 screenA111900Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14144_14176 : List CellEndpoint := [
  ⟨3086069,3409573⟩,
  ⟨3086024,3409535⟩,
  ⟨3085980,3409496⟩,
  ⟨3085935,3409457⟩,
  ⟨3085891,3409419⟩,
  ⟨3085846,3409380⟩,
  ⟨3085802,3409342⟩,
  ⟨3085758,3409303⟩,
  ⟨3085713,3409265⟩,
  ⟨3085669,3409226⟩,
  ⟨3085624,3409188⟩,
  ⟨3085580,3409149⟩,
  ⟨3085535,3409110⟩,
  ⟨3085491,3409072⟩,
  ⟨3085447,3409033⟩,
  ⟨3085402,3408995⟩,
  ⟨3085358,3408956⟩,
  ⟨3085314,3408918⟩,
  ⟨3085269,3408879⟩,
  ⟨3085225,3408841⟩,
  ⟨3085180,3408802⟩,
  ⟨3085136,3408764⟩,
  ⟨3085092,3408725⟩,
  ⟨3085047,3408687⟩,
  ⟨3085003,3408648⟩,
  ⟨3084958,3408610⟩,
  ⟨3084914,3408571⟩,
  ⟨3084870,3408533⟩,
  ⟨3084825,3408494⟩,
  ⟨3084781,3408456⟩,
  ⟨3084737,3408417⟩,
  ⟨3084692,3408379⟩
]

theorem screenA111900Block14144_14176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14144 screenA111900Boundary14176 screenA111900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14144 screenA111900Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14176_14208 : List CellEndpoint := [
  ⟨3084648,3408340⟩,
  ⟨3084604,3408302⟩,
  ⟨3084559,3408263⟩,
  ⟨3084515,3408225⟩,
  ⟨3084470,3408186⟩,
  ⟨3084426,3408148⟩,
  ⟨3084382,3408109⟩,
  ⟨3084337,3408071⟩,
  ⟨3084293,3408032⟩,
  ⟨3084249,3407994⟩,
  ⟨3084204,3407955⟩,
  ⟨3084160,3407917⟩,
  ⟨3084116,3407878⟩,
  ⟨3084071,3407840⟩,
  ⟨3084027,3407801⟩,
  ⟨3083983,3407763⟩,
  ⟨3083938,3407724⟩,
  ⟨3083894,3407686⟩,
  ⟨3083850,3407648⟩,
  ⟨3083806,3407609⟩,
  ⟨3083761,3407571⟩,
  ⟨3083717,3407532⟩,
  ⟨3083673,3407494⟩,
  ⟨3083628,3407455⟩,
  ⟨3083584,3407417⟩,
  ⟨3083540,3407378⟩,
  ⟨3083495,3407340⟩,
  ⟨3083451,3407302⟩,
  ⟨3083407,3407263⟩,
  ⟨3083362,3407225⟩,
  ⟨3083318,3407186⟩,
  ⟨3083274,3407148⟩
]

theorem screenA111900Block14176_14208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14176 screenA111900Boundary14208 screenA111900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14176 screenA111900Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14208_14240 : List CellEndpoint := [
  ⟨3083230,3407109⟩,
  ⟨3083185,3407071⟩,
  ⟨3083141,3407033⟩,
  ⟨3083097,3406994⟩,
  ⟨3083052,3406956⟩,
  ⟨3083008,3406917⟩,
  ⟨3082964,3406879⟩,
  ⟨3082920,3406841⟩,
  ⟨3082875,3406802⟩,
  ⟨3082831,3406764⟩,
  ⟨3082787,3406725⟩,
  ⟨3082743,3406687⟩,
  ⟨3082698,3406649⟩,
  ⟨3082654,3406610⟩,
  ⟨3082610,3406572⟩,
  ⟨3082565,3406533⟩,
  ⟨3082521,3406495⟩,
  ⟨3082477,3406457⟩,
  ⟨3082433,3406418⟩,
  ⟨3082388,3406380⟩,
  ⟨3082344,3406342⟩,
  ⟨3082300,3406303⟩,
  ⟨3082256,3406265⟩,
  ⟨3082212,3406226⟩,
  ⟨3082167,3406188⟩,
  ⟨3082123,3406150⟩,
  ⟨3082079,3406111⟩,
  ⟨3082035,3406073⟩,
  ⟨3081990,3406035⟩,
  ⟨3081946,3405996⟩,
  ⟨3081902,3405958⟩,
  ⟨3081858,3405920⟩
]

theorem screenA111900Block14208_14240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14208 screenA111900Boundary14240 screenA111900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14208 screenA111900Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14240_14272 : List CellEndpoint := [
  ⟨3081814,3405881⟩,
  ⟨3081769,3405843⟩,
  ⟨3081725,3405805⟩,
  ⟨3081681,3405766⟩,
  ⟨3081637,3405728⟩,
  ⟨3081592,3405690⟩,
  ⟨3081548,3405651⟩,
  ⟨3081504,3405613⟩,
  ⟨3081460,3405575⟩,
  ⟨3081416,3405536⟩,
  ⟨3081371,3405498⟩,
  ⟨3081327,3405460⟩,
  ⟨3081283,3405421⟩,
  ⟨3081239,3405383⟩,
  ⟨3081195,3405345⟩,
  ⟨3081151,3405306⟩,
  ⟨3081106,3405268⟩,
  ⟨3081062,3405230⟩,
  ⟨3081018,3405191⟩,
  ⟨3080974,3405153⟩,
  ⟨3080930,3405115⟩,
  ⟨3080885,3405076⟩,
  ⟨3080841,3405038⟩,
  ⟨3080797,3405000⟩,
  ⟨3080753,3404962⟩,
  ⟨3080709,3404923⟩,
  ⟨3080665,3404885⟩,
  ⟨3080621,3404847⟩,
  ⟨3080576,3404808⟩,
  ⟨3080532,3404770⟩,
  ⟨3080488,3404732⟩,
  ⟨3080444,3404694⟩
]

theorem screenA111900Block14240_14272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14240 screenA111900Boundary14272 screenA111900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14240 screenA111900Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14272_14304 : List CellEndpoint := [
  ⟨3080400,3404655⟩,
  ⟨3080356,3404617⟩,
  ⟨3080311,3404579⟩,
  ⟨3080267,3404541⟩,
  ⟨3080223,3404502⟩,
  ⟨3080179,3404464⟩,
  ⟨3080135,3404426⟩,
  ⟨3080091,3404387⟩,
  ⟨3080047,3404349⟩,
  ⟨3080003,3404311⟩,
  ⟨3079958,3404273⟩,
  ⟨3079914,3404234⟩,
  ⟨3079870,3404196⟩,
  ⟨3079826,3404158⟩,
  ⟨3079782,3404120⟩,
  ⟨3079738,3404082⟩,
  ⟨3079694,3404043⟩,
  ⟨3079650,3404005⟩,
  ⟨3079605,3403967⟩,
  ⟨3079561,3403929⟩,
  ⟨3079517,3403890⟩,
  ⟨3079473,3403852⟩,
  ⟨3079429,3403814⟩,
  ⟨3079385,3403776⟩,
  ⟨3079341,3403737⟩,
  ⟨3079297,3403699⟩,
  ⟨3079253,3403661⟩,
  ⟨3079209,3403623⟩,
  ⟨3079164,3403585⟩,
  ⟨3079120,3403546⟩,
  ⟨3079076,3403508⟩,
  ⟨3079032,3403470⟩
]

theorem screenA111900Block14272_14304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14272 screenA111900Boundary14304 screenA111900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14272 screenA111900Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14304_14336 : List CellEndpoint := [
  ⟨3078988,3403432⟩,
  ⟨3078944,3403394⟩,
  ⟨3078900,3403355⟩,
  ⟨3078856,3403317⟩,
  ⟨3078812,3403279⟩,
  ⟨3078768,3403241⟩,
  ⟨3078724,3403203⟩,
  ⟨3078680,3403164⟩,
  ⟨3078636,3403126⟩,
  ⟨3078592,3403088⟩,
  ⟨3078548,3403050⟩,
  ⟨3078503,3403012⟩,
  ⟨3078459,3402974⟩,
  ⟨3078415,3402935⟩,
  ⟨3078371,3402897⟩,
  ⟨3078327,3402859⟩,
  ⟨3078283,3402821⟩,
  ⟨3078239,3402783⟩,
  ⟨3078195,3402745⟩,
  ⟨3078151,3402706⟩,
  ⟨3078107,3402668⟩,
  ⟨3078063,3402630⟩,
  ⟨3078019,3402592⟩,
  ⟨3077975,3402554⟩,
  ⟨3077931,3402516⟩,
  ⟨3077887,3402478⟩,
  ⟨3077843,3402439⟩,
  ⟨3077799,3402401⟩,
  ⟨3077755,3402363⟩,
  ⟨3077711,3402325⟩,
  ⟨3077667,3402287⟩,
  ⟨3077623,3402249⟩
]

theorem screenA111900Block14304_14336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14304 screenA111900Boundary14336 screenA111900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14304 screenA111900Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13824_13888 : List CellEndpoint := screenA111900Rows13824_13856++screenA111900Rows13856_13888
theorem screenA111900Block13824_13888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13824 screenA111900Boundary13888 screenA111900Rows13824_13888 :=
  screenA111900Block13824_13856.append screenA111900Block13856_13888

def screenA111900Rows13888_13952 : List CellEndpoint := screenA111900Rows13888_13920++screenA111900Rows13920_13952
theorem screenA111900Block13888_13952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13888 screenA111900Boundary13952 screenA111900Rows13888_13952 :=
  screenA111900Block13888_13920.append screenA111900Block13920_13952

def screenA111900Rows13824_13952 : List CellEndpoint := screenA111900Rows13824_13888++screenA111900Rows13888_13952
theorem screenA111900Block13824_13952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13824 screenA111900Boundary13952 screenA111900Rows13824_13952 :=
  screenA111900Block13824_13888.append screenA111900Block13888_13952

def screenA111900Rows13952_14016 : List CellEndpoint := screenA111900Rows13952_13984++screenA111900Rows13984_14016
theorem screenA111900Block13952_14016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13952 screenA111900Boundary14016 screenA111900Rows13952_14016 :=
  screenA111900Block13952_13984.append screenA111900Block13984_14016

def screenA111900Rows14016_14080 : List CellEndpoint := screenA111900Rows14016_14048++screenA111900Rows14048_14080
theorem screenA111900Block14016_14080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14016 screenA111900Boundary14080 screenA111900Rows14016_14080 :=
  screenA111900Block14016_14048.append screenA111900Block14048_14080

def screenA111900Rows13952_14080 : List CellEndpoint := screenA111900Rows13952_14016++screenA111900Rows14016_14080
theorem screenA111900Block13952_14080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13952 screenA111900Boundary14080 screenA111900Rows13952_14080 :=
  screenA111900Block13952_14016.append screenA111900Block14016_14080

def screenA111900Rows13824_14080 : List CellEndpoint := screenA111900Rows13824_13952++screenA111900Rows13952_14080
theorem screenA111900Block13824_14080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13824 screenA111900Boundary14080 screenA111900Rows13824_14080 :=
  screenA111900Block13824_13952.append screenA111900Block13952_14080

def screenA111900Rows14080_14144 : List CellEndpoint := screenA111900Rows14080_14112++screenA111900Rows14112_14144
theorem screenA111900Block14080_14144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14080 screenA111900Boundary14144 screenA111900Rows14080_14144 :=
  screenA111900Block14080_14112.append screenA111900Block14112_14144

def screenA111900Rows14144_14208 : List CellEndpoint := screenA111900Rows14144_14176++screenA111900Rows14176_14208
theorem screenA111900Block14144_14208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14144 screenA111900Boundary14208 screenA111900Rows14144_14208 :=
  screenA111900Block14144_14176.append screenA111900Block14176_14208

def screenA111900Rows14080_14208 : List CellEndpoint := screenA111900Rows14080_14144++screenA111900Rows14144_14208
theorem screenA111900Block14080_14208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14080 screenA111900Boundary14208 screenA111900Rows14080_14208 :=
  screenA111900Block14080_14144.append screenA111900Block14144_14208

def screenA111900Rows14208_14272 : List CellEndpoint := screenA111900Rows14208_14240++screenA111900Rows14240_14272
theorem screenA111900Block14208_14272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14208 screenA111900Boundary14272 screenA111900Rows14208_14272 :=
  screenA111900Block14208_14240.append screenA111900Block14240_14272

def screenA111900Rows14272_14336 : List CellEndpoint := screenA111900Rows14272_14304++screenA111900Rows14304_14336
theorem screenA111900Block14272_14336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14272 screenA111900Boundary14336 screenA111900Rows14272_14336 :=
  screenA111900Block14272_14304.append screenA111900Block14304_14336

def screenA111900Rows14208_14336 : List CellEndpoint := screenA111900Rows14208_14272++screenA111900Rows14272_14336
theorem screenA111900Block14208_14336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14208 screenA111900Boundary14336 screenA111900Rows14208_14336 :=
  screenA111900Block14208_14272.append screenA111900Block14272_14336

def screenA111900Rows14080_14336 : List CellEndpoint := screenA111900Rows14080_14208++screenA111900Rows14208_14336
theorem screenA111900Block14080_14336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14080 screenA111900Boundary14336 screenA111900Rows14080_14336 :=
  screenA111900Block14080_14208.append screenA111900Block14208_14336

def screenA111900Rows13824_14336 : List CellEndpoint := screenA111900Rows13824_14080++screenA111900Rows14080_14336
theorem screenA111900Block13824_14336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13824 screenA111900Boundary14336 screenA111900Rows13824_14336 :=
  screenA111900Block13824_14080.append screenA111900Block14080_14336

end V8.RealModel.ScreenGrid
