import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows15360_15392 : List CellEndpoint := [
  ⟨3009319,3343555⟩,
  ⟨3009277,3343519⟩,
  ⟨3009234,3343483⟩,
  ⟨3009192,3343446⟩,
  ⟨3009150,3343410⟩,
  ⟨3009107,3343374⟩,
  ⟨3009065,3343338⟩,
  ⟨3009023,3343302⟩,
  ⟨3008980,3343266⟩,
  ⟨3008938,3343230⟩,
  ⟨3008895,3343194⟩,
  ⟨3008853,3343158⟩,
  ⟨3008811,3343121⟩,
  ⟨3008768,3343085⟩,
  ⟨3008726,3343049⟩,
  ⟨3008684,3343013⟩,
  ⟨3008641,3342977⟩,
  ⟨3008599,3342941⟩,
  ⟨3008556,3342905⟩,
  ⟨3008514,3342869⟩,
  ⟨3008472,3342833⟩,
  ⟨3008429,3342797⟩,
  ⟨3008387,3342760⟩,
  ⟨3008345,3342724⟩,
  ⟨3008302,3342688⟩,
  ⟨3008260,3342652⟩,
  ⟨3008218,3342616⟩,
  ⟨3008175,3342580⟩,
  ⟨3008133,3342544⟩,
  ⟨3008091,3342508⟩,
  ⟨3008048,3342472⟩,
  ⟨3008006,3342436⟩
]

theorem screenA104000Block15360_15392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary15392 screenA104000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15360 screenA104000Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15392_15424 : List CellEndpoint := [
  ⟨3007964,3342400⟩,
  ⟨3007921,3342364⟩,
  ⟨3007879,3342328⟩,
  ⟨3007837,3342292⟩,
  ⟨3007794,3342256⟩,
  ⟨3007752,3342219⟩,
  ⟨3007710,3342183⟩,
  ⟨3007667,3342147⟩,
  ⟨3007625,3342111⟩,
  ⟨3007583,3342075⟩,
  ⟨3007540,3342039⟩,
  ⟨3007498,3342003⟩,
  ⟨3007456,3341967⟩,
  ⟨3007413,3341931⟩,
  ⟨3007371,3341895⟩,
  ⟨3007329,3341859⟩,
  ⟨3007286,3341823⟩,
  ⟨3007244,3341787⟩,
  ⟨3007202,3341751⟩,
  ⟨3007160,3341715⟩,
  ⟨3007117,3341679⟩,
  ⟨3007075,3341643⟩,
  ⟨3007033,3341607⟩,
  ⟨3006990,3341571⟩,
  ⟨3006948,3341535⟩,
  ⟨3006906,3341499⟩,
  ⟨3006864,3341463⟩,
  ⟨3006821,3341427⟩,
  ⟨3006779,3341391⟩,
  ⟨3006737,3341355⟩,
  ⟨3006694,3341319⟩,
  ⟨3006652,3341283⟩
]

theorem screenA104000Block15392_15424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15392 screenA104000Boundary15424 screenA104000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15392 screenA104000Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15424_15456 : List CellEndpoint := [
  ⟨3006610,3341247⟩,
  ⟨3006568,3341211⟩,
  ⟨3006525,3341175⟩,
  ⟨3006483,3341139⟩,
  ⟨3006441,3341103⟩,
  ⟨3006399,3341067⟩,
  ⟨3006356,3341031⟩,
  ⟨3006314,3340995⟩,
  ⟨3006272,3340959⟩,
  ⟨3006230,3340923⟩,
  ⟨3006187,3340887⟩,
  ⟨3006145,3340851⟩,
  ⟨3006103,3340815⟩,
  ⟨3006061,3340779⟩,
  ⟨3006018,3340743⟩,
  ⟨3005976,3340707⟩,
  ⟨3005934,3340671⟩,
  ⟨3005892,3340635⟩,
  ⟨3005849,3340599⟩,
  ⟨3005807,3340563⟩,
  ⟨3005765,3340527⟩,
  ⟨3005723,3340491⟩,
  ⟨3005680,3340455⟩,
  ⟨3005638,3340419⟩,
  ⟨3005596,3340383⟩,
  ⟨3005554,3340347⟩,
  ⟨3005512,3340311⟩,
  ⟨3005469,3340276⟩,
  ⟨3005427,3340240⟩,
  ⟨3005385,3340204⟩,
  ⟨3005343,3340168⟩,
  ⟨3005300,3340132⟩
]

theorem screenA104000Block15424_15456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15424 screenA104000Boundary15456 screenA104000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15424 screenA104000Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15456_15488 : List CellEndpoint := [
  ⟨3005258,3340096⟩,
  ⟨3005216,3340060⟩,
  ⟨3005174,3340024⟩,
  ⟨3005132,3339988⟩,
  ⟨3005089,3339952⟩,
  ⟨3005047,3339916⟩,
  ⟨3005005,3339880⟩,
  ⟨3004963,3339844⟩,
  ⟨3004921,3339808⟩,
  ⟨3004878,3339772⟩,
  ⟨3004836,3339737⟩,
  ⟨3004794,3339701⟩,
  ⟨3004752,3339665⟩,
  ⟨3004710,3339629⟩,
  ⟨3004667,3339593⟩,
  ⟨3004625,3339557⟩,
  ⟨3004583,3339521⟩,
  ⟨3004541,3339485⟩,
  ⟨3004499,3339449⟩,
  ⟨3004456,3339413⟩,
  ⟨3004414,3339377⟩,
  ⟨3004372,3339342⟩,
  ⟨3004330,3339306⟩,
  ⟨3004288,3339270⟩,
  ⟨3004246,3339234⟩,
  ⟨3004203,3339198⟩,
  ⟨3004161,3339162⟩,
  ⟨3004119,3339126⟩,
  ⟨3004077,3339090⟩,
  ⟨3004035,3339055⟩,
  ⟨3003993,3339019⟩,
  ⟨3003950,3338983⟩
]

theorem screenA104000Block15456_15488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15456 screenA104000Boundary15488 screenA104000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15456 screenA104000Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15488_15520 : List CellEndpoint := [
  ⟨3003908,3338947⟩,
  ⟨3003866,3338911⟩,
  ⟨3003824,3338875⟩,
  ⟨3003782,3338839⟩,
  ⟨3003740,3338803⟩,
  ⟨3003697,3338768⟩,
  ⟨3003655,3338732⟩,
  ⟨3003613,3338696⟩,
  ⟨3003571,3338660⟩,
  ⟨3003529,3338624⟩,
  ⟨3003487,3338588⟩,
  ⟨3003445,3338552⟩,
  ⟨3003403,3338517⟩,
  ⟨3003360,3338481⟩,
  ⟨3003318,3338445⟩,
  ⟨3003276,3338409⟩,
  ⟨3003234,3338373⟩,
  ⟨3003192,3338337⟩,
  ⟨3003150,3338302⟩,
  ⟨3003108,3338266⟩,
  ⟨3003066,3338230⟩,
  ⟨3003023,3338194⟩,
  ⟨3002981,3338158⟩,
  ⟨3002939,3338122⟩,
  ⟨3002897,3338087⟩,
  ⟨3002855,3338051⟩,
  ⟨3002813,3338015⟩,
  ⟨3002771,3337979⟩,
  ⟨3002729,3337943⟩,
  ⟨3002687,3337907⟩,
  ⟨3002644,3337872⟩,
  ⟨3002602,3337836⟩
]

theorem screenA104000Block15488_15520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15488 screenA104000Boundary15520 screenA104000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15488 screenA104000Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15520_15552 : List CellEndpoint := [
  ⟨3002560,3337800⟩,
  ⟨3002518,3337764⟩,
  ⟨3002476,3337728⟩,
  ⟨3002434,3337693⟩,
  ⟨3002392,3337657⟩,
  ⟨3002350,3337621⟩,
  ⟨3002308,3337585⟩,
  ⟨3002266,3337549⟩,
  ⟨3002224,3337514⟩,
  ⟨3002181,3337478⟩,
  ⟨3002139,3337442⟩,
  ⟨3002097,3337406⟩,
  ⟨3002055,3337370⟩,
  ⟨3002013,3337335⟩,
  ⟨3001971,3337299⟩,
  ⟨3001929,3337263⟩,
  ⟨3001887,3337227⟩,
  ⟨3001845,3337192⟩,
  ⟨3001803,3337156⟩,
  ⟨3001761,3337120⟩,
  ⟨3001719,3337084⟩,
  ⟨3001677,3337048⟩,
  ⟨3001635,3337013⟩,
  ⟨3001593,3336977⟩,
  ⟨3001551,3336941⟩,
  ⟨3001509,3336905⟩,
  ⟨3001466,3336870⟩,
  ⟨3001424,3336834⟩,
  ⟨3001382,3336798⟩,
  ⟨3001340,3336762⟩,
  ⟨3001298,3336727⟩,
  ⟨3001256,3336691⟩
]

theorem screenA104000Block15520_15552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15520 screenA104000Boundary15552 screenA104000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15520 screenA104000Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15552_15584 : List CellEndpoint := [
  ⟨3001214,3336655⟩,
  ⟨3001172,3336619⟩,
  ⟨3001130,3336584⟩,
  ⟨3001088,3336548⟩,
  ⟨3001046,3336512⟩,
  ⟨3001004,3336476⟩,
  ⟨3000962,3336441⟩,
  ⟨3000920,3336405⟩,
  ⟨3000878,3336369⟩,
  ⟨3000836,3336334⟩,
  ⟨3000794,3336298⟩,
  ⟨3000752,3336262⟩,
  ⟨3000710,3336226⟩,
  ⟨3000668,3336191⟩,
  ⟨3000626,3336155⟩,
  ⟨3000584,3336119⟩,
  ⟨3000542,3336083⟩,
  ⟨3000500,3336048⟩,
  ⟨3000458,3336012⟩,
  ⟨3000416,3335976⟩,
  ⟨3000374,3335941⟩,
  ⟨3000332,3335905⟩,
  ⟨3000290,3335869⟩,
  ⟨3000248,3335834⟩,
  ⟨3000206,3335798⟩,
  ⟨3000164,3335762⟩,
  ⟨3000122,3335726⟩,
  ⟨3000080,3335691⟩,
  ⟨3000038,3335655⟩,
  ⟨2999996,3335619⟩,
  ⟨2999954,3335584⟩,
  ⟨2999912,3335548⟩
]

theorem screenA104000Block15552_15584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15552 screenA104000Boundary15584 screenA104000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15552 screenA104000Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15584_15616 : List CellEndpoint := [
  ⟨2999870,3335512⟩,
  ⟨2999828,3335477⟩,
  ⟨2999786,3335441⟩,
  ⟨2999744,3335405⟩,
  ⟨2999702,3335370⟩,
  ⟨2999660,3335334⟩,
  ⟨2999618,3335298⟩,
  ⟨2999576,3335263⟩,
  ⟨2999534,3335227⟩,
  ⟨2999492,3335191⟩,
  ⟨2999450,3335156⟩,
  ⟨2999409,3335120⟩,
  ⟨2999367,3335084⟩,
  ⟨2999325,3335049⟩,
  ⟨2999283,3335013⟩,
  ⟨2999241,3334977⟩,
  ⟨2999199,3334942⟩,
  ⟨2999157,3334906⟩,
  ⟨2999115,3334870⟩,
  ⟨2999073,3334835⟩,
  ⟨2999031,3334799⟩,
  ⟨2998989,3334763⟩,
  ⟨2998947,3334728⟩,
  ⟨2998905,3334692⟩,
  ⟨2998863,3334656⟩,
  ⟨2998821,3334621⟩,
  ⟨2998779,3334585⟩,
  ⟨2998738,3334550⟩,
  ⟨2998696,3334514⟩,
  ⟨2998654,3334478⟩,
  ⟨2998612,3334443⟩,
  ⟨2998570,3334407⟩
]

theorem screenA104000Block15584_15616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15584 screenA104000Boundary15616 screenA104000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15584 screenA104000Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15616_15648 : List CellEndpoint := [
  ⟨2998528,3334371⟩,
  ⟨2998486,3334336⟩,
  ⟨2998444,3334300⟩,
  ⟨2998402,3334265⟩,
  ⟨2998360,3334229⟩,
  ⟨2998318,3334193⟩,
  ⟨2998277,3334158⟩,
  ⟨2998235,3334122⟩,
  ⟨2998193,3334087⟩,
  ⟨2998151,3334051⟩,
  ⟨2998109,3334015⟩,
  ⟨2998067,3333980⟩,
  ⟨2998025,3333944⟩,
  ⟨2997983,3333909⟩,
  ⟨2997941,3333873⟩,
  ⟨2997899,3333837⟩,
  ⟨2997858,3333802⟩,
  ⟨2997816,3333766⟩,
  ⟨2997774,3333731⟩,
  ⟨2997732,3333695⟩,
  ⟨2997690,3333659⟩,
  ⟨2997648,3333624⟩,
  ⟨2997606,3333588⟩,
  ⟨2997564,3333553⟩,
  ⟨2997523,3333517⟩,
  ⟨2997481,3333482⟩,
  ⟨2997439,3333446⟩,
  ⟨2997397,3333410⟩,
  ⟨2997355,3333375⟩,
  ⟨2997313,3333339⟩,
  ⟨2997271,3333304⟩,
  ⟨2997229,3333268⟩
]

theorem screenA104000Block15616_15648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15616 screenA104000Boundary15648 screenA104000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15616 screenA104000Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15648_15680 : List CellEndpoint := [
  ⟨2997188,3333233⟩,
  ⟨2997146,3333197⟩,
  ⟨2997104,3333161⟩,
  ⟨2997062,3333126⟩,
  ⟨2997020,3333090⟩,
  ⟨2996978,3333055⟩,
  ⟨2996936,3333019⟩,
  ⟨2996895,3332984⟩,
  ⟨2996853,3332948⟩,
  ⟨2996811,3332913⟩,
  ⟨2996769,3332877⟩,
  ⟨2996727,3332842⟩,
  ⟨2996685,3332806⟩,
  ⟨2996644,3332770⟩,
  ⟨2996602,3332735⟩,
  ⟨2996560,3332699⟩,
  ⟨2996518,3332664⟩,
  ⟨2996476,3332628⟩,
  ⟨2996434,3332593⟩,
  ⟨2996393,3332557⟩,
  ⟨2996351,3332522⟩,
  ⟨2996309,3332486⟩,
  ⟨2996267,3332451⟩,
  ⟨2996225,3332415⟩,
  ⟨2996184,3332380⟩,
  ⟨2996142,3332344⟩,
  ⟨2996100,3332309⟩,
  ⟨2996058,3332273⟩,
  ⟨2996016,3332238⟩,
  ⟨2995974,3332202⟩,
  ⟨2995933,3332167⟩,
  ⟨2995891,3332131⟩
]

theorem screenA104000Block15648_15680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15648 screenA104000Boundary15680 screenA104000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15648 screenA104000Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15680_15712 : List CellEndpoint := [
  ⟨2995849,3332096⟩,
  ⟨2995807,3332060⟩,
  ⟨2995765,3332025⟩,
  ⟨2995724,3331989⟩,
  ⟨2995682,3331954⟩,
  ⟨2995640,3331918⟩,
  ⟨2995598,3331883⟩,
  ⟨2995557,3331847⟩,
  ⟨2995515,3331812⟩,
  ⟨2995473,3331776⟩,
  ⟨2995431,3331741⟩,
  ⟨2995389,3331705⟩,
  ⟨2995348,3331670⟩,
  ⟨2995306,3331634⟩,
  ⟨2995264,3331599⟩,
  ⟨2995222,3331563⟩,
  ⟨2995181,3331528⟩,
  ⟨2995139,3331493⟩,
  ⟨2995097,3331457⟩,
  ⟨2995055,3331422⟩,
  ⟨2995013,3331386⟩,
  ⟨2994972,3331351⟩,
  ⟨2994930,3331315⟩,
  ⟨2994888,3331280⟩,
  ⟨2994846,3331244⟩,
  ⟨2994805,3331209⟩,
  ⟨2994763,3331173⟩,
  ⟨2994721,3331138⟩,
  ⟨2994679,3331103⟩,
  ⟨2994638,3331067⟩,
  ⟨2994596,3331032⟩,
  ⟨2994554,3330996⟩
]

theorem screenA104000Block15680_15712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15680 screenA104000Boundary15712 screenA104000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15680 screenA104000Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15712_15744 : List CellEndpoint := [
  ⟨2994512,3330961⟩,
  ⟨2994471,3330925⟩,
  ⟨2994429,3330890⟩,
  ⟨2994387,3330855⟩,
  ⟨2994346,3330819⟩,
  ⟨2994304,3330784⟩,
  ⟨2994262,3330748⟩,
  ⟨2994220,3330713⟩,
  ⟨2994179,3330677⟩,
  ⟨2994137,3330642⟩,
  ⟨2994095,3330607⟩,
  ⟨2994053,3330571⟩,
  ⟨2994012,3330536⟩,
  ⟨2993970,3330500⟩,
  ⟨2993928,3330465⟩,
  ⟨2993887,3330430⟩,
  ⟨2993845,3330394⟩,
  ⟨2993803,3330359⟩,
  ⟨2993761,3330323⟩,
  ⟨2993720,3330288⟩,
  ⟨2993678,3330253⟩,
  ⟨2993636,3330217⟩,
  ⟨2993595,3330182⟩,
  ⟨2993553,3330146⟩,
  ⟨2993511,3330111⟩,
  ⟨2993470,3330076⟩,
  ⟨2993428,3330040⟩,
  ⟨2993386,3330005⟩,
  ⟨2993345,3329969⟩,
  ⟨2993303,3329934⟩,
  ⟨2993261,3329899⟩,
  ⟨2993220,3329863⟩
]

theorem screenA104000Block15712_15744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15712 screenA104000Boundary15744 screenA104000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15712 screenA104000Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15744_15776 : List CellEndpoint := [
  ⟨2993178,3329828⟩,
  ⟨2993136,3329793⟩,
  ⟨2993094,3329757⟩,
  ⟨2993053,3329722⟩,
  ⟨2993011,3329686⟩,
  ⟨2992969,3329651⟩,
  ⟨2992928,3329616⟩,
  ⟨2992886,3329580⟩,
  ⟨2992844,3329545⟩,
  ⟨2992803,3329510⟩,
  ⟨2992761,3329474⟩,
  ⟨2992719,3329439⟩,
  ⟨2992678,3329404⟩,
  ⟨2992636,3329368⟩,
  ⟨2992595,3329333⟩,
  ⟨2992553,3329298⟩,
  ⟨2992511,3329262⟩,
  ⟨2992470,3329227⟩,
  ⟨2992428,3329192⟩,
  ⟨2992386,3329156⟩,
  ⟨2992345,3329121⟩,
  ⟨2992303,3329086⟩,
  ⟨2992261,3329050⟩,
  ⟨2992220,3329015⟩,
  ⟨2992178,3328980⟩,
  ⟨2992136,3328944⟩,
  ⟨2992095,3328909⟩,
  ⟨2992053,3328874⟩,
  ⟨2992012,3328838⟩,
  ⟨2991970,3328803⟩,
  ⟨2991928,3328768⟩,
  ⟨2991887,3328732⟩
]

theorem screenA104000Block15744_15776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15744 screenA104000Boundary15776 screenA104000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15744 screenA104000Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15776_15808 : List CellEndpoint := [
  ⟨2991845,3328697⟩,
  ⟨2991803,3328662⟩,
  ⟨2991762,3328626⟩,
  ⟨2991720,3328591⟩,
  ⟨2991679,3328556⟩,
  ⟨2991637,3328520⟩,
  ⟨2991595,3328485⟩,
  ⟨2991554,3328450⟩,
  ⟨2991512,3328415⟩,
  ⟨2991471,3328379⟩,
  ⟨2991429,3328344⟩,
  ⟨2991387,3328309⟩,
  ⟨2991346,3328273⟩,
  ⟨2991304,3328238⟩,
  ⟨2991262,3328203⟩,
  ⟨2991221,3328168⟩,
  ⟨2991179,3328132⟩,
  ⟨2991138,3328097⟩,
  ⟨2991096,3328062⟩,
  ⟨2991054,3328026⟩,
  ⟨2991013,3327991⟩,
  ⟨2990971,3327956⟩,
  ⟨2990930,3327921⟩,
  ⟨2990888,3327885⟩,
  ⟨2990847,3327850⟩,
  ⟨2990805,3327815⟩,
  ⟨2990763,3327780⟩,
  ⟨2990722,3327744⟩,
  ⟨2990680,3327709⟩,
  ⟨2990639,3327674⟩,
  ⟨2990597,3327638⟩,
  ⟨2990556,3327603⟩
]

theorem screenA104000Block15776_15808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15776 screenA104000Boundary15808 screenA104000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15776 screenA104000Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15808_15840 : List CellEndpoint := [
  ⟨2990514,3327568⟩,
  ⟨2990472,3327533⟩,
  ⟨2990431,3327497⟩,
  ⟨2990389,3327462⟩,
  ⟨2990348,3327427⟩,
  ⟨2990306,3327392⟩,
  ⟨2990265,3327357⟩,
  ⟨2990223,3327321⟩,
  ⟨2990181,3327286⟩,
  ⟨2990140,3327251⟩,
  ⟨2990098,3327216⟩,
  ⟨2990057,3327180⟩,
  ⟨2990015,3327145⟩,
  ⟨2989974,3327110⟩,
  ⟨2989932,3327075⟩,
  ⟨2989891,3327039⟩,
  ⟨2989849,3327004⟩,
  ⟨2989808,3326969⟩,
  ⟨2989766,3326934⟩,
  ⟨2989724,3326899⟩,
  ⟨2989683,3326863⟩,
  ⟨2989641,3326828⟩,
  ⟨2989600,3326793⟩,
  ⟨2989558,3326758⟩,
  ⟨2989517,3326723⟩,
  ⟨2989475,3326687⟩,
  ⟨2989434,3326652⟩,
  ⟨2989392,3326617⟩,
  ⟨2989351,3326582⟩,
  ⟨2989309,3326547⟩,
  ⟨2989268,3326511⟩,
  ⟨2989226,3326476⟩
]

theorem screenA104000Block15808_15840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15808 screenA104000Boundary15840 screenA104000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15808 screenA104000Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15840_15872 : List CellEndpoint := [
  ⟨2989185,3326441⟩,
  ⟨2989143,3326406⟩,
  ⟨2989102,3326371⟩,
  ⟨2989060,3326335⟩,
  ⟨2989019,3326300⟩,
  ⟨2988977,3326265⟩,
  ⟨2988936,3326230⟩,
  ⟨2988894,3326195⟩,
  ⟨2988853,3326159⟩,
  ⟨2988811,3326124⟩,
  ⟨2988770,3326089⟩,
  ⟨2988728,3326054⟩,
  ⟨2988687,3326019⟩,
  ⟨2988645,3325984⟩,
  ⟨2988604,3325948⟩,
  ⟨2988562,3325913⟩,
  ⟨2988521,3325878⟩,
  ⟨2988479,3325843⟩,
  ⟨2988438,3325808⟩,
  ⟨2988396,3325773⟩,
  ⟨2988355,3325738⟩,
  ⟨2988313,3325702⟩,
  ⟨2988272,3325667⟩,
  ⟨2988231,3325632⟩,
  ⟨2988189,3325597⟩,
  ⟨2988148,3325562⟩,
  ⟨2988106,3325527⟩,
  ⟨2988065,3325492⟩,
  ⟨2988023,3325456⟩,
  ⟨2987982,3325421⟩,
  ⟨2987940,3325386⟩,
  ⟨2987899,3325351⟩
]

theorem screenA104000Block15840_15872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15840 screenA104000Boundary15872 screenA104000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15840 screenA104000Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15360_15424 : List CellEndpoint := screenA104000Rows15360_15392++screenA104000Rows15392_15424
theorem screenA104000Block15360_15424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary15424 screenA104000Rows15360_15424 :=
  screenA104000Block15360_15392.append screenA104000Block15392_15424

def screenA104000Rows15424_15488 : List CellEndpoint := screenA104000Rows15424_15456++screenA104000Rows15456_15488
theorem screenA104000Block15424_15488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15424 screenA104000Boundary15488 screenA104000Rows15424_15488 :=
  screenA104000Block15424_15456.append screenA104000Block15456_15488

def screenA104000Rows15360_15488 : List CellEndpoint := screenA104000Rows15360_15424++screenA104000Rows15424_15488
theorem screenA104000Block15360_15488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary15488 screenA104000Rows15360_15488 :=
  screenA104000Block15360_15424.append screenA104000Block15424_15488

def screenA104000Rows15488_15552 : List CellEndpoint := screenA104000Rows15488_15520++screenA104000Rows15520_15552
theorem screenA104000Block15488_15552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15488 screenA104000Boundary15552 screenA104000Rows15488_15552 :=
  screenA104000Block15488_15520.append screenA104000Block15520_15552

def screenA104000Rows15552_15616 : List CellEndpoint := screenA104000Rows15552_15584++screenA104000Rows15584_15616
theorem screenA104000Block15552_15616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15552 screenA104000Boundary15616 screenA104000Rows15552_15616 :=
  screenA104000Block15552_15584.append screenA104000Block15584_15616

def screenA104000Rows15488_15616 : List CellEndpoint := screenA104000Rows15488_15552++screenA104000Rows15552_15616
theorem screenA104000Block15488_15616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15488 screenA104000Boundary15616 screenA104000Rows15488_15616 :=
  screenA104000Block15488_15552.append screenA104000Block15552_15616

def screenA104000Rows15360_15616 : List CellEndpoint := screenA104000Rows15360_15488++screenA104000Rows15488_15616
theorem screenA104000Block15360_15616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary15616 screenA104000Rows15360_15616 :=
  screenA104000Block15360_15488.append screenA104000Block15488_15616

def screenA104000Rows15616_15680 : List CellEndpoint := screenA104000Rows15616_15648++screenA104000Rows15648_15680
theorem screenA104000Block15616_15680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15616 screenA104000Boundary15680 screenA104000Rows15616_15680 :=
  screenA104000Block15616_15648.append screenA104000Block15648_15680

def screenA104000Rows15680_15744 : List CellEndpoint := screenA104000Rows15680_15712++screenA104000Rows15712_15744
theorem screenA104000Block15680_15744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15680 screenA104000Boundary15744 screenA104000Rows15680_15744 :=
  screenA104000Block15680_15712.append screenA104000Block15712_15744

def screenA104000Rows15616_15744 : List CellEndpoint := screenA104000Rows15616_15680++screenA104000Rows15680_15744
theorem screenA104000Block15616_15744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15616 screenA104000Boundary15744 screenA104000Rows15616_15744 :=
  screenA104000Block15616_15680.append screenA104000Block15680_15744

def screenA104000Rows15744_15808 : List CellEndpoint := screenA104000Rows15744_15776++screenA104000Rows15776_15808
theorem screenA104000Block15744_15808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15744 screenA104000Boundary15808 screenA104000Rows15744_15808 :=
  screenA104000Block15744_15776.append screenA104000Block15776_15808

def screenA104000Rows15808_15872 : List CellEndpoint := screenA104000Rows15808_15840++screenA104000Rows15840_15872
theorem screenA104000Block15808_15872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15808 screenA104000Boundary15872 screenA104000Rows15808_15872 :=
  screenA104000Block15808_15840.append screenA104000Block15840_15872

def screenA104000Rows15744_15872 : List CellEndpoint := screenA104000Rows15744_15808++screenA104000Rows15808_15872
theorem screenA104000Block15744_15872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15744 screenA104000Boundary15872 screenA104000Rows15744_15872 :=
  screenA104000Block15744_15808.append screenA104000Block15808_15872

def screenA104000Rows15616_15872 : List CellEndpoint := screenA104000Rows15616_15744++screenA104000Rows15744_15872
theorem screenA104000Block15616_15872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15616 screenA104000Boundary15872 screenA104000Rows15616_15872 :=
  screenA104000Block15616_15744.append screenA104000Block15744_15872

def screenA104000Rows15360_15872 : List CellEndpoint := screenA104000Rows15360_15616++screenA104000Rows15616_15872
theorem screenA104000Block15360_15872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary15872 screenA104000Rows15360_15872 :=
  screenA104000Block15360_15616.append screenA104000Block15616_15872

end V8.RealModel.ScreenGrid
