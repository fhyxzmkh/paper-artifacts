import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows14336_14368 : List CellEndpoint := [
  ⟨3103439,3427277⟩,
  ⟨3103395,3427239⟩,
  ⟨3103351,3427201⟩,
  ⟨3103307,3427163⟩,
  ⟨3103263,3427125⟩,
  ⟨3103219,3427087⟩,
  ⟨3103176,3427049⟩,
  ⟨3103132,3427011⟩,
  ⟨3103088,3426974⟩,
  ⟨3103044,3426936⟩,
  ⟨3103000,3426898⟩,
  ⟨3102956,3426860⟩,
  ⟨3102912,3426822⟩,
  ⟨3102869,3426784⟩,
  ⟨3102825,3426746⟩,
  ⟨3102781,3426709⟩,
  ⟨3102737,3426671⟩,
  ⟨3102693,3426633⟩,
  ⟨3102650,3426595⟩,
  ⟨3102606,3426557⟩,
  ⟨3102562,3426519⟩,
  ⟨3102518,3426482⟩,
  ⟨3102474,3426444⟩,
  ⟨3102430,3426406⟩,
  ⟨3102387,3426368⟩,
  ⟨3102343,3426330⟩,
  ⟨3102299,3426292⟩,
  ⟨3102255,3426255⟩,
  ⟨3102211,3426217⟩,
  ⟨3102168,3426179⟩,
  ⟨3102124,3426141⟩,
  ⟨3102080,3426103⟩
]

theorem screenA121100Block14336_14368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary14368 screenA121100Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14336 screenA121100Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14368_14400 : List CellEndpoint := [
  ⟨3102036,3426066⟩,
  ⟨3101993,3426028⟩,
  ⟨3101949,3425990⟩,
  ⟨3101905,3425952⟩,
  ⟨3101861,3425914⟩,
  ⟨3101817,3425877⟩,
  ⟨3101774,3425839⟩,
  ⟨3101730,3425801⟩,
  ⟨3101686,3425763⟩,
  ⟨3101642,3425725⟩,
  ⟨3101599,3425688⟩,
  ⟨3101555,3425650⟩,
  ⟨3101511,3425612⟩,
  ⟨3101467,3425574⟩,
  ⟨3101423,3425536⟩,
  ⟨3101380,3425499⟩,
  ⟨3101336,3425461⟩,
  ⟨3101292,3425423⟩,
  ⟨3101248,3425385⟩,
  ⟨3101205,3425348⟩,
  ⟨3101161,3425310⟩,
  ⟨3101117,3425272⟩,
  ⟨3101073,3425234⟩,
  ⟨3101030,3425197⟩,
  ⟨3100986,3425159⟩,
  ⟨3100942,3425121⟩,
  ⟨3100898,3425083⟩,
  ⟨3100855,3425046⟩,
  ⟨3100811,3425008⟩,
  ⟨3100767,3424970⟩,
  ⟨3100724,3424932⟩,
  ⟨3100680,3424895⟩
]

theorem screenA121100Block14368_14400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14368 screenA121100Boundary14400 screenA121100Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14368 screenA121100Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14400_14432 : List CellEndpoint := [
  ⟨3100636,3424857⟩,
  ⟨3100592,3424819⟩,
  ⟨3100549,3424781⟩,
  ⟨3100505,3424744⟩,
  ⟨3100461,3424706⟩,
  ⟨3100417,3424668⟩,
  ⟨3100374,3424631⟩,
  ⟨3100330,3424593⟩,
  ⟨3100286,3424555⟩,
  ⟨3100243,3424517⟩,
  ⟨3100199,3424480⟩,
  ⟨3100155,3424442⟩,
  ⟨3100112,3424404⟩,
  ⟨3100068,3424367⟩,
  ⟨3100024,3424329⟩,
  ⟨3099980,3424291⟩,
  ⟨3099937,3424253⟩,
  ⟨3099893,3424216⟩,
  ⟨3099849,3424178⟩,
  ⟨3099806,3424140⟩,
  ⟨3099762,3424103⟩,
  ⟨3099718,3424065⟩,
  ⟨3099675,3424027⟩,
  ⟨3099631,3423990⟩,
  ⟨3099587,3423952⟩,
  ⟨3099544,3423914⟩,
  ⟨3099500,3423877⟩,
  ⟨3099456,3423839⟩,
  ⟨3099413,3423801⟩,
  ⟨3099369,3423763⟩,
  ⟨3099325,3423726⟩,
  ⟨3099282,3423688⟩
]

theorem screenA121100Block14400_14432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14400 screenA121100Boundary14432 screenA121100Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14400 screenA121100Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14432_14464 : List CellEndpoint := [
  ⟨3099238,3423650⟩,
  ⟨3099194,3423613⟩,
  ⟨3099151,3423575⟩,
  ⟨3099107,3423538⟩,
  ⟨3099063,3423500⟩,
  ⟨3099020,3423462⟩,
  ⟨3098976,3423425⟩,
  ⟨3098933,3423387⟩,
  ⟨3098889,3423349⟩,
  ⟨3098845,3423312⟩,
  ⟨3098802,3423274⟩,
  ⟨3098758,3423236⟩,
  ⟨3098714,3423199⟩,
  ⟨3098671,3423161⟩,
  ⟨3098627,3423123⟩,
  ⟨3098583,3423086⟩,
  ⟨3098540,3423048⟩,
  ⟨3098496,3423011⟩,
  ⟨3098453,3422973⟩,
  ⟨3098409,3422935⟩,
  ⟨3098365,3422898⟩,
  ⟨3098322,3422860⟩,
  ⟨3098278,3422822⟩,
  ⟨3098235,3422785⟩,
  ⟨3098191,3422747⟩,
  ⟨3098147,3422710⟩,
  ⟨3098104,3422672⟩,
  ⟨3098060,3422634⟩,
  ⟨3098017,3422597⟩,
  ⟨3097973,3422559⟩,
  ⟨3097929,3422522⟩,
  ⟨3097886,3422484⟩
]

theorem screenA121100Block14432_14464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14432 screenA121100Boundary14464 screenA121100Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14432 screenA121100Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14464_14496 : List CellEndpoint := [
  ⟨3097842,3422446⟩,
  ⟨3097799,3422409⟩,
  ⟨3097755,3422371⟩,
  ⟨3097712,3422334⟩,
  ⟨3097668,3422296⟩,
  ⟨3097624,3422258⟩,
  ⟨3097581,3422221⟩,
  ⟨3097537,3422183⟩,
  ⟨3097494,3422146⟩,
  ⟨3097450,3422108⟩,
  ⟨3097407,3422071⟩,
  ⟨3097363,3422033⟩,
  ⟨3097319,3421995⟩,
  ⟨3097276,3421958⟩,
  ⟨3097232,3421920⟩,
  ⟨3097189,3421883⟩,
  ⟨3097145,3421845⟩,
  ⟨3097102,3421808⟩,
  ⟨3097058,3421770⟩,
  ⟨3097015,3421733⟩,
  ⟨3096971,3421695⟩,
  ⟨3096928,3421657⟩,
  ⟨3096884,3421620⟩,
  ⟨3096840,3421582⟩,
  ⟨3096797,3421545⟩,
  ⟨3096753,3421507⟩,
  ⟨3096710,3421470⟩,
  ⟨3096666,3421432⟩,
  ⟨3096623,3421395⟩,
  ⟨3096579,3421357⟩,
  ⟨3096536,3421320⟩,
  ⟨3096492,3421282⟩
]

theorem screenA121100Block14464_14496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14464 screenA121100Boundary14496 screenA121100Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14464 screenA121100Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14496_14528 : List CellEndpoint := [
  ⟨3096449,3421245⟩,
  ⟨3096405,3421207⟩,
  ⟨3096362,3421170⟩,
  ⟨3096318,3421132⟩,
  ⟨3096275,3421095⟩,
  ⟨3096231,3421057⟩,
  ⟨3096188,3421020⟩,
  ⟨3096144,3420982⟩,
  ⟨3096101,3420945⟩,
  ⟨3096057,3420907⟩,
  ⟨3096014,3420870⟩,
  ⟨3095970,3420832⟩,
  ⟨3095927,3420795⟩,
  ⟨3095883,3420757⟩,
  ⟨3095840,3420720⟩,
  ⟨3095796,3420682⟩,
  ⟨3095753,3420645⟩,
  ⟨3095709,3420607⟩,
  ⟨3095666,3420570⟩,
  ⟨3095622,3420532⟩,
  ⟨3095579,3420495⟩,
  ⟨3095535,3420457⟩,
  ⟨3095492,3420420⟩,
  ⟨3095449,3420382⟩,
  ⟨3095405,3420345⟩,
  ⟨3095362,3420307⟩,
  ⟨3095318,3420270⟩,
  ⟨3095275,3420232⟩,
  ⟨3095231,3420195⟩,
  ⟨3095188,3420157⟩,
  ⟨3095144,3420120⟩,
  ⟨3095101,3420083⟩
]

theorem screenA121100Block14496_14528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14496 screenA121100Boundary14528 screenA121100Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14496 screenA121100Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14528_14560 : List CellEndpoint := [
  ⟨3095057,3420045⟩,
  ⟨3095014,3420008⟩,
  ⟨3094971,3419970⟩,
  ⟨3094927,3419933⟩,
  ⟨3094884,3419895⟩,
  ⟨3094840,3419858⟩,
  ⟨3094797,3419820⟩,
  ⟨3094753,3419783⟩,
  ⟨3094710,3419746⟩,
  ⟨3094666,3419708⟩,
  ⟨3094623,3419671⟩,
  ⟨3094580,3419633⟩,
  ⟨3094536,3419596⟩,
  ⟨3094493,3419558⟩,
  ⟨3094449,3419521⟩,
  ⟨3094406,3419484⟩,
  ⟨3094363,3419446⟩,
  ⟨3094319,3419409⟩,
  ⟨3094276,3419371⟩,
  ⟨3094232,3419334⟩,
  ⟨3094189,3419297⟩,
  ⟨3094145,3419259⟩,
  ⟨3094102,3419222⟩,
  ⟨3094059,3419184⟩,
  ⟨3094015,3419147⟩,
  ⟨3093972,3419110⟩,
  ⟨3093928,3419072⟩,
  ⟨3093885,3419035⟩,
  ⟨3093842,3418997⟩,
  ⟨3093798,3418960⟩,
  ⟨3093755,3418923⟩,
  ⟨3093712,3418885⟩
]

theorem screenA121100Block14528_14560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14528 screenA121100Boundary14560 screenA121100Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14528 screenA121100Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14560_14592 : List CellEndpoint := [
  ⟨3093668,3418848⟩,
  ⟨3093625,3418811⟩,
  ⟨3093581,3418773⟩,
  ⟨3093538,3418736⟩,
  ⟨3093495,3418698⟩,
  ⟨3093451,3418661⟩,
  ⟨3093408,3418624⟩,
  ⟨3093365,3418586⟩,
  ⟨3093321,3418549⟩,
  ⟨3093278,3418512⟩,
  ⟨3093234,3418474⟩,
  ⟨3093191,3418437⟩,
  ⟨3093148,3418400⟩,
  ⟨3093104,3418362⟩,
  ⟨3093061,3418325⟩,
  ⟨3093018,3418287⟩,
  ⟨3092974,3418250⟩,
  ⟨3092931,3418213⟩,
  ⟨3092888,3418175⟩,
  ⟨3092844,3418138⟩,
  ⟨3092801,3418101⟩,
  ⟨3092758,3418063⟩,
  ⟨3092714,3418026⟩,
  ⟨3092671,3417989⟩,
  ⟨3092628,3417951⟩,
  ⟨3092584,3417914⟩,
  ⟨3092541,3417877⟩,
  ⟨3092498,3417839⟩,
  ⟨3092454,3417802⟩,
  ⟨3092411,3417765⟩,
  ⟨3092368,3417728⟩,
  ⟨3092324,3417690⟩
]

theorem screenA121100Block14560_14592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14560 screenA121100Boundary14592 screenA121100Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14560 screenA121100Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14592_14624 : List CellEndpoint := [
  ⟨3092281,3417653⟩,
  ⟨3092238,3417616⟩,
  ⟨3092194,3417578⟩,
  ⟨3092151,3417541⟩,
  ⟨3092108,3417504⟩,
  ⟨3092065,3417466⟩,
  ⟨3092021,3417429⟩,
  ⟨3091978,3417392⟩,
  ⟨3091935,3417355⟩,
  ⟨3091891,3417317⟩,
  ⟨3091848,3417280⟩,
  ⟨3091805,3417243⟩,
  ⟨3091762,3417205⟩,
  ⟨3091718,3417168⟩,
  ⟨3091675,3417131⟩,
  ⟨3091632,3417094⟩,
  ⟨3091588,3417056⟩,
  ⟨3091545,3417019⟩,
  ⟨3091502,3416982⟩,
  ⟨3091459,3416944⟩,
  ⟨3091415,3416907⟩,
  ⟨3091372,3416870⟩,
  ⟨3091329,3416833⟩,
  ⟨3091286,3416795⟩,
  ⟨3091242,3416758⟩,
  ⟨3091199,3416721⟩,
  ⟨3091156,3416684⟩,
  ⟨3091112,3416646⟩,
  ⟨3091069,3416609⟩,
  ⟨3091026,3416572⟩,
  ⟨3090983,3416535⟩,
  ⟨3090939,3416497⟩
]

theorem screenA121100Block14592_14624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14592 screenA121100Boundary14624 screenA121100Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14592 screenA121100Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14624_14656 : List CellEndpoint := [
  ⟨3090896,3416460⟩,
  ⟨3090853,3416423⟩,
  ⟨3090810,3416386⟩,
  ⟨3090767,3416348⟩,
  ⟨3090723,3416311⟩,
  ⟨3090680,3416274⟩,
  ⟨3090637,3416237⟩,
  ⟨3090594,3416200⟩,
  ⟨3090550,3416162⟩,
  ⟨3090507,3416125⟩,
  ⟨3090464,3416088⟩,
  ⟨3090421,3416051⟩,
  ⟨3090377,3416013⟩,
  ⟨3090334,3415976⟩,
  ⟨3090291,3415939⟩,
  ⟨3090248,3415902⟩,
  ⟨3090205,3415865⟩,
  ⟨3090161,3415827⟩,
  ⟨3090118,3415790⟩,
  ⟨3090075,3415753⟩,
  ⟨3090032,3415716⟩,
  ⟨3089989,3415679⟩,
  ⟨3089945,3415641⟩,
  ⟨3089902,3415604⟩,
  ⟨3089859,3415567⟩,
  ⟨3089816,3415530⟩,
  ⟨3089773,3415493⟩,
  ⟨3089729,3415456⟩,
  ⟨3089686,3415418⟩,
  ⟨3089643,3415381⟩,
  ⟨3089600,3415344⟩,
  ⟨3089557,3415307⟩
]

theorem screenA121100Block14624_14656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14624 screenA121100Boundary14656 screenA121100Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14624 screenA121100Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14656_14688 : List CellEndpoint := [
  ⟨3089513,3415270⟩,
  ⟨3089470,3415233⟩,
  ⟨3089427,3415195⟩,
  ⟨3089384,3415158⟩,
  ⟨3089341,3415121⟩,
  ⟨3089298,3415084⟩,
  ⟨3089254,3415047⟩,
  ⟨3089211,3415010⟩,
  ⟨3089168,3414972⟩,
  ⟨3089125,3414935⟩,
  ⟨3089082,3414898⟩,
  ⟨3089039,3414861⟩,
  ⟨3088996,3414824⟩,
  ⟨3088952,3414787⟩,
  ⟨3088909,3414750⟩,
  ⟨3088866,3414712⟩,
  ⟨3088823,3414675⟩,
  ⟨3088780,3414638⟩,
  ⟨3088737,3414601⟩,
  ⟨3088694,3414564⟩,
  ⟨3088650,3414527⟩,
  ⟨3088607,3414490⟩,
  ⟨3088564,3414453⟩,
  ⟨3088521,3414415⟩,
  ⟨3088478,3414378⟩,
  ⟨3088435,3414341⟩,
  ⟨3088392,3414304⟩,
  ⟨3088349,3414267⟩,
  ⟨3088305,3414230⟩,
  ⟨3088262,3414193⟩,
  ⟨3088219,3414156⟩,
  ⟨3088176,3414119⟩
]

theorem screenA121100Block14656_14688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14656 screenA121100Boundary14688 screenA121100Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14656 screenA121100Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14688_14720 : List CellEndpoint := [
  ⟨3088133,3414081⟩,
  ⟨3088090,3414044⟩,
  ⟨3088047,3414007⟩,
  ⟨3088004,3413970⟩,
  ⟨3087961,3413933⟩,
  ⟨3087917,3413896⟩,
  ⟨3087874,3413859⟩,
  ⟨3087831,3413822⟩,
  ⟨3087788,3413785⟩,
  ⟨3087745,3413748⟩,
  ⟨3087702,3413711⟩,
  ⟨3087659,3413674⟩,
  ⟨3087616,3413636⟩,
  ⟨3087573,3413599⟩,
  ⟨3087530,3413562⟩,
  ⟨3087487,3413525⟩,
  ⟨3087443,3413488⟩,
  ⟨3087400,3413451⟩,
  ⟨3087357,3413414⟩,
  ⟨3087314,3413377⟩,
  ⟨3087271,3413340⟩,
  ⟨3087228,3413303⟩,
  ⟨3087185,3413266⟩,
  ⟨3087142,3413229⟩,
  ⟨3087099,3413192⟩,
  ⟨3087056,3413155⟩,
  ⟨3087013,3413118⟩,
  ⟨3086970,3413081⟩,
  ⟨3086927,3413044⟩,
  ⟨3086884,3413007⟩,
  ⟨3086841,3412970⟩,
  ⟨3086797,3412932⟩
]

theorem screenA121100Block14688_14720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14688 screenA121100Boundary14720 screenA121100Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14688 screenA121100Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14720_14752 : List CellEndpoint := [
  ⟨3086754,3412895⟩,
  ⟨3086711,3412858⟩,
  ⟨3086668,3412821⟩,
  ⟨3086625,3412784⟩,
  ⟨3086582,3412747⟩,
  ⟨3086539,3412710⟩,
  ⟨3086496,3412673⟩,
  ⟨3086453,3412636⟩,
  ⟨3086410,3412599⟩,
  ⟨3086367,3412562⟩,
  ⟨3086324,3412525⟩,
  ⟨3086281,3412488⟩,
  ⟨3086238,3412451⟩,
  ⟨3086195,3412414⟩,
  ⟨3086152,3412377⟩,
  ⟨3086109,3412340⟩,
  ⟨3086066,3412303⟩,
  ⟨3086023,3412266⟩,
  ⟨3085980,3412229⟩,
  ⟨3085937,3412192⟩,
  ⟨3085894,3412155⟩,
  ⟨3085851,3412118⟩,
  ⟨3085808,3412081⟩,
  ⟨3085765,3412044⟩,
  ⟨3085722,3412007⟩,
  ⟨3085679,3411970⟩,
  ⟨3085636,3411933⟩,
  ⟨3085593,3411896⟩,
  ⟨3085550,3411860⟩,
  ⟨3085507,3411823⟩,
  ⟨3085464,3411786⟩,
  ⟨3085421,3411749⟩
]

theorem screenA121100Block14720_14752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14720 screenA121100Boundary14752 screenA121100Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14720 screenA121100Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14752_14784 : List CellEndpoint := [
  ⟨3085378,3411712⟩,
  ⟨3085335,3411675⟩,
  ⟨3085292,3411638⟩,
  ⟨3085249,3411601⟩,
  ⟨3085206,3411564⟩,
  ⟨3085163,3411527⟩,
  ⟨3085120,3411490⟩,
  ⟨3085077,3411453⟩,
  ⟨3085034,3411416⟩,
  ⟨3084991,3411379⟩,
  ⟨3084948,3411342⟩,
  ⟨3084905,3411305⟩,
  ⟨3084862,3411268⟩,
  ⟨3084819,3411231⟩,
  ⟨3084777,3411194⟩,
  ⟨3084734,3411157⟩,
  ⟨3084691,3411121⟩,
  ⟨3084648,3411084⟩,
  ⟨3084605,3411047⟩,
  ⟨3084562,3411010⟩,
  ⟨3084519,3410973⟩,
  ⟨3084476,3410936⟩,
  ⟨3084433,3410899⟩,
  ⟨3084390,3410862⟩,
  ⟨3084347,3410825⟩,
  ⟨3084304,3410788⟩,
  ⟨3084261,3410751⟩,
  ⟨3084218,3410715⟩,
  ⟨3084175,3410678⟩,
  ⟨3084133,3410641⟩,
  ⟨3084090,3410604⟩,
  ⟨3084047,3410567⟩
]

theorem screenA121100Block14752_14784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14752 screenA121100Boundary14784 screenA121100Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14752 screenA121100Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14784_14816 : List CellEndpoint := [
  ⟨3084004,3410530⟩,
  ⟨3083961,3410493⟩,
  ⟨3083918,3410456⟩,
  ⟨3083875,3410419⟩,
  ⟨3083832,3410383⟩,
  ⟨3083789,3410346⟩,
  ⟨3083746,3410309⟩,
  ⟨3083703,3410272⟩,
  ⟨3083661,3410235⟩,
  ⟨3083618,3410198⟩,
  ⟨3083575,3410161⟩,
  ⟨3083532,3410124⟩,
  ⟨3083489,3410088⟩,
  ⟨3083446,3410051⟩,
  ⟨3083403,3410014⟩,
  ⟨3083360,3409977⟩,
  ⟨3083317,3409940⟩,
  ⟨3083275,3409903⟩,
  ⟨3083232,3409866⟩,
  ⟨3083189,3409830⟩,
  ⟨3083146,3409793⟩,
  ⟨3083103,3409756⟩,
  ⟨3083060,3409719⟩,
  ⟨3083017,3409682⟩,
  ⟨3082974,3409645⟩,
  ⟨3082932,3409608⟩,
  ⟨3082889,3409572⟩,
  ⟨3082846,3409535⟩,
  ⟨3082803,3409498⟩,
  ⟨3082760,3409461⟩,
  ⟨3082717,3409424⟩,
  ⟨3082675,3409387⟩
]

theorem screenA121100Block14784_14816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14784 screenA121100Boundary14816 screenA121100Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14784 screenA121100Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14816_14848 : List CellEndpoint := [
  ⟨3082632,3409351⟩,
  ⟨3082589,3409314⟩,
  ⟨3082546,3409277⟩,
  ⟨3082503,3409240⟩,
  ⟨3082460,3409203⟩,
  ⟨3082417,3409167⟩,
  ⟨3082375,3409130⟩,
  ⟨3082332,3409093⟩,
  ⟨3082289,3409056⟩,
  ⟨3082246,3409019⟩,
  ⟨3082203,3408983⟩,
  ⟨3082161,3408946⟩,
  ⟨3082118,3408909⟩,
  ⟨3082075,3408872⟩,
  ⟨3082032,3408835⟩,
  ⟨3081989,3408799⟩,
  ⟨3081946,3408762⟩,
  ⟨3081904,3408725⟩,
  ⟨3081861,3408688⟩,
  ⟨3081818,3408651⟩,
  ⟨3081775,3408615⟩,
  ⟨3081732,3408578⟩,
  ⟨3081690,3408541⟩,
  ⟨3081647,3408504⟩,
  ⟨3081604,3408468⟩,
  ⟨3081561,3408431⟩,
  ⟨3081518,3408394⟩,
  ⟨3081476,3408357⟩,
  ⟨3081433,3408320⟩,
  ⟨3081390,3408284⟩,
  ⟨3081347,3408247⟩,
  ⟨3081305,3408210⟩
]

theorem screenA121100Block14816_14848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14816 screenA121100Boundary14848 screenA121100Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14816 screenA121100Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14336_14400 : List CellEndpoint := screenA121100Rows14336_14368++screenA121100Rows14368_14400
theorem screenA121100Block14336_14400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary14400 screenA121100Rows14336_14400 :=
  screenA121100Block14336_14368.append screenA121100Block14368_14400

def screenA121100Rows14400_14464 : List CellEndpoint := screenA121100Rows14400_14432++screenA121100Rows14432_14464
theorem screenA121100Block14400_14464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14400 screenA121100Boundary14464 screenA121100Rows14400_14464 :=
  screenA121100Block14400_14432.append screenA121100Block14432_14464

def screenA121100Rows14336_14464 : List CellEndpoint := screenA121100Rows14336_14400++screenA121100Rows14400_14464
theorem screenA121100Block14336_14464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary14464 screenA121100Rows14336_14464 :=
  screenA121100Block14336_14400.append screenA121100Block14400_14464

def screenA121100Rows14464_14528 : List CellEndpoint := screenA121100Rows14464_14496++screenA121100Rows14496_14528
theorem screenA121100Block14464_14528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14464 screenA121100Boundary14528 screenA121100Rows14464_14528 :=
  screenA121100Block14464_14496.append screenA121100Block14496_14528

def screenA121100Rows14528_14592 : List CellEndpoint := screenA121100Rows14528_14560++screenA121100Rows14560_14592
theorem screenA121100Block14528_14592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14528 screenA121100Boundary14592 screenA121100Rows14528_14592 :=
  screenA121100Block14528_14560.append screenA121100Block14560_14592

def screenA121100Rows14464_14592 : List CellEndpoint := screenA121100Rows14464_14528++screenA121100Rows14528_14592
theorem screenA121100Block14464_14592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14464 screenA121100Boundary14592 screenA121100Rows14464_14592 :=
  screenA121100Block14464_14528.append screenA121100Block14528_14592

def screenA121100Rows14336_14592 : List CellEndpoint := screenA121100Rows14336_14464++screenA121100Rows14464_14592
theorem screenA121100Block14336_14592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary14592 screenA121100Rows14336_14592 :=
  screenA121100Block14336_14464.append screenA121100Block14464_14592

def screenA121100Rows14592_14656 : List CellEndpoint := screenA121100Rows14592_14624++screenA121100Rows14624_14656
theorem screenA121100Block14592_14656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14592 screenA121100Boundary14656 screenA121100Rows14592_14656 :=
  screenA121100Block14592_14624.append screenA121100Block14624_14656

def screenA121100Rows14656_14720 : List CellEndpoint := screenA121100Rows14656_14688++screenA121100Rows14688_14720
theorem screenA121100Block14656_14720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14656 screenA121100Boundary14720 screenA121100Rows14656_14720 :=
  screenA121100Block14656_14688.append screenA121100Block14688_14720

def screenA121100Rows14592_14720 : List CellEndpoint := screenA121100Rows14592_14656++screenA121100Rows14656_14720
theorem screenA121100Block14592_14720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14592 screenA121100Boundary14720 screenA121100Rows14592_14720 :=
  screenA121100Block14592_14656.append screenA121100Block14656_14720

def screenA121100Rows14720_14784 : List CellEndpoint := screenA121100Rows14720_14752++screenA121100Rows14752_14784
theorem screenA121100Block14720_14784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14720 screenA121100Boundary14784 screenA121100Rows14720_14784 :=
  screenA121100Block14720_14752.append screenA121100Block14752_14784

def screenA121100Rows14784_14848 : List CellEndpoint := screenA121100Rows14784_14816++screenA121100Rows14816_14848
theorem screenA121100Block14784_14848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14784 screenA121100Boundary14848 screenA121100Rows14784_14848 :=
  screenA121100Block14784_14816.append screenA121100Block14816_14848

def screenA121100Rows14720_14848 : List CellEndpoint := screenA121100Rows14720_14784++screenA121100Rows14784_14848
theorem screenA121100Block14720_14848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14720 screenA121100Boundary14848 screenA121100Rows14720_14848 :=
  screenA121100Block14720_14784.append screenA121100Block14784_14848

def screenA121100Rows14592_14848 : List CellEndpoint := screenA121100Rows14592_14720++screenA121100Rows14720_14848
theorem screenA121100Block14592_14848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14592 screenA121100Boundary14848 screenA121100Rows14592_14848 :=
  screenA121100Block14592_14720.append screenA121100Block14720_14848

def screenA121100Rows14336_14848 : List CellEndpoint := screenA121100Rows14336_14592++screenA121100Rows14592_14848
theorem screenA121100Block14336_14848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary14848 screenA121100Rows14336_14848 :=
  screenA121100Block14336_14592.append screenA121100Block14592_14848

end V8.RealModel.ScreenGrid
