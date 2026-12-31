import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows12288_12320 : List CellEndpoint := [
  ⟨3198317,3510111⟩,
  ⟨3198268,3510068⟩,
  ⟨3198219,3510025⟩,
  ⟨3198170,3509982⟩,
  ⟨3198121,3509938⟩,
  ⟨3198072,3509895⟩,
  ⟨3198023,3509852⟩,
  ⟨3197974,3509808⟩,
  ⟨3197925,3509765⟩,
  ⟨3197876,3509722⟩,
  ⟨3197827,3509679⟩,
  ⟨3197778,3509635⟩,
  ⟨3197729,3509592⟩,
  ⟨3197680,3509549⟩,
  ⟨3197631,3509506⟩,
  ⟨3197582,3509463⟩,
  ⟨3197533,3509419⟩,
  ⟨3197484,3509376⟩,
  ⟨3197435,3509333⟩,
  ⟨3197386,3509290⟩,
  ⟨3197337,3509246⟩,
  ⟨3197288,3509203⟩,
  ⟨3197239,3509160⟩,
  ⟨3197190,3509117⟩,
  ⟨3197141,3509074⟩,
  ⟨3197092,3509030⟩,
  ⟨3197043,3508987⟩,
  ⟨3196994,3508944⟩,
  ⟨3196945,3508901⟩,
  ⟨3196896,3508858⟩,
  ⟨3196847,3508814⟩,
  ⟨3196798,3508771⟩
]

theorem screenA121100Block12288_12320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary12320 screenA121100Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12288 screenA121100Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12320_12352 : List CellEndpoint := [
  ⟨3196749,3508728⟩,
  ⟨3196700,3508685⟩,
  ⟨3196651,3508642⟩,
  ⟨3196602,3508599⟩,
  ⟨3196553,3508555⟩,
  ⟨3196504,3508512⟩,
  ⟨3196455,3508469⟩,
  ⟨3196406,3508426⟩,
  ⟨3196357,3508383⟩,
  ⟨3196308,3508340⟩,
  ⟨3196259,3508296⟩,
  ⟨3196210,3508253⟩,
  ⟨3196161,3508210⟩,
  ⟨3196112,3508167⟩,
  ⟨3196064,3508124⟩,
  ⟨3196015,3508081⟩,
  ⟨3195966,3508038⟩,
  ⟨3195917,3507994⟩,
  ⟨3195868,3507951⟩,
  ⟨3195819,3507908⟩,
  ⟨3195770,3507865⟩,
  ⟨3195721,3507822⟩,
  ⟨3195672,3507779⟩,
  ⟨3195623,3507736⟩,
  ⟨3195574,3507693⟩,
  ⟨3195526,3507649⟩,
  ⟨3195477,3507606⟩,
  ⟨3195428,3507563⟩,
  ⟨3195379,3507520⟩,
  ⟨3195330,3507477⟩,
  ⟨3195281,3507434⟩,
  ⟨3195232,3507391⟩
]

theorem screenA121100Block12320_12352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12320 screenA121100Boundary12352 screenA121100Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12320 screenA121100Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12352_12384 : List CellEndpoint := [
  ⟨3195183,3507348⟩,
  ⟨3195135,3507305⟩,
  ⟨3195086,3507262⟩,
  ⟨3195037,3507219⟩,
  ⟨3194988,3507176⟩,
  ⟨3194939,3507132⟩,
  ⟨3194890,3507089⟩,
  ⟨3194841,3507046⟩,
  ⟨3194793,3507003⟩,
  ⟨3194744,3506960⟩,
  ⟨3194695,3506917⟩,
  ⟨3194646,3506874⟩,
  ⟨3194597,3506831⟩,
  ⟨3194548,3506788⟩,
  ⟨3194500,3506745⟩,
  ⟨3194451,3506702⟩,
  ⟨3194402,3506659⟩,
  ⟨3194353,3506616⟩,
  ⟨3194304,3506573⟩,
  ⟨3194255,3506530⟩,
  ⟨3194207,3506487⟩,
  ⟨3194158,3506444⟩,
  ⟨3194109,3506401⟩,
  ⟨3194060,3506358⟩,
  ⟨3194011,3506315⟩,
  ⟨3193963,3506272⟩,
  ⟨3193914,3506229⟩,
  ⟨3193865,3506186⟩,
  ⟨3193816,3506143⟩,
  ⟨3193767,3506100⟩,
  ⟨3193719,3506057⟩,
  ⟨3193670,3506014⟩
]

theorem screenA121100Block12352_12384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12352 screenA121100Boundary12384 screenA121100Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12352 screenA121100Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12384_12416 : List CellEndpoint := [
  ⟨3193621,3505971⟩,
  ⟨3193572,3505928⟩,
  ⟨3193524,3505885⟩,
  ⟨3193475,3505842⟩,
  ⟨3193426,3505799⟩,
  ⟨3193377,3505756⟩,
  ⟨3193329,3505713⟩,
  ⟨3193280,3505670⟩,
  ⟨3193231,3505627⟩,
  ⟨3193182,3505584⟩,
  ⟨3193134,3505541⟩,
  ⟨3193085,3505498⟩,
  ⟨3193036,3505455⟩,
  ⟨3192987,3505412⟩,
  ⟨3192939,3505369⟩,
  ⟨3192890,3505326⟩,
  ⟨3192841,3505283⟩,
  ⟨3192792,3505240⟩,
  ⟨3192744,3505198⟩,
  ⟨3192695,3505155⟩,
  ⟨3192646,3505112⟩,
  ⟨3192598,3505069⟩,
  ⟨3192549,3505026⟩,
  ⟨3192500,3504983⟩,
  ⟨3192452,3504940⟩,
  ⟨3192403,3504897⟩,
  ⟨3192354,3504854⟩,
  ⟨3192305,3504811⟩,
  ⟨3192257,3504768⟩,
  ⟨3192208,3504725⟩,
  ⟨3192159,3504683⟩,
  ⟨3192111,3504640⟩
]

theorem screenA121100Block12384_12416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12384 screenA121100Boundary12416 screenA121100Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12384 screenA121100Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12416_12448 : List CellEndpoint := [
  ⟨3192062,3504597⟩,
  ⟨3192013,3504554⟩,
  ⟨3191965,3504511⟩,
  ⟨3191916,3504468⟩,
  ⟨3191867,3504425⟩,
  ⟨3191819,3504382⟩,
  ⟨3191770,3504339⟩,
  ⟨3191721,3504297⟩,
  ⟨3191673,3504254⟩,
  ⟨3191624,3504211⟩,
  ⟨3191575,3504168⟩,
  ⟨3191527,3504125⟩,
  ⟨3191478,3504082⟩,
  ⟨3191429,3504039⟩,
  ⟨3191381,3503997⟩,
  ⟨3191332,3503954⟩,
  ⟨3191283,3503911⟩,
  ⟨3191235,3503868⟩,
  ⟨3191186,3503825⟩,
  ⟨3191138,3503782⟩,
  ⟨3191089,3503740⟩,
  ⟨3191040,3503697⟩,
  ⟨3190992,3503654⟩,
  ⟨3190943,3503611⟩,
  ⟨3190894,3503568⟩,
  ⟨3190846,3503525⟩,
  ⟨3190797,3503483⟩,
  ⟨3190749,3503440⟩,
  ⟨3190700,3503397⟩,
  ⟨3190651,3503354⟩,
  ⟨3190603,3503311⟩,
  ⟨3190554,3503269⟩
]

theorem screenA121100Block12416_12448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12416 screenA121100Boundary12448 screenA121100Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12416 screenA121100Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12448_12480 : List CellEndpoint := [
  ⟨3190506,3503226⟩,
  ⟨3190457,3503183⟩,
  ⟨3190408,3503140⟩,
  ⟨3190360,3503097⟩,
  ⟨3190311,3503055⟩,
  ⟨3190263,3503012⟩,
  ⟨3190214,3502969⟩,
  ⟨3190165,3502926⟩,
  ⟨3190117,3502884⟩,
  ⟨3190068,3502841⟩,
  ⟨3190020,3502798⟩,
  ⟨3189971,3502755⟩,
  ⟨3189923,3502712⟩,
  ⟨3189874,3502670⟩,
  ⟨3189826,3502627⟩,
  ⟨3189777,3502584⟩,
  ⟨3189728,3502541⟩,
  ⟨3189680,3502499⟩,
  ⟨3189631,3502456⟩,
  ⟨3189583,3502413⟩,
  ⟨3189534,3502371⟩,
  ⟨3189486,3502328⟩,
  ⟨3189437,3502285⟩,
  ⟨3189389,3502242⟩,
  ⟨3189340,3502200⟩,
  ⟨3189292,3502157⟩,
  ⟨3189243,3502114⟩,
  ⟨3189195,3502071⟩,
  ⟨3189146,3502029⟩,
  ⟨3189098,3501986⟩,
  ⟨3189049,3501943⟩,
  ⟨3189001,3501901⟩
]

theorem screenA121100Block12448_12480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12448 screenA121100Boundary12480 screenA121100Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12448 screenA121100Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12480_12512 : List CellEndpoint := [
  ⟨3188952,3501858⟩,
  ⟨3188904,3501815⟩,
  ⟨3188855,3501773⟩,
  ⟨3188807,3501730⟩,
  ⟨3188758,3501687⟩,
  ⟨3188710,3501644⟩,
  ⟨3188661,3501602⟩,
  ⟨3188613,3501559⟩,
  ⟨3188564,3501516⟩,
  ⟨3188516,3501474⟩,
  ⟨3188467,3501431⟩,
  ⟨3188419,3501388⟩,
  ⟨3188370,3501346⟩,
  ⟨3188322,3501303⟩,
  ⟨3188273,3501260⟩,
  ⟨3188225,3501218⟩,
  ⟨3188177,3501175⟩,
  ⟨3188128,3501132⟩,
  ⟨3188080,3501090⟩,
  ⟨3188031,3501047⟩,
  ⟨3187983,3501005⟩,
  ⟨3187934,3500962⟩,
  ⟨3187886,3500919⟩,
  ⟨3187837,3500877⟩,
  ⟨3187789,3500834⟩,
  ⟨3187741,3500791⟩,
  ⟨3187692,3500749⟩,
  ⟨3187644,3500706⟩,
  ⟨3187595,3500663⟩,
  ⟨3187547,3500621⟩,
  ⟨3187498,3500578⟩,
  ⟨3187450,3500536⟩
]

theorem screenA121100Block12480_12512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12480 screenA121100Boundary12512 screenA121100Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12480 screenA121100Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12512_12544 : List CellEndpoint := [
  ⟨3187402,3500493⟩,
  ⟨3187353,3500450⟩,
  ⟨3187305,3500408⟩,
  ⟨3187256,3500365⟩,
  ⟨3187208,3500323⟩,
  ⟨3187160,3500280⟩,
  ⟨3187111,3500237⟩,
  ⟨3187063,3500195⟩,
  ⟨3187015,3500152⟩,
  ⟨3186966,3500110⟩,
  ⟨3186918,3500067⟩,
  ⟨3186869,3500025⟩,
  ⟨3186821,3499982⟩,
  ⟨3186773,3499939⟩,
  ⟨3186724,3499897⟩,
  ⟨3186676,3499854⟩,
  ⟨3186628,3499812⟩,
  ⟨3186579,3499769⟩,
  ⟨3186531,3499727⟩,
  ⟨3186483,3499684⟩,
  ⟨3186434,3499642⟩,
  ⟨3186386,3499599⟩,
  ⟨3186337,3499556⟩,
  ⟨3186289,3499514⟩,
  ⟨3186241,3499471⟩,
  ⟨3186192,3499429⟩,
  ⟨3186144,3499386⟩,
  ⟨3186096,3499344⟩,
  ⟨3186048,3499301⟩,
  ⟨3185999,3499259⟩,
  ⟨3185951,3499216⟩,
  ⟨3185903,3499174⟩
]

theorem screenA121100Block12512_12544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12512 screenA121100Boundary12544 screenA121100Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12512 screenA121100Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12544_12576 : List CellEndpoint := [
  ⟨3185854,3499131⟩,
  ⟨3185806,3499089⟩,
  ⟨3185758,3499046⟩,
  ⟨3185709,3499004⟩,
  ⟨3185661,3498961⟩,
  ⟨3185613,3498919⟩,
  ⟨3185564,3498876⟩,
  ⟨3185516,3498834⟩,
  ⟨3185468,3498791⟩,
  ⟨3185420,3498749⟩,
  ⟨3185371,3498706⟩,
  ⟨3185323,3498664⟩,
  ⟨3185275,3498621⟩,
  ⟨3185226,3498579⟩,
  ⟨3185178,3498536⟩,
  ⟨3185130,3498494⟩,
  ⟨3185082,3498451⟩,
  ⟨3185033,3498409⟩,
  ⟨3184985,3498366⟩,
  ⟨3184937,3498324⟩,
  ⟨3184889,3498282⟩,
  ⟨3184840,3498239⟩,
  ⟨3184792,3498197⟩,
  ⟨3184744,3498154⟩,
  ⟨3184696,3498112⟩,
  ⟨3184647,3498069⟩,
  ⟨3184599,3498027⟩,
  ⟨3184551,3497984⟩,
  ⟨3184503,3497942⟩,
  ⟨3184454,3497900⟩,
  ⟨3184406,3497857⟩,
  ⟨3184358,3497815⟩
]

theorem screenA121100Block12544_12576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12544 screenA121100Boundary12576 screenA121100Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12544 screenA121100Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12576_12608 : List CellEndpoint := [
  ⟨3184310,3497772⟩,
  ⟨3184261,3497730⟩,
  ⟨3184213,3497688⟩,
  ⟨3184165,3497645⟩,
  ⟨3184117,3497603⟩,
  ⟨3184068,3497560⟩,
  ⟨3184020,3497518⟩,
  ⟨3183972,3497476⟩,
  ⟨3183924,3497433⟩,
  ⟨3183876,3497391⟩,
  ⟨3183827,3497348⟩,
  ⟨3183779,3497306⟩,
  ⟨3183731,3497264⟩,
  ⟨3183683,3497221⟩,
  ⟨3183635,3497179⟩,
  ⟨3183586,3497136⟩,
  ⟨3183538,3497094⟩,
  ⟨3183490,3497052⟩,
  ⟨3183442,3497009⟩,
  ⟨3183394,3496967⟩,
  ⟨3183346,3496925⟩,
  ⟨3183297,3496882⟩,
  ⟨3183249,3496840⟩,
  ⟨3183201,3496798⟩,
  ⟨3183153,3496755⟩,
  ⟨3183105,3496713⟩,
  ⟨3183057,3496671⟩,
  ⟨3183008,3496628⟩,
  ⟨3182960,3496586⟩,
  ⟨3182912,3496544⟩,
  ⟨3182864,3496501⟩,
  ⟨3182816,3496459⟩
]

theorem screenA121100Block12576_12608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12576 screenA121100Boundary12608 screenA121100Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12576 screenA121100Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12608_12640 : List CellEndpoint := [
  ⟨3182768,3496417⟩,
  ⟨3182720,3496374⟩,
  ⟨3182671,3496332⟩,
  ⟨3182623,3496290⟩,
  ⟨3182575,3496247⟩,
  ⟨3182527,3496205⟩,
  ⟨3182479,3496163⟩,
  ⟨3182431,3496120⟩,
  ⟨3182383,3496078⟩,
  ⟨3182335,3496036⟩,
  ⟨3182287,3495993⟩,
  ⟨3182238,3495951⟩,
  ⟨3182190,3495909⟩,
  ⟨3182142,3495867⟩,
  ⟨3182094,3495824⟩,
  ⟨3182046,3495782⟩,
  ⟨3181998,3495740⟩,
  ⟨3181950,3495697⟩,
  ⟨3181902,3495655⟩,
  ⟨3181854,3495613⟩,
  ⟨3181806,3495571⟩,
  ⟨3181757,3495528⟩,
  ⟨3181709,3495486⟩,
  ⟨3181661,3495444⟩,
  ⟨3181613,3495402⟩,
  ⟨3181565,3495359⟩,
  ⟨3181517,3495317⟩,
  ⟨3181469,3495275⟩,
  ⟨3181421,3495233⟩,
  ⟨3181373,3495190⟩,
  ⟨3181325,3495148⟩,
  ⟨3181277,3495106⟩
]

theorem screenA121100Block12608_12640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12608 screenA121100Boundary12640 screenA121100Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12608 screenA121100Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12640_12672 : List CellEndpoint := [
  ⟨3181229,3495064⟩,
  ⟨3181181,3495021⟩,
  ⟨3181133,3494979⟩,
  ⟨3181085,3494937⟩,
  ⟨3181037,3494895⟩,
  ⟨3180989,3494853⟩,
  ⟨3180941,3494810⟩,
  ⟨3180893,3494768⟩,
  ⟨3180845,3494726⟩,
  ⟨3180797,3494684⟩,
  ⟨3180749,3494641⟩,
  ⟨3180701,3494599⟩,
  ⟨3180653,3494557⟩,
  ⟨3180605,3494515⟩,
  ⟨3180557,3494473⟩,
  ⟨3180509,3494431⟩,
  ⟨3180461,3494388⟩,
  ⟨3180413,3494346⟩,
  ⟨3180365,3494304⟩,
  ⟨3180317,3494262⟩,
  ⟨3180269,3494220⟩,
  ⟨3180221,3494177⟩,
  ⟨3180173,3494135⟩,
  ⟨3180125,3494093⟩,
  ⟨3180077,3494051⟩,
  ⟨3180029,3494009⟩,
  ⟨3179981,3493967⟩,
  ⟨3179933,3493924⟩,
  ⟨3179885,3493882⟩,
  ⟨3179837,3493840⟩,
  ⟨3179789,3493798⟩,
  ⟨3179741,3493756⟩
]

theorem screenA121100Block12640_12672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12640 screenA121100Boundary12672 screenA121100Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12640 screenA121100Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12672_12704 : List CellEndpoint := [
  ⟨3179693,3493714⟩,
  ⟨3179645,3493672⟩,
  ⟨3179597,3493629⟩,
  ⟨3179549,3493587⟩,
  ⟨3179501,3493545⟩,
  ⟨3179453,3493503⟩,
  ⟨3179405,3493461⟩,
  ⟨3179357,3493419⟩,
  ⟨3179309,3493377⟩,
  ⟨3179261,3493335⟩,
  ⟨3179213,3493292⟩,
  ⟨3179166,3493250⟩,
  ⟨3179118,3493208⟩,
  ⟨3179070,3493166⟩,
  ⟨3179022,3493124⟩,
  ⟨3178974,3493082⟩,
  ⟨3178926,3493040⟩,
  ⟨3178878,3492998⟩,
  ⟨3178830,3492956⟩,
  ⟨3178782,3492914⟩,
  ⟨3178734,3492872⟩,
  ⟨3178686,3492829⟩,
  ⟨3178639,3492787⟩,
  ⟨3178591,3492745⟩,
  ⟨3178543,3492703⟩,
  ⟨3178495,3492661⟩,
  ⟨3178447,3492619⟩,
  ⟨3178399,3492577⟩,
  ⟨3178351,3492535⟩,
  ⟨3178303,3492493⟩,
  ⟨3178255,3492451⟩,
  ⟨3178208,3492409⟩
]

theorem screenA121100Block12672_12704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12672 screenA121100Boundary12704 screenA121100Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12672 screenA121100Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12704_12736 : List CellEndpoint := [
  ⟨3178160,3492367⟩,
  ⟨3178112,3492325⟩,
  ⟨3178064,3492283⟩,
  ⟨3178016,3492241⟩,
  ⟨3177968,3492199⟩,
  ⟨3177920,3492157⟩,
  ⟨3177873,3492115⟩,
  ⟨3177825,3492073⟩,
  ⟨3177777,3492030⟩,
  ⟨3177729,3491988⟩,
  ⟨3177681,3491946⟩,
  ⟨3177633,3491904⟩,
  ⟨3177585,3491862⟩,
  ⟨3177538,3491820⟩,
  ⟨3177490,3491778⟩,
  ⟨3177442,3491736⟩,
  ⟨3177394,3491694⟩,
  ⟨3177346,3491652⟩,
  ⟨3177298,3491610⟩,
  ⟨3177251,3491568⟩,
  ⟨3177203,3491526⟩,
  ⟨3177155,3491484⟩,
  ⟨3177107,3491442⟩,
  ⟨3177059,3491400⟩,
  ⟨3177012,3491358⟩,
  ⟨3176964,3491317⟩,
  ⟨3176916,3491275⟩,
  ⟨3176868,3491233⟩,
  ⟨3176820,3491191⟩,
  ⟨3176773,3491149⟩,
  ⟨3176725,3491107⟩,
  ⟨3176677,3491065⟩
]

theorem screenA121100Block12704_12736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12704 screenA121100Boundary12736 screenA121100Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12704 screenA121100Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12736_12768 : List CellEndpoint := [
  ⟨3176629,3491023⟩,
  ⟨3176582,3490981⟩,
  ⟨3176534,3490939⟩,
  ⟨3176486,3490897⟩,
  ⟨3176438,3490855⟩,
  ⟨3176391,3490813⟩,
  ⟨3176343,3490771⟩,
  ⟨3176295,3490729⟩,
  ⟨3176247,3490687⟩,
  ⟨3176199,3490645⟩,
  ⟨3176152,3490603⟩,
  ⟨3176104,3490561⟩,
  ⟨3176056,3490519⟩,
  ⟨3176008,3490478⟩,
  ⟨3175961,3490436⟩,
  ⟨3175913,3490394⟩,
  ⟨3175865,3490352⟩,
  ⟨3175818,3490310⟩,
  ⟨3175770,3490268⟩,
  ⟨3175722,3490226⟩,
  ⟨3175674,3490184⟩,
  ⟨3175627,3490142⟩,
  ⟨3175579,3490100⟩,
  ⟨3175531,3490059⟩,
  ⟨3175483,3490017⟩,
  ⟨3175436,3489975⟩,
  ⟨3175388,3489933⟩,
  ⟨3175340,3489891⟩,
  ⟨3175293,3489849⟩,
  ⟨3175245,3489807⟩,
  ⟨3175197,3489765⟩,
  ⟨3175149,3489724⟩
]

theorem screenA121100Block12736_12768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12736 screenA121100Boundary12768 screenA121100Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12736 screenA121100Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12768_12800 : List CellEndpoint := [
  ⟨3175102,3489682⟩,
  ⟨3175054,3489640⟩,
  ⟨3175006,3489598⟩,
  ⟨3174959,3489556⟩,
  ⟨3174911,3489514⟩,
  ⟨3174863,3489472⟩,
  ⟨3174816,3489431⟩,
  ⟨3174768,3489389⟩,
  ⟨3174720,3489347⟩,
  ⟨3174673,3489305⟩,
  ⟨3174625,3489263⟩,
  ⟨3174577,3489221⟩,
  ⟨3174530,3489179⟩,
  ⟨3174482,3489138⟩,
  ⟨3174434,3489096⟩,
  ⟨3174387,3489054⟩,
  ⟨3174339,3489012⟩,
  ⟨3174291,3488970⟩,
  ⟨3174244,3488929⟩,
  ⟨3174196,3488887⟩,
  ⟨3174149,3488845⟩,
  ⟨3174101,3488803⟩,
  ⟨3174053,3488761⟩,
  ⟨3174006,3488720⟩,
  ⟨3173958,3488678⟩,
  ⟨3173910,3488636⟩,
  ⟨3173863,3488594⟩,
  ⟨3173815,3488552⟩,
  ⟨3173768,3488511⟩,
  ⟨3173720,3488469⟩,
  ⟨3173672,3488427⟩,
  ⟨3173625,3488385⟩
]

theorem screenA121100Block12768_12800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12768 screenA121100Boundary12800 screenA121100Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12768 screenA121100Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12288_12352 : List CellEndpoint := screenA121100Rows12288_12320++screenA121100Rows12320_12352
theorem screenA121100Block12288_12352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary12352 screenA121100Rows12288_12352 :=
  screenA121100Block12288_12320.append screenA121100Block12320_12352

def screenA121100Rows12352_12416 : List CellEndpoint := screenA121100Rows12352_12384++screenA121100Rows12384_12416
theorem screenA121100Block12352_12416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12352 screenA121100Boundary12416 screenA121100Rows12352_12416 :=
  screenA121100Block12352_12384.append screenA121100Block12384_12416

def screenA121100Rows12288_12416 : List CellEndpoint := screenA121100Rows12288_12352++screenA121100Rows12352_12416
theorem screenA121100Block12288_12416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary12416 screenA121100Rows12288_12416 :=
  screenA121100Block12288_12352.append screenA121100Block12352_12416

def screenA121100Rows12416_12480 : List CellEndpoint := screenA121100Rows12416_12448++screenA121100Rows12448_12480
theorem screenA121100Block12416_12480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12416 screenA121100Boundary12480 screenA121100Rows12416_12480 :=
  screenA121100Block12416_12448.append screenA121100Block12448_12480

def screenA121100Rows12480_12544 : List CellEndpoint := screenA121100Rows12480_12512++screenA121100Rows12512_12544
theorem screenA121100Block12480_12544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12480 screenA121100Boundary12544 screenA121100Rows12480_12544 :=
  screenA121100Block12480_12512.append screenA121100Block12512_12544

def screenA121100Rows12416_12544 : List CellEndpoint := screenA121100Rows12416_12480++screenA121100Rows12480_12544
theorem screenA121100Block12416_12544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12416 screenA121100Boundary12544 screenA121100Rows12416_12544 :=
  screenA121100Block12416_12480.append screenA121100Block12480_12544

def screenA121100Rows12288_12544 : List CellEndpoint := screenA121100Rows12288_12416++screenA121100Rows12416_12544
theorem screenA121100Block12288_12544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary12544 screenA121100Rows12288_12544 :=
  screenA121100Block12288_12416.append screenA121100Block12416_12544

def screenA121100Rows12544_12608 : List CellEndpoint := screenA121100Rows12544_12576++screenA121100Rows12576_12608
theorem screenA121100Block12544_12608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12544 screenA121100Boundary12608 screenA121100Rows12544_12608 :=
  screenA121100Block12544_12576.append screenA121100Block12576_12608

def screenA121100Rows12608_12672 : List CellEndpoint := screenA121100Rows12608_12640++screenA121100Rows12640_12672
theorem screenA121100Block12608_12672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12608 screenA121100Boundary12672 screenA121100Rows12608_12672 :=
  screenA121100Block12608_12640.append screenA121100Block12640_12672

def screenA121100Rows12544_12672 : List CellEndpoint := screenA121100Rows12544_12608++screenA121100Rows12608_12672
theorem screenA121100Block12544_12672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12544 screenA121100Boundary12672 screenA121100Rows12544_12672 :=
  screenA121100Block12544_12608.append screenA121100Block12608_12672

def screenA121100Rows12672_12736 : List CellEndpoint := screenA121100Rows12672_12704++screenA121100Rows12704_12736
theorem screenA121100Block12672_12736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12672 screenA121100Boundary12736 screenA121100Rows12672_12736 :=
  screenA121100Block12672_12704.append screenA121100Block12704_12736

def screenA121100Rows12736_12800 : List CellEndpoint := screenA121100Rows12736_12768++screenA121100Rows12768_12800
theorem screenA121100Block12736_12800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12736 screenA121100Boundary12800 screenA121100Rows12736_12800 :=
  screenA121100Block12736_12768.append screenA121100Block12768_12800

def screenA121100Rows12672_12800 : List CellEndpoint := screenA121100Rows12672_12736++screenA121100Rows12736_12800
theorem screenA121100Block12672_12800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12672 screenA121100Boundary12800 screenA121100Rows12672_12800 :=
  screenA121100Block12672_12736.append screenA121100Block12736_12800

def screenA121100Rows12544_12800 : List CellEndpoint := screenA121100Rows12544_12672++screenA121100Rows12672_12800
theorem screenA121100Block12544_12800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12544 screenA121100Boundary12800 screenA121100Rows12544_12800 :=
  screenA121100Block12544_12672.append screenA121100Block12672_12800

def screenA121100Rows12288_12800 : List CellEndpoint := screenA121100Rows12288_12544++screenA121100Rows12544_12800
theorem screenA121100Block12288_12800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary12800 screenA121100Rows12288_12800 :=
  screenA121100Block12288_12544.append screenA121100Block12544_12800

end V8.RealModel.ScreenGrid
