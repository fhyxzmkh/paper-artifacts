import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows09216_09248 : List CellEndpoint := [
  ⟨3425181,3715376⟩,
  ⟨3425121,3715322⟩,
  ⟨3425061,3715267⟩,
  ⟨3425001,3715212⟩,
  ⟨3424941,3715157⟩,
  ⟨3424881,3715102⟩,
  ⟨3424821,3715047⟩,
  ⟨3424761,3714993⟩,
  ⟨3424701,3714938⟩,
  ⟨3424641,3714883⟩,
  ⟨3424581,3714828⟩,
  ⟨3424521,3714773⟩,
  ⟨3424461,3714718⟩,
  ⟨3424401,3714664⟩,
  ⟨3424341,3714609⟩,
  ⟨3424281,3714554⟩,
  ⟨3424221,3714499⟩,
  ⟨3424161,3714444⟩,
  ⟨3424101,3714390⟩,
  ⟨3424041,3714335⟩,
  ⟨3423981,3714280⟩,
  ⟨3423921,3714225⟩,
  ⟨3423861,3714171⟩,
  ⟨3423801,3714116⟩,
  ⟨3423741,3714061⟩,
  ⟨3423681,3714006⟩,
  ⟨3423621,3713952⟩,
  ⟨3423561,3713897⟩,
  ⟨3423501,3713842⟩,
  ⟨3423441,3713787⟩,
  ⟨3423381,3713733⟩,
  ⟨3423321,3713678⟩
]

theorem screenA148300Block09216_09248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary09248 screenA148300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9216 screenA148300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09248_09280 : List CellEndpoint := [
  ⟨3423261,3713623⟩,
  ⟨3423201,3713569⟩,
  ⟨3423141,3713514⟩,
  ⟨3423082,3713459⟩,
  ⟨3423022,3713405⟩,
  ⟨3422962,3713350⟩,
  ⟨3422902,3713295⟩,
  ⟨3422842,3713241⟩,
  ⟨3422782,3713186⟩,
  ⟨3422722,3713131⟩,
  ⟨3422662,3713077⟩,
  ⟨3422602,3713022⟩,
  ⟨3422543,3712967⟩,
  ⟨3422483,3712913⟩,
  ⟨3422423,3712858⟩,
  ⟨3422363,3712803⟩,
  ⟨3422303,3712749⟩,
  ⟨3422243,3712694⟩,
  ⟨3422184,3712639⟩,
  ⟨3422124,3712585⟩,
  ⟨3422064,3712530⟩,
  ⟨3422004,3712476⟩,
  ⟨3421944,3712421⟩,
  ⟨3421884,3712367⟩,
  ⟨3421825,3712312⟩,
  ⟨3421765,3712257⟩,
  ⟨3421705,3712203⟩,
  ⟨3421645,3712148⟩,
  ⟨3421585,3712094⟩,
  ⟨3421526,3712039⟩,
  ⟨3421466,3711985⟩,
  ⟨3421406,3711930⟩
]

theorem screenA148300Block09248_09280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09248 screenA148300Boundary09280 screenA148300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9248 screenA148300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09280_09312 : List CellEndpoint := [
  ⟨3421346,3711875⟩,
  ⟨3421287,3711821⟩,
  ⟨3421227,3711766⟩,
  ⟨3421167,3711712⟩,
  ⟨3421107,3711657⟩,
  ⟨3421048,3711603⟩,
  ⟨3420988,3711548⟩,
  ⟨3420928,3711494⟩,
  ⟨3420868,3711439⟩,
  ⟨3420809,3711385⟩,
  ⟨3420749,3711330⟩,
  ⟨3420689,3711276⟩,
  ⟨3420630,3711221⟩,
  ⟨3420570,3711167⟩,
  ⟨3420510,3711112⟩,
  ⟨3420451,3711058⟩,
  ⟨3420391,3711004⟩,
  ⟨3420331,3710949⟩,
  ⟨3420272,3710895⟩,
  ⟨3420212,3710840⟩,
  ⟨3420152,3710786⟩,
  ⟨3420093,3710731⟩,
  ⟨3420033,3710677⟩,
  ⟨3419973,3710622⟩,
  ⟨3419914,3710568⟩,
  ⟨3419854,3710514⟩,
  ⟨3419794,3710459⟩,
  ⟨3419735,3710405⟩,
  ⟨3419675,3710350⟩,
  ⟨3419615,3710296⟩,
  ⟨3419556,3710242⟩,
  ⟨3419496,3710187⟩
]

theorem screenA148300Block09280_09312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09280 screenA148300Boundary09312 screenA148300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9280 screenA148300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09312_09344 : List CellEndpoint := [
  ⟨3419437,3710133⟩,
  ⟨3419377,3710079⟩,
  ⟨3419317,3710024⟩,
  ⟨3419258,3709970⟩,
  ⟨3419198,3709915⟩,
  ⟨3419139,3709861⟩,
  ⟨3419079,3709807⟩,
  ⟨3419020,3709752⟩,
  ⟨3418960,3709698⟩,
  ⟨3418901,3709644⟩,
  ⟨3418841,3709589⟩,
  ⟨3418781,3709535⟩,
  ⟨3418722,3709481⟩,
  ⟨3418662,3709426⟩,
  ⟨3418603,3709372⟩,
  ⟨3418543,3709318⟩,
  ⟨3418484,3709264⟩,
  ⟨3418424,3709209⟩,
  ⟨3418365,3709155⟩,
  ⟨3418305,3709101⟩,
  ⟨3418246,3709046⟩,
  ⟨3418186,3708992⟩,
  ⟨3418127,3708938⟩,
  ⟨3418067,3708884⟩,
  ⟨3418008,3708829⟩,
  ⟨3417948,3708775⟩,
  ⟨3417889,3708721⟩,
  ⟨3417830,3708667⟩,
  ⟨3417770,3708612⟩,
  ⟨3417711,3708558⟩,
  ⟨3417651,3708504⟩,
  ⟨3417592,3708450⟩
]

theorem screenA148300Block09312_09344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09312 screenA148300Boundary09344 screenA148300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9312 screenA148300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09344_09376 : List CellEndpoint := [
  ⟨3417532,3708396⟩,
  ⟨3417473,3708341⟩,
  ⟨3417413,3708287⟩,
  ⟨3417354,3708233⟩,
  ⟨3417295,3708179⟩,
  ⟨3417235,3708125⟩,
  ⟨3417176,3708070⟩,
  ⟨3417116,3708016⟩,
  ⟨3417057,3707962⟩,
  ⟨3416998,3707908⟩,
  ⟨3416938,3707854⟩,
  ⟨3416879,3707800⟩,
  ⟨3416820,3707745⟩,
  ⟨3416760,3707691⟩,
  ⟨3416701,3707637⟩,
  ⟨3416641,3707583⟩,
  ⟨3416582,3707529⟩,
  ⟨3416523,3707475⟩,
  ⟨3416463,3707421⟩,
  ⟨3416404,3707367⟩,
  ⟨3416345,3707312⟩,
  ⟨3416285,3707258⟩,
  ⟨3416226,3707204⟩,
  ⟨3416167,3707150⟩,
  ⟨3416107,3707096⟩,
  ⟨3416048,3707042⟩,
  ⟨3415989,3706988⟩,
  ⟨3415929,3706934⟩,
  ⟨3415870,3706880⟩,
  ⟨3415811,3706826⟩,
  ⟨3415752,3706772⟩,
  ⟨3415692,3706718⟩
]

theorem screenA148300Block09344_09376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09344 screenA148300Boundary09376 screenA148300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9344 screenA148300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09376_09408 : List CellEndpoint := [
  ⟨3415633,3706663⟩,
  ⟨3415574,3706609⟩,
  ⟨3415514,3706555⟩,
  ⟨3415455,3706501⟩,
  ⟨3415396,3706447⟩,
  ⟨3415337,3706393⟩,
  ⟨3415277,3706339⟩,
  ⟨3415218,3706285⟩,
  ⟨3415159,3706231⟩,
  ⟨3415100,3706177⟩,
  ⟨3415041,3706123⟩,
  ⟨3414981,3706069⟩,
  ⟨3414922,3706015⟩,
  ⟨3414863,3705961⟩,
  ⟨3414804,3705907⟩,
  ⟨3414745,3705853⟩,
  ⟨3414685,3705799⟩,
  ⟨3414626,3705745⟩,
  ⟨3414567,3705691⟩,
  ⟨3414508,3705637⟩,
  ⟨3414449,3705584⟩,
  ⟨3414389,3705530⟩,
  ⟨3414330,3705476⟩,
  ⟨3414271,3705422⟩,
  ⟨3414212,3705368⟩,
  ⟨3414153,3705314⟩,
  ⟨3414094,3705260⟩,
  ⟨3414034,3705206⟩,
  ⟨3413975,3705152⟩,
  ⟨3413916,3705098⟩,
  ⟨3413857,3705044⟩,
  ⟨3413798,3704990⟩
]

theorem screenA148300Block09376_09408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09376 screenA148300Boundary09408 screenA148300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9376 screenA148300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09408_09440 : List CellEndpoint := [
  ⟨3413739,3704937⟩,
  ⟨3413680,3704883⟩,
  ⟨3413621,3704829⟩,
  ⟨3413562,3704775⟩,
  ⟨3413502,3704721⟩,
  ⟨3413443,3704667⟩,
  ⟨3413384,3704613⟩,
  ⟨3413325,3704559⟩,
  ⟨3413266,3704506⟩,
  ⟨3413207,3704452⟩,
  ⟨3413148,3704398⟩,
  ⟨3413089,3704344⟩,
  ⟨3413030,3704290⟩,
  ⟨3412971,3704236⟩,
  ⟨3412912,3704183⟩,
  ⟨3412853,3704129⟩,
  ⟨3412794,3704075⟩,
  ⟨3412735,3704021⟩,
  ⟨3412676,3703967⟩,
  ⟨3412617,3703914⟩,
  ⟨3412558,3703860⟩,
  ⟨3412499,3703806⟩,
  ⟨3412440,3703752⟩,
  ⟨3412381,3703699⟩,
  ⟨3412322,3703645⟩,
  ⟨3412263,3703591⟩,
  ⟨3412204,3703537⟩,
  ⟨3412145,3703483⟩,
  ⟨3412086,3703430⟩,
  ⟨3412027,3703376⟩,
  ⟨3411968,3703322⟩,
  ⟨3411909,3703269⟩
]

theorem screenA148300Block09408_09440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09408 screenA148300Boundary09440 screenA148300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9408 screenA148300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09440_09472 : List CellEndpoint := [
  ⟨3411850,3703215⟩,
  ⟨3411791,3703161⟩,
  ⟨3411732,3703107⟩,
  ⟨3411673,3703054⟩,
  ⟨3411614,3703000⟩,
  ⟨3411555,3702946⟩,
  ⟨3411496,3702893⟩,
  ⟨3411437,3702839⟩,
  ⟨3411378,3702785⟩,
  ⟨3411320,3702731⟩,
  ⟨3411261,3702678⟩,
  ⟨3411202,3702624⟩,
  ⟨3411143,3702570⟩,
  ⟨3411084,3702517⟩,
  ⟨3411025,3702463⟩,
  ⟨3410966,3702409⟩,
  ⟨3410907,3702356⟩,
  ⟨3410848,3702302⟩,
  ⟨3410789,3702249⟩,
  ⟨3410731,3702195⟩,
  ⟨3410672,3702141⟩,
  ⟨3410613,3702088⟩,
  ⟨3410554,3702034⟩,
  ⟨3410495,3701980⟩,
  ⟨3410436,3701927⟩,
  ⟨3410378,3701873⟩,
  ⟨3410319,3701820⟩,
  ⟨3410260,3701766⟩,
  ⟨3410201,3701712⟩,
  ⟨3410142,3701659⟩,
  ⟨3410083,3701605⟩,
  ⟨3410025,3701552⟩
]

theorem screenA148300Block09440_09472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09440 screenA148300Boundary09472 screenA148300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9440 screenA148300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09472_09504 : List CellEndpoint := [
  ⟨3409966,3701498⟩,
  ⟨3409907,3701445⟩,
  ⟨3409848,3701391⟩,
  ⟨3409789,3701337⟩,
  ⟨3409731,3701284⟩,
  ⟨3409672,3701230⟩,
  ⟨3409613,3701177⟩,
  ⟨3409554,3701123⟩,
  ⟨3409496,3701070⟩,
  ⟨3409437,3701016⟩,
  ⟨3409378,3700963⟩,
  ⟨3409319,3700909⟩,
  ⟨3409261,3700856⟩,
  ⟨3409202,3700802⟩,
  ⟨3409143,3700749⟩,
  ⟨3409084,3700695⟩,
  ⟨3409026,3700642⟩,
  ⟨3408967,3700588⟩,
  ⟨3408908,3700535⟩,
  ⟨3408850,3700481⟩,
  ⟨3408791,3700428⟩,
  ⟨3408732,3700374⟩,
  ⟨3408673,3700321⟩,
  ⟨3408615,3700267⟩,
  ⟨3408556,3700214⟩,
  ⟨3408497,3700161⟩,
  ⟨3408439,3700107⟩,
  ⟨3408380,3700054⟩,
  ⟨3408321,3700000⟩,
  ⟨3408263,3699947⟩,
  ⟨3408204,3699893⟩,
  ⟨3408145,3699840⟩
]

theorem screenA148300Block09472_09504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09472 screenA148300Boundary09504 screenA148300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9472 screenA148300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09504_09536 : List CellEndpoint := [
  ⟨3408087,3699787⟩,
  ⟨3408028,3699733⟩,
  ⟨3407969,3699680⟩,
  ⟨3407911,3699626⟩,
  ⟨3407852,3699573⟩,
  ⟨3407794,3699520⟩,
  ⟨3407735,3699466⟩,
  ⟨3407676,3699413⟩,
  ⟨3407618,3699359⟩,
  ⟨3407559,3699306⟩,
  ⟨3407501,3699253⟩,
  ⟨3407442,3699199⟩,
  ⟨3407383,3699146⟩,
  ⟨3407325,3699093⟩,
  ⟨3407266,3699039⟩,
  ⟨3407208,3698986⟩,
  ⟨3407149,3698933⟩,
  ⟨3407091,3698879⟩,
  ⟨3407032,3698826⟩,
  ⟨3406974,3698773⟩,
  ⟨3406915,3698719⟩,
  ⟨3406856,3698666⟩,
  ⟨3406798,3698613⟩,
  ⟨3406739,3698560⟩,
  ⟨3406681,3698506⟩,
  ⟨3406622,3698453⟩,
  ⟨3406564,3698400⟩,
  ⟨3406505,3698346⟩,
  ⟨3406447,3698293⟩,
  ⟨3406388,3698240⟩,
  ⟨3406330,3698187⟩,
  ⟨3406271,3698133⟩
]

theorem screenA148300Block09504_09536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09504 screenA148300Boundary09536 screenA148300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9504 screenA148300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09536_09568 : List CellEndpoint := [
  ⟨3406213,3698080⟩,
  ⟨3406154,3698027⟩,
  ⟨3406096,3697974⟩,
  ⟨3406037,3697920⟩,
  ⟨3405979,3697867⟩,
  ⟨3405921,3697814⟩,
  ⟨3405862,3697761⟩,
  ⟨3405804,3697707⟩,
  ⟨3405745,3697654⟩,
  ⟨3405687,3697601⟩,
  ⟨3405628,3697548⟩,
  ⟨3405570,3697495⟩,
  ⟨3405511,3697441⟩,
  ⟨3405453,3697388⟩,
  ⟨3405395,3697335⟩,
  ⟨3405336,3697282⟩,
  ⟨3405278,3697229⟩,
  ⟨3405219,3697176⟩,
  ⟨3405161,3697122⟩,
  ⟨3405103,3697069⟩,
  ⟨3405044,3697016⟩,
  ⟨3404986,3696963⟩,
  ⟨3404927,3696910⟩,
  ⟨3404869,3696857⟩,
  ⟨3404811,3696804⟩,
  ⟨3404752,3696750⟩,
  ⟨3404694,3696697⟩,
  ⟨3404636,3696644⟩,
  ⟨3404577,3696591⟩,
  ⟨3404519,3696538⟩,
  ⟨3404461,3696485⟩,
  ⟨3404402,3696432⟩
]

theorem screenA148300Block09536_09568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09536 screenA148300Boundary09568 screenA148300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9536 screenA148300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09568_09600 : List CellEndpoint := [
  ⟨3404344,3696379⟩,
  ⟨3404286,3696326⟩,
  ⟨3404227,3696272⟩,
  ⟨3404169,3696219⟩,
  ⟨3404111,3696166⟩,
  ⟨3404052,3696113⟩,
  ⟨3403994,3696060⟩,
  ⟨3403936,3696007⟩,
  ⟨3403877,3695954⟩,
  ⟨3403819,3695901⟩,
  ⟨3403761,3695848⟩,
  ⟨3403703,3695795⟩,
  ⟨3403644,3695742⟩,
  ⟨3403586,3695689⟩,
  ⟨3403528,3695636⟩,
  ⟨3403469,3695583⟩,
  ⟨3403411,3695530⟩,
  ⟨3403353,3695477⟩,
  ⟨3403295,3695424⟩,
  ⟨3403236,3695371⟩,
  ⟨3403178,3695318⟩,
  ⟨3403120,3695265⟩,
  ⟨3403062,3695212⟩,
  ⟨3403003,3695159⟩,
  ⟨3402945,3695106⟩,
  ⟨3402887,3695053⟩,
  ⟨3402829,3695000⟩,
  ⟨3402771,3694947⟩,
  ⟨3402712,3694894⟩,
  ⟨3402654,3694841⟩,
  ⟨3402596,3694788⟩,
  ⟨3402538,3694735⟩
]

theorem screenA148300Block09568_09600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09568 screenA148300Boundary09600 screenA148300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9568 screenA148300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09600_09632 : List CellEndpoint := [
  ⟨3402480,3694682⟩,
  ⟨3402421,3694629⟩,
  ⟨3402363,3694576⟩,
  ⟨3402305,3694523⟩,
  ⟨3402247,3694470⟩,
  ⟨3402189,3694417⟩,
  ⟨3402131,3694365⟩,
  ⟨3402073,3694312⟩,
  ⟨3402014,3694259⟩,
  ⟨3401956,3694206⟩,
  ⟨3401898,3694153⟩,
  ⟨3401840,3694100⟩,
  ⟨3401782,3694047⟩,
  ⟨3401724,3693994⟩,
  ⟨3401666,3693941⟩,
  ⟨3401608,3693889⟩,
  ⟨3401549,3693836⟩,
  ⟨3401491,3693783⟩,
  ⟨3401433,3693730⟩,
  ⟨3401375,3693677⟩,
  ⟨3401317,3693624⟩,
  ⟨3401259,3693571⟩,
  ⟨3401201,3693519⟩,
  ⟨3401143,3693466⟩,
  ⟨3401085,3693413⟩,
  ⟨3401027,3693360⟩,
  ⟨3400969,3693307⟩,
  ⟨3400911,3693255⟩,
  ⟨3400853,3693202⟩,
  ⟨3400795,3693149⟩,
  ⟨3400737,3693096⟩,
  ⟨3400678,3693043⟩
]

theorem screenA148300Block09600_09632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09600 screenA148300Boundary09632 screenA148300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9600 screenA148300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09632_09664 : List CellEndpoint := [
  ⟨3400620,3692991⟩,
  ⟨3400562,3692938⟩,
  ⟨3400504,3692885⟩,
  ⟨3400446,3692832⟩,
  ⟨3400388,3692779⟩,
  ⟨3400330,3692727⟩,
  ⟨3400272,3692674⟩,
  ⟨3400214,3692621⟩,
  ⟨3400156,3692568⟩,
  ⟨3400098,3692516⟩,
  ⟨3400040,3692463⟩,
  ⟨3399983,3692410⟩,
  ⟨3399925,3692357⟩,
  ⟨3399867,3692305⟩,
  ⟨3399809,3692252⟩,
  ⟨3399751,3692199⟩,
  ⟨3399693,3692147⟩,
  ⟨3399635,3692094⟩,
  ⟨3399577,3692041⟩,
  ⟨3399519,3691989⟩,
  ⟨3399461,3691936⟩,
  ⟨3399403,3691883⟩,
  ⟨3399345,3691830⟩,
  ⟨3399287,3691778⟩,
  ⟨3399229,3691725⟩,
  ⟨3399171,3691672⟩,
  ⟨3399114,3691620⟩,
  ⟨3399056,3691567⟩,
  ⟨3398998,3691514⟩,
  ⟨3398940,3691462⟩,
  ⟨3398882,3691409⟩,
  ⟨3398824,3691357⟩
]

theorem screenA148300Block09632_09664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09632 screenA148300Boundary09664 screenA148300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9632 screenA148300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09664_09696 : List CellEndpoint := [
  ⟨3398766,3691304⟩,
  ⟨3398708,3691251⟩,
  ⟨3398651,3691199⟩,
  ⟨3398593,3691146⟩,
  ⟨3398535,3691093⟩,
  ⟨3398477,3691041⟩,
  ⟨3398419,3690988⟩,
  ⟨3398361,3690936⟩,
  ⟨3398303,3690883⟩,
  ⟨3398246,3690830⟩,
  ⟨3398188,3690778⟩,
  ⟨3398130,3690725⟩,
  ⟨3398072,3690673⟩,
  ⟨3398014,3690620⟩,
  ⟨3397957,3690568⟩,
  ⟨3397899,3690515⟩,
  ⟨3397841,3690462⟩,
  ⟨3397783,3690410⟩,
  ⟨3397725,3690357⟩,
  ⟨3397667,3690305⟩,
  ⟨3397610,3690252⟩,
  ⟨3397552,3690200⟩,
  ⟨3397494,3690147⟩,
  ⟨3397436,3690095⟩,
  ⟨3397379,3690042⟩,
  ⟨3397321,3689990⟩,
  ⟨3397263,3689937⟩,
  ⟨3397205,3689885⟩,
  ⟨3397148,3689832⟩,
  ⟨3397090,3689780⟩,
  ⟨3397032,3689727⟩,
  ⟨3396974,3689675⟩
]

theorem screenA148300Block09664_09696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09664 screenA148300Boundary09696 screenA148300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9664 screenA148300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09696_09728 : List CellEndpoint := [
  ⟨3396917,3689622⟩,
  ⟨3396859,3689570⟩,
  ⟨3396801,3689517⟩,
  ⟨3396743,3689465⟩,
  ⟨3396686,3689412⟩,
  ⟨3396628,3689360⟩,
  ⟨3396570,3689307⟩,
  ⟨3396513,3689255⟩,
  ⟨3396455,3689203⟩,
  ⟨3396397,3689150⟩,
  ⟨3396340,3689098⟩,
  ⟨3396282,3689045⟩,
  ⟨3396224,3688993⟩,
  ⟨3396167,3688940⟩,
  ⟨3396109,3688888⟩,
  ⟨3396051,3688836⟩,
  ⟨3395994,3688783⟩,
  ⟨3395936,3688731⟩,
  ⟨3395878,3688678⟩,
  ⟨3395821,3688626⟩,
  ⟨3395763,3688574⟩,
  ⟨3395705,3688521⟩,
  ⟨3395648,3688469⟩,
  ⟨3395590,3688416⟩,
  ⟨3395533,3688364⟩,
  ⟨3395475,3688312⟩,
  ⟨3395417,3688259⟩,
  ⟨3395360,3688207⟩,
  ⟨3395302,3688155⟩,
  ⟨3395245,3688102⟩,
  ⟨3395187,3688050⟩,
  ⟨3395129,3687998⟩
]

theorem screenA148300Block09696_09728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09696 screenA148300Boundary09728 screenA148300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9696 screenA148300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09216_09280 : List CellEndpoint := screenA148300Rows09216_09248++screenA148300Rows09248_09280
theorem screenA148300Block09216_09280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary09280 screenA148300Rows09216_09280 :=
  screenA148300Block09216_09248.append screenA148300Block09248_09280

def screenA148300Rows09280_09344 : List CellEndpoint := screenA148300Rows09280_09312++screenA148300Rows09312_09344
theorem screenA148300Block09280_09344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09280 screenA148300Boundary09344 screenA148300Rows09280_09344 :=
  screenA148300Block09280_09312.append screenA148300Block09312_09344

def screenA148300Rows09216_09344 : List CellEndpoint := screenA148300Rows09216_09280++screenA148300Rows09280_09344
theorem screenA148300Block09216_09344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary09344 screenA148300Rows09216_09344 :=
  screenA148300Block09216_09280.append screenA148300Block09280_09344

def screenA148300Rows09344_09408 : List CellEndpoint := screenA148300Rows09344_09376++screenA148300Rows09376_09408
theorem screenA148300Block09344_09408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09344 screenA148300Boundary09408 screenA148300Rows09344_09408 :=
  screenA148300Block09344_09376.append screenA148300Block09376_09408

def screenA148300Rows09408_09472 : List CellEndpoint := screenA148300Rows09408_09440++screenA148300Rows09440_09472
theorem screenA148300Block09408_09472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09408 screenA148300Boundary09472 screenA148300Rows09408_09472 :=
  screenA148300Block09408_09440.append screenA148300Block09440_09472

def screenA148300Rows09344_09472 : List CellEndpoint := screenA148300Rows09344_09408++screenA148300Rows09408_09472
theorem screenA148300Block09344_09472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09344 screenA148300Boundary09472 screenA148300Rows09344_09472 :=
  screenA148300Block09344_09408.append screenA148300Block09408_09472

def screenA148300Rows09216_09472 : List CellEndpoint := screenA148300Rows09216_09344++screenA148300Rows09344_09472
theorem screenA148300Block09216_09472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary09472 screenA148300Rows09216_09472 :=
  screenA148300Block09216_09344.append screenA148300Block09344_09472

def screenA148300Rows09472_09536 : List CellEndpoint := screenA148300Rows09472_09504++screenA148300Rows09504_09536
theorem screenA148300Block09472_09536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09472 screenA148300Boundary09536 screenA148300Rows09472_09536 :=
  screenA148300Block09472_09504.append screenA148300Block09504_09536

def screenA148300Rows09536_09600 : List CellEndpoint := screenA148300Rows09536_09568++screenA148300Rows09568_09600
theorem screenA148300Block09536_09600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09536 screenA148300Boundary09600 screenA148300Rows09536_09600 :=
  screenA148300Block09536_09568.append screenA148300Block09568_09600

def screenA148300Rows09472_09600 : List CellEndpoint := screenA148300Rows09472_09536++screenA148300Rows09536_09600
theorem screenA148300Block09472_09600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09472 screenA148300Boundary09600 screenA148300Rows09472_09600 :=
  screenA148300Block09472_09536.append screenA148300Block09536_09600

def screenA148300Rows09600_09664 : List CellEndpoint := screenA148300Rows09600_09632++screenA148300Rows09632_09664
theorem screenA148300Block09600_09664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09600 screenA148300Boundary09664 screenA148300Rows09600_09664 :=
  screenA148300Block09600_09632.append screenA148300Block09632_09664

def screenA148300Rows09664_09728 : List CellEndpoint := screenA148300Rows09664_09696++screenA148300Rows09696_09728
theorem screenA148300Block09664_09728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09664 screenA148300Boundary09728 screenA148300Rows09664_09728 :=
  screenA148300Block09664_09696.append screenA148300Block09696_09728

def screenA148300Rows09600_09728 : List CellEndpoint := screenA148300Rows09600_09664++screenA148300Rows09664_09728
theorem screenA148300Block09600_09728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09600 screenA148300Boundary09728 screenA148300Rows09600_09728 :=
  screenA148300Block09600_09664.append screenA148300Block09664_09728

def screenA148300Rows09472_09728 : List CellEndpoint := screenA148300Rows09472_09600++screenA148300Rows09600_09728
theorem screenA148300Block09472_09728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09472 screenA148300Boundary09728 screenA148300Rows09472_09728 :=
  screenA148300Block09472_09600.append screenA148300Block09600_09728

def screenA148300Rows09216_09728 : List CellEndpoint := screenA148300Rows09216_09472++screenA148300Rows09472_09728
theorem screenA148300Block09216_09728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary09728 screenA148300Rows09216_09728 :=
  screenA148300Block09216_09472.append screenA148300Block09472_09728

end V8.RealModel.ScreenGrid
