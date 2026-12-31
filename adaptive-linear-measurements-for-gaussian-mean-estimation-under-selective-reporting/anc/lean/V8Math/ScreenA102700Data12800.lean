import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows12800_12832 : List CellEndpoint := [
  ⟨3120853,3439891⟩,
  ⟨3120805,3439848⟩,
  ⟨3120757,3439806⟩,
  ⟨3120708,3439764⟩,
  ⟨3120660,3439722⟩,
  ⟨3120612,3439679⟩,
  ⟨3120563,3439637⟩,
  ⟨3120515,3439595⟩,
  ⟨3120467,3439553⟩,
  ⟨3120418,3439510⟩,
  ⟨3120370,3439468⟩,
  ⟨3120322,3439426⟩,
  ⟨3120273,3439383⟩,
  ⟨3120225,3439341⟩,
  ⟨3120177,3439299⟩,
  ⟨3120129,3439257⟩,
  ⟨3120080,3439214⟩,
  ⟨3120032,3439172⟩,
  ⟨3119984,3439130⟩,
  ⟨3119935,3439088⟩,
  ⟨3119887,3439046⟩,
  ⟨3119839,3439003⟩,
  ⟨3119791,3438961⟩,
  ⟨3119742,3438919⟩,
  ⟨3119694,3438877⟩,
  ⟨3119646,3438834⟩,
  ⟨3119598,3438792⟩,
  ⟨3119549,3438750⟩,
  ⟨3119501,3438708⟩,
  ⟨3119453,3438666⟩,
  ⟨3119405,3438623⟩,
  ⟨3119356,3438581⟩
]

theorem screenA102700Block12800_12832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12800 screenA102700Boundary12832 screenA102700Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12800 screenA102700Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12832_12864 : List CellEndpoint := [
  ⟨3119308,3438539⟩,
  ⟨3119260,3438497⟩,
  ⟨3119212,3438455⟩,
  ⟨3119163,3438412⟩,
  ⟨3119115,3438370⟩,
  ⟨3119067,3438328⟩,
  ⟨3119019,3438286⟩,
  ⟨3118970,3438244⟩,
  ⟨3118922,3438201⟩,
  ⟨3118874,3438159⟩,
  ⟨3118826,3438117⟩,
  ⟨3118777,3438075⟩,
  ⟨3118729,3438033⟩,
  ⟨3118681,3437991⟩,
  ⟨3118633,3437948⟩,
  ⟨3118585,3437906⟩,
  ⟨3118536,3437864⟩,
  ⟨3118488,3437822⟩,
  ⟨3118440,3437780⟩,
  ⟨3118392,3437738⟩,
  ⟨3118344,3437696⟩,
  ⟨3118295,3437653⟩,
  ⟨3118247,3437611⟩,
  ⟨3118199,3437569⟩,
  ⟨3118151,3437527⟩,
  ⟨3118103,3437485⟩,
  ⟨3118055,3437443⟩,
  ⟨3118006,3437401⟩,
  ⟨3117958,3437358⟩,
  ⟨3117910,3437316⟩,
  ⟨3117862,3437274⟩,
  ⟨3117814,3437232⟩
]

theorem screenA102700Block12832_12864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12832 screenA102700Boundary12864 screenA102700Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12832 screenA102700Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12864_12896 : List CellEndpoint := [
  ⟨3117766,3437190⟩,
  ⟨3117717,3437148⟩,
  ⟨3117669,3437106⟩,
  ⟨3117621,3437064⟩,
  ⟨3117573,3437022⟩,
  ⟨3117525,3436980⟩,
  ⟨3117477,3436937⟩,
  ⟨3117429,3436895⟩,
  ⟨3117380,3436853⟩,
  ⟨3117332,3436811⟩,
  ⟨3117284,3436769⟩,
  ⟨3117236,3436727⟩,
  ⟨3117188,3436685⟩,
  ⟨3117140,3436643⟩,
  ⟨3117092,3436601⟩,
  ⟨3117043,3436559⟩,
  ⟨3116995,3436517⟩,
  ⟨3116947,3436475⟩,
  ⟨3116899,3436433⟩,
  ⟨3116851,3436390⟩,
  ⟨3116803,3436348⟩,
  ⟨3116755,3436306⟩,
  ⟨3116707,3436264⟩,
  ⟨3116659,3436222⟩,
  ⟨3116610,3436180⟩,
  ⟨3116562,3436138⟩,
  ⟨3116514,3436096⟩,
  ⟨3116466,3436054⟩,
  ⟨3116418,3436012⟩,
  ⟨3116370,3435970⟩,
  ⟨3116322,3435928⟩,
  ⟨3116274,3435886⟩
]

theorem screenA102700Block12864_12896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12864 screenA102700Boundary12896 screenA102700Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12864 screenA102700Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12896_12928 : List CellEndpoint := [
  ⟨3116226,3435844⟩,
  ⟨3116178,3435802⟩,
  ⟨3116130,3435760⟩,
  ⟨3116082,3435718⟩,
  ⟨3116033,3435676⟩,
  ⟨3115985,3435634⟩,
  ⟨3115937,3435592⟩,
  ⟨3115889,3435550⟩,
  ⟨3115841,3435508⟩,
  ⟨3115793,3435466⟩,
  ⟨3115745,3435424⟩,
  ⟨3115697,3435382⟩,
  ⟨3115649,3435340⟩,
  ⟨3115601,3435298⟩,
  ⟨3115553,3435256⟩,
  ⟨3115505,3435214⟩,
  ⟨3115457,3435172⟩,
  ⟨3115409,3435130⟩,
  ⟨3115361,3435088⟩,
  ⟨3115313,3435046⟩,
  ⟨3115265,3435004⟩,
  ⟨3115217,3434962⟩,
  ⟨3115169,3434920⟩,
  ⟨3115121,3434878⟩,
  ⟨3115073,3434836⟩,
  ⟨3115025,3434794⟩,
  ⟨3114977,3434752⟩,
  ⟨3114929,3434711⟩,
  ⟨3114881,3434669⟩,
  ⟨3114833,3434627⟩,
  ⟨3114785,3434585⟩,
  ⟨3114737,3434543⟩
]

theorem screenA102700Block12896_12928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12896 screenA102700Boundary12928 screenA102700Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12896 screenA102700Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12928_12960 : List CellEndpoint := [
  ⟨3114689,3434501⟩,
  ⟨3114641,3434459⟩,
  ⟨3114593,3434417⟩,
  ⟨3114545,3434375⟩,
  ⟨3114497,3434333⟩,
  ⟨3114449,3434291⟩,
  ⟨3114401,3434249⟩,
  ⟨3114353,3434207⟩,
  ⟨3114305,3434165⟩,
  ⟨3114257,3434124⟩,
  ⟨3114209,3434082⟩,
  ⟨3114161,3434040⟩,
  ⟨3114113,3433998⟩,
  ⟨3114065,3433956⟩,
  ⟨3114017,3433914⟩,
  ⟨3113969,3433872⟩,
  ⟨3113921,3433830⟩,
  ⟨3113873,3433788⟩,
  ⟨3113825,3433747⟩,
  ⟨3113777,3433705⟩,
  ⟨3113729,3433663⟩,
  ⟨3113682,3433621⟩,
  ⟨3113634,3433579⟩,
  ⟨3113586,3433537⟩,
  ⟨3113538,3433495⟩,
  ⟨3113490,3433453⟩,
  ⟨3113442,3433412⟩,
  ⟨3113394,3433370⟩,
  ⟨3113346,3433328⟩,
  ⟨3113298,3433286⟩,
  ⟨3113250,3433244⟩,
  ⟨3113202,3433202⟩
]

theorem screenA102700Block12928_12960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12928 screenA102700Boundary12960 screenA102700Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12928 screenA102700Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12960_12992 : List CellEndpoint := [
  ⟨3113155,3433161⟩,
  ⟨3113107,3433119⟩,
  ⟨3113059,3433077⟩,
  ⟨3113011,3433035⟩,
  ⟨3112963,3432993⟩,
  ⟨3112915,3432951⟩,
  ⟨3112867,3432910⟩,
  ⟨3112819,3432868⟩,
  ⟨3112771,3432826⟩,
  ⟨3112724,3432784⟩,
  ⟨3112676,3432742⟩,
  ⟨3112628,3432700⟩,
  ⟨3112580,3432659⟩,
  ⟨3112532,3432617⟩,
  ⟨3112484,3432575⟩,
  ⟨3112436,3432533⟩,
  ⟨3112389,3432491⟩,
  ⟨3112341,3432450⟩,
  ⟨3112293,3432408⟩,
  ⟨3112245,3432366⟩,
  ⟨3112197,3432324⟩,
  ⟨3112149,3432283⟩,
  ⟨3112101,3432241⟩,
  ⟨3112054,3432199⟩,
  ⟨3112006,3432157⟩,
  ⟨3111958,3432115⟩,
  ⟨3111910,3432074⟩,
  ⟨3111862,3432032⟩,
  ⟨3111814,3431990⟩,
  ⟨3111767,3431948⟩,
  ⟨3111719,3431907⟩,
  ⟨3111671,3431865⟩
]

theorem screenA102700Block12960_12992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12960 screenA102700Boundary12992 screenA102700Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12960 screenA102700Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12992_13024 : List CellEndpoint := [
  ⟨3111623,3431823⟩,
  ⟨3111575,3431781⟩,
  ⟨3111528,3431740⟩,
  ⟨3111480,3431698⟩,
  ⟨3111432,3431656⟩,
  ⟨3111384,3431614⟩,
  ⟨3111336,3431573⟩,
  ⟨3111289,3431531⟩,
  ⟨3111241,3431489⟩,
  ⟨3111193,3431447⟩,
  ⟨3111145,3431406⟩,
  ⟨3111097,3431364⟩,
  ⟨3111050,3431322⟩,
  ⟨3111002,3431281⟩,
  ⟨3110954,3431239⟩,
  ⟨3110906,3431197⟩,
  ⟨3110858,3431155⟩,
  ⟨3110811,3431114⟩,
  ⟨3110763,3431072⟩,
  ⟨3110715,3431030⟩,
  ⟨3110667,3430989⟩,
  ⟨3110620,3430947⟩,
  ⟨3110572,3430905⟩,
  ⟨3110524,3430864⟩,
  ⟨3110476,3430822⟩,
  ⟨3110429,3430780⟩,
  ⟨3110381,3430739⟩,
  ⟨3110333,3430697⟩,
  ⟨3110285,3430655⟩,
  ⟨3110238,3430613⟩,
  ⟨3110190,3430572⟩,
  ⟨3110142,3430530⟩
]

theorem screenA102700Block12992_13024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12992 screenA102700Boundary13024 screenA102700Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12992 screenA102700Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13024_13056 : List CellEndpoint := [
  ⟨3110094,3430488⟩,
  ⟨3110047,3430447⟩,
  ⟨3109999,3430405⟩,
  ⟨3109951,3430364⟩,
  ⟨3109903,3430322⟩,
  ⟨3109856,3430280⟩,
  ⟨3109808,3430239⟩,
  ⟨3109760,3430197⟩,
  ⟨3109713,3430155⟩,
  ⟨3109665,3430114⟩,
  ⟨3109617,3430072⟩,
  ⟨3109569,3430030⟩,
  ⟨3109522,3429989⟩,
  ⟨3109474,3429947⟩,
  ⟨3109426,3429905⟩,
  ⟨3109379,3429864⟩,
  ⟨3109331,3429822⟩,
  ⟨3109283,3429781⟩,
  ⟨3109236,3429739⟩,
  ⟨3109188,3429697⟩,
  ⟨3109140,3429656⟩,
  ⟨3109092,3429614⟩,
  ⟨3109045,3429573⟩,
  ⟨3108997,3429531⟩,
  ⟨3108949,3429489⟩,
  ⟨3108902,3429448⟩,
  ⟨3108854,3429406⟩,
  ⟨3108806,3429365⟩,
  ⟨3108759,3429323⟩,
  ⟨3108711,3429281⟩,
  ⟨3108663,3429240⟩,
  ⟨3108616,3429198⟩
]

theorem screenA102700Block13024_13056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13024 screenA102700Boundary13056 screenA102700Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13024 screenA102700Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13056_13088 : List CellEndpoint := [
  ⟨3108568,3429157⟩,
  ⟨3108521,3429115⟩,
  ⟨3108473,3429074⟩,
  ⟨3108425,3429032⟩,
  ⟨3108378,3428990⟩,
  ⟨3108330,3428949⟩,
  ⟨3108282,3428907⟩,
  ⟨3108235,3428866⟩,
  ⟨3108187,3428824⟩,
  ⟨3108139,3428783⟩,
  ⟨3108092,3428741⟩,
  ⟨3108044,3428700⟩,
  ⟨3107997,3428658⟩,
  ⟨3107949,3428616⟩,
  ⟨3107901,3428575⟩,
  ⟨3107854,3428533⟩,
  ⟨3107806,3428492⟩,
  ⟨3107759,3428450⟩,
  ⟨3107711,3428409⟩,
  ⟨3107663,3428367⟩,
  ⟨3107616,3428326⟩,
  ⟨3107568,3428284⟩,
  ⟨3107521,3428243⟩,
  ⟨3107473,3428201⟩,
  ⟨3107425,3428160⟩,
  ⟨3107378,3428118⟩,
  ⟨3107330,3428077⟩,
  ⟨3107283,3428035⟩,
  ⟨3107235,3427994⟩,
  ⟨3107188,3427952⟩,
  ⟨3107140,3427911⟩,
  ⟨3107092,3427869⟩
]

theorem screenA102700Block13056_13088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13056 screenA102700Boundary13088 screenA102700Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13056 screenA102700Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13088_13120 : List CellEndpoint := [
  ⟨3107045,3427828⟩,
  ⟨3106997,3427786⟩,
  ⟨3106950,3427745⟩,
  ⟨3106902,3427703⟩,
  ⟨3106855,3427662⟩,
  ⟨3106807,3427620⟩,
  ⟨3106760,3427579⟩,
  ⟨3106712,3427537⟩,
  ⟨3106664,3427496⟩,
  ⟨3106617,3427454⟩,
  ⟨3106569,3427413⟩,
  ⟨3106522,3427372⟩,
  ⟨3106474,3427330⟩,
  ⟨3106427,3427289⟩,
  ⟨3106379,3427247⟩,
  ⟨3106332,3427206⟩,
  ⟨3106284,3427164⟩,
  ⟨3106237,3427123⟩,
  ⟨3106189,3427081⟩,
  ⟨3106142,3427040⟩,
  ⟨3106094,3426999⟩,
  ⟨3106047,3426957⟩,
  ⟨3105999,3426916⟩,
  ⟨3105952,3426874⟩,
  ⟨3105904,3426833⟩,
  ⟨3105857,3426791⟩,
  ⟨3105809,3426750⟩,
  ⟨3105762,3426709⟩,
  ⟨3105714,3426667⟩,
  ⟨3105667,3426626⟩,
  ⟨3105619,3426584⟩,
  ⟨3105572,3426543⟩
]

theorem screenA102700Block13088_13120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13088 screenA102700Boundary13120 screenA102700Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13088 screenA102700Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13120_13152 : List CellEndpoint := [
  ⟨3105524,3426502⟩,
  ⟨3105477,3426460⟩,
  ⟨3105429,3426419⟩,
  ⟨3105382,3426377⟩,
  ⟨3105334,3426336⟩,
  ⟨3105287,3426295⟩,
  ⟨3105239,3426253⟩,
  ⟨3105192,3426212⟩,
  ⟨3105144,3426170⟩,
  ⟨3105097,3426129⟩,
  ⟨3105050,3426088⟩,
  ⟨3105002,3426046⟩,
  ⟨3104955,3426005⟩,
  ⟨3104907,3425964⟩,
  ⟨3104860,3425922⟩,
  ⟨3104812,3425881⟩,
  ⟨3104765,3425840⟩,
  ⟨3104717,3425798⟩,
  ⟨3104670,3425757⟩,
  ⟨3104623,3425715⟩,
  ⟨3104575,3425674⟩,
  ⟨3104528,3425633⟩,
  ⟨3104480,3425591⟩,
  ⟨3104433,3425550⟩,
  ⟨3104385,3425509⟩,
  ⟨3104338,3425467⟩,
  ⟨3104291,3425426⟩,
  ⟨3104243,3425385⟩,
  ⟨3104196,3425343⟩,
  ⟨3104148,3425302⟩,
  ⟨3104101,3425261⟩,
  ⟨3104054,3425219⟩
]

theorem screenA102700Block13120_13152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13120 screenA102700Boundary13152 screenA102700Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13120 screenA102700Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13152_13184 : List CellEndpoint := [
  ⟨3104006,3425178⟩,
  ⟨3103959,3425137⟩,
  ⟨3103911,3425096⟩,
  ⟨3103864,3425054⟩,
  ⟨3103817,3425013⟩,
  ⟨3103769,3424972⟩,
  ⟨3103722,3424930⟩,
  ⟨3103674,3424889⟩,
  ⟨3103627,3424848⟩,
  ⟨3103580,3424806⟩,
  ⟨3103532,3424765⟩,
  ⟨3103485,3424724⟩,
  ⟨3103438,3424683⟩,
  ⟨3103390,3424641⟩,
  ⟨3103343,3424600⟩,
  ⟨3103296,3424559⟩,
  ⟨3103248,3424518⟩,
  ⟨3103201,3424476⟩,
  ⟨3103153,3424435⟩,
  ⟨3103106,3424394⟩,
  ⟨3103059,3424352⟩,
  ⟨3103011,3424311⟩,
  ⟨3102964,3424270⟩,
  ⟨3102917,3424229⟩,
  ⟨3102869,3424187⟩,
  ⟨3102822,3424146⟩,
  ⟨3102775,3424105⟩,
  ⟨3102727,3424064⟩,
  ⟨3102680,3424022⟩,
  ⟨3102633,3423981⟩,
  ⟨3102585,3423940⟩,
  ⟨3102538,3423899⟩
]

theorem screenA102700Block13152_13184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13152 screenA102700Boundary13184 screenA102700Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13152 screenA102700Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13184_13216 : List CellEndpoint := [
  ⟨3102491,3423858⟩,
  ⟨3102444,3423816⟩,
  ⟨3102396,3423775⟩,
  ⟨3102349,3423734⟩,
  ⟨3102302,3423693⟩,
  ⟨3102254,3423651⟩,
  ⟨3102207,3423610⟩,
  ⟨3102160,3423569⟩,
  ⟨3102112,3423528⟩,
  ⟨3102065,3423487⟩,
  ⟨3102018,3423445⟩,
  ⟨3101971,3423404⟩,
  ⟨3101923,3423363⟩,
  ⟨3101876,3423322⟩,
  ⟨3101829,3423281⟩,
  ⟨3101781,3423239⟩,
  ⟨3101734,3423198⟩,
  ⟨3101687,3423157⟩,
  ⟨3101640,3423116⟩,
  ⟨3101592,3423075⟩,
  ⟨3101545,3423034⟩,
  ⟨3101498,3422992⟩,
  ⟨3101451,3422951⟩,
  ⟨3101403,3422910⟩,
  ⟨3101356,3422869⟩,
  ⟨3101309,3422828⟩,
  ⟨3101262,3422787⟩,
  ⟨3101214,3422745⟩,
  ⟨3101167,3422704⟩,
  ⟨3101120,3422663⟩,
  ⟨3101073,3422622⟩,
  ⟨3101025,3422581⟩
]

theorem screenA102700Block13184_13216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13184 screenA102700Boundary13216 screenA102700Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13184 screenA102700Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13216_13248 : List CellEndpoint := [
  ⟨3100978,3422540⟩,
  ⟨3100931,3422499⟩,
  ⟨3100884,3422457⟩,
  ⟨3100837,3422416⟩,
  ⟨3100789,3422375⟩,
  ⟨3100742,3422334⟩,
  ⟨3100695,3422293⟩,
  ⟨3100648,3422252⟩,
  ⟨3100600,3422211⟩,
  ⟨3100553,3422170⟩,
  ⟨3100506,3422128⟩,
  ⟨3100459,3422087⟩,
  ⟨3100412,3422046⟩,
  ⟨3100364,3422005⟩,
  ⟨3100317,3421964⟩,
  ⟨3100270,3421923⟩,
  ⟨3100223,3421882⟩,
  ⟨3100176,3421841⟩,
  ⟨3100128,3421800⟩,
  ⟨3100081,3421758⟩,
  ⟨3100034,3421717⟩,
  ⟨3099987,3421676⟩,
  ⟨3099940,3421635⟩,
  ⟨3099892,3421594⟩,
  ⟨3099845,3421553⟩,
  ⟨3099798,3421512⟩,
  ⟨3099751,3421471⟩,
  ⟨3099704,3421430⟩,
  ⟨3099657,3421389⟩,
  ⟨3099609,3421348⟩,
  ⟨3099562,3421307⟩,
  ⟨3099515,3421266⟩
]

theorem screenA102700Block13216_13248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13216 screenA102700Boundary13248 screenA102700Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13216 screenA102700Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13248_13280 : List CellEndpoint := [
  ⟨3099468,3421225⟩,
  ⟨3099421,3421183⟩,
  ⟨3099374,3421142⟩,
  ⟨3099327,3421101⟩,
  ⟨3099279,3421060⟩,
  ⟨3099232,3421019⟩,
  ⟨3099185,3420978⟩,
  ⟨3099138,3420937⟩,
  ⟨3099091,3420896⟩,
  ⟨3099044,3420855⟩,
  ⟨3098997,3420814⟩,
  ⟨3098949,3420773⟩,
  ⟨3098902,3420732⟩,
  ⟨3098855,3420691⟩,
  ⟨3098808,3420650⟩,
  ⟨3098761,3420609⟩,
  ⟨3098714,3420568⟩,
  ⟨3098667,3420527⟩,
  ⟨3098620,3420486⟩,
  ⟨3098573,3420445⟩,
  ⟨3098525,3420404⟩,
  ⟨3098478,3420363⟩,
  ⟨3098431,3420322⟩,
  ⟨3098384,3420281⟩,
  ⟨3098337,3420240⟩,
  ⟨3098290,3420199⟩,
  ⟨3098243,3420158⟩,
  ⟨3098196,3420117⟩,
  ⟨3098149,3420076⟩,
  ⟨3098102,3420035⟩,
  ⟨3098055,3419994⟩,
  ⟨3098008,3419953⟩
]

theorem screenA102700Block13248_13280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13248 screenA102700Boundary13280 screenA102700Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13248 screenA102700Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows13280_13312 : List CellEndpoint := [
  ⟨3097961,3419912⟩,
  ⟨3097913,3419871⟩,
  ⟨3097866,3419830⟩,
  ⟨3097819,3419789⟩,
  ⟨3097772,3419748⟩,
  ⟨3097725,3419707⟩,
  ⟨3097678,3419666⟩,
  ⟨3097631,3419625⟩,
  ⟨3097584,3419584⟩,
  ⟨3097537,3419544⟩,
  ⟨3097490,3419503⟩,
  ⟨3097443,3419462⟩,
  ⟨3097396,3419421⟩,
  ⟨3097349,3419380⟩,
  ⟨3097302,3419339⟩,
  ⟨3097255,3419298⟩,
  ⟨3097208,3419257⟩,
  ⟨3097161,3419216⟩,
  ⟨3097114,3419175⟩,
  ⟨3097067,3419134⟩,
  ⟨3097020,3419093⟩,
  ⟨3096973,3419052⟩,
  ⟨3096926,3419011⟩,
  ⟨3096879,3418971⟩,
  ⟨3096832,3418930⟩,
  ⟨3096785,3418889⟩,
  ⟨3096738,3418848⟩,
  ⟨3096691,3418807⟩,
  ⟨3096644,3418766⟩,
  ⟨3096597,3418725⟩,
  ⟨3096550,3418684⟩,
  ⟨3096503,3418643⟩
]

theorem screenA102700Block13280_13312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13280 screenA102700Boundary13312 screenA102700Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 13280 screenA102700Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12800_12864 : List CellEndpoint := screenA102700Rows12800_12832++screenA102700Rows12832_12864
theorem screenA102700Block12800_12864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12800 screenA102700Boundary12864 screenA102700Rows12800_12864 :=
  screenA102700Block12800_12832.append screenA102700Block12832_12864

def screenA102700Rows12864_12928 : List CellEndpoint := screenA102700Rows12864_12896++screenA102700Rows12896_12928
theorem screenA102700Block12864_12928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12864 screenA102700Boundary12928 screenA102700Rows12864_12928 :=
  screenA102700Block12864_12896.append screenA102700Block12896_12928

def screenA102700Rows12800_12928 : List CellEndpoint := screenA102700Rows12800_12864++screenA102700Rows12864_12928
theorem screenA102700Block12800_12928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12800 screenA102700Boundary12928 screenA102700Rows12800_12928 :=
  screenA102700Block12800_12864.append screenA102700Block12864_12928

def screenA102700Rows12928_12992 : List CellEndpoint := screenA102700Rows12928_12960++screenA102700Rows12960_12992
theorem screenA102700Block12928_12992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12928 screenA102700Boundary12992 screenA102700Rows12928_12992 :=
  screenA102700Block12928_12960.append screenA102700Block12960_12992

def screenA102700Rows12992_13056 : List CellEndpoint := screenA102700Rows12992_13024++screenA102700Rows13024_13056
theorem screenA102700Block12992_13056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12992 screenA102700Boundary13056 screenA102700Rows12992_13056 :=
  screenA102700Block12992_13024.append screenA102700Block13024_13056

def screenA102700Rows12928_13056 : List CellEndpoint := screenA102700Rows12928_12992++screenA102700Rows12992_13056
theorem screenA102700Block12928_13056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12928 screenA102700Boundary13056 screenA102700Rows12928_13056 :=
  screenA102700Block12928_12992.append screenA102700Block12992_13056

def screenA102700Rows12800_13056 : List CellEndpoint := screenA102700Rows12800_12928++screenA102700Rows12928_13056
theorem screenA102700Block12800_13056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12800 screenA102700Boundary13056 screenA102700Rows12800_13056 :=
  screenA102700Block12800_12928.append screenA102700Block12928_13056

def screenA102700Rows13056_13120 : List CellEndpoint := screenA102700Rows13056_13088++screenA102700Rows13088_13120
theorem screenA102700Block13056_13120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13056 screenA102700Boundary13120 screenA102700Rows13056_13120 :=
  screenA102700Block13056_13088.append screenA102700Block13088_13120

def screenA102700Rows13120_13184 : List CellEndpoint := screenA102700Rows13120_13152++screenA102700Rows13152_13184
theorem screenA102700Block13120_13184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13120 screenA102700Boundary13184 screenA102700Rows13120_13184 :=
  screenA102700Block13120_13152.append screenA102700Block13152_13184

def screenA102700Rows13056_13184 : List CellEndpoint := screenA102700Rows13056_13120++screenA102700Rows13120_13184
theorem screenA102700Block13056_13184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13056 screenA102700Boundary13184 screenA102700Rows13056_13184 :=
  screenA102700Block13056_13120.append screenA102700Block13120_13184

def screenA102700Rows13184_13248 : List CellEndpoint := screenA102700Rows13184_13216++screenA102700Rows13216_13248
theorem screenA102700Block13184_13248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13184 screenA102700Boundary13248 screenA102700Rows13184_13248 :=
  screenA102700Block13184_13216.append screenA102700Block13216_13248

def screenA102700Rows13248_13312 : List CellEndpoint := screenA102700Rows13248_13280++screenA102700Rows13280_13312
theorem screenA102700Block13248_13312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13248 screenA102700Boundary13312 screenA102700Rows13248_13312 :=
  screenA102700Block13248_13280.append screenA102700Block13280_13312

def screenA102700Rows13184_13312 : List CellEndpoint := screenA102700Rows13184_13248++screenA102700Rows13248_13312
theorem screenA102700Block13184_13312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13184 screenA102700Boundary13312 screenA102700Rows13184_13312 :=
  screenA102700Block13184_13248.append screenA102700Block13248_13312

def screenA102700Rows13056_13312 : List CellEndpoint := screenA102700Rows13056_13184++screenA102700Rows13184_13312
theorem screenA102700Block13056_13312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary13056 screenA102700Boundary13312 screenA102700Rows13056_13312 :=
  screenA102700Block13056_13184.append screenA102700Block13184_13312

def screenA102700Rows12800_13312 : List CellEndpoint := screenA102700Rows12800_13056++screenA102700Rows13056_13312
theorem screenA102700Block12800_13312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12800 screenA102700Boundary13312 screenA102700Rows12800_13312 :=
  screenA102700Block12800_13056.append screenA102700Block13056_13312

end V8.RealModel.ScreenGrid
