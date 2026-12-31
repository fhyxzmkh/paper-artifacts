import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows12800_12832 : List CellEndpoint := [
  ⟨3609054,3889337⟩,
  ⟨3609012,3889299⟩,
  ⟨3608970,3889261⟩,
  ⟨3608928,3889223⟩,
  ⟨3608886,3889185⟩,
  ⟨3608844,3889148⟩,
  ⟨3608802,3889110⟩,
  ⟨3608760,3889072⟩,
  ⟨3608718,3889034⟩,
  ⟨3608676,3888996⟩,
  ⟨3608635,3888958⟩,
  ⟨3608593,3888920⟩,
  ⟨3608551,3888882⟩,
  ⟨3608509,3888844⟩,
  ⟨3608467,3888806⟩,
  ⟨3608425,3888769⟩,
  ⟨3608383,3888731⟩,
  ⟨3608341,3888693⟩,
  ⟨3608299,3888655⟩,
  ⟨3608257,3888617⟩,
  ⟨3608215,3888579⟩,
  ⟨3608174,3888541⟩,
  ⟨3608132,3888503⟩,
  ⟨3608090,3888466⟩,
  ⟨3608048,3888428⟩,
  ⟨3608006,3888390⟩,
  ⟨3607964,3888352⟩,
  ⟨3607922,3888314⟩,
  ⟨3607880,3888276⟩,
  ⟨3607838,3888238⟩,
  ⟨3607797,3888201⟩,
  ⟨3607755,3888163⟩
]

theorem screenA537900Block12800_12832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12800 screenA537900Boundary12832 screenA537900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12800 screenA537900Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12832_12864 : List CellEndpoint := [
  ⟨3607713,3888125⟩,
  ⟨3607671,3888087⟩,
  ⟨3607629,3888049⟩,
  ⟨3607587,3888011⟩,
  ⟨3607545,3887974⟩,
  ⟨3607503,3887936⟩,
  ⟨3607462,3887898⟩,
  ⟨3607420,3887860⟩,
  ⟨3607378,3887822⟩,
  ⟨3607336,3887784⟩,
  ⟨3607294,3887747⟩,
  ⟨3607252,3887709⟩,
  ⟨3607211,3887671⟩,
  ⟨3607169,3887633⟩,
  ⟨3607127,3887595⟩,
  ⟨3607085,3887558⟩,
  ⟨3607043,3887520⟩,
  ⟨3607001,3887482⟩,
  ⟨3606960,3887444⟩,
  ⟨3606918,3887406⟩,
  ⟨3606876,3887369⟩,
  ⟨3606834,3887331⟩,
  ⟨3606792,3887293⟩,
  ⟨3606750,3887255⟩,
  ⟨3606709,3887218⟩,
  ⟨3606667,3887180⟩,
  ⟨3606625,3887142⟩,
  ⟨3606583,3887104⟩,
  ⟨3606541,3887066⟩,
  ⟨3606500,3887029⟩,
  ⟨3606458,3886991⟩,
  ⟨3606416,3886953⟩
]

theorem screenA537900Block12832_12864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12832 screenA537900Boundary12864 screenA537900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12832 screenA537900Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12864_12896 : List CellEndpoint := [
  ⟨3606374,3886915⟩,
  ⟨3606333,3886878⟩,
  ⟨3606291,3886840⟩,
  ⟨3606249,3886802⟩,
  ⟨3606207,3886764⟩,
  ⟨3606165,3886727⟩,
  ⟨3606124,3886689⟩,
  ⟨3606082,3886651⟩,
  ⟨3606040,3886613⟩,
  ⟨3605998,3886576⟩,
  ⟨3605957,3886538⟩,
  ⟨3605915,3886500⟩,
  ⟨3605873,3886463⟩,
  ⟨3605831,3886425⟩,
  ⟨3605790,3886387⟩,
  ⟨3605748,3886349⟩,
  ⟨3605706,3886312⟩,
  ⟨3605664,3886274⟩,
  ⟨3605623,3886236⟩,
  ⟨3605581,3886199⟩,
  ⟨3605539,3886161⟩,
  ⟨3605497,3886123⟩,
  ⟨3605456,3886085⟩,
  ⟨3605414,3886048⟩,
  ⟨3605372,3886010⟩,
  ⟨3605330,3885972⟩,
  ⟨3605289,3885935⟩,
  ⟨3605247,3885897⟩,
  ⟨3605205,3885859⟩,
  ⟨3605164,3885822⟩,
  ⟨3605122,3885784⟩,
  ⟨3605080,3885746⟩
]

theorem screenA537900Block12864_12896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12864 screenA537900Boundary12896 screenA537900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12864 screenA537900Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12896_12928 : List CellEndpoint := [
  ⟨3605038,3885709⟩,
  ⟨3604997,3885671⟩,
  ⟨3604955,3885633⟩,
  ⟨3604913,3885596⟩,
  ⟨3604872,3885558⟩,
  ⟨3604830,3885520⟩,
  ⟨3604788,3885483⟩,
  ⟨3604746,3885445⟩,
  ⟨3604705,3885407⟩,
  ⟨3604663,3885370⟩,
  ⟨3604621,3885332⟩,
  ⟨3604580,3885294⟩,
  ⟨3604538,3885257⟩,
  ⟨3604496,3885219⟩,
  ⟨3604455,3885181⟩,
  ⟨3604413,3885144⟩,
  ⟨3604371,3885106⟩,
  ⟨3604330,3885069⟩,
  ⟨3604288,3885031⟩,
  ⟨3604246,3884993⟩,
  ⟨3604205,3884956⟩,
  ⟨3604163,3884918⟩,
  ⟨3604121,3884880⟩,
  ⟨3604080,3884843⟩,
  ⟨3604038,3884805⟩,
  ⟨3603996,3884768⟩,
  ⟨3603955,3884730⟩,
  ⟨3603913,3884692⟩,
  ⟨3603871,3884655⟩,
  ⟨3603830,3884617⟩,
  ⟨3603788,3884580⟩,
  ⟨3603747,3884542⟩
]

theorem screenA537900Block12896_12928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12896 screenA537900Boundary12928 screenA537900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12896 screenA537900Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12928_12960 : List CellEndpoint := [
  ⟨3603705,3884504⟩,
  ⟨3603663,3884467⟩,
  ⟨3603622,3884429⟩,
  ⟨3603580,3884392⟩,
  ⟨3603538,3884354⟩,
  ⟨3603497,3884316⟩,
  ⟨3603455,3884279⟩,
  ⟨3603414,3884241⟩,
  ⟨3603372,3884204⟩,
  ⟨3603330,3884166⟩,
  ⟨3603289,3884129⟩,
  ⟨3603247,3884091⟩,
  ⟨3603206,3884054⟩,
  ⟨3603164,3884016⟩,
  ⟨3603122,3883978⟩,
  ⟨3603081,3883941⟩,
  ⟨3603039,3883903⟩,
  ⟨3602998,3883866⟩,
  ⟨3602956,3883828⟩,
  ⟨3602914,3883791⟩,
  ⟨3602873,3883753⟩,
  ⟨3602831,3883716⟩,
  ⟨3602790,3883678⟩,
  ⟨3602748,3883641⟩,
  ⟨3602707,3883603⟩,
  ⟨3602665,3883565⟩,
  ⟨3602623,3883528⟩,
  ⟨3602582,3883490⟩,
  ⟨3602540,3883453⟩,
  ⟨3602499,3883415⟩,
  ⟨3602457,3883378⟩,
  ⟨3602416,3883340⟩
]

theorem screenA537900Block12928_12960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12928 screenA537900Boundary12960 screenA537900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12928 screenA537900Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12960_12992 : List CellEndpoint := [
  ⟨3602374,3883303⟩,
  ⟨3602333,3883265⟩,
  ⟨3602291,3883228⟩,
  ⟨3602249,3883190⟩,
  ⟨3602208,3883153⟩,
  ⟨3602166,3883115⟩,
  ⟨3602125,3883078⟩,
  ⟨3602083,3883040⟩,
  ⟨3602042,3883003⟩,
  ⟨3602000,3882965⟩,
  ⟨3601959,3882928⟩,
  ⟨3601917,3882890⟩,
  ⟨3601876,3882853⟩,
  ⟨3601834,3882816⟩,
  ⟨3601793,3882778⟩,
  ⟨3601751,3882741⟩,
  ⟨3601710,3882703⟩,
  ⟨3601668,3882666⟩,
  ⟨3601627,3882628⟩,
  ⟨3601585,3882591⟩,
  ⟨3601544,3882553⟩,
  ⟨3601502,3882516⟩,
  ⟨3601461,3882478⟩,
  ⟨3601419,3882441⟩,
  ⟨3601378,3882403⟩,
  ⟨3601336,3882366⟩,
  ⟨3601295,3882329⟩,
  ⟨3601253,3882291⟩,
  ⟨3601212,3882254⟩,
  ⟨3601170,3882216⟩,
  ⟨3601129,3882179⟩,
  ⟨3601087,3882141⟩
]

theorem screenA537900Block12960_12992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12960 screenA537900Boundary12992 screenA537900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12960 screenA537900Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12992_13024 : List CellEndpoint := [
  ⟨3601046,3882104⟩,
  ⟨3601004,3882067⟩,
  ⟨3600963,3882029⟩,
  ⟨3600922,3881992⟩,
  ⟨3600880,3881954⟩,
  ⟨3600839,3881917⟩,
  ⟨3600797,3881879⟩,
  ⟨3600756,3881842⟩,
  ⟨3600714,3881805⟩,
  ⟨3600673,3881767⟩,
  ⟨3600631,3881730⟩,
  ⟨3600590,3881692⟩,
  ⟨3600549,3881655⟩,
  ⟨3600507,3881618⟩,
  ⟨3600466,3881580⟩,
  ⟨3600424,3881543⟩,
  ⟨3600383,3881506⟩,
  ⟨3600341,3881468⟩,
  ⟨3600300,3881431⟩,
  ⟨3600259,3881393⟩,
  ⟨3600217,3881356⟩,
  ⟨3600176,3881319⟩,
  ⟨3600134,3881281⟩,
  ⟨3600093,3881244⟩,
  ⟨3600051,3881207⟩,
  ⟨3600010,3881169⟩,
  ⟨3599969,3881132⟩,
  ⟨3599927,3881094⟩,
  ⟨3599886,3881057⟩,
  ⟨3599844,3881020⟩,
  ⟨3599803,3880982⟩,
  ⟨3599762,3880945⟩
]

theorem screenA537900Block12992_13024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12992 screenA537900Boundary13024 screenA537900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12992 screenA537900Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13024_13056 : List CellEndpoint := [
  ⟨3599720,3880908⟩,
  ⟨3599679,3880870⟩,
  ⟨3599637,3880833⟩,
  ⟨3599596,3880796⟩,
  ⟨3599555,3880758⟩,
  ⟨3599513,3880721⟩,
  ⟨3599472,3880684⟩,
  ⟨3599431,3880646⟩,
  ⟨3599389,3880609⟩,
  ⟨3599348,3880572⟩,
  ⟨3599307,3880534⟩,
  ⟨3599265,3880497⟩,
  ⟨3599224,3880460⟩,
  ⟨3599182,3880422⟩,
  ⟨3599141,3880385⟩,
  ⟨3599100,3880348⟩,
  ⟨3599058,3880311⟩,
  ⟨3599017,3880273⟩,
  ⟨3598976,3880236⟩,
  ⟨3598934,3880199⟩,
  ⟨3598893,3880161⟩,
  ⟨3598852,3880124⟩,
  ⟨3598810,3880087⟩,
  ⟨3598769,3880049⟩,
  ⟨3598728,3880012⟩,
  ⟨3598686,3879975⟩,
  ⟨3598645,3879938⟩,
  ⟨3598604,3879900⟩,
  ⟨3598562,3879863⟩,
  ⟨3598521,3879826⟩,
  ⟨3598480,3879789⟩,
  ⟨3598438,3879751⟩
]

theorem screenA537900Block13024_13056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13024 screenA537900Boundary13056 screenA537900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13024 screenA537900Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13056_13088 : List CellEndpoint := [
  ⟨3598397,3879714⟩,
  ⟨3598356,3879677⟩,
  ⟨3598315,3879639⟩,
  ⟨3598273,3879602⟩,
  ⟨3598232,3879565⟩,
  ⟨3598191,3879528⟩,
  ⟨3598149,3879490⟩,
  ⟨3598108,3879453⟩,
  ⟨3598067,3879416⟩,
  ⟨3598026,3879379⟩,
  ⟨3597984,3879342⟩,
  ⟨3597943,3879304⟩,
  ⟨3597902,3879267⟩,
  ⟨3597860,3879230⟩,
  ⟨3597819,3879193⟩,
  ⟨3597778,3879155⟩,
  ⟨3597737,3879118⟩,
  ⟨3597695,3879081⟩,
  ⟨3597654,3879044⟩,
  ⟨3597613,3879006⟩,
  ⟨3597572,3878969⟩,
  ⟨3597530,3878932⟩,
  ⟨3597489,3878895⟩,
  ⟨3597448,3878858⟩,
  ⟨3597407,3878820⟩,
  ⟨3597365,3878783⟩,
  ⟨3597324,3878746⟩,
  ⟨3597283,3878709⟩,
  ⟨3597242,3878672⟩,
  ⟨3597200,3878634⟩,
  ⟨3597159,3878597⟩,
  ⟨3597118,3878560⟩
]

theorem screenA537900Block13056_13088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13056 screenA537900Boundary13088 screenA537900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13056 screenA537900Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13088_13120 : List CellEndpoint := [
  ⟨3597077,3878523⟩,
  ⟨3597035,3878486⟩,
  ⟨3596994,3878449⟩,
  ⟨3596953,3878411⟩,
  ⟨3596912,3878374⟩,
  ⟨3596871,3878337⟩,
  ⟨3596829,3878300⟩,
  ⟨3596788,3878263⟩,
  ⟨3596747,3878226⟩,
  ⟨3596706,3878188⟩,
  ⟨3596664,3878151⟩,
  ⟨3596623,3878114⟩,
  ⟨3596582,3878077⟩,
  ⟨3596541,3878040⟩,
  ⟨3596500,3878003⟩,
  ⟨3596459,3877965⟩,
  ⟨3596417,3877928⟩,
  ⟨3596376,3877891⟩,
  ⟨3596335,3877854⟩,
  ⟨3596294,3877817⟩,
  ⟨3596253,3877780⟩,
  ⟨3596211,3877743⟩,
  ⟨3596170,3877706⟩,
  ⟨3596129,3877668⟩,
  ⟨3596088,3877631⟩,
  ⟨3596047,3877594⟩,
  ⟨3596006,3877557⟩,
  ⟨3595964,3877520⟩,
  ⟨3595923,3877483⟩,
  ⟨3595882,3877446⟩,
  ⟨3595841,3877409⟩,
  ⟨3595800,3877372⟩
]

theorem screenA537900Block13088_13120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13088 screenA537900Boundary13120 screenA537900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13088 screenA537900Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13120_13152 : List CellEndpoint := [
  ⟨3595759,3877334⟩,
  ⟨3595718,3877297⟩,
  ⟨3595676,3877260⟩,
  ⟨3595635,3877223⟩,
  ⟨3595594,3877186⟩,
  ⟨3595553,3877149⟩,
  ⟨3595512,3877112⟩,
  ⟨3595471,3877075⟩,
  ⟨3595430,3877038⟩,
  ⟨3595388,3877001⟩,
  ⟨3595347,3876964⟩,
  ⟨3595306,3876926⟩,
  ⟨3595265,3876889⟩,
  ⟨3595224,3876852⟩,
  ⟨3595183,3876815⟩,
  ⟨3595142,3876778⟩,
  ⟨3595101,3876741⟩,
  ⟨3595059,3876704⟩,
  ⟨3595018,3876667⟩,
  ⟨3594977,3876630⟩,
  ⟨3594936,3876593⟩,
  ⟨3594895,3876556⟩,
  ⟨3594854,3876519⟩,
  ⟨3594813,3876482⟩,
  ⟨3594772,3876445⟩,
  ⟨3594731,3876408⟩,
  ⟨3594690,3876371⟩,
  ⟨3594649,3876334⟩,
  ⟨3594607,3876297⟩,
  ⟨3594566,3876260⟩,
  ⟨3594525,3876223⟩,
  ⟨3594484,3876185⟩
]

theorem screenA537900Block13120_13152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13120 screenA537900Boundary13152 screenA537900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13120 screenA537900Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13152_13184 : List CellEndpoint := [
  ⟨3594443,3876148⟩,
  ⟨3594402,3876111⟩,
  ⟨3594361,3876074⟩,
  ⟨3594320,3876037⟩,
  ⟨3594279,3876000⟩,
  ⟨3594238,3875963⟩,
  ⟨3594197,3875926⟩,
  ⟨3594156,3875889⟩,
  ⟨3594115,3875852⟩,
  ⟨3594074,3875815⟩,
  ⟨3594033,3875778⟩,
  ⟨3593992,3875741⟩,
  ⟨3593950,3875704⟩,
  ⟨3593909,3875667⟩,
  ⟨3593868,3875630⟩,
  ⟨3593827,3875593⟩,
  ⟨3593786,3875556⟩,
  ⟨3593745,3875519⟩,
  ⟨3593704,3875483⟩,
  ⟨3593663,3875446⟩,
  ⟨3593622,3875409⟩,
  ⟨3593581,3875372⟩,
  ⟨3593540,3875335⟩,
  ⟨3593499,3875298⟩,
  ⟨3593458,3875261⟩,
  ⟨3593417,3875224⟩,
  ⟨3593376,3875187⟩,
  ⟨3593335,3875150⟩,
  ⟨3593294,3875113⟩,
  ⟨3593253,3875076⟩,
  ⟨3593212,3875039⟩,
  ⟨3593171,3875002⟩
]

theorem screenA537900Block13152_13184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13152 screenA537900Boundary13184 screenA537900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13152 screenA537900Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13184_13216 : List CellEndpoint := [
  ⟨3593130,3874965⟩,
  ⟨3593089,3874928⟩,
  ⟨3593048,3874891⟩,
  ⟨3593007,3874854⟩,
  ⟨3592966,3874817⟩,
  ⟨3592925,3874780⟩,
  ⟨3592884,3874743⟩,
  ⟨3592843,3874707⟩,
  ⟨3592802,3874670⟩,
  ⟨3592761,3874633⟩,
  ⟨3592720,3874596⟩,
  ⟨3592679,3874559⟩,
  ⟨3592638,3874522⟩,
  ⟨3592597,3874485⟩,
  ⟨3592557,3874448⟩,
  ⟨3592516,3874411⟩,
  ⟨3592475,3874374⟩,
  ⟨3592434,3874337⟩,
  ⟨3592393,3874301⟩,
  ⟨3592352,3874264⟩,
  ⟨3592311,3874227⟩,
  ⟨3592270,3874190⟩,
  ⟨3592229,3874153⟩,
  ⟨3592188,3874116⟩,
  ⟨3592147,3874079⟩,
  ⟨3592106,3874042⟩,
  ⟨3592065,3874005⟩,
  ⟨3592024,3873969⟩,
  ⟨3591983,3873932⟩,
  ⟨3591942,3873895⟩,
  ⟨3591902,3873858⟩,
  ⟨3591861,3873821⟩
]

theorem screenA537900Block13184_13216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13184 screenA537900Boundary13216 screenA537900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13184 screenA537900Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13216_13248 : List CellEndpoint := [
  ⟨3591820,3873784⟩,
  ⟨3591779,3873747⟩,
  ⟨3591738,3873711⟩,
  ⟨3591697,3873674⟩,
  ⟨3591656,3873637⟩,
  ⟨3591615,3873600⟩,
  ⟨3591574,3873563⟩,
  ⟨3591533,3873526⟩,
  ⟨3591493,3873489⟩,
  ⟨3591452,3873453⟩,
  ⟨3591411,3873416⟩,
  ⟨3591370,3873379⟩,
  ⟨3591329,3873342⟩,
  ⟨3591288,3873305⟩,
  ⟨3591247,3873268⟩,
  ⟨3591206,3873232⟩,
  ⟨3591165,3873195⟩,
  ⟨3591125,3873158⟩,
  ⟨3591084,3873121⟩,
  ⟨3591043,3873084⟩,
  ⟨3591002,3873048⟩,
  ⟨3590961,3873011⟩,
  ⟨3590920,3872974⟩,
  ⟨3590879,3872937⟩,
  ⟨3590839,3872900⟩,
  ⟨3590798,3872863⟩,
  ⟨3590757,3872827⟩,
  ⟨3590716,3872790⟩,
  ⟨3590675,3872753⟩,
  ⟨3590634,3872716⟩,
  ⟨3590593,3872680⟩,
  ⟨3590553,3872643⟩
]

theorem screenA537900Block13216_13248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13216 screenA537900Boundary13248 screenA537900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13216 screenA537900Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13248_13280 : List CellEndpoint := [
  ⟨3590512,3872606⟩,
  ⟨3590471,3872569⟩,
  ⟨3590430,3872532⟩,
  ⟨3590389,3872496⟩,
  ⟨3590348,3872459⟩,
  ⟨3590308,3872422⟩,
  ⟨3590267,3872385⟩,
  ⟨3590226,3872349⟩,
  ⟨3590185,3872312⟩,
  ⟨3590144,3872275⟩,
  ⟨3590103,3872238⟩,
  ⟨3590063,3872202⟩,
  ⟨3590022,3872165⟩,
  ⟨3589981,3872128⟩,
  ⟨3589940,3872091⟩,
  ⟨3589899,3872055⟩,
  ⟨3589859,3872018⟩,
  ⟨3589818,3871981⟩,
  ⟨3589777,3871944⟩,
  ⟨3589736,3871908⟩,
  ⟨3589695,3871871⟩,
  ⟨3589655,3871834⟩,
  ⟨3589614,3871797⟩,
  ⟨3589573,3871761⟩,
  ⟨3589532,3871724⟩,
  ⟨3589492,3871687⟩,
  ⟨3589451,3871650⟩,
  ⟨3589410,3871614⟩,
  ⟨3589369,3871577⟩,
  ⟨3589328,3871540⟩,
  ⟨3589288,3871504⟩,
  ⟨3589247,3871467⟩
]

theorem screenA537900Block13248_13280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13248 screenA537900Boundary13280 screenA537900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13248 screenA537900Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13280_13312 : List CellEndpoint := [
  ⟨3589206,3871430⟩,
  ⟨3589165,3871393⟩,
  ⟨3589125,3871357⟩,
  ⟨3589084,3871320⟩,
  ⟨3589043,3871283⟩,
  ⟨3589002,3871247⟩,
  ⟨3588962,3871210⟩,
  ⟨3588921,3871173⟩,
  ⟨3588880,3871137⟩,
  ⟨3588839,3871100⟩,
  ⟨3588799,3871063⟩,
  ⟨3588758,3871027⟩,
  ⟨3588717,3870990⟩,
  ⟨3588677,3870953⟩,
  ⟨3588636,3870917⟩,
  ⟨3588595,3870880⟩,
  ⟨3588554,3870843⟩,
  ⟨3588514,3870807⟩,
  ⟨3588473,3870770⟩,
  ⟨3588432,3870733⟩,
  ⟨3588391,3870697⟩,
  ⟨3588351,3870660⟩,
  ⟨3588310,3870623⟩,
  ⟨3588269,3870587⟩,
  ⟨3588229,3870550⟩,
  ⟨3588188,3870513⟩,
  ⟨3588147,3870477⟩,
  ⟨3588107,3870440⟩,
  ⟨3588066,3870403⟩,
  ⟨3588025,3870367⟩,
  ⟨3587984,3870330⟩,
  ⟨3587944,3870294⟩
]

theorem screenA537900Block13280_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13280 screenA537900Boundary13312 screenA537900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13280 screenA537900Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12800_12864 : List CellEndpoint := screenA537900Rows12800_12832++screenA537900Rows12832_12864
theorem screenA537900Block12800_12864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12800 screenA537900Boundary12864 screenA537900Rows12800_12864 :=
  screenA537900Block12800_12832.append screenA537900Block12832_12864

def screenA537900Rows12864_12928 : List CellEndpoint := screenA537900Rows12864_12896++screenA537900Rows12896_12928
theorem screenA537900Block12864_12928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12864 screenA537900Boundary12928 screenA537900Rows12864_12928 :=
  screenA537900Block12864_12896.append screenA537900Block12896_12928

def screenA537900Rows12800_12928 : List CellEndpoint := screenA537900Rows12800_12864++screenA537900Rows12864_12928
theorem screenA537900Block12800_12928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12800 screenA537900Boundary12928 screenA537900Rows12800_12928 :=
  screenA537900Block12800_12864.append screenA537900Block12864_12928

def screenA537900Rows12928_12992 : List CellEndpoint := screenA537900Rows12928_12960++screenA537900Rows12960_12992
theorem screenA537900Block12928_12992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12928 screenA537900Boundary12992 screenA537900Rows12928_12992 :=
  screenA537900Block12928_12960.append screenA537900Block12960_12992

def screenA537900Rows12992_13056 : List CellEndpoint := screenA537900Rows12992_13024++screenA537900Rows13024_13056
theorem screenA537900Block12992_13056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12992 screenA537900Boundary13056 screenA537900Rows12992_13056 :=
  screenA537900Block12992_13024.append screenA537900Block13024_13056

def screenA537900Rows12928_13056 : List CellEndpoint := screenA537900Rows12928_12992++screenA537900Rows12992_13056
theorem screenA537900Block12928_13056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12928 screenA537900Boundary13056 screenA537900Rows12928_13056 :=
  screenA537900Block12928_12992.append screenA537900Block12992_13056

def screenA537900Rows12800_13056 : List CellEndpoint := screenA537900Rows12800_12928++screenA537900Rows12928_13056
theorem screenA537900Block12800_13056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12800 screenA537900Boundary13056 screenA537900Rows12800_13056 :=
  screenA537900Block12800_12928.append screenA537900Block12928_13056

def screenA537900Rows13056_13120 : List CellEndpoint := screenA537900Rows13056_13088++screenA537900Rows13088_13120
theorem screenA537900Block13056_13120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13056 screenA537900Boundary13120 screenA537900Rows13056_13120 :=
  screenA537900Block13056_13088.append screenA537900Block13088_13120

def screenA537900Rows13120_13184 : List CellEndpoint := screenA537900Rows13120_13152++screenA537900Rows13152_13184
theorem screenA537900Block13120_13184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13120 screenA537900Boundary13184 screenA537900Rows13120_13184 :=
  screenA537900Block13120_13152.append screenA537900Block13152_13184

def screenA537900Rows13056_13184 : List CellEndpoint := screenA537900Rows13056_13120++screenA537900Rows13120_13184
theorem screenA537900Block13056_13184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13056 screenA537900Boundary13184 screenA537900Rows13056_13184 :=
  screenA537900Block13056_13120.append screenA537900Block13120_13184

def screenA537900Rows13184_13248 : List CellEndpoint := screenA537900Rows13184_13216++screenA537900Rows13216_13248
theorem screenA537900Block13184_13248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13184 screenA537900Boundary13248 screenA537900Rows13184_13248 :=
  screenA537900Block13184_13216.append screenA537900Block13216_13248

def screenA537900Rows13248_13312 : List CellEndpoint := screenA537900Rows13248_13280++screenA537900Rows13280_13312
theorem screenA537900Block13248_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13248 screenA537900Boundary13312 screenA537900Rows13248_13312 :=
  screenA537900Block13248_13280.append screenA537900Block13280_13312

def screenA537900Rows13184_13312 : List CellEndpoint := screenA537900Rows13184_13248++screenA537900Rows13248_13312
theorem screenA537900Block13184_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13184 screenA537900Boundary13312 screenA537900Rows13184_13312 :=
  screenA537900Block13184_13248.append screenA537900Block13248_13312

def screenA537900Rows13056_13312 : List CellEndpoint := screenA537900Rows13056_13184++screenA537900Rows13184_13312
theorem screenA537900Block13056_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13056 screenA537900Boundary13312 screenA537900Rows13056_13312 :=
  screenA537900Block13056_13184.append screenA537900Block13184_13312

def screenA537900Rows12800_13312 : List CellEndpoint := screenA537900Rows12800_13056++screenA537900Rows13056_13312
theorem screenA537900Block12800_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12800 screenA537900Boundary13312 screenA537900Rows12800_13312 :=
  screenA537900Block12800_13056.append screenA537900Block13056_13312

end V8.RealModel.ScreenGrid
