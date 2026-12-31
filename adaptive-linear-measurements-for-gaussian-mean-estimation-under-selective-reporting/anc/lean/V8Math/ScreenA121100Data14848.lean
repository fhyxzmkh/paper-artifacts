import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows14848_14880 : List CellEndpoint := [
  ⟨3081262,3408173⟩,
  ⟨3081219,3408137⟩,
  ⟨3081176,3408100⟩,
  ⟨3081133,3408063⟩,
  ⟨3081091,3408026⟩,
  ⟨3081048,3407990⟩,
  ⟨3081005,3407953⟩,
  ⟨3080962,3407916⟩,
  ⟨3080920,3407879⟩,
  ⟨3080877,3407843⟩,
  ⟨3080834,3407806⟩,
  ⟨3080791,3407769⟩,
  ⟨3080749,3407733⟩,
  ⟨3080706,3407696⟩,
  ⟨3080663,3407659⟩,
  ⟨3080620,3407622⟩,
  ⟨3080578,3407586⟩,
  ⟨3080535,3407549⟩,
  ⟨3080492,3407512⟩,
  ⟨3080449,3407476⟩,
  ⟨3080407,3407439⟩,
  ⟨3080364,3407402⟩,
  ⟨3080321,3407365⟩,
  ⟨3080278,3407329⟩,
  ⟨3080236,3407292⟩,
  ⟨3080193,3407255⟩,
  ⟨3080150,3407219⟩,
  ⟨3080107,3407182⟩,
  ⟨3080065,3407145⟩,
  ⟨3080022,3407108⟩,
  ⟨3079979,3407072⟩,
  ⟨3079936,3407035⟩
]

theorem screenA121100Block14848_14880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14848 screenA121100Boundary14880 screenA121100Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14848 screenA121100Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14880_14912 : List CellEndpoint := [
  ⟨3079894,3406998⟩,
  ⟨3079851,3406962⟩,
  ⟨3079808,3406925⟩,
  ⟨3079766,3406888⟩,
  ⟨3079723,3406852⟩,
  ⟨3079680,3406815⟩,
  ⟨3079637,3406778⟩,
  ⟨3079595,3406742⟩,
  ⟨3079552,3406705⟩,
  ⟨3079509,3406668⟩,
  ⟨3079467,3406632⟩,
  ⟨3079424,3406595⟩,
  ⟨3079381,3406558⟩,
  ⟨3079339,3406522⟩,
  ⟨3079296,3406485⟩,
  ⟨3079253,3406448⟩,
  ⟨3079210,3406412⟩,
  ⟨3079168,3406375⟩,
  ⟨3079125,3406338⟩,
  ⟨3079082,3406302⟩,
  ⟨3079040,3406265⟩,
  ⟨3078997,3406228⟩,
  ⟨3078954,3406192⟩,
  ⟨3078912,3406155⟩,
  ⟨3078869,3406119⟩,
  ⟨3078826,3406082⟩,
  ⟨3078784,3406045⟩,
  ⟨3078741,3406009⟩,
  ⟨3078698,3405972⟩,
  ⟨3078656,3405935⟩,
  ⟨3078613,3405899⟩,
  ⟨3078570,3405862⟩
]

theorem screenA121100Block14880_14912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14880 screenA121100Boundary14912 screenA121100Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14880 screenA121100Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14912_14944 : List CellEndpoint := [
  ⟨3078528,3405826⟩,
  ⟨3078485,3405789⟩,
  ⟨3078442,3405752⟩,
  ⟨3078400,3405716⟩,
  ⟨3078357,3405679⟩,
  ⟨3078315,3405642⟩,
  ⟨3078272,3405606⟩,
  ⟨3078229,3405569⟩,
  ⟨3078187,3405533⟩,
  ⟨3078144,3405496⟩,
  ⟨3078101,3405459⟩,
  ⟨3078059,3405423⟩,
  ⟨3078016,3405386⟩,
  ⟨3077973,3405350⟩,
  ⟨3077931,3405313⟩,
  ⟨3077888,3405277⟩,
  ⟨3077846,3405240⟩,
  ⟨3077803,3405203⟩,
  ⟨3077760,3405167⟩,
  ⟨3077718,3405130⟩,
  ⟨3077675,3405094⟩,
  ⟨3077633,3405057⟩,
  ⟨3077590,3405020⟩,
  ⟨3077547,3404984⟩,
  ⟨3077505,3404947⟩,
  ⟨3077462,3404911⟩,
  ⟨3077420,3404874⟩,
  ⟨3077377,3404838⟩,
  ⟨3077334,3404801⟩,
  ⟨3077292,3404765⟩,
  ⟨3077249,3404728⟩,
  ⟨3077207,3404691⟩
]

theorem screenA121100Block14912_14944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14912 screenA121100Boundary14944 screenA121100Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14912 screenA121100Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14944_14976 : List CellEndpoint := [
  ⟨3077164,3404655⟩,
  ⟨3077121,3404618⟩,
  ⟨3077079,3404582⟩,
  ⟨3077036,3404545⟩,
  ⟨3076994,3404509⟩,
  ⟨3076951,3404472⟩,
  ⟨3076909,3404436⟩,
  ⟨3076866,3404399⟩,
  ⟨3076823,3404363⟩,
  ⟨3076781,3404326⟩,
  ⟨3076738,3404289⟩,
  ⟨3076696,3404253⟩,
  ⟨3076653,3404216⟩,
  ⟨3076611,3404180⟩,
  ⟨3076568,3404143⟩,
  ⟨3076525,3404107⟩,
  ⟨3076483,3404070⟩,
  ⟨3076440,3404034⟩,
  ⟨3076398,3403997⟩,
  ⟨3076355,3403961⟩,
  ⟨3076313,3403924⟩,
  ⟨3076270,3403888⟩,
  ⟨3076228,3403851⟩,
  ⟨3076185,3403815⟩,
  ⟨3076143,3403778⟩,
  ⟨3076100,3403742⟩,
  ⟨3076057,3403705⟩,
  ⟨3076015,3403669⟩,
  ⟨3075972,3403632⟩,
  ⟨3075930,3403596⟩,
  ⟨3075887,3403559⟩,
  ⟨3075845,3403523⟩
]

theorem screenA121100Block14944_14976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14944 screenA121100Boundary14976 screenA121100Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14944 screenA121100Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14976_15008 : List CellEndpoint := [
  ⟨3075802,3403486⟩,
  ⟨3075760,3403450⟩,
  ⟨3075717,3403413⟩,
  ⟨3075675,3403377⟩,
  ⟨3075632,3403340⟩,
  ⟨3075590,3403304⟩,
  ⟨3075547,3403267⟩,
  ⟨3075505,3403231⟩,
  ⟨3075462,3403195⟩,
  ⟨3075420,3403158⟩,
  ⟨3075377,3403122⟩,
  ⟨3075335,3403085⟩,
  ⟨3075292,3403049⟩,
  ⟨3075250,3403012⟩,
  ⟨3075207,3402976⟩,
  ⟨3075165,3402939⟩,
  ⟨3075122,3402903⟩,
  ⟨3075080,3402866⟩,
  ⟨3075037,3402830⟩,
  ⟨3074995,3402794⟩,
  ⟨3074952,3402757⟩,
  ⟨3074910,3402721⟩,
  ⟨3074867,3402684⟩,
  ⟨3074825,3402648⟩,
  ⟨3074782,3402611⟩,
  ⟨3074740,3402575⟩,
  ⟨3074697,3402538⟩,
  ⟨3074655,3402502⟩,
  ⟨3074612,3402466⟩,
  ⟨3074570,3402429⟩,
  ⟨3074528,3402393⟩,
  ⟨3074485,3402356⟩
]

theorem screenA121100Block14976_15008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14976 screenA121100Boundary15008 screenA121100Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14976 screenA121100Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15008_15040 : List CellEndpoint := [
  ⟨3074443,3402320⟩,
  ⟨3074400,3402284⟩,
  ⟨3074358,3402247⟩,
  ⟨3074315,3402211⟩,
  ⟨3074273,3402174⟩,
  ⟨3074230,3402138⟩,
  ⟨3074188,3402101⟩,
  ⟨3074145,3402065⟩,
  ⟨3074103,3402029⟩,
  ⟨3074061,3401992⟩,
  ⟨3074018,3401956⟩,
  ⟨3073976,3401919⟩,
  ⟨3073933,3401883⟩,
  ⟨3073891,3401847⟩,
  ⟨3073848,3401810⟩,
  ⟨3073806,3401774⟩,
  ⟨3073763,3401738⟩,
  ⟨3073721,3401701⟩,
  ⟨3073679,3401665⟩,
  ⟨3073636,3401628⟩,
  ⟨3073594,3401592⟩,
  ⟨3073551,3401556⟩,
  ⟨3073509,3401519⟩,
  ⟨3073467,3401483⟩,
  ⟨3073424,3401447⟩,
  ⟨3073382,3401410⟩,
  ⟨3073339,3401374⟩,
  ⟨3073297,3401337⟩,
  ⟨3073254,3401301⟩,
  ⟨3073212,3401265⟩,
  ⟨3073170,3401228⟩,
  ⟨3073127,3401192⟩
]

theorem screenA121100Block15008_15040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15008 screenA121100Boundary15040 screenA121100Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15008 screenA121100Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15040_15072 : List CellEndpoint := [
  ⟨3073085,3401156⟩,
  ⟨3073042,3401119⟩,
  ⟨3073000,3401083⟩,
  ⟨3072958,3401047⟩,
  ⟨3072915,3401010⟩,
  ⟨3072873,3400974⟩,
  ⟨3072831,3400938⟩,
  ⟨3072788,3400901⟩,
  ⟨3072746,3400865⟩,
  ⟨3072703,3400829⟩,
  ⟨3072661,3400792⟩,
  ⟨3072619,3400756⟩,
  ⟨3072576,3400720⟩,
  ⟨3072534,3400683⟩,
  ⟨3072492,3400647⟩,
  ⟨3072449,3400611⟩,
  ⟨3072407,3400574⟩,
  ⟨3072364,3400538⟩,
  ⟨3072322,3400502⟩,
  ⟨3072280,3400465⟩,
  ⟨3072237,3400429⟩,
  ⟨3072195,3400393⟩,
  ⟨3072153,3400356⟩,
  ⟨3072110,3400320⟩,
  ⟨3072068,3400284⟩,
  ⟨3072026,3400248⟩,
  ⟨3071983,3400211⟩,
  ⟨3071941,3400175⟩,
  ⟨3071899,3400139⟩,
  ⟨3071856,3400102⟩,
  ⟨3071814,3400066⟩,
  ⟨3071772,3400030⟩
]

theorem screenA121100Block15040_15072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15040 screenA121100Boundary15072 screenA121100Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15040 screenA121100Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15072_15104 : List CellEndpoint := [
  ⟨3071729,3399994⟩,
  ⟨3071687,3399957⟩,
  ⟨3071645,3399921⟩,
  ⟨3071602,3399885⟩,
  ⟨3071560,3399848⟩,
  ⟨3071518,3399812⟩,
  ⟨3071475,3399776⟩,
  ⟨3071433,3399740⟩,
  ⟨3071391,3399703⟩,
  ⟨3071348,3399667⟩,
  ⟨3071306,3399631⟩,
  ⟨3071264,3399595⟩,
  ⟨3071221,3399558⟩,
  ⟨3071179,3399522⟩,
  ⟨3071137,3399486⟩,
  ⟨3071094,3399449⟩,
  ⟨3071052,3399413⟩,
  ⟨3071010,3399377⟩,
  ⟨3070968,3399341⟩,
  ⟨3070925,3399304⟩,
  ⟨3070883,3399268⟩,
  ⟨3070841,3399232⟩,
  ⟨3070798,3399196⟩,
  ⟨3070756,3399160⟩,
  ⟨3070714,3399123⟩,
  ⟨3070672,3399087⟩,
  ⟨3070629,3399051⟩,
  ⟨3070587,3399015⟩,
  ⟨3070545,3398978⟩,
  ⟨3070502,3398942⟩,
  ⟨3070460,3398906⟩,
  ⟨3070418,3398870⟩
]

theorem screenA121100Block15072_15104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15072 screenA121100Boundary15104 screenA121100Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15072 screenA121100Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15104_15136 : List CellEndpoint := [
  ⟨3070376,3398833⟩,
  ⟨3070333,3398797⟩,
  ⟨3070291,3398761⟩,
  ⟨3070249,3398725⟩,
  ⟨3070207,3398689⟩,
  ⟨3070164,3398652⟩,
  ⟨3070122,3398616⟩,
  ⟨3070080,3398580⟩,
  ⟨3070038,3398544⟩,
  ⟨3069995,3398508⟩,
  ⟨3069953,3398471⟩,
  ⟨3069911,3398435⟩,
  ⟨3069869,3398399⟩,
  ⟨3069826,3398363⟩,
  ⟨3069784,3398327⟩,
  ⟨3069742,3398290⟩,
  ⟨3069700,3398254⟩,
  ⟨3069657,3398218⟩,
  ⟨3069615,3398182⟩,
  ⟨3069573,3398146⟩,
  ⟨3069531,3398110⟩,
  ⟨3069488,3398073⟩,
  ⟨3069446,3398037⟩,
  ⟨3069404,3398001⟩,
  ⟨3069362,3397965⟩,
  ⟨3069320,3397929⟩,
  ⟨3069277,3397893⟩,
  ⟨3069235,3397856⟩,
  ⟨3069193,3397820⟩,
  ⟨3069151,3397784⟩,
  ⟨3069108,3397748⟩,
  ⟨3069066,3397712⟩
]

theorem screenA121100Block15104_15136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15104 screenA121100Boundary15136 screenA121100Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15104 screenA121100Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15136_15168 : List CellEndpoint := [
  ⟨3069024,3397676⟩,
  ⟨3068982,3397639⟩,
  ⟨3068940,3397603⟩,
  ⟨3068897,3397567⟩,
  ⟨3068855,3397531⟩,
  ⟨3068813,3397495⟩,
  ⟨3068771,3397459⟩,
  ⟨3068729,3397423⟩,
  ⟨3068687,3397386⟩,
  ⟨3068644,3397350⟩,
  ⟨3068602,3397314⟩,
  ⟨3068560,3397278⟩,
  ⟨3068518,3397242⟩,
  ⟨3068476,3397206⟩,
  ⟨3068433,3397170⟩,
  ⟨3068391,3397134⟩,
  ⟨3068349,3397097⟩,
  ⟨3068307,3397061⟩,
  ⟨3068265,3397025⟩,
  ⟨3068223,3396989⟩,
  ⟨3068180,3396953⟩,
  ⟨3068138,3396917⟩,
  ⟨3068096,3396881⟩,
  ⟨3068054,3396845⟩,
  ⟨3068012,3396809⟩,
  ⟨3067970,3396772⟩,
  ⟨3067927,3396736⟩,
  ⟨3067885,3396700⟩,
  ⟨3067843,3396664⟩,
  ⟨3067801,3396628⟩,
  ⟨3067759,3396592⟩,
  ⟨3067717,3396556⟩
]

theorem screenA121100Block15136_15168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15136 screenA121100Boundary15168 screenA121100Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15136 screenA121100Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15168_15200 : List CellEndpoint := [
  ⟨3067675,3396520⟩,
  ⟨3067632,3396484⟩,
  ⟨3067590,3396448⟩,
  ⟨3067548,3396412⟩,
  ⟨3067506,3396375⟩,
  ⟨3067464,3396339⟩,
  ⟨3067422,3396303⟩,
  ⟨3067380,3396267⟩,
  ⟨3067337,3396231⟩,
  ⟨3067295,3396195⟩,
  ⟨3067253,3396159⟩,
  ⟨3067211,3396123⟩,
  ⟨3067169,3396087⟩,
  ⟨3067127,3396051⟩,
  ⟨3067085,3396015⟩,
  ⟨3067043,3395979⟩,
  ⟨3067000,3395943⟩,
  ⟨3066958,3395907⟩,
  ⟨3066916,3395871⟩,
  ⟨3066874,3395835⟩,
  ⟨3066832,3395798⟩,
  ⟨3066790,3395762⟩,
  ⟨3066748,3395726⟩,
  ⟨3066706,3395690⟩,
  ⟨3066664,3395654⟩,
  ⟨3066621,3395618⟩,
  ⟨3066579,3395582⟩,
  ⟨3066537,3395546⟩,
  ⟨3066495,3395510⟩,
  ⟨3066453,3395474⟩,
  ⟨3066411,3395438⟩,
  ⟨3066369,3395402⟩
]

theorem screenA121100Block15168_15200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15168 screenA121100Boundary15200 screenA121100Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15168 screenA121100Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15200_15232 : List CellEndpoint := [
  ⟨3066327,3395366⟩,
  ⟨3066285,3395330⟩,
  ⟨3066243,3395294⟩,
  ⟨3066201,3395258⟩,
  ⟨3066159,3395222⟩,
  ⟨3066116,3395186⟩,
  ⟨3066074,3395150⟩,
  ⟨3066032,3395114⟩,
  ⟨3065990,3395078⟩,
  ⟨3065948,3395042⟩,
  ⟨3065906,3395006⟩,
  ⟨3065864,3394970⟩,
  ⟨3065822,3394934⟩,
  ⟨3065780,3394898⟩,
  ⟨3065738,3394862⟩,
  ⟨3065696,3394826⟩,
  ⟨3065654,3394790⟩,
  ⟨3065612,3394754⟩,
  ⟨3065570,3394718⟩,
  ⟨3065528,3394682⟩,
  ⟨3065486,3394646⟩,
  ⟨3065444,3394610⟩,
  ⟨3065402,3394574⟩,
  ⟨3065360,3394538⟩,
  ⟨3065317,3394502⟩,
  ⟨3065275,3394466⟩,
  ⟨3065233,3394430⟩,
  ⟨3065191,3394394⟩,
  ⟨3065149,3394358⟩,
  ⟨3065107,3394322⟩,
  ⟨3065065,3394286⟩,
  ⟨3065023,3394250⟩
]

theorem screenA121100Block15200_15232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15200 screenA121100Boundary15232 screenA121100Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15200 screenA121100Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15232_15264 : List CellEndpoint := [
  ⟨3064981,3394214⟩,
  ⟨3064939,3394178⟩,
  ⟨3064897,3394143⟩,
  ⟨3064855,3394107⟩,
  ⟨3064813,3394071⟩,
  ⟨3064771,3394035⟩,
  ⟨3064729,3393999⟩,
  ⟨3064687,3393963⟩,
  ⟨3064645,3393927⟩,
  ⟨3064603,3393891⟩,
  ⟨3064561,3393855⟩,
  ⟨3064519,3393819⟩,
  ⟨3064477,3393783⟩,
  ⟨3064435,3393747⟩,
  ⟨3064393,3393711⟩,
  ⟨3064351,3393675⟩,
  ⟨3064309,3393639⟩,
  ⟨3064267,3393603⟩,
  ⟨3064225,3393568⟩,
  ⟨3064183,3393532⟩,
  ⟨3064141,3393496⟩,
  ⟨3064099,3393460⟩,
  ⟨3064057,3393424⟩,
  ⟨3064015,3393388⟩,
  ⟨3063973,3393352⟩,
  ⟨3063931,3393316⟩,
  ⟨3063889,3393280⟩,
  ⟨3063847,3393244⟩,
  ⟨3063805,3393208⟩,
  ⟨3063763,3393173⟩,
  ⟨3063722,3393137⟩,
  ⟨3063680,3393101⟩
]

theorem screenA121100Block15232_15264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15232 screenA121100Boundary15264 screenA121100Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15232 screenA121100Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15264_15296 : List CellEndpoint := [
  ⟨3063638,3393065⟩,
  ⟨3063596,3393029⟩,
  ⟨3063554,3392993⟩,
  ⟨3063512,3392957⟩,
  ⟨3063470,3392921⟩,
  ⟨3063428,3392885⟩,
  ⟨3063386,3392850⟩,
  ⟨3063344,3392814⟩,
  ⟨3063302,3392778⟩,
  ⟨3063260,3392742⟩,
  ⟨3063218,3392706⟩,
  ⟨3063176,3392670⟩,
  ⟨3063134,3392634⟩,
  ⟨3063092,3392598⟩,
  ⟨3063050,3392563⟩,
  ⟨3063008,3392527⟩,
  ⟨3062967,3392491⟩,
  ⟨3062925,3392455⟩,
  ⟨3062883,3392419⟩,
  ⟨3062841,3392383⟩,
  ⟨3062799,3392347⟩,
  ⟨3062757,3392312⟩,
  ⟨3062715,3392276⟩,
  ⟨3062673,3392240⟩,
  ⟨3062631,3392204⟩,
  ⟨3062589,3392168⟩,
  ⟨3062547,3392132⟩,
  ⟨3062506,3392097⟩,
  ⟨3062464,3392061⟩,
  ⟨3062422,3392025⟩,
  ⟨3062380,3391989⟩,
  ⟨3062338,3391953⟩
]

theorem screenA121100Block15264_15296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15264 screenA121100Boundary15296 screenA121100Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15264 screenA121100Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15296_15328 : List CellEndpoint := [
  ⟨3062296,3391917⟩,
  ⟨3062254,3391882⟩,
  ⟨3062212,3391846⟩,
  ⟨3062170,3391810⟩,
  ⟨3062128,3391774⟩,
  ⟨3062087,3391738⟩,
  ⟨3062045,3391702⟩,
  ⟨3062003,3391667⟩,
  ⟨3061961,3391631⟩,
  ⟨3061919,3391595⟩,
  ⟨3061877,3391559⟩,
  ⟨3061835,3391523⟩,
  ⟨3061793,3391488⟩,
  ⟨3061752,3391452⟩,
  ⟨3061710,3391416⟩,
  ⟨3061668,3391380⟩,
  ⟨3061626,3391344⟩,
  ⟨3061584,3391309⟩,
  ⟨3061542,3391273⟩,
  ⟨3061500,3391237⟩,
  ⟨3061459,3391201⟩,
  ⟨3061417,3391165⟩,
  ⟨3061375,3391130⟩,
  ⟨3061333,3391094⟩,
  ⟨3061291,3391058⟩,
  ⟨3061249,3391022⟩,
  ⟨3061207,3390987⟩,
  ⟨3061166,3390951⟩,
  ⟨3061124,3390915⟩,
  ⟨3061082,3390879⟩,
  ⟨3061040,3390844⟩,
  ⟨3060998,3390808⟩
]

theorem screenA121100Block15296_15328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15296 screenA121100Boundary15328 screenA121100Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15296 screenA121100Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15328_15360 : List CellEndpoint := [
  ⟨3060956,3390772⟩,
  ⟨3060915,3390736⟩,
  ⟨3060873,3390700⟩,
  ⟨3060831,3390665⟩,
  ⟨3060789,3390629⟩,
  ⟨3060747,3390593⟩,
  ⟨3060705,3390557⟩,
  ⟨3060664,3390522⟩,
  ⟨3060622,3390486⟩,
  ⟨3060580,3390450⟩,
  ⟨3060538,3390414⟩,
  ⟨3060496,3390379⟩,
  ⟨3060455,3390343⟩,
  ⟨3060413,3390307⟩,
  ⟨3060371,3390271⟩,
  ⟨3060329,3390236⟩,
  ⟨3060287,3390200⟩,
  ⟨3060245,3390164⟩,
  ⟨3060204,3390129⟩,
  ⟨3060162,3390093⟩,
  ⟨3060120,3390057⟩,
  ⟨3060078,3390021⟩,
  ⟨3060036,3389986⟩,
  ⟨3059995,3389950⟩,
  ⟨3059953,3389914⟩,
  ⟨3059911,3389879⟩,
  ⟨3059869,3389843⟩,
  ⟨3059828,3389807⟩,
  ⟨3059786,3389771⟩,
  ⟨3059744,3389736⟩,
  ⟨3059702,3389700⟩,
  ⟨3059660,3389664⟩
]

theorem screenA121100Block15328_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15328 screenA121100Boundary15360 screenA121100Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15328 screenA121100Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14848_14912 : List CellEndpoint := screenA121100Rows14848_14880++screenA121100Rows14880_14912
theorem screenA121100Block14848_14912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14848 screenA121100Boundary14912 screenA121100Rows14848_14912 :=
  screenA121100Block14848_14880.append screenA121100Block14880_14912

def screenA121100Rows14912_14976 : List CellEndpoint := screenA121100Rows14912_14944++screenA121100Rows14944_14976
theorem screenA121100Block14912_14976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14912 screenA121100Boundary14976 screenA121100Rows14912_14976 :=
  screenA121100Block14912_14944.append screenA121100Block14944_14976

def screenA121100Rows14848_14976 : List CellEndpoint := screenA121100Rows14848_14912++screenA121100Rows14912_14976
theorem screenA121100Block14848_14976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14848 screenA121100Boundary14976 screenA121100Rows14848_14976 :=
  screenA121100Block14848_14912.append screenA121100Block14912_14976

def screenA121100Rows14976_15040 : List CellEndpoint := screenA121100Rows14976_15008++screenA121100Rows15008_15040
theorem screenA121100Block14976_15040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14976 screenA121100Boundary15040 screenA121100Rows14976_15040 :=
  screenA121100Block14976_15008.append screenA121100Block15008_15040

def screenA121100Rows15040_15104 : List CellEndpoint := screenA121100Rows15040_15072++screenA121100Rows15072_15104
theorem screenA121100Block15040_15104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15040 screenA121100Boundary15104 screenA121100Rows15040_15104 :=
  screenA121100Block15040_15072.append screenA121100Block15072_15104

def screenA121100Rows14976_15104 : List CellEndpoint := screenA121100Rows14976_15040++screenA121100Rows15040_15104
theorem screenA121100Block14976_15104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14976 screenA121100Boundary15104 screenA121100Rows14976_15104 :=
  screenA121100Block14976_15040.append screenA121100Block15040_15104

def screenA121100Rows14848_15104 : List CellEndpoint := screenA121100Rows14848_14976++screenA121100Rows14976_15104
theorem screenA121100Block14848_15104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14848 screenA121100Boundary15104 screenA121100Rows14848_15104 :=
  screenA121100Block14848_14976.append screenA121100Block14976_15104

def screenA121100Rows15104_15168 : List CellEndpoint := screenA121100Rows15104_15136++screenA121100Rows15136_15168
theorem screenA121100Block15104_15168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15104 screenA121100Boundary15168 screenA121100Rows15104_15168 :=
  screenA121100Block15104_15136.append screenA121100Block15136_15168

def screenA121100Rows15168_15232 : List CellEndpoint := screenA121100Rows15168_15200++screenA121100Rows15200_15232
theorem screenA121100Block15168_15232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15168 screenA121100Boundary15232 screenA121100Rows15168_15232 :=
  screenA121100Block15168_15200.append screenA121100Block15200_15232

def screenA121100Rows15104_15232 : List CellEndpoint := screenA121100Rows15104_15168++screenA121100Rows15168_15232
theorem screenA121100Block15104_15232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15104 screenA121100Boundary15232 screenA121100Rows15104_15232 :=
  screenA121100Block15104_15168.append screenA121100Block15168_15232

def screenA121100Rows15232_15296 : List CellEndpoint := screenA121100Rows15232_15264++screenA121100Rows15264_15296
theorem screenA121100Block15232_15296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15232 screenA121100Boundary15296 screenA121100Rows15232_15296 :=
  screenA121100Block15232_15264.append screenA121100Block15264_15296

def screenA121100Rows15296_15360 : List CellEndpoint := screenA121100Rows15296_15328++screenA121100Rows15328_15360
theorem screenA121100Block15296_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15296 screenA121100Boundary15360 screenA121100Rows15296_15360 :=
  screenA121100Block15296_15328.append screenA121100Block15328_15360

def screenA121100Rows15232_15360 : List CellEndpoint := screenA121100Rows15232_15296++screenA121100Rows15296_15360
theorem screenA121100Block15232_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15232 screenA121100Boundary15360 screenA121100Rows15232_15360 :=
  screenA121100Block15232_15296.append screenA121100Block15296_15360

def screenA121100Rows15104_15360 : List CellEndpoint := screenA121100Rows15104_15232++screenA121100Rows15232_15360
theorem screenA121100Block15104_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15104 screenA121100Boundary15360 screenA121100Rows15104_15360 :=
  screenA121100Block15104_15232.append screenA121100Block15232_15360

def screenA121100Rows14848_15360 : List CellEndpoint := screenA121100Rows14848_15104++screenA121100Rows15104_15360
theorem screenA121100Block14848_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14848 screenA121100Boundary15360 screenA121100Rows14848_15360 :=
  screenA121100Block14848_15104.append screenA121100Block15104_15360

end V8.RealModel.ScreenGrid
